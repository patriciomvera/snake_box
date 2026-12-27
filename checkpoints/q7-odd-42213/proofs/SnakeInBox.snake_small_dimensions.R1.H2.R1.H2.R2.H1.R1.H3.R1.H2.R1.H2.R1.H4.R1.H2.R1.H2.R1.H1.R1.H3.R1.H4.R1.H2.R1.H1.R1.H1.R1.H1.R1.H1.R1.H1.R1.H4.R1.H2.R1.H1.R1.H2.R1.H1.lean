import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201530392) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1044949476249747592) (lf 909415)) (node (node (lf 84122371432583) (lf 14362894422) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 6510223377) (lf 17249042624)) (node (lf 10182981059645083369476) (lf 20804157462) (lf 16846151899) (lf 3359031)) (node (lf 846764701211852940) (lf 581699) (lf 1153045214430625952) (lf 3457381))) (node (node (node (lf 2483101701) (lf 1925283) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 1925339) (lf 202317522370608)) (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 5839151123) (lf 3383707)) (node (lf 117110136283269) (lf 12685107355) (lf 14832853205) (lf 3522881)) (node (lf 6509830161) (lf 117111747322053) (lf 130307766132901) (lf 3252619))) (node (node (node (lf 1543577607) (lf 11275272232) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123400) (lf 15906480269) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 117112149942421) (lf 3244315)) (node (lf 117657878806662) (lf 12953559221) (lf 6510338135) (lf 3260747)) (node (lf 303139) (lf 56630687899719) (lf 9076870068535266394278) (lf 3506559))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 16040714439) (lf 16980599003)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 837768498751226002) (lf 1108007568553951430) (lf 3408169)) (node (lf 828750302635278484) (lf 1441187618913386528) (lf 53332690051105) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 876643) (lf 9664659472)))) (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 647235) (lf 909359)) (node (node (lf 110511187370119) (lf 15302418532) (lf 110511187370119) (lf 110511187370119)) (lf 7449468967) (lf 123709085573265) (lf 3195139)) (node (lf 12147925139) (lf 106115288703145) (lf 9224371956933029675162) (lf 3506487)) (node (lf 990895282853150860) (lf 1630403) (lf 15504023779) (lf 3457383))) (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 1333091880732491784) (lf 6241787981) (lf 1007715)) (node (node (lf 11611021453) (lf 13422755912) (lf 11611021453) (lf 11611021453)) (lf 4362477615) (lf 14295916691) (lf 3244303)) (node (lf 1677910023) (lf 16845856923) (lf 15101305045) (lf 3211591)) (node (lf 53330676293657) (lf 125907571875973) (lf 1062977070778040484) (lf 3449251))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 6376005711) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 16913186902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 117112082825364) (lf 3440927)) (node (lf 18143619751945) (lf 12685058221) (lf 794719) (lf 3490127)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 123158187999296) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 8781650092566125265038) (lf 141304224653501)) (node (node (lf 12013723795) (lf 1925240) (lf 12013723795) (lf 12013723795)) (lf 1387141674136125460) (lf 1108007568553853078) (lf 3522857)) (node (lf 1269787) (lf 106115557105825) (lf 1585320401457348640) (lf 3375457)) (node (lf 125905692598437) (lf 44535120437257) (lf 1925347) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 13423108168) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 1695949) (lf 131407344877774)) (node (node (lf 110510650499205) (lf 1925187) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 123709085524113) (lf 3293443)) (node (lf 12147957909) (lf 105565532881064) (lf 1567305453124927572) (lf 3178813)) (node (lf 1288081172622163990) (lf 46734412161093) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 128104984289445) (lf 7315628109) (lf 811059)) (node (node (lf 1171471) (lf 125358553464916) (lf 1171471) (lf 1171471)) (lf 4362477613) (lf 1744981) (lf 3178773)) (node (lf 5838675991) (lf 1423172670715281452) (lf 139103053717709) (lf 3408201)) (node (lf 15100813465) (lf 125908377182341) (lf 1892455) (lf 3187075))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 5302181903) (lf 3080313)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 52232641470487) (lf 3195173)) (node (lf 1261025489527685128) (lf 105565935583406) (lf 778327) (lf 3473749)) (node (lf 1351717) (lf 113812943986823) (lf 128108474212521) (lf 13087408144))) (node (node (node (lf 40133852209157) (lf 15772155968) (lf 40133852209157) (lf 40133852209157)) (lf 12685025453) (lf 6510223439) (lf 1153060609606779068)) (node (lf 46730922074131) (lf 101716973625493) (lf 6241869907) (lf 3309867)) (node (lf 14698373275) (lf 141300197630113) (lf 123710025212065) (lf 3490145)) (node (lf 125906229502117) (lf 1477224663142137864) (lf 7315693613) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1695939) (lf 7449976881)) (node (node (lf 92919001391241) (lf 2064451) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 5839167571) (lf 3449251)) (node (lf 117110136316053) (lf 1531963) (lf 123709890978005) (lf 3408193)) (node (lf 2214797329) (lf 55531042086981) (lf 1603336999258325028) (lf 3482023))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 128105521160329) (lf 14832738501) (lf 2023651)) (node (node (lf 113261375774854) (lf 14228062292) (lf 113261375774854) (lf 113261375774854)) (lf 4362477585) (lf 1531274456545771540) (lf 3424537)) (node (lf 712727) (lf 12685107381) (lf 1826911) (lf 3539273)) (node (lf 106113677861009) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 14027448519) (lf 3080313)) (node (node (lf 1812127763) (lf 15772450916) (lf 1812127763) (lf 1812127763)) (lf 417811) (lf 1540282755446259734) (lf 3211559)) (node (lf 101715631349911) (lf 175926223011888) (lf 123160269373646) (lf 3424599)) (node (lf 55528894308389) (lf 127008023109831) (lf 128108407095464) (lf 123154966773776))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 15906218149) (lf 5436448785) (lf 25636585582)) (node (lf 46732801155093) (lf 828761849185206420) (lf 14967087323) (lf 3375413)) (node (lf 10403094669) (lf 9445602264933327044768) (lf 1013431976714698912) (lf 3228003)) (node (lf 8412490009117514285188) (lf 1044949476249747652) (lf 139104127590573) (lf 125354526933016))))) (node (node (node (node (node (lf 548871) (lf 16912678936) (lf 548871) (lf 548871)) (lf 2751782919) (lf 1044949476249731208) (lf 7449927759)) (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 101553310987325458780586000) (lf 17248813248)) (node (lf 10268876947) (lf 170427658059798) (lf 14967070875) (lf 3408183)) (node (lf 990879889287708812) (lf 680003) (lf 1859683) (lf 3539301))) (node (node (node (lf 4630585349) (lf 983075) (lf 4630585349) (lf 4630585349)) (lf 1333091880732508196) (lf 1053962173398220994) (lf 1657385143260282928)) (node (node (lf 7379454317793297612932) (lf 126457259802696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416622121) (lf 102157552558725185994768402) (lf 3211529)) (node (lf 1237015) (lf 12819325083) (lf 16980353243) (lf 3547567)) (node (lf 6510092321) (lf 125907840344261) (lf 128108474179749) (lf 3375481))) (node (node (node (lf 2617319431) (lf 16912810024) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 121510330671253) (lf 3293467)) (node (lf 1253401) (lf 139101174472885) (lf 6510338135) (lf 3293515)) (node (lf 319523) (lf 47833655336967) (lf 8781695141208057757862) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 109964048269376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 13893165199) (lf 16980598971)) (node (node (lf 10403094675) (lf 15436021862) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 999917328870719638) (lf 3424553)) (node (lf 828746454143238280) (lf 106115691389105) (lf 53332689952801) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 1007723) (lf 16912613392)))) (node (node (node (node (lf 1204357) (lf 548899) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 745551) (lf 7449927759)) (node (node (lf 110512261111943) (lf 15435874371) (lf 110512261111943) (lf 110512261111943)) (lf 11142328842871013425166) (lf 123709085556937) (lf 3227907)) (node (lf 14295408787) (lf 106115288703129) (lf 1810525) (lf 3522871)) (node (lf 2214813719) (lf 1728707) (lf 1876069) (lf 3539303))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 7315529805) (lf 1007699)) (node (node (lf 13758505101) (lf 16913072200) (lf 13758505101) (lf 13758505101)) (lf 35737416605737) (lf 14698602707) (lf 3457297)) (node (lf 204823) (lf 1548349) (lf 139103322218701) (lf 3227975)) (node (lf 53330676293649) (lf 125908377247941) (lf 1044961022799544484) (lf 3473785))) (node (node (node (lf 4764917767) (lf 109963242962996) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 7449747535) (lf 1126035161941164210)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446912544936) (lf 990909030104334484) (lf 3490079)) (node (lf 10330320810210796666888) (lf 139100905971885) (lf 6376087639) (lf 3211601)) (node (lf 1368227) (lf 98531217821735768159698950) (lf 128108608659657) (lf 98965710602256))) (node (node (node (lf 40133852209159) (lf 125357211287616) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 1712209) (lf 139104127525053)) (node (node (lf 12013756563) (lf 2064491) (lf 12013756563) (lf 12013756563)) (lf 1387137825643986964) (lf 9076798001593970114710) (lf 3162411)) (node (lf 1270064576834265106) (lf 141300197728433) (lf 12986944728738600452128) (lf 3408225)) (node (lf 99517145063557) (lf 1477224663142154308) (lf 2056427) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 1679555) (lf 131407344681134)) (node (node (lf 92919001325701) (lf 1925315) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 1008921229322191048) (lf 3326211)) (node (lf 14295441557) (lf 105565532881048) (lf 1567305453124927564) (lf 3326269)) (node (lf 1288081172622163982) (lf 55531042054213) (lf 1603340847750594628) (lf 3375473))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 14027432133) (lf 679987)) (node (node (lf 9961593105863934074886) (lf 126458065109076) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 46734814781461) (lf 3277077)) (node (lf 188435) (lf 1423171021246464044) (lf 14832804045) (lf 3424585)) (node (lf 12953329809) (lf 8412670172896167502018) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 7449862223) (lf 3080313)) (node (node (lf 1812111379) (lf 15033368672) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 1540282755446358086) (lf 3227941)) (node (lf 1261025489527668744) (lf 12819316910) (lf 778319) (lf 3490133)) (node (lf 29140078370853) (lf 127008023060679) (lf 128108541542600) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 12885884992) (lf 40134925950981) (lf 40134925950981)) (lf 15906250925) (lf 53331750395977) (lf 1139548160517701820)) (node (lf 46732801122323) (lf 103915996881045) (lf 8255152219) (lf 3326251)) (node (lf 119859250946194) (lf 7121298999747529801888) (lf 141302345490641) (lf 3514795)) (node (lf 125905692565637) (lf 114912455614661) (lf 7315497005) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 1794255) (lf 7449747505)) (node (node (lf 110511187435657) (lf 2064579) (lf 110511187435657) (lf 110511187435657)) (lf 12819226767) (lf 6107603027) (lf 3482023)) (node (lf 12147925125) (lf 4094124083) (lf 139103322218715) (lf 3440961)) (node (lf 4362346521) (lf 55531042021381) (lf 1603340847750348836) (lf 3539313))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 15906480325) (lf 2023635)) (node (node (lf 1187857) (lf 16913170516) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 1531270608053633044) (lf 3473689)) (node (lf 118207768879251) (lf 139100906021045) (lf 6510338139) (lf 3162443)) (node (lf 123705863905425) (lf 1630279) (lf 1612349146650951718) (lf 3408255))) (node (node (node (lf 13355835527) (lf 12080578612) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 14966989007) (lf 2056315)) (node (node (lf 3422740499) (lf 15301804132) (lf 3422740499) (lf 3422740499)) (lf 12550840499) (lf 12617996332616565440534) (lf 3309863)) (node (lf 101715094446217) (lf 175926223011872) (lf 122610177982670) (lf 3473751)) (node (lf 55528088969221) (lf 118211393151111) (lf 1925227) (lf 125353990062096))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 6510223433) (lf 25636585566)) (node (lf 46732801122309) (lf 846776247694688404) (lf 16846135515) (lf 3391797)) (node (lf 14832378005) (lf 9445602263833815416992) (lf 1153045214564941984) (lf 3309923)) (node (lf 8412526040113556504708) (lf 936859236700815496) (lf 1067481769849749676) (lf 126454038577176))))) (node (node (node (node (node (lf 548883) (lf 11275624488) (lf 548883) (lf 548883)) (lf 6912548903) (lf 647245) (lf 7449927727)) (node (node (lf 110510650499207) (lf 15033983072) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 123709085573321) (lf 3162371)) (node (lf 99516071190675) (lf 20804059158) (lf 14698569883) (lf 3424567)) (node (lf 990895282853200020) (lf 811075) (lf 6913040483) (lf 3359079))) (node (node (node (lf 2483200005) (lf 1335416) (lf 2483200005) (lf 2483200005)) (lf 1333088032240467976) (lf 1679437) (lf 202317522141232)) (node (node (lf 1155085) (lf 13422649416) (lf 1155085) (lf 1155085)) (lf 3288719401) (lf 14430150867) (lf 3326217)) (node (lf 1677910035) (lf 16845889723) (lf 123709890928845) (lf 3178821)) (node (lf 35736342700049) (lf 125908377215173) (lf 130307497435301) (lf 3408249))) (node (node (node (lf 4764803079) (lf 105565196386356) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 1695823) (lf 1859795)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 120960574963908) (lf 3326235)) (node (lf 18143619768341) (lf 139101174472877) (lf 6510338127) (lf 3342667)) (node (lf 417827) (lf 56629748359175) (lf 9076843046387410583718) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 16040845519) (lf 16846119099)) (node (node (lf 12013707411) (lf 16913317990) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 1108007568553951382) (lf 3457321)) (node (lf 828750302635278472) (lf 106115557171377) (lf 53332555735073) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 1941739) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 745539) (lf 7449927727)) (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 114912724066449) (lf 3252619)) (node (lf 117110136283283) (lf 101716973658265) (lf 53332555817045) (lf 3359035)) (node (lf 6375612439) (lf 1859779) (lf 59930162520101) (lf 3309933))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 101716705222823) (lf 6241755205) (lf 1007667)) (node (node (lf 13758472325) (lf 117661971955796) (lf 13758472325) (lf 13758472325)) (lf 3288703017) (lf 14430134419) (lf 3490065)) (node (lf 5838675991) (lf 35738222026805) (lf 15101305037) (lf 3293511)) (node (lf 10805780625) (lf 117111747289221) (lf 1062975421309026468) (lf 3506553))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 6375989319) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 120960574849172) (lf 3522847)) (node (lf 1261025489527685140) (lf 16980091061) (lf 778331) (lf 3277139)) (node (lf 1466531) (lf 118211393167559) (lf 128108608659625) (lf 105562780467216))) (node (node (node (lf 40134925950983) (lf 126456722931776) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 53331750412361) (lf 1153060609606910172)) (node (node (lf 7748434236364146507923) (lf 2064619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 1794139) (lf 3195179)) (node (lf 12550627475) (lf 141300197695665) (lf 1585320401457250336) (lf 3440993)) (node (lf 125906229469349) (lf 1477220814650114056) (lf 1941613) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 1794253) (lf 1076488969238724782)) (node (node (lf 110511187370117) (lf 983107) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 941365585509941392) (lf 3350935)) (node (lf 99516071190661) (lf 101716906541208) (lf 1567303803656110156) (lf 3350935)) (node (lf 1288081172622131214) (lf 46734143692805) (lf 1603340847750594596) (lf 3441009))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 128105521225897) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 113809185431687) (lf 14227955796) (lf 113809185431687) (lf 113809185431687)) (lf 4362477609) (lf 51132995510293) (lf 3375385)) (node (lf 5838659603) (lf 106115557187765) (lf 16980353237) (lf 3457353)) (node (lf 15100813457) (lf 7822338331541218279556) (lf 1612349146651181126) (lf 3416479))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 7449731087) (lf 3080313)) (node (node (lf 3422724115) (lf 16913268832) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 1540282755446358038) (lf 3309861)) (node (lf 101715094462613) (lf 1581121) (lf 123710025195735) (lf 3539285)) (node (lf 55528357437477) (lf 118210990497927) (lf 128108541542568) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 16913006656) (lf 22541666230281) (lf 22541666230281)) (lf 12684992677) (lf 5436448841) (lf 1153060608667254972)) (node (lf 29138736029701) (lf 846777897163571364) (lf 6376087635) (lf 3457327)) (node (lf 10805797005) (lf 9445602264933595545760) (lf 141302345490593) (lf 3539297)) (node (lf 125906229436549) (lf 128106595147913) (lf 13429720636300764741676) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 1925327) (lf 7315529777)) (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 5704933395) (lf 3514795)) (node (lf 14295408773) (lf 8254890043) (lf 15101305051) (lf 3473729)) (node (lf 6509830169) (lf 97926090784102505085681668) (lf 130307497681061) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 13758931085) (lf 2023603)) (node (node (lf 26939175854089) (lf 123159664394326) (lf 26939175854089) (lf 26939175854089)) (lf 106114751783081) (lf 12544200348022960848916) (lf 3490073)) (node (lf 118207768879239) (lf 16980091067) (lf 6510338139) (lf 3195211)) (node (lf 123708011454617) (lf 47834058006599) (lf 131407277777095) (lf 3441023))) (node (node (node (lf 11208417415) (lf 16912908340) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 16040730831) (lf 1007707)) (node (node (lf 5570224147) (lf 16913301604) (lf 5570224147) (lf 5570224147)) (lf 12148170899) (lf 122609976631495) (lf 3326247)) (node (lf 6789122479188201341064) (lf 1441187618913386528) (lf 1843297) (lf 3490135)) (node (lf 55528894341157) (lf 127007486173319) (lf 893035) (lf 126453501706256))) (node (node (node (lf 79790579942186610048679940) (lf 14228676692) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218125) (lf 53331750363153) (lf 25636487262)) (node (lf 10182836929063844724740) (lf 846777897163456660) (lf 14832853147) (lf 3506485)) (node (lf 14832607393) (lf 1597507) (lf 9445746397716005126304) (lf 3342691)) (node (lf 1368103) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 10201423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 745549) (lf 909391)) (node (node (lf 92919001325703) (lf 15301640259) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 114912858284177) (lf 3187075)) (node (lf 117108257235091) (lf 170427658059798) (lf 16846119067) (lf 3473719)) (node (lf 990895282853200012) (lf 1614019) (lf 106993846205060452603936802) (lf 3424615))) (node (node (node (lf 4630683653) (lf 2064547) (lf 4630683653) (lf 4630683653)) (lf 1333091880732508168) (lf 5436448837) (lf 202317387923504)) (node (node (lf 9731940485) (lf 15772221512) (lf 9731940485) (lf 9731940485)) (lf 35737416622097) (lf 14698586323) (lf 3211535)) (node (lf 1677910035) (lf 12550824091) (lf 139103322218709) (lf 3227973)) (node (lf 53328528744465) (lf 117111478853765) (lf 1062977070778040516) (lf 3424633))) (node (node (node (lf 1543626759) (lf 12080144436) (lf 1543626759) (lf 1543626759)) (lf 483373) (lf 5436465223) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 14362280022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 120960574963860) (lf 3359007)) (node (lf 18143619768329) (lf 16980123837) (lf 6510338127) (lf 3359055)) (node (lf 811043) (lf 56630687948871) (lf 9076870068535266164902) (lf 10939924496))) (node (node (node (lf 40133315338247) (lf 117660629778496) (lf 40133315338247) (lf 40133315338247)) (lf 7315267629) (lf 16040714383) (lf 141304224768189)) (node (node (lf 10403111059) (lf 983147) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 1108003719927611542) (lf 3506473)) (node (lf 828750302635262088) (lf 141300197728441) (lf 1585320401457348688) (lf 3318163)) (node (lf 99517413531813) (lf 1646665) (lf 1958123) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 12175328519692063703106) (lf 131407143362735)) (node (node (lf 92918464454789) (lf 876611) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 123709085556881) (lf 3260675)) (node (lf 10268876933) (lf 106115288604825) (lf 53332555767885) (lf 3391803)) (node (lf 1288047087359016974) (lf 1613893) (lf 55531981545509) (lf 3342701))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 7315497029) (lf 811091)) (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 14698569875) (lf 3358995)) (node (lf 1677910023) (lf 35738221977645) (lf 16980386013) (lf 3342663)) (node (lf 12953329817) (lf 125907840311429) (lf 1062977070777794724) (lf 3539321))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 7449731143) (lf 3080313)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 1761367) (lf 3178789)) (node (lf 1261021641035644936) (lf 16980091053) (lf 6376054863) (lf 3391829)) (node (lf 1859747) (lf 127007486189767) (lf 128108608430249) (lf 9664225296))) (node (node (node (lf 22541666164741) (lf 12885778496) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 5436465225) (lf 1153060609606910140)) (node (node (lf 1220629) (lf 2064504) (lf 1220629) (lf 1220629)) (lf 101716973740197) (lf 6376104027) (lf 3244331)) (node (lf 14698111123) (lf 141300197695649) (lf 1585320401323032608) (lf 3473761)) (node (lf 125905424130181) (lf 1477224663142154248) (lf 7315693645) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 1925325) (lf 7449976913)) (node (node (lf 110512261111941) (lf 1597560) (lf 110512261111941) (lf 110512261111941)) (lf 11745419407) (lf 1728595) (lf 3416479)) (node (lf 117108257235077) (lf 105565532782744) (lf 1567305453124878412) (lf 3375425)) (node (lf 1318945) (lf 55530236715013) (lf 13134568224772871192612) (lf 3457393))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 128104984289417) (lf 15906513101) (lf 2056439)) (node (node (lf 113811198713999) (lf 15772319828) (lf 113811198713999) (lf 113811198713999)) (lf 3288670225) (lf 1531274456545771588) (lf 3408153)) (node (lf 188423) (lf 139101174472891) (lf 16980353229) (lf 3490121)) (node (lf 15101075617) (lf 8412634141899923931268) (lf 1612349146651181094) (lf 3359103))) (node (node (node (lf 10134610055) (lf 12080472116) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 100949364644900102929432590) (lf 3080313)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 483379) (lf 1540278906820018198) (lf 3326245)) (node (lf 88520954929289) (lf 35738221944865) (lf 123710025162959) (lf 3359063)) (node (lf 29139809902597) (lf 127007083520135) (lf 128108541313192) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 11611185293) (lf 6510223437) (lf 210014909087838)) (node (lf 46730922074117) (lf 846777897163571348) (lf 8255168603) (lf 3178801)) (node (lf 12684894363) (lf 9445602264933595480224) (lf 1153045214564942032) (lf 3195235)) (node (lf 6641602578041397330052) (lf 128107132035209) (lf 139104127590605) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 1794243) (lf 202317522370640)) (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 6107619411) (lf 3547567)) (node (lf 14295670933) (lf 11585104750433446281242) (lf 139103053766869) (lf 3506497)) (node (lf 4362346513) (lf 97926681079912863791333380) (lf 130307766132933) (lf 3391859))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 15906611405) (lf 2056419)) (node (node (lf 44533509398543) (lf 125358687682646) (lf 44533509398543) (lf 44533509398543)) (lf 97318524493969) (lf 1531274456545656852) (lf 3522841)) (node (lf 83573018345606) (lf 106115557138605) (lf 53332690001999) (lf 3244363)) (node (lf 123708011454609) (lf 56630151028807) (lf 9076870068535266394310) (lf 3473791))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 14966972615) (lf 1007675)) (node (node (lf 82814444134824463330082835) (lf 15435915366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824083) (lf 135804653068439) (lf 3375401)) (node (lf 720660063086346376) (lf 175926222913568) (lf 53332690051153) (lf 3178845)) (node (lf 55528894275589) (lf 127008023044231) (lf 909419) (lf 15771762704))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 5436416017) (lf 141304224555201)) (node (lf 10182981044251920580612) (lf 20804157478) (lf 14967070931) (lf 3522869)) (node (lf 14832279693) (lf 565315) (lf 1153045214564843680) (lf 3391845)) (node (lf 3154452519) (lf 1044945627757707400) (lf 1957999) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ca478c3c109a5 0x23d619588f38a6a 0x1ae447bc7a90ed9 0x46c0f582fc91f3) (w 0x23f624c84d491f7 0x5ca47fc62b0cf5 0x1ed43bf490184ae 0x241621e80ae9207)) (q (w 0xb44483c0f905d1 0xd0418582f69213 0x24363dc87569217 0x1ad4487c7b90e01) (w 0xb440a683011223 0xbfa48ac0f91227 0x1bbc0f1824b03fe 0x1a2c343868d0d9e))) (q (q (w 0x170248bc0070d0a 0x19e248cc63d0c8e 0xc840b9491b8c02 0xc0248ec1830312) (w 0x1c2448fc67b0c5a 0x1d7434c869d0f7a 0x18cc26a49218eb2 0x249632084c69247)) (q (w 0xb4418049278cda 0x1eda495c1391253 0x8cc17b492d8f72 0x4e426b492f85f6) (w 0x154449084d49263 0x13a2499c4990272 0xf34271c4e30c76 0xe9c26444e98aae)))) (q (q (q (w 0x1edc33e49358242 0xc2c41549378d42 0x16142da4939861a 0x1edc3dc87a29277) (w 0x464263493d8ca6 0x1a643d38654927f 0x1c624a0c76d0d33 0xc3c42049438f6a)) (q (w 0x1ee43b4494590e6 0x15b44a4c7b7128f 0x1a843ce86349297 0x1a843db867a8f3b) (w 0x1e643ad494d8e2e 0x243c37c494f8f12 0x254e317859892a3 0x1dac4aac7b50e9d))) (q (q (w 0x25662e885a692af 0x17124a3c9470ead 0x1dcc3b8495b87a6 0x25762b6871f0ee3) (w 0x139a4a1c9430df5 0x2514400495f87a6 0x1a7437e82ea92c3 0x18ac33b469d8ea6)) (q (w 0x19ea3a9c4d30dfb 0xc243f549639296 0x131249cc9390fce 0x1e9432a49658742) (w 0x25a63a789678d2e 0x25b624c896b8976 0x1c5a4b7c3d509c5 0x1a6438d49718f72))))) (q (q (q (q (w 0xd7a4bac35f12e7 0x25de3db86a10e2e 0xbfc4bcc90f0e2d 0x18f417b497b86be) (w 0x25fe161825e92fb 0xbac4b3c9670df5 0x8400f898185a2 0x261614382fe9307)) (q (w 0xbaa4c3c3a10999 0x17b4339498985a2 0x464414498b8a16 0x1ee43c9498d9066) (w 0x26463128785131f 0x15b24c9c62d0cf1 0x1d9c3a149419282 0x2656125840f0de2))) (q (q (w 0x4344cbc2dd05ed 0x114422a87529333 0x1d4e1ea801a88ab 0x1bca4cdc3430ce1) (w 0x1e92379c24b0d2a 0x5924cec6fb0f6a 0x1294263499f835e 0x268e31885989343)) (q (w 0x97a4d2c34d0ce1 0x25741af49a78cc6 0x26ae300867c9353 0x10024d6c535098d) (w 0x97a4d7c3ff0866 0x1ed437d49b184de 0x209444b801a9367 0x1a7634e84ba912f)))) (q (q (q (w 0x12ec3c087990ea1 0x25c43db47518b32 0x25de4bb867c92e3 0x219a3a9c3890ea5) (w 0x21a24dac8bd037a 0x19c24dbc1b1035e 0x72c11f49b98aea 0x17b433a49bb8392)) (q (w 0x26fe3d487a6937b 0x25543d249c18e36 0x27162aa896e9387 0x1e124e3c1b102bd) (w 0x197433d49c98f72 0x2736316867a9397 0x12ea4e7c6610a11 0x1bc412549d18c66))) (q (q (w 0x18944c787b68de3 0x844120498f8cfa 0x1a6c3d549d38b9e 0x1a6e31287970ca2) (w 0x14bc4d249d58c02 0x12bc0b7850893af 0x276e2ff867c93b3 0x1bec33d862d05d5)) (q (w 0x1ede35086970f6e 0x180435087850b69 0x277647f84d48f0b 0x277e0d7811102cd) (w 0x27860d7834706f5 0x278e1ec83cf113d 0xd6a4f2c97906b5 0xba437d86970e32)))))) (q (q (q (q (q (w 0x261a4f4c2d113cf 0x26c0af49878a66 0x11ac032840293d7 0x27be29c867a93db) (w 0x1b824f2c9e505fd 0x88c37dc6fb0f6a 0x27ce087816693e3 0x192a4fac3a50b55)) (q (w 0x150426946658cca 0x1d5e350875713ef 0x1d624fcc38f07d5 0x1d6626987bd0f52) (w 0x1cca4fdc1a306bd 0x27fe3b689fd8f52 0x1ef4382c7a90e09 0x280e3d0868a9403))) (q (q (w 0x852502c0070dde 0x17f2503c1cb0432 0x28262d385ab04f2 0x17f413982790485) (w 0x28361a5825e9417 0x132a507c7a90dc5 0xcec5064a118a16 0x1c501873e8677)) (q (w 0xb441734a03881e 0x284e3d0873e941b 0x16a250ac5f70b4d 0x18c417f4a178bee) (w 0x286e16882fe9433 0x15b250ec0ab0189 0xd3c12f4a1f8a92 0x7642cc433d867a)))) (q (q (q (w 0x1a4e34a8692869f 0x164a34ac2dd01d9 0x1dfc25b8a218c5e 0x85234bc6970e9e) (w 0x1dcc3ae42158396 0x265a3aec7090e9f 0x764111477f8212 0x288e330864a932f)) (q (w 0x19ea512c1fd1435 0xe4c4314a278a92 0x11ec2b74a2990d6 0x1d763ae83029457) (w 0x1afa516c7730e6d 0x1ec1f746bf8d3e 0x28c6240856c945f 0x12da519c1a906bd))) (q (q (w 0x1a2c0034a358726 0x18cc25c468b8d1a 0xa341bb468d85d6 0xe4c1f64a37852a) (w 0x28ee2a485689473 0xfb2332c4ab0cc9 0xe4c4294a3d80f6 0x23dc3714a3f9096)) (q (w 0x1ba634f86e88dc7 0xbfc385c69f0e15 0x2906107825e91ef 0x2622521c47b07dd) (w 0x1a7c37f4a4581f2 0x1bfe502824a8d3f 0xfaa502c9ff0add 0x1bbc1254a4788f6))))) (q (q (q (q (w 0x292631485928ddf 0x97a39fc73f081d 0x1e643cb4a4b866a 0xfaa526c76f0f2f) (w 0x190c17d4a4f8726 0x293a529c9a514a3 0xad44cb4a5588f6 0x296651683ea94af)) (q (w 0xbaa52dc27505ed 0x4ac48a4a5d81f2 0x2986315867894bf 0xb8239ac7990e69) (w 0x273417f42e181d6 0x29960ce8a5e94c7 0x299e23d84810fa5 0x287a534c0a70311))) (q (q (w 0x17e42d44a6b833a 0x29be095830494db 0x29c638b86a10e02 0x12da539c9550d6d) (w 0x1a140034a758a1e 0x1e6437246858d0e 0x1d763ae84d68d0f 0x1ae253bc12f02a1)) (q (w 0x29e638d86b98f52 0x29ee09180ef0299 0x248253ec1fd0609 0xb441814a7f8a82) (w 0x3bc28584c69503 0x2a1630d856c9507 0x542543c3b10b55 0x15042b44a7994f2)))) (q (q (q (w 0x2a2e09581509513 0x1a8635087010605 0x1c0626c89470ad9 0x124a4a3c3b10999) (w 0x2a3606180cb0156 0x286a547c08d0189 0x295c37287990e0e 0x295e25489ac8dcb)) (q (w 0x2a46433893310c9 0x2a4e0b081230605 0x192a54ac4a509c9 0x2a3a54bc329064e) (w 0x27c0b34a8f814e 0xcfe19f8a4a9533 0x292e1af89790609 0x88a54dc4590af1))) (q (q (w 0x65c1ad4a9d8dd2 0xbac3188594953f 0x2a8e03d82269543 0x2a9633785a105e9) (w 0x19bc321826f05e9 0x180433b4aa784e6 0x2aae2ea83fe9553 0x1382556c7a90f79)) (q (w 0x15542704aaf8aae 0x23b419f4ab18956 0xe3c2d6433f8686 0xb6c0fc82f49567) (w 0x74417e4ab584a2 0x2ae62308612956f 0x265255dc2770311 0x1e5255ec60b0c1a))))))) (q (q (q (q (q (q (w 0x1e4c31247958f52 0x59c01782f8957f 0x18042da4ac1822a 0x2b1630086209587) (w 0x16d2563c1bf0af9 0x122c2c04ac98c52 0x2ab43c34acb8a56 0x1e263cc8788955b)) (q (w 0x2b362aa851d0af5 0x1722567c09513e5 0x1e643c04ad18776 0x59401681608f03) (w 0x2b5628584cc95a7 0x1cca56bc11105f9 0x11fc1f886270f2a 0xa341bc473380f2))) (q (q (w 0x2b6648687a286f3 0x2b6e24c864f09aa 0xbf256ec38f07f5 0x2ada56fc02d005e) (w 0x270c25c4ab781de 0x23b24e1c4990c9e 0x19fc4eb4ae18cde 0x26c614789b093af)) (q (w 0x26c2571c0550b89 0xdec17b82fd05b6 0x1dcc3d6864e95cb 0x2b9e1f787378e6e) (w 0x132256ccad90c9d 0x154456d4ae98232 0x2bb632382f495d7 0xfc2577c38f07e1)))) (q (q (q (w 0x19342e44af188fe 0x2bd62528ae895e7 0x1a57bc4370b01 0x155427146938d26) (w 0x2bee03c83f095f3 0x16da57ec1f505f1 0x1e8c3274aff8b0a 0x2c0e1eb84009603)) (q (w 0x1e9a52dca5b05f1 0x240a047958f2a 0x1c8c39047a78016 0x2c1601981888e43) (w 0xf04583c5850b71 0x17b432d86729613 0x13241d281f89617 0x1640614b0d85f2))) (q (q (w 0x2ab433e405980a6 0x1e1e3d48786955b 0x97a3d4c527098d 0x172219bc345066e) (w 0xc426443458bfe 0x2c4615b87cc961f 0x1c9a366c7230d99 0xe7e1cf840f1426)) (q (w 0x19ba391c63f0b59 0xbdc57286430bca 0x2372509c34306ea 0x502572c8ab0726) (w 0x9dc0fc4b1385ba 0xd44824b158066 0x2c560e48b14920b 0x184230ac5e70c29))))) (q (q (q (q (w 0xe241f246118bce 0xf8e1c483e287cb 0xeca1f0c38907c1 0xe1c1dc43b3870e) (w 0xed61c383b48773 0x85a1dbc387076d 0x179c30942178396 0x17ee2f285fa8c27)) (q (w 0x7e22fec5e50bf9 0x7240fb41f98392 0x7ee0e481fa83ef 0x26c2170c32705c1) (w 0x179c55c43278392 0x242e088890a9363 0x82a2fac5dd0be9 0xe0c251420b8386))) (q (q (w 0xf261c083c88947 0x7821e5c3810795 0xdfc1ce41e18382 0x161e2f08586873b) (w 0x7920f1c1c103c5 0xc2c4ef41e58382 0x274e04589d293bf 0xc12547c1ad151d)) (q (w 0xd2c5534ab98272 0x282e2f28a0a8697 0x1152553c25b1569 0xadc39944558a9e) (w 0x2ad62ef8abc8e67 0x1a48bc1c1122d 0x1a2400346918d22 0x1e34780068d13)))) (q (q (q (w 0x92a06fc6af01bd 0x1bb4125468f8dd6 0xa2e37a828a8497 0xc7a357c70d063d) (w 0x1cec207431f8e1e 0x1bb639e840e8dd7 0x103a37ac741081d 0x1d14207470d8e86)) (q (w 0x1c3e3a38456881f 0x128a22bc74908ad 0x1de42c344a38e9a 0x1cf63be85868e77) (w 0x161a3a0c7770b0d 0x1e7c31a45878ef6 0x1b1e3dc86c68c6b 0x1aba06fc7b901bd))) (q (q (w 0x1ee438746af8f72 0xc7e3da831e8e1f 0x1aaa31ac7b50c69 0x1e6414546ab8f32) (w 0x1ab63b986ac8517 0x1b2a35ec7730d79 0x1dcc22b46cb8ee6 0x1a3e3d8868e88af)) (q (w 0x1b42375c7b10dd5 0x1ecc34446d18f66 0x92e3d9824a8d13 0x1d02376c7b30dd9) (w 0x1e8436947418f66 0x1c9e3d087268da7 0x1cea395c7a10e55 0x1e44003473b8f42)))))) (q (q (q (q (q (w 0x1bd63c886f4800f 0x1cb2361c7670d85 0x1d9c3b1472d8ece 0x1a463b386908e87) (w 0x1b5a386c7670e19 0x1c5436246d78e2a 0x1b7638a86dc8d8b 0x1c4a352c7150d49)) (q (w 0x224c00d47138e2a 0x106620c801a8e2b 0x6a1c5c38b0035 0xdf400d4387870e) (w 0xe261c4801a86fb 0x6a1c6c38d0035 0x107c00d44138826 0x1d16417801a883f))) (q (q (w 0x6a3a3c8890035 0x21f400d474990f2 0x1d8e430801a8e9b 0x6a3b3c89b0035) (w 0x223400d47739102 0x1de63f7801a8eef 0x6a3bdc8850035 0x1f4400d477d9092)) (q (w 0x6600c84228037 0x108a3c8c80f0845 0x54211400f801e 0x108e4108790802b) (w 0xb8238ac8210e29 0x20341be42e1839a 0xe360e7838c86fb 0x161a39ec1c70e79)))) (q (q (q (w 0x71c3a04587838e 0x1cee0e3873a8e83 0x1d1a3a2c8050e89 0x20443a447479036) (w 0x1d36409874c8e93 0x1d9a3b1c8090ec5 0x20543b94767904e 0x1dde40e87768ee7)) (q (w 0x1dea3bcc7e50ef1 0x201c3be477b902e 0x6e3e3801a8efb 0x2a823c8c0111201) (w 0x25cc1b0479983b2 0x7644d182e686c3 0x12a41d3838a8f3f 0x1e8629384c7099a))) (q (q (w 0xb5616a82d30dfd 0x1e7e4d989030f3d 0x3c00a8019112d 0x4e418047b191d2) (w 0x1f0c38583008f67 0x17ec13d86708f6b 0x133421d86410f73 0x149c3e3c927098e)) (q (w 0x8fc13781fa8fa3 0x9be10885cf13a6 0x1fbe328899d05d1 0xb7417c480f85a2) (w 0x27041ad482f83da 0x45c3a248498ca6 0x180442a4861820e 0x21f615c897490f3))))) (q (q (q (q (w 0xe1a3dcc7b90cd9 0x10ec3dc48818952 0x1e543134885898a 0xc02444c64f0f2b) (w 0x17fc33c488d8256 0x224e31f865b0b92 0x33244dc1a91455 0xdc17a490188d6)) (q (w 0x97c55382db133b 0xdec1ba834b051e 0x2c540c449a39426 0x126c50149c185fa) (w 0x11ec1f849d3893a 0x28ae53984be9407 0x28141f84a7382a6 0xbf40e88598940b))) (q (q (w 0x12fc25b80ef0c5e 0x2a9e13c85fa9543 0x2af64aa89031541 0x26cc4aa89d105d1) (w 0x19c413989a6962f 0xd0c4d149a78cea 0xb1c160825e9347 0x2c6603280cc858f)) (q (w 0x53258dc1270d15 0x8142db4b1d8256 0x176258fc5850c02 0x272a590c5c907a6) (w 0x11dc2074b238a76 0x190c3394b2588e2 0x2ac17d85fb164f 0x2ca60c48b150152)))) (q (q (q (w 0x139a595c5ef0c3d 0x186c33e4b2d8c82 0x87c1824b2f8ac6 0x81457f421f829e) (w 0x15bc4c5862695ff 0x2cce29e85689663 0x152459ac12b123d 0x1e8c49687af0e16)) (q (w 0x2ce645c8b378cb2 0x16542c18b210b81 0x2c8610c81fd0436 0x2c8237fc2d70dfd) (w 0x2c8632685ff0c32 0x2cee34787110665 0x188259ec1a912e9 0x88a59fc5dd0bbe))) (q (q (w 0x2ca25a0c1c30382 0x12ec25b80ef0a16 0x2d0e1c1837f0f9e 0x103a3cdc6bf0f35) (w 0xb1c3f04b458a1a 0x17225a3c82511d2 0x1e342fa4b4987a6 0x4bc349478d8e1a)) (q (w 0x54c0a880f701e2 0x49c078814c9697 0x1bc0348692969b 0x2d465a68b4b169f) (w 0x15b42878545081d 0x2d445a9cb250ade 0x2d5e528867296ab 0x7442f6850b01de)))))))) (q (q (q (q (q (q (q (w 0x16642c984b70976 0xe0c1bf8385110e 0x2d045918b3f16aa 0x240c49687710f2e) (w 0x1eac35f86e912aa 0x1ebc3d287a30f5a 0x25242b44b598cb2 0x2d6e286853b1646)) (q (w 0x18942f78607081d 0x2c943b787970c4e 0xc025a8cb5116aa 0x1bcc34982d7024e) (w 0x76c0ea820303fe 0xc025aec229044e 0x2d860938b5f85b2 0x2d3e5b08b4f16b9))) (q (q (w 0x243c3b68b530d0e 0x2d4435a86bb0d72 0x239c44a88db16b6 0x1aee0ce8b591046) (w 0x5325a5c6bf1695 0x1a1c3d54b51824a 0x12ea32cc65916b3 0x1aec59c4b5d81de)) (q (w 0x2d8e28684b68d77 0x26f2599c50d1665 0x10fc2fd49bd8a16 0x24b447f84b896cb) (w 0x15a43b5876912aa 0x2da6319830096cf 0x221c25d8ab70b31 0x2ade1c1837f070a)))) (q (q (q (w 0x1bc0348b4d0d15 0x2ccc39f8b251696 0x2d2e23b84710d7e 0x2d4a5b5c6630ce1) (w 0x9f44824b539666 0x19cc0c484cb1652 0x24163218535023e 0x2db625281970432)) (q (w 0x47c0c48b1505f5 0x8645b68b6f8a6a 0x47c5944b6d832e 0x2db4594c7d70a6a) (w 0x2db610c8197034e 0x1aca482c90516dd 0x40409786b3800e 0x5441148b61004a))) (q (q (w 0x1ba435f870b02a6 0x2dc608f84c696df 0x2dd62528b738a6a 0x2dde375875f0a29) (w 0x27ba5bccb750d75 0x16e25bdc4e50cb6 0x152433e4b7d840a 0x434090837c96ff)) (q (w 0x8642408b289703 0x13bc5a7840e9653 0x189c312843108a6 0x2cfc5a0856f0ada) (w 0x2ca40d987d6969f 0x1c2c5b68b4f0902 0x1ebc37487ad0ee2 0x21fc32b87ab0f2e))))) (q (q (q (q (w 0xd7c4334b29917e 0x1ebc3908b6d1652 0x2ca635d8b790cae 0x14e45a7c123123d) (w 0x25925bcc4e109ce 0x2dd44634b838a62 0x2b0a35dcb290d76 0xd3435d4ac38b0a)) (q (w 0x2c2e58586768d77 0x18b417f4b298c3e 0x197c287899496eb 0x19f433d85670c0e) (w 0x51c1124b859646 0x70c0e281c10606 0x19da5c3c6e90e16 0x178c2ef861f0ac6))) (q (q (w 0xe4c1f84b898bba 0x80c37f4b8b80f6 0x87c182830101ee 0x244066421f96c2) (w 0x142c25c46ff814e 0x2e3e2f6861e971b 0x12fc1cc839b13a5 0x15ba5c8c12f0972)) (q (w 0x197c5134b9388ee 0x29de0348a76944f 0x1c2c0e181c505fd 0x177c30f4b958f5e) (w 0x2e545aa8b978bba 0x1eac3cb87af0d7e 0x195c3d687711666 0x71c2ca8818972b)))) (q (q (q (w 0x178c33c41c18382 0x186c30e81c116aa 0x1ebc35f8b33172a 0x1e8c49687a51206) (w 0x70632b87ad0ee2 0x255415b82191686 0x26f20e3c6570f4a 0x217c25b859306de)) (q (w 0xdfc1c28887156e 0xad40e381c10706 0x1e9448189550d76 0xd340ce8b390cae) (w 0x20660978b1a838f 0x28420e3cb6d038d 0x54c2b7838f01de 0x26f603d847b07e2))) (q (q (w 0x14e42638a7b09c9 0x12942b7856d0a16 0x29ee300861e9423 0x24b42a48a8516fd) (w 0x195c3d687710f46 0x71e1a686bb038e 0x2c7c33c8b2111c5 0x243c4e4892d05fe)) (q (w 0x1ad432f82d71206 0x2d4c5aa86f30d6e 0x208c15682a51666 0x1ade46d889511ce) (w 0x1c2c35f812b043d 0xab415286b70eea 0x67444a88e71046 0xd0c0d989048d6f)))))) (q (q (q (q (q (w 0x2a16496891e920b 0x2ade3ba87690e16 0x12944824b1b8ad6 0x1f8446386b71172) (w 0x1aec15a8873056e 0x2e420e3c1c70432 0x87c2b08545028a 0x2cbc15682a5170a)) (q (w 0x1afc38588dd1132 0x1eb43b887a512aa 0x24b43d587971712 0x195c3d78b870f46) (w 0x70445d421f9176 0x7060e38899043e 0x1ba45a08b4b143d 0x114c2b6421f967e))) (q (q (w 0x2cfc592840f0c4a 0x1eb43b8821e8d6f 0x1eac3cb87af1132 0x7040e3819d0cae) (w 0x23920e0c1c71176 0x87e1dd83d31276 0x1aee3268b1f11c9 0x48c2b48a830299)) (q (w 0x87c27084e70a72 0x22ac35d8a110c36 0x1afc46e819d137a 0x28b43d189c90f5e) (w 0x129432b87ad0ee2 0x10f401a83b6843f 0x1aee08f81890996 0x195c3d68771143d)))) (q (q (q (w 0x24ee2528b70920b 0x87a4dec50b16e1 0x18d210fc1c1038e 0x2d843494a1185ae) (w 0x2dbc35b806f00d2 0x12c438582e30a7a 0x1eac3cb86e91682 0x15bc23b85690f5e)) (q (w 0x67432b87ad0ee2 0x71c44c81c1043e 0x7060e084a5137a 0x232210fc649098d) (w 0x71c47781c70382 0x71e14286788383 0x14f61c1837f096d 0x71a35bc2850cf9))) (q (q (w 0x13824dec28116ea 0xbfa541c64d07a6 0x17842ca4b2185ae 0x179c14c833a965f) (w 0x18c42dc433b8396 0x2d0614083049673 0x16e2080c6b30201 0x3dc0a946b38096)) (q (w 0x1e043d54b4380de 0x12fc1cc89d28f03 0x16d25a5c53d0972 0x2d562268b5388a6) (w 0x1eba359c0490d65 0x19540a88b6d8d7e 0x2dc62c2859296df 0x14525c3c16b0325))))) (q (q (q (q (w 0x1bd4345876101e2 0x177c33b4b898e7e 0x197c33d4b918bc6 0x2e661a082fc972b) (w 0x195a5cdc4310b25 0xf4c2df4b9d96da 0x2e862c286b2973f 0x19da5d1c4a50995)) (q (w 0x2e962a2856d0896 0xe1a597c5dd165d 0xa0c5c34ba78076 0x2ea6141818e970f) (w 0x1d1a112c0250449 0x2eae0078019002a 0x2eb60ed806f0451 0x2ebe3d7872106bd))) (q (q (w 0x5325d8c1210ecd 0x19641134bb3973a 0x195c5ac8228976b 0xd0c413833e96b3) (w 0x129408f84ca976f 0x2eee07781849773 0x138a5d3c1c9174d 0x14e42714bbd8246)) (q (w 0x195a5e0c123177f 0x19242724bc38f5e 0x2f1e1dd8bbe978b 0x197c33c4bc98246) (w 0x19543c487aa9797 0x2a2e03a8a8a979b 0x28ea5e7c0190711 0x1cac39f4a3b8a16)))) (q (q (q (w 0x5425e9c3cb17a3 0x543b94bd591f2 0x2f5e4628019001e 0xfc25ecc1b30195) (w 0xd6a4ffc56d13fe 0x296c5864bdb8e42 0x24d649a82dd021a 0x19ea4a6c94d06b5)) (q (w 0x126c25b4b0d8f86 0x2f7e167888c97bb 0x2a125f0c6630ce5 0x2f8e38b8a85921e) (w 0x1c2c5374be586be 0x2fa62528a8297cf 0x138a5f5c72f0791 0x15625f6c1230776))) (q (q (w 0xf4c2004bef8822 0x132421c83b697e3 0x2c0868bf3898e 0x2fde224856897eb) (w 0x1394270805f027d 0x2d345a1868a97f3 0x1c2c3c54a7794ee 0x14ec3864bfb85fe)) (q (w 0x14ec39f4bfd8a8a 0x126c5b14bff8a8a 0x298e4968a6296c7 0xbd2600c7c30cf9) (w 0xf2a601c1cd0392 0x23e42b64c058e52 0x13ac32285c4980f 0x302e48185929813))))))) (q (q (q (q (q (q (w 0x2f3a606c3411805 0xc025e7c3cd07aa 0x164a607c717121e 0x4341c44c11884e) (w 0x15ae526856a9827 0xffa526c3d309c5 0x108a60ac9af0772 0xe341c481cd1446)) (q (w 0x16fc14c8214982f 0xd3417d4c198b8a 0x307622d84009837 0x307e200803107f1) (w 0x1322525c2051495 0x255c25c4c21821a 0x267417b4c238ad2 0x309602883fa933b))) (q (q (w 0xfea613c4ad0715 0x2ac0c44c298772 0x30b639783ca9857 0x11b41f5844d0ad9) (w 0xa9e153835e985f 0x21ea5a9c3bf16a5 0xeec2704c318a7a 0x30d621d83b69867)) (q (w 0xf225aacb550ad9 0x2fdc2b74c37809a 0x30e6095819497ef 0xc0a61dc20705fd) (w 0x1a4440c8c3d8412 0x16d261fc6f10dde 0x2d54620c44b088e 0x310e1dd83ea96ab)))) (q (q (q (w 0xe041bf83eb10ed 0x151e2a3856c988b 0x14f2623c26b03c1 0x3dc25f453d92d2) (w 0x11841f14c498736 0x39c0b945bd8b7a 0x31363b887ac9897 0x313e0d3847d0ad9)) (q (w 0x15fa628c11105ed 0x4540b34c53890a 0x284a62bc09518ab 0x15c44dc4a138cfe) (w 0x26e629384cc8ae3 0x19f262cc7970c3d 0x1e5c3124c5b8f82 0x2b8e0298ae298bb))) (q (q (w 0x13521a2c3450cf9 0x317e2b48769121a 0x164a630c7891585 0x11ec4a04c638bda) (w 0x319604681669283 0x43c0c44c67821e 0x31ae044838a98d3 0x31b630183bf0b69)) (q (w 0x24b4637c5491355 0x31ce2b7876918e3 0x168e01d85a303f1 0x31d60b0805102cd) (w 0x7e263bc46b07f9 0x31342b34a5b94b6 0x43c3a24c798c9e 0x1d3c62d4c7b8206))))) (q (q (q (q (w 0x139a478c8f10c02 0x11543874c5b894a 0x24b44868607077a 0x11562f68c58877b) (w 0x1312387c94f0b71 0xe94262494f894a 0x31f603b8af098b3 0x1652510ca210975)) (q (w 0x30942744c7f8b0a 0x130c2928015090a 0x12e2612c3d50a32 0x135a640c4ef09ea) (w 0x1b0c0b544d78262 0x2f4157818f0de2 0x5443e7885f06be 0x202c0cb81b5036e))) (q (q (w 0xabe56c84d6817b 0x193a361c3830702 0x25a425b4c838f02 0xe0c07c896a92d3) (w 0x19fc44c4c8586fe 0x243c3d14c878af6 0xc04645c6531913 0x642647c2d1191b)) (q (w 0xb441744c918a92 0x131401c84c69927 0x1c1c3c485b8992b 0x28ae515814c992f) (w 0xbf417b82dd174d 0x326e0d4814c9933 0x32761bf838107d9 0xe042a8892109b5)))) (q (q (q (w 0x38c1be44db8706 0x328664a84c7193f 0x328e1bf8381148d 0x1e8a64fc117193d) (w 0x131a3abc6530eae 0x6845184ca5993e 0x29c2a487cf194f 0x6bc0b7818906fa)) (q (w 0x25543b884bb01de 0x21ec32987a50f5a 0xdfc1c18347194a 0x32a644c84fd0a0a) (w 0x32ae1bf838312d5 0x321a656c79d1601 0x22546548883037a 0x21fa654c50309fa))) (q (q (w 0x6dc6434caf8d86 0x4741d384cc9963 0x13f42818cb09967 0x1b340958c909963) (w 0x6740b486530f5e 0x32a43f68cb11106 0xb5c59d4c91912a 0x1fb4642888d1953)) (q (w 0x1f3c0538189035a 0x99415482b90656 0xdf40d1835f06b6 0x255425d80ef02de) (w 0x1ebc3d287210e16 0x202c1c1887b0ca6 0x328427e837f111e 0x164a658c4fd0a0a)))))) (q (q (q (q (q (w 0xdfc65ac6510f02 0xe044984cb7870a 0x124462249318706 0x6d42bc4cb988d6) (w 0xae43e78cb91977 0x194c3d68a2d12ea 0x32c444184fd0a06 0x1f3c65c8578997b)) (q (w 0x1eb45168197033e 0x32f427e85030ca6 0x217c44a8cb11106 0x48c6474c919922) (w 0x1e8c48689309963 0x32fe43f8653197b 0x330618681ed05f9 0x1d5e1c183810ead))) (q (q (w 0x26406381750195 0x15b423580bf0f9e 0xa8432987ad0ee2 0x5a436681930162) (w 0x2fe0d1872106be 0x92c18e82d71959 0x20b415980b30d4e 0x64c1328283017e)) (q (w 0x1c84366835b06be 0x223c40583830812 0x68c0b483850006 0x220c001c5491786) (w 0xc7450840bf90be 0x32920bac3850706 0x1e143d14283894a 0x1934204c88b0ca6)))) (q (q (q (w 0x1e161c283810d4f 0x2472508c5571535 0xdf400780ad815a 0x1941f64a9b9122) (w 0x2a6c073815f1787 0xdfc1c08b791422 0x1c2c4968a2d10ee 0x194c3d787a30f5a)) (q (w 0x21f25bcc1b10f0a 0x29c3e78ca5833e 0x12b41c581b1123a 0x25aa5bcc80d16f2) (w 0xe0c5bc8cc381de 0xa0e141887b06fe 0x2de62ab84850af1 0x2de41be810f1535))) (q (q (w 0x33163268b9e9537 0xacc663c19f12e9 0x26c41687cf1993 0x38c073815f013e) (w 0x221a141c2831536 0x6c41414a9b996e 0x136e09c84da8507 0x2f0e1bf83811785)) (q (w 0xa0c665c93110fd 0x2b64648885f017e 0x2b6611585c08507 0x333600c800f06f9) (w 0x21ec29ec50b0a79 0x14f4294887a999f 0x2fe05f82830a7b 0xa0e32a87810b31))))) (q (q (q (q (w 0xbf40e881f5110e 0xe141bf837d0682 0x242a3c0c30b193e 0x5823c0c78101d6) (w 0x21da668c0e7035e 0x11f45024cd39786 0x21dc29488830342 0x19404680950f9e)) (q (w 0x33441be81af02ce 0x333c64f850b06fe 0x1cdc5e14a05817e 0x6bc0af809510ee) (w 0x19342734bc386fa 0x14c44458bcf19a3 0x203450d8899040a 0x2c252882d1122))) (q (q (w 0x21dc42387af0e16 0x1eb45168065193a 0xe141bf834e99ab 0x21dc03c8c9c99af) (w 0x335c44384c9074a 0x33540af81b90f9e 0x1e943d68903145a 0x1954252882d108e)) (q (w 0x13241d8837d01ce 0x333c2528781193e 0x221c6418cd699ab 0x333c3c0884719aa) (w 0x2814187882d1922 0x9e40fb4781817e 0x1e063c08cbe940b 0x21fa66ac3470ce9)))) (q (q (q (w 0x327c65e8cd99342 0x32f604f8162993f 0xdf40d7809502cd 0x5840b380e719a6) (w 0x336e091830099a7 0x2df24afc64d12bd 0x2f0a5bec3850702 0x1624326864b095a)) (q (w 0x24c443f8b7d1116 0x18d4443865b19b6 0xb8441682d119ae 0x334c185830f108e) (w 0x1ebc38583850706 0x1e8c4e4890d1206 0x1e940d787ad145a 0x327c43d8b5d017e))) (q (q (w 0xdfc1c187a512aa 0xbf205fc6530f02 0x32723c0c1ed0612 0x222a498c07b0e6e) (w 0xea45be85ab0b96 0x24c43d188771392 0x7025aec82d0ca6 0x275c4418b5d055e)) (q (w 0x191c16e882d06fa 0xbf417d83090c86 0x2fc3f683830702 0xdfc14149d78686) (w 0x221c0e88283870a 0x2f0e1d284c896bb 0x19341e985cb1831 0x27245be888b0b12))))))))) (q (q (q (q (q (q (q (q (w 0x24c443f87a310ee 0x1e0441686c30ca6 0x1fb41a189d716ba 0xa0c4434931817e) (w 0x24c649888988507 0x2e044b5c96b10f5 0xdfc1c1893101de 0xabe157887e9263)) (q (w 0x275e25285351941 0x1b0c43f8c8510f6 0x1fb449888471132 0x7b41414931817e) (w 0xbdc17d831703a2 0x2fc07580e3069a 0x2232075c8991262 0xb4432987af0e16))) (q (q (w 0x1fb407588470507 0x129465740eb817e 0x2d761be8527192a 0xbdc17d81eb062d) (w 0x327416d8172993b 0x255425d80ef069a 0x321432988470f4a 0x1fb443d837f0706)) (q (w 0x2fc3f68c9116ba 0x3ac1be88991262 0x5d41328b3a81d7 0x25d45aec35b137a) (w 0x1e8c390870b125a 0x321432987af0f4a 0x217c0d4888f1016 0x275c43f4c918fda)))) (q (q (q (w 0x220c648887b0eae 0x2fc498889901d6 0xe0c32d879c817f 0x15244d440eb870a) (w 0x26a633181729263 0x1e0a4ebc4890afd 0x117c2734c918d3e 0x6f40b04c9d89ca)) (q (w 0x4ac55b8568993f 0x136c43f4ca18352 0x334e168888c995f 0x225266ec70b1255) (w 0x10e426440bf817e 0x303c1ad4cdf898e 0x338e159835e99c3 0x18d2672c2051435))) (q (q (w 0x66c1af4ce785a2 0x334a675c2b519d3 0x17c2724ced8e16 0x2a5c0b9405f89c2) (w 0x33be1ed84e2952f 0x318663087bf1355 0x644678c6cb0e11 0x30c2679c12b111a)) (q (w 0x12ea67ac50b0a6a 0x33de1bf838301f2 0x169a67cc1b102cd 0x1d5c44a4cfb874a) (w 0x33f639b8ca28eaf 0x1b225c1c4a51705 0x6742a481910d32 0x32363168c8c8d93))))) (q (q (q (q (w 0x22543f681690d91 0x26b2364c7ed0256 0x34062528cff8226 0x57a001c0031129) (w 0x6bc1bf83831986 0x4f467e88770112 0x340c680887a9a07 0xdbc0b14d0390be)) (q (w 0xb44656436f82be 0x2262656c3850706 0x21fc44a80031a06 0xe05f87570d92) (w 0x26a2364c6410ce1 0x19ea283c5070022 0x141c3384757927a 0x141e33f852f068e))) (q (q (w 0xd7a4d4c5f71535 0x2a6e447880b16ba 0x1c84385892d0336 0x194c3d787a50f46) (w 0x1a9c02f4b5d990a 0xe045ae887b094a 0x17a353c87f070a 0x1fb25aec6370c82)) (q (w 0x136c283885f0d4e 0x2fc44a80031106 0x18b43e0867a8d4f 0x66c0c88cf30d96) (w 0x217c35385390256 0x2fc0b487ed0a0e 0xc02283c0031106 0x19d2353c19119e2)))) (q (q (q (w 0x17b44d446cb95ee 0x14bc19083290ce6 0x140c2ab8173002a 0x16d2190c0111122) (w 0x1f3c30082b91322 0x19fc235848f10be 0x14bc00a857b0af2 0xe1444883810362)) (q (w 0x138c1ef888b07b6 0x1e1402f4329827a 0x141c19083290a0a 0x225405f84db10fe) (w 0x131a001c0031106 0xe8c1fd40bf8a52 0xc44c43218916 0x6dc1a081848007))) (q (q (w 0xf6e0cd835a8653 0x211a282c1850656 0x33dc28580ef0652 0xdfc1c18c310976) (w 0xe94266450790f6 0x2f24c8c1190f0b 0x4ac1ed82a702ea 0x141c42f81b50f9e)) (q (w 0x1c8435f86cd12aa 0x1444787af0f4a 0x12c40cb8003081a 0x20b45e68b7c800b) (w 0x12b407640bd9116 0x5d609d810505ba 0xa9e27489c50029 0x257a206c4a9098d)))))) (q (q (q (q (q (w 0x5466649a9894a 0x4f467749c59122 0xf5419082a695ef 0x2f2153c089027a) (w 0x32fa05ec5cb0ba2 0x17f2190c891054e 0xf42d68b7d84fa 0x1914254838b03ea)) (q (w 0xe9408c852715d2 0x16ba666c9910a4a 0x100a677cb7d017a 0x33ce2428cf1817a) (w 0x33bc31f851b0a11 0x4540fa803d0b56 0x5d4255855506fa 0xc8467989c50006))) (q (q (w 0x48c5754cef817a 0x41416e84af01da 0x16242d581f506fa 0xffc677887f07ca) (w 0x33cc00189c5017a 0x20341908ccd10f6 0xf942458cf087cb 0xdf40ba8cbe87cb)) (q (w 0xc1f283a902eb 0x12a45e143e58642 0xf9404a8174895f 0x217a0bac0030642) (w 0x1c844aa85070a0a 0x194c3d787a5000a 0x12c466784b10006 0xf962c485aa8643)))) (q (q (q (w 0x330c0ba83210fd9 0x1312190c37f0706 0x2e0415784a5184a 0x14161c188910702) (w 0x149432280bd1411 0x14142668bc31372 0x1fb4190887b074a 0x32ba0bac89102ea)) (q (w 0x1ea444c4321894a 0x15544e743218642 0x2fa4561888a8a0f 0x272428380150aae) (w 0x194443f88990f46 0xe8426184c10d86 0x4645c087ed0a0a 0xc44883810642))) (q (q (w 0x21ea190c175110e 0xe8607783211956 0xc041ac81ff1951 0xad4447880b060a) (w 0xc34091885f105a 0xb8c0b3815f0616 0x141643e87ce8987 0x6f40dd880b90be)) (q (w 0xb7460d488f832e 0x130c044809506fa 0x1c2c481859903a2 0x1ebc3d285f10e42) (w 0xe141bf8651196e 0x5d4443888f1132 0xd340c241758742 0x2264002c0050a5e))))) (q (q (q (q (w 0xe840ba87ed0caa 0x5d6001832110f6 0x1600180050ca9 0x21ec3d484a5055d) (w 0x161c18381000a 0x2262157c4a5017d 0x48c5424005800a 0x6ec2bc815f0a72)) (q (w 0x11ac23f80650f9e 0x30c462283ed0a16 0x1e8c3d68955145a 0xdfc1c0864f0f4a) (w 0x143f6817510ee 0xc8633f899a82eb 0x14f449f84a51995 0x5d432887a3121a))) (q (q (w 0x25aa002c0050fda 0xe0c00280ef023e 0xe0c661400586fe 0xd620bac87b06fe) (w 0x27121d0c7cf0572 0x134c43f85550aae 0xe8465c85790a72 0xe82261c3830702)) (q (w 0x61419584c30156 0x30c428581b10306 0x1c844aa890d145a 0x1e943d187ad0fda) (w 0xc3298c850f5e 0x140ba887b108e 0x25ae1a38898911f 0x217c0ba8003030a)))) (q (q (q (w 0x217c0db853d111e 0x34043f64175911e 0x134c43f8cd31132 0x1ebc3d1870b121a) (w 0xe0464385390ca6 0x130a269c5290706 0x6140c1832b087a 0x14a40018113099a)) (q (w 0x1e8c48687af0e42 0x217c32987ad145a 0x14423817509a6 0x5d444687ec82eb) (w 0x194c3d7870b05a2 0x202a002c005108e 0x140cb81b5036e 0xcac0758672800b))) (q (q (w 0xb44328880f0f46 0x130e04a83fa82eb 0x134e32683d30b8d 0x189229ec1311251) (w 0x17f2405c2b908fe 0xad41ac488f84f6 0x160028894939f 0x3002575c2b50c49)) (q (w 0x12b44af4b818e16 0x309608881609803 0x26824a5c94b0cf9 0x1c2c4944c458226) (w 0x32a605580cc990f 0x1c84385892d1535 0x194c3d787a50f46 0x32be32988949957))))))) (q (q (q (q (q (q (w 0x27b60a989ed0add 0xe9425285350989 0x226467e88771973 0x1444186c310fe) (w 0x142c5dd4cbf912a 0x32fc43d8c310976 0x65c0d4885f068e 0x2264001837f0706)) (q (w 0x220c32987a512aa 0x1f3a5ddc895000a 0x1e040d9882d1516 0x1e0454d885e8f03) (w 0x211c077834d030a 0x30c464284bb0a16 0xc1bf838310f6 0x1afc38587211132))) (q (q (w 0x24b43d289550f5e 0x2eec44a86530f46 0x3bc28589ec8f03 0xe9425284c9098a) (w 0x1afc3b88bbb0f02 0x2f443f87af0f5a 0x33f443b86c30ca6 0x1e0644a80051106)) (q (w 0x5d443d893b108d 0x17b41c180ef0976 0x2264361887f196e 0xdfc32987a512aa) (w 0x5d644a8781110e 0x5d444a86c319b1 0x211c1a68b568d87 0x5d4361887b190a)))) (q (q (q (w 0x74444c8cb70bda 0x194c3d289030b32 0x1e04443837f070a 0x1e944aa8cf5112a) (w 0x5d644a86531132 0xfea1e7c3cf0801 0x4f4271808908b6 0x4f409d837c8d87)) (q (w 0x3b41ea837c8f03 0x1fb4001878109ce 0x14d444c47cf82ea 0x2a2e044837c93db) (w 0x142c4f6896910f5 0x25a644a837f0706 0x27b60d781110309 0x17b41c2837f1815))) (q (q (w 0x2a6c3d28cae9537 0x25a44b586729537 0x225432887a301d6 0x57a075c89905a2) (w 0xb9404f8a9f19b6 0x328c25d887701de 0x3ac42f8d0110f6 0x28b466b8599105a)) (q (w 0x1c8438589551206 0x19443d787a50f5a 0xdfc1c182d11536 0x1fb40028883070a) (w 0x136c43f889902ea 0x65c65540eb912a 0xc1a68111030a 0x22644b481750fda))))) (q (q (q (q (w 0x25ae44a80eb108e 0x217a54dc1191341 0xc1a6896b13da 0x22644b481750fda) (w 0x3ae44380eb108e 0x1f3a443c3a5129d 0x18e432383a1014e 0x2a7c0e881830b56)) (q (w 0x2f4001832b05ce 0x1ebc34f872105a2 0x1e944aa84bb01de 0x221c43d837f0ca6) (w 0x144418cfd10ee 0x136c43f80eb112a 0x19c20c1c38312d2 0x196c1aa81830d06))) (q (q (w 0x226444a8005195a 0xd1c0c2418392d2 0x3bc0c1885f035e 0x194c3d289550976) (w 0x21ec001837f0706 0x21dc0ba87ed110e 0x2254002888319fa 0x136c43f80eb1132)) (q (w 0xd0c4f6418392d2 0x22640ba87ed0006 0x6b428243a192d2 0xd340888185032e) (w 0x60c42383a110be 0x22540ba87ed0006 0x1022001c9691132 0xc1d4878112be)))) (q (q (q (w 0x5d43f683850702 0x144418cfd10ee 0x136c43f80eb112a 0x22460e84e28007) (w 0x1e041be8bcf138a 0x224440683a90746 0x33f443b80eb017a 0x1fb444a80051106)) (q (w 0xc25584ad02ea 0x2a2a0c1c4db10fe 0x27141e683ff012a 0x12ac0c185a70bee) (w 0x2f40018645095a 0x21fc0758cfd10ee 0x5d43f6889909b6 0xe0028883112a))) (q (q (w 0x1392002c41517dd 0x28142d340bd8956 0x12ba075c6450b56 0x2240b24175820e) (w 0xdf60d881608307 0xe0633985ed0c4d 0x13121d0c4f90ab1 0x46417c44098a4e)) (q (w 0x7b408282f889b7 0x1e0604f81648a0b 0xfea3e7c27703ed 0x248c18147ed8122) (w 0x3c00c874c90bf 0x1d3243dc8b7002a 0x309a4b4c105022a 0x193427184e507be)))))) (q (q (q (q (q (w 0x40c087874c92d7 0x27b61498612938b 0x28160f682db05e9 0xf824bfc2bd12fd) (w 0x2a2e2e085c30c9a 0x2a7e21884ef081d 0x15b25abc03b03ed 0x2f825ddc3ef028e)) (q (w 0x1a4a5f0c25f067a 0x1de25f7c0f301f6 0x1ffc00780150032 0x146c25585069817) (w 0x121424580148a0f 0x309e4918300983b 0x30c6486890f0262 0x321601b802d0475))) (q (q (w 0x15b216ac2d505d1 0x2592651c47d0342 0x15044ee49658a4a 0xe4c2cc4cab8f86) (w 0x194c5b68152995b 0x1bf637e84d496db 0x54a657c1b306e5 0x322c17f4cb780ea)) (q (w 0x208c0e281c3197f 0x7162938a9a8387 0x19ba411c64905f1 0x2f0a661c52b0bf6) (w 0xcac3394ccb894a 0x2e7e2c48b9e999b 0x16da667c6f50945 0x280433c4aad955a)))) (q (q (q (w 0x336621d83b499af 0x281249ac4a91269 0x18d219ac309066a 0xe942654cef8936) (w 0x2a260ce8a8899e3 0x33ce220827d0bf5 0x19c25c9c50f1725 0x27c0af4cf58a6a)) (q (w 0x33f622d858099ef 0x189a28ac4290a29 0x286a681c4310852 0x322450d4d058e16) (w 0x3002684c6511a0f 0xec1da4c018276 0xf6430785be9a17 0x1b2e29586ca9a1b))) (q (q (w 0x161a687c4a50f51 0xe1439d4587870a 0x1cf61c2873c8e77 0x2df21c2c3850e81) (w 0x4644b447418882 0x2a7e2ee8a9e92d3 0x24d2282c30d0a09 0x66c61c4935802e)) (q (w 0x1e4620d879096fb 0x1e32137c00904dd 0x18dc449478d8bba 0xef62a783bc9127) (w 0x153e2e186390b8d 0x2fd2282c2dd0a09 0x22c13745c38952 0xef623783bc84df))))) (q (q (q (q (w 0x171e420809d0fc1 0x2fd6420808b112d 0x12da61cc1d91301 0x1b44e98bef168a) (w 0xfac1f6847308da 0x103a5a2c1c301f6 0xd3a688c50d0a1e 0x24944d2434f8b0a)) (q (w 0xd3a689c535023e 0x33cc0c4434f9906 0x1e9268ac6751907 0x341258bc655162e) (w 0x18642ca4d05840a 0x88c57f8d050f06 0xbaa57fc585040a 0x148c4d24d1783be))) (q (q (w 0x10ec33a4d198cc2 0x243c486885e9a37 0xbac64885989a3b 0x347e18d82fe9923) (w 0xa1450cca190b6d 0x34861e085b4850b 0x31425d5c8d91755 0x10dc2fd4c51861a)) (q (w 0x193c626856e9a47 0x349e2f785929a4b 0x131c609c1211825 0x1a1435880fc9a53) (w 0x45463240fd8386 0x4ec082816098cb 0x46452d84da9a57 0x296e0de816689b7)))) (q (q (q (w 0x4e4696c55113b9 0x34c6486892d1a5f 0x34d63278d338f46 0x120445382c70fa5) (w 0x6400d42c788f6 0x34de3ef8015001e 0x19ca67eccfd0af5 0xa243124d398a5e)) (q (w 0x240c3cc4d3b8502 0x19543d787a50d3e 0x99c3c6479981f2 0x128a69ec61f0c4a) (w 0x303c1ac44a389ea 0x20bc2e14c0f85a2 0x184271482f821a 0x1542714d3f80ba))) (q (q (w 0x17c44ca4d4180a2 0x70c2cc8595085e 0x19341e98ab09a87 0x1fb61d387ec9a8b) (w 0x30a600480851851 0x351e32e854b0ced 0x352609685510df9 0x1eb26a5cc8d0cf1)) (q (w 0x241a52cc65314b2 0x1224007490785a6 0x66c0a84d4d891e 0x15b421485689a9f) (w 0x354e34b87a49aa3 0x2e1255ac1c31569 0x70c3424b858386 0x1e0e180068d0b)))))))) (q (q (q (q (q (q (q (w 0x274a344c1c30d11 0x70c34949d38386 0x1a2e0e1868a8d27 0x1bc2348c1c30d21) (w 0x70c37946f18386 0x1bbe0e186ee8de7 0x92a347c1c30d1d 0x70c5a5424b8386)) (q (w 0x26560e189949697 0x29da59dc1c31675 0x70c5c44a778386 0x4060e181009713) (w 0x30fa40cc1c31031 0x70c16a4c3f8386 0x70e0e18bee85ab 0x225a5f7c7c318dd))) (q (q (w 0x279a6aac103021e 0x355e2a489cd0346 0x356634886db0415 0x356e28a86f50ec1) (w 0x5ac0c880470325 0x1d7c28a80f30386 0x112c20786eb0d8a 0x177c2b4856d1aa2)) (q (w 0x1c7c3b887170d8e 0x14562e58b9e808f 0x11a363c6910de1 0x197c6ab835b0006) (w 0x19f40d18b230cf6 0x3e44f340478a92 0x2e7e04c823a8e3f 0x355e455847d0fc5)))) (q (q (q (w 0x1f0a6aec1c3081d 0x11e0d1804717b6 0x2f6e2c286011559 0x357e0f186910da9) (w 0x1a2c37886c1170d 0x11ec4c746c18d22 0x358623d8624970f 0x6400780150ef5)) (q (w 0x1a4c2074d6391a2 0xc0c31885b69acb 0x1ebc3d1870b1392 0x10e621c8d1a9acf) (w 0xb4468dc1d905d5 0x35ae0de85809ad3 0x9ee13e827b0311 0x57a520c1cb1481))) (q (q (w 0x138a6b6c13d1a82 0x357a6b7c96b07c6 0x357e17382e9004a 0x181c33b84490c3d) (w 0x1eac3cb87a3125a 0x8441ef85c49ae3 0x34407e4d738c9a 0x35de1c88d649aeb)) (q (w 0x35e61d381170999 0xe9c266802d07f5 0x2b460fe8ad0805b 0x1e9434f89550d19) (w 0x2bc0c0468d8f5e 0x58438a809b01ce 0x1ffc5678c7502ce 0x105c12980ef01f2))))) (q (q (q (q (w 0x17942f5866e9af7 0x169c68585a89afb 0x342e2f485e5082e 0x35fe12e825906a5) (w 0x179c5178ad11545 0x7f42e04ad18bd2 0x142c33a88ec9b03 0x172c67d4d838bca)) (q (w 0x310a67dc5e90bca 0x3bc4c44d85871e 0x286c091821d02ba 0x361e03282d10602) (w 0x2ba26c4c1d90451 0x31d417b8c990c92 0x8c456c4ae98232 0x16fa118c5e90bce))) (q (q (w 0x168c56cc5c100c2 0xb742648ba70462 0xbf417b863d0c92 0x8c62f485e704a6) (w 0x1eba2d1cadf18a9 0x267254ec651153a 0x1954474499d8c7a 0xb441028cbe98ab)) (q (w 0x36360ec8baa9b17 0x59a6c7c10302c1 0xbaa6c8c16501c2 0x27c6168820513e2) (w 0x29ba6c9c1d90d19 0x7445594d95840a 0x28b411483f11b2f 0x19543d787ad0dd2)))) (q (q (q (w 0x5426ccc5e90bca 0x8141134d9b8332 0x19543d786e91b3b 0x368607c814e9b3f) (w 0x1c526d1c5490acd 0x36966c88165027a 0x16e4349860317d5 0x12ec317849d0b6e)) (q (w 0x2f5c6d28c0b00d2 0x108420e841712da 0x1e944aa80651122 0x16e632887a31392) (w 0x3bc6bd82fd10b1 0xe941d488b70b72 0x20fc2d885d707ce 0x16a42d688e9071e))) (q (q (w 0x88c11381d10042 0x81441f85e90bca 0xdac41f88d90542 0x31522dcc37106da) (w 0x16e62dc86870f56 0x35f2301c5490ced 0x35ee4768beb868e 0x369e36f890f19c9)) (q (w 0xc122dcc5b91af5 0x36726d4c123040a 0xa844cf883f00ca 0x1ebc3858da90dd2) (w 0x21626d4c83f0c9e 0x19440e087af1a0a 0x20fc2c58da91816 0x16e420b841d0842)))))) (q (q (q (q (q (w 0x10041dd8ac29b53 0x1f7c45384910baa 0x16c4032807500f6 0x2f342dc858b107e) (w 0x21640ec89f09b57 0x59c6d280ef022a 0x1946d587ff037a 0x367c2dc883f0542)) (q (w 0x20fc1508da911a2 0x105c20e842117ae 0xa846d58d9e93e3 0xeec63b4d9f907e) (w 0x17543008ac30c4a 0x8a4032807b114e 0x1ba44e48797071e 0x1e8c3d581d9069e))) (q (q (w 0x70432888590f5e 0x16c41508d9f1ac6 0x1074210883f0b16 0x2a7263bc5b9082e) (w 0xc2c42c820503b2 0xa844f88c770ffe 0x23b22dcc83f0b72 0xd961b683651afa)) (q (w 0x242a2dcc5b911d1 0x2edc6be49f18c7a 0x2ae263bc25911da 0x81432887af0e16) (w 0x16e641f88e90b72 0x1e8a55cc11714b5 0x180449bc651126e 0x358c240869a9b3f)))) (q (q (q (w 0xb2469b82a10cfe 0x180420b8421083a 0x23a44768d7b0b72 0x1a6e08c8a988b73) (w 0xb4411486fb05cd 0x34d446246fb83b2 0x23842f48cc51af7 0x369647485e70b72)) (q (w 0x34726d4c3bb0a9d 0x193446285410262 0x179c2a785bf03fa 0xb243ef4dab8bd2) (w 0x28bc1f7883f00ee 0x28bc1dd8daa945f 0xb1c3d187ad145a 0x9744108d630c9e))) (q (q (w 0x2384210841d082e 0x36ae47488a70b72 0x2f9e32a8be70f5d 0x16e4470854f03fa) (w 0x108460588e90bce 0x13626d6c417083a 0x2a2c1ef88c50262 0x15fc551853903fa)) (q (w 0x1f7c16481bf107e 0x28b4517846b08fe 0x1e8c3d686e9121a 0x107415086550f5e) (w 0x179c2dc88e10bd2 0xeec6d588e9114e 0x10846058da51b5a 0x29ba2bfc417083a))))) (q (q (q (q (w 0x20841634da583fa 0x365c1f642c784ba 0x365e2ec807b0452 0x11fc3ef82c9107e) (w 0x1ba42f485e50542 0x28b44538a2f0f5e 0x23a42bf86550f5a 0x105c20e84211816)) (q (w 0x15fc1e98d7a8aff 0x16e447088e90776 0x19346d285c88aff 0x1c2c6bd85e90bce) (w 0x16e447086550f5e 0x1ec6cc4d7b91d2 0x302c2bf8d7a9b33 0x15fe20b841d0842))) (q (q (w 0x34dc453847f145d 0x107420b82c90b9e 0x35ee2dc88e10842 0x17a42f28d97114d) (w 0x270c0e04d97907e 0x19fc3398d630a16 0x108420e84170bd6 0x36ae47689c38bca)) (q (w 0x3bc6d5811f116d 0x7440ec885905fa 0x107420b84211756 0x36be47988ec9b5b) (w 0x23126d8c5e50bd6 0xeec1e984b309ae 0x267428585c91542 0x3bc17e81f91382)))) (q (q (q (w 0x22dc52288591b56 0x36b454e81fd1b62 0x179c15085cb1756 0xdc41b6836b0bd2) (w 0x240c4aa87af0d3e 0x195c3d1890d0f4a 0x302c47485b911c2 0x20fc20b841d0842)) (q (w 0x53a259c57f04a6 0x14f442c499d8256 0x18f432682f5118a 0x7446cb83bb0b92) (w 0x2a8c03d81fd0452 0xa8441f84b3114e 0xdb41b585e90bce 0x28b43d786e90e16))) (q (q (w 0x16e447086570f5a 0x108460588e90afe 0x313a259c417083a 0x19fc4628d630a82) (w 0xeec2e488ed0c9a 0x8bc6bd8d37114e 0x1dc425982c90b9e 0x179c32b87ad145a)) (q (w 0x302c474857f0bd2 0x238420b841d0842 0x4c454044b38b72 0x193417a88c510b2) (w 0x16fc0fe822b0c7a 0x11fc51783bb0a9e 0x17a42f382c91a6e 0x1c2c259836d06d6))))))) (q (q (q (q (q (q (w 0x195c3d68a2d0f5e 0x23a42dc88e10afe 0x105c20e84211816 0x16a46c68858945f) (w 0x7f40e8891905ea 0x20fc03d82270452 0x195c3d786e9145e 0x17a42f285e70542)) (q (w 0x23a42bf836d06d6 0x105c20e84211816 0xdae25985b911c2 0x2434181863309ad) (w 0x194c3d787a30e16 0x16fc0fe83bb0262 0x17a466288c50b82 0x34c4462457f8bce))) (q (q (w 0x12cc1b588a7198a 0x16e447085e70bd2 0x169a1b5c8e91602 0x360a259c5e90bca) (w 0x3bc0b3837106d2 0x12cc1c784bb096e 0x33ec45b830f013e 0x28be2dc88e106d6)) (q (w 0x29162f285eb0cd9 0x7440ec85a911b1 0x2a762f485e50452 0x2a862d48b570b4d) (w 0x2d5e2f485e504a6 0x28bc4628499116d 0x17a42f38cc519f6 0x1e944aa85b911c2)))) (q (q (q (w 0x8ac2d4449998aa 0x11fc1f583bb0a9e 0x12cc1c78499114e 0x23842f485e50bce) (w 0x31543d68a2d0b72 0x108420e82c91a6e 0x4e4462422b882e 0xb4438583030c9a)) (q (w 0x1ebc3858a248933 0x7ec11f44b398aa 0x153c54580550012 0x10742f382530966) (w 0xc3c2dc88e10bd2 0x7ee171822b06d6 0x17a46628d2f1189 0x24b448681fb0bce))) (q (q (w 0x16e44708c550f46 0x361c1b68ae083f7 0xb440ec82e70656 0x6e454e8b571756) (w 0xa840fd883f059a 0x105c12c85eb04a6 0xdac2f28421083a 0x1ebc34f86e90e16)) (q (w 0xc020fdc2e318aa 0x6e46c3422b81a2 0x964129883f059a 0x1ebc385869f06d6) (w 0x5921b6c36518aa 0xdac168870b19b6 0xfb2259cc550f5e 0x128c1e5873f0722))))) (q (q (q (q (w 0x181c31a84d109ea 0x2f2c32f83010cf6 0x1c48b85870e5e 0x1e34586910d26) (w 0x12cc040808d0e29 0x172c4538007019e 0x7640e981d711b2 0x341c101836d0452)) (q (w 0x238444885db0542 0x24b438587a50b72 0xd943d68a2d0f46 0x20fc16681b905a2) (w 0x31543d786e903f6 0x1e1b5825904a6 0xfac077859105d5 0x172409183bb02ba))) (q (q (w 0x17a42f384990606 0xd96168869f0e16 0x26240778cdb02b9 0x4d426a436d85a2) (w 0x1bb446284a10a96 0x172436c864d0d12 0x296403383bb0416 0xdb40ef859107e2)) (q (w 0x179c304860706ca 0x238444885e90bb6 0x17bc23f869f0e16 0x19d42858d2480cf) (w 0x6f41b883691ac6 0xdac2f28067032e 0x28b43d1890d0f5e 0x8bc11a82190f5a)))) (q (q (q (w 0x23b431288e9046e 0x173c453847f0c4e 0x1e5c15082c91a6e 0x17345d58c550f56) (w 0x105c21081fb000e 0x1e2dc88e1083a 0x2314033cd3318a9 0xe241a085a283f7)) (q (w 0x7ec41081bd1a56 0xdac00388590616 0x4ec082815c846f 0x7d416683890372) (w 0x236468585ad0b9a 0xfac032838f0726 0x8dc46882c707de 0x96441082530962))) (q (q (w 0xc2c1dd85e90bca 0x28b41b5800710b2 0xf4c4538c550f5a 0x8de2dc88e103f6) (w 0x22dc4b48bb70461 0x1c42c830b046e 0x16e4470836b04b2 0x8c41ef81fa8463)) (q (w 0x21620fdc5b911c2 0x8c61b580070222 0x8c40ae836905f9 0x14c41f822303a2) (w 0x7f4117821500ba 0x1ba44f885c90b7e 0x315442c87af0616 0x17a412c85e7000e)))))) (q (q (q (q (q (w 0x16e4470836b0542 0x274c25b400783f6 0x22442ed85450abe 0xe4071838880a7) (w 0x6a40988be483f7 0x66c4ba422f8a82 0x8de1c98a3c8463 0x57a09ac13516bd)) (q (w 0x14a42be42c78222 0x1c0d1887086cb 0x23b41958d7c86d3 0x1ebc390835d06d7) (w 0xa8447486830c9e 0x2344003887106d2 0x1e8c3858a6286bb 0xdb632983698f5e))) (q (q (w 0x1c2c0988b6909ad 0xdc63d1890d0f5e 0xd641958d3911d9 0x17ac62a87af0e42) (w 0x21c41ae82a10bca 0x12942044007800e 0x149c2528c9486bb 0x17ac1958dae8933)) (q (w 0xb9425f44a18bca 0x9a413685948947 0xcb419786f28967 0x168e4a1835889a3) (w 0xbfa2dcc09b0801 0x1ebc38582051672 0x1bba4a1c7a31392 0x18f417a49698da6)))) (q (q (q (w 0x289603d822893e3 0x1f7a517c06107c5 0x15244a54a3d8132 0x582570c60114c7) (w 0x17bc4ca4b398226 0x272458f4b578be2 0x1ed649187b496bf 0x34823acc7591551)) (q (w 0x1d643de862f0f0e 0xf061e086011552 0x2b523acc08102c9 0x7641734923871e) (w 0x2da61c984ba95ab 0x20625dbc5290999 0x311c2c94be580e2 0x182c33b4c0b8b32))) (q (q (w 0x3e41764c478a8a 0xe6c2cc4c4f83b2 0x36c3454c5583b6 0x3e452e873f029a) (w 0x22442ed8b431666 0x1dc43d7869f0d7e 0x3e458b40db8f5a 0x341e1a68d38962f)) (q (w 0x341a685c19b0ffd 0xd7a683c5e50bd6 0x195c3d787211a16 0x20fc15a8d2191d2) (w 0x2fae33f8bea9a5f 0x15e2699c2e30629 0x36644534d7b8922 0x33ee4748cfb1afb))))) (q (q (q (q (w 0x25b46c1c1490451 0x16a4462838f03a2 0x179c2e58cc50b4e 0x25b647485e90bca) (w 0x195c3d786e91afa 0x33ee67d88b711d2 0x189253bca770e7d 0x36362248d7d8c0e)) (q (w 0x23b26cbc07b07e1 0x34bc4388beb97d6 0x341c42c4d2f91a2 0x23a459e87fe9b33) (w 0x159c28586729b57 0x36b62f285eb0c2e 0x12dc25c85911b05 0x189433b85650c56))) (q (q (w 0x1ebc3748dad1b07 0x1e8c49687a512aa 0x1eac3cb87ad0ee2 0x1ffc1a388e90cae) (w 0x26526d6cdab10e2 0x7043048859120e 0x14ec2a285410c4a 0x17c42f78dad0ac6)) (q (w 0x1a7c44885db0b16 0x195c3d587970f5e 0xe7a483c8e90ffe 0x197425b84b901ee) (w 0x11c430b86770c56 0x176c2b3847b08ee 0x23826d6c7ff1122 0x189467dccfb0c02)))) (q (q (q (w 0x19cc2858dad0ac6 0x17ac1a3890711b2 0x24b43d289550bca 0x1e5c3d687710f46) (w 0x23a43ff86570f56 0x29da2b1cdab10e2 0x22442ed856d08e2 0x1dc459987af0d7e)) (q (w 0x23a43ff86570f5a 0x313c42c49078bde 0x162c48385410382 0x1ffc32b87af0d3e) (w 0xd1c3394c4f91d2 0x17ac2b48daf8a16 0xd1c5984db18bca 0x10c1114db38bd6))) (q (q (w 0xe7c13580530452 0x36cc23d84770f1a 0x2d0c6278db10a8a 0x22442ed85631666) (w 0x25543d786e90d7e 0x1e5c3d687710f4a 0x23b43ff86570f56 0x14e6d5887111d2)) (q (w 0x360c30486171709 0x1ebc37488910bb6 0x1e8c49687a512aa 0x1eac3cb87ad0ee2) (w 0x14c13688e90cae 0x3e46c9439f8ffe 0x15842a081c110b2 0x23a43ff8657073e)))))))))) (q (q (w 0x1a406d439f8b16 0x216407c81d902a6 0x241c2a285410382 0x1afc2c585ef073e) (w 0x23a43ff86570f5e 0x189467d8b3080d3 0x14ec2a2878d08ee 0x2364339850b1b5a)) (q (w 0x14c195826d00d2 0x255444885e50bd6 0x1dc43d1892d0f4a 0x195c3d587970f5a) (w 0x14e47488ed0ffe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,15034212557),(3,1925297),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(22,8117526773515532419205),(35,53330676514869),(41,71030000203503563119657001),(44,6494006103054195196039),(47,1108007568553951367),(51,1925207),(86,66498963782546636447826053),(94,1108007568822427798),(95,123709354033300),(111,124824616366432827151122451),(117,70126147096801536703266948),(126,19949194593122984313012228),(128,25389877416323669033009156),(154,20804460563),(186,1031441426146336915),(193,7416419867933875028103),(224,8412530502476195242009),(225,15089819494550180372486),(226,9335065929424987136153),(227,210014908588079),(240,10773132750418941878276),(241,10773348923201055662084),(242,10773348927599370608644),(251,810742502202318980),(252,1026915284316102788),(253,7342691439533838475398),(261,10847144907794660253702),(266,95668787273862),(267,126455515504774),(271,120960574709908),(274,10920657160112907026437),(277,170427657920531),(279,436896996973215769),(280,66524815949849),(283,99135643833548586854195225),(293,1769972931565568044),(311,69823878703367138647023751),(317,1067474069577007252),(321,8120606745),(322,13209264929288661360678),(325,15680227885003563122702),(339,70730610069669692843434119),(343,123709488275604),(355,815239503753166984),(362,51177427936563469212387987540404125700),(368,12081062043),(399,15385134029617613914138),(400,9335178524913699397813),(403,1053947328648847525),(404,8302025731202339782804),(410,1031430430090764457),(411,9335106449725394895010),(413,1139542110049312935),(414,1139539361270186146),(415,869298644079460514),(418,115461492611737123309273182),(421,9445872477612233072813),(423,4464575992129231691817),(430,1139534415213011140),(432,544971293066657824),(434,9445746397715535364256),(436,25300811814),(437,17181794365),(438,8120942630),(439,9482495732737499103368),(440,207263780880409),(444,77378373754333815083688096),(446,1013411081497002132),(448,111230510583068046844887088),(450,216060880781411),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(462,11953868503918762827780),(464,123160269398222),(473,1026937276964864197),(474,954875284611965060),(475,1026932878649892996),(476,1026937276964839556),(478,227054990254153),(480,549495785696976969),(484,12027664488512367419398),(485,12027736550504854511622),(487,8560329696078257004680),(493,175926223011865),(496,963883583378350214),(497,1035941177416278150),(498,1044962122512498852),(516,1139534415078768836),(518,120960574455955),(519,15053020595190753755202),(521,923326993851793540),(524,932334193106534532),(527,986377388634980484),(529,119860593524899),(540,1153060606586691772),(554,233662126604368),(555,129661352860747545828704270),(588,1139534415213011077),(592,15772327997),(593,102762089250996398223433765),(599,1031441426146295955),(601,1603336999258267693),(609,7674750867053080682629),(616,15089914069593136472110),(617,8781695141207319584934),(619,1540278906820018201),(621,564565040003244952883033219204),(625,122060220711062),(628,1013428127551529110),(642,1031423831812808851),(643,1139534415481462938),(650,9076870067985376272585),(670,170430141210649),(675,1585320400517718048),(679,1071984270166769830),(693,13614134027244725207072),(696,9335178524913900683425),(703,74357608920976458366525465),(707,222108194734179),(721,169878909059120),(732,8560226109437932413073),(734,1076488417469587590),(737,1026937826452086931),(739,905298849701363728),(762,1639370194458083372),(765,130307430383788),(766,138554371571884),(769,210014909087841),(776,16040902862),(777,16040706222),(778,131407076245678),(794,1878068121400131634),(812,2433145),(818,9076816018191838306482),(834,1751936540138848260),(835,3481897),(836,1769950938648330244),(837,1787965337157812228),(838,13909259409475521249300),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,7748447747163028619411),(843,15385071001765033975876),(844,3448953),(845,64382716314358483374047385),(846,25692699239112873404039188),(847,3547445),(848,227052506890262),(850,3350793),(851,423365854911217686),(853,3481873),(854,3514641),(855,15237560077027937501210),(857,1612345298024325127),(859,210013029539887),(860,3449113),(861,564567156693471051244407005344),(862,3514649),(863,3547417),(864,3189150858733708117910822758813858586238697476),(865,64987400661665223802036359),(866,3350811),(867,262463237744553761983627837444),(868,1153060607593439420),(869,9445872500153832145056),(870,3547423),(872,3219749),(873,3252517),(875,3350821),(878,3350823),(881,2892073),(882,454899300049428518),(884,3547433),(885,14352044320389790793794),(886,14499618272979467206722),(887,1783483730447679532),(888,1819512527466643500),(889,1842030525603495980),(890,14794766178158820032578),(893,3726512548007251353608),(894,14094852763866106617878),(895,7674750854956036792453),(896,29319919505397767626555414),(898,3449143),(901,3547447),(902,14942340130748496445506),(903,1544791303614152742),(905,3350845),(906,129202415255684),(911,25692072013785570260287513),(912,3547457),(913,1130533264211607716),(915,3252549),(917,3252551),(918,3318087),(921,486428896494166033),(922,3481929),(923,2695289),(925,218259904036963),(926,224307217989731),(927,14610298737421724516418),(928,16913375373),(929,3318109),(930,756685010740740136),(931,1026900988382969956),(932,900800198816596040),(934,954843394345042004),(935,3514711),(936,30528992889958886600376340),(937,7933005284632488460420),(939,8188272734),(940,6789122479188201316487),(942,3210102802481169088534),(945,864771401797632064),(947,138548264091780),(952,3514721),(953,963850593599782998),(955,1035908187637710950),(956,684627416702812184),(957,1008886589873487968),(958,810728206269186100),(959,103366442524819),(960,7416419872882147139734),(962,1031445275242733716),(963,3449191),(964,3481959),(966,32946918338680239438708780),(968,113811198795911),(970,207265190248496),(971,3481969),(972,36573990994972748963717145),(973,3023129),(974,1860053722890649650),(975,15385039458423552778281),(976,76472860084835697019748486),(979,14362534021),(980,1139534415078768788),(984,119860593524856),(985,20804460594),(986,1725066680080195606),(987,15386444595800473632788),(988,9445872513899271258316),(995,9445872501804106424468),(999,810740302977540228),(1000,9445872501804441968788),(1014,7859249834636969386117),(1015,544968543817842708),(1029,1657385140911349777),(1031,66524480446484),(1036,1787965337627713540),(1041,950360688592978068),(1047,7859213796492960931987),(1060,66524816048160),(1071,12618969113984703447062),(1072,7859069664260307075112),(1084,126455917699124),(1085,981901280825409620),(1086,66524815818769),(1088,7859263343234412232836),(1090,633901773896644841369205645522),(1091,1031445275377049801),(1092,66527701893168),(1094,20804157465),(1095,138554371571901),(1097,1720513061868585126),(1099,80273342496888),(1101,12986944727637813633049),(1144,463922444504809545),(1145,1139548160517644476),(1146,1139548160517644349),(1147,29058547750),(1148,2892057),(1149,846777897163497605),(1150,1540282755446382614),(1151,25636356179),(1152,6493974569610130817105),(1153,3416421),(1154,66526963695648),(1156,1387155418501259289),(1157,106115020243097),(1158,3383639),(1159,3383607),(1160,2547993),(1161,238708374114582548),(1162,382835107532316694),(1163,421967749281312230811522458248172875595780),(1164,1071984270166614182),(1165,25636585575),(1166,8117549265121833009292),(1167,210027525423126),(1168,23019110422),(1169,117107921231941),(1170,138003474981012),(1171,9445872506202152935572),(1172,20804182038),(1173,20804460597),(1174,3383679),(1175,6936791021115222950025),(1176,436893148682518560),(1177,712789),(1178,7859218300092588294291),(1179,8121073758),(1180,833265441161150488),(1181,120960709206197),(1182,3137657),(1183,990909030104211609),(1184,544988887534608416),(1185,207264854622249),(1186,833250051756654632),(1187,1031445275242299525),(1188,3137889),(1189,495449291633590304),(1190,549490835948273696),(1191,120960709206212),(1192,2548021),(1193,1603336998251692068),(1194,3416405),(1195,2892117),(1196,8707894651363880632489),(1197,74357498236005668642955430),(1198,1445708813008764960),(1199,1040449725517078678),(1200,833231906056503320),(1201,549492487162036256),(1202,1013427028241260745),(1203,2531449),(1204,1319612968828518444),(1205,8523395679379461947524),(1206,49186202782296262008983063348669325337),(1207,999917328266346631),(1208,3137857),(1209,2629753),(1210,66524815949856),(1211,495447640419729440),(1212,2629943),(1213,292761466791313440),(1214,1112492474403037332),(1215,8633945523490613698722),(1216,66524010545172),(1217,66524010323973),(1218,170427658133519),(1219,117111747322004),(1220,169328347742228),(1221,1139548157295566941),(1222,6198795141428650868776),(1223,60479448416304),(1224,8449599694788474871961),(1225,25636487219),(1226,262470492037476332793191841836),(1227,10920927384338698674214),(1228,959370087072440467),(1229,9445872513898734166197),(1230,153933305774088),(1231,869295893421146248),(1232,120960709206164),(1233,42540427894171886084087061399695802528),(1234,1153060609606779061),(1235,633901773306272447823716139170),(1236,1040449725718405270),(1237,25636429918),(1238,139102516822164),(1239,1044947826982305928),(1240,16040648878),(1241,3416373),(1242,7895931627206777421888),(1243,88520954478656),(1244,1139534415078654100),(1245,1044936279962443912),(1246,210027525054511),(1247,3449209),(1248,564567155771016743521914978452),(1249,2865990162817206306885582436489038424015314964),(1250,954847243642388564),(1251,1013394038865428616),(1252,3383655),(1253,25636356187),(1254,25636356147),(1255,175926223011881),(1256,1531270607113969684),(1257,262468981064678267941168398340),(1258,66527366348848),(1259,9445746397715132317841),(1260,1126021967399051411),(1261,25637544030),(1262,1720563080452825110),(1263,106115020038280),(1264,9445872482560236716185),(1265,1040445326731427912),(1266,292766964483670048),(1267,2398346974700297781268),(1268,292766964684947476),(1269,7416311777694326096017),(1270,16040706225),(1271,25637412986),(1272,1112492474403037348),(1273,828750302635163781),(1274,8560320698775009566884),(1275,1540284404713799750),(1276,1477288985042165830),(1277,175928370536496),(1278,3449161),(1279,29319919473868721810046984),(1280,3137847),(1281,1477234008990973960),(1282,8449455565305607004329),(1283,95668719894569),(1284,76170960756909156876255428),(1285,76171071437359852419358856),(1286,169328817643556),(1287,3449129),(1288,8302025743298712887456),(1289,626465669077027716290032435348),(1290,9335097462319832735940),(1291,9335097462319832735908),(1292,1612459098283761702),(1293,20804182054),(1294,7674768860557446594696),(1295,193520556703776),(1296,107606942218116409841975316),(1297,9335160511064878760114),(1298,10920801280799883427865),(1299,25636380731),(1300,8412616123095850721344),(1301,27808430103891370167156756),(1302,3514697),(1303,1035941177416278183),(1304,1585320401456857105),(1305,1441205211434975257),(1306,12544240884268099321929),(1307,9445602263833211363488),(1308,12101519022649973981192),(1309,193528878342176),(1310,1058438831433392144),(1311,8412616116498780954676),(1312,8634116660276118233255),(1313,1477234008990990344),(1314,140754468823260),(1315,1477234008990990404),(1316,1603349094557589572),(1317,3800322039550977507350),(1318,1040453574143320214),(1319,12101519022650443767878),(1320,1130506872711053460),(1321,77380587498732848476881044),(1322,12101519029247849078854),(1323,139102516314259),(1324,544979540276461636),(1325,8301904129062719357064),(1326,11363577184513824161817),(1327,46732801212441),(1328,25636487251),(1329,60479649742880),(1330,53332018634777),(1331,109960827248721),(1332,8117414157133011886213),(1333,193520556703769),(1334,9335097462319832473764),(1335,20804059161),(1336,21542256665),(1337,27808430103891370167140360),(1338,12544222866021097775172),(1339,46525130010744942251767831227258896409),(1340,1445673074249875464),(1341,202317388111952),(1342,20805115926),(1343,188572754436118),(1344,170427859386390),(1345,1040453574143393993),(1346,27716730902),(1347,8560320698775009263749),(1348,1585320401323089945),(1349,589329584920792348176835461254),(1350,554659404659050867546205044872),(1351,936832844864536709),(1352,117661972824128),(1353,93698540142612949106049062),(1354,1108007568553975958),(1355,9076816017641746686098),(1356,7416419872882147139732),(1357,990910129817165977),(1358,89469181666061456247169032),(1359,15053034108739421585474),(1360,71335183677961894102401192),(1361,10920801280799883444249),(1362,5192923331761166971029948466634930),(1363,130307430383781),(1364,210014909030494),(1365,69521647248471179008475272),(1366,495452590437023782),(1367,9076811512392852299974),(1368,1108009218089869510),(1369,1062975421308764229),(1370,33551491928950896100589612),(1371,23690199062),(1372,68009936535594184767242373),(1373,8117414164280978440340),(1374,1032498819066746063026261762116),(1375,226506777952304),(1376,6789217068524942598277),(1377,196819494412358),(1378,202317388111920),(1379,77379554490089513994952849),(1380,1612356293946564678),(1381,9445872500153832251552),(1382,1153045214363574432),(1383,905324690909896837),(1384,54504352029561763926567122731656355865),(1385,828750302635278469),(1386,11363649245956354228265),(1387,846777897163456665),(1388,9076870068535266394247),(1389,544987237797502998),(1390,936859236700323909),(1391,846777897163235461),(1392,56631359045664),(1393,9076843046387410083975),(1394,1135032463845400645),(1395,544979540276461576),(1396,7859159753297432412313),(1397,1657385141381111849),(1398,1022420481855627428),(1399,1477288985042165768),(1400,1477220814515478536),(1401,8781690634858913120422),(1402,968391031027835033),(1403,999917328669024391),(1404,1013430327111630998),(1405,12101424440460393652241),(1406,8449437547608159715461),(1407,108209781791927237704228900),(1408,3375225),(1409,8560329696077853819015),(1410,8117414159882596286597),(1411,1612345298226036774),(1412,13208332683068834390054),(1413,115461750816593662714945630),(1414,28992028766),(1415,959382179284066437),(1416,864770297587703849),(1417,963869838073323654),(1418,125355601207437),(1419,4464494909193460293657),(1420,7674638256168252833801),(1421,3579091739247529689110),(1422,153933775577108),(1423,196819494412329),(1424,20804231206),(1425,25636380763),(1426,15053020599039849799746),(1427,1139540462862303411),(1428,945897420524478472483534258256),(1429,1657385142790520909),(1430,1130538760830238870),(1431,195720251220004),(1433,1585320401255964704),(1434,210027525423129),(1435,8120967193),(1436,959367886438342806),(1437,3910984495093021786156),(1438,544988885588246553),(1439,24696938544),(1440,170427591024662),(1442,3791573151829844753678697739414803464728158229),(1443,869296994543140880),(1444,74357719596934553157574822),(1445,6896281739058667973788143892611076),(1446,1261054627055607827),(1447,210027525890142),(1448,1261025489527668755),(1449,13208332681420103868489),(1450,108211847827261846859669536),(1451,269902968825080357342314709038),(1452,544961945942654984),(1453,53332421550112),(1454,138003609215111),(1455,227056064176169),(1456,20803952659),(1457,1531277205727518788),(1458,130307430523052),(1459,3579091739247865233428),(1460,12544240880419607224340),(1461,1153060607593251003),(1462,544953148775759880),(1463,544953148775776264),(1464,1603340847884836932),(1465,139102516822197),(1466,20804755494),(1467,32039965719555534293139522),(1468,8302025743298712903840),(1469,14094443011074927771798),(1470,1288081174836748302),(1471,25636487265),(1472,20871757918),(1473,1139528917520589001),(1475,495449291633532976),(1476,17614157431096058850378155918396276740),(1477,99135643833552435346219033),(1478,1531345375045763092),(1479,202326045212752),(1480,25636462686),(1481,1585320400853245984),(1482,25636356155),(1483,24696938576),(1484,869295895300309140),(1485,13134536697925876686916),(1486,2302073),(1487,55617081717386495296479377),(1488,1612345298225651719),(1489,990910129817288852),(1490,14094897806459651350560),(1491,108312969494662),(1492,10551758312384275628054),(1493,1026940575633997924),(1494,10920927381589449711621),(1495,207262304305184),(1496,9298118379386046660742),(1497,544953148775776276),(1498,544961945942671368),(1499,123709353918612),(1500,990910129817288885),(1501,7140220298471078672558488222375959),(1502,122060220710935),(1503,118210788769887),(1504,118210788319255),(1505,1031441426750709908),(1506,1108007568553697430),(1507,118207567093831),(1508,118203875909655),(1509,25636487227),(1510,2941049),(1511,579421832775745762476176982148),(1512,12064648055249806393410),(1513,2150187984959095415146879673450502),(1514,1589788262325731336),(1515,981902380337037398),(1516,7674714826158011170952),(1517,56631627595814),(1518,1531274456948449348),(1519,20805214233),(1520,76473266007791356970631330),(1521,21542715414),(1522,14647043593583743655945),(1523,8120483865),(1524,1040453574143418569),(1525,15772426433),(1526,122060219670551),(1527,28991873121),(1528,8560329699926614810760),(1529,8412674679794329354372),(1530,7416248718502241697832),(1531,1585320401323024416),(1532,9076798001593969737874),(1533,24092491814),(1534,14942340134597927993410),(1535,14610298741271156064322),(1536,1040449724912705683),(1537,103366442524835),(1538,14462706768234515324934),(1539,1265564827913945120),(1540,609136625549340423124380074134),(1541,881501563282706316697627066372),(1542,106115221594275),(1543,292766964685078550),(1544,13134568224772871299149),(1545,7859209291242790887558),(1546,70126110207819738898301060),(1547,5132058759699407531524040141357188),(1548,74357498236005667501834374),(1549,1139510223473770644),(1550,8634089656273023344775),(1551,1044949476249747589),(1552,959382182505652371),(1553,29319919527918515347783700),(1554,828761847977156758),(1555,1540401503171960854),(1556,564564738657337360201624461447),(1557,8117490733720645304465),(1558,15053002578593220976646),(1559,106397573627092320303743008),(1560,227055460081689),(1561,1108007568553951303),(1562,1067478469435760772),(1563,12027664488512367419431),(1564,544991083806138388),(1565,170431214927919),(1566,1396172512689307655),(1567,421967749342159459622477478531062644752388),(1568,1612345298024800335),(1569,1477290084553793604),(1570,120960709206169),(1571,1720442134777831503),(1572,12544240884268098854917),(1573,119859250946199),(1574,3088737),(1576,846776247694729369),(1577,9445746397715132653728),(1578,13134536697925339521029),(1579,7416419879479216906373),(1580,1031445275242807497),(1581,1108003720128938134),(1582,233653603532848),(1583,29319919527919614859411478),(1584,56631627595846),(1585,1603411766250586180),(1586,6789217058628868120709),(1587,828750302635237509),(1588,8117414157133347389573),(1589,63778253305456582278062212),(1590,1612345298024783945),(1591,25636429921),(1592,27716804705),(1593,463924094107779104),(1594,828750302635262087),(1595,140753260519605),(1596,544988887534764112),(1597,756688860038086696),(1598,1477220814515544081),(1599,1603340847884836900),(1600,1531276106215890964),(1601,8744783632612264771732),(1602,6789194545579406041221),(1603,29058572310),(1604,3088695),(1605,2547833),(1606,8255381526),(1607,8120606742),(1608,30528992813381748808515604),(1609,169328817643540),(1610,120960574963845),(1611,1400676115538296870),(1612,7268863942938726662278),(1613,10330613566177009647636),(1614,1108003719927685270),(1615,8301904129062719373460),(1616,436900847075991577),(1617,1585320401457192977),(1618,8120705041),(1619,193520556818449),(1620,7674768869354546274440),(1621,1945743062022676502),(1622,13134536697925339783204),(1623,7121298999747529801873),(1624,10134429749),(1625,120960574890117),(1626,544994935318528068),(1627,10330361346455935025169),(1628,1139536614236266697),(1629,1013431976714698897),(1630,7416419872881677353108),(1631,8120582182),(1632,8449455562006065258644),(1633,633901773896604307323358773420),(1634,8781695141208057897161),(1635,66524815949841),(1636,66524815892497),(1637,1031442526463664276),(1638,1139548160517701693),(1639,2150158273189152981948456065581074),(1640,1040449725517054102),(1641,20804182041),(1642,1153060608667254977),(1643,20871856238),(1644,1067469673342738564),(1645,20804984882),(1646,29058850869),(1647,117112082899092),(1648,292766964483620886),(1649,1441187617638187025),(1650,170431214952489),(1651,1878068121400131637),(1652,175926222913561),(1653,175926222856217),(1654,29058572313),(1655,15385134050510482612274),(1656,8449599694789079015572),(1657,15906668685),(1658,1153060609606721724),(1659,7416352313939464470676),(1660,1013411081496985736),(1662,1153045214430617760),(1663,139102516822169),(1664,139102651064473),(1665,202316381265968),(1666,238051180060713),(1667,139103993340085),(1668,8120606758),(1669,129202817343521),(1670,74357498236005668643004591),(1671,1139534415213011092),(1672,123314344747336099095494722),(1673,140754468642997),(1674,77380587534779238151618708),(1675,11363649242107861958661),(1676,140754468692149),(1677,11363649242107862130708),(1678,1860038328989302806),(1679,170428396429350),(1680,129202817343536),(1681,130307430424748),(1682,544988887400448032),(1683,1603336999258398788),(1684,66498779337645340180627590),(1685,7932928713543084351635),(1686,210029672849430),(1687,129203891798112),(1688,3383383),(1689,101716101103669),(1690,991319),(1691,981897982155816976),(1692,1139548160517742780),(1693,202315508604967),(1694,911157118063833467322133741634),(1695,122060220457095),(1696,122060220211335),(1697,59152795997940253360276976861945643044),(1698,1040455223679312073),(1699,210014103625815),(1700,1720563081526566937),(1701,210014841978902),(1702,8634089656273022886021),(1703,1261043631469543432),(1704,1585320401457225760),(1705,13909331475868269846596),(1706,84122639843448),(1707,1135017066924613713),(1708,252559716987521837668862312452),(1709,262471399174598938578800705602),(1710,2150158272886700134584118252052486),(1711,51177306242105847302383458256748167174),(1712,1657385142522028080),(1713,1008926177124515936),(1714,262470492037476332790507159556),(1715,1697917539570728982),(1716,1387164214124421140),(1717,9445746396615688069273),(1718,8191322730618124664967),(1719,549710364806472495737670254724),(1720,207266130001999),(1721,8560329705974398263431),(1722,19949194593124084025966596),(1723,17614096571487847391846150224063021060),(1724,990909029500002437),(1725,8302034753246343725201),(1726,202315508867120),(1727,1925311),(1728,9076870068535266394151),(1730,1477290092405588041),(1731,767615918434168576065600299017),(1732,10920927384338698674184),(1733,66527366127657),(1734,202316515500080),(1735,828750302635278483),(1736,828750302635253896),(1738,170431214854169),(1739,12101424440460393652249),(1740,139103993339956),(1741,1261021641035620360),(1742,1333122117772058632),(1743,8121016414),(1744,10330559516384411435016),(1745,193520556802128),(1746,20805115929),(1747,163284389371945),(1748,1071984270166507591),(1751,1139548160517480541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a63ff819d1a5d 0x151406dcbcb1329 0xe7e44885db0a76 0x1eb43b880690ad9) (w 0x1a64748d2f0cae 0x1e8c49685ef073d 0x1a2a1cfc8e90cae 0x241e37785638406)) (q (w 0x29862b08a61096d 0x10bc53084311a49 0x14ec2a2839f1a7a 0xab430c861d00d2) (w 0x25544488053054a 0x1e5c3d1892d0f4a 0x20fc69786570f56 0xd1c479405391d2))) (q (q (w 0x17942f581a910e2 0x19cc1a3868280d3 0x17ac2b4850b148a 0x1a41cfc55d0bca) (w 0x2382217c7ff11da 0x229c1ce8be9069e 0x1c9c0ec822900f6 0x17bc0e08bff10b2)) (q (w 0x22442ed858b175a 0x1ffc32b87af0dd2 0x231429c88b711d2 0x2b44453434f8a82) (w 0x142c47088870c9a 0x1ba4312856f0c02 0x1eb43b88a2d0f5e 0x1ffc32b87ab0f2e)))) (q (q (q (w 0x32e4453472791d2 0xd3c46c872708f6 0x150446288ed00d2 0x195c3d68771085e) (w 0xd3e45b88e90ffe 0x18744388daf0add 0x22dc034834f056a 0x1dc42f285eb00a6)) (q (w 0x1ffc69786570f5a 0x14e47688e9107e 0x7044e1814511f9 0x162c3cc885918ee) (w 0x6a4438834711d2 0x25b446c434f91da 0x24343d786e9069e 0xd3e47486570f46))) (q (q (w 0xd3c217cb3314ed 0x1ebc35f88910bb6 0x2b1447087ad0ee2 0x229c23b86210c0e) (w 0x1eac3cb862708f6 0xd3e47487ff0cae 0x23640e0879910b1 0x1504462864d0a2a)) (q (w 0x238423d88a7069e 0x1e5c2f38ac50c4e 0x23a43ff86570f56 0x197432f8994869f) (w 0x11dc238861b0cee 0x159a393c8910bb6 0x17942f587271b5e 0x1eb43b887a3125a))))) (q (q (q (q (w 0xa9447688e90cae 0xd3c15a8871055a 0x1dc41cf434f8a92 0x1a447486570f5a) (w 0x1ffc476834f116e 0x20fc69780530a92 0xd3e1978d9880a7 0x1bba1cfc5271489)) (q (w 0x25cc1ac47278c12 0x142c19586748f33 0x23fc4e684b905d2 0x1e8c34f8955125a) (w 0x3e432987af0f4a 0x31dc1cf8859116e 0x179469088710cfe 0x23b446887ff11d2))) (q (q (w 0x3234024820a91b3 0x180412586d906d2 0x24b433d867d172a 0x8642ed86530f46) (w 0xaa415888e900a6 0x10b4132899492db 0x197432f82e90c0e 0x273433e84bb0972)) (q (w 0x24b435b88ff0cf6 0x1e943d1869f12aa 0x22dc07c86530f5e 0x19fc63b839f10b2) (w 0x176c46c896d10e2 0x23443ff88e91122 0x173c2bf48d991da 0x25b615883588aff)))) (q (q (q (w 0x35224e1c47b1775 0x99c30f4a458c02 0x7c5c44a618c4a 0x5340a8849f08e2) (w 0x1342b4856d1aa2 0x1dc403484d909aa 0x22dc35f890d1a3a 0x2b6c3d787a30f5a)) (q (w 0x236444885db0cae 0x1ffc09888e911da 0xeec4e14069918a 0x19342bf85c9114e) (w 0x26ac64681fd11c2 0x17a42f3867b06d2 0x28b43d1892d00a6 0x1ffc32b87ad0ee2))) (q (q (w 0x14e03488e911b2 0x144a034c0f91b31 0x10b426cc6f50ec2 0x189c1ab8b168aff) (w 0x1e5c2148431085a 0x1bc237ac64f0f56 0x36345e582b10552 0x1d7c3a186eb0c0e)) (q (w 0x22442ed86f50a26 0x1eac3cb87a3125a 0x193c3d289551902 0x2164474806900a6) (w 0x234447687ff1a0e 0x181c5a589168deb 0x124014834f065a 0xc0452e87ef0cf2)))))) (q (q (q (q (q (w 0x18cc315885905fe 0x1bd425c84bf1a0e 0x1a444885db16c2 0x25543d7869f0e16) (w 0x193c3d1892d0f4a 0x23a43ff88d111da 0xd1c6bf8376869f 0x65c1a788710cfe)) (q (w 0x2c7446888ed000e 0x1a432787af0d7e 0x23a446888ed0ffe 0x21c4685884880d3) (w 0xe7c339867f0656 0x17ac03488b70a4e 0x234447688e90bca 0xd3e287856e80d3))) (q (q (w 0x16b2029c54900a5 0x1a21cfc5e90bca 0x92c36c405380a6 0x112422683ea80d3) (w 0x1d7e034820a8deb 0x2c023b0cac91235 0x341c47647ff950a 0xdce1a0837291b3)) (q (w 0x1f7a4e1c10300a5 0x14c0cb81bb10fa 0x28f40af4a7791d2 0x203c1ac80ef0572) (w 0xc04091872100a6 0x23a432887af0e16 0x33743d74a3d85a2 0x23a456dc65115a3)))) (q (q (q (w 0x2c5e46888d910b2 0x17ac51e832b1a71 0x29dc46c88590bca 0xed41cf85d88bcb) (w 0x19342e483d30942 0x23841ac81f7153a 0x339415a8ad31b0e 0x29dc2f2883f0622)) (q (w 0x17a420b85e704a6 0x14c34f86e90e42 0xc040918a1b03fa 0x21c432887af0e16) (w 0x236442c82d111d2 0x23444768b17118a 0x21c4e1871484a7 0x19fc2978cd4873f))) (q (q (w 0x128608e8946882f 0x94a2f2c64d1529 0x16da129c8d117d6 0x180455485eb8c52) (w 0x234622589948e2b 0x1c4634787110661 0x23662a18139184d 0x1ebc39081a306b5)) (q (w 0x94c47488ed8cae 0x270e08b8162928f 0xb9a438c94710e1 0x1a7c1ac8a1b0436) (w 0xdca10dc7210e16 0x14c1858007032e 0xdca4a3c2531462 0x1dc44a387df0372))))) (q (q (q (q (w 0x23a400386570f5a 0x1f7a1b9c0530616 0x229c4a3c0991946 0x29de1b98870947b) (w 0x19342e483bb1485 0x179c0fe820511c2 0x19c46282530bd2 0x29de6bf8a76952b)) (q (w 0x229a54ec1af00a5 0x17241dd83d31486 0x7f4470821d0c9a 0x28b450d8ce505ce) (w 0x1ebc3d6870b0d3e 0x17a42f382d10ca2 0x23a403388c504a6 0x290e53b8859107e))) (q (q (w 0x267e187809f133d 0x74465e8a3d0475 0x286c17380ef03fa 0x1a7c3b882d1101e) (w 0x1c3d787ad0e16 0x23a453b885904a6 0x21c40298a43061e 0x216465888e90ca2)) (q (w 0x2d22438c8e914ee 0x7f410288e10c9a 0x336a51ec5e90bce 0x1a0c1b54a4385a2) (w 0x12fa1b5c2530aba 0xdac4384a77872a 0x9641a9837286d7 0x286a12cc36b04ba)))) (q (q (q (w 0x1c2c03388c5147a 0x2164474864f0f5e 0x9b4313425d84b2 0x12d41f4856686e7) (w 0x17244c083bb168a 0x2a54470821d0c9a 0x229c50d8ce503fa 0x17a42ed85e704ba)) (q (w 0x1c2c03388c51122 0x28b43d289550f5e 0x94c32787ad0ee2 0x97612c885911d2) (w 0x12944af8d0511c1 0x19c462825d116e 0x216441f86570f5e 0x14a2edc8e904b2))) (q (q (w 0x15646b745e78226 0x11f43ef8081011a 0x131c0af850b0ace 0x176c45385e7035e) (w 0x208432b87ad0ee2 0x94c2ae8421083a 0x22dc25288e906d6 0x19c462883f04ba)) (q (w 0x322c66d406780a6 0x2164658806684bb 0x8ea033c8e904b2 0x32144c081d1073e) (w 0x23a4029800701de 0x1c4a3815c800f 0x286c0fe8781114e 0x94c029830f153a))))))) (q (q (q (q (q (q (w 0x1ebc3d6870b0ee2 0x23a412c88590c9e 0x2ce2003c36b00ce 0x9744744053835e) (w 0x96442c800705a2 0x1c2a48252800f 0x19e1c98952800f 0x1a2a129c1ab19c5)) (q (w 0x754378425981f6 0x69443e425d8e1a 0xe645cd84b686d7 0x1076279879c873f) (w 0x1fa205c40b0a25 0x1d411444218d4a 0x19cc32d86768bb7 0x17a613287108bcf))) (q (q (w 0x1a9619781dd05d9 0x27023c0c0890ecd 0x1f7e18581110682 0xdea410c9db0a9d) (w 0x2cfa41fc3430cfe 0x6bc3ef4859856a 0x89600f82248fbf 0x21c600f80250451)) (q (w 0x17862f185e10f39 0x224633f830b13c1 0x111e223844f0c3d 0x19f2453c0031ae9) (w 0x74c48b48b78c12 0x161a462c1d905a2 0xa9437745878e1a 0x14bc46542a5855a)))) (q (q (q (w 0x23a629788a091c3 0x102a48bc52f10d1 0x62c3574405880a 0x1abe18582fc8817) (w 0x1f3a4a3cd0309b1 0x254e2d687cf8066 0x251e6c684ef128d 0x7da4e0c2050b75)) (q (w 0x1c12f49db8bf2 0xcf6003833c84bf 0xc9a504c0071411 0x1c19b4327800e) (w 0x3e003800e866f 0x269a4d1c0071345 0x1c00a49a7800e 0x660038018802b))) (q (q (w 0xa9a51ec007179d 0x1c4bf42a7800e 0x2a560038c1c92ff 0x353254ec00717c1) (w 0x1c5204b17800e 0x3f600180fc800f 0x796111826b03c9 0x1df2520c2a50c49)) (q (w 0xad43134b31801e 0xd0c60189a29673 0x2d0e00c87669347 0x3c00c80150eed) (w 0x2d262e783f8968b 0x2cc600c80151661 0x2e1600780190e89 0x269c19a86631985))))) (q (q (q (q (w 0x20fc15e834b12fe 0x29c01e4b898686 0xf962e683e49737 0x2d0e00780151685) (w 0xb9c6af826306b1 0xcb419786f09777 0x2a660d88a98979f 0x17ea5f0c5850b31)) (q (w 0x62433980a90156 0x40c087877a97d7 0x307636781e28ef7 0x309e3e48d7b1061) (w 0x2fac3398441015d 0x62417e864303ce 0x44447d8c511982 0x57a057c30d069a))) (q (q (w 0x10dc1fe44418132 0x42408d877897d7 0xfec2e88d22989f 0xb9a628c09f07fe) (w 0x2e1263bc32f03ba 0xaa44ba4b85802a 0x2e2633f8b88990b 0xcd42e8897f0485)) (q (w 0x17b42cd433583da 0x2e266018b889987 0x82a66ac3951aed 0x3dc3494cdd8dba) (w 0xdfc2bf4cfb81e2 0x341e30486789a07 0x1b1a685c6090c41 0xfaa68ec0f301f6)))) (q (q (q (w 0x44454c4d218852 0x348e4d885c09533 0x1c52697c5830b89 0x1d6c3a787890f82) (w 0x352600e86908eb7 0x1ec26a6c1e914d9 0x123c3d8451d8a3a 0x1c3c26b4d758912)) (q (w 0x1c3e043889689af 0x23f62a08a7f11f9 0x330253fccdd1a21 0x18045644cdd8222) (w 0x2b5e1a68ad69593 0x97a6bbc5f904bd 0xd345028aed14da 0x281611f8243051a))) (q (q (w 0x29b604980870ecd 0x166a2adc55b0aed 0x17fc2e04d7f8be2 0x26ec5024d838cf2) (w 0x98c3104a0583da 0x16a401c8cd89b0f 0x264c18040398b56 0x11c41e387009327)) (q (w 0x81c2db43c78a7e 0x6ec3e5453f8c0a 0x33663148d428e03 0x1df26c9c3471089) (w 0x19e26cccacf1b22 0x34ec6ac4dab8512 0x1476296851c9b5b 0x6d40a880770f95)))))) (q (q (q (q (q (w 0x14ac5984daf832e 0xaa46854db18a36 0x36ce2ff854e9a17 0x2eea6dac48b0f61) (w 0x85a5ddc7210d3e 0x181c4ca4217851a 0x36e62c784ba9b6f 0x36ee0d384810add)) (q (w 0x255e25c89570acd 0x24526dec19b0299 0xe7c26c49158336 0x37061dd8db29b7f) (w 0x6ac6e1c2b906bd 0x371e23a840e9b8b 0xba4175832f03c5 0xb1415f825e9b93))) (q (q (w 0x6ac4ae8dc49b97 0x15fc25c495d8902 0x14ac3d8457f8976 0x14bc2be4dcd8a36) (w 0x374613487109b9f 0xfc26e9c62d1235 0x11d426c4dd580fa 0x36f60968dbc9baf)) (q (w 0x269a462c1d71189 0x37441754dd9851e 0x1e45784ddb85d2 0x377e23e8afa9bbb) (w 0x2a92590c90f1641 0xd2c12f866305b6 0x69c65b4aa59806 0x32de3188750834f)))) (q (q (q (w 0x1a610581dd00d1 0x2a921bfc37f19a9 0xd0c0df883f0582 0x294658a8a50907f) (w 0x2652552c27503ed 0x181c66c4b158c12 0x2e5433e867b0c12 0x169c4ed85aa99ab)) (q (w 0xea40fa85aa93b7 0x378602e85c499b3 0x1c4dd897f0481 0x2bfa4bfc30f013e) (w 0x76438386870f12 0x378e3e187149377 0x1c564e4892d0e29 0x28526f2cd230b89))) (q (q (w 0x26ec6724a158746 0x25c64b889cc9377 0x19ca47ec13911f9 0x37026f3c6610a46) (w 0x1a7c5064dc183fa 0x34143e189aa9bd3 0x37ae3488bce9a0b 0x36da372c1ff0dc9)) (q (w 0x198c6bb4db78c12 0x17dc29b866c9aef 0x10ae215878c9bdb 0x2ab43e1863111ed) (w 0x2ab621b87b891ef 0xcf43388d770ce9 0x2ab6556866c9aef 0x276a6f7c5ed1671))))) (q (q (q (q (w 0xaa45e749db876a 0x30c661886b49be3 0x110a6f9c52f1aed 0xe8c29b848d0156) (w 0x43c5344df58bee 0x37de6aa815e94d3 0x5ca4b8c97113cd 0x273417445038a06)) (q (w 0x1c5c38c892d1366 0x1b41134df986b2 0xb442d182e89bf7 0x271608989c48b47) (w 0x2a6228ac64d0a29 0x6ec6bd4a99861a 0x274e1c189d29bfb 0x302234dc30d0d35))) (q (q (w 0xc2419a4c098c9a 0x2e261848b88866b 0x25fa057c1b1015d 0x1524653497f8b9e) (w 0x2d5e2ee8b56994f 0xa1248ac12b1229 0x76457f4285840e 0x251e59f894695ff)) (q (w 0x1dfa59fcb2f1a85 0x87c17b477f869a 0x87e1a6811f0a6a 0x2ba5c4c3431711) (w 0x19fc41f40af8a5e 0x350e2d08674907f 0x23de30088f71355 0x35926ffc4590b7d)))) (q (q (q (w 0x20026b2c47500e6 0x9b43104e018336 0x122c242800e9c07 0xfac6b283ec9c0b) (w 0x304355871c9acb 0x1a8635086b48d57 0x1ede37087b70dbd 0x1d724b8c97106b5)) (q (w 0x135e09884d70c62 0x2cea47bc20511ed 0x2340af4e07972a 0x35961bf8d649c13) (w 0x34e2705c60912ed 0x14bc641818914a2 0xc2c4d14a51869a 0x2d5c2c94e0d837a))) (q (q (w 0x38462f5891a9c1f 0x2e063068b811875 0x384e15882a90de5 0x27dc1b48dc10cf9) (w 0x1e8c496890d0a82 0xfcc21983b49b83 0xd345b5825e87e7 0x385631f867096d7)) (q (w 0x91e123832d1abd 0xcb41978e0b0de1 0xbb40ef82d49abf 0x37c46af42d58d4a) (w 0x295e0858a569abf 0x4b42b688f90299 0x269a705c19d0a86 0x1f82160c3770582)))))))) (q (q (q (q (q (q (q (w 0x149c2c081990922 0x65c43988d30cfe 0xd6c6f8835e934f 0x146c295887a9be3) (w 0x16242e589f49c2f 0xdd46ec837a9c33 0x147c29887b09bb3 0x18fc69188929c37)) (q (w 0x38765e782d49a47 0x250270fc433076d 0x1a446f84e21833a 0xcac1ab83809c47) (w 0x17fc6d483708703 0x4c44968d4b0ca6 0x29f6098890f14fa 0x24a26d4c10b0ef9))) (q (q (w 0x4c46de86b5121e 0x38960ce814c9b7b 0x36f669a8dbd10e5 0x1544586c70b1619) (w 0x19fc338865b0a7a 0xd1c49988b90a4e 0x234c0988e249c4f 0x234c2a08c311c4e)) (q (w 0x216c69a8dbd1c4e 0xac42d14c319a6a 0x2b443f44dbd865e 0x30c44008ad18ca6) (w 0x24b447f8dc09863 0x360a6e0c5410f46 0x360e31b863f0cb6 0x1704230801507c1)))) (q (q (q (w 0x132c00383ab0b8a 0x18dc32086630cc2 0x1f1a1f0c5cd0b12 0xae41b047c78a6a) (w 0x190462c83e086c3 0x641c343e18a4e 0xec41d58423002a 0x1e7e1c7879e8757)) (q (w 0x1e82712c1a91091 0xf82137c78504de 0x6dc3388d150bf2 0x6dc6ec43e1882e) (w 0x1c243a78d2c9c4f 0x4c4494870b0f86 0x9c01285969a5b 0xb5c6ac885316ae))) (q (q (w 0x341c2a585cd0c62 0xf0c1808305026a 0x24b45428a7d077a 0x1e8c1b8870b1206) (w 0x16c432787af0f4a 0x8640988c8d0006 0xef66e0865686e3 0xef4428852704dd)) (q (w 0x3bc1b8884b0b9e 0x9be4038933109a 0x21c41b8c2030201 0x1c2c3748305026a) (w 0x20a432982b50f5e 0xc098893304de 0xc4c696885b108a 0x19fc1f041359862))))) (q (q (q (q (w 0x32aa137c535068e 0x4c429e89210e16 0x9bc1dec8d30a82 0x9be49988b9099e) (w 0xf0e1a3867f1c4d 0x209445c8535077a 0x2b6c13783151266 0x4d6618813501de)) (q (w 0x4d4137cd3510b5 0xc5629783c2826b 0x621dec06b1ab1 0x301c0a843c393b2) (w 0x193c626889a87c3 0x1a1435880fe8a7b 0x17cc39340ff8006 0xa9423a86270c4a))) (q (q (w 0x4d456842a58e7e 0x3fa2a5c1351002 0x7fc50d459781a2 0x1ac6089854a8be7) (w 0x1c9e15a82b90f91 0xf742e4846700c5 0x276666683589137 0x6c40af80930e1d)) (q (w 0x1ac43d484a915b6 0x1c3e1aa854b0622 0x152c387811306f9 0x29f633f8dd88e1f) (w 0x19fc3e88cfd0755 0x149c0af80310ec6 0x1ea425384a91372 0x58433f83108fa3)))) (q (q (q (w 0x2b8c2ec859f124e 0x57c3e880870112 0x191431d89b90a4e 0x2c0443947d18f52) (w 0x1ac43e881bd1a62 0x1ac6137854b0e1e 0x1c242a8874f09a9 0x44c3d484971252)) (q (w 0x9bc35881230a96 0x214456d88d284df 0xedc204426f84de 0x24cc56d884c8d63) (w 0x1f462f68ab28e1f 0x24cc137870f1171 0x249e1688ad48e1f 0x23624dccd670ca9))) (q (q (w 0xd4a46cc90f121a 0x33d21a9c24d04a2 0x18bc64b4ab3868e 0x135c319875d0606) (w 0x1d7632084c489af 0x1662568c2051611 0x358a56ac1db072e 0xbd256dc51f0a62)) (q (w 0x7240e683430612 0x149c64a86b09613 0x301e16b86c68d63 0x135e102813109ad) (w 0x1722559c6611565 0x84e307821307ba 0x16fa1eec4850aed 0x1aa40594c3188ba)))))) (q (q (q (q (q (w 0x1aa632086b08167 0xe2a358c0c70f91 0x37b400a8c4d8846 0x102452b84a10c82) (w 0x21c264bc5270756 0x21422f4c0ff0bd2 0x344c3f44cab9a26 0x33d66898844999b)) (q (w 0x4e449087b513b9 0x1ed65ca88c48273 0x23c2490c34d1b25 0x4e21e0c3c10c56) (w 0x1d7433848f18a82 0x277610287148ebb 0x26e2601cc03100d 0xf441ff49b9840a))) (q (q (w 0x4e62a881389a5b 0x280a4dcc6011371 0x23ca1cbc073072e 0x13326b1c5351906) (w 0x16242eb4d678226 0x17b40e885ad0b5e 0x2bec3138229071e 0x175e1f382b700f2)) (q (w 0x100a57dc6450b59 0x364e1d2809f0ba2 0x7240e58b9f0035 0x2e7e00b800d0026) (w 0x2dda1e7c487079d 0x1dc42b7861f0862 0x37063d587970f5a 0x27d2502c5d11409)))) (q (q (q (w 0xa42c94ded8ba2 0x84011859a9c4f 0x10dc21985a69c53 0x236646c87a28867) (w 0xf02715c00f0715 0x6ec2bc4e2d8aa2 0x38c608b80ea9c5f 0x2d7e3288b5f0f45)) (q (w 0x1de223cc4790c3d 0xac45624e338242 0x35ee0da8d7a9c6b 0x176a123c2d3048d) (w 0x2a9c17d45db856e 0x358a71bc673154f 0x169417d4d638c82 0x38ee212873e9c73))) (q (q (w 0xec60fa83b10b59 0x1bda1e0c5410781 0x38b447146f78d1e 0x38b669a88a91a6a) (w 0x23c669a88f111a5 0x280c59c85910451 0x1cd4343847b056a 0x44c3e346878f2e)) (q (w 0x1cd67168d130a96 0x1c5a3e3c9cb19a9 0x38da66ac35f1a62 0x190432488f30876) (w 0x47c1a68b73099a 0x152e716854b0a6a 0x464698c19714a1 0x19fc43982b519aa))))) (q (q (q (q (w 0x152c69a88410e6a 0x23c42ae826f11e2 0x11ec5cb426f9c5a 0x324431987508a97) (w 0x270a39ac1d90726 0x12942704751812a 0x13ae24b84ea91e3 0x241a4e1c0f90299)) (q (w 0x38c4262490783fe 0x20641814b97899a 0x75c1ca869c9033 0xa5614a837899ab) (w 0x12521bcc1770ce1 0x2ab2716c4150836 0x146c3308e2d18b2 0x38b645c8aad894e))) (q (q (w 0xf8c14f801304bd 0x2f4271864d145e 0x10543dc429f8836 0xcac1b047b98cc2) (w 0x15ec0cb86610ce2 0x6dc4334a2f8a36 0x38c6499851b0af6 0x38c41bcc3790a0d)) (q (w 0x146c2bd8661145e 0x19d422a87aa945f 0x11ac2bd81770c9e 0x15dc24887dd0c02) (w 0x28bc3eb85071a8a 0x24cc28d85770922 0x28be0da849488ab 0x15dc20a841b08aa)))) (q (q (q (w 0x28ba22ac51b0af6 0x15dc2bd84150836 0xde44634a2f8a36 0x24cc28d857b0cc2) (w 0x34d4433437988aa 0x6dc1b0886488ab 0x38b419587d5032e 0x2ab42bd86610ce2)) (q (w 0x146c2bb8a2f0922 0x4a4349436186f2 0x214a092c40f024a 0x192a1bcca3f1442) (w 0x2272510c1cd039e 0x2052517c7d500ee 0x17b420b4aad9a6a 0x38c61e684e09c5b))) (q (q (w 0x2dc21eec55707b9 0x155c7184b718726 0x314e2ab8c529c63 0x2b2a6cdc0751b35) (w 0x38f633f8e37836e 0x21ea71fc52f07b9 0x1722720cbd71266 0x19342708e438c8a)) (q (w 0x391e32284e09c8b 0x392622c801507c5 0x180415b8c5d0f55 0x1b2c24a4e4b8caa) (w 0x393633f8cfd068e 0x35aa727c3470d95 0x393633f81bd1c9a 0x35ac598848f0a5e))))))) (q (q (q (q (q (q (w 0x6f42bd855519fa 0x19341a24e518cfe 0x1e8c5a281fd125a 0xe343288d0506d2) (w 0x645c284230712 0x35d42478b17002a 0x14e42aa8e511c9a 0x6f46b5857b19fa)) (q (w 0xd72726c52f0cfe 0x5400c8423070e 0x21ee2478b1710f6 0x2d124ebc55713ad) (w 0x19645458223040a 0x27b400a8b85042a 0x7442ce89d71b9a 0xb6c41f866f05ea))) (q (q (w 0x146c12f82cd064a 0xdd43658dd9051e 0xd0c60182a10696 0xb8c4488e0d0616) (w 0xa3e33f81bd1c9a 0xc3c33f82c913c1 0x19fc15e89e0859b 0xd862aa8360864b)) (q (w 0x16760de867f1c9d 0x167424a852f1ad5 0xa3e14782cd0cfe 0xa3c0de852f19f9) (w 0xaf411d428f8cfe 0x17fc72242cd813e 0x27343128b450a72 0xc1418082b7040a)))) (q (q (q (w 0x48c23584911a6e 0xe1c51e816507f6 0x108c00c800f002a 0x2eac0ec8b308b3b) (w 0x193460c85cb1346 0xadc6ce8229168a 0x1674032809b1a6e 0x1c2c374892d0f2e)) (q (w 0x19443d787a30f56 0x28f414a82cd170a 0x5400c8423071a 0xd8456587b1001e) (w 0x19fc0de828f18a6 0x36745798b44852b 0x24b43cb859d00ca 0x1e8c3d5870b0dd2))) (q (q (w 0x2e1410a86510f5e 0x5400c838d147a 0xdec15087b1001e 0x314c5658423066e) (w 0x6f433f8361051e 0xb0c6288416859b 0x184c19b837b059a 0x642118387147a)) (q (w 0xd84565800f002a 0x19fc0de828f18a6 0xd0c19383748587 0xa5419281f71122) (w 0x3c161824d04ae 0xa3c5658c5306c2 0x139a14ac1bd0cfe 0x2f0418142c399b6))))) (q (q (q (q (w 0x19343bb820513ba 0x1ebc3d1870b0586 0x2e1459882d10ca2 0x1ec414a830f0616) (w 0x64211838b147a 0xd84565800f002a 0x19fc0de828f18a6 0xa3c6698778851f)) (q (w 0xb0e09f895e852b 0x18dc5c285711711 0xd8409f84e71b2a 0xd0c14787790cfe) (w 0xb3409f84e2859b 0xb0c3bb82950efa 0x10643d88c8b051e 0xa5633f8361147a))) (q (q (w 0xa54161ce3f0029 0x13a214ac67f06c2 0xb360098423027e 0xb3414a82c30715) (w 0xa5633f8361051e 0x19b4161c6371659 0x19fc71b8294859b 0xd8400c800f052b)) (q (w 0x13fc2ac43258cfe 0x19f2193c4e309ce 0x53219bc5450c0e 0x2d2a1bac151003e) (w 0x31240a681530082 0xe36341867486f7 0x212a27fc1bf0195 0x2dea2b8c7cb0136)))) (q (q (q (w 0x88a2cec6370c82 0x32245a0465984d2 0x1b1a41fc9750ca6 0xdd40a882d70086) (w 0x1afc41f8301060a 0x194c3d7870b16c2 0x18f432484e08d8f 0xe241c584e09123)) (q (w 0x175e23f85d69347 0x2786379878f0be9 0x2da2545c4771655 0x34d44274acb8c5e) (w 0x2cb630087769657 0x3400b824f12fe 0x2bca4bfc25b0026 0x3842579c1cf0396))) (q (q (w 0x1c1c38587890f86 0x2d2e1028ce51683 0x17042e282551361 0x3469a87730c9a) (w 0x72c0e78013002e 0x10b469049b1903a 0x1d34680882696f7 0x2eae0098017001a)) (q (w 0x17342d68def0e89 0x1f441f54c499036 0x1d1415a847b0c4e 0x4c00680170b9a) (w 0x1d1a3e8c1cf0392 0x3400b87d114aa 0x1e5c3d68a2d0026 0x31223e8c6530f56)))))) (q (q (q (q (q (w 0x15e423583f3149e 0x3400b81b10a5e 0xeec0e781c90026 0x28b429c8a558962) (w 0x194c3d587970f5a 0x295426e8a209893 0x205c624867b0cb6 0x28b43cb88270fa2)) (q (w 0x1e8c3d687ab125a 0x2eac1dd87630ca6 0x2ab440e864d15e6 0x4c00687491362) (w 0x14e433e47d1802e 0x138c0918d4a94ab 0x1e8c4968a551893 0x17fc4d885bd0cae))) (q (q (w 0x16f655680130fa2 0x1c2c3e8c92d1325 0x1ebc3d181231363 0x184c232865109c6) (w 0x17fc69a877307a6 0x4c006801704aa 0x2bca52ac5bd103a 0x20745568c5187a6)) (q (w 0x20922dec5bd14aa 0xefc1f54a559a6a 0x2eac3b94c419882 0x2eae009800d002e) (w 0x73417d834d104d 0x201a644c8070392 0x35417f4c8b8222 0x1f946458c889a43)))) (q (q (q (w 0x322e2fb85ac9913 0x1d1269bc4ab0845 0x4c00685bd1b16 0x11344ca4d6b802e) (w 0x26ac314865d0b6a 0x207c406891b0c02 0x1094407832d065e 0x30ec3d1892d1392)) (q (w 0xb4432887af0e16 0x1a441048a1a9b3b 0x37be40f880d179e 0x78c1048ba10605) (w 0x203437786d30d16 0x197c2054ba1903e 0xd641ad82631742 0x1c846b582191252))) (q (q (w 0x3cc07d8def141a 0x27241688c3b1b3a 0x1ebc34f870b0f46 0x2eac3b185bd0ca2) (w 0x1f944128a551912 0x102e00b8013001a 0x2e860b08cf70621 0xee40b385d10621)) (q (w 0x2de42dc83fb02fe 0x33406580b908c6 0x4c00684910136 0x48c220417f84aa) (w 0x1c2c6728301100a 0x195440787af01de 0xd6c0cb819f0036 0x209416887630b7a))))) (q (q (q (q (w 0x5c009800d0fca 0x110641289731912 0xae414f817f0035 0xc0431281230542) (w 0x1ebc3d5870b0f2e 0x11ac30a86010ca2 0x15541a880b90af2 0x96c12a824f0846)) (q (w 0x343b185bd0b62 0x6c429780170026 0x284465884e282ff 0x14bc0d8817f0aae) (w 0x5fe16882e30962 0x2c945c983570c49 0x265440f880d0c02 0x1e8c496880d1646))) (q (q (w 0x1eac3cb87ad0ee2 0x30ec196832f0de6 0x205c32987af0e16 0x16f45d5882702fe) (w 0x102c220881f05a2 0x1f944128a550ee6 0x4c00680170ec6 0x3cc12c424f9912)) (q (w 0x93c3058b7e84b3 0x205c32987a3125a 0x16f4644882702fe 0x29543b9840b1756) (w 0x1f94009800d002e 0xf14345417f904a 0x8241e285ba849f 0xa7e24e84b884b7)))) (q (q (q (w 0xc3c029435181e6 0x264578801a86af 0x4c006801700ca 0x20140918356878b) (w 0x5fc3f28ce50602 0x19543d7870b05a2 0x4c00b800d0e9a 0x4c00b800d112e)) (q (w 0x2014091899e86af 0x1ebc3858ce50602 0xb440bf87e50caa 0x4c00b800d112e) (w 0x274c32e8ce68817 0xe541c8837f0b66 0x11fc03283c515ce 0x72c0e48b9f0476))) (q (q (w 0x28b43d28357103e 0x4dc0998a1b0f5a 0x201418782d10602 0x19543d7870b19ca) (w 0x3444b840b0e92 0x1f940bf8013002e 0xa3c653881686af 0x6c413817f0fca)) (q (w 0x339440283570592 0x1c2c69a877302fe 0x19543d687710f5e 0x4c00b800d112e) (w 0x20144bf8b7e86af 0x1f942a48369040a 0xf163d1892d02fe 0x300a1f1c45907c5))))))))) (q (q (q (q (q (q (q (q (w 0x3032205c8070686 0x1f941ab88070616 0xf14328435782fe 0x4c0068017112e) (w 0x18a462343c59022 0x1e8c4e4892d0b6a 0x182c1e283bf0c9e 0x209a1abc82506ae)) (q (w 0x34d43b983c5851e 0x5c1ab8817112e 0x5fc3f28013001a 0x5345f2815286af) (w 0x2f3c40382fb01de 0x7240e6870d0e7e 0xd540bf881f101a 0x2bcc59644418656))) (q (q (w 0x2dec6e083bb0bfe 0x1dcc2a284410a1e 0x28b451982a91a6a 0x1eb427787210d7e) (w 0x195c4a0853d0f5e 0x4c00680171092 0x6a423d881f101a 0x305a220c35502fe)) (q (w 0x5c2e483d91a6e 0x73c0e58013001a 0x1106220882488c7 0x131a29ec92d11fd) (w 0x1dc42b3850b138a 0x129423d864f0f5a 0x3452a87730e9a 0x2e8a2d9c013002e)))) (q (q (q (w 0x526077814915de 0x17dc1dd89f90b59 0x2074326846315e6 0xd1c59486010bfe) (w 0x1e5c2b3850b104e 0x1eac4968a2d0ee2 0x72432a87a30f5a 0x1104404847b039e)) (q (w 0x5c0068a550ee6 0x2bcc40e45bd8026 0xd1c59486010bfe 0x202452788270776) (w 0x24b452a87730882 0x1eac3cb8a2d0f46 0x1eb43b885670a16 0x5c2de87470ca2))) (q (q (w 0x185623d8013001a 0x1c4215dc6f70575 0x209c5ca8b290c12 0x324c4c4832b03ba) (w 0xd0435d46f7903e 0x1de40a486f7100e 0x18543a684a50b66 0x1dc43cb85670a16)) (q (w 0x65c34f892d145a 0x1ebc3d187ad0f56 0x16f43a386511282 0x1104404847b07ce) (w 0x5c0068a550ee6 0x5262a488250026 0x193c3d1892d16fd 0x201a2d9c6010883))))) (q (q (q (q (w 0x73407780f91836 0x2f441e445bd8392 0x16dc61b85b48c2b 0x201c185840a8d77) (w 0x31442ff84408817 0x34d43b985b3103a 0x3444b81491022 0x8ba0a4c013002e)) (q (w 0x1ec4ce422f856a 0x2c2414a87450e92 0x1106009800d002e 0x1bde25586611441) (w 0x111448d84f31a05 0x17dc2e684230eee 0x12e45b4881b0072 0x19cc51084970976))) (q (q (w 0x52440f81cf0392 0x343a488271026 0x3320e7c0170026 0x8d405584f3891e) (w 0x17fc69184630472 0x196c48d8679103a 0x205c0da82550396 0x137456e41cb8292)) (q (w 0x124404e84bb0af2 0x72c51081cf092e 0x209c29788130dee 0x72e0a48817036a) (w 0x18ac27b84490afd 0x180448d89ab0c3e 0x193433987770bda 0xdac00d81cb0c6e)))) (q (q (q (w 0x50c40f880d062e 0x1e944aa85bd0a5e 0x1eac3cb87a3125a 0x52440b88270ca6) (w 0x5c3b188971026 0x1afc2208013001a 0x300c17d86530f5e 0x734413834d0b7a)) (q (w 0xb8c0a488170392 0x5c00688971026 0x4445cc401b8026 0x7243f2817f0616) (w 0x736294893a8397 0x72c0a488170036 0x3400b8897155a 0xf143f2401b8026))) (q (q (w 0x29543b98149102e 0xa0c0098017001a 0x3444b801b0efa 0x1df20a4c013002e) (w 0x5240bf801b0506 0x4c00b800d112e 0x48c3ff87b0801b 0x225c6cf87768027)) (q (w 0xdd41de40178c9a 0x1ac603401b82a2 0x5441ba8b610602 0x352a0a4c6b90e0a) (w 0x5fe30089ab1782 0xd7c158812b0d8d 0xe2400984e68397 0x107c20c84130716)))))) (q (q (q (q (q (w 0x14e400b8539001a 0x1c2c5de83008027 0x194448d87af0c5a 0x4c0068389127a) (w 0x268c32687770f62 0x107c20c84130026 0x3dc3484013801a 0xa64309401781e2)) (q (w 0x1aea0e7c5c50b7e 0x95639f82398e56 0x1c1c38587891bc5 0xef603d8da086eb) (w 0x38821e2c06b06fd 0x4c72044418a92 0x3420f84130832 0x131429a87668027))) (q (q (w 0x341c583870026 0x16b413a8aba8027 0x155c02f427584f6 0x118e2aa805e8827) (w 0x10dc0fb802f07f9 0x137650485a704f2 0x2f4a27bc8b70de1 0x293c5018447008a)) (q (w 0xe4c287850d08f6 0x16f608c82f6888f 0x1bde04380930ee5 0xbda18ec31d1675) (w 0x12da333c6430cce 0x19e4aa890300ce 0x2a02382c2b51ac1 0x1a840a84747840a)))) (q (q (q (w 0xeaa3a4c06b0412 0x25ac27384f908be 0x138227cc64d094a 0x1d3632685bf08ca) (w 0x1186230846509c5 0x2aba3b1cde11831 0x32f23bcc64d07b2 0xa743094809861a)) (q (w 0x3840738180901b 0x13f627e817281cf 0x375a408c4a91841 0x155405e481388de) (w 0x206e0898bb6902f 0xbb21a1c343111d 0xe22176c26504c6 0x220201bc03701ca))) (q (q (w 0x31d40b384c70062 0x44c0d885291036 0x2096172857e903f 0x139a440c19f19c5) (w 0xf34007497f8276 0x1ccc3e5499d947a 0x123c2448b308e67 0x105429680ac933f)) (q (w 0x14b6087815e815b 0x1df24e2c29d0171 0x37123bec13d0276 0x197455449f98e42) (w 0x1ca439586ed17fe 0x2e4c5aa82549443 0x8e611c86ee84ab 0x217a519c1d5167d))))) (q (q (q (q (w 0xdd6102875b06ea 0x298a3adc139109d 0x1c12427c47b0352 0x23fc51a470590f2) (w 0x280c03683ca90bf 0x286251ec47b149e 0x1cca50cc70b0f0e 0x19d468a85ed036a)) (q (w 0x2b141318c7e8e67 0x1c41f84a558be2 0xf4c5618854955b 0xb5c4834aaf8776) (w 0x1f0c50c87bc9577 0x11ec30f4a198cf2 0x288651086ba958b 0x3b256ec2ad0c4d))) (q (q (w 0x140432540ed85be 0x39607080e509ca 0x13ec27c80e90c95 0x129407284c70992) (w 0x132a072c5890c9a 0x2c07240e98216 0xb7e2a4894081cb 0x271227ccd0110b9)) (q (w 0x1ac345446788ce 0x152463c44fb80e2 0x192e2a08c788a03 0x1fa2478c64d11e1) (w 0x24b43b049c5833a 0x2b9e30087619392 0x2d5a3ffc12b0ffd 0x2bbe2c983370c12)))) (q (q (q (w 0x159c426835d10a1 0x2cac21684270732 0x109e1c7885d10b6 0xe741ae847b10a1) (w 0x217442d8b2b109a 0x2abc5a4439d871e 0x189c235839d147e 0x1c940ea82631052)) (q (w 0xa421386eb132a 0x21e45ab8593071e 0x211c3e386090c0e 0x18a433e8b9510ae) (w 0x240c595867b0cba 0x1dc43d189c90f4a 0x193c3d587970f5a 0x30f21cec58b10b6))) (q (q (w 0x145443c44278d66 0x1ace42d8b2b0bfe 0x1f2a392c3bb0b69 0x2bc60cb81bb10fa) (w 0x16242e582990b89 0x1844309864d07a6 0x171604483fa8533 0xeec1e98ae710a9)) (q (w 0x24b433e85391892 0x2cac359864f0f46 0x243c3e8461190b6 0x216c59584e30246) (w 0x1ace29c885b1602 0x2cac3598bcd155d 0x1ace42d861110a6 0x1ace359893710b5))))))) (q (q (q (q (q (q (w 0x164c414839904b9 0x2cfc5ab85cf109a 0x18a432e854f1352 0x2e5433d81fd0246) (w 0x215c4238369150a 0x181c30485ff10a6 0x2cac359887907a6 0x1e8c49687a51206)) (q (w 0x184642d86110ca2 0x2cac3598a4d10f1 0x1f46308853910b6 0x2abe18281fd1c89) (w 0x184429c87d10246 0x17fc32887af0e16 0x2cac359887907a6 0x2e9c1ff461190b6))) (q (q (w 0x1f4604a8c6a8d67 0xe7212acb3304a9 0x152432887a3125a 0x240c524867a873b) (w 0x193c34c87a50f7a 0x292659b87e88d33 0xfaa53ac39114e9 0x11b433b8af3889e)) (q (w 0x1141e54b018a8a 0x159a584c3eb07e2 0x35ca596c54508da 0x333a5a4c5890b9a) (w 0x36a06bc4f501ae 0x161452a853f1516 0xf7c66840db8c02 0xe9425480e889eb)))) (q (q (q (w 0x2956308884a81d3 0x271a587c117161d 0xe8426349c78226 0x2e6608e8da896ab) (w 0x13e43f48b3710b5 0x14a45d3c851173f 0x16725d5c4a5098e 0xcac3d18d39125a)) (q (w 0x21140cd88490ca2 0x1fa41ae843b082e 0x217442d8ba709f2 0x1f2c4cf8a1c974f) (w 0x15c5d981970332 0x13e43f48b9900a2 0x2e9c091841501de 0x2712028c85b1756))) (q (q (w 0x1444288bb309f2 0x13e43f48ba70246 0x1465d580ef10b6 0x7ee26281fb0a11) (w 0x27162aa85571661 0x13e450ec12b0fd1 0x1fa42bc81971766 0x138a5d3c52909f2)) (q (w 0x1eb40918a2d1886 0x5fa5dbc6571766 0x24b451683eb0776 0x11ac32b87a30f5a) (w 0x131442a838f174e 0x2e6452a805f0c9a 0x2e7c42889c50a52 0x216c5d580ef00a2))))) (q (q (q (q (w 0x9941af4051894a 0x6a43638e2502ff 0x2e6632b87af0e42 0x11ec19b80db1a79) (w 0x215442b884710f2 0x11b42a340db9646 0x2c08780ac973f 0x17346a64ba78362)) (q (w 0x10f41da4bab8b12 0xf4c3594bbd806a 0x12b409f46b39802 0x254e4a984429783) (w 0x12ec319862f1921 0x145c203851097a3 0x16ac5438386880f 0x14440fa80128a23))) (q (q (w 0x145e2558a228a23 0x7d400783af1915 0x288e2988672875f 0x426084811b0025) (w 0x29e6674819b14f1 0x24cc3fa4bd38246 0x24cc41a4be58fe6 0xad45884c039066)) (q (w 0x301e0cf87d89623 0x303645c8933118d 0x305e25385210989 0x306e1c98d530cad) (w 0x106608381170831 0x308628c85251709 0x32fa61bc10d1c65 0xb740094c3d8c5a)))) (q (q (q (w 0x310e17e81f505ee 0x1a1400b849d16d1 0x1ac03886cf0daa 0x311e15a82308d0b) (w 0x14bc2bc4c498fd2 0x27662fb89d898a3 0x28fc4298b570d31 0x19744ca82b113b2)) (q (w 0x19ec30486070cb6 0x2e546d884250cfa 0x215c29c8557138a 0x1a66028884d108e) (w 0x25ac6288817162d 0x1ebc39088070d32 0x184432a87a3125a 0x146429287b0938b))) (q (q (w 0x2c5e2938e1693b3 0xda56dc52715b5 0x46461b40378392 0x29a60d68a688393) (w 0x25fa231c4ab08c5 0x122443d497f895a 0x17762ee89e090f7 0x1d32056c00b0159)) (q (w 0xe4c033474d87b2 0x10a62148d5a80cf 0x1d224f0c0fb19a9 0x2cbc3e34749825e) (w 0x175e10c85d68f8f 0x33406282910171 0x2cbe1ac88668173 0x18d261bc00f0025)))))) (q (q (q (q (q (w 0x33ea2c3c5e10b0e 0x4be0a98151025e 0x2d420a9c473069d 0x1c4035869319f6) (w 0x154c059412f825e 0x6440c7806b09f6 0x21f45b78b4d1752 0x1b3435f819b12ea)) (q (w 0x1b1a035c64f0f5e 0x622059c35f0562 0x28a0c7c52f069a 0xc02005c00b0022) (w 0x172c4ad40a38636 0x10320c8c64d0b12 0x3dc0a7431b8216 0x123c5a2406f80de))) (q (q (w 0x1604566887a869f 0x2db2206c1b50a5e 0x8c40cd82a11632 0x6d45a2887b0156) (w 0x14bc25284c701de 0x21b44598d010ff6 0x34d4460840d0cfe 0x66c5db88a289f7)) (q (w 0x15542bc846b0922 0x103433f886d09f6 0x34041c780ef0ff6 0x22cc252835d098e) (w 0x14bc0da8d351182 0x222c095806a881b 0x30c6e5831080d7 0x35b40b281790222)))) (q (q (q (w 0x138c1f1805500b6 0x21541a68a6887c7 0x48c09e8c8f083e 0x228c03587fb07c6) (w 0x19fc24888e310da 0x2b342bc816902e2 0x20742aa850702de 0x6d449988c10a5e)) (q (w 0x5be244834e80d7 0x235c1c785f70885 0x181c26c8a35096e 0x19ec33e88ff0cba) (w 0x24b421288df1116 0x193c3d287a312aa 0x120c444434f9146 0x26545ab874b0562))) (q (q (w 0x197430486070dda 0x222c5ca867b0cfa 0xf9c05d855d11be 0xd3c6fa88d7127a) (w 0x2ac33f886d11c6 0x14e42ab8b45084a 0x1ac0b785790b02 0x23040da852f0aba)) (q (w 0x14e43ff406b9266 0x12242ab85788177 0x14bc471840d02df 0x238a035c06b036a) (w 0x1ac1a7c8c11a6a 0x1dc15c8bd280d7 0x21b41b587fa87c7 0x1f7436581b70362))))) (q (q (q (q (w 0x21221b5c8e300d6 0xcac1a3886d033e 0x238c03587dd06d6 0x21b41f187fa86d7) (w 0x39240db81b109c6 0xf7467e85771146 0xd841b58b450aae 0xd3c03587dd0a5e)) (q (w 0xae466388e2869f 0x1f741a7867f10da 0x321c3aa406b80d6 0x22ec49988c8869f) (w 0x1c2c3df899286d7 0x370a1f1c78b0f12 0x2b941f8440d834a 0x110e04a852c883f))) (q (q (w 0x120e10286011431 0xc0c383878915fd 0x243c66944fb9b4e 0x15de65b869c8a5b) (w 0x31622f0c5291965 0x33e228cc4a70a32 0x1c84129469d822a 0x1d9a363c6510f5e)) (q (w 0xdd23a5c115020a 0x1e021bac1310a82 0x17fc5c34781812a 0x2c3c3248ac08f17) (w 0x23404087668fbb 0x38641d284dc90f7 0x2fac2d3487d8b12 0x4ec3b343a38746)))) (q (q (q (w 0x236432b4767827a 0x2a6c09c88c89113 0x21d2445c8d50a52 0x2c4c47788ed1216) (w 0x2ba43ee832b0ece 0x4640b08c7502ce 0x28ec54d47dd9116 0x1dc40d188891192)) (q (w 0xc2c43a86550f5a 0x1f7446cc8ef1116 0x24f60d687e28fbb 0x46440488430d8e) (w 0x24d43c046c79116 0x1e0608c8163197a 0x23bc18586c710e9 0x1f8a363c7dd0f02))) (q (q (w 0x2664390887b04a6 0x23b432b832b0f5e 0x58c47788431116 0x1f723c0c11911b2) (w 0x1e0443a48d9835e 0x29b40b1478191b2 0x1e0408c830d105e 0xcac64c46c78d8e)) (q (w 0x23241ad8af5027a 0x222c08c888912e6 0x5640cb88ef10ea 0x55c4ef87dd0d8e) (w 0x208a0acc7dd0d8e 0x1b1e08c8b0f005e 0x44447d87671011 0x56445d89331192)))))))) (q (q (q (q (q (q (q (w 0x22ac476832b0f03 0x4dc5f0820a8fbb 0x9240518d1f03a2 0x1c4c088833305fa) (w 0x2af46178d110dba 0x226447588dd15ca 0x240c3d7870b05c6 0x1eb43b88a2d0f4a)) (q (w 0x8640ac88bb0ca6 0xcac66e832b07ce 0x68c4ba835b04ca 0x92632987af0e42) (w 0xa8c476892d1c0d 0x25d442187a30556 0xb8c47582490ca6 0x9262a488750346))) (q (q (w 0xd6c05182651675 0x20fc3d787210e16 0xa8e0d1865312ea 0x155c1e684671c89) (w 0x81405c8a8f11ca 0xc1424880a703fa 0x1ebc440870b0fc6 0x6c4421865112e6)) (q (w 0x23ac15188d51532 0x25409e812305c6 0x22ec49988c90ece 0xc343c042a382b2) (w 0x1f741a088748557 0x20243b3869d11aa 0x24cc46483e7061a 0xaac04f81591176)))) (q (q (q (w 0x922155c8ef0222 0xcce15588ab061a 0x58c53681770d29 0x5de186882305fa) (w 0x1a7446a83410665 0x23240bb876702ae 0xbf40ac88bb1266 0x34ac5364157861a)) (q (w 0x24cc464815702ce 0x55e18681591176 0x29b46ab8505083d 0xaac45580650132) (w 0x9220bbc1591176 0xaac455830d035e 0x57439b81768493 0x23243b3830d0492))) (q (q (w 0x7ac0ac88bb1266 0xdf446a417782ae 0x55c0f5876702ee 0x22ec18689331192) (w 0xdfa0abc8ef02b2 0x55a0bbc49b093a 0x5dc25c41578222 0x4f40c14177897e)) (q (w 0x232409e8c248307 0x9260ac88bb1266 0xb1a155c94311c9 0x33243f1887b027a) (w 0x24cc46481571086 0x21d400881591176 0x390a008c2490616 0x9264af864d07a6))))) (q (q (q (q (w 0x7f410285ff11ca 0x1e8c49683690cfa 0xeec1e982aa858f 0xa8c163853909c6) (w 0x210c32889331192 0xa8e0ac88bb02ae 0xfbc155c47f0fc5 0x4540af8065011a)) (q (w 0xeec4a188e512d6 0x24cc464882709c6 0x1eb451681571086 0xaaa163c1591176) (w 0x112c1bf80cf10f6 0x23ac03283ef07da 0x172432284e6819f 0x19340af80cf0776))) (q (q (w 0x7f410285ff11ca 0xda433e865d0092 0xb1c29c867b150a 0x443a589331192) (w 0x1eb451687a3125a 0x22ec0ab88430ca2 0x33e15188ab02b2 0x80c2a680fd0afd)) (q (w 0x114c2a4863305b2 0x2a141808305003a 0x33c09187671a96 0x50c171889911d6) (w 0x1ebc38589331192 0x1e8c49687a512aa 0x22ec0ab88430ca2 0xbc3b340cf82b2)))) (q (q (q (w 0x2352151cc9f02ce 0xd0435782a30a92 0x56445d89331192 0x21d418580110e96) (w 0x2d3c0b04159819e 0x33c43a830b02b2 0x1ebc3d1870b125a 0x23bc008874b0ca2)) (q (w 0x25d4159893c8023 0x21d40088843032e 0x440d788ef02ae 0xc0958b988023) (w 0x55e29a8bb8819f 0x19043248aa711e5 0x14d41a684c7130e 0x161465a4159823e))) (q (q (w 0x2da421889d28547 0x30b2155c393097e 0x14442642b399f6 0xcce0898166858f) (w 0x212c2b881831b31 0xaac3158b0086fb 0xc741ac441f96d2 0x28f42c286050f3a)) (q (w 0x274c349872b01aa 0x113c155840f0e7e 0x21341c98a4f16c6 0x17bc2f887e909f2) (w 0x2ce4575807b00da 0x28b43cb8687072e 0x1eb43d5872112aa 0x195c3d787a50f46)))))) (q (q (q (q (q (w 0x212c423885708f6 0xad459584cf0c22 0x14459540d590b6 0x2484399431d90b6) (w 0xde434b80ef0a16 0x240c4aa83930b16 0x184442586550f4a 0x211442e885b0cfe)) (q (w 0xde6422885d1c5a 0x212c1c98857083d 0x1934697441f8c22 0x81410e88550b32) (w 0x229c181421d83fa 0x240c1c985990c62 0x2c8455a8a3c8897 0x3584227873f0e56))) (q (q (w 0x17c420f844b0442 0x133c42388570bde 0x1e8c49687af0e16 0x25545b187ab0f2e) (w 0x8740368b8b072e 0x280c23d8a590776 0x1eb4516837910a2 0xe4c32a87a51206)) (q (w 0x176442d8b2b1096 0x87610c858b0c22 0x87434b8b71088d 0x211c42b837910a2) (w 0x240c1c98b2b099e 0x1e5c3d68a2d0f4a 0x184442586550f56 0x29a43be421d90b6)))) (q (q (q (w 0xd64195852f138a 0x8860dd8b2b0c9a 0x21441108b1f10a9 0x87415a80d51892) (w 0x27245168ddd0f96 0x1ebc3d187ad0e42 0x184442583930caa 0x2cac163885b10ba)) (q (w 0xeb426640d590b6 0x88637185da843b 0x1914075802f13e9 0x4be097840e858f) (w 0xde632e84ef0cf5 0x1ca40fe86d103c9 0x1b41dd83cb0b92 0x16c450183eb00e6))) (q (q (w 0x2e7c09741e588f6 0x3822097cb3302a6 0x6740974153821e 0x1f2c2a48ca2825f) (w 0x1eb43b88a490372 0x1e321cbc85b0ca6 0x17fc13681e50722 0x358459c864d0b12)) (q (w 0x65c1be847b0e0a 0x2c8c59e835f0fd2 0xad41298359066e 0x1d6c42388450622) (w 0x354429884d1a6a 0x24b43d786e90e42 0x1e5c3d68a2d0f46 0x20a442886570f56))))) (q (q (q (q (w 0x140442d425390b6 0x31a43f4437d88f6 0x16b451287cf03ee 0x7942f6826b071e) (w 0x265413082ad15ba 0x1824303864d0b12 0x2e5459488550bfe 0x143c286856113ba)) (q (w 0x2174490837d0a16 0x34d43ad884710ae 0x1ba406a8853109a 0x28b43d1892d0f5e) (w 0x195c3d587970f5a 0xe5c23d835510b6 0xb7c428882904a6 0x35652a885b10a2))) (q (q (w 0x3520f2c5cb10f9 0x36142d340d5863a 0x21e432685890b7e 0x18ac53a42538bfe) (w 0x162c1298d3d0cf2 0x2c8c028884d108e 0x11ec6d1425388f6 0x1eb43b8884b04c3)) (q (w 0x2144308885b0ca6 0xbfc167851684d7 0x214c1ce885a855b 0x36a1bec851063b) (w 0x240c287837d0b9a 0x1e8c49689c90f4a 0x213432787ab0f2e 0x216c02880d504d6)))) (q (q (q (w 0xdf6308884b10a2 0x61206dc5b101b5 0x5c41f28037032e 0xcf41c78517143e) (w 0x83c00383eb1662 0x16fc2e083bb07b2 0x94c69e85f70bfe 0x2d242c48bab066e)) (q (w 0x162c06d88550c9a 0x14342878847100e 0x1e94481895510ba 0x28b43d1892d1392) (w 0x1eac3cb87ad0ee2 0x9ac285884d0c9e 0x11ec42d805101aa 0xdf4308884b10a2))) (q (q (w 0x1e3ad8851063a 0x293c5b483bb09d5 0x1eb451687a512aa 0x250c5f68304806f) (w 0x3563d7870b040a 0x2dba06dce471989 0x32ea03bc0770332 0x2abc43c41718a52)) (q (w 0x21146a586990bfe 0x1c2c3908007051e 0x19543d1892d0f5e 0x94e42d86111656) (w 0x187c31282670575 0x1e8c4968d4a84d7 0xc7642d82bb8caa 0x18c44298a3f0b25))))))) (q (q (q (w 0x7f451b83031be6 0x105c70a85ed0b92 0x201c42289210cfe 0x14bc3d289030e16) (w 0xc7443c864d0bfe 0x1afc12987e91b5e 0x213400386550f5e 0x2cac308884b00a2)) (q (w 0x2ca18ec85b10ba 0x1fa418e80b38336 0x1c84423885704a6 0x217442d86550f5e) (w 0x1c34c84e284a7 0x1e8c49687af0e42 0x21743088b2b0caa 0xc76129812310b6))) (q (q (w 0xc74422828f1439 0x1c42e8b2b04a6 0xf141f5425390b6 0x6fc2be846b07de) (w 0x181c3e585390a9a 0x22346a58077139a 0xeec42b867f0256 0x1c12983d91b62)) (w 0x1eb451687a3125a 0x19543d7870b16c2 0x212c5958051109a 0x1de42d885d0c22))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,15034212557),(3,15033860148),(5,900812294652584073),(6,163),(7,119860593524869),(8,16912916633),(9,9798992004),(10,119860593524871),(11,14942245541958624911366),(12,119860593524883),(13,381133200089176659812239535760146604146706),(22,8117526773515532419205),(27,62644859323837021561507459522722603028),(28,70126147164364328548991125),(35,53330676514869),(40,118211795648564),(41,959372835851280534),(44,6494006103054195196039),(47,1108007568553951367),(51,15385039471619370197028),(52,17614340000011127101951973209923690502),(53,139103657795686),(55,10330559509787341668357),(59,1040437628874686489),(81,170428396429334),(86,1013422626838839429),(87,1139534412930949273),(89,96718530158654020435255318),(92,62871743399174749788635270),(93,14966267929),(94,1108007568822427798),(95,123709354033300),(103,544993835538194457),(106,1697979119738609705),(107,2150170652589545835751205056823317),(109,609138438975003869461639405766),(111,124824616366432827151122451),(114,69823915677937124003561619),(115,846764701010518156),(116,1031445275242733715),(117,70126147096801536703266948),(118,7748474768760792842387),(126,1918569481602930360324),(127,3099161102320341663748),(128,25389877416323669033009156),(132,12147925126),(146,262470492037476332790977060868),(151,871594416375427377095636434969),(154,9335092931777203462169),(156,87),(164,8539156908491013134474557767491606),(169,720660063086321797),(171,1139528917520515253),(172,1139536064346136757),(183,8302025743298712567953),(184,1013431976244936849),(186,1031441426146336915),(187,841831266642862133021270769670),(191,1441187618980470816),(193,7933005276386017091719),(199,9335065910729732423820),(200,1040457422434017446),(211,10330613552982870097937),(224,8412530502476195242009),(225,15089819494550180372486),(226,9335065929424987136153),(227,210014908588079),(228,959366236432547864),(229,96718530158654020435312665),(230,123709488275637),(231,9076843046387410649286),(240,10773132750418941878276),(241,10773348923201055662084),(242,623991603715482566377810067624),(251,810742502202318980),(252,1026915284316102788),(253,41542878107970445532528149560772698246),(261,10847144907794660253702),(265,9076838540037728886919),(266,95668787273862),(267,126455716831366),(269,15975173134797156794409),(270,990909029768396933),(271,139102516609205),(272,1589793210866278417),(274,1333088032240345093),(277,170427657920531),(279,436896996973158425),(280,66524815949849),(283,99135643833548586854195225),(284,487302628465916385529830490323858858819628),(291,6247229765882245932743214602797062),(292,8781690628810659381398),(293,1769972931565568044),(295,119989687954832939647385604),(297,13289029684),(298,3992312526388641356197300686168207772386607136),(300,14647097636781151133702),(301,1612349146650976263),(302,17614319690372888063741565640026431525),(303,102266259734690),(304,193520556802121),(309,7464199112991943486774798014808080),(311,9335079439123485098071),(314,69219342092158518741434516),(317,1067474069577007252),(321,8120606745),(322,1612459097813557295),(325,15680227885003563122702),(327,1139534415212847257),(330,76472860093842898354847876),(332,1076486219453022409),(335,1531274456545263635),(337,544994935452770372),(338,8032745358954830512807285652668457),(339,8449622213886123122823),(341,56494400865979539472231711412655800324),(342,93701086180644825918529574),(343,123709488275604),(345,2069018730951779147328130038013958),(349,8121073686),(352,5192923322692747408753945948192913),(353,138003139313814),(355,4706086068968265568331064403099785),(358,77380587570808036982833302),(362,51177428023221085793878941840464576518),(367,66526963638304),(368,12081062043),(374,1387137825576951828),(394,1139534413736378530),(397,14765695123),(399,15385134029617613914138),(400,9335178524913699397813),(402,76472860093845647872565441),(403,9076807008792956420246),(404,8302025731202339782804),(409,959367886438342792),(410,69218419633349396719222920),(411,25636380751),(413,1139542110049312935),(414,139100905914530),(415,869298644079460514),(417,1067465274826399925),(418,115461492611737123309273182),(421,9445872477612233072813),(423,22884556822),(424,1531274456545533971),(425,1564845),(427,10939588632),(430,1139534415213011140),(432,1153060607929049303),(434,9445746397715535364256),(436,25300811814),(437,16913187028),(438,8120942630),(439,9482495732737499103368),(440,207993875794613580256837255172),(441,1657368647431487533),(442,463924093771915289),(444,25636347995),(445,56497869158021764166160151371535556628),(447,262470492295739760873408970758),(448,911200342696493380378680598561),(450,216060880781411),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,9335115473969160388796),(463,107606942186589563183054925),(464,123160269398222),(465,70126147164360480325681288),(469,1031444175731146949),(471,76473007717344430653874309),(472,8707894651364685815941),(473,1026937276964864197),(474,954875284611965060),(475,1026932878649892996),(476,1026937276964839556),(478,84627943648308485461057558),(480,56631359103049),(481,9224371956932157210771),(483,3800466176182080241686),(484,12027664488512367419398),(485,12027736550504854511622),(487,8560329695528098078856),(493,175926223011865),(494,9445746396616157946057),(496,29319919473846178935914504),(497,24092983318),(505,954878033323925636),(514,191321466445903),(515,191321466445908),(516,1139534415078768836),(517,1139516819536814132),(518,175926222725137),(519,15053020595190753755202),(521,9076811512392852299911),(523,139104060448961),(524,7859245309593845407878),(526,15237452008780970213426),(528,123615321566895229081010180),(529,119860593524899),(531,13209264929291949719559),(532,32039965719555534494482498),(533,32946918338681888840368172),(535,479164097754709432659233210419005488365593),(537,1044961022799651021),(540,1153060606586691772),(544,66526963638297),(545,905311496300576901),(554,117660630065216),(555,129661352860747545828704270),(560,131406069620886),(561,1108009218089869447),(572,1657385143260258321),(577,8188125225),(588,1139534415213011077),(592,125908847075461),(593,102762089250996398223433765),(599,1031441426146295955),(601,1603336999258267693),(609,7674750867053080682629),(616,15089914069593136472110),(617,8781695141207319584934),(619,463918595072925721),(620,32040076413534073967444034),(621,564565040003244952883033219204),(622,41875387953297746902003608734978605221),(625,122060220711062),(628,1013428127551529110),(633,68009641311114617072746632),(634,1040449725516660871),(635,14906689644895398215724),(637,31133566336097861371215894),(638,121508518387858),(639,68009752068149049088393352),(640,66526963794000),(641,122608030015634),(642,1031423831812808851),(643,1139534415481462938),(648,574473397570477072627467960454),(650,1071983720276877513),(651,9335160511064878801074),(652,1031448024424554697),(654,123709890871416),(662,27716395033),(670,27716730963),(671,196819494387759),(675,1585320400517718048),(677,202317320953929),(679,1071984270166769830),(685,77379554481081215631360206),(689,14647012054643396198404),(693,13614134027244725207072),(699,30528513261094473681895444),(703,6896281737547436912295765502083092),(707,567659611894114294978831787170373013356594),(715,3099161103420054618116),(718,210023566991510),(721,292766964685078548),(729,8121016417),(732,8560226109437932413073),(734,7859159753297432559769),(737,1026937826452086931),(738,7674750867053080682631),(739,905298849701363728),(747,111233277801849626221158417),(750,4021840609816753848364),(752,123709353959557),(754,1040453574143418518),(755,115461750888668854173417566),(756,3300654583064298883858261062068536551908982790),(757,1612356293946564646),(761,170427859460137),(762,1639370194458083372),(765,130307430383788),(766,138554371571884),(769,210014909087841),(776,13490356276),(777,16040706222),(778,2150158273188931589491075288940550),(794,1878068121400131634),(805,544988887400505424),(812,10920747237604623458342),(818,9076816018191838306482),(819,9482766002593493065876),(834,841887784256970507512711421961),(836,1769950938648330244),(837,1787965337157812228),(838,13909259409475521249300),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(843,15385071001765033975876),(844,520004630907032138954051035106673460518964),(845,7859218298442515480729),(847,3547445),(848,154484739457046),(850,11363649248705133256724),(851,423365854911217686),(852,76473819383094721889534152),(853,97019248719316160239206408),(854,3514641),(855,7121289988698641997972),(856,515036255277526834930159779856),(857,574474001627504458328219648134),(859,210013029539887),(860,3449113),(861,886463599641378489965073776712),(862,3514649),(863,3547417),(864,3189150858733708117910822758813858586238697476),(865,64987400661665223802036359),(866,3350811),(867,7859141737247776252037),(868,1153060607593439420),(869,9445872500153832145056),(870,3547423),(872,3219749),(873,3252517),(875,3350821),(878,3350823),(882,454899300049477673),(884,3547433),(885,14352044320389790793794),(886,14499618272979467206722),(887,1783483730447679532),(888,1819512527466643500),(889,1842030525603495980),(890,1477232909882040388),(891,7895967656007152246870),(893,3726512548007251353608),(894,14094852763866106617878),(895,7674750854956036792453),(896,8301845569623179034640),(901,3547447),(902,14942340130748496445506),(903,1139537711398125655),(904,3910998007541573992492),(905,3350845),(906,227056064118822),(911,25692072013785570260287513),(912,3547457),(913,1130533264211607716),(914,1612398075388420194),(915,92368640942129),(917,3252551),(918,3318087),(922,30528992889953937791459348),(925,218259904036963),(926,224307217989731),(927,14610298737421724516418),(928,16913375373),(929,3318109),(930,756685010740740136),(931,1396172512890789910),(932,3800358069446904061959),(934,8560329705974398599375),(935,3514711),(936,7859218300090709098629),(937,7933005284632488460420),(939,8188272734),(940,6789122479188201316487),(942,9445872497405590012092),(943,262474118076930293647676858374),(944,227056533954630),(945,74357498236005667501834391),(952,3514721),(953,963850593599782998),(955,1035908187637710950),(956,1040455223410835663),(957,1008890439170834528),(959,139100570427539),(962,1031445275242733716),(963,3449191),(964,3481959),(965,1076413643564326960),(966,32946918338680239438708780),(968,113811198795911),(970,207265190248496),(971,3481969),(972,66524816048176),(973,3023129),(974,1860053722890649650),(975,15385471822129722204201),(976,76472860084835697019748486),(979,14362534021),(980,1139534415078768788),(984,119860593524856),(985,20804460594),(986,63476924608178565469458703892888043526),(987,1337620769932607508),(988,1153060608130384091),(995,14094915809313087307812),(1000,7785431311701242953865),(1007,8412706195644597207193),(1014,7859249834636969386117),(1015,544968543817842708),(1023,8120942617),(1029,1657385140911349777),(1030,16040706191),(1031,66524480446484),(1032,117111143178387),(1033,32040076413534074168746050),(1035,1108009218089869462),(1036,119997324875342711259078660),(1037,123709353918617),(1039,1013427026496077977),(1040,14094357434434529312862),(1042,462801633230754637295836454855188689625125),(1047,7859213796492960931987),(1060,66524816048160),(1063,495449290224181273),(1068,202317320691753),(1071,115464960014082454265176137),(1072,7859069664260307075112),(1080,1333091880732368901),(1084,126455917699124),(1088,175926222856209),(1090,633901773896644841369205645522),(1091,1031445275377049801),(1094,20804157465),(1095,138554371571901),(1096,122060220711091),(1097,1720513061868585126),(1099,80273342496888),(1101,609136323133350497794323972231),(1107,1918569482702643314692),(1115,25636356143),(1122,6287809440369762416709180925820934),(1128,2251609936497483573855380341899308),(1136,1139536064882180192),(1140,1139532215182164040),(1144,1040453574143418566),(1145,1139548160517644476),(1146,1139548160517644349),(1147,6912983081),(1148,2892057),(1150,6510272597),(1151,25636356179),(1152,6493974569610130817105),(1153,3416421),(1154,66526963695648),(1155,262463237744544753136515039236),(1156,1387155418501259289),(1157,106115020243097),(1158,3383639),(1159,3383607),(1160,2547993),(1161,238708374114582548),(1162,46733606690841),(1163,1139532214645293120),(1164,1071984270166614182),(1165,25636585575),(1166,8117549265121833009292),(1167,210027525423126),(1168,139100905013300),(1169,117107921231941),(1170,138003474981012),(1171,1387164214594281513),(1172,20804182038),(1173,20804460597),(1174,3383679),(1175,6936791021115222950025),(1176,436893148682518560),(1177,712789),(1179,8121073758),(1180,833265441161150488),(1181,120960709206197),(1183,990909030104211609),(1184,544988887534608416),(1186,833250051756654632),(1187,13577236036047501541424),(1188,3137889),(1189,495449291633590304),(1190,549490835948273696),(1191,120960709206212),(1192,2548021),(1193,4787215711312213236697871265726632),(1194,3416405),(1195,29319919527918515348176916),(1196,8707894651363880632489),(1198,53332622712849),(1199,1040449725517078678),(1200,833231906056503320),(1201,549492487162036256),(1202,1013427028241260745),(1203,2531449),(1204,1319612968828518444),(1205,8523395679379461947524),(1206,175926223011885),(1207,999917328266346631),(1208,3468280652822080651284),(1209,2629753),(1210,66524815949856),(1211,495447640419729440),(1212,2629943),(1213,292761466791313440),(1214,1112492474403037332),(1215,1108003719121936531),(1216,66524010545172),(1217,66524010323973),(1218,170427658133519),(1219,117111747322004),(1220,169328347742228),(1221,1139548157295566941),(1222,6198795141428650868776),(1223,60479448416304),(1224,8449599694788474871961),(1226,262470492037476332793191841836),(1227,10920927384338698674214),(1228,959370087072440467),(1229,9445872513898734166197),(1230,8043748802220925706402),(1231,8302016732799110881332),(1232,120960709206164),(1233,74357129229031411410845828),(1234,1153060609606779061),(1235,626462042594428500469887541273),(1236,1040449725718405270),(1237,25636429918),(1238,139102516822164),(1239,1044947826982305928),(1240,238071984275478),(1241,3416373),(1242,7895931627206777421888),(1243,88520954478656),(1244,66527366029334),(1245,56631627259945),(1246,210027525054511),(1247,3449209),(1248,1612349146650951721),(1249,10330559516384881221654),(1251,1013427024415604872),(1252,3383655),(1253,25636356187),(1254,25636356147),(1255,175926223011881),(1256,1531270607113969684),(1257,32039670540121858879045636),(1258,66527366348848),(1259,9445746393866841620625),(1260,1013431426489106552),(1261,42041541452770861791971978035911262340),(1262,227056064118825),(1263,106115020038280),(1264,25692699261630871540932613),(1265,1040445326731427912),(1266,292766964483670048),(1267,2398346974700297781268),(1268,292766964684947476),(1269,7416311777694326096017),(1270,16040706225),(1271,25637412986),(1272,1112492474403037348),(1273,828750302635163781),(1274,8560320698775009566884),(1275,1540284404713799750),(1276,238050777505809),(1277,175928370536496),(1278,3449161),(1279,29319919473868721810046984),(1280,3137847),(1281,1477234008990973960),(1282,76473007604735746594119816),(1283,95668719894569),(1284,9298203974172413624516),(1285,76171071437359852419358856),(1286,169328817643556),(1287,3449129),(1288,8302025743298712887456),(1289,626465669077027716290032435348),(1290,9335097462319832735945),(1291,9335097462319832735908),(1292,67077592113190),(1293,20804182054),(1296,4259929635547814936418852426430562624873234498),(1297,9335178530960543686844),(1299,25636380731),(1300,8412616123095850721344),(1301,27808430103891370167156756),(1302,3514697),(1303,7822320286348798533641),(1304,1585320401456857105),(1305,59152694578462176571797440854535544873),(1306,12544240884268099321929),(1308,12101519022649973981192),(1311,8412616116498780954676),(1312,119697233440940777022111785),(1313,20804984885),(1314,1720563081056804889),(1315,1477234008990990404),(1317,3800322039550977507350),(1318,1040453574143320214),(1320,76472970819332340091977876),(1321,77380587498732848476881044),(1323,16980287635),(1325,8301904129062719357064),(1326,11363577184513824161817),(1327,46732801212441),(1328,202317522141229),(1329,60479649742880),(1330,53332018634777),(1331,109960827248721),(1332,990895282383364229),(1333,193520556703769),(1335,20804059161),(1336,21542256665),(1337,27808430103891370167140360),(1338,12544222866021097775177),(1339,12544200348022356475909),(1340,292760365736050696),(1341,202317388111952),(1342,626465670073192432516761665696),(1343,144296673199048180279921125094338419023878),(1344,170427859386390),(1345,1040453574143393993),(1346,27716730902),(1347,8560320698775009263749),(1348,1585320401323089945),(1349,1657385142790660173),(1350,554659404659050867546205044872),(1351,936832844864536709),(1352,117661972824128),(1353,93698540142612949106049062),(1354,1013429776953188487),(1355,9076816017641746686098),(1357,990910129817165977),(1358,9335115471767049961634),(1359,15053034108739421585474),(1360,71335183677961894102401192),(1361,10920801280799883444249),(1362,851279296895164548),(1364,210014909030494),(1365,69521647248471179008475272),(1366,12101424440460393521157),(1368,1108009218089869510),(1369,1153060607526346945),(1371,23690199062),(1372,68009936535594184767242373),(1373,262463237486290336104581316612),(1374,1032498819066746063026261762116),(1375,226506777952304),(1377,196819494412358),(1378,1657385143260422217),(1379,77379554490089513994952849),(1380,196820836606022),(1381,12544240888116389945364),(1382,1153045214363574432),(1383,905324690909896837),(1384,13208332683068834390057),(1385,828750302635278469),(1386,13134536697924534214661),(1387,1139511872942538905),(1388,9076870068535266394247),(1389,1139532216055480416),(1391,846777897163235461),(1392,56631359045664),(1393,9076843046387410083975),(1394,1135032463845400645),(1395,27716804678),(1397,1657385141381111849),(1398,1022420481855627428),(1399,63477857611401850640126139857625432122),(1400,68008718906353087282683956),(1401,12101564055897871294532),(1402,968391031027835033),(1403,999917328669024391),(1404,1013430327111630998),(1405,1062975420302393508),(1406,8449437547608159715461),(1408,115464517386801925805645892),(1409,8560329696077853819015),(1410,8117414159882596286597),(1411,1612345298226036774),(1412,812187196989031197201966637124),(1413,115461750816593662714945630),(1414,20871856222),(1416,105562780344361),(1417,963869838073323654),(1418,274854728576339464525260996652),(1419,1139534415615606868),(1421,3579091739247529689110),(1422,153933775577108),(1425,25636380763),(1426,15053020599039849799746),(1427,1139540462862303411),(1429,117659824758836),(1430,1585320401323024457),(1431,11806880083053258440752),(1433,1585320401255964704),(1434,210027525423129),(1435,8120967193),(1437,3910984495093021786156),(1439,7220787912409933663549492291813412),(1440,170981440938022),(1441,138553096519884),(1443,869296994543140880),(1445,60480052174889),(1449,13208332681420103868489),(1450,8265145764850865651860),(1451,32946955232168386186657838),(1452,544961945942654984),(1453,53332421550112),(1454,138003609215111),(1455,66527366520873),(1456,20803952659),(1457,1531277205727518788),(1458,130307430523052),(1459,3579091739247865233428),(1460,12544240880419607224340),(1461,77380587498728999716487330),(1462,544953148775759880),(1463,544953148775776264),(1465,139102516822197),(1466,20804755494),(1467,32039965719555534293139522),(1468,8302025743298712903840),(1469,1477231810236194886),(1470,1288081174836748302),(1471,25636487265),(1472,56631157473327),(1473,1139528917520589001),(1474,981897982156013608),(1475,495449291633532976),(1476,9335065917328211648672),(1478,1531345375045763092),(1479,202326045212752),(1480,25636462686),(1481,1585320400853245984),(1482,25636356155),(1483,574473397349116151990498689177),(1485,7231862348606625349765),(1486,2302073),(1488,60755606796095324622602388),(1489,990910129817288852),(1490,14094897806459651350560),(1491,123708816695429),(1494,10920927381589449711621),(1495,207262304305184),(1496,9298118379386046660742),(1497,544953148775776276),(1498,544961945942671368),(1501,71946493676246669232047892989447651334),(1502,116561655931021),(1503,118210788769887),(1504,968389928563171462),(1505,1031441426750709908),(1506,1108007568553697430),(1507,118207567093831),(1508,118203875909655),(1509,25636487227),(1510,2941049),(1511,14905446628856040955950),(1512,102762421292389724458352660),(1514,1589788262325731336),(1515,981902380337037398),(1516,7674714826158011170952),(1517,56631627595814),(1518,1531274456948449348),(1519,20805214233),(1520,1603338098971279396),(1521,21542715414),(1522,117661972496408),(1523,8120483865),(1524,1040453574143418569),(1527,28991873121),(1528,8560329699926614810760),(1529,8412674679794329354372),(1530,7416248718502241697832),(1531,1585320401323024416),(1532,9076798001593969737874),(1533,24092491814),(1534,14942340134597927993410),(1535,14610298741271156064322),(1536,1040449724912705683),(1537,117661972627496),(1538,14462706768234515324934),(1539,1008885487811174433),(1540,70126220933327874010955926),(1541,881501563282706316697627066372),(1542,14363033720),(1543,292766964685078550),(1544,13134568224772871299149),(1545,7859209291242790887558),(1546,70126110207819738898301060),(1547,14698586308),(1548,74357498236005667501834374),(1549,4464598510128979419209),(1550,14315123785353289572356),(1551,1044949476249747589),(1552,8302030245798761267240),(1553,29319919527918515347783700),(1555,557140121178733820759165435920),(1556,564564738657337360201624461447),(1557,8117490733720645304465),(1560,74357498236005668240351430),(1561,1108007568553951303),(1562,1067478469435760772),(1563,981897982155833478),(1564,544991083806138388),(1565,170431214927919),(1566,8255381542),(1567,421967749342159459622477478531062644752388),(1568,108210962383546307593183300),(1569,8449455563656137965702),(1570,120960709206169),(1571,66524815892505),(1573,119859250946199),(1574,65894242622850078675615876),(1575,815235105438089240),(1577,9445746393866841956512),(1578,13134536697925339521029),(1579,7416419879479216906373),(1580,1031445275242807497),(1581,1108003720128938134),(1582,233653603532848),(1583,29319919527919614859411478),(1584,56631627595846),(1585,1603411766250586180),(1586,6789217058628868120709),(1587,828750302635237509),(1590,1612345298024783945),(1591,25636429921),(1592,27716804705),(1593,463924094107779104),(1594,828750302635262087),(1595,11363649248705133297709),(1597,756688860038086696),(1598,1477220814515544081),(1600,1531276106215890964),(1601,8744783632612264771732),(1602,66524815941664),(1603,29058572310),(1606,8255381526),(1607,8120606742),(1608,30528992813381748808515604),(1609,169328817643540),(1610,120960574963845),(1611,77380587539285588571758798),(1612,7268863942938726662278),(1613,10330613566177009647636),(1614,1108003719927685270),(1616,436900847075991577),(1617,1585320401457192977),(1618,8120705041),(1619,23623114769),(1620,7674768869354546274440),(1621,9445872499604612448308),(1622,13134536697925339783204),(1623,7121298999747529801873),(1624,10134429749),(1625,120960574890117),(1628,1139536614236266697),(1632,8449455562006065258644),(1633,1603411766250340388),(1634,8781695141208057897161),(1635,66524815949841),(1636,66524815892497),(1637,1031442526463664276),(1638,9445872493553204494360),(1641,20804182041),(1643,20871856238),(1644,8560320698774204096645),(1645,20804984882),(1647,117112082899092),(1648,292766964483620886),(1650,170431214952489),(1651,1878068121400131637),(1652,175926222913561),(1653,175926222856217),(1654,29058572313),(1655,15385134050510482612274),(1656,8449599694789079015572),(1657,15906668685),(1658,9445872493555888947252),(1661,15089819494548301324294),(1662,1153045214430617760),(1663,139102516822169),(1664,139102651064473),(1665,3911142140323983638597),(1666,56631157497897),(1667,25636585519),(1668,8120606758),(1669,202317387800623),(1670,74357498236005668643004591),(1671,1139534415213011092),(1672,123314344747336099095494722),(1673,140754468642997),(1675,11363649242107861958661),(1676,140754468692149),(1677,11363649242107862130708),(1678,2150145887743171664255145149112326),(1679,170428396429350),(1680,170426852614163),(1682,544988887400448032),(1683,1603336999258398788),(1684,66498779337645340180627590),(1685,7932928713543084351635),(1686,8560221605838170685575),(1688,76472970819332340091879457),(1689,101716101103669),(1690,991319),(1692,1139548160517742780),(1693,202315508604967),(1694,911157118063833467322133741634),(1695,122060220457095),(1696,122060220211335),(1697,77380587557302186238509221),(1698,1040455223679312073),(1699,210014103625815),(1700,1824030971037630470),(1701,210014841978902),(1703,1261043631469543432),(1704,1585320401457225760),(1706,84122639843448),(1708,252559716987521837668862312452),(1710,2150158272886700134584118252052486),(1711,122105418914195276265070624),(1712,1657385142522028080),(1713,76472970765305638580125844),(1714,446468079496842751911339335604305127424006),(1715,120960574849177),(1716,1387164214124421140),(1719,549710364806472495737670254724),(1720,207266130001999),(1722,1013429776952729720),(1723,9445872502353861918882),(1724,990909029500002437),(1725,1013431976714641553),(1726,202315508867120),(1727,1603336997244870692),(1728,9076870068535266394151),(1729,1720513061935964326),(1731,1657385143259996197),(1732,10920927384338698674184),(1733,66527366127657),(1734,202316515500080),(1735,828750302635278483),(1736,828750302635253896),(1737,8449568166842304110745),(1738,170431214854169),(1739,12101424440460393652249),(1741,1261030437330010129),(1743,8121016414),(1745,193520556802128),(1746,20805115929),(1749,210014908571687),(1750,7464179298092780476264407829102596),(1752,9335065932723052249140),(1753,1044962120431878255),(1754,8302016732800856170616),(1755,33551602609415338357899308),(1756,102762421355449467036540948),(1757,1585320401322582033),(1758,35737685041172),(1759,3969995446971783105689037527790831165535535170),(1761,175926222782481),(1763,123314344715804304164331586),(1764,6247705145133200958469876819853316),(1766,1139534415615606904),(1767,9445872500154973159584),(1768,3910998007541573992485),(1769,25636429875),(1770,54503702581409386520854173716939063300),(1772,633901772789642016570379354272),(1773,762603103095458516364614287380),(1774,1477220814515675153),(1775,12101501001654058950673),(1778,9076843046387410387110),(1779,139104060399804),(1780,238048294379556),(1781,2150098845719558045365482201071620),(1782,8449626716386238996644),(1784,14906410421716555046944),(1785,9445872502354197463202),(1787,5903647236802544189560),(1788,3468280652822080782356),(1789,10920801280799883444231),(1790,8302034753246343667857),(1791,74357719601440902302277839),(1792,83570937307169),(1793,1657385140105904173),(1794,1013429776953188485),(1797,436896997979660308),(1799,7220787912409933663550592340410414),(1800,1720571877619720230),(1801,1842030526073356337),(1805,1139532216055480440),(1806,67132261031769992436841700808414363654),(1807,1026935627428962436),(1809,6490633536406537375360736294912004),(1811,13134568224772870938629),(1812,1603340847749865477),(1813,65894242622850079749456006),(1815,8302034753246813429905),(1816,9076811512392852299977),(1818,1657384043412987949),(1820,71637304308265030409142420),(1821,14610744602581732540482),(1822,1139534414541824193),(1824,981902380739707084),(1825,9076870067984168173734),(1827,1108010317802823878),(1829,544992185129705489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2114059c12b0165 0x19543d7872100ee 0x1de42b884710b6 0x15e218ec9d30975) (w 0x36c4235847f0e02 0x211434c825307b2 0x1c8403b87e9051e 0x19543d1892d0f5e)) (q (w 0x216c59586111096 0x21121bec00710ba 0x1dc3f4828f15e2 0x2174003885b1656) (w 0x20a42e685a6872f 0x1f2c24a85d7086e 0xe3c3d587970dd2 0xdf41f58a3f0b12))) (q (q (w 0x15e43d68a2d0776 0xa3c4228699072e 0x1e8c49687af0e42 0x212c028884d0caa) (w 0x2cac1ec8db10c22 0x1c42e825310b6 0x145a1cec0770fd2 0xe744cf850705c2)) (q (w 0x28fc2c483970af2 0x211434c837d07d6 0x28b403b87e9051e 0x1e8c3d68721125a) (w 0x21346d886550f5e 0x212c028864d07b2 0x1c42e86111656 0x1e12983bb10b6)))) (q (q (q (w 0x21e432b87610f45 0x94c1dd800710aa 0x108c4ce400790b6 0x15b413288d080a3) (w 0x1adc5918b951aa2 0x24b43b8835b16fe 0x1ebc3d187ad0e42 0x1a03bc1a312ea)) (q (w 0x11342da4253867e 0x81461e8a18867f 0x18603083fe86fb 0x521cbc10d1761) (w 0xa921cec4630826 0xb5c18f43ad8d16 0xf4c06d431f8cbe 0x26418840db8c9a))) (q (q (w 0x24221e2c15f02c2 0x2b2455443e592ce 0x104e083801287df 0x107e25287a90932) (w 0x13d210ec5250439 0xb6455d4423827a 0x112e1a08006888f 0x113608e810b0025)) (q (w 0x22b2227c20509f5 0x113c45944638272 0x22c416881350262 0x113e1718833115a) (w 0x183410382850515 0x26f41454467930a 0x261430682070517 0xf4c2e2801289d7))))) (q (q (q (q (w 0x22400944f99802 0x4a27dc44302be 0x15c662b8d2b0306 0xdea2e2cc750025) (w 0xc2c2b8437b97ee 0xf342ab84688ae3 0x176e69a87f488d3 0x2302302c0f90d19)) (q (w 0x13f40c4460d9a6a 0x4440141818302 0x184669a88bc89fb 0x22f2343cd35117d) (w 0x2ff46f8468d9266 0x32cc18d80128d2b 0x1a7624785808d33 0x24c2371c5351341))) (q (q (w 0x70400347018346 0x1cd431785768383 0x1c160cd89708aef 0x15de1c981d90aed) (w 0x1cce16e810d05f5 0x302239ac32f1b6d 0x24a450d812303fa 0x1d2e09e80128e6f)) (q (w 0xc18084470609 0x86e168821a888f 0x1b9468d82031a39 0xb44196832f132e) (w 0x25aa372c2b50006 0x3404433474b8e96 0x1d2c09d896a8eb7 0x377c03387308e97)))) (q (q (q (w 0x34ac56f85c48e63 0x6bc4ef81110682 0x17165718b028683 0xd62088c111000d) (w 0x11ec38047618502 0x14dc48e4701856a 0x20c41c988328ecf 0x165423b825c8efb)) (q (w 0x2e545ab86290c4e 0x240c3cb8b230cf6 0x177c3048607125a 0x25dc38b87190e3a) (w 0x97615a800306be 0x1e0608384230025 0x170212ec1a304b9 0x307a3e5c5ff1b4a))) (q (q (w 0xa7406447cf9c0a 0x38aa14ec9ed0c26 0x1f762458485152a 0x22f23f1c00f1899) (w 0x130471c47e98272 0x5461b44c18c92 0x202654286b4900f 0x1a72403c019100d)) (q (w 0x275c403469d836a 0x1a760da869d159a 0x252a411c76309c5 0x1d8c23048278c0e) (w 0x391c411446187b2 0x1afc0958d4e8ec7 0x20a63308e409047 0x18cc3158cd70601)))))) (q (q (q (q (q (w 0x1f8e00a87e2907f 0x201a422c5ff1795 0x279a291c5230a6e 0x14c44034847865a) (w 0x2adc535484b8a3e 0x11ec426c12b0a92 0x214e67687c290a3 0x379242aca2f02a1)) (q (w 0x16c40fe875f04fe 0x334c48883bc90af 0x171460c43bd8256 0x1424071838690b7) (w 0x201a284c4c5192a 0x23e46dd485d8916 0x65c58e41a7834e 0x21ee0cd882a90f3))) (q (q (w 0x2e1243ec5351965 0x16042bd848b0aaa 0x7ec263448b98a6 0x2cea0fdc6610a3e) (w 0x4e441a48898146 0xe6c0ef8c909117 0x147e28f87b89133 0x253a3dcc85316fd)) (q (w 0x44c4c348538756 0x23660c6892891a3 0x20d2475cb370fcd 0x24e400348ed9a6a) (w 0x23ee2128b8491f3 0x19fc1ee83611709 0x34d441a8b830a4e 0x23aa1eec8431082)))) (q (q (q (w 0x26841ee883710c2 0x21864208d35106a 0x26ac30480691319 0x2dfc3f383690f8e) (w 0x2e54430803f166e 0x20dc41e882d0a92 0x1e9448189a107ba 0x20e432887a3125a)) (q (w 0x12c469a8835110e 0x1a642185351082 0x29721eec3cd0d85 0x1a7c318862f1b72) (w 0x3e43d289550f5e 0x17c46c385948d87 0x1d5e3ab88408b2b 0x19f432f865d15dd))) (q (q (w 0x1a7c41682e70b22 0x1e8c49689030f5e 0x19443d287570c5a 0x1adc31245919082) (w 0x20f42c887110c12 0x1e5c3d1892d06aa 0x1d5c32f85f10f56 0x19f22c8c8410ca2)) (q (w 0x1e8c49685910c2e 0x20da2c8c8410ca2 0x17b44218591082e 0x20ec2a483ee8b23) (w 0x1e8c49689c90776 0x23b21f7c8410cae 0x4ba35bc84107a6 0x1ebc35f883d105a))))) (q (q (q (q (w 0xfbc35b88310ee2 0x4be42086570f5a 0x20b403bc54900ed 0x195a1f7c657107a) (w 0x120421046b780ee 0xe945cb4421964a 0x218649d80068eaf 0x24263d789b10f45)) (q (w 0x1a08fc11f000d 0xb7400341cd839a 0x18240e3862485bb 0xc2e1858006838f) (w 0x902488c13d1351 0x1a498c23d05e2 0x79c00343498692 0x242e485800683cf))) (q (q (w 0x1a17ac2f5000d 0xbdc00342f985f2 0x46608c800685ef 0x1a17dc2fb000d) (w 0x46c00342fd85fa 0x41608280068237 0x1a086c10d000d 0x4840034115822a)) (q (w 0xbc617880068243 0x1a184c309000d 0x7ac003430d861a 0x24be497800683d7) (w 0x1a177c2ef000d 0xce400342db85b6 0x7b60f680068673 0x1a0f8c1f1000d)))) (q (q (q (w 0xb8c18941f583ea 0xc4617183108627 0x1a0fbc2e303ed 0xd3400342f385e6) (w 0x24d64d28006869b 0x1a170c2e305c1 0xd2c003493995ea 0x24ee57e80068697)) (q (w 0x1a49ecaed000d 0x2af4003494396e6 0x256e5898006929f 0x1a2e1c5c3000d) (w 0xcec003496794a6 0x26364c880068677 0x1a4c8ccc1000d 0x326400343298652))) (q (q (w 0x265e4cd80069327 0x1a190c321000d 0x714003493f927e 0x3ae17180ea838b) (w 0x1a4cdca9b000d 0x34a400345058a0a 0x269668c8006933f 0x1a4d8cc65000d)) (q (w 0x20bc00349bd9a26 0x136e26d8006905f 0x1a4e2cc13000d 0x27c4003469b8d36) (w 0x1f7e3ef800693af 0x1a19ac335000d 0x2e2400349df989e 0x27b6509800693cf))))))) (q (q (q (q (q (q (w 0x1a057c0af000d 0x2b5c003497d92fa 0x87e10f800693e3 0x2a82509ca51000d) (w 0x1dfc0034a1d85c6 0x287e66c80068eff 0x1a09ac2e30269 0xb8c3874a2596d6)) (q (w 0x281650280068e1f 0x1a1d8c3b1000d 0xb8c5d046af8d5e 0x16f62de8006945f) (w 0x1a26ec2e309b9 0xb8c55243438686 0x199e3338006946f 0x1a408c811000d))) (q (q (w 0x144400349999332 0xebe1d780068a23 0x1a4a9c2e312a5 0x42400341c98392) (w 0x28ee62180068213 0x1a0c7c18f000d 0xb8c0f240118022 0x55e0ab800683cb)) (q (w 0x1a163c2e3058d 0x1b1c003415982b2 0x15c62b880068d8f 0xf1227ec4fd000d) (w 0x1ccc00343c585c6 0xe5e1cb80068e67 0x1a4edc2e313b5 0x130400343418682)))) (q (q (q (w 0x28f669880068983 0x1a171c2e30ead 0x274468b40079262 0x18cc52e439b8736) (w 0x8c01087578976 0x33f441486708047 0x14bc33f83470d96 0x180435d4829836e)) (q (w 0x20a41b549318b0a 0x3ec0eb89809053 0x1ebc37485d693a3 0x1eac3cb87ad145a) (w 0x2e6a524c64f147f 0x14cc4034a4f821e 0xaa44bd45218a42 0x4ac4844a51840e))) (q (q (w 0x31d43b94a538caa 0x1b2c67e880694ab 0x1fb444b46cb8cfe 0x121442e47ed810a) (w 0xb6c19c82fa90bb 0x2b346da85808673 0x144228ecc530a3a 0x16242e583f907ae)) (q (w 0x19145e145819022 0x100c02a89c50a22 0x2bea1fcc81107f2 0x48401e84c90e82) (w 0x1326408889703ea 0x13e2288c5410e29 0x1a42261c3d30986 0x16b227cc9071bf6))))) (q (q (q (q (w 0x13343228117146e 0x2f345614715898a 0x17862f088968e83 0x2ac405e8cb1133d) (w 0x207447184a5073a 0x2d5a05ecd450aaa 0x273468385930aa6 0xc04316863105ae)) (q (w 0x1e8c3858903125a 0x235c32887af0f4a 0x14241ea84e30246 0x18dc26284c7071e) (w 0x155440e88e3017a 0x221c25284ed1a8a 0x17fc15d40bd8006 0x3843bb805708d2))) (q (q (w 0x238c091802d098e 0x13a42428779079a 0x2f4403402d894a 0xb62528965005a) (w 0x139a02bc4a512c9 0xe7409f881700a2 0x2be400a40519c62 0x4f400ac3d509d2)) (q (w 0x41c1ab84c5070e 0xb425281431af2 0x323c400402d80ae 0x1c5c2068872817b) (w 0x334c477890f052a 0x42c65982830fc2 0x48c05e84df1af6 0xb40e68057002a)))) (q (q (q (w 0x1440858cb30026 0x15c252802d0216 0x73a016c5291342 0x205c1d5405188c2) (w 0x15e252835d193a 0x2f60e6828310e5 0x21ca070c2990a29 0x3bc51e40bb8176)) (q (w 0x26c209fc14f16de 0x15245ed42958376 0xd5e0ec80668577 0xc0a0c5c18b0601) (w 0x57a1c3c203026e 0x1d7a1cec089027a 0x1a7c1238bbb065e 0xd6c4948888848f))) (q (q (w 0x16ba234c7210e16 0x17aa26fc5d103da 0x139e50c862d17f6 0x2d02274c2050c02) (w 0x31ca284ca1b0c02 0x25245bf46378346 0x18045a547778ace 0x20761448d089023)) (q (w 0x17f2444c6b71179 0x2040b148d78cd6 0x332418087d70246 0x7d416782dd0ee6) (w 0x264417e82f7106a 0x231c32987af0e16 0x59a040c32b0222 0x4440ae47738222)))))) (q (q (q (q (q (w 0x2044638849032e 0x1e624a4c5050dee 0x50402e823b0542 0x7b428286f71292) (w 0x231a02ec081118e 0x17441a89cf12e6 0x7d452a405d8102 0x242c22582dd0d5e)) (q (w 0x6bc02e88670222 0x22f202ec05d10ce 0x44c5e14081966e 0x1cac2358a408a0b) (w 0xeec02583c907f6 0x2f2c2dd8a810a8a 0x2724300820513ba 0x2f5a2ddc3e7125a))) (q (q (w 0xffc201843513c6 0x16ec46085cb05c6 0x230c28284a70fa2 0x1ebc3858835102a) (w 0x19443d587970f46 0xb8e0ba83a507ce 0xdbe0b1836f0621 0x7cc2d6827d0079)) (q (w 0x12943d3836e807b 0x23044fb88cc83e7 0x2a0410281af06ca 0x1ebc3d1870b121a) (w 0x9f625284970ca2 0x9f409181af02bd 0xb8c308427d91de 0x204447142e39a6a)))) (q (q (q (w 0x9f43d082e306cb 0x12940f983bb00d2 0x117c1e884190712 0x364c20185cb07f6) (w 0x341d281750fa2 0xc443d3875080d3 0xfec1e8838900d2 0x5d43e88d93074a)) (q (w 0xbea034c00d094a 0x1a40fa83b111ae 0x10641c48785007a 0x1914324841107a2) (w 0x5d400687d107f6 0x14cc3f1403d874a 0x359c0ba84a7007a 0x1164007403d874a))) (q (q (w 0x233472587d8801f 0x11640f28501106e 0x142c21a87e3090e 0x3401e87dd08d6) (w 0x359c4778175094e 0x11643f14069874a 0x17444ac83ff086e 0x1f442538645074a)) (q (w 0x79601e8175001a 0xffc0758a15001d 0x1c54511400f8c8a 0x19043f1884b086e) (w 0x1c5433940eb894e 0x15042b5862483e7 0x14d40f9427d8c02 0xadc3ca41f38c82))))) (q (q (q (q (w 0x34d441a87d70ca2 0x1e4c102851085c7 0x238c3f082b70c4e 0xb8c463884111a6) (w 0x3ac24381f30bda 0xe94034800f0b96 0x1f7423587d1094a 0x5d4253800d007a)) (q (w 0x6ac13e400f83ca 0x142c235890b10e6 0xadc47188d3118e 0x2752034c8410fc2) (w 0x192c41b88cd1622 0x3ae285846b1216 0x20d4460860106f9 0xffc2e5806901d6))) (q (q (w 0x10d43f1848708b2 0x1f740f2800f131a 0x129c25287d1007a 0x5d41d2800d0c92) (w 0x149c308400f8a0a 0x12a425387e2807b 0x3ae59b87f480d3 0x21ca0bac139118d)) (q (w 0x6ae00788010336 0x6ac1aa89a711dd 0x12ba0d5c00f1002 0xdd4471410b8216) (w 0x243449686fc83cb 0x20040ce81aa83e7 0x42c00941ab801e 0x2a22171c091010a)))) (q (q (q (w 0x332c463812d17aa 0x142c0d5800f1002 0x2fd21b7c52911a6 0xdbc077811d034e) (w 0x142c29488d30216 0x1f84032800f1002 0xdbe2408e0a834f 0x234c67e867f11dd)) (q (w 0x231c3f080ef06de 0x200417181a7110e 0xe940d384cd001e 0xdbc46341a785c6) (w 0x69c290878485c7 0x285426e89f486df 0x17dc477437d874a 0xdf41fb838992a6))) (q (q (w 0x225c0458055074a 0x69c29080e9023a 0x201a02ac36f023e 0x69c1d28055182e) (w 0x1543228c5880ab 0x23ba02ac1a70a42 0x1a840a540e98a6a 0x238c09882d1040a)) (q (w 0x22c5fa82c70b96 0x1a6425088c701de 0x3a444384c5099a 0x1940d583a50216) (w 0x24ba08ec00f1002 0x69e1d284df111e 0xad43f0848104f9 0xfd442088e30fda)))))))) (q (q (q (q (q (q (q (w 0x28240d385cb07ee 0x14d4324864511a6 0x2f0c4c3850b0a52 0x332c463810b099a) (w 0xe94439811d023e 0x150c1f0410b8356 0x200466588c7025a 0x120403281ab001e)) (q (w 0x6dc46981b30fc2 0xb8a08ec10b00aa 0x474077817b110e 0x6dc0d988d30fc2) (w 0x3c400810b00aa 0x33c421f834280ab 0x42e2548999021a 0xf5c1d1821f1411))) (q (q (w 0x287c2d3810b112e 0x1541d285890b96 0x3419a884103ca 0x42e007880100aa) (w 0x231c08ec11f1995 0x1322085c10b034f 0xfec29389d907a2 0x1541d2851910ba)) (q (w 0x190419088ee83cb 0x42c46981e518b2 0xad40988a4a8217 0x16042e888e31082) (w 0xb442e88c707f2 0x20041d2800d0a32 0x42c43981ab001e 0xe9408f84cc84fb)))) (q (q (q (w 0x42c1178872858f 0x3c400827d11a6 0x10fc505410b834e 0x21042e884df140a) (w 0x1541d282c70216 0x48403088968217 0x9cc17d8733000e 0x1e21f85fd111e)) (q (w 0x1ccc0908d2d112d 0x1863358e1b05f6 0x137c6f68647000e 0x1541d285d103da) (w 0x223c08f82fa800f 0x10fc02a83a500c2 0x7c429a85fc80c3 0x27d2030c43f00c2))) (q (q (w 0x135a117c64705de 0x8843f0427d8776 0xff423584870ade 0x234c2858e1b04fa) (w 0x238c66588c711de 0x16bc2c481d105e2 0xe9411780610b4e 0x1540d5800f1002)) (q (w 0x1c42081e50216 0x3c1ba880080c3 0x1c42081e511a6 0x69c03085cb11c6) (w 0xf442f04007858e 0x1914254838900d2 0x17441fd800718b2 0x234c28c885d0806))))) (q (q (q (q (w 0x234c29483a500aa 0x18943cd814a80c3 0x180403a82b70246 0x238c42087e109c6) (w 0x1744235848708b6 0xf341ff83fb0b96 0x332c44380ef1c36 0x6ac0078801074a)) (q (w 0x2dda02ac8ef00aa 0x1d3c6a887c11a8e 0x7cc26a8c5f0ed2 0x4b41e385410c02) (w 0x15b42388429093e 0x12c43b485410ad2 0x1840d588e7112a 0x23bc003813511c6))) (q (q (w 0x154463800f1002 0x24b44868a4480c3 0x23bc003813511c6 0x154463800f1002) (w 0x44c05f400780c2 0x1ffc3f3400f894a 0x210a030c00f00ab 0x21ec2bd80758cfe)) (q (w 0x14e4095814d032e 0x195c3d786bf00c2 0x3084077800f0fce 0x1862528c21098e) (w 0x31f43e4887902dd 0x210c1ae8527071e 0x28b403082af01de 0x195c3d787ad0d7e)))) (q (q (q (w 0xb4418800f0fce 0x114349406191da 0x20dc68088ea817f 0x210c69a883500c2) (w 0x11ec4a540619082 0x19c419583e48217 0xa3c33f83210fce 0x4b603088331082)) (q (w 0xd62085c1a90215 0x4d6158862104da 0x12ea0d3cd9f1081 0x17dc5c241ab892e) (w 0x196c096884283cb 0x15602a884083e7 0x179c32d86070b0d 0x2832110c92d0ce6))) (q (q (w 0x2654132822f84c6 0x187c3138607103a 0x14341a382210bda 0x20dc23d8a750ace) (w 0x20b441e828f172a 0x25543d7869f11da 0x1dc43d1892d0f4a 0x193c3d587970f5a)) (q (w 0xb4442080611066 0x1d7c0688dbc8443 0x22dc5ca8049048e 0x24b43858a8505fe) (w 0x162c416883d05a2 0x210432787af0f46 0x23fc110427d834e 0x1542c5827d1056)))))) (q (q (q (q (q (w 0x20c432787a3125a 0x88642181a71082 0x97c2d08213039d 0xb6c0f8867307be) (w 0x242c4f886671476 0x25040cb8dd90222 0xa3c1a3830b106e 0x193402a8589100a)) (q (w 0x20ec420883111da 0x250202ac843034e 0x20ac42088310346 0x23ec376405580aa) (w 0x205c2e486d907b2 0x17fc30381fd0416 0xda409180490cba 0x2a1445b867b0cfa))) (q (q (w 0x20f41108055106e 0x23b43268589105a 0x210432787a3125a 0xdb202ac1a71076) (w 0x184601819103fa 0x217442d41f19082 0x19342e585891a8a 0x7c402a422187a6)) (q (w 0x20da02ac1a71076 0x7c602a82210a92 0x2e12110c54900a9 0x19342c485f7055a) (w 0x1ebc38581fd1086 0xf642e088410c9e 0x9f632685890b7e 0xfb423f80650d61)))) (q (q (q (w 0x19543d68a2d07d6 0x20c410a828d052e 0xeec2e08ad91082 0x2ef401d83f30b7e) (w 0x9f42d385a9071e 0x16242df806103e2 0x3074302403b8c9a 0x204c176801d0dd6)) (q (w 0x18844ed844908ea 0x20f42f685f70c3e 0x1a7c421858b105a 0x32043d587970f5e) (w 0x194c3d2895501f2 0x85603088331062 0x16a41c781d10ead 0x1a7c10a80f90b4e))) (q (q (w 0x194c3d289550f5e 0x287210ac0611066 0x11ac126861f0bda 0x6ec0b785790c26) (w 0xa3c415880b0f92 0x1eac3cb82150fce 0x15429c88430ca6 0x21040f888310b12)) (q (w 0xec2ff8221106e 0x35bc40b83ae842b 0x11841ef8d4b0246 0x19342c488050ec6) (w 0x194c3d1892d0bfe 0x7c402a85391082 0x85401d8221106e 0x79433a403b9086))))) (q (q (q (q (w 0x210c1a3867f0a2e 0xb3c0fe85c907b2 0x352c18083050bfe 0x162402a8549106e) (w 0x24b43d7870b0c9a 0x48c42086570f46 0x1d2c05987e683cb 0xf644218517075e)) (q (w 0x17fc16781fd0b92 0x352c4948301060a 0x20f409181e51056 0x15429c882d100a) (w 0x1c2c390864d0b12 0x195c3d1892d0f5e 0xebc6b741e59082 0x145c2e483df07b2))) (q (q (w 0xc142ff82cf03fa 0x20146a589290602 0x19342c480550a72 0x1e8c49687af0e16) (w 0x79442081f10cae 0x19d42d08966842b 0x886341834d0222 0x25ac40b83d9075d)) (q (w 0x14e4402822109c6 0xec326858900aa 0x4ac3f3422183ca 0x1a0a110c2150442) (w 0x35dc2f6865b1a72 0xcac13f8d0b1a0e 0x91e2c58bbb048e 0xe443c785f51a15)))) (q (q (q (w 0x12ec36b832d0ebe 0x12746e4880f1b7a 0x124123800101a2 0x8541108a1b05a2) (w 0x20b4402883d1086 0x1a7c38585b10b16 0x24b43d289550f5e 0x195c3d587970f46)) (q (w 0x18441981f11062 0x1bb2000c82b1082 0x82c36c838519de 0x85617f83010092) (w 0x20dc17d867f1a85 0x20cc640853b01de 0x8861a3805500c2 0xd1c17d81f512d5))) (q (q (w 0xdfc01f810883eb 0x8840fa80ef0976 0x18cc16c867908a6 0x201441e82cf0c5a) (w 0x1e944aa80550a72 0xec32b87a3125a 0x18441981f11062 0x210c00081e51082)) (q (w 0x34ec53f81768077 0x2e12110c47b0a8a 0x19d444985f707b2 0x88441b867f025a) (w 0x20f428b81f501de 0x15429c882d100a 0x255432685890b62 0x1e5c3d1892d0f4a))))))) (q (q (q (q (q (q (w 0x41a381e50f56 0xc0402481fd1086 0x1ebc385803b05fe 0x20cc0f888310cae) (w 0x14e45e2884100c2 0xee0f2864d00aa 0x114c5c284250429 0x224c33c8d0707b2)) (q (w 0x20dc09681f30cc2 0xb4450d81fd0a92 0x20b441e88430076 0x1c2c2d880550b16) (w 0x1e8c49687a50f5e 0x210403088330cae 0x1ca458440018002 0x20ac33f8ac68077))) (q (q (w 0x38bc3f383db025b 0x1894235847f0f92 0x1c84300826d04ce 0x193c3d587970f5e) (w 0x7c24e824e83cb 0x12fc25b83f107d6 0x177454f839108ea 0x210c0f286ef0de6)) (q (w 0x255429c882d107a 0x193c3d68a2d0f4a 0x4b20f2c0611066 0x11fc4ca87c91c6a) (w 0x187c421846b08ea 0x14e4416883d03ca 0x1eac3cb88370c02 0x1542a4854d0c9e)))) (q (q (q (w 0x441d88410b16 0x2102096c0550aa6 0x7c64df81e58c9e 0x20ec3008bcb0f7a) (w 0x71c69d85ea83eb 0x1e8c49689c90c02 0x20aa0e3c7ab0f2e 0x342c0f9c67903e6)) (q (w 0x1eac3c6892d0f2e 0x11d4420864f0f46 0x91441d8601105a 0x154c2a68549106e) (w 0x15400081f5025a 0x71c0f242158b16 0x20ec0fa812d042a 0x5fc424412d8002))) (q (q (w 0x15342a9840e82ff 0x18a439486ba83cb 0x7d65e586790496 0x7d40e3842b1a15) (w 0x27243d78721026a 0x1eac3cb87a3125a 0x20dc30081f30c02 0x24b42a4854d0aa6)) (q (w 0x20b441e86510f46 0x20ec26780550b16 0x6420812d0002 0x15400085511069) (w 0x286c02489288003 0x4b6297884280ab 0x31bc41d41c78002 0x368c0f8876c83e7))))) (q (q (q (q (w 0x71c41b850b08f6 0x2102000c0011062 0x31c43d141f187de 0x8862d98840842b) (w 0x172c28a83d300a1 0x20ea000c0010b12 0x7ca000c0010442 0x1e8c49680010c9a)) (q (w 0x34d441a88410ca6 0x71c41b40019082 0x329441540018002 0xd40c483671082) (w 0x351455540358916 0x43a0883880a3 0x1440e3c3bb1082 0x3514613883b006a))) (q (q (w 0x2b3c0568b850aaa 0x409d8745012a 0x6c40968b7907ce 0x71c41d403598f6) (w 0x138c29c81a680a3 0x1d14600883b00a2 0xd60d880350886 0x20ac19588b705a9)) (q (w 0x24b4421867f0ce6 0x19443d787a30d3e 0x14e41fd88410876 0x540778111152a) (w 0xe7457c84e30586 0xfc1ea813d0112 0x6c4096848b006a 0x441c882d107a)))) (q (q (q (w 0xc9c2438c28806b 0x4c3a5813d000a 0x20ac3e4834714d2 0x201441e86b7194e) (w 0x30041e9864d105a 0x432b87ad0ee2 0x210c0308035106e 0x15146cf40519082)) (q (w 0x20f43008a8b1442 0x16141f384cf105a 0x24b44e4883b1072 0x195c3d587970f46) (w 0xd441b800100a2 0x27e43d740519082 0x20ac3e488410cae 0xd441b81af035a))) (q (q (w 0xd40f88836815b 0x31ec52189ea834f 0x159c3e4846b1852 0x14dc1e68549194e) (w 0x1c2c3b888430a46 0x210432887af0f5a 0x1840d3882b0ae2 0x142c01a88370002)) (q (w 0x1bb201ac0ad00a2 0x1a8c2b6861f08a6 0x38a4286807f0842 0x2ecc5b6837b0082) (w 0x240c4aa87af0d7e 0x2e4c3d587970f4a 0x10632b87ad0ee2 0x1eb44e4877104a9)))))) (q (q (q (q (q (w 0x1462c286010f46 0x1fe2a489371081 0x185c2c984b50081 0x152451885690ada) (w 0x20e4416883d00fe 0x1e9448183e70002 0x20cc32b87ad0ee2 0x210401a87e700c2)) (q (w 0x10407b881880ff 0x1c2c518856d0c2e 0x2e9439f86310f5e 0x2ccc3d1892d0c52) (w 0x7f43d687711726 0x4bc32685ff0b92 0x14441d807f0b06 0xd43f388410cae))) (q (q (w 0x441c84cf07ce 0x20f441680611066 0x1fc31486030a92 0x210432b87a3125a) (w 0x10601a87e7033a 0x6dc09680750915 0x2eba028c041106e 0x35ec3e48727034a)) (q (w 0x197441240758a72 0x1f1c47f8b3b0c0e 0xd6c0bf867d0cf6 0x1d45ca88b710f6) (w 0x1c844aa8903125a 0x194c3d787a50f46 0x20ac421852f1082 0x1f9c020883700a2)))) (q (q (q (w 0x20e4416883d006a 0xd603088330002 0x23fc59d82e516d1 0x21ec1ad817f0f8e) (w 0x1ebc390882d107a 0xd543d2890312aa 0x1e8c49688b7172a 0x20e403088330cae)) (q (w 0x10601a88310002 0x1b0c0f0802516d1 0x25542c9859b0c5e 0x102028c7a51206) (w 0x25543be8bdd09de 0x20e401a86570f4a 0x1d603088330002 0x1fe5ab82a919d1))) (q (q (w 0x1fc685896900a1 0x1eac3cb87af0e42 0xeec51c407f8cae 0x160c34285bf015b) (w 0x240c4aa859300a2 0x1463d68a2d0f4a 0x17bc30b86ed0075 0x17fc41d864d00a2)) (q (w 0x1fc32f8bcb1236 0x24b4267882d107a 0x195c3d68a2d0f46 0x441c80611066) (w 0x14623d88128077 0x17c41588c1b0c4e 0x1fe32b87ab0f2e 0x1fc01d86f50081))))) (q (q (q (q (w 0x28b42ec877d00ea 0xd441886570f5a 0x18441980011072 0x19f201dc83d105a) (w 0x24b43be86070dea 0x195c3d68a2d0f46 0x18400088391062 0x2f7427786768083)) (q (w 0x18941548b570cba 0x1a4a03acbcb0c3e 0x841558c0b01e6 0x1b442c18cad0b26) (w 0x1934394872f0b7e 0x17fc300883b1612 0xfac02283bb00ea 0x20cc416883d07e2))) (q (q (w 0x441c84cf00c2 0x22dc4e5899480eb 0x4b47178539172a 0x11d423f88370f92) (w 0x10403a846b08f6 0x17643be882d107a 0x24b43d2890312aa 0x1e5c3d68a2d0f46)) (q (w 0x20c403086570f56 0x1f9c0008839006a 0xde460d403b8076 0x20f401d85f100fe) (w 0x195c3d1892d105a 0xd441880611066 0x20da01dc0011072 0x11ec42189670cfe)))) (q (q (q (w 0x2da4313844b01de 0x142c0e8826303ba 0x164c60d859b0c5e 0x240c4aa877d0be2) (w 0x195c3d587970f4a 0x20e441880611066 0x12c18140418002 0x1a1400b8a39009a)) (q (w 0x1f7c0f087e70daa 0x20cc0008839105a 0xfaa00bc02500c2 0x11ec5018d11017e) (w 0x210c3f3828f106e 0x9400b80f901e6 0x18bc2858d7116d2 0x306c2cd86310c52))) (q (q (w 0x1df4416883d0b26 0x240c4aa87af0e16 0x195c3d68a2d0f4a 0x20e441880611066) (w 0xec41580410002 0x9641554017806a 0x842c8854517fe 0x2554416883d0b1a)) (q (w 0x18441986570f4a 0x10600088390bde 0x9643148b010e7d 0x20f40208bd10b32) (w 0x1e8c4968903105a 0x1e944aa8b630bde 0x11ec1f58a03008a 0x195c3d68a2d0efa))))))))) (q (q (q (q (q (q (q (q (w 0x20cc41880011072 0xacc3f3404180c2 0x142c5808b690fbe 0x2f8403386290c5e) (w 0x1df4267882d0b32 0x240c4aa80011072 0x28b43d1892d0f4a 0xd441886570f5a)) (q (w 0x1aba03ac0611066 0x302c34287e70222 0x1d40e8858d0042 0x280c1f580450082) (w 0xd1c20b883708f6 0x20ac00b85ed1086 0x25543be882d0076 0x1eb451687a51206))) (q (q (w 0x20c403088330cae 0x60008839006a 0x210200bc0fb0735 0x318c33940018002) (w 0x19a01ac65b0c52 0x222a01dc9550946 0x122427f40018002 0x17dc1b1829b100e)) (q (w 0x19d41608a250cc2 0x3433f8a7d132e 0x20a2020c347037e 0x6dc62940618962) (w 0x1d633f8e3d064a 0x6dc67e407f9052 0x1fc096c5270cfe 0x69628c8c96825f)))) (q (q (q (w 0x19fc28f885d0ab5 0x19fc09781a50a4e 0x203ac07f00ea 0xa3c414407f861e) (w 0xc520d2c12d025f 0x69e0d28d330fca 0x15f42f6846b14f5 0x19fc29781b7082e)) (q (w 0x1eac3cb8be50aae 0x71e0d2812d0caa 0x17342df860f1be5 0x7c63f287f90b12) (w 0x320c2c980ef1595 0x6dc20b83470bda 0x7c42c583930a5e 0x71c3fd864d07b2))) (q (q (w 0x1e944aa8903034e 0x1d43f8867f0caa 0x4b40d28be50fe6 0x4be096812f1002) (w 0x373a0d2c12d1819 0x65c0cc87e10912 0x4bc33f88b914be 0x4b60d28557025a)) (q (w 0x4b60968283025d 0x4be28382e10a2d 0x1d720d2c5550f61 0xd1c33f85270872) (w 0x69c5598806834f 0x22e20d3c12d0cfe 0x7c60cb81c794be 0x7ce67984f30bf5))))) (q (q (q (q (w 0x17dc3388661100d 0xddc032835303e6 0xb2420b8347029e 0x438487e10d7a) (w 0x71c1de8cd30332 0x373445c80f90256 0x4b403a867f1152 0x66640081a703e2)) (q (w 0x6dc64180ef16d1 0x1fe41c985930c5e 0x14ac33a85ed0bee 0x1e9448189550cfe) (w 0x19543f983470fe2 0x19c20d3c075034e 0x69c403851b0cc2 0x33b4096867f068e))) (q (q (w 0x6660cc86550f5e 0x19fc33886610d95 0xa3c0308b17037a 0x4b61a3812d0332) (w 0xc2c4f6811908c5 0xa3c0de80610816 0x2c0204199825a 0x269413d866302e6)) (q (w 0x265c33a83291426 0x19fc6cd852f0faa 0x3bc0a88197068e 0x2274000807b029e) (w 0x6fc42a400b8fe6 0x1fcc00589e7032e 0x4b445c8199173a 0x6643f9812b00ea)))) (q (q (q (w 0x10622e8dfe8017 0x2c096867f1379 0xd1c0db86ca8017 0x1d6297867f06c2) (w 0x4b600184f90de1 0x2e005807500c1 0x2a4400180b317c9 0x193c3d787210016)) (q (w 0x4e405788c3181a 0x16f4324893e80c3 0x2cc3fa4075861a 0x231c32787af0e42) (w 0x2c00188c310ce 0x18429380750272 0x5144244061869a 0x2d843488e1d179e))) (q (q (w 0x1d646180031252 0xe3c1c9881b1159 0x23cc32089ac815f 0xaac19588ad0226) (w 0x5162f688c305d2 0xa8437b85d30479 0x5463d48b2f0952 0xd640cf861d1ba9)) (q (w 0x3cc34486a31092 0xb940fe8151115a 0x77c0a280ef05fe 0xa8c5f08c4103a2) (w 0x109c14187f5015e 0xf9c00185b10b0a 0x255438587210432 0x1e8c4e487a51206)))))) (q (q (q (q (q (w 0x1ebc34f87ad145a 0x115403082d10caa 0x5160ba86870016 0x10e021804d1471) (w 0xc02187611ab1 0x67c03e8a38809b 0x1a8c20289750796 0xec39787650502)) (q (w 0x1340e18d590d12 0x5c0798a1b0086 0x1c2c390855d0006 0x1eb451687a512aa) (w 0x1ebc34f87f5015e 0x5e00584550caa 0xcac1728cc30ce5 0x10e02a8d588077))) (q (q (w 0x2c0018b2f0502 0x1f6168822a809b 0x283403e81df0099 0x1ea43208a1b0076) (w 0x3bc00b88ad0a4e 0x240c38587210432 0x1a7c3fa80af0f4a 0x131a00bc6550f5e)) (q (w 0x6c429781131ac6 0x1bd43a184f68077 0x164c21884d90a26 0x2da425f862f0936) (w 0xcac196803b115a 0x1fd4057801705d2 0x240c4aa855d0006 0x28b43d1892d0f4a)))) (q (q (q (w 0x1ebc34f8c770f5a 0x115403082d10caa 0x230c0ba86870016 0x17b46854017828a) (w 0x207433c865b0ce6 0x14bc50d80550ebe 0x24b4385832b065a 0x31dc3d587970f46)) (q (w 0xb4432a87af0d3e 0x136461800b08aa 0x2cbc140805500e9 0x1343f780f51436) (w 0xb4410c8145002e 0x1c2c390800b08aa 0x1a1c32a87af0d3e 0x1c2c3d9806102ea))) (q (q (w 0xb440ba86550f5e 0x10e4354401780c2 0x136293875d0ce2 0xf9c606826f118d) (w 0x6c45094061802e 0x1c3c00b80758222 0x27242ae8ad10c1a 0x1a1c00086550f46)) (q (w 0x249a03ec061002e 0x1a7c37480010dca 0x1f445680751186 0x115434386550f5e) (w 0x1d60058061002e 0xad4597832b0075 0x34d432887af0e42 0x5c000845500ea))))) (q (q (q (q (w 0x1eba01dc00b00c2 0x1fd4328807b1046 0x2c01d800108aa 0x4fa03ac01700c2) (w 0x4c403d844f0d7e 0x9bc32a8be50f5e 0x18401d80751266 0x5e1f380170002)) (q (w 0xee09e896f1151 0x1863378b650ce1 0x1d60ce812b1225 0x243c4968dab1435) (w 0x23c041889680fb 0xa8415a80c30002 0x23e3418ccc8107 0x18044e4892d1c21))) (q (q (w 0xfac00f80be815f 0x124453401f87e2 0x18b431582ff0976 0x1ebc38589090cf2) (w 0x1e8c49687a512aa 0x1f5449987d6817f 0x3d605786de8187 0x1f1a098c14707c5)) (q (w 0x240c00189f103a2 0x193c3d1892d0f4a 0x231c185805d117e 0x20ba09fc5491192) (w 0x256c0a084db0d36 0x296c0b08c750d8e 0x22f44da81111052 0xc2c1aa805d027e)))) (q (q (q (w 0x14e09e8052827f 0x166a0a0c2430001 0xd1c17b41459316 0x5461858340828f) (w 0x226a0ccc3b907b9 0x191c17b41a78c8a 0x6fe0f68000836f 0xbe209fc151027d)) (q (w 0x225a082c10505ba 0x1cc20a8c13b027a 0x140cc41c78726 0x6e43ac41df864e) (w 0x7b632182f68373 0x4a09fc139027d 0xbe63a8167005e 0x363a043c0870001))) (q (q (w 0x2b3c0c180130276 0x7ce442866c83e3 0x4a110c23f0001 0x7ec4ce422b9802) (w 0x7ee1ea84a51706 0x8fe0d781831aa9 0x24a2121c0250b2d 0x39c0c04245961a)) (q (w 0x39e12883490152 0x22820c0c1a3180d 0x13844d181fb0932 0x19ca0fdc4a500be) (w 0x10543b342478e46 0x6600c87e28497 0x293a0a9c1ad02a5 0x343a5408d811a))))))) (q (q (q (q (q (q (w 0x35e1c180d6849b 0x8a127c0fb1131 0xb14000402381ee 0x79e0f3800081ef) (w 0x212ac2bd0001 0x173400042638592 0x9b62e8800084cf 0x2137c5cf0001)) (q (w 0xafc000427b8612 0x8d611a800084fb 0x2116c22d0001 0x27400040998132) (w 0x27e04f8000813b 0x2049c0930001 0x7ac000408b8116 0x836106800083d7))) (q (q (w 0x2107c20f0001 0x7a400042118422 0x7be0f7800083d3 0x204bc0970001) (w 0xc3400042338466 0x8ee11d80008503 0x2120c2410001 0x8640fc4001847a)) (q (w 0x7de10c81f683f3 0xb2a11ec219062d 0x8642ec428d8432 0xa8e10c85d4852f) (w 0xc42050c2190141 0x1c8405942198432 0x16aa155c6530f5e 0x27c1ff42ad837e)))) (q (q (q (w 0xace6f487ae855f 0xc4388371044d 0xafe2a48ca0857b 0x29c046824b0765) (w 0x2360d681510276 0x142c0e380e91171 0x2940d080c0814f 0x346c07780a70312)) (q (w 0x1b9c19589b30d5a 0xadc6c486fb0dc2 0x76423e807905a2 0x74412c82ea814f) (w 0x7f410480010dde 0x286c15082b1065a 0x1a7c4fd835b1876 0xb440d187210e16))) (q (q (w 0x239c04f826d17de 0x25e44fd40c1912a 0x30606082b519ca 0x322074c5570349) (w 0x7da027c0cd009e 0x24c55c40338066 0x69601281e28193 0x71e494812315a5)) (q (w 0x14e4314872509c5 0x24a46cf86790246 0x24b44e487af0e16 0x7de30086510f46) (w 0x8640918087138d 0xcbc4b6424b9252 0xb1604c81648583 0x15e2163c0fb1ab1))))) (q (q (q (q (w 0x307c00942c99862 0x162414c845d0b8a 0xf4c32685150b96 0x3b60b680ec8533) (w 0x153a0b6c2a10001 0x2a1a165c3d70422 0x7be133858903de 0x2b9a029c07f00a5)) (q (w 0xb5649689ab178e 0x2334171cc010531 0xbbe0998dea85db 0x35606a853906d1) (w 0x69c19342f1840a 0x69e326842307be 0xbf2181c1151275 0x89a08ac11503d6))) (q (q (w 0x1dea07ac2b501ea 0xc260b08165010e 0x882185c09302cd 0x1e3210bc141042e) (w 0x2640ae430d88ea 0xa40138988861f 0x6060c0835e804f 0x2192159c2b30ca9)) (q (w 0x339447243118016 0x17e40f485a8862b 0x21c049801283d3 0x9cc13c8140862f) (w 0x9e62a588a484e7 0x103a187c0ef061d 0x12d400f43219c26 0x84501432581e6)))) (q (q (q (w 0xdca194c69306fe 0xca4688433584ca 0x1c2c46c43298a1a 0xd0669286550f5e) (w 0x8424d805107e1 0x9c4c084bf0976 0x1ebc34f800301f6 0x1eb451687a512aa)) (q (w 0xc0e540218caa 0xd26278841c8397 0x23921a0c3410acd 0x66c0e5406b80d6) (w 0x176140805c8397 0x32c05580b5100d 0x122440340b5809e 0x280a1a9c0b5091e))) (q (q (w 0x27ca013c0271306 0x11c42a34361835e 0xd8c3868df086c7 0xc3d787211726) (w 0x68c3d687711666 0xdbe1cc8d2686cf 0x1dca0b6c1fd02d9 0x1940a043718362)) (q (w 0xa041b843738542 0x2ccc0924371813e 0x1afc0ce89c306c6 0x4963d687710f5e) (w 0x4921bac263195d 0xea411540238046 0x8441e9826f055e 0x11ec6d641258322)))))) (q (q (q (q (q (w 0x1ebc34f8003004e 0x1eac3cb87ad145a 0xb6c17a43778ca6 0x10ec1a182fc86f7) (w 0x6fc2d485ab0072 0xd0e13d858904ce 0x188430f82a11201 0xdfe0d68c2a86fb)) (q (w 0x7fc49482ef0435 0xb4438583871436 0x2e4c1b1842e85df 0x46c58282fa86c7) (w 0xa46148828c8237 0x28ea1c1c93d0071 0xb6c33243858212 0xe1622583848713))) (q (q (w 0x1e721c8c87114ed 0x1fea1cdc2d9093a 0xe8e436813f0256 0xe96435813f0ff1) (w 0x10ec649832b1445 0x14c466f84c501de 0xebe0d98a8c8753 0xec639088cf0395)) (q (w 0x4a1d9c11306fd 0xeac5d14117822e 0xcac3cf88dc8757 0x44c1d983ab099a) (w 0x340446a43ab900e 0x64c06c816a8767 0x3b20c9c0b1032a 0x97c256813b0206)))) (q (q (q (w 0x29a405b80a90026 0xd1c05a80cb019a 0x64c06540b784c6 0x289c1b3886304c6) (w 0x2640d686c50a92 0x124c4828a67164a 0x1ebc36688a50aba 0x1dc459987a3125a)) (q (w 0x218a065c64f0f5a 0x142c4558df1016e 0x2640d685490ad2 0x1c34482846b14ce) (w 0x2294065841b088a 0x2ccc5c987af0e42 0x3432787ad0ee2 0xc16f889d0fe2))) (q (q (w 0x2db2065c441016f 0x21dc07c8b930046 0x25543d7869f113a 0x9e43d687710f4a) (w 0x8e32b87ab0f2e 0x218a05bc0b70196 0x1c3406682631be2 0x11c404c80ab035a)) (q (w 0x15242b6846b14ce 0x1eb439087711666 0x8c3f8864f0f5e 0xb7c44e8877114a) (w 0x203a011c0b7084a 0x372205bc9811ba2 0x1da065c68b01a2 0x177c33c40ed916a))))) (q (q (q (q (w 0x68c01141938bc6 0x2604134833085bf 0xc963898325101e 0x2da1b3c81d0cf9) (w 0xda402a8133058e 0x2dfc48f881d0c16 0x24b45ca87af0e16 0x2e541928d110f46)) (q (w 0xc2b285611722 0x1eb451687a3125a 0xb1e16f80230caa 0x2dc59180551ab9) (w 0xd9c1dec473064b 0xc2a48567172a 0x1e8c49687af0e16 0x19543d68771165a))) (q (q (w 0x1eac3cb82c70a96 0xc92163c2df0caa 0x143c5ca8367066e 0x1ebc38588a50ac2) (w 0xb7e32787a3125a 0x229423b84710649 0x1e8c49687af0e16 0x2e541b385670c9e)) (q (w 0x1dc40d182df0a92 0x193c3d187ad125a 0xb1e0118003058e 0xc3a16fc2c10ebd) (w 0x247c05b87d50246 0x1c2c45a81970342 0x24b41b38b950f5e 0x219403f864f0f46)))) (q (q (q (w 0x246c06c8376861f 0x1e9432f832d063e 0x286c02487a3125a 0x193c3d7870b0602) (w 0x152418740d985a2 0x1cf42c78b08861f 0x1b7431a82eb0e5a 0x82c06e80d10db6)) (q (w 0x197c5e5860106ee 0x24b43d7869f0f4a 0xb443d68a2d0f46 0x193c3d587971a76) (w 0x1fcc0d1830e81bb 0x8c0ce82c70046 0x17fc6c083688047 0x1e8c496854916fe))) (q (q (w 0xb1e5e587108417 0x1e8c4968b0b1589 0x1f1a187c7ab0f2e 0xcc12343778a92) (w 0x62431f8bbd04ea 0x74c19840338ce6 0x1da123c2e905d6 0xcc600182758326)) (q (w 0xf1e32b87a3125a 0xc9425a846d15e5 0x143c5bf8a27016e 0x1c2c00182790be6) (w 0x28b43d1892d0f5e 0x195c3d587970f5a 0xd0213cc3c70046 0x17cc5968a27077a)))))))) (q (q (q (q (q (q (w 0x1e8c49687ad0ee2 0xef632b87af0e16 0xf1c1de85df16fd 0x1e8c496800304f2) (w 0xbba13cc0230cae 0xf363d783bd93a2 0x2dfc51386070649 0x17cc28783cd064b)) (q (w 0x1c2c3d1892d114a 0xf3600186570f5e 0x17cc10d80551bd5 0x11dc19243d18e16) (w 0x1dc43d1892d0682 0xf4438585f30f5a 0x1e944aa83cd06a2 0x195c3d789d1114a))) (q (q (w 0x9e601182790006 0x24b43d7819307a1 0xb4c42343258f46 0x1514303810a85a7) (w 0xd062a288268217 0x252c4bb84710641 0xc8462e871c86a3 0xc862a2855f0d2a)) (q (w 0xb4c4b8873506a1 0x14341698321079b 0x151458a43218a1e 0x36f416983cd0642) (w 0xd42190c50f0a1a 0x239c2a48047065a 0x338402489e486a3 0x181c68884d10d26)))) (q (q (q (w 0x3cc07d83510c12 0x239c287850d0642 0x12600181a305a2 0x22a2190c1330d15) (w 0xd464718601109e 0x1db439689fd1611 0x15240238a6b1abe 0x2ddc216847b0352)) (q (w 0x225447384cf0216 0x20041a885b11152 0x42e02488b91a02 0x42c29d865d12c5) (w 0x20040d488a908f6 0x42e02488b91a02 0x48c1a8c5390489 0x1d4c32d82c316ba))) (q (q (w 0x21f434c831b03e6 0x42c00684a5000e 0xd5428588b90d06 0x1e02003c0490aba) (w 0x4ac6704049894a 0x1e00388ee8217 0x22a20f9c2670b51 0x340447742c38e02)) (q (w 0xf360d689ea8637 0xf864878a4305a9 0x38743858b610d21 0x26ac10486f90f86) (w 0x14241f0824f1702 0x1362104c58505a2 0x3644009424f8862 0xf9604f8acf0306))))) (q (q (q (q (w 0x14e41688d5f19c1 0x13d402f8e010246 0x295c20380130e86 0x22e425288e70932) (w 0xfae326800711a6 0xf8438b8e011be1 0x101c3a183eb11c6 0xfae477800711ce)) (q (w 0xfbe15a89471355 0x2004674852d0e2d 0x380452f43f3856a 0x32a21f5c80107d6) (w 0xae42e387e1036a 0x3a44bb885d0542 0x25320dac5390aaa 0x3bc1e243f5833e))) (q (q (w 0x54429c81b11bf2 0x234c1aa80e9174e 0xfde15a83eb000e 0x94412b828d009d) (w 0x62407185031aaa 0xd541fb832b030e 0x35d428583eb0362 0x234c07480ab0aaa)) (q (w 0x161467340e3800e 0xdf424d865d0bba 0x263c3dd879300a2 0x18044d58b8107c2) (w 0x153c19688a911c6 0x37e46de82d10b72 0xa8411a822d00b6 0x33406280b901de)))) (q (q (q (w 0x38c04c816502be 0x1a0414e8d011172 0xd5434e8d750156 0x14e40d8889511ce) (w 0x54421285550aae 0x234c28580e9174e 0x34e205cc3eb000e 0x197426c40c58c82)) (q (w 0x1c5c303892d0cf6 0x67c15c835f12ee 0x3a421280b90fc2 0x234c44a88e70a72) (w 0x319c12640b9800e 0xd5410c881111c6 0x8640e340e38362 0x1e5c1f788e3049a))) (q (q (w 0x1c5c38e890f125a 0xd5407187e11102 0xfac0d880b9112a 0x2afa071c00711a6) (w 0x18041f081790106 0x238c27183c500b6 0xd5412681510026 0x2342c581e280b7)) (q (w 0x283437781d10da6 0x1c0c15889b3063e 0xcf44948c0f04fe 0x54c53481230656) (w 0x5a402d801d021e 0x123c33085070786 0x239c6bd816f1aea 0x1a04680857908d6)))))) (q (q (q (q (w 0x340d8857b06aa 0x13bc2a9824e80b7 0x20e30089ab0c46 0x9345268ba70929) (w 0x138c508808311c6 0x24b43cb89290246 0xd7c38b871d121e 0x16c3f0819f0572)) (q (w 0x15e4235889511ce 0x6c4071850b0172 0x1e1f5800711a6 0xd8a041c1bb0589) (w 0x1f0c3e086bf0ee2 0x2e640888e4811b 0x18244d9865f1bb5 0x4ac3dc8703048a))) (q (q (w 0x268407782d119a6 0x234c473850b0a92 0x2002071c801000e 0x234c07188b914ca) (w 0x15542ab885281c7 0x21cc00588ee82a7 0x38e071800702f3 0x104a0c3c3951559)) (q (w 0x12942638c9500a6 0xca417541c79172 0x1a7c4fe8133026e 0x1dd43b68ab70682) (w 0xb4423d8ca70342 0x8446aa422d8a92 0x98c0a8824102ba 0x9160d78a690132)))) (q (q (q (w 0xefc22b80b11519 0x1e5c04c8d3d088a 0x1efc3e082a10fc2 0x2b845bf8b870342) (w 0x1524300847b0006 0x902127c8e311a6 0x7f415087e10132 0x2b8415d8b870342)) (q (w 0x174c23d86010a92 0x1434127424191c6 0x25141f288a90a1e 0x38c0e3858b035e) (w 0x234c285800710e6 0x35540fe8a92838f 0x1c2c2ff8ad90b82 0x329c0d0877514c6))) (q (q (w 0x99c2c482450fc2 0xb441a381c70c9a 0x25141f288a908f6 0x1c43988ef035e) (w 0x686469850b01c6 0x71e454824111b5 0x5440438211034d 0x542120c10f1aaa)) (w 0x9040b081670126 0x6bc1f281a1038e 0x1c43980e3128a 0x1a191a6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,67),(2,15034212557),(3,968339896823980085),(5,16980385985),(6,163),(7,123709488275609),(8,16912687156),(9,9798992004),(10,8302003219252859027591),(11,1139536065151549513),(12,119860929085644),(13,381133200089176659812239535760146604146706),(15,1012734087004457316413960527890),(16,4464589494132356325381),(17,64987585124560023427915816),(19,99143280947737883534860293),(22,123709488275657),(23,6789145001034830217362),(25,344404972195081936977151843403634747809833),(26,107603732989098573951705156),(27,62644859323837021561507459522722603028),(28,70126147164364328548991125),(29,8191322726768625778760),(30,9335047914476721348704),(32,9076843046387410673871),(33,6287799536849263634700497624121348),(35,53330676514869),(36,8523364153081954738308),(38,77380587534781988608737468),(39,7674638256168252833927),(40,3911128627875230064706),(41,7933059324528877953064),(42,20804182023),(43,76473634920157584555679894),(44,6494006103054195196039),(45,37389040621141372289982071610076995624),(46,8449572640197643239464),(47,1108007568553951367),(48,9445872513899270996140),(51,15385039471619370197028),(52,117112150016204),(53,15436882022),(55,10330559509787341668357),(58,53329870921748),(59,13909390025412540121153),(62,227057338851375),(63,106115288473640),(64,1008923972396040217),(65,8301863579623441440808),(67,84121834545192),(69,110510113611816),(70,948294110205872270800473817113),(71,76472823191342601126445080),(73,84121834528808),(75,110510113595432),(76,84122371432488),(78,110510650499112),(79,110511187370024),(80,7379346223155702169641),(81,170428396429334),(83,396177084072589319031876821009),(86,12101960384210354642952),(87,27716804646),(89,11806461201007570853913),(90,65894131807253458274287751),(91,36573917041348424505868308),(92,138553900572713),(93,122608431923225),(94,8302003224200056668185),(95,113945317165218371029106692),(96,4645169497377865532715779855228981),(97,117661972430864),(98,1139540463198036156),(100,68009936535594184767217704),(101,4427117198303225540319353668487415919865282564),(103,544993835538194457),(106,1697975263931211814),(107,262472003489934794403223273493),(108,36573585040491343073681448),(109,8781695141207789461705),(110,1349327128360291764783583713874554412823928838),(111,124824616366432827151122451),(112,1040457422434058441),(113,968357490822193205),(114,69823915677937124003561619),(115,6383294108466945335348),(116,1013432526134935672),(117,963853891261964374),(118,113949080463154939429404737),(122,463906498498838536),(123,97318390079528),(126,1918569481602930360324),(127,3099161102320341663748),(128,25389877416323669033009156),(130,828752501658509364),(132,10000318516),(133,292766964483620889),(134,117107988783156),(136,10268876852),(138,6936804518167793008680),(139,959350843269857414),(140,117108257234996),(141,8117414167029421744180),(142,1031442526463664180),(143,14295408692),(144,117107988668468),(146,8523427204579470811176),(150,49183585960216651305650352748297863172),(151,76473634906646785942020149),(152,1616852741580333065),(154,1657500592115294253),(156,87),(159,12953264180),(160,8560118009300698333224),(162,881489781753500150139776958500),(163,9334921797192131969076),(164,8539156908491013134474557767491606),(168,968358042658701432),(169,8449622218285445210325),(171,1139528917520515124),(172,1139536064346136628),(182,8560027915310200061991),(183,8302025743298712567953),(184,1013431976244936849),(186,1753208),(187,841831266642862133021270769670),(188,15100477504),(191,1441218405574484000),(192,1441275035725078576),(193,7933005276386017091719),(195,12101446962307156615173),(197,170427658018843),(199,9335065899184054960180),(200,1040457422434017446),(201,3129451),(204,4624921767930179880644877101359236),(208,8265109684918703005736),(210,10773348923201055662101),(211,571996005928591739593136603271),(213,1531339877487509524),(218,4564094347066326060887118715355168),(219,1022420481855356980),(220,7121271958906030137479),(223,125905154768936),(224,8412152194057900466201),(225,15089819494550180372486),(226,9335065929424986906676),(228,959348643239198744),(229,1441218408326111257),(230,123709488275508),(231,9076843046387410649286),(239,2743302034160805933985128086624872195779780740),(240,10773132750418941878276),(241,10773348923201055662084),(242,1837526928459399234),(243,95118829191208),(244,9335097462319832473640),(245,90718635196456),(246,1130506872912248884),(247,1040457422299242536),(248,968384433152589977),(249,8707903660214080274472),(250,63477898173746689206588640033191084076),(251,118205621002293),(252,1026915284114505769),(253,5132058763326517072273310118314056),(260,292660449912289510190768843026595202670612),(261,13909953044644187881569),(262,96218475716648),(263,127005338427432),(264,127004801294376),(265,9076838540037728886919),(266,25300885601),(267,70126183868674899044253736),(268,105565531840553),(269,1950094376806293545),(270,1013427027905249413),(271,139102516609076),(272,8560118003803140194344),(274,1333088032240345093),(277,8523364146484884848772),(278,2150175606465360010043458240806929),(279,1387141674136117293),(280,66524815949849),(281,101715899654184),(282,128105521225768),(283,99135643833548586854195225),(284,487302628465916385529830490323858858819628),(285,6789194543930004275240),(286,105565532651561),(287,64987179264699842801344632),(289,3099219650765100589062),(291,782471194477915139536322895892),(292,8781690628810659381398),(293,767590834293466861572352696373),(294,1040453574142926980),(297,869298643609600052),(298,106114751782952),(300,14647097636781151133702),(301,1612349146650976263),(302,454916894987132969),(303,102266259734690),(304,193520556802121),(305,106114751537192),(307,128108608659496),(309,7464199112991943486774798014808080),(310,128108474212392),(311,128108608430120),(313,8744801627218558124072),(314,14095010395900579692609),(316,64987585124560023428177973),(317,106115287646248),(318,97318524297256),(320,101715093651496),(321,8120606745),(322,1612459097813557295),(325,128462463042703024688775182),(327,1139534415212847257),(328,864788446778089513),(330,8301863579623105798196),(331,128108407095337),(332,1040457422434017426),(335,1531274456545263635),(337,128108541542441),(338,8032745358954830512807285652668457),(339,8449622213886123122823),(341,544993833457819673),(342,8560320698773867495464),(343,8560194582591139160104),(345,66524480446500),(350,732885892617834608942255325192),(351,53332488495129),(352,175926222954541),(353,900785902681858089),(355,115456474534310051253174316),(356,40878466961410821040019089664431931552),(357,8781695141206379520040),(358,77380587570808036982833302),(361,292766414929133588),(362,227063580770407),(365,12550823988),(366,12013690932),(367,53171270019374037192064563245371154438),(368,12013756469),(369,1040457422434017433),(374,69219268282666973202792544),(375,130870130980300547678347268),(376,207272371085353),(377,103914923008052),(378,846777896962129972),(379,846777896961998900),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(385,8449437545957214429236),(388,67706635020898421984460840),(389,6789122479188067000360),(390,269901155030482033380766007340),(391,933483262296681482211038052425),(392,1139534415010627648),(393,105565532651573),(394,1396254438385426473),(395,84122438541352),(397,118211795427448),(398,6896281734222448145957669121867780),(399,229252201406490),(400,1787965337493356548),(402,113943693761659644965699588),(403,9076807008792956420246),(408,1720582323718332481),(409,959367886438342792),(410,202315508719661),(411,25636380751),(412,102815344263220),(413,1139542110049198132),(415,13208364209366475989071),(417,69823915646403678931681320),(418,115461492611737123309273182),(420,1860040528415645746),(421,9445872477611964604468),(422,16980090932),(423,22884556822),(424,122603734212630),(425,68010120926460533521055879),(427,126034243351505880654192681),(430,1139534415213011140),(432,869295893421031557),(434,126451890692137),(435,1720441584417677359),(436,25300811814),(437,16913187028),(438,8120942630),(439,1603336999258464333),(440,1013420427345035304),(441,8560118002695910260745),(442,7121298999747529547816),(443,14094915809313288634404),(444,25636347995),(445,846779546632224820),(446,111227079015748392039858284),(447,8117490733720175542417),(448,911200342696493380378680598561),(449,4706086068665628226504392199807028),(450,1031430429889052724),(451,170427658084359),(452,9076816018191838306356),(453,950348591616016516),(454,9335115473969160388796),(456,841888690619293825156612694021),(459,1135024214086041652),(461,1860053722890674195),(462,7933005263191407755399),(463,107606942186589563183054925),(464,123160269398222),(465,1035883993683623959),(466,1026875694917255192),(468,93096623288844762411016245),(469,567632863168662501555023279274203527159849),(470,500913258204175573393513694477280084017156),(471,554659404659127437535963365512),(472,15975889240675899154457),(473,1008924528326418528),(474,954875284611965060),(475,1026932878649892996),(476,1026937276964839556),(478,1072092647938275246478174101545),(480,56631359103049),(482,58034342988739003735482421),(483,8120967233),(484,12027664488512367419398),(485,12027736550504854511622),(486,905307647808536721),(487,8560329695528098078856),(488,1072088112990622086581020934148),(493,175926223011865),(494,7933032307332046069895),(496,227063580385333),(497,24092983318),(498,7933005276386017091624),(505,684613118420492329),(506,549490835948273681),(514,191321466445903),(516,1139534415078768836),(518,175926222725137),(519,15053020595190753755202),(521,959350843269759108),(527,9335065929424986906758),(529,1040449725516685447),(537,1044961022799651021),(545,905311496300576901),(547,11437458731452430729220),(549,12953559092),(550,14295408774),(554,117660630065216),(563,15681344921750932439087),(564,130870130975786502086459414),(572,1657385143260258321),(577,8188125225),(588,1139534415213011077),(601,1603336999258267693),(608,71637304380335269904613428),(609,8523364150336397279385),(616,15089914069593136472110),(617,8781695141207319584934),(620,32040076413534073967444034),(625,122060220711062),(627,7382818854),(628,843817),(629,15681453008141989330991),(634,1040449725516660871),(637,7416311777694326096018),(638,16911859736),(650,1071983720276877513),(651,9335160511064878801074),(654,9445746393866438967416),(656,14832804046),(670,27716730963),(671,196819494387759),(689,14647012054643396198404),(699,3726625148993387438100),(703,6896281737547436912295765502083092),(714,13578406980197492211757),(718,210023566991510),(721,292766964685078548),(729,8121016417),(737,1026937826451808308),(738,74357498236005668173193351),(739,905298849701363728),(747,111233277801849626221158417),(749,117657945710616),(754,1040453574143418518),(755,115461750888668854173417566),(756,3300654583064298883858261062068536551908982790),(757,1612356293946564646),(761,170427859460137),(774,126458199482470),(776,123159664599136),(778,2150158273188931589491075288940550),(794,1878068121400131634),(795,463924094107779137),(812,10920747237604623458342),(834,841887784256970507512711421961),(836,1769950938648330244),(838,123159664394325),(839,1751958533056086060),(841,1842008532686258180),(843,15385071001765033975876),(846,1153045214430683281),(847,3547445),(850,11363649248705133256724),(851,423365854911217686),(853,97019248719316160239206408),(857,574474001627504458328219648134),(859,544993835538202689),(860,3449113),(862,3514649),(863,3547417),(864,3189150858733708117910822758813858586238697476),(866,3350811),(868,1153060607593439420),(870,3547423),(873,3252517),(881,139102651064468),(884,3547433),(886,14499618272979467206722),(887,1783483730447679532),(888,1819512527466643500),(889,1842030525603495980),(895,7674750854956036792453),(898,3468280652822080593940),(901,3547447),(904,3910998007541573992492),(905,3350845),(911,25692072013785570260287513),(912,3547457),(918,3318087),(921,959370085729984564),(923,93700311349837536414974005),(925,218259904036963),(926,224307217989731),(927,14610298737421724516418),(931,1396172512890789910),(932,3800358069446904061959),(934,8560329705974398599375),(937,7933005284632488460420),(941,9335011873581047660608),(943,262474118076930293647676858374),(952,3514721),(955,495449291633688656),(956,1040455223410835663),(959,139100570148916),(963,3449191),(964,3481959),(965,1076413643564326960),(968,113811198795911),(971,3481969),(984,119860593524856),(986,63476924608178565469458703892888043526),(987,1337620769932607508),(995,14094915809313087307812),(997,93700827863180148449599513),(999,8560302679977648242821),(1012,15034138720),(1027,14631420108),(1028,18858360854),(1029,1657385140911349777),(1030,16040706191),(1031,66524480446484),(1032,6912647209),(1035,1108009218089869462),(1038,66527902998575),(1039,1013427026496077977),(1040,14094357434434529312862),(1044,123709421158593),(1055,7382654998),(1058,25637543995),(1062,6510215193),(1064,6510157849),(1067,40878466961410816648955313014438158342),(1068,202317320691753),(1070,123709689569481),(1071,115464960014082454265176137),(1072,120960709206068),(1086,139102516748421),(1088,175926222856209),(1092,67707741649876616271642689),(1094,20804157465),(1096,122060220711091),(1099,80273342496888),(1101,609136323133350497794323972231),(1107,1918569482702643314692),(1115,25636356143),(1122,6287809440369762416709180925820934),(1128,117111747322009),(1136,1139536064882180192),(1140,1139532215182164040),(1144,1040453574143418566),(1145,1139548160517644476),(1146,1139548160517644349),(1147,6912983081),(1148,833201118925619224),(1150,6510272597),(1151,25636356179),(1153,3416421),(1155,262463237744544753136515039236),(1156,25300942870),(1159,3383607),(1160,8523364153085175996551),(1162,46733606690841),(1163,1139532214645293120),(1164,1071984270166614182),(1165,25636585575),(1166,8117549265121833009292),(1167,210027525423126),(1168,139100905013300),(1169,117107921231941),(1170,138003474981012),(1172,20804182038),(1173,20804460597),(1174,3383679),(1176,108210888596571662492221512),(1178,1153060609606778932),(1180,968391031027605556),(1182,1022420481855488052),(1183,990909030103982132),(1185,139102516822068),(1187,13577236036047501541424),(1191,1032498819066385770107799896116),(1192,2548021),(1194,3416405),(1195,29319919527918515348176916),(1198,53332622712849),(1199,1040449725517078678),(1200,833231906056503320),(1203,77380587498732847335899188),(1205,8523395679379461947524),(1210,66524815949856),(1213,292761466791313440),(1214,1112492474402766900),(1215,1108003719121936531),(1218,170427658133519),(1220,169328347742228),(1225,7268863942936511954996),(1226,262470492037476332793191841836),(1228,959370087072161844),(1229,990910129816936500),(1234,140754468692020),(1236,1040449725718405270),(1237,25636429918),(1239,1044947826982305928),(1241,3416373),(1243,88520954478656),(1244,66527366029334),(1245,56631627259945),(1246,140754468642868),(1248,1612349146650951721),(1252,3383655),(1254,25636356147),(1255,175926223011881),(1256,544982287713116165),(1257,32039670540121858879045636),(1259,1112492474402897972),(1262,227056064118825),(1263,684629065969598488),(1264,25692699261630871540932613),(1265,1040445326731427912),(1268,292766964684947476),(1269,7416311777694326096017),(1271,25637412986),(1272,1139511871801598004),(1277,175928370536496),(1278,3449161),(1279,29319919473868721810046984),(1280,3137847),(1281,1477234008990973960),(1283,95668719894569),(1286,169328817643556),(1287,3449129),(1291,9335097462319832735908),(1293,20804182054),(1295,8560320698774203703348),(1299,25636380731),(1300,8412616123095850721344),(1301,27808430103891370167156756),(1302,3514697),(1303,60755606706019483583152181),(1305,59152694578462176571797440854535544873),(1306,12544240884268099321929),(1311,1697982958499340305),(1313,20804984885),(1315,1477234008990990404),(1316,1031390840020606993),(1318,1040453574143320214),(1320,463906499102892064),(1321,8121073689),(1323,16980287635),(1326,11363577184513824161817),(1328,202317522141229),(1332,990895282383364229),(1333,193520556703769),(1335,20804059161),(1336,21542256665),(1337,27808430103891370167140360),(1340,292760365736050696),(1343,144296673199048180279921125094338419023878),(1345,1040453574143393993),(1346,27716730902),(1351,936832844864536709),(1352,117661972824128),(1355,9076816017641746686098),(1358,9335115471767049961634),(1361,10920801280799883444249),(1371,23690199062),(1385,828750302635278469),(1386,13134536697924534214661),(1389,1139532216055480416),(1393,9076843046387410083975),(1394,1135032463845400645),(1397,1657385141381111849),(1403,999917328669024391),(1404,1013430327111630998),(1411,1612345298226036774),(1412,812187196989031197201966637124),(1421,3579091739247529689110),(1425,25636380763),(1426,15053020599039849799746),(1427,1139540462862303411),(1434,210027525423129),(1435,8120967193),(1437,3910984495093021786156),(1439,7220787912409933663549492291813412),(1441,138553096519884),(1443,869296994543140880),(1449,13208332681420103868489),(1450,8265145764850865651860),(1451,32946955232168386186657838),(1452,544961945942654984),(1453,53332421550112),(1454,138003609215111),(1455,66527366520873),(1456,20803952659),(1459,3579091739247865233428),(1466,20804755494),(1468,8302025743298712903840),(1469,1477231810236194886),(1470,1288081174836748302),(1471,25636487265),(1475,495449291633532976),(1478,1531345375045763092),(1479,202326045212752),(1480,25636462686),(1482,25636356155),(1491,123708816695429),(1494,10920927381589449711621),(1498,544961945942671368),(1502,116561655931021),(1503,118210788769887),(1504,968389928563171462),(1508,118203875909655),(1509,25636487227),(1516,7674714826158011170952),(1519,20805214233),(1521,21542715414),(1523,8120483865),(1524,1040453574143418569),(1528,8560329699926614810760),(1529,8412674679794329354372),(1530,7416248718502241697832),(1532,9076798001593969737874),(1534,14942340134597927993410),(1536,1040449724912705683),(1538,14462706768234515324934),(1542,14363033720),(1543,292766964685078550),(1544,13134568224772871299149),(1546,70126110207819738898301060),(1553,29319919527918515347783700),(1561,1108007568553951303),(1562,1067478469435760772),(1564,544991083806138388),(1567,421967749342159459622477478531062644752388),(1570,120960709206169),(1571,66524815892505),(1573,119859250946199),(1578,13134536697925339521029),(1581,1108003720128938134),(1584,56631627595846),(1590,1612345298024783945),(1591,25636429921),(1601,8744783632612264771732),(1602,66524815941664),(1603,29058572310),(1606,8255381526),(1607,8120606742),(1610,120960574963845),(1613,10330613566177009647636),(1614,1108003719927685270),(1617,1585320401457192977),(1618,8120705041),(1619,23623114769),(1621,9445872499604612448308),(1624,10134429749),(1628,1139536614236266697),(1634,8781695141208057897161),(1635,66524815949841),(1636,66524815892497),(1641,20804182041),(1645,20804984882),(1650,170431214952489),(1652,175926222913561),(1653,175926222856217),(1657,15906668685),(1658,9445872493555888947252),(1661,15089819494548301324294),(1663,139102516822169),(1664,139102651064473),(1665,3911142140323983638597),(1666,56631157497897),(1667,25636585519),(1668,8120606758),(1670,74357498236005668643004591),(1671,1139534415213011092),(1672,123314344747336099095494722),(1679,170428396429350),(1680,170426852614163),(1690,991319),(1692,1139548160517742780),(1693,202315508604967),(1694,911157118063833467322133741634),(1695,122060220457095),(1696,122060220211335),(1698,1040455223679312073),(1700,1824030971037630470),(1704,1585320401457225760),(1706,84122639843448),(1708,252559716987521837668862312452),(1711,122105418914195276265070624),(1712,1657385142522028080),(1714,446468079496842751911339335604305127424006),(1716,1387164214124421140),(1726,202315508867120),(1727,1603336997244870692),(1729,1720513061935964326),(1733,66527366127657),(1734,202316515500080),(1738,170431214854169),(1739,12101424440460393652249),(1743,8121016414),(1753,1044962120431878255),(1759,3969995446971783105689037527790831165535535170),(1761,175926222782481),(1763,123314344715804304164331586),(1769,25636429875),(1774,1477220814515675153),(1778,9076843046387410387110),(1779,139104060399804),(1787,5903647236802544189560),(1790,8302034753246343667857),(1792,83570937307169),(1793,1657385140105904173),(1799,7220787912409933663550592340410414),(1807,1026935627428962436),(1809,6490633536406537375360736294912004),(1811,13134568224772870938629),(1816,9076811512392852299977),(1821,14610744602581732540482),(1824,981902380739707084),(1825,9076870067984168173734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c0e3c5491a09 0x12942638c950092 0x126071850b1172 0x1f842e482b70f15) (w 0x9060048a69140e 0x91c09980df0df1 0x4c01f81c30d26 0x5cc12b83190482)) (q (w 0x142c24b84ad13c2 0x152447783470006 0x71c471864d05a2 0x5a4003887301c6) (w 0x1edc11140df8e26 0x17244ca81fd03a6 0xc642ff86090c0e 0x239c1508b47170e))) (q (q (w 0x286c4a8824682d3 0x97c0fe87130632 0x1114109889b1a22 0x164054800d05a2) (w 0x69c3f08169064e 0x5540ad822d07be 0x239c00180ef1aaa 0x15240d7850f0a1a)) (q (w 0x71c47185890c9a 0x124003887301c6 0x2a5a02cc1a111a6 0xf64688897f01be) (w 0x17dc28b8807088a 0x1640c2803305c2 0x12c4473800307ce 0x162432681af068e)))) (q (q (q (w 0x12407181c711c6 0x142c003887311de 0x1f82019c8d30342 0x355411681510372) (w 0x239c00180ef021e 0x166003887301c6 0x6240b3802b02a1 0x22a4019805902c2)) (q (w 0x142c0e388e305c6 0x1240d788ef068e 0x1c43988d30342 0x3434403403381c6) (w 0x19cc6f38a9d0c7e 0xdfa02cc00d0c9a 0x29c2bb87e101de 0x16206fc873035e))) (q (q (w 0x3bc0c48c830152 0x37c14b85770fc2 0xd1c28583e7014e 0x1c43980e3035e) (w 0x234c46d89bb11c6 0x5540ef824c80b3 0x193411f810f1aaa 0x198c62540a787a6)) (q (w 0x320c27d86731bce 0x6bc1a380a7030a 0x238c02c88a91802 0x12c401988db1376) (w 0x38c28581a10092 0x23bc469800710e6 0x14c06484128067 0x16614788ee8093))))) (q (q (q (q (w 0x38c00388730066 0x261469d828a800f 0x32629f82388067 0x255c2b3853d0ed1) (w 0x3e437188b881bf 0x2004469807501de 0x1c4711407591de 0x5e403a4071824e)) (q (w 0x49e006825e81c7 0xe2a0aac00d04a5 0x344b5415b801a 0x5ce0068a9c82d3) (w 0x207a072c00d01c9 0x343a941a1801a 0x3600681fa834f 0xd6c2358b8f11e9))) (q (q (w 0x10343f08e0102e2 0x18041f087170f26 0x17c5ae864d11c6 0x12946878153089a) (w 0x14bc40080e31172 0x2454400417180ea 0x2d720b8c17101c6 0x4ac47a865b06a2)) (q (w 0x343c077880113d2 0x30d470080e300ea 0x343c24c835d089a 0x1c20dcc0e300ea) (w 0x28ac53987210252 0xe4c25f8e010eaa 0x1c0dc88b901f2 0x2004071889511ce)))) (q (q (q (w 0x23bc0b888db1152 0x12f41cc899480e3 0x26cc4aa8d070d4a 0x154c3168633125a) (w 0x1c7c38b87190a9a 0x3e41ed870505a6 0x33a40e883728253 0x1af438b8a5d0296)) (q (w 0x1c0c384890f1366 0xc4c1688cd30256 0x52e40080f906aa 0xb445c8e0104da) (w 0x5c6071807100ea 0x161410485530191 0x1c1c47187890c02 0x133c0a58cd304de))) (q (q (w 0xcbc07c82d307ce 0x1c401688b90252 0x239c44a880100ea 0x5c446d80e3000e) (w 0x38a038c0e31c02 0x1dda038c07107e6 0x11ec00380758a92 0x238c30088d31152)) (q (w 0x584081831681c7 0xc5c1b040f982ca 0x6bc07c813b02a2 0x1c40a1896100e2) (w 0xc6c038412990e6 0x5c60e381288297 0x1e1c060893111b5 0x357c3de84710e5a)))))) (q (q (q (q (q (w 0x15240238c6f0c6e 0x23bc68088b90346 0x1c44738007099e 0x238c469817107ce) (w 0x4dc19040c181c6 0x9f42f6817281c7 0x2ac066837d01ee 0x16c34e80e90ae6)) (q (w 0x14bc40587e10132 0x18041f088ef0f26 0x1c406081b10252 0x238c40888a911c6) (w 0x238c408812880b7 0x67c1a987e08157 0x2be44d781b5046a 0x35540d380150076))) (q (q (w 0xf9c2218a2f0206 0x6c41f2809f06aa 0x2ac03880c100b6 0x370a00ac8e30c02) (w 0x1c5c6fe87e1033e 0xc045d3890f01d2 0x14bc00a812302a2 0x6c41aa851d0d02)) (q (w 0x1c4060805b05a2 0x13d200ac3650156 0x3bc6aa84b9092e 0x16e2a48b1a8077) (w 0x1c8436686c113f5 0x1dd407d80f3026e 0x2d9c55b832f065a 0x15240238b5b0ad2)))) (q (q (q (w 0x22e40d188e7112a 0x4a4055c0070296 0x2c8c15240c191a6 0x24b43cb8259144e) (w 0x37c3b4876f026e 0x15243038567156e 0x11ec473889500ea 0x22a4003814b1172)) (q (w 0x57a03ac0c111a6 0x54401d40c182a2 0x164439403b821e 0x22e2066c07100ea) (w 0x3e0388075001e 0x19341ec85570591 0x3e41198df681bf 0xf7c5d38a1702a2))) (q (q (w 0x4bc06f81cf0f62 0x193446d858904ce 0x54038852f0362 0x28d4091834e81bf) (w 0xf642ab849709c6 0x14e41fa40e98ef2 0x19341e284e50fc2 0x1c40d8801506aa)) (q (w 0x20fc30c8c0e8297 0x125c172814b0246 0x28d401d84bf0c56 0x1c4aa80670d2e) (w 0xe4c0388075002a 0x2e543af403b9152 0x2e9c0b48539116e 0x48c09b88170f62))))) (q (q (q (q (w 0x1eec1608a1b0602 0x3a401d87190e06 0x16c4473800701be 0xb4400788a90c9a) (w 0x3340388075002a 0xac0b3403b91de 0x12b41268d55123a 0x6c43bc855715ee)) (q (w 0x13d419580c48057 0x5840778d550b46 0x1ec45d385f702a2 0x193410c812f0056) (w 0x14bc15a83550362 0x5446d858900e2 0xae06680750076 0x1f840328a690181))) (q (q (w 0x273c44082290656 0xd5c07787190dc2 0x14bc01581d90aee 0x3c03881b1000e) (w 0xec15a88a900ea 0x3052007c8ef019a 0x340409b81331a92 0x68c477805b1abe)) (q (w 0x22540038549008e 0x1c4200846b11ce 0x1e007801507a6 0x1c4698d4510b9) (w 0x27c09281290802 0x3c1e9807104de 0x1f0c3e34007802a 0xc04381870b1206)))) (q (q (q (w 0x236c27d81d90246 0x225417180a70a92 0x1c46980151802 0x1c400781af05a2) (w 0xae47780711a02 0x234c01580ab10e5 0xee03880590057 0x2e9c44b82190305)) (q (w 0x1a042978b790f62 0x6c428e80071802 0x1c400a802b1a8a 0x1fea003c03b001e) (w 0x152412e400f838e 0x1e0038174802b 0xeba015c58903e5 0x49c625829b0836))) (q (q (w 0xdd4054815d0646 0xee0d7809904c6 0x201a023c107022d 0x22c0094059890e) (w 0xa0c003405b812e 0x99c2c4820a80e3 0x1fec3fb87f90c9a 0x1d6003865300e2)) (q (w 0x1c03a80810fe9 0x1d7a03ac0071a6a 0x3fc69080d3063e 0x291c01a804500fa) (w 0x14d4265838f1406 0x200c3fa84a5068e 0x1fac03a81dd1a6a 0x3bc03887fd0fee))))))) (q (q (q (q (q (q (w 0xb4450682e9004a 0x1ebc34f870b0f46 0x1eb451687a51206 0x9625880070ca6) (w 0x1c2c168881d0065 0x1e5c3d1892d0f5e 0xce00386530f56 0x347c19b805501b9)) (q (w 0xcc69a87110146 0x1ff43fb847b066a 0x1ebc385802500e2 0x1eac3cb87a3125a) (w 0x1fd2012c0070ca6 0x1fdc3f98d3504f2 0xf9c003802500e2 0x11602a875e804b))) (q (q (w 0x286c019805505bd 0x1ff43fb847b01b2 0x1c2c390802500e2 0x9600386530f5e) (w 0x1c2c40e82851ac1 0x1e5c3d189c90f5e 0x1d600386530f56 0x179a03ec2651c05)) (q (w 0x200c5fe8535068e 0xc50681e30bde 0x1fac38885ed0ffa 0x1a7c3d68a2d004e) (w 0x1b4c378861f0f5e 0x1e5c23d8a610dde 0x1e8c4968bcb0f56 0x2063fe80070ca6)))) (q (q (q (w 0x2c8c19b8b570195 0x1bbc36980810602 0x187c12d8bcb0046 0x180403a87f514c2) (w 0x1fdc1e0847b004e 0x1e5c01280710ffa 0x1a7c4e4892d145a 0x1e8c3d687ab0e16)) (q (w 0xb4432980030f5e 0xa92012c00707ce 0x247c591833701c6 0x9c03ac549144e) (w 0x1ebc34f870b0006 0x1eb451687a3125a 0x1ff432a87ab0f2e 0x1c401287f7000e))) (q (q (w 0x2c2400f872e804b 0x10cc0208806803f 0x9e2c48267025e 0x22ea040c00b10cd) (w 0x20446440978622 0x29e29481528103 0x200a055c7210395 0x1c401280c18016)) (q (w 0x32140c68366818b 0x1c32787a3125a 0xc7c0c5835a8197 0x154065875f065a) (w 0xb4417f83010582 0x1ebc38587210f4a 0x1ff4065c0070c9e 0x31603880c50fd6))))) (q (q (q (q (w 0x1c400381f70fe9 0x34d400340c5818a 0xeda062c0c5019b 0x126402b859d0752) (w 0xc0440181230812 0x1fec32684a505a2 0x24b43d7869f0e16 0x15e00386510f46)) (q (w 0xc02b83bd0fe5 0x19543d787fd07ce 0x9406087eb000e 0x1c43fa8071018a) (w 0x80437940578272 0x26ac0f282c1015e 0x18045758bcb08ea 0x1ebc39087fd0006))) (q (q (w 0x1eac3cb87a3125a 0x1c02b80c50caa 0x1c401280c10fd6 0x15e2aa8806804b) (w 0x31600382791165 0x9d2035c06b1199 0x1c32787a3125a 0x8bc1ac40d38006)) (q (w 0x69440740d9865e 0x342206ec0070566 0x195c3d7870b0086 0x2d5c23c4043800e) (w 0x35c31a40df932a 0x1e9406f865d0cee 0x1eac3cb87a3125a 0x37e13784d281af)))) (q (q (q (w 0x22ba074c0811179 0x304430f40ff812e 0x1e5c3d289030bde 0x12b402d41078f56) (w 0x217405d84e10802 0xf4c137864d1a8a 0x45e35b80068177 0x2fc2022c0451435)) (q (w 0xb4459412990ba 0x2fc20a5c8a30c1a 0x276137809d0922 0x1cdc0fe85391041) (w 0x24b43d7870b1436 0x123402c415d8f46 0x45e001811680b3 0x230a0b3c0030d6d))) (q (q (w 0x2c45041719a6a 0x18a419f417390c6 0x64c33c81f50cfa 0x4c04280b48307) (w 0x2ec43340b58dfe 0x20a443340bb90da 0x2d602c80b48317 0xb1c34786cf01b9)) (q (w 0x32c44af40dd9796 0x21745f8805b095a 0x1fc4003826f1a8a 0x68e03887f5004a) (w 0x1fd40d181f70ff5 0x286a0d1c071000e 0x17fc0fe8b7f1402 0x2dfa0d2c5150322)))))) (q (q (q (q (q (w 0xda449681fd1b66 0x9bc1e986510f46 0x1fdc2a480250fe2 0x1c400387f50346) (w 0x6d46cf87fa836b 0x1c0d187f70a92 0x1faa0d1c0cd00e2 0x30407980fb07a2)) (q (w 0x1c43fe80031ad2 0x68c32887af0d3e 0x12b471841b5800e 0x38632680e10532) (w 0x1d1c0dccbc91381 0x3843fd860113ba 0x1c2c4e481b50ff2 0x1fcc32887af0f46))) (q (q (w 0x68c01287f1005a 0x176c03887f7000e 0xdda0dac071000e 0x240c0da800303b2) (w 0x19443d1892d0f4a 0x1fe20e3c1a3000e 0x943f881c7034a 0x3c03887f5036a)) (q (w 0x34d40d181b500e2 0x1fc0d0400f800e 0x29c1264025801e 0x21142e0407183de) (w 0x286c02a81fd10ae 0x121420040a781b2 0x203403141a393c6 0x40c00983d70596)))) (q (q (q (w 0x7f40918443145e 0x3c04f8a1b1252 0xc5c1b0801280c7 0x69607c813b027a) (w 0x4a604f826f0251 0x6bc0078a430611 0x18a0dac7af0e16 0x27c13781b10346)) (q (w 0x23240058017113e 0x1fa432887af0e16 0x5e4608007001e 0x32a031cd450251) (w 0x19443d1892d0326 0x1fc0d24129800e 0x1294211841e8347 0xcc23a81e4834b))) (q (q (w 0x4cc021869306ce 0x25c01080551252 0xc4318875034a 0x24b43d7870b00c6) (w 0x3c00386510f46 0x25fc05680968067 0x58403283170092 0x2374494812302ca)) (q (w 0xa3c0de807f1156 0x24b451681930066 0x1ebc3d187ad0e16 0x193409480070ca2) (w 0xce00b800f00c6 0x21b4007828f11c9 0x5e00b81290066 0x21a4007807f0369))))) (q (q (q (q (w 0x1c00b864f0252 0x219c012818a802f 0x9446180ca804b 0x24b40c980a6804b) (w 0x1e8c390870b0d3e 0x99c00386510f5e 0x3a019c5890c9a 0x18e0de80498346)) (q (w 0x201c1c781ab0ef1 0x26240e88a170b56 0xd9c02140a78b12 0x6c448b85790a72) (w 0x4bc05380f301f6 0x99c0018875004e 0x1ebc34f85890c9a 0x1e8c49687a512aa))) (q (q (w 0x1c404b80070ca2 0x5c0128033001e 0x1ac007802500c6 0x9446780ca804b) (w 0x32740728558804f 0x1294029824d0026 0x10a019c64d03de 0x7f40998de504fe)) (q (w 0x22bc0108a1b1252 0x290c01388690066 0x16243d788a10e16 0x193c133864d024a) (w 0x943f488cf119a 0x3c0018007002e 0x8aa010c139002f 0xf4c48882af074e)))) (q (q (q (w 0x90c174402584de 0x9e007814305ce 0xcb4022828916fd 0xbfc02a8193004e) (w 0x1c2c34f892d01b2 0x323c3d787a30e42 0x12c42d880210ca6 0x1712019c00705a2)) (q (w 0x1914034815b0082 0x33fc52b887d0c76 0x10600788c911a2 0x122021c1af0665) (w 0x1d6c43a4045835e 0xce09c8033001e 0x1524651803b0fad 0x14d41a38189030a))) (q (q (w 0x842ae889f1192 0x1dc403f81390b62 0x44c00386530f5a 0x124019800f035e) (w 0xce019800f035e 0xcc012826f0081 0x2a42012c139001e 0x8400181710d6e)) (q (w 0xce00380250b62 0xf4c003815d0ca5 0x84019802304de 0x8600380250b62) (w 0x1fc0d78a4301f1 0x1ebc385800f0042 0x10a010c0070ca6 0x92c009402580fe)))))))) (q (q (q (q (q (q (q (w 0x45c45e81a114ae 0xcb437780e3003a 0x3644948055004e 0x12c4007800310ce) (w 0x1a7c39088c91186 0x24b43d7870b09d6 0x19443d582d10f46 0x1c01080cd1182)) (q (w 0x41c63680d68067 0xc06e80b70b0a 0x1ebc38584eb1392 0x18045e587ab05a2) (w 0x1c32887a3125a 0x11ec5e58a6104d6 0x1c2c27587970c02 0xb443d1892d0f5e))) (q (q (w 0x3a400386510f56 0x12c444f803306aa 0x33401088c11186 0x36430081828067) (w 0x272434f872107ce 0x24b43d7870b09d6 0x1eac46082d10f46 0x1c06680330ca2)) (q (w 0x94433403b8042 0x3c019809f0076 0x230c0b34025819a 0x15fa019c0070272) (w 0x19745a986ef04b2 0x2f2c0c186290c56 0xcc300891b1356 0x1e944aa88c30006)))) (q (q (q (w 0x13ac39080d91392 0x230416887a3125a 0x8438580550f56 0x1c32987af0d3e) (w 0x960128139115a 0x3a401085b31181 0x960038139004a 0x940078d0110e9)) (q (w 0x19443d1892d0662 0x7dc0034033800e 0x106680800e8077 0x133c019803b002d) (w 0x64c0b34033804a 0x103c0cb8d508077 0x48c07781c3145e 0x154591860b016e))) (q (q (w 0x15245bf8a270602 0x1dc4496800f0006 0x219443780230f5a 0x21b416884670066) (w 0x1c2c06987a31392 0x9432887ab0f5e 0x5a010c0070042 0x1e8c267802107c2)) (q (w 0x5e00380250ca2 0x5c0128045001d 0xb342cf82a2802f 0x11ac18a840107f6) (w 0x69c27185390ada 0x58c0bd8103021e 0x8640078165032e 0x1ebc3858683002e))))) (q (q (q (q (w 0x1c32887ad0ee2 0x8ac17181988043 0x58c0878327000a 0x26a432680170432) (w 0x840078a4d07a6 0x48c64387ae8043 0x1c32880210047 0x9601d80068043)) (q (w 0x94019cce510d9 0x1c2c0078c01002e 0x19443d1892d0f5e 0x2540448013000e) (w 0x30e2010c00f0042 0x232c45786ef04b2 0x86c0c889a9065a 0x290c0fe8203119a))) (q (q (w 0x36450d85f319ca 0xc0108869119e 0x1ebc34f870b0e42 0x8600380170ca2) (w 0x1ebc38580d30065 0x9600380170ca2 0x65c2b4892307d9 0x58429c83bb00ca)) (q (w 0x19342f28c5b02c6 0x3c2528423008e 0x86406988631486 0x1dc451687af0e16) (w 0x1c00b86510f5a 0x2192012c021004a 0xc012827901da 0x8601080070ca2)))) (q (q (q (w 0x12ec20283491a05 0x35a424e829f0e7a 0x1d944e88259064a 0xecc26886ef115e) (w 0x3394101821b065a 0xb4406c8a1b0be6 0x3c0018869119e 0x1a7c38587210f46)) (q (w 0x19443d289550f5e 0x860108007002e 0x864328802302c1 0x840d88007002e) (w 0xc1774023801e 0x1c00b86510f5e 0x19415a822903ae 0x4f40d8821902ca))) (q (q (w 0x24b400981930dd2 0x5c32887af0f46 0x3c081810f000e 0x1ed2011c0210046) (w 0x3bc0b489890a72 0x4cc436816115a6 0xe1c1808ce50246 0x3c001821905a2)) (q (w 0x1ebc34f870b10de 0x8c32887a3125a 0x15744db8007002e 0x86011800f0042) (w 0x8e00b8ce51199 0x2dc0d780ef0739 0x841aa8a270be6 0x2e443d7870b0046)))))) (q (q (q (q (q (w 0xf5409e84e30a72 0x19443d1892d001e 0x5a012c007002e 0x2d62019c0071b16) (w 0x1c440af826500ca 0x23140098a0d0206 0x48c09981af0886 0x289c2f9891f00aa)) (q (w 0x9401988df0a92 0x841aa80030046 0x1ebc34f870b001e 0x5c32887a3125a) (w 0x14541dc4025800e 0xc9c002846507ba 0x2409e891102d2 0x257a002c3d30c9a))) (q (q (w 0x17fc09181fd1c86 0x15245bf891f1436 0x1e8c49683d30c9a 0x1c32887af0e16) (w 0x293429c87c68067 0xcc4658a4303b2 0x1ebc385800305c6 0x1e8c49687a51206)) (q (w 0x3c00380170ca2 0x14e45414025804a 0xa3c05c80168067 0x96010800f004a) (w 0x257c29c86450689 0x24a40fe8123149a 0x1c2c1e9864d1436 0x19443d1892d0f5e)))) (q (q (q (w 0x312012c025000e 0x104012801719ca 0x3c18a828f0046 0x19443d7870b0042) (w 0x1792011c007002e 0x11c3268c9d16aa 0x8c01dc4a50846 0xeac0504041801e)) (q (w 0x201c0af821d0a4a 0x1042aa81bd051e 0x1e940128c9d0bca 0x11c32680170ca2) (w 0x3c01184a50846 0x1c2c5218021000e 0x10600386510f5e 0x24a409985e9004d))) (q (q (w 0x50c1c38a27016e 0x24b434f86e9001e 0x1c2c2f982d10f46 0x1c00b86510f5e) (w 0xd5413c88b5004f 0x10400380250042 0x19743038e3a8087 0x155c33d867d1686)) (q (w 0x62022c0030a72 0x138c2728ba707b2 0x38c40b804502d2 0xc46a89290246) (w 0x24b43d7870b001e 0x8c32686510f46 0x10402180ff13a2 0x1c00b802106aa))))) (q (q (q (q (w 0x197430382a48033 0xc5ca867b0cfa 0xf2c6b24045802e 0x1cbc02285530a9a) (w 0x24a409980e30d26 0xc00c8173070e 0x24b43d7870b004a 0x1e5c3d68a2d0f46)) (q (w 0x8c2d886510f56 0x3fc4e884cf05a2 0x841aa80410086 0x24b40c98007002e) (w 0x6600386510f46 0x19440018077004d 0xad44fd4021800e 0x11540034023802e))) (q (q (w 0x68430840258032 0x640b8800f022e 0x5c10c8025000e 0x5c42588020801f) (w 0x3a2010c0070032 0x1c2c00c83551256 0x8400386510f5e 0xcd4159400f801e)) (q (w 0x70c4628907164a 0x24a459180b701a2 0xe1c0118a271a12 0x1e8c49687210006) (w 0x1fa416887ab0f2e 0x17cc45689d11186 0x19443d7870b001e 0x34d400380170032)))) (q (q (q (w 0x75c1774021800e 0xcb437782591312 0x36450d82030436 0xc461818b115a) (w 0x842f9869f0e42 0x19443d7870b001e 0x24ac00380170032 0x1c32887af0e16)) (q (w 0x81406a8656800f 0x4429a899a801f 0x1a0c4de4017800e 0x8600380198aba) (w 0x8e003834d11e5 0x1c011834d0981 0xf449f8925099a 0x4409f81190042))) (q (q (w 0x27c2008c007002e 0x860038281037e 0x4600b801102e9 0x5e09380070711) (w 0x200c59b81cd11a9 0x8e00380111192 0x8a012c0070239 0x48c16a40238272)) (q (w 0x9e30087a31212 0x1fea01ec007011d 0x54c013805f0c9a 0xf468785270392) (w 0x193c69a87f5094a 0x9ec10f4041800e 0x4401180410087 0x9c32b4045800e))))))) (q (q (q (q (q (q (w 0x1c1aa8018808f 0x1c3418caa8033 0x1c1aa8019039a 0x1a0c67a40198046) (w 0x1c02180070aba 0x14e12a81268093 0x233402ac60114a5 0x844571822080c7)) (q (w 0x484009806304ce 0x1ccc49e89d705fa 0x6fc434834704f6 0x2c05e4063800e) (w 0x114011804900c6 0x2ac3d740198032 0x10c22a40498c9e 0x5c402280230092))) (q (q (w 0x1fc200cc0070032 0x10e01180111972 0x32022c23d043d 0x4340a9814b0c9a) (w 0x195c6878527004e 0x10c59b80251142 0x3600380230962 0xe3c501807300e9)) (q (w 0x1c2c0ab87fd0006 0x28b43d1892d0f5e 0x195c3d587970f5a 0x640068023000e) (w 0x30402040258022 0x8c00880250fee 0x2d8430d82bc804b 0x365c0958a53029e)))) (q (q (q (w 0x1ec2588157071e 0x1ebc37486bf0e16 0x1c32b87ad145a 0x6400680250046) (w 0x4469a80eb001b 0x2c0228018804b 0x34d40068025117a 0x3600380110046)) (q (w 0x1c4de401191de 0x4425289428033 0x360068175000e 0x463fe86b71001) (w 0x8e003805d0fe9 0x552012c93d0b51 0x34fc4eb823b04aa 0x106003805f1a82))) (q (q (w 0x1c8400181930165 0x194c3d1892d0f5e 0x11605e88668087 0x85a02ec8511151) (w 0x4202fc0130126 0x18e00380030502 0x8341a6837b024d 0x21c0a082210696)) (q (w 0xd3408a4069800e 0x1c08280690026 0x1c64f884fc80d3 0x440038063037e) (w 0x1c4f840118006 0x1e5c42c86b680c7 0x1de00186530f56 0x1d34403407f8022))))) (q (q (q (q (w 0x259c1bf86c90b42 0x26941a68111071a 0x238a043c0070b12 0x44044c2e309d2) (w 0xb0c03f88c71002 0x13f2008c01100fe 0x4fc433407f800e 0x1c2047c0070fea)) (q (w 0x1c600381bf11f2 0x18044ee81b91371 0x272409f82e310da 0x18044364093800e) (w 0xe342f6861f010e 0x4fc341850b1242 0x1fc13080070aba 0x218c23d85d70f9a))) (q (q (w 0x28b43b887970126 0x1e8c3d687ab0dd2 0x4fc03886530f5e 0x1c60038011011e) (w 0x4c093820d0441 0xb6c0f48a1f00b6 0xd1c17a893d05ba 0x1c0df826d00fe)) (q (w 0x195410a87fa810f 0x1fac47c80870686 0x1c00680710022 0x15142af8d3c810f) (w 0x82a049c60113ba 0x1fec2c4864d0b96 0x14342878093012b 0x343f980030b16)))) (q (q (q (w 0x2863d587970f46 0x1ca41128d210d11 0x12c31783c90972 0x26e44e085b70a8a) (w 0x1c2c300820513ba 0x1e944aa87af0dd2 0x25432987a31392 0x23c00183e70142)) (q (w 0x12e00687f30ca6 0x1ca4584839500e9 0x1ebc38587fd0dda 0x1eb451687a3125a) (w 0x11ec32987ab0f2e 0xc3a03ac50f0a1a 0x24c03a85450c0e 0x162c285850d0a1e))) (q (q (w 0x194c3d587970f46 0x1fac1a3800d0fe6 0x12c3f8807f04c2 0x21c32987ad0ee2) (w 0x12e008800300e2 0x12c400813f10e5 0x34d4008c0070022 0x9c413980248097)) (q (w 0x9600381bf0282 0x3402588fd1171 0x12e59b80118022 0xb6c0a0802500a5) (w 0x112c1c282f50116 0x1c13d826d037e 0x15244048c9a804b 0xd344b380ef0256)))))) (q (q (q (q (q (w 0x1574341850b11de 0x6fc15f800710e6 0x44012800710e6 0x243c59a40538096) (w 0x15240a6808d0d6a 0x3445c812b033a 0x5ac353407191ce 0x2c945ca89cd0d8a)) (q (w 0x21342a4808d16b6 0x1c4078812b033a 0x239c00688b90006 0x174025801100a6) (w 0xbf2008c04b0022 0x12e003800d0706 0xba029c205015d 0xbe00389f10222))) (q (q (w 0xad4241862d12f5 0x244009405d840a 0x1c2254071810a 0x21600382f480eb) (w 0xbda043c00705f1 0x1c17d408b800e 0x24600382fc811b 0x482049c007023d)) (q (w 0x1c16e4095800e 0x29e00381e08143 0xbca055c00705b5 0x1c1a640ad800e) (w 0x2ce00388f8815f 0x24e205bc0071269 0x1c4a140b9800e 0x306003894e817b)))) (q (q (q (w 0x2cea062c0070b85 0x1c08040cb800e 0x346003833a819b 0x2182069c0070381) (w 0x1c4c940d5800e 0x36600389a481af 0x229a06ec00701f9 0x1c49040e5800e)) (q (w 0x3ae00389de81d3 0x1dfa076c00712f9 0x1c0e640f1800e 0x3e6003899881e7) (w 0x56207dc007031d 0x1c1cb40fd800e 0x40e003821e8203 0x442083c0070389))) (q (q (w 0x1c08c410d800e 0x4260038108821f 0xce2088c0070529 0x1c1564113800e) (w 0x45e00381be822b 0xa0208cc007027d 0x1c13d411d800e 0x39e00380e6823f)) (q (w 0x2fa090c007028d 0x1c0db40bf800e 0x4a600381ec824b 0x79a097c00703d5) (w 0x1c082413f800e 0x51e0038370820b 0xd0a0a5c0070605 0x1c1d2414d800e))))) (q (q (q (q (w 0x55600383a282a7 0x17a003c0070235 0x474082826d054e 0x3c469405f822e) (w 0x1a4334804a801f 0x45c08e802b04ce 0xdfc02b824c8057 0x12e0b7810d14d2)) (q (w 0x1eba02bc0e3088d 0x522034c6530762 0x4ac0cd8a6f040e 0x18f401c808c8237) (w 0x2120abc00d0c72 0x21608f807517be 0xbb2045c0750115 0x3e00888a1001e))) (q (q (w 0x197409a8d8d0619 0x1c5c3c98aeb0c42 0x14c30088f70906 0x6340514159856a) (w 0x9a4065415b972a 0x5765da8b5903fe 0x323433880e51719 0x57e057865b0c56)) (q (w 0x5dc18082d901b9 0x19ec3038947031a 0x1b4039815f0cf2 0x25d403f815b02ba) (w 0x1e944aa870b056a 0x1eac3cb87a3125a 0x194c3d78721139e 0x3c4698683119e)))) (q (q (q (w 0x8400688af0006 0x1fdc08c886900fe 0x44034800f8022 0x234a010c01111a6) (w 0x940a688cd00aa 0x44006802110d2 0x6444664021801e 0x3a012c1fd040a)) (q (w 0x44010802517ce 0xeb2012c01111a6 0x2d84101845305ae 0x2234529854d00de) (w 0x1c2c0958a6f166a 0x1e8c49687af0d7e 0x1a632787ab0f2e 0x233c00688af0006))) (q (q (w 0x8401288a1001e 0x1a3400888d30022 0x3e008800d115e 0x3445c80471165) (w 0x96070802a8043 0x3c00687f30042 0x11c035402180fe 0xb3c046402b8022)) (q (w 0x17040fe82ff015e 0x1ebc05f870b0bfe 0xe3c1da801d0ca2 0x99c08a8039142e) (w 0xac2c4864d01c2 0x3c03f8117001a 0x52c00940218042 0xeec2718891027a))))))))) (q (q (q (q (q (q (q (q (w 0x19e429c86290b6a 0x2002023c6011356 0x24b4023405f80be 0x54404140479392) (w 0x1e4c40587e10222 0x47408288a9008e 0x17c4718601022e 0x200443980251002)) (q (w 0x3c03f800b0042 0x1f2012c0550043 0x29440fa87070f2e 0x18b42a9888d0216) (w 0xf8c0cd891b1356 0xb52023c6010256 0x32a02ac90f19b6 0x243c38b8ce90562))) (q (q (w 0x18b4446810b14a2 0x66c4738bcb1236 0x23bc00588730c02 0x29bc2e3816c80bf) (w 0x1c84385840d19d2 0x2c439805f0f86 0x9b401588e311de 0x17e010800f022e)) (q (w 0x17b467d8dc70c3d 0x1b60578d390afe 0x9446f80490041 0x124042886c8093) (w 0x195c3d7870b004a 0x1b2012c021022e 0x1c0c38389550f2e 0x66c44685530e92)))) (q (q (q (w 0x18b44d5860111ce 0x246c32e862b0cb6 0x126477800b10e6 0x3445c80110006) (w 0x3c02f88a911c6 0x46a036c021004a 0x1c843858797026a 0x1b43e187bd0f7e)) (q (w 0xc477800b10e6 0x238c300802111ce 0x3c02f80251152 0x49c055808c804b) (w 0x1c2c3e58a5280bf 0x1934010864f0f5e 0x86012858904ce 0xf6410780170f61))) (q (q (w 0x5e32685bf0b82 0x17e068820f00bd 0x17c6f282930001 0x8447781e9002e) (w 0xed401880390c9a 0x3408b85a90876 0x99c08a800f01c2 0x2002000c0250b12)) (q (w 0x162c0ac88a90112 0x238c43980010006 0xac007807f0016 0x3d409885ea802f) (w 0x814300805d0906 0x5c000801100d6 0x5e007802b02f2 0x3294474804b0fa5))))) (q (q (q (q (w 0x273c1af832b032e 0x1fc432887af0e42 0xad400780e10022 0x67c35540218002) (w 0xad403c847f1102 0x1f54297804a804b 0x12dc1bc80508057 0xcd423a83e913a6)) (q (w 0xc630486070196 0x24b4484818d0cf9 0xac3f940398f46 0x8a410180730062) (w 0x182406582690446 0xcac0cb815b0072 0x273c1af88810326 0x1ba44aa892d0f2e))) (q (q (w 0x1e8c3d587210e16 0x3432a87af0f4a 0x415a800f0006 0x8600b807f0042) (w 0x294012804b0fc1 0x43429780af01f6 0x181c57540258362 0x2dd4683402b88de)) (q (w 0x24b448781ff00bb 0x22a4012880080bf 0x5c070807f0042 0x5da010c001001e) (w 0x311c010406d928e 0x4ac53c40798002 0xad407088a900f6 0x8403c800f0002)))) (q (q (q (w 0x5cc4554021802e 0x3a448b804a80f3 0x241c02e407d8376 0x111c02b81330dde) (w 0xc141cd856280af 0x17639d80e3191a 0x1f32041c46f1af9 0x2c3f5807d80fa)) (q (w 0x1e40008a4900fe 0x84007801701c2 0x64c03440858022 0x21400187a3125a) (w 0x194400b80e100f2 0x44006802101fe 0x840bc800f0002 0xaac0114001801e))) (q (q (w 0x3469a88c30316 0x5e000800f0006 0x5c00680011819 0x100c2d2808c802f) (w 0x26c0868d391232 0xe406185ff0922 0x1c841af800d1992 0x24b42e58d830f5e)) (q (w 0x1962010c6510f46 0x56c01080cb03fa 0x24b4374870b1186 0x1ebc390835f0f46) (w 0xdac195818b0ca2 0x176a010c89f001a 0x273c02f80210462 0x230415a87af0e42)))))) (q (q (q (q (q (w 0x5c32887a300a6 0x3c69a800d0316 0x3460640218002 0xc72010c0010042) (w 0x8a403983e901ca 0x2ef423a85ab03a2 0x43429781890702 0x1ba415a83e7001a)) (q (w 0x1e5c3d289550f5e 0xcac0cb86550f56 0x25d40fe82031b06 0x1c844e7892d056a) (w 0x1eac3cb802b0f5e 0x1e8c029860d0b12 0x9a409640238caa 0x88c68f807305b2))) (q (q (w 0x1ba43858bb505fe 0xc2042c6550f5e 0x744018c22900e6 0x28c2ff85c102ae) (w 0xf9c00180231212 0x1e944aa86e90e16 0xcac3d58797125a 0x3c029860d0b12)) (q (w 0x273c042820303fa 0x1e8c02f87af0e42 0x5c01082b50caa 0x8e006800106d6) (w 0x14439f839100b9 0x11d43c88e4109da 0x190c05083810026 0x162c089808d024e)))) (q (q (q (w 0x1ba438588c30006 0x1e8c02987a512aa 0x29a43d587970056 0x1f5c07d80a906fe) (w 0xdac2978185147e 0x1ebc39089cf0656 0x25d40cb810d0caa 0x62c0108017056a)) (q (w 0x34000800f115a 0x394036867a80a3 0x8a469c80730cb6 0xc02881d10b42) (w 0x1e944aa86e90022 0x1eac3cb802b125a 0x273c04282030656 0x1e8c02f87af0e42))) (q (q (w 0x5c01082b50caa 0x62c3fa802306d6 0x445688c3001e 0x28c0184011801a) (w 0x14400881d11212 0x1ba438587f50006 0x273c0428203125a 0x1eac3cb87a300be)) (q (w 0x1ebc39087a512aa 0x62c00b82b50caa 0x445688c3001e 0x44638021001a) (w 0x1a4463400f8272 0x400188ad1186 0x8400b800f001a 0x6ec02540018272))))) (q (q (q (q (w 0x3e5388cea801b 0x21ca008cd0100fd 0x2cdc4634017966e 0x25409780868043) (w 0x32740be80ec8047 0x5f4185402b82c2 0x4f409d80d70026 0x43c25285210056)) (q (w 0xae08e80b9188a 0xaa018c03d00fd 0xc659b803100ee 0x236c00a802b1001) (w 0x1144064402b8002 0x1c2c36680a3032a 0x26ac63083e30f86 0x239c47186010b0a))) (q (q (w 0x35201ec00111b6 0x2fa413783cf0742 0x34c45485c7007a 0xd7c158840d0fc2) (w 0x2a1438b83db0352 0x2144000812b0a92 0x1d7a015c0310056 0xdb445b82b1026e)) (q (w 0x27ec48f8a2718de 0x1c2c3908549002a 0x19443d1892d0f5e 0x22e400088b1116a) (w 0x6403f402b8056 0x22b446388c3019e 0x23c200cc6830056 0x48c1ec8a850a72)))) (q (q (q (w 0x233403f803b15b6 0x1e8c3fb8c45004e 0x22f432987af0762 0x6600c88af11a6) (w 0x219c00b80110fd5 0x4600c886510d2 0x30409481d10289 0x240c08680af00c6)) (q (w 0x1924619401980fe 0x13640468b7b0c7a 0x2a429c855303f2 0xd453481890cf6) (w 0x2bc086850b06f2 0x372015c001035a 0x18cc24e81db070e 0xac25b84bf00ce))) (q (q (w 0x255438587f7119e 0x1e8c49687a51206 0x22043ec87ad145a 0xe4c32987af0e42) (w 0xae000807f1196 0x39c05a8291151d 0x27ac60080590026 0x49a018c10d073a)) (q (w 0x3dc13e80610cc6 0x1acc0a0403b8002 0x25d4002826f0542 0x7c40138197119a) (w 0x32943ec8099023a 0x22841c98018800b 0x47446587a5000a 0x1632980010fee))))))) (q (q (q (q (q (q (w 0x48c25580331509 0xc608683cd0062 0x604018802b1141 0x23343d787210fee) (w 0x65c32987a300a6 0xf1c00282b512ea 0xec2002c0110006 0x1432987af078e)) (q (w 0x4a409f8060800b 0x2bc086811d00c6 0x446d80150002 0x2004469868300fe) (w 0x2c45be4015800a 0xec02c86cd018e 0x19ec3f085c70f86 0x152406c80af12ba))) (q (q (w 0x19d405b8cf30cb6 0x428588ef015e 0x234c4548683057e 0x5406988d310a2) (w 0x16000800511a6 0x4c097806300fd 0x27c0b1813d0276 0x5605987eb021a)) (q (w 0x28a432a80190f49 0x1fac43580b3002a 0x7f412440158002 0xbc42ff812302aa) (w 0x1c2c5bf891f06da 0x663d1892d0f5e 0x217c28580350cf5 0x218c514807f015e)))) (q (q (q (w 0x240c4aa88690032 0x19443d1892d0f4a 0x1524000886b002a 0x14008887310d2) (w 0x160028869002e 0x21fc46388c31111 0x1fa002c00510ce 0x242008c11f0206)) (q (w 0x1fca00ac013025e 0x52008c1190022 0x2cdc00840178212 0x3e400a4011800a) (w 0x660778120802b 0x223416780930115 0x194c3d7870b023e 0x4445781190fee))) (q (q (w 0x129405e4011800a 0x13a018c07f0057 0x241db8e1f087a 0x34c01840338002) (w 0x46406987f30002 0xc60008011000a 0x1ec56a80cd029d 0x80c4668be91142)) (q (w 0x2d846ca86310a72 0x4ac4468b3514de 0x1afc3858883115e 0x24b43d289030f5e) (w 0x446586510f46 0xc400281190fee 0x37c3fd40118022 0xc62ff81190c02))))) (q (q (q (q (w 0xee3058615160d 0x9bc66280eb0249 0x4dc01d87fb0422 0xe7c01881fd060e) (w 0x273447f85ff0c52 0x24b45bf8b230cf6 0x1c2c4aa89031392 0x193c3d787a50f46)) (q (w 0xd540a98003023e 0x1d41f385490ffa 0xd2018c0010232 0xd1c33d80c10a16) (w 0x1e8c03f8903125a 0x1fc432a83930f4a 0x47c08c85490062 0x44000835502a6))) (q (q (w 0x15fa018cb37000a 0x154c2a688d50032 0x223459a82cf0c66 0x1ebc38588cf1106) (w 0x1e8c49687a512aa 0x47c08c87f70ca6 0x6601880050022 0xe7c07183370e7d)) (q (w 0x23fc33d862918aa 0xc2a4891f1646 0x1ebc38581190ffa 0x24b43d2890312aa) (w 0xd540a986510f46 0xc600080d30002 0x153431882d71465 0x111c6468d070c0e)))) (q (q (q (w 0x294c59a888d00de 0x1ebc35f870b0256 0x1e8c49687a51206 0x233c441803b8ca2) (w 0x446581190fee 0x4400c80050062 0x23c01088bc8023 0x4600283550022)) (q (w 0x6cc027401991de 0x329c23587e104c6 0x8608c880114d6 0xcdc4d5828714fd) (w 0x1b344968307032a 0x843ba87690e16 0x200447388950256 0x19cc679803f0232))) (q (q (w 0x5c01588b90a16 0x18b408f834701e2 0x103a010c0010cb6 0x24b425b8399066e) (w 0x1dac3b48cfb12aa 0x225401085691846 0x22e408c880111ce 0x5c01f802b11b6)) (q (w 0x18ac08f834701e2 0x2002010c0010cba 0x82018c119033a 0x231c46980310a92) (w 0x8600280190022 0x11ac3f0826317b1 0x6545358ca70162 0x1f0c3e086cd0ee2)))))) (q (q (q (q (q (w 0x464400812b0cf6 0x245fa8031007b 0x47c1a380f1002e 0x27fc032803c8063) (w 0x11ec08c8801033a 0x236c01888a90726 0x401588b911a6 0x231c46980210a92)) (q (w 0x34c00c80050022 0x46400888d31002 0x1609c8001000a 0xba008c5391669) (w 0x47407880198362 0x27ba015c0050043 0x7462a824d0c52 0x12940628bf8803b))) (q (q (w 0x36fc51a402f8002 0x18c431985530a9a 0x142ae888d166a 0x25543d7870b0006) (w 0x1e8c49687a51206 0x11443240318ca2 0x5a46a08bc0807b 0x81460240459506)) (q (w 0xc5d682270d12 0x4c05680408097 0x2fe431e802317e6 0x4e00080c5094a) (w 0x1c046827703f1 0x8e00080fc800f 0x9c3e2809d00d5 0x1fd44008651194a)))) (q (q (q (w 0x106002855d023a 0x3ec6418b27000d 0x10411e810d0362 0x1429780af06aa) (w 0x1aa003c00100fe 0x194460a802704de 0x1fd4400800907aa 0x15740a3801700b6)) (q (w 0x1fc07880af000a 0x6400240098002 0xe3c01a401781e2 0x1c429c83fb0cf6) (w 0x65c2bc8903125a 0x21743d287a30f8a 0x35143288cc712ea 0x1fd43fc880107a6))) (q (q (w 0xad4274806b002e 0x14bc00380f10012 0x8c002855d015e 0x35fa003c00100fe) (w 0x7c01b400983aa 0x11a430d81230266 0x1ebc390897502fe 0x181c1c987ad145a)) (q (w 0x142ae806b0c9a 0x18c416b8e0e802f 0x153400b818d0602 0x19ec48d86070a72) (w 0xe4c01a8d070cf2 0x1fcc3858903125a 0x14bc3d787a50f46 0x1fc432880f3015e))))) (q (q (q (q (w 0x1fd43fc87fd1002 0x1c03f8003000a 0x343ed40178002 0x236c4708cc9015e) (w 0x4002855d117e 0x18c40c68300801b 0x32c0ea84b30f8e 0x17c2ef89cf02b6)) (q (w 0x1c843858903125a 0x1ebc3d287a30072 0x6615a865112ea 0x644548025118d) (w 0x1574274806b001a 0x1c03f8003000a 0x1fc00b802b002e 0x1f0a006c043000f))) (q (q (w 0x4ac02382b108d2 0x1c0a18e0119d2 0x139c10383e711ce 0x374c02a40178c02) (w 0x5e00b8717125a 0x171c29c8be30819 0x1f3c60a812b008a 0x238c1e98d4504de)) (q (w 0x50c002802d002e 0x5e000800d000e 0xcc339857516b9 0xd742268c35009a) (w 0x468785270932 0x1240a487bc8033 0xac419580191172 0x4ac67483db0542)))) (q (q (q (w 0x23bc47380030336 0x81c45480050aba 0x10343f0860109ce 0x2d5c7138c3e803f) (w 0x18b432e8595167e 0x2d84636891b1796 0x272449689030f2e 0x1c5c38c871d121e)) (q (w 0x16142738207003e 0x239c46d80030c02 0x29a00fc0011152 0xfc40c3859b0d0a) (w 0x1d543c1861b0c32 0x32c2348bcb0e72 0x4ac0a487bd0726 0x22e4158819b0552))) (q (q (w 0xf6c150832b0032 0x239c46d800319d2 0x1f84454800511de 0x1c00b8001081a) (w 0x440174019801a 0x29ba008c64d0286 0x3804683812b0036 0xe4c057852f006a)) (q (w 0x1ae45b080111172 0x1c6c487892d1206 0x238c00c87170e32 0x50c00b88a9003e) (w 0x23bc46d8003000e 0x5e000800d000a 0x1534349836f081d 0x2cd410186310aa6)))))))) (q (q (q (q (w 0x2d845d6800f111a 0x243c4968903141e 0x33ac38b87190e36 0xc002802d1172) (w 0x415a88e711b6 0x80c0258236801f 0x4455180831172 0x27f4507879716c2)) (q (w 0x1c6c38e890f125a 0x22a403d8ceb0e2e 0xad427488e3001e 0x1c00688db002e) (w 0x72c003400d8002 0x19443d787211186 0x1faa003c00d118e 0x1fc002800b0042))) (q (q (w 0x2374005886a801b 0x294c006400f8002 0x1e2008c601000e 0x3405d803d0062) (w 0x15740c98007001e 0x40400a4017800a 0x4e08f802d0026 0x25c572826f01b5)) (q (w 0xa46ac803f0026 0x153459f8b570b26 0x181c31882d70a72 0x2cd45b085ff0c12) (w 0x50c529888d14de 0x1ebc3858003001a 0x1e8c49687a51206 0x2c472800f0ca2)))) (q (w 0x20400b8001000a 0x19443d1892d0022 0x1c0bc8005000e 0x3c5af800d800a) (w 0x8c005000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,67),(2,224),(3,704577),(4,1603336997244870697),(5,16980385985),(6,704552),(7,15100313664),(8,8121016406),(14,7748761951726308164506382143660037),(29,36573917207996454997925913),(43,945879885676057676874592362500),(60,109957605818432),(62,5132021626032032780995491692806160),(63,2064408),(64,123709420126272),(75,123709285892160),(121,15101255893),(127,116554675683392),(131,1139534415213011097),(156,87),(188,15100477504),(201,3129451),(547,11437458731452430729220),(609,8523364150336397279385),(901,3547447),(1070,123709689569481),(1153,3416421),(1174,3383679),(1300,8412616123095850721344),(1302,3514697),(1482,25636356155),(1503,118210788769887),(1698,1040455223679312073),(1774,1477220814515675153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x15c0918bbf1729 0x130c1c78009088e 0x1c2c6a283d310ba 0x24b43d289030f5e) (w 0x2600286510f46 0x1e45148ddd00f9 0x240c2ae801d0012 0x28b43d1892d0f4a)) (q (w 0x2c00786510f5a 0x40028107012e 0x1fc00587eb10da 0x3fa000c0050006) (w 0xec040855d01e6 0x64c00180810002 0x3432887a3125a 0x440028007001e))) (w 0x4e4002800702f2 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  intro h14 h15 h27 h28 h44 h52 h56 h58 h59 h62 h63 h64 h78 h91 h108 h120 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R Z1869 u108 108),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z172,Z4084,Z172,Z172⟩,(R u21 Z1130 21),(R u56 Z2031 56),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨(R Z484 u14 14),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u101 Z2316 101),Z3572⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R u101 Z1901 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z190,Z4105,Z190,Z190⟩,Z1182,(R u57 Z2080 57),Z3341⟩,⟨Z505,(R u85 Z1481 85),(R u78 Z2362 78),Z3619⟩,⟨(R u15 Z786 15),Z1749,Z2580,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4031 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1040,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z379,Z4126,Z379,Z379⟩,Z1216,Z2152,Z3445⟩,⟨(R (R Z564 u79 79) u91 91),(R u78 Z1538 78),(R u63 Z2388 63),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,Z2642,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u91 91),(R Z2217 u108 108),Z3509⟩,⟨(R Z614 u108 108),(R (R Z1632 u28 28) u64 64),Z2439,Z3746⟩,⟨Z904,Z1813,(R u37 (R u21 Z2719 21) 37),(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u37 Z1878 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z176,Z4088,Z176,Z176⟩,(R u21 Z1142 21),Z2046,Z3319⟩,⟨(R u78 Z491 78),Z1431,Z2325,Z3578⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4017,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z287 78),(R Z4111 u124 124),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u56 Z1191 56),(R u121 Z2100 121),Z3385⟩,⟨(R u15 Z517 15),(R u85 Z1493 85),(R u78 Z2368 78),Z3644⟩,⟨Z796,Z1754,(R Z2589 u122 122),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨Z403,(R Z4131 u62 62),Z403,Z403⟩,Z1225,(R (R Z2167 u108 108) u122 122),Z3463⟩,⟨Z576,(R u78 Z1543 78),(R u63 (R u15 Z2392 15) 63),Z3686⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,Z2646,Z3900⟩⟩,⟨⟨⟨Z149,Z4070,Z149,Z149⟩,(R u21 Z1081 21),Z2009,Z3199⟩,⟨⟨(R u65 Z446 65),(R Z4157 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2221 u108 108),Z3515⟩,⟨Z618,Z1646,(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨Z922,Z1831,(R u101 (R u85 Z2745 85) 101),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u101 Z1889 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z180,Z4092,Z180,Z180⟩,(R u85 Z1158 85),Z2055,Z3325⟩,⟨(R u78 Z497 78),(R (R Z1442 u91 91) u124 124),(R (R Z2352 u14 14) u62 62),Z3598⟩,⟨(R (R u15 Z747 15) u31 31),Z1723,Z2560,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,(R u56 Z1197 56),Z2117,Z3412⟩,⟨(R u27 Z522 27),(R (R Z1524 u14 14) u62 62),Z2372,Z3653⟩,⟨(R u78 Z816 78),Z1758,Z2594,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2183,Z3489⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1600 u79 79) u91 91),(R u63 (R u15 Z2401 15) 63),Z3712⟩,⟨Z883,Z1798,Z2689,Z3905⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,(R u85 Z1104 85),(R u56 Z2019 56),(R Z3207 u122 122)⟩,⟨Z463,Z1328,(R u37 Z2281 37),Z3524⟩,⟨(R u78 Z654 78),Z1652,Z2465,Z3762⟩,⟨Z927,(R (R Z1844 u44 44) u52 52),(R u56 Z2766 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u101 Z1894 101),(R u56 Z2863 56)⟩,⟨⟨Z184,(R Z4099 u62 62),Z184,Z184⟩,(R u85 Z1168 85),(R u57 Z2067 57),Z3333⟩,⟨Z501,Z1447,Z2356,Z3615⟩,⟨(R u15 Z782 15),Z1729,(R (R Z2565 u52 52) u58 58),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1035,(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4121 u124 124),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1202 56),(R (R Z2140 u44 44) u58 58),Z3434⟩,⟨(R u27 (R u15 Z531 15) 27),(R u78 Z1532 78),Z2382,Z3660⟩,⟨Z820,Z1763,(R (R Z2618 u52 52) u59 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z597,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2432 u79 79) u127 127),Z3719⟩,⟨Z898,Z1808,(R (R Z2699 u120 120) u124 124),Z3909⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,(R u85 Z1109 85),(R u56 Z2027 56),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨Z475,(R Z1338 u122 122),(R u101 Z2304 101),Z3563⟩,⟨(R u78 Z702 78),Z1657,(R Z2483 u108 108),Z3769⟩,⟨Z932,(R Z1865 u108 108),Z2797,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3938 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z944 27),(R Z1870 u108 108),(R u56 Z2812 56)⟩,⟨⟨Z173,Z4085,Z173,Z173⟩,(R u21 Z1132 21),Z2033,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨(R u78 Z486 78),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2317 101),Z3574⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1677 1) 37),Z2488,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z191,Z4107,Z191,Z191⟩,Z1187,Z2086,Z3352⟩,⟨Z512,(R u85 Z1487 85),(R u78 Z2365 78),Z3620⟩,⟨(R u15 Z787 15),Z1750,Z2583,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4032 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1041,Z1957,(R u121 Z2941 121)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,Z1219,Z2161,Z3447⟩,⟨Z565,Z1539,(R u15 Z2389 15),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2643,Z3886⟩⟩,⟨⟨⟨Z139,Z4067,Z139,Z139⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z437 65),(R Z4151 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R Z2218 u108 108),Z3510⟩,⟨(R Z615 u108 108),Z1637,Z2444,Z3747⟩,⟨Z906,Z1814,(R u37 (R u21 Z2720 21) 37),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u37 Z1879 37),(R u63 Z2823 63)⟩,⟨⟨Z177,Z4089,Z177,Z177⟩,(R Z1154 u31 31),Z2048,Z3321⟩,⟨(R u78 Z492 78),Z1432,Z2329,Z3579⟩,⟨(R u15 Z725 15),(R u101 (R u65 Z1703 65) 101),Z2541,Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z288 78),(R Z4112 u62 62),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1193,(R u121 Z2102 121),Z3395⟩,⟨(R u27 (R u15 Z518 15) 27),Z1500,Z2369,Z3645⟩,⟨Z797,Z1755,(R Z2591 u122 122),Z3862⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R Z1230 u120 120),(R Z2168 u122 122),Z3465⟩,⟨(R Z586 u28 28),Z1544,(R u63 Z2394 63),Z3690⟩,⟨(R u85 (R u65 Z868 65) 85),Z1791,Z2676,Z3901⟩⟩,⟨⟨⟨Z150,Z4071,Z150,Z150⟩,(R u21 Z1083 21),Z2011,Z3204⟩,⟨⟨(R u65 Z449 65),(R Z4158 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1312 u28 28) u58 58),Z2222,Z3517⟩,⟨(R (R Z643 u5 5) u14 14),Z1647,(R Z2459 u64 64),Z3759⟩,⟨Z923,(R (R Z1839 u44 44) u52 52),(R u101 (R u85 Z2746 85) 101),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,(R u101 Z1890 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z181,Z4094,Z181,Z181⟩,(R u85 Z1159 85),(R Z2058 u120 120),Z3327⟩,⟨(R u78 Z498 78),(R (R Z1443 u91 91) u124 124),(R (R Z2353 u14 14) u62 62),Z3604⟩,⟨(R (R u15 Z748 15) u31 31),Z1726,(R (R Z2562 u52 52) u58 58),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R Z323 u5 5),Z4117,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,Z2126,Z3417⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z1525 u14 14) u62 62),(R u78 Z2373 78),Z3654⟩,⟨(R u78 Z817 78),Z1759,Z2610,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4138 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R Z1605 u79 79) u91 91) u127 127),(R u63 (R u15 Z2402 15) 63),Z3713⟩,⟨Z894,Z1799,(R (R Z2694 u120 120) u124 124),Z3906⟩⟩,⟨⟨⟨Z157,(R Z4076 u124 124),Z157,Z157⟩,(R u85 Z1106 85),Z2022,(R Z3209 u122 122)⟩,⟨Z469,Z1331,(R u37 Z2284 37),Z3525⟩,⟨(R (R Z670 u69 69) u79 79),Z1653,Z2469,Z3763⟩,⟨Z928,Z1845,(R u56 Z2769 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u101 Z1895 101),(R u56 Z2869 56)⟩,⟨⟨Z185,(R Z4100 u62 62),Z185,Z185⟩,(R u85 Z1169 85),(R u57 Z2070 57),Z3335⟩,⟨(R u78 Z502 78),(R u21 Z1452 21),Z2358,Z3616⟩,⟨(R u15 Z783 15),Z1732,(R (R Z2567 u52 52) u58 58),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨Z353,(R Z4122 u62 62),Z353,Z353⟩,Z1203,(R (R Z2141 u44 44) u58 58),Z3436⟩,⟨Z542,Z1533,(R u63 Z2385 63),Z3661⟩,⟨Z821,Z1765,(R (R Z2619 u52 52) u59 59),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z3105⟩,⟨⟨(R u1 Z420 1),(R Z4145 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1268 121),(R Z2196 u59 59),Z3505⟩,⟨Z605,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2434 u79 79) u127 127),Z3721⟩,⟨Z899,Z1809,Z2700,Z3910⟩⟩,⟨⟨⟨Z161,Z4081,Z161,Z161⟩,(R u85 Z1111 85),(R u56 Z2028 56),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨Z479,(R Z1339 u122 122),(R u101 Z2310 101),Z3564⟩,⟨(R u78 Z710 78),Z1658,(R Z2484 u108 108),Z3773⟩,⟨Z934,(R Z1866 u108 108),(R Z2802 u120 120),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z945 27),(R u37 Z1873 37),(R u56 Z2813 56)⟩,⟨⟨Z174,Z4086,Z174,Z174⟩,(R u21 Z1133 21),Z2042,Z3317⟩,⟨Z488,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u101 Z2320 101),Z3575⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u52 52),Z1905,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,(R u56 Z1189 56),(R u121 Z2093 121),Z3359⟩,⟨(R u15 Z513 15),(R u85 Z1488 85),Z2366,Z3632⟩,⟨Z794,Z1752,Z2586,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,Z1220,(R (R Z2164 u108 108) u122 122),Z3449⟩,⟨Z566,Z1541,(R u63 Z2390 63),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1775,Z2644,Z3895⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z440 65),(R Z4152 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1305,(R Z2219 u108 108),Z3512⟩,⟨(R Z616 u108 108),Z1643,Z2450,Z3749⟩,⟨Z908,Z1817,(R u101 (R u85 Z2736 85) 101),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u37 Z1882 37),(R u63 Z2824 63)⟩,⟨⟨Z178,Z4090,Z178,Z178⟩,(R u85 Z1156 85),Z2050,Z3322⟩,⟨Z495,Z1434,Z2330,Z3589⟩,⟨(R u15 Z731 15),(R u101 (R u65 Z1704 65) 101),Z2548,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1020,(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z291 78),Z4114,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u56 Z1195 56),(R u121 Z2106 121),Z3397⟩,⟨(R u15 Z519 15),Z1501,(R u78 Z2370 78),Z3649⟩,⟨(R u78 Z814 78),Z1756,(R Z2592 u122 122),Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u121 Z3039 121)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R Z1231 u120 120),(R (R Z2169 u108 108) u122 122),Z3467⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1545 78),(R u63 (R u15 Z2398 15) 63),Z3703⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,Z2677,Z3903⟩⟩,⟨⟨⟨Z151,Z4072,Z151,Z151⟩,(R u21 Z1085 21),Z2016,(R Z3205 u122 122)⟩,⟨⟨Z455,(R Z4159 u62 62),Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),Z2276,Z3519⟩,⟨(R u78 Z650 78),Z1650,(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨Z924,(R (R Z1842 u44 44) u52 52),Z2753,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u91 91),(R u101 Z1891 101),(R Z2858 u127 127)⟩,⟨⟨Z182,(R Z4097 u124 124),Z182,Z182⟩,(R u85 Z1166 85),(R Z2060 u120 120),Z3328⟩,⟨Z499,(R (R Z1444 u91 91) u124 124),(R (R Z2354 u14 14) u62 62),Z3613⟩,⟨(R (R u15 Z749 15) u31 31),Z1727,(R (R Z2563 u52 52) u58 58),Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1033,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,(R u56 Z1200 56),Z2135,Z3432⟩,⟨(R u27 Z528 27),Z1527,(R u78 Z2374 78),Z3656⟩,⟨(R u78 Z818 78),Z1760,(R (R Z2615 u52 52) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R u37 Z1974 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z414 1),(R Z4139 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),Z3495⟩,⟨Z594,Z1606,Z2409,Z3715⟩,⟨Z896,Z1800,(R (R Z2695 u120 120) u124 124),Z3907⟩⟩,⟨⟨⟨Z158,(R Z4077 u62 62),Z158,Z158⟩,(R u85 Z1107 85),(R u56 Z2023 56),(R Z3210 u122 122)⟩,⟨Z473,(R Z1336 u122 122),(R u37 Z2287 37),Z3540⟩,⟨(R u78 Z699 78),Z1655,Z2471,Z3764⟩,⟨Z929,Z1854,(R Z2778 u62 62),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z992,(R u101 Z1896 101),(R u56 Z2875 56)⟩,⟨⟨Z186,Z4103,Z186,Z186⟩,(R u85 Z1171 85),(R u57 Z2074 57),Z3337⟩,⟨(R u78 Z503 78),(R u21 Z1456 21),(R u78 Z2359 78),Z3617⟩,⟨(R u15 Z784 15),Z1734,Z2574,Z3833⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,Z1038,(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z359,Z4124,Z359,Z359⟩,Z1213,(R Z2142 u58 58),Z3437⟩,⟨Z547,(R u78 Z1536 78),(R u15 Z2386 15),Z3663⟩,⟨Z822,Z1770,Z2626,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4048 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z421 1),(R Z4146 u62 62),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1271 121),Z2207,Z3506⟩,⟨Z612,(R (R Z1630 u31 31) u64 64),Z2435,Z3722⟩,⟨Z901,Z1810,(R u37 (R u21 Z2710 21) 37),Z3911⟩⟩,⟨⟨⟨Z162,Z4082,Z162,Z162⟩,(R u85 Z1112 85),Z2029,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨(R Z480 u14 14),(R Z1340 u122 122),(R u101 Z2311 101),Z3569⟩,⟨(R u78 Z713 78),Z1659,Z2485,Z3774⟩,⟨Z936,Z1867,(R Z2803 u120 120),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u37 Z1875 37),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z175,Z4087,Z175,Z175⟩,(R u21 Z1141 21),Z2044,Z3318⟩,⟨Z489,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u101 Z2322 101),Z3577⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1692 65) 101),Z2511,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1906 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u78 Z284 78),Z4109,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1190,(R u121 Z2096 121),Z3384⟩,⟨(R u27 Z515 27),(R u85 Z1490 85),Z2367,Z3635⟩,⟨Z795,Z1753,(R Z2588 u122 122),Z3860⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4036,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z402,(R Z4130 u124 124),Z402,Z402⟩,Z1222,(R (R Z2166 u108 108) u122 122),Z3460⟩,⟨Z570,(R u78 Z1542 78),(R u15 Z2391 15),Z3680⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2645,Z3899⟩⟩,⟨⟨⟨Z148,Z4069,Z148,Z148⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z3188⟩,⟨⟨(R u65 Z443 65),(R Z4156 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2220 u108 108),Z3514⟩,⟨(R Z617 u108 108),Z1645,(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨Z920,Z1818,(R u101 (R u85 Z2742 85) 101),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),Z2851⟩,⟨⟨Z179,Z4091,Z179,Z179⟩,(R u85 Z1157 85),Z2052,Z3323⟩,⟨(R u78 Z496 78),Z1437,Z2340,Z3591⟩,⟨(R (R u15 Z745 15) u31 31),Z1712,Z2551,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,(R u121 Z2109 121),Z3401⟩,⟨(R u27 Z520 27),Z1511,(R u78 Z2371 78),Z3651⟩,⟨(R u78 Z815 78),Z1757,(R Z2593 u122 122),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,Z1235,Z2170,Z3488⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1546 78),(R u63 Z2399 63),Z3708⟩,⟨(R u85 (R u65 Z875 65) 85),Z1797,Z2683,Z3904⟩⟩,⟨⟨⟨Z155,Z4073,Z155,Z155⟩,(R u85 Z1103 85),(R u56 Z2017 56),(R Z3206 u122 122)⟩,⟨⟨Z459,(R (R Z4165 u62 62) u124 124),Z459,Z459⟩,Z1316,(R u37 Z2278 37),Z3521⟩,⟨(R u78 Z651 78),Z1651,(R (R Z2461 u44 44) u64 64),Z3761⟩,⟨Z925,(R (R Z1843 u44 44) u52 52),(R u56 Z2765 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z988 u91 91),(R u101 Z1892 101),(R u56 Z2862 56)⟩,⟨⟨Z183,(R Z4098 u124 124),Z183,Z183⟩,(R u85 Z1167 85),Z2064,Z3331⟩,⟨Z500,(R (R Z1445 u91 91) u124 124),(R (R Z2355 u14 14) u62 62),Z3614⟩,⟨Z777,Z1728,(R Z2564 u52 52),Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1034,(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨Z336,Z4119,Z336,Z336⟩,(R u56 Z1201 56),(R (R Z2138 u44 44) u58 58),Z3433⟩,⟨(R u27 (R u15 Z529 15) 27),Z1530,(R u78 Z2375 78),Z3658⟩,⟨(R u78 Z819 78),Z1761,(R (R Z2616 u52 52) u59 59),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),Z1983,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2194 u44 44) u59 59),Z3496⟩,⟨Z596,Z1620,Z2413,Z3716⟩,⟨Z897,Z1801,(R (R Z2698 u120 120) u124 124),Z3908⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R u85 Z1108 85),(R u56 Z2025 56),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z474,(R Z1337 u122 122),(R u37 Z2290 37),Z3545⟩,⟨(R u78 Z700 78),Z1656,(R Z2482 u108 108),Z3767⟩,⟨Z930,Z1863,Z2796,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,(R u101 Z1898 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,Z1180,(R u57 Z2076 57),Z3339⟩,⟨(R u78 Z504 78),(R Z1470 u31 31),Z2361,Z3618⟩,⟨(R u15 Z785 15),Z1735,Z2579,Z3835⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,Z1039,(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z363,Z4125,Z363,Z363⟩,Z1214,(R (R Z2143 u44 44) u58 58),Z3439⟩,⟨(R (R Z559 u79 79) u91 91),Z1537,Z2387,Z3665⟩,⟨Z823,Z1771,Z2641,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,(R u121 Z1280 121),Z2215,Z3508⟩,⟨(R Z613 u108 108),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2437,Z3742⟩,⟨Z903,Z1811,(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩,⟨⟨⟨Z164,Z4083,Z164,Z164⟩,Z1129,(R u56 Z2030 56),Z3306⟩,⟨(R Z481 u14 14),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u101 Z2313 101),Z3570⟩,⟨(R u78 Z715 78),(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z3776⟩,⟨(R u27 Z941 27),(R Z1868 u108 108),Z2806,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
