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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 11274616867) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 1695939) (lf 7449731119)) (node (node (lf 84122371432581) (lf 13422362691) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 14430150867) (lf 210014909087838)) (node (lf 1237015) (lf 12416622761) (lf 14832853205) (lf 3408183)) (node (lf 2214797329) (lf 117111747322053) (lf 1603340847750348836) (lf 3539301))) (node (node (node (lf 2483200005) (lf 15033172003) (lf 2483200005) (lf 2483200005)) (lf 101716168335525) (lf 15906611405) (lf 811091)) (node (node (lf 1171471) (lf 2064579) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 117112149942421) (lf 3449251)) (node (lf 83573018345606) (lf 1548349) (lf 6510338135) (lf 3547567)) (node (lf 106113677861009) (lf 56630151028807) (lf 13208364209366475784230) (lf 3539313))) (node (node (node (lf 1543626759) (lf 109962437656616) (lf 1543626759) (lf 1543626759)) (lf 483363) (lf 13893165199) (lf 2023639)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 483379) (lf 1108007568553951430) (lf 3522841)) (node (lf 101715094462601) (lf 12886466746) (lf 53332690051153) (lf 3260747)) (node (lf 29139809902597) (lf 127007486173319) (lf 15638257833) (lf 83572547584016))) (node (node (node (lf 22541666164741) (lf 125356405981236) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 6510223377) (lf 16846119099)) (node (node (lf 99516071190675) (lf 15772467302) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 16846151899) (lf 3522857)) (node (lf 14832328853) (lf 680003) (lf 1153045214564942032) (lf 3277149)) (node (lf 6641602578041397330052) (lf 110514274869385) (lf 7315693645) (lf 10200834072)))) (node (node (node (node (lf 1335429) (lf 12885426211) (lf 1335429) (lf 1335429)) (lf 1035923583015338118) (lf 1679437) (lf 7449976913)) (node (node (lf 92919001391241) (lf 14362001475) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 14430134419) (lf 17248821441)) (node (lf 204823) (lf 12953526425) (lf 15101305045) (lf 3522871)) (node (lf 6509830161) (lf 117111478853765) (lf 130307497435301) (lf 3457383))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 128104447385737) (lf 5436465223) (lf 2056439)) (node (node (lf 26939175854089) (lf 125357748158536) (lf 26939175854089) (lf 26939175854089)) (lf 97318524493969) (lf 990909030104334484) (lf 3383707)) (node (lf 18143619768341) (lf 1423171021246464044) (lf 6376087639) (lf 3227975)) (node (lf 1335331) (lf 56630687948871) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 1712209) (lf 16577798329)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 1108007568553853078) (lf 3522847)) (node (lf 6789122479188201341064) (lf 35738221944865) (lf 12986944728738600452128) (lf 3391829)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 128108474212521) (lf 98965710602256))) (node (node (node (lf 40133852274697) (lf 16912908340) (lf 40133852274697) (lf 40133852274697)) (lf 12684992677) (lf 123709085556937) (lf 141304224653533)) (node (lf 117110136283283) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3309867)) (node (lf 14832377997) (lf 1728707) (lf 1153045214430625952) (lf 3408225)) (node (lf 8412526040113556504708) (lf 1044949476249747652) (lf 139104127590573) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 7315628109) (lf 202317522370640)) (node (node (lf 6198790635083801870468) (lf 15301640259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 51132995624981) (lf 3195139)) (node (lf 5838675991) (lf 4094124083) (lf 139103053717709) (lf 3326269)) (node (lf 53330676293657) (lf 125907840311429) (lf 1062975421309026468) (lf 3342701))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 7449731143) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 16913072200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864788446912544936) (lf 1540282755446358038) (lf 3326217)) (node (lf 10330320810210796666888) (lf 12953559221) (lf 778319) (lf 3408201)) (node (lf 811043) (lf 118211393167559) (lf 8781695141208057757862) (lf 3416479))) (node (node (node (lf 13355835527) (lf 16912810024) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 53331750395977) (lf 17181884600)) (node (node (lf 46730922074131) (lf 15033262176) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 6241869851) (lf 3211559)) (node (lf 828750302635278472) (lf 1441187618913386528) (lf 141302345490653) (lf 3539285)) (node (lf 99517413531813) (lf 44535120437257) (lf 909419) (lf 109960827043856))) (node (node (node (lf 79791760533807327459983364) (lf 116561118134336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218125) (lf 1008921229322191048) (lf 1153060609606910140)) (node (lf 99516071190661) (lf 20804157462) (lf 1567305453124927572) (lf 3211569)) (node (lf 990895282853200020) (lf 55530505183301) (lf 15504023779) (lf 3514795)) (node (lf 2751782919) (lf 1044949476249747592) (lf 1957999) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 14227767331) (lf 1089541) (lf 1089541)) (lf 1333088032240467976) (lf 14027432077) (lf 202317387923504)) (node (node (lf 11611021453) (lf 876611) (lf 11611021453) (lf 11611021453)) (lf 3288703017) (lf 1531270608053633044) (lf 3293443)) (node (lf 712727) (lf 12685107355) (lf 1826911) (lf 3440961)) (node (lf 15100813465) (lf 8412634141899923931268) (lf 1612349146651181126) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 16040730831) (lf 1859763)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 122609976631495) (lf 3408153)) (node (lf 1261025489527668744) (lf 139100905971885) (lf 123160269373646) (lf 3539273)) (node (lf 1859747) (lf 118210990497927) (lf 15638257893) (lf 3441023))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 5436448785) (lf 1007707)) (node (node (lf 46732801155093) (lf 15301697636) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740197) (lf 14967087323) (lf 3408169)) (node (lf 14698111123) (lf 9445602263833815416992) (lf 141302345490593) (lf 3473751)) (node (lf 125905424130181) (lf 1477220814650114056) (lf 1958123) (lf 125353990062096))) (node (node (node (lf 110510650499207) (lf 126456722931776) (lf 110510650499207) (lf 110510650499207)) (lf 3154436111) (lf 5839167571) (lf 210014909087838)) (node (lf 14295408773) (lf 106115288703145) (lf 123709890978005) (lf 3473717)) (node (lf 1288081172622163990) (lf 55530236715013) (lf 59930162274341) (lf 3391845)) (node (lf 6912532487) (lf 12175328519692063703106) (lf 909391) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 1794255) (lf 131407143362735)) (node (node (lf 110510650499205) (lf 13423370312) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 14698586323) (lf 17249050849)) (node (lf 1677910035) (lf 12416622745) (lf 16980353243) (lf 3424567)) (node (lf 4362346521) (lf 125907840344261) (lf 130307766132933) (lf 3359079))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 15906480269) (lf 811059)) (node (node (lf 9961593105863934074886) (lf 116561655005256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4362477585) (lf 120960574963908) (lf 3482023)) (node (lf 963853893275631750) (lf 35738222026805) (lf 6510338127) (lf 3178821)) (node (lf 123705863905425) (lf 56630687899719) (lf 128108608643271) (lf 3359091))) (node (node (node (lf 2617434119) (lf 116559507521576) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 16040845519) (lf 16577781975)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 999917328870719638) (lf 3326235)) (node (lf 101715631349909) (lf 12886466734) (lf 53332690051105) (lf 3293515)) (node (lf 55528894308389) (lf 127008023044231) (lf 128108608430249) (lf 9663963152))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 123709085573321) (lf 1135045110511911098)) (node (node (lf 117108257235091) (lf 16913317990) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 14967070875) (lf 3162411)) (node (lf 14832607387) (lf 811075) (lf 1013431976714698912) (lf 3293533)) (node (lf 8412526040113757855906) (lf 128106595147913) (lf 7315693613) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 6241787981) (lf 7449976881)) (node (node (lf 110511187435657) (lf 14362894422) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 14698569875) (lf 141304157438144)) (node (lf 5838675991) (lf 12416524441) (lf 139103322218701) (lf 3391803)) (node (lf 6510092321) (lf 125907571875973) (lf 1062977070778040516) (lf 3506535))) (node (node (node (lf 11074084997) (lf 15436374118) (lf 11074084997) (lf 11074084997)) (lf 128105521225897) (lf 6376005711) (lf 2023651)) (node (node (lf 6493974569610265067656) (lf 126457259802696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 120960574849172) (lf 3178761)) (node (lf 13745439023113) (lf 12685107381) (lf 778331) (lf 3293511)) (node (lf 303139) (lf 98530627489893313900199942) (lf 127008828350631) (lf 3449251))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 53331750412361) (lf 17248886969)) (node (node (lf 14161240211) (lf 16913186902) (lf 14161240211) (lf 14161240211)) (lf 837768498751226002) (lf 9076798001593970114710) (lf 3178789)) (node (lf 720660063086346376) (lf 175926223011888) (lf 1585320401457250336) (lf 3424597)) (node (lf 88253503491431971867082756) (lf 1646665) (lf 15638012073) (lf 105562780467216))) (node (node (node (lf 40134926016521) (lf 12885450816) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 114912724066449) (lf 141304224653501)) (node (lf 10268876933) (lf 846777897163456660) (lf 1810525) (lf 3326251)) (node (lf 14832607393) (lf 1859779) (lf 1859683) (lf 3440993)) (node (lf 1368103) (lf 936859236700815496) (lf 139104127393965) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 14027432133) (lf 202317522370608)) (node (node (lf 7379454313395251101828) (lf 15302418532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719401) (lf 51132995510293) (lf 3227907)) (node (lf 188435) (lf 4094124059) (lf 14832804045) (lf 3350935)) (node (lf 53330676293649) (lf 125908377182341) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 7449862223) (lf 2056403)) (node (node (lf 7674638256168252850312) (lf 117661971955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446912544912) (lf 1540278906820018198) (lf 3211535)) (node (lf 1261025489527685140) (lf 139101174472885) (lf 123710025195735) (lf 3424585)) (node (lf 1351843) (lf 127007486189767) (lf 9076843046387410583718) (lf 3359103))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 5436448841) (lf 16510681272)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136125460) (lf 6376087635) (lf 3227943)) (node (lf 828750302635262088) (lf 106115557171361) (lf 123710025212065) (lf 3359063)) (node (lf 125905692598437) (lf 1477224663142154308) (lf 876643) (lf 116557896908816))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 941365585509941392) (lf 1153060609606779068)) (node (lf 117108257235077) (lf 170427658059798) (lf 1567305453124927564) (lf 3309873)) (node (lf 990895282853200012) (lf 42336097181701) (lf 8634112179769926238370) (lf 3539297)) (node (lf 6912548903) (lf 1044949476249731208) (lf 909415) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508168) (lf 14832738501) (lf 1007715)) (node (node (lf 13758505101) (lf 1925187) (lf 13758505101) (lf 13758505101)) (lf 4362477613) (lf 12544200348022960848916) (lf 3326211)) (node (lf 5838659591) (lf 16845873339) (lf 6510338139) (lf 3473729)) (node (lf 12953329809) (lf 8412670170696942895236) (lf 1612349146651181094) (lf 3457393))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 385069) (lf 14027448463) (lf 1728691)) (node (node (lf 1812111379) (lf 14227955796) (lf 1812111379) (lf 1812111379)) (lf 434227) (lf 118211661586583) (lf 3424537)) (node (lf 101715094462613) (lf 16980091061) (lf 123160269340878) (lf 3162443)) (node (lf 1351717) (lf 127007083520135) (lf 128108608659657) (lf 3473791))) (node (node (node (lf 22541666164743) (lf 116560312827956) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 6510223433) (lf 1007675)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 101716973740181) (lf 16846135515) (lf 3424553)) (node (lf 119859250946194) (lf 1597507) (lf 141302345474257) (lf 3490135)) (node (lf 99517413499013) (lf 1477224663142154248) (lf 1925347) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 6107603027) (lf 25636585582)) (node (lf 14295670933) (lf 106115288703129) (lf 139103322218715) (lf 3506485)) (node (lf 1288081172622163982) (lf 55531042086981) (lf 1603340847750594628) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 909359) (lf 10201423896))))) (node (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 783718705347707014) (lf 1794243) (lf 131407344877774)) (node (node (lf 92919001325701) (lf 14227767363) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 14295916691) (lf 17249050817)) (node (lf 1677910035) (lf 106115288604825) (lf 123709890928845) (lf 3473719)) (node (lf 6509830169) (lf 112713432342661) (lf 130307766132901) (lf 3408231))) (node (node (node (lf 4630814725) (lf 15301640227) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 8707854109071898083468) (lf 679987)) (node (node (lf 113259362508934) (lf 117661166649416) (lf 113259362508934) (lf 113259362508934)) (lf 91880723694654925561987088) (lf 120960574963860) (lf 3514795)) (node (lf 117657878806662) (lf 35738221977645) (lf 6510338127) (lf 3227973)) (node (lf 123708011454617) (lf 47833655336967) (lf 131407277777095) (lf 3391859))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 14966972559) (lf 17249001705)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 1108007568553951382) (lf 3359007)) (node (lf 101715094446217) (lf 12819316910) (lf 1585320401457348688) (lf 3342667)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 15638241481) (lf 10939924496))) (node (node (node (lf 40134925950981) (lf 12080472116) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 114912858284177) (lf 141304224768237)) (node (node (lf 12147925139) (lf 2064491) (lf 12147925139) (lf 12147925139)) (lf 846777897163571348) (lf 14698569883) (lf 3195179)) (node (lf 10805747853) (lf 1614019) (lf 1153045214564941984) (lf 3318163)) (node (lf 8412490009117514285188) (lf 128107132035269) (lf 13429720636300764741676) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 6241755205) (lf 7449747505)) (node (node (lf 110512261177481) (lf 15033172035) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 8043744303020015894674) (lf 3162371)) (node (lf 1677910023) (lf 864792845361676440) (lf 15101305037) (lf 3178813)) (node (lf 35736342700049) (lf 125908377247941) (lf 1062977070778040484) (lf 3539303))) (node (node (node (lf 13221568645) (lf 876579) (lf 13221568645) (lf 13221568645)) (lf 128105521160329) (lf 7449747535) (lf 2023635)) (node (node (lf 7674566190327676371080) (lf 13422649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 1761367) (lf 3211529)) (node (lf 18143619768329) (lf 139100906021045) (lf 6376054863) (lf 3342663)) (node (lf 319523) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 3187075))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 5436465225) (lf 17181884648)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 1794139) (lf 3227941)) (node (lf 828750302635278484) (lf 175926223011872) (lf 1585320401323032608) (lf 3473749)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 1049465172316979368) (lf 9664225296))) (node (node (node (lf 40134926082057) (lf 13087801408) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 123709085556881) (lf 141304224522429)) (node (lf 12147957909) (lf 3422871575) (lf 53332555817045) (lf 3457327)) (node (lf 846764701211852940) (lf 1613893) (lf 6913040483) (lf 3473761)) (node (lf 3154452519) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 13422362659) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 14832771277) (lf 1657385143260282928)) (node (node (lf 9731940485) (lf 15435874371) (lf 9731940485) (lf 9731940485)) (lf 4362477615) (lf 1531274456545771588) (lf 3252619)) (node (lf 5838659603) (lf 8254873627) (lf 16980353237) (lf 3375425)) (node (lf 10805780625) (lf 8412670172896167502018) (lf 1892455) (lf 3375473))) (node (node (node (lf 13221666949) (lf 2064419) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 14027448519) (lf 2056371)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 864788446912512144) (lf 1540282755446259734) (lf 3277077)) (node (lf 1261021641035644936) (lf 16980123837) (lf 123710025162959) (lf 3457353)) (node (lf 1368227) (lf 113812943986823) (lf 9076870068535266164902) (lf 3383707))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 44535388905489) (lf 17181769912)) (node (node (lf 29138736029701) (lf 16913268832) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 8255168603) (lf 3309863)) (node (lf 1269787) (lf 9445602264933595545760) (lf 141302345490641) (lf 3408215)) (node (lf 99517145063557) (lf 12101424440460528091144) (lf 1007723) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 1008921229322190992) (lf 1139548160517701820)) (node (lf 117110136316053) (lf 20804059158) (lf 1567303803656110156) (lf 3375413)) (node (lf 990895282450497676) (lf 55531042054213) (lf 1876069) (lf 3342691)) (node (lf 56627600613383) (lf 745549) (lf 7449927759) (lf 123155503644696)))) (node (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 1333091880732491784) (lf 15906480325) (lf 1007699)) (node (node (lf 13758472325) (lf 1597547) (lf 13758472325) (lf 13758472325)) (lf 35737416572945) (lf 1531274456545656852) (lf 3350935)) (node (lf 118207768879251) (lf 12819325083) (lf 6510338139) (lf 3506497)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3482023))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 368675) (lf 14966972615) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 15772319828) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 122609976533143) (lf 3473689)) (node (lf 88520954929289) (lf 16980091053) (lf 122610177982670) (lf 3195211)) (node (lf 29140078370853) (lf 127008023109831) (lf 128108608659625) (lf 3506559))) (node (node (node (lf 40133852209159) (lf 117659824472116) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 53331750363153) (lf 16980599003)) (node (node (lf 10182981059645083369476) (lf 16913301604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 103916265447589) (lf 14832853147) (lf 3457321)) (node (lf 12684894363) (lf 565315) (lf 123709890896033) (lf 3539287)) (node (lf 125906229502117) (lf 1477224663142137864) (lf 2056427) (lf 9664552976))) (node (node (node (lf 110511187370119) (lf 15772155968) (lf 110511187370119) (lf 110511187370119)) (lf 11142328842871013425166) (lf 5704933395) (lf 25636585566)) (node (lf 117110136283269) (lf 12953526453) (lf 15101305051) (lf 3522869)) (node (lf 1288081172622131214) (lf 55531042021381) (lf 1603340847750594596) (lf 3457381)) (node (lf 96218610196615) (lf 1679555) (lf 7449927759) (lf 15771828248))))) (node (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 1035920284480454790) (lf 1053962173398220994) (lf 131407344681134)) (node (node (lf 110511187370117) (lf 14228676692) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 14698602707) (lf 141304224555201)) (node (lf 47830433718291) (lf 12953526441) (lf 139103322218709) (lf 3506487)) (node (lf 4362346513) (lf 125908377215173) (lf 128108474179749) (lf 3424615))) (node (node (node (lf 9463472261) (lf 15302156388) (lf 9463472261) (lf 9463472261)) (lf 101716168319113) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 113261375774854) (lf 123158724870216) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783081) (lf 117112082825364) (lf 3547567)) (node (lf 1253401) (lf 1423172670715281452) (lf 794719) (lf 3211591)) (node (lf 123708011454609) (lf 56629748359175) (lf 128108608413863) (lf 3539315))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 16040714383) (lf 17249001657)) (node (node (lf 14161207443) (lf 14362173526) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 1108003719927611542) (lf 3490079)) (node (lf 101715631349897) (lf 1581121) (lf 1585320401457348640) (lf 3375445)) (node (lf 55528894341157) (lf 8486430125394151096454) (lf 15638241449) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 15772057652) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 123709085573265) (lf 141304224768221)) (node (node (lf 14295408787) (lf 2064619) (lf 14295408787) (lf 14295408787)) (lf 828761849185206420) (lf 16846119067) (lf 3244331)) (node (lf 12684894357) (lf 1630403) (lf 1153045214564843680) (lf 3375457)) (node (lf 8412526037914533249156) (lf 128106595131529) (lf 139104127590605) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 7315497029) (lf 7315529777)) (node (node (lf 110512261243017) (lf 15033983072) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 1744981) (lf 3187075)) (node (lf 47830433718279) (lf 1531963) (lf 16980386013) (lf 3309885)) (node (lf 53328528744465) (lf 117111747289221) (lf 1044961022799544484) (lf 3309933))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 6375989319) (lf 2023603)) (node (node (lf 7674638247921714299016) (lf 15772221512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 1540282755446358086) (lf 3293449)) (node (lf 18143619751945) (lf 16980091067) (lf 778327) (lf 3375433)) (node (lf 417827) (lf 98531217821735768159698950) (lf 9076870068535266394278) (lf 3219847))) (node (node (node (lf 10134610055) (lf 15771959336) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 6510223439) (lf 140753999036600)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 6376104027) (lf 3309861)) (node (lf 828746454143238280) (lf 175926222913568) (lf 123710025212113) (lf 3490133)) (node (lf 88255274414894044026257412) (lf 44535120453641) (lf 893035) (lf 13087408144))) (node (node (node (lf 79790579942186610048679940) (lf 109964048269376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 123709085524113) (lf 1153060609606910172)) (node (lf 14295441557) (lf 20804157478) (lf 53332555767885) (lf 3178801)) (node (lf 990879889287708812) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 56628003282983) (lf 1044945627757707400) (lf 1135037413930401964) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 13423108168) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732508196) (lf 15906513101) (lf 202317522141232)) (node (node (lf 112709673787525) (lf 15436636262) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605737) (lf 1531274456545771540) (lf 3260675)) (node (lf 188423) (lf 11585104750433446281242) (lf 16980353229) (lf 3408193)) (node (lf 12953329817) (lf 7822338331541218279556) (lf 56631493189671) (lf 3408241))) (node (node (node (lf 13221798021) (lf 2064547) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 14966989007) (lf 1859795)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 864788446778294416) (lf 12617996332616565440534) (lf 3375385)) (node (lf 1261025489527685128) (lf 12685058221) (lf 123160269373654) (lf 3490121)) (node (lf 1466531) (lf 127008023060679) (lf 9076870067985174806694) (lf 3408255))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 6510223437) (lf 2056315)) (node (node (lf 46730922074117) (lf 126459138850916) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 6376087579) (lf 3375401)) (node (lf 1270064576834265106) (lf 9445602264933595480224) (lf 123710025113761) (lf 3424599)) (node (lf 125906229469349) (lf 12101424440460528091144) (lf 1941739) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 1728595) (lf 1153060608667254972)) (node (lf 12147925125) (lf 170427658059798) (lf 1567305453124878412) (lf 3391797)) (node (lf 990895282853150860) (lf 46734143692805) (lf 59930162520133) (lf 3375461)) (node (lf 6912598055) (lf 647235) (lf 7449927727) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 13758931085) (lf 1007667)) (node (node (lf 918828891648401540) (lf 2064451) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477609) (lf 121510330785989) (lf 3416479)) (node (lf 118207768879239) (lf 12550824091) (lf 6510338135) (lf 3522881)) (node (lf 15101075617) (lf 1630279) (lf 1612349146650951718) (lf 3506545))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 16040714439) (lf 2023655)) (node (node (lf 10403094675) (lf 16913170516) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 135804653068439) (lf 3490073)) (node (lf 101715631349911) (lf 9298023808194401697964) (lf 1843297) (lf 3244363)) (node (lf 55528357437477) (lf 118211393151111) (lf 15638257865) (lf 3539327))) (node (node (node (lf 40134925950983) (lf 123157382692916) (lf 40134925950983) (lf 40134925950983)) (lf 7315234853) (lf 5436416017) (lf 16980598971)) (node (node (lf 10268876947) (lf 15435915366) (lf 10268876947) (lf 10268876947)) (lf 103916265447573) (lf 14967070931) (lf 3506473)) (node (lf 14832378011) (lf 581699) (lf 141302345375905) (lf 3178845)) (node (lf 125906229436549) (lf 128106595147973) (lf 1941613) (lf 16912613392))) (node (node (node (lf 110512261111943) (lf 16913006656) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 5839151123) (lf 25636487262)) (node (lf 7822230218758660702340) (lf 101716973658265) (lf 139103053766869) (lf 3359031)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 1603336999258325028) (lf 3506533)) (node (lf 127005338443943) (lf 1794253) (lf 7449927727) (lf 16912678936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d2474c3a3095d 0x20400b48eb8a2a 0x1eac3b548ed80ea 0x75417548ef8d76) (w 0x11e425848f181ee 0x23d630e867c91e7 0x23de03e8087002d 0x1e5c47cc7b10ef1)) (q (w 0x1aa43a984b491f7 0x12d247ec1370d6e 0x36416948ff8a42 0x1d4a481c2bb1203) (w 0x241e39789058f6a 0x24261d183d9096a 0x1c1c2ce862305e5 0x1d6c35186a50f12))) (q (q (w 0x242e0f984b50eb2 0x1adc486c7b50dfd 0x4cc488c2f1121f 0x245606c89138576) (w 0x245e02d80610005 0x73412181ed05dd 0x1a3c34a86cb0dce 0x2466001868d0d26)) (q (w 0x19ea48dc1110265 0xc640ad491d8be6 0x24860b78177123f 0x248e33e861f05e1) (w 0x1a8435287b90e0e 0x12c2492c7570eb6 0x39c00b49278c4a 0x24a625184a5006a)))) (q (q (q (w 0x19bc495c6330949 0x24be15d82f0925b 0x190c1e349318232 0x1eca499c4c3098a) (w 0x46425949358f6a 0x12c249cc479126f 0x464297893b924a 0x18b4264493d88f2)) (q (w 0x14d41d884c38986 0x24fe1c484a68993 0x42c47f494181fa 0x250e185883a91ff) (w 0x251635487b30cfd 0x21d24a3c3010ca5 0x21fa4a4c6850d06 0x252e4a488d50d12))) (q (q (w 0x16624a6c6290cdd 0x3d4252494f8ada 0x254e3d8871692a3 0x19544a1c3091285) (w 0x255e3da876692ab 0x256e2a589598f66 0x1e8e35487a30c4d 0x1c5435487b30cf9)) (q (w 0x1e243ce875892bb 0x258648686f492bf 0x15fa4b1c5cb0ca9 0x1ec43a449658c42) (w 0x21da4b4c76912cf 0x162a4b5c83b0b8e 0x255c3a9496d8b92 0x25be4a2876692af))))) (q (q (q (q (w 0x1dba4b8c3b70b65 0x25d638e89738ee2 0x254c37b49778a96 0x1a7c37b82d492a7) (w 0x25ee1db84c692f3 0x250c3f283070fd1 0x1d2e3d5874a92fb 0x1d3c35286fb05a9)) (q (w 0x260630e867892ff 0x1d2434f87690a99 0x26164ad867c9307 0x20e24c3c3810945) (w 0x258a4c4c3030616 0x1ed438a498b8602 0x1aa438a834e931b 0x243438a498f8f66))) (q (q (w 0x264e1a782ef1323 0xbba4cac62f05c9 0xe04255427984f2 0x26662118674932f) (w 0xb524cdc6ff05dd 0x1ed43ca499d8576 0x19ea4d0c783133f 0x3d40a749a38c3e)) (q (w 0x1ba43b28742934b 0x19424d3c24307f2 0x26ae45289a98c82 0x3a44d6c2c705c9) (w 0x26c62e58652935f 0x19ca4d9c3b9002d 0x1a7437549b58666 0x120425246eb8486)))) (q (q (q (w 0x26e647a84ae936f 0x19ca4ddc6230afd 0x197c12a49bd8676 0x270628f854a937f) (w 0x270e352876f0a95 0x216a4e2c977069d 0x19fa4e3c0ed01de 0x145425249c98be6)) (q (w 0x140428984069397 0x1a9438e834e939b 0x104c1f8476f8ede 0x98c12a49cf87de) (w 0x27463d886f684c7 0x12624e9c30b1081 0x275615d897f92fe 0x12643be879d0e99))) (q (q (w 0x26343d949d78afe 0x27664c7867e931b 0x1d3a4c1c9830939 0xc04327474f8ee2) (w 0x26ce1b389b293b7 0x8d24eec5590ce5 0x19da4efc1b3036a 0x1ed43c149e18bbe)) (q (w 0x19f24f2c77713c7 0x187c33e49e78cb2 0x27ae32e84e893d3 0x12624f6c503080d) (w 0x1ba412149ef8c4a 0x267e4cf87b28dd3 0x19ea4f8c67f0c2e 0x143c4de49f3933e)))))) (q (q (q (q (q (w 0x136420d840693eb 0x122c0ac84e893ef 0x27e62f8867e82b3 0x17cc35487830b31) (w 0x23d425849fb8ada 0x27fe34f870093fb 0x28060cb80ed02a5 0x280e0cb833506b1)) (q (w 0x24a2502c9910699 0x281e24089cd939a 0xd9c45783c51146 0xd32504c057036a) (w 0x282e37b869f0e2e 0x283e15d8a0d85a6 0x12aa508c4db0c79 0x5c289838101f2))) (q (q (w 0x27342418485080e 0x101c28989969427 0x105425549978906 0x101c47b838107e6) (w 0x1a2a47bc483090a 0x12941c0840709fe 0x23de1b388f7094e 0x285607980e3002d)) (q (w 0x264a47bc36711ee 0x286615d8a17853e 0xb4250dc05902a5 0x27dc2524a0b9416) (w 0x198a4fbca15094e 0x2856128824f09c2 0x27de24089f70989 0x28763f8830310b5)))) (q (q (q (w 0x129416586670c79 0x12044fb813b023a 0x24cc28c867c8ccf 0xbd417781010c3e) (w 0x1c5435486ff0f66 0x1aa44cd49f7869e 0xb4450fc6f51337 0x281650282ee9443)) (q (w 0x288e37b87b10db1 0x1c62512c0eb02a5 0x23da513c6db0f56 0x169c02b81b50766) (w 0x28a61c3858e91ef 0x265a330c6610c79 0x12ba4cbc9cd01f6 0x1aa43a98a2b8a3e))) (q (q (w 0x265e0da8996945b 0x284a517c62505a5 0x15c0da83670766 0x281c1e24a318ffa) (w 0x28ce02b81b506ce 0x1a943dc875b1371 0xbbc38187070d42 0x1ff451949b98a3e)) (q (w 0x28de3d58756946b 0x28ee2578a398f72 0x26e430f86250cfa 0xef451a49b98a3e) (w 0x7ac1cf89b90fe6 0x62c1a74a319462 0x28f63d58732946b 0x29061ed8a3f8ed6))))) (q (q (q (q (w 0x7ac4dc4a438a96 0x1c0e3d58702948b 0x19f41778a478f72 0x292e08c82f29493) (w 0x1f02526c6a90dfe 0x1ea43494a4f80d6 0x294e00186e714a3 0x162c2c7826d0bdd)) (q (w 0x29161cf8a4494ab 0xe7c4dc4a578fe6 0x1b6e3d586da94b3 0x62c2a54a5b8f32) (w 0xc528873e94bb 0xaec1684a5187f2 0x29863d4873e94bf 0x1cc2516ca2d0e8d))) (q (q (w 0x1252531c7490f62 0x13ac1ba854d12d2 0x99c2c686750fee 0xacc0c9821f04ca) (w 0x116c3f487c1056a 0x140c274421f84fe 0x6d41568255063e 0x18fc32e863d0ffa)) (q (w 0x81413f85ab090e 0x15c0da827f043e 0x1a1451887f10b4e 0x16ac52287f30cba) (w 0x1640bf80b2843f 0x1b5c38a821b069e 0xa7c17786ff0d52 0x5a532c2b903d6)))) (q (q (q (w 0x162c0ec866902b2 0xdb41ba87f70b1e 0x19741cf836707a6 0x29a64cd872e94cf) (w 0x6d453287e514ce 0x16ac2d3805703d6 0x264a532c2b908b6 0xa8c0c982b903d6)) (q (w 0x1fc410f8a650f82 0x18f434287e91462 0x101c243863f0cba 0x1fcc1b387fd077a) (w 0x162a10fc5ab148a 0xdd43fb8a658bce 0x5fc1a74a6786da 0x1ac3e08097015a))) (q (q (w 0x1c6436f821b00b2 0x1ccc39b86a10d4a 0x1632535c29f07a6 0x1cbc1e94a6d8bce) (w 0xbbc537c6ff0d52 0x1f9418087e70576 0x122400b865314d6 0x6d431f839f06ce)) (q (w 0x29ae2d3805703d6 0x40415d8a6f05e5 0xd9c18089330fce 0xf2c02b81eb073e) (w 0xb2432f863c94df 0xe440e9801704aa 0x29c62f3858b0b1a 0x15fc539c62305dd))))))) (q (q (q (q (q (q (w 0x29de0f581bb14eb 0xbaa53cc2bb05dd 0x29dc53c87e70676 0x1d243bc8499019a) (w 0x1cc4354869f0dfe 0x29c43fb83d30e5e 0xe7c1b381ff14de 0x15c0f581b50c7e)) (q (w 0x29143f983bd0ffa 0x28c43f88a6708b6 0x2b2537c5a70b56 0x64c02c87c10136) (w 0x1b7c1a7821b02fe 0x1cdc35086a50e32 0x1f9414f83d30e66 0x87c5338a6b14de))) (q (q (w 0x16ac2d381eb073e 0x29143f98a310fe2 0x87e22d86850fd2 0x5fc535c5270a95) (w 0xcec53c87e694df 0x12640668a6f02ee 0x1a8437f87490ed6 0x1cc439986a90d3e)) (q (w 0x106453383d30e5e 0xe7c10f8471082a 0x16ac2d381eb0a7e 0xef41e58a310fe2) (w 0x87e22d8a450fe6 0x28c6197833d04a9 0x29a4f6c51713d9 0xef402b821f0512)))) (q (q (q (w 0x15fa10fca450fe6 0x149c4c24a678386 0x1cba537c18b130b 0x29bc3f44a77921a) (w 0x1a6a53dc61d08b6 0x1a1453d469b8d3a 0x18842bd421f843e 0x1d243bc84950d3b)) (q (w 0x6d41024a7b8d3e 0x1a2a53fc05714fb 0x87c3ff4a81868e 0x2a0e3b8875a843f) (w 0xb641864a858e0e 0x26b607289ac950f 0x85a544c8f1002e 0xedc52b4a8b8386))) (q (q (w 0x27da10fc21f0fde 0xc043f2829f0316 0x15c0f583670fce 0x297225cc4b9087a) (w 0x29e437f86a90ece 0x116c3f4851903d6 0x194c25c83b70fde 0x1ffc34287e9076e)) (q (w 0x87e31f85a7043e 0x7ac10f8a590fe5 0x12e632e863c843f 0x197c20385eb04a9) (w 0x28c433b86730cba 0x7ac53c45eb93da 0x2966293867c94af 0x169c52ec63f0c99))))) (q (q (q (q (w 0x152a10fc21f151b 0x25d41a64a8f88b6 0x21dc1ba886e9523 0x1aa437f8a789527) (w 0x2a5e22d854c952b 0x81254cc29f069d 0x23fa54dc27f0446 0xf6c39786a90ea6)) (q (w 0x2a761cf845b00da 0x12d4542ca8505e5 0x147c54fc1110576 0x2a8e35387389543) (w 0x1cda4c2c45b1309 0x1b7e36f8aa58ee2 0x2a9e22d821b07b6 0x2a7c4294aa9853e))) (q (q (w 0x1b0635386c0953f 0x11842a54aab8272 0x2abe0c8834e955b 0xa558c3750929) (w 0x2ad634a8ab38d26 0x28b623c8a2d092d 0xb5455bc625092d 0xd5a55cc6f70e92)) (q (w 0x2aa2143c28704fe 0x212443b8abb80da 0x2afe2938546957b 0x210443781911531) (w 0x26e454c88449583 0x1da455f4a998322 0x2b0e01b81e0957f 0x2182562c06d07b1)))) (q (q (q (w 0x4ca563c85906ea 0x1a9c3704ac98202 0x2b2e35387088dc3 0xb1c00b4acd85de) (w 0x952567c2e511e2 0x116c1ed4ad183fe 0x267256ac06d15a7 0x1a9c37e4ad781b2)) (q (w 0x2b663a88ad70dfb 0x2b6e1be83771151 0x1532529ca530485 0x2aa44294add947e) (w 0xdb42c74adf80da 0x2b8e22d83d295c3 0xfe2572c6e70485 0xcc45444ae78e7e))) (q (q (w 0xcdc195825495d3 0xcde1808acf0657 0x1db43cdc79d0f35 0x2bae2a68619159f) (w 0x1534576ca3f07a5 0x2124577c45b06ea 0x2bce1ba83d295e3 0x26f457ac63505d1)) (q (w 0x2be622d8af295ef 0x2bee37b87b10d71 0x1cc2543c221150d 0x2bfe2c08afd91f2) (w 0x78e16e826903c5 0x86216ec29f1515 0x1b456987390dc2 0xb52580c86f1076)))))) (q (q (q (q (q (w 0x1bde37b874913de 0x2614420829f13ed 0x18fc1b3863d0cae 0x2a1c1de85ab00ae) (w 0x1a141108b010322 0x7ac1db81bb151a 0x21024c2c21f073e 0x22bc4f649f795e2)) (q (w 0xe7c1b389f71576 0x78c33a84eb0322 0x122400b80370b16 0x6d41b389850c66) (w 0xef42d585a700ae 0x2a3434282211602 0x7ac10f83b70376 0x23e436c4985873e))) (q (q (w 0xdd457f8af293db 0x1e824fbcabd08b6 0x1a9e38f86190d4e 0x2b0414f8abd88c2) (w 0x2bc4fb88410fa2 0x105c102828904fe 0x101c015802f0bce 0x18f42448487002e)) (q (w 0x26142eb85df0cca 0xd9c1108a871602 0x7ac0da863f073e 0xef41db85ab00ae) (w 0x2a3434281bb043e 0x27de13482e4930b 0x36453c89ff0ded 0x1bfc3bc8a748def)))) (q (q (q (w 0x1cbc39886a90d3e 0x1bdc430477995e6 0x287c56b46f78ef2 0x1bdc56387798576) (w 0x216237bc45b03d6 0x1bde0f586f70ef2 0x169c31f89850ca5 0x261606c82d48ef3)) (q (w 0x13124ffc1091229 0x287e31d854b0a32 0x193a53ac61d0cf5 0x2812543c685060e) (w 0x2b8443b4af18642 0x21bc22d8af307aa 0x2bfe3ce873495c3 0x4e45708b018d7a))) (q (q (w 0x2c0e4ff885295c3 0x29a2064c0c90595 0x2c165798a698576 0xc7c12a4b0788b6) (w 0x19942f484e90c7a 0x29c42c684070cd2 0x1a843998af294e3 0xaec38c885910c2)) (q (w 0x4e2584c993069e 0x169c3294b0b9602 0x2a8c5794b0d8c7e 0x2164430870908b6) (w 0x1c260c8891505ea 0x29c62c685d714e1 0xaec5798a7705e5 0x21bc429887708b6))))) (q (q (q (q (w 0x24cc0808a710e12 0x2c0a499c39f06ce 0x2be40e64a71830a 0x1a3c35586cb00e6) (w 0x6ac1ae80030d1a 0x1d1c09c89850932 0x1aa435b86f50e5e 0x43437f829b0546)) (q (w 0x245453c8993020a 0x1c2253bc0d90576 0x7ac1cf858f0212 0x104c05380ae8e13) (w 0x6d400b80970e12 0x2c2204bc36700ae 0x25c3e482a314da 0x219c42c840708b6))) (q (q (w 0x6140f5839f14ee 0x15c0da80170032 0x12242438a7106ce 0x7ac0da893308ee) (w 0xedc2d585a700ae 0x25e0ff820b077a 0x29da053ca3f0a95 0xaec0e48a490c3a)) (q (w 0x21bc42c88a90322 0x1ecc4f482ee8e13 0x1d9c499c6a90dfe 0x21da538c1910a96) (w 0x116c5388853160a 0x7ac1cf86f70e12 0x27fa37bc519076e 0x11843e84709830a)))) (q (q (q (w 0x138c0ba4a7788b6 0xe5c0188407006a 0x29b42eb866b0cd2 0x25c37b858d0b1e) (w 0x2c3411182250602 0xedc24785ab06ce 0x2a1c1058779077a 0x25e10f863f0b4e)) (q (w 0x219c33882bb15e1 0x17ac2eb85dd10fa 0x2a1c04b89db030a 0x6d431f836703fe) (w 0x87c1de85a703d6 0x17ae04a8176812f 0x1bde22d852714e1 0x3340808a1f05d1))) (q (q (w 0xcec0c28ae1026e 0x29e456f49db873e 0x1bfc3b586bd13b6 0x1cd435486a10d46) (w 0x1b4569872f0e66 0x116c1cf86f71076 0x276e38c834e8d47 0x169c0f5863f0d45)) (q (w 0x1de410f83b70b56 0x61453546a3812e 0x1ccc350876b0ef3 0x116c41c806d15a6) (w 0x1b403487c6943f 0x5fc19a8286950f 0xbf41028a1f13fe 0xe7c35186850c9e)))))))) (q (q (q (q (q (q (q (w 0x169c02b81b50c7e 0x1532143c097043e 0x2162351c13911de 0x1a1432782fd0e12) (w 0x2a8e2f4858c943f 0x1bfc56fc10905e9 0x1c54578c6a915c3 0x64414f834f15f3)) (q (w 0xa1c4208a1f10de 0xedc2d381eb0c7e 0x4e204bc097043e 0xa1e06c8a79121e) (w 0x287e17a890f026d 0x2b82581c9670d71 0x1a340014ae183d6 0xc045444b058d1e))) (q (q (w 0x2c2638488689513 0x6d4584836715d1 0x2bc43974ae980ae 0x2ba4428806d15a6) (w 0xedc45881eb073e 0x1b45348ad295d3 0xc1c17e885110d2 0x22c40f5839f15d2)) (q (w 0xa545294a69876e 0x18c08283250646 0x2454502899300ba 0xc0443482bb050e) (w 0x64455d864f10a2 0xe7c534887f0d16 0x169c0f5853f0c7e 0x20d447283b71162)))) (q (q (q (w 0x25e10f8097113e 0x1ae434f8749092d 0x1a9438382f48e93 0xe7c08884b30eb6) (w 0x232c10f847903d6 0x241437a4a69812e 0x2ba63ce86dc9577 0x11e45154af18d7a)) (q (w 0x2c3654284b29613 0x2c3e24b8b030265 0x2c460d581af1309 0x2c4e2d3863f128d) (w 0x81258ac2fd0ca5 0x4da19bc1b5066e 0x33419b4b17821a 0x1d4c3548747092e))) (q (q (w 0xd9c43e81110966 0xcde23c8057073e 0x7fc306821b1075 0x151c19b8545025e) (w 0x1aa43b386d7145a 0x187c33c8a9f0ea6 0x1c1c0f5811105e6 0x1ee428f875b0d4a)) (q (w 0x11e451587570d42 0x61409b412f873e 0x1a5441d8693122e 0xfe419d873f1512) (w 0x17e409784ef09da 0xbcc30f82c30cf2 0x6d41b38a9f0222 0x202410f805703d6))))) (q (q (q (q (w 0x1adc28f887b10d6 0x1a843dc87530d52 0x1d6c35287070eae 0x25c43984791456) (w 0x4be1cf8a690d0a 0x1a3c22d86ab00e5 0x2ae4371854d003a 0x1aa434f82430ece)) (q (w 0xc8c19282a3052a 0x264c37f8701021a 0xbbc1438915140a 0x207446382bb1432) (w 0x6440f5839f145a 0x1b5c16e433781b2 0x1a34347872306fe 0x43c37a8b110006))) (q (q (w 0x13bc1ae8133020e 0x64435b8139003e 0x11e406c87470932 0x1a4c23080728d27) (w 0xc346868f0d56 0x43c00f835d07a2 0x2c4424c854b020e 0x1d1c3b381330272)) (q (w 0x1d4c35486b70dea 0xe7c23c851f1456 0xcdc06c819103d6 0x1a5400e8ab2820f) (w 0x90c37a86e715ae 0xc8c19282950d52 0x264c37f8105021a 0xbbc1438915140a)))) (q (q (q (w 0x1eac35d42878576 0x4cc346c719066f 0xa1a349c34f0d1f 0x41c444881d118e) (w 0x2172083c19103d6 0x7ac1cf82879372 0x2a2457c8a988d2b 0x4bc08386950676)) (q (w 0x7ac0da839f06ce 0x87c04b8a6900ae 0x41e0da8a9a812f 0x27fa097c51f1249) (w 0x25c326469582fe 0xb5204bc5a70c7e 0x282234fc13915f6 0x22cc1db83bd0dee))) (q (q (w 0x21c40f5839f1372 0x25c546821f0d0a 0x116c576854a8d43 0x1aee4dc88c88d4b) (w 0x284a373c60d0a95 0xd9c1db83b30d76 0x15c0f581b5073e 0x21cc22d8a708d77)) (q (w 0x14544948481114a 0x15c0f581b506ce 0x26e435d85270d0a 0x2a3435081eb073e) (w 0xecc4cb46a1843e 0xbca35dc05706ce 0x26e442246f78c4a 0x281a39fc39f0e47)))))) (q (q (q (q (q (w 0x15c0da8367077a 0x7ac39f884f0ea7 0xe4c2c7473f9626 0x232c54e88b08eaf) (w 0x1d4e1288752922f 0x18fc494c68b0c99 0x1aec3a98916932f 0x1cfc350821f04a2)) (q (w 0x1a3634681368d77 0x1b409b473f86a2 0x2c4c35d82048ea7 0x2a2235dc057036a) (w 0x245e0da81ff0656 0x1adc4ffc109026d 0x228c0368ae10d52 0xe7c4dc88b3076e))) (q (q (w 0x210c10f819103d6 0xd9c02b88bd122e 0x2c5248bc6bb012e 0x245c43885a70c7e) (w 0x4e235dc0970d76 0x70c10c491781aa 0x1aa437f82f2940f 0x1a8404b88be8d53)) (q (w 0xd9c47389cc812f 0xef42408057036a 0x232a4e6c0970d42 0x87c35089cd1542) (w 0xf1210fc39f03d6 0x15c0da83671426 0x1a841db8a328d43 0x12d44ab854a8d43)))) (q (q (q (w 0x4da4e6c51f12af 0x149c0534a099602 0x284e1c984aa814f 0xa1a516c51f1089) (w 0x1aec1cf81eb043e 0x2aac3b94287877a 0x1a82519c547019a 0xa1c35d821f10ce)) (q (w 0x26c2384097812e 0x65410fc0ab0166 0x1a864ba854c850f 0x16403582870f91) (w 0xedc1de88591552 0x214c14489b910ba 0xc244c48107040a 0x6d40f583030616))) (q (q (w 0x25c29f8057073e 0xa1e2d3863f0ca6 0x21bc584890715a5 0x1aee342887110e6) (w 0x1cd43ce87591611 0x204056473587a6 0x29c60c58aee94d3 0x179c5368ac30b15)) (q (w 0x7841cb858e9513 0x197431e82cb000e 0x1f62546ca89080e 0x2aa402c806b043e) (w 0x87e29f88a910ee 0x2a245468487080d 0x1e743828a789513 0x2a3616e86dd8dba))))) (q (q (q (q (w 0x87c5468b0710dd 0x93c12886671512 0xa241b382cd048a 0x15c08381b5040a) (w 0x193418481eb073e 0x286210fc6530616 0x29c1e94a1982fe 0x28644378a9308b6)) (q (w 0xe7c0f5821f02fe 0x19343338a890612 0x814122824f04a2 0xb34329830b00ae) (w 0x1b5a053c1b506ce 0x286637f821f8f6a 0x29c45b8a8d10e1 0x199c544830903d6))) (q (q (w 0x91412782510c9a 0x194c1858057040a 0x29e0da8367059a 0x210c4e98b071091) (w 0x9443338a89014e 0xc2c1028245049e 0x7ac1de86530c9a 0xd9c1cf863f036a)) (q (w 0x25c2d585a700ae 0x2ca053c287059a 0xa4415187d50112 0x1f52333c18b069e) (w 0xd3c15189d3832a 0x1ed438a866702fe 0x10d45228a790dfe 0x15c1b383c50882)))) (q (q (q (w 0x29c143809703d6 0xaec0c58a168ccf 0x7ac33387230dff 0x199e0538287073e) (w 0x2bc2c7802f03c1 0x1cd43e5836d1526 0x1aec438805900d6 0x21cc10582cd036a)) (q (w 0x273235dc68510de 0x272a39ac17f0232 0x51447689cd890a 0xd9c1cf87350166) (w 0x2a9a39ac441086a 0x1cd43e5806b0542 0x21bc22d86bb0ca6 0xe7c0f5868510e6))) (q (q (w 0xd9c1e28441086a 0x82c102827f048a 0x21c235dc057036a 0x193239ac873127a) (w 0x250c32946bb8d76 0x169c31f86670d76 0x29c14380970b56 0xa1c0f586fe814f)) (q (w 0x194c185839f0e46 0x29c1db85a70c7e 0x292a2d5c1eb012e 0x2c243ad87710e0e) (w 0x16ac43988710576 0xc24102825111ee 0xedc329864d0616 0x18fc0da81eb014e))))))) (q (q (q (q (q (q (w 0x14fc2d38057073e 0x194a053c287012e 0x14fc34582058612 0x29c04b85a70c7e) (w 0x25e2d3863f0c9a 0x194a053c30b0ca9 0x120426242518616 0xcfe18c833e850f)) (q (w 0x194a2d3c08f02a5 0x267c30945ab8606 0xd3c4c882f48ccf 0x1bfe20e858c8d77) (w 0xac1f947238b1e 0x23b624084a68eb7 0xd3247bc7b50eed 0x14bc33e4a1782fe))) (q (q (w 0x2a26311857c948b 0x42450f4a9985aa 0x2a6e036821a943f 0x141c328862d0945) (w 0x19c42c282e2953b 0x195432886290c5e 0x2a862f98678953f 0x1ee23d9c8f70f65)) (q (w 0x15c42d948f78f56 0xf72553c63f0b72 0x1a244d44aab94c6 0x2ae629a84c09567) (w 0x2b0e24385330981 0x2b4e1ba89650931 0x2b8603680670fa1 0xfc2576c7710f15)))) (q (q (q (w 0x2bb439b4af98b8a 0xb140f282e28e6f 0x10fc3034aed8492 0x17f42ff89a69603) (w 0x2c262df8652960f 0x184c589c7ab0f31 0x1ee433d4b158f0e 0x166a58cc7870f56)) (q (w 0xac1734b15962a 0x12da58dc0f102a6 0x1c143ac82f70c4a 0x16743c4879d05ef) (w 0x184a58ec3a30ada 0x17cc2cc4b1f91f6 0x2c8e30d85989643 0xbde08c852f05ed))) (q (q (w 0x2c9628584690ad1 0x185a3bdc7ab0ef5 0x177c33843cf879e 0x23de47b8786964f) (w 0x1e22594c759095d 0x14342b447898f3a 0x14cc27e85649657 0x87e10f8782965b)) (q (w 0x16da3c1c0871449 0x2cbe0f585f1073e 0x232a1e8c3d10b01 0x1e743be4b318a5e) (w 0x544014814c8efb 0x18fc2dc86529667 0x2cde07682ea966b 0x1864399cb130e65))))) (q (q (q (q (w 0x2c4e035845f07ba 0xbaa59cc50f0ce5 0x22e259dc0290056 0x17cc2cd4b3d8be6) (w 0x2d0634389f4967f 0x16ca131c28104c5 0xb141314b43809a 0x2d161ac82e505d6)) (q (w 0xb8a5a3c0f5094d 0x117c1ee46398c72 0x2d2e2408b469693 0xa5a6c4170ad1) (w 0x14cc261469b8d36 0x2d4603583dc969f 0x17cc30b873307b5 0x15b42cd473388be))) (q (q (w 0x2d561dd83f096a7 0x4924fbc9f705cd 0x17b25abc007000a 0x19cc54f826d0a16) (w 0x18bc17186290ce2 0x1c8438f4b598ca2 0xe8c2b6859c8e3f 0x2d7632b867096b7)) (q (w 0xa843e04b5f8bbe 0x129c1c381e496c3 0xa843ef4b6385ce 0x2d9e15087d296cb) (w 0x19fa5b4c2a10fa1 0x1eac3c34b6b91ee 0x1eae22f87c08f0f 0xfca5b6c5070949)))) (q (q (q (w 0xb42534b6f886a 0x2dce15087ca96e3 0x19ba364c7210d91 0x298439247218b06) (w 0x16421bfc37f07f2 0x175c33845918c62 0xd541728b450c6a 0xdd446e47258666)) (q (w 0x9ac0f24a619162 0x81a5a2c1b3005e 0x6dc1654207836a 0x198e2ee86628597) (w 0xf22302c5d90c09 0xd9c1e343c986ce 0x15ce1b58572878f 0xe521e2c3670789))) (q (q (w 0xda4246439586ca 0xe761b2839c891b 0xe621cbc365072d 0xd941cd439986ca) (w 0x8260da82088737 0x17b2303c5d90c0d 0x175c2f745ed8bae 0x7960d981e48bdf)) (q (w 0x79a0f0c1b303c1 0x6cc0f441e78366 0x78e0d981e283d3 0x3225bac6410c99) (w 0x190432940c9863e 0x98e0d9826296ef 0x1792580c5d91601 0x6b40fd45e58b9e)))))) (q (q (q (q (q (w 0xeae1af83aa83f7 0xeb21d7c35f075d 0x6ac0e543ad86be 0x15be2e9856e8397) (w 0x73a0e6c1ab0399 0xbec50041cf8356 0x2de631f8b089403 0x2a725bdc11905e9)) (q (w 0x94c5764a9d8d06 0x2df60c18a1e95db 0x2c1a589c2a11625 0x6ac48c4b078ba2) (w 0x1a6634c80029233 0xa348c6910005 0x1b8c12140038d2e 0x90e37282428d2f))) (q (q (w 0xc5a13ec6ed04f9 0x1cec1fc43178e16 0x1b9639e83f88dc7 0xfe2376c74107f1) (w 0x1d141fc470b8e86 0x15be3ba856e87f3 0x189a39dc7a50c4d 0x1ed436246278f4e)) (q (w 0xc5e3d883168d8b 0x9f239dc7b10e75 0x1dc435f427d8f3a 0x1b1e3b886c68d7f) (w 0x1b8a34bc7ad0d2d 0x1ebc34846e38f5a 0x90e3d782428d23 0x1b32372c7af0dc9)))) (q (q (q (w 0x1ea436946cd8f52 0x1ca63d487288da7 0x1bb2001c7930005 0x1d9435746ed8f26) (w 0x1cae3b2872a8d5f 0x1a6239ec7650ec5 0x1d9438546998eca 0x1b0e38986c28e17)) (q (w 0x1c42358c7130d61 0x100400b47118e26 0xda61b480168803 0x5a1b2c365002d) (w 0x227400b4713901e 0xd6e1ad80168e83 0x5a1b3c367002d 0xff400b436b86d6))) (q (q (w 0x1016202801687fb 0x5a3a1c83f002d 0x220c00b47459126 0x1d9644380168ec7) (w 0x5a3b8c86d002d 0x222c00b47759142 0x1e7644b80168f27 0x5a3d2c7ed002d)) (q (w 0x215c00b47a7911e 0x5e3e780168f53 0x101a00ac015080d 0x2c20347ad9026) (w 0x4600884068017 0x15ca203c8330f59 0x6dc06445738372 0x6a60d487128193))))) (q (q (q (q (w 0xd6a389c8310e81 0x6e41b5435b9022 0x15be0d8856e86d7 0x1d123a0c8030e85) (w 0x205c3b14743904e 0x1d8e40d87648e8b 0x1dd23b2c80b0ee1 0x207c3c94771906e)) (q (w 0x1e4e415879c8eeb 0x1e9a3cec7e30f49 0x201c3d447a59046 0x5e3e280168f4f) (w 0xb423d4c1c31531 0x294a3d6c1c31376 0x7923d7c2bf057a 0x1ec617389f70056))) (q (q (w 0x1eb64e888f90f59 0xbc23dac11905e1 0x1f3e3df87c59596 0x1fb62f6826f0ce5) (w 0x1294255841d0c66 0x204e283880f925a 0x20ce0eb82c705cd 0xb9a41fc5f310c5)) (q (w 0x1fb4337485783aa 0x21b624283648fdb 0x118410e8a5b0c31 0xbc2441c2a100ce) (w 0x17c433d48878212 0x222e31886570b6e 0x131a447c191152d 0xc841a848938202)))) (q (q (q (w 0x227601982e2912f 0x5da450caed058a 0x29424ddc2eb168a 0xf7252dc47d08f6) (w 0x22c40368a9988b6 0x12725bfc8bf14c2 0x2e0609c8b039606 0x15fa56ecadd07b9)) (q (w 0x33431082eb0376 0x17b25c1c49d092a 0x23e45c14b8584da 0x10845c24b8792ce) (w 0x18bc338867305c6 0x27bc1694b898c52 0x26fa4f7c9d112ce 0x26fe33b867304ce))) (q (q (w 0x7d60f781f514a5 0xb94019826d03c9 0x19dc339863505c6 0xb1445082e49717) (w 0x2e360828ab49143 0x15b42f981f30b35 0x2e4628d89e6971f 0x2e4e227845707f1)) (q (w 0x17b45cac6350ce9 0x2d1404c809b05d2 0x17843084b9782ee 0x2e6e31984c69733) (w 0x84609a821105e9 0x151a5cec1f316a5 0xb04529451d8a3a 0x1a5c386832894a7))))))))) (q (q (q (q (q (q (q (q (w 0x2e8614f8350973f 0x2e8e2e785d10c25 0x2e960d681ab042d 0x29425d3c6c10f41) (w 0x1792528c1c50bc2 0x1a6a3c7c70b0f1e 0x4dc06b80d1021a 0x3440994ba98272)) (q (w 0x16c34d4bab820a 0x2eac5d48bad80c2 0x13bc29183f8975f 0x2ec65c9854d0a96) (w 0x25642a34bb3975e 0x13b428d8b91176b 0x17842fc83f8976f 0x1e6c5dcc6190c2e))) (q (q (w 0x2ebc5d98b930eda 0xb0408282f09777 0x7c40f686eb0d36 0x87410d81c5037e) (w 0x2efe16182f0977b 0x2eb45de4bc1820a 0x2ec45748bad9782 0x1af419b890d0ed6)) (q (w 0x2ef65db8bbb0d6e 0x1252081c1030265 0x13b428e4bc389da 0x24d447a84968a3b) (w 0x151c3b4876712ce 0x1c6419b8bba978b 0x14745d84bbb976e 0x2e445c98bb89763)))) (q (q (q (w 0xc35a4bad975a 0x1ad607d84a48007 0x2f1e2408bb98a2a 0x2f26371875f09e9) (w 0xdc1cc4bcb899e 0x2f3e0f9859c979b 0xfaa5e8c5270cfd 0x14444c34bd3876a)) (q (w 0x2f5e07e84a497ab 0x18525ecc56d1641 0x543b24bdb974e 0x18625eec00b0022) (w 0x116c1ee821d0af2 0x187c1774bdf80da 0x196c27789a697c3 0x19fc33e85450bf2))) (q (q (w 0xdd41ee4be39722 0x7c45294be580da 0x84417a82f101ae 0x119405a42119782) (w 0x294e04a80830016 0x29625f3c4570a99 0x16c58b4a598cb6 0x6b40d782ee962f)) (q (w 0x18425f5cacb17d3 0x20925f6c5cf0ba2 0x2fbe0d581b10afa 0x2f425c6c10d1719) (w 0x8425f8c5270dce 0x1dcc56586c10212 0x2fce49a86b68423 0x248a5fac6c902f1))))) (q (q (q (q (w 0x1d9c5658923926a 0x2fe62a48bf78ee6 0x1ad25fdc0cd0949 0x18ec2524bfd8902) (w 0x300613b867a97ff 0x300e1b0835d0929 0x1272602cbaf07f1 0xedc2604c078252)) (q (w 0xd745624c098c86 0x174c2be4c0b86be 0x303e13a82f4981b 0x30460d681ab0431) (w 0x2d4a001c00301b9 0x4e206ec27704ea 0x296a609c06101ae 0x300c24b849d06f6))) (q (q (w 0x10bc2198598982b 0x30662b6857a982f 0x306e2ea85d10cf1 0x19f260ec3210699) (w 0xcc41754c1f8cb6 0x308e1db85ac9843 0x148c2a5842d0cf1 0x30362e78c0c984b)) (q (w 0xd92613c0b90005 0x7cc10c4c29806e 0x2fee5fd81329857 0x2c00a80110e85) (w 0x714030821c985b 0x4e4578821c985f 0x309630d8c249863 0x130a614c1b31851)))) (q (q (q (w 0x21f45ee4c338a32 0x30ce1cf8c3297bb 0x7b41214c358202 0x173c2e9857a986f) (w 0x30ee32d867a9873 0xd9a61ec10905e5 0x1ca45734c3f802a 0x310e28a88ca9883)) (q (w 0x5400580110ee9 0x28fc1ee4c459192 0x289c10d4a3f8a96 0x1c7c1a64a27869e) (w 0x2ed65da867c988f 0xb1c07489f716c5 0x29042a64b639282 0x31263df867c9483))) (q (q (w 0x312e19b87190699 0x2e72626c65f0ce9 0x24344914c4f96d6 0x31461a787151247) (w 0x314e1ee81091411 0xf7262ac21f0435 0xf6262bc6bd15fe 0x243417a4c5986f2)) (q (w 0x1e345658ade98b7 0x30262408c0898bb 0x130a62fc5f10cf1 0x14e2630c101073e) (w 0xc6c4504c6387f6 0x129c20d83988637 0x1c07488a1894a 0x130402a812118cb)))))) (q (q (q (q (q (w 0x319e3208481098a 0x2f02634c42b0a8d 0x2ad45d78c6b921e 0x2ad25d7cae707f2) (w 0x31b658b8bab1826 0xe62637c36d07b1 0x4842634c718016 0x319e0938c6698e7)) (q (w 0xbbc63acacb0f19 0x148c28d870a98ef 0x148c28d8ae698f3 0x2ad4635813698f7) (w 0x11ec5e14c6b971a 0x31f64cd86d69787 0x6c460889ed0afd 0x2bfc56249ed8356))) (q (q (w 0x10c44b74c7f8e9a 0x31ec2258a430a96 0x2b6c1b78c6b175e 0x13ac5194baf976e) (w 0x28ce24084a3094e 0x4dc449c39f1125 0x1efc33f4c6b958a 0x2bc657881369903)) (q (w 0x320e519836d147d 0x5e409980bb0005 0x1c5438c86c5066e 0x319c28c8109069e) (w 0x16c03082cd1146 0x21bc14f8881102a 0x2eec56040bb80da 0x220445688150416)))) (q (q (q (w 0x2ec5ddc86f053e 0x309a05dc06d1152 0x2eec6178881102a 0xcdc36d81370272) (w 0x2b04513871903e2 0xb34454886f053e 0x2f7a560c0bb0416 0x1c6c36d8a3d0f36)) (q (w 0xa7c45b834f0e32 0xf74249888e9777 0xcdc51e89730272 0xd3c22d87190e3a) (w 0x2eee633829f1776 0x1db443d886b1761 0x2ea422d83dd15fe 0x116c1ee87390d82))) (q (q (w 0x202443588711526 0x2b0405d8c671776 0x2ec614f89c49753 0x2eee22d85191905) (w 0x2eec4388375147d 0x146422d8bb110ee 0x2ee05d8ac11752 0xb8a238c43508e1)) (q (w 0x132a560c1b70366 0xf6431d8101073e 0x1ae439882e5026e 0xdd45c08b87019a) (w 0x4e4477854a9753 0x132c31b85b29777 0x320e34288be97bf 0x1ce429186c11809))))) (q (q (q (q (w 0x227c22d8b7f147e 0x27b427684ef11ca 0x237403683751752 0x190464183311162) (w 0x2ec3428c6705fa 0x2dfe17e89a893db 0x2ff24f6c0bb13da 0x1a144584ba989d6)) (q (w 0x1b0451e8c6a980b 0x2ea42a387730ed6 0x30140368a3306da 0x28ce28c86410902) (w 0x4e405c80450005 0x1dcc40c86c1026e 0x290c1ae837506f2 0xb3422d8a3f0a96))) (q (q (w 0x4dc0228bae9753 0x152c52187730d82 0x224445b845b147e 0x1b45d488d9104a) (w 0x14643428a331162 0x2ee05d89ed16fe 0x2ea4f6c3311581 0xee461f40bb830a)) (q (w 0x2ee43454a338762 0x31425bfc53f0902 0x2ebe2938ba9853e 0x2fcc5d94c058212) (w 0xa641088bb717e2 0x2ef443b42118526 0x21ac43d88710422 0x2dfc108cc051012)))) (q (q (q (w 0x1c5448682f096ff 0x3016074836697e3 0xfca4a0c4811281 0xfc21c2c46b070a) (w 0xe741f74c3f88ca 0x12e42034c67939e 0x31ae1b58367036e 0x16cc2d6828b14f9)) (q (w 0x276e19b89da9907 0xe12642c33b05d1 0x25a424e40838106 0xfc44e78474870b) (w 0x322621b83f0990f 0x176c2b94c87990e 0xfc401683e88ae7 0x32361ce83e89917))) (q (q (w 0x238a647c1f3144d 0xd3c38a893303e6 0x324e29389d89923 0x125a64ac0e9094d) (w 0xb9264bc54712d2 0x22545de489d913a 0x1e6c5c78ba51746 0x1c6438d89e30db6)) (q (w 0x2ef614f834f0e2a 0xee41ef8c9506cd 0x4821efc9410902 0x130402a83df0026) (w 0x3242143c481050e 0xa1c28c887f053e 0xf7e2df8641024e 0x16fc1ef8bbd117d))))))) (q (q (q (q (q (q (w 0x2ec3208b7f0c9a 0x2c9a1efc87f11ba 0x31d417a4b278642 0xf7c5e3821096ff) (w 0xf7e24483688423 0x2ef62a389590cf1 0x313a5e3c39d07d5 0x146447188dd0be6)) (q (w 0x19443428127050e 0x190417e86530b7e 0x227c4728bb2850f 0x25cc45f88350a3a) (w 0x2e3c3c6878b0d82 0x16fc14388dd11c6 0xbf432886530d0a 0x61405d86410422))) (q (q (w 0x1b6c3cd8bac8177 0x1c6438d890d126a 0x207414f834f0e2a 0x64446188c71112) (w 0x181a108c0bb10e6 0x1cb41d742878872 0xccc5c48650975b 0x84417e88cb0d0a)) (q (w 0x3741a74bb38176 0x300e601888481bb 0x324657286d303f5 0xe6264cc39f0981) (w 0x1741d74c9b883a 0xe7c1ea4c9d87a6 0x327664e83dc87ab 0xeaa60bcc170a95)))) (q (q (q (w 0x31a42a64c9f808e 0x3286084817c98d3 0xbca651c1f705dd 0x2b9434c8b8d03f2) (w 0x10a42cc4ca58dd2 0x220260bcc17085a 0x329e1af835d07a6 0x72a654c5250a95)) (q (w 0x35c24e4cab84be 0x10fc1e34cad86fa 0xe1c0f245a58b4a 0x32c607682e4995f) (w 0x1eda659c4630acd 0x1a0c3284cb58e76 0xd041278342996f 0xd0e03e87408683))) (q (q (w 0x32e604380f102a5 0x12ba2a9c55313b9 0x141c25549dd8a32 0x32f62c187ec9977) (w 0x54a65fc7bd0cfd 0x1e6c30b4cc18f62 0x1cce1d187329987 0x2d0a662c08108e5)) (q (w 0x24142584b438096 0x2f62663c5470ece 0x177c2bd4cc98f12 0x333604081529997) (w 0xda2667c6850ca1 0x17143294cd180fa 0x33561d1895699a7 0x131c262843d078d))))) (q (q (q (q (w 0x166266bc6410912 0x27222fac5f50742 0x336e49a8cd98a4e 0x2b3c2a64cdd8ece) (w 0xdd44c14cdf8c2e 0x337666e854c99c3 0x792671c11911e5 0x54a672c0370b0e)) (q (w 0x32ba673c14d0092 0x27dc0f24caf8712 0x193a675c2e719d3 0x3ac3a04ced8c7e) (w 0x25c2d74cef81be 0x2a0c65f40978b5a 0x2702474c8e90be6 0x15c42c549c18316))) (q (q (w 0x33c62ef8cbf8b72 0x12aa679c481098d 0x3a43a04caf995e 0x15c404b4cf581fa) (w 0x26a267bc63f0b72 0x17e433c4cf98d0a 0x33f64af859899f7 0x257c2ce4cff896a)) (q (w 0x34061db83e892bf 0x2a84681c99f0c21 0xdb42514d058be6 0x342624084a29a0f) (w 0x128a4fbc9f719c9 0x1a43994d0b870e 0x34360348b488e67 0x1262687c5070ced)))) (q (q (q (w 0xdd424e469d8d3a 0x344e2b6857c9a23 0x345626784d3092d 0x1f3268bc1110965) (w 0x5fc0ce813700d2 0xd5418e82629a33 0x15c431e426386b2 0x1b1c29381789a37)) (q (w 0x62c68ec2f10e0e 0x190426281550202 0x347e15d84e309ca 0x138c690c1210989) (w 0x227a691c64109ca 0x22342b28d258d06 0x1314691813f1a3e 0x190426e84e309ca))) (q (q (w 0x138c27284c50186 0x139c0ac4d1f8c82 0x15920acc4dd09c6 0xd42524d278d12) (w 0x5646904d298946 0x139468f886b0612 0x167268fc64109c6 0x348a695c7050f12)) (q (w 0x347c42a830302b2 0x2c0e581813282b3 0x131406181270241 0x347e272864109c6) (w 0x54c3c18cc50ac5 0xffc20180eb0332 0x3142662c4dd09c6 0x62c5d74d238a4e)))))) (q (q (q (q (q (w 0x21ac667889e975f 0x1fac662888d175e 0x404061835b1a3e 0x190427184e5098a) (w 0xae458d4d2d82b2 0x28960428a249a5f 0x30c0bf835b0242 0x33642e088949a63)) (q (w 0x5e436387bd0ca6 0x13140808d310a4e 0x190427184e502aa 0x34b6696883d02b2) (w 0xd6c68f8cc50fd5 0x34b444684c50186 0x56432084e309ca 0xb941638c2882b3))) (q (q (w 0xcd43394cc585d6 0x4ca696c6851a3f 0x1b441e4d318322 0x2152699c301026e) (w 0x249425b4d35925e 0x34de1b0835f0a5e 0x4ba69cc19f10d5 0xd7c1b08d170222)) (q (w 0xd741af8ae29a77 0x159269fcaff1a7b 0xd7c68b4d418332 0x1a0c2b24d4386c2) (w 0x5e40bf818b111a 0x14bc25b875d0d92 0xd841af889f0232 0x351626e84e302aa)))) (q (q (q (w 0x35144358d2d113d 0x137427381591112 0x139e0c48aac82b3 0x12aa49cc9051271) (w 0x2e7a696c0f90712 0xd7c49b4d458582 0x6742b1493786c2 0xbfc0eb82ea9a8f)) (q (w 0x2fd65fa875c9a93 0x34da04ec09d1241 0x2fd425b4d378232 0x14bc5fac36106be) (w 0xd841af84b29a97 0x54005835a9a9b 0x354628488849a9f 0x131a6a9c1970299))) (q (q (w 0xd745334d558c86 0x9b40f04d5786c6 0x356e19a86769ab3 0xbc26aec08f029d) (w 0x190c4bd4d5f8202 0xd8c1af8bce92f7 0x98e13182ea979f 0x35860eb82f905d5)) (q (w 0xfba6b1c387094d 0x322c6464d65876e 0x2c865908894991b 0x34a26b3c7c50eb9) (w 0x34ec44484810a2a 0x247c3394d6986b6 0x1a0c2838d290c66 0x1eb43aa4d6b86b6))))) (q (q (q (q (w 0x40442a883d0966 0x52c181830b0642 0xd841af815302ee 0x14845fa4d6d86ba) (w 0x22446b6817f0232 0x22241c9802d0062 0x3cc28a89b70956 0x35ac4468d690fd6)) (q (w 0x8425fac35b02aa 0xba441e8d3b03be 0xc0c07b83010fd6 0x2afa69dc33b113a) (w 0xd741b0849512ce 0x35a618589b0957f 0x35ae435818b157d 0x1714440845b194d))) (q (q (w 0x2bfc3be8d571122 0xd741b084950e9a 0x35be181889c9adb 0xd8c1b086570f45) (w 0x8cc325822e9ae3 0x7ac1078291107a 0x35c43398a79069e 0x4e448180590642)) (q (w 0x1c7c56586c10dfa 0x27543a887470376 0xd840c880d90932 0x52a4eac2bb06ba) (w 0x35ce0758177004e 0xa8c4e2c5271389 0x35cc0ca87cd08c2 0x35d64ea87eb06b6)))) (q (q (q (w 0x5546ba81011a39 0x2543e64d1d8576 0x35d60bf819302ee 0x35de339865f02b5) (w 0x1fac0758d751a39 0x215448f835b13aa 0xd6c6b584eb1a76 0x5644358bf5110a)) (q (w 0x1a0c2878d7697eb 0x5645fa888d123e 0x347634189f497eb 0x5645fa831f02b5) (w 0x3dc0af826297eb 0x18d406489b505fa 0x2272131c3350d0a 0xc740ad49b585fa))) (q (q (w 0xcd4342815f06aa 0x57e19a86851aee 0xc7619a86851aed 0x24146a18b751111) (w 0x3646b684990e8e 0x143c28a888d110a 0x1fac41e831d09d6 0x21540af8309060e)) (q (w 0x226c19a8263136a 0xd6c0ac835d06c2 0x159a0afcbf50d0a 0x1bf43c0426388ce) (w 0x131a4dac2d5063b 0x13125fac4c5087a 0x2fdc2a34d3b8c82 0x526b5c1910212)))))))) (q (q (q (q (q (q (q (w 0x30c065889b17ea 0x1a0c29c4d6d8c82 0x13141fd86731aeb 0x145c06180cb0c82) (w 0xc0c1724d6d9ada 0x35e669b88889aef 0x1ecc2bd4d6d9ada 0x177c2f388910cfa)) (q (w 0x14d400a850b0cee 0x34dc44484c50a32 0xd8c1ae889b0d06 0x14e23d9c0c30196) (w 0x222426284c7087a 0x30c06587b31a6e 0x35ee17e82e48f67 0x221a6bec511136d))) (q (q (w 0xc244d44d7f8576 0x1d7456589309b03 0x195c3d94d83896e 0x29723d9cd6d0c52) (w 0x2a0c49b4d6d8b7e 0x215415d87b50e0e 0x1b6410e49378676 0x1eb40e1829f1b0b)) (q (w 0xf8c66b85b91122 0x19321f1c05906ba 0xc2c41e83e31aea 0x57442a814d0296) (w 0xcd443583210676 0x1314263843d017e 0x222406180cb0c82 0x1bea1f1c7b3126e)))) (q (q (q (w 0x60c48181790d8e 0x221419d88550212 0x146421e80151afa 0x55444d84c5098e) (w 0xc8406180cb017e 0xcec42a49378c82 0x350c3ae86fd1206 0x58c2524d758642)) (q (w 0x24dc4448d75110a 0x21aa0b1c0cb017e 0xf8c3f58163066a 0x5660ac815f0f66) (w 0x57e252841b094d 0x20f20b1ca91111d 0x227a1f1c895179e 0x2fc41a6415982b2))) (q (q (w 0x24de1848d528f67 0x29e2548c29d069d 0x16fc4e74d5383e6 0x23dc2cc4d87876e) (w 0xd8c1af85f3123a 0x362e15d873a9b13 0x35326c6cd571079 0x225408885f319fa)) (q (w 0x19444d4863f1112 0x297267ec36306be 0x60c1a74d4d8b72 0xd7c08884b69b1f) (w 0x2b2c6bf4d9186c2 0x355c0e189b49b27 0x31760f98c5c936b 0x365626080550989))))) (q (q (q (q (w 0x21526cbc41d0bd9 0x4d46ab80cd05d2 0x1ce439886c111f2 0x1fac0368d9987b2) (w 0xd741af8101023e 0x1b40848d989b37 0x2bb26ccc35d06be 0x5fc0bd4aed8606)) (q (w 0x16403580a30296 0x30dc10e81ed0d66 0x21ac192829f14f2 0x226440683f7126e) (w 0x1b2437e82d10002 0x1e040668acb0dc2 0xaec53381c3136a 0x36643f58aed10aa))) (q (q (w 0xc7c18c81e51b36 0xd740ad8249061e 0x14006815506c6 0x22042e0883d02b2) (w 0x14642dc88910b7e 0x56c12481e48147 0x3654261863b1b36 0x224441e8005001a)) (q (w 0x190400680a3123e 0x16fc44081590786 0x3652051c5b90b82 0x56405184e509c6) (w 0x58433a40a38c82 0x18cc31d833b05d2 0x365442a81bb0bbe 0x22446ab857f0af6)))) (q (q (q (w 0x20f4320836306ba 0x7961df84c282c3 0x143c2b08449194d 0xc3e69e888d0d06) (w 0x5860b085c51102 0x1eec0b085191391 0x1e2c3c488f9154a 0x58641e8bcf0f0a)) (q (w 0xc7e66487bb1391 0x22441af83bf8a32 0x2a9418743f78b8e 0x22041fb8bd90f16) (w 0x5842e385cb1122 0xd7c44f80a3112a 0x336444640a382b2 0x2dd43c487bb0d06))) (q (q (w 0x6442758abe82c3 0x194c18587eb13aa 0x21ac341888d0c82 0x1662187cb750d0a) (w 0xd8c1af85f302c2 0x19042408d9482c3 0x5860b0889e87ef 0x1662359c6c70e0d)) (q (w 0xd8c1af85f316d6 0x28c0b0491f8a32 0x80c221860682c3 0x424dac5b30b5a) (w 0x131c2618437090e 0x14c32083f1139e 0x110c29c49cf8096 0x365402984e30b6a)))))) (q (q (q (q (q (w 0x18dc1e18641098e 0x2754692864c93ab 0x26d426149d58c82 0xf0c55fc5b300a6) (w 0x275455f4aed8c82 0x28c0b088950786 0x131a051c64102b2 0x23ec308415980a6)) (q (w 0x34fc59441618af6 0xd841af85bf1102 0x22446c6885493ab 0x1fac67b85ab0616) (w 0x249433f81110be2 0x1d5454188f90f7a 0x147c4ea863f0ca6 0x27561b0835f1456))) (q (q (w 0x345a55fc28707e1 0x241e03683d9120e 0xc04181883d0fd6 0x2ca61ae836106be) (w 0x27564ea8d251119 0x19cc27585151805 0x35c43a782d10642 0x1e043bb877f0dfa)) (q (w 0x20f444881c314ce 0xd7432685c10b72 0x227c15d863f06c6 0x18fc3288b2910aa) (w 0x22244ea8d6d1102 0x18a468e49d58146 0x14642b04c378c9a 0x18b42c1864c9a7f)))) (q (q (q (w 0x1d1a65dc92d1976 0xd7c2478c031272 0x14f249cc4eb1aa2 0x15942b484e3086e) (w 0x35440bf8d4a9aa3 0x222408c888d02aa 0x3494444888d1272 0xccc5ac4155911a)) (q (w 0x187c63b493985fa 0x17cc6c485a116b3 0x352e0f9836306be 0x26e20aac0a302a9) (w 0x147c4e449b983e6 0xd841af8a2b1472 0x22244ea889502aa 0x12045ea40a38146))) (q (q (w 0x275607789ca82ab 0x13742524a398902 0x18cc6ca4d5189ca 0x1acc1784d8d8c52) (w 0x2d3433b46b382f2 0x13ac2848c02969b 0x34660848d189b33 0x15a26cdc1830699)) (q (w 0x12142524d9d8332 0x3686240897a9b3f 0x353e44d80111a9d 0x52a0f2c11f03c9) (w 0x9c42f74da3819a 0x369e2428d629b4b 0x353a6d4c5710b1d 0x360a6d5c5330a6a))))) (q (q (q (q (w 0x18cc3374d838232 0x36b620984170946 0x36b46a7848313d5 0x36c64d4853c9b5f) (w 0x36ce2868d251b39 0x22544488cc90e09 0x19342e085c71afe 0x3326692835f0c82)) (q (w 0x359e6c881111acd 0x33241864db58576 0xd1c6da88891352 0x146469287eb059a) (w 0x15842b48d391993 0x227c6928db30a16 0x36c617e8db09a73 0xc040848ba91079))) (q (q (w 0x14646b388891352 0x2cac0bf8db110d6 0x36cc3f583ff07f6 0xffc1fd8db09657) (w 0x13ac2828c029753 0x262c033883c9807 0x34640ce88810f9a 0x5fc088835f11fa)) (q (w 0x1b044b38c030ad2 0x1fac6c8875d0eaa 0x362444a48fd9b66 0x34cc4404c038b7e) (w 0x60c49186b71806 0x19044d4864d0212 0x2ea443588fd1112 0x36cc3f58b2b0c3e)))) (q (q (q (w 0x324247ecd250a32 0x2264406829b053e 0x14342b040018002 0x34e442a88fd1a4a) (w 0x1584287889e91fb 0x2ca44448dab1657 0x2f3c44a85bf1102 0x67c1864b2993c6)) (q (w 0x36642b44ba98332 0x299c3bf874f1752 0x16e44488b2910aa 0xd741058bcf112a) (w 0x23f64f188fd06c6 0x171c44a8bd91121 0x194447e883d0b82 0x2c8247ec9e306be))) (q (q (w 0xd8c1af88fd0c7e 0x44449748fd93c6 0xc043f588551643 0x16840f9883d0616) (w 0x18fc44488950be6 0x19341b1835f0c82 0x24344f188fd0caa 0xd8c1af85988b43)) (q (w 0xbc247eca5d112a 0x2ca618587eb0222 0x2ca45d4cd4b1079 0xaec47e878d1596) (w 0x193432088890caa 0x23f652e88950be6 0x2ca642a83011751 0x297444a865511fa))))))) (q (q (q (q (q (q (w 0x21ac6648b2a91fb 0x20f2595c30b060e 0x1e345658b2b1aa6 0xd8c1af85f30b32) (w 0x7cc17b4b299652 0x117c30b42f786be 0x1f344358b2b8546 0x159a0d2c1a3034a)) (q (w 0x33f43f581a513ba 0xbdc41e89631102 0x2a0c59489a91112 0x17cc2cc878b0f12) (w 0x1e541b1836106be 0x302c3f541a58b42 0x299c42a86510606 0x17044408891107a))) (q (q (w 0x225431f85bf0b72 0x1cbc3bb88fd034a 0x6961b1835d0b42 0x360a17bc5190d01) (w 0x168628c836106be 0x482340c26f0bdd 0x34940d249dd800e 0x2ca614f834a834b)) (q (w 0x22545538ab11121 0x278c10d8bcf03d6 0x1cc439786e112ce 0xa8403583d70e72) (w 0x119c21a88810f9a 0x13ec4428d4f08c6 0xd841af84eb0a0e 0x1fb25d4c44906ba)))) (q (q (q (w 0x225455385b70c62 0x278c10d8bcf03d6 0xf5c39c872f0dc2 0x22043e682a100d6) (w 0x118c2338439086a 0x11241ae835f1a9e 0x68c2394c038d06 0x17b46ba85c50fd6)) (q (w 0x121c442826f1112 0x13a46d786730cde 0x159460184030cba 0x694051864d1752) (w 0x18525d4c89f0d06 0xa842f98bcf1342 0x177c6a784670f9a 0x1124051866f09d2))) (q (q (w 0x1ac62a46158d06 0x22043e682a1179e 0x13ec6a7846308ce 0x18fc44a81f30c2a) (w 0x227c5d486290c5a 0x36ac6bc4615834a 0x168442a46158c2a 0x13ec3f645a18602)) (q (w 0x197444f4ba9913e 0x20f432685c71752 0x17043294ba98c2a 0x2ea66928ba89807) (w 0xf5c4fdc9fb0e5d 0xd7c18587eb00d2 0x22542e3889106ba 0x19343288c0b8b82))))) (q (q (q (q (w 0x119c44087cd1a4a 0x11245d48d4f08c6 0x2ea630a883d034a 0x1e2c62acaa5194d) (w 0xf2c67ec5991923 0x22542f9836306be 0x13ec44f4d198c7e 0x22042318d4f09d2)) (q (w 0x69422480a31a32 0x34ce5d4862d0c52 0x16844b18d191101 0x19044448d330aaa) (w 0x112430a883d1752 0x346432845a1834a 0x2154664886a8c2b 0x1854180830b060e))) (q (q (w 0x168423488810892 0xbb44914615834a 0x105c20a866f1ae2 0x1cbc370821b113e) (w 0x1ac15083d70e72 0xd7c28c8615107a 0x11a4440844906ba 0x6942d0846d0f9a)) (q (w 0x2ea651e87188c2b 0xa7c035835107ae 0xd4c605886b107a 0x18a41908cb70c9a) (w 0xd741af866f0cee 0x185444f856502fe 0x220420b84150892 0x168423687cd08d2)))) (q (q (q (w 0x22320d2cd25034a 0x168657f81a51a7a 0x22042e585bf07c5 0x2eca1f1c7890b42) (w 0x223418187eb1a86 0x352c44a45a1834a 0x18562e585bf107a 0x17342d0863f0ca1)) (q (w 0x82c30a83e30eb2 0x1f366488bce87c7 0x116c1f185b9112a 0x69444686151102) (w 0x220422d87cc87c7 0x1f360d2888d0c2a 0x22445338c550efd 0x21543e688950b72))) (q (q (w 0x116c1b1835d07c6 0x69444686151102 0x1f3618589a887c7 0x116c1af89fb194d) (w 0x69444686151102 0x170444a85c71122 0x185a1f1c3e3107a 0xf8c47e4615853e)) (q (w 0x23f6184865487c7 0x15c455389cf1905 0x226c180883d0176 0xedc32081a5111a) (w 0x320205dc5bf1112 0x152c30689fb9596 0x4045fb8c5105e2 0x1204604897b0a32)))))) (q (q (q (q (q (w 0xc3415d830f110a 0x49c0c880bb10aa 0x1a1443581a5111a 0x190458485bf07c6) (w 0x2ee44f8d371112 0x16ca5e7c48912f5 0xedc3208c83139e 0x1ddc6ab49cf8b7e)) (q (w 0x224408085191246 0x18dc2b8897b0982 0x16ac41e8855139e 0x16fc05d87eb1ad2) (w 0x2224320889b076e 0x247c26040bb9a6e 0x215418788850902 0x172c32086530602))) (q (q (w 0x2ec44a8d4b107a 0x302e69b8889113e 0x197427f891f09d1 0x120460583b11a9e) (w 0x2154187888502aa 0x20f42e586530602 0x28c05d88951a96 0x227c69b88890c82)) (q (w 0xd7c2f98cfc8147 0x417740bb86c6 0x30ec30b861f052a 0x182c2bd40018cf6) (w 0x1faa187c36306ba 0x1464185854b0322 0x25c31b84c50ca6 0x1db444486410b82)))) (q (q (q (w 0x1e7c00085f115fe 0x2b2c3978935154a 0x1a144358ca70e72 0x116c05d88951a6e) (w 0xf8c44f80a31102 0x53248fc1a5111a 0x16843f58c0b81da 0xd3c42a817f0322)) (q (w 0xd7448f883d14ce 0xc3c482871f06c6 0x42f88cf71122 0x1cbc49a8aa50f3e) (w 0x1cc447c87391596 0x116c05d8895194e 0x28c0d2888d1102 0xf8c44f868510d6))) (q (q (w 0xbc46a2834a8b43 0xd7444c880d14ce 0xc0469a47eb86c6 0x1fac41e85c10ca6) (w 0x18642f185a10202 0x17ec67b8891061e 0x24d43cf80010be2 0x2a9438f8acb11f2)) (q (w 0x329c39c87310e5e 0x21ac69b88890c82 0x116c05d88950d0a 0x28c0d2888d1102) (w 0x19fa000c3e3113e 0x89c1f740a392b6 0xc3e2b889ce834b 0x193a1f1c0ef136d))))) (w 0xecc1f845a185fa 0x22061e384c08fd7 0x448c0f5136d 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,207993875794582045163639586820),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(65,1044947826981871749),(75,9076870068535266394209),(78,66498963782546636447826053),(81,495449291633590304),(83,140753058996377),(93,109958075646019),(100,12081062043),(110,108210667235642776568061984),(129,1261025489527668755),(131,101716705206406),(151,188572754436118),(170,1139528917520589001),(172,9076766473646993891463),(175,117112082899092),(176,4058770140507771895876),(177,29319845655362830996865049),(210,70125114020586614148112549),(212,80273342496803),(229,10773132750418941878276),(230,10773348923201055662084),(231,10773348927599370608644),(240,810742502202318980),(241,1026924631305814181),(242,999917328669024391),(243,1026919682362613892),(244,1026919682631049348),(250,17614360195764927671581866039235985412),(253,10847144907794660253702),(258,135255501054105),(259,126455112851590),(260,126455515504774),(264,68915856082963032065777689),(271,2941225),(289,14499618255385133416482),(296,135255500857497),(305,9445746397715132317841),(316,170427658133519),(318,15680227885003563122702),(323,16040730798),(357,102266662445202),(366,10920927390936103985190),(379,210021687181422),(391,8634116683918504173736),(395,15385134029617613914138),(397,9261292448533922095272),(398,2924853),(399,56631627595846),(405,1053946228801650850),(411,3449113),(415,9298023808193998979227),(416,1573055),(417,60754721230774898969837608),(429,80273342496835),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(447,2150183033198643116711202311913476),(450,1589821251701473300),(458,1026937276964864197),(459,954875284611965060),(460,1026932878649892996),(461,1026937276696404100),(462,1026937276964839556),(469,12027664488512367419398),(470,12027736546106405347334),(471,12027736550504854511622),(479,122602459537478),(482,963883583378350214),(483,1035941177416278150),(484,1035945575865442438),(487,13577299074346180280329),(488,107598382897330015296585737),(490,12101960372664677203976),(495,968389929234120836),(497,120960709206169),(507,122060220833927),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(514,986377388634980484),(515,119860593524899),(568,1008921229187940551),(582,981902380739747986),(604,9335160511064878760114),(609,122060220711062),(612,1013428127551529110),(627,193520556818449),(654,1585320401255964704),(681,9335178524913900683425),(695,1837524729771876418),(697,15436906723),(712,1130533264211607716),(720,1153056760107901109),(722,1076488417469587590),(723,7416419872882147139732),(725,135255500955801),(754,1639370194458083372),(757,8117414157133011886213),(758,130307430383788),(759,138554371571884),(762,1612345298024783945),(770,16040902862),(771,16040706222),(778,1657385141381111849),(787,1945622115810689074),(796,1022420481855627428),(816,9076816018191502762162),(817,138555311210682),(819,210563859578928),(832,138554371571901),(838,1445673074249875464),(839,1445673074249875476),(840,14499438098204019703812),(841,2398292919958219440148),(842,88516390723609),(843,14352044302795457003554),(844,14942159955973048942596),(845,15089733908562725355524),(846,107606942218116409841975316),(847,16020111946448387969286152),(848,1445708812874547232),(849,29319845686869884097691656),(850,3579091728801498431520),(851,176478864670768),(852,227052506890262),(855,3318025),(856,3350793),(857,423365854911217686),(858,120960574963893),(861,292760366608547862),(863,3514649),(864,3547417),(865,3350811),(866,3383583),(867,3514655),(868,3547423),(870,3252517),(873,3252519),(877,3449129),(878,19931766822),(879,2695465),(880,3547433),(881,14352044320389790793794),(882,14499618272979467206722),(883,12987007780782785044512),(884,14905446625006743552034),(885,15089914065743839068194),(886,14794766178158820032578),(891,170429872652310),(894,3547445),(895,8560320698774472663204),(897,3449143),(900,53332018634777),(901,14942340130748496445506),(904,3350845),(905,80273342496875),(911,3547457),(912,77380587633865579531305157),(913,1044961022799618212),(914,633901771793477300343650123924),(916,3252551),(917,3318087),(921,3800421132487144710161),(922,117661972824128),(923,2941257),(925,1878068121400131634),(926,3318109),(927,19647258394216945212899336),(928,756685010740740136),(929,1026900988382969956),(930,900800198816596040),(932,1265562078530912276),(933,3449173),(935,3514709),(937,10330505466592283009046),(939,8560320698775009263749),(941,8560226109437798293637),(945,954843394345042004),(946,864771401797632064),(951,194068164771872),(952,138548264091780),(954,963850593599782998),(956,193520556703769),(957,3449189),(958,3481957),(961,905324690909896837),(963,3449191),(964,3481959),(967,269902968788186869195566759980),(969,1035908187637710950),(973,3481969),(974,684627416702812184),(977,1860053722890649650),(978,1008886589873487968),(979,810728206269186100),(980,107605761626495690282967060),(981,684626313633931288),(982,15385039458423552778281),(983,2150098842092411620113824656441348),(984,68915560935102388437680265),(985,292766964483620886),(986,20804460594),(994,29058547734),(998,140751918145689),(999,25703104534),(1013,8560329696078257004680),(1014,9445872513899271258316),(1031,9445872501804106424468),(1033,9445872501804441968788),(1049,8449437547607555735699),(1055,126455917699124),(1067,6789217068525546537093),(1078,7859263343234412232836),(1088,609136020754357694537387278470),(1089,3984933591627522580497),(1091,20804157465),(1093,14094443011076001415334),(1095,12986944727637813633049),(1096,990910129817165977),(1097,1108003719926571031),(1099,1441255788969852960),(1102,846777897163571333),(1104,8412674679794329354372),(1140,463922444504809545),(1141,1139548160517644476),(1142,118211795779732),(1143,2892057),(1144,846777897163497605),(1145,1540282755446382614),(1146,25636356179),(1147,3137895),(1148,3416421),(1149,3023205),(1150,140753059192985),(1151,1540284404713701401),(1152,11363577188362316300313),(1153,1387155418501259289),(1154,3383639),(1155,26297162171447533185081369),(1156,31133308234815862963617800),(1157,3800452665382594224150),(1158,3383607),(1159,2547993),(1160,18858000406),(1161,238708374114582548),(1162,382835107532316694),(1163,10330415389651463372805),(1164,421967749281312230811522458248172875595780),(1165,1261055726567235604),(1166,25636585575),(1168,8117549265121833009292),(1169,27716730902),(1170,23019110422),(1171,1540282755446104086),(1172,1135042361598673088),(1173,138003474981012),(1174,9445872506202152935572),(1175,20804182038),(1176,20804460597),(1177,27716730918),(1178,3383679),(1179,106113140965524),(1180,9445872505102976688309),(1181,51682885648406),(1182,712789),(1183,959382182840926341),(1184,968391031363379333),(1185,101715093749800),(1186,27716862046),(1187,135255500955817),(1188,141304223498304),(1189,17247764544),(1190,1153060609405583580),(1191,1612349146651205702),(1192,990909030104211609),(1193,2629941),(1194,1153049058223849512),(1195,29319919505397767626555414),(1196,3137889),(1197,1724931989905735712),(1198,21542944862),(1199,1544791303614152742),(1200,2548021),(1201,140750978744489),(1202,1603336998251692068),(1203,3416405),(1204,2892117),(1205,1049444273005002792),(1206,8707894651363880632489),(1207,23690330206),(1208,74357498236005668642955430),(1209,3514721),(1210,2892097),(1211,1445708813008764960),(1212,1878030185027371028),(1213,1040449725517078678),(1214,101709120864280),(1215,25692699239112873404039188),(1216,210014103650387),(1217,29319845709414273399390228),(1218,11363577184513824161817),(1219,990909030104408265),(1220,101715093651496),(1221,140750978719913),(1222,3137857),(1223,210560839188512),(1224,2629943),(1225,292761466791313440),(1226,1112492474403037332),(1227,1135034664950169792),(1228,9335178522163913654413),(1229,27716370470),(1230,169328347742228),(1231,3137905),(1232,3023207),(1233,25636487219),(1234,7859141737247776358536),(1235,2150158270771006118241827568320546),(1236,17181630648),(1237,1153031468118360136),(1238,103366442524819),(1239,959370087072440467),(1240,135253420605609),(1241,7933005284632488460420),(1242,74357498236005669179801735),(1243,120960709206164),(1244,463924093772152873),(1245,564567155771016743521914978452),(1246,1153060609606779061),(1247,633901773306272447823716139170),(1248,1585320400987488321),(1249,1932097572764778528),(1250,436893148682518560),(1251,84122639433780),(1252,25636429918),(1253,139102516822164),(1254,139102516314259),(1255,8634116682269236732072),(1256,3416373),(1257,963858841211682832),(1258,139102516822169),(1259,30528992889958886600376340),(1260,495447640419729440),(1261,154485746171936),(1262,83573018247301),(1263,1044936279962443912),(1264,1153060607593250925),(1265,3383655),(1266,2941285),(1267,25636356187),(1268,25636356147),(1269,9335052421375286984858),(1270,106115221594275),(1271,15384967400829514850324),(1272,60479448416304),(1273,24764170350),(1274,1153060609606820021),(1275,576939604692820297115325735060),(1276,25637544030),(1277,20871757918),(1278,1720563080452825110),(1279,153933775577096),(1280,106115020038280),(1281,9445872482560236716185),(1282,292766964483670048),(1283,10920927384338228887560),(1284,1481701871268839432),(1285,2398346974700297814048),(1286,2398346974700297781268),(1287,292766964684947476),(1288,9076816019291618558130),(1289,1031445275242299525),(1290,138555311251631),(1291,175932665503804),(1292,2548009),(1293,828750302635261961),(1294,954864831465685016),(1295,20892868616200),(1296,270245118056120356),(1297,2531625),(1298,828755250907390085),(1299,2398292924906894262280),(1300,8560320698775009566884),(1301,1540284404713799750),(1302,963862685744357416),(1303,1387154318989631508),(1304,1139539361270186146),(1305,579421832775745762476176982148),(1306,175928370536496),(1307,3449175),(1308,139102651064473),(1309,1724930340168548422),(1310,3449161),(1311,29319919473868721810046984),(1312,29319845686892427106058248),(1313,29319919473868721944264712),(1314,25636585559),(1315,3137847),(1316,67076517937190),(1317,170430141186086),(1318,227054990016550),(1319,5608458756888971116553),(1320,148380726297219542957726022922880413745158),(1321,579421832369903868309172002949),(1322,76170960756909156876255428),(1323,20805115957),(1324,25636380731),(1325,2150145892881844370974053398265860),(1326,17181769959),(1327,169328817643556),(1328,1135032463845400645),(1329,2793801),(1330,9335097462319832735940),(1331,13134536697924198768681),(1332,62870046267194771252543621),(1333,193520556703776),(1334,9335097462319832735908),(1335,67076719509569),(1336,30528956027997586176131137),(1337,20804558886),(1338,25636487251),(1339,109960827248721),(1340,20804182054),(1341,15385071001765033975876),(1342,95668787273862),(1343,109413085282471),(1344,141304157438017),(1345,3514711),(1346,188569599918102),(1347,756683907134595081),(1348,1603340847750209572),(1349,10920927384338698674214),(1350,454899300049428518),(1351,1585320401457192992),(1352,1441187617638187025),(1353,8412616123095850721344),(1354,27716395046),(1355,1585320401322975264),(1356,1477234008990973960),(1357,10920801280799883444249),(1358,1139534415078654136),(1359,9445872502351714517173),(1360,210014909030494),(1361,9335097462319832473764),(1362,3514697),(1363,127008962560166),(1364,29319144665577229876772872),(1365,1535771458297954312),(1366,1585320401456857105),(1367,1441205211434975257),(1368,12544240884268099321929),(1369,123709488111800),(1370,14647012050793696116740),(1371,1531274456545517588),(1372,9076811512392852299974),(1373,2810165),(1374,1445714860523782161),(1375,8818588612860923199624),(1376,103366442524835),(1377,1108009218089869510),(1378,12101392913613734617113),(1379,8412616116498780954676),(1380,1261090910939324436),(1381,3547447),(1382,29058547750),(1383,3023201),(1384,70730683680981960566825122),(1385,107606942186582415551791124),(1386,12101501001654193168409),(1387,1387155418031357977),(1388,1535774205734584345),(1389,1026930671908069381),(1390,29319845686892426971840520),(1391,20804059161),(1392,900799093062967305),(1393,1477234008990990404),(1394,14610298719827390726178),(1395,14610298737421724516418),(1396,3481897),(1397,3984933619668022067232),(1398,1044962122311327879),(1399,30528956027997586176131104),(1400,1337586683192983560),(1401,12101519022650443767878),(1402,1130506872711053460),(1403,77380587498732848476881044),(1404,1031438677367636104),(1405,2531609),(1406,2924873),(1407,3481929),(1408,16040648878),(1409,27808430103891370167156756),(1410,14351864145614343290884),(1411,274853821881965740856030101538),(1412,135255434010808),(1413,1481701871268823048),(1414,3210102802481169088534),(1415,27808430166941764950343700),(1416,1387155418031349785),(1417,486428896494166033),(1418,4058770141607283261478),(1419,1261030437799796743),(1420,24093081710),(1421,6789217068524942598277),(1422,31133566520765789206003734),(1423,196270208417840),(1424,170430141210649),(1425,1612356293946564678),(1426,9445872500153832251552),(1427,1153060609605869629),(1428,175926223011881),(1429,1657385140911349777),(1430,1153045214363574432),(1431,9076838540031285583911),(1432,16913186911),(1433,828750302635278469),(1434,15504023736),(1435,846777897163456665),(1436,1153060609606820028),(1437,846777897163235461),(1438,126458065182804),(1439,196819494387750),(1440,1139548159779283125),(1441,9076843046387410083975),(1442,125355601207437),(1443,959382182505652377),(1444,1477220814515478536),(1445,968391031027835033),(1446,77380587521268440410587296),(1447,1013430327111630998),(1448,12101424440460393652241),(1449,1612349146651205670),(1450,8560329696077853819015),(1451,14362534021),(1452,24093089830),(1453,13208332683068834390054),(1454,1153060608666992763),(1455,1153060605445234797),(1456,684626311486185496),(1457,527425932757521644618452844691),(1458,138548129177641),(1459,954842291477291049),(1460,900799095143538729),(1461,24092983390),(1462,1139534415078768788),(1463,8560221605838372503688),(1464,959382179284066437),(1465,864770297587703849),(1466,17181769943),(1467,15571017912),(1468,15503794360),(1469,20804460582),(1470,35736678244360),(1471,24092393494),(1472,27808430103891370167140360),(1473,7221379674953011468425913254453316),(1474,130307430383781),(1475,1032498819066746063026261762116),(1476,77380587620352029118365877),(1477,633901773084911518939671339176),(1478,14647012050794166018052),(1479,196819494412329),(1480,25636380763),(1481,15053020599039849799746),(1482,1139540462862303411),(1483,5132014196879643620484230245679249),(1484,1657385142790520909),(1485,1130538760830238870),(1486,1612349146651205673),(1487,32038784983802034472189986),(1488,1441187618913329184),(1489,24696938544),(1490,162730942472227),(1491,3023129),(1492,2695489),(1493,1261054627055607827),(1494,15053002578593220976646),(1495,53330676359190),(1496,3579091732649453363232),(1497,8412530502476195242009),(1498,549492487162134560),(1499,53332421550112),(1500,139102516822197),(1501,29319919473846178935898120),(1502,4501501003276764282912),(1503,20803928083),(1504,20803952659),(1505,1531277205727518788),(1506,3579091739247865233428),(1507,564564738657337360201624387716),(1508,32039965719555534293139522),(1509,32040039520042628013457474),(1510,1026932878649893029),(1511,1040449724912681107),(1512,25636487265),(1513,7674777890300112208007),(1514,1139527817807634633),(1515,990909030104211589),(1516,196819494412358),(1517,1265571975679049776),(1518,981897982156210240),(1519,609136625549340423124380074134),(1520,20804755494),(1521,520009944837184115238035664138706618777634),(1522,99135643833552435346219033),(1523,1585320401323008032),(1524,2539555),(1525,3547171),(1526,24696938576),(1527,195728371449891),(1528,21542354966),(1529,3137817),(1530,1108003719927685270),(1531,23690199062),(1532,3579091739247529689110),(1533,84632924899798645930663958),(1534,120960709206197),(1535,120960574709908),(1536,210014908588079),(1537,135255433871529),(1538,64382642513860942950875268),(1539,102762089250996396344156183),(1540,1040453574143418569),(1541,828761847977156758),(1542,195720251220004),(1543,170427591024662),(1544,162730472661000),(1545,10330559509787811454981),(1546,56494340006368608041272482465790869508),(1547,108211847827261846859669536),(1548,1603340847884836932),(1549,25636462686),(1550,175934544551968),(1551,25636356155),(1552,869295895300309140),(1553,74357719601440902302326985),(1554,14094897793815267631136),(1555,207993875794582046263352541188),(1556,108312969494662),(1557,1333122117302255624),(1558,8634103167071704154212),(1559,10920927381589449711621),(1560,14508622630536774728974344),(1561,118207567093831),(1562,118203875909655),(1563,1153060608398860469),(1564,195720251220036),(1565,25636487227),(1566,170427658059801),(1567,8560221605838304977032),(1568,12064648055249806393410),(1569,121510397911126),(1570,981902380337037398),(1571,238048629981216),(1572,28992028766),(1573,154485746270240),(1574,1139540462862303419),(1575,495452590638350377),(1576,423374102322216982),(1577,2951807851951869337608),(1579,1265555480655724552),(1580,12101519016052702380037),(1581,27716272150),(1582,197369249734681),(1583,210022760923230),(1584,122060219670551),(1585,123160269373645),(1586,8412674679794329624723),(1587,70126110207819738898301060),(1588,1585320401323024416),(1589,5132058759699407531524040141357188),(1590,983009019136208714960434626585),(1591,1477288984572379144),(1592,70730573144651400432124101),(1593,74356870952116172952322182),(1594,2941239),(1595,24092491814),(1596,14942340134597927993410),(1597,14610298741271156064322),(1598,19931742246),(1599,12581008259530182959129),(1601,74357498236005667501834374),(1602,1139510223473770644),(1603,70125962683406745123029128),(1604,8560293666731079549064),(1605,1044949476249747589),(1606,70126110207823587592184006),(1607,3800322039550977507336),(1609,495449289687171104),(1610,959382182505652371),(1611,29319919527918515347783700),(1612,1108007568553951303),(1613,1067478469435760772),(1614,6653437517734143567478510691319833),(1615,12027664488512367419431),(1616,1288081172622155790),(1617,170431214927919),(1618,3456759802610970293227335504126470134083764228),(1620,1585320400517718048),(1621,10773389459995748507652),(1622,12544240884268098854917),(1623,66498779297098099254927508),(1624,846777897163571353),(1625,9445746397715132653728),(1626,1724945734069534770),(1627,139104731537592),(1628,7416419879479216906373),(1629,633901773121827542679359742100),(1630,633901773896644844117984641221),(1631,129757876101316),(1632,564556275180358766082282168468),(1633,233653603532848),(1634,7268863942938726662278),(1635,29319919527919614859411478),(1637,1603411766250586180),(1638,6789122479188067098757),(1639,139104731275448),(1640,63778253305456582278062212),(1641,135255299793080),(1642,255044968012293734397047472150),(1643,8486470657787508711558),(1644,25636429921),(1645,27716804705),(1646,463924094107779104),(1647,4058720595962860273696),(1648,250093207781356229803358027796),(1649,188022797295701),(1650,1049447026616762533),(1651,828750302635262087),(1652,564556275180358766082617671812),(1653,68915560935102388437680260),(1654,140753059504312),(1655,756688860038086696),(1656,127008962543725),(1657,1108003720128938134),(1658,7859128219301800099880),(1659,130857387728993),(1660,139102650900664),(1661,210014908956751),(1663,33249260510085932839911446),(1664,8560329699926614810820),(1665,210563859578960),(1666,549498535080083536),(1667,120960574963781),(1668,120960709206212),(1669,1031445275242807497),(1670,1477220814515544081),(1671,9445872506202488479932),(1672,12544240884268099248148),(1673,1603340847884836900),(1674,1531276106215890964),(1675,1540278906820018201),(1677,9224480049372071608498),(1678,139104999973045),(1679,1153060609606779073),(1680,74357129229057800092663942),(1681,436884901204328470),(1683,1013431976714576032),(1684,120960574963845),(1685,1400676115538296870),(1686,120960574890117),(1687,6789217058628868022323),(1688,10330613566177009647636),(1693,122060220809366),(1695,1153045214430625887),(1696,1153045214564941977),(1699,1013431976714698897),(1700,8449455562006065258644),(1702,17181761765),(1704,120410818699412),(1705,170431214952489),(1706,1040449725517054102),(1708,1067452079008948356),(1709,1153060608667254977),(1710,7416419872881677353108),(1711,20804984882),(1712,8449478083853298245780),(1713,1031441426750709908),(1714,8560329699926145007752),(1716,135253420482713),(1717,436900847075991577),(1718,17181761737),(1719,846776247694598277),(1721,8117414157133347471493),(1723,846776247694598292),(1725,869298094323679380),(1726,1139528917520588948),(1727,20804182041),(1728,140751918342297),(1730,1873523836016951304),(1731,1040449725181534344),(1733,1878068121400131637),(1734,138003609215111),(1735,175926222913561),(1737,29058572313),(1738,1108007568553951367),(1739,130307430326444),(1741,175926223011865),(1742,1153045214430625945),(1743,120960574455955),(1744,1040449725718405270),(1745,720660063086247957),(1746,138554371571853),(1747,1031441426146295955),(1748,1044962122512498852),(1750,9445872497405590118605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x318a44cc3871a11 0x121c262491f87fe 0x163c6ac858a98ab 0x38c6d34c638c6e) (w 0x324603e81509903 0x522653c1990299 0x128a0a4c1a3019a 0x3d41734cc98a0e)) (q (w 0x9ae13581e099fb 0xfa4645841d0739 0x246e06c891a9a33 0x1d8a692c92705e5) (w 0x22f4008800b002a 0x13141e183de9a67 0x5ba1efc6430986 0x181a69ac50d0136))) (q (q (w 0xb141714d37850a 0x133c1fc4d3983ae 0xdc0f04d3d8822 0x9545188c4c9a87) (w 0x34c06d869a989b 0x4400a879c9a8b 0x426a5c7fd0016 0xbc26a7c46308d2)) (q (w 0x24340888d57924e 0xb6c1654d59920a 0x1ebc1694d678182 0x1c9634287248f5f) (w 0x35c631883350ce1 0x2e924c3c505130d 0x35d614f82ef1432 0x27f26bcc1af035a)))) (q (q (q (w 0x36263df8d838a3e 0x36463838acb1506 0xbf46bccd791011 0x23ca6ccc3011002) (w 0x20d26d3c7071506 0x5fc0a54dab8d0a 0x1c5410a834f00b2 0xbbc382890d15d2)) (q (w 0x6b41858801053e 0x2ab210ac1ab035e 0x6543e182a30ede 0x147c10a814d02fe) (w 0x1f0c04488008edf 0x1dba556c2a3053e 0x289a3b7c809019a 0x335c0d44daf835a))) (q (q (w 0x23c2e0807b010a 0x6a46d788008353 0x5340bf86410ca6 0x8540a78aad00b2) (w 0x1dbc40e41a9819a 0x6a66d588090352 0x6a44108215194d 0x6a60668dab1012)) (q (w 0x243410ac7150695 0x1dbe0d781ad05de 0x149c653c18b18a1 0x40441a86831042) (w 0x2ab66d58809155a 0x20d43418baf1041 0x1f0a5d7c30b1002 0x1c541a781950546))))) (q (q (q (q (w 0x5fc0d682f5121a 0x4045d78aad02a6 0x3340d48dab1012 0x205458e88288353) (w 0x2ab60d685cb0b82 0x4ca58ec5271639 0x2bc46084baf9896 0x30462e2881500da)) (q (w 0x2ba625c45b1481 0x16720b2c0b302ca 0x36ae0d881ad0746 0x15fa42bc0fd10ad) (w 0x6c40d58daf86ea 0x36ce08581349b63 0x4e24c0c9810961 0x1a0c4d44db580ce))) (q (q (w 0x36e614f8ba49b6f 0x36ee0d881ad167d 0x32dc31f882918ee 0xb9a6dec1af035a) (w 0xc0c6de4dbf8c76 0x30de3418c369b7b 0x1a0c41789391af1 0x24e608882f2905f)) (q (w 0x15fc40c836d1539 0x23e45418d1708f2 0x2d6c1d187850f16 0x20544128829103a) (w 0x172c2e385c11352 0x30dc41788010602 0x6b46de87e10d06 0x20a2417c1b10356)))) (q (q (q (w 0x2a760d6863f163a 0x2a74327851f1559 0x2ab62e38654953b 0xc040888a9d104a) (w 0x207258ec82f1042 0xc0458e8c379352 0x2a1654284b0963b 0x2c7658e898b1029)) (q (w 0xf6c40c80591349 0x4043c58aa515e6 0x2a745ad83a308b6 0x170440a88251052) (w 0x20840d685cb0b8e 0x1f844d4881d105e 0xc0432a8301163a 0x2a766cc8654934b))) (q (q (w 0x20542df8dbb1051 0x2ba43c4821900da 0x6b408882f30e0a 0x269440081ab035e) (w 0x2a40be4b1d953a 0x6843e181190a42 0x2084199835902fe 0x2022054c291105e)) (q (w 0x8645d280a9053e 0x1c143838ae90d8e 0x269440081ab035a 0x292c58e87e10606) (w 0x30dc054c1af035a 0x304461a8bb082fb 0x2054036845b1552 0x202410881910b8a)))))) (q (q (q (q (q (w 0x5f418182fd0fc2 0x200454e80a9103a 0x20bc41081ad134a 0x5f62408d628153) (w 0x2002108c6371451 0x1a1418088091b72 0x1f0e054870515d2 0x2fa24d2c5711845)) (q (w 0x1e2459f47c38f86 0x6bc0d682ef0e0a 0x1c145f44a9d8362 0xa7c60188009553) (w 0x2c2440a845b0c2e 0x20bc4108aa90f36 0x2a434288090c7e 0x1c2c38783289553))) (q (q (w 0x1dbc56587bf1722 0x8f40d781ad05de 0xb34416880d0482 0x182c2f0882f1042) (w 0x17e4342880917de 0x17c467b88250152 0x2a641788211552 0x20a40548beb0f01)) (q (w 0x2022054c7c3153a 0x6bc0d686851aea 0x9065b5859a847b 0x266a387c3031351) (w 0xe5a3b7c1af035a 0x2b2c52547c3883a 0x20546d5878d101b 0x6b42dc85c51052)))) (q (q (q (w 0x2fac3c6482d835e 0x24e2417c8291b56 0x20d249cc1af035a 0x364449c40a98152) (w 0x12145b1499b8222 0x16bc21f83c49497 0x2c7620b83f29553 0x24e24f2c9e51b61)) (q (w 0x20140d58ad712c2 0xc844f049398152 0x108c13885ec967f 0x2dae2778be696c7) (w 0x20925d2c51f0a89 0x16fc2dc88151b62 0x1e143bb8dbb1052 0x6bc32b873b0f46))) (q (q (w 0x13ac68f473b8362 0x36c43bf874f1562 0x20942dc882e9763 0x20d423c873b1762) (w 0x16fc54e88288e77 0xc2432a873b102a 0x1cee6bc89390fc2 0x2002417c6dd1b71)) (q (w 0x24e43f0830b0e76 0x20544f28daa9273 0x171c2e58829104a 0x1cec40086550b82) (w 0x6a43f0473b9272 0x6ac0d78b1105aa 0x1bd249cc0a9100a 0x6b449c89e5952a))))) (q (q (q (q (w 0x1cee39d80a9100a 0xc8406689e505ad 0x18a43168673094a 0x6b434185070c9a) (w 0x206405488050356 0x19ca4f2c8350e76 0xb441908a958a2a 0x18a4177870113a2)) (q (w 0x20140d581af035a 0x20d439d88190152 0x18cc2544a9d8c9a 0x33428a88eb1763) (w 0x2f9e1b685df0642 0x20864f2899b1041 0x6b417789790e01 0x2a440281ab035e))) (q (q (w 0x20843f081a912f3 0x1bf43c641a9953a 0x2fbc5f3857e9043 0x1bf447c82d505a2) (w 0x20a45ad878d0f0a 0x171c2e08815104a 0x6ac0d781ad0b96 0x206405488050362)) (q (w 0x20560d488350e76 0x20360d781ad1019 0x18cc33883211441 0x200411e81af035a) (w 0x15f42ef8835102a 0x6ac0d8880d0f02 0x1bd211ec0a9100a 0x129c06682d5149a)))) (q (q (q (w 0x1e042bf836d047a 0x6ac0d781ad101a 0x201439d88190362 0x20b441241ab8152) (w 0x15a20d4c1a90356 0x102c27a41ab886e 0x10442058618835f 0x8f6224854a8363)) (q (w 0x201239dcacb14f1 0x25e2406c0a91622 0x20d428a89b7019a 0x333a40ac1a9103a) (w 0x1dbc37a48258612 0x205449c88188edf 0x20bc40048298ede 0x6b458887e10f9a))) (q (q (w 0x6a440e80a9100a 0x20a43b788151032 0x6a46c0881c8153 0x2a605488091052) (w 0x2064054880d0fc1 0x54a054c76f102a 0x2f3a0d4c305010a 0xa4450141ad823a)) (q (w 0x1dbe2858b4c860b 0x15ba3f0c8f71541 0x108c6d2436386c6 0x20062408d3a8adf) (w 0x36b204bc63f012d 0x18fc68d4805882a 0x20360ce8d349013 0x292a40ac5cf1a79))))))) (q (q (q (q (q (q (w 0x60c65048198026 0x20a60068cd6903b 0x1e3a392c2fd0e49 0x62c649478f8b9e) (w 0x20be314888a905b 0xad615a8245056d 0xade29b84030a75 0x14de2d8862b0b69)) (q (w 0x319a29dc48518c9 0xfe22d8c3ef006a 0x26f22dac4ed09de 0x20d628a80fb1256) (w 0x222e5708a4f0fdd 0x19dc47bcb6302ed 0x1cee0f9873a9273 0x1cec3c0860b0af9))) (q (q (w 0x15b40f98217173a 0x266e0e482d492f3 0x19324decaab0929 0x107433b49e58c52) (w 0x2d1c4fb8cfc9407 0x3d4328862d0c5e 0x241469249f78606 0x11bc2b44a21921a)) (q (w 0xb5418e857e9497 0x29362e38230863b 0x166a527c31105dd 0x2a7613b8a7394e6) (w 0x2b8601b85870731 0x15b4588c3a30b31 0x2f3e46d8c2c969b 0x2f9e19a850f1271)))) (q (q (q (w 0x15ea5f4c2ff1961 0x18841b88beb8bc2 0x301607e8c0497df 0x33320e7c257039d) (w 0x3840a64c1181e2 0x33a467e4c23823a 0x7546104c2d81ea 0x27f2610c2fb01ea)) (q (w 0x24d408c8c378a5e 0x23c5004c65920a 0x18ec0af84a70732 0xbec07a8d6105ca) (w 0x1592610cc210662 0x143c33a41ab8356 0x9d413d86169927 0x32c630e8cfa9943))) (q (q (w 0x1e3a666c8f90f51 0x335e308861704b6 0xd2a4adc95b1541 0x14ea674c2bb17e2) (w 0x130a419c0e91066 0x269a67dc049009a 0x15fc2be840f0bc6 0xedc5614d1f8152)) (q (w 0x1e45e34d358c86 0x14a433c4bc7800a 0x1cb41d645298cb2 0x11b4233800a875b) (w 0x42c0c181369a77 0x152c20585469a7b 0x2c1e0548b069ac3 0x7d25f1c0a917c5))))) (q (q (q (q (w 0x2a452841f58152 0x2c160548b0494a3 0x296a348c0a90d21 0x2a434d4a5b8152) (w 0x2ad60548ab48d37 0x1ba234cc0a90d31 0x2a437546e98152 0x2b960548ae48dd7)) (q (w 0x90a34bc0a90d2d 0x2a460a42438152 0x269e05489a6982b 0x31b25cfc0a9173d) (w 0x2a40014c6d8152 0x309e0548c268007 0x32925c6c0a91719 0x2a43d74ca58152))) (q (q (w 0x2a60548d448f5f 0x15ea6a2c0e70e81 0x28326bac9a706e2 0x35e629389e90316) (w 0x1b5634c86d503f5 0x36660d786ed0ec1 0x55c0bc804102f5 0x1d7c0d780d30152)) (q (w 0x10b41fc86e30d86 0x17442a3854b1ac2 0x1c744b987150d8a 0x55e2dd89a48083) (w 0x16720bdc6990dd1 0x402041af874e 0x19f432d8d79069a 0x149c33f818b1722)))) (q (q (q (w 0x10b606c8a0c8083 0x1f7a2cec089045d 0x1efa361c8b108ba 0x1060c58041188e) (w 0x1b162b685f30481 0x1ce0398b050d55 0x1aae16a899b0386 0x1b8e0e686990d9d)) (q (w 0x26143558213003a 0x116c4f8421381b2 0x1d7e22d86168d57 0x5424d2c51f0cfd) (w 0x443d24c4780f6 0x358646980150016 0x352a6bcc69b07f1 0x280a6d2c5170a06))) (q (q (w 0x70c16a441b8836 0x36ae4be82bb1407 0x5da3d5c7ab0fdd 0x2b42138c27104de) (w 0x36b629b8ad1836a 0x36c61ef83c70985 0xb4416980210dc5 0x9bc13383569b73)) (q (w 0x8041e185b286af 0x105c2b14dbb8c86 0xdbc6bc4dbd8842 0xe2407984aa9b83) (w 0x371628786769b87 0x371e2eb85dd0ce1 0x8726e4c1eb0b6d 0x18bc44e4dcb8386)))))) (q (q (q (q (q (w 0x373606f814c913b 0x373e0a880bd02a5 0x1d7a50cca190435 0x17142c64dd18be6) (w 0x85c54d81bb115e 0x4d26e9c5db0bae 0x149c2a24dd581b2 0x37663208cd29baf)) (q (w 0x22026edc68511cd 0x220632083f70902 0x377647383351b8d 0x377e36b890d1aa5) (w 0xb9a6f0c5c50ca9 0xe7c5ec4de381da 0x379e3428dc69bcb 0x379a62dcc5b0dad))) (q (q (w 0x85a6f3c8e7066a 0x37a60e181f31bbe 0xaec10e8a2305a1 0x2b2c5904a238386) (w 0xeb634d83ac9bd7 0x162a6f6c8eb11cd 0x92c6a1c58d1a86 0x1f12125c5db0bae)) (q (w 0x14c53e47c58202 0x147c08c8ca69bdf 0x6440888c50994f 0x4bc25a4c518a3e) (w 0x37c1b34df18a3e 0x37ce0ca814b01d6 0x371a5dfc115177d 0x33226fac8e70642)))) (q (q (q (w 0x12046944df78902 0xc846f64df98a0e 0x15f26f6c5d70bba 0x1baa6fdc25d04c2) (w 0xd2a6fec323064a 0x17cc416495392a6 0x380604583f09bff 0x380e16881c311b5)) (q (w 0x2ac2702c5070ad1 0x381e28388bd08f2 0x872704c62f05c5 0x15c1e44e0b80da) (w 0x56602b81589c1b 0x1632707c2cf06a1 0x2d4a708c5db0bae 0x234a10fca8b043e))) (q (q (w 0x354c28788e1012e 0xc2c181884f10ce 0x2322709c5db0bb2 0x17cc33f851f16ea) (w 0x17642ed809711c2 0x385e28788d29c2b 0xd3438a89351c2a 0x175c3378dc70642)) (q (w 0x239c6ee887d0bba 0x243414f82149c2b 0xc841858e13109e 0x64470b421590fa) (w 0x21f470a82150ffa 0x239c6e3866f1bba 0x2eca10ac5d70bba 0x1b6c17a8dd30222))))) (q (q (q (q (w 0xd3c38a8719121a 0x19526e9c29f0322 0x143c3374215842a 0x376e6ed82149bbb) (w 0x2752709cb771191 0x385e3298e158c5a 0x19fc3dc8a3719c5 0x25c47085f3117a)) (q (w 0x232428f85db0bb2 0x85434188d316ee 0x37a446d4ce39c2e 0x213c1258867053e) (w 0x21f4671830b0606 0x234c04b88e11bb6 0x176c2ec82150d06 0x249c3e7867e8497))) (q (q (w 0x338e28f8111025e 0x25c4708e178be6 0x92c3fe85db0bb2 0x386610a868311a6) (w 0x38445d94e139c26 0x234c18082d9109e 0x18f412587fd0d06 0x177470c88c90902)) (q (w 0x85470986470bb6 0x21f46f6804085b3 0x234c16c88671bb6 0x374a16cc2150d06) (w 0x2384180884f03e6 0x176434188d3012e 0x384c12587fd0bb6 0x17666ed887d042a)))) (q (q (q (w 0x4e444782a30425 0x1b0437e8769069e 0x125c3a889670e3e 0x2f1428c84c508ee) (w 0xc84192867509d6 0x28340808105021a 0x219c06c82bb122a 0x226c2eb85dd0bb2)) (q (w 0x191c6ed887d0322 0x1ff416c88bd1c26 0x85434188d30496 0x84e4738e191192) (w 0x256a10acc791491 0x2e92125c527030a 0x381c46942d988b6 0x1e2c4b3897305b2))) (q (q (w 0x17cc2758b4d0f0a 0x17644d488c88bb3 0x23842eb85dd0cde 0x22bc2e388db0b82) (w 0x27ba2ecc2130b96 0x176447345db81b2 0x15ec57e83d28bb3 0x27be29380a29137)) (q (w 0x2d3622d8afd8be6 0x379c43e8ba58316 0x22bc2ec868311a6 0x213c2e088e10b96) (w 0x5322ecc8e70426 0x147c6274bc581de 0x16fc47085d90be6 0x232410985c511b6)))))))) (q (q (q (q (q (q (q (w 0x13ac44b86749ba7 0x251438a87670a8e 0x26a434585d70bba 0x23842f9818b0a7e) (w 0x84c2ec829f0b7e 0x149c6f3887d1ba6 0x22bc22d89c4912f 0x21f42ec829f112e)) (q (w 0x17844d348979bce 0x62c44b49458bc6 0x377244bcde710fa 0x234c6e9c5d70bba) (w 0x263e4c7867c9bb7 0x2a82493c9270f9d 0x114c30c4a3b9476 0x234c65b88e69bdb))) (q (q (w 0xc841a54897912e 0x239c5c4871f1c0f 0x37a45c788670f1a 0x84c31f864511c2) (w 0x17646f3887d053e 0x2c42708c89711b6 0x28ec3dc86210f0e 0x28ee1d185f31542)) (q (w 0x239c38f8e071b8d 0x7cc1d1859f0f1a 0x225c32286411192 0x171447088af0be6) (w 0xa7c1098e110b72 0x17662ec8de710fa 0x380a322c1c305a1 0x27446a988e10b72)))) (q (q (q (w 0x225e38a8717121a 0x234c45e81910859 0x219c15d8dd30a2a 0x379c43e87fd0602) (w 0xc842ee85d70cde 0x84c2ec864b1b8e 0x16fc5c788e0917b 0x278c4b98a97115e)) (q (w 0x6441a887150e3a 0x13ac6e383210ffa 0x192c2ee85d70cde 0x213c14f82130bb2) (w 0x376c6f3887d117a 0x232610985d90c96 0x376c4478acf0ebd 0x171447088af0be6))) (q (q (w 0xa7c46488db0b72 0x19bc27588bd109e 0x176432585d70bba 0x379c43e87fd0426) (w 0x17764c6834a8baf 0x239a028c051078d 0x225c1a545d78bae 0x219c6fa82bb053e)) (q (w 0xc2c181887d109e 0x176432585d70612 0xdd424c42138426 0x176628484aa8baf) (w 0x15ea3fecb8d15c9 0x309a427c57f1956 0xa5c10e48678046 0x31b45734297837e))))) (q (q (q (q (w 0x10ac2fc861690fb 0x22be03683dc912f 0x269a45ec6eb1725 0x146c29188c99876) (w 0x2b940f88ab491a7 0x238653a849491b7 0x269a43ec51d10f9 0xc8433b48e7889e)) (q (w 0x309e02a83c494eb 0x31b630b825b0c21 0x13ce376876109e5 0x90c36846ed881a) (w 0x10ac21783d28da3 0x1b4636881fa8857 0x17cc3b0cb231239 0x284e07c8a129957))) (q (q (w 0x2a846e3c61b0b35 0x1c341934dd38be6 0x4646ab43278d2e 0x62c1a6470d8a42) (w 0x8341684d578e3e 0x2b2c37e834b14f2 0x7c434c4ddb8e3e 0x357e15d8d5e9bcf)) (q (w 0x2f126fac2610c31 0xdd45c34bc5832e 0x25961ba89649c07 0x8ca708c1931521) (w 0x36c55a4e1383d2 0x1c2c0df86e89c33 0x16c08781349c37 0x13f42868bdc821f)))) (q (q (q (w 0x387e033821c9c3b 0x19e202dc05b0269 0x335a710c6750cae 0xa7c10d4e238be6) (w 0x8640e7821a9c4b 0x7c1e6837e839f 0x34542598135085e 0x125c24c840d11e6)) (q (w 0x1f43b8437f88f2 0x3b419889ba879b 0x27e429b442f85f6 0x10be0cb842e8967) (w 0x8600d80210439 0x26ee21484310c21 0x19f4218865907f1 0x17ec33f4d158cfe))) (q (q (w 0xaec0de89189c4f 0xa4c57249198386 0x10442f242938532 0x38a628788a68533) (w 0x2672715c50f10e9 0x103c30c499d8382 0x6c60d884f2881f 0x6c2017c02f04d5)) (q (w 0xfe20d8c897099e 0x1ed2135cb93081e 0x17a40f0440f9596 0x95610982549c5b) (w 0xcaa518c2131461 0x84c52a432b8426 0x2e109800a94ab 0x424dfc213137d)))))) (q (q (q (q (q (w 0x84c00a40118426 0x294e1098a52802b 0x28ca638c21318e1 0x84c4e74a338426) (w 0xc3e109830e939f 0x31326a7c2131a9d 0x84c69d4c4d8426 0x36b61098dac9a77)) (q (w 0x1e9a109c21315a1 0xa7c30c4ad18016 0x38c600a87709c5f 0x11a42318d4f0016) (w 0x5400887929c67 0x445684e358016 0x543a04ad1802a 0x16f46d44e378016))) (q (q (w 0x2c0088e309b53 0xc8c19286e89c63 0x1fd406c885e9c73 0x6dc0d982e69c77) (w 0x38fe2b6857e9c7b 0x19d404c809b0bd9 0x2240a9409982ee 0x37c07587a49c83)) (q (w 0x18d40eb80989c87 0x391619d82e505d6 0x26433a8423013d 0x5dc175863503a2) (w 0x3b44788be91a92 0x2f725f4c2ff0676 0x9a433b4d498a06 0xfb620b83ec9c8f)))) (q (q (q (w 0x392619281c705a1 0x1b8a71bc0111c6d 0x2662012c025064a 0x39140e8809f0c6a) (w 0x23c4175817705ca 0x23c61bb8dc08dc7 0x266606880d70d35 0x184a6e0c5fb0cf5)) (q (w 0x36c0bd4e458bf6 0x6243e54e4b81a6 0x393e12e81cc9c9b 0x2aa62e08aa90b65) (w 0x2a62728cb010b5d 0x202a729c01b0046 0x1ef46e949ed93da 0x39563ac8a830f12))) (q (q (w 0x33b259cc6831671 0x74c5514e578b82 0x257e4af8d169cb3 0x345e28f812f11e5) (w 0x6543714e5b8222 0xdfa371c33b01da 0x1c1c4b386bf1506 0x17cc591437f8e02)) (q (w 0x2cde19d8b369cbb 0x95272fc5e904a9 0xeec2d84e619546 0x18e47304e638b86) (w 0x8e413f833b1a72 0x75c04785c9046a 0x21403d87709a73 0x10d41ce83f29cc3))))) (q (q (q (q (w 0x1582732cc6707f6 0xffc20b8e678a7a 0x39a63f6866f07f6 0x16ba735c71f0f41) (w 0x25a45584e6d8be2 0x3b419d89949cdf 0x39ce335858c9ce3 0x300a73aca6d072d)) (q (w 0x95c3094c038c7e 0x163401a87c284af 0x18bc17387c38b1e 0x32d461d4e778c56) (w 0xbc273cc65b0582 0x31d45a949a39346 0xb140e882549cf7 0xcac0e8c2e505d6))) (q (q (w 0x16341c186809cfb 0x17dc0fb859a8d03 0x3a0634189629cff 0x3a0e27e850d0029) (w 0x347a742ce6b069d 0xcd44294e878c36 0x3a2e4ed81369d13 0x2ca746c0690546)) (q (w 0x4da115c22d0456 0xe5c52a422d98ae 0x3a3e57f83da98af 0x2b42746c18d1d19) (w 0x3912748c4fb0a16 0x17409a4e45852a 0xfcc21a83c89d27 0x17c429b4e9587de)))) (q (q (q (w 0x14b41d48cfe9d2f 0x14b606c837e8753 0xe2c67fc62b0b1d 0x2c645a94e9983b2) (w 0x8d413f82089d37 0xa4430b42098472 0x17e44d3427f8892 0x3a7e2e386529d3b)) (q (w 0x33c6308836d19e1 0x1512750c79b1655 0x4ca4b4c49712d2 0x60c48a4ea38306) (w 0x3a9e18589629d4b 0x2aa2754c5c70c9d 0xe7c74b4aa98c7e 0x3aae23086169d2f))) (q (q (w 0xd3a3dacda70f69 0x3ab60c98da78546 0x952353c6a70695 0x3ab2757c2ad0552) (w 0x25de230819312ee 0x1bb624c86ed092d 0x36416980251309 0x3ac61908176804b)) (q (w 0xc9a74cc5c91d31 0x2c0467b432784ba 0x3ad622984f29d67 0x3a8a0d2c1a519fd) (w 0x2b3c2a54ea38216 0x145c6a44acf8c22 0x317e62f80969a93 0x1bd475bc9e312f1))))))) (q (q (q (q (q (q (w 0xaec0e18ddf05aa 0x24660e089189d73 0x1512140c281137d 0x11745a849bf9cde) (w 0x1ddc3708eb696a3 0x15b40e1857d0f02 0x3ade3cd875e9cdf 0x275a6dac18f1b69)) (q (w 0xd744784ebb8c46 0x2f9e0668be691e3 0x3af6287819f1271 0x1a1417e83331711) (w 0x3b0619a8b389d7f 0x1ea23dac52f0f69 0x19323d4c2d7167e 0x2d1457a4b3f8b8a))) (q (q (w 0xaec08c87b495eb 0x46c0f88a848f6b 0x17ec2fc8e86950b 0x2d1660f867f0cfa) (w 0x163a217c4eb085d 0x163a716c58b1c5a 0x16ca743c38b03be 0x2a43964ec380a6)) (q (w 0x277e04789de9d8b 0x36a61c581d91b51 0x25e2763c7690a89 0x70c3828ae90f12) (w 0x3b2e3df8dd29d93 0x374e4f189351ba5 0x79a766ce510b65 0x443a24ecf8066)))) (q (q (q (w 0x240a768c0150016 0x1b2c727cad71c9e 0x29961c18a649da7 0x19ca731c07f1cc5) (w 0xc840204ed58a06 0x3b667648d529daf 0x345a4c6c98d13d1 0x9a42c64d178232)) (q (w 0x1cec3a84edb9a86 0x3b7e00281e09dbb 0x3b8632e85030ce9 0x26e274bc1eb1d2d) (w 0x3b8e42f89b98746 0x37fa772c65d1c6d 0x1efc4e44ee7853e 0x3bae28f8ee98e76))) (q (q (w 0x1fb258fcb1f1a25 0xa0c1584d139dca 0x38e205ac0b5015a 0x7b454642838d32) (w 0x3b9638b834a951b 0x3b9274ec5fb1d39 0x197c72f4ee58f5a 0x179c28b866e9cbf)) (q (w 0x17cc67b87f89ddb 0x18c46a14eef8be2 0x1e6c7174ef18cde 0x3bd652389c89de7) (w 0x9043df86231599 0x16c41dd8df28483 0x3bde20b87ec959b 0x28c43398e5f0ced))))) (q (q (q (q (w 0x3bde77b866e9cbf 0x247277cc29f1059 0x39d471645dd8bba 0x38b273ac0090366) (w 0x3bf60028efb872e 0x2a8a77fc0071df5 0x38e22f4c5e91c8e 0x356435b4aa3852a)) (q (w 0x28d44ba89c09c8f 0x1b7e36f8a9892eb 0x25d2780c01b0042 0x143c72f4975853e) (w 0x17ae07585ea9e07 0xe2c0a580330b1d 0x26345064f05810e 0x32c272848c931b))) (q (q (w 0x27444f482d28197 0xd2c38a8717126a 0xaec4a982d2891b 0x55e321815689cb) (w 0x2f7a1b0c36114b5 0xd7c1d649e98c86 0x296e0cc8be8875b 0x39f25efc2ff1a71)) (q (w 0x149c2734be99c7a 0x74656081d089cf 0x25120d2c5c90349 0x42475249458b9e) (w 0x2a760fb8a9c9a73 0x25e2528c5cf14a1 0xd7c68a49798386 0x9ae1ae826a9a2b)))) (q (q (q (w 0x347a0d8cba30361 0xcec4d64d1f981a 0x14545ff82e4935b 0x19525ffc33b01f6) (w 0x18b4251841d197a 0x194431485070cde 0x143c52d4e3d8d06 0x306e60d8d1494b7)) (q (w 0x35b2135cba304d5 0xc0c5bc4d158d06 0x36ce0368db29cfb 0x1952752c19502a5) (w 0x9044e44f078606 0x116c4ba42418be6 0x3c262338e3692eb 0x3c2e0c680690271))) (q (q (w 0x39a2786c52f1391 0x3c32787c65d09f6 0x25e2786c931148e 0x8da788c9e315d2) (w 0x10fc6134f1394ae 0x3c5603e83f0984f 0xeb62fc85f30759 0x3c5e23484630015)) (q (w 0xd32354c6a90d6d 0x19644d3498d931a 0x257c3118b0c9e33 0x80c553495f8222) (w 0x2dfc5c74f1b8776 0x17141f74b7f83e6 0x379c71c4f1d8716 0x2e5a6f3ca8d05ba)))))) (q (q (q (q (q (w 0x7cc1204b978676 0x1b7e36f821c9e3f 0x64c23086a11d59 0x3c86040814a8d43) (w 0x2762791c4e302dd 0x2bd46494f258bf6 0xcec28788f702ee 0x1ec63d8814e95eb)) (q (w 0x1c12649c9450af5 0x371c48e4f278f36 0x17fc4fd8ca29e53 0x174c65a867a93f7) (w 0x313265ac5d50ba2 0xa543754f2b8bda 0xcec0e84f2d8536 0x3cbe1dd836683a3))) (q (q (w 0x36e2141c0db0505 0x1a7a11fc23f0646 0x36e6036869f8386 0x70c4e888f90f51) (w 0xc9479286e88f53 0x3332792caa30646 0x11fc1d64ccd93a2 0xeb625a84b11302)) (q (w 0x1ea2798c6830c99 0x1b410e86d90a1e 0x70c45a88a30d06 0x3cd679888469e67) (w 0x1fb279bc76f179d 0x34544204f398cba 0xcc6574f3b908e 0x162c716826d0cd2)))) (q (q (q (w 0x32be1c38a290c9a 0x38da637c39f18dd 0x2732716c4ff0a22 0x23bc09949cd81ce) (w 0x356e28a8d5a9e7b 0x2eee036845b1775 0xd3a79fc0330955 0x34ca551c34d1546)) (q (w 0x28a27a0c4fb0a16 0xd627a1c5710b76 0x7a2140c3550502 0x13445c9435584da) (w 0x384e1228e1289a3 0x1a422f8e8f0d79 0x17047984e8f9e16 0x1a1472b4f458c7e))) (q (q (w 0x7643ab4e57860e 0x1a645514f478ae2 0x288474b89809e93 0x394455348ff91fe) (w 0x1adc486892e9303 0x39460888ea31443 0x444482893511fd 0x61409948ff8a3e)) (q (w 0x21d447f86b71d2f 0x4447288f450b82 0x31265658c489ca3 0x3a5a751cc650d6d) (w 0x395c7284e978222 0x34c447f86b69ca3 0x395c798885310be 0x444728863f0b82))))) (q (q (q (q (w 0x3d165108d309ca3 0x16e414f8f33116d 0x38f4676884310e2 0x33b629f86831a2a) (w 0x229a510c1111441 0x211c5108db31612 0x33b40888f450c7e 0x3cce49e8e51061a)) (q (w 0xe7c5538a0310ed 0x2bfc1798ad503d6 0x1adc35e89d1121a 0xaec0888db30d72) (w 0x3d14584886e9e8b 0x33b4799883b10ea 0x394449e830d0c7e 0x6ac2368d129613))) (q (q (w 0x1f1c28385b90ad2 0x1a40bf88431e6a 0x44409a81331b66 0x33b629f863f127a) (w 0x14643aa87b70759 0x141c4548d270f52 0x228c08780610b72 0x33b40bf8f3b0c9a)) (q (w 0x44475181350266 0x1a1431f8e51127a 0x18668a853f1612 0x19cc32b8c491641) (w 0x24f442183350a2a 0x43e42386850a3e 0x39440878a211b65 0x229a087c0611612)))) (q (q (q (w 0x391c74b43ad9ada 0x1a1408783ad0a3e 0x217a030c0611612 0xc3471e829f18a2) (w 0x20e449e885b10a6 0x36ca087ce5100c2 0x1a146b688591d46 0x39440308839021e)) (q (w 0xc9414d84e480c3 0x1ea43808930821f 0x35342e087f70fca 0x1f9c34185071e62) (w 0xeb631f893d0fe2 0xe7c4cd8abb1455 0x7ac13d85370daa 0x24bc53c8bbf0236))) (q (q (w 0x17c415d80010b2a 0x46c08a86988eab 0x2744541899b1b06 0x1fdc3aa87010e0e) (w 0x17ec777810f0dd2 0x19f447a867f0cb6 0x147c15d87fb0002 0x1efa08ac5c10416)) (q (w 0x1fd415d8115081e 0xa7c65341158fd2 0x1fa408a87e50237 0x1841d687f50fce) (w 0x12bc34d8c1a822b 0xc74482837106f2 0x33dc16a87f70dea 0x196c54285f11232))))))))) (q (q (q (q (q (q (q (q (w 0x23d433f8bbf0c36 0xaec3fd80010cfa 0x35343fb440f8a3e 0x243420744af9406) (w 0x1fd415d84af0dea 0x1f9c72b87e5075a 0x4543428d6d0fde 0x17a4778440f80c2)) (q (w 0xb6430884eb0bbe 0x16e467b85f108b6 0x25cc50187f70ae2 0x1eec3de86fd0f36) (w 0x35b43f7840f0f7e 0x45472b86850fca 0xeb43fa87e70576 0x1454407406180c2))) (q (q (w 0x4400a8364822b 0xb661c9838d080e 0x31c400a83690951 0xeb620380110016) (w 0x30da207c19f0501 0x2b2c3df87071506 0x3622254c111125e 0x44459089251596)) (q (w 0x1a1c20744af8a3e 0x24ac339440f866a 0x204a2f4c3350a2a 0x8723aac6831a9a) (w 0x101c1b3480f9c1e 0xe241c084850906 0xfcc25283b30776 0xda248cc5bf07e2)))) (q (q (q (w 0x12142d98b43036a 0x12ac01683e10c6e 0x18fc2df8919094a 0x103e287840e9233) (w 0x27f2510cd91125d 0x220c3e94a2b948e 0x19dc49c85df0336 0x11fc72980029107)) (q (w 0x21544ab84b1074a 0x1dac51e8767120a 0xe28f845b0a96 0xe0404b843915a1) (w 0x16fc48c86370906 0x217c42c89cb0956 0xe9642d85150eaa 0x217c1d281850005))) (q (q (w 0x33449e885b0eaa 0xe25480610222 0xe9638f86e1101d 0x270223fc39f105d) (w 0x8c78044a98ece 0x1f9c08c8a208047 0x24f43f887550fea 0x1860018061019a)) (q (w 0x1f1a407c1ed14f1 0x1a62417c29f0546 0x10e400849c180be 0xe646644a218826) (w 0x39a44028633150b 0x3cc0a185b90ad2 0x3cc428386831a2a 0x2aee31f87551c7a))))) (q (q (q (q (w 0x2a9c03a80530295 0x9c447b83c1013e 0x107c47587a51ac2 0x12ac6a886330062) (w 0x5c40bb89d5139a 0x5c619080ef0a2a 0x33a2584c30b1805 0x211c14f81710232)) (q (w 0x18fc41288751612 0x1c544868930977f 0xa7c5df817f069e 0x217c43a8b09108e) (w 0x12b431f88251576 0x6ac6994bbf80c2 0x306e190876f0a1e 0x306a4a9c9530c89))) (q (q (w 0x3c3c14f89530332 0x353442182bb116e 0x20943418b0910e2 0x2efc42d88b50c7e) (w 0x30de030893d095a 0x39ba638c2bb0c89 0xc0c4294ced8bbe 0x27dc32a4d138612)) (q (w 0x354624184a293ef 0x23411b4d8389fe 0x2434482870c9b13 0x91412483448e1b) (w 0x36461838ea8868b 0x19bc6948c9b0945 0x385670a88249c1f 0x191254ac3351529)))) (q (q (q (w 0x2c9e15d8e6f164e 0x44425a8deb0eb9 0x18b4707475d8746 0x28241ed4deb8c52) (w 0xbcc3108d2a9413 0xc0c4fb4b0d961a 0x257c3128b0c93ef 0x194454f8ebe92bf)) (q (w 0x128a586c33305fa 0x7cc5ad4d2b8c66 0x7141bc857e96b7 0x141c6948a848aff) (w 0x5ee160817a950b 0x7cc4afc11112bd 0x7cc1d1895e9c1f 0x391e32e8a9492bf))) (q (q (w 0x1582728c4630ac1 0x1adc69e4e5388d2 0x18cc5424d3d9ab2 0x39a61a985689ab3) (w 0x106a74bc6731dee 0x2a1425188051cd2 0x2a162838e970c66 0x326c734c6331991)) (q (w 0x3f474bcd0f0ce6 0x3afe2838ea385be 0x141c77b88051ab1 0x3bbe3148f309ab3) (w 0x32ee2838cbb16d9 0x1c8632e87211b05 0x343c33985831cd1 0x101c1b44ef18a0e)))))) (q (q (q (q (q (w 0x18cc77680111e03 0xb6466489cd1426 0x3bc47774a138a0e 0x1fb2664c5070ce6) (w 0x18a43168eef97aa 0xf947344ef18a0e 0x141c59285690fda 0xa840338d8487cb)) (q (w 0x2c9a734c7a90386 0x34f2787c78d0dfa 0xccc5c54f338a5e 0x249449389fc9717) (w 0x1ac52049278232 0x290619d8e8893fb 0x23a651d861d11d1 0x19ca51dc51f124d))) (q (q (w 0x7cc6e94d2b9a56 0x2b0656088069d13 0x249a79ac8e91095 0xde454c49278a5e) (w 0x23dc475437980ca 0x3ec5cb48f78a2a 0x3bc2554b978a2a 0x11ac2328e369e77)) (q (w 0x3d16157822e88d7 0xe1c04785c907e5 0x6d42ce80169e97 0x4c004800f0366) (w 0x1fae23287ea8b3b 0xd327a6c63714c9 0x1a627a7c70b1c72 0x17245144f519336)))) (q (q (q (w 0xe1c79783ee9ea7 0x6cc7a3808f1902 0x3d345ea4f2f9e86 0xfbc21a83c90022) (w 0xe1c0478f4b1b06 0x3d2e00583688793 0x3d362b2851911d1 0x8fa62cc06318b1)) (q (w 0xa8470f423f857a 0x1ea406688129c3f 0x2e141744f558a0e 0x19ac76d4b858cea) (w 0x3b6e2c482e88cd7 0x21ba7abc2850465 0x147c4744f5991fa 0x18a47878b5a9eb7))) (q (q (w 0x255443c887710a6 0x23f67ac88fd0c9a 0x147c43c88e910dd 0x23f44aac9490d0a) (w 0x212c51688e891fb 0xb72787c4ad108e 0x7cc4dc88cd1bbe 0x3d6451d88ce9eb3)) (q (w 0x3d6477188629eb3 0x3bac42c4ee39e1e 0x3bae45588a71082 0x29e247ec8fd1dc6) (w 0x31d60f98b5b18ea 0x20e247ec5cd11f9 0x218c3f3885912be 0x1f94516875c9dc7))))) (q (q (q (q (w 0x1fe23aec4ad1096 0x1d763ae89b9095e 0x233c423895f0fe9 0x3b8c47e8eeb0eba) (w 0x1a5c377475d91fa 0x1bbe0358d848d2f 0x1a0c6f585cd1e61 0x37c23aec75d0a0e)) (q (w 0x20d43ae48fd8222 0x265433684a49b0b 0x3d418185ab0c5a 0x383c7ad87f49bd7) (w 0x36142e68f0f1bd6 0x1fe26f8c75d0746 0x17346f5829f18a2 0x233c4258d8512aa))) (q (q (w 0x1fba6f8c75d1be2 0x17346f5829f18a2 0x229c4208d8512aa 0x36123aec75d1be2) (w 0x8723aec75d0d06 0xa7c54c8e2f0af2 0x1e6c57f8ae908b6 0x18407781148af3)) (q (w 0x19410e4115906a 0x45608a875c80cb 0x2d124aac1111d15 0x57c5e649e793ce) (w 0xbac6bb863b168e 0x339467e4b4581ea 0x19b44a884ab0c76 0xce607a8b450672)))) (q (q (q (w 0x1d7431f8653177e 0x319438a4b45822a 0x254c0b8817f069e 0x2d14181885f0576) (w 0x211c14f88cd0eba 0x5fc5cb87d682e3 0xa7c08889551d1a 0x1843fa884700da)) (q (w 0x5c63ae88a702e2 0x18ec475841d1709 0xcec5dc84ab0c66 0x1844aac51501f6) (w 0x2cbc3af4b458eba 0x1cc43cb8a8b07a6 0x37aa597c45b0db2 0x1f1a19cc3030672))) (q (q (w 0x23da5c2c19512ee 0x27543198b851dae 0x25d441c8a2d01de 0x5c45a28339095a) (w 0x46c4204115822a 0x18208ac171022a 0x252443a8b0d104a 0x1d7431f81151476)) (q (w 0x3afc55d8060822b 0x12b43418e3d0eaa 0x204a08ac1150eba 0x106c2f6411b9d7e) (w 0xce60bf8af482e3 0x170e1db85c30b65 0x275a3aac45b17d9 0x70c1ba831d0c4a))))))) (q (q (q (q (q (q (w 0x23de24084c08ebb 0x349a4bac3751871 0x28bc24b49d7833e 0x28ee3cd8cd6945f) (w 0x236a55dc5bf0b59 0x15ac2c648db83da 0x1e2410b859b0376 0x64c2a54b4595d2)) (q (w 0x2e5e0fb8e9a970b 0x29fe2d78a7f0b59 0x2efe32e83ff0fd9 0xffc201819d08e5) (w 0x11ce27d85610aca 0x13a25e6cef30e35 0x13ec339856502ba 0x18b459f415d8cba))) (q (q (w 0x11cc32e8ef702ba 0x21820aec4fb0ac2 0x18f2239cac70d3a 0x1f2a274c1b70372) (w 0x217234ec1830302 0x7a25f6c85b127a 0x161611b822f0b0a 0x30e63e980691145)) (q (w 0x207c66bc93d1035 0x33f61d884c099cb 0x67c20d81ab080d 0x206c6fb8507066a) (w 0x3942693c687103e 0x23e460c4d858a6a 0x37c62f386769bd7 0x130431e85a30ae5)))) (q (q (q (w 0x30661ba8c188b47 0x2fe0b980bf02b5 0xda20b9c53519f9 0x1ea42394cfd9916) (w 0x2102717c96711f2 0x32ca745ca871116 0x67c5924cb38a6a 0x361274dc687164b)) (q (w 0x24f46994ebf8a1e 0x18dc2604ee3988a 0x3bce2c78cff1dd7 0x3c3e21a8011078d) (w 0x37da7acc3350edd 0x4400a840706ca 0x34ce2368d3b1a66 0x3602131c53504c5))) (q (q (w 0x14cc0ae4d3b8d0e 0x3d7e28781aa9ebb 0x28cc69d864118e5 0x42639c6871eba) (w 0x3d746398ebf9d7e 0x4842644c738d0e 0xda27b0c00f080e 0x34ec7b08c731d7e)) (q (w 0x2e6a639c6871eba 0x2c946394b9b8c52 0x540058b258d0e 0x482639c6871eba) (w 0x17e433f4ebf800a 0x7c24e4f618a46 0x1dcc36080d70272 0x4ca7b1c76912ce))))) (q (q (q (q (w 0x305200dc1370036 0x32b40998139007a 0x15c42dc85ac995b 0x14142514f658c7e) (w 0xf400f83609ecf 0x4cc09c849d092e 0xd9c1b484c0807b 0x4ec63584c69ed3)) (q (w 0x6ac49c876f0c66 0xc8428781991672 0x3dae3b886830c82 0x3b9614f83751dc9) (w 0x3b943b18d331c09 0x1ac00b81a304c6 0x1a0c7ae8f6b1446 0xc2c3a0829f0ee2))) (q (q (w 0x1e442f24e058e86 0x115c5cc45e58dd6 0x3b962dc858e9733 0x20e27b5cbb31089) (w 0x216c5638859115e 0x1d7431085d69edb 0x6d40dc85b29edf 0x3dc640f8643076e)) (q (w 0x339671e8db719c9 0x378a7b9c5f30f25 0x3dca6f1c1b3036e 0x24009830b139e) (w 0x3dca7bac1b9001e 0x3c004801316f2 0x1efc7944f739eea 0x3dd63828acb0f12)))) (q (q (q (w 0x1e4c7bbc1f31aa6 0x6e418187a7139e 0x243208d690e82 0x2b027bcc013001e) (w 0x1e3410f871f1c0e 0x1e4c5ce81f3053e 0x3de46ec8b790e86 0x4c3b28d690e82)) (q (w 0x3dcc320800f0012 0x82404482b2843f 0x6cc00782470462 0x1672104c24d036a) (w 0x378a159c2910546 0xc0c59b459d8606 0x3adc3824de38366 0x1e4c6a9829f0be6))) (q (q (w 0x4c2e38b350e82 0x20b2703c00f0012 0x16542f985cd0566 0x178446d82148567) (w 0x160401180d30c36 0x274447c8a0314ce 0x28e440d8375165e 0xc9471c83230047)) (q (w 0xa7c0e18a8d12a6 0xacc41585c10e82 0x194c4118e070e86 0x20c440881b91b6e) (w 0x378c3d382bb0c82 0x4c004800f0e8a 0xc8c0118822842b 0x381441583251c72)))))) (q (q (q (q (q (w 0x70c5468de912a6 0x20c440881b90aea 0x378c3d382bb0c82 0x241858741053e) (w 0x2a9a011c013001e 0xace12681b51d66 0x17cc6a98f270c29 0x4c22d82b30f26)) (q (w 0x167a533c00f0012 0x1e243cd821b079e 0x7cc6a9870515d2 0x1a0c6a687930be6) (w 0x8c4138a671046 0x1d046f187a7053e 0x4c00780090616 0x87c3a28837042a))) (q (q (w 0x3c00480130eca 0x208c7ad87448047 0xc2c1048ce50b96 0x20dc011881f0b2a) (w 0x8260098009001e 0x17cc1048f770e81 0x24007859d0f4e 0x116c4ab42098026)) (q (w 0x8243f142158746 0xc2c2e089de8413 0x6e40da800f1552 0x6d42df8ecc843f) (w 0xf3e31f824d0372 0x4542cec5b91301 0x20dc49e8763079e 0x824415863f043e)))) (q (q (q (w 0x6e40da8023103e 0x2400987e3049a 0x17c1b04023801e 0x87e0af83988413) (w 0x38621e7c487080d 0x11f424b495781a6 0x277e28c8c989303 0x2b02533c435078d)) (q (w 0x1d8a560c8070666 0x360440f893d1c2a 0x3c00480130d0a 0x2cbe41b80230fc6) (w 0x32664118ce5106d 0x1c8e0dc81b30e45 0x17ba6f1ce850ebd 0xd3a391c58d0e46))) (q (q (w 0xa7c56a8ba99752 0xf3c6354e078322 0x2400985b7077a 0xf3e0dc81b5001e) (w 0x17041cf8e070e81 0x2400985af0b6e 0x8c0dc81b5001e 0x27e631f89f9068e)) (q (w 0x24d44fc89c90f25 0x4c293854b0ece 0x64422d800f0012 0x335a4fcc3470046) (w 0x2aa441b8c6b822a 0xf2c0dc81b5001e 0x3d1266bc575095a 0x200c00b8059060e))))) (q (q (q (q (w 0xe8c5ad818f07b6 0x152c66b8793165e 0x6cc00780090026 0x27e4405845b036a) (w 0x1d9c3ac878915fe 0x2aa408a4759920a 0x12b40dc81b5001e 0x1d8c1d1882b106e)) (q (w 0x15d43ac88f3096a 0xf2c00780090026 0xabc1838a4c896b 0x63c70780171006) (w 0x1e4c59783a3042a 0x3c00480130566 0x27e440581b50366 0x1c8a10ac4b5104e))) (q (q (w 0xabe0dc81b3048e 0x2cba25ac93511e9 0xa9210ac2150222 0xbf44f646978d2e) (w 0x1c8e4fc880b100e 0xe7c5538e890f25 0x3c004801315aa 0x36444014759836a)) (q (w 0x28f441b86850eb2 0x116c2a287670ed6 0x1dd432089f91016 0x3c0098009042a) (w 0x195c68287928eb3 0x19dc33982b30bbe 0x3c00480130d0a 0x27e4405845b106e)))) (q (q (q (w 0xcd441b42b389d6 0x27e440582b311e7 0x1512159cb2f0eb2 0x1a5449c4385870a) (w 0x20dc342838509d6 0x3fc1ba80d911e6 0x27e4405845b1036 0x4c1598743059a)) (q (w 0x49c391800f0012 0x1a1419a841a8e47 0xe641ff86630eb3 0x241e582530946) (w 0x23ce320848109d2 0x1c8c4798515106d 0x8543ba89f91016 0x3c00480130566))) (q (q (w 0x1f8c41288368567 0x8543ba86410566 0x202c00780090026 0x198a10ac52713f2) (w 0x190444084e90806 0x3dba159c48104a6 0x3214403472381b2 0x6cc0db80cd01b2)) (q (w 0x204462083aa836f 0x327c2cc47e39062 0x1714157480b8b36 0x23e4544899a9023) (w 0x1dd2418c1c913a2 0x28a440d893d16ea 0x24162e5894691e7 0xc043a0829f18a1)))))))) (q (q (q (q (q (q (q (w 0x3c00980090ca6 0xb3417e8ac0928f 0x27e6183896293db 0x3c4437c4a4d8d0a) (w 0x356c3b14a898dea 0x3c004801315ae 0x16fc0308f709583 0x70c5448ac096b7)) (q (w 0x4c4794ac199da 0x6e40d9800f0012 0x2b0441388f38b8a 0x2d6c3c98a4d0e82) (w 0x4c4f686850f4e 0x20dc093800f0012 0x293610a8817104f 0xa8c119808d002d))) (q (q (w 0x3c00480130522 0x172c0d9c1b50366 0x85440b829f1006 0x2d6c4a38f709583) (w 0x85440b85bf0c7e 0x11c3f14947824e 0x185c2cc859b08ae 0x24742f9861b134a)) (q (w 0x1e4c10a8b911ec2 0x24d44f18837128e 0x2abc38d879b0e2a 0x2400987651582) (w 0x8565978a4d001e 0x1666408868511e5 0x2cba3f1c68913f1 0x85464c4811904e)))) (q (q (q (w 0x70c56c8722904f 0x1a2454288368e47 0x1c8c3b182151046 0xc243ce83070e82) (w 0x1d1441382fd0f4e 0x4c00487431022 0xc1c5564811801e 0xacc2998662904f)) (q (w 0x190424084e904a6 0x94c7ae8d2684a7 0x209c3a0895f0eea 0x123c6a68793165e) (w 0x1d1410a88230d12 0x3c00488110b32 0x142c33742538026 0xf1c2038b9b0bce))) (q (q (w 0x2cbc09385350242 0xace7ae800f0026 0xacc69086331d81 0xc1c73a87750c92) (w 0x6e467289ed127a 0x49c10a88230d12 0x244088599165e 0x94c40d8013001e)) (q (w 0x125c27589d68567 0x49c69084771dba 0xacc15785c70e82 0xbf43d380d90c82) (w 0x85441186891352 0x2cbc129881b1022 0x3c00480130f26 0x94c28c8ee884a7))))) (q (q (q (q (w 0x1a244d482fd0f4e 0x1d043c982151046 0x204415982af0b8e 0x94e009800f0012) (w 0x1d04129895f103d 0x2cbc15982af0b8e 0x20442cc87450f26 0x3534009800f0012)) (q (w 0x85441186891022 0xabe31f859c84a7 0x9340dc81b51d99 0x5fc2b442b38c7e) (w 0x5c38f846d069e 0x6dc5628e8f0e72 0x1d9414f802306ea 0x142c00780090026))) (q (q (w 0x15a2274c2151046 0x35642ccc41b02ce 0x13a43b18d7d1bee 0x20dc34183cf0a16) (w 0x18fc129839f0b4a 0x17043a085bf0e8a 0x208c15787430566 0x6d40dc824d042a)) (q (w 0xace00780090026 0x13ac0bf81b7161d 0x159c40d810108ee 0x23dc26184c10ac2) (w 0x93430382870a6a 0x18fc2db80230d06 0xacc41b81b50372 0x6de12982151046)))) (q (q (q (w 0x20dc68a8aa918d5 0x6e40da800f055e 0x207c10a8823049a 0x7cc54d41b5836e) (w 0x32ec16f8cc8836f 0x207a08dc6830236 0x171c5ba81671e9a 0x6d43c98cbb1992)) (q (w 0x1a0c00780090026 0x85441188370a0e 0x15a40b38e96849b 0xace28388131ab2) (w 0x46c159824d0619 0x8c09380090796 0x20dc3418ce504a6 0x5a08dc2151046))) (q (q (w 0x70c0ce86d91c3e 0x94c01187a71eaa 0x3c00487410e86 0x3bc479883e50026) (w 0x1a0c08d881711e6 0x93610a8823106e 0x141c68781711a55 0x172c0d984e482e3)) (q (w 0xc8416f87a7049a 0x23cc40980cd02e2 0x1d94123811b102e 0x3c004801304a6) (w 0x208c41b868319ca 0x34e43b2411b842a 0x46c40d82530046 0x4c004800f0f4e)))))) (q (q (q (q (q (w 0x177c2f986668237 0x143c32b8677123a 0x1a0c3c989f50676 0xc043a0829f036a) (w 0x208c41b8ce50236 0x4c1298765042a 0x170a004c00f0012 0x14245fe40138c86)) (q (w 0x5c64f0857a8237 0x1e4a0d9c6410981 0x6ca0dac1eb0b6e 0x2410ac36906ce) (w 0x38142dc8792848f 0x1e9c3a087451dd2 0x1934181830b08de 0x12fc6db86831b3a))) (q (q (w 0x131a126c5190a1e 0x5c123824d0c82 0x10140c18d4b030e 0xda41fe840106ce) (w 0x3582123c7710012 0x100420282470316 0xfba123c00907fa 0x2fc41a7424d811a)) (q (w 0x27242f881b484a7 0xd9c1b589d91266 0xd3c38a89350012 0x6d428c8f68836b) (w 0x19041238009053e 0xbc402e817a879f 0x1c0c09b801b1782 0x1afc698417b866e)))) (q (q (q (w 0x48426543e58e0e 0x241b483670a32 0x16b2237c641024e 0x27242f887930b82) (w 0x241b3836b0cfe 0x131c080817a897f 0x172c12644cb8c82 0x12fc3dc84cb1da2)) (q (w 0xa8c14d8295002e 0xf3c3a0846f036a 0x10141ad87130c82 0xff4200836706ca) (w 0x5e123800906d2 0x1d041858cb70ee1 0x248c38a834f053e 0xd9c26381010a72))) (q (q (w 0x5c6a5824706d2 0x24202840107fa 0x2410a86410a32 0x34406b8698802f) (w 0x16b41458606836b 0x1ca440542158b66 0x1e24765424795ce 0x3752126c7051596)) (q (w 0xaec3e7435b80da 0x131c6c08120879f 0x2f741b483670d12 0xff42028401002e) (w 0x14e4237c6410012 0x3da400484050802 0x320a25fc0090c82 0x171452a44cb8b7e))))) (q (q (q (q (w 0x100425f8ee289d3 0x1676004840507fa 0x167425185150ee1 0x1676004836906ca) (w 0x129a265c63f0995 0xda41b28ee301f6 0xff42008405097e 0x170412843fd8012)) (q (w 0x2c42200c63f00c2 0x14d46ca44bf8be6 0x170e2998d948b4b 0x192609b88670271) (w 0x129a333ce270dd1 0x3d4172470381e6 0x20403a87748e27 0x1d1606786908e87))) (q (q (w 0x1d8e2df83b31919 0xbac0af8ae1094d 0x204665d88128f27 0x18cc20e8cbd0c99) (w 0x1294255892d0c5a 0x23e44b284949027 0x87c5a3482392ce 0x209e578821c843f)) (q (w 0x79a433c29f0ebd 0x79a479c0370b0e 0x24b62518d29070e 0x23cc2e28ecf0955) (w 0xde01b8f3e91e7 0x23cc4a3c38718c5 0x79e01b81e7125a 0x358a055c43b0155)))) (q (q (q (w 0xa7c10b443b928e 0x23ce14f8de2842f 0xd62496c9c30efd 0xb621acc17f0522) (w 0xf7c26384d9087a 0x130221ec6430902 0x251e32185ad0886 0x259621f84430985)) (q (w 0x4da4e1c06d1855 0x320a4ebc05d0086 0x2bc450349e19d86 0x140400549f580da) (w 0xef455c49f98a26 0x15b418e4a4d8c86 0x2ae626e815a955b 0x5da560c4851929))) (q (q (w 0x2ab219fc16f067e 0x284c5424aad8386 0x67c5928f5d0356 0x2f46fc85070d0e) (w 0xaca56cc48116da 0x2a12159cdf90d06 0x18840b84a858d0e 0x23e42ed84990642)) (q (w 0x113475a417192ce 0x2b862998c548bb7 0x1c0a578c5711dc9 0x140425247038712) (w 0x358c31b858e961f 0x1762588c3870b8a 0x3a425245d981de 0x242c4284b25890a))))))) (q (q (q (q (q (q (w 0x242e1d181190a5e 0x54c252802d10d9 0x66428485d919ce 0x2d1e5bc88e290db) (w 0x38f441b80ef10d9 0x2a460c38a9090db 0x21725adc11d098d 0x11d25f8c3b700c2)) (q (w 0xec40054475886e 0x31c67e4a339466 0x25944a3843900a6 0x33dc2b88aa7042a) (w 0x1d8a029c3b70c82 0x2aec10a83fb0872 0x10dc20a8ad0818f 0x17c44ec4c2b89b2))) (q (q (w 0x1f2429b82a3031a 0x9443f3808d044a 0x2ddc18388530c82 0x23bc3a94251876e) (w 0x2c4c3e448ef8a96 0x11b42338ad09883 0x32162e380a698d7 0x360464ac86d17d9)) (q (w 0x325264cc8531a26 0x271c4084c959352 0x21a442e8bed127a 0x159c53384c2938f) (w 0x1772533c53503ca 0x19dc33783210cae 0x21a47488ad10bce 0x4fc21a84c28bbb)))) (q (q (q (w 0x327e29a81ab0ac2 0x68c3e4806b191d 0x21644318a6702fe 0x1ac50c4a67853e) (w 0x4fc13187c905ea 0x3d742ee8a670202 0x326414f8c95138e 0x7cc2e2885910d2)) (q (w 0x35344318c851072 0x217429782408bbb 0x7cc2ee864d0c82 0x353464288631072) (w 0x17cc0f98a728bbb 0x261c1c384e8938f 0x21a250cc62d0c56 0x17762ee8a678d06))) (q (q (w 0x2761ff850d0139 0x2e7265ec0eb0295 0x50c01c4b199632 0x339641f8b1899af) (w 0x19045f685071a51 0x21a4341864d0c5a 0x2fb46e1811499db 0x51c66b4cfd90ba)) (q (w 0x107421184170ad2 0x51e339866f03c6 0x14643e4829d131d 0x15a42b0817f0346) (w 0x2b440a386571312 0xc2c67e8c9f1eba 0x1a0c64c85dd192a 0x11fc1eb442390d2))))) (q (q (q (q (w 0x289c49a8a3d03d6 0x61c03587150e32 0x173414f87c91522 0x2b1c211844918d6) (w 0x37e442d898910b2 0x2b440a38c9919da 0xc2c67e8c9f1eba 0x21a42ee8683192a)) (q (w 0x273c67288628847 0x51c31886570846 0x33f47ae8c9f15a2 0x262418585dd10c2) (w 0x51e4348683192a 0x108e659813f0991 0x51e434850f028d 0x11fe0d18c6b0ad1))) (q (q (w 0x12b4434850717d9 0x14d42868ad0931f 0x263e26c898f10ba 0x3bdc402865d15a1) (w 0x20440a185690356 0x1a0c64a898f0bba 0x196470d4cd790d2 0x23e433e8c1f13ce)) (q (w 0x1c5c2fd85f9126a 0x61c54889d90e2a 0x2b4423f84090f92 0x335c5f68f5d0a6a) (w 0x325464c8989053e 0x14644c788690d06 0x1774430886510aa 0x29324c7cd4108ff)))) (q (q (q (w 0x19342e687a70912 0x190421187cd03ca 0x21a47488bed192a 0x11fc0a385dd131e) (w 0x11fc2848d40828f 0x4743d34147828e 0x2e3c4c44423823e 0x51e533814688ff)) (q (w 0x12144f080550f4d 0x1c7c75645dd8c6e 0x11942a487c90ee6 0x2b441d983f10892) (w 0x228425284eb0a02 0x5040c585dd02be 0x18fc102865310a6 0x108c42e85211612))) (q (q (w 0x21a23d3c14710be 0x1e9c2df87cd822a 0x1e9e211885d1612 0x17744f08d63184d) (w 0x1e9c67b85b90ae2 0x18fc0a3885f0846 0x11744fe44239612 0x10d453487c90326)) (q (w 0x1f222eec39f0882 0x248c53487151c22 0x130428c8c2b088a 0x2b4442c85dd024a) (w 0x13ac28080310712 0x217c69484a702be 0x2c2441c8101028e 0x214c2118005000e)))))) (q (q (q (q (w 0x18fc329813f040a 0x370c20a83f2824b 0x10fc56883c5071e 0x120424189e1012e) (w 0x194c0a081250c6e 0x2c2431f814710be 0x2172092c423000a 0x16e458488ed0f9a)) (q (w 0x21a20afc1250b7e 0x57e0af849f13aa 0x57c4db8cfd10d1 0x2c2421181250b72) (w 0x57e0d0868a824b 0x17cc23f8b591631 0x19321c7c98903e6 0x177c5e644238b96))) (q (q (w 0x116c4968c1888ff 0x6c7568072893f 0x1f9c0848bc1026e 0x216442a88391ad2) (w 0x11c77c801b8c82 0x2b2c360878717b2 0x1b143df87b90e3e 0x2fb4431883f1392)) (q (w 0x348a039c527091e 0x2fdc11e45dd8202 0x20e43e4808d07e2 0x4042ee829f0546) (w 0xedc0638637098e 0x19042ba80730b7e 0x149c42c848f17da 0x1f9c0fc8ade80e7)))) (q (q (w 0x2b2c36089890036 0x27643df829f0e3e 0x14c431883f1392 0x1cc43085c51bb2) (w 0x21642478bed100e 0x2dfc431401b8a4e 0x16fc41c810910c2 0x19343f383070b8a)) (w 0x19043428d81199e 0x62c00d405390d2 0x2fb442c805310a6 0x1b891e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,9335092931777203462169),(4,163),(5,119860593524869),(8,119860593524871),(9,8523413693780588830886),(10,119860593524883),(11,968354193227153473),(13,810701264945479732),(16,1333091880732368901),(17,12886237208),(18,3434450887644931444087001264512030552287756294),(23,98967322140813),(27,120960574595205),(30,56497869158019043824780075127055523860),(32,53330676514869),(40,1035941177416278159),(41,968384433756733492),(45,10330361342607443001351),(48,1139537711398584407),(50,10920801280799883427845),(65,1044947826981871749),(75,1071984270166999137),(76,626473226154834526316784681105),(78,8301958159063772708997),(81,495449291633590304),(83,140753058996377),(84,15089819494550180372486),(85,63174011819632395212128392),(90,515041091128496350622567727240),(93,109958075646019),(95,66498963705999737239019660),(99,609136625549367450770398060742),(100,12081062043),(101,117661972979867),(110,108210667235642776568061984),(129,1261025489527668755),(131,101716705206406),(135,35737685041172),(138,9335079439123485098071),(141,123709488275637),(146,69823325206452290809135156),(151,188572754436118),(163,123707138973748),(164,68008866444275232283885589),(170,1139528917520589001),(171,1071983720276877513),(172,1108003719927357575),(174,1153060607929073883),(175,9482761484148914987153),(176,4058770140507771895876),(177,29319845655362830996865049),(178,7674638250120938897544),(184,69291202203611429227845843461616115732),(185,9076811512392852299977),(189,8539156908491013134474557767491606),(190,1031442526463664276),(210,74659618875321500420219049),(212,7121204408760111628421),(213,1153045214430617760),(214,1040449724912705683),(215,13208332681418627137543),(216,13577236036047501541424),(217,122060220809414),(218,14942245541958624911366),(219,10920936402533069692953),(229,10773132750418941878276),(230,10773348923201055662084),(231,732948758531360015135107252228),(232,9334881263145949929620),(240,810742502202318980),(241,1026924631305814181),(242,999917328669024391),(243,8117526769665832190117),(244,1026919682631049348),(250,2150190453584585897409895756611588),(253,10847144907794660253702),(258,135255501054105),(259,126455112851590),(260,2150145892881844370977902158749700),(264,8560320691628049768612),(265,1040433780048076967),(266,9076843046387410649286),(267,1333101226581344292),(271,564565040962561214757110710404),(277,70427603671345663134802062),(278,24181209923189713613799432),(287,6247229765882245932743214602797062),(288,6912983078),(289,1769972931565568044),(291,487302628465916385529978100308545297252418),(293,549495785898246169),(294,170980971102246),(296,4706091021332516590187565927874612),(297,292761466791264278),(298,102266259734690),(299,1657385143259996197),(305,9445746393866841620625),(309,123324010841229073163264048),(312,1067474069577007252),(316,170427658133519),(318,15680227885003563122702),(319,202324166713454),(320,633901772789642016570379354272),(321,17613995112394178188941906138840055814),(323,16040730798),(329,1783483730447704105),(331,10920927390935567114248),(332,1639370194458222636),(343,1040457423171993766),(345,9335079445721561866440),(346,105564995911824),(347,15034212566),(357,102266662445202),(364,1031444175731146949),(366,10920927390936103985190),(379,210021687181422),(386,9445872482560236527665),(391,1040457422434017448),(395,15385134029617613914138),(397,9261292448533922095272),(398,30528992813381748808515604),(399,56631627595846),(403,3910998007541573992485),(405,103915996954786),(411,3449113),(412,76472970819332340091879457),(415,623988277804270929959900577932),(416,1573055),(417,60754721230774898969837608),(418,1564845),(426,1067478468093321348),(427,9445800424966601416864),(428,9445602263833814376481),(429,84627943648308485461057558),(432,32039670540121858879045636),(433,224307217989731),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(444,12101519029247043510277),(447,6308091860250353609142682482032660),(450,29319919527918515213860884),(455,833250050616107060),(458,1026937276964864197),(459,954875284611965060),(460,1026932878649892996),(461,1026937276696404100),(462,1026937276964839556),(466,1072075721021279122924192833544),(468,4058747620859629395990),(469,12027664488512367419398),(470,564567156877952006079993413780),(471,12027736550504854511622),(479,122602459537478),(482,963883583378350214),(483,1035941177416278150),(484,5132024103423785234220576025157785),(486,9298064320797154025604),(487,25703129110),(488,107598382897330015296585737),(490,12101960372664677203976),(495,8523395679379461947524),(497,120960709206169),(498,11474311698747001847828),(502,71637415024765417651994760),(507,122060220833927),(508,15053020595190753755202),(510,99515601305732),(512,1139537711398723671),(514,986377388634980484),(515,119860593524899),(519,1139534413736378530),(525,1153060606586691772),(529,140753998782633),(533,1477232909882040388),(534,25692072013785570260287513),(535,8412584591856715898973),(541,574473397090807682966138028164),(542,4685803661782613165132709253791876),(565,8043721778971679006760),(567,1013428123457339524),(568,1008921229187940551),(569,7221379687042859955882811900461076),(570,1008928926104912016),(575,1445785777883062313),(582,3468280652822080782356),(591,267426182052176419815395237920),(596,1855536378629718081),(599,53332152852505),(601,14094357434434529312862),(602,27716730963),(604,9335160511064878760114),(607,1612345298024849481),(609,122060220711062),(612,1013428127551529110),(613,8523413686083806101638),(616,123314344747336098826960923),(626,292766964685078548),(627,23623114769),(628,9298190461722787651780),(633,32040076413534073967444034),(654,1585320401255964704),(660,210014103625815),(662,6308091860250353609142684361105430),(667,1071984270166769830),(669,1026937826452086931),(681,9335178524913900683425),(695,16913375373),(697,15436906723),(700,128452095013246539533721608),(703,13134536697924534214661),(706,4807386692408058821700975837905028),(712,1130533264211607716),(716,633901772974231065493939724437),(718,9798992004),(720,1153056760107901109),(721,619044377177806118267718877362),(722,9076811512392852299911),(723,7416419872882147139732),(725,135255500955801),(728,70126110207819738898407560),(730,123314344747336099095494722),(737,9076811514592211124359),(747,12544240880419607224340),(748,123709353918617),(749,32040076413534074168746050),(750,680096874409361440),(754,32947139744644019507281964),(756,1153060607123529876),(757,8117414157133347430533),(758,130307430383788),(759,138554371571884),(762,1612345298024783945),(770,16040902862),(771,16040706222),(778,1657385141381111849),(787,1945622115810689074),(796,1022420481855627428),(802,11363649245956354228265),(804,5679282683805473255366270824546310),(816,9076816018191502762162),(817,138555311210682),(819,14906689644895398215724),(821,636377653311096785366848798888),(832,623991905946996016830192525476),(838,1445673074249875464),(839,1445673074249875476),(840,1769950938648330244),(841,2398292919958219440148),(842,88516390723609),(843,262462633281657466569179332624),(844,1823994134176776196),(845,1842008532686258180),(846,105562780213273),(847,250079908047615781915729231880),(848,53332488495121),(849,29319845686869884097691656),(850,3579091728801498431520),(851,486432744583692336),(852,154484739457046),(853,495449291633532976),(855,3318025),(856,3350793),(857,423365854911217686),(858,120960574963893),(861,292760366608547862),(863,3514649),(864,3547417),(865,1135017066924613713),(866,56631627595814),(867,3514655),(868,3547423),(870,3252517),(872,262474118076930293647676858374),(873,3252519),(874,252559716987521837668862312452),(877,3449129),(878,19931766822),(879,29319144656560684773179400),(880,3547433),(881,76472675486779576084013201),(882,14499618272979467206722),(883,12987007780782785044512),(884,1819512527466643500),(885,1842030525603495980),(886,6896281737547436912295765502083092),(887,15348019858490175815697),(891,170429872652310),(894,3547445),(895,8560320698774472663204),(897,959382182840967301),(900,53332018634777),(901,14942340130748496445506),(902,27716755543),(903,140751918243993),(904,3350845),(905,7859159753297432559769),(911,3547457),(912,77380587557302186238763221),(913,3726625148993387438105),(914,9334921795541790883988),(916,3252551),(917,3318087),(921,3800421132487144710161),(922,117661972824128),(923,2941257),(925,238051180060713),(926,3318109),(927,19647258394216945212899336),(928,756685010740740136),(929,7895895594564756512854),(930,118779396986059571631013892),(932,1265562078530912276),(933,3449173),(935,3514709),(937,10330505466592283009046),(938,202317320953929),(939,8560320698775009263749),(940,139101979844801),(941,8560226109437798293637),(942,30528992889953937791459348),(943,1657385142522028080),(944,1720571877619720262),(945,69823878752919930499858633),(946,864771401797632064),(951,9445872500153832145056),(952,138548264091780),(954,963850593599782998),(956,193520556703769),(957,3449189),(958,3481957),(961,905324690909896837),(963,3449191),(964,3481959),(967,32946918338680239438708780),(969,576944441355415021356473294996),(973,3481969),(974,684627416702812184),(977,1860053722890649650),(978,1008886589873487968),(980,1032519373351505834276999733268),(981,900803498022150168),(982,15385039458423552778281),(983,51177427936563469212387987540404125700),(984,564556275180358766081812381844),(985,292766964483620886),(986,5839167541),(993,70126147164364328548991125),(994,29059375154),(999,25703104534),(1008,197370525311070),(1009,123708548587689),(1013,8560329695528098078856),(1014,9445872513899271258316),(1022,262463237744553761984097738756),(1024,122060220833942),(1026,1153060607123661005),(1028,1126026915805282482),(1029,886463599641378489965073776712),(1030,1013422626436186257),(1031,170427859460137),(1032,1153060607929000084),(1033,1153060607593455764),(1034,15053034108739421585474),(1036,7859218300092588294291),(1038,1288081174836748302),(1040,2941237),(1041,126034243351505880654315556),(1042,139104731275417),(1043,14508622630536774728990728),(1044,1035946125218201747),(1046,60479649620016),(1047,92368640942129),(1048,15385071001762416197637),(1049,7859213796492960931987),(1050,140754468642997),(1055,126455917699124),(1063,881501563282706316697627066372),(1067,7859141737249454235781),(1075,13577299087540454170665),(1078,123709353820313),(1086,479164097754709432659233210419005488365593),(1088,8486502191235465855176),(1089,23386847551936137517215063111216996695819413651481),(1091,20804157465),(1093,900803498021822473),(1095,12986944727637813633049),(1096,990910129817165977),(1097,1108003719926571031),(1099,202316515500080),(1100,1031445275377049801),(1101,32644723813294625893433412),(1102,1112492474403037317),(1104,8412674679794329354372),(1111,12101424440460393652249),(1118,262472608100405034161413668908),(1124,7748152847443435870651825453908012),(1129,7748152847443694201630051052929068),(1133,262463237744544753136515039236),(1136,14094843756666717642820),(1139,2150175605558518084890695901233196),(1140,56631157776457),(1141,1139548160517644476),(1142,118211795779732),(1143,240188780329932554224498057238),(1144,262470492295739760873408970758),(1145,4058720585516493119520),(1146,25636356179),(1147,1108007568553976006),(1148,3416421),(1149,3023205),(1150,53332152991769),(1151,15238055566997742870553),(1152,11363577188362316300313),(1153,1387155418501259289),(1154,135253420581033),(1155,26297162171447533185081369),(1156,31133308234815862963617800),(1157,1134999471987023945),(1158,3383607),(1159,2547993),(1160,18858000406),(1161,238708374114582548),(1162,382835107532316694),(1163,10330415389651463372805),(1164,8523386671083783004308),(1165,10330568541177731350553),(1166,25636585575),(1167,15034212557),(1168,8117549265121833009292),(1169,27716730902),(1170,23019110422),(1171,87),(1172,1135042361598673088),(1173,138003474981012),(1175,20804182038),(1176,20804460597),(1177,27716730918),(1178,3383679),(1179,106113140965524),(1180,77380587534779238151618708),(1181,51682885648406),(1182,712789),(1183,959382182840926341),(1184,968391031363379333),(1185,101715093749800),(1186,32946955232168386186657838),(1187,70126220951342273326080198),(1188,141304223498304),(1189,17247764544),(1190,1153060609405583580),(1191,1612349146651205702),(1192,990909030104211609),(1193,30527775292244086959243305),(1194,139103523479733),(1195,14647097636781151133702),(1196,3137889),(1197,4501469478079372591136),(1198,21542944862),(1199,463918595274252313),(1200,2548021),(1201,140750978744489),(1202,131406069620886),(1203,3416405),(1204,29319919527918515348176916),(1205,1049444273005002792),(1206,8707894651363880632489),(1207,23690330206),(1208,74357498236005668642955430),(1209,3514721),(1210,1603340297994674249),(1211,53332622712849),(1212,13209201878897367883817),(1213,1040449725517078678),(1214,101709120864280),(1215,25692699239112873404039188),(1216,1531274456545263635),(1217,29319845709414273399390228),(1218,11363577184513824161817),(1219,1013427028241260745),(1220,101715093651496),(1221,140750978719913),(1222,3468280652822080651284),(1224,2629943),(1225,292761466791313440),(1226,1112492474403037332),(1227,1135034664950169792),(1228,15089819494548301324294),(1229,11363649242107861958661),(1230,1387137825039876101),(1231,3137905),(1232,3023207),(1233,210027525554198),(1234,210014103674967),(1235,262470492037476332793191841836),(1236,17181630648),(1237,1153031468118360136),(1238,139100570427539),(1239,959370087072440467),(1240,135253420605609),(1241,7933005284632488460420),(1242,74357498236005669179801735),(1243,120960709206164),(1244,463924093772177449),(1245,202317387915335),(1246,27808430166968156451012616),(1247,250093207855174734044971270217),(1248,122406432757876082136391684),(1249,10920936402532599889945),(1250,436893148682518560),(1251,196833385963561),(1252,25636429918),(1253,139102516822164),(1254,16980287635),(1255,1040455773166575784),(1256,3416373),(1257,963858841211682832),(1258,139102516822169),(1259,10330505465492771381255),(1260,495447640419729440),(1261,154485746171936),(1262,83573018247301),(1263,1108003719926767687),(1264,74357498236005667501834391),(1265,3383655),(1266,17181925608),(1267,115465550332414659532439588),(1268,70126220933327874010955926),(1269,9335052421375286984858),(1270,139101174407331),(1271,60479649742880),(1272,60479448416304),(1273,24764170350),(1274,250085952787394322802864758806),(1275,1153038614743285913),(1276,121510330744965),(1277,56631157473327),(1279,153933775577096),(1280,106115020038280),(1281,11363649242107862130708),(1282,292766964483670048),(1283,10920927384338228887560),(1284,24181209932196912868540424),(1285,2398346974700297814048),(1286,2398346974700297781268),(1287,292766964684947476),(1288,9076816019291618558130),(1289,77380587539285588571758798),(1290,138555311251631),(1291,175932665503804),(1292,9298271528166757146825),(1293,828750302635261961),(1294,954864831465685016),(1295,20892868616200),(1296,1076480171736342663),(1297,3726512548007251353608),(1298,828755250907390085),(1299,2398292924906894262280),(1300,8560320698775009566884),(1301,1540402052927774742),(1302,963862685744357416),(1303,102770058275970783923052564),(1304,139100905914530),(1305,8043748802220925706402),(1306,175928370536496),(1307,3449175),(1308,139102651064473),(1309,1052282282542366818660633903170),(1310,3449161),(1311,29319919473868721810046984),(1312,139100905013300),(1313,29319919473868721944264712),(1314,25636585559),(1315,3137847),(1316,67076517937190),(1317,9445746396615218036881),(1318,1040455223410835663),(1319,170428396429350),(1320,2211032737889676653690553012207622),(1321,65893984345899656381866117),(1322,9298203974172413624516),(1323,20805115957),(1324,25636380731),(1325,1139534412930949273),(1326,17181769959),(1327,169328817643556),(1328,1135032463845400645),(1329,2793801),(1330,9335097462319832735945),(1333,193520556703776),(1334,9335097462319832735908),(1335,67076719509569),(1336,30528956027997586176131137),(1337,1612459098283761702),(1338,1153060608667254845),(1339,109960827248721),(1340,20804182054),(1341,15385071001765033975876),(1342,95668787273862),(1343,74357719601440902301991080),(1344,141304157438017),(1345,3514711),(1346,76472970819349934425776313),(1347,756683907134595081),(1348,1391668916484743209),(1349,10920927384338698674214),(1350,454899300049477673),(1351,1585320401457192992),(1352,175926222856209),(1353,8412616123095850721344),(1354,1153060609606721729),(1355,1585320401322975264),(1356,1477234008990973960),(1357,10920801280799883444249),(1358,1612459097813557295),(1359,9445872502351714517173),(1360,210014909030494),(1361,14906410421716555046944),(1362,3514697),(1363,127008962560166),(1364,69823804974946434319433862),(1365,1535771458297954312),(1366,31133566403653505653219348),(1367,1441205211434975257),(1368,12544240884268099321929),(1369,123709488111800),(1370,1787965337157812228),(1371,1531274456545517588),(1372,121508518387858),(1373,9076870067985174831302),(1374,1445714860523782161),(1375,8818588612860923199624),(1376,117111143178387),(1377,1108009218089869510),(1378,12101392913613734617113),(1379,8412616116498780954676),(1380,1261090910939324436),(1381,3547447),(1382,315820422585923520503579460870291300950152),(1383,4058770138308480204832),(1384,981897982156111924),(1385,107606942186582415551791124),(1386,12101501001654193168409),(1387,1387155418031357977),(1388,76472860093849495424934039),(1389,1026930671908069381),(1390,29319845686892426971840520),(1392,1108009218089869462),(1393,1477234008990990404),(1394,1783483730447679532),(1395,14610298737421724516418),(1396,3481897),(1397,3984933619668022067232),(1398,1044962122311327879),(1399,30528956027997586176131104),(1400,127008962543780),(1401,12101519022650443767878),(1402,76472970819332340091977876),(1403,77380587498732848476881044),(1404,1031438677367636104),(1405,2531609),(1406,56631359045664),(1407,3481929),(1408,16040648878),(1409,27808430103891370167156756),(1410,1751936540138848260),(1411,33551491928950896100589612),(1412,15503532185),(1413,1481701871268823048),(1414,140754468479157),(1415,120410819149972),(1416,1031441426146427028),(1417,486428896494166033),(1418,4058770141607283261478),(1419,1261030437799796743),(1420,549499634591768617),(1421,6789217068524942598277),(1422,8744801638765309755528),(1423,4058770141607484588068),(1424,170430141210649),(1425,1612356293946564678),(1426,120960574726291),(1427,762648444787428043440544718889),(1428,175926223011881),(1429,1657385140911349777),(1430,1153045214363574432),(1431,1335320),(1432,16913186911),(1433,828750302635278469),(1434,15504023736),(1435,1139511872942538905),(1436,139104999973052),(1437,846777897163235461),(1438,126458065182804),(1439,140753999012041),(1440,1139548159779283125),(1441,9076843046387410083975),(1442,8620608459376649271554172371935270),(1443,138551955488870),(1444,1477220814515478536),(1445,968391031027835033),(1446,56631358988320),(1447,1013430327111630998),(1448,12101501001654058950673),(1449,1612349146651205670),(1450,8560329696077853819015),(1451,14362534021),(1453,9076766473646993776787),(1454,1153060608666992763),(1455,1153060605445234797),(1456,684626311486185496),(1457,15906668685),(1458,138548129177641),(1459,954842291477291049),(1460,900799095143538729),(1461,1585320400853245984),(1462,1139534415078768788),(1463,8560221605838372503688),(1464,959382179284066437),(1465,864770297587703849),(1466,17181769943),(1467,15571017912),(1468,15503794360),(1469,20804460582),(1470,35736678244360),(1471,56631627161622),(1472,27808430103891370167140360),(1473,7221379674953011468425913254453316),(1474,12986944728737795022865),(1475,1032498819066746063026261762116),(1476,77380587620352029118365877),(1477,633901773084911521688450408616),(1478,1787965337627713540),(1479,196819494412329),(1480,25636380763),(1481,15053020599039849799746),(1482,1139540462862303411),(1483,549499634591768623),(1484,1657385142790660173),(1485,138003139313814),(1486,1612349146651205673),(1487,3910984495093021786156),(1488,1441187618913329184),(1489,24696938544),(1490,56631358988353),(1491,3023129),(1492,180874025238560),(1493,1261054627055607827),(1494,15053002578593220976646),(1495,2398346963153747886100),(1496,1130524467044843668),(1497,8412530502476195242009),(1498,549492487162134560),(1499,53332421550112),(1500,139102516822197),(1501,29319919442325929816432660),(1502,4501501003276764282912),(1503,1153060608130384091),(1504,20803952659),(1505,1531277205727518788),(1506,959372835851280534),(1507,564564738657337360201624461447),(1508,32039965719555534293139522),(1509,32040039520042628013457474),(1511,1026940575633997924),(1512,25636487265),(1513,7674777890300112208007),(1514,1139527817807634633),(1515,990909030104211589),(1516,196819494412358),(1517,1265571975679049776),(1518,981897982156210240),(1519,76473007604734096521314457),(1520,20804755494),(1521,63477776469382826567143025407556960300),(1522,99135643833552435346219033),(1523,77380587534781987266232341),(1524,828761848916811924),(1525,1603336999258398788),(1526,117661972725812),(1527,1603336998251765833),(1528,76473081391720287702286388),(1529,3137817),(1530,1108003719927685270),(1531,23690199062),(1532,3579091739247529689110),(1533,84632924899798645930663958),(1534,120960709206197),(1535,139102516609205),(1536,210014908588079),(1537,15503655081),(1538,7859209291242790887558),(1539,102762089250996396344156183),(1540,1040453574143418569),(1541,828761847977156758),(1542,195720251220004),(1543,170427591024662),(1544,6789217058628868120709),(1545,10330559509787811454981),(1546,6896281739058667973788143892611076),(1547,108211847827261846859669536),(1548,13134568225872584286281),(1549,633901772974222060490687414333),(1550,175934544551968),(1551,25636356155),(1552,959372835650085017),(1553,7932928713543084351635),(1554,14094897793815267631136),(1556,108312969494662),(1557,1004424226965717044),(1558,564565040003244952883033219204),(1559,10920927381589449711621),(1560,14508622630536774728974344),(1561,118207567093831),(1562,118203875909655),(1563,1139537711398125655),(1564,7822320286348798533641),(1565,25636487227),(1566,170427658059801),(1567,8560221605838304977032),(1568,54406975031380437706899497),(1569,121510397911126),(1570,981902380337037398),(1571,6789163015433339715719),(1572,20871856222),(1573,3579082721602243395592),(1574,9335115471767049961634),(1575,495452590638350377),(1576,436896996973215769),(1577,2951807851951869337608),(1578,1108007568822427798),(1579,623991905946996022877976330372),(1580,12101519016052702519301),(1581,19931643926),(1582,197369249734681),(1583,115460976102903054340989022),(1584,122060219670551),(1585,70126147096801536703266948),(1586,3383383),(1587,70126110207819738898301060),(1588,1585320401323024416),(1589,8302016732799110881332),(1590,202317522141229),(1591,1477290092405530632),(1592,1387164214594281513),(1593,76472860093845647872565441),(1594,3800484190580187242537),(1595,24092491814),(1596,14942340134597927993410),(1597,14610298741271156064322),(1598,19931742246),(1599,12581008259530182959129),(1600,1031441426146336915),(1601,74357498236005667501834374),(1602,140752857669785),(1603,70125962683406745123029128),(1604,8560293666731079549064),(1605,1044949476249747589),(1606,70126110207823587592184006),(1607,3800322039550977507336),(1608,7416419867933875028103),(1609,7220787912409933663550592340410414),(1611,29319919527918515347783700),(1613,1067478469435760772),(1614,6653437517734143567478510691319833),(1615,77379554481079565893968025),(1616,202315508604967),(1617,170431214927919),(1618,421967749342159459622477478531062644752388),(1619,53332152950832),(1620,1585320400517718048),(1621,210030746722374),(1622,56497869158021764166160151371535556628),(1623,5132058766349348188718783316525224),(1624,210013029818447),(1625,9445746393866841956512),(1626,7181320242),(1627,139104731537592),(1628,7416419879479216906373),(1629,9445872502354197782676),(1630,720660063086248069),(1631,129757876101316),(1632,564556275180358766082282168468),(1633,233653603532848),(1634,7268863942938726662278),(1635,29319919527919614859411478),(1636,9445872502354197782716),(1637,1603411766250586180),(1638,15385071001762416369684),(1639,139104731275448),(1640,63778253305456582278062212),(1641,135255299793080),(1642,255044968012293734397047472150),(1644,25636429921),(1645,27716804705),(1646,463924094107779104),(1647,4058720595962860273696),(1648,250093207781356229803358027796),(1649,60479649800217),(1651,828750302635262087),(1652,292766964685078550),(1653,68915560935102388437680260),(1655,756688860038086696),(1656,13577844095665616584773),(1657,1108003720128938134),(1658,7859128219301800099880),(1659,130857387728993),(1660,139102650900664),(1661,122060220211335),(1663,1112516666678870180),(1664,8560329699926614810820),(1665,210563859578960),(1667,120960574963781),(1668,120960709206212),(1669,1031445275242807497),(1670,1477220814515544081),(1672,12544240884268099248148),(1673,101715093749812),(1674,139103724904649),(1675,6510272597),(1676,71637415128354257066598598),(1677,9224480049372071608498),(1678,139104999973045),(1679,7220787912409933663549492291813412),(1682,12618969113984703447062),(1684,120960574963845),(1685,9445872497405590012092),(1686,120960574890117),(1687,6789217058628868022323),(1688,10330613566177009647636),(1689,626465669999504546960073957460),(1690,1040455223679312073),(1691,16040706225),(1692,46733606690841),(1693,1139534415212847257),(1694,423386198090915848),(1695,1153045214430625887),(1697,71335183677961894102401192),(1698,7859069662060277170216),(1699,1013431976714698897),(1700,1139532215585603648),(1701,981897982155882520),(1702,17181761765),(1703,1013429776953188487),(1704,120960977641668),(1705,170431214952489),(1706,1040449725517054102),(1707,238050777505852),(1708,77380587534781988608811208),(1709,1153060608667197633),(1710,7416419872881677353108),(1711,20804984885),(1712,1008926177124515936),(1713,1031441426750709908),(1714,8560329699926145007752),(1715,102266997989525),(1716,135253420482713),(1717,436900847075991577),(1718,17181761737),(1719,846776247694598277),(1720,1153060608667312321),(1721,8117414157133347471493),(1722,3969679664935280474793129573946818688950059052),(1723,846776247694598292),(1724,262470492037476332790507159556),(1725,869298094323679380),(1727,20804182041),(1728,140751918342297),(1729,139102919499972),(1730,9445746396616157946057),(1731,1040449725181534344),(1732,70125113957525223174881425),(1733,1878068121400131637),(1734,138003609215111),(1735,175926222913561),(1736,1153056759906574505),(1737,29058572313),(1738,1108007568553951367),(1739,130307430326444),(1740,262471399174598938578800705602),(1741,175926223011865),(1742,1153045214430625945),(1743,120960574455955),(1744,1040449725718405270),(1745,720660063086247957),(1746,1139532215585275928),(1747,175926222782481),(1748,1040457421494231173),(1749,93094113860532469279948820),(1750,71939646596761015184359593),(1751,13134536697925339783204),(1752,549710364806472495737670254724),(1753,10330568534579856220180),(1754,10330613552982870097937),(1755,139103322169528),(1756,250085952787434856848778534932),(1757,8560329705974398263431),(1758,1067476821644779680),(1759,950360688592978068),(1760,25636585519),(1761,990909029500002437),(1762,1153060608667295932),(1763,1612356293946564646),(1764,9076870067985174806567),(1765,10920927384338698674184),(1766,828750302635278483),(1767,828750302635253896),(1768,1657381294231330864),(1769,227056064118822),(1771,193520556802128),(1772,125908511432888),(1773,15975173134797156794409),(1774,1153060609606910177),(1775,163284389371945),(1776,140752857931960),(1777,4058720585516493176864),(1778,196825936879717),(1779,49183586029543711984527734849335869444),(1780,463926290513526825),(1781,1878060425154437188),(1782,1657384041668223024),(1783,95668787273879),(1784,9445872502353862172860),(1785,60150036960040899428024454),(1786,1657368647431487533),(1787,1139534415213011140),(1788,1139534415213011077),(1789,1603336999258267693),(1790,15089914069593136472110),(1791,56631358922800),(1792,8560226109437932413073),(1793,1032498819066746063026261762121),(1796,1112492474403037348),(1797,10920801280799883427865),(1798,1035945575865442471),(1800,1441205211434917905),(1801,4706083583113257596556229586518148),(1802,139102516682905),(1803,56631359103001),(1805,17614319690372888063741565640026431525),(1806,1013431426019229760),(1807,1333088032106160145),(1808,115461750888668854173417566),(1809,911155002443649141721078005826),(1810,1333101226581344264),(1811,25636356143),(1812,1139532215182164040),(1813,1139532214645293120),(1814,9335047913926496157736),(1815,4650053865078822266838451034747114999890911252),(1816,138553096519884),(1817,1135030815786934473),(1818,1035947774888738918),(1819,981897982156013608),(1820,14905446628856040955950),(1821,8264952076524132671509),(1822,139103322153144),(1823,1603338098971279396),(1824,6789163015433339699345),(1825,1008890439170834528),(1826,202317387800623),(1827,1153060607526346945),(1828,11363649248705133297709),(1829,2150145887743171664255145149112326),(1830,864770299802419233),(1831,762659319474357767117593583620),(1832,9445746397716005118153),(1833,9445746397716005101769),(1834,188573157146662),(1835,139103724642473),(1836,9335097462319832473769),(1837,53332153114649),(1838,196820836606022),(1839,9445872502353861918882),(1840,1135000025098764425),(1841,69823878752916079658573959),(1842,70126110207823037634510980),(1843,77379554481081215631360206),(1844,5192923322689352590770411141234705),(1845,3023169),(1846,9076843046387410321519),(1847,486445391383273513),(1848,1139546507760279705),(1849,77682819007702244307476644),(1851,611612505554079163135789801636),(1852,60479716868155),(1853,1400679964164792358),(1854,127007083372697),(1855,196819494387759),(1856,1139534414273249449),(1857,123709890871443),(1859,8560320698774204096645),(1860,227056064118825),(1861,7379454317793766481929),(1862,328798508603850769),(1865,10330505457795518857223),(1866,70126184003803232857030790),(1868,1112515015532159109),(1869,1139534414541824193),(1870,33551602609415338357899308),(1871,135255299653801),(1872,1914090319671468049),(1873,42540427879315699914552581945036284053),(1874,828746454008995976),(1875,140750978621593),(1876,1153056759906500777),(1877,1657385142521823249),(1878,175928370536465),(1879,837766848812695697),(1880,990879888884990013),(1884,463926290513469460),(1885,30528513261094473547677716),(1886,77380587534781987266461844),(1887,83573018345605),(1890,12064553466461813907462),(1891,1873550777609060432),(1892,1400676115739484201),(1894,9076843046387410387110),(1896,981897982156275784),(1897,960734561463297069618152284164),(1898,1153060609606770876),(1899,103910358917173),(1900,56631627259945),(1901,71637304308265030409142420),(1903,810742502202318983),(1904,139104060399804),(1905,981902380739707084),(1907,56631358922793),(1908,56631157497897),(1909,1108010317802823878),(1910,1153060609606852813),(1911,633901773896604304574043013321),(1913,70126147146351579172995236),(1914,20871700574),(1915,9445872513899271258321),(1916,60479649620009),(1917,42041541452770861791971978035911262340),(1918,42041541452770861791971978035911262343),(1919,42041541452770861791971978035911262355),(1920,65894242622850078675615876),(1921,9445872502354197463202),(1922,574473397570423017886463475845),(1923,140753059094681),(1924,68010121075103512023670824),(1925,10330505479785952739345),(1926,6912925749),(1927,8486484173537817460935),(1929,93700311138143062073606197),(1930,8560226109437932413063),(1931,1013429776953188485),(1932,304565289076457720656460890156),(1933,1040457421494280327),(1934,1031434828875104389),(1935,6912983081),(1936,5903647236803349586053),(1937,8228238769199743402124),(1938,122105418914195276265070624),(1940,1720571877619720230),(1941,76472970796826986741596322),(1942,1842030526073356337),(1943,70126220964851972092272793),(1944,139104731594977),(1945,47833118089224),(1946,8486258930326677561384),(1947,5192923325111779765714608624762980),(1948,9445872501804106473676),(1949,120960574849177),(1950,1589788262325731348),(1952,9335065932723455115348),(1953,1040457422299799716),(1955,8560329707623531487365),(1956,6490633536406537375360736294912004),(1957,65894242622850079749456006),(1959,53171269989667405922270528087542579232),(1960,8215138491070938470153360337158150),(1961,8449626716386238996644),(1963,72241877799447149084442760),(1964,9445872500153832186016),(1965,56631359103049),(1966,1153060607929049303),(1967,1153060607928950944),(1968,25636380751),(1969,13023815693936053395461),(1970,130857387729094),(1971,1013427028241260740),(1973,68916667739741308687400985),(1974,6653194914736109980405179775090713),(1978,170981440938022),(1979,60480052174889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c48e839f1645 0x1c5428c89e3126a 0x2a82039c34f13b2 0x1ca43728c7b0cb2) (w 0x305c123423d8e4e 0x2f8458c424796d6 0x2e743c68acb03e6 0x184c0f789448f4f)) (q (w 0x24d43cd8b531876 0x1c6c295853113c6 0x60c1a789d90e2a 0x14c42987cd853e) (w 0x218c41f85cb1072 0x35b43f3864d10c2 0x217c0a38683167e 0x123c5f686410036))) (q (q (w 0x6e42c886910aa 0x217442f85dd1b41 0x216443480611a2a 0x1f9c0c1801b10b6) (w 0x217c41f8ef88bbb 0xc344298839028e 0x51c653885e925b 0x4ec092498f853e)) (q (w 0x24b44c7885d1b42 0x216c42c8853061a 0x2162092c8390036 0x934692405380a6) (w 0x2172126c1f31caa 0x494029892d924e 0x147c3628860824b 0x195442e85c503e6)))) (q (q (q (w 0x217c41c868500a6 0x2de443188691c7a 0x216400d885b024a 0x27f63c38de4931f) (w 0x299e41f8ef91071 0x2de442f898f10a6 0x216443481251c7a 0x2e7a092c01b10b6)) (q (w 0xd344c7c8870582 0xa6c14a87151596 0x20b429389230f7e 0x644432810917a2) (w 0x8ca56fc5f314d3 0x3b8410085ed04da 0x26dc29c80bd080a 0xfbc61584370712))) (q (q (w 0x177412883f10522 0x218c5f88c091b42 0x554403857515be 0x248c38a834d0642) (w 0x1f9c0c881090a4e 0x1904798885f1ad2 0x216409285cb10d2 0x14c429801b10b6)) (q (w 0x360c51983ee84a3 0x9440468861070e 0x248c38a8ead0f92 0x217c3f381090a4e) (w 0x14c7988d6910a6 0x21a4403864102aa 0x6c09285cb10b6 0x1f9a00dc92d10b2))))) (q (q (q (q (w 0x14e10589891c2e 0x6c2008f5b10c5 0x2cd4431412590d2 0x49441c81151372) (w 0x12b45f6801b0796 0x3d6c00d412590d2 0x17c414f86aa84a3 0x218c0308cf71a26)) (q (w 0xf2c41c811504a2 0x12b45f6851f0036 0x218a128c12510d2 0x494128840100a6) (w 0xc1c667405390d2 0x94651c87e6824b 0x214c2ca883f14d2 0x14c42e8641024a))) (q (q (w 0x2d3400d440190d2 0x269c1b784948bbb 0x24d448e8c3b0c3a 0xa543b4876712ce) (w 0x2edc66f854d0536 0x116c2f980a30a46 0x17760c585dc8bdb 0x6141258b5f093d)) (q (w 0x218422d8a410a4e 0x1a146c08d910fce 0x100442d85dd10a6 0x2174320801b10d2) (w 0xa544c7440180a6 0x2b2c557834d0536 0x1f9c0c588650e3e 0x218c72b88531612)))) (q (q (q (w 0x1eca24fc8690802 0x30ec33d861f173e 0x127c3b98a6a8bbb 0x21a472b88530316) (w 0x6c22d840110c6 0x4041cf8a088803 0x120432088010982 0x23bc4498a42893f)) (q (w 0x1b422d849f0a32 0x100441c84810036 0x127e029885d0c82 0x2a62355c83f10cd) (w 0x21945638ab10412 0x82643083790796 0x94642d849f04a1 0x33dc43085e10412))) (q (q (w 0x17c42fc8967147a 0x337c57587690ed6 0x14c42e88690a9a 0x6c22d84011072) (w 0x100441c829f0316 0x19fc2a1834e8413 0x124c4eb864886f3 0x64445781391536)) (q (w 0x116c42a87e700da 0x1b843608839053e 0x127e3cc8a3d0f42 0x1e5438f893506f1) (w 0x6c22d86150f42 0xde62008839053e 0x2bcc54c805f075d 0x1b94393864988b6)))))) (q (q (q (q (q (w 0x215427684ef158e 0x94443083cb10ca 0x17e467b818b1752 0x21a410483790be2) (w 0x6c2ca805310ba 0x8262008839053e 0x13ac066819b1271 0x2c4c53d84730f92)) (q (w 0x23e44b388610796 0xde609486f684a3 0x7ac54b89bd1a22 0x35c433b85b709d6) (w 0x290432082510bbe 0x2b2c67b886108b6 0x1db439889670e72 0x1f9c0368a9915fe))) (q (q (w 0x82442986851b02 0x6c029885d10d2 0x356a239c4011072 0x14542518d291936) (w 0x11ca2dbc6850902 0x3b8428b8ad1077a 0x1cc412885df0cee 0x1f9c0368a411532)) (q (w 0x100441c86851b02 0x82442985b710b6 0x6c1e5805310ba 0x216c5638cf710d2) (w 0xf2c4348cf70b6e 0x214c029885d0036 0x8341bc44738412 0x2a5c41189bd1a22)))) (q (q (q (w 0x177c3af867709d6 0x259c128879f0eda 0x1cc45528aff1596 0x216c7b68ac70e72) (w 0x29041e588610b6e 0x1a146c087e700da 0x2174434820910a6 0x116c200883900a6)) (q (w 0x83623985f10036 0x1a1410685b916e9 0x14c42e820910a6 0x1b3463d420990d2) (w 0x219442a8dd3039e 0x22bc1bb836f03e6 0x1e543cc86e1147a 0x218c2ef86110f42))) (q (q (w 0x36043f3806d0aea 0x100441c805310ba 0x116c104883f10b6 0x73e00d88690d0a) (w 0x836565878714e5 0x73c33886570495 0xcd4104886308b6 0x21a43428d810fce)) (q (w 0x73e00d805310ba 0x128c5ba85831ab5 0x1a140e784810a2a 0x73e029885d10d2) (w 0x17cc355849f19bd 0x20e4431845b053e 0x299a125c7e70322 0x73c42982090802))))) (q (q (q (q (w 0xe3c1258852839f 0x190432686530d0a 0x218c434805310ba 0xf2c10485cd10c2) (w 0x14e0e784010036 0x73e0bf8a1f0fcd 0x165432085cd0c99 0x15d4105801b0796)) (q (w 0x217c341848f17da 0x2172104c86900a6 0x82442d81150566 0x217c00d83cb0416) (w 0x8262ba886900a6 0x5ec1a782590699 0x2e5c3df87b90e3e 0x18f432b8183123a))) (q (q (w 0x219442a8489018a 0x4042ca85750ae6 0x13c0ce822a8497 0x1f24635824b0242) (w 0x13e3f381011d1a 0xa540bd87b90bb9 0x60c08480730536 0x193441f8853009e)) (q (w 0x19046db8f5d024a 0x21a4341886510aa 0x14c42f81470fce 0x82441c801b0b2a) (w 0x356469f88e8809f 0x13c42e8bed0a0e 0x1a0c00d83cb0aea 0x13e029885f10d2)))) (q (q (q (w 0x1f2442982a30e65 0x15842b28c6b06a6 0x3324474851902ba 0x21745f685071c7a) (w 0x1f9c43486830036 0x2184029885f028e 0x2b641864073809e 0x3d742408a1317ea)) (q (w 0x2b44520876e82f7 0x7cc0e783471eba 0x1f9c00d883900da 0x1a0c320864d0b8e) (w 0x13c430807310d2 0x3d7c029885f028e 0x20e403681f3039e 0x19342e387e70036))) (q (q (w 0x13c43080730c82 0x14c42f81470d06 0x19342e3830d10d2 0x218403986411b6e) (w 0x217c0a38683009e 0x2e82027c86900a6 0x38bc38e85df14ea 0x1ce09c86b90d7e)) (q (w 0x24e42ef819d1881 0x6742b441cf8cee 0x343422487c90413 0xd4438c8a3d1eda) (w 0x1cc06681cf0642 0x216c56388610a1e 0x1f9c41c806d0796 0x1f22039c7e70306))))))) (q (q (q (q (q (q (w 0x143c2b48c6b0302 0x314a0e7cf5d02fe 0x314a115c5690892 0x69c3e4824b88be) (w 0x2b1c0e7850f0456 0xf2c6a682b310b6 0x29742e0883900da 0x18442e801b0d06)) (q (w 0x51c3f3804f10c6 0x73e434805310be 0x73c429829f00e5 0x297415985c11072) (w 0x218c030885d1a9a 0x217c0a38683009e 0x21a400d83cb00a6 0x117c0c0822c8037))) (q (q (w 0x14e15581e8809f 0x167a039c06307b9 0x236a0a3cad50e6e 0x7c435441cf8582) (w 0x7a63128b17021a 0x19ec3df820d0f71 0x8ae11e880a841b 0x30426284e10c79)) (q (w 0x31431e40c1817a 0x129425384db087a 0x15c432184810182 0x31679e854c8183) (w 0x8f6031805d1569 0x13a2128c64111ed 0xaae6b183870c6e 0xde620185331101)))) (q (q (q (w 0x17cc4f189350ec1 0x3d842fd8944871f 0x28cc1f444018af6 0x16ca21ec155070e) (w 0xedc2b885bb0516 0x11ce30286070c86 0x91a24fc08719a1 0x14c11a42478a3a)) (q (w 0x16f46dd4053846e 0xd8424a42358ae2 0xf0c6aa44db81ae 0x13a60798b7089c3) (w 0x13141cf85191485 0x37ac3cb45dd898e 0x1aae48f83988d53 0xfdc40080bd06cd))) (q (q (w 0x34a44db83f784a2 0x112c65446cd8902 0x83430d8b148def 0x1aa430947338be6) (w 0x3ac04e46a98be6 0x396239bc199000e 0x1ffa3b0c5710b7a 0x2bc23e4c8510616)) (q (w 0x89411385b307c2 0x1f9e31f85710b8a 0x39b23a2c0d50e89 0x201e10d861303d6) (w 0x185410d85f11b91 0x3a2c09a4839853e 0x6742848a4a907f 0x2156310831c90a7))))) (q (q (q (q (w 0xfd627b83f509e1 0x1982278c48b1421 0x9bc17444f78916 0xd920eec1dd0b1a) (w 0x1672137c58f0eae 0x12e2137c26f03be 0x389442242e9890e 0x19860c181388973)) (q (w 0x39607280f70b39 0x3de6c781830d19 0x24f43f9468d8202 0x24f442247578fe2) (w 0x2dca42fc84310b7 0x61c3eb4861853e 0x219e16c858a90cb 0x220624185010945))) (q (q (w 0x224e580824f0cc5 0x22be27c85051c6d 0x167247bc1a704c5 0xbac0ef82e5058e) (w 0x6d423e85d6925b 0x18c36586cf160a 0x136c24e46cb80ba 0x263e299856689b7)) (q (w 0x3d1a4dcc5071e81 0x1a146c045bd8b7a 0x290e32085aa9483 0x1c92525c2fd1565) (w 0x245ef472593da 0x17ae0ca85ea93db 0x32ea533c5051ca5 0x1a0c6644a698d06)))) (q (q (q (w 0x29ce2e48f2e94d7 0x170a53ac63f1575 0x1a0c40845c3890e 0x29ee2448b5a9023) (w 0x34ca390c4ff0e41 0x173c2f24ab388ce 0x276003809c8bcb 0xea24a3c3bd128d)) (q (w 0x29cc1e443a98bfa 0xabe2b882ae8793 0x1d8a10fc0f5043d 0xdd4411476387f6) (w 0x29ce2058d989047 0x13a41fc127107d 0xd74012404f80d2 0x31e31f80c6804b))) (q (q (w 0x279a0b8c0d902e1 0x370437449e7981a 0x1ffc06c88689577 0xcfc1348176958f) (w 0x9c419f4269805e 0x2c2ce433f8ade 0x241632089048adf 0x4e409b810d1331)) (q (w 0x1a6c4cc810295a3 0x40e568806300ba 0x163a34dc51907bd 0x1e9256cc5bb0716) (w 0xbc256fc11d023e 0x16ec4b843118622 0x3b422ddc6430ae2 0x228a321c46708da)))))) (q (q (q (q (q (w 0x215c10f4971927a 0x26ac49e8c851146 0xc0c328862f0c5a 0x1a0c458462f90b2) (w 0x18bc4fb897095d7 0x21641818aeb1356 0x21660738d9e8c5f 0x38d24fbc3011805)) (q (w 0x98c2b48aeb88da 0xc3258ac19d165a 0x24f445c8e3d01de 0x143c3418b15118a) (w 0x15a45968ab2962b 0x2cb258cc19d0a1e 0x67449e88c50d06 0x2bae2338aea9647))) (q (q (w 0x2c8c57586830ad1 0x1842591c19d0a1e 0x7f411945e58bca 0x2c542c48eaf00ee) (w 0x1c8454a866f065e 0x360c2028a6b1e06 0x2bac6ac80f90cba 0x214c41a88591026)) (q (w 0x2c8c45c86830ad2 0x1de287882b033a 0xc840c380cd1319 0x2a543398b6d10f2) (w 0x38d428c865d09be 0x1f6c28781ab0aca 0x1a0c41a886300ee 0x7f6462893d1172)))) (q (q (q (w 0x3564408816714d5 0x155c0ae8e3508c6 0x22e4341880503fa 0x212a0fec8c5127a) (w 0x291421187b70f52 0x18a432b88d70732 0x2ce46958a6b0836 0x218c06680f902ce)) (q (w 0x1a0c0fe8569106a 0x231449e88b90a1e 0x231449e88b91022 0x38d4402859883fb) (w 0x37dc36689b70a6a 0x1a0c7ae850f1056 0x25746c7440583fa 0x105c2b082a30a32))) (q (q (w 0x3c3c0d944238d06 0x38d429a8d850ac2 0x18cc32b842309bf 0x21e43fc8b390cee) (w 0x143c0cf819902ce 0x7f47ae80770fb6 0xa8c24641678d06 0xcd419d887910c6)) (q (w 0x38d428c876f0642 0x3340b381ab0aca 0x3d7403b87db0a1e 0x20a20b3c1fd0d06) (w 0x155c490816f0186 0x36341e381b28187 0x11a433786330186 0x3d7428784170832))))) (q (q (q (q (w 0x2632061c3fb0d06 0x1fe40bf851901b2 0x143c6ce85690ac2 0xcd443c83210d06) (w 0x101445c833b10c6 0x1a4151868c82df 0x10d43fc88ab0986 0x38d464f85351b0a)) (q (w 0xcd443c816f0186 0x3d7403b87db0a1e 0x59c0fe8db70d06 0x21e421187f88187) (w 0x137c3b7819f0332 0x2ce433b86330cae 0x143c3418f5d0186 0x1de0fe80770fb6))) (q (q (w 0x36342608469078d 0x18cc31483fb0ac2 0x92412782b08187 0x6c181865082cf) (w 0x35fc08d801a82df 0x238c4e487bf1596 0xff20fec5191806 0x15441f88b2500fe)) (q (w 0xe7c4b185cb0aaa 0x215c25f84b71162 0xbc415c86230c4a 0x6c0fe88cb0222) (w 0x2b2c51b87871afe 0x238c4e487bf0f72 0x28aa0fec5191806 0x4443838a830a32)))) (q (q (q (w 0xac63ff88691afe 0x1a43ef819d0159 0x334458813100b2 0x12944c3841f0826) (w 0x2b624085050946 0x2b4098cd39117d 0x1afc363881d0142 0x38c438381830212)) (q (w 0x146429985351afe 0x377c0f982dc8143 0x16fc46e885111c6 0x38c2056c5c50b96) (w 0x6dc47142dd8a1a 0x70c46e8d4d16ca 0xff649e88ca836f 0x1c546c74405917e))) (q (q (w 0x108e49e88be8833 0xa41f783b70245 0x2f473180ff006a 0x3fe59888e8806b) (w 0x232a091c1191195 0x3fe60188e301fe 0x1e2456587bb1345 0xa44118448d8f1a)) (q (w 0x1e6c68f86130376 0xbc4380870511f2 0x30ec33d89450c3e 0x12fe28486b48463) (w 0x137e5658b210036 0x137c3df85290461 0x12342cd8e7f03d6 0x286446e856d0752)))))))) (q (q (q (q (q (q (q (w 0x22c42e589b10c5a 0x1ffc47185f301fe 0x227c202886d1806 0x3fe09188cb10a2) (w 0x4041cf848d129d 0x7f426281b30247 0x238c24085f30c82 0x194c2e388dd1806)) (q (w 0x7f642880ff0c82 0xd8442780d90bad 0x1784226805d0d96 0x306462c8af307b2) (w 0x1e2c4b388f9154a 0x8c62b6894f0f0a 0x30641d4c4d51289 0x1df473f867b1392))) (q (q (w 0x1d1c3a689e3126a 0x15b42f98e790bae 0x131c3e287be89ab 0x189430e84770cf6) (w 0xa6c2f186a889bf 0x6d45f482730dd2 0x39e426a80cd158e 0xe7c1d083a709be)) (q (w 0x7f445f8a610462 0x252c44f88e5024e 0x26c4458853f1352 0x171c46e856d0be6) (w 0x300c47186410ca6 0x39020fec85101fe 0xea44e442318346 0x17d461d8e7f0cf6)))) (q (q (q (w 0x1e5435489e3126a 0x17cc44f8b2b0546 0x289423743a98ada 0x2240a88dcf023e) (w 0x29841d487df0346 0x7f43ff886d117e 0x22c42e388e311ba 0x26c43298c031296)) (q (w 0x14fc07f86411352 0x142436640ff90a2 0xc0443480a1106e 0x3fc183887f0f92) (w 0xc04434813110a2 0x3fc183887f0f92 0x6346d340a190a2 0x38c42418bfa8263))) (q (q (w 0x6742b1846d08ce 0x21a448d88bf0a12 0x232c3e481110602 0x60c42880ff0142) (w 0x243438a81310fbe 0x21a459087070d7e 0x232c18583010562 0xc1c43f87c90142)) (q (w 0x34f2050c85101fe 0x3d941cc40ff80da 0x12dc04a841f073e 0x23d40bb87df0be2) (w 0x6642848a910cfe 0x1c543df80ef0bb2 0x24946328acb0642 0x21a414f893119d2))))) (q (q (q (q (w 0x108c050886d0606 0x82c08c890b11c6 0x46628c83cb0142 0x146408c80ff0ffd) (w 0x1b479940ff8142 0x238a08cc7ff0142 0x21b421141fd966a 0xea608c82b18606)) (q (w 0x16b446e8c7511c5 0xcfc21a84390b1a 0x18dc241864b1c62 0x158c2b284130c5a) (w 0x14242ec84a504d2 0xc0c434819901de 0x3fc1a380a10416 0x6a07fc8bf0232))) (q (q (w 0x14b459041198752 0x239408881190e46 0x21a208cc0a1113e 0x4643ff82b10f6a) (w 0x237414f8dca8233 0x238c3828b3515d2 0x21a44af806d1642 0x3fc43683a90ffe)) (q (w 0x3fe0508119117e 0x6fc36c88f91b5d 0x188c16088db052e 0x21fa08cc2f105ea) (w 0xff2158c30901fe 0xea643688bf1352 0x238a211c86d0809 0x22c45988d6d1392)))) (q (q (q (w 0x24c456587bf0562 0xea418188691196 0x263c29a82dc8563 0x367415881990ace) (w 0x11be6e588dc85bb 0x238c38c8d4d0db6 0x3c7c0c3806b069e 0x22c42368b650fbe)) (q (w 0x14642998e331c62 0x28464f81990aca 0xc0c434830910fe 0x135616e82b10752) (w 0x130c0c3810104a5 0x119c21a8b650fbe 0x10542ae8b2d1c62 0xac416e84d50a9e))) (q (q (w 0xc0c43f88690576 0x94e05083a90612 0x4045488991125d 0x119c21a87df0986) (w 0x1c5454887de8563 0x1dc448683210bd6 0x47c08e892f19d2 0x32fc23742dd8202)) (q (w 0x323c38c88e30db6 0x1f7c03581871522 0x22c46de846d0826 0xb745708e331c62) (w 0x19042af855b053e 0x14fc4a585550562 0xac61fe80a104a6 0x3843b88cfb0845)))))) (q (q (q (q (q (w 0xc0c0a8814d1666 0x2d1c45843a98036 0x2cc446580ff1e3e 0x14fc4a580a1023e) (w 0x2cc478f442384a6 0x2de43b888e3023a 0xc0c21180a11972 0x61c19087b288df)) (q (w 0x54c15c87df1676 0x1dc40788b1b1822 0x22c407f88cb1846 0x94c29f894b08de) (w 0x108e18184230202 0x157c158801b0752 0x6a158c2530aaa 0x3802211c1990846))) (q (q (w 0x2a4425b87df073e 0x22c405688cb1662 0xac4465847901fe 0x1c543838a830142) (w 0x404211892f121a 0x11be29f82531296 0x2d40b6824902b5 0x1f7c27e8081012a)) (q (w 0x1dc454882dd01d6 0x1c54237811f023a 0x24bc674890d0642 0x82c08084230332) (w 0x94c4a5829f0d12 0x56e15880a10a7e 0x3241cd86631011 0x20340bb84250632)))) (q (q (q (w 0x25ec19f80930136 0x154478f88e301be 0x2fd42628e310a32 0x1a2410587710912) (w 0xb34158848f0142 0x56c57082530332 0x1e6c41c409b8c82 0x1c6438d88e30db6)) (q (w 0x2a4422f86371e3e 0x1f7c26388b10a32 0x1d4026807d19f6 0xef447142dd80b2) (w 0x38c42a88c8f0986 0x1f7c04e8921030e 0x1c0408029004e 0xa7c02c82dd0136))) (q (q (w 0x94c4a581990142 0x19040ad8ae10a7e 0x2bb431b84e0804f 0x1ccc2ef8b448053) (w 0x26e2f981f3053e 0x354c76c870511ba 0x1dc4014809d91c6 0x52c32580df01d6)) (q (w 0x6640ad80a102a2 0x9c29f82531296 0xa60438cbc804f 0xfc406f83bb0ee1) (w 0x1b5a0c3c0290296 0x61c02c821d18ca 0x28414f88dd0386 0x2b40cc815b0562))))) (q (q (q (q (w 0x9c46580ff1162 0xc6629f82531296 0xecc5788e8304d1 0x5143b884cb07c2) (w 0x15c4782818700fa 0x82c31f831919a6 0x56c15886890142 0x22c40568199059a)) (q (w 0x252c01388cb01fe 0x2b404e853f04a6 0x9c46580ff1162 0x94c29f894b0142) (w 0x1ac22f83d6804f 0x2cd41cf88b114c2 0x238c52184c30b7e 0x319451e89c71196))) (q (q (w 0x1c5438c890d13c6 0x15640d1834f0fbe 0x56c050829f02fe 0x252c013801b0606) (w 0x232a04ec2530a7e 0x22c431f80ff05ba 0x1dc478f807d11c6 0x534599851901c2)) (q (w 0xc0c04e83a902a2 0x2840ad80270036 0x9e129853f1296 0x22c44718e331231) (w 0x232c46e80ff1bd2 0x26dc31b84830b1a 0x1424252833f04d2 0x192c434819901de)))) (q (q (q (w 0x9c45f886d0606 0x94c4a58689053e 0x9e050820b0a7e 0x246425284831c65) (w 0x30bc14b88da813b 0x3ec04e40ad853e 0x82c1a3830d0a12 0x3fc45880270142)) (q (w 0x1c142e2809a813b 0x7cc5bf82f511ba 0x444458809d11c6 0x9c3ff80a101fe) (w 0x14640808800813b 0x516486893305ea 0x56e01381090ffd 0xc3404e811b1195))) (q (q (w 0x2841058027068e 0x237450c8cd2813b 0x2de447185f30f4e 0x51436b411b8142) (w 0x3ec3c941459536 0x372c19081878036 0x1b438a86d70696 0x9c3ff80a11162)) (q (w 0x198a129cb770902 0x1b342d184f90636 0xbc428c801b0572 0x94c4868923125e) (w 0x7cc4718b3511ba 0x2ddc0ad829f028a 0x3fc46586410902 0x20dc04e811b1162))))))) (q (q (q (q (q (q (w 0x9c3ff80a10416 0xbc416080ac813b 0x17cc3d340ff9782 0x146449184188237) (w 0xedc31b81b302b6 0x1ffc050820b139e 0x26c3824145804e 0x237430f85c505de)) (q (w 0x7cc2f9811b041a 0x238c0a283fc8367 0xa7c04e88bf0366 0x17cc106409d8142) (w 0x316c54d414583e6 0xa7c0ad80f68367 0x1ffc04e88b100da 0x38c204ec0a1004e))) (q (q (w 0xde424082d91ece 0x6dc46e88bf11ee 0x1afc4e18a0706b6 0xbcc382870715d2) (w 0x292c43482bb0212 0xf2c036895f1196 0x252c43f80270ffe 0x7cc2ca853f013a)) (q (w 0x1e244bc40f78142 0x56e6ef82f30e0a 0x21a446e81b78576 0x21fc3208a4b167e) (w 0x7cc29f809d1296 0x94e07b88b10142 0x9a600d82fd0ca1 0x21fc59f88dd036e)))) (q (q (q (w 0x7cc29f809d1296 0x6de07b88b10142 0x232c05081f316f5 0x2e3c46e42b184a6) (w 0x2744a580a11bc2 0x1e2407b88b10a7e 0xdfa16ec2b10e0a 0x239450c88bf158e)) (q (w 0x232c07b88b1113e 0x3b2446e81b704a6 0xb7417e88690562 0x9c3ff809d10fe) (w 0x9c3ff81090142 0x2744a58d6c81ef 0x6de07b88e30a7e 0x12ac20984830759))) (q (q (w 0x14242b481ab094a 0x35fa129c0cd033e 0x280c37a82b1921a 0xaec39188bf04a6) (w 0x21fc6a6826911ba 0x18fc29f809d1296 0x6dc45880f711c6 0x9e01387ff0142)) (q (w 0x2764b388f915a5 0x25fa050ce0b0db2 0x17cc3e640f79d76 0x120c27c8d0a836f) (w 0x18b42dc8c8284a7 0x3843b842dd8c6e 0x1462b431981e2 0x15c410a8c8307f6))))) (q (q (q (q (w 0xcfe5468e388637 0x26fa1bcc3c51905 0x147c126437f88b6 0x21c1e6424d8222) (w 0xea634589628737 0xeb6274863b1635 0x206465c8ce70ee1 0x20403a8770879b)) (q (w 0xe0c1f6858a87c3 0x47c08e877087db 0x87c31d8c2c87fb 0x232a10fcb79166a) (w 0x14244488423924e 0x20cc730442591aa 0x3d417f85a702a6 0x242410f88e288df))) (q (q (w 0x232c560852106da 0xeb445883fd0ee2 0x54c1e6810100b2 0x109407a814d19ce) (w 0x1f7a1d6c30308de 0x20641cd43cd832a 0xc0c07a814f1aba 0xc844d783e08737)) (q (w 0x1094708834d0fbe 0x12040b5879288df 0x1c34465889116ee 0x5fc212846f0e2a) (w 0x53c428839b075a 0xeb2237c0f50606 0x11bc43f4479832e 0x39840a7446f88f2)))) (q (q (q (w 0x11bc07a82ff1066 0x5ac662439b8736 0x3d44488b4b023e 0x5ae1d6839b027e) (w 0x7cc3ef829d0d75 0x2d5c10f88e3032a 0x4040bf887f02d6 0x21441d6839b027e)) (q (w 0xeb41cd813d1402 0x87e61083a8827b 0x87c45886c319a9 0x238c4658521032a) (w 0x4fc09e8c0302d6 0x109429f839b0202 0x232a09ec3ad02fe 0x4f445f893d120a))) (q (q (w 0x5340d483fc82d7 0x6a40bf89ee8353 0x238c22d85f30d16 0x9c584870f11aa) (w 0x4f445f893d1196 0x5ae0b588b105fe 0x6a623d847d11e1 0x125a0b5c0ed02d5)) (q (w 0x32420d4c49d0352 0x6fc6d7421f823e 0xa761818c0a837f 0x28fc2f981fd14c1) (w 0x9c46a852713de 0x1640c481fd9162 0x30440a987df0d86 0x47c1fe83191972)))))) (q (q (q (q (q (w 0x9c18188d5053a 0x4f445f893d1196 0x1b0c03581fc8313 0x22c401388d50fbe) (w 0x5fc0b58851032a 0x4f445f83030312 0x1c3c0138a8083fb 0x4f445f893d1196)) (q (w 0x17cc5b28cde853b 0xa7443f81a1085e 0x6240bf816b10a2 0x238c6ec802711aa) (w 0x232c0fe830316f2 0x5ae09e88bf127a 0x5ac230815f0fbd 0x1c3c01388d50312))) (q (q (w 0x4f445f893d1196 0x57e1da83f0827b 0x23040cf8af51195 0x3342ba820b1766) (w 0x5ae43980d910ba 0x34403681290231 0x1b0456589ff01ae 0x198444488c700da)) (q (w 0x31120c4c6c100da 0x176a0d0c1ab0ede 0x2d243ea41fd88f6 0x1ce44608af5033a) (w 0x5ac42e81891766 0x15d410580cd01b2 0x13ca0b5c06d06ea 0x2b1423d842908aa)))) (q (q (q (w 0x259c57f85d717ca 0x4e45c086b90d7a 0xa7629f806d06ea 0x2d04343865d0341) (w 0x5fc0c688730343 0x5ac4638889053a 0x1c8c42e833b0a1e 0x143c0d0418d9196)) (q (w 0x102c1b041a18676 0x175c24e81c50852 0x1d440508be5158a 0x21cc0c4829f0e72) (w 0x2bd4072803b0342 0x21740c687d5033a 0x15d410588c70e46 0x2304465816b06ea))) (q (q (w 0x1c8c42e85751766 0x5ae4cc8bac8143 0x1d9c47c893513cd 0x34020c4c4e70ed2) (w 0x7bc2cd418d8b7e 0x31bc57841a18bee 0x382c0f581bb154e 0x1b451e86db0436)) (q (w 0x71438c8d8e838b 0xee40458df283df 0xe7c63f8ab0853b 0xbfe26284c308ee) (w 0x79e25181e70421 0x18f2108c68b1a99 0x1e62064c0cb0192 0x33dc2f88615038a))))) (q (q (q (q (w 0xf42065c29f08b6 0x178c1a8861904ba 0x188442741c58536 0x4e42eb80630d96) (w 0xd460758f208633 0x3a4a1cdc5f117a1 0x1b2c0e543a9821a 0x185c12d86968397)) (q (w 0x110402843ad8c22 0xed62038a3280a3 0x105c1e8c4351889 0x102e5d88a94880f) (w 0x109627d850b1889 0x232c34185271181 0xfc2214c7bb1392 0x7ac1cf823704fe))) (q (q (w 0x1e243cd859b17b2 0x23c4b185cb0852 0x15b42f987a7108a 0xd3c55e87d484ff) (w 0x379a214c17f032a 0x1b6c17880210172 0x1c5c38c890d199a 0x28d415d829f0e2a)) (q (w 0xa7c15d89531112 0x2e444a24021918e 0x276438a85f9126a 0x178463c818b069e) (w 0x254c1918e390042 0x222446382bb151a 0x29644a24021853e 0x2e4448682ef03da)))) (q (q (q (w 0x1c5449a8f611112 0x2aea05cc29f069e 0x1c2c05c861f0582 0x22244638b911ec2) (w 0x1c5449a85e30bc2 0x289a05cc29f069e 0x15fc46d869900be 0x37043748d15114a)) (q (w 0x187c31182c30582 0x46c4628889118e 0x1c5449a88cb0bc6 0xa7c1a7871711f2) (w 0x189c2bb83d28583 0x18244d383af09a6 0x222433e867b0866 0x1c5449a871f0bc2))) (q (q (w 0x2b943948719147a 0x1092217c5e3118e 0x19643378945084e 0x177c444842f0cae) (w 0x231468a88a50d06 0x19455a44259196 0x231c573811314a2 0x3712032c5e11112)) (q (w 0x19426b83170642 0x196c61d8c1f0bf2 0x1a0c68a88a5084a 0xbbc17881f103da) (w 0x177c08d88c50582 0x24d448687171196 0xd3c38c86db0e2a 0x2e44604065853e))))))))) (q (q (q (q (q (q (q (q (w 0x196460818b00ca 0x42050c0a11165 0x2f3a05cc5c30b4a 0x6440b14113886e) (w 0xb0672e8aa082c7 0x73a18bc11f09c1 0xcc400d41cf8586 0x1a1454f8b888587)) (q (w 0xeaa212cccf0666 0x39c2ce442f8e56 0x3e449f443381f2 0x56e0f9815a8883) (w 0x3ae222ac9271165 0x1904462446f81b2 0x2dd442244798c9a 0x134e3208756896f))) (q (q (w 0x147c663861d1769 0x56e15d815a89ab 0x9f2095c12b0431 0x9e42ff81f7153a) (w 0x308c10f859c8433 0x339c2ce42799972 0x135e6348cac84fb 0x17ba273c13d0ffd)) (q (w 0x15c4578858d071a 0x3224260438d8b72 0x1f9c1db84730912 0x2cd431f83970b3a) (w 0x13e62dc85711b76 0x29fa27dc1e10719 0x13f62f782450c0e 0xba2286c6850b41)))) (q (q (q (w 0x9146a145218596 0x298c24e45298c0e 0x116c6788a988a5b 0x16e42b880970be2) (w 0x13de27b80148a9f 0x350a2a8c48b1011 0x1e6c2a745578bde 0x153e3dc87bb147a)) (q (w 0x2a2adc6831eb9 0x1a0c46043918722 0x9c46a455d80c2 0x15de49e88c08abf) (w 0x2aba2bfc96f0a8d 0x24f443945898d1e 0x168663c8aa28b33 0x12aa2d1c6c11591))) (q (q (w 0x21642ce45a781f6 0x11b42b445d99a5a 0x2d441d287388bef 0x321a1d2c06b0326) (w 0x18dc26084c70282 0x17fe31f89cf076e 0x2934261863713c1 0x1f0231ec3bd0a6a)) (q (w 0x3b466046619626 0x2d846e5468f8332 0x11b46a546979116 0x1b0e0ce82630ad2) (w 0x1d5c45987231149 0x26a2363c85f1186 0xe7c53d46cb8d16 0x1ca628a89b68dd3))))) (q (q (q (q (w 0x1cce2df83b7018d 0x1b42bc871b155d 0x277c504478b853e 0x1b42ee810111de) (w 0x1c9c7b083ae8bbb 0x28f45d58af30d22 0x18c02e86c1126a 0x28fc3b987670ed6)) (q (w 0xdd422d85270ef2 0x62c4e247b5830a 0x6a3e6c29f0f8b 0x2ba4503480d9766) (w 0xaf419189529033 0x1ac1e68152903b 0x188407b43cd80b2 0x208c76340f78eba))) (q (q (w 0x20ae31b897a8ebb 0x3da419c1830fe9 0x34a207bc3750386 0x12c55f483793f2) (w 0x15c455384cb0516 0xa2e00385208097 0x181c64183fb1df9 0x2972290c5711602)) (q (w 0x143c10448398d06 0x213e084804e8413 0x13ac2248d190ce9 0xaec0e1831c90a7) (w 0x12ac07e830c90af 0x1d41b4485d9b86 0x1292431c14b06a2 0x300a434c3031b7e)))) (q (q (q (w 0x1c3425448db860e 0x14dc51083f08953 0xeec03f820107de 0x3e42ce470d8bb2) (w 0x2f42474c729139a 0x14dc17885f1148e 0x13840ac83c30202 0x1843f9848111d2)) (q (w 0x6c15d87f10c7e 0xc0410585c10f92 0x1a0c2af40618616 0x1843fa88ef8c9a) (w 0x300c2e0863f0616 0x23d60bf87b280c3 0x1842478b090ead 0x1b8e27586e29213))) (q (q (w 0xdfa485c3251d39 0xf3c33f437f8a4e 0x130426385190202 0x6c31f85a9079f) (w 0x150c33f45a98c6e 0x1c7c49a834d1237 0xe7c1e987390e5e 0x17042d485371243)) (q (w 0x362c38b45a983fe 0x13941a5865b0922 0x16a42fc860b134e 0x19d41908a3104e6) (w 0x13ac00d80010c62 0x177c22d84ed09de 0x7fc49085b289cb 0x29ba2d4c3211462)))))) (q (q (q (q (q (w 0x8c2d486750cae 0x116c1ba84eb068e 0x13962b584e48b53 0x139404b85f10b51) (w 0x170431f85df0bc6 0x1843ff83750ff6 0x24241a3802313ee 0x184430d89f289cb)) (q (w 0x11449745a982c2 0x226c3c083af1596 0x1b942b587270af6 0x16a42f885f9012e) (w 0x139422d80010b2a 0x6c25685c106ea 0x13b427787fb13ee 0xf3a022c90900c2))) (q (q (w 0x36b431b84e58be2 0xcbc19e81ff0026 0x352a0ffc3b71462 0x10dc20b817509c6) (w 0x130468c8b63006a 0x18c431b867512f6 0x1fbc1db81ff0e66 0x123c2e0863f008a)) (q (w 0x1843ff89f70036 0x24241a3802309d6 0x62c4f740358aea 0x11cc3f7804588b6) (w 0x246c55141ff8be2 0x243456587150f7e 0x1c2c55381eb14f2 0x17c40ff8427077a)))) (q (q (q (w 0x13b401a87f719ee 0x2424030800109de 0xd63fd89f70036 0x1fd42e088390abd) (w 0xb244044035806a 0x45c14141ff8cbe 0x1bf449782d105aa 0x45e15d80011596)) (q (w 0x45c3a887bf11c1 0x9542d782730be2 0x2dc24481ff0426 0x32fc0dd836d1852) (w 0x170431f85e714da 0x1fec03089f70036 0x242411a8571006a 0xd1c01187ff0ec2))) (q (q (w 0x19fc29387f48507 0x45c6a587bf0ab6 0x16bc13986030be2 0x12240ff821304aa) (w 0x6ec0ec879d016e 0x6c03085c10c7e 0x242411a85710ff6 0x2de1a380230ec2)) (q (w 0xe5c0ff82130b75 0x45e3b080070912 0x84c12a8f570b5d 0x17c467b87f483b3) (w 0x1874518867b1672 0x2b2c4b387bf092a 0x3b340f58a790e02 0xb40ec824f0cbe))))) (q (q (q (q (w 0x2bc41b681170f3a 0x8d43b08283016e 0x123c2e0863f0ae2 0x1841a380231212) (w 0x1ffc01a89f70036 0xedc2728536816f 0x355c3b941178c7e 0x1d742a28385059e)) (q (w 0x7ac4f441d986ea 0x84e4978a790202 0x72454c803f06c1 0x208c57f8ab117de) (w 0x1c04382896711f2 0x76428c85230426 0xdd422d8a71073e 0x131c0038ebe8507))) (q (q (w 0x1ccc046863718ce 0x1f0414187ef076e 0x18fc05b87f70d42 0x27dc00d8061091e) (w 0x20e43fa80350ff6 0x2c242e089090ffe 0xd446d87e8806b 0x47c2ce40359612)) (q (w 0x2de344864c80c3 0x2de05b82050fe9 0x1a5a102c5771169 0x6ac2b48d4b08da) (w 0x2ba43a7849b09d6 0x215c37c86fb0c42 0x2f9c3f783751b56 0x6c6a687f7033e)))) (q (q (q (w 0x1d5c4d48a4b0ab6 0xd43f28347091e 0x2a1471e42839a2a 0xa0c05b87f10b72) (w 0x252c41287f51a2a 0x2de31f83470abe 0x38f46a68ea30619 0x1a0c68a85071022)) (q (w 0xb3e01a87ff0507 0x18fc53f8b010095 0x1c6a197c5b90ae2 0x73c17a43979d42) (w 0x324a24dc00105e2 0x186c32c85fb0bf2 0x433e867f183e 0x1c5c47c8715126a))) (q (q (w 0x19dc23f8a9089c7 0x1b0c19d87c10f56 0x156c3f2850f0fd2 0x1a0c01a89a9061a) (w 0x1ffc16787571a2a 0x22d2167c0b70fea 0x139608a847f927a 0xaec6ed45a99182)) (q (w 0x182e2d5801a8b77 0x18fc2d589310035 0x16342ef88068cb7 0x23340dd820f0ae2) (w 0x22d44ab8a0305aa 0x203c0218ae51472 0xc8c192892f14f2 0x2304521801b0576))))))) (q (q (q (q (q (q (w 0x2344000863f0cb6 0x1e6c37e86e11596 0x83e3df829f0f76 0x280c08080591b45) (w 0x1a5e15d892f1b96 0xa7c1a7817f1815 0x34bc178479d8606 0xc0c3ce810115be)) (q (w 0xd3c0bf86970036 0x23342d48697853e 0x1bf410785bf0b72 0x1efc38f8acb0dc2) (w 0x16e408a420f908e 0x1544f045a98b7e 0xc404f836910c6 0xd3c0bf817704e2))) (q (q (w 0x107432d890d0e2a 0x12ac319863711d6 0x3bc28a885913aa 0x18fc49e88b50b52) (w 0x2ac05a409f8642 0x358455c824902ce 0x254281851702da 0x47454887d70bd6)) (q (w 0x5fc09d814115be 0x211c43a829f069e 0x372c65f88cc8157 0x52c334806b005a) (w 0x3ac6b988a70fae 0xf5a014c02906a2 0x24c1b7803b075e 0x1f5c2ff8459114e)))) (q (q (q (w 0xb602c88c10b2a 0xdbc22983d514f5 0x22c03a88a7002e 0x230431f8059005a) (w 0xf0c31b89b4805b 0x52c721806b89c2 0x17e439589a7005a 0x19fc33386590bf6)) (q (w 0xa41ef85190cfa 0xc9451c88b50156 0x2974329801b0646 0x2344000863f0b56) (w 0x27c460820f0642 0x5fc3828aff15d2 0xa7c4868715069e 0x37b2016c84710ea))) (q (q (w 0x17e46fd89a7128a 0x19fc30d86590bf6 0x1d60008c1f0cfa 0x358433984210ce1) (w 0x2ccc1de86330c96 0x31541ef84c3098a 0x2ac0a940938c7e 0x2a443eb808101d6)) (q (w 0x1d428c809315be 0x16fc2dc88a7119a 0x1c541a7817f005a 0x1c1448688f90f36) (w 0x83c19088d10e02 0x211c14f809f1182 0xae46b7402d90ea 0x24bc17880818036))))) (q (q (q (q (w 0x392a055c10115be 0x2a2c5468a0303e2 0x415d8323064a 0x35bc00d40b5853e) (w 0x1c644e886db016a 0x18ec45a834f0e2e 0xf7c262880102fe 0xa7c468863f0126)) (q (w 0x24e2dc88cd0642 0x1a5a0b3cdfb1ae9 0x1e0438f86e10dfa 0x17ec2fc894502ce) (w 0x19f433f861b0cb2 0x23340498519183e 0x42df85b9114e 0x24e19080ab11a2))) (q (q (w 0xa4721806b07bd 0xd3c02c817f0296 0x27445748717043a 0xa7c0e18a030df2) (w 0x16ac00d82bb14ba 0x2c1ef40298c7e 0x350c28c85e718aa 0xef42f882450cfe)) (q (w 0x15c455385af1d9a 0x22d44ab8029119a 0x2b940f581f11472 0xc8c1928a79101e) (w 0x2ac04985ab0036 0x83c04f88c1005a 0x2344000863f0642 0xa64238875053e)))) (q (q (q (w 0xe446b085e7197d 0x2ac1de8c5507be 0x193400d866b0426 0x16e42b8863f1486) (w 0x7ac736867e805b 0x18fc2d58c3680d7 0x1ac53c40938b72 0x290c016801b0a32)) (q (w 0x15c42dc80931182 0x1c5449a890d0c7e 0x21d4014829f0696 0x19b43c9402d908e) (w 0xc0c448848101ea 0x3c43d8406b8e1e 0x6fc0e7409387be 0xbd417880190c46))) (q (q (w 0x2344000810115be 0x131431d8092813f 0xdd42718519013e 0x1394460806b116a) (w 0xc0c73e88a70b56 0xb44668c710036 0x1c5c48689d111f2 0x18fc014834b0e2a)) (q (w 0x157c4238875053e 0xb3c05b8023006a 0x141c6ac85688053 0xc84417834a805b) (w 0x14643b7846d09c6 0x36740d585651c6e 0x217c1ba855b0a1e 0x1a0c42088491086)))))) (q (q (q (q (q (w 0xc8405a8f3680d7 0x1efc37086fd0b76 0x195c32e85d10cfa 0x14642248ef713e2) (w 0xa7c0d585650ad2 0x143c79c40938a1e 0x254c1908c1b0ede 0x1ac14f8093116e)) (q (w 0x353468a8199005a 0x18fc341816f0576 0x5400b8ee280d7 0x142c283800b0022) (w 0x18603083de8127 0xb3c014806b0abd 0xa84377406b806a 0x11b419087cb0f5a))) (q (q (w 0x21c45ee8a930ede 0x6ac77b802d0cba 0x21bc71581991b3a 0x35340b788770386) (w 0x20ec43f894b1a2a 0x2dc167802900d6 0x279a014c0350c7e 0x1eb437c87b70efa)) (q (w 0x65449c83210c8a 0x429381890f96 0x21dc41d81c30576 0x13ac293875c805b) (w 0x2a4c07b80cd005a 0x21dc01a883b0386 0xa46b6886f08b6 0x16a451c8872805b)))) (q (q (q (w 0x5bc52e802d10e2 0xb643f80350c7e 0x34a4071831706c9 0x1ae24089b71a12) (w 0x186c2b5893518bd 0x334501831d0dea 0xaec25184a506da 0x10e478a409f8386)) (q (w 0x25c3b283bb042a 0x2ae31f8637090a 0x370c055809f1a25 0x4542d4851f16f2) (w 0x8c014806b10e6 0x27e01a883b10ee 0x40428c8bf70a89 0x1002055c4c70982))) (q (q (w 0x307c5e8867d0c36 0x1cc439788f9126a 0x192c4da40b58002 0xd4426181510eca) (w 0x1f2c02c839f032a 0x2d45a88a9915e6 0x13b422d86370c7e 0x21bc23b837f0a4e)) (q (w 0x2de49e88730912 0x2a643e580591d49 0x3ac32580b516a2 0x47c25d859d1906) (w 0xdfc2768527016e 0x12244e7886f1526 0xa431f84770c6e 0x21cc43b80351076))))) (q (q (q (q (w 0xb404f8871127a 0x78c01c402d90fe 0x3ac2f5809502a6 0x47c48f859d072a) (w 0xe7c0ca84c70982 0x2a6457987cb00b2 0x20ec43b853f16a2 0x21c4437845b1526)) (q (w 0x259c5e180b48073 0xe205ac5270e62 0x21dc05a8af30dd2 0x116c549893d10e6) (w 0x14e201cc87110de 0x167423280951e46 0x4ec08f8e010982 0xedc0d685ff027e))) (q (q (w 0xe42df8b7912f6 0x21c449e8873005a 0x14fc01a863f013e 0x21ca016c87f0052) (w 0x1d8c49e84650bfe 0xd428a8d4910e2 0x2de42df80290a7e 0xdfc23b80aa8073)) (q (w 0x21c449e8873077a 0x21bc22d85151a92 0x21dc01684eb0072 0xb643f80290c7e) (w 0x179c77d828b0015 0x91412786031a86 0x18fc1878a390a42 0x21ca01cc5b90ae2)))) (q (q (q (w 0xd401c809f924e 0x16ac43f802919ee 0xb6016863f0b72 0x2de42ff808b1ac9) (w 0xa429f80350b7e 0x18408e83de8073 0x18dc0a084c680c3 0x18fc4e783b71b0e)) (q (w 0x2d65c1801a8157 0xcc46118b3b04f9 0x2de0cb8a0101da 0x1b7c0a983e116c9) (w 0x24dc1e68197023a 0x22fc07b8a61019a 0x22c400484eb00d6 0xc2459a88dd0386))) (q (q (w 0x3c6520813d0036 0x1cc406683cd1531 0x22c4530882301ee 0xff20b3c8dd0386) (w 0x2f14077815309d2 0x22fc0b7c481032e 0x4f400d80f102ce 0x29045bc8b3510a2)) (q (w 0x3c61848029006a 0x3c431f88250845 0x18ec3c9402d805a 0x3c619880fb1af6) (w 0x16da0b3c10117e9 0x15d449387f30796 0x6b601687e90ffe 0x6fe34282fd1715)))))))) (q (q (q (q (q (w 0x24e42ef819b0cc1 0x3dc06683350cee 0xd43f281bf0036 0x1fa43ff86850aea) (w 0xb40d687f106ea 0x17c7628648837f 0x1cc46d28a99084e 0x40e180f71046)) (q (w 0x73e27583750fca 0x78e22d87691bad 0xbf40f183331c05 0x6fc27581cf0036) (w 0x16543ff81ad0fe2 0x249c3f480350052 0x1a145ba41ad805a 0x16e449387f30fd2))) (q (q (w 0x6b601681ad0fee 0x1ffa0dfc24509f5 0x29720d6c02d035a 0x1fbc2df87e90d0a) (w 0xb43ff802d035a 0x6b62418b0e805b 0x2d520e7c6ff15e1 0x35dc00d41e39686)) (q (w 0x9c6076801a841f 0x5a13ec45b0951 0x308c0768c1119ce 0x20ac4e740178606) (w 0xb477c87e48517 0xa467b85f1006a 0x3be401642cf8fee 0x2102198c5f10052)))) (q (q (q (w 0xb401a8331008a 0x1f12022c5f10052 0x22a4198c29f08b6 0xd40228cf71092) (w 0x14a2022c029005a 0x16e42b8863f0b56 0x38c46578ee28667 0xd44532868a86a3)) (q (w 0xc3c6a6804b087e 0xd431f857119ee 0xb41a380290a7e 0x329c01443518b7e) (w 0xd44424802d053e 0xb3c31f85bf0b56 0x13021bfc035008a 0x17fc31b8e010226))) (q (q (w 0x230c4e783b70156 0x16ac1a88b7906fe 0xd431f80450b7e 0x11616780290a7e) (w 0x4041458a8f1151 0x1c5438e892312e6 0xa40c58527146a 0xd4424802d053e)) (q (w 0x44c65388c28227 0xb401a8849053e 0x32bc52a41138052 0x27aa1a8c3ff070e) (w 0x1974064853f056e 0x35b420183330cd2 0x16e42d58351080a 0xb3c31f80450ae2))))) (q (q (q (w 0xa40898cf7006a 0xcc017817486ff 0xdfc245836915b2 0xccc33580c90cd2) (w 0xeec1a884050cba 0x18fc6b6804b0b56 0xb401a83470046 0x15c40228403059e)) (q (w 0xa40898cf70b72 0x93c1658808805f 0x197477d86070906 0x16e42b883ff0806) (w 0x33dc16785ab0846 0xde4002800d0052 0x44c2b885b9005e 0x18fc01a80450806))) (w 0x5f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,9335092931777203462169),(4,163),(5,119860593524869),(8,119860593524871),(9,8523413693780588830886),(10,119860593524883),(11,7932915191198860320833),(13,1474612),(16,64681258028581997393649705),(17,12886237208),(18,419244493120719170118102331269154959671302),(19,2064609),(20,15502934040),(22,15502671896),(23,127007955124248),(26,15503532056),(27,120960574595205),(28,8523364146487770685464),(30,56497869158019043824780075127055523860),(32,53330676514869),(34,127008223559704),(37,72241878051681715915112616),(39,328800157871292433),(40,126457260597391),(41,4706083587042561680726951893991556),(45,10330361342607443001351),(48,8523395679379461972100),(50,67707741595830671964119081),(53,8523386672183629856921),(57,12101424440460393521157),(58,7748791700062161252191043030851632),(59,139103657795686),(64,846760851511083059),(65,1044947826981871749),(73,9335065932723857768513),(75,1071984270166999137),(76,626473226154834526316784681105),(77,15680777423667662954537),(78,15385039467770273890324),(79,14362869824),(80,64685353223780759960363033),(81,495449291633590304),(83,140753058996377),(84,15089819494550180372486),(85,69823399106044966892535961),(86,402911936754022088577140469377022614978568),(90,7221379674953011108132994792587316),(91,968380035106250905),(92,9076811512392852275335),(93,109958075646019),(95,66498963705999737239019660),(96,571997517233660919837176782980),(97,633901168695811224612172914893),(98,29319845686869884097708052),(99,70126220960355520028942534),(101,69823915128419894205685785),(110,108210667235642776568061984),(114,12147925126),(120,8597142115033397264565),(123,3726625148993387438100),(127,421999318567993238406568950870551715561480),(129,123622995615123215392964633),(131,101716705206406),(135,35737685041172),(137,127008894648344),(138,9335079439123485098071),(139,70126220901799928041619509),(140,3456759802279048697206613500441197535001903108),(141,6913040425),(145,896299346357444709),(146,139104731275433),(149,89462023455653181838778389),(151,188572754436118),(152,175926222725137),(158,16912916633),(162,8188125225),(163,272377942061635888737165819929),(164,68008866444275232283885589),(170,1139528917520589001),(171,1071983720276877513),(172,1108003719927357575),(173,463926290513469462),(174,1153060607929073883),(175,8560226112736668483719),(176,4058770140507771895876),(177,3579082721601908080665),(178,7674638250120938897544),(179,1108003719927685143),(181,2069018730951779147328130038013958),(183,9298127404180440547481),(184,8458398706495535794414775813185561),(185,9076811512392852299977),(189,348491185552447491597290222008363350556824),(190,1031442526463664276),(195,70427788251393435224178740),(196,3726679203734660349969),(198,1040449725382860996),(208,1612345298024521769),(210,74659618875321500420219049),(212,841831266642862133021270769670),(213,1153045214430617760),(214,14698586260),(215,13208332681418627137543),(216,13577236036047501541424),(217,2693440830086247030806),(218,14942245541958624911366),(219,3800484179034778181657),(223,623991603715482554831394373764),(226,7464808244169578047040049901731849),(229,3791264171950970227739911876054351335330488324),(230,10773348923201055662084),(231,8560329707624404197540),(232,9334881263145949929620),(236,2048763558749591421295304664162357),(238,70126147164347284642439316),(240,810742502202318980),(241,74357498236005668173193351),(242,999917328669024391),(243,574473397349116154740351598760),(244,373821311207809031),(247,69823915020329103961432089),(250,2150190453584585897409895756611588),(253,10847144907794660253702),(254,262472305979648618692279345218),(255,9335092958719131476115),(258,123159665344608),(259,126455112851590),(260,1153060607928959121),(262,67077592113190),(263,846774596749393972),(264,1135034115060138176),(265,93700311349837536414974005),(266,9076843046387410649286),(267,1333101226581344292),(268,15681344921750932439087),(271,7933005276386017091719),(277,4259929635547814936418852426430562624873234498),(278,24181209923189713613799432),(280,8301863588419735814289),(282,1040457422433755271),(286,14647043593583743614985),(287,6247229765882245932743214602797062),(288,6912983078),(289,1769972931565568044),(291,3992312526388641356197300686168207772386607136),(293,2693530897130119634952),(294,463924093771915289),(296,122060220833990),(297,1031448024424554697),(298,102266259734690),(299,1657385143259996197),(305,9445746393866841620625),(308,140753998716980),(309,123324010841229073163264048),(311,574473397570477072627467960454),(312,10268876852),(316,7933005276387426435225),(318,53332153016385),(319,64684947769246743075266646),(320,633901772789642016570379354272),(321,76473081499814376146010264),(323,16040730798),(325,1040449724912828566),(329,1783483730447704105),(331,10920927390935567114248),(332,1639370194458222636),(334,64987179291709345937670289),(341,9298190454575962071188),(343,127008962363558),(344,27716395033),(345,9335079445721561866440),(346,105564995911824),(347,15034212566),(352,1720571877149884486),(353,12953559092),(357,102266662445202),(359,127003794374680),(364,1031444175731146949),(366,8523427202380246352006),(372,9335160511064878801074),(379,210021687181422),(383,334874739488175956789099978614965746868249),(386,9445872482560236527665),(391,1040457422434017448),(392,170428396429334),(395,1040449725516685447),(396,32522202938429374315049488352220407727767217709076),(397,5111776356745770318781379962781864),(398,30528992813381748808515604),(399,56631627595846),(403,3910998007541573992485),(405,103915996954786),(407,1040457421494272168),(408,53331213426729),(409,72242025625634305926824089),(411,3449113),(412,76472970819332340091879457),(415,122105418945720473656664105),(416,1573055),(417,60754721230774898969837608),(418,1564845),(426,1067478468093321348),(427,9445800424966601416864),(428,9445602263833814376481),(429,84627943648308485461057558),(432,32039670540121858879045636),(433,224307217989731),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(450,29319919527918515213860884),(454,9298199470571913576612),(455,27716804678),(456,1031444175261311109),(459,1445715958424936465),(460,1026932878649892996),(461,25637544033),(462,1026937276964839556),(466,1967574491354084945538468139933713),(468,1261048029516038151),(469,12027664488512367419398),(470,7464199112991943486774798014808080),(471,12027736550504854511622),(474,8043748803320638677191),(479,122602459537478),(482,963883583378350214),(483,1035941177416278150),(484,626467786025512740781800366233),(487,9076766473646993424437),(488,8043744301370278731862),(497,120960709206169),(498,11474311698747001847828),(502,70126147164360480325681288),(506,191321466445908),(507,8191322759755786788996),(508,15053020595190753755202),(510,1135025313866244228),(514,16913187028),(515,8744738593318865789014),(517,77380587498746593379098772),(519,1139534413736378530),(524,226503757791257),(525,1153060606586691772),(530,139101174431925),(532,529887001723572375128071741488),(533,1477232909882040388),(534,25692072013785570260287513),(535,14942250052158476574726),(537,14295408774),(541,574473397090807682966138028164),(542,5132024103121147955450897218740386),(544,117112082866309),(554,14363033684),(565,8043721778971679006760),(567,3800484189479333339161),(568,1008921229187940551),(569,1076486219453022409),(570,1008928926104912016),(572,1153049063391543382),(575,123159530176599),(582,24092983318),(589,11437458731452430729220),(591,7785431311701242953865),(599,53332152852505),(601,14094357434434529312862),(602,27716730963),(603,1153049059230662696),(604,89468406614598127376973832),(607,123709354033333),(609,122060220711062),(612,1013428127551529110),(613,8523413686083806101638),(616,123314344747336098826960923),(617,135803914354712),(618,436899747228549142),(619,479174070493839378320782106385083955093524),(621,6896281736338326593711902633959430),(623,1108003719121584211),(624,1040449725516660871),(625,176478395023428),(626,76472970814839185824546903),(627,16912916504),(632,9076816019291618295955),(633,32040076413534073967444034),(635,74357276762474696936931475),(636,4848067892789835304774896222281860),(638,5111776358256964495802710089105576),(646,1139545961225789621),(654,1585320401255964704),(662,1481734860644581396),(667,1071984270166769830),(669,1026937826452086931),(679,14131246417876030660616),(680,9224412494277478072467),(681,9335178524913900683425),(683,623991905946996018478318977192),(685,139103322202327),(686,77682819003190395255586912),(687,2064480),(695,981897982155833478),(697,15436906723),(699,123159664394325),(700,128452095013246539533721608),(703,495449291633688608),(706,4807386692408058821700975837905028),(708,29318849418574715706064916),(712,1130533264211607716),(716,117660629770304),(718,9798992004),(720,6490633545776819385620021253677088),(721,1950141653927010324),(722,9076811512392852299911),(723,120960574849205),(725,135255500955801),(728,70126110207819738898407560),(730,123314344747336099095494722),(734,1040457422299537541),(737,1108009218089869447),(747,12544240880419607224340),(748,120960574890118),(749,32040076413534074168746050),(750,4990005140187388196255666880643097),(754,911157118063788429125494358060),(756,1153060607123529876),(757,990895282383364229),(758,2150190462955015562685462830653472),(759,138554371571884),(762,1612345298024783945),(763,9445746396615486472337),(767,4706091024053116287738935787069584),(770,16040902862),(771,16040706222),(773,135255500726324),(778,1657385141381111849),(787,1945622115810689074),(791,1013419877589385268),(796,1022420481855627428),(798,74357498236005118887190696),(801,8302016732800453058632),(817,138555311210682),(832,623991905946996016830192525476),(838,680079281082277896),(839,68917073581628881441718425),(840,1769950938648330244),(841,2398292919958219440148),(842,88516390723609),(844,1823994134176776196),(845,8523364125044206764127),(846,105562780213273),(847,250079908047615781915729231880),(848,53332488495121),(849,29319845686869884097691656),(850,3579091728801498431520),(851,486432744583692336),(852,486445391383396400),(853,8412724226537056411780),(855,3318025),(856,3350793),(857,423365854911217686),(858,120960574963893),(861,292760366608547862),(863,3514649),(864,3547417),(865,633893310309017318998100025368),(866,56631627595814),(867,564565343267803087562349396021),(868,3547423),(869,1135030265829654712),(870,999920077985456290),(872,262474118076930293647676858374),(873,3252519),(874,252559716987521837668862312452),(877,3449129),(878,19931766822),(879,29319144656560684773179400),(880,3547433),(881,76471347307688871970611293),(882,14499618272979467206722),(883,12987007780782785044512),(885,1842030525603495980),(886,6896281737547436912295765502083092),(891,1585320400450560032),(894,3547445),(897,959382182840967301),(900,53332018634777),(901,14942340130748496445506),(902,70126220924322325030576297),(903,140751918243993),(904,3350845),(905,7859159753297432559769),(911,3547457),(912,9445872504553489522901),(913,3726625148993387438105),(914,1139516820744831124),(916,139102651064468),(917,3318087),(921,8523422707028097401033),(922,117661972824128),(923,123708816695429),(925,238051180060713),(926,3318109),(927,19647258394216945212899336),(928,756685010740740136),(929,7895895594564756512854),(930,14499438108649850052614),(932,1265562078530912276),(933,3449173),(935,3514709),(937,10330505466592283009046),(938,202317320953929),(939,117661972496408),(940,139101979844801),(941,8560226109437798293637),(943,1657385142522028080),(944,1139537714687090857),(951,9445872500153832145056),(952,138548264091780),(954,963850593599782998),(956,193520556703769),(957,3449189),(958,3481957),(961,905324690909896837),(963,3449191),(964,3481959),(965,3726679192189721190425),(967,32946918338680239438708780),(969,576944441355415021356473294996),(973,3481969),(977,1860053722890649650),(978,1008886589873487968),(979,60480052568105),(980,1032519373351505834276999733268),(983,51177427936563469212387987540404125700),(985,292766964483620886),(986,252570296970218552067833217049),(993,70126147164364328548991125),(996,138550880567320),(998,53331683188777),(999,25703104534),(1008,197370525311070),(1009,123708548587689),(1011,8523427196881815806089),(1013,8560329695528098078856),(1014,9445872513899271258316),(1022,262463237744553761984097738756),(1024,122060220833942),(1026,1153060607123661005),(1028,1126026915805282482),(1029,886463599641378489965073776712),(1030,8412152194057900466201),(1031,170427859460137),(1032,139103322153108),(1033,1153060607593455764),(1034,15053034108739421585474),(1036,15680187355355293204488),(1038,3726535069304258691113),(1040,2941237),(1041,15385039471619370197028),(1042,139104731275417),(1043,14508622630536774728990728),(1044,1035946125218201747),(1046,60479649620016),(1047,92368640942129),(1048,15385071001762416197637),(1049,1008889885857685537),(1050,140754468642997),(1051,117112082907269),(1052,139103792062689),(1055,84632186827337429963423764),(1063,40136738021393),(1065,42041906543571972220648186152559026257),(1066,30528439411059537521967124),(1068,14765695123),(1069,117659019157544),(1070,544758000001935728682904912005),(1071,117661972627496),(1072,105562780344361),(1074,1008885487811174433),(1075,71335183677961896652873934),(1076,8117526758669642047636),(1078,123709353820313),(1086,479164097754709432659233210419005488365593),(1088,14698586308),(1089,23386847551936137517215063111216996695819413651481),(1091,20804157465),(1093,900803498021822473),(1095,12986944727637813633049),(1096,990910129817165977),(1097,1135045110847455431),(1099,202316515500080),(1100,1031445275377049801),(1101,32644723813294625893433412),(1102,1112492474403037317),(1104,8412674679794329354372),(1111,8302030245798761267240),(1118,262472608100405034161413668908),(1124,7748152847443435870651825453908012),(1129,7748152847443694201630051052929068),(1133,15503728809),(1139,2150175605558518084890695901233196),(1140,139102651064454),(1141,1139548160517644476),(1142,118211795779732),(1143,135255501316192),(1144,262470492295739760873408970758),(1145,4058720585516493119520),(1146,725115278161494038),(1147,9445746393866841890961),(1148,3416421),(1149,3023205),(1150,53332152991769),(1151,15238055566997742870553),(1152,11363577188362316300313),(1153,1387155418501259289),(1154,118210990350505),(1155,26297162171447533185081369),(1157,2251609936497299061378097418289205),(1158,3383607),(1159,2547993),(1160,18858000406),(1161,238708374114582548),(1162,382835107532316694),(1163,10330415389651463372805),(1164,8523386671083783004308),(1166,25636585575),(1167,15034212557),(1169,27716730902),(1171,87),(1172,1135042361598673088),(1173,138003474981012),(1174,8449455563656137965702),(1175,20804182038),(1176,20804460597),(1177,27716730918),(1178,3383679),(1180,77380587534779238151618708),(1181,51682885648406),(1182,712789),(1184,968391031363379333),(1185,101715093749800),(1186,32946955232168386186657838),(1187,8560329705974398599375),(1188,141304223498304),(1189,17247764544),(1190,1153060609405583580),(1192,990909030104211609),(1193,30527775292244086959243305),(1194,139103523479733),(1195,14647097636781151133702),(1196,3137889),(1197,4501469478079372591136),(1200,2548021),(1201,140750978744489),(1202,131406069620886),(1203,3416405),(1204,29319919527918515348176916),(1205,1049444273005002792),(1206,8707894651363880632489),(1208,116561655029832),(1209,3514721),(1210,1603340297994674249),(1211,53332622712849),(1213,1040449725517078678),(1214,101709120864280),(1215,25692699239112873404039188),(1216,1531274456545263635),(1217,29319845709414273399390228),(1218,11363577184513824161817),(1219,1013427028241260745),(1220,101715093651496),(1221,140750978719913),(1222,3468280652822080651284),(1224,2629943),(1225,292761466791313440),(1226,1112492474403037332),(1227,1135034664950169792),(1228,15089819494548301324294),(1229,11363649242107861958661),(1230,1387137825039876101),(1231,3137905),(1232,3023207),(1234,210014103674967),(1235,262470492037476332793191841836),(1236,17181630648),(1237,1153031468118360136),(1238,139100570427539),(1240,135253420605609),(1241,7933005284632488460420),(1242,74357498236005669179801735),(1243,120960709206164),(1244,1139534415615606868),(1245,202317387915335),(1246,27808430166968156451012616),(1248,122406432757876082136391684),(1252,25636429918),(1253,139102516822164),(1254,16980287635),(1255,1040455773166575784),(1256,3416373),(1257,963858841211682832),(1258,139102516822169),(1259,10330505465492771381255),(1260,495447640419729440),(1261,154485746171936),(1262,83573018247301),(1264,74357498236005667501834391),(1265,3383655),(1266,17181925608),(1270,9335083936124767641753),(1271,60479649742880),(1272,60479448416304),(1274,250085952787394322802864758806),(1275,15503630505),(1277,56631157473327),(1278,231460553154661),(1281,11363649242107862130708),(1282,292766964483670048),(1284,24181209932196912868540424),(1285,2398346974700297814048),(1286,2398346974700297781268),(1287,292766964684947476),(1288,9076816019291618558130),(1289,77380587539285588571758798),(1290,138555311251631),(1291,175932665503804),(1293,828750302635261961),(1294,954864831465685016),(1295,20892868616200),(1296,1076480171736342663),(1297,3726512548007251353608),(1298,828755250907390085),(1299,2398292924906894262280),(1300,8560320698775009566884),(1302,963862685744357416),(1303,102770058275970783923052564),(1304,139100905914530),(1305,8043748802220925706402),(1306,175928370536496),(1308,139102651064473),(1309,1052282282542366818660633903170),(1310,3449161),(1311,29319919473868721810046984),(1312,139102650900633),(1313,127557778710681),(1316,67076517937190),(1317,123709488111797),(1318,1040455223410835663),(1319,170428396429350),(1321,65893984345899656381866117),(1323,20805115957),(1324,25636380731),(1325,1139534412930949273),(1326,17181769959),(1327,169328817643556),(1330,9335097462319832735945),(1331,9445746397715535339721),(1332,1139536614907355284),(1333,1139536614907355324),(1337,32039965719555534494482498),(1338,1071983720075436230),(1339,109960827248721),(1340,20804182054),(1341,1108003719121936531),(1342,95668787273862),(1343,74357719601440902301991080),(1346,76472970819349934425776313),(1347,756683907134595081),(1348,1391668916484743209),(1349,10920927384338698674214),(1350,454899300049477673),(1353,8412616123095850721344),(1354,1153060609606721729),(1355,1585320401322975264),(1356,1477234008990973960),(1357,10920801280799883444249),(1360,210014909030494),(1361,14906410421716555046944),(1362,3514697),(1363,127008962560166),(1364,69823804974946434319433862),(1365,1535771458297954312),(1366,31133566403653505653219348),(1367,1441205211434975257),(1368,12544240884268099321929),(1369,76472860107361394892087380),(1370,1787965337157812228),(1371,1531274456545517588),(1376,117111143178387),(1377,1108009218089869510),(1378,12101392913613734617113),(1381,3547447),(1382,315820422585923520503579460870291300950152),(1383,4058770138308480204832),(1384,123622995615119364820508680),(1386,12101501001654193168409),(1387,1387155418031357977),(1389,1026930671908069381),(1390,29319845686892426971840520),(1392,1108009218089869462),(1393,1477234008990990404),(1394,1783483730447679532),(1395,14610298737421724516418),(1396,3481897),(1398,1044962122311327879),(1399,30528956027997586176131104),(1400,127008962543780),(1402,76472970819332340091977876),(1403,77380587498732848476881044),(1404,1031438677367636104),(1405,2531609),(1406,56631359045664),(1407,3481929),(1409,27808430103891370167156756),(1410,1751936540138848260),(1411,33551491928950896100589612),(1413,1481701871268823048),(1414,140754468479157),(1416,1031441426146427028),(1419,1261030437799796743),(1420,9445872500154502881364),(1422,8744801638765309755528),(1423,4058770141607484588068),(1424,170430141210649),(1426,120960574726291),(1427,762648444787428043440544718889),(1428,175926223011881),(1429,1657385140911349777),(1430,1153045214363574432),(1431,1335320),(1434,15504023736),(1435,1139511872942538905),(1436,139104999973052),(1438,126458065182804),(1439,140753999012041),(1441,9076843046387410083975),(1446,56631358988320),(1447,1013430327111630998),(1449,1612349146651205670),(1454,1153060608666992763),(1456,684626311486185496),(1457,15906668685),(1459,954842291477291049),(1460,900799095143538729),(1461,1585320400853245984),(1462,1139534415078768788),(1463,8560221605838372503688),(1466,17181769943),(1467,15571017912),(1468,15503794360),(1470,35736678244360),(1472,27808430103891370167140360),(1474,12986944728737795022865),(1475,1032498819066746063026261762116),(1476,77380587620352029118365877),(1478,1787965337627713540),(1479,196819494412329),(1480,25636380763),(1481,15053020599039849799746),(1482,1139540462862303411),(1484,1657385142790660173),(1485,138003139313814),(1486,1612349146651205673),(1487,3910984495093021786156),(1489,24696938544),(1490,56631358988353),(1491,3023129),(1495,2398346963153747886100),(1497,8412530502476195242009),(1499,53332421550112),(1500,139102516822197),(1501,29319919442325929816432660),(1502,4501501003276764282912),(1503,1153060608130384091),(1504,20803952659),(1505,1531277205727518788),(1507,564564738657337360201624461447),(1508,32039965719555534293139522),(1509,32040039520042628013457474),(1512,25636487265),(1513,7674777890300112208007),(1514,1139527817807634633),(1515,990909030104211589),(1516,196819494412358),(1517,1265571975679049776),(1521,63477776469382826567143025407556960300),(1522,99135643833552435346219033),(1525,1603336999258398788),(1527,1603336998251765833),(1529,3137817),(1530,1108003719927685270),(1531,23690199062),(1532,3579091739247529689110),(1534,120960709206197),(1535,139102516609205),(1536,210014908588079),(1538,7859209291242790887558),(1539,102762089250996396344156183),(1543,170427591024662),(1544,6789217058628868120709),(1545,10330559509787811454981),(1546,6896281739058667973788143892611076),(1547,108211847827261846859669536),(1548,13134568225872584286281),(1549,633901772974222060490687414333),(1550,175934544551968),(1551,25636356155),(1554,14094897793815267631136),(1559,10920927381589449711621),(1560,14508622630536774728974344),(1561,118207567093831),(1562,118203875909655),(1564,7822320286348798533641),(1565,25636487227),(1566,170427658059801),(1567,8560221605838304977032),(1569,121510397911126),(1570,981902380337037398),(1571,6789163015433339715719),(1572,20871856222),(1573,3579082721602243395592),(1574,9335115471767049961634),(1575,495452590638350377),(1576,436896996973215769),(1578,1108007568822427798),(1579,623991905946996022877976330372),(1582,197369249734681),(1584,122060219670551),(1585,70126147096801536703266948),(1587,70126110207819738898301060),(1590,202317522141229),(1592,1387164214594281513),(1593,76472860093845647872565441),(1595,24092491814),(1596,14942340134597927993410),(1597,14610298741271156064322),(1598,19931742246),(1600,1031441426146336915),(1601,74357498236005667501834374),(1605,1044949476249747589),(1606,70126110207823587592184006),(1611,29319919527918515347783700),(1613,1067478469435760772),(1614,6653437517734143567478510691319833),(1615,77379554481079565893968025),(1616,202315508604967),(1617,170431214927919),(1618,421967749342159459622477478531062644752388),(1620,1585320400517718048),(1621,210030746722374),(1624,210013029818447),(1625,9445746393866841956512),(1626,7181320242),(1627,139104731537592),(1633,233653603532848),(1634,7268863942938726662278),(1637,1603411766250586180),(1638,15385071001762416369684),(1639,139104731275448),(1641,135255299793080),(1644,25636429921),(1645,27716804705),(1646,463924094107779104),(1647,4058720595962860273696),(1648,250093207781356229803358027796),(1649,60479649800217),(1651,828750302635262087),(1653,68915560935102388437680260),(1655,756688860038086696),(1657,1108003720128938134),(1658,7859128219301800099880),(1659,130857387728993),(1660,139102650900664),(1661,122060220211335),(1663,1112516666678870180),(1665,210563859578960),(1667,120960574963781),(1668,120960709206212),(1669,1031445275242807497),(1670,1477220814515544081),(1672,12544240884268099248148),(1674,139103724904649),(1675,6510272597),(1677,9224480049372071608498),(1678,139104999973045),(1679,7220787912409933663549492291813412),(1684,120960574963845),(1685,9445872497405590012092),(1686,120960574890117),(1688,10330613566177009647636),(1690,1040455223679312073),(1691,16040706225),(1692,46733606690841),(1693,1139534415212847257),(1697,71335183677961894102401192),(1698,7859069662060277170216),(1699,1013431976714698897),(1701,981897982155882520),(1702,17181761765),(1703,1013429776953188487),(1704,120960977641668),(1705,170431214952489),(1707,238050777505852),(1708,77380587534781988608811208),(1709,1153060608667197633),(1711,20804984885),(1713,1031441426750709908),(1714,8560329699926145007752),(1715,102266997989525),(1716,135253420482713),(1717,436900847075991577),(1718,17181761737),(1724,262470492037476332790507159556),(1727,20804182041),(1728,140751918342297),(1729,139102919499972),(1732,70125113957525223174881425),(1735,175926222913561),(1737,29058572313),(1738,1108007568553951367),(1739,130307430326444),(1741,175926223011865),(1742,1153045214430625945),(1746,1139532215585275928),(1748,1040457421494231173),(1751,13134536697925339783204),(1752,549710364806472495737670254724),(1753,10330568534579856220180),(1754,10330613552982870097937),(1755,139103322169528),(1756,250085952787434856848778534932),(1759,950360688592978068),(1761,990909029500002437),(1762,1153060608667295932),(1763,1612356293946564646),(1766,828750302635278483),(1768,1657381294231330864),(1771,193520556802128),(1772,125908511432888),(1774,1153060609606910177),(1775,163284389371945),(1776,140752857931960),(1777,4058720585516493176864),(1780,463926290513526825),(1783,95668787273879),(1784,9445872502353862172860),(1786,1657368647431487533),(1788,1139534415213011077),(1790,15089914069593136472110),(1791,56631358922800),(1792,8560226109437932413073),(1793,1032498819066746063026261762121),(1796,1112492474403037348),(1798,1035945575865442471),(1800,1441205211434917905),(1801,4706083583113257596556229586518148),(1802,139102516682905),(1803,56631359103001),(1805,17614319690372888063741565640026431525),(1806,1013431426019229760),(1807,1333088032106160145),(1808,115461750888668854173417566),(1809,911155002443649141721078005826),(1811,25636356143),(1812,1139532215182164040),(1813,1139532214645293120),(1814,9335047913926496157736),(1816,138553096519884),(1819,981897982156013608),(1820,14905446628856040955950),(1821,8264952076524132671509),(1822,139103322153144),(1823,1603338098971279396),(1826,202317387800623),(1827,1153060607526346945),(1828,11363649248705133297709),(1829,2150145887743171664255145149112326),(1830,864770299802419233),(1831,762659319474357767117593583620),(1832,9445746397716005118153),(1836,9335097462319832473769),(1837,53332153114649),(1839,9445872502353861918882),(1842,70126110207823037634510980),(1843,77379554481081215631360206),(1844,5192923322689352590770411141234705),(1845,3023169),(1847,486445391383273513),(1848,1139546507760279705),(1849,77682819007702244307476644),(1851,611612505554079163135789801636),(1852,60479716868155),(1853,1400679964164792358),(1854,127007083372697),(1855,196819494387759),(1856,1139534414273249449),(1859,8560320698774204096645),(1860,227056064118825),(1866,70126184003803232857030790),(1868,1112515015532159109),(1869,1139534414541824193),(1870,33551602609415338357899308),(1871,135255299653801),(1875,140750978621593),(1876,1153056759906500777),(1877,1657385142521823249),(1878,175928370536465),(1880,990879888884990013),(1884,463926290513469460),(1886,77380587534781987266461844),(1887,83573018345605),(1894,9076843046387410387110),(1896,981897982156275784),(1897,960734561463297069618152284164),(1898,1153060609606770876),(1899,103910358917173),(1900,56631627259945),(1901,71637304308265030409142420),(1903,810742502202318983),(1904,139104060399804),(1905,981902380739707084),(1907,56631358922793),(1908,56631157497897),(1909,1108010317802823878),(1910,1153060609606852813),(1911,633901773896604304574043013321),(1913,70126147146351579172995236),(1914,20871700574),(1919,42041541452770861791971978035911262355),(1920,65894242622850078675615876),(1923,140753059094681),(1924,68010121075103512023670824),(1925,10330505479785952739345),(1926,6912925749),(1927,8486484173537817460935),(1929,93700311138143062073606197),(1931,1013429776953188485),(1932,304565289076457720656460890156),(1933,1040457421494280327),(1934,1031434828875104389),(1935,6912983081),(1937,8228238769199743402124),(1938,122105418914195276265070624),(1940,1720571877619720230),(1941,76472970796826986741596322),(1942,1842030526073356337),(1944,139104731594977),(1946,8486258930326677561384),(1949,120960574849177),(1953,1040457422299799716),(1956,6490633536406537375360736294912004),(1957,65894242622850079749456006),(1959,53171269989667405922270528087542579232),(1960,8215138491070938470153360337158150),(1961,8449626716386238996644),(1964,9445872500153832186016),(1965,56631359103049),(1966,1153060607929049303),(1968,25636380751),(1969,13023815693936053395461),(1970,130857387729094),(1973,68916667739741308687400985),(1978,170981440938022),(1979,60480052174889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c0358eff0595 0xccc17486070cd2 0xb41a380230c7e 0x15c402283ff0806) (w 0xd4187802919ee 0xbc6a685b91486 0x35343458113059e 0xd1c014853f0226)) (q (w 0x3dc45f402f805a 0xce45880cd01de 0xb4458827d1195 0x138c51a40458052) (w 0x23b41b6806b8a4e 0x4f400d8033053e 0xd4016802f10a2 0x38e2022c0450052))) (q (q (w 0x62c4a986bb03da 0x1f7c0ca814b0202 0xe9402c805f0d32 0x3dc36f80d301b6) (w 0xcc02288bf06ea 0x6c15d81c3053e 0x214409e88e51162 0xd401680290002)) (q (w 0x149c2714033805e 0xa2022c02f0052 0x17e017802d00d6 0x34c06d89c1067d) (w 0x70c07b89530dbe 0x2bba035c0010576 0x17ac03784eb007e 0x47c08e87410032)))) (q (q (q (w 0x3260ca80590296 0x28fc56e85250b69 0x38e437586af0192 0x116c42683210646) (w 0x1141a640c98316 0x5c0c5801b0192 0xa7c0ca88411086 0x20bc14d82950546)) (q (w 0xb4014800100be 0x210a022c02f006a 0x152a02fc84106ea 0xdc437b854d1796) (w 0x3260c5845b06ea 0x2a2a089c5270051 0x5c038801b03e2 0x29dc5c981950d62))) (q (q (w 0x1b6c000854b12ee 0xd3c38e89730e32 0x5c00d4071853e 0x29dc0e18017832a) (w 0x13b4038854b043a 0x228c1be81130a8e 0x1e6c4b98ba30192 0x1c6438d871d0db6)) (q (w 0xa4000818b069e 0xd4017805f053e 0x1aa022c045005a 0x28e4022406b86ea) (w 0x115c70d40458066 0x251430d86190afa 0x1e6c5c8867d183e 0x17ec2fc893511f2))))) (q (q (q (q (w 0x1c5438b871b0ba2 0xa7c000834f13b2 0x19f430d8d1e80e3 0x24d43be8b911ec2) (w 0x280c28c86f50df2 0xaec0e1881d151a 0x3b4075801b00c2 0x3341a380230002)) (q (w 0xa7c0178029008a 0x32845f140c9805a 0x24d43cd876914f2 0x1d1c3a689671596) (w 0x138423b84990ea2 0x1d040878519023e 0x37c075801b00c2 0x210c02f845b01da))) (q (q (w 0x4064884d1082 0xbc1a38023006a 0xb40148045019a 0x38c18b859c80c3) (w 0x114030848101e6 0x229407b88b2808b 0x280c37a890d1262 0x334076801b0576)) (q (w 0xd402280ef10be 0x9f44514061805e 0x3260168029127a 0x19436f84291435) (w 0x6c1818b370376 0xa7c014802f0a7e 0xa7c1ba806b005a 0x32445288c71166)))) (q (q (q (w 0xd4016802910be 0x1840228033005e 0x1e4c31d871280d7 0x6c19085ab0606) (w 0xa7c01080650d4e 0x45442288a508b6 0xcc022806100d6 0xb4014853f0c7e)) (q (w 0xce0178575006a 0x1fbc22d87cd0fc9 0xcc014802d006a 0xd1c4aa830c8067) (w 0xbc2ba8035005a 0xcc31f85bf0ca6 0x860108844808b 0x24640088439012d))) (q (q (w 0x6b42ec86370702 0x14544ea8f3b01de 0x11401985bf0052 0xa429f8d6d0d16) (w 0x116019802d068e 0x38c450584d91d61 0x359421b818b0062 0x50405584c11916)) (q (w 0x18dc1fe813f0276 0xa2c5bc82bb0386 0x101400d89cf076e 0x18fc3ff8851027a) (w 0xbc01a802d0052 0x18602280330b7e 0x4041688961125d 0x22c04c814b0642)))))) (q (q (q (q (q (w 0x140c32e82bb032a 0x1f4c0c9807080cb 0x8442f893d0a3e 0xbc014853f0bfe) (w 0x18fc329830d008a 0xb340168347006a 0x3a72035c0330b7e 0x24f44d284091176)) (q (w 0x2e4400080211dc6 0x2ac0058c668043 0x297c1918021076e 0x2b2c4e887bf1c92) (w 0x52c080892f0e02 0x1142ba802900ca 0x22c3f5802f0576 0x194c186806b032a))) (q (q (w 0xcc2df863f00c2 0xb340168347006a 0x22c09d8acc8043 0x13042818f2280cb) (w 0x18dc6338e370062 0x273c1db80ab0072 0x19401081c310be 0xbc2ba8023032a)) (q (w 0x1ac04587eb008a 0x18fc0308653061a 0xb340168347006a 0x1c2010c0330b7e) (w 0x130428c80238316 0x1d5c4e783b70c6e 0x8400d8e7d0fca 0xb40178033008a)))) (q (q (q (w 0x8631f80350052 0x2524491829f0831 0x12b46b680211766 0x14641458101061e) (w 0x27dc4e786370982 0x152a014c63f076e 0x6445fb854710a6 0xcec01488471076)) (q (w 0x1a0c32982fd0042 0x18c418785bf1ada 0x130428c828b0202 0xedc4fb89cf0c6e) (w 0x2fdc37340298c7e 0x4446718c51005b 0x1542017c0210a3e 0x3b8c2ce865d058e))) (q (q (w 0xcbc5328f1b0c06 0x27dc2b88cf71d0e 0x1a0c01482050b7e 0x64401740339ada) (w 0xcc5d9893d10e2 0x1a0c014885f040a 0xbf46b689f70042 0xa631f85bf0ca6)) (q (w 0xbe2df804b1ec9 0x322a019c0290809 0xcc00d40359e2e 0x16fc0178c8c8067) (w 0x181c14680b0805f 0xa2405840399a6e 0xe429b8def020e 0xbc20f80490122))))) (q (q (q (q (w 0x156401a818d07e2 0x1a2c69a863d0aaa 0xedc14586370982 0x49c0148033139e) (w 0xbf46b689f70042 0x6c31f85bf0ca6 0xbe41786ba8053 0xce00d84bf0051)) (q (w 0x78c48c80fd06d1 0x121431b85bf0c7e 0x118c6a78f4a806b 0xecc005403988d2) (w 0xd41b484cb0a0a 0x120c242803903c6 0x18fc00480330c6e 0xa42df801b13ee))) (q (q (w 0xeec5a183ee8067 0xe60058f00806b 0xe7c3d288fd0ee9 0xbf43458d6c808b) (w 0x145431f85bf0ca6 0x1860c884d48097 0x6c01480330095 0x1961c4885c8097)) (q (w 0x18dc2418a210b59 0x18fc07d84a50956 0x3ec48c406b8b7e 0xdac265406b80d6) (w 0xbf40328b2500d6 0x27dc31f85bf0ca6 0xedc1dd804480d7 0x12c592806500d6)))) (q (q (q (w 0x194c17e80290066 0x27dc010863f0b7e 0x241c46040298036 0x3daa019c847114e) (w 0xdb41c9803311fa 0x3f423b84810956 0x841cf859d17ae 0x12c2022cb2513ee)) (q (w 0x2ecc088851f025e 0x204c2af88510097 0xb746df8c830c96 0x3f401b84770c6e) (w 0x27dc010863f17ae 0x116592859d008a 0x16e446084e50abd 0x28b4088893a80cb))) (q (q (w 0x1204032804b108a 0x16e44fb802108ee 0x12c07d88a08097 0x1962dc8045000a) (w 0x1ae12886ab1a11 0x18ec6754091800a 0x230204cc0fb1142 0x1d4c45840ab924e)) (q (w 0x214408888ff0d6e 0x80c195817702fe 0x18dc1cc841f0b66 0x45407d88a10956) (w 0x27dc01080ab1ed6 0x18fc0228005001e 0x114002806b00ca 0x1634332868a80d7))))))) (q (q (q (q (q (q (w 0x129416d82e11012 0x18fc32982fd14ba 0x128476d40ab8ae2 0xb8457840b18c76) (w 0x2c433a40c98956 0x77412a868b065a 0x18cc31d80c90942 0x15c455382030156)) (q (w 0x194c52e82fd00d6 0x114007863f00ca 0x2cd416c80c8801f 0x33ac17e899680cb) (w 0x454002863b0942 0x1941b680331ed6 0x1141e183c10906 0x27dc23b800f073e))) (q (q (w 0x1ad42d3804b0042 0x1294170838c801f 0xb641578483048a 0x15c413783c100ae) (w 0x2cd40648009164a 0x27a019c5b91072 0x5fc0ce8109005e 0x26d421c81eb0ac6)) (q (w 0xcc10a8f65154e 0x9bc59a8aed05fa 0x8431f85710b72 0x3c00489f7164a) (w 0xbf4141855e805f 0x14fc4fb8021024e 0x3e00d8029001e 0x2f5c07e80371b7d)))) (q (q (q (w 0xbc00780990067 0x3e014801b13ee 0x3c2017c0110add 0x3dac460403785fa) (w 0xbf401b8652808b 0x44403040378c7e 0x84022855f10fe 0x2fd475f88a08097)) (q (w 0x14ec017804b0902 0x3ec28085130422 0x13ac28480370a2a 0x84093863f001e) (w 0x3e014801b13ee 0x157c2568bb310a1 0x12e4fb80378042 0x2a6c05681b1183d))) (q (q (w 0x1b643cb87b71782 0xa7c03680010e02 0x2ca40d8807480af 0x2a9438f89350f3e) (w 0xa7c00087390e5e 0x7c43118a4880c3 0x5ac2bd8659099e 0x2f9456286090bb6)) (q (w 0x23e41ba800100c2 0x13ca032c5f900ae 0x19424c847b17de 0x259c1ba80010bf2) (w 0x462032c05711f2 0x35c06881291596 0x19ec2eb89d90f7e 0x432c847b099e))))) (q (q (q (q (w 0x176c5f2406b80da 0x15c47c800100c2 0x15c4b3806500d6 0x229c4668875053e) (w 0x15e45a88d1108e 0x210442187b51091 0x42ca80571766 0x12b42dc89f70042)) (q (w 0x1e6c0e281ca80c3 0x1c7c4b388f91046 0x1da43b68f6315ba 0x644447845b0ee6) (w 0x20ec420884300be 0x301c1a74065908e 0x1c7c565896705e2 0x26f439c87310c4a))) (q (q (w 0x1ae036837517ca 0x136c09481f10365 0x40417f4099893a 0x30bc03a849b0a32) (w 0x1df43cd8b29052e 0x1c7c56586e1126a 0xdd43a887470e9a 0x7a203ac29f00da)) (q (w 0x1d455884db0132 0xa7c0358453089a 0x2344453887506ea 0x40328bb3116a) (w 0x2122032c4ad0036 0x192035c8cd1766 0x3c014863f00c2 0x27dc2dc84ad00d6)))) (q (q (q (w 0x5aa030c0210036 0x2f9456281f1089a 0x1b8457f81351536 0x43a8874d0d82) (w 0x1d614f806d06ea 0x1af204cc93d1085 0x22dc0c881370af2 0x444036893d10e2)) (q (w 0x26423f809f92e2 0x27dc0108061008a 0x16e400780290036 0xc842878af680c3) (w 0xce4413873f0376 0x126a04cc111019a 0xa5c61780210222 0x1adc35e890d15d2))) (q (q (w 0x157c34180991b66 0x21c445d88b7053e 0x84007806d127a 0x14fc2dc801b13ee) (w 0x3c014897100c2 0x2cb432185668133 0x42449140ab833a 0x15841a785190e2a)) (q (w 0x3b443b7841702fe 0x347433b8633149a 0x1a0c010850f0676 0x22942af829f0ab6) (w 0x10c40b540ad8a7e 0x1e6c1ed81390c2a 0x1c6c0f88a3d066e 0x41a78a270e32)))))) (q (q (q (q (q (w 0x230a064c29f00da 0x5fc06440a18142 0x3b62b085650892 0x11b4017c015005d) (w 0xd3c0bf869d0ad2 0x3b428c853309c6 0x3b429a829f06ea 0x1254080807481db)) (q (w 0xef429a84770986 0x3b42758093149a 0x16542af86830ab6 0x1d61ba80210a7e) (w 0xba049c19d0bed 0x6740498b2d04c6 0xf640b581388127 0x1c640f88a3d066e))) (q (q (w 0x3241a78a27089a 0x3b614f806d0002 0xbb41b186590c4d 0x2f0409b810311e2) (w 0x2b6c486833706c2 0x1c5438c871f03e2 0x289c0768453089a 0xa7c0c180c9069e)) (q (w 0x42ca807511b2 0x8405680a100da 0x1b6c08480fe80eb 0x289c38a8719121a) (w 0x840368001069e 0x60c14f88b71176 0x16e405680750042 0x1f2c34e824a80eb)))) (q (q (q (w 0x24a050c02100da 0x14fc4a582631c3a 0x2a4c43980a1033a 0x26403a887110de) (w 0x16e400d800f0052 0x307433b407580c2 0x1a0c2bd871d0bbe 0x157c27586210d7e)) (q (w 0x23e424e84990632 0x18429f800112ce 0x17c01088411076 0x210c2dc88490052) (w 0x3c00d89f700ea 0x67442787c68133 0x17c010884100c2 0x1d44248029001e))) (q (q (w 0x28600d89f70b72 0x1cc457a80cd0131 0x18429f8d0d0abe 0x3c02f80211082) (w 0x16e403a88490052 0x266050801b13ee 0x1cc422689bb07a5 0x143c04940a18f2e)) (q (w 0x1f1c2af80c98d06 0x1d4030853f0132 0x20ec0c1801b13ee 0x6c4fb80750042) (w 0x3c03a884310b6 0x21ca030c01b13ee 0x396c45140758196 0x1d40224099914a))))) (q (q (q (q (w 0x32c43840758042 0x26403a893d013e 0x3c42f8021040a 0x1d600d89f70052) (w 0x3c03a88390809 0x2b4453407580c2 0x27dc42080211766 0x27e4f084c28133)) (q (w 0x2b60ef839115e1 0x202450a889314fd 0x16746d882c70912 0x18f40048ae1015a) (w 0x15c4576863f13ee 0x198c1278a7e8197 0xb1c1ff88091126 0xc6c2b8859d18ae))) (q (q (w 0xffc27e40ed8c7e 0x3b40ef80ad0b1a 0x18f457680cb0976 0x18fc2b8868b0636) (w 0x1d401b8a5d13ee 0x27dc014800f00c2 0x17e405140378036 0x32e63d8ae7015b)) (q (w 0x8f400c869b147d 0x3b60008105171a 0x8f406883e51781 0x3460c88001045a) (w 0x32c068810101d9 0x64427784ed08b6 0x213441d884300be 0x165403280571766)))) (q (q (q (w 0x12b403580090002 0x26443740578036 0x3c014863f00ae 0x1d425689f70042) (w 0xdc00d8a5d0d06 0x2dac6bc405780c2 0x2f04032cc13162e 0x243419b89730a46)) (q (w 0x1c5438c871d13b2 0x33dc5db8aaf0be2 0x228c4538191053e 0x443788ad1082) (w 0xa7c0f7406b8042 0x1a0c02b806b0042 0x27dc014800f14ba 0x1d603080370036))) (q (q (w 0x33dc0c885f113dd 0x8403a884708b6 0xdc341805700d6 0xa4007806114ba) (w 0xe6a03ac01b13ee 0x20ec67b806d0a9e 0x15c035807510ea 0x18452e80370d06)) (q (w 0xa400d89f70042 0x1094025400f801e 0x112014c2fd166a 0x19443448029124e) (w 0x18fc00782fd166a 0x3e00d89f70042 0x73a014ceeb013d 0x3b8a01bc5b90ae2)))))))) (q (q (q (q (q (q (q (w 0x4401c40458cba 0x25d463d85468073 0x11443be8769047a 0x260c3a68967020a) (w 0x46888b031702 0x1834464404b86ea 0xd3c7b0829b052a 0x64428e8b6b0a9a)) (q (w 0x1edc3b487170002 0x9d413d8de280af 0x1ae2068c9c80c3 0x2a9c1108edf14f9) (w 0x3c166843f0c06 0x120c32e8d1a80eb 0x219c2f38c448133 0x7fa04cc2cb0132))) (q (q (w 0x1c24438409f890a 0x140c28b802e81a3 0x3d84396806a81db 0x1bac54b854b0b42) (w 0x2bfc4b987150f7e 0x2b2c1918325052a 0x264c3828707121a 0xaec0008a79140a)) (q (w 0x1b42035c19108b6 0x275c1a680f18646 0x274435f87151c92 0x3ce3808707121a) (w 0x3b46258427075d 0xcd4393888309d6 0x1b434f80cd0e8a 0x1b5a07bc8b70386)))) (q (q (q (w 0x1c8c42340fd8562 0x245c57d899a81ff 0x21544bf410380c6 0x112c30080a2820f) (w 0x44e63d8ae715ca 0x44c3aa88fb12e9 0x12c08184ef171a 0xc8c5db89150002)) (q (w 0x64406c8a0d064a 0x724083404b8576 0x1c1c35f8134820f 0x2f0408686d48227) (w 0x3540814115925e 0x18407981148207 0x210c46d887100d6 0xb3400180010b2a))) (q (q (w 0xaec08188bb024e 0x27d2079c021001e 0x3da08ac10d03e2 0xaec00085950d0a) (w 0x49c00782cd0006 0xcfc50540f78042 0x22ec2ba80f710e2 0x408a86990386)) (q (w 0x3cc6dc80cf0206 0x614010800f0576 0xb44c940f38042 0x131c0f585190202) (w 0x64408b83cf0982 0x1a1406388710c6e 0x228c2df8d6d076e 0x15d415d863f01e6))))) (q (q (q (q (w 0x3c16680031166 0xe62016c021024e 0x17c448f85370b7e 0xd9433f81590786) (w 0x1b346848d290a32 0x31e004863f0902 0x80411983551dc1 0x34b42ec808d0e1a)) (q (w 0x1ac45240f38a2a 0x21143ea85c101e6 0x31c463829f0546 0xc8456582910f7e) (w 0x165450282ef1326 0x3c16680030576 0x14fc2ba8021024e 0xc32035c515139a))) (q (q (w 0x18fc52e86510b82 0x3c1668021024e 0x2b2c3df80c681e7 0x1ac43980c79afe) (w 0x49c00782cd0006 0x273429f85750042 0x3e464d406b8a2a 0x35b44098d5b1a56)) (q (w 0x3de28a8685066a 0x36e4506806101e1 0x231c43988a5021e 0x12ac68480cd00c3) (w 0xb3400182bb0b2a 0x3c60078021024e 0x2832048c3c30121 0x24403041038646)))) (q (q (q (w 0x23ac31989cb019a 0x167401d80f11936 0xb3400182bb0b2a 0x14fc0078021024e) (w 0x3dc0358515139a 0x1e2c42240618aea 0x12045548873114a 0xc0028d290c6e)) (q (w 0x84093800f059a 0x3540e186d48123 0x1ecc5068a0b020a 0x1b3208ac2bb0002) (w 0xe6408a8873123e 0xc8451880f104e6 0x2442ce80610076 0x3c16680030b2a))) (q (q (w 0x14fc0048021024e 0x1ac0f58515139a 0x384a030c57501ee 0xfc429b8287050a) (w 0xc342ce807f0776 0x1842df8b791a5a 0x84093806b03d6 0x14544e6800f059a)) (q (w 0xb40c2857501ee 0x1444017402d8042 0x2fdc3bc406189fe 0x1ae22d81090a4e) (w 0x23dc55989b90ad1 0x33475e4091834e 0x1b6419089d11406 0x1f4c5b38e1f1446)))))) (q (q (q (q (q (w 0x210c03681c30122 0x1a0c2e088a301e6 0x22d42ad88391a2a 0xb3400182bb1166) (w 0x15d40108127001e 0x15d407b4091805a 0x4566c987be81e3 0x15744e68515018d)) (q (w 0x24407880f30d06 0x840938575005a 0xb62016c00f059a 0x34243d280918182) (w 0xc3403082350b7a 0x15c42dc8b35128e 0x1a0c2ae88cd0902 0xb34010812701e6))) (q (q (w 0x2332060c009001e 0x1a146a68d6d150a 0x30631f80c1199e 0x31e3428d4d01ed) (w 0x33427081011225 0x230c240872911d2 0x49c00782cd0006 0x21dc01080c10322)) (q (w 0x359462240f1818e 0x29943f380751b06 0xb340018f43070e 0x15c40108127001e) (w 0x3de3b08b350b72 0xf14127800d0131 0x362b882150c0e 0x954100809f0ee9)))) (q (q (q (w 0x18fc00686031d9a 0x49c00782cd0006 0x16e42b880090042 0x3607b85bd0ec2) (w 0x1842ce80911a11 0x342408947046a 0x2cd467b830d0b7a 0x31c07885710b72)) (q (w 0xb3401081270182 0x27ba006c009001e 0x22cc23988a308b6 0x49c00782cd0006) (w 0x1a1443880210322 0x22d467b85f11a9a 0x3445b85b91072 0x30e409b4091805a))) (q (q (w 0xc41f886bf015e 0x89411187070b3a 0x84c244810115e2 0x10e42238075154e) (w 0xef44a389650886 0x6443b082350122 0x22d4438830d19ee 0x2cd46a688390d0a)) (q (w 0x22cc45b85710b72 0xb34001802d001a 0x360108127001e 0x236c3428d6d0d8d) (w 0x49c00782cd0006 0xe006848f0042 0x3a016cb930195 0xc6010800d0e12))))) (q (q (q (q (w 0xbcc03ac90f06b5 0x233407f88a68123 0x13ac3a4883e8133 0x11dc26187ed0202) (w 0xef429a88f70c66 0x3d7406c802f149a 0xc840bf876e813f 0x274435f89030266)) (q (w 0x4246bf87010e0e 0x1d46bf40c181b2 0x30404f40758212 0x1a146a680030132) (w 0x34010800f11b6 0x34e44a540038062 0x34010800301e6 0x319a001c031001e))) (q (q (w 0x45c100822513ba 0x123c399863712f6 0x18fc2df8653061a 0x49c2ae83b70d0a) (w 0x3c6b6800d059a 0x26600180310042 0x55c1f684f907dd 0x2642b887e71b52)) (q (w 0x1a142ae830d076e 0xc2df8d6d0ca6 0x18fc006848f0062 0x3c1668021024e) (w 0x105c3ad81e08007 0x155c6a18383006e 0x1a2c46d832f048a 0x16fc001800f059a)))) (q (q (q (w 0x13da006cd4d0ae2 0x39c0d640318592 0x54003800d073a 0x129c6b384f0806f) (w 0x16fc31f86530946 0xc20240998916 0x4c1128d64813f 0x49c186809f0b7e)) (q (w 0x4e00782cd0042 0x4c46d89cf0809 0x5401880370132 0x16fc31f86530006) (w 0x56001855e8027 0x10142418a111a51 0x25c303824f0596 0x273c1dd8367002a))) (q (q (w 0x236c004802f042a 0x18fc001800f059a 0x1a2a009c0130b7e 0x4c6b680318006) (w 0x10e40f18c828027 0xecc3458a7511b6 0xc31f8d6d0026 0xc45f40138b7e)) (q (w 0x3c00a80378e12 0x1efc25940158042 0x2f41b28acb02b2 0x26dc6848d291afe) (w 0x1464007802109b2 0x214204bc63f0982 0x16411287051032 0x14dc1f88d7f03d6))))))) (q (q (q (q (q (q (w 0x25c7188443086e 0xc010800f11ba 0x13044bd85bf0ca6 0x18dc0dc863f076e) (w 0x157c25788ca812f 0x840098015012e 0x360068003001e 0x4e6b688db0061)) (q (w 0x128c2ec86370069 0x18fc04f83810a26 0xa200ac00d0b7e 0x18fc00a83b70a72) (w 0x341ff83fb0b7e 0x3600180270026 0x2fd2009c469005d 0x1c00288370242))) (q (q (w 0x120401081270c7e 0x4040c28912800f 0x334073877109c2 0xc006800f1142) (w 0x3600384810042 0x1a2c30388db037d 0x16e467b8d4d128e 0x1204003800d0ae2)) (q (w 0x14fc001800f059a 0x3c01b8020800f 0x1c046bf4007800e 0xc003855e801b) (w 0xe49380031196 0x1e00d83011355 0x2292007c3010035 0x38f46db88a3127a)))) (q (q (q (w 0x8608a867e802b 0xc2c18087ef0036 0xc45585f3002a 0x8200ac0270a32) (w 0x14643f988c50be6 0x141c6858eee8043 0xc677a8b208053 0x24f401488b90fe2)) (q (w 0x18a431686410042 0x262c753864d0036 0x9c34180150b96 0x9a00ac5190006) (w 0x264409840218d06 0x2ac3e888870053 0x1c45280150576 0x49401340078042))) (q (q (w 0x2294320800710de 0x844d4400792e2 0xc2c49e88a5006b 0x1e45180070fde) (w 0x1904010c0210c99 0x1f440148b20806f 0x15843668643114a 0x157c341850702ba)) (q (w 0xc04183801b10de 0x1c40b80150a7e 0xa471e80268053 0xc2c4364029800e) (w 0x1e00380290fde 0x29c5338e511a95 0x157c341850702ba 0x1c2e580150a7e))))) (q (q (q (q (w 0x29c269864c8053 0x172c01480270d06 0x24142cc4029800e 0x266341815c812f) (w 0x1594084832111e9 0x18a415d850f1672 0x5401386830c9a 0x27e01480070b96)) (q (w 0x9c3418b750e69 0x1c04f87e30b96 0xc047408026813f 0x27e003809f0036) (w 0x2645338e51005d 0x27c2af86830a0e 0x5600380150a7e 0x27e0178d4f02bd))) (q (q (w 0x6c10580d112f9 0x172c3298871012e 0x21d443885990c82 0x2ddc2024097802a) (w 0xc1c4b186850b96 0x24f423c4097812e 0x3052053c0031172 0x15c21389671062)) (q (w 0x4342ef84eb01da 0xc8448a86710ce6 0x22cc463842d01b2 0x1d5c67182bb0322) (w 0x2ae32686290c82 0x2f64fd88bd0145 0x17cc0558b750809 0x262c753801b014e)))) (q (q (q (w 0x17cc05e40a78b96 0x102438a85a0817b 0x31541cf8a33071e 0x2405e85190986) (w 0x27f43dc40c18576 0x175465a867b09be 0x245419181010182 0xaec507810f176e)) (q (w 0x30606c81910be6 0xa6c2f181c7163d 0x30600080c0818f 0x32e7b08b990455) (w 0x1be44f189350f36 0x3462b685f30dea 0x392a078ce7b14f1 0x6ec52f82d50646))) (q (q (w 0xa8c3e0808d0466 0xaec3fd8291052a 0x1efc7b0880a81e7 0x20b207bc5f30f1a) (w 0x3c40f581f901e6 0x31c06087fb01a2 0x19044828d690036 0x24f42f980010b96)) (q (w 0x3ce185827e8183 0x1d5c06c8bc11ea1 0xaec07881f901e6 0x3fe49e85f30002) (w 0x8dc2d88e651c19 0xc840468995113a 0x4c41a682910faa 0x1d5a08bc191155e)))))) (q (q (q (q (q (w 0xc0432981171ce2 0xc07f801b022f 0x1c7c49e85750b96 0xc08b40ff9596) (w 0x1d5a08bc5750b96 0x6c55180f30322 0x231c38f80ff022e 0x1efc06540f3927a)) (q (w 0x344079878d0f42 0x449e80c1118e 0xd1c00a80a70d16 0x29e2b685f3012e) (w 0x10ea060c1f3042d 0x127c2d58e95000a 0x171400184a70c5a 0x2b0a002cc81070e))) (q (q (w 0x14cc71b40cb8c82 0x32cc2b4856508d2 0x28c268857e81e7 0x366c0bc83130dd6) (w 0xa5414d871f0d92 0x149c66c882d0f7e 0x2e7a07fc1910be6 0xa5414d81178622)) (q (w 0x2b2c1a7834d125e 0x20f407f41198e3e 0x1a1441d8101109a 0xc4258683108e) (w 0xc8404040ff90a2 0x2b2c1a6892f05e2 0x2f440c587bf0e3e 0x3fc3f2811d0e82)))) (q (q (q (w 0x1a0c41d88470be6 0xc42588510d0a 0x32aa040c0550202 0x6a07fc7bf0f1a) (w 0x249c422412985fa 0x22bc16c84a2825f 0x299c240853c826b 0x4de3448e37130e)) (q (w 0x67c2b4850710a1 0x214209fc68908c6 0x22bc09b8253177e 0x214209bc689027e) (w 0x26a46c085cd02f6 0x211425b86411496 0x4dc3448003124e 0x1f1c0c08132826f))) (q (q (w 0xbdc061413f91ee 0x38dc28586730cae 0x1efc4818321027e 0x1c1c56589d10d7e) (w 0x4246bf80d90e02 0x19042ad87e504d2 0x1a24428885f1a76 0x212c2f981371086)) (q (w 0x1b3c72741378006 0x278c3b98246827f 0x5062f986b70d82 0xdf40a5c1c90639) (w 0x56627f8bbe82af 0x17cc08ac11517a1 0x211c001884b02bb 0x1a14586801b026e))))) (q (q (q (q (w 0x57e4288a410fca 0x1840bac2d91a11 0xe1c7ad884082f3 0xc4258d83177e) (w 0xe0419a8d2a82f7 0x5ec71b8f5b1082 0x211c001884b00c2 0x217c4228685026e)) (q (w 0x2a820bdc85102be 0x1fb408886570f9e 0xaec3288b3f12fa 0x212c7ad88410a3e) (w 0x1fb2088c8510006 0x444314862d1a16 0x212c7ad884110a2 0x18745de41118006))) (q (q (w 0xd1c28a81108303 0x2c3400d8137108e 0x57c422885f0d0a 0x4460bd83fb10a2) (w 0x4de2f182570af9 0xeaa0afc0f91a89 0x90c7168727084e 0x5ee426813710a2)) (q (w 0x5f41f7804919e9 0x5ec42483870b8a 0x11c2cb81f71cf2 0x6c3df8acb05ea) (w 0x137c4e487770f2a 0x12b41e58923079e 0x40412885190902 0x212c2f9864119e6)))) (q (q (q (w 0x6a023c39f0006 0x17cc1e7804717fa 0xe7c00186411096 0x3ec00d40478902) (w 0x5ee163801a81f7 0x18ec329858719d5 0xcc4a884ab0c5a 0xce00d898910d2)) (q (w 0x6a0c1c2fb0035 0xb34165418d83b6 0x6b6181801a834f 0x6a0d8c2e30035) (w 0xb9400d41b985ce 0x3d607a801a837f 0x6a0e2c2eb0035 0x3a400d40e181c2))) (q (q (w 0x72616f801a81d3 0x6a0e5c2f90035 0xb1400d41cf83aa 0x75e0eb801a83ab) (w 0x7820edc2cd0619 0xcec00d41dd859a 0x78631c801a83bf 0x6a0f1cbb90035)) (q (w 0x2e1c00d41e99712 0x7be662801a83db 0x6a0f8c7250035 0xb3463141ff8e1e) (w 0x80e4a0801a8403 0x6a102c8910035 0x20d400d42119822 0x856602801a8427))))))))) (q (q (q (q (q (q (q (q (w 0x38ea10bce090035 0x296c00d4221859a 0x8964f6801a8447 0x6a115ce770035) (w 0x2ffc00d422d966e 0x8f64d6801a846b 0x6a122cf070035 0xb342c241d183a2)) (q (w 0x95e4aa801a8497 0x6a131ca430035 0x2b0400d42699496 0x9be137801a84f7) (w 0x6a029c2cd00a5 0x24b400d40e581ca 0x4f609e801a84fb 0x6a0f3c2cd03cd))) (q (q (w 0x9e400d428389ce 0xa16347801a84f3 0x6a143ce030035 0x2dc00d42898dc6) (w 0x2c6058801a816f 0x261200dc50d0035 0x7c00e84990c4a 0xa2e00188b8803f)) (q (w 0x1160d580450ce5 0x11202dc10d00b5 0x143c34383350ede 0x17cc4054045833e) (w 0x114202428d8ada 0xa5e4818128808b 0x1ff2157cb0b1531 0xac615d82f3101e)))) (q (q (q (w 0x4a2162c6210b35 0xb1e1838845133a 0x125a158ca4f0561 0x259c3c482c5858a) (w 0x17cc15887010e0a 0x36456b825d058e 0x13ac28a88b3052e 0x7cc0948889118e)) (q (w 0xc4628307108a 0xb5461d832684bb 0x231c56587bf05a6 0x207c72f82730576) (w 0x177c73788c30be6 0xc1c42281290cee 0xc4628685068e 0xaec61e4297866a))) (q (q (w 0x36420588b28563 0x9741588297019a 0xc1c42281f30252 0x9763428003118a) (w 0x33406c85e91165 0x279214bc6850252 0xb1e33b86730b06 0x13ac28a849d1165)) (q (w 0xdb43428335058e 0x230c3808967052e 0x4a415d8297155a 0x23141b68307108a) (w 0x7cc09482b10006 0xc4628307108a 0x1c044e8825c852f 0x7cc0948a79052e))))) (q (q (q (q (w 0xc4628307108a 0x44e08982f284bb 0x232a048c1090121 0x7cc106425d84ba) (w 0xc0a288c4852f 0x1c143c4859b0c36 0x23140f985f314f2 0x272c46542b18006)) (q (w 0x18b406680d91166 0x61420788c0858f 0x207c08489131196 0x103a163c2c704ba) (w 0x232a164c81f04ba 0xac44228ea90d0a 0xb1e163825d1186 0x18b45ea85150fd9))) (q (q (w 0x230432680ab0c52 0x39bc42280150b96 0x229409385f30aea 0x41400e86988157) (w 0x2b5c4898e390272 0xaec06c842d0282 0x2dbc03042cb8322 0x3d4c25181a5044e)) (q (w 0x18b431585c5070e 0xb2c37e80f6834b 0xaec2168e390e56 0x64406c8913021a) (w 0x7dc14a89928597 0x259c012849c859b 0x19cc275805713a2 0x244c190810d020a)))) (q (q (q (w 0x69445980d9085a 0x231c32686550c52 0x82c46185c50576 0x3d8c5b540578322) (w 0x2f42918c790b6a 0x38e41918dfd0d32 0x10b4082810d021e 0x2f648a8bb701b2)) (q (w 0x232c00a80571181 0x1c146a94057914a 0x171402b88450136 0x253202bc8a51186) (w 0xb2c459864d0a2a 0x7dc00a85cb1182 0x2ac07888450bbe 0x229402b856d1db2))) (q (q (w 0x232c2f98889118e 0xdc438f85a080af 0x116c30881610f42 0x2f2419181628157) (w 0x146c05585e1128a 0x64422d80a30a46 0x2f0461d8ca48157 0x143c0b887010f6e)) (q (w 0x12c1ba81571182 0xaec44488c701b2 0x12e07881f70ada 0x696151845f13e1) (w 0x8242b087d50a32 0x2ac28a88c11ab2 0x3c40fb804b1166 0x231c2ba856d018e)))))) (q (q (q (q (q (w 0x232c2f983cb1112 0x112468189c88097 0x17cc2b285690a32 0x2ac0bf8a0e8157) (w 0x171c326894d0bbe 0x38f4066832103b6 0x141c0938a6914d6 0x2ae46188731196)) (q (w 0x278c3a785f50dd9 0xc8448186f50df6 0x186c30e86590ce6 0xf72104c0d90cae) (w 0x7424e849903fa 0x2b5c11f8025194a 0x1bf44b38a3d1782 0x1ee40f981f91596))) (q (q (w 0x247410687bf0f6e 0x143c72f82730412 0x2ac45980d9021e 0x207c463804b1186) (w 0x232c2f982bb1112 0x230434188c110e6 0xdcc157401d9196 0x32944d380d500c6)) (q (w 0x243449a8bc11876 0x28c28d85230576 0x2052025c5f308b6 0x223c30880ab9bfa) (w 0x1c543b38795069a 0x28c14d85230096 0x17cc0c882cd1bc6 0x1532025c2bb08b6)))) (q (q (q (w 0x148c051834d0156 0x184414a818b0146 0x1c543b387950ebe 0x2ae22d8889118e) (w 0x231c36883231415 0x23040a482d483fb 0x6ec0fe85f317a2 0x7ac0808043045e)) (q (w 0x243415d8a79125e 0x10e044820b126a 0x22640f840f1195 0x1a1c3b781ab005d) (w 0x7cc63b8b9c8293 0x82649e88c483fb 0x358a009c4630025 0x13410a826f0c6e))) (q (q (w 0x85613d83e907e6 0x131a11fc481130d 0x2e40908ae1076a 0x2d3c00840b982e6) (w 0xd9408f83b90992 0x370c0718b2f0946 0x4611f8481024e 0x4407386410171)) (q (w 0x14244db823f0902 0x2e629386c48023 0x5340a880df0e85 0x27444b38a2e81c7) (w 0xd3449781168243 0x45a0b9c71f1596 0x96435b890d181e 0x3345d78d310d26))))) (q (q (q (q (w 0xba08bc191118e 0x128c21a863714ca 0xe1c44083f307de 0x230c068899a847f) (w 0x3544658515047e 0x231c11b830b0fe6 0xc46282911112 0xf2c15d80151182)) (q (w 0x52a068c5cb1166 0x129c461836d0ada 0x35424280e71ac6 0x23c03f87f30eea) (w 0xc462801901a2 0x230a00cc8b30576 0x6ec6528b111c92 0x283c16880cd01aa))) (q (q (w 0x222446385f31876 0x1ecc0828a0503ee 0x243400188c50576 0x1c5c4e88715126a) (w 0x19a446540d1869a 0xe1c62181e681cf 0xaaa0a5c8b30b8a 0x19342c586690842)) (q (w 0x358c255862d0c6e 0x3ec45983870b8a 0xc243f942379166 0x39c251423f84ba) (w 0x33fc2c986370c9a 0x22cc1c385c51452 0x220420a83d081cf 0x194c11383f307de)))) (q (q (q (w 0x39c45983870296 0xfbc203858a8297 0x128c113863707e6 0x39c0a581e71aa2) (w 0x8dc45983870ca6 0x52e34188ca81cf 0x232a0f3c29f1ba1 0x31c2113c3211b8a)) (q (w 0x39bc2ef82271512 0xc46288450296 0x33411842279186 0xa8c37e87d505a6) (w 0xdd460c86a90f02 0x8de2ef8ddc8463 0xd2437e80430fa9 0x1e043bb82910546))) (q (q (w 0x8dc60c86a90462 0x17cc07880c703ee 0x32dc459862906ea 0xaec465886d0d06) (w 0x49c11380290616 0xa600188c51186 0x24d448e8c3b1e31 0xa5414d844d08a6)) (q (w 0x306435481610eee 0x10e2f9856d06ea 0x7f2111c2231195 0xc46282b90be6) (w 0x230c1118845050a 0x222014c029035a 0xa4044c873047e 0x187c63b8dc68053))))))) (q (q (q (q (q (q (w 0x7cc2f981fd841a 0x88e00188c5041b 0x89e53c85f31ee9 0x1952118c2231089) (w 0x8c418585c70296 0x62c2f640298052 0xc4628889118e 0x8c601488c10297)) (q (w 0x229405382251185 0x230400188c50462 0x622112c48f0052 0x6ec0eb88c30a4e) (w 0x89414487d5045a 0xc2c01488c11112 0x17cc66d80aa8313 0xc46280291182))) (q (q (w 0x295c12540ab8312 0xc841488acb0cea 0x2f44020882d0f7e 0x29c4618e591d32) (w 0x23c314862b0be6 0x2ac45285cb1ad2 0xc2c00188c509d6 0x62401488c1091e)) (q (w 0xa445658f12814f 0x17cc5e8882d0f7e 0x231445285cb011e 0xa4460830b0006) (w 0x230405381890296 0x29e46588730052 0x2ae15181931bc5 0x5cc0ca810101c5)))) (q (q (q (w 0x336402087bf064a 0x7dc05587d50316 0xa446088c7044e 0xc462830b0be6) (w 0x29c4598873046a 0x230a055c8cb0616 0x22942e583c904fe 0x232c05388b30156)) (q (w 0x29e1858003118a 0x3372055c5f51c45 0x1df471f40e38316 0x15144ac8bd08297) (w 0x62629385f302e7 0x17cc22d830513e1 0x22941858003118a 0xa446085271d4e))) (q (q (w 0x29e46580a70d0a 0x21cc70889330e29 0x7cc01488c1032e 0xc46280a7108a) (w 0xa4460852713a6 0x29c15888448053 0x77c13881be844b 0xae463e80c08463)) (q (w 0x6b411682310376 0x21140f988cb044a 0x29e0538003118a 0x21cc014827103e1) (w 0x17cc7bb4029814e 0x89401488ca814f 0x30613881528053 0xfca0f8c0ef1ac5))))) (q (q (q (q (w 0x320424f83870b8a 0x105c2f742258012 0xe1c7a9896d03a6 0x120e9c2250c6e) (w 0x74c240800901de 0x2e21a800a83a7 0x70431181a10f5d 0x68616b82d3037a)) (q (w 0xfbc20b84350071 0x18dc1c385c912da 0x3204004849f0906 0x29940054039844a) (w 0x171431b83ef0402 0x89424f838703a6 0xe464084830012 0x2c07a80048017))) (q (q (w 0x1600484810072 0x7c2005c46517a5 0x33ec1f74005800a 0x2fcc09940398772) (w 0x2e03c800a8267 0x118430c8ba71b69 0x3a42ce40798542 0x2142074c17d0406)) (q (w 0x11745c2417d8d0e 0x57e0af872883a7 0x22641c3800b1c59 0xc7c4168849105e) (w 0x4442380470be6 0x44441d80031096 0x19040af8d950a32 0x116c051400b8902)))) (q (q (q (w 0x2c420818b008f 0x1464001884b0be6 0x1204320815f1b2a 0x4d20f8c1111076) (w 0x7c4423855b0b4a 0x4d60af86410902 0x131c08f806b0fc9 0xc7c798839f108e)) (q (w 0x212c09a88490b9a 0x57c6ca85190006 0x2c42084810c82 0x3d4019400b90a2) (w 0xe8c5438a088067 0x4c71b884108ce 0x2642b08449100a 0x42c001884b0d06))) (q (q (w 0x5fc428800b108a 0x2640cc87e48133 0x3d634188508133 0x26628480990aca) (w 0xc4258f0d0065 0x2c42288510a2a 0xcc70b87e48067 0x2c42280031096)) (q (w 0x26604c8033908e 0xc442380130429 0x146c187e51c2e 0x212c40185c5070e) (w 0x146400588450006 0xf9c05740318132 0x27647988445105e 0x2d8c1338e370be6)))))) (q (q (q (q (q (w 0x34ac20d86291b2e 0x76c0e485530cee 0x4c2b4817f0286 0x1a0c283881102b2) (w 0x20ec001884b1c7a 0xc404c85190222 0xc79a40318066 0xc442080990a32)) (q (w 0x2e428800b108a 0xc60ce882f1b1d 0x184a019c9351391 0xc9414d82d104be) (w 0x11e0c880468133 0xa6c30982610695 0x1e446fe80168217 0xd2430785490532))) (q (q (w 0x211c75687c7146a 0x21342ef86770d06 0x210c49e88450aea 0xc8408588510016) (w 0xe0c2668e36826b 0x38041f98f4f0762 0x21042e2808b04c6 0x213422b845b089e)) (q (w 0x15a20a1c449107a 0x50c42386830346 0x184c224882f0692 0x211442881350c22) (w 0x4d60058843127a 0x211a0a1c6830125 0xd2c41781431aae 0x211442887e5026a)))) (q (q (q (w 0x1c7c0058843127a 0x6440848118826b 0x50c3e3415f909a 0x9040fb81350262) (w 0x1eec3cd87bd12e6 0x1efc38f85f3108a 0x2144088883b1392 0x50e0058843127a)) (q (w 0x4d40a1815f108d 0x1e6c4b9824103ee 0x27243df87bb0f7a 0x4d6088883b0be6) (w 0x187c190890103bd 0x3c2a0a1c6791c42 0xc425415f81b2 0x149c4234135826a))) (q (q (w 0x32c2e183c68347 0x3c242b040cb8c82 0x214420486830ab6 0x1f1c12d852b134e) (w 0x213459586170c22 0x20ec4238519107a 0xc8450b41c98222 0x195c34186730aca)) (q (w 0x20ec2f9867b10a2 0x24d43d0871f0222 0x11246a341f18f2a 0x7c459581c90f8e) (w 0x211c088883b0a62 0x17cc09a85190a4e 0x38da0e4c0031096 0x351c23684670196))))) (q (q (q (q (w 0x44441d8b2b0f8e 0xf2c61d87bb0f36 0x14640d1884b0be6 0x7c43c78e448403) (w 0x15d441e81111076 0xc42581350a32 0x149c42384530476 0x8040e485310a56)) (q (w 0x185a101c1350006 0x20ec0f88215852a 0x149c42382030222 0x14642f982010392) (w 0x726001884b026a 0x13042b080c31e1d 0x1c9c40540c38c66 0x30ec33d82430c36))) (q (q (w 0x300413a8dc683e3 0x131404084c08403 0x146431b80818c82 0x7244208b3f026a) (w 0x146404042038c82 0x7244208b3f026a 0x27c0d142258c82 0x146401c8cfb0706)) (q (w 0x3c740158ef28073 0x2c7204fc38b0b8a 0x27c2c78a330056 0xe41b4838b0b16) (w 0x80c1128489090e 0x200c0e488410b8a 0x211201cc1350a32 0xe609a80390a5e)))) (q (q (q (w 0x32a04fcba71655 0x2142065c0030806 0x68e01c81358a1e 0x24d40018cd91095) (w 0x13ac22d8dd70ece 0xe442081a3108e 0x80e76b883a8393 0x64427585270afd)) (q (w 0xc42585f30072 0x21e0438f1c844b 0x21c3a0864114f5 0x10dc57c40878392) (w 0x724043807d03ca 0x21e2e2826280fb 0x145c0768a3300f9 0x345c42288510a06))) (q (q (w 0xe400588431006 0xe611287e50392 0x1f636089670079 0xe40e4c1111075) (w 0x17143208f308073 0xe40d1884683cb 0x66407a80f28073 0xd0c63340f5826a)) (q (w 0x68e01c800b14f6 0x19ca101c1110405 0x87c0d18b9b0c96 0x33bc07583b9023e) (w 0xe45b1820302ee 0x3d442388510c82 0x2f641cf83ce82ef 0x146455087b90f0e)))))))) (q (q (q (q (w 0x19dc31986570102 0x190401c88490cea 0x3b5c001884b0be6 0x44441d81770347) (w 0x5de07a884710a2 0x5de0bb898904f1 0xc425882f1bfd 0x80e0cb81951076)) (q (w 0x5de07a884702ee 0x80e07a8203108d 0x11ac5298bc70e81 0x29ec6ff8291105e) (w 0x3b428185170762 0xc42886411096 0x3d442380390016 0x3d60e4820302ee))) (q (q (w 0xd3409b8c3b0651 0x1c7c3ca87bb0e22 0x278c3c480d91726 0x91c26b854d0f1a) (w 0x15b40a085f30a3a 0x269a0a0c8f912ce 0x146c2918b99026e 0x27243cd80dd1876)) (q (w 0x1db438f89e3126a 0x20f442687730ece 0x17cc01c88490ada 0x150410a89a681bb) (w 0x239c2a541778a46 0x4dc61d81771c4e 0x278c3c487950f76 0x14745b582470282)))) (q (q (q (w 0x20f442688f901ba 0x21242b6800b1086 0x91a09bc5f30072 0x17cc09b87690f0a) (w 0x2134001884b0ada 0x12b401c8849107a 0x1f9400588430796 0x1f940c281c901ea)) (q (w 0x5f4079413781ea 0x4dc423819f026a 0x1c5428c8032826b 0x3cc00980310ac2) (w 0xc341855b1096 0x4d441d80f50fca 0x4dc42388510a1e 0x10ac0e9806e8063))) (q (q (w 0x255c3488ae70d5a 0x13bc1e9803f01a6 0xce22d8bc31532 0xfe3b488f901b9) (w 0x19dc33a86330101 0x223c2a584eb0a32 0x17cc0b085df007e 0x116c428819103be)) (w 0x15b4088883b00be 0x98c3f288491096 0x210401c80030b9a 0x1fc00b0062))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,231),(2,125908377215129),(3,123708481282120),(4,163),(5,14295564328),(6,27917721625),(7,12416524340),(8,123709488275657),(9,123709689569481),(10,15100878920),(11,968358042255499316),(12,4340933358160490778701526425018373),(13,1139545961225789492),(14,529896369053945931889505640473),(15,841892317138354110433968857093),(16,16510681313),(17,454916894987132969),(18,419244493120719170118102331269154959671302),(19,2064609),(20,14362550358),(22,1010278759624158794879385223200),(23,14631420108),(24,118210990243880),(25,17678402926232893136671521364754879495775855252870236614074372),(26,15101255864),(27,15571099863),(28,15369306152),(30,56497869158019043824780075127055523860),(31,968366285371375656),(32,53330676514869),(33,267427088820346116532016267329),(34,123709421158593),(35,4058720597061902278681),(37,262474421747352844340560306201),(39,328800157871292433),(40,126457260597391),(41,4706083587042561631185704712175669),(43,633889981445880711748100988953),(45,1261030437329993735),(47,7822320299544079278120),(48,139103053717710),(50,3925312288806579684725954546577597605576122386),(53,6510157849),(56,3726679203734593282080),(57,12101424440460393521157),(58,382846104058011673),(59,139103657795686),(60,3984933591626784342033),(62,71952923299134391126134912976240713748),(64,9482626371215580004392),(65,1044947826981871749),(67,1031442525657964596),(68,123709420126272),(72,25692367130163902350147609),(73,1153045214430683281),(75,954873633263124544),(76,111232539094326985852600365),(77,15680777423667662954537),(78,15385039467770273890324),(79,1265571973330116625),(80,1873556823916224580),(81,495449291633590304),(83,6912647209),(84,15089819494550180372486),(85,61151749163790112305832806646544932930),(86,436900846270799904),(88,71637304380335269904613428),(90,7221379674953011108132994792587316),(91,968380035106021428),(92,56631627620390),(93,109958075646019),(94,144296839352527840610899354925821809917977),(95,66498963705999737239019660),(96,828750302635163700),(97,42540387359063845367267926364443566280),(98,29319845686869884097708052),(99,4058747622507420229677),(100,139103322169489),(101,123709756727496),(104,4340963078389888611104577558937625),(112,84122639949876),(113,463924094107779137),(114,10000318516),(115,74357498226991871377981524),(116,8449577176790337634356),(118,16980353230),(120,495452590638014502),(123,130576016259440653695107144),(125,14295408692),(126,19931766809),(127,28991873094),(129,2398342471100670410772),(131,30528513198035832360042501),(133,1657500592115294253),(135,35737685041172),(136,12953387048),(137,1844845557902167146504),(138,60479649521689),(139,529883372879979098198807617558),(140,1950116917130035222),(141,6913040425),(144,15384998935372755279892),(145,896299346357444709),(146,139104731275433),(148,12953526324),(149,89462023455653181838778389),(151,14362673192),(152,175926222725137),(153,1724896251146846228),(158,16912687156),(159,1000348642720429238414924259332),(161,7748643116132403840877671530274841),(162,8188125225),(163,272377942061635888737165819929),(164,76472860116370242340880544),(165,1914086473259843620),(170,1139528917520589001),(171,30528992889942942473682949),(172,1153060608130375893),(173,463926290513469462),(174,56631358824473),(175,84627943648315083336130577),(176,4058770140507771895876),(177,3579082721601908080665),(178,7674638250120938897544),(179,1108003719927685143),(181,2069018730951779147328130038013958),(183,9298127404180440547481),(184,8458398706495535794414775813185561),(185,495449291633688656),(186,8449599697538193727694),(188,9335083945472898539726),(189,12013690932),(192,4058720597063177494560),(193,106115288473652),(195,70427788251393435224178740),(196,56631359144016),(198,95118829854772),(208,59489200056007330630532099527917338630),(209,5132034003921268252162774752731176),(210,495447640956739601),(211,102266595065909),(212,841831266642862133021270769670),(213,1153045214430617760),(214,12416393268),(215,13208332681418627137543),(216,846777896962129972),(217,2693440830086247030806),(218,14942245541958624911366),(219,3800484179034778181657),(220,828760198978109492),(223,846777896961998900),(226,846777896022474804),(229,106115288604724),(230,10773348923201055662084),(231,92919806599220),(232,9334881259297323515956),(234,12550823988),(235,125905424130100),(236,2048763558749591421295304664162357),(237,864792844556238901),(238,774711505958502453),(239,16980090932),(240,1022420481855488052),(241,139102516822068),(242,1139536614907371721),(243,13577267562343062577193),(244,77380587620352029118365748),(246,1032498819066385770107799896116),(247,7268863942936511954996),(248,63477898173746689206588640033191084076),(250,2150190453584585897409895756611588),(253,10847144907794660253702),(254,7382818854),(255,140751918014516),(256,14094924821460748214319),(258,990910129816936500),(259,126455112851590),(260,126458199326805),(262,843817),(263,846774596749393972),(264,6789122479187865673780),(265,140754468642868),(267,1112492474402897972),(268,15681344921750932439087),(271,7933005276386017091719),(272,8264825944947502260245),(273,14362001449),(275,6912647206),(277,611612505554079163135789662260),(278,1139511871801598004),(282,139102516609076),(286,139100570148916),(287,117660697698390),(288,6912983078),(290,140753058865204),(294,463924093771915289),(296,122060220833990),(297,1031448024424554697),(298,102266259734690),(299,139103523479604),(305,127557778481204),(308,123709488111668),(309,123324010841229073163264048),(312,10268876852),(318,8449455563653923258420),(320,633901772789642016570379354272),(321,16911859736),(323,1032498819066385770107799937076),(325,14227914836),(326,108210888596571662492221512),(329,1783483730447704105),(331,67077592113193),(334,64987179291709345937670289),(345,9335079445721561866440),(346,105564995911824),(347,15034212566),(352,1720571877149884486),(353,12953559092),(354,886467830881747137868582928404),(355,7896075713257123782681),(356,9335065928873888366617),(358,463906499102892064),(372,9335160511064878801074),(399,56631627595846),(408,53331213426729),(411,3449113),(416,1573055),(418,1564845),(427,9445800424966601416864),(428,9445602263833814376481),(429,84627943648308485461057558),(432,32039670540121858879045636),(450,29319919527918515213860884),(455,27716804678),(459,1445715958424936465),(468,1261048029516038151),(470,7464199112991943486774798014808080),(479,122602459537478),(487,9076766473646993424437),(497,120960709206169),(506,191321466445908),(507,8191322759755786788996),(508,15053020595190753755202),(514,16913187028),(519,1139534413736378530),(525,1153060606586691772),(533,1477232909882040388),(535,14942250052158476574726),(537,14295408774),(542,5132024103121147955450897218740386),(544,117112082866309),(554,14363033684),(567,3800484189479333339161),(568,1008921229187940551),(570,1008928926104912016),(582,24092983318),(602,27716730963),(604,89468406614598127376973832),(609,122060220711062),(662,1481734860644581396),(685,139103322202327),(687,2064480),(697,15436906723),(699,123159664394325),(708,29318849418574715706064916),(712,1130533264211607716),(718,9798992004),(720,6490633545776819385620021253677088),(721,1950141653927010324),(730,123314344747336099095494722),(747,12544240880419607224340),(750,4990005140187388196255666880643097),(754,911157118063788429125494358060),(757,990895282383364229),(762,1612345298024783945),(770,16040902862),(773,135255500726324),(778,1657385141381111849),(791,1013419877589385268),(832,623991905946996016830192525476),(838,680079281082277896),(840,1769950938648330244),(842,88516390723609),(844,1823994134176776196),(846,105562780213273),(848,53332488495121),(849,29319845686869884097691656),(850,3579091728801498431520),(853,8412724226537056411780),(857,423365854911217686),(864,3547417),(865,633893310309017318998100025368),(869,1135030265829654712),(870,999920077985456290),(873,3252519),(878,19931766822),(882,14499618272979467206722),(894,3547445),(897,959382182840967301),(900,53332018634777),(901,14942340130748496445506),(911,3547457),(912,9445872504553489522901),(913,3726625148993387438105),(916,139102651064468),(917,3318087),(922,117661972824128),(923,123708816695429),(925,238051180060713),(926,3318109),(933,3449173),(935,3514709),(938,202317320953929),(939,117661972496408),(940,139101979844801),(943,1657385142522028080),(951,9445872500153832145056),(957,3449189),(958,3481957),(961,905324690909896837),(964,3481959),(967,32946918338680239438708780),(973,3481969),(977,1860053722890649650),(979,60480052568105),(980,1032519373351505834276999733268),(985,292766964483620886),(993,70126147164364328548991125),(996,138550880567320),(1008,197370525311070),(1024,122060220833942),(1030,8412152194057900466201),(1031,170427859460137),(1038,3726535069304258691113),(1040,2941237),(1042,139104731275417),(1044,1035946125218201747),(1046,60479649620016),(1049,1008889885857685537),(1068,14765695123),(1072,105562780344361),(1074,1008885487811174433),(1086,479164097754709432659233210419005488365593),(1093,900803498021822473),(1095,12986944727637813633049),(1099,202316515500080),(1100,1031445275377049801),(1101,32644723813294625893433412),(1129,7748152847443694201630051052929068),(1140,139102651064454),(1141,1139548160517644476),(1143,135255501316192),(1145,4058720585516493119520),(1147,9445746393866841890961),(1148,3416421),(1153,1387155418501259289),(1157,2251609936497299061378097418289205),(1158,3383607),(1160,18858000406),(1166,25636585575),(1167,15034212557),(1171,87),(1172,1135042361598673088),(1173,138003474981012),(1175,20804182038),(1178,3383679),(1180,77380587534779238151618708),(1182,712789),(1185,101715093749800),(1186,32946955232168386186657838),(1188,141304223498304),(1189,17247764544),(1193,30527775292244086959243305),(1195,14647097636781151133702),(1197,4501469478079372591136),(1203,3416405),(1204,29319919527918515348176916),(1205,1049444273005002792),(1209,3514721),(1214,101709120864280),(1216,1531274456545263635),(1217,29319845709414273399390228),(1218,11363577184513824161817),(1220,101715093651496),(1222,3468280652822080651284),(1225,292761466791313440),(1228,15089819494548301324294),(1231,3137905),(1232,3023207),(1235,262470492037476332793191841836),(1236,17181630648),(1240,135253420605609),(1241,7933005284632488460420),(1243,120960709206164),(1252,25636429918),(1253,139102516822164),(1254,16980287635),(1256,3416373),(1260,495447640419729440),(1261,154485746171936),(1265,3383655),(1272,60479448416304),(1281,11363649242107862130708),(1289,77380587539285588571758798),(1294,954864831465685016),(1295,20892868616200),(1298,828755250907390085),(1305,8043748802220925706402),(1306,175928370536496),(1308,139102651064473),(1309,1052282282542366818660633903170),(1310,3449161),(1312,139102650900633),(1319,170428396429350),(1324,25636380731),(1337,32039965719555534494482498),(1340,20804182054),(1350,454899300049477673),(1353,8412616123095850721344),(1354,1153060609606721729),(1355,1585320401322975264),(1357,10920801280799883444249),(1360,210014909030494),(1361,14906410421716555046944),(1365,1535771458297954312),(1367,1441205211434975257),(1368,12544240884268099321929),(1370,1787965337157812228),(1371,1531274456545517588),(1381,3547447),(1383,4058770138308480204832),(1384,123622995615119364820508680),(1386,12101501001654193168409),(1390,29319845686892426971840520),(1393,1477234008990990404),(1394,1783483730447679532),(1395,14610298737421724516418),(1406,56631359045664),(1410,1751936540138848260),(1411,33551491928950896100589612),(1420,9445872500154502881364),(1427,762648444787428043440544718889),(1429,1657385140911349777),(1438,126458065182804),(1439,140753999012041),(1446,56631358988320),(1449,1612349146651205670),(1454,1153060608666992763),(1456,684626311486185496),(1457,15906668685),(1459,954842291477291049),(1460,900799095143538729),(1461,1585320400853245984),(1462,1139534415078768788),(1466,17181769943),(1467,15571017912),(1470,35736678244360),(1478,1787965337627713540),(1479,196819494412329),(1480,25636380763),(1482,1139540462862303411),(1484,1657385142790660173),(1486,1612349146651205673),(1487,3910984495093021786156),(1490,56631358988353),(1499,53332421550112),(1501,29319919442325929816432660),(1503,1153060608130384091),(1504,20803952659),(1508,32039965719555534293139522),(1512,25636487265),(1514,1139527817807634633),(1516,196819494412358),(1517,1265571975679049776),(1525,1603336999258398788),(1530,1108003719927685270),(1532,3579091739247529689110),(1546,6896281739058667973788143892611076),(1547,108211847827261846859669536),(1548,13134568225872584286281),(1549,633901772974222060490687414333),(1551,25636356155),(1554,14094897793815267631136),(1560,14508622630536774728974344),(1561,118207567093831),(1562,118203875909655),(1565,25636487227),(1567,8560221605838304977032),(1571,6789163015433339715719),(1572,20871856222),(1573,3579082721602243395592),(1574,9335115471767049961634),(1575,495452590638350377),(1578,1108007568822427798),(1582,197369249734681),(1584,122060219670551),(1590,202317522141229),(1593,76472860093845647872565441),(1596,14942340134597927993410),(1597,14610298741271156064322),(1611,29319919527918515347783700),(1615,77379554481079565893968025),(1616,202315508604967),(1617,170431214927919),(1620,1585320400517718048),(1624,210013029818447),(1625,9445746393866841956512),(1627,139104731537592),(1633,233653603532848),(1637,1603411766250586180),(1638,15385071001762416369684),(1639,139104731275448),(1641,135255299793080),(1644,25636429921),(1647,4058720595962860273696),(1648,250093207781356229803358027796),(1651,828750302635262087),(1657,1108003720128938134),(1660,139102650900664),(1663,1112516666678870180),(1665,210563859578960),(1667,120960574963781),(1668,120960709206212),(1672,12544240884268099248148),(1685,9445872497405590012092),(1692,46733606690841),(1693,1139534415212847257),(1705,170431214952489),(1709,1153060608667197633),(1711,20804984885),(1717,436900847075991577),(1727,20804182041),(1729,139102919499972),(1732,70125113957525223174881425),(1737,29058572313),(1739,130307430326444),(1742,1153045214430625945),(1746,1139532215585275928),(1751,13134536697925339783204),(1755,139103322169528),(1763,1612356293946564646),(1766,828750302635278483),(1772,125908511432888),(1775,163284389371945),(1776,140752857931960),(1777,4058720585516493176864),(1780,463926290513526825),(1784,9445872502353862172860),(1786,1657368647431487533),(1788,1139534415213011077),(1790,15089914069593136472110),(1800,1441205211434917905),(1802,139102516682905),(1803,56631359103001),(1808,115461750888668854173417566),(1812,1139532215182164040),(1813,1139532214645293120),(1820,14905446628856040955950),(1827,1153060607526346945),(1830,864770299802419233),(1837,53332153114649),(1843,77379554481081215631360206),(1844,5192923322689352590770411141234705),(1845,3023169),(1847,486445391383273513),(1849,77682819007702244307476644),(1852,60479716868155),(1855,196819494387759),(1860,227056064118825),(1869,1139534414541824193),(1870,33551602609415338357899308),(1871,135255299653801),(1877,1657385142521823249),(1878,175928370536465),(1884,463926290513469460),(1897,960734561463297069618152284164),(1898,1153060609606770876),(1907,56631358922793),(1908,56631157497897),(1910,1153060609606852813),(1932,304565289076457720656460890156),(1935,6912983081),(1938,122105418914195276265070624),(1940,1720571877619720230),(1941,76472970796826986741596322),(1942,1842030526073356337),(1944,139104731594977),(1956,6490633536406537375360736294912004),(1964,9445872500153832186016),(1965,56631359103049),(1966,1153060607929049303),(1968,25636380751),(1969,13023815693936053395461),(1979,60480052174889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c037cf3110a1 0xc2e68641007e 0x1ba01fc0310072 0xe400185cd0c82) (w 0x13ac0d1406f8062 0x34e088883b10a2 0x2044d384771cf1 0x76428c85230a36)) (q (w 0x213411381f701a6 0x44441d80c7107a 0x17cc0b085e10bbe 0x212c2b6800b1086) (w 0xe4424845b0006 0x1bc42386410c9a 0x210400185cd007e 0x2124005803100be))) (q (q (w 0x332c33a400b8072 0x4ba018c6570c36 0x123c022400b8016 0xfe05387f88073) (w 0x32ca02fc0a5051d 0x1a1c74d8c73033e 0x6aa040c04500df 0x2962838687033e)) (q (w 0x94c50940d38102 0x5640098e6681bb 0x34c06e85070d0e 0x1be040806f0d0e) (w 0x112040c7a90019 0x31842cf40459a76 0x1b5c48689e305e6 0x14d45b085f30436)))) (q (q (q (w 0x222c00187f903e6 0x25f4037868711ee 0xaec1a387571b6e 0x1160528045014a) (w 0x34e0228927058d 0x7cc5b380fd1535 0x7cc47b82bb0122 0x2da436e821a8123)) (q (w 0x2c44581f30122 0x1bc343830711ee 0x36dc0228127014a 0x1d4005409181a6) (w 0x23144558db7060e 0x24f4022806f0006 0x24605280910516 0xb22069c9351875))) (q (q (w 0x1c8c00583071b6e 0xc1c20740dd927a 0x206c145815b0016 0x42404880a501ba) (w 0x11bc45540dd808a 0xc45180071082 0x1bc04880dd000f 0x34aa022c045014a)) (q (w 0xcd434385070836 0x244723802e8123 0x1732048c0450d0e 0x49432683531be2) (w 0x1a1c00186411b6e 0x156c0178f590a16 0x116022806f0d0e 0x24402284550072))))) (q (q (q (q (w 0x1141348454808b 0x114343821280df 0x67c0a4404580de 0x1be3438f5d066a) (w 0x11401c80918a1e 0x2962f981a48073 0x1d3206ec7e117b1 0x3ce68883750296)) (q (w 0x17cc4f189351e51 0x6840fa81ae81eb 0x188c15e82bf0382 0x2c1207ec2d305ae) (w 0x1b5a088c105021a 0x4b4246412581ea 0x371c1a784b9025f 0x3d414b87150dae))) (q (q (w 0xc462829f0be6 0x4d610580290fe6 0x23140f985270481 0x207c20788c10006) (w 0x325a09bc00b047e 0x7cc09a41418302 0x2314005813710e6 0x3c32841358006)) (q (w 0x75c10b4137826a 0x3c09b81df03d2 0x340c33d4137826a 0x42c469867e8293) (w 0x1e6c38a87bf1732 0xbc4382890d1596 0x9cc0eb82b91186 0x45c0e881c5037e)))) (q (q (q (w 0x23142f98889118e 0x1a0c460800f0006 0x21cc01487f3026a 0x1fcc08481370d0a) (w 0x1fca08bc1df0052 0x23142f98029022a 0x230409bc1170006 0x15c462414b8072)) (q (w 0x15e01487f30006 0x3ab41488d890fa9 0x7c20acc191069e 0x3d844f187a10132) (w 0x1c5c38f893513a2 0x89c0f581590e2a 0xb3445285f3118e 0x22942e581910576))) (q (q (w 0x4d400a88c1022e 0x52c43980290fe6 0x2f204cc003118a 0x2f60c882bb059a) (w 0x4641a780191719 0x1cac07b81eb0e3e 0x38e42b680f115ca 0x3444618323064a)) (q (w 0x231c05e88b301ce 0x22942e585f31112 0x23040c882bb059a 0x231401487f3002a) (w 0x15c04c86470006 0x4d408b814b10e6 0x45c09b801c802b 0x540a580290fe6)))))) (q (q (q (q (q (w 0x2a00ac003118a 0x60c05b40198472 0x15e0eb800a803b 0x6fa00ec01d0051) (w 0x5ec0dc40998c76 0x1dec05a40b781c2 0x11d41f540b58e96 0x131a068c4bd123e)) (q (w 0x47c0a7804d0132 0x38607a87948133 0x2a073c635037d 0x249c00e40f19d3e) (w 0x1ee03d800a803b 0x87c2ce811d1b99 0x47441440f78f06 0x47c62341178006))) (q (q (w 0x464512859c8233 0xf2c08b8ee90016 0xc4718309003a 0xa4520855f0a4e) (w 0x313c0054119927a 0x22c46ec809711ba 0xc241a385270232 0x238c2f9855f091e)) (q (w 0xc49e80291482 0xc240b74119832e 0x4d65208119117e 0x4de00e8ee90015) (w 0x1c0c02981eb0171 0x26c42e5808f0c5a 0x237428f801d026e 0xa47ad88b1000a)))) (q (q (q (w 0xc242af800311c6 0x3854002c135080a 0x2c9c74486f480a7 0x209445b800b0c52) (w 0x3d6c4518de1012e 0xc2400e83470a3e 0xa2c34281350052 0x14c0028045116a)) (q (w 0x312449740058232 0x14e0c58832808b 0x5c2047c18b10c9 0x2421e409786ea) (w 0x4d61af816a8233 0x80209bc0db02ad 0x44159414b84ee 0x5660c8858882af))) (q (q (w 0x30a00fc0d7003d 0xc2c00540c38c52 0x2a0b5c65501af 0xa9c005416f855a) (w 0x5de2e3800a82e3 0x2a0bdc5cb0015 0xc1c005417d8b92 0x60e0e5800a8303)) (q (w 0x2a0cbc2a90015 0x214005408d811a 0x1fe03f800a810b 0x2a0cfc1cf0015) (w 0x3c00541a18452 0x68e117800a801f 0x81a005c2330015 0x82c0ee41a58416))))) (q (q (q (q (w 0x6be10582b48357 0x76a0dcc20b0b99 0x34415b41bf8416 0x163c13681aa81a3) (w 0x35c32941c18b16 0x7040e5c6410393 0x260434c41c184c6 0x276c56841b5836a)) (q (w 0x74600188de839f 0x74e32e83351da9 0x21e20ebc5271ad5 0x76600187f9000a) (w 0x2b940dd895705a9 0xc8c0f581f90016 0x328c53c82910536 0x2b2c37e8a35069a))) (q (q (w 0x76e15d818b0e3e 0x77628c839f0581 0x194432681b901ad 0x5dc0e541e98006) (w 0x7c607c83f68397 0x7d61dc804919e5 0x8060bd800f0ca5 0x80e0bd81810ca5)) (q (w 0x24d44e48c33071d 0x20041cf83be840f 0xbd2105c64119e6 0x3c0f9809b0e0a) (w 0x2a04dccd30b8a 0xa440f5817b0376 0xd3c53c8d53130a 0xaec38f8acb0dfa)))) (q (q (q (w 0x84e10387148017 0x70c10e82070dad 0x5a44db4215853e 0x2ce05980af02ca) (w 0x33ca02ac055079d 0x86a024c049009a 0x1e3a026c29f024a 0x2dc2ce412588a6)) (q (w 0x2de03d80850342 0x1ee03d80850b39 0x216133826d0031 0xfe20b2c7551159) (w 0x124c01941699e5a 0x68612c8df48067 0x32a210dc07711c5 0xa8c755421d889e))) (q (q (w 0x8961bd8bea843f 0x1792060c1990181 0x87443e4229960e 0x7843e1421d96d6) (w 0xb0c072827c845f 0x21dc00e87f68463 0x17542e8867a8467 0x40e15e8102846f)) (q (w 0x11e29185f9008d 0x2b211cc0bb1129 0x39ac10f40ad8a46 0x113c0b4421f9d5a) (w 0x1c6a11dc0a313b2 0x15042d081691986 0x242c11d423f8a46 0xca11dc103131a))))))) (q (q (q (q (q (q (w 0x1c744b38a3d12e6 0xce06d87170e32 0x5a44d385fb1bc5 0x1d544cf823681b7) (w 0x40c08780da8483 0x644000804701b7 0xcc06d404781b2 0x13b4056870b1546)) (q (w 0x40c5845b09de 0x90427684ef008e 0x11e63682288067 0x2e344e88967003d) (w 0x2a8c0ac81cf0e2e 0x16d43858ae702d2 0x36408184ef09da 0x8fc11d401f8322))) (q (q (w 0x2b627784ed0206 0x177c37e89350285 0x152c56787730ece 0x36e2f98523089e) (w 0x13b400f85230475 0x7e0c880d909de 0x1efc3ee808d0015 0x7444568237043e)) (q (w 0x644000801f0ba2 0x40e0bd81c8803f 0x31c2b68e7915c9 0x2b4454849112ae) (w 0x17cc0e581f703f2 0xc45587ef044e 0x255c054802c818f 0x89c2f981f9015a)))) (q (q (q (w 0x5ec32980d70ff2 0xc27784ed018e 0x40c3fd402d8c82 0x62c01640a9915a) (w 0x7c00086410152 0xdf4083401f8066 0x112c2fe80a2805b 0x309460b40338a46)) (q (w 0x2a63b9878d0f7e 0x2a8a046c08d0f81 0x13d4054873d0e3e 0x19644ad40a99792) (w 0x2a622d80a90a36 0x2a42088527159d 0x228c22d88851176 0x62c0018b3d0516))) (q (q (w 0x30fc01740a9803e 0x1fc2056c0091466 0x194c06b80c7822a 0xc59e80a902f6) (w 0x2ca00fc01f0c82 0x14423887c10522 0x247c1e780a513e2 0x1fe43f785f308b6)) (q (w 0x146424080030a7e 0x33ca028c6410092 0x152c1cf87730b46 0x22aa052c45b0d4a) (w 0xc05280a982ba 0x1441b685190c82 0x28e402881911472 0x9241278f2a80a3))))) (q (q (q (q (w 0x10dc01782e9034e 0x5ec1dc857307e2 0x12402881551132 0x26dc4748859019a) (w 0xc00f86cd1a12 0x7e00484eb0c82 0x24a2059c1090f65 0x292083c64102f6)) (q (w 0x1f2436540a58322 0x33408388b1014a 0x34244db851906da 0x190429f84eb0d9a) (w 0x193a052c009068e 0xaec059410782ee 0x238c5d288b08167 0x1ffa087c01f0006))) (q (q (w 0x5ec345816b017a 0x227c47288e3021e 0x14fc1a380a5117e 0x1fe200fc003003e) (w 0xcf40d540a581de 0x43e19888aa81df 0x1c20a1c003003e 0x235c00180a50322)) (q (w 0x1b344db88990a32 0x3a72052c0090006 0x10441683250646 0x13b4277889511be) (w 0xa7c0a180a50516 0x296001801f09d6 0x7e0528ee7003d 0x26a203bc077119d)))) (q (q (q (w 0x14c4ec40a5837e 0x1464341829f0be6 0x29c03b40a5814a 0x55c46641438006) (w 0x1fd479280b282ab 0x5dc798805311a2 0x82a059c5190c82 0x2cc0aa85f300aa)) (q (w 0x120436689b70866 0x2400180770c82 0x2cf41cb813080ab 0x3cc43e9817b1146) (w 0x22d43f886831632 0x156320800300aa 0x35c1f18db71169 0xfd439e814300aa))) (q (q (w 0x7c2af801f09d6 0x27e04f815e80ab 0x2ce4868d5f040d 0x31320accd390fe9) (w 0x1f5c0d1819702de 0x1e546d78b2b0376 0x89c05981eb0eee 0x45c03d80430bbe)) (q (w 0x15b40bd85f3114e 0x72c06b88cd0ca6 0x234444681590286 0x15400180770c82) (w 0x50e00484eb003e 0x5666db8347037d 0x104c3b780ef0b21 0x7a439b85e71dda)))))) (q (q (q (q (q (w 0x367464f8013005e 0x36dc32081590332 0x1f62009c6830ab6 0x27e3fb88a9013e) (w 0x123c00380970019 0x2cc3ca400d8d06 0x343e087ef1656 0x5dc0bd85f3013e)) (q (w 0x3cc4049801301ae 0x1dc0a18db70d06 0x1904001801f09d6 0x3ac2ce400d80aa) (w 0x342af4055823e 0x187448e400d803e 0x25e1e586aa803f 0x21d443887090fd1))) (q (q (w 0x1fa40ae8878813f 0x3be00180eb90ea 0x235a099c1331541 0x4ce27581330102) (w 0x1fe43fb8b611bd1 0x404057817f0266 0x2fd41a2826706ae 0x2d8c6cb8437088a)) (q (w 0x74c32b8583005e 0x2a543ac818116ea 0x3bc66786851ab6 0x23a428c80cd0092) (w 0x12043668d09136e 0x1904001800d09d6 0x6145dd40498012 0x2cf408a40af8a4e)))) (q (q (q (w 0x3be02487090006 0x24e2083c181020d 0x2fe33b8b63017e 0x2fc0cd80810fb1) (w 0x19cc32f8bbf00f2 0x36419a86770bbe 0x17cc0a440798d0a 0x1fe405381068103)) (q (w 0x1fe205fc6850006 0x41e3fb80031cde 0x41c099c1811351 0xcd433b85df017e) (w 0x1a1432084eb01de 0x2fe0068049013e 0x1adc4e889e301f9 0x2cfa077c1bd0d72))) (q (q (w 0x1d445340fd8c82 0x1fd445a868501fa 0x1d475c88cc80eb 0x22d41108003119e) (w 0xcd434a828080eb 0x22d403a81810012 0x27c34280bf0fea 0x12600684eb0092)) (q (w 0x1ffc001815d11c5 0x126024855f0092 0x1ef436089730439 0x30ec02340758f7e) (w 0x278c49a879b0432 0x17cc37a86f9121a 0x14cc29a8174808f 0x1ce1bb8072813f))))) (q (q (q (q (w 0x2fe02486890265 0x4244388375009d 0x5ec3e5815710de 0x3cc4049817712d6) (w 0x190429f855f1296 0x12405f87e909d6 0x1bc013404f801a 0x4e2037c04909d6)) (q (w 0x19bc06c85df17b6 0x17cc36680c310e2 0x242ad800310f2 0x30c419080ee817f) (w 0x179c06c86770272 0x14d404f802f10e2 0x21bc0dc845f017e 0xc43c886b10f6))) (q (q (w 0x19c3208f310ab6 0x21dc06c8e6880cf 0x19c00881e510e2 0x24c3e588610d3a) (w 0x1fa429f855f1296 0x124006804f00de 0x149c774401189d6 0x53408e807a8093)) (q (w 0x44006894302a6 0x13c02a8150809f 0x1ec22d8afd02fe 0x194c0bd811710de) (w 0x49c0ec864101ae 0x44002800d10ea 0x49c02481d8809f 0x1443a804f00ab)))) (q (q (q (w 0xd2027c00d0022 0x13c053803581ae 0x34008812703b2 0x259c60a8ed2801b) (w 0x148c08681110dfa 0x3143b987691ec6 0x4606c854d0146 0x1da42fc836f00f9)) (q (w 0x2a5c00889830ee6 0x12d43b3401181b2 0x3d22027c9690a8a 0x4e41d4810500c6) (w 0x1c7c22d8191018a 0x18e44787730d82 0x27444b38ab71405 0x2b5461a854480cf))) (q (q (w 0x1ae4398876906b6 0x14b4039406f88b6 0x2412a407386ee 0x2fe0048a3280fb) (w 0xfda061c0090501 0x2436640ef8012 0x41e004829c820b 0x7c2086c0091365)) (q (w 0x7c24b40098012 0x1ae435b8967126a 0x4464108a02803f 0x1ea099c52702e5) (w 0x1ee0a8814d01be 0x62c06fc52717f1 0x6145a641438202 0x28ea0a6c8a30293)))))))) (q (q (q (q (q (q (q (w 0xdbc3b685230a36 0x11c09f415186ea 0x11e28d82bb18f2 0x86409fcc3b0759) (w 0x2b2c4f189350f36 0x12743a887470e9a 0x13c0c7804706de 0x21ec43582bb0022)) (q (w 0x1cc00188790be6 0xa92008c0d908b6 0x2d4c30b86f31942 0x17844f1879b18f2) (w 0xf42d08cb0808f 0x2ac3fc403d892e 0x8dc310847b007a 0x278c49a879b092e))) (q (q (w 0x1db438f86c112ce 0xdbc3b987690ece 0x116c11c89830a9a 0x116c06c819119c2) (w 0x5040a88982807b 0x17cc055c45b152e 0x54600188e28283 0x24d455a8a590525)) (q (w 0x337c6258767074e 0x33c22d806d152e 0x22e4057818501aa 0xc59e88bb110a) (w 0x1272057c7f11146 0x29c46741539556 0x604031887082b3 0x2612031c8bb110a)))) (q (q (q (w 0x68431286cf039a 0x4843cd8497036a 0x1db402e86fd12ce 0xdd41bb87730ed2) (w 0x260c54b86a306ba 0x774400412188b6 0x4044f1893519e6 0x190454b80c50ece)) (q (w 0xa920aec18508b6 0x1bc466f8c6d0296 0x1e6c44f86910be6 0x17403489e3126a) (w 0x153456e87670eda 0x354067845b030a 0x57406684a706da 0x333c45f848102a2))) (q (q (w 0x1761a386410302 0x19040c08ccf02a1 0x61406c814080d3 0x3402e8069113e) (w 0x1ffc3208181199e 0x1763208181199e 0x33400480510945 0x12044e5851511d2)) (q (w 0x1a60bb864c80a3 0xf445c805102a1 0x2b8a028c00310f2 0x2fd41cf80611a0e) (w 0x1dac0808a3d19e6 0x120422d8a97018a 0x3c40068063030a 0x12c43840638c82))))) (q (q (q (q (w 0x33e0008729018b 0x2062e785d50101 0x2407c80970945 0x120429f87290a2a) (w 0x2444280c48013 0x2622d808100c6 0x20400480cd019d 0x174006805108b6)) (q (w 0x4840c880108013 0x1d32008c0d90aea 0x5840e38747008e 0x15b40798d11070a) (w 0x50443b8a93031e 0x116c2f980bb007a 0x204004801101b2 0x174028800308b6))) (q (q (w 0x12c43f4009801a 0x2422d80810176 0x2602e800d00a2 0x116c02e80e30fd1) (w 0x3400180090ff2 0x4606687288013 0x116c32081850bb9 0x244402d403d8902)) (q (w 0xdbc57381a9171a 0x54c291851b12ce 0xaec027806f00e6 0x116c03688df1172) (w 0x17cc0a340478002 0x44c08084c3073e 0x12e03682bb03e6 0x14642a28e890ecd)))) (q (q (q (w 0xc22d80470096 0xf601e80af01b2 0xf400180490ff1 0x2a2004c00d0012) (w 0x604667403d8006 0x2401e87ee808f 0xe7c6c980fe8013 0x3cc446785f3079e)) (q (w 0x1204320800302ee 0xf3c091820a807b 0x12e2f984810c82 0xf40ab88cd119e) (w 0x5dc0ab403d8006 0x1fd2027c6411e62 0x9201ec04f007a 0x1d1c24e849708fa))) (q (q (w 0x7c05983a90dea 0x233c45a82bb0442 0x5dc0348f311292 0x9632080030aea) (w 0x1e8a028c00300ed 0xd8419085df16ba 0x240c2fa82251832 0x1bf44f1877d0752)) (q (w 0x1d443a3874d0d82 0x3642b6849d005a 0x21c443d88771526 0x1f6202ec2bb1292) (w 0x3442031c8cd0192 0x306a037c8b50442 0xb4c68887d3033a 0x36458c87d280e7)))))) (q (q (q (q (q (w 0x1bc065868300e6 0x1bd43a3813100c6 0x17415d80b30e2a 0xf40128051008e) (w 0x143c36140258c82 0x2cc3ca8b2b0f82 0x1fa406586830be6 0x3401287f90fea)) (q (w 0x2432080470006 0xf62848104804b 0x9601280090abd 0x22a2027c04f1161) (w 0x22c47988177000e 0x229c3f78641009e 0x5e2003c009004a 0x7cc390811302ce))) (q (q (w 0x1904342864d0576 0x4400188cf0902 0x1a340528800804b 0x233c0128875053e) (w 0x27c07740258006 0x945b68df90a0e 0x96036855f0902 0x14d404f8505005d)) (q (w 0x24012402f807a 0x1a3410a4025800e 0x233c466894b053e 0x1934477806d0006) (w 0x2432080250372 0x1fd2012c003000e 0x55c2af402f805e 0x943fa80cb005e)))) (q (q (q (w 0x1e3416240258012 0xbe39d81f30ea2 0x233c45a85f30442 0x2440df403d8006) (w 0xf43208cb7009f 0x340048007004a 0x22c2012c0090abe 0x38a4009403d8122)) (q (w 0x24453803d10de 0x944588025000e 0x6540a1807a800f 0xc0ec86a10fb6) (w 0x62422d80d7024e 0x26003800d08b6 0x187421583a101b9 0x7e42f08ab106c2))) (q (q (w 0x4dc021872f0e8e 0x15b415d80b3044e 0x235451c88b506ea 0x23444678875119a) (w 0x14001800d0012 0x2600381cb0002 0x22009ccb7004d 0x10ba004c007006a)) (q (w 0x62c551831f089e 0x1c540fc852701c6 0x229c25680b3044e 0x35c32088b1196e) (w 0x22a4002886f115a 0x2400188ab0396 0x152004c007001a 0x9600181590662))))) (q (q (q (q (w 0x21e42f98f7710f1 0x86a01ac0050006 0x24053803d8006 0x156109834e80a3) (w 0x1c00480510049 0xc05388aa800f 0x3aa003c009000e 0x263208003008e)) (q (w 0x96320820310fd 0x19045ba82030d15 0x24012404782f6 0x240bd80368013) (w 0x2fc21b82508013 0x22646c180610232 0x962408bd5070e 0xfc4080844901bd))) (q (q (w 0x2734086807f19e6 0x1904240844111d2 0x1c2445c403782f6 0xc3fc8191006e) (w 0xde00680070012 0x12c01281150fed 0x2c3df40518be6 0x4e405e8059046e)) (q (w 0x40c880d9003e 0x118404681da8017 0x1fec66c80e30f7e 0x40bd80c70016) (w 0x5ec00680510be6 0x1c0048037000e 0x12c01281548017 0x7c69c88b4803f)))) (q (q (q (w 0xc00587f5119e 0x11c003800902f6 0x5ec3208021000e 0x25146664009800e) (w 0x1c0446b83150cb2 0x1acc02285f90bf6 0x4546bf8109167e 0x21e43428527030a)) (q (w 0x2e00082bb0006 0x6fa00fc1111739 0x86329864d0d0a 0x190400880490015) (w 0x3b42138c148017 0x1bec03c805b0e9e 0x19c501802d0d72 0x237c43c88b911ae))) (q (q (w 0x22da008c2bb0006 0xaec2f9801f005e 0x2cf43d340118022 0x4406c88b71172) (w 0xc01085c50016 0xaec00f400b8c82 0xc02488e28023 0xc006803f0016)) (q (w 0x42005c009000e 0x70c6ef815b0256 0x233c46681f30be6 0x2cfc328804f0fea) (w 0xc005855f1296 0x2e00480070c82 0x1e6c4a2826b0b01 0x148c28d8dfd11f2))))))) (q (q (q (q (q (q (w 0x20744a987170e36 0x2abc0e18a8d00e2 0x237c3fc88d70322 0x415d829f014e) (w 0x29c00988ce8023 0x6fc6ec80110006 0x241a386410006 0x40a004c00b000e)) (q (w 0x4601a800b8c82 0x2b2009c107098d 0x20c2f5816d09ba 0x47c09d859d012a) (w 0x19040ca8013023a 0xe0c04181c08027 0x4c31b8487015a 0x4e04585c51bb2))) (q (q (w 0x10242618c55017d 0x152408089a70a32 0x203c4978b911ec2 0x1c74486893512e6) (w 0x64c70884610e2a 0xc9419180130fb6 0xf446780410642 0x44000800311be)) (q (w 0x2c05386410016 0x3600680070012 0xf446785270045 0x235c00180110016) (w 0x3400580a70006 0x582003c0070012 0x2f245398411081a 0x1fc400288708013)))) (q (q (q (w 0x3601487f28017 0x249c008c0151195 0x144374007800e 0x24f400640138fde) (w 0x8610d88ce803f 0x1c09e85150409 0x79c0f980e08047 0x1c0ef88ea804b)) (q (w 0x262402b822c805b 0x249c014402f800e 0x5c403e40238046 0x1c00780f0806b) (w 0x22c40368b7c806f 0x238c320803703e6 0xf601187ff0006 0x9c01e868b01f9))) (q (q (w 0x7d41f7403d90fe 0xe1c07483b90b8a 0x61a01fc0070c82 0x12040948b770586) (w 0xf601e8007007e 0x23ca01fc641006d 0x12040f140418be6 0x12aa01ec007007a)) (q (w 0x77c4e5802d0162 0x24ac003851501f6 0xb6003851501f6 0x157c0018e1711c5) (w 0x8c3ff803d0022 0x7842c64023805a 0xf6003822c805b 0xb2022c0070505))))) (q (q (q (q (w 0x15c00c8265010a 0x17cc0fd402d800e 0x30ec5278c7b0da6 0x9642778b9f183e) (w 0xb401a4047800e 0x6c403f81d50032 0x5f402b82c30462 0x2bf200cc0070306)) (q (w 0x8442ce402d830a 0x1c138819519ce 0x12611781c4806b 0x3c7c02b8e73042d) (w 0x182c008862b0a3e 0x1c2e28245010e 0x22cc02081ca8097 0x228c011828b1eb6))) (q (q (w 0x62c011828b0096 0x28743f8800b0506 0x152005c0070046 0x3c04d829f0202) (w 0xc0438dd90ff2 0x122020c0070c82 0x77c024c0070046 0xa0c02b800f02ee)) (q (w 0x7cc07a404b800e 0xd3c38a810f009f 0xc020804b053e 0x106005893d001a) (w 0x24f4006808700a5 0x104005853f000e 0x14fc00b808e8097 0x5dc0244017800e)))) (q (q (q (w 0x1260038057001e 0x1fe43f781df004a 0xa0c49e800d002e 0x12c020800b0006) (w 0x21c39a4017800e 0x96003801d0046 0x4c22d8afd03b1 0x3932020c017004a)) (q (w 0x6b400e8117006a 0x94020801f000e 0x7a00ec0170016 0x7e00381291bb2) (w 0x1fa400f8b4d0025 0x13ac099402583b2 0x1a1419a85f30186 0x1fa409481d90506))) (q (q (w 0x4c22d817f000e 0x7401287e9003e 0x264a005c00b002e 0x7cc14f81450c3e) (w 0x644011828b0027 0x5e0038dd9001e 0x376400781910025 0x3d84032401d800e)) (q (w 0x24d419b89731782 0x1c5438c871d121a 0xa7c0c8834f176e 0x5c00e81d1003f) (w 0x5e0038dd9001e 0x5c0118e171165 0x4200ec0010016 0x2c00b801d1cb6)))))) (q (q (q (q (q (w 0x24f4008401d8002 0x22e472d88c4804b 0x40118017003a 0x1a2a00bc00b0006) (w 0xd1c29f801d83be 0x8ac3278035800e 0x15c00781770092 0x4c0038023002e)) (q (w 0x1a2020c00b0322 0x943208049006a 0x7c00180231172 0x5c02081d11172) (w 0x2c00180010046 0x641618048802f 0x9344594019800e 0x4a4011828b1bb2))) (q (q (w 0xa2c0a680070032 0x6601188710046 0x5c00c8dd90049 0x7e003800f0016) (w 0x7600382c30039 0x8ac03480490a7e 0x3c011817700ae 0x2f4200fc01f000e)) (q (w 0x21ec01ac18500ea 0x640128dd90252 0x822020c0070be6 0x10443c81291bb2) (w 0x10600380190006 0x174c0b289a10b35 0x640f985f3006a 0x1ac45540198082)))) (q (q (q (w 0xc0208019006b 0x5c0058001003e 0x5e003818c8017 0x4a200cc0070361) (w 0x1c0e2401f800e 0x12e00381d48083 0x7b2028c00703bd 0x1c5cf4053800e)) (q (w 0x166003880c80ab 0x7ba02dc007041d 0x1c0ff405d800e 0x18e003821680c3) (w 0x8f2032c0070455 0x1c12b4067800e 0x1ae003826280d3 0x18ba037c00704d1))) (q (q (w 0x1c11a4071800e 0x1d6003828680e7 0x6b200dc0070035 0x1c1384077800e) (w 0x1ee00380e480f3 0x3a03fc007010d 0x1c02b400f800e 0x20e00380b480af)) (q (w 0x262042c00701cd 0x1c0cf4087800e 0x23600380b68117 0x26a047c0070181) (w 0x1c1004091800e 0x1e0038232812b 0x229a04bc0771b6d 0x49203fc00b00fe))))) (q (q (q (q (w 0x184c32c810b112e 0x51438a87950c2a 0xa7c02785f31e3e 0x13c00188ce809f) (w 0x15d4000807f0133 0x1443a8045005e 0x3762002c00b0fea 0xbe00588a7001e)) (q (w 0xbc1e580510091 0x244096804c805f 0x190446781f30026 0x14017800b0006) (w 0x12404c88a68093 0x235401780010aea 0x171400d40498016 0x12443a88d50c82))) (q (q (w 0xd640d9401b8016 0x7cc0368109143e 0xc4a5801f119e 0x21d419a801b114e) (w 0x2c46a802f0092 0x8c45a8577000a 0x3c6db40058016 0xbe03887ee8037)) (q (w 0xba024c0970ff1 0x42ba804f03ca 0xbe022803f000a 0x12401780970fd1) (w 0xbe00280450072 0x514026812f1b8d 0x840f985f30026 0x4e017803f0016)))) (q (q (q (w 0x287c34e8e2b0125 0x7940f9886f00da 0x157c01c88790d06 0xfc005802f0026) (w 0x21e2005c003000a 0x1a0c340401380de 0x19543158cff00c6 0x228c0be800f006e)) (q (w 0x1401280570046 0x83414540058016 0x2c00280250046 0x3c0328036800b) (w 0xf2c011805702ee 0x249c1114005800a 0x102002c00b000a 0x2e03d859d0116))) (q (q (w 0x2842f981350bad 0x23e40b0889b0e9e 0x19d401885df0efe 0xdd430e861b0cae) (w 0x4400789a88047 0x3c03980258d16 0xc63208094805f 0xde3208079010d)) (q (w 0x2c01b802d0fed 0xc46b806700a2 0x3c01888a908b6 0x2743db402d800a) (w 0x106066803f8376 0x195c0428019123a 0x5a2024c675172a 0x1ee43af8c3b1722))))))))) (q (q (q (q (q (w 0x369404184270f32 0x177c2f0804909d6 0xdd422d85f302c2 0x1443f887fb0fde) (w 0xd32026c56d0002 0x2b2c3dd834f008e 0xa343c687890e3e 0x13bc06d86e50e4e)) (q (w 0x17cc0fe81f709d6 0x22b40eb8191176e 0x134000803b1146 0x144033800b006e) (w 0x54018802f005a 0x22023c00f004a 0x122004c5f30ada 0x13ac00480430bbe))) (q (q (w 0x15406987668013 0x146c0048163152e 0x378c04080a30536 0x7dc023845b0066) (w 0x64400085f303fa 0x19c0058037009a 0xc4017802d00a2 0x260078025002a)) (q (w 0xc00480350ff1 0x144033800b006e 0x9400a8031001e 0x19ec01f80188013) (w 0x2ac2758023172a 0xcc5db83f91332 0x17842ef85f308b6 0x15b422d85f302c2)))) (q (q (q (w 0x21402080188047 0x150c33a8b951c42 0x39fc09f401989d6 0x1d43c287970f6e) (w 0x177c011818f0032 0x15b422d85f302c2 0x21c43f4886f1526 0xdc004887b10f2)) (q (w 0x144000800b0076 0x3c018800300ce 0x9400a802f005a 0x3c6433d4009800a) (w 0x14c21387b71876 0x7dc02484eb01da 0x7f42ef85e10bc6 0x14445a83750086))) (q (q (w 0x229c468888d00d2 0x233c2f988cd0062 0x21d4002800f0006 0x2601280150012) (w 0x22c4022814911c5 0x33e42af80310006 0x260088009001e 0x143fb811b0ff1)) (q (w 0xec4302805e8017 0x1f40a780d10982 0x65400b802b035e 0x12c0d2859d00ba) (w 0x3dc01e80670c76 0x7402d80870682 0x1dc03c81b90d16 0xc005806b00c2))))) (q (q (q (w 0x16400286410012 0x2e2007c0050012 0x16400381d903e6 0x33e2003c005068e) (w 0x1c0074015803e 0x46c00440078012 0xc00388cf119a 0x1643f94007800a)) (q (w 0x1c46080090052 0x23a003c927000a 0x66407b4009811a 0x1410688d6801f) (w 0x1c03b800e802f 0x6e4004400f801a 0xc03b806b001e 0x260028007001a))) (q (q (w 0x2c007c01b004d 0x1c00680030012 0x14fc0db80208013 0x6c00b8001000e) (w 0x240038003004e 0xe443b40018022 0x222002c00511ba 0x260038001001e)) (q (w 0x4c3f48c5d171d 0x157c00a8003012e 0x1400480890a7e 0x49380070002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3981,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u101 Z1894 101),(R u63 Z2826 63)⟩,⟨⟨Z178,Z4079,Z178,Z178⟩,(R u85 Z1157 85),(R u121 Z2093 121),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨Z512,(R u124 Z1435 124),(R u78 Z2362 78),Z3574⟩,⟨(R u15 Z782 15),Z1749,(R (R Z2567 u52 52) u58 58),Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z300,(R Z4100 u62 62),Z300,Z300⟩,(R u56 Z1201 56),Z2152,Z3333⟩,⟨(R (R Z559 u79 79) u91 91),Z1500,(R u15 Z2389 15),Z3620⟩,⟨Z820,Z1771,(R Z2620 u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4022,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1053 21),(R u101 Z1997 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2217 u108 108),Z3439⟩,⟨Z599,(R (R (R Z1602 u79 79) u91 91) u127 127),Z2437,Z3666⟩,⟨Z897,Z1810,(R u124 Z2682 124),Z3895⟩⟩,⟨⟨⟨Z155,Z4042,Z155,Z155⟩,(R u21 Z1085 21),(R u56 Z2031 56),(R u121 Z3150 121)⟩,⟨⟨Z488,Z4149,Z488,Z488⟩,Z1328,(R u101 Z2316 101),Z3515⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1677 1) 37),(R Z2482 u108 108),Z3746⟩,⟨Z930,Z1848,(R u56 Z2765 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z988 u91 91),Z1905,(R u56 Z2862 56)⟩,⟨⟨Z184,Z4083,Z184,Z184⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u124 Z3309 124)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u124 Z1439 124),(R u78 Z2368 78),Z3579⟩,⟨(R u15 Z786 15),Z1753,Z2586,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1031,(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z359,Z4106,Z359,Z359⟩,Z1214,(R Z2168 u122 122),Z3341⟩,⟨Z566,(R (R Z1525 u14 14) u62 62),(R u63 Z2394 63),Z3645⟩,⟨Z830,Z1782,Z2632,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z2011,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),(R Z2221 u108 108),Z3467⟩,⟨Z612,Z1620,(R Z2459 u64 64),Z3708⟩,⟨Z903,Z1817,Z2689,Z3901⟩⟩,⟨⟨⟨Z159,(R Z4048 u62 62),Z159,Z159⟩,(R u85 Z1107 85),Z2048,Z3198⟩,⟨Z495,(R Z1339 u122 122),Z2325,Z3524⟩,⟨(R u78 Z712 78),(R u101 (R u65 Z1703 65) 101),(R Z2487 u108 108),Z3759⟩,⟨Z934,(R Z1865 u108 108),Z2797,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,(R u37 Z1913 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z188,Z4087,Z188,Z188⟩,Z1182,Z2124,Z3319⟩,⟨(R u27 Z522 27),(R u21 Z1452 21),Z2372,Z3604⟩,⟨Z796,Z1757,(R Z2592 u122 122),Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z403,(R Z4112 u62 62),Z403,Z403⟩,(R Z1230 u120 120),(R (R Z2193 u44 44) u59 59),Z3359⟩,⟨(R Z586 u28 28),(R u78 Z1538 78),(R u63 (R u15 Z2402 15) 63),Z3653⟩,⟨(R u21 (R u1 Z849 1) 21),Z1796,Z2643,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),Z2022,(R u124 (R (R Z3101 u108 108) u122 122) 124)⟩,⟨⟨Z463,Z4135,Z463,Z463⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2285 37),Z3500⟩,⟨(R Z616 u108 108),(R (R Z1632 u28 28) u64 64),Z2464,Z3715⟩,⟨Z920,Z1831,(R u37 (R u21 Z2716 21) 37),Z3906⟩⟩,⟨⟨⟨Z163,Z4068,Z163,Z163⟩,(R u85 Z1112 85),(R Z2058 u120 120),(R Z3206 u122 122)⟩,⟨Z499,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2352 u14 14) u62 62),Z3546⟩,⟨(R u78 Z720 78),Z1724,(R u121 Z2516 121),Z3763⟩,⟨(R u27 Z944 27),(R Z1869 u108 108),Z2806,Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1935 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u78 Z287 78),Z4091,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u56 Z1195 56),(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨(R u27 (R u15 Z531 15) 27),(R u85 Z1481 85),Z2382,Z3616⟩,⟨(R u78 Z816 78),Z1761,(R (R Z2615 u52 52) u59 59),Z3828⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,Z1041,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2207,Z3433⟩,⟨(R (R Z591 u28 28) u44 44),Z1544,(R (R Z2432 u79 79) u127 127),Z3660⟩,⟨(R u85 (R u65 Z875 65) 85),Z1800,(R u124 Z2675 124),Z3883⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,(R u21 Z1078 21),(R u56 Z2027 56),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,Z1316,(R u101 Z2304 101),Z3509⟩,⟨(R u78 Z651 78),Z1658,Z2471,Z3721⟩,⟨Z925,(R (R Z1842 u44 44) u52 52),(R u101 (R u85 Z2742 85) 101),Z3910⟩⟩,⟨⟨⟨Z174,Z4072,Z174,Z174⟩,(R u21 Z1141 21),(R u57 Z2067 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u78 Z503 78),Z1431,Z2356,Z3568⟩,⟨(R (R u15 Z747 15) u31 31),Z1728,Z2560,Z3776⟩,⟨(R u27 Z956 27),(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2814 56) 63),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u101 Z1895 101),Z2851⟩,⟨⟨Z180,Z4080,Z180,Z180⟩,(R u85 Z1158 85),(R u121 Z2096 121),(R u124 Z3302 124)⟩,⟨(R u15 Z513 15),(R u124 Z1436 124),(R u78 Z2365 78),Z3575⟩,⟨(R u15 Z783 15),Z1750,Z2579,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨(R Z323 u5 5),Z4103,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 Z1202 56),(R (R Z2164 u108 108) u122 122),Z3335⟩,⟨(R Z562 u91 91),Z1501,(R u63 Z2390 63),Z3632⟩,⟨Z821,Z1773,Z2623,Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2218 u108 108),Z3449⟩,⟨Z603,(R (R (R Z1604 u79 79) u91 91) u127 127),Z2439,Z3668⟩,⟨Z898,Z1811,Z2683,Z3898⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,(R u85 Z1103 85),Z2042,(R Z3155 u127 127)⟩,⟨⟨Z489,(R Z4152 u62 62),Z489,Z489⟩,(R Z1336 u122 122),(R u101 Z2317 101),Z3517⟩,⟨(R u78 Z707 78),(R u37 (R u1 Z1678 1) 37),(R Z2483 u108 108),Z3747⟩,⟨Z931,Z1854,(R u56 Z2766 56),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,(R u37 Z1907 37),(R u56 Z2863 56)⟩,⟨⟨Z185,Z4084,Z185,Z185⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R (R Z3314 u120 120) u127 127)⟩,⟨(R u15 Z519 15),(R u124 Z1440 124),Z2369,Z3591⟩,⟨(R u15 Z787 15),Z1754,(R Z2588 u122 122),Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1033,(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,Z1219,(R (R Z2169 u108 108) u122 122),Z3351⟩,⟨Z567,(R u78 Z1532 78),(R u63 (R u15 Z2398 15) 63),Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),Z1787,Z2636,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),Z2016,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z450 65),(R Z4131 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1282 u91 91),Z2222,Z3488⟩,⟨(R Z613 u108 108),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨Z904,Z1818,(R u124 Z2693 124),Z3903⟩⟩,⟨⟨⟨Z160,Z4065,Z160,Z160⟩,(R u85 Z1108 85),Z2050,Z3199⟩,⟨(R u78 Z496 78),(R Z1340 u122 122),Z2329,Z3525⟩,⟨(R u78 Z713 78),(R u101 (R u65 Z1704 65) 101),Z2488,Z3760⟩,⟨Z936,(R Z1866 u108 108),Z2799,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R u101 Z1932 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z190,Z4088,Z190,Z190⟩,(R u56 Z1189 56),Z2135,Z3321⟩,⟨(R u27 (R u15 Z524 15) 27),(R u21 Z1455 21),(R u78 Z2373 78),Z3613⟩,⟨Z797,Z1758,(R Z2593 u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,(R Z1232 u120 120),(R (R Z2194 u44 44) u59 59),Z3384⟩,⟨(R (R Z588 u28 28) u44 44),Z1539,Z2409,Z3654⟩,⟨(R u85 (R u65 Z862 65) 85),Z1797,Z2644,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R u56 Z2023 56),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3501⟩,⟨(R Z617 u108 108),Z1644,Z2465,Z3716⟩,⟨Z922,(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3907⟩⟩,⟨⟨⟨Z164,Z4069,Z164,Z164⟩,Z1129,(R Z2060 u120 120),(R Z3207 u122 122)⟩,⟨Z500,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2353 u14 14) u62 62),Z3550⟩,⟨(R u78 Z721 78),Z1725,Z2537,Z3764⟩,⟨(R u27 Z945 27),(R Z1870 u108 108),(R u63 (R u56 Z2811 56) 63),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z288 78),Z4092,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u56 Z1197 56),(R Z2142 u58 58),Z3327⟩,⟨(R u27 Z532 27),(R u85 Z1482 85),(R u63 Z2385 63),Z3617⟩,⟨(R u78 Z817 78),Z1762,(R (R Z2616 u52 52) u59 59),Z3829⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z411 1),Z4118,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2211,Z3434⟩,⟨Z594,(R u78 Z1545 78),(R (R Z2433 u79 79) u127 127),Z3661⟩,⟨Z883,Z1801,Z2676,Z3884⟩⟩,⟨⟨⟨Z149,Z4039,Z149,Z149⟩,(R u21 Z1080 21),(R u56 Z2028 56),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,Z1317,(R u101 Z2310 101),Z3510⟩,⟨(R (R Z670 u69 69) u79 79),Z1659,Z2475,Z3722⟩,⟨Z926,(R (R Z1843 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),Z3911⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,(R u21 Z1142 21),(R u57 Z2070 57),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R u78 Z504 78),Z1432,Z2358,Z3569⟩,⟨(R (R u15 Z748 15) u31 31),Z1729,(R (R Z2562 u52 52) u58 58),Z3778⟩,⟨Z959,(R u101 Z1889 101),(R u63 (R u56 Z2815 56) 63),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u91 91),(R u101 Z1898 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z181,Z4081,Z181,Z181⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R u124 Z3303 124)⟩,⟨(R u27 Z515 27),Z1437,Z2366,Z3577⟩,⟨(R u15 Z784 15),Z1751,Z2580,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z1957,(R u57 Z2928 57)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4104,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1203,(R (R Z2166 u108 108) u122 122),Z3337⟩,⟨(R (R Z564 u79 79) u91 91),Z1511,(R u15 Z2391 15),Z3635⟩,⟨Z822,Z1774,Z2626,Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1999 101),(R u124 Z3083 124)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),(R Z2219 u108 108),Z3460⟩,⟨Z605,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z899,Z1813,(R u124 Z2687 124),Z3899⟩⟩,⟨⟨⟨Z157,Z4044,Z157,Z157⟩,(R u85 Z1104 85),Z2044,Z3186⟩,⟨⟨(R u78 Z491 78),(R Z4158 u62 62),(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1337 u122 122),(R u101 Z2320 101),Z3519⟩,⟨(R u78 Z708 78),(R u101 (R u65 Z1692 65) 101),(R Z2484 u108 108),Z3756⟩,⟨Z932,Z1856,(R Z2778 u62 62),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,(R u37 Z1910 37),(R u56 Z2869 56)⟩,⟨⟨Z186,Z4085,Z186,Z186⟩,(R u85 Z1171 85),Z2112,Z3317⟩,⟨(R u27 Z520 27),(R Z1441 u91 91),(R u78 Z2370 78),Z3598⟩,⟨Z794,Z1755,(R Z2589 u122 122),Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1035,(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,Z1220,Z2170,Z3352⟩,⟨Z570,Z1533,(R u63 Z2399 63),Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1788,Z2641,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R u56 Z2017 56),(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,Z1288,Z2276,Z3491⟩,⟨(R Z614 u108 108),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2461 u44 44) u64 64),Z3712⟩,⟨Z906,Z1822,(R Z2696 u120 120),Z3904⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,(R u85 Z1109 85),Z2052,Z3200⟩,⟨(R u78 Z497 78),(R u27 Z1355 27),Z2330,Z3540⟩,⟨(R u78 Z718 78),Z1712,(R u57 Z2490 57),Z3761⟩,⟨(R u27 Z941 27),Z1867,(R Z2802 u120 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1010 u28 28),(R u101 Z1933 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u78 Z284 78),Z4089,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u56 Z1191 56),(R (R Z2138 u44 44) u58 58),Z3322⟩,⟨(R u27 Z528 27),(R u21 Z1467 21),(R u78 Z2374 78),Z3614⟩,⟨(R u78 Z814 78),Z1759,Z2594,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4013 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,(R Z1233 u120 120),(R (R Z2195 u44 44) u59 59),Z3417⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1542 78),Z2413,Z3656⟩,⟨(R u85 (R u65 Z868 65) 85),Z1798,Z2645,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2024,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z473,(R Z4139 u62 62),Z473,Z473⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2290 37),Z3505⟩,⟨Z618,Z1655,Z2469,Z3718⟩,⟨Z923,(R Z1840 u44 44),(R u37 (R u21 Z2720 21) 37),Z3908⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,(R u21 Z1130 21),(R Z2061 u120 120),(R Z3209 u122 122)⟩,⟨Z501,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R Z2354 u14 14) u62 62),Z3563⟩,⟨(R u78 Z722 78),Z1726,Z2541,Z3774⟩,⟨Z946,(R u37 Z1875 37),(R u56 Z2812 56),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z291 78),Z4093,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1199,(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨Z542,(R u85 Z1487 85),(R u15 Z2386 15),Z3618⟩,⟨(R u78 Z818 78),Z1763,(R (R Z2618 u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1045 21),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),Z2214,Z3436⟩,⟨Z596,(R u78 Z1546 78),(R (R Z2434 u79 79) u127 127),Z3663⟩,⟨Z894,Z1808,Z2677,Z3885⟩⟩,⟨⟨⟨Z150,Z4040,Z150,Z150⟩,(R u21 Z1081 21),Z2029,(R u121 Z3137 121)⟩,⟨⟨(R Z484 u14 14),(R Z4146 u62 62),(R Z484 u14 14),(R Z484 u14 14)⟩,Z1325,(R u101 Z2311 101),Z3512⟩,⟨(R u78 Z700 78),(R u37 (R u1 Z1666 1) 37),Z2476,Z3724⟩,⟨Z927,(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2746 85) 101),Z3912⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,(R Z1154 u31 31),(R u57 Z2074 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨Z505,(R u124 Z1433 124),(R u78 Z2359 78),Z3570⟩,⟨(R (R u15 Z749 15) u31 31),Z1732,(R (R Z2563 u52 52) u58 58),Z3780⟩,⟨Z968,(R u101 Z1890 101),(R u63 Z2823 63),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z986 u91 91),(R u101 (R Z1904 u69 69) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z182,Z4082,Z182,Z182⟩,(R u85 Z1166 85),(R u121 Z2102 121),Z3306⟩,⟨Z516,(R u124 Z1438 124),Z2367,Z3578⟩,⟨(R u15 Z785 15),Z1752,Z2583,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1029,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4105,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1213,(R (R Z2167 u108 108) u122 122),Z3339⟩,⟨Z565,(R (R Z1524 u14 14) u62 62),(R u63 (R u15 Z2392 15) 63),Z3644⟩,⟨Z823,Z1775,Z2630,Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u101 Z2000 101),(R u124 Z3085 124)⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R Z2220 u108 108),Z3465⟩,⟨Z608,Z1606,(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨Z901,Z1814,(R u124 Z2688 124),Z3900⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,(R u85 Z1106 85),Z2046,Z3187⟩,⟨⟨(R u78 Z492 78),(R Z4159 u62 62),(R u78 Z492 78),(R u78 Z492 78)⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3521⟩,⟨(R u78 Z709 78),(R u101 (R u65 Z1698 65) 101),(R Z2486 u108 108),Z3758⟩,⟨Z933,Z1860,Z2796,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R u37 Z1911 37),(R u56 Z2875 56)⟩,⟨⟨Z187,Z4086,Z187,Z187⟩,Z1180,Z2117,Z3318⟩,⟨Z521,Z1447,(R u78 Z2371 78),Z3603⟩,⟨Z795,Z1756,(R Z2591 u122 122),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨Z402,Z4109,Z402,Z402⟩,Z1225,(R (R Z2191 u44 44) u59 59),Z3357⟩,⟨Z576,(R u78 Z1536 78),(R u63 (R u15 Z2401 15) 63),Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),Z1791,Z2642,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u56 Z2019 56),(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,Z1305,(R u37 Z2278 37),Z3495⟩,⟨(R Z615 u108 108),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2463,Z3713⟩,⟨Z908,Z1825,(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨Z162,Z4067,Z162,Z162⟩,(R u85 Z1111 85),Z2055,(R Z3205 u122 122)⟩,⟨(R u78 Z498 78),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2340,Z3545⟩,⟨(R u78 Z719 78),Z1723,Z2511,Z3762⟩,⟨Z943,(R Z1868 u108 108),(R Z2803 u120 120),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z286,Z4090,Z286,Z286⟩,Z1193,(R (R Z2140 u44 44) u58 58),Z3323⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1470 u31 31),(R u78 Z2375 78),Z3615⟩,⟨(R u78 Z815 78),Z1760,Z2610,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4014 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,(R Z1234 u120 120),(R Z2196 u59 59),Z3432⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1543 78),(R (R Z2431 u79 79) u127 127),Z3658⟩,⟨(R u85 (R u65 Z873 65) 85),Z1799,Z2646,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u56 Z2025 56),Z3105⟩,⟨⟨Z474,Z4141,Z474,Z474⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3508⟩,⟨(R (R Z643 u5 5) u14 14),Z1656,Z2470,Z3719⟩,⟨Z924,(R Z1841 u52 52),(R u101 (R u85 Z2736 85) 101),Z3909⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,(R u21 Z1133 21),Z2064,(R Z3210 u122 122)⟩,⟨(R u78 Z502 78),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2355 u14 14) u62 62),Z3564⟩,⟨(R u78 Z723 78),Z1727,Z2547,Z3775⟩,⟨(R u27 Z954 27),(R u37 Z1878 37),(R u56 Z2813 56),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),(R Z4099 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1200 56),Z2148,Z3331⟩,⟨Z547,(R u85 Z1490 85),(R u63 Z2388 63),Z3619⟩,⟨(R u78 Z819 78),Z1765,(R (R Z2619 u52 52) u59 59),Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R u101 Z1996 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z437 65),(R Z4122 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),Z2215,Z3437⟩,⟨Z597,Z1548,Z2435,Z3665⟩,⟨Z896,Z1809,(R u124 Z2681 124),Z3886⟩⟩,⟨⟨⟨Z151,Z4041,Z151,Z151⟩,(R u21 Z1083 21),(R u56 Z2030 56),(R u121 Z3138 121)⟩,⟨⟨(R u78 Z486 78),Z4148,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1326,(R u101 Z2313 101),Z3514⟩,⟨(R u78 Z701 78),(R u37 (R u1 Z1672 1) 37),Z2481,Z3742⟩,⟨Z929,Z1847,Z2753,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z177,(R Z4077 u62 62),Z177,Z177⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z509,Z1434,Z2361,Z3572⟩,⟨Z777,Z1735,(R (R Z2565 u52 52) u58 58),Z3782⟩,⟨Z969,(R u101 Z1891 101),(R u63 Z2824 63),(R Z3938 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
