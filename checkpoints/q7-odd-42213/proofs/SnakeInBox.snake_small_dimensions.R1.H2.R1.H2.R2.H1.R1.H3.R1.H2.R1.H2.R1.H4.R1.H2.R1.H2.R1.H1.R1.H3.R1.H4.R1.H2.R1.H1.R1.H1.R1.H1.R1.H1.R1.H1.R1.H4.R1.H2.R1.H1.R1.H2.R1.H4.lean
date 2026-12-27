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
private def s2689477 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136901614182553) (lf 17249009856) (lf 9518817198302440767492)) (node (lf 7674566190327676371080) (lf 1044945627757707400) (lf 15033720928) (lf 7674566190327676371080)) (node (lf 6509830169) (lf 50583239688212) (lf 14362173526) (lf 6509830169)) (node (lf 1532067) (lf 1153045214430625952) (lf 1532067) (lf 1532067))) (node (node (lf 10000343173) (lf 4362567728) (lf 3244331) (lf 10000343173)) (node (lf 99516071190675) (lf 7315529805) (lf 16644374568) (lf 99516071190675)) (node (lf 319523) (lf 1108007568553853078) (lf 319523) (lf 319523)) (node (lf 4362477615) (lf 6577242150) (lf 4362477615) (lf 4362477615))) (node (node (lf 11208417415) (lf 1859779) (lf 3187075) (lf 11208417415)) (node (lf 1677910035) (lf 14966972559) (lf 117660629778496) (lf 1677910035)) (node (lf 125906229469349) (lf 15101305037) (lf 125906229469349) (lf 125906229469349)) (node (lf 483379) (lf 892973) (lf 483379) (lf 483379))) (node (node (lf 110510650499205) (lf 5302198343) (lf 109961363914776) (lf 110510650499205)) (node (lf 720660063086346376) (lf 123709085524113) (lf 2031811) (lf 720660063086346376)) (node (lf 26391030841380) (lf 122610177982670) (lf 26391030841380) (lf 26391030841380)) (node (lf 846776247694688404) (lf 1728691) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 1597573) (lf 9224227824150620029082) (lf 3227907) (lf 1597573)) (node (lf 3025491222364862709779) (lf 1695949) (lf 2031779) (lf 3025491222364862709779)) (node (lf 35736342700049) (lf 117112082825364) (lf 15772418144) (lf 35736342700049)) (node (lf 4094042157) (lf 59930162520133) (lf 4094042157) (lf 4094042157))) (node (node (lf 11074117765) (lf 141300197728433) (lf 3178821) (lf 11074117765)) (node (lf 117110136283283) (lf 14832738501) (lf 109963242962996) (lf 117110136283283)) (node (lf 1466531) (lf 1810525) (lf 1466531) (lf 1466531)) (node (lf 3288670225) (lf 128108474212521) (lf 3288670225) (lf 3288670225))) (node (node (lf 22541666164743) (lf 46734143692805) (lf 98965710602256) (lf 22541666164743)) (node (lf 5838675991) (lf 6510223439) (lf 15772155968) (lf 5838675991)) (node (lf 6641602578041397330052) (lf 6510338139) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 837768498751226002) (lf 655408) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 92919001391241) (lf 118211393167559) (lf 125354526933016) (lf 92919001391241)) (node (lf 828750302635262088) (lf 6107603027) (lf 125357748158536) (lf 828750302635262088)) (node (lf 128104447385737) (lf 53332622934048) (lf 128104447385737) (lf 128104447385737)) (node (lf 3355754518) (lf 141303956185273) (lf 3355754518) (lf 3355754518)))) (node (node (node (lf 1335443) (lf 4362575925) (lf 3326211) (lf 1335443)) (node (lf 29138736029715) (lf 1695939) (lf 13087604776) (lf 29138736029715)) (node (lf 12953329817) (lf 51682885648406) (lf 16644866148) (lf 12953329817)) (node (lf 12684992677) (lf 128108474179749) (lf 12684992677) (lf 12684992677))) (node (node (lf 13221798021) (lf 1597507) (lf 3162443) (lf 13221798021)) (node (lf 99516071190661) (lf 15906480269) (lf 125356405981236) (lf 99516071190661)) (node (lf 29139809902597) (lf 53332555767885) (lf 29139809902597) (lf 29139809902597)) (node (lf 106114751766697) (lf 876643) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 22541666230281) (lf 125908377215173) (lf 117657408552976) (lf 22541666230281)) (node (lf 83573018345606) (lf 5436416017) (lf 14227767363) (lf 83573018345606)) (node (lf 2751782919) (lf 6510338127) (lf 2751782919) (lf 2751782919)) (node (lf 32988906012692) (lf 679987) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 1155085) (lf 963883583311200390) (lf 11275624488) (lf 1155085)) (node (lf 846764701211852940) (lf 14295916691) (lf 117661971955796) (lf 846764701211852940)) (node (lf 8560118009301034123400) (lf 141302345490653) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288703129) (lf 136905708339384) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 2483200005) (lf 12685107381) (lf 3277077) (lf 2483200005)) (node (lf 46732801155093) (lf 1053962173398220994) (lf 123156577386536) (lf 46732801155093)) (node (lf 106113677861009) (lf 1108007568553951430) (lf 106113677861009) (lf 106113677861009)) (node (lf 15906218125) (lf 1062975421309026468) (lf 15906218125) (lf 15906218125))) (node (node (lf 4765048839) (lf 811075) (lf 3178833) (lf 4765048839)) (node (lf 14295408773) (lf 14027448519) (lf 12885450816) (lf 14295408773)) (node (lf 88255274378863047984037892) (lf 15101305051) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466419) (lf 1941613) (lf 1466419) (lf 1466419))) (node (node (lf 92919001325703) (lf 125908377182341) (lf 92369177608216) (lf 92919001325703)) (node (lf 144128933447761928) (lf 114912858284177) (lf 15033983072) (lf 144128933447761928)) (node (lf 319495) (lf 778327) (lf 319495) (lf 319495)) (node (lf 101716973625493) (lf 2023635) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13758472325) (lf 43985364631560) (lf 1597603) (lf 13758472325)) (node (lf 51679194169358) (lf 51132995625029) (lf 15772319828) (lf 51679194169358)) (node (lf 1417379) (lf 141302345474209) (lf 1417379) (lf 1417379)) (node (lf 136901614280857) (lf 884828) (lf 136901614280857) (lf 136901614280857))))) (node (node (node (node (lf 1106053) (lf 1116998273120764072) (lf 17248813248) (lf 1106053)) (node (lf 7674638256168252850312) (lf 1044949476249747592) (lf 15302156388) (lf 7674638256168252850312)) (node (lf 4362346513) (lf 117112149942421) (lf 15772336214) (lf 4362346513)) (node (lf 1925307) (lf 1859683) (lf 1925307) (lf 1925307))) (node (node (lf 11074084997) (lf 4362567712) (lf 3309867) (lf 11074084997)) (node (lf 117108257235091) (lf 14027432133) (lf 105565196386356) (lf 117108257235091)) (node (lf 417827) (lf 423388948615282714) (lf 417827) (lf 417827)) (node (lf 3288703017) (lf 573478) (lf 3288703017) (lf 3288703017))) (node (node (lf 13355901063) (lf 1613893) (lf 83572547584016) (lf 13355901063)) (node (lf 204823) (lf 1712209) (lf 123158187999296) (lf 204823)) (node (lf 125905424130181) (lf 14832804045) (lf 125905424130181) (lf 125905424130181)) (node (lf 417811) (lf 130307833036972) (lf 417811) (lf 417811))) (node (node (lf 92919001325701) (lf 5839069255) (lf 116558433779736) (lf 92919001325701)) (node (lf 828750302635278484) (lf 941365585509941392) (lf 116561655005256) (lf 828750302635278484)) (node (lf 22542538801160) (lf 1843297) (lf 22542538801160) (lf 22542538801160)) (node (lf 846777897163456660) (lf 1126035161941164210) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 1204359) (lf 1548349) (lf 3252619) (lf 1204359)) (node (lf 10134659219) (lf 1679555) (lf 98967321215016) (lf 10134659219)) (node (lf 53328528744465) (lf 120960574849172) (lf 16644833376) (lf 53328528744465)) (node (lf 7315267629) (lf 59380406698052) (lf 7315267629) (lf 7315267629))) (node (node (lf 13221601413) (lf 141300197695665) (lf 3293509) (lf 13221601413)) (node (lf 10268876933) (lf 15906480325) (lf 116560312827956) (lf 10268876933)) (node (lf 1859747) (lf 53332555817045) (lf 1859747) (lf 1859747)) (node (lf 4362477585) (lf 136904835670185) (lf 4362477585) (lf 4362477585))) (node (node (lf 40133852209159) (lf 97926090784102505085681668) (lf 105562780467216) (lf 40133852209159)) (node (lf 712727) (lf 6510223437) (lf 16644571200) (lf 712727)) (node (lf 8412490009117514285188) (lf 6510338135) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1482805) (lf 7248412720) (lf 1482805) (lf 1482805))) (node (node (lf 110511187435657) (lf 113812943986823) (lf 10201423896) (lf 110511187435657)) (node (lf 1269787) (lf 5704933395) (lf 13422649416) (lf 1269787)) (node (lf 8560118009301034123428) (lf 436900847076114464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 311318) (lf 140754200477928) (lf 311318) (lf 311318)))) (node (node (node (lf 1597587) (lf 4362575917) (lf 3350935) (lf 1597587)) (node (lf 46730922074131) (lf 1925327) (lf 109962437656616) (lf 46730922074131)) (node (lf 15100813465) (lf 47834259308566) (lf 2031723) (lf 15100813465)) (node (lf 11611185293) (lf 1062977070778040516) (lf 11611185293) (lf 11611185293))) (node (node (lf 7231862348606289805445) (lf 565315) (lf 3244363) (lf 7231862348606289805445)) (node (lf 117108257235077) (lf 1695823) (lf 12080472116) (lf 117108257235077)) (node (lf 55528894308389) (lf 6510321749) (lf 55528894308389) (lf 55528894308389)) (node (lf 97318390276241) (lf 1941739) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 40133852274697) (lf 117111478853765) (lf 15771762704) (lf 40133852274697)) (node (lf 117657878806662) (lf 6510223377) (lf 14228676692) (lf 117657878806662)) (node (lf 335911) (lf 794719) (lf 335911) (lf 335911)) (node (lf 29140413874196) (lf 6577340466) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 1207006484530069517) (lf 1646665) (lf 12080930868) (lf 1207006484530069517)) (node (lf 990895282853200020) (lf 14698602707) (lf 123159530176596) (lf 990895282853200020)) (node (lf 8560118009301034107016) (lf 141302345490641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 136902151184565) (lf 140754200363192) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 4630683653) (lf 12953559221) (lf 3227941) (lf 4630683653)) (node (lf 10182836929063844724740) (lf 1679437) (lf 125355600674856) (lf 10182836929063844724740)) (node (lf 123705863905425) (lf 999917328870719638) (lf 123705863905425) (lf 123705863905425)) (node (lf 3288719399) (lf 1062977070777794724) (lf 3288719399) (lf 3288719399))) (node (node (lf 10134560903) (lf 1614019) (lf 3318163) (lf 10134560903)) (node (lf 14295670933) (lf 14966989007) (lf 13087801408) (lf 14295670933)) (node (lf 99517413531813) (lf 14832853205) (lf 99517413531813) (lf 99517413531813)) (node (lf 434227) (lf 893029) (lf 434227) (lf 434227))) (node (node (lf 110511187370119) (lf 7822338331541218279556) (lf 98966247473176) (lf 110511187370119)) (node (lf 17593863946260) (lf 123709085573265) (lf 15302418532) (lf 17593863946260)) (node (lf 95668720124038) (lf 123710025195735) (lf 95668720124038) (lf 95668720124038)) (node (lf 846777897163571364) (lf 2023603) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 918828891648401540) (lf 43985364615176) (lf 13423108168) (lf 918828891648401540)) (node (lf 1318945) (lf 50583239802948) (lf 16644735060) (lf 1318945)) (node (lf 1925293) (lf 1013431976714698912) (lf 1925293) (lf 1925293)) (node (lf 106115288604825) (lf 884796) (lf 106115288604825) (lf 106115288604825))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 3162371) (lf 1204357)) (node (lf 7674638256168252833928) (lf 1044949476249731208) (lf 1335403) (lf 7674638256168252833928)) (node (lf 6509830161) (lf 120960574963908) (lf 16644751446) (lf 6509830161)) (node (lf 1053944579064430754) (lf 827491) (lf 1053944579064430754) (lf 1053944579064430754))) (node (node (lf 13221568645) (lf 4362469408) (lf 3178813) (lf 13221568645)) (node (lf 12147925139) (lf 14832771277) (lf 12080144436) (lf 12147925139)) (node (lf 1351843) (lf 14967087323) (lf 1351843) (lf 1351843)) (node (lf 4362477613) (lf 136904835899593) (lf 4362477613) (lf 4362477613))) (node (node (lf 13356032135) (lf 46734412161093) (lf 10939924496) (lf 13356032135)) (node (lf 5838675991) (lf 53331750412361) (lf 125357211287616) (lf 5838675991)) (node (lf 125905692565637) (lf 1826911) (lf 125905692565637) (lf 125905692565637)) (node (lf 12550840499) (lf 884816) (lf 12550840499) (lf 12550840499))) (node (node (lf 110511187370117) (lf 4899528711) (lf 117657945423896) (lf 110511187370117)) (node (lf 828746454143238280) (lf 1008921229322190992) (lf 117661166649416) (lf 828746454143238280)) (node (lf 26391030841352) (lf 53332689952801) (lf 26391030841352) (lf 26391030841352)) (node (lf 409638) (lf 16712130775) (lf 409638) (lf 409638)))) (node (node (node (lf 1335431) (lf 4362575931) (lf 3260675) (lf 1335431)) (node (lf 10403111059) (lf 1794253) (lf 105564391079976) (lf 10403111059)) (node (lf 53330676293657) (lf 1761367) (lf 15301697636) (lf 53330676293657)) (node (lf 12685025453) (lf 59380406698020) (lf 12685025453) (lf 12685025453))) (node (node (lf 11074183301) (lf 141300197630113) (lf 3162439) (lf 11074183301)) (node (lf 12147957909) (lf 13758931085) (lf 117659824472116) (lf 12147957909)) (node (lf 1351717) (lf 6510321755) (lf 1351717) (lf 1351717)) (node (lf 106114751783081) (lf 128108407095464) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 22541666164741) (lf 117111747322053) (lf 13087408144) (lf 22541666164741)) (node (lf 118207768879251) (lf 6510223433) (lf 13422362691) (lf 118207768879251)) (node (lf 1368103) (lf 6510338135) (lf 1368103) (lf 1368103)) (node (lf 33538661834773) (lf 811091) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 110512261177481) (lf 118210990497927) (lf 15771828248) (lf 110512261177481)) (node (lf 3959644179) (lf 14430150867) (lf 15772221512) (lf 3959644179)) (node (lf 8560081976655523119240) (lf 53332622835744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 3355754518) (lf 1153058410315186360) (lf 3355754518) (lf 3355754518)))) (node (node (node (lf 873787397950718084) (lf 4094074925) (lf 3326221) (lf 873787397950718084)) (node (lf 29138736029701) (lf 1794243) (lf 116559507521576) (lf 29138736029701)) (node (lf 15100813457) (lf 51682885550102) (lf 2031851) (lf 15100813457)) (node (lf 15906218149) (lf 1062977070778040484) (lf 15906218149) (lf 15906218149))) (node (node (lf 1006706695) (lf 581699) (lf 3293515) (lf 1006706695)) (node (lf 117110136316053) (lf 5436465223) (lf 15772057652) (lf 117110136316053)) (node (lf 55528894275589) (lf 6241820749) (lf 55528894275589) (lf 55528894275589)) (node (lf 106114751733905) (lf 1925347) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 40134926082057) (lf 125907571875973) (lf 16644177936) (lf 40134926082057)) (node (lf 1253401) (lf 101553310987325458780586000) (lf 14362001475) (lf 1253401)) (node (lf 2751782919) (lf 6376087639) (lf 2751782919) (lf 2751782919)) (node (lf 270245118056103956) (lf 2056439) (lf 270245118056103956) (lf 270245118056103956))) (node (node (lf 9731940485) (lf 44535120453701) (lf 12886237248) (lf 9731940485)) (node (lf 990895282853150860) (lf 14430134419) (lf 125358553464916) (lf 990895282853150860)) (node (lf 483373) (lf 141302345490593) (lf 483373) (lf 483373)) (node (lf 101716973658265) (lf 138004414546106) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 4630814725) (lf 12685058221) (lf 3309861) (lf 4630814725)) (node (lf 10182981059645083369476) (lf 5436448837) (lf 11275165736) (lf 10182981059645083369476)) (node (lf 123708011454617) (lf 1108007568553951382) (lf 123708011454617) (lf 123708011454617)) (node (lf 11879702695) (lf 802886) (lf 11879702695) (lf 11879702695))) (node (node (lf 11208302727) (lf 1630403) (lf 3285391) (lf 11208302727)) (node (lf 117110136283269) (lf 14966972615) (lf 109964048269376) (lf 117110136283269)) (node (lf 125905692598437) (lf 123709890928845) (lf 125905692598437) (lf 125905692598437)) (node (lf 3959857203) (lf 7315693613) (lf 3959857203) (lf 3959857203))) (node (node (lf 110512261111943) (lf 8412634141899923931268) (lf 105563317338136) (lf 110512261111943)) (node (lf 17593863946248) (lf 123709085556937) (lf 1925187) (lf 17593863946248)) (node (lf 1384489) (lf 123710025162959) (lf 1384489) (lf 1384489)) (node (lf 846777897163571348) (lf 1859795) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 96216999387271) (lf 1044949476249747652) (lf 14228414548) (lf 96216999387271)) (node (lf 2214797329) (lf 50583239802900) (lf 123159664394326) (lf 2214797329)) (node (lf 1532079) (lf 1153045214564941984) (lf 1532079) (lf 1532079)) (node (lf 136902151184553) (lf 753724) (lf 136902151184553) (lf 136902151184553))))) (node (node (node (node (lf 1335429) (lf 4094124083) (lf 3187075) (lf 1335429)) (node (lf 1543675923) (lf 12175328519692063703106) (lf 1925283) (lf 1543675923)) (node (lf 6510092321) (lf 120960574963860) (lf 125359358771296) (lf 6510092321)) (node (lf 3288703013) (lf 1876069) (lf 3288703013) (lf 3288703013))) (node (node (lf 10000375941) (lf 141300197744817) (lf 3350935) (lf 10000375941)) (node (lf 14295408787) (lf 15906513101) (lf 13087703092) (lf 14295408787)) (node (lf 1368227) (lf 14967070875) (lf 1368227) (lf 1368227)) (node (lf 4362477609) (lf 136904835899561) (lf 4362477609) (lf 4362477609))) (node (node (lf 1122313) (lf 55531042054213) (lf 92368640737296) (lf 1122313)) (node (lf 1677910023) (lf 5436465225) (lf 12885778496) (lf 1677910023)) (node (lf 125906229436549) (lf 6510338139) (lf 125906229436549) (lf 125906229436549)) (node (lf 12148170899) (lf 884784) (lf 12148170899) (lf 12148170899))) (node (node (lf 110512261111941) (lf 98530627489893313900199942) (lf 123155503644696) (lf 110512261111941)) (node (lf 828750302635278472) (lf 5839167571) (lf 123158724870216) (lf 828750302635278472)) (node (lf 26391030824968) (lf 53332622934096) (lf 26391030824968) (lf 26391030824968)) (node (lf 409622) (lf 141303956300009) (lf 409622) (lf 409622)))) (node (node (node (lf 1597575) (lf 4094124085) (lf 3293443) (lf 1597575)) (node (lf 1220629) (lf 1925325) (lf 11274838056) (lf 1220629)) (node (lf 10805780625) (lf 51682885648454) (lf 15772450916) (lf 10805780625)) (node (lf 15906250925) (lf 59380406452260) (lf 15906250925) (lf 15906250925))) (node (node (lf 13221666949) (lf 9445602263833815416992) (lf 3227975) (lf 13221666949)) (node (lf 14295441557) (lf 15906611405) (lf 123157382692916) (lf 14295441557)) (node (lf 29140078370853) (lf 6241869909) (lf 29140078370853) (lf 29140078370853)) (node (lf 97318524493969) (lf 893035) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 40133852209157) (lf 125907840344261) (lf 109960827043856) (lf 40133852209157)) (node (lf 118207768879239) (lf 53331750363153) (lf 13423370312) (lf 118207768879239)) (node (lf 3154452519) (lf 6510338127) (lf 3154452519) (lf 3154452519)) (node (lf 32988906012708) (lf 811059) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 110512261243017) (lf 927851487757353094) (lf 16644243480) (lf 110512261243017)) (node (lf 14832607393) (lf 14698586323) (lf 16644636744) (lf 14832607393)) (node (lf 8560118005452542083208) (lf 53332488618016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115288703145) (lf 140754200477880) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 1409359877) (lf 11658630518499585720364) (lf 3178773) (lf 1409359877)) (node (lf 46730922074117) (lf 1925339) (lf 117659019165736) (lf 46730922074117)) (node (lf 15101075617) (lf 423386199232135190) (lf 15101075617) (lf 15101075617)) (node (lf 15906349229) (lf 1044961022799544484) (lf 15906349229) (lf 15906349229))) (node (node (lf 4764917767) (lf 680003) (lf 3342667) (lf 4764917767)) (node (lf 12147925125) (lf 5302181903) (lf 16644472884) (lf 12147925125)) (node (lf 88255274414894044227608610) (lf 123709890978005) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864788446912544936) (lf 2056427) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 110510650499207) (lf 125908377247941) (lf 10939990040) (lf 110510650499207)) (node (lf 18143619768341) (lf 123709085573321) (lf 14362894422) (lf 18143619768341)) (node (lf 385063) (lf 6376054863) (lf 385063) (lf 385063)) (node (lf 32988905898004) (lf 2023651) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13758505101) (lf 43985364631620) (lf 1335363) (lf 13758505101)) (node (lf 51679194202134) (lf 1744981) (lf 14227955796) (lf 51679194202134)) (node (lf 10994736881380318609442) (lf 141302345474257) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 136901614280873) (lf 7315628093) (lf 136901614280873) (lf 136901614280873)))) (node (node (node (lf 2508919334607006007301) (lf 1581121) (lf 3162411) (lf 2508919334607006007301)) (node (lf 10268876947) (lf 6241787981) (lf 15771959336) (lf 10268876947)) (node (lf 303139) (lf 1108003719927611542) (lf 303139) (lf 303139)) (node (lf 1450033) (lf 802854) (lf 1450033) (lf 1450033))) (node (node (lf 13355786375) (lf 1728707) (lf 3252619) (lf 13355786375)) (node (lf 1237015) (lf 13893165199) (lf 116561118134336) (lf 1237015)) (node (lf 99517145063557) (lf 15101305045) (lf 99517145063557) (lf 99517145063557)) (node (lf 3557187603) (lf 893005) (lf 3557187603) (lf 3557187603))) (node (node (lf 84122371432581) (lf 1630279) (lf 13087473688) (lf 84122371432581)) (node (lf 17593863929864) (lf 123709085556881) (lf 1597547) (lf 17593863929864)) (node (lf 26940786663461) (lf 123160269373646) (lf 26940786663461) (lf 26940786663461)) (node (lf 828761849185206420) (lf 1859763) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 114910844690577) (lf 936859236700815496) (lf 14362632278) (lf 114910844690577)) (node (lf 4362346521) (lf 46734747664404) (lf 125358687682646) (lf 4362346521)) (node (lf 1925295) (lf 1153045214564843680) (lf 1925295) (lf 1925295)) (node (lf 136902151184537) (lf 141303956119745) (lf 136902151184537) (lf 136902151184537))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4228bc263061d 0xab403d451985ce 0xab61a6831480f7 0x146e10d81f103b9) (w 0xc4204cc09901b5 0x6ec0f3451d87a2 0xc42290c0cb0a3f 0x148e17380cb06b2)) (q (w 0xc6e18d83d90641 0xab2190c35d04d2 0x80424642ad818a 0x7dc1f845258996) (w 0x14a60fd80e68a4f 0xc1a295c3850739 0x7fc292452d816a 0x14c60fe83f28a5f))) (q (q (w 0x149429781fb0941 0x7d40fc84a08a4b 0x14ce1d583f28a5f 0x123426583a70989) (w 0x14de1d483928a6b 0x116422e81fd08dd 0x93418245398a4a 0x122c10084b68a77)) (q (w 0x143c0c2452f8a5e 0x14f6092813b0282 0x77229fc26d0635 0x6c40c2454187b6) (w 0x936126830a8363 0xa1c211843b0869 0xf941f7454382ee 0x151e27784e50a8b)))) (q (q (q (w 0xfc22a4c1c703b9 0x444294454b8756 0xc1a294c4bf092a 0x2bc255454d85da) (w 0xa8c141454f815a 0x138400a45518502 0x7dc1f644e18912 0x13cc08e84be8aa7)) (q (w 0x44c08884c28aab 0x494093816e8aaf 0x14fe1ad853e8ab3 0x3a2211c42302ed) (w 0x9322adc111015a 0x1ac073424d8686 0x118c0fc84aa8abb 0x158605580e88abf))) (q (q (w 0xe5a2b1c2ab0785 0x41c1b4456584a2 0x15a621f84088acf 0xf0a2b5c0010842) (w 0x15b61c98397032a 0xa1c00085690865 0x15be0dd81ce8ad3 0x7922b8c3cf03c9)) (q (w 0xd4c1b645738376 0x10422bbc1070aeb 0x63c2b144118826 0x5041ca8173072e) (w 0xf341c5441383ee 0xd9a2bcc2fb0ac7 0x8441fe457b86a6 0x152605285488afb))))) (q (q (q (q (w 0x12f22bfc3bb07f1 0x8922c0c4c5048e 0xf041fd4583834e 0xe541dc83f88b0b) (w 0x102c20480008b0f 0x102e1a983688813 0x15ea2c4c3bb09d1 0x15ac0bb458b859a)) (q (w 0x1636167836e8ad7 0xa1a210c42102ed 0x8640c244338866 0x6440ee4219843a) (w 0x40406180988323 0xb34169844e8133 0x163e03a80f4843b 0x111a2c8c1010ae9))) (q (q (w 0x7aa2c9c05500a6 0x101400045958186 0xd8c2014405880e 0xe4c12182fa880f) (w 0x31e06380dc8b2f 0xc1a2ccc1bb03d1 0xe5a2cdc08f0652 0x15406e459d84b2)) (q (w 0x16861a583688b3f 0x2020b1c13302c5 0x148c25f408180be 0x7fc1f845a38982) (w 0x169e10083f28b4b 0xfea2d4c20107e1 0x2022d5c3c1042a 0x1bc074407580ea)))) (q (q (q (w 0xfc22d6c2010103 0xaac1ca45af83f2 0x90c18545b1872e 0x16d617683088b67) (w 0xfba2dbc05502c9 0xffc2a245b987fe 0xbcc1ad83188b77 0x16fe12183988b7b)) (q (w 0x78a2e0c385073d 0x54c1d145c3825a 0xf601e80e68b8b 0x32c1cf83cf03d9) (w 0xd6c19c837c8b8f 0x172e03285608b93 0x38a2e6c3bb07f5 0x78a2e7c0e70042))) (q (q (w 0x170a010c0210046 0xd6428c45c3811e 0x174e05a83088ba3 0x9ea2eac3df03b5) (w 0xbb42e945d785a2 0x104620880008bb3 0xf222edc35b0635 0x6440ef45dd85a2)) (q (w 0x1400180d28323 0x177e16883ca81a7 0xc22221c1a90885 0xf6405980e9004a) (w 0xa40c9814a8bc3 0xae015807a8053 0x722014c1250051 0xedc1fa407b8252)))))) (q (q (q (q (q (w 0x72611e82708327 0x96a137c23d04dd 0x8ec12e425b8476 0x56e093815a84bb) (w 0x52a138c3b30785 0x4940a4414b824a 0xf0e1f283ea8293 0x146a1fac3e507e1)) (q (w 0x8d4133451b815a 0x92e119824a84cf 0x4da09cc11f0271 0x7c42ad411f823e) (w 0x1d60878074826f 0x2207c40f0001 0x107c0bb4001881a 0x1036218828682ef))) (q (q (w 0xa1a20fc435050d 0x11042164287886e 0x5de2208176885b 0x106a206c4410819) (w 0x10fc217441b887e 0x621e8000885f 0x103a215c43b0855 0x10ec20f440f8876)) (q (w 0x10562138414883f 0x52148c2910029 0x8ec00a423f847e 0x109e26f80148477) (w 0x52118c2310029 0x90400a423d847a 0xa2e14580148483 0x5214ac2950029)))) (q (q (q (w 0x136c00a44318922 0x10de2678014886b 0x5221dc4d30029 0x135c00a443d8976) (w 0x110622f8014887f 0x5222fc4d90029 0x113400a4491894e 0x4e0098298802b)) (q (w 0xa62226c4790531 0x3c14c40098012 0xa66243844c801f 0x8c2213c485084d) (w 0x4ac120423188ee 0x10c623884308483 0x10da21ac4830869 0x11f421d443788f6))) (q (q (w 0x10f623a843c8877 0x110221fc47f087d 0x120422f444188ae 0x117e2398490889b) (w 0x104a00ac4450029 0xee41cc4413874e 0x6fc0de856a888b 0x3c00984e088eb)) (q (w 0x77a23cc5150012 0x177a243c141038e 0x12a2248c1ab0776 0x4fc0ef44a784c6) (w 0x133e178823a8977 0x92a269c0c303cd 0xa407a44298852 0xba42b4402983c6))))) (q (q (q (q (w 0xb3413d44d785d6 0x53c0aa856a84f7 0xe140a9839e82ab 0xd261a4836889b3) (w 0x136e060809301b5 0x30606081c303cd 0x10620e1c32b0691 0x2ec18340018002)) (q (w 0xd26135827e8657 0x10f220cc0bd060d 0x137e004800f0026 0x31a1b7c2cb06dd) (w 0x48c0f240498092 0xeec1c540c78242 0x48e21282168243 0xcaa10bc0d705f9))) (q (q (w 0x404205442585da 0x15a610683fc8ab7 0x37a000c0010139 0x92a026c04d012e) (w 0xe141c5409d853a 0x15ae018823a8497 0x24009800f0869 0x15ae092856a8bc7)) (q (w 0xe2a26fc4c909bd 0x8f21d8c3af0762 0x3c21f45e58026 0x179e28180130012) (w 0x3722f4c2e905f5 0xa241af45eb8186 0xc24154825c8bdb 0x1405485ef860e)))) (q (q (q (w 0x136c0268408800b 0x2412e40498092 0x13618383090552 0xdb226dc32906d1) (w 0xccc1b445f1859a 0x4a409281da8be7 0x162419983f88beb 0xccc1dd85788bef)) (q (w 0x17e610d85f48af3 0x1796134826d0bc9 0x9f22fdc1530b29 0xc222fec283004a) (w 0xd4c2f945ff8152 0x2ec1ec83068c03 0xe4133460387e2 0x181e06180f88c0b))) (q (q (w 0xdb2304c15703c9 0x1ac249435186a2 0x183616b837e8c17 0xf1a307c06b01d1) (w 0x2c407446118776 0x94218461380ca 0x185e02f80e88c2b 0x8fa30cc03f0861)) (q (w 0xe941f8461b80b6 0xc7415e826e8c3b 0x187e1f282f5063e 0x39a310c2610739) (w 0xe440a54623819e 0xec07446258062 0x6440a5403b81c6 0xe14090414b83be))))))) (q (q (q (q (q (q (w 0x18a617683048c4f 0x1892039c073003d 0x94418241918322 0x14e02985d68c4b) (w 0xc4a2ebc3850719 0x8442e643138192 0x18b605f81e68c57 0x18be182802f060d)) (q (w 0x3da318c1070b05 0x18c2b040f786a6 0x7740e3856a8c67 0x6ec1e9456b83c6) (w 0xc2a31ac239046e 0xdea31bc0b904a6 0x6540a44639822a 0x18f612883088c77))) (q (q (w 0xc7a1bfc2db06fd 0xc7215ec31d057a 0x4341b4463f87ca 0x190e0fc81dc8c83) (w 0x1512269c1bb09a5 0xaa4184464583fe 0x54c2b942a9860e 0x3de08280f68c8f)) (q (w 0x19260ff83ff07e5 0x8d611c82350739 0x69c11cc0ff0449 0xc64021831c8c97) (w 0x193e1f282ed0c9b 0x5c2328c2510725 0xdea329c05903f6 0x93c13f465585ba)))) (q (q (q (w 0x3fc111465785ba 0x196e128830a8cb3 0x14fc007465d816a 0xbc4183453f8642) (w 0x9b432b853e8cbf 0x9c229fc05b019e 0xbc431e46578332 0x198e03782828cc3)) (q (w 0x1612332c06504fd 0x32428f45858426 0x19a60d585dc8ccf 0x8820cbc19704e1) (w 0xbcc326466b834e 0x19be057854c8cdb 0x5aa338c0770109 0x94413e4673829a))) (q (q (w 0x19de13783188ceb 0x18a233cc0b50a99 0xa342f6467b84a2 0xc76179831c8bdb) (w 0xf741cb863b0725 0x19f605186608c77 0xd7a33fc05b01cd 0x2d40ef4681864a)) (q (w 0x50405081de8d07 0x1a1e03780e68d0b 0x10ea344c51d03d1 0x13e400780090026) (w 0x27c055843a8d17 0x6c60d681b08d1b 0x1102347c0310291 0x11b4004800f0026))))) (q (q (q (q (w 0x11d623a81d08d23 0xb3e167810506d9 0x12ea29dc33d0a75 0x14406f44bb817a) (w 0x1a4e1f081de81bf 0x18f234ac3a707e5 0x7e42a2469785da 0xaae155825a8d33)) (q (w 0xb3434dc3330af5 0x1a7e16683668d3b 0xe4a2d0c1010b41 0xcc41b746a1854e) (w 0xdbe15d83808663 0x195a351c25f0501 0xbb431f42b18562 0x195e0fa86848c7f))) (q (q (w 0x187a303c0ff0c0d 0x71c32b400b8016 0x1617880048c3f 0x195e250805d09c1) (w 0xf6c2e981910d05 0x7e405a83ef07b2 0x15c62b8839e8323 0x1a0e018839104b9)) (q (w 0xe14342c2630739 0x178e28785e28d4b 0x31c20284170135 0x2c605886168137) (w 0x101606680a101c5 0x3c00480130029 0xdbc1be441788a6 0x2a4243800486df)))) (q (q (q (w 0x104022831a88a7 0xd541ab8542890f 0xa7c1b44355818e 0x31c0aa429f86da) (w 0xd5e06384d682ab 0x1022208c0c70821 0x31c2074409818e 0x108e0638422881f)) (q (w 0x5da210c0c70841 0x31c2a14177818e 0x126063804889af 0x11d2000c0c70001) (w 0xb1426b40c7818e 0x27c05584e088eb 0x185e20784228a87 0x88a1d0c2650741))) (q (q (w 0x103c20e46a7820e 0xb341e441398272 0x1aae02c80e68d53 0x4c004800f0899) (w 0x73404d444d8a12 0xe24043803707a6 0xfe418785190036 0x8d417e82fb07fa)) (q (w 0xa1a00dc34b05ce 0x4cc0e940378822 0x74400c81388137 0x91401b4019839e) (w 0x9401780e8806f 0xccc2b3413984b6 0x94c059830a839b 0x9160a9816083a7)))))) (q (q (q (q (q (w 0x38a12dc33f06f9 0x22c07442fb813e 0xecc328430f81ce 0xe941ca4389876a) (w 0x5842db812d09da 0xf8a328c3b50766 0x4e405a830300f6 0xf9c23680e9061e)) (q (w 0xe6428a8651074a 0x5940968047072a 0xa3c0c183b702c2 0x54c24f83b50766) (w 0x127c287819f00f7 0x187209cc22d0456 0xbb433b416187ca 0x135a0b2c3e50c9e))) (q (q (w 0x54c328422b8782 0xa4c14786450d22 0x54c2cc422d852e 0x1a4425a80c90607) (w 0xa4c14781ff03e6 0xe941f943b7852e 0x194613185c48b33 0x140c1db859909da)) (q (w 0x4e424f819f045a 0x77a09cc50f0a2a 0x136424f422d815a 0x146a09cc139076f) (w 0x7f428a451b87b6 0x18442f146778272 0xa4c14783f3074e 0x98c13b45e3852e)))) (q (q (q (w 0xe4c1fa82430a06 0x1ab61da83b3074e 0x4e433b85e30a29 0xb4c1e445e3833e) (w 0xa4c14783ff089a 0x105c2f18515052e 0xa3c0cf8139036a 0x97209cc2970526)) (q (w 0x2bc18580e9004a 0xd9c194833309f2 0x1a3c1c94417851e 0xed41d9817b072a) (w 0xf6020803c8bc7 0x4e40bf817b036d 0x143c29e83948083 0xed41d9818302fe))) (q (q (w 0x12d4108822082f7 0x4e609c84c9033e 0x67c09c861102f5 0xcbc1fc41398082) (w 0x143c0cf861082ff 0x10609c8041074e 0x145209cc3db03b5 0xecc1ca40418082)) (q (w 0xf0c2814183876a 0x14f609985d6836f 0x178c28786778776 0x7f4347c4b5093e) (w 0x199c0db46af83e6 0x7dc25a820108da 0x143c0968182836f 0x69c0a985c1048a))))) (q (q (q (q (w 0x1abc26481b7093e 0x146c2d241b787e6 0x6c2cb850e8a37 0xccc1da83b305ce) (w 0x6e0db83ff0a12 0x13b412e82cd0d59 0x1a3c14786330b5a 0xf6408880af0612)) (q (w 0x6c27c85a50a36 0xffc28483f50a06 0x175a00dc46d036e 0x5ac287812d0776) (w 0x54c276849f0712 0x14740f48263029a 0xd2c02080c9062a 0x6dc1ff85090036))) (q (q (w 0x17cc10b8518851f 0xa3c27c833305ce 0x6dc1ff85090696 0xfd4281401b8036) (w 0x79a00dc6af0036 0x85e06481b78a3a 0x69c24f428f8696 0xece096816a8713)) (q (w 0x621dac2110d4d 0x191c0e881e7010e 0x16142e681590376 0xe2200cc2110ae6) (w 0x21e2e6822102f6 0xf6c10580ad0c85 0x6c2648019096a 0x6425a808709ba)))) (q (q (q (w 0x21e00d84c909ba 0x16bc0bdc62b0969 0xe2600d84c9010e 0xe2428785a90bc5) (w 0xe32043c0870b5e 0x18440d3849f0766 0x10602083850776 0x12d424f81410305)) (q (w 0x10400c81530a1e 0x140c06481eb029a 0x132426e83f107ca 0x106043846d0036) (w 0x5ec02081f7076d 0x912043c01b0992 0x13240fb849f034e 0x60c09680410036))) (q (q (w 0x12d2020c0870a1e 0x132402080878032 0x105a00dc4dd0036 0xb341c3834b0222) (w 0x57c24f404189da 0x57e2eb839f0756 0xeec0bdc2cd0789 0x18440af80408307)) (q (w 0x1061dd83850036 0x13e20afc18309d9 0xfe419483330cde 0x1061dd80410a06) (w 0x57c1d585fb093d 0x10600d804108da 0x10602085b90a11 0x127c29986a509d9)))))))) (q (q (q (q (q (q (q (w 0xf9428185c702a6 0x10600d804107ce 0x140c0afc1530b8d 0xe9c24f83ef07ca) (w 0x7ae00d80410a1e 0x91628b83cd0d09 0xd7c0b243898696 0xe2428182970526)) (q (w 0x13b40f583ff0a12 0x6c020850f074a 0x59434d84f882cb 0x7ac1ff8509059a) (w 0x10428783a509da 0xb342ba40418036 0xe2c13a83c482cb 0x7ae1c283bb0a56))) (q (q (w 0xe9c1d5850f09da 0x38a149c01b093e 0x100c2a24297815e 0x1042c184c88767) (w 0x132407f84178526 0x2b401444f98082 0x82c1088329096a 0x89411083f901f6)) (q (w 0x13e423683bb034e 0x1324149815d0a1e 0x69c30840298082 0x14261ac824489f3) (w 0x105c07d815d00f5 0xa4c02084c9034e 0x140a020c02907de 0x13b402083e50ca2)))) (q (q (q (w 0xa4c00d8029074a 0x12d4323849e8053 0x10601481f303fa 0xa426e81f7010d) (w 0xedc03dc0410992 0xa4e0a985b6810f 0x143c1d284ed034e 0x132403d849f010e)) (q (w 0x6e00d846d0082 0x127c25a82110cd5 0x7fc10081f90992 0xbfa00dc0290036) (w 0xcfc1854029848e 0x1ee19785e88083 0xdea00dc01b0a29 0xcd41fc408785c2))) (q (q (w 0x12421943b7877e 0x83c1fd40498386 0x39605980e48387 0x59a14bc111052d) (w 0xad41e2405180a2 0x61600d8184882f 0x862209c01b0825 0x6c2b642198036)) (q (w 0x2600d800888db 0x4a007c01b001d 0x6c02640138036 0x127e00d85e4809b) (w 0x6c225ac01b0a7d 0x2422f401b8036 0x48e0bb81228363 0x5de009800f0361))))) (q (q (q (q (w 0x6c600480130861 0x77a264c1130101 0xe3a26ec129024a 0x21c249438f8776) (w 0x3c0d844ed888e 0xde12480368363 0x104604980970821 0x1322225c1050895)) (q (w 0xce423c44c9815a 0x143e1a685668a07 0xda228ac34b0a31 0x61c1e3451781f6) (w 0xe5401782aa830f 0xf6c0ef802f872e 0x4b433942ab87ae 0x7041e9451b833e))) (q (q (w 0x71409d818487a7 0x4ee10c81dd03c6 0x8661ca824f032d 0x152c1eb8139072e) (w 0xe7a28ec1410756 0xefc115453f82ae 0xce41a080128457 0x15b606485d08acf)) (q (w 0x154a2b9c345042d 0x154e1d381410556 0x154a281c3410a05 0x6841e3455383ee) (w 0xa1415c81c88b2f 0xb7423c41c98502 0x16961eb83968573 0x56a0a1c14304aa)))) (q (q (q (w 0xcbc26b415b833a 0xe9c1f8419d866a 0xccc17382fc8b53 0x16e607f80da8b6f) (w 0xfb22e3c2010a65 0x49c0b545d1874e 0x171c2744127824a 0x8920b5c69508d2)) (q (w 0x6bc0c245e38356 0xea40a141af8366 0x6ce06285b88287 0x37a2f2c3cf0739) (w 0x8cc01b40df8216 0x42e1d283ea806f 0x6e2ac801b02e1 0x7ec23d806f0ab1))) (q (q (w 0x3c21b41fb88ae 0x1452119c0130012 0x92400f45598196 0x73e09781ce803f) (w 0x1a32124c0ab0b1d 0x7d4264458f815e 0x1326100868683eb 0x4ea11bc23706ad)) (q (w 0xebc115413b89ba 0xd5e0fb851c8457 0x221d7c2db0361 0x1a8a26ec2dd05ae) (w 0xb4185451d8486 0x167612c859d005b 0x8ea151c2a304b9 0x95c14c800f0026)))))) (q (q (q (q (q (w 0x6ac22345e984b2 0xee42df45f3834e 0x7fc0fc84a28b7f 0x6460c883f28c57) (w 0x642321c20107dd 0xf440f4419183f2 0x70430b41e98626 0x98c06481e88383)) (q (w 0xa6411f41e982a6 0x32e06581b68627 0x32a0dbc5f508e5 0x2bc18540cb86b2) (w 0x17d61ee839887a3 0x94403783a90509 0x15961d485648ca3 0xfe142803f04f9))) (q (q (w 0x142043c115010d 0x9641cc40518352 0xec30a466b828e 0x91c2bc461581d2) (w 0x39603280e48af3 0xec2339c2ed0631 0x55c2e043b1848e 0x1a3629184c08d0f)) (q (w 0xf8a347c3d708d9 0xc621f1c1290256 0x66c0b3469b84d2 0x66e099805502c6) (w 0x1a6a351c2470495 0xd74306469b86ba 0x179c291868a8c1b 0xdfe1ae837e8d17)))) (q (q (q (w 0x5e06e801701b5 0x73400080350c0d 0x6cc060801701ba 0x12a2000c0c9069a) (w 0xc1201ac44900d6 0x73a06dc5e9067a 0x8fc18c41b3842a 0x82c0f041cd847a)) (q (w 0x494094822c839f 0x8b623b8018842b 0x8b423981f90429 0x6421e4215887a) (w 0x854244422d88ee 0x8560088007001a 0x115a18ac2630629 0xcfc1824215842a))) (q (q (w 0x1a9e154825c8c0f 0xe8a32ac3410ca9 0x7ea132c15904ca 0x7ee10a82730756) (w 0x1c0fd869d086d 0x1a8a356c011001a 0x174421a86af8776 0x10dc356848107fe)) (q (w 0x8540ff83e503f6 0x440038523087e 0x7922e8c457001a 0x442e8843102a6) (w 0x7960dd800d000e 0x1c00886470861 0x163c2a645d1801a 0x162c1c48329087e))))) (q (q (q (q (w 0x115c10a83ff0902 0x10ec2e881fb086e 0x163e008800d000e 0x163c322850908fd) (w 0x7942e881fb086e 0x115c00680070022 0x4400384e1042a 0x7c42fc41e5801a)) (q (w 0x85422b81e508e6 0x82c10881b683cb 0x4ac09285b0836f 0x4940bc839504e2) (w 0x3240f2412b8256 0xccc1b34179862a 0xc14121827a83f7 0x10ec21882ed00aa))) (q (q (w 0x10fc0958333074e 0x34008800702f2 0x79434f83290912 0x10d42bc847c84f7) (w 0x34003801104f6 0x9741468192862b 0x1c1398181060a 0x6061f282ed07c6)) (q (w 0xc540c0832906cd 0x5e421f8489059a 0x34003801104f6 0x18141ce417986a6) (w 0x1c2704181873e 0xfe20c9c00d0022 0xe94095427b865a 0xc560f985f8851b)))) (q (q (q (w 0x11c41cec3ab0a4d 0x4421f85fb07ca 0x10d21f1c00d000e 0x1c008828d0776) (w 0x64c0bc847b001a 0x12260fe853288af 0xeac093819f078d 0x7f40c9817908f6)) (q (w 0x14f421841278326 0x49c00680070022 0x115c21a831508be 0x340038011051a) (w 0x49e0c9817908f6 0x49c21e810d0445 0xc56008800d000e 0x23c05d85b708f9))) (q (q (w 0x84423981e107c6 0x49409483150416 0x10f40c9817908f6 0x340038011024e) (w 0xffc244412583ca 0x4a626c8430824f 0x340038011024e 0x11fa0bcc1250902)) (q (w 0x12041ff85450d4a 0x1c0bc8437024a 0x4421a8011001a 0x185a0c9c00d000e) (w 0x54410780950122 0x58c2b7809b0366 0x4cc24284770336 0x7f421881bb00aa))))))) (q (q (q (q (q (q (w 0x7cc22f81ff0882 0x10d40bc84370326 0x2460068011000e 0x117a04ac1fd0d29) (w 0xffc2a281f30c8e 0xe9c21881250902 0x3400380910256 0x7a423f409b8022)) (q (w 0x4ac1d384310136 0x244146843703ca 0x246008800d000e 0x1c00881f70251) (w 0x6dc2e6409b801a 0x44048843d0136 0x8b204dc00d000e 0x3400380110122))) (q (q (w 0x1c008809b08be 0xa4c21b409b801a 0x10c40d3828d042a 0x26c241812b074e) (w 0x1c0088091087a 0xcfc2124091801a 0xae034802a8137 0x44003809109c1)) (q (w 0xf9418c4007801a 0x461f284e0801b 0x59c0dc812d039d 0x10c40d381e70442) (w 0x7e4074804700d2 0x147c22f80ad08f2 0x54008831f017e 0xa5407f81030d22)))) (q (q (q (w 0x8fc1458291047a 0xff2008c0fb000e 0x1b41404091865e 0x4a60088582824b) (w 0x3040f3804b0381 0x2fc00bc0dd002e 0x49206ec3e5063e 0x5406e82330756)) (q (w 0x8940d581a50342 0x8c421381290862 0xa4411e823b052a 0x44003823f0516) (w 0x2b422f40dd89c2 0x46c10080e90422 0x69c00a843100d2 0x11e411182250356))) (q (q (w 0x374348801106be 0x1c14a82910516 0x7341f284788023 0xa54148828b0022) (w 0x25c2074011800e 0x8ac1fc40158126 0x25e21781808127 0xffc18f864501a1)) (q (w 0x4426f823f047a 0x1c14582950522 0xa54148835f07ca 0x1c1f281cd000e) (w 0xe9423640dd89c2 0xa4406e868a824b 0x4a600382950516 0x904092857f0869))))) (q (q (q (q (w 0x8fc18283290516 0x138409480070476 0xa2c14882950466 0x148c2f34129800e) (w 0x1a2c05d83088257 0xa5406e823f0476 0x4ce003828b0522 0xa2c14880dd0255)) (q (w 0x181a095c007052a 0x10ec003823f0476 0xe242f3412b8256 0xa44095844d01ba) (w 0x4a400382950516 0x4ae1ae864c81bb 0x11b20a8c35b0c99 0x18c21f41638d42))) (q (q (w 0x1a0c184416780b2 0x1a9c2e941798552 0xb6018802c8303 0xc631e82510c75) (w 0x3c20c9c1a70d51 0x17fa046c08b011a 0xd6c18e40f185e2 0x6ce19d83068337)) (q (w 0xdea020c0af0081 0x9426741b7867e 0x10401d80e9060e 0x2bc012c113067e) (w 0x7361d286748383 0x220e7c2bb05c9 0xfea0f4c49f04d2 0x18440cf822f0416)))) (q (q (q (w 0xb6c0bb420f8776 0x54c2b8421585be 0x8be1d385a6845b 0x8c6117822d0915) (w 0xf5c29d82510249 0xa841aa424187b2 0xf241e38205062e 0x39c0cf81af017e)) (q (w 0x46c034858502e2 0x11241e6814d02ae 0x129c33486850746 0x148c25582410952) (w 0x12b425984a508e6 0xe9c29783f107ca 0xffc251822d0916 0x2ac07042058462))) (q (q (w 0x90626c852e8463 0x12c2145c2050962 0xa4e102828d89b2 0x5bc14ac12d0bad) (w 0x534149848b00c6 0x12c414583bb0b82 0x15fc258428b840a 0xa861948293840a)) (q (w 0x9e07480270109 0x122a042c3ff041d 0xa2c1d582bb89b2 0x177a172c2050962) (w 0xeec02f84490352 0x3d403c82e2862b 0xe041b7820b0492 0xc5407483e90b9a)))))) (q (q (q (q (q (w 0xa8414582050962 0x2ac08982e50952 0x112408d802680f3 0xf1c16182d1033e) (w 0x122c2978063078a 0x81425883bb00f2 0x5da013c2e50952 0x90401240798682)) (q (w 0x8142588473015e 0x14bc27c862a8237 0x81404284b08493 0x112401a86708517) (w 0x67c0d582c3058e 0x8340ce83c7078a 0x5dc2e685850b2e 0x148c256835d06b6))) (q (q (w 0x44c1dd84b3094a 0x12ac124828b0946 0x81425881130236 0x33422f411b8526) (w 0x97c2954249819e 0xa4e124831b0517 0x14ac253806f0575 0x9c08d8293095a)) (q (w 0x5c2150c2050962 0x1844245819f0756 0x53412082a102a6 0x12b429585c1094e) (w 0x12c4013811b0526 0x4642014027840a 0x12a429980810892 0xe24245852f05a6)))) (q (q (q (w 0x12bc1dd84d9078a 0xfaa040c4ad004e 0x25c210411b8756 0x54e0a98688812f) (w 0x852102c0cb0959 0x9061be838106b6 0x90419c837f00f1 0x12442248079822a)) (q (w 0x892120c4b10946 0x69c03c84490212 0x9041f583a70916 0x128c1f2802708b6) (w 0x112407e85ea8483 0x9c22d805500f2 0x1561ff81fd0916 0x122c013864b08b5))) (q (q (w 0x3f62fd845a80f3 0x42c2dd80550951 0xf941ff84d90962 0x1562dd81fd0916) (w 0x12a2149c28d0915 0xa4c1d282a18a12 0xa8215dc055095a 0x15425682bb024e)) (q (w 0xa841ff85308543 0x12b40af848a8543 0xa3202ac2a100aa 0x122a0afc4a902c2) (w 0x12a41f2815f0a96 0x16c04f812882bf 0x12a407385cf01c6 0xa36082836a8253))))) (q (q (q (q (w 0x14542a742a185a6 0x2fc150803501d2 0x12b41a581110252 0x204258403582be) (w 0xccc255854f0cb6 0x12a40af80350652 0x122c0ff80fc806b 0x1472040c4b703fa)) (q (w 0x112412582ad00da 0x12a401a82d308b6 0xfd42568389078a 0x122c25880810776) (w 0x12a201ac4b7045a 0xeec01a83ab02f6 0x8b424584b70962 0x1a3c1578304806b))) (q (q (w 0x12a425582510a6e 0xf9425683890a46 0xe9c1f883d707b2 0x122c04084b7006a) (w 0x68c1e54035845a 0xd402a84ae8103 0x36c0bb4035896e 0x13c025840880ab)) (q (w 0x112433484a88097 0xa940bb821505ae 0x12bc19c80350946 0x13c1618576809f) (w 0x19ca027c0350946 0xf7409240db87ca 0x186a07ec63d04a2 0xb141b3412580ca)))) (q (q (q (w 0x16342244129869e 0x9bc15f807580ea 0x18bc0278329019e 0xd4251810705da) (w 0x94c2548027095e 0x92405984b70b6a 0xd7c160807482bf 0x12a40af8319064a)) (q (w 0x94c194804f020e 0x16d431784a3095e 0x12dc01a83e5004e 0x13e12480b305da) (w 0xbdc2a78681060d 0xf9431f8027057a 0x13e176804f096e 0x904254811b00f1))) (q (q (w 0x1d601a84a307ca 0xe940afc52b0961 0x122c1d3815e8347 0xf0c0d184a90b3e) (w 0x128c027845b021a 0x2fc06d825f006a 0x57e03a84af0c7e 0x12a41d2811b0525)) (q (w 0xd4251810d0be2 0x1d4257815f068a 0xf94027845b0786 0x2fc2f281e6809f) (w 0xbb4006863f04be 0x1d61218626801b 0xdc402a83050962 0x100c006835b06ba))))))))) (q (q (q (q (q (q (q (q (w 0x36027803505da 0x8f2027c5ed04b9 0x36c327863f0116 0xd6c1ae817680ab) (w 0x3600684b68117 0xbb431780550a99 0x12a4056846080ab 0xeec2b1802881b7)) (q (w 0x10b421c4029848e 0xad40d582d504ce 0x14ac1e283c70072 0xe61dd8385073e) (w 0x29605280b701b9 0x2de27d85230a09 0x46e174832f0645 0x2ce05180b30521))) (q (q (w 0x57e19b833d0361 0x51c0ee81c701b9 0xcb423a417783c6 0x68e14f836906da) (w 0x11e2041c1af0105 0x16ba0d5c337067a 0x7cc2dd41af87ca 0x5461798150842b)) (q (w 0x60200cc6350031 0x2406e4181816a 0x9261f2839c8483 0xd2c1b480d70621) (w 0x2bc08885ac81af 0x79e10381e684a7 0x81e16d82df0465 0x602119c52309c5)))) (q (q (q (w 0x148c11784e30976 0xfbc1ed83d90a8e 0x6720c0c4a903f2 0x17342bf8417041a) (w 0x14ac3438611034a 0x6bc1d384e90b12 0x1334275852309ca 0x138c25483ff097a)) (q (w 0x8bc05a8024845f 0x8be25481f908f6 0xec07480230265 0x152406d811303c6) (w 0x12a40fc80d50416 0x8bc24981a70442 0x8ca06dc3ff097a 0x36c2a381810322))) (q (q (w 0x197a06dc4a903f2 0x7e41f74133814e 0x69e19f80548303 0x8c2084c1090bc5) (w 0xcfc31b406580ca 0x8c632a81e8845f 0x97617783370c49 0x326064834b02a5)) (q (w 0xbf417482eb006d 0x33c33f41538602 0x3600684aa84cf 0x10a208cc1190ab9) (w 0x10c06e4293881a 0xa7e07385cb061e 0x135c215817f0139 0xe7a04ec29d0846))))) (q (q (q (q (w 0xccc006414f829e 0x9e61688278801b 0x128a049c19d0125 0x128a03cc03500f2) (w 0x9c22d80350472 0x5600a8422853b 0x68407f80c3002d 0x1294259829d034a)) (q (w 0x9c22d80350946 0x159c1bd429d8952 0x93c008808b022a 0x9b413484b104aa) (w 0x1b414182850516 0xeac084844905c2 0x32c256829d00f2 0xd4251802708b6))) (q (q (w 0x1b6083840a804f 0x36013800d095d 0x128c013806d095d 0x36102800d006a) (w 0x202013c5170b59 0x6241e340358782 0x3425b407987f6 0x20614c81e8801b)) (q (w 0x3a045c0450501 0x135a095c1510256 0x86c00641898342 0x81608b825a8343) (w 0x194070805b01b9 0x101413380dc80b7 0xec06e40658c26 0x93e29184fc81c3)))) (q (q (q (w 0xc2a12dc2df0701 0x2a40f042698c2a 0x1a4c18340a9838e 0x192427e429983f2) (w 0x604006429d88ca 0x101401080e08303 0x44409b80ad0436 0x38617781b28043)) (q (w 0x3209bc0af0929 0xec00841b3815a 0x7e420280ad0162 0x13742fe4011801a) (w 0xa8629184948437 0x13f2004c0090625 0xb434942ad8196 0x902016c419017a))) (q (q (w 0x159c19c8241801e 0x4c12042bb8682 0x90608a825a8027 0x9042e4837f0025) (w 0x82c2e14241822a 0x91c2e68029071e 0x91e199857e8053 0x12fa004c00f0011)) (q (w 0xb342c8425b8132 0xb0616e8012857f 0xb1600681f70a8d 0x3200ec01d0525) (w 0xa7c331429383ee 0x7d406d42d180de 0x4d404e41f5801a 0xf1412581c3082e)))))) (q (q (q (q (q (w 0xeec29585d70d0e 0xa0a04ec5ab046a 0x1bc2ab829f06e6 0x57429c845d02d6) (w 0x134c09383ab06c6 0x4d609384c7013a 0x175c105812d0271 0xfc426283bb0b9a)) (q (w 0x4d400681f706ae 0x184209ac1270756 0xeec2e085d70a36 0x11a410b84fe8387) (w 0x7dc1d581c2842f 0x7d41ab8249042e 0x4d400c8345001a 0xfc40b48082826b))) (q (q (w 0x8fc103817d00fa 0xb409d83d90d26 0xcfc05d832b01c2 0x1f608a81f708a6) (w 0xe9c14d803909d1 0xd6c1ae83f10026 0x138c29184e507ca 0x3422781f700fa)) (q (w 0x1c1b180190212 0x2542744083826a 0xffc0fe8117041e 0x20e09a8083097a) (w 0x12f41ff820f02d5 0x80406d81130032 0x4d404180db88c2 0x4d629184e48107)))) (q (q (q (w 0xcd401c413b89c6 0xd8c1ff84bd0afe 0x5ac26982c482d7 0x15120bec4e30466) (w 0x80429184e502d6 0x5ae271817d08c2 0x4ea0bec0190979 0x13a41d383f107ca)) (q (w 0x5f4006413b82d6 0x4ee09d81f703fa 0x11ec084807d089d 0x64006407d8276) (w 0xffc102407d80fa 0x4ec041807d097a 0xffc08e820e80fb 0x1f603e80da8107))) (q (q (w 0x1bc14082430715 0xd5c0e1846881b7 0xeac00c800d03ee 0x640fa413b80fa) (w 0x67c1e4413b8276 0xb0c06e803d02e2 0x44c16885cb061e 0x5ae03e83ab00de)) (q (w 0x36a0bec2490d19 0x36e1c283bb0516 0x4ec22e853902d5 0x4ee03e812702ba) (w 0x4ea0b5c33f0265 0x70c27f419f89a6 0x7dc1ab82490ada 0x1f41d5819f001a))))) (q (q (q (q (w 0x70c27a419f8276 0x70e1d581f706ae 0x70e0e185210019 0x340938019097d) (w 0x67c0e184f10492 0x67e19f812780fa 0x70e1d581f70c05 0x70c0fac4d30019)) (q (w 0x1f4093813b033e 0xb0c146845080fb 0x10c3298283036a 0xc3c06e8353007a) (w 0x10e03783ab0992 0x574037862d0a51 0x49c3338462824f 0x10a093c4f10376))) (q (q (w 0x148c0fe84650222 0x18740a1816109a6 0x49c127833303fa 0x3403e81fd02c2) (w 0x49e12d85388087 0x10c26185a302c2 0xd5c03e815d001a 0x340ae81268087)) (q (w 0xeac1f884bf02fa 0x130c25f868d07ca 0xfd427e412780fa 0xeac03e80990a46) (w 0x93a04cc12703fa 0x2640068249048e 0x9ec00e409980fa 0xb2c164824b0bae)))) (q (q (q (w 0x13dc27983bb078a 0x7603e809909a2 0xccc17380d70b6d 0x13d4199855a8133) (w 0x10c03e801d0a0e 0x7f41d583f4803b 0x16dc047802681af 0xccc06b84ff0696)) (q (w 0x49c021824708d2 0x5342e04027803a 0xa5403783ab02de 0x35e28384670776) (w 0x9c27a80db08c5 0x49c0fe801d01ae 0x761d5807d0086 0x16bc0e480030061))) (q (q (w 0xe9418483d9024a 0x16f2013c67d04a2 0x3fc246403187ca 0x35e0f9800c8087) (w 0xc1206dc0cb092d 0x14e2093c15f0bd2 0x8542a2800d09a6 0xffc10f80cb092e)) (q (w 0x53612284928287 0x57e0a181010931 0x3a402f8105088d 0x3ec0a184990156) (w 0x99c28c849680bf 0x46418780bf01ba 0xb341b2849300d6 0x15ec07d81430932))))))) (q (q (q (q (q (q (w 0x14e402f8105088e 0xccc10f815f08b2 0x126202fc1430932 0x17e02f81430c02) (w 0x3a2035c1910019 0xd9c05782cd0c16 0xd4c22c8539088e 0x87c1948101020a)) (q (w 0x17c24a81430932 0x2bc134410581f6 0x126a08cc4590a72 0x124c12680fd0c4e) (w 0xc2c24b82430712 0x40408c40fd8a9a 0x414099821f01f6 0x17c24a81430932))) (q (q (w 0x1264194840a820b 0x1162082c143020a 0x3f405780bb03ea 0x126402f8495020a) (w 0x56400a405f8286 0x17c250401582ae 0xef40c3838c81fb 0xa142ce8618820b)) (q (w 0xc1417883dd04fa 0x3841d7411984a2 0x2bc12b837b01c3 0x111c22c8041067e) (w 0x126407d810301fe 0x10940064041892a 0x17c00c848c8267 0x116406185b88287)))) (q (q (q (w 0x23c0a1800d015a 0x320afc05f091a 0x26c00640bb8176 0x5f607e848c8137) (w 0x2ea0afc15f0941 0x12320c3c48d0422 0xccc036c05f00da 0x12320cfc4950323)) (q (w 0x320e1c05f0a1e 0x123419980ad0afa 0x1232056c13700be 0x125402f81870cb2) (w 0x2b605684590322 0x67c2a6832900d9 0x71c006406d815a 0xfc41c8814a826f))) (q (q (w 0x14b418583d907c2 0x342978299005a 0x52e19981c2805b 0x123408384db0059) (w 0x52c24a834d00be 0xb40008458805b 0x17c2468107091e 0x125c02f848d076a)) (q (w 0x32000c0ad00da 0x7640b8402d83e2 0x7e400640ad82da 0x52e0ed800c820f) (w 0x320b6c1df0019 0x2d4006419183ba 0x67e0f0800c816b 0x320e1c1e30019))))) (q (q (q (q (w 0x2f400640a18142 0x71e0f7800c817b 0x3209fc13f0019 0x50400641c5838a) (w 0x51e0a3800c8283 0x5220ecc1cb0405 0x104c00641498396 0x76e2ec800c8397)) (q (w 0x320eec5d50019 0x19740064005800a 0x7862b5800c83bf 0x320f1c6990019) (w 0x187c00641ef8cf2 0x2c6058800c83e3 0x3209cc1390019 0xaac00641f38a82))) (q (q (w 0x7de2a4800c83eb 0x320fcc5530019 0x6bc00642038cd6 0x81610a800c835f) (w 0x32078c0f10019 0x5dc00640a5814a 0x196032800c82ef 0x32054c0a90019)) (q (w 0xa400640218042 0x81e195800c8053 0x4a006c0ad0019 0x35a056c33b0686) (w 0xb5c160421589a6 0x172415c8380842f 0x17d2119c60d0a06 0x2f401983090562)))) (q (q (q (w 0x3c607884e1028e 0xc7a0a3c2ed0a75 0x4ac068819b0102 0x176c00740818d36) (w 0x8ec067826d0642 0x74c05181e5060a 0x3e0a382ed01aa 0xf94068c4d308dd)) (q (w 0x29c040800f0136 0x15340a382ed001e 0x1604090400f867e 0xf6c0b64081898a) (w 0x8540ff84648243 0xea40a0839a8257 0x41c0908180828f 0x11fc05a80248303))) (q (q (w 0x1abc2784025820e 0x35409d84ff004a 0x9426c8496804b 0x96282801909fe) (w 0x1304095808309fd 0x125a012c505004a 0x59c0e54083845a 0x13041eb801903e2)) (q (w 0x8041d3829d07e2 0x3541b180250106 0x4ae20180258a0a 0x4ee05786330bdd) (w 0x66e01283b509f9 0x169c0c083d902f1 0x5e62e380b50c86 0x7e4199857f09fd)))))) (q (q (q (q (q (w 0x171c0cd817909e2 0x13f426085050256 0x8042d4412b804a 0x5ec27241798a0a) (w 0x5e427f83bb0a96 0x1414100802509fa 0x83c04a84fe82f3 0x256282812b0402)) (q (w 0x59e071809f02cd 0x39a0c0c0d30b9d 0xb3c228416782ce 0xd4c037806909ca) (w 0x3da0cdc02509fa 0x6d4104845101d6 0x5c400d82270452 0x66c187843f007a))) (q (q (w 0xf9c0c08167017e 0x80401284fd012a 0x5e41ed83d50256 0x20c09581110a0a) (w 0x9601d81768037 0x18f201ec1b301d1 0x6640194083815e 0x3f2019c1450732)) (q (w 0x194413f825f0b8a 0x1c128867d024a 0x76406980e4812b 0xe94135823d012a) (w 0x1944128827f050a 0x1c176867d024a 0x2541388202812b 0x9ac059823d0066)))) (q (q (q (w 0x49413f83dd0512 0xce128867d000e 0xbbc01983430011 0xce12883d10cfa) (w 0x14dc09e82a704e1 0xcc1ee82510aca 0x16c05f8302812b 0xff410884cb0222)) (q (w 0xf4401383290942 0x19f40038251015e 0x31a02dc09505da 0x4bc09883cf029e) (w 0xf22059c1d703a2 0x128422a81a90586 0xa94013800905b2 0x25402d81df016a))) (q (q (w 0x1c17782ed0066 0xb641a440098cfa 0x260048082804f 0xd82019c0cb0a09) (w 0xf1a013c057004e 0x1440d4812d088a 0xea4250802708aa 0x1384182803f07ba)) (q (w 0x6dc117833f02d6 0x85c00780fb04a2 0x24237850b04ba 0xfe0538660804f) (w 0x242378101004d 0x15c01f80dc804f 0x1684282405180c2 0xca4004846f0d2e))))) (q (q (q (q (w 0x195a02dc33f0a16 0x16c04780b901be 0x11bc19f850b007e 0x36202dc4550012) (w 0x3140238027011e 0x14402d867b0a0a 0x16c185800908de 0x1a5a013c05104a2)) (q (w 0x3c2023c5050176 0x85c13f81ab04d6 0x146013825104ba 0x16e12880bb0615) (w 0x3405e808b09c1 0x65c0c7819f0152 0x15941ef82af04e2 0x9441d48141028e))) (q (q (w 0x324237400d804e 0x1284028850b0012 0x3602d8047001a 0x13424d81870b99) (w 0x17c1ae835b024e 0x1b424c800f05da 0x1b424c81a70942 0x9e2007c4a108e2)) (q (w 0x98c08a84470b26 0x9e00784970926 0x11e04385f30449 0x128402f848d004e) (w 0x44c22c402781f6 0xb7c0704027804e 0x89411185f3030e 0x136250805f091a)))) (q (q (q (w 0x40c24d86a509d9 0x9c1bd804d0082 0x125c02f848d05ee 0xcfc2508363001e) (w 0x9c0008498804f 0x148424b40278942 0x106250806b001e 0x3c24b8573004d)) (q (w 0x462020c04108b2 0x1041b88373074a 0x9c25080010932 0x189c0c385b2809b) (w 0x10402f83710b9a 0x128401380010932 0x126c026814c8083 0x125c01383450082))) (q (q (w 0x64008400f801e 0x4432c84588023 0x125c2508447022a 0x126424982450cd2) (w 0x3c24a83fd0666 0x6cc30785f2804f 0x44c00c82210a5e 0xccc24c865908b2)) (q (w 0x9c007849507fa 0x14bc0d98024804f 0x12c00f40258226 0x6c41598092803f) (w 0x7c2498087064e 0x108420d8409023e 0x5640ab801500ee 0x3040848571088e)))))))) (q (q (q (q (q (q (q (w 0x3cc03880eb0236 0xe1c247849d01ea 0x9422c820d0b0a 0x1264013820b0422) (w 0x125424684a10002 0x8e200fc15f001e 0x116400f81150be6 0x12641058211004a)) (q (w 0x12342508001004e 0xb340fd401f81fa 0x9e1a98498804b 0x9ba020c2c70789) (w 0x6c41f2803102a2 0x111c31c82df05b6 0x128402f848d0cd2 0x7c1a2802704e6))) (q (q (w 0x11640218046804f 0xd140a184030a5e 0x17c2468161003e 0xf9401384930216) (w 0xd6424b40278942 0x177200fc01f004e 0x128400884470be6 0xa82008c1130926)) (q (w 0x4424b4027801e 0x15a400a4011804e 0x15c40ac858502a6 0x3c24a848f093a) (w 0x124c194801108b2 0xd0419c81b10566 0x162a008c17d003e 0x124c00884990652)))) (q (q (q (w 0xe940d74011803e 0x600084a0802b 0xa0c17a8057047d 0xaec118869b0436) (w 0xde408484470672 0x1234085837106ee 0x128402f83a507ca 0x9c24b801f08e2)) (q (w 0x116400880010932 0xd0419c81b08063 0x10e0008499003e 0x33421882550cc9) (w 0x10c0f482d70642 0xc425a83410672 0x424c8027092e 0x46238801f0022))) (q (q (w 0x7e29780190a49 0xc3400880390935 0x3c24a857f066a 0x3f4246800104e6) (w 0x1252000c0110936 0x124c24d800f0d5e 0x606d80010022 0x3e27583b10a19)) (q (w 0x4c405981550741 0x75c1e781bd037e 0xe9c1ca401183a2 0xc60b98000804f) (w 0x2010c02d0041 0x8400d402d8282 0x28409b816c8043 0x10e1f285a88073))))) (q (q (q (q (w 0x11e06680cf09c1 0x82026c5a90001 0x8c06e40218196 0x2011c03b01d2) (w 0x17dc273405180b2 0x10c03e82f7003a 0x148c00d81ff043e 0x4323802080af)) (q (w 0x37406682fa80b3 0x16202dc5cb04ce 0x334005405780ae 0x17e06786aa8017) (w 0x402f863301b9 0x9cc00580210c8e 0x7fc291801b00ae 0x7427140578222))) (q (q (w 0x6c32484f30712 0x7fc10f8043074e 0x8b4000405f80ae 0x1554107405f80be) (w 0x1ae0bd84e280c3 0xeec29e80010b8e 0x15c02f84f50042 0x13d40ff821f00c2)) (q (w 0x1aa030c05700be 0x13cc02f84f50776 0x18602b806107fe 0x403082730039) (w 0x17c27a83bb0a7a 0x7602b8021043e 0x874146405784a6 0x3a41948069089e)))) (q (q (q (w 0xf6408880af060e 0xe241a584e90b52 0xeec02b801d03fe 0xbb4088813a80bf) (w 0x7fc02f801b0086 0x17ba021c057003a 0xfbc2f083d9015e 0x74283811d07fe)) (q (w 0x75202fc3bb03fe 0x232030c3fd0b36 0x2bc01180e90056 0x1841058111052e) (w 0xe4c0dd812d027a 0xe9c1eb83d9004e 0xee4021805f0b52 0x15c00e81ff0042))) (q (q (w 0xf1416685068047 0xfbc2d483ff09d2 0xc1c12183d90c4e 0x2bc00e81ff0616) (w 0x8c00e83f90652 0x200ec05900ae 0x62c0c4402382de 0xae1008000804f)) (q (w 0x2021c1ad0001 0xeac0004057874e 0x17e1d4800080b3 0x2030c1fd0001) (w 0x1bc0004069838e 0x18e031800080d7 0x202ec05d0001 0x19c000406d827e)))))) (q (q (q (q (q (w 0x1be0b4800080cf 0x522000c2930001 0x5741d6407182ba 0xe5c0ca807080ef) (w 0xac1f840718726 0xd4c320407d87ca 0x1f602b807c8107 0x21e02c800107e1)) (q (w 0x22e02c806107e1 0x1c2046c25903b5 0xb40b6407187ba 0x162978005026e) (w 0x3a2049c2c30399 0x56c011409580c6 0xe406e40a18062 0x1be028806300de))) (q (q (w 0xc12053c05907e1 0x1c61d2825100e2 0x2a6028806301b9 0x2be0c781950061) (w 0x1582059c3f70789 0xb241a840b98222 0xf6089803c817b 0x11601180450141)) (q (w 0x2fe230857908d1 0x12619880bd0091 0x1ee03d85bf02fd 0x5da017c1dd005d) (w 0xaa205ec1a1014a 0x42060c2ed016a 0x4616680350166 0x172c133830f01b9)))) (q (q (q (w 0x2ac06e403580d6 0x2a431140b3819e 0xfbc05180dd06ea 0xbb402a854d0c5e) (w 0x28e003802b07ca 0x31625f83330985 0x42a063c0610a89 0x4425e40d387ca)) (q (w 0x189c26285350cf6 0x15341e18243011e 0x12e406284030c52 0x6419484c3098e) (w 0x19ec0088460818b 0x8d423584d908d2 0xca42a6808f09a6 0x23e26984668023))) (q (q (w 0x13402740118022 0x18bc00880610116 0xca417680550c52 0x4600380c507ca) (w 0x13427a81830139 0x191c030833309ee 0x314008808f07ca 0x22e02c83f28023)) (q (w 0x31a008c01101a1 0x23e00880d107fe 0x23c062c4d308b9 0x110c1e4408f8032) (w 0x9041c082c309a6 0xca406883ff022e 0x640628011011e 0x23e03180468023))))) (q (q (q (q (w 0x3a407180cd0151 0x31600880190a4a 0x142c199866f09f5 0x39a063c0110652) (w 0x2ac2a1804700a2 0x31c08e8525018a 0x191c00c84cb0022 0x31405980e680a3)) (q (w 0x2a4166857501f6 0xfc402c800b097a 0x6426183e50056 0x191c0088051003a) (w 0x44c01a80808157 0x28c26284bf070a 0x74194802b00fa 0x4402880ab0c8e))) (q (q (w 0x14fc04b40118032 0x1460038184806b 0x152040c0070521 0x1c0e04055800e) (w 0x38c04f80a8800f 0x2a405c409781ce 0x44404b80cd008e 0x34406a853901a2)) (q (w 0x11e32380190996 0xfaa04bc2bf09c5 0x15fc262409f80ae 0x13400c85388147) (w 0x44269857f08d2 0x2a6323804707ca 0x1f400e80190145 0x4605480470022)))) (q (q (q (w 0x11e04080cf0579 0x22a008c6470021 0x212040c06107fe 0x440194085822e) (w 0x11ac00e84c68067 0x11a400e84c48117 0x118c00e84be8147 0x2ae00d84648153)) (q (w 0xa1418283dd02c5 0x18dc03840b384a2 0x19c02e80dc80e3 0x72413580ac80cf) (w 0xfc03380b30502 0x12f201fc05904a2 0xe2400ec461003a 0xab40558033076a))) (q (q (w 0x28a02cc01109a6 0x9cc269808b013a 0x440198059007e 0xfe00882ad076a) (w 0x17141b3825f0125 0x19dc05180710652 0x2ac01f80590696 0xcc2698011055a)) (q (w 0x15c1f9403f8032 0x181c31782a280b3 0x1841c083ef07b2 0x16419f811707fe) (w 0x1a02cc3ff00c2 0x164269845d0a72 0x16600c8033007e 0x162003c02b000d))))))) (q (q (q (q (q (q (w 0x20422e402b845a 0x19dc0514007800e 0xcfc019800700e2 0x64269802b007e) (w 0xcc26980a8800f 0x134c2324007800e 0x1c29180110036 0x148c05540078032)) (q (w 0x1409080468023 0x2405a802d0a5e 0x16003808d05da 0x132004c04300a1) (w 0xf9400cc0070002 0x374192866c8057 0x23409080390026 0x14bc00281ef0182))) (q (q (w 0x1c016846f016a 0xe52002c0cb0156 0x8b4002401383ba 0xce15f84ee800b) (w 0x34002809b0a16 0x160658505000e 0x400c80bb0241 0x8b40038005005a)) (q (w 0x37403180a0800b 0x1c297846e801b 0x154403f81ce807f 0x8c02284870506) (w 0x1ac032800d0062 0x1c016803900be 0x15a401386a88047 0xefc0948025068e)))) (q (q (q (w 0x13bc19982cd078a 0x8d400284fb0a26 0xd8c055803f0046 0x132a011c22d08de) (w 0x1c011846f0042 0x63405780128047 0x4e003802d0062 0x8c002855909f5)) (q (w 0xc400980088047 0x2f40a5805d038a 0x1a402f802d0342 0x7742c34009800e) (w 0x10440a94013800e 0x1419984fa804b 0x8c00484cb0106 0x13ec0808048804f))) (q (q (w 0x9c11a8513000a 0x8e01180330046 0x372013c5590155 0x6cc087803b0162) (w 0xbc0e14031800e 0x88c1058012805f 0x13c40c9807c8027 0x138a019c0050712)) (q (w 0x1401984030b32 0x118c054821f06c6 0x1c01180050abe 0x1c002802e8067) (w 0xee0c98460805f 0x27a013c0d3004d 0x2ac1f281e30076 0xd8c20180270a46))))) (q (q (q (q (w 0x8c0198007043e 0x402b802e804f 0x168a017c007005a 0x1c0108005002a) (w 0x540b2801c802b 0x112a01dc0270046 0x41c010800b0062 0x5401d8011000e)) (q (w 0x2e01180270066 0x1c06b81610021 0x4434e801c8023 0xcc013800b08ba) (w 0x8b4000400b8046 0x13c2008c00702c2 0x2c0088005051e 0xccc00940118046))) (q (q (w 0xb40008011021a 0x1c011800b074a 0x87c2034011845a 0x402b81f507da) (w 0x140088023005a 0xba008c22d000e 0x4e00380090342 0x140b080c909e1)) (q (w 0x25c003801301ae 0x4e00284bf000a 0x58404c80090981 0x4400980070002) (w 0x100a008c0230016 0x682009c0070342 0xd8c0094015800e 0xb40fa809f005e)))) (q (q (q (w 0x1c000800500ae 0x2c2fd80230022 0x46003814a8017 0x35a00ec0070321) (w 0x1c0e14023800e 0xce00380ba804f 0x76a01dc007023d 0x1c0ee403f800e)) (q (w 0x11600381328087 0x4e2023c00703c1 0x1c0f94049800e 0x1460038122809b) (w 0x7da02cc00703e9 0x1c04d405d800e 0x18e00381ae80c3 0x81a032c0070409))) (q (q (w 0x1c0834067800e 0x1c600381b280d7 0x29203fc0070169 0x1c0144081800e) (w 0x600380008053 0x82016c0070059 0x1c0344021800e 0x1b6003806c80d3)) (q (w 0x1ba01cc0070071 0x1c01e406f800e 0x1e0038086807b 0xe402f84b50019) (w 0x1692006c02d003e 0x5a024c0490432 0x30c07f859502ae 0x21e00081608107)))))) (q (q (q (q (q (w 0xfb2045c00b0a16 0xbc02b80010026 0x2c045850b07ca 0x14279824f045a) (w 0x21c237400b8016 0x1152006c00b001a 0x132c27786690062 0x8400f807d0072)) (q (w 0xac006846f005a 0x4540848454801b 0x4e10f84010466 0xac00980090995) (w 0x10a004c00d0016 0x2e048807b0416 0x16fa009c5850105 0x188402082770706))) (q (q (w 0x4a017c2c704c2 0x1e2018c513046a 0x22201cc19d0456 0xde17f803701da) (w 0x8dc025805300e5 0xec01b82eb05f2 0x7b40ab803902ea 0x107c20e84330186)) (q (w 0xa1c0128411082a 0x5400881b9076e 0x1a4017800b04ca 0x144c27780310996) (w 0x141c3800909f6 0x34015802d046a 0x19427d4009845a 0xf5c024400b897e)))) (q (q (q (w 0x17c006c0010032 0xb400284e309f6 0x17c016800c8023 0x1400480b6801b) (w 0x940068134804b 0x2611680090022 0x15c00080590031 0x9cc002802d004a)) (q (w 0x38a002c22d0012 0x1c4089803d011e 0x84c00b4009803e 0xaf4077804c801b) (w 0x3bc04a401181c6 0x33c066804701ba 0x1fc17680ad0022 0x11bc00f803f0cde))) (q (q (w 0xadc01a40118c62 0xe1429581e701f2 0x69400285110a26 0xd4c32c810d044a) (w 0x13ec00882bf0186 0x91c265850b0a0a 0x46002850b0a22 0x20406e806d004d)) (q (w 0xccc02284fa802f 0x4041a983690652 0x1414285802108de 0x68c27240118022) (w 0x1340dc80a70c12 0x82c1068213003a 0x140426a80010446 0xd4c00d8465021a))))) (q (q (q (w 0x42a240198066 0x91c00c84f08037 0x6c260800509fe 0x13f200cc0110806) (w 0x4400080190766 0x6e1f280068033 0x91c194804509c5 0x7600284e90afe)) (q (w 0x1417680330bdd 0x842c88462803f 0xafc00280be804b 0x74166801f004a) (w 0x5402e80170006 0x6400d80210002 0x13c02a40038022 0x14176862f0c52))) (q (q (w 0x5401484f2802b 0x141c273857f0652 0x4400d80010006 0xf640334003800a) (w 0x13942bf80a70652 0x13fc12384f10002 0x13f41dd817b000a 0x14008800309fe)) (q (w 0x184000c0cb045a 0x2600480008007 0x16a008c06f0079 0x8b400440158226) (w 0x52004c46f0156 0x24055800100d6 0x2b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224),(1,1761493),(2,229),(3,136905708085288),(4,16643702808),(5,1013428127886114880),(6,2150116177182487105574375717543958),(7,125357748215893),(8,1049462420584734760),(9,477421697105403929),(10,110511186952216),(13,136903627710504),(17,16711688377),(26,32040150168978573941489708),(40,3910998007541573992492),(49,136904768675993),(50,136904298913985),(53,16711622809),(58,1613925),(59,128108407095337),(66,1121520015226896485),(85,14362001432),(101,87),(130,6778798125),(132,4362280977),(245,827465),(278,41),(281,9445849982156366487712),(282,67),(489,6577340475),(661,827462),(671,802863),(703,827484),(742,827452),(776,827440),(787,827460),(788,120960709206212),(805,4362412057),(812,4362567705),(835,827439),(849,59380406591561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x18c00a80770021 0x400480ab00d6 0x7ac2304011800a 0x44234822d000e) (w 0x1400480ab07ca 0x408a8232800f 0x13ba004c21f0802 0x42422a80090026)) (q (w 0x2600382350a26 0xe1432c853f0019 0x13dc27a84e30186 0x3600280ff046a) (w 0x8d4286801309d1 0xad401a4011800a 0xe1429586a3078a 0x88c109820d0776))) (q (q (w 0x3a009c00701fe 0x340088013000a 0x2400d80070006 0x189a001c0070c96) (w 0x83415a803504ea 0x18442e683c5034a 0x13fc1dd83850a56 0xe00280030a02)) (q (w 0x1428880650989 0x2603a8628800f 0xca400486a30015 0x132c00d84bd0afe) (w 0x400180070776 0x15fc1948008801b 0x142004c001000e 0x4142e682f907a6)))) (q (q (w 0x1a1c1c285130c4e 0x194004800b000e 0xc003857f0002 0x1e116800d0002) (w 0x1414011808509fd 0x1c00080030982 0xcb000a 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h14 h15 h27 h28 h44 h51 h52 h56 h58 h59 h62 h63 h64 h78 h91 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u191 := (R (R u63 (R (R (R (R Z3233 u31 31) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3329 u206 206)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1440,(R (R (R Z3312 u120 120) u126 126) u127 127),(R (R u1 Z18 1) u5 5)⟩,⟨Z401,(R Z1868 u108 108),Z4000,Z401⟩,⟨(R u15 Z784 15),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4127,(R u15 Z784 15)⟩,⟨(R u85 Z1069 85),(R Z2487 u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3521,(R u65 Z63 65)⟩,⟨Z488,(R u37 Z1908 37),(R Z4031 u60 60),Z488⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2221 u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u56 Z1191 56),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1704 65) 101),Z3866,(R u65 Z128 65)⟩,⟨(R u27 Z515 27),(R u101 Z1999 101),Z4069,(R u27 Z515 27)⟩,⟨Z924,(R u78 Z2370 78),Z924,Z924⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u62 (R u56 Z2768 56) 62),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z180,(R u51 Z1771 51),Z3928,Z180⟩,⟨(R Z613 u108 108),Z2055,(R Z4098 u60 60),(R Z613 u108 108)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2434 u79 79) u127 127),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R Z1339 u122 122),(R u121 Z2944 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1496,Z3321,(R u65 Z23 65)⟩,⟨(R Z429 u137 137),(R u101 Z1889 101),(R Z4012 u60 60),(R Z429 u137 137)⟩,⟨Z794,(R (R Z2167 u108 108) u122 122),Z4136,Z794⟩,⟨(R u21 Z1078 21),Z2547,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1647,Z3632,(R u65 Z67 65)⟩,⟨Z495,(R u101 Z1936 101),Z4038,Z495⟩,⟨(R u85 (R u65 Z873 65) 85),Z2329,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u56 Z1201 56),Z2689,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z149,Z1727,Z3901,Z149⟩,⟨(R u27 Z522 27),(R u56 Z2019 56),Z4074,(R u27 Z522 27)⟩,⟨Z930,(R u15 Z2386 15),Z930,Z930⟩,⟨(R Z1282 u91 91),(R (R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64) u184 184),(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩,⟨⟨Z184,Z1796,Z3932,Z184⟩,⟨(R Z617 u108 108),(R u57 Z2070 57),Z4106,(R Z617 u108 108)⟩,⟨Z1031,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1031,Z1031⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3096,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z1513 62),Z3327,(R u65 Z31 65)⟩,⟨Z462,(R u101 Z1894 101),Z4021,Z462⟩,⟨(R u78 Z815 78),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4145 u60 60),(R u78 Z815 78)⟩,⟨(R u85 Z1107 85),Z2583,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1659,Z3661,(R u65 Z71 65)⟩,⟨Z499,(R u101 Z1941 101),Z4042,Z499⟩,⟨Z897,Z2340,Z897,Z897⟩,⟨Z1219,(R u37 (R u21 Z2719 21) 37),Z1219,Z1219⟩⟩,⟨⟨Z158,Z1752,Z3908,Z158⟩,⟨(R (R Z559 u79 79) u91 91),(R u56 Z2030 56),Z4081,(R (R Z559 u79 79) u91 91)⟩,⟨(R u27 Z944 27),(R u15 Z2391 15),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2928 57),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z247,(R Z1817 u115 115),Z3982,Z247⟩,⟨(R u78 Z718 78),(R u121 Z2100 121),Z4114,(R u78 Z718 78)⟩,⟨Z1040,Z2464,Z1040,Z1040⟩,⟨Z1432,(R (R Z3102 u108 108) u122 122),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u78 Z1532 78),Z3417,(R u1 Z43 1)⟩,⟨Z475,(R u101 (R Z1904 u69 69) 101),Z4025,Z475⟩,⟨Z820,(R Z2217 u108 108),Z820,Z820⟩,⟨(R u85 Z1112 85),(R Z2592 u122 122),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1678 1) 37),Z3689,(R u1 Z104 1)⟩,⟨(R u78 Z503 78),(R u101 Z1985 101),Z4065,(R u78 Z503 78)⟩,⟨Z906,(R u78 Z2359 78),Z906,Z906⟩,⟨Z1235,Z2753,Z1235,Z1235⟩⟩,⟨⟨Z175,Z1758,Z3922,Z175⟩,⟨(R (R Z586 u28 28) u140 140),Z2044,Z4086,(R (R Z586 u28 28) u140 140)⟩,⟨(R u51 (R u27 Z956 27) 51),(R u63 (R u15 Z2401 15) 63),(R u51 (R u27 Z956 27) 51),(R u51 (R u27 Z956 27) 51)⟩,⟨Z1328,(R u121 Z2937 121),Z1328,Z1328⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3992,(R u78 Z291 78)⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),Z2122,Z4119,(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨(R u85 Z1061 85),Z2477,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1436,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z1436,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1442 u91 91),(R (R (R Z3314 u120 120) u126 126) u127 127),(R u65 Z19 65)⟩,⟨Z404,(R Z1869 u108 108),Z4002,Z404⟩,⟨(R u15 Z785 15),Z2152,Z4128,(R u15 Z785 15)⟩,⟨(R u85 Z1073 85),Z2488,(R u85 Z1073 85),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z3524,(R u65 Z64 65)⟩,⟨Z489,(R u101 Z1932 101),Z4035,Z489⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2299 u61 61) u173 173),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u56 Z1195 56),(R (R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59) u179 179),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u65 Z129 65),Z1712,Z3895,(R u65 Z129 65)⟩,⟨(R u27 (R u15 Z518 15) 27),Z2011,Z4070,(R u27 (R u15 Z518 15) 27)⟩,⟨Z925,(R u78 Z2373 78),Z925,Z925⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2803 u120 120) u126 126),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z181,(R u51 Z1773 51),Z3929,Z181⟩,⟨(R Z614 u108 108),(R Z2060 u120 120),Z4103,(R Z614 u108 108)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2435,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R Z1340 u122 122),(R (R u121 Z2945 121) u122 122),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,Z3322,(R u65 Z25 65)⟩,⟨(R u65 Z434 65),(R u101 Z1890 101),Z4017,(R u65 Z434 65)⟩,⟨Z795,(R (R Z2169 u108 108) u122 122),(R Z4138 u60 60),Z795⟩,⟨(R u21 Z1080 21),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1650,Z3639,(R u65 Z68 65)⟩,⟨(R u78 Z496 78),(R u101 Z1937 101),Z4039,(R u78 Z496 78)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2330,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u56 Z1202 56),Z2693,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z150,Z1734,Z3903,Z150⟩,⟨(R u27 (R u15 Z531 15) 27),(R u56 Z2025 56),(R Z4076 u60 60),(R u27 (R u15 Z531 15) 27)⟩,⟨Z932,(R u63 Z2388 63),Z932,Z932⟩,⟨Z1288,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z1288,Z1288⟩⟩,⟨⟨Z185,Z1798,Z3934,Z185⟩,⟨Z618,(R u57 Z2074 57),Z4108,Z618⟩,⟨Z1037,(R (R Z2459 u64 64) u176 176),Z1037,Z1037⟩,⟨(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R Z3099 u108 108) u122 122),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z1515 62),Z3328,(R u65 Z32 65)⟩,⟨Z463,(R u101 Z1896 101),Z4022,Z463⟩,⟨(R u78 Z816 78),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4156 u60 60),(R u78 Z816 78)⟩,⟨(R u85 Z1108 85),(R Z2588 u122 122),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z87,(R u37 (R u1 Z1666 1) 37),Z3665,Z87⟩,⟨Z500,Z1958,Z4044,Z500⟩,⟨Z898,(R u62 Z2341 62),Z898,Z898⟩,⟨Z1220,(R u101 (R u85 Z2736 85) 101),Z1220,Z1220⟩⟩,⟨⟨Z159,Z1753,Z3913,Z159⟩,⟨(R (R Z564 u79 79) u91 91),(R u56 Z2031 56),Z4082,(R (R Z564 u79 79) u91 91)⟩,⟨(R u51 (R u27 Z945 27) 51),(R u63 (R u15 Z2392 15) 63),(R u51 (R u27 Z945 27) 51),(R u51 (R u27 Z945 27) 51)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1818,Z3984,(R (R Z271 u5 5) u14 14)⟩,⟨(R u78 Z720 78),(R u121 Z2102 121),Z4115,(R u78 Z720 78)⟩,⟨Z1041,Z2469,Z1041,Z1041⟩,⟨Z1433,(R (R Z3104 u108 108) u122 122),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u78 Z1538 78),Z3491,(R u1 Z44 1)⟩,⟨(R Z480 u14 14),Z1905,Z4026,(R Z480 u14 14)⟩,⟨Z821,(R Z2218 u108 108),Z821,Z821⟩,⟨(R u21 Z1130 21),(R Z2593 u122 122),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1692 65) 101),Z3756,(R u65 Z116 65)⟩,⟨(R u78 Z504 78),(R u101 Z1986 101),Z4066,(R u78 Z504 78)⟩,⟨Z920,(R u78 Z2362 78),Z920,Z920⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u62 (R u56 Z2764 56) 62),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z176,Z1760,Z3923,Z176⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2046,Z4088,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z988 u91 91) u115 115),Z2409,(R (R Z988 u91 91) u115 115),(R (R Z988 u91 91) u115 115)⟩,⟨(R Z1336 u122 122),(R u121 Z2938 121),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3994,(R Z296 u69 69)⟩,⟨Z777,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4121 u60 60),Z777⟩,⟨(R u85 Z1064 85),(R Z2483 u108 108),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1437,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z1437,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1447,Z3317,(R u65 Z21 65)⟩,⟨Z405,(R Z1870 u108 108),Z4007,Z405⟩,⟨(R u15 Z786 15),(R (R Z2164 u108 108) u122 122),(R Z4130 u60 60),(R u15 Z786 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 (R u51 Z2490 51) 57),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z3598,(R u65 Z65 65)⟩,⟨(R u78 Z491 78),(R u101 Z1933 101),Z4036,(R u78 Z491 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2304 101),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u56 Z1197 56),Z2687,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1723,Z3899,(R u65 Z130 65)⟩,⟨(R u15 Z519 15),Z2016,Z4071,(R u15 Z519 15)⟩,⟨Z928,Z2382,Z928,Z928⟩,⟨(R u121 Z1268 121),(R (R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64) u184 184),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z182,(R u51 Z1775 51),Z3930,Z182⟩,⟨(R Z615 u108 108),(R Z2061 u120 120),Z4104,(R Z615 u108 108)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2444,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u121 Z3028 121),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u62 Z1504 62),Z3323,(R u65 Z26 65)⟩,⟨(R u65 Z443 65),(R u101 Z1891 101),Z4019,(R u65 Z443 65)⟩,⟨Z796,Z2170,Z4142,Z796⟩,⟨(R u85 Z1104 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1652,Z3642,(R u65 Z69 65)⟩,⟨(R u78 Z497 78),(R u101 Z1938 101),Z4040,(R u78 Z497 78)⟩,⟨Z883,(R u62 Z2332 62),Z883,Z883⟩,⟨Z1213,(R (R Z2696 u115 115) u120 120),Z1213,Z1213⟩⟩,⟨⟨Z155,Z1749,Z3905,Z155⟩,⟨Z542,(R u56 Z2028 56),Z4079,Z542⟩,⟨Z936,(R u15 Z2389 15),Z936,Z936⟩,⟨Z1294,(R u57 Z2926 57),Z1294,Z1294⟩⟩,⟨⟨Z186,Z1800,Z3935,Z186⟩,⟨(R u15 Z630 15),(R u121 Z2093 121),Z4109,(R u15 Z630 15)⟩,⟨Z1038,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1038,Z1038⟩,⟨(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),(R Z3100 u122 122),(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u62 Z1518 62),Z3380,(R (R u65 Z34 65) u69 69)⟩,⟨Z473,(R u101 Z1898 101),Z4023,Z473⟩,⟨(R u78 Z818 78),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4157 u60 60),(R u78 Z818 78)⟩,⟨(R u85 Z1109 85),(R Z2589 u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z89 1),(R u37 (R u1 Z1672 1) 37),Z3668,(R u1 Z89 1)⟩,⟨Z501,(R u37 Z1959 37),Z4045,Z501⟩,⟨Z903,(R u62 Z2346 62),Z903,Z903⟩,⟨Z1225,(R u101 (R u85 Z2745 85) 101),Z1225,Z1225⟩⟩,⟨⟨Z161,Z1754,(R Z3915 u60 60),Z161⟩,⟨Z565,Z2033,Z4083,Z565⟩,⟨(R u51 Z946 51),(R u63 Z2394 63),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1313 u58 58) u154 154),(R u121 Z2935 121),(R (R Z1313 u58 58) u154 154),(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z284 78),Z1819,Z3988,(R u78 Z284 78)⟩,⟨(R u78 Z723 78),(R u121 Z2106 121),Z4116,(R u78 Z723 78)⟩,⟨(R u21 Z1046 21),Z2471,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1434,(R (R Z3155 u126 126) u127 127),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u78 Z1543 78),Z3495,(R u1 Z45 1)⟩,⟨(R Z484 u14 14),(R u37 Z1906 37),Z4028,(R Z484 u14 14)⟩,⟨Z822,(R Z2219 u108 108),Z822,Z822⟩,⟨(R u85 Z1156 85),(R (R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59) u179 179),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1698 65) 101),Z3823,(R u65 Z117 65)⟩,⟨Z505,(R u101 Z1995 101),Z4067,Z505⟩,⟨Z922,Z2366,Z922,Z922⟩,⟨(R u57 Z1242 57),(R u56 Z2766 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z177,Z1761,Z3925,Z177⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2048,Z4092,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z989,Z2413,Z989,Z989⟩,⟨(R Z1337 u122 122),(R u121 Z2942 121),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z332,(R Z1865 u108 108),Z3996,Z332⟩,⟨(R u15 Z782 15),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4124,(R u15 Z782 15)⟩,⟨(R u85 Z1066 85),(R Z2484 u108 108),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1438,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z1438,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1452 21),Z3318,(R u65 Z22 65)⟩,⟨(R u1 Z408 1),(R u37 (R Z1888 u5 5) 37),Z4008,(R u1 Z408 1)⟩,⟨(R u15 Z787 15),(R (R Z2166 u108 108) u122 122),Z4133,(R u15 Z787 15)⟩,⟨(R u21 Z1077 21),Z2541,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1641,Z3613,(R u65 Z66 65)⟩,⟨(R u78 Z492 78),(R u101 Z1934 101),Z4037,(R u78 Z492 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2317 101),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u56 Z1200 56),Z2688,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨Z141,Z1726,Z3900,Z141⟩,⟨(R u27 Z520 27),(R u56 Z2017 56),Z4073,(R u27 Z520 27)⟩,⟨Z929,(R u63 Z2385 63),Z929,Z929⟩,⟨(R u121 Z1271 121),(R (R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64) u184 184),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z183,Z1787,Z3931,Z183⟩,⟨(R Z616 u108 108),(R u57 Z2067 57),Z4105,(R Z616 u108 108)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z3083,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u62 Z1507 62),Z3325,(R u65 Z27 65)⟩,⟨Z459,(R u101 Z1892 101),Z4020,Z459⟩,⟨(R u78 Z814 78),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4143,(R u78 Z814 78)⟩,⟨(R u85 Z1106 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1658,Z3645,(R u65 Z70 65)⟩,⟨(R u78 Z498 78),(R u101 Z1939 101),Z4041,(R u78 Z498 78)⟩,⟨Z894,(R u62 Z2335 62),Z894,Z894⟩,⟨Z1214,(R u37 (R u21 Z2710 21) 37),Z1214,Z1214⟩⟩,⟨⟨Z156,Z1750,Z3906,Z156⟩,⟨Z547,Z2029,Z4080,Z547⟩,⟨(R u51 Z943 51),(R u63 Z2390 63),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2927 57),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z187,(R Z1814 u115 115),(R Z3937 u60 60),Z187⟩,⟨(R u78 Z713 78),(R u121 Z2096 121),(R Z4111 u60 60),(R u78 Z713 78)⟩,⟨Z1039,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1039,Z1039⟩,⟨Z1431,(R (R Z3101 u108 108) u122 122),Z1431,Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1521 u14 14),Z3412,(R u1 Z37 1)⟩,⟨Z474,(R u101 Z1901 101),Z4024,Z474⟩,⟨(R u78 Z819 78),(R (R Z2196 u59 59) u171 171),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u85 Z1111 85),(R Z2591 u122 122),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1677 1) 37),Z3670,(R u1 Z103 1)⟩,⟨(R u78 Z502 78),(R u37 Z1971 37),(R Z4047 u60 60),(R u78 Z502 78)⟩,⟨Z905,Z2356,Z905,Z905⟩,⟨(R Z1230 u120 120),(R u101 (R u85 Z2746 85) 101),(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩,⟨⟨Z174,Z1755,Z3921,Z174⟩,⟨Z566,Z2042,Z4084,Z566⟩,⟨(R u51 (R u27 Z954 27) 51),(R u63 Z2399 63),(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2936 121),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3991,(R u78 Z288 78)⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z2117,Z4118,(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2475,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1435,(R u62 Z3178 62),Z1435,Z1435⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1606,Z3517,(R Z61 u130 130)⟩,⟨(R u78 Z486 78),(R u37 Z1907 37),Z4029,(R u78 Z486 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2220 u108 108),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,(R (R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59) u179 179),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1703 65) 101),Z3854,(R u65 Z118 65)⟩,⟨Z512,(R u101 Z1997 101),Z4068,Z512⟩,⟨Z923,(R u78 Z2368 78),Z923,Z923⟩,⟨(R u57 Z1245 57),(R u62 (R u56 Z2767 56) 62),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z178,Z1765,Z3927,Z178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2052,Z4093,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z990,(R (R Z2432 u79 79) u127 127),Z990,Z990⟩,⟨(R Z1338 u122 122),(R u121 Z2943 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z399,(R Z1866 u108 108),Z3998,Z399⟩,⟨(R u15 Z783 15),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4125,(R u15 Z783 15)⟩,⟨(R u85 Z1068 85),(R Z2486 u108 108),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1439,Z3309,Z1439,Z1439⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
