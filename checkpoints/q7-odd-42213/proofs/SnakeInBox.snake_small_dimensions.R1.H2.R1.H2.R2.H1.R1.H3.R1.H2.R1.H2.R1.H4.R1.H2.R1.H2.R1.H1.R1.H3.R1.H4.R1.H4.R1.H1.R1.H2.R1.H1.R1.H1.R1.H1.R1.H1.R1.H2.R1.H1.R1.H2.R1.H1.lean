import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1572928) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 181425459019852) (lf 62129856897103)) (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446957) (lf 114912724066449) (lf 2056315)) (node (lf 1243039680132431876) (lf 8254890043) (lf 1008925627905540248) (lf 3326229)) (node (lf 12953329809) (lf 11953940565911115702276) (lf 1876069) (lf 3244363))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 163831125229612) (lf 13758931085) (lf 131407143362735)) (node (lf 13758505101) (lf 106114751766673) (lf 5704933395) (lf 2089087)) (node (lf 118209782161559) (lf 4362575925) (lf 14832853205) (lf 3326241)) (node (lf 10773348923201055662084) (lf 56630151028807) (lf 1892455) (lf 3318163))) (node (node (node (lf 10134610055) (lf 116561118134336) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 16040730831) (lf 141303419347121)) (node (lf 2951695233922430500872) (lf 12282405043) (lf 120960776315090) (lf 9408965512754617893054)) (node (lf 972865490711134344) (lf 140200686117039) (lf 12913288357382577635406) (lf 3309867)) (node (lf 30239724216359) (lf 118211393151111) (lf 9076870068535266164902) (lf 3309935))) (node (node (node (lf 40133852209157) (lf 126458065109076) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 62128917192781) (lf 2023651)) (node (lf 1812127763) (lf 1499191) (lf 9076770979996205891734) (lf 3318163)) (node (lf 120958896832666) (lf 1153027620231151776) (lf 6510215200) (lf 3309885)) (node (lf 127005875314855) (lf 43985364615176) (lf 1941613) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 14631420108) (lf 69826438291535)) (node (lf 110512261111941) (lf 62126769446929) (lf 132506252353737) (lf 8523833435)) (node (lf 30238247673863) (lf 12685107355) (lf 8255168603) (lf 3277079)) (node (lf 123705863905425) (lf 125908377215173) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (lf 12483674284) (lf 1695823) (lf 1144046262788145326)) (node (lf 1216014783430647814) (lf 132504104607913) (lf 14430150867) (lf 8523825246)) (node (lf 963853893275631750) (lf 106115557187765) (lf 14832804045) (lf 3260709)) (node (lf 125905692598437) (lf 56630687948871) (lf 61029808136231) (lf 3228003))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 13893165199) (lf 8892402629997261095088)) (node (lf 114910844690577) (lf 12282388627) (lf 1761367) (lf 141303419248833)) (node (lf 118757994471560) (lf 9371810785588751548590) (lf 140202833862871) (lf 3244337)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 128108608659625) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 125358687682646) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 62127843385361) (lf 2056403)) (node (lf 14161207443) (lf 30239925518358) (lf 119311441764553) (lf 3211529)) (node (lf 1318945) (lf 1613893) (lf 141302345441489) (lf 3195205)) (node (lf 127005338427527) (lf 119310502125705) (lf 7584194605) (lf 105563317338136)))) (node (node (node (node (lf 73733) (lf 2080894) (lf 73733) (lf 73733)) (lf 1044931881915957412) (lf 7315497029) (lf 13503584176538181550126)) (node (lf 110512261243017) (lf 106114751783081) (lf 8855446076609906966728) (lf 16846119099)) (node (lf 47832446984199) (lf 12550824091) (lf 16846135515) (lf 3244315)) (node (lf 1351717) (lf 117111747289221) (lf 59380406452260) (lf 3293521))) (node (node (node (lf 4764803079) (lf 116560447045686) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 6375989319) (lf 62129856946225)) (node (lf 113261375783055) (lf 8855234388183685070992) (lf 14430134419) (lf 140204578824415)) (node (lf 1677910025) (lf 12953559221) (lf 69825498701915) (lf 3211559)) (node (lf 99517413499013) (lf 12027736550504854511622) (lf 60480052314150) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 117661166649416) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 1712209) (lf 1007715)) (node (lf 7674638256168252850316) (lf 3557187621) (lf 51682885648454) (lf 141303352131776)) (node (lf 12550627475) (lf 4362567728) (lf 1008928926708973774) (lf 3195187)) (node (lf 56628540137479) (lf 44535120453701) (lf 132506789388489) (lf 105562780467216))) (node (node (node (lf 79791760605864921497911300) (lf 125359358771296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941189333009) (lf 123709085573321) (lf 1728691)) (node (lf 5704458259) (lf 855784546461073558) (lf 119311441666201) (lf 3178765)) (node (lf 53330676293649) (lf 55531042054213) (lf 9445746397716005191840) (lf 3162439)) (node (lf 1035927981531652230) (lf 7969930299079227113608) (lf 132507057823949) (lf 123155503644696)))) (node (node (node (node (lf 565253) (lf 116559507521576) (lf 565253) (lf 565253)) (lf 1044931881915941000) (lf 15906513101) (lf 140203907735759)) (node (lf 1207006484530044932) (lf 132503030849681) (lf 8855446076609772716176) (lf 8188166204)) (node (lf 100615582834835) (lf 35738222026805) (lf 16846119067) (lf 3178785)) (node (lf 55528894308389) (lf 1026932878649892996) (lf 1062977070778040484) (lf 3211615))) (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 7449731087) (lf 508967238280806448)) (node (lf 44533509398537) (lf 3557187603) (lf 5704933445) (lf 9445881521099734106302)) (node (lf 88520954929289) (lf 106115691405495) (lf 69825364451415) (lf 3162411)) (node (lf 810742502202318980) (lf 127008023060679) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 40133852209159) (lf 131954818023496) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 53331750412305) (lf 811059)) (node (lf 188435) (lf 12617949362) (lf 119311441649815) (lf 3227907)) (node (lf 12684894349) (lf 141300197744829) (lf 53332689952801) (lf 3178813)) (node (lf 100617059377319) (lf 43985364631620) (lf 1080992019110461640) (lf 123154966773776))) (node (node (node (lf 92919001325703) (lf 126459138850916) (lf 92919001325703) (lf 92919001325703)) (lf 35737416605737) (lf 123709085573265) (lf 17114783927)) (node (lf 5704687641) (lf 1107989974220062870) (lf 123709622395033) (lf 3195157)) (node (lf 1297089473536073744) (lf 46734412128261) (lf 1859683) (lf 3293511)) (node (lf 26940786647049) (lf 8560262142083443753096) (lf 131957301805228) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 1638472) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 1695949) (lf 62129856897071)) (node (node (lf 110510650499205) (lf 139654083887216) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 132506252353741) (lf 1040507)) (node (lf 1237015) (lf 3959840795) (lf 1008925627771322520) (lf 3162391)) (node (lf 15100813457) (lf 117111747322053) (lf 59930162520133) (lf 3260747))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 15906611405) (lf 140203773255855)) (node (lf 13758472325) (lf 132504104607917) (lf 6107619411) (lf 69827243663455)) (node (lf 118209782145171) (lf 4362575917) (lf 123709890928845) (lf 3178789)) (node (lf 10773348927599370608644) (lf 56630687899719) (lf 61029808365639) (lf 3342687))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 14027448463) (lf 141303419314385)) (node (lf 2951695242168969052172) (lf 12550840499) (lf 118761551708356) (lf 141304358904033)) (node (lf 118757994471574) (lf 140200551866551) (lf 123710025195735) (lf 3326251)) (node (lf 25841275035655) (lf 127007486173319) (lf 9076870067985174806694) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 131955623329876) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 53331750395921) (lf 2023635)) (node (lf 3422740499) (lf 30239992635415) (lf 9076798002144061472918) (lf 3326211)) (node (lf 990895282853200012) (lf 9445602264933595480224) (lf 141302345490653) (lf 3326269)) (node (lf 127004935774343) (lf 114912455614661) (lf 7584194661) (lf 1245208)))) (node (node (node (node (lf 1204359) (lf 1867876) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 1679437) (lf 69826438291503)) (node (lf 92919001391241) (lf 91880723694654925561987088) (lf 123709085524113) (lf 8523833403)) (node (lf 47830433718279) (lf 16845873339) (lf 6376087579) (lf 3293463)) (node (lf 123708011454617) (lf 117111478853765) (lf 59380406698052) (lf 3211601))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 5436465223) (lf 1144045712428351662)) (node (lf 96216999387271) (lf 132503030800529) (lf 14698586323) (lf 8523726942)) (node (lf 963870385950048390) (lf 12953559227) (lf 1008927827197329612) (lf 3309861)) (node (lf 99517145063557) (lf 56630687883271) (lf 60480052543558) (lf 3309923))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 6493974569610265067656) (lf 12550824083) (lf 52232641470535) (lf 141304291786976)) (node (lf 1269787) (lf 1144019871287689390) (lf 140202833862863) (lf 3309873)) (node (lf 56627600613383) (lf 1035945575462789254) (lf 132506789404873) (lf 83572547584016))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 16040452239) (lf 62128917192721) (lf 2056371)) (node (lf 14161240211) (lf 3691298838) (lf 119311441764505) (lf 3227913)) (node (lf 35736342700049) (lf 46734412161093) (lf 123709622460577) (lf 3227973)) (node (lf 127005875298439) (lf 114912455598217) (lf 7315693645) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 5167947789) (lf 140203907735783)) (node (lf 7379454317793297612932) (lf 132503030849705) (lf 8855378520966094717072) (lf 139654822838458)) (node (lf 10256632912558071889926) (lf 16845856923) (lf 14832853147) (lf 3277083)) (node (lf 29140078370853) (lf 125907840311429) (lf 130307497681061) (lf 3342673))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 7449731143) (lf 62129722499121)) (node (lf 113261375774854) (lf 1466419) (lf 14698569875) (lf 140204578824383)) (node (lf 18143619768329) (lf 12953559213) (lf 53332690001999) (lf 3227943)) (node (lf 125906229502117) (lf 118211393167559) (lf 131407277777095) (lf 3309933))) (node (node (node (lf 22541129293831) (lf 123158724870216) (lf 22541129293831) (lf 22541129293831)) (lf 3154436111) (lf 53331750412361) (lf 1007699)) (node (lf 7674638256168252850312) (lf 4094074917) (lf 51682885648406) (lf 3162371)) (node (lf 14698111123) (lf 4362567712) (lf 1144037465621479630) (lf 3227955)) (node (lf 10846928735012546469894) (lf 40136939708425) (lf 132506789388457) (lf 109960827043856))) (node (node (node (lf 84122371432583) (lf 126458870415456) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 132505178595529) (lf 1126035161941164210)) (node (lf 5704687635) (lf 1107989974220161190) (lf 123709622493385) (lf 3244301)) (node (lf 1297071879269580816) (lf 46734143692805) (lf 9445746397716005126304) (lf 3211591)) (node (lf 1384489) (lf 8560226109437932765320) (lf 132507057823917) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 14027432077) (lf 140203907735727)) (node (lf 9731940485) (lf 106114751766697) (lf 1728595) (lf 999484)) (node (lf 118207768879251) (lf 4362575931) (lf 9224371956933029675162) (lf 3211553)) (node (lf 55528088969221) (lf 1026937276964839556) (lf 1044961022799544484) (lf 3244383))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 4058707078566841466894) (lf 62129789599792)) (node (lf 44533509529617) (lf 3959873587) (lf 5704925252) (lf 9445881521099733975230)) (node (lf 119307280507017) (lf 140200686117051) (lf 69825364418639) (lf 3195179)) (node (lf 1026915284316102788) (lf 118210990497927) (lf 9076870068535266394278) (lf 3244399))) (node (node (node (lf 40134925950983) (lf 139651399532616) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 53331750395977) (lf 679987)) (node (lf 221203) (lf 12148162724) (lf 9076798002144061571270) (lf 3252619)) (node (lf 14832607393) (lf 141300197744801) (lf 6510329936) (lf 3195197)) (node (lf 96218610196615) (lf 360328107062231048) (lf 1049465172316979368) (lf 125353990062096))) (node (node (node (lf 110511187370119) (lf 131956697071716) (lf 110511187370119) (lf 110511187370119)) (lf 26941055115281) (lf 132505178595473) (lf 16577781975)) (node (lf 5704687621) (lf 9076653868811560468630) (lf 1008925627905638600) (lf 3227925)) (node (lf 10805780625) (lf 55531042021381) (lf 6913040483) (lf 3342663)) (node (lf 26391030841380) (lf 647245) (lf 130307430383788) (lf 1376296))))) (node (node (node (node (node (lf 141838207991812) (lf 1736788) (lf 141838207991812) (lf 141838207991812)) (lf 92919941079177) (lf 1794253) (lf 69826572574799)) (node (lf 92919001325701) (lf 62126769446953) (lf 123709085556881) (lf 1007707)) (node (lf 30238247673875) (lf 549472143847866394) (lf 1794139) (lf 3211543)) (node (lf 15101075617) (lf 125907840344261) (lf 59930162520101) (lf 3293515))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 15906480269) (lf 1144046262788341966)) (node (lf 13758734477) (lf 132503030833297) (lf 5839151123) (lf 69827176546398)) (node (lf 118209782145159) (lf 4094074925) (lf 15101305045) (lf 3195173)) (node (lf 99517413531813) (lf 47833655336967) (lf 61029808365607) (lf 3162467))) (node (node (node (lf 13355835527) (lf 123158187999296) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14966972615) (lf 9445818464107210014928)) (node (lf 114909770817679) (lf 12148170899) (lf 120960574963908) (lf 141304358904001)) (node (lf 118757524684936) (lf 140200551833775) (lf 140202833862875) (lf 3178801)) (node (lf 56628003282983) (lf 127008023044231) (lf 132506789404901) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 139652204838996) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 62128917192777) (lf 2023603)) (node (lf 10403111059) (lf 3691397158) (lf 9076798001593970114710) (lf 3350935)) (node (lf 120958896783500) (lf 1153027620231053472) (lf 141302345490649) (lf 3350935)) (node (lf 100617059360903) (lf 119310502125765) (lf 62129722662989) (lf 92369177608216)))) (node (node (node (node (lf 9798992004) (lf 1884262) (lf 9798992004) (lf 9798992004)) (lf 128104447385737) (lf 5436448837) (lf 13503521126143398363182)) (node (lf 110511187435657) (lf 91882494582086001678942224) (lf 132505178546321) (lf 17114816731)) (node (lf 47832447000599) (lf 12819325083) (lf 549490837693284378) (lf 3326231)) (node (lf 123708011454609) (lf 125907571875973) (lf 59380406698020) (lf 3244369))) (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 6376005711) (lf 1974385)) (node (lf 113809185431687) (lf 132504104607889) (lf 14295916691) (lf 141304358887615)) (node (lf 1253401) (lf 12685107381) (lf 1826911) (lf 3326245)) (node (lf 125906229469349) (lf 12027664488512367419398) (lf 60480052543526) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 139650862661696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 16040714383) (lf 9445818464106941382832)) (node (lf 7674566190327676371080) (lf 1482805) (lf 52232641470487) (lf 141304291786944)) (node (lf 155035032051730) (lf 1581121) (lf 140202699612375) (lf 3326257)) (node (lf 30239724199943) (lf 1035945575865442438) (lf 132506789404841) (lf 1179664))) (node (node (node (lf 79790579942186610048679940) (lf 131955757547606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 101553901283135817486237712) (lf 1859795)) (node (lf 945853788618670227) (lf 100617327796375) (lf 123709622509769) (lf 3293449)) (node (lf 53328528744465) (lf 55530505183301) (lf 9445746397716005191888) (lf 3293509)) (node (lf 819750800968704134) (lf 119310502109321) (lf 7315693613) (lf 116558433779736)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 14027432133) (lf 132507192058063)) (node (lf 7379454317793767399558) (lf 106114751783057) (lf 8855446076609906966672) (lf 8255283261)) (node (lf 10256777027746147745798) (lf 9224227824150620029082) (lf 14967070931) (lf 3293467)) (node (lf 55528357437477) (lf 125908377182341) (lf 128108474179749) (lf 3277139))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 5302181903) (lf 62129789829200)) (node (lf 1187857) (lf 3691421747) (lf 981902380739747986) (lf 140203773386943)) (node (lf 2214797321) (lf 12685058221) (lf 69825498701911) (lf 3309863)) (node (lf 125905692565637) (lf 127007486189767) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 40133315338247) (lf 125357748158536) (lf 40133315338247) (lf 40133315338247)) (lf 7449468967) (lf 62127843434569) (lf 1007667)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 47834259308566) (lf 3187075)) (node (lf 119859250946194) (lf 4362469408) (lf 1144036915530088654) (lf 3277107)) (node (lf 10847144907794660253702) (lf 44535120453641) (lf 128108474212521) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 131956428636256) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446959) (lf 114912858284177) (lf 17114783975)) (node (lf 3556974597) (lf 1107989974220161174) (lf 123709622493337) (lf 3211535)) (node (lf 1297089471455625232) (lf 55530236715013) (lf 9445746397715736690848) (lf 3227975)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 132507057627309) (lf 126454038577176)))) (node (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 14832738501) (lf 140203773452495)) (node (lf 95117487743109) (lf 97318390276241) (lf 5839167571) (lf 8188166204)) (node (lf 100615582834823) (lf 4094124085) (lf 123709890978005) (lf 3244321)) (node (lf 55528894341157) (lf 1630279) (lf 1062975421309026468) (lf 3277151))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14027448519) (lf 62129655382064)) (node (lf 1771031555610981269512) (lf 3691405331) (lf 121510599237843) (lf 9445881521099197104318)) (node (lf 119307817394313) (lf 106115691372719) (lf 12913153249393756520526) (lf 3244331)) (node (lf 1026919682631049348) (lf 127007083520135) (lf 8781695141208057757862) (lf 3260783))) (node (node (node (lf 40133315338245) (lf 117661971955796) (lf 40133315338245) (lf 40133315338245)) (lf 11879702671) (lf 62127843418185) (lf 67076786634802)) (node (lf 417811) (lf 103366241173668) (lf 8191327264458147414166) (lf 3260675)) (node (lf 103364831690892) (lf 869299194305052832) (lf 6510329888) (lf 3244349)) (node (lf 127005338443943) (lf 40136872591368) (lf 1080992019110232232) (lf 126453501706256))) (node (node (node (lf 110512261111943) (lf 139653278580836) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 123709085556937) (lf 16577781943)) (node (lf 1243022086067339268) (lf 1531963) (lf 1008925627905638552) (lf 3277077)) (node (lf 12953329817) (lf 11953868503918762827780) (lf 194620404039779) (lf 3162443)) (node (lf 22542538801160) (lf 745549) (lf 1957999) (lf 1474612))))) (node (node (node (node (node (lf 1106053) (lf 1753174) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 1794255) (lf 69826572574767)) (node (lf 110511187370117) (lf 62125695639569) (lf 132505178579089) (lf 1007675)) (node (lf 47830433718291) (lf 12819341499) (lf 6376087635) (lf 3227927)) (node (lf 106113677861009) (lf 112713432342661) (lf 55531981545509) (lf 3342667))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 8707854109071898083468) (lf 1080995317645164718)) (node (lf 918828891648401540) (lf 106114751733905) (lf 12470404365078758055954) (lf 8523825262)) (node (lf 819738705199775878) (lf 11658630518499585720364) (lf 15101305037) (lf 3227941)) (node (lf 95119098552453) (lf 56629748359175) (lf 56631493189671) (lf 3195235))) (node (node (node (lf 11208417415) (lf 125357211287616) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 16040714439) (lf 9445818464107210014896)) (node (lf 114910844559501) (lf 12550856883) (lf 120960776315076) (lf 141304358772929)) (node (lf 972865490711134344) (lf 864796144299327662) (lf 123710025162959) (lf 3211569)) (node (lf 30239321546759) (lf 963883583378350214) (lf 128108608659657) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 12819226767) (lf 53331750363153) (lf 2056419)) (node (lf 12013723795) (lf 3691397142) (lf 123709622509781) (lf 3178761)) (node (lf 120958896832652) (lf 1153027620096835744) (lf 141302345474265) (lf 3178821)) (node (lf 127005875364007) (lf 119311039013063) (lf 7584194637) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 1966192) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 7315529805) (lf 13503584177088541343790)) (node (lf 110512261177481) (lf 91882494649641645491191824) (lf 132506252353681) (lf 17114816699)) (node (lf 47832446984211) (lf 16845889723) (lf 14967087323) (lf 3195163)) (node (lf 1008911880453030032) (lf 125908377247941) (lf 55531914428452) (lf 3260753))) (node (node (node (lf 2617319431) (lf 109963377180726) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 7449747535) (lf 62129856946257)) (node (lf 113811198713999) (lf 8855301943827497320616) (lf 14698602707) (lf 141304358756543)) (node (lf 2214797335) (lf 106115557138605) (lf 53332690034775) (lf 3162407)) (node (lf 125905424130181) (lf 12027736546106405347334) (lf 56631426072614) (lf 3178861))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 52232641372183) (lf 141304291655872)) (node (lf 155037179535378) (lf 35738221944865) (lf 140202699579599) (lf 3162419)) (node (lf 56628540203047) (lf 1646665) (lf 128108608430249) (lf 100065222246416))) (node (node (node (lf 79791760533807327459983364) (lf 139652339056726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 1859763)) (node (lf 3556974611) (lf 105015642742935) (lf 123709622509721) (lf 3326217)) (node (lf 53330676293657) (lf 42336097181701) (lf 8302034753247350751392) (lf 3342661)) (node (lf 1035923583082487942) (lf 8560262142083443769540) (lf 13429734148748914294828) (lf 117657945423896)))) (node (node (node (node (lf 303109) (lf 105564391079976) (lf 303109) (lf 303109)) (lf 1044931881915957384) (lf 14832771277) (lf 132507192058031)) (node (lf 7379454317793767399556) (lf 132504104607919) (lf 8855446076609906933904) (lf 999532)) (node (lf 10256777044238822162438) (lf 1548349) (lf 14967070875) (lf 3326235)) (node (lf 29139809902597) (lf 954875284611965060) (lf 1062977070778040516) (lf 3162463))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 7449862223) (lf 62129789829168)) (node (lf 26940249612297) (lf 3959857203) (lf 1744981) (lf 9445881521099734106334)) (node (lf 17593863946248) (lf 864795044787683500) (lf 69825498701903) (lf 3326247)) (node (lf 125906229436549) (lf 113812943986823) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 22541666164743) (lf 126457259802696) (lf 22541666164743) (lf 22541666164743)) (lf 495422350444249102) (lf 62128917192783) (lf 811091)) (node (lf 1204243) (lf 103366241173668) (lf 51682885550102) (lf 3195139)) (node (lf 14832607387) (lf 35738154827808) (lf 1843297) (lf 3309875)) (node (lf 10847144912193109417990) (lf 44535120437257) (lf 132506789159081) (lf 117657408552976))) (node (node (node (lf 110510650499207) (lf 139653010145376) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688721) (lf 132506252353743) (lf 17114783959)) (node (lf 5704458245) (lf 1107986125593821334) (lf 119311307448473) (lf 3178773)) (node (lf 1297089473536073752) (lf 55531042086981) (lf 9445746396616225063072) (lf 3260743)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 130307497500845) (lf 131951596797976)))) (node (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 15906480325) (lf 140203773452463)) (node (lf 11611021453) (lf 132503030833321) (lf 6107603027) (lf 884796)) (node (lf 118207768879239) (lf 35738221977645) (lf 15101305051) (lf 3293473)) (node (lf 10773132750418941878276) (lf 47834058006599) (lf 1062977070777794724) (lf 3293535))) (node (node (node (lf 13355786375) (lf 109964048269376) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 14966989007) (lf 132507192074449)) (node (lf 2951623176328392572936) (lf 11289668611578937106450) (lf 990910679573217476) (lf 9445881518900173848766)) (node (lf 87971199107208) (lf 140200686117047) (lf 12913288357932669026382) (lf 3260715)) (node (lf 1368103) (lf 127008023109831) (lf 9076843046387410583718) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 123159530176596) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 44535388905489) (lf 2056439)) (node (lf 679955) (lf 12617949348) (lf 9076798002144061571222) (lf 3293443)) (node (lf 120957017735308) (lf 1153027620231151792) (lf 53332622835744) (lf 3277117)) (node (lf 100616656707719) (lf 43985364631560) (lf 1080992018976014504) (lf 131951059927056))) (node (node (node (lf 84122371432581) (lf 131956831289446) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605713) (lf 132505178579145) (lf 16577650871)) (node (lf 1243039678253383684) (lf 4094124083) (lf 977398781112287384) (lf 3293461)) (node (lf 15100813465) (lf 11953940561512800755716) (lf 15504023779) (lf 3195211)) (node (lf 26391030841352) (lf 745551) (lf 69826572574823) (lf 1490998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe2442c3a309a1 0x1022178c2f10cca 0xcd416f42f98a9a 0xb0417a48878362) (w 0x222e0d582de9113 0x134a446c6830d51 0x90c0ae488f893a 0x194c25d48918482)) (q (w 0xd0411448938d2e 0x194c354433b8676 0x225e21080a6912b 0x136a44cc33105b1) (w 0xba244dc6770a9e 0x135a44ec5af0cb2 0x704172489f8746 0x1cf40d082211143))) (q (q (w 0x1b6436a86db0e46 0x16ea451c0050da6 0x1a9a452c6650cde 0x19a435b48a78bfe) (w 0xc240aa48a98cc6 0xb9a455c15f02ce 0x196c26948ad8caa 0x22c615a82e6915f)) (q (w 0xd2616582c90691 0x1a6a459c67709bd 0x198c27148b58d06 0x151c1d984dd89ba) (w 0x22de1c584c289c7 0x1dfa45cc57b0b55 0x62c40448bb8f92 0x22fe3638570917b)))) (q (q (q (w 0x230642984f710bd 0x230427c84f5109d 0x230e32b858e9183 0x205c41f85d5108d) (w 0x20fc27b8840902f 0x231e2ea8596918b 0xbd2464c3b90b7d 0x201c408833f0cfe)) (q (w 0x1382465c8010ffe 0x1a0c35248cd8772 0x134432986a4919f 0x200c27c880891a3) (w 0x235634186a691a7 0x1c3a46bc3bb09b9 0x5f4400470f8f92 0x236e33282d891b3))) (q (q (w 0x8a246ec7050229 0x94c17248df8536 0x23861c184c684a7 0x1c2a471c2a906cd) (w 0x17fc31d46e18dc2 0x1d043d087848e17 0x8a2472c2210802 0xb1416c48e78c36)) (q (w 0x10d421c88d091d3 0x23461dd800c8873 0x1d0a475c1a505bd 0x13023a1c2210dca) (w 0x19e417a48ed8952 0x23c632c858e91df 0xfda383c7c50e0d 0x1c32479c3f5082a))))) (q (q (q (q (w 0x8ec114470d8dca 0xe0c29484c691eb 0x23e6164800c91ef 0x1fca47dc3430451) (w 0xaa410c48fd8bc6 0x24062bd858e91ff 0x240e0bf817d1089 0x235a482c17f1011)) (q (w 0x5fc0a048d78a86 0x242634486a8920f 0x242e331867105ed 0x882486c67905ed) (w 0x17fc35547418e82 0x18ae223862a921f 0x146a488c41d0811 0x862489c4b302a6))) (q (q (w 0x69410c4915853e 0x225426949178536 0x246e0be81489233 0x47c48ec11b0019) (w 0x248633f82f6923f 0x474491c1190019 0x175c1548216924b 0x24a60468140924f)) (q (w 0x166a495c28906ad 0x1a44339492d8712 0x24be0c881fa8d23 0xb94498c6550d51) (w 0x24d63e286d89267 0x17e249bc0050e7a 0x24e62cb859b048a 0x100400289350f01)))) (q (q (q (w 0x24ee15a82d4926b 0x163249ec7c50f01 0x14d4268493f8ca2 0x250e15a82e49283) (w 0x163a4a2c0a10199 0x1b9437149478332 0x1b9616280ec8dc7 0x252625d86570b15)) (q (w 0x7ea4a5c2c70ce5 0xb1c114494d8332 0x25463418696929f 0x20fa4a9c33906c1) (w 0x20ea4aac84706e2 0x15824abc8370bc6 0x17d4204495988ca 0x256e3268647087a))) (q (q (w 0x2576326823f0c89 0x8a24afc6450bf6 0xc841ab49618d1e 0x259608684d692c7) (w 0xd5a4b3c5e90d31 0x40c09b496984da 0x25b61b884ba92d7 0x124b7c5e10d2d)) (q (w 0x17ea36cc6db0db2 0x1b6e323864d0832 0x21624b8c3170d35 0x4da4b9c8550bc6) (w 0x12bc348497580ca 0x25de03583dc8d23 0x208e41183711055 0x20ba415c7430f85)))))) (q (q (q (q (q (w 0x1a5a4bcc83706e2 0x253c17a497b8822 0xb0416b497d83ce 0x26060ee822892ff) (w 0x1ac4c1c46507bd 0x24de49b8220930b 0x15824c3c1b312fd 0x11941ec498988ce)) (q (w 0x1cf639e82209317 0x162a4c6c65905c9 0x1e04200498f8ca2 0x264619482288f03) (w 0x264e19a832d0451 0x12ec4cac6530d35 0x266612082d8932f 0x266e232846b0fa5))) (q (q (w 0xb724cec09b02cd 0x1b4c002499f8566 0x40c26b46d38daa 0x2686296855c8dab) (w 0x4da4d1c3690975 0x24bc2cd49a58212 0x269e15a82e8925f 0x26a626a865b05d1)) (q (w 0x13524d5c3950b35 0x178c34b49ad8cb6 0x26c60cc81fc935f 0x1a6a4d9c09f01a1) (w 0xa9406849b58caa 0x26e61ca84c6936f 0x19ca4ddc06b1361 0x12424dec4ad0592)))) (q (q (q (w 0x5ec06580d30142 0x270603f80cc937f 0x137a4e1c1510695 0xc4433949c58952) (w 0xc9434c43118626 0x22ec3cc49c78bd2 0x27262a088bb8802 0xcda4e0c09b1381)) (q (w 0x2440a443098612 0x272e08184d4866f 0x26424e6c28306ad 0x12a42614991865e) (w 0x193420c8646939f 0x274e13180b293a3 0x16aa4eac06b03fd 0x276626a89d78cae))) (q (q (w 0xd841b382a10675 0x1a924eec33113b7 0xcf411449df8bfe 0x1c09449e18672) (w 0x187c11449e38012 0x97c11e82b093cb 0x136a4f3c36506c2 0xcac11449e98a8e)) (q (w 0x27ae1b28361047a 0x27b6257854309b5 0x19fc09184b109c1 0xd9c11d82de93df) (w 0xcfc2a486ba93e3 0xccc11449f38cfe 0xda42ce49f58656 0x27e62bd85ac93ef))))) (q (q (q (q (w 0x1da63c587c90ed1 0xbda4fdc18506cd 0xb7a4fec0490096 0x111c31449ff8322) (w 0x182430588e49403 0x281632b85ae9407 0x51a503c57f0b75 0x7c16d4a09807a)) (q (w 0xa5c1b24a0b8292 0xd9c19e89f4941b 0x27d44a94a0f86ca 0x283c15182970452) (w 0x284632885aa92a7 0x15d2509c47d0aed 0x151c2ba4a1588ee 0x147c2b84a1788ee))) (q (q (w 0x4740f74a198a86 0x286e17982f504b2 0x1a6250ec0870291 0xe742e14a1f8bc6) (w 0x1642511c5fd1443 0x1242e14a258bc6 0x28a623483e0944f 0x8a2515c25906c9)) (q (w 0xd9c19c833d0546 0x79c1794a2d86c2 0x15ec1d185ae945f 0x28ce50284d49463) (w 0xbca19cc3390451 0x271251ac679067e 0x7c16f4a3789ce 0x27ce36389f29473)))) (q (q (q (w 0x28161d18a0509a1 0x984177804703d9 0x218c2ff88609477 0x28fe1d184d4947b) (w 0x16fa47ac25b11e9 0x14b44464a41807e 0x291633782d69487 0x12523c66f05b5)) (q (w 0x152426e46e38dc6 0x171433d85be9493 0x1a41f04a4b8afe 0x293e14b8990949b) (w 0xbca528c4690c79 0xbda515c33d1456 0xcf44c84a5383d6 0x295e1b3836514ab))) (q (q (w 0xd2a52cc48b01a5 0xd1447d4a5b860e 0x29760db82da91f7 0xbda52fc26505e5) (w 0x2986160888904c2 0x2222517c67d145d 0x298452d4a638cfa 0xef41fb4a5b9112)) (q (w 0x26664cc82da94cb 0x4aa533c5491165 0x27fa534c009000e 0xa0c3ef49ff862e) (w 0xc2c3394a6b850a 0x29be47d888894db 0x16ba538c02302cd 0x296c16c4a738af6))))))) (q (q (q (q (q (q (w 0x19e45374a5b8582 0xcfc33c888894df 0x29de4b086b894eb 0x29e643f82870fb9) (w 0x1f563ea828710c5 0x29ee24485cb07ed 0x29f601e80430195 0x29fe42c82870fa5)) (q (w 0x1ae2540c5e3101d 0x15fc2dc4a838cd6 0x2a1e01084c2950b 0x2a263e882871095) (w 0x258253dc3bd14f5 0x2a2e35f86bb0c36 0x24f6200893d0ed5 0x178c2f38a8d86fe))) (q (q (w 0x295c5278a2c951f 0xcbc1518366945b 0x1af432f86be949f 0xb04162812a8d7b) (w 0x8c12181ba8d7f 0x225e012889694af 0x138a4e9c04313a5 0x13ac4e744e389da)) (q (w 0x27060bd89c09523 0x10e24bec67d12f9 0x1b7c00244398a76 0x1b5e36b80048dbf) (w 0x882002c6dd0009 0x1cec11046dd8e72 0x88639f82208e73 0xafa39dc753057d)))) (q (q (q (w 0x1d4415f473f8eaa 0x1d4e3ab82be8ea3 0x100215fc74f057d 0x1dfc200474f8efa) (w 0x1d5e3c184008eab 0x10023bec7850801 0x1e5425344018f0e 0x1dfe3d4857c894f)) (q (w 0x15f23c1c7ad0af9 0x1eac2be47858f4e 0x15f63d2857c8f0f 0x1cba381c7c70e05) (w 0x1f1c3b8472f8f8e 0x1e563e387968ee3 0x1b723cbc7c70f6d 0x1f1c15f46dd8f8e))) (q (q (w 0x1d3e3e3874e857f 0x1be22bec7c70af9 0x1f2439246f98f92 0x1d6e3e4875a8e4b) (w 0x1ce236bc7c90dad 0x1f243a847398f92 0x1d563e487548ea3 0x1baa3c2c7c90f09)) (q (w 0x1f1437d46eb8f8a 0x1c9e3e287268df7 0x1daa399c7c50e65 0x1f143ba476b8f8a) (w 0x1cee3e2873a8eeb 0x1ca23bfc7c50efd 0x1efc3de47298f7e 0x1dde3df87768f4b))))) (q (q (q (q (w 0x123c7c7bf0f1d 0x1efc11040058f7e 0x1d5e3df87568443 0x1bfa376c7a10dd9) (w 0x1e8438a46ff8f42 0x1c7e3d0871e8e2b 0x1de23b6c7a10ed9 0x1e843c847798f42)) (q (w 0x1e7e3d0879e8f23 0x1df236fc7a10dbd 0x1d94396477d8f42 0x1c5e3b287168e5b) (w 0x1bba39bc7650e6d 0x1d9438046ef8eca 0x1d8e3b287628e03 0x1d32390c7650e41))) (q (q (w 0x25f4178474d8eca 0x1a7c2f0859c8ecb 0x1e9e0cc85908f43 0x1ea60cc88f105a9) (w 0x29ea3d5c54b0811 0x19f42df47ad80f6 0x19123dec1e10f6f 0x1eaa3dfc5f10906)) (q (w 0xb1416d47c58a8a 0x23ec47747c7835a 0xa242f18a508f93 0x12242eb83f691e3) (w 0x29ee20888e492fb 0x2a4e2c6858f0462 0x129454ac3a50db1 0xd5254bc4d309ae)))) (q (q (q (w 0x4740064a998512 0xb040d582da9537 0x152c23b856c953b 0x2a86256800c953f) (w 0x854179834311e9 0x184c2e688a5042e 0x802551c1e10cf2 0xb52552c28700ca)) (q (w 0xd041b24aa78332 0xa5415083389553 0x2a9a19cc36706c2 0x1a9a555ca1f0caa) (w 0x2abe2e18aad8bfa 0x2562558c2b305cd 0x99c0654ab382de 0x1d9c1be4ab584b6))) (q (q (w 0xb7c52b8166956f 0x163432886969573 0x128424f89349577 0x2afe23283e0957b) (w 0x163a560c4610ac1 0x12ec32b82df0322 0x7140e589369587 0x6440df81fa958b)) (q (w 0x2b1e160897f05e6 0x8a2564c2c305b1 0x352565c2a1052a 0x64452b8201009e) (w 0x41436c4a5783e6 0x17fc0e485ac959b 0xaec3a14acf8af6 0x2426298890895a3)))))) (q (q (q (q (q (w 0x2b4e22b84610801 0x27e2070c0e1029d 0x1c2408b4ad58392 0xaec49b4ad7800a) (w 0x2b6e56587ce95b3 0x1c22564cac91595 0xcc56b4add800a 0x4dc0ff80f701e2)) (q (w 0x2b860c087ce95bf 0xb9a563c67f158d 0x2ac416e4ae3825e 0x2ac61008191025e) (w 0x1b8a572cabd0975 0x4dc07b80f10212 0x17c02b86e295cf 0x2bae0788ae715d3))) (q (q (w 0x1b8c15d810505cd 0x6540e381c10e86 0x2bb610081ff0336 0x414577c2bd05cd) (w 0x2bc45748aec95e3 0x2bb62c1865c95d3 0x1572579c1c10e79 0x75c0fd4af58a62)) (q (w 0x1ffc19f881095ef 0x2bee0aa815c95f3 0x200257ec65b05cd 0xd544004aff82de) (w 0x16340cd837c9603 0xb0416c4b038b16 0x2c1e29686a8960b 0x226a584c1c90b5d)))) (q (q (q (w 0x162431e4b0b8766 0x1ac23283e10402 0x2c3e32a82e4961b 0x2c4617581c70dc5) (w 0x2c4e035837107c1 0x18d258ac1c705d1 0x11d406a4b178bc2 0x2c6604d80830812)) (q (w 0x200258dc1810f99 0x4245664b1d850a 0x4da58fc2e9159b 0x178c2c54b2180d6) (w 0x9b458d83669647 0x18b435086cb050e 0x1a0c50f4b258aae 0x2c961988b24964f))) (q (q (w 0x211c594c5e312a1 0xc9a592c285164a 0x2cb636e8b2b8eb2 0x2cbe34f86970602) (w 0x2be41ae4b318bc6 0x1d0c5694b3382d2 0x1a5c2b086850602 0x2cd641b85e30d3e)) (q (w 0xd9c1ae833f0d95 0x2ce62f18aba966f 0x1a1c2b086330d2d 0x15c07886d90e7a) (w 0x9f4139813700be 0x2cec08188ca9677 0x9f459a82c1050a 0x232e1368b3304e6))))) (q (q (q (q (w 0x1f544188181166d 0x9b431685571196 0xba23eac331164a 0x7d434b8655025e) (w 0x232e4058b390bc6 0x2c9634b868515a5 0x232c57585610c66 0x211a3eac7d5100a)) (q (w 0x9cc13e87d51662 0x2caa3eac2cd050a 0x118434283010e9e 0x18f434f869708ae) (w 0x232e59c85e3032a 0x1d02599c2cd1016 0x2cca59ac1c10576 0x2c0a599c34d0faa))) (q (q (w 0x1a5c3288685127a 0x2c3431e845708c2 0x232c4234b038bc6 0xd544654b0d82de) (w 0x232e1668b0d1016 0x232a586c16f06a9 0xe623eac7d51666 0x1314465c421004a)) (q (w 0x9f45984b3382ce 0x2cc6166828504e6 0x272259dc4e90981 0x2cf645a869b0d0a) (w 0x202a59fc6a71391 0xaec32e4b319662 0x2d0e343869a9683 0x68c5a2c6df0e55)))) (q (q (q (w 0x2c0e581880a968f 0xcec5a4c6770d81 0x12dc5988b029697 0x94435347d58faa) (w 0x1a9c2fe864a9607 0x2d363aa878a9663 0x15c09b803303f9 0x2d465a6846c969f)) (q (w 0x7f25a9c12f05d5 0x2c3c5814b558322 0x1b743a24b57849e 0x16425adc28f16b3) (w 0x7d41724b5d8032 0x19ec1dc84da96bf 0x2d8e1d9840896c3 0x4025b2c2bb05c9))) (q (q (w 0x137a5b3c6d30dee 0x2d725b4c4a909d2 0x6444cf4b5d8336 0x2dae371877a933f) (w 0xcfc1af832f1515 0x19642d74b6d8d8a 0x494091800c96df 0xa3c3a6840096e3)) (q (w 0x1a5c581822f0bd6 0x1a0c45a85310a6e 0x2be4198835c8e9b 0x5bc0b4880116e7) (w 0x2dde12782ea96eb 0x2b8a5bcc2ff0cb9 0x2dee1188b5b05fe 0x1a5c55d865516bd)))))))) (q (q (q (q (q (q (q (w 0x1a1c5bd869a96bf 0x1d725bdc23116b6 0x1a6c0cd83270db2 0x4cc084865503fa) (w 0x93c57882eb05ca 0x2d7c1188b7b043e 0x5b43a68b7516bf 0x2dee13682cd02de)) (q (w 0x1d345bec31b11c9 0x10b445a822f1606 0x1a5c2f585310ac2 0x16bc3064b7f8d06) (w 0xcc01a8b3f0b0a 0x4dc0788117169e 0x1c245818b7f00ca 0x14c43be87c10eae))) (q (q (w 0x10b434186970bd6 0x10b42008aeb0ac2 0x1a5c2f585310ac2 0x40804b818d06) (w 0x1bdc3848b83822e 0x4dc06c874f0eae 0x10b41668b7f00ca 0x1a5c2f585310ac2)) (q (w 0x2df25bfcb810d06 0x2df611786831606 0x18345c2c57b0cb9 0x1f044728b3f0576) (w 0x3643ab84a70efa 0x2df43a68065026e 0x8bc2f58b8116fe 0x22d429886971606)))) (q (q (q (w 0x158421687d50d06 0x127c4b6846c8e9b 0x1e4434b85410bd6 0x1d143a586870f2a) (w 0x1d5e216828f16b6 0x17b459fc22f0d3d 0xdc43c7846c96fb 0x127c19384bb0ebe)) (q (w 0x158421689c9167a 0x17ac1bb89488f1f 0x1d5c10f878e96ff 0x1d5e5bf856116fa) (w 0x1d041b8879108d9 0x2cf424f831b0976 0x2d0a3c7c42d1392 0x1e3c2b04b818636))) (q (q (w 0x2dfc5be875704de 0x2b5c171865c8eaf 0x16242c18b4f03fa 0x2cbc342849f0976) (w 0x4dc07b80f11392 0x1d5c032828304e2 0x15842168b7d16fe 0x25dc56a83b08eaf)) (q (w 0x4040008375022e 0x45e035813701b2 0x1a5c30785eb08da 0x1c0c3b887970f22) (w 0x1d143a586870df2 0x2df41478b5b0e8e 0x20c237cc561085a 0x1972381c82f16d2))))) (q (q (q (q (w 0x25dc236878b0ea2 0x16242c28ad7006a 0x4dc0fe80d90336 0x1d6c1934585859a) (w 0x1d46035846d0f16 0x1dec23683b112ed 0x2b5436c86e30f1a 0x4140cd85890212)) (q (w 0x1d4409b81fd0b0a 0x2cf434285070d2e 0x158421682cd1392 0x10344c786968b0b) (w 0x93c2c247518bd6 0xb3437c821f04a2 0x2dec2b0875116fa 0x11b430781168b0b))) (q (q (w 0x1b843bc87910f86 0x10b43a087430dfe 0x45e5c085610ea2 0x45a370c76908d9) (w 0x2df4166858504de 0x19ec5b4411796f6 0x200a2c2c85b1102 0x20142c2867716d2)) (q (w 0x197428389c88b0b 0x1a6c17f85850af6 0x1616081852d0d0e 0x1b743ac83271679) (w 0x9c409b82cd0b0a 0x45c032828308ce 0x10b43a687570ea2 0x1f541668b7b0ac2)))) (q (q (q (w 0x5bc5af411796fa 0x15744468b7502da 0x9b43ea82cd022e 0x161601a85ae822f) (w 0x1be6128824f13f1 0x16aa3a6c57b0b19 0x1da62188757886e 0x2dca2c2c0330b09)) (q (w 0x1b643a4478f82d2 0xdf6206837c8e93 0x162a3cbc6130c99 0x1a2c3544ad78af6) (w 0xb0433f82f2967b 0x2cee2548b3a969f 0x1af25afc33105bd 0xee42dc4b7b8c26))) (q (q (w 0x2e2630985cb170f 0x13125c5c57b0b09 0x12341f94b8d8952 0x2e4603583de971f) (w 0x14dc2af842f0d49 0x2e563a786f69727 0xf7a5cbc98f0d31 0x2cec4024b9988a6)) (q (w 0x3645b34b3b9006 0x2e76013800c9737 0x53a59dc06b1675 0x15c4d2470f8e1e) (w 0x45e08b880a973f 0x2cfa5d0c01703f9 0x184c3684b3f8462 0x8025d1c6bb0d82)))))) (q (q (q (q (q (w 0x233202fc19b00be 0x2e6a5d2c4a909d2 0x2e9e0ff81370066 0x2cee166805f1676) (w 0xd8a5d4c67f1111 0x45c59d4bab8d8a 0x2eb629684dc9677 0x41441e86770e05)) (q (w 0x14b43aa86d70a62 0x1b643c647038206 0x15c032846d01e2 0x103420789488f1b) (w 0x2eb61ce8bac975f 0x162434b4bb18206 0x2af43c084bb0a12 0x7fc07880330db2))) (q (q (w 0x3dc3c681370402 0x15842ae8baf085a 0x2ece59d81170faa 0x7fc25d80331579) (w 0xf845d78453026e 0x2ed6035837101ee 0x2cee08b8b3b1766 0x114c1d88ae90ef5)) (q (w 0x2cbc2c483dd07c2 0x5bc0e481c1038e 0x1ac100819503fe 0x20ec15687ce95d3) (w 0x2d3e57c8b4f1767 0x5a41668ae916e6 0x1ac0ff81bf02da 0xf842ac86a8976f)))) (q (q (q (w 0x2edc34186970b12 0x1aa25dbc06b0402 0x25fc3ff4bb98a6e 0x2b8a5dec3311777) (w 0x162425d8bbf8cb6 0x6540ff81c1165e 0x2d3c5ba4bc18402 0x16245614b4f82da)) (q (w 0x6445588bbc96eb 0x2bfc19881350402 0x2c02558c1171676 0x10343704b01822e) (w 0x1ac5d3437d86fa 0x1a6c34285408dc3 0x2bc40eb4541916a 0x15ec19386d7043e))) (q (q (w 0x7ec55d858f0bda 0x2dca59dc75b00be 0x14c41758adb15c2 0xc9c17e87550e06) (w 0xb3459d819503ee 0x19402b834d00be 0x150418b8b050eb6 0x1e2c3c4872f0f2a)) (q (w 0x17c032837d08da 0x15843a8855d085a 0x7dc1668ba683ef 0x1a2c35341f780be) (w 0x2c0437081f685fb 0x45c3ea82cd00be 0xdf6585840883ef 0x2f22a0c6130b85))))) (q (q (q (q (w 0x6540e080a90132 0x1bc4032820103fe 0x1b5c369846d0dea 0x2bac5cf80f10f26) (w 0x1e3456f40bd81ee 0x15745d7842d017a 0x1f545da80f70ac2 0x102205ec1f7022e)) (q (w 0xa6411441f78846 0x1b8657f80bc8533 0x2be41988ac71765 0x203a378c16d0f1e) (w 0x13a41be47038d8a 0x14a440884a91006 0x1bc457488050a42 0x6fc5a7437d859a))) (q (q (w 0xdf409a8bc103fe 0x5bc55887d5059a 0xdf608b86e1017a 0x1dc20480ad01a5) (w 0x295c16e82c5001a 0x1f34564848d1632 0x1b2c29085291006 0x12341568b30815b)) (q (w 0x2b440788030f9a 0x1a8434186970bc2 0x2b60b681690aae 0x201409a8b750401) (w 0x2b419886830d2e 0x1b841be8bb70662 0x45c3ea8ab1017a 0x103c44940ad9016)))) (q (q (q (w 0x1ecc2f740bd881a 0xdf611c81178efa 0x1832370c40f022d 0x178432746f18f86) (w 0x1e2e342869a8f13 0x1e362e586130b75 0x1d023c7c31b06a5 0x16ea3cac26f04f2)) (q (w 0x201a3eac61703ce 0xa8c54540ad815a 0x1b1433c833f16da 0x139433685b894af) (w 0x2ac62e583b90c26 0x1b02563c50309bd 0x12a42724ac98cce 0x2b7e59e88e495b7))) (q (q (w 0xb9a570c49f0975 0xcec5454ae99262 0xcec53b4aeb8d8a 0x29de36282a3052e) (w 0x2c12580c37507b9 0x7240fe4b198662 0x2b5421985ae9663 0x274259dc1c90af6)) (q (w 0x184c53b85cb0c26 0x126c25d4b4f8d8a 0x13a42548b6096db 0x2dd61ce84dc96c3) (w 0xe625d3c3b907ed 0x2ece26084c3083a 0x1240934bb58012 0xf725dbc4df09b6))))))) (q (q (q (q (q (q (w 0x24442614bbd86d2 0x14c43be49118982 0x14c43c04bc18a6e 0x17f43554bc38a6e) (w 0x2f1e2f1863c978b 0x15825e4c4470d81 0x119c2af4bcb88c6 0x2f3e33582da979b)) (q (w 0x40c5e8c39d09c9 0x139433685be97a7 0x2f5e18b899697ab 0x178c4a44ac39586) (w 0x20444ee87cc9293 0x22de25488b697b3 0xd5a5edc6850d2d 0xe6c1fa4bdd8646))) (q (q (w 0x841f74bdf91e6 0xc5c34f4be187ee 0x2f960e481fa97c7 0xbaa5f3c2690c4d) (w 0x2fae26e8be98206 0x20c1c3848107e1 0xe1e2fe89f88107 0x12061dd812509b9)) (q (w 0x257a4fcc4b10019 0x2840b3495f8c32 0x2fbe4c982d897db 0x157a5f8c77b0761) (w 0x2fce22983d90862 0xd524b8c68112e1 0x1be41aa4bf596ee 0x2fe61d0875697ef)))) (q (q (q (w 0x2fee1b685eb0b15 0xeb23b4c7690abd 0x1db43d94bfd806e 0xba25ffc5ef06fe) (w 0x1b7c5668c0183a2 0x16aa601c7410e7a 0x1da4602c42f0856 0x301e3dc860e8ed3)) (q (w 0x76069801d01a1 0x136a13fc27f06ad 0x8dc0cf4c098a9a 0x2e2633b8b889817) (w 0x194436085fd0b59 0x1a62606c69b0d02 0x111c1e44c0f8642 0x304e28e84089823))) (q (q (w 0x17ba60ac0e502a9 0x44a60bc6dd0f5e 0x2f3260cc0050e12 0x11c42ba4c1b82da) (w 0x307e22283cc983b 0x27c2610c07b0019 0x27c6363833b065e 0x294a561c3711585)) (q (w 0x178c5cb4a538cfa 0x50a612c3711847 0x184c53b4c278242 0xdc41ee4c298cea) (w 0x151c01f83c89857 0x2902616c4df09c2 0x17c43274a41807a 0x308e1908c22985f))))) (q (q (q (q (w 0x157a618c12109bd 0x1fc0a44c3388ca 0x30de235863c986b 0xf2261cc46b0ac1) (w 0x1fc0064c3b888a 0x30fe19d8360987b 0x5a44d04c41949e 0x310e1d183d89343)) (q (w 0x31160a1803b0291 0xdfa623ca470b35 0x2392624c6d30ece 0x12ac2624c4b8d16) (w 0x313e150835c989b 0x31462f981b30b31 0x1662629c4650ab5 0x126c2694c558afe))) (q (q (w 0x2e562298b9498af 0x138252fc26914bd 0x11c0f74c598952 0x3176023800c98b7) (w 0x1b8a62fc6050d49 0x2a5c630c1070216 0x10ea631c7810802 0x18141cf84398872)) (q (w 0x60456583668877 0x1aec52f896098cb 0x163a633c8fb0d7a 0xe2425f4c6986e2) (w 0x139c4764c6b89e6 0x28a60338a2898db 0x193a637c25903dd 0x14bc2ae4c718912)))) (q (q (q (w 0xc8c59f835698e7 0x2bc40e78ad898eb 0x15d256cc2eb05ce 0x135263bc4ed0912) (w 0xc3447a4c79821a 0x2e7263dc36706c2 0x31f616f82d9058a 0x130263fc331098a)) (q (w 0x13b42b64c8189ea 0xe2c2634c838912 0x321e2478572990b 0x1874644c3b50b71) (w 0x184c35b4c8b8cea 0x28c4554c8d8cea 0x323e23b84088147 0x1864648c54b0d79))) (q (q (w 0x325633d84e09927 0x51264bc2450371 0x19ec4664c998122 0x31ee63d82de919b) (w 0x130a64dc1ad05bd 0x15fc4964c9d8712 0x137c22284e0993f 0x130420e84c29943)) (q (w 0x32961df889a9947 0x1aea653c28306a9 0x15ca189c313061a 0x148c2634ca9830a) (w 0x136c02484de9957 0x32be02384e0995b 0x1aea658c067026d 0x22325f3c6b717ce)))))) (q (q (q (q (q (w 0x1e410b4cb38a6a 0x32de0df82ea996b 0x22aa65cc47307f1 0x19a46564cbb8142) (w 0x11f42b74cbd8cbe 0x11f41c283f0997f 0x330e2ff88d49983 0x131a662c3311935)) (q (w 0x235c2044cc78712 0x12b426048d789c6 0xeec66088d69993 0x17e21ddc07b023e) (w 0x12b464e48d78492 0x332e2bf859a9983 0x40c666c04f0281 0x1514346851a999f))) (q (q (w 0x334604383f08a37 0x334e33d83b90b81 0x17e24b3c32312cd 0x12bc6564cd5848e) (w 0x3366142863a99af 0x233266dc32105a9 0x28406a4cdd8962 0x11cc3264cdf890e)) (q (w 0x338e0c8859e99c3 0xfda2edc1f30bb5 0x10fc1f84ce5876a 0x339e08f84dd00f6) (w 0x136a674c6190c99 0x13dc6634ceb8792 0x23b627588ec99db 0x2a62677c4af09bd)))) (q (q (q (w 0x325c2cb4cf182e2 0xfe264bc66d0b36 0x1ec0a34cf38912 0x33de33f82fa99eb) (w 0x16ba67cc2550c1d 0xcfc1784cfb837e 0x33fe0f082f699fb 0x2712680c4050aa5)) (q (w 0xb0416d49c58cfe 0x341639981d69a07 0x3b2683c2430371 0x340a259c4b302a6) (w 0xc841a94d09835a 0x100c23b895e9a17 0x22bc174495f8d86 0x137c1e289f89a1b))) (q (q (w 0x57a4fcc67b09ba 0x18a2687c5270142 0xb0c16b4d1184be 0xa4446f4d13835a) (w 0x345633e82f291bf 0x16e268bc49d09a9 0x19ec5d24d198cea 0x252e33e894a974b)) (q (w 0x346e30986750b81 0x16ac2d7825503a5 0x1ef62bf87bc9a3b 0x347e1ef81330abd) (w 0x1f8a690c1710f99 0x3ec3714d2382de 0x12b43724d2581e6 0x11c423e84088dcb))))) (q (q (q (q (w 0x22be45782e688fb 0x14842044d27821a 0x3022695c5291a53 0x1a6a604c677095e) (w 0x13dc0a44d2d864a 0x50c04684fa9a5f 0x13bc26e4d31827e 0x17dc2ce4d338242)) (q (w 0x1ef62e487bc9a6b 0x189a69bc2370d3d 0xb5269cc26b089a 0x28aa69bc3251a6e) (w 0xdc26a4d3b8cd6 0xeba69ec11105d2 0x10543244d3f8856 0xb6418b88b49a83))) (q (q (w 0x35164cc8a6e9a87 0x34ca45bc4e9116d 0x79c5034d478a92 0x352633882da940f) (w 0x352e25484e91939 0xf625c3c57f170d 0x19a42724d4d8822 0xcbc19d4d4f8d82)) (q (w 0x1a0c29a86a49aa3 0x1b1430986da9aa7 0x344e1948d129aab 0x28326abc3d10ab5) (w 0x310452789910676 0x47403c813e941b 0x31062fe8634949f 0x33826acc3890989)))) (q (q (q (w 0x10642cb4ce18c32 0x357616382f29ab7 0x13ea19bc4f9066d 0x357e0a1813f0122) (w 0x281a6b0c43f0aed 0x5bc1ab4a078cfa 0x337608d8cdc9ac7 0x15d26b2c4f11199)) (q (w 0x1aea6b3c189091e 0x14942604d698d02 0x235e21288d69ad7 0x3372660c4f71981) (w 0x13e43d64cdd89e2 0x2a7e3618a9e8f5b 0x2ac2687c1831a1d 0x13c41dd4ab18cee))) (q (q (w 0x2d3e33a8b4e8777 0x2f72506c6c51419 0x14ec21d4d6d8502 0x319e33c8c668877) (w 0x25a5d1c6751745 0x125a04ac095000e 0x170204bc4990806 0x2ed224bc5bd0cc2)) (q (w 0x115421d4499895a 0x16f62bd89468877 0x7ea2e0c1c91285 0x15c0fe49478df2) (w 0x1b0c6434bb58396 0x35be0e482e8990f 0x35c6252810709a9 0x1d241464d738746))))))))) (q (q (q (q (q (q (q (q (w 0x35d617f82e48e93 0x9444c6c98d0b59 0x9c2ca83989aef 0xe8c2d545959946) (w 0x19ca6bdc57b1af3 0x13cc2b64d7d8cf2 0x13bc6b34d7f8912 0xcc2d84d678a92)) (q (w 0x1e1c1d285ff09aa 0x10ec200877d0dc6 0x41c2694d818cae 0x14940c285769b07) (w 0x3616364848909e6 0x361e03c81df0429 0x41c6c4c3a91269 0x14fa6c5c88f09a2))) (q (q (w 0x162a6c6c7550f32 0x363e32b836d0bca 0xf9626283e50981 0x364633b84af09c9) (w 0xba26c9cc490975 0x12ea6cac10f057a 0x9543084d9792f6 0x1b4c37b80fc9b33)) (q (w 0x367611681a29b37 0x3dc07c80f1168d 0x1ac0ff81fd045a 0x367e08d8142968f) (w 0x522686c10d1a19 0x2d7a6d0c4f50316 0x22344084b5f8356 0x201c29a88109b47)))) (q (q (q (w 0x369e45a88109b4b 0x326d4cc33101d 0xa4416c82c5196a 0xb140ed800c996b) (w 0x187c3604dab85b2 0x369419d852d1b4a 0x9a45134dad8aba 0x4ae09f835d0256)) (q (w 0x176409581691b59 0xa446d58cb5041a 0x326c27584f716be 0x19bc3358665160a) (w 0xb7c0d282d9058a 0xb6416182290662 0x4ae19882df034a 0x13ac3628da51b45))) (q (q (w 0x5f4471420d8256 0x4ae198812b041a 0x287a106c1db041d 0x4ac404493f927e) (w 0x237c10682288257 0xca4162800d00f2 0x2d7c16f82db065e 0x834102891a841b)) (q (w 0x2a0455d42058256 0xe6449381911016 0x1e41028ca3035a 0x4ac33884c3001a) (w 0x8345af82d9058a 0x27942e1412b8662 0x119c42c42058cea 0x35842b8420d88d6))))) (q (q (q (q (w 0x43c0888d9a944f 0x15242724a81821a 0x149c2b94b5f8cee 0x95431d4cb58906) (w 0x194c62f4d61849e 0x368e0f08a3498bf 0x1a6a253c507094d 0x5ac13f4dab8646)) (q (w 0xb94019811484ff 0x12c26e4dad85ce 0xfc26e4daf808e 0xee44f64db18076) (w 0x14e435249ed8cf6 0x22b43534db38d12 0x36de3bd83ae9b6b 0x36e629c853b11c9))) (q (q (w 0x36ee24284790811 0x21fa6dec66d0989 0x7526dfc6050c12 0x154a6e0c6df0e6a) (w 0x327c4354dc38a1e 0x2e1a64fc85110d2 0xe9c2d74b878b8e 0x371e23288509b8b)) (q (w 0x16ea6e4c8a505ed 0x372e2bf81e10b92 0x3736122823b0c91 0x6826e7c6d30dcd) (w 0x1ccc0e94b45968a 0x119431d4dd18e7a 0x114c1cf83d89ba7 0x27ee4fa89fa9bab)))) (q (q (q (w 0xd8a6ebc4651519 0x19642d64dd98302 0x250a32cc1c905d2 0x48c26f4ddb839e) (w 0x1fca6eec4b10cfe 0x19bc2f085e30b3a 0x62c27785769bbf 0x47c6d881409bc3)) (q (w 0x198c09082f49bc7 0x4844e24de58ce2 0xb5400b8b44938b 0x2b2c04e80ca968b) (w 0x184c2494de780fe 0x250a6f4c43d0792 0x34943c14deb84aa 0x24a26f6c3a3074a))) (q (q (w 0x3646cd492989e2 0x14cc29787809bdf 0x37ce128860c9be3 0xbc43e481d9129d) (w 0x37d647d86c0929f 0x33fa6fbc36b1269 0x13dc2634cff8cfa 0x28826fdc38b1bf3)) (q (w 0x4341734a21837e 0x19f46e54dfd856a 0x37fe01f83c69b97 0x802700c5c50b75) (w 0x12c2dc4e038332 0x1dd41d74e058b76 0x7245184e078f02 0x382e09082f69c13)))))) (q (q (q (q (q (w 0x7fa2d2c5a505c9 0x5b461c4e0d8392 0x383e2f488e49873 0xbd2686c1c91a19) (w 0x1ae262dc2f318b6 0xe7424b4e118cea 0x38563718db69c27 0x170c17d839d0da9)) (q (w 0x196c63c46d58cfa 0x38660868e1785d2 0x134a70dc4a50cb9 0x11c5044e1d821e) (w 0x387e08d81449413 0x2ba2710c121028d 0x15ca574c535021a 0x2bf463c4e238a4a))) (q (q (w 0x133c1754e25821a 0x67a714ca731c4f 0x8e42c64e2b802e 0xc7c3a14e2d8466) (w 0x2341fb4e2f8632 0xadc15c8ac49c63 0x7245b782e49c67 0x2dae5b583ac96df)) (q (w 0x38c271ac32311c9 0x1b5c46e4e3189e2 0x1ba71bc2bd11bb 0x4445194dcf9b9e) (w 0x8cc1ab4a338756 0x38ee393873c9c73 0x38a46864e3d833e 0x4841784d0d8392)))) (q (q (q (w 0x38fe29689329c53 0x802720c1c905d5 0x3cc60c4e4380d6 0x2dbc71389329c8b) (w 0x12c6574e278392 0x391e415860e995f 0x167a724c04b0791 0x2392103c2070406)) (q (w 0xb4c1ab4e4b8c06 0x178c0cc874c9c9b 0x394634186989c9f 0x11941d18d1f09ad) (w 0x347436f87349a3f 0x395629a855a9ca7 0x300a72bc0450791 0x259272cc0f501de))) (q (q (w 0x302c2c549658a6a 0x3bc49a4e5b8b1e 0x397e15b82d49cbb 0x2d6a730c7750761) (w 0x18243524e6396ca 0x2df449b4e658a6e 0x39a629c89349ccf 0x11ba735c37115c1)) (q (w 0xdec2c74b4d969a 0xeac5394e6d8336 0x1582738c1cb1cdf 0x18bc46a4e7388b6) (w 0x39de03583e09ceb 0x1b6273cc48b0add 0xd4273dc73d038e 0x4344474e7d850a))))) (q (q (q (q (w 0x3a06097888e9cff 0x3a0e343831d0d31 0x3a162bd83711645 0xc8c743c28106a1) (w 0x3a2e0b78d0a9d13 0x1a5a746c7390e61 0x10c41ec4e8f8bce 0x178c31a4e91885a)) (q (w 0x3a3674681d49d27 0x3a5656985e70c69 0x3a5e2ff8a11114d 0xd4274cc49d1b2d) (w 0x19442d64e9b8506 0x277e2ff89df1d3b 0x34a74fc1c91b29 0x14bc47246438c86))) (q (q (w 0x3a8e29784009d43 0x28ca752c1110db1 0x72c6e24ea783a2 0x250c0fa82d49b8b) (w 0x36b2754c2b506a2 0x13c464c4add95ba 0x3aae0be81429933 0x1392461c3711185)) (q (w 0x5c46534ead8ce2 0x3abe07d86d8994f 0xc4758c03703fd 0x10b431d4eb3875e) (w 0x5ac54c4eb5886e 0x3ade01a8dee9533 0x3ae624e888f09a2 0x3f475980d91a2d)))) (q (q (q (w 0x10043c087010eea 0x3af65ed8d8c9d77 0x135275fc01b0401 0x71c36b4ec18862) (w 0x3b1609783549d87 0x135271cce390345 0x31843718ec78756 0x2f42f3863c9d93)) (q (w 0x3b361bf8ae09d97 0x345a767c76f0802 0x72c1d581ff005a 0x1d4c17f83509a2f) (w 0x3b4e1bb84ba9da3 0x135421885090f02 0x197424e8ec5111e 0x127436f86d91da2))) (q (q (w 0x15ec68b80f101ee 0xc0e181850c9da3 0x3dc36f8b810e81 0xdfc25d4ed581e2) (w 0xea43ab4ed78ede 0x127476484011b16 0x362e21988ce8eaf 0x3b5276cc53b09a2)) (q (w 0x39c4768827904de 0x3ac276dc2cd1da3 0x318437184d500ae 0x13542188eb29d63) (w 0x1dec762849d111e 0x3c407b849d1d62 0x3b7e24e896d1dbb 0x1eec39e8df305f9))))))) (q (q (q (q (q (q (w 0x3b8e76984009dc3 0x18343dc8ed30ea9 0x3b8e771874305fa 0x9bc13c810b1da9) (w 0x3b9e5c0873c9dcb 0xd3c3c58ee31b19 0x3854771c057026e 0x3b9444784d50862)) (q (w 0x3c407b849d16fe 0x3b7c13782790c5a 0x1b8c3c9846e9dd3 0x2ebc4bb83a5073e) (w 0x3dc7748b1306e2 0x3b7c141862d01e2 0x3b14142880e88df 0x3b947624793911e))) (q (q (w 0x3ac473584009d8b 0x3c407b849d1dba 0x3b8c36c4edd96fe 0xa1413c826f1dce) (w 0x3b1426a84311dba 0x3c407b849d16fe 0x11be76d846f0f26 0x15746f88baf0ac1)) (q (w 0x1e4e0b7810b0db2 0x14cc02b806b1c29 0x1e4c44784d5026e 0x11bc768816f093a) (w 0x11be07880f7059a 0x1dec2008e6b075d 0x11be23787fa8f27 0x1a623c9c6e30f25)))) (q (q (q (w 0x2ebc3c94ec58bda 0x3dc2188e151626 0x71c1754b1381e2 0x31e46868b13175f) (w 0x3436086888f093a 0x1d4a237c46f0ff6 0x1a1432e86550606 0x39b476986df0eae)) (q (w 0x41c166849d0af6 0x2202181c88f0216 0x1ffc53a88890cfa 0x233c4008af91da3) (w 0x80412781d69db7 0x149c2044edd83fa 0x10cc76d4edf8a3e 0xc0c07b8b7f0f26))) (q (q (w 0x134408181070216 0xc0e237849d111e 0x3b6e200872102f1 0x19743a982ff0d35) (w 0x3c43ab86df0a12 0x15ec7388e6d1da6 0x1d5e18182cd093a 0x135457c81031da1)) (q (w 0x3b4601b81fc9ce3 0x3b4e085805709aa 0x135439881311db9 0x12747698b130dae) (w 0x2caa589c0f101ee 0x1a7432e82ff057e 0x142425d85890b0e 0x1d0430682fc857f))))) (q (q (q (q (w 0x1a0c0bc8b03050e 0x11bc4004b2b832a 0x7e459581369dc7 0x1c846308eb10f72) (w 0x14ec20087550efa 0x3c407b849d0a72 0x39c2595cb7f1626 0x2dfc5958d8d0862)) (q (w 0x3c45898195057e 0xc9a595c49d059a 0x1d8c34f86970d0e 0x14cc25d84010b12) (w 0x3b8c5bf82bf1656 0x1d5c0788b13032a 0x11bc166849d0606 0x1a6215fc7fb1a1a))) (q (q (w 0x86c0eb43038d0e 0x36740d181ff08df 0x367471c47579dba 0x71413c8ed48ec7) (w 0x20043b181fd0402 0x1b7c398872b0eae 0x3dc09781310dae 0x41c08682bf059a)) (q (w 0x2c4e44787638216 0xd72595c1911775 0x9b405480bf1636 0x2cac0fe8201049e) (w 0x104c4a88af90662 0x364c25d840d0822 0x1cac3ab83a30752 0x1b5c36f86f50e62)))) (q (q (q (w 0x2c4c07b812f0262 0x134408681070216 0xafc166849d111e 0x2e442168400817f) (w 0x133c0838c611892 0x2c4e0c288088827 0x68c11b82330d39 0x2c4c5b9826d0402)) (q (w 0x12ec20985090a72 0x434166849d1be2 0x104425d44138216 0xfec24e853f12a2) (w 0x10342b04b2b87fa 0x1d8c2098b2b0976 0x1b7c36c87990e56 0x2fc15f849d0dae))) (q (q (w 0x4bc08580f101ee 0x367476944138262 0x1d8e3968eb10dc6 0x7f434585a90d4d) (w 0x2cae3958d9d0f2a 0x8040d1823306a1 0x1b7c70a872b1656 0x1c9c7704b2b8862)) (q (w 0x8b41378d9d050a 0x2cac1d58ed31d66 0x1d8c3bd84d50862 0xd4c2d18b789657) (w 0xd543ca868b05fa 0x15c09a86df1c2a 0x1cac3ab4b2b9656 0x2dce36b86df0e62)))))) (q (q (q (q (q (w 0x3b3c03583a3074a 0x2caa5ddc53f07fa 0x10c429c840106d6 0x3dc078876309aa) (w 0x13542188bbb093a 0x3dc07887630f46 0xdac70a4b2b893a 0x389c17581c70802)) (q (w 0x127426a84310a72 0x8040c882da9777 0x197415982bb0f2a 0xe8c1d287830dbe) (w 0xff42848ecf00d6 0x20045958bbb0a7e 0x1e8c05f84d50862 0x3dc07884130ec6))) (q (q (w 0x127425d82cd057e 0x310662086c09657 0xc9c119822f0401 0x36747594d0d8d0e) (w 0x1b4c39483ab1da6 0x1d8c3bd87590ebe 0x1ac206837e8ebf 0x20040b781370ac2)) (q (w 0x104c3b1876f1656 0xb3415f80f701e2 0x1ffa595c49d0976 0x39c61988e39960a) (w 0x267e69e899f1da5 0xcc44cf8e411c29 0x127426a84311ce2 0x3ac629c8400933f)))) (q (q (q (w 0x9ec10082350181 0x142432e82bb0e82 0x7040548eb10a7e 0x1cc439581790eae) (w 0x1b7c5a386f50e36 0xe9409b87830dae 0x1ac1d1836b07a2 0x135421884bb133e)) (q (w 0x3dc07887630f46 0x2a61a6849d059a 0x3060fe8d9d03fd 0x1a5c34f81351a19) (w 0x1d7c20684110ac2 0x1d8c3b784d506fe 0x10020bcc34d059a 0x12ec0bc823586d6))) (q (q (w 0x1d8c59580a90a5e 0x3c420984d50862 0xb3424e80bf01ee 0xf4c62440a9857e) (w 0x2a43fd40bf802a 0x5e62d482ea8153 0x2a415fc0f90ff9 0xf4636f87528153)) (q (w 0x14ec3418e990801 0x5bc2b044138a72 0x1d7e1918ec48deb 0x1ae23b1cb85075d) (w 0x2a43f1499f91f6 0x172c24483ee9657 0x2e162a28408968f 0x1d5a55cc3311571))))) (q (q (q (q (w 0x15f43c187230e6e 0x2f165e284969a1b 0xc0a6a2c2c11a89 0xe7c49a43038636) (w 0x35441b2493586e6 0x7144724d5186ce 0x341439e4eb18752 0x3afe00a8ebe9a0b)) (q (w 0xbd255cc17d1571 0x2ae43fe4ec5867e 0x3b4e0be835c9573 0xbd276ac1eb0b7d) (w 0x445d04ee193c2 0x4400b82009743 0x3b96160890c9dc7 0x1f32774c5cb1a35))) (q (q (w 0x1cc476e4eeb8312 0x10ac21986349ddb 0x3bc6138873c9ddf 0x12ec26880191d6d) (w 0x2a4779c49d111e 0x391607d8e449deb 0x2dca77bc2310401 0x3b725b9c01906e2)) (q (w 0x373a76ec3d30746 0x3be610080c38186 0x66415a81931145 0x7fc12a86389147) (w 0x15fc68c463984e6 0x3b1277dc5c50c26 0x1df43c34ec58cf2 0x3bfe3c3865c9dfb)))) (q (q (q (w 0x1cf2780c67905f5 0x3bc2781c27d04e6 0x373c0fe427b84f6 0x1b6439e827b049e) (w 0x397e18e8e5e9de3 0x2dce1d183d316e5 0x7ea061c0c303fd 0xc94782cac51de2)) (q (w 0x3c2606c8c189e0f 0x223c24e84d1006a 0x3c3600c84ba9e17 0x3c2e24e80a91e16) (w 0xe8c200873703ad 0x2bcc0fd4f0f873e 0x3c4e0e081fa9e23 0xc7c18c87951e21))) (q (q (w 0x250a788c2b505aa 0x8d425d4f158382 0xad46f6865d0d0a 0x12744b6839f093a) (w 0x43c08880fb0dc6 0xd4c74d8174846b 0x30a74dc71d0642 0x197404c868715e6)) (q (w 0x34fc3c383fb086a 0x1b8c3bd86df1c2a 0x1a7a061c6d90de6 0x364c25d8af38822) (w 0x3c6624e82d31e2f 0xc947788f050185 0x5dc78c82d5063a 0x1c7424e82b51d36)))))))) (q (q (q (q (q (q (q (w 0x3bc477c40c38db2 0x26418e8177086a 0x3c4469b8e151a7e 0x6642e08b7f05aa) (w 0x1bcc38e82350186 0x1b8c36c86df0ef6 0x43c05482b501f6 0x195434b40998222)) (q (w 0x2640548eb88187 0x3c2c447849d09a2 0x12ea04cc49d1e1a 0x5de24e84d11aae) (w 0x3ec692840d1dad 0xd40bb84bb0ab6 0x26424e888f09a2 0x5f44a941779dea))) (q (q (w 0x100418e878a846b 0x17b42158d3f1e0a 0x2dfc55d896d0ab6 0x3ec69280f30ef6) (w 0x66444784d1006a 0x5dc04c80a9093a 0xf7c1bf40999dea 0xdac1d2893482ef)) (q (w 0x1bce0188ed0886b 0x1354019802d03f9 0x270c07646f38de6 0x270e208863c926b) (w 0x1002683c0231a0d 0x3c124e1cad31386 0x43c26a4d3f856e 0x19742e087869aaf)))) (q (q (q (w 0x1e1e24e82b50a12 0x17ba74dc6131c21 0x3b462008eb99d6a 0x312460c8edd09a9) (w 0xb3c32a869d0822 0xb4437986d70e62 0x12ec07980fb093a 0x10447684c49893a)) (q (w 0x1e543c58d370d3e 0x3b463da83211702 0x37b476bc5090cb9 0x3ec60c84d5086a) (w 0x38026f6c49d01e6 0x380633a857f0c26 0x3b7633c833f0d75 0x3852778c2d30d3d))) (q (q (w 0x1354169831d1e0e 0xdfc1fd8c191e2e 0x3ec692876f1bda 0x37b624e8c4901e6) (w 0x1a1c78185ef0d3d 0x1dac2be87b30cba 0x16c41bf87670eda 0xb401983df03fe)) (q (w 0x10c4216843709aa 0xb4c0c980fb1b1a 0x1e2c579849d0de6 0x37b437982d3116a) (w 0x2a404c849d1892 0x1ecc4c185ee9893 0x2a343be83a500b6 0x14cc297869f0822))))) (q (q (q (q (w 0x1bcc0c982d31892 0x2a404c80fb1bda 0x44c26a4c49893a 0x1420087090862) (w 0x3cc07d849d1a4a 0x127462484ba8e13 0x19742f68d3e9893 0x135470a857b0e9a)) (q (w 0x30644b683ff0a12 0x1bcc07d80f30e12 0x1274624819916fe 0x16c2624c0990152) (w 0x1b7c3c34d3f8392 0xad469e80fb01e6 0x3c4c3a04787893a 0x5cc169831d04f6))) (q (q (w 0x10442b08d370d3e 0xad4200853f081a 0x3ae434f4ded8f46 0xad416a819303f2) (w 0x3c543a04e1587f6 0x1a1c70a83251d73 0xf7c69f87830cba 0x10c4216843706fe)) (q (w 0x3b443c38ded07f6 0x1ed420987190976 0x1b4c36f86d90ede 0x26405480f31a4a) (w 0x127415a8d3d01f6 0x1b7c75c47879892 0xb54079831d064a 0x3ec69e87870332)))) (q (q (q (w 0x1e1e24e8c49056a 0x135451f83d30ead 0x1a8c2ff8efe8eaf 0x31263b6872a8d47) (w 0xcc1ef80c106fe 0x10c421684d5005a 0xcc26a4ded8002 0x1cac1d2805b0182)) (q (w 0x46f6877d151a 0x1cac39a87569c2b 0x2dcc26a475781b2 0x2dce00c849d1832) (w 0xdac70a877d0eae 0x2a343abc49d0032 0x17142cb4eb98032 0x2bbe0878aee9da3))) (q (q (w 0x1b8c00d801503f9 0x441f04ef59b2a 0x62c4f883609df3 0x71c01880c09dff) (w 0x3c16142863c9e07 0x1dc4783c1c9075d 0x1cb43b38f031dea 0x3bd61fe8ecf06fe)) (q (w 0x2a045778b111775 0x15fc7684b118032 0x3b465d08d9a9777 0x1b8a781c0191b35) (w 0x3854785c01915de 0x3c3629785330802 0x2a047858db709a9 0xdac74c86551a7a)))))) (q (q (q (q (q (w 0x2642998787093a 0x1274786801903e6 0x36de0f987870132 0x86c59f823315ed) (w 0x1dec3ad8737064e 0x37bc26a83af0ee6 0x1bf439481a28437 0x1bcc07e82330eb7)) (q (w 0x1a7c343821b0006 0x1d5c75c84111d32 0x1e1c054849d1b6e 0x7cc04c852f0a66) (w 0x2834407421b8032 0x36de11b81a295ef 0x86e24e821b0975 0x15f432e82ff0e7d))) (q (q (w 0x1e2c6db87230e52 0x2a475c850917b6 0x37b437980030032 0x12740f980990f0e) (w 0x19741e98d0c8e7f 0x2dcc06c80dd09aa 0x7cc3c380a9093a 0x15f432e4b738032)) (q (w 0x364c1bf80dd0ece 0x127475c850916e6 0x7cc05487870132 0x3b025b9c73f0032) (w 0x26439f8b731e12 0x12740f980a90032 0xcc01680c08e7f 0x1bcc6ce8eb309aa)))) (q (q (q (w 0x3c241d784d496e7 0x1e74392877716e6 0x10444a8853f0f32 0x1cfc1fd83fd06d6) (w 0x1e1c04c80a9093a 0x86c39fc01903e6 0x1844139863c9a1b 0x343425d4ec18c6a)) (q (w 0xe9477a4d0d893a 0x12740888e1509aa 0x38560f987870132 0x10c470a8aef1b35) (w 0x26424e8a8109aa 0x34340f980a90f0e 0x2dcc7854e158032 0x1e743d187250eee))) (q (q (w 0x254400c853f0f32 0xfec1fe836b0822 0x1e1c04c849d1c2a 0x86e686821b03e6) (w 0x3bfc1b2825f1321 0x12ea3bbc6c70316 0x2d0210dc49d0436 0x1ca46ce47a38d0e)) (q (w 0x366c37e86f31a2e 0x2a43c3849d01fa 0xc5c3c546fd83e6 0x2d0645e87e28e53) (w 0x10c46f68f0909a9 0x295c43a4b7387f6 0x28ac62d4d0d906a 0x28ae1608679067e))))) (q (q (q (q (w 0x5f44f887770d79 0x39c440047778d8e 0x27c60f987870ffa 0x7cc3c380a91da1) (w 0x86c0e48d951466 0xf7c469421b93e2 0x28ce09f8143009e 0x1dc468bc1c51d65)) (q (w 0x135437486e70e72 0x7ec1008f0900de 0x345c0ff46e78de6 0xc06c806f09aa) (w 0x1b7437686ff01fa 0x68c391872b0ee2 0x5c4191834f0dce 0x103420885610d3e))) (q (q (w 0x1e1c0548eb90eae 0x2e0404c852f0a66 0x12ec00c821b03e6 0x3a7c37e46e7893a) (w 0xbac0e38f028ddb 0x3a64472475795de 0x1d5a3b8cb811b56 0x12ec00c86e71502)) (q (w 0x7cc0548787093a 0x68c0e281fa8dcf 0x1e5434f83230e72 0x1e643cf84110e4a) (w 0x26439f853f1b1a 0x645c086e70f0e 0x12740f9821b0976 0x1bcc3ad80fc8e4b)))) (q (q (q (w 0x9bc0fd47578006 0x169c39687431b6e 0x135451f865d1d9e 0x2f6c06c80dd1b56) (w 0x1c9437e83fd0a12 0x1b9c3c380990e7e 0x86c25d80191702 0x645b9849d03e6)) (q (w 0x264054849d0976 0x36322d3c1f30f0e 0x14fa37ec4d50862 0x1cf43ce877f1dae) (w 0x3746ca81c10442 0x135421887571b36 0x10446c647259502 0x1c94191878b0d3e))) (q (q (w 0x10c43768b810dce 0x12ec00c8a8109aa 0x86c2d380a90f0e 0x86e0f98099093a) (w 0x1e1c24e8eb90975 0x26429d85390152 0x7cc10d86831d32 0x169c58884ba8b4f)) (q (w 0x1e1c04c849d0436 0xb426a421b83e6 0x27fc34f45a783fe 0x21da373c5e31576) (w 0x1bb641488451a1a 0xc9a392c6131075 0x251c472473f9c5a 0x13542188e071d62))))))) (q (q (q (q (q (q (w 0x16242f686f31bde 0x1e2c34d869f0d0e 0x7cc05487870132 0x12ec1bd896d16fe) (w 0x366a3abc21b093a 0x160c379865d01ba 0x1d6e2848bdb0b12 0x7fa37ec0d90df9)) (q (w 0x23523cec033005a 0xcc41b0479f84aa 0x7fc653806e928f 0x3aec3a18003038a) (w 0x1bec3ca832301fa 0x2e041bd87570dd6 0x37c4200877d12da 0x1274299852f0976))) (q (q (w 0x2dfc05487870132 0x169a588c1f30436 0x1b743ca84310386 0x366c37b86ff0e9e) (w 0x2bb44a845a781fa 0x169c06e86fd0d06 0x1d5c1bd83230eb6 0x2a424e84bb1702)) (q (w 0x86c5bf87870132 0x20d204ccb1103e6 0x27c22d3c8291a06 0x1bf657780998132) (w 0x2a0437e8baf1b35 0x1e1c24e84bb06f6 0x86c04c81f30152 0x2a657780fc8133)))) (q (q (q (w 0x100210dc5ff19b1 0x3c41bb86fd9d92 0x1bfe24e80f70976 0x20e44248a5710fd) (w 0x1d6e1608da28eaf 0x2ce434f8233033d 0x1bf440647878bc6 0x1d6c1bd837701e2)) (q (w 0x1f8c40087ff0976 0x14bc2998b2b093a 0xbaa37ec4c91b4a 0xddc70389f1806e) (w 0x25b425d86ff18f2 0x14bc37e87e3021a 0x22e237ec49d0a66 0xddc6c68431086e))) (q (q (w 0x251a37fc49d0976 0x20043638af91626 0x251e74982cd0dda 0x2be43ad87250d79) (w 0x10b421b89468e4b 0x127425d83771b1a 0x87c0e9475b8a5a 0xeac36f83d10e6a)) (q (w 0x74e2bd88b90b5a 0x87c12a8e6f07a1 0x3b243e181d30c1e 0x127432e80f701ba) (w 0x26bc166857b0132 0x2004363872483a7 0x26bc16686ed0eae 0x1d6c1ff850903a6))))) (q (q (q (q (w 0x2cac3f188110a5a 0x17b456c41d38dfa 0xaec3ac873f0d3a 0x15ec1d5865d0da6) (w 0x1b1443a421f821a 0x27c43c943d18d8e 0x3dc08682cd043e 0x12ec1bb80f118f2)) (q (w 0x10c46c68509093a 0x1f8c25d8c7906ee 0x74e24e86fd03a6 0x87e198818511c5) (w 0x74c15fc2bf0fc5 0x1a7607c87e883a7 0x2032376c0990ff5 0x35540df86db070e))) (q (q (w 0x2442eb8927122e 0x203c36282a91006 0x1e1a1c3c5811586 0xdec1bb8df10e4e) (w 0xb3424e83870976 0xe1e0e980990dda 0x1b9c0968b4115ed 0x34f21c3c1d3070e)) (q (w 0x1b6457c86db856a 0xddc0be8df106ca 0x1ff407d80f30976 0x1274381880f0552) (w 0x2ce477887868dfb 0xddc6f887270bc6 0x1bb437e84bb06f6 0xe1c0e98099093a)))) (q (q (q (w 0xcdc4b6880286f7 0x1fec0968b411012 0x74c1bd8099093a 0x1b6c69241d39002) (w 0xe1e4b6885a86f7 0x30fa0e9c1d31021 0x3544148829b1322 0x5141ce89ca8dfb)) (q (w 0x1c0e27c809112fa 0x375a392ccc510f5 0x2cba39fc5611582 0x3b2c31a8b3f04a2) (w 0x1d5e00c8a8d151e 0x3c409a843507bd 0xb6c6ef869e8eb3 0x1fcc64d81ad062e))) (q (q (w 0x1cfc2ac87570eb2 0x14bc2998b2b059a 0x127425d801906d2 0x6b42e98c468eaf) (w 0x1d5c392880b0eb3 0x2cac24e84bb06d2 0x3314438472583a6 0x1d5c36386fc8eaf)) (q (w 0x21f23abcb2b1626 0x2cac0e98757198a 0x9dc3a047258e4a 0xd9c14d833a8eaf) (w 0x1c9415f475b86c2 0x15602a83de8e4b 0x1c84692843502e6 0x6476589c3151a)))))) (q (q (q (q (q (w 0xda43ac443581e6 0x1e1e24e880b0976 0x199433585e11881 0x291c16d859d06b2) (w 0x1bf440581ad1936 0x6439f81690ab2 0x14cc29784bb06d2 0x1e821acc52d093a)) (q (w 0x291c18b84bb06d2 0xd6443881ad1936 0xd662968777093a 0xd661ac8787101d) (w 0xad436d8d371689 0xd9c1b2831715f2 0x12743fe80f302fa 0x203c36282a90132))) (q (q (w 0x74c39286ed06b2 0x358418e873c8eef 0x1b6c4a186d9168a 0x2cfc1ae8af9056a) (w 0x4b404c843504da 0x12ec00c873f02d2 0x5ca471c0f3093a 0x2394390827784ee)) (q (w 0x2cfc34384110802 0x1cfc21a869b0d3e 0xc5c24e84bb0032 0x15643fe812d11c6) (w 0x14bc25d80190e7e 0x1bb41ac849d0a66 0x74e3bb81d30e4a 0xd663ad86c71011)))) (q (q (q (w 0x10b426a81031465 0x14242088d8d0862 0xc5c25d869b0d3e 0x74c0be849d06b2) (w 0x167a0e9c7250dda 0xd662e981a90be6 0x1e820e9c1d31021 0xf7a21aca47062e)) (q (w 0x10d416f4721805a 0x9dc39e4435835a 0x74c40042778e3a 0x19e447d8a8a83a7) (w 0xcec46f83648e4b 0xb0c47386c08e7f 0x3e43f347778cd6 0xdee24e837a91c7))) (q (q (w 0xd5436c811116ed 0x31d43a048e795de 0x8bc5688d3c922f 0x2bbc1aa83530db2) (w 0x15646f8840111ce 0x12ec2978533081a 0x175c1fc4947893a 0x1f2c3f5808f091a)) (q (w 0x15843f9817112da 0x25f625d83690dea 0x1d644be89471c71 0x127425d801906d2) (w 0x13f4595834d0da2 0x251e2ab84b70992 0x25f418b855906a5 0xda415f8759128e))))) (q (q (q (q (w 0xd34368849d0976 0x12dc26484fd1656 0x2e0448b44fd8aae 0x239e00c87ff11ce) (w 0x15ec26a85851a39 0x2a8c1f9880d073a 0x25b440180910bae 0x239c17087fb0f0e)) (q (w 0x15646f8877d0e66 0x14cc04c8451081a 0x127425d83690a5e 0x13f41a685570da2) (w 0x22c2eb8b8e8e67 0xda43e789790f0f 0x37c437d80a891cf 0x1e1c42a40a98032))) (q (q (w 0xda41bb836b0fb6 0x245e04d80288f0f 0x3484006808b0356 0x35c05488e7149e) (w 0x1e1c6f886fb01fa 0x357c08184d5073a 0x5a40b887fb0eb2 0x12dc16687330ac2)) (q (w 0x641b480990992 0x155c368849d0976 0x74c27e812d069a 0x1c9c2c481a08e67) (w 0x19546f882d51a6e 0xc8434f869b0822 0x1ff23c3c8130eb3 0x2a2473c5591a16)))) (q (q (q (w 0x14cc20087ff06f6 0x4b424e84bb0a5e 0x25f6190869e928f 0x22b474c49c39042) (w 0x12ec00c8a81115b 0x270c4be89cb893a 0x12ec4a38a338822 0x3b1c4064947893a)) (q (w 0x104455181030e12 0x34844be808b1a62 0x5a44a382e10ffa 0x1ccc3c388e70ac2) (w 0x14bc04c84c9096e 0x1b4424e84bb0032 0x13f4096834d0aae 0xc426a44fd83a6))) (q (q (w 0x3c463081370dc6 0x1fca399c49d02de 0xddc20686f5086a 0x1ccc3f1478786d2) (w 0x14bc29987870802 0x74c24e84bb0032 0x2a43ff47338dda 0x4b4166849d0976)) (q (w 0x10d441b40a98e66 0x357c08188ad086b 0xddc206856102d2 0x155c26484b70152) (w 0x1bb424e84bb06d2 0x69448a40a98e66 0x203c04885d718ce 0x202c4b686e71006)))))))))) (q (q (q (q (w 0x1ccc05482c11a12 0x13f4296849d0dda 0x13f632a82d48153 0x26405487590ff9) (w 0x74c24e84bb0032 0x1f82054c4c91b4a 0x31e43f1473382e2 0x2a46c684310ffe)) (q (w 0x1e4c4054759893a 0x3c4175803715b2 0x1ffc54084d50fc6 0x36ac18b82df035a) (w 0x6416681d30d36 0xffc595849d0976 0x20ea1ffc7590a12 0x160437389790e06))) (q (q (w 0x26440a8835086a 0x1d6624e84bb06d2 0x135457789f11b35 0xb3405487591502) (w 0x4b424e84bb0032 0x272c21a43ff87fe 0x12ec1bb8369059a 0x272c40a4435893a)) (q (w 0x2641ff82cd086a 0x10d62e48cca87ff 0x167c2d585c91071 0x363441b8431086e) (w 0x194416a81910b12 0x178434d878b0caa 0x205441089c30642 0x12ec1b480a90132)))) (q (q (q (w 0x1d6624e81d307fe 0x34dc16a85891689 0x1b6c15a897d0642 0x1b6e24e84bb01e6) (w 0xffc04c87590ffa 0xffc25d8a3303a6 0x1d021ffc49d03a6 0x31c23acc319063e)) (q (w 0x69414f82df048e 0x1fdc2eb86c318ce 0x1fcc4b686e70fd6 0x342416087f10ff2) (w 0xdfc37f880c8f0f 0x4c467f876f07be 0x10b426a810318c2 0x640548d8d0862))) (q (q (w 0xffc160849d0976 0x17f431a887a8dff 0x6946338df50d86 0x1a0433c831705be) (w 0x3a6443e88710d3e 0x1bfc1bb840d0822 0x14b45958d090f0e 0xb0424e84bb0152)) (w 0x37787fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,7674638256168252850309),(42,360328107061813255),(47,454889953395154949),(65,7969916788280344584325),(74,900812294652559497),(75,1080987069898621072),(76,5839167529),(81,8117549289861649940613),(84,567506885738684501),(86,8412530502476195242009),(94,5704917069),(95,30225949715258441121996806),(96,88255274414892394825711620),(97,884787),(112,155037179535383),(139,33853944789827131569438764),(149,8265100717857529208985),(187,802215371554238147716746117124),(188,499956188252135446),(233,567505785690169408),(251,130306960736462),(258,77077544414117043620905126),(259,8707894634869595381927),(262,1080973868241920017),(269,4685981958110337048617),(271,9445818456957498335401),(272,220455974060076),(282,1153054008711504025),(297,30239925592079),(315,980482665629869768148489871384),(317,1783457341564592145),(319,292766964148019217),(332,1085469776657350801),(351,12080840789),(376,104465886920854),(380,1148540514956067020),(382,8523726907),(385,7248289851),(388,864795044384964763),(392,1108009767241474203),(393,9445881518899099820187),(411,1013420428419661977),(412,9445602263833748177041),(413,140200686117036),(420,9371810785588281720979),(428,1085493417432424617),(443,54709501715266163750658133),(445,1842020082055045173),(446,33853944789827131569438781),(451,9371846778645937561682),(477,8449622213886123122823),(488,1157565304919687264),(498,990909030104375495),(511,819724407790035029),(512,224306412503116),(521,1837538473331581013),(538,1040457421158686884),(540,38387453479846891496267846),(541,572019280922140745),(567,10847144912193042309126),(574,123709689569481),(576,8191327264457543311495),(587,1071984270166769830),(588,1026939476592099475),(595,14757823148216879308818),(601,120408469848211),(622,999917878962077846),(625,1013428127551529110),(638,67623992074276),(653,9408852908469007302810),(672,77078097884011393944436902),(702,213861857525859),(706,56631425687559),(714,70427898945374174727151781),(722,499956190131183666),(723,1008896482927362100),(734,463926291520200745),(736,56628540252201),(749,1049465172316979241),(789,1144045712428294318),(796,4169450593401734242312),(801,636374026570292702559656329352),(812,495452587550908438),(840,9076816018191838306482),(846,864774697043623989),(849,1000293939306824141793743487026),(862,1153061708313116862),(863,963869838073323654),(873,213856219611140),(874,4827785482278566801817606686490711),(875,216055242866692),(876,218254266122244),(877,3210116310531607797800),(878,213858904293420),(879,222652312633348),(880,33853944789827131770781740),(881,224851335888900),(882,959366236768223379),(883,12147630181),(885,3252489),(886,11275001941),(887,3350793),(888,15053047628335000698926),(889,391858250309730311),(890,53331683188761),(892,56631627227183),(893,3252501),(894,9445881489759290073248),(896,3350805),(897,72846082571931021176660050),(899,3252503),(900,1927051767851252924138447939239942),(901,572019281995890736),(902,3350807),(903,216060074876946),(906,3318043),(907,3350811),(911,3318049),(912,360328107061862407),(914,9445881516150320717996),(915,3252517),(916,1548379),(918,3350821),(919,3186983),(921,9371594577066536214561),(923,3350823),(924,216057927548972),(925,14646976032994075500562),(926,217707194990636),(927,77380661164110853260517536),(928,222105241501740),(929,224854020571180),(932,2271751207637107473949635981131780),(934,59380540940324),(935,213861052039244),(936,6778658893),(937,14905230450026009223186),(938,216060075294796),(939,14905478150204336472081),(940,1819489987679658030),(941,9445881489759759835296),(943,67076987822125),(945,6612367618688432753611712451985414),(946,1040435979809554582),(948,463924644199129120),(949,3252549),(950,3318085),(952,36875558304039359608266798),(954,3252551),(955,631423777865780787003830722732),(956,3318087),(958,222657145061452),(959,218259904036963),(960,217709342736460),(961,224307217989731),(962,216060880781411),(964,9445818460806795624557),(965,745532),(966,77078097884011393944461478),(967,4362559520),(968,3318097),(970,1819489987478298665),(971,77380661380308928101482672),(974,26391030718471),(975,8523210791),(976,1031448572636463164),(977,53881573171255),(978,3285359),(979,486444289657053225),(980,454900949786730537),(981,1148541615004664012),(982,8892371098750474723463),(987,8560329705973257527462),(990,1040457421293019305),(991,77380144857964065217847501),(994,140202833862860),(995,125906229469331),(996,1148518522240204950),(1002,74357830281905344559374511),(1035,8597047484457519939624),(1041,8412616116498780954676),(1045,201764276387884),(1090,463922444504809545),(1091,12148121733),(1092,1107989974220185750),(1093,103366241099909),(1094,1040478),(1095,51682885672982),(1096,95118830076058),(1097,7248453700),(1098,8523595859),(1099,108313439240333),(1100,12953493682),(1101,9408812373322977894598),(1102,463909248217432086),(1103,463922444504735766),(1104,30239925592105),(1105,143617669242663352779558404100),(1106,1071984270166614182),(1107,69827176570983),(1108,1153061708313116883),(1109,990911775527551116),(1111,51682885427222),(1112,3691421718),(1113,9408839395470833500310),(1114,1040444),(1115,118211795820677),(1116,60480052568134),(1117,192970331111500),(1118,106113677860960),(1119,77077323035185857238147232),(1120,977365238222061640),(1121,454910297179234340),(1122,8006751703236677795904),(1123,8707894651363880632489),(1124,74357498236005668642955430),(1125,125357748953229),(1126,8523368657784919367830),(1127,8523726942),(1128,968384434159108228),(1129,119307280056392),(1130,1040494),(1131,16108069005),(1132,10805780544),(1133,16577429685),(1134,3172948079714691497988),(1135,106115355779241),(1136,990910679573176521),(1137,819738700769837109),(1138,3320765255823988736044),(1140,12617949331),(1141,103366241132713),(1142,120960709206169),(1143,1148522370866495638),(1144,508962288129548305),(1145,8560262140434176327816),(1146,105015844151461),(1147,118761551667401),(1148,100617327526020),(1149,140200551833772),(1150,1026904285508378648),(1151,8892375584755768656008),(1152,56631627382820),(1153,88520954478656),(1154,10805780576),(1155,1013428673683046536),(1156,8523620443),(1157,116010759012502),(1158,1148518522240155798),(1159,69826572509278),(1160,981903480318476494),(1161,1126021967399051411),(1163,882795696649994373),(1164,69825297309718),(1165,118760209064072),(1166,968358042658717828),(1167,118207768879236),(1168,968374537145335958),(1169,824242854582861956),(1170,100615582834820),(1171,8892235973167320187016),(1172,7933005263191407771793),(1173,508942496047562769),(1174,8560320698775009566884),(1175,70126147164355522254413862),(1176,8523595827),(1177,69825297047590),(1178,628937015646912957381935808659),(1179,2140029502323630850052),(1180,8855482116403384385732),(1181,32989040255012),(1182,178676679950412),(1183,508966138299252772),(1184,572010484829143110),(1185,3691421734),(1186,7674768860557446594696),(1188,62129185660996),(1189,9224412492627606724791),(1190,454892702644117542),(1191,9408695262137929769110),(1192,1040492),(1193,1153054008711504032),(1194,8412616123095850721344),(1195,1080989267109191734),(1196,62128917127200),(1197,633898146676441616215547707565),(1198,9445818464106941382829),(1199,9408924972660719100111),(1200,140204578291884),(1201,35737685065760),(1202,4685909891719534927897),(1203,67077793128493),(1204,97311141625888),(1205,83015275585544),(1206,55531042127945),(1207,1941626),(1208,2056381),(1209,1080989268317151304),(1210,184665178586136593),(1211,328801260268757017),(1212,8412616117598292582454),(1213,8187912261),(1214,7248289845),(1215,103366375415972),(1216,1040433780048076967),(1217,508960089106333704),(1218,4169401049959085973529),(1219,1031427681043259565),(1220,53331213156369),(1221,508960089106333764),(1222,60480052191270),(1223,67627213692996),(1224,106115557138606),(1225,12685058222),(1226,679996),(1227,5704810556),(1228,12148162733),(1229,900799097895395409),(1230,990895282853126277),(1231,77380661420849021798768812),(1232,14966595681),(1233,13221142610),(1234,247715573369208839),(1235,30240126844950),(1236,391851654179504150),(1237,8560320698775009263749),(1238,47833453846550),(1239,8188207205),(1240,454892702174330888),(1241,7674638263316085088398),(1242,491571),(1243,72845455256526777146785932),(1244,1031445275444158597),(1245,3726571094801937383449),(1246,9224480046622218576019),(1247,4868332964281059952611038222991496),(1248,936832844864536709),(1250,8191327264458348617881),(1251,67077793030189),(1252,4649007398023202455628),(1254,292766963879641105),(1255,118761685950660),(1256,9445818464106941358256),(1257,13825794191),(1258,328789163828887577),(1259,60480052420678),(1260,495452589698629654),(1261,9445881489759759761553),(1262,9445881489759289999505),(1263,572019281996005414),(1264,106115691372716),(1265,117657945956485),(1266,1148549312122667180),(1267,633897844481704544924962390160),(1268,74357239914028594649227462),(1269,1153027620231037088),(1270,8523409192380991725769),(1271,972895730301067411),(1273,9408965501208202059959),(1274,12953559214),(1275,1062975421308764229),(1276,8523395679932774531204),(1277,1153045212618424494),(1278,1107994922022486151),(1279,12147204133),(1280,1144046262788087982),(1281,38387490413869084560539692),(1282,463922444504735782),(1283,8781695141208258961583),(1284,972869339471618183),(1285,7969808689242353901701),(1286,1148550409084117152),(1287,1153027619761291424),(1288,67627347927110),(1289,77379554481080115515695264),(1290,77380144799411771631329440),(1291,77380144799408473029337248),(1292,9445746396066469306528),(1293,609136019573621941037767655577),(1294,972888031169290373),(1295,67077793423420),(1296,9076870067985173766183),(1297,9076838540034976899143),(1298,62129185521700),(1299,9445746396616225054880),(1300,508946894630887441),(1301,633902377621486702610177392800),(1302,9445818439364641202336),(1303,1040435979809603759),(1304,463926292795432998),(1306,1148524020133937318),(1307,9076811516241478590614),(1308,103366240837765),(1309,105014636109975),(1310,8855473099851636269140),(1311,463918595878494230),(1312,9076843046387410083975),(1313,1826943),(1314,124807187701924),(1315,15235195044),(1316,9408852906269715513494),(1317,8892371100950437871782),(1318,360328106927792145),(1319,824251651280019591),(1320,508966136420106257),(1321,1040432131183132807),(1322,869299744128032949),(1323,9408924967160811806901),(1324,68009493737162027396350088),(1325,9372053980518184034454),(1326,125906229543045),(1327,1108016912255041711),(1328,1107986125795221654),(1329,1040435979809628310),(1330,70126220906302428157116551),(1331,9408852906269715611798),(1332,117659959222405),(1333,1080943079768596521),(1334,9076816013242291151026),(1335,1148518522441531542),(1336,990895283188793477),(1337,56631627399206),(1338,1148524020133961878),(1339,9408947495607329104049),(1340,8855473062466562695209),(1341,32946549349750620708782124),(1342,6494006103054195196039),(1343,8855337954475728314409),(1344,391843407640846340),(1345,9445881518900173586611),(1346,9076870068535266418886),(1347,972894631594369157),(1348,8855301925678172479529),(1349,77380661402831873436532908),(1350,30226466255621554296102916),(1352,118211795779737),(1353,250093509938992619872183500836),(1354,14647106647829904506884),(1355,14647138180724011745284),(1356,62126769250321),(1357,824242854582960260),(1358,100617462030469),(1359,9408924968811891458255),(1360,117112149426308),(1361,9408924972107942928520),(1362,508929300297359377),(1363,454896551270432809),(1364,9445881489758954578080),(1365,508962287257034793),(1366,16040059002),(1367,74357461319984126635270266),(1368,77077913371529712034717846),(1369,508960089106292761),(1370,7047444454062500708488),(1371,14315051745353585434628),(1372,8412706195643724668980),(1373,7248584740),(1374,3136320334185749331972),(1375,508960089106317320),(1376,62128917159968),(1377,99512581005385),(1378,31131979875570177766735876),(1379,4990027426739226818096376073879702),(1380,9408947493957323702462),(1381,106115355779217),(1382,1787959290313760772),(1383,4685981958111746252841),(1385,1837530776884428881),(1386,495452590638030889),(1387,59380540940356),(1389,9076798001594171441302),(1390,25993934488755812022927364),(1391,38386863166017186210103340),(1392,6107603012),(1393,30239925477401),(1394,3136297815087563980804),(1395,15089819488501457166344),(1396,572010484828921881),(1397,9408947495606255362220),(1399,5838921747),(1400,3691192339),(1401,5167947836),(1402,69825498669088),(1404,106115690905654),(1405,8043627195132630155404),(1406,5570486294),(1407,105559626096665),(1408,454903699236519941),(1409,69827176046639),(1410,12617965749),(1411,14966317178),(1412,463924642386993193),(1413,9408812373322977894601),(1414,53330676416537),(1415,8254840870),(1417,12953329760),(1418,247725470047715335),(1419,130299712094288),(1420,12953510069),(1421,12953329680),(1422,105560699969577),(1423,14646962519995230396420),(1424,328785314934104086),(1425,62129185767492),(1426,1837530777622683729),(1427,69826572492860),(1428,8523751525),(1429,92369177993301),(1430,2361457992901419450412),(1431,486423947618140204),(1432,463901000940683272),(1433,68916889244808477935108256),(1434,14905216937577322717223),(1435,72543814187520866819375264),(1436,7584129060),(1437,463926292258414633),(1438,8523595835),(1439,401453),(1441,491579),(1442,247606143699950350403966746630),(1443,72846304040972138493558980),(1444,9408965508355497582782),(1445,77078245444448236198174892),(1446,33853465129440271045066768),(1447,9408924972109419585729),(1448,33853243727977340482420752),(1449,30239120171033),(1450,90712461066248),(1451,69822679752751),(1452,167679415926828),(1453,33852284393686771224117264),(1454,59380406231045),(1455,9408852905719624155286),(1456,1040453574143418569),(1457,981902929958609095),(1458,3959873574),(1459,378330957209452548),(1460,9076798001594171465878),(1461,25994783138088232987705348),(1462,14160666692),(1463,56629546901545),(1464,118209782145156),(1466,999917878961684551),(1468,549493036112388155),(1469,9445881516150925017278),(1470,6778396717),(1471,6778691661),(1472,532539),(1473,688378080897443154994013593618),(1474,1148541615004565708),(1475,9076870067985376272585),(1476,9408924972110828986569),(1477,56631627014151),(1478,120960709206212),(1480,360328107062009881),(1481,572024229395554336),(1482,10219933115482406223945),(1483,59380406452284),(1484,436892599463755784),(1485,378330957544996868),(1486,108312969494662),(1487,247720521641435143),(1488,2751774725),(1489,77078245412924138787963070),(1490,1040449725718405270),(1491,70126220906306276918108296),(1492,968378385771700374),(1493,77077913200375332196450464),(1494,972895727079120967),(1496,972895723387936791),(1497,8412688192243150422148),(1498,463893304023654407),(1499,609133602681357536392912240786),(1500,69827176439887),(1501,1085497268072390852),(1502,108306794856456),(1503,45633423810585),(1504,1824027674583752780),(1505,1783495277937418316),(1506,8560329690577946796126),(1507,62129185620016),(1508,77078245480477032680317118),(1509,53331481591825),(1510,436900845800652817),(1511,16845807780),(1512,9076798001593969721415),(1513,9076798001593969074199),(1514,609136625549340423124380074134),(1515,12684271684),(1516,9445602259983913697296),(1517,884827),(1518,35737349496864),(1519,574473094970082794893887996036),(1520,8560262142083443769477),(1521,1548396),(1522,463901001410486308),(1523,633902378359595187678180262094),(1524,10133889062),(1525,8191327264457340936230),(1526,990904630581133457),(1527,12148162734),(1528,15053002578593220976646),(1529,436892599463739424),(1530,292764215503224854),(1531,463926291318824992),(1532,463924644064911433),(1533,55531914502217),(1534,12027664488512367419431),(1535,277331515718200808123054522372),(1536,463901001544548359),(1537,2089231806845254059076751080964100),(1538,56631426162767),(1539,14462814868921438027822),(1540,1148538315999994054),(1541,10773389459995748507652),(1542,77078097798420452780507174),(1543,67077457584181),(1544,1076486768202145926),(1545,1013431426489106636),(1546,119859250946199),(1547,33853944789819433645621292),(1548,1992356458997280194564),(1549,436900845800595473),(1550,77379554490087314904653984),(1551,1035950524204638342),(1552,905307647540011140),(1553,508962287794004021),(1554,508962288934920252),(1555,972895729294246041),(1556,1148550411634352305),(1557,454910296508121096),(1558,4990042282926429514369593045598345),(1559,77380144830940816776732848),(1560,74357129233564152391721113),(1561,508960090515644448),(1562,972865490711093381),(1563,508966138030718993),(1564,62128916733969),(1565,1035950523265114246),(1566,689131017068421254),(1567,9445881489759759859872),(1569,463918595744276548),(1570,118757994471559),(1572,2662693),(1573,38387933077173461364097068),(1574,120960977641668),(1575,7121298999746791473297),(1576,8892375604550803300525),(1577,62128917299273),(1578,1062977070912282788),(1579,116004785676310),(1580,9076770979996407218326),(1581,74357424264358147099312296),(1582,91819355553924),(1583,572019281391935567),(1584,1842020078028251140),(1585,232759931426677612220204130308),(1586,1153027620096917649),(1587,9445881505702342967468),(1588,454917444139032612),(1589,8449622216635707965641),(1590,123709823836373),(1591,1035925232349929606),(1593,53332421566496),(1594,4362444832),(1595,77380144799411771564171424),(1596,391858252256043033),(1597,9445602263833613959323),(1598,108314513285254),(1599,8117526774614507036806),(1600,1013430876733325465),(1601,77380144799411771899830473),(1602,990910679573143685),(1603,77077913344508114605703313),(1604,74357719601440902302261449),(1605,9408884439714182586569),(1606,9445881521099398504670),(1607,1085491219885859020),(1608,9445881514501254799550),(1609,9445881516150522241214),(1610,8523368657784919343254),(1611,70126147096801536703266948),(1612,968384432145899670),(1613,125906699329705),(1614,1031443076219551945),(1615,574468863618817452035002777672),(1616,9076770979996205965462),(1617,118761551708365),(1618,9408879927867479834831),(1619,53330676359185),(1620,9445746397716005126337),(1621,1013428677710028996),(1622,9076798002144061571207),(1623,9076770979996205637767),(1624,328780366661992465),(1625,8523620439),(1626,9445818456959444689056),(1627,11207630870),(1628,72846340893922941463986312),(1629,8117549289861649940625),(1630,1130525566757953671),(1631,68010268698602297154412704),(1632,1031441426146336915),(1633,8523751527),(1635,1031445275444158665),(1636,120960776315027),(1638,972865490711134217),(1639,972865490710093833),(1640,65289669010057028514816133),(1641,8781695141207319584934),(1642,131957301805245),(1643,9076798003793396162695),(1644,508967236401635369),(1645,35737685082148),(1646,1040449724912705683),(1647,8892253978219376681096),(1648,77380661380308926490812592),(1649,1062977070777794597),(1650,70126220906302428560302216),(1651,534855084371945943980223701127),(1652,77380661380308926557970608),(1653,4990042282019735149658621567631494),(1654,1031445275242733721),(1655,9076798003793396162710),(1656,62128917061649),(1657,72846340934460285912645768),(1658,7969898751338826875015),(1659,7932955736241568268438),(1660,13503584177088541343783),(1661,91816133935174),(1662,1148524020133838998),(1663,1040432131183288470),(1664,1144037465621381325),(1665,12282405028),(1666,30829748465705265861550086),(1667,98967322140813),(1668,125906363785385),(1669,4362510368),(1671,123708816703633),(1672,1144046262788145329),(1673,1031430430090764457),(1674,1040435979809603750),(1676,9408911461862038323398),(1677,9408924972660920205478),(1678,88859848212345678522023942),(1679,34155954870293305093595161),(1680,79171347292193),(1681,83569393803297),(1683,51682885427225),(1684,121510330745036),(1685,14832804046),(1686,8187715629),(1687,959377232287178888),(1689,8302034750497363517593),(1690,8449626711987856973988),(1691,3557179437),(1692,131957436235919),(1693,77380513828852892863684768),(1695,495452588557656105),(1696,72846562344937562689806512),(1697,12148162687),(1698,140200014946454),(1699,9408852905718818726041),(1700,14161453220),(1701,125908511531209),(1702,490936345016475718),(1703,631423777755100336306609701014),(1705,69826371133527),(1707,391858252256043027),(1708,1031445275242807497),(1709,8560320698774741164228),(1710,1107989974488637606),(1711,67707742059738821945401494),(1712,62127776063527),(1713,436884902009765913),(1714,8523364151435908554902),(1715,77380661380305078736593041),(1716,9445881518899099844731),(1717,123709555384530),(1718,62126769414176),(1719,463901001544704022),(1720,47833453633555),(1721,463918595274121235),(1722,33539064520742),(1723,463901001477644326),(1724,495452590436966473),(1725,495452590638293065),(1726,9408965501757622247602),(1727,77380144799411771899814089),(1728,21103786592988684213023148394886086660),(1729,423386199231766547),(1730,1085491219550249153),(1731,8560113501852780404871),(1732,255042852133805447216663412740),(1733,69825297244231),(1734,4649011904371877331020),(1735,508962288800735305),(1736,9408839397120100843670),(1737,247613700556351207093460582404),(1738,47832447107091),(1739,67075914219597),(1740,13503584176538181550119),(1741,234200375970807812),(1743,972895727750684819),(1744,1013427027099984008),(1746,139652338819167),(1747,2080828),(1748,1080917243191697440),(1749,8187813933),(1750,10256777044790389964818),(1751,999917878961823879),(1752,999917878961578119),(1753,69826371084375),(1754,69826370789398),(1755,10773389486384832880644),(1756,38386900045993434027507756),(1757,123709689569425),(1758,124809335447748),(1759,1080990362929848399),(1760,30829305680793252013326340),(1761,1144037465621504206),(1762,463924642588205063),(1763,7896107245602079424593),(1764,74357719601440899416244374),(1765,1071983720276615337),(1766,8892402627796626940069),(1767,21761550277852453192908804),(1768,17531416839961858464342022),(1769,508967237542551600),(1770,436896997912944708),(1772,9445602264933595480209),(1773,56628540252207),(1774,999917878961954963),(1776,77379554481079565961142425),(1777,8191327264454791602311),(1778,968389931113570457),(1779,477901076598062975933941399685),(1780,631421661064923781390836826246),(1781,61026586763311),(1783,234200376306352132),(1784,1783478785128718412),(1785,13503521126143398363185),(1786,77078245480485829779841196),(1787,222854899623056136557652131844),(1788,990909029500354713),(1789,990909029500002437),(1790,47832447229977),(1791,963883583378350217),(1792,1148550411634647206),(1793,454892702644117512),(1794,9076870068535266394247),(1795,30830929165428868883472390),(1796,3800484190580187258921),(1797,9076766458802244731033),(1798,463901001410486280),(1799,34156176199688195385278510),(1800,9445881521099197178046),(1801,1071984270166507591),(1803,3210048751038498021398),(1804,391851654179504153),(1805,549493036447842323),(1806,423386199232012307),(1807,972895727280873608),(1808,7969961814378463568008),(1809,9445746397715535364256),(1810,47833453879321),(1811,572013783363805225),(1812,968378385771577497),(1813,1315079681447624741),(1814,55531914371117),(1815,1842007985816510510),(1816,70125630574459423940616337),(1817,31131795439656287464644612),(1818,27203708975713965023117358),(1819,25993934493259411985842180),(1821,161082346160172),(1822,17531343052985563626119172),(1823,122604069773350),(1824,56628540153878),(1825,328789163828871193),(1826,3136189716049170718726),(1827,38085295888475773427105836),(1828,1035941177416278183),(1829,279808000370424894123485380652),(1830,292763116058746912),(1831,508963389520125993),(1832,8523710524),(1833,255045269358156281734655688708),(1834,69825498636368),(1835,1035941177416278159),(1836,255033179546553315131432206361),(1837,88255311515560969450618884),(1838,27203708975707365537005572),(1839,3959857188),(1840,14647174208971610841094),(1841,277317913642401565425711497232),(1842,572024229798355023),(1843,30527516988283608685920260),(1844,314465485176787228646323568644),(1845,55531444805705),(1846,454917444138770437),(1849,53331481927712),(1850,69826572558417),(1851,360328106927792153),(1852,68010268698602296885641361),(1853,143617668984422448746939432964),(1854,62126769537065),(1855,423386199433338905),(1856,423386199433158681),(1857,7248240693),(1858,508963389520388169),(1859,62126769537069),(1860,7583834157),(1861,53330676457497),(1862,30829748429675369062522886),(1863,8188207181),(1864,52232104517700),(1866,15053052131384536809549),(1867,69826572509254),(1868,67076048461901),(1869,9445881521099398504638),(1870,67627347927078),(1872,240189082819664412155060797484),(1873,15052980065543490486348),(1874,14647106637931078631428),(1875,56630687752199),(1876,292766964819337257),(1877,118760209064086),(1878,9076798001593164652694),(1879,1787975784867184646),(1882,62128782958640),(1883,319784162456428548),(1886,4649065948117497135180),(1887,37936372719621),(1888,906210194089666827543739220009),(1889,14499388562457818710020),(1890,1148524020133937302),(1892,123616465476733266517180420),(1894,97926681147474005497282564),(1897,869299194305052825),(1898,74357498236005667501957255),(1900,69824827506767),(1901,29017540436006924584230928),(1902,9445881521098123124919),(1903,15101305038),(1904,9076667379610442629270),(1905,3221561349),(1906,1148518522441482390),(1907,217707664752684),(1908,9408924972109151125670),(1909,123705863905296),(1910,118478493701241618152095750),(1911,62129655373895),(1912,7248191525),(1913,423386199433314328),(1915,490917101146767368),(1916,43985364615173),(1917,1148550411634647238),(1918,3763586205431351590988),(1919,77380661308229890700910745),(1920,9408695262138332397718),(1922,508966136890007593),(1923,807160482324201356930176049158),(1924,243207575561093124),(1927,1825632288867770111421064421892102),(1930,30240126918697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x694006811d0f91 0x1b642d380d70356 0x24455188730756 0xb34170885310ea) (w 0x169e24e896d0582 0x319a37fc17f066d 0x5fc527800d110e 0xb0416680fd01ae)) (q (w 0x1bfc42c86c3025a 0x10043c087010b4e 0x64054852d0862 0x25b41bb86ed0976) (w 0x169e1ff86e7093a 0x21cc42b870310fd 0x33fc48681bf14e6 0x2a42d384d50206))) (q (q (w 0x25b41bb86ed0582 0x169e1ff86e7093a 0x21dc42d87031105 0x12744b686e70b4e) (w 0x202c1bb86ed0152 0xdde1ff86ed1a12 0x1a7c2d3c31705b1 0x127425d83770822)) (q (w 0x1a6a1bbc3ff0582 0xb041bb85090b4e 0x142615f837787fe 0x1624381c4fd0d35) (w 0x1e4e4be83210f0f 0x1bfc41148139026 0x204c3c985811052 0x1e4e1bb87fc8dff)))) (q (q (q (w 0x1cac016876d02ed 0x10c421681a109aa 0x19546c68d3705aa 0x104434d878b0e12) (w 0x1bfc3c9897d0642 0x641bb8509025a 0x74c04c849d0976 0x2a61ff82e10152)) (q (w 0x1fca0bbc3a509a9 0x40c45841d381f2 0x5de088817686ef 0x11ac1ffc17b0f99) (w 0x50a284c1690ac2 0x23aa37fca1d124a 0x1c261a288fb1326 0x1cfa395c1df1219))) (q (q (w 0x1b1c3ad832b0666 0x14602881368e7f 0x1d6e149829f0451 0x200215fc2cd057d) (w 0x6b44bf476d830a 0x204e2bd8d1c8f27 0x306240aca751001 0x157400c80351d02)) (q (w 0x223c06c84bb09a2 0x3912410c0a9093a 0x1274268803501f2 0x39fc3f14823911e) (w 0x20860548821115b 0x204a473c12d1de5 0x111c35b48138e62 0x357a475c3cd088a))))) (q (q (q (q (w 0x132425b855d02d2 0x23ec4a7490d8aae 0x223c081890c922b 0x208605488210dda) (w 0x21c2486c95d11f5 0x2052414c8291a12 0xfca40ac7fd0206 0x1c2444449478832)) (q (w 0x40c59587ff0cf2 0x253e3fe80a9111e 0x253a4e1c6850a19 0x1caa4a7c0a9115a) (w 0x9b41aa472b8582 0x200c4b6880a9397 0x2a4473894e93e3 0x2086410880891cf))) (q (q (w 0x26436d812d1c89 0x2a441146db806a 0x22b605488ad11ce 0x1fec0bf873f1001) (w 0x208645688210132 0x223c24e86db09a1 0x22b447380a91042 0x180c31d40a99022)) (q (w 0x20861608cfe8db7 0x1572456c27506a9 0xc9a473c535025e 0xdfc2f6858316f2) (w 0x1a0c25d8951116a 0x28ce072800c929f 0x1d9c36c83a5129d 0x1df43a787810ec2)))) (q (q (q (w 0x3a6429d8539093a 0x1a0c3f180f701e2 0x318420947618152 0x3dc3b084d5129f) (w 0x1d86054849d0fc6 0x1d8453ac88d0151 0x203c364821e8ec3 0x202c4018371144a)) (q (w 0x326c0c88809066e 0x14d419888bd05be 0x237c10c421f8152 0x2a3e0d68d130baa) (w 0x20043b0821f0dd9 0x104a10fca750ffa 0x95401b81d50e6e 0x13546da82eb0b52))) (q (q (w 0x441ee4761893a 0xdcc6fb4aa386e6 0x183422e8ef895a3 0x1de43e18379075e) (w 0x1cd439b87550dae 0x16a412a81d50e62 0x1aac49986890866 0xd404c86a9021e)) (q (w 0x2a4447849d09a2 0x3c407b86e286f3 0x197406e87528e6f 0x2a345c089510b06) (w 0x1d4e3be86830032 0x163c2c580171815 0x162e3f987f50af6 0x7842e78aad092d)))))) (q (q (q (q (q (w 0x200c39b83ab101a 0x13542098683073a 0x1de605487ff093a 0x1f8c3bc83a50e6d) (w 0x2a426a86ed0826 0x1cdc2094779893a 0x1de43f3810b0152 0x162e396858a9267)) (q (w 0x26424e84130ea6 0x87c74c853b0a72 0x253a546c0a90d06 0x2a4546894f81ee) (w 0x1de408188211a12 0x162a546c6ed1266 0x2643f9841306e2 0x2a4546894f0152))) (q (q (w 0x1de408188211a12 0x1d822c5c6ed1266 0xb723b0c0a90132 0x4343f147799326) (w 0x1a9a2c5c58b0ec2 0xdc42f789338c0e 0x1d4c6d5877112a2 0x3a643be87b3093a)) (q (w 0xcdc41747538d06 0xcdc42a4771906a 0x3743b147b39052 0x24041d747638006) (w 0x1d8c07e8001002e 0x4b43b88d090f66 0x19f40f08aae8ec7 0x37432e8579101a)))) (q (q (q (w 0x203449188208ee3 0x293c3b880fd001e 0xe743b18a3f0ffe 0x1d543b9868309aa) (w 0x241429c812d0a76 0x407e400f8a6a 0x1d4c00780d90226 0x14ec29c86ed093a)) (q (w 0x1c3438086831d32 0x87c2c5812d0826 0xcdc401400f8152 0x132425b89051abe) (w 0x87e5518a808227 0x1bb429a81030225 0x3c3b084cf043e 0x1ff453a80a90b16))) (q (q (w 0x44e11b82d4801f 0x1a64353863106a1 0x162e3418321043f 0x254a376c4770ae5) (w 0x16046c047538d92 0x1d4c4f88803101e 0x19744008e99066e 0xc8448280f301f6)) (q (w 0x127434188b5059e 0x14e429a800f0152 0x2a429a88090152 0x1fec00782bf0ffe) (w 0x3ec49b40998132 0x208c007433781e6 0x104c05440998132 0xde4007809906f6))))) (q (q (q (q (w 0x28042dd400f8132 0x167c46b80288133 0x83c11e88fa8153 0x2afa1bcc67905e6) (w 0x223a1bdc0110032 0x3b8452d441391ce 0x16ea3b0c2c11332 0x5c44c447638c2e)) (q (w 0x1ece20783d88ee3 0x26ba411c18106b9 0x264c16f4829931e 0x239e36c8df0911f) (w 0x248e30181cf0b59 0x2c5a4a7c5e71c1d 0x35846e049898bfa 0x18f42178636931f))) (q (q (w 0x293e0b58cb093e3 0x29d62f883850b3d 0xf1a540c5fd092d 0x19842cd4a8d8c3a) (w 0x2ab64fe800c9547 0x7c2557c02f0b5d 0x86410a8ad984b2 0x2bde22483f095db)) (q (w 0x1d02588c8d702cd 0x5ac4954b178e3e 0x2cae24185769257 0x2d06027839d07e5) (w 0x1cfa5b9c11905ed 0x27d41b3473f830a 0xeac6c44b7782fa 0x2a061ce8a8096f3)))) (q (q (q (w 0x345416389e51149 0x2e3e241840893cb 0x119c1ef4baf88ee 0x42c1d589d89817) (w 0x228e0cb88a29833 0x2932620c02302b9 0x5b44ba4c4788ce 0x31c613282f092eb)) (q (w 0x6e264dc615092d 0x6dc2cd4cc58482 0x18542044ccb871a 0x342630f85ba99ff) (w 0x16fa686c25f140d 0xed424b40998132 0x347608687fe9a2f 0x342264dc3b51935))) (q (q (w 0x260633a82291302 0x3222684c67d1b91 0x5c40374c898c2a 0x2a060df8a8080df) (w 0x4da62ac5c518a9 0x60c0694d2580ae 0x260e02d89829a63 0x281a3acc2750eb1)) (q (w 0x18047254d3d8c3e 0x35560c982d49aa3 0x7fa6afc51702a9 0x13b44f64d8180b6) (w 0x36262a68d9093db 0x27125c3c67b170d 0xb0452e49c589d6 0x29d62e88a749b23))))))) (q (q (q (q (q (q (w 0x359a64dc5cb1935 0x13ac70f4d678d86 0x1f5633e87d49b3b 0x37d2644c5cb1911) (w 0x19ec5ea4da38cf2 0x37060c2875297ab 0x1dda6e4c6c71dfd 0x73c6bb47778cca)) (q (w 0x375e1d28f0e9aef 0x2fa6c9cabd1b25 0x61c6f340bf8062 0x379e1db83f29bbf) (w 0x197e32f866b05f5 0x18426f6c1c71c0d 0x1fc0a04df59056 0x383e28b815e9bef))) (q (q (w 0xe5a209c5350825 0xbd21f1c3e3082a 0x260270ac6610cde 0x2f123adc75b12b6) (w 0x387e29a8941073a 0x20125dec39d1779 0x79c1144e39801e 0x392e13783549c8b)) (q (w 0x1d661a9875906a9 0x39be2bf85c71259 0x39c611b822d0c79 0x387a12dc25b0451) (w 0x1d6270fc535112a 0xb1c17d47598dbe 0x384c7124e7f91f6 0x32dc0868db50bfa)))) (q (q (q (w 0x10f42044cb7821a 0x331e2798cc69c27 0x1022740c2830401 0x5bc1a94e93871e) (w 0x3a7e36b8eec9d33 0xe02758c169026d 0x10341ee4eb38ece 0x34960858d249d73)) (q (w 0x1e02726ce4d0401 0x2a5c2518d8f073e 0x102254bc4d309ae 0xa145864d8f9226) (w 0x3b1e6fe87fe9d77 0x154620184050aa1 0x3b2e01280210199 0x134a02ac46900a9))) (q (q (w 0x3b4629c8ecf8946 0x1bde36986f701fd 0x3b5e37b801705a9 0x134a70ec4a51c39) (w 0x3bb637b8f09094a 0x22aa511ca2309a1 0x11340264ef3804a 0x1aaa1e1c3c30b86)) (q (w 0x2c5244ac8951446 0x13343514a238222 0x1a2c17e82e70d52 0xad451188a30dbe) (w 0x1bc63a186f08d47 0x3b5a451c9e10ec9 0x17844fb4b15856a 0x3b5e15a8aa693ef))))) (q (q (q (q (w 0xbca6b7c2b51add 0x102277ac6630ce2 0x119c4014ef999c2 0x7245024eff8f9a) (w 0x25d608689749e07 0xd1a785c4ab0ce5 0x2d6a786c223044a 0x19c6054f0f849e)) (q (w 0x3c4e2a28c8c9e23 0x3c5e0cd83750b1d 0x324278cc4a31109 0x195c6bc4f1b8682) (w 0xe8c70c4f1d910a 0x188c78d4f1f8392 0x3c8677f855e9e37 0x1bda740c0691d01))) (q (q (w 0x7244ef4f239c3a 0x3c9627b8c9c93bf 0x3c9e30083a91171 0x1772794c28506a9) (w 0x17762ce859f0afe 0x8041b485e10322 0xa1c0348a4d0c7a 0x19b42ce4a4d879e)) (q (w 0x3cb62e385969e57 0x32797cc2107e1 0x30cc4014f3180e6 0x3cd625584089e67) (w 0x5126d9c5ff1b65 0x5ec3e74f37924a 0x4ae09587fc9e73 0x301a752c10f1d49)))) (q (q (q (w 0x35ec518875504aa 0xf6400a8380980f 0x12946ab4f3b87be 0x5403686e90dae) (w 0xe8c75383d907be 0x3cf61d18e249aaf 0x1b8e07a80ef0dc5 0x3cfe2ea838907e5)) (q (w 0x16427a0c5d51259 0x20322c8c013002a 0xe8c4bb4f439e3e 0x3d1e630876e9e8b) (w 0x102257ecafd147d 0x2c027a4c47308fe 0x641ee4b0180c2 0x360e2528d829e97))) (q (q (w 0x394e1d18d731ca5 0x35e273cc1831cf1 0x1841ee4d798ca2 0x36343cc86d706de) (w 0x135c25184370a7e 0x4347538c7913b2 0x1ff23cccd730746 0x36437b4c79835a)) (q (w 0x6dc1ca859c9b1b 0x2d665ac828c9e9b 0x189a5e6c1711799 0xdc44a44f4f888e) (w 0x35960908d649ea3 0x3d4e2a484ed09b5 0x1f542dc895b0451 0x3844333868d0d1e)))))) (q (q (q (q (q (w 0xcfc36286131852 0x38460c1857292b7 0x5127aace4905e1 0x139c26d4f57810e) (w 0x5c44e64f598952 0x30b62588c2c939b 0x32a2542c6151509 0x2f840064ca98d92)) (q (w 0x3d7600981fa9eb7 0x17ba73dc1c11cf5 0x195c2684f5f8822 0x18da7b0cc05085a) (w 0x39ec58f4f638bc6 0x2c7e15a80ef01ea 0x16ec2dc804b03d9 0x3d9e00788069ecb))) (q (q (w 0x3da609b8bd307bd 0x20040b5c16b0f99 0x3db602582fa9ed7 0x8027b7c3b309b5) (w 0x66403589b1049e 0x10f420c84089ee3 0x151c2768f6e9ee7 0x3dd656281fe9edf)) (q (w 0xecc2408ddd1eb5 0x11c62a384ed08e2 0x12062bf8e450b85 0x307627685471839) (w 0x19ec26d866d0b85 0x3d4e33b8f529c8b 0x137427085150aa5 0x154e30286aa8a2b)))) (q (q (q (w 0x34627bbc4d90795 0x4da7bcc61d077e 0xeac70c4f7b8022 0x31d47734e1983a2) (w 0x3df604687cc9dcf 0x3dfe77d804b1c01 0x3bb26aac3251aa9 0x291c4d54eed9e46)) (q (w 0x178434f4f23836e 0xbc01885ae9f03 0x38d25c5cb8b026e 0x3b271ac9971702) (w 0x3e0e25882c90246 0x4dc15d802f126d 0x2fd417382eb1ef6 0x19c426d493795e2))) (q (q (w 0x3c4184f858cca 0x3c4214f879066 0x29362348a4c9f13 0x3e2e3438685129d) (w 0x22124f5c18513d5 0xbe27c6c4a30a72 0x32bc7ad42f98a9e 0xee433d8cdd09e2)) (q (w 0xeb43ba873c995f 0x1dcc5b287389f1f 0x8c40fd4f91875a 0x1ce27c9c1950e9a) (w 0x16143dc82e90576 0x3e560078f910c1e 0xb9401880e316d5 0x7246bb8e0d05d6))))) (q (q (q (q (w 0x15244548f5296d7 0x3e6619083509f2f 0x3cea7cdc4ef0ae9 0x14f27cec5e30c66) (w 0xa147b1453d9176 0x271461d84e09177 0x13ac254867f0242 0x3e7e2c4869e9877)) (q (w 0x2b7265fc527197d 0x2b7615a80f301f6 0x16c2757c0f31d5d 0x13927d0c1d1074e) (w 0x10f41e44fa38792 0x284e2918a129f4b 0x3e6e36385491f35 0x3e9e1b585e71125))) (q (q (w 0x16aa7d4c12709c9 0x131a5fec5ad17fa 0x152451b4fab8a4a 0x3eb609384de946f) (w 0x3ebe2a1851d0ae1 0x31b27d8c5e112a1 0x1a0c10f4c6d8a4a 0x111c19f86bc843f)) (q (w 0x152433b83c91f5a 0x115429e4fad8d8e 0x3dc36f4fb388ba 0x139c2614fb581e2) (w 0xd8447a83669f6f 0xc940ce84fc9f73 0xb046be4fbb938e 0x16e40f085de9afb)))) (q (q (q (w 0x14bc2ad4fbd8b86 0x3eaa7e0c4651f7f 0x62c45f4fab89ea 0x1a3c3ad8d18917f) (w 0x184c2e686670d1a 0x13523adc6c3191a 0x14642044d198ca6 0x3f0e2bf83bf0ce6)) (q (w 0x3f1637284ad0621 0x24e27e3c68d1e15 0x11bc0d14d5b9ab6 0x1b4c36f87230e6a) (w 0xcc00b810d020e 0x1ac4ea8201026e 0x7c1f9446f850a 0x165c12284190372))) (q (q (w 0x3ad42a944199272 0x1cd6329896c8aa7 0x1b5a395c11d0e55 0x37f45b34fc981de) (w 0x26d45534fcb95de 0x230e46184ba9f9b 0x394e03080591ca5 0x2a127e7c39f0ef9)) (q (w 0x16542614fd1877e 0x9e01384c68b2b 0x3f4e06a84430195 0x17c42cb4fd58302) (w 0x3f6614a89f49faf 0x3e627edc28503f5 0xad466d4fdd850a 0x14742918e129fbf)))))))) (q (q (q (q (q (q (q (w 0x2202709c5710aea 0x11147494a4b9496 0x12a44fc84e10a1e 0x1ac5984fe18cf6) (w 0x3f8e0358f689663 0x14a42908fd50811 0x19ec1df89e89fcb 0x22e412a8e4693d3)) (q (w 0x2caa723c57b0b5e 0x3ebc2044b2b8a46 0xd5a7f3ca171656 0x2692118c2390462) (w 0x15fc3db49a580b2 0x3fae072815c9fd3 0x1572289c51302a9 0x12b42614ea39d46))) (q (q (w 0xef403b83f29fdb 0x3fc62928cc69fdf 0x15842ae842d08d9 0x3fce279856e88db) (w 0xc260af830902cd 0x33ba7fac40d0701 0xee45a34ff78a86 0x3fe629084c0968f)) (q (w 0x2a827f9c5251fe5 0x31140a484c10042 0x3fee0bf85251f56 0x15827fec6c30f2d) (w 0x46c2704fff817a 0x125621f8494a003 0x1372655c38f1955 0x149c05150039f4a)))) (q (q (q (w 0x9ac05940a3880a 0x279e4f386b884d7 0x2702802c4491381 0x2bde043847515ee) (w 0x3f9a803c28303fd 0x27d41b14fe789ce 0x402e15d8e7aa013 0x40360be8aa916ed)) (q (w 0x18f239ac7350d2d 0x3f6419c500f84fa 0x2dac7ca4339941e 0x30be23f8c2e96d7) (w 0x19ca076c2cb01d9 0x130c2888fe101ce 0x15fc33d84a90982 0xb2e33d8fd081cf))) (q (q (w 0x39a7e8c5f11775 0x335c1e440e78012 0x11341354fd99812 0x18402c86d884d7) (w 0x209c00788249fc3 0x404627784f5104b 0x404e25484eb09b5 0x30c27a0c1af1e81)) (q (w 0x40562788c318cfe 0x405e77d8f7f078d 0x323280cc67b2025 0x22a444d501b8d8a) (w 0x2eea44dc441087a 0x1dac79d501d8be6 0x40862bd8b22a03f 0x1392600c5851801))))) (q (q (q (q (w 0x16fa176c67105da 0xee42bf85c704ca 0x189631286290cf6 0xc12811c0871841) (w 0x100c68050258576 0x313e62787649a03 0x12ea6ecc2ad1bb1 0x1714165502786d6)) (q (w 0x40a6229855a8597 0x3dc572502b8a6e 0x40b633b8aea95cb 0xbda64ac3c51929) (w 0x40be33f82c90246 0x40c603e83b71e7d 0x40ce1c484ad0989 0x137a71ece2d1c79))) (q (q (w 0x148c20450358cf6 0x40e63648b2aa06f 0x2f9a658c16d1961 0xe545c64be78d1a) (w 0x2dee3628b7aa077 0x22aa81ec097084d 0x8bc49b503f8012 0x410e0c1856ea083)) (q (w 0x3b9a822cfe10f01 0x41265fb90478db2 0x2e92825c2690c51 0x28a826c38b16e2) (w 0x413e0bf80a38012 0x41460128421072d 0xbca7e4c0f51f91 0x414e33c86c10cd6)))) (q (q (q (w 0x96a7b0c42b1ec1 0x223212dc307047a 0x11145e450558a72 0xef476a4bc9878e) (w 0x9a417d50578cfa 0x19f40f38a0720b3 0x41761838b04a0b7 0x298e82e80e914c5)) (q (w 0x298c339830b1609 0x298e160857f0cfa 0x6cc2cc824705b9 0x15fc0f38229048f) (w 0x8a282eca630582 0x41742dd824714be 0xb042bf867d14c6 0x8a425a8a6c94c7))) (q (q (w 0xf1c2f9840705ba 0x1c0db8ccb0b32 0x3c46a886494db 0x3ffc472505d900e) (w 0xe4c12385f8a0bf 0x6dc536859b0b32 0x16e450381eb001a 0xb042bf867d0b76)) (q (w 0x415c1cb4a0794c6 0x24e42cc81b7173a 0x19cc25a84050bf2 0xb042bf867d12c2) (w 0x29b6503861314c6 0x4186160857f048d 0x29b450385fd20b9 0x332c1e34a6da0c2)))))) (q (q (q (q (q (w 0x416c3db8049001a 0x15fc53681e70c42 0x18865038a630582 0x12ac7498fd70811) (w 0x12417d830f0ce6 0x8a416085b7078e 0x18842bf87d518a2 0x32187c6150cfa)) (q (w 0x1f560f583c7836e 0x1f54503c9ab0019 0xc3c2df87d583d6 0x19f4310857f14c6) (w 0x340db8a06861f 0x15fc3ea85ba940f 0x1f5633e862114c6 0xbec500824711f5))) (q (q (w 0x7ac3db804920b6 0x298c160857f140e 0x18863ea867d0c42 0xc3c82b8ccb0019) (w 0x298c2bf87d50c42 0x19f41e28ed4861f 0x102430a85f88c43 0x345ce83930b32)) (q (w 0xf1c2cd47b78afe 0x418411486910f6e 0x19f42df85b903ce 0xc3c3108a630582) (w 0x1d8c2fc43c78afe 0x1024348822903ce 0x6dc2cd85990726 0xb0433e9061001a)))) (q (q (q (w 0xefc2bf862114c6 0x203a187c30f078e 0x34c21c9c30f0b8a 0x297455643c7890a) (w 0x16d433e82c1205e 0x40bc00647b7861e 0x27f409482f68fab 0x13524fec2c10cfa)) (q (w 0x1dbc3a78c610946 0x3fd422e84550ece 0x25dc7218b910036 0x26644f04a01850a) (w 0x1fb450088411a2a 0x298e42e839d0582 0x298c6c8892505ed 0x19f42c08819109e))) (q (q (w 0x16d42e485c70582 0x2ab240cc7b7061e 0x298e1608d9116e6 0x206c3f78e4310a1) (w 0x3d9c40c4a6d801e 0x25dc42848198f6e 0x21b25b9c81b0fde 0x1edc40c8863001e)) (q (w 0x34523dbc30f0b8a 0xb044fe88e914aa 0x1fec50088029033 0x17242e385810fc6) (w 0x298c3db84b7073a 0x19f418785b50726 0x75c001810093fb 0x1cbc380863704aa))))) (q (q (q (q (w 0x16743b3876f0bc2 0x2e440c8801b1fea 0xa141b489d51c86 0x206c3f7885116e6) (w 0x16842c082e113fa 0x17242e382cd0afe 0x298c3db84b7073a 0xe4c18785b50cfa)) (q (w 0x16d453188191002 0x7da001c67d061e 0x75e81d8f4d0a22 0x7de1c785290989) (w 0x3409186e51f86 0xefc254867303ae 0x19f43db8003078a 0x7da001c2c10afe))) (q (q (w 0x153c34941d78952 0x139428c81d70812 0xc09186e51f8a 0x15fc16084a90ce6) (w 0x108c66a41d78cfa 0x40ec0db8f4d05ba 0x112c358904a83ef 0x7ac27285c319ee)) (q (w 0x32288c67d024a 0x19cc28881f703ae 0xb042bf867d0952 0x75e001830f0b8a) (w 0x8a424081e720b1 0x7de00182c10cfa 0x2644240ca5f0901 0x19f458289990652)))) (q (q (q (w 0x8a2288c0030582 0x266418584818902 0x26f400182c111d2 0x12022dac57f0cfa) (w 0x120600182c10cfa 0xa1410081910ef1 0x203c3f1880300d6 0x171c16087fb1002)) (q (w 0x89c18785c90b8a 0x6cc69a46b18902 0x3c0408e86b08e5f 0x7ac2e1862911f6) (w 0xc3c2e282c10cfa 0x120411384030006 0x14442bf838f0e5e 0x18a66c8800c8903))) (q (q (w 0x412a240c5b50902 0x26444c346b191f6 0x3c2c204477993c2 0x2354426861d0d66) (w 0x3f1c82547b78bfa 0x388c43b48198812 0x11bc366846502d2 0x207c441885b19b2)) (q (w 0x187422088d510de 0x1de43db88190896 0xb342d0858104d2 0x12042e285c90582) (w 0x19f40f585c30bfa 0x171c0eb80030afe 0x19f40f582f3061e 0x294a0ebc7e30582))))))) (q (q (q (q (q (q (w 0xb040eb846f823a 0x294a0ebc5b50c52 0x2d7c3494481824a 0x19cc28183110a32) (w 0xc4625889ef1f06 0x170c17d82691325 0x27540c881bf05ba 0x19f418887ef14da)) (q (w 0x9a6142800f0582 0x3c1348123100d 0xc466a28a5a84d3 0x15fc33e82690232) (w 0xc18785c90b8e 0x9a61c9851103ae 0xb046c8846f0019 0x340928a6c88df))) (q (q (w 0xb0416d8a5d0322 0x17241c982850b8e 0x11be134846f061e 0xf0c2e186b105f5) (w 0x7ec006804f037e 0x6440db81b30402 0x1714160857f0cfa 0x7da001c003061e)) (q (w 0xc16e832d066a 0xa14160826908de 0x171c40140038726 0x17243fd8003061e) (w 0x75c4024003861e 0x144440040038006 0x3c3f740038006 0x7de7b3880483af)))) (q (q (q (w 0xbea134ca6b1511 0x58a187c5c30d6a 0x109c112856b182a 0x16746628d070372) (w 0x13fc2808e930a46 0x1024001811d024a 0x19f42df85c70f7a 0x1321c9c1eb0afe)) (q (w 0x109c24280950162 0x1ad417840958a46 0x25428084a909ca 0x170c30f85bf0b8e) (w 0x167468381eb0cfa 0x2563de80030afe 0xbea058c33f06b9 0x10221e1c6730d66))) (q (q (w 0x3140b1446f8a52 0x25c039804d02aa 0x25427a846f084e 0x331468381b9044a) (w 0x10240018e930b3a 0x19f42df85c70f7a 0x341c981eb0afe 0x206c7ee8842809b)) (q (w 0x1394413809590da 0x33f4178890b0d6a 0x170c007867d03d6 0x7ac3de857f0cfa) (w 0x1344028003001a 0x3572026c00d0726 0x17dc11480c591f6 0x19f42e1861f009a))))) (q (q (q (q (w 0x3420481eb0afe 0x6a473f8228809b 0x19f42e484351a7a 0x148c48584c48727) (w 0xef402484ff1d26 0x1340f58409078a 0xef41e28501001a 0x40f2213c00d009a)) (q (w 0x8ec2fb8529137e 0x10240018d070372 0x134022803f077a 0x109c27a8e93001a) (w 0x17dc47d8764808b 0x15fc74980450b3a 0x3402680490812 0x10740bf8572808b))) (q (q (w 0x1ab42fb859707c6 0x12417888fb0d6a 0x16ec1e283bd09f6 0x10d633e857f03d6) (w 0x404404ace390129 0x11421a840889ff 0x10d6006804d084e 0x197c36085650d71)) (q (w 0xc27f84fa8a23 0x10d42d98511067e 0x7ac33e804509f6 0x109c02483bd078a) (w 0x361a022c00d009a 0x1142e489150352 0x340268049084e 0xf1404a8824808b)))) (q (q (q (w 0x63c455404d8006 0x136026800c812b 0x1320c7c0f91009 0x3402481eb19fa) (w 0x19c429484be809b 0x19f40268e93155a 0xe4a022c0450812 0x6a44c0404d9d26)) (q (w 0xf0c20f82c70b32 0x17242bf867d0726 0x11402684b51b96 0x10240f583c50092) (w 0x127c4e14045801a 0xe4e19088b4809b 0x3d5a1dec2c711e9 0xe2480e43c389ee))) (q (q (w 0xe0c23f83f8884f 0xc401789a8886b 0x5de32d8176805f 0x12d65398cf91171) (w 0x321a27fc48f1c21 0xdc7e545118306 0x43471282eb1ef6 0x15ae63688088acb)) (q (w 0x20aa2dac677146d 0x1eca2fbcdf316ae 0x1d0436f895106de 0x1e8a1b7c60b1406) (w 0xdbc26682bb0b4a 0x22345778afd0a72 0xf621b7cea70746 0x10ec21785ef06ea)))))) (q (q (q (q (q (w 0x103c6a644cd8efa 0x1c8436c45a592a2 0x129447284cd085e 0x233c26b84d10946) (w 0x1d0c39e8db90f6a 0x1b1c78d44cd8e82 0x197e0248f768c53 0x3e6a349c2251bbd)) (q (w 0x171454246b18316 0x1c862e88c2e8d67 0x2d1a3d9c4b12001 0x12a47db47b789da) (w 0x20662a7889a8f7b 0x1de240fc4f5120d 0x19e44ad433d867a 0x20961b888c28ef3))) (q (q (w 0x394a413c67d1f79 0x3eb41e5482b80d6 0x226e0f98a4c8797 0x354066825d0165) (w 0x230e2448ffc84bb 0x25f438185e119c5 0xc2248ac32106d2 0xe147e84309912e)) (q (w 0x16ec12c8f64912f 0x1a34789495b8c92 0xb2425949818d86 0x261e28f8ca88967) (w 0x9fa4d4cef90ff1 0x9642dd427f8646 0x26fe33a866712c2 0x19724e1c477089d)))) (q (q (q (w 0x8dc49d49fd9dfa 0x1022500c3251ca2 0x1edc16589ed070a 0x2b9c02c87368f6f) (w 0x2c0918fa2946f 0xa0449b4a4d8cfe 0x2784179493786aa 0x24005809294a7)) (q (w 0x296e7c4884094ab 0xb9a531c11f0019 0x171c46442ff85fe 0x32b2464c67b0afe) (w 0x1b32536c6770a92 0x2a16513856f08ee 0x6dc0d683e312b5 0x31542bf867b0b72))) (q (q (w 0x362a0d6c5c51776 0x10b446743e38862 0x5bc037495b885e 0xf7c7fa83dc80df) (w 0x2d1e30f89609513 0x32125b9c0870281 0xe543de4c158a4a 0x30be0e4889c8f7b)) (q (w 0x31aa643ccbf16c5 0x812635c4ab0a3a 0x34ec1584ca99792 0xd941b0823d13ce) (w 0x19c4505423d867e 0x311400642b1950e 0xbe016802e93cf 0x38c23cbc6c50f2d))))) (q (q (q (q (w 0x14846ac4a0b8772 0x39bc1c48418998b 0x11f45f044198afe 0x251c2cb4ce393da) (w 0x14746404947870a 0xe745f54c818956 0x7c6a44beb96de 0x13c467a4a87950e)) (q (w 0xb044904cf5823e 0x33de6cf800c9243 0x12c45334cf999ea 0x1a5a533c4ef0236) (w 0xc6c5dc85f7129e 0x2d5c2d0868311aa 0x5bc1aa822f1212 0xfda2fbc80d1d32))) (q (q (w 0x1cdc5f84d31876e 0x2fec32b896c97e3 0x10043868dac9a6b 0x34ee32d849f0942) (w 0x15825eec27917b9 0x35162ae852f15a6 0x109612484250bf5 0x1d547f08eb907bd)) (q (w 0x1eee30787b90f76 0x2ada6a6c6c31afd 0x247c4fc4ab78e9e 0x35fe77784d09abb) (w 0x2e62592c5e31649 0x26b41734b99873e 0xe461c884c6935b 0x1d0214cc2a50531)))) (q (q (q (w 0x101c2954d879f6a 0x7c496452b8806 0x157a6c5c66d192e 0x25843604dcb88a6) (w 0x17bc5ed4ddf8c4e 0x26da708c7b50802 0x151c69949b7813e 0x1efc2044e23877e)) (q (w 0x1efe30989810d86 0x252e11489611295 0x16de27285b70d81 0x16c2718cf610801) (w 0x1a5a2d8c24f04a2 0x3cfa729c55b081e 0x34273fc48d011e 0x1d0c7084eb98142))) (q (q (w 0x1cfc19c823c9dab 0x2f4c2d7423d8d8e 0x196c24d865705d2 0x2b8400c837e8e7f) (w 0x3b9c3a1876b15a6 0x22b456085611ada 0x2f4e345902486ff 0x10626b6c5e9201d)) (q (w 0x2dc14544198b8e 0x3be62f88648816f 0x156a77ec531129d 0x3c4e22b8f0b8a66) (w 0x7c25f5c1c917d5 0x39ac7084f1b807a 0x3d5e29290429e7f 0x321a5f3c40717cd))))))))) (q (q (q (q (q (q (q (q (w 0x4341754c8789da 0x395e2248e569eef 0xfd27c1cda51119 0x231e2ea88c71ee6) (w 0x1ff250ac54b1429 0x152c3764a0d941a 0x15fc2e28f648ddb 0x22fa7b2c6750c26)) (q (w 0x1ff27b9c51d0a8a 0x344c3fe49919322 0x72458786a69a27 0x3e265d08b66961f) (w 0x3e6e2bf85c518a1 0x1aea7d6c4e71f5d 0x288a7d7c6750d1a 0x198c188417782ee))) (q (q (w 0x3ef657780fe9f6f 0xfd2185c30b0451 0x32540064fc3a09a 0x1e9e2f187a69f8b) (w 0x32527e3c5230721 0x4e41584c95823e 0xaf480541398276 0x3f5e2a68be68563)) (q (w 0x95a7fac26103e1 0x94c30581cf1aee 0x95e5ab8256a003 0x1a342a6891311a1) (w 0x394c07a8b789227 0x360c26b86530946 0x2d0a805c10d09a6 0x10445ff4b43863a)))) (q (q (q (w 0x1c0c34f8589201f 0x194c07d84bb1a6e 0x3cba2c4c2b50d36 0x3cbe2788cdd0772) (w 0x2dce5b98c210281 0x308633b854d19dd 0x13e4291c52311c1 0x33be50e8cf891c3)) (q (w 0x273a67cc3b707dd 0x46c64c501198fa 0x4842788142a03b 0x386e15c8e1aa04b) (w 0x17ea392c5490e49 0xee45f0503d8846 0x151c2274be18b96 0x13cc60a50438766))) (q (q (w 0x41360078864982b 0x28b43fe505990de 0x148e2798522945b 0x203a52bca570ff9) (w 0x144c0b3505b9b82 0x4186199905d82ba 0x201258ccb190ff9 0x3d472e5063857e)) (q (w 0x2d160778b449cbb 0x2aea832c4410921 0x106c83250678332 0x15de24285768837) (w 0x8f2832c3230e85 0xd14517423d830a 0x3f165b88fc4945f 0x30f2056c0ad0ff9))))) (q (q (q (q (w 0x50c0a48c450232 0x24fe2f1893e987b 0x59a834c51302b9 0xe7c266506b9326) (w 0x41b669584c0899b 0x2332837c0f90159 0x2f447248cd96e2 0xb7616282dca0e3)) (q (w 0x37de0a08df71e61 0x2442767c52f1d9d 0x178c414491193d2 0x102469583909053) (w 0x250c0198adc8723 0x6fc5ea4add9162 0x2f5645889430206 0x3cc617382b105d5))) (q (q (w 0xf6a648c61d1921 0x3b7c2b843db8762 0x40443fe507382fe 0x367c51c89e6a023) (w 0x279e0be891b0662 0x24fa7fcc4ab1ff1 0x2e5e2f18b971f3e 0x201a532ca4114c9)) (q (w 0x9c6a44f9f821a 0x60c2bb40278982 0x30944ff8a248aef 0x117c20049ff86e2) (w 0x83610687de88bf 0xb9c79885e90185 0x41d6302894e9a93 0x346a83bcc090811)))) (q (q (q (w 0x2c7c39e4d1b837e 0x43417481c1163f 0x1d3c7595079856a 0x41ee31981fe9d67) (w 0x2e1283ec4850ae5 0x15de2bb8571144e 0x44e19281130d31 0x289e15a8d5520f1)) (q (w 0x2c7e15a8d55163d 0x18dc01b824f1ba1 0x41fe0bf8574a0f3 0x1f3a840c5251991) (w 0x34c2841c83b1256 0x3f6a698c40908fa 0x19dc5f34fdb8392 0xcc619887fca10b))) (q (q (w 0x3cea843ce93097d 0x72844c5e30bce 0x1a044b7508b84be 0x1ff2846c6b70c96) (w 0x19a426142d985b2 0x73c0e88d868987 0x7462e58cd2839f 0x334e4ad85370ab5)) (q (w 0x3e92673c3b319cd 0x27c4d980cb007e 0xdf44a849b39cae 0x14c434185a50d36) (w 0x1a1c70d437d8a6e 0x230e2e588c2a11f 0x372a822cd732089 0x15347ec4dcb8a66)))))) (q (q (q (q (q (w 0xb143fe4fd9880e 0x44e32d8112858b 0x39a27e3c4f51f8d 0x39a62d284d71ae2) (w 0x42463038b030c75 0xc7415b8b271689 0x1b62593c683138e 0x4244593873d01de)) (q (w 0x1a0c4e38e6907aa 0x13f2593c43b00b2 0x8c41ab8c0f045a 0x11741f04231863e) (w 0x1b1c40c44fd92f6 0x47c5d248198d62 0xcd619a87fc968b 0x1ff20d8c1b10ff9))) (q (q (w 0xb5c3fe41a5834a 0xb6e16d87fc85af 0x1ff2443c8870ff9 0xca43fe48899112) (w 0xcbe19787fc8653 0x1ff216fc2df0ff9 0x6ac3fe488b9116 0xb0616087fc8357)) (q (w 0x1ff2161c2c30ff9 0x6cc3fe432d865a 0x6de0db87fc8367 0x6f20dcc2cd0371) (w 0x25fc3fe41bd859a 0x264e4c987fc92ff 0x1ff251cca390ff9 0x29bc3fe49999332)))) (q (q (q (w 0x298653087fc94df 0x1ff252eca5d0ff9 0x291c3fe4a45948a 0x2a7654e87fc948f) (w 0x1ff235fc6bf0ff9 0x2ea43fe47c78f8e 0x2c1658287fc9753 0x1ff25f7cbef0ff9)) (q (w 0x31f43fe4bd997b2 0x31ee63d87fc98fb 0x1ff263fcc7f0ff9 0x1b943fe4d439a86) (w 0x325e1668c968dcb 0x1ff2681cd030ff9 0x36443fe4ac39586 0x37266e487fc9b23))) (q (q (w 0x1ff2734cee50ff9 0x1d843fe46e78dce 0x1dde3bb87fc8ec3 0x1ff2515ca2b0ff9) (w 0x2a3c3fe48999132 0x208641087fc951f 0x1ff23c9c7930ff9 0x1c243fe46fd8dfa)) (q (w 0x236e46d87fc8e13 0x1ff2447c88f0ff9 0x332c3fe48e991d2 0x3b967a687fc9997) (w 0x1ff22d3c5a70ff9 0x35f43fe4f239e46 0x1cae39587fc9afb 0x1ff2683c2cd1a0d))))) (q (q (q (q (w 0xc443fe433d867a 0x281e50387fc8623 0xc22397c72f0ff9 0x91c3fe4309859a) (w 0x314662887fc848f 0x1ff2001c0030ff9 0x24843fe41ad835a 0x2f3e5e787fc9243)) (q (w 0x362a20cc2cd0831 0x2a1c3fe42cd859a 0x362e7db87fc950f 0x1ff216ec2dd0ff9) (w 0x3e6c3fe41398272 0x279e4f387fc9e9b 0x1ff24eec9dd0ff9 0x27fc3fe4027804e))) (q (q (w 0x1ff683587fc93ff 0xd8a7cdc4ef1fb1 0x10dc29e4fb78676 0x41ae34186a7111a) (w 0x424e4ad83e307bd 0xf7a44dc62d1135 0x2f9a84ac1ff1442 0x167a84bc1551abe)) (q (w 0x42662f8864f082a 0x19ca84dc9d10811 0x317284ec68f0586 0x2224179888b01ca) (w 0x317633c87090582 0xb5a5d3c4ed174d 0x421284fc2c3065a 0x15d463b847d13da)))) (q (q (q (w 0x12a48434c778a92 0x19b464e508589ce 0xfbc1fc803f140e 0x291c2cd43ef9fda) (w 0x3fee27a8ffaa10f 0x419256dc67715b5 0x334479750658636 0x28ec3604cd18772)) (q (w 0x322c30e85cf1c8a 0x136c336866909ba 0x1b7a722c3b90cf6 0x36da797ce7b1b02) (w 0x36de2f185e91c76 0x38ee2a2851f0a21 0x428625484e91615 0x1302851c5ff1b69))) (q (q (w 0x429629284a909da 0x1b02853c1c91eed 0x1ada854c6b706b6 0x42ae33b868d0a9a) (w 0x10242418edf0ad9 0x199c2e184d9077e 0x1d6c64686bd1476 0x152430986c31302)) (q (w 0x1d6e00180ac8adb 0x3251dc625170d 0x3dac09b50ad8c42 0x30c40908d8aa15f) (w 0x42ce33282daa163 0x12841748c0111b9 0x89483044a18cb6 0x3bde0c98ef69803))))))) (q (q (q (q (q (q (w 0x15243588417117d 0x17c42e88596917f 0x8c0535061870a 0x42de5e0855ca16b) (w 0x167a85cc0570401 0x2f6a85dc5d518f2 0xd721fec3fd17fe 0xd7a5ffc295030e)) (q (w 0xfe285ec6c5052e 0x3bf285fc5d11e92 0xacc16d4efda122 0x43062568bb2a123) (w 0x101c202849104b9 0x24003809b1156 0x644634449182f6 0xc8448a8996a187))) (q (q (w 0x9cc6f5863a922b 0x431e1618204a18b 0x4526e3cdc70ac1 0xb941758035057a) (w 0x1bc438381c916de 0x1a3420440358e7a 0x432e5348144a193 0x6d42ce82490051)) (q (w 0x9266d190ca836b 0x17e42ce81910e05 0x43361908842a197 0x25041908fab1089) (w 0x126c40890cb219a 0x924201839d0ba2 0x1114006866d036a 0xfc41fc8447076e)))) (q (q (q (w 0x12a466090230712 0x13dc48d84f70cd2 0x3b92124ccc12046 0x340da82490bf2) (w 0xfc43368403076e 0x408c27b83f90ba2 0x12ac23783891982 0x3002124c3891bf2)) (q (w 0x246a1adc6d106b6 0x1adc4084ee589ee 0x1b44134863b0bfe 0x3b9440788171092) (w 0x6441e787030642 0x16040da85f90b3a 0x114481186690cc6 0x10fc23a844108fa))) (q (q (w 0x10641c4866d1272 0x105c2048473087a 0x205e1248cc10956 0x432e2b081691889) (w 0x6e435b835b0d81 0x17fc2ce88111a0e 0xa1c31e863b0bc2 0x207443988750fb2)) (q (w 0x106440b800d2196 0x110423a843d087e 0xe2420b840908e6 0x19b4334866309ee) (w 0x12ac124847d08a2 0x9cc36d435b9982 0xe241ad8df88833 0x13dc1c488c686b7))))) (q (q (q (q (w 0x330481184ab0cda 0xd6e1ad86db8492 0x21d443b82690e15 0x2132385c81d10e6) (w 0x1c2c2b08e550e66 0x1c2e40384511132 0x1c2c35b88990da1 0x10f421f83f50b8e)) (q (w 0x1024239844108ea 0x1b6c1ad8ced082e 0x12a4811824908fa 0x198c33486710956) (w 0x3c9427b8cc10712 0x2241668c9c8493 0x225c1e642cd8712 0x32e4204435b8806))) (q (q (w 0x325c006906100fa 0x26e4664866d0956 0xf362e88389097e 0x325c00684732061) (w 0x17441c484ad0812 0x10242398cf88807 0x14842018c9c882f 0x42fa23ac3cd0a52)) (q (w 0xf342908475059a 0x32166c5d10712 0x3fe433684171996 0x3fb42e888f7193a) (w 0x20ca166c389059a 0x33121e6cd1d1f3e 0x36f220bc4090956 0x1c0a23ac4090a42)))) (q (q (q (w 0x11fc20b46db8642 0x13cc404441788e6 0x1f46f3447f859a 0x2bb2399c00d0e17) (w 0x1c2c1f984451b46 0x1b1439048178c32 0x14b457547218552 0x231e0248f6c903b)) (q (w 0x26e62f981b30b3d 0x8a400681e90ec5 0x21ac6ed8c0283d3 0x2bb615a80f515d2) (w 0x37c5768cb30fdd 0x1a0c5008e5f0cba 0x13a412490bb056a 0x15e45dd847f059a))) (q (q (w 0x3ec42cf81910b2e 0x16ba576c5d10712 0x2d060e481fd1682 0x2bb4659881b10d6) (w 0x2eec2cf85790322 0x17441c48fb10b2e 0x11fc20b82cd09d2 0xe245a0880c9037)) (q (w 0x2bb63fd84170ba2 0x19442bc896f0b2d 0x2bb62e8838915da 0x1ee43f483030e71) (w 0x8b4326860f0d8a 0x13c0ff826d1aee 0xe741d485fd07e6 0x1fd40e48b090b5a)))))) (q (q (q (q (q (w 0x1f9631687e50ff2 0x2c2608680c305d1 0x2c243fd81c91019 0x15e42f087e50bc2) (w 0x2bb40c8892d0b3e 0x105c2e882490712 0x1ddc33947e59036 0x102466d86810a1e)) (q (w 0x2c2406186970fd2 0x6fc12c82610f2e 0x19d47008f351ab2 0x20442f08c8b1eca) (w 0x225c5dd84270322 0xe243f2857f1cde 0xb8440d84170ba2 0x198456446738492))) (q (q (w 0x13a433988068fcb 0x3f7c63c4673859a 0x13a440348978322 0x4348574ac9859a) (w 0x39fc0278aed8fc6 0x1ae460f86c507e6 0xb3427482490fca 0x15fc33386611592)) (q (w 0x174420b86730e16 0x2bb2584c6190712 0xcec124804f011e 0x2b241c4867306b2) (w 0x84c32088ea95db 0x2c247fa8aed07e6 0x105c16684e90e16 0x199c330867305c2)))) (q (q (q (w 0x17441c4859f0afe 0x11d61c48a7508ea 0x225c400881d2015 0x31e42bf8661101a) (w 0x11fc12484750fc6 0x2b24339838906b2 0x11d440d881088eb 0x100e255840288eb)) (q (w 0x17444968dfd18f1 0x190656484750ce6 0x1b146ac85211351 0x190444b87e90552) (w 0x3d044088c790806 0x19cc23a892d20c2 0x11d62e882491036 0x644320cf810b3d))) (q (q (w 0x17441c486db0642 0x1b1439089a88ce7 0x174412486a10a42 0x32cc3fc470b8552) (w 0x1fbc33987e90e16 0x11fc16684e90492 0x1c2e6a988068ce7 0x25442f086490bfa)) (q (w 0x13a42e888110552 0x206e23f8417059a 0x1b143908ce11a51 0x1c8615485d11036) (w 0x824149862b07e5 0x18ae367864f0c8a 0xbca36dc6db1059 0x18642374207840e))))) (q (q (q (q (w 0x23ec29082070c92 0x19bc0c8862b0db6 0x165c5dd859f0cc2 0x11d420b84f30ba2) (w 0xb34390838906b2 0x11be3408696840f 0x164c4de87331a51 0x11d40c886db08de)) (q (w 0x81c2f085f1035e 0xe242e884170e42 0x1cce4a888108c57 0x11d436d862b0cf2) (w 0x64410385e10e42 0x14b47b5855c8c57 0x205c30c808f1b46 0x1b6e33385210812))) (q (q (w 0x1b6c6d28aff0ab9 0x25f441646db89d2 0x18ac737892d0db6 0x1c8410385e10be2) (w 0x17441c483590ce6 0x11d423f8417059a 0xd663628800840f 0x148420486190d72)) (q (w 0x25f4408866711f6 0x17842f987ff12a2 0x2a8c53a892d0b3e 0x18ae23a85d10712) (w 0x19bc6378a530d9d 0x165c32486450cc2 0x1c1da84471f62 0xe240dc801f07e6)))) (q (q (q (w 0x204410384170ba2 0x34ac16684f30c56 0x19ac4f182f48ce7 0x102422384450d82) (w 0x19cc47d86790a42 0x1c00f83f306b6 0x13a42e883890372 0x18ac1668249082e)) (q (w 0x1ab462d41b9840e 0xd6c385881086b7 0x193c2fe86610cde 0x17cc11d8dcd0b2e) (w 0xe240dc8223084e 0x11fc20b84e90ba2 0x1ffc103862b059a 0x32cc41e41b988ea))) (q (q (w 0x11d423f84e91066 0x36944674207859a 0x25442f086450bfa 0x81c58c86cf1022) (w 0x11fc20b84f309d2 0x81e2e881b9059a 0xb3425e846f1af9 0xd6e2f082070372)) (q (w 0xd6c2c98be305bd 0x1f921adc5e10372 0x348c30c855d0a5a 0x200429485210812) (w 0x26e447d835b0b2e 0x2c6412483890ba2 0x1ffc103847f0372 0x11d43ff41b988ea)))))))) (q (q (q (q (q (q (q (w 0x111c6d18732840f 0x1c00f83f3183e 0x100c2f085f31912 0x418433186691e6a) (w 0x36f46ac892d0b2e 0xb3427485d10712 0xd6e10381b9082e 0xfcc03b80a70129)) (q (w 0x12b479a800d076e 0x356462690611996 0x105c27982491b7a 0xe242e889b90372) (w 0xb34103835b1632 0x157c5e58df0812b 0x2dc45d440a78db2 0x1a6c3178a108373))) (q (q (w 0x349437142078d3e 0xea44eb84d0859b 0x3fca1adc5330c02 0x1b0c64943f38912) (w 0xcd40d882d68807 0x105e0d982d68363 0x2fb2213cdeb0d4d 0x1e2c47244758a52)) (q (w 0x12b62e287be88ff 0x2b72268c4ef1861 0x116c1ec459381f2 0x10dc17e436b86d6) (w 0x3a72315c117182e 0x2352327cb03049e 0x48c27246618c16 0x2cb2339c67f0962)))) (q (q (q (w 0x42417f82eb039a 0x250c01988b0839b 0x156c13a8eb485ff 0x1d3c3da84530bde) (w 0x684391872d0dba 0x1a1c381902712fa 0x160434d86530d0a 0x34da2f7c0fb0642)) (q (w 0x1a6c2f786b98caa 0x1e1c4cb45ef8642 0x2ff236dc32112fa 0x2f34036470b8c1e) (w 0x1b5c3c086e91d22 0x2b8407c80f31d5e 0x11941ec80310bca 0x1796748902880db))) (q (q (w 0x400983b11855 0x1d5439687731cb6 0x195c634849f0802 0xf842158c2a8763) (w 0xe5e0db83968857 0x8a2374c5fd089d 0x3cbc3a04721815e 0x1dce2528a3e8e67)) (q (w 0x258a3c3c3a316dd 0x212c3fb887502de 0x19e438482f28f6b 0x2d3480f47bf8582) (w 0x14ec21c48178f02 0x2e5a21cc95b0c12 0x13b473c481b8642 0x1e4e3c987fa903b))))) (q (q (q (q (w 0xf6400880311b35 0x424369401187c2 0x3a0c3a04897820a 0x16ec54685be91d7) (w 0x256e2779072925b 0xd1a4b1c3b91ea5 0x2c0c1aa49a98c3e 0x2bd4200835320ca)) (q (w 0x26e634181711796 0x26f6548833118f9 0x13ac4ebc11f1d55 0x3d241f849bd937a) (w 0x86610c87fa94eb 0x52451cc3311471 0x201c404818b09de 0x13bc0c58cf6951b))) (q (q (w 0x2b2619882de9547 0x201c5468aa31011 0x40b47d78be6951b 0xcf40dc4aa38cee) (w 0x2c266cb8ed495db 0x1fea5a0c66f05b1 0xa5c1b34b4d98f2 0x383440642978d92)) (q (w 0x62c2778c4497c7 0x2a364038a8d1012 0x2ec006807f0fc1 0x31142ae855b111a) (w 0x28e40064bed9b3e 0x367c5f6852d1b62 0x34162889897db 0x19c416c4a399472)))) (q (q (q (w 0xc5c29688db09ca 0x3ab25fec8b5111a 0x156c44c852d0cca 0x2ff442d87e108ce) (w 0x4ec51c8073007e 0x3e8a3f0c17d17da 0x6fc2dd852b0016 0x177c55c8c0101d6)) (q (w 0x6cc121889103fa 0x1ab40c884eb0276 0xb7c4f3833b0d5e 0x40345068b4106ba) (w 0x1f8433b817d0662 0x9b43fd804f0aae 0x3ac27889e681d7 0x2b22075ca8d100e))) (q (q (w 0x13c3fd82010322 0x337400640eb81d6 0x1f8616282da8a57 0x246a4f3c8b510f9) (w 0x28e6075880709e2 0x28ca55cccd31a75 0x26f44024a33823e 0xda42f085dc937b)) (q (w 0xb7c18b89970d3e 0x2b0c506880b036e 0x2b2463d8c408bbb 0x2fb62ab86cb0662) (w 0x22d40df81c91495 0xb7c159831705d2 0x2fb440581b714ba 0x1fec561800d0bba)))))) (q (q (q (q (q (w 0x46c08f84d91006 0x26f409f81490206 0x8364cd820c89b3 0x5a40c38eff0ac1) (w 0x2b0c40544d989b2 0xcf44cdc8030bbb 0x13643ff81211752 0x201c0758a39137a)) (q (w 0x28cc09f40eb951a 0x824161868f062a 0x69419d835d11be 0xcc40be8ac91116) (w 0xc5610685608413 0x2a3c0d588d117bd 0x13c404885d711fe 0x824403433da03a))) (q (q (w 0xe1c432420981d6 0xe1e45a899510fa 0x4fa26cc1ab1591 0x3ac26c817d123e) (w 0x209440544d9900e 0x2b240c88803100a 0x4ac19e800d0f8e 0x136404280790aae)) (q (w 0xcf64038a8d01d6 0x13664458a631931 0xc560b481870629 0x21944318a3d1ba5) (w 0x82c04c47c78bba 0x19ec5648b410406 0x1f1c46f83290522 0x9b446f8d131006)))) (q (q (q (w 0xd9a095c5570256 0xc5c6d34203862a 0x155c365812b0406 0xc5c37389e68257) (w 0x244547880f09b2 0x82419e812b203a 0x3ae546880701d6 0xd9c1b082c311e9)) (q (w 0x4ae0be8ac91132 0x1572101c12114c1 0xb62104ce731392 0x1b9c405420b8cd6) (w 0xca61248802862b 0x5744488acb2169 0x1abc2a88d5f06ba 0x90c600433d9f72))) (q (q (w 0x5f419e86c10676 0x82c46d80eb0992 0xb1416182df1b92 0x97c769433d85b2) (w 0xcf416c82c30452 0x136411d8ed289b3 0x1ab45bb44d985be 0xcf426c834111ea)) (q (w 0xcf616f82d90586 0x3aa26cc12b0d96 0xb622a8c4f51c72 0x132462281430d7e) (w 0x154426c818b01d6 0x13247c144d989b2 0x3ac19e88111012 0x3ac364812a81d7))))) (q (q (q (q (w 0x28aa075c33109b2 0x1fea095c6c70dfa 0x110c059407980f2 0x88c150869301aa) (w 0x378219ec07f030e 0x192a221c5270906 0x275c00644d98be6 0x8543fd45519b3a)) (q (w 0x1ab649387fa842b 0x6427e8fcf07b9 0x228437b874100c6 0x12942518b15063a) (w 0xad46aa8a230ca6 0x1974342877c8ca7 0x28943c1839f08ba 0x640e483dd07c2))) (q (q (w 0x3b0235fc0631742 0x1a1434a877d08ba 0x26bc3c146fd8d06 0x28fc21886fd0cba) (w 0x1b647528e1d09aa 0x1d043a187c30d7e 0x228449d8e5f0e7a 0x1afe15a8d551446)) (q (w 0x193237ec3d503fd 0x184c80b8c29087a 0x1f1e2e286c51df6 0x153c7bc86672035) (w 0xe740df8e169117 0x224608685b90b76 0x3894175839d1a35 0x272c4e84899821a)))) (q (q (q (w 0x23fe479840891bf 0xd4a493c12114dd 0x92a4dece4b1c5e 0x1b147db49cb8546) (w 0x2066277881893af 0x1a9c4f3c4370de1 0x24c632a8931144b 0xbfc515c0171b19)) (q (w 0x264a51cc8b11467 0x28f616082f303b2 0x3404d807f0195 0xbcc08e811904c6) (w 0x23ec5378a3d1436 0x19e416083351326 0x348c3e682c105b2 0x3ae250dc16902e2))) (q (q (w 0x14643604a4b890a 0x189c20487c502c6 0xa9423c84851dbe 0xf404f8a7d019a) (w 0x25142044a638086 0x2f9a4a2c403091e 0x123c2048ff90ad2 0xf1c06987c508f2)) (q (w 0x97c28c8da2878f 0x57c45587c50446 0x2c06384850ffa 0x43246d140c78a4a) (w 0x1444157825f089e 0x33404f80a10f8a 0x19e429283c7018e 0x27c7f5905c818f))))))) (q (q (q (q (q (q (w 0x420212fc225066a 0xbbc51e43c789e6 0x21416f813f06f2 0x19e40b482c10356) (w 0xde6384888885df 0x19e4177800d0232 0x7da177c7e30e56 0x12c5048d4709ea)) (q (w 0x19e45308e6903de 0x28fc24e8804890b 0x127640484f511a6 0x5243e6804f200d) (w 0xbcc0df849d186a 0x201c006888711f6 0x40c090811d0232 0xb04404880d090a))) (q (q (w 0x1f8c17787fb0cf2 0x2962177c1691436 0x27540ff8803009e 0x1af4361880f050a) (w 0x152c5258408890b 0x98c13284850a8a 0x6fc0f78c6f068a 0x149c3fe42658ff6)) (q (w 0x5a42a2854b0812 0x5ac47d809f068a 0x33452a8afa890b 0x22a224ec09f066a) (w 0x112426e8b5f0ace 0x201c271849d089a 0x10244028479001e 0x59c28f85270a4a)))) (q (q (q (w 0xd0c19a809f090a 0x5a41328f0111f6 0xbbc160816b025a 0xcd4005906884cb) (w 0xd1404f87fd013e 0x34a226c8fb0686 0x1aec2b48945055e 0x201c2a48daf1b12)) (q (w 0x2014531800f12c2 0x10c0f280c71326 0x113417d88c7007a 0xd34160816b04ca) (w 0xde4177867902d2 0xbbc0b788090cf2 0x197c7f98e388087 0x2bc311856f089e))) (q (q (w 0x10244c9854b08f2 0x3a468781610a36 0x201c4f1800d01ca 0xec0638e3881cb) (w 0x201c07280410092 0x3962928e38818f 0x31c5f781d90f7d 0xd34160880701ca)) (q (w 0x15a4135908a818f 0x425c3468fd90d82 0x57c4558993065a 0x15244ce881d0a22) (w 0x167440540e58136 0x1f94401801f1ea2 0x188c8218ecb019a 0x100c4078549015e))))) (q (q (q (q (w 0xabc00e40af91f6 0x5743608c5d04d6 0x17e4057899312c2 0x147c76f8dbb0806) (w 0x97c05188fb01ca 0x494402800d0136 0x31c63685490246 0x10c404867902d6)) (q (w 0x5a4177812d02de 0x32fc204401d869a 0x2be69188088087 0x28bc5f740c78242) (w 0x202200ec01d0582 0x350c40840cd9a42 0x201a00ec01d0582 0x25ec56b40e59966))) (q (q (w 0x39d44a840e98bd6 0x796661880c82bf 0x2082132d0a51009 0xabe3fd8a9d16e2) (w 0xf7a177c0951005 0x18459342fb9fc2 0xde637a87e6865b 0x11364cb831705ad)) (q (w 0x1f8a227c5d70ff5 0x1994176447981d6 0x121633b8fd685db 0x362a24ec6c30dd9) (w 0x13cc50944e381d6 0x14662788ce68a23 0x39122b3c6771fb1 0x1fc48b45698a9e)))) (q (q (q (w 0x175e2768c768b3b 0x42f2311c4ef117d 0x60419c46658682 0x1b061608a528673) (w 0x33ba376c4b11499 0x1b0c392470989e2 0x1cae33b8f9a8e4b 0x267a3dfc4f119a1)) (q (w 0x3ac85847fd8cf2 0xcf6003833c903b 0x3f92410c3210b4d 0x60c2bb48bf8136) (w 0x193e128864e8aef 0x24b2469c60720e9 0xcec55149178cea 0x25160048ef2925b))) (q (q (w 0x37da2dbc6750b6d 0xd2449a499d82f6 0xea61d484388693 0x2e2a21cc5e71f39) (w 0xc2c10549358af6 0x1fea185c66b1332 0xa743fd429b8536 0xa7e14f87fa853b)) (q (w 0x1fea0d3c1a70ff5 0xa443fd41a5834a 0xa9e15387fa8523 0x1fea154c2a90ff5) (w 0x17243fd45d38ba6 0x17562ea87fa8b93 0x1fea2e6c5cd0ff5 0xaac3fd45cf8b9e)))))) (q (q (q (q (q (w 0xa4e14987fa8557 0x1fea045c08b0ff5 0x2443fd408f811e 0x21604287fa8123) (w 0x1fea040c0810ff5 0x1f43fd407580ea 0x6ae0d587fa80fb 0x1fea0ecc1d90ff5)) (q (w 0x7743fd41db83b6 0x78e0f187fa83bb 0x1fea0f0c1e10ff5 0x6bc3fd41a98352) (w 0x22604487fa835f 0x1fea0efc1df0ff5 0x83c3fd42118422 0x85e10b87fa841f))) (q (q (w 0x7b2109c2130ff5 0x7cc0f741ed83e6 0x6ee0f981ba83df 0x24a2efc1f30bbd) (w 0x41041a9409383e6 0x64416b41f386aa 0xc9477b8e508ff7 0x278e5a6859a933f)) (q (w 0x16fa504c2a9042d 0x2441fa4a1383c2 0x182c35343f589e2 0x20fc1248840947b) (w 0x1b144084a4b908e 0x19e454182f2949b 0x1b14154900c94a7 0x1aa65e086a894ab)))) (q (q (q (w 0x1e8638181910f41 0x278a52cc26103d9 0x2e540084a618ba6 0x25b40cd80df01fa) (w 0x2dfc1b888251cd6 0x209416989968023 0x19f450940df86e2 0x397c0198e669427)) (q (w 0x6644dd8f711c06 0x784178403380d6 0x7f45be8f0e94c7 0xf2c7ac4a6f8402) (w 0x429425486770a92 0xaa41b243cb89ce 0x3d4077904694fb 0x2c0c5ac4a839a4a))) (q (q (w 0xaec12a8930951b 0x4122498c2e705d6 0x3b243e14a8f926a 0xe8c60384b50946) (w 0x1d7c49844b59ae6 0x84a498c6830d4e 0x2a7614f81a98352 0x1f52551c01f0fa9)) (q (w 0x24410a47d5810a 0x2c9e0448b7095f7 0x85468a81a713c1 0x2dde33f8e0a96b3) (w 0x16da5c5c6f31d3d 0x379467e8ec50cd6 0x170c0f685cc8b6f 0x323430986670b72))))) (q (q (q (q (w 0x6c633581b08b73 0x8a225cc4b90b79 0x2a25cac29f0526 0xfda054c1af071a) (w 0x28d25d4c091089e 0xe3c2cf4a3583c2 0xe406845f18be2 0x2d1c35d403981aa)) (q (w 0x132c54440d58d7a 0x1ac07a89fd18c6 0x1dfa265c7810ed6 0x126c1cc865d0b02) (w 0x130439e8421004a 0x22d418b831d02ce 0x280446a84270bfe 0x1a0c27a8fab0a4a))) (q (q (w 0xad4007880f100a 0x2d1e0428da08843 0x24925efc1190285 0x3eac75581490042) (w 0x203a5f3c4f50316 0x1ac1964bed9986 0x1a0c2d284fd099e 0x3d426581a0865b)) (q (w 0x2fb46dc82b71cbe 0x3c5948683138e 0x1f8c19684010e5a 0x14e4401843b0c5a) (w 0xcb644686831266 0x40c17b866f1129 0x132e33e81e11232 0x22560a480790019)))) (q (q (q (w 0x202248cc3931001 0x20145f38bed9966 0x10845f64bfd9232 0x18b43ff839311b2) (w 0x3c1968bfd065a 0x108600b81a0865b 0x309a5fec1af0421 0x69c1074c1f82fa)) (q (w 0x30ae2f19066984f 0xbc22a8c0790aa1 0x3d52618c1df024a 0x19fc2548c591942) (w 0xc7e18f8e86986b 0x18942208a651eb5 0x19ec5c385c70afe 0x34ac64244418772))) (q (q (w 0x302429089128c4b 0x582489d0a10c4a 0x240e18b83211206 0x7ba532c3211f99) (w 0xb2481788ef068a 0x24403d800d19ba 0x1ee0908145010e 0x4840b489290199)) (q (w 0x19b418784dc9883 0x19dc6b283b90ce2 0x302447f430f8242 0x54407648ff8ad2) (w 0x54666681fe81db 0x7ba622c31705bd 0xe3c26341ef9b5e 0x48461a438f8a52)))))))))) (q (q (q (w 0x644136820e986b 0x316e0428144989b 0x317608e81df19f9 0x17242bf81af1355) (w 0x173c1dc8fc2835f 0x6e619f81b898c7 0x1302634c395139d 0x1c2a84c6f9b86)) (q (w 0x8a41638b588aa3 0x85414d8291037a 0x6f62e781e1042e 0x4846b281e11215) (w 0x243c5d68e9696b3 0x2eb666e8440921f 0x3a3263bc3951521 0x38fc5f54c7984aa))) (q (q (w 0x11147244c7b8392 0x324e0d582de990b 0x316264bc4b111a1 0x844e74c59807e) (w 0x316601d8c589933 0xb6a64ec1e10fa9 0x32e624c82c5169a 0x852660c0850291)) (q (w 0x85a56cc21915b2 0xef617882f7077a 0xb1c17881d90451 0x862662c7c911f6) (w 0x2d346814ccd853e 0x7842e6821699a3 0x3d8c12a894c99a7 0xcdb84e6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,127008962437172),(2,220453289377796),(7,712789),(8,30528955996465790305247256),(14,100609676443681),(19,990910679572586548),(23,47832446869511),(25,250085952787394315655435141124),(26,18611443501404090506708285361907638296),(28,7674638256168252833927),(33,68010268689595097966780576),(34,42374010715946587046437488984683856004),(38,51683154108442),(40,144128933447737351),(42,508946894765039623),(47,454889953395154949),(54,1260140483612428787654827304947730550752354308),(55,653661659850430338636724617220),(58,79723788034088),(60,84121834545192),(61,9408812373322373718169),(62,110510113611816),(64,79723788017704),(65,7969916788280344584325),(66,84121834528808),(68,110510113595432),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,7379382251952721133609),(74,132506520821961),(75,1080987069898621072),(76,628947897750361596845895303334),(81,123708816752773),(83,240186664709563568393329623044),(84,72544109497562776428650536),(86,8412152194057900466201),(87,123155503390753),(88,9408708775686329204896),(91,752686888506613150203798364169),(94,5704917069),(95,3689691127350883926025),(96,88255274414892394825711620),(97,884787),(98,9408947465916823994534),(99,8265109719557211693089),(102,123154966519841),(106,77380661402826375878394028),(111,55531042054197),(112,155037179535383),(114,14362337377),(115,69823915677937673894011027),(116,67077122334797),(117,12953264180),(118,115461271502995),(137,67075779764269),(139,33853944789827131569438764),(149,77077507516122547593936948),(156,7859002109165579575348),(168,65287897906426772071981094),(175,8523751505),(181,79169199546393),(187,391853303446970375),(188,499956188252135446),(199,14227513369),(210,95118829191208),(211,95118829854760),(212,70126146939162904421793832),(213,90718635196456),(214,4888650045273899197649841059971124),(215,1040457422299242536),(216,138000320208948),(217,125905692565556),(218,8449626707038510841989),(219,125905155432500),(220,9408807857626910064692),(221,1026915284114505769),(222,571997214338024133840117080104),(230,19345063864337629121290247),(231,31132976062808249782820889),(232,8892402627247341117606),(233,1026904284635766837),(235,117657945415704),(236,100617059360808),(237,96218475716648),(238,127005338427432),(239,100616522227752),(240,127005875298344),(241,127004801294376),(242,15436079217),(244,4990069519723467428909853051076740),(246,819750800901324841),(247,69521425955105633276846121),(249,292764214496534550),(251,1753300),(257,9076766458802043297844),(258,77077544414117043620905126),(259,508963388178087996),(260,38084742391582369354686496),(261,16845865012),(262,1080973871396167761),(263,792724804889280552),(264,1044931881714614312),(265,8560081975006121230376),(266,1044926384022028328),(267,1044931881714384936),(268,1044931881580167208),(269,4685981958110337048617),(271,69826572197948),(272,220455974060076),(280,35737685041184),(282,1153054008711504025),(286,9408947495056700874935),(291,8560320698772660527156),(292,125908377215129),(297,30239925592079),(299,4685968420920961056782),(301,12819341489),(302,62871743399174749788635270),(303,779210706599944244),(306,123709488177236),(308,1080969473349263401),(309,16040190086),(315,980482665629869768148489871384),(317,1783457341564592145),(319,35737148006417),(328,106114751782952),(329,132503030849576),(331,8892344059559652221088),(332,132503634845841),(333,106114751766568),(334,97318390079528),(335,132503030833192),(339,106114751537192),(340,132504104607784),(341,132503030603816),(343,1040449723703918632),(344,2029371555881054167044),(351,10201243701),(352,12282388532),(353,12550823988),(354,12013690932),(357,1085494519158989007),(358,15089828494601804316697),(363,103366039732276),(364,12617924660),(365,11946721332),(366,103365100068916),(367,12617809972),(374,8191322751510859112615),(375,132506520821832),(376,104465886920854),(380,140202699579596),(381,14647075122632445861906),(382,8523726907),(383,3691421703),(385,7248289851),(388,66498188960755343365898293),(389,16845750324),(391,631419243471588509309004464281),(392,1107991073731559476),(393,9445881518899099820187),(394,15301746740),(399,62126769479725),(404,125908376821832),(406,900789752046477365),(407,106115557072948),(408,12953559092),(410,12684992564),(411,3136207730449156767750),(412,140750441865361),(413,140200686117036),(414,7121222419309793476741),(420,76774538042836054099280019),(428,141304358903872),(429,508963389251969103),(437,436895898267099206),(439,38387490413867435091746860),(443,10133889077),(444,6715299443305320292406),(445,62128917127173),(446,38387527293850282663419974),(447,279804675603037503711330385952),(451,1144039663906390076),(455,125908578640077),(456,981903480318443653),(457,8523358261),(459,69218825511269061469970484),(468,69825901289551),(472,138851988951687378464763212895256414945320),(477,8449622213886123122823),(478,609136623778200762978118205480),(481,959377231817392261),(483,123709353959571),(485,5172583969359257645680422563233926),(486,117659958190103),(488,1157565304919687264),(493,6612318096553315727870111797805062),(497,8523472967),(498,990909030104375495),(503,574473397201542205999301558324),(505,8892344075504248758432),(506,70125630542932577147363368),(510,33853612707891511942283268),(511,10805780496),(512,224306412503116),(513,1148550411231813822),(521,572010484829167641),(523,1031427680707649588),(524,508963388110790697),(525,8855513638850856026253),(528,1315106069726691365),(530,15906668685),(531,572024226576769071),(533,3726625152293264719880),(538,72846340893926240267346056),(540,97927160843884165281136689),(541,572019280922140745),(544,628946084029577262529404018834),(545,77380144799407922602320025),(550,801730899330236468),(551,132506789158952),(559,15052948532648913477649),(566,101553901355192311743774736),(567,2056300),(568,8560302678328783478967),(570,959379433189539985),(572,12952436760),(574,123709689569481),(575,2878034382059611734060),(576,1040449723704950919),(578,9445881515601102069975),(584,594278926820349147665411408005),(586,8855446084306689687696),(587,1071984270166769830),(588,1026939476592099475),(590,9408924968811891384480),(592,2089330851418863430236513182613508),(595,14757823148216879308818),(598,9408924972111030395086),(601,120408805392531),(602,20937612818534210665140840690178269188),(604,3800484189481346703401),(609,138003206545604),(613,8523219990610918957096),(614,2576135916889377861236767328682028),(616,8302034750498168823961),(620,77380144857962414540718253),(622,999917878962077846),(625,950360136958001204),(638,549501282114150408),(639,9445818456959444811921),(644,88520954617953),(648,9445746392767196111008),(649,121508518387858),(650,628947897159993720095716720790),(652,7933032307332046069895),(653,9408852908469007302810),(657,123709353992393),(661,8523364146484884848772),(670,3542202753600629358668),(672,77078097884011393944436902),(680,65289927318514504312086568),(681,69826572312624),(690,391859350760849433),(691,9408875425917187055816),(692,9408879927867479810249),(693,14430150752),(694,77078097884011393877467287),(699,9445881507354093748369),(702,213861857525859),(706,56631425687559),(708,4132453518065711636533),(709,69826572197941),(712,59380405968901),(713,47284704698421),(714,8597155632980245938341),(718,882795697186939013),(722,69824156344390),(723,11945877556),(728,56629546852399),(730,1148541614467752086),(731,5172586444332641761656360746033302),(732,42540468488705584741314479171149611142),(734,463926291520200745),(736,56628540252201),(740,128108608659496),(742,132506789404712),(743,128108608430120),(745,132506789388328),(746,128108474212392),(747,9445881507353758081184),(749,1049465172316979241),(750,125350030417972),(751,1080992018976014377),(754,53331616145476),(759,69214582224133924768358440),(760,8892375604549931081892),(763,4685932415214894374937),(784,8560329705974398378119),(785,9408852905719288570009),(786,972894631326457989),(788,1148541613930717359),(789,2576143351179480430227712962314284),(796,4169450593401734242312),(800,1044961020786016316),(801,636374026570292702559656329352),(807,69825900978223),(809,2292127712169979114290333222248472),(812,495452587550908438),(815,1035947224730230935),(816,8523669551),(818,1148550409084174511),(825,999917328065290387),(840,9076816018191838306482),(841,7121222419309793493125),(846,864774697043623989),(849,21103786592985056144139077716493352964),(852,1824027676261490764),(854,8892235973167118614568),(856,9408852905719489896601),(857,9076883578784258318534),(860,8254824493),(862,1153061708313116862),(863,279800746040667381413043314724),(864,9076667379610039926836),(873,213856219611140),(874,4827785482278566801817606686490711),(875,216055242866692),(876,218254266122244),(877,55531041988661),(878,213858904293420),(879,222652312633348),(880,33853944789827131770781740),(881,224853684854790),(882,959351393092788276),(883,7584129076),(884,8191291231262276173935),(885,3252489),(886,69521425950597087592112275),(887,3350793),(888,33854018585804027250196524),(889,391858250309730311),(890,53331683188761),(891,378315564046663684),(892,56631627227183),(893,3252501),(894,2988701341749629755430),(895,972888032712851609),(896,3350805),(897,4026966052),(899,3252503),(900,118210990178457),(901,60818793184685435253243097935101100078),(902,3350807),(903,216060074876946),(906,3318043),(907,3350811),(911,3318049),(912,932347388990988431),(914,9408924968811555643564),(915,3252517),(916,1548379),(917,77077507516136843392909465),(918,3350821),(919,8449626711987856973876),(921,1480759518735630159382039777918980),(922,59380406591561),(923,224855832338438),(924,216057927548972),(925,14646976032994075500562),(926,217707194990636),(927,74357129228998971589320742),(928,222105241501740),(929,224854020571180),(932,2271751207637107473949635981131780),(934,59380540940324),(935,213861052039244),(936,6778658893),(937,1085491218207924384),(938,216060075294796),(939,14905478150204336472081),(940,34154552719551230071848964),(941,69822218027972258880102425),(943,67076987822125),(944,1144049557564473396),(945,74357830281905344559308966),(946,1040435979809554582),(948,463924644199129120),(949,3252549),(950,15100813376),(952,53331213426705),(953,463918595274096659),(954,3252551),(955,77077913330979720786182196),(956,9408924972660920164535),(958,222657145061452),(959,218259904036963),(960,217709342736460),(961,224307217989731),(962,216060880781411),(963,463918595274367017),(964,9445818460806795624557),(965,745532),(966,77078097884011393944461478),(967,4362559520),(968,3318097),(969,1031427681042202664),(970,1819489987478298665),(971,77077913376038258994585776),(972,38084963779533401053650969),(974,26391030718471),(975,8523210791),(976,1031448572635611189),(977,53881573171255),(978,3285359),(979,508962287793905705),(980,454900949786730537),(981,1148541615004664012),(982,8892371098750474723463),(985,9076770979995400216723),(986,72543814182997471216967728),(987,8892371100951109099721),(989,20937612838337926415639070233078210578),(990,1031448024156119173),(991,8523364150336397279385),(994,140202833862860),(995,77077913371533560258298049),(996,1148518522240204950),(1002,64986515060298955814387752),(1008,11007057972),(1010,1148548762098712766),(1021,103366038814757),(1022,9445881521099196784812),(1033,118478530806414892184436742),(1034,1148518514588811287),(1035,18611220419660878860834362446597111824),(1036,9408852905719422787737),(1037,62129185497141),(1038,8191327264456335106100),(1039,1013427024415604872),(1040,11945910333),(1041,869299194305052817),(1042,55531042054180),(1043,594283158466672309414565298359),(1044,7584129092),(1045,31133455808768451700531209),(1090,463922444504809545),(1091,11610923060),(1092,1107989974219931700),(1093,77077913376038259464462529),(1094,1040478),(1095,11678285876),(1096,609138438975003871652071530521),(1097,7248453700),(1098,7969714099905344077864),(1099,1751930493294796804),(1100,77077913376038250873282585),(1101,1031386441974095889),(1102,463909248217432086),(1103,463922444504735766),(1104,30239925592105),(1105,1040437629076996246),(1106,1071984270166614182),(1107,69827176570983),(1108,1153061708313116883),(1109,990911775527551116),(1110,62126769430560),(1111,51682885427222),(1112,3691421718),(1113,9408839395470833500310),(1114,1040444),(1115,118211795820677),(1116,60480052568134),(1117,508967237810921513),(1118,106113677860960),(1119,66801010715975157009154181),(1120,977365238222061640),(1121,9408924972110761762992),(1122,8006751703236677795904),(1123,9076694405056833142919),(1124,1040457422434017446),(1125,125357748953229),(1126,69823436044574059461533828),(1127,8523726942),(1128,968384434159108228),(1129,4685981962510329921594),(1130,1040494),(1131,16108069005),(1132,10805780544),(1133,16577429556),(1134,3172948079714691497988),(1135,77380144857964063605923872),(1136,1013427027905683609),(1137,819738700769837109),(1138,3320765255823988736044),(1139,29319956398883712532529156),(1140,12617670708),(1141,1819513626642726956),(1142,120960709206169),(1143,1148522370866495638),(1144,508962288129548305),(1145,8560262140434176327816),(1146,105015844151461),(1147,118761551667401),(1148,100617327526020),(1149,140200551833772),(1150,1026904285508378648),(1151,631419546256450246475001675912),(1152,56631627382820),(1153,8117261030893900242997),(1154,10805780576),(1155,1013428673683046536),(1156,8523620443),(1157,116010759012502),(1158,633902378027517761154866208951),(1159,7969961796234306789479),(1160,69823768099481484590227666),(1161,9408825884671951413449),(1162,1044961013336121397),(1163,631419546256495281921452195974),(1164,12885942325),(1165,118760209064072),(1166,968358042658717828),(1167,118207768879236),(1168,968374536339898420),(1169,508963389318815791),(1170,100615582834820),(1171,9408807852128613900340),(1172,7933005263191407771793),(1173,508942496047505425),(1174,77380661294733387281997996),(1175,70126147164355522254413862),(1176,38387527302859678928003094),(1177,69827176570927),(1178,463926289104052231),(1179,4169256924872855199766),(1180,8855482116403384385732),(1181,32989040255012),(1182,178676679950412),(1183,62129185456164),(1184,572010484829143110),(1185,3691421734),(1186,990911778010693765),(1187,70126147164360480325681288),(1188,62129185660996),(1189,77077544414123640489361580),(1190,454892702644117542),(1191,4169455102501000265774),(1192,1040492),(1193,1153054008711504032),(1194,8412616123095850721344),(1195,1080989267109191734),(1196,62128917127200),(1197,9445746397715669565593),(1198,9445818464106941382829),(1199,9408924972660719100111),(1200,140204578291884),(1201,9408879932815282159817),(1202,4685909891719534927897),(1203,67077793128493),(1204,97311141625888),(1205,83015275585544),(1206,55531042127945),(1207,1941626),(1208,2056381),(1209,1080989268317151304),(1210,3579060193706555678737),(1211,328801260268757017),(1212,8412616117598292582454),(1213,8187912261),(1214,7248289845),(1215,103366375276596),(1216,1148550411634614491),(1217,4169401049959085973511),(1218,4169401049959085973529),(1219,8892344075504651468993),(1220,131407545245776),(1221,508960089106333764),(1222,60480052191270),(1223,279805279438555332391464910852),(1224,106115557081140),(1225,12685000756),(1226,679996),(1227,5704810556),(1228,11946795060),(1229,125357748035636),(1230,972861642219077777),(1231,571986292754423816),(1232,14966595681),(1233,13221142610),(1234,328793011515498503),(1235,30240126844950),(1236,77077839584536922911359158),(1237,8560320698775009263749),(1238,47833453879318),(1239,8188207205),(1240,454892702174330888),(1241,69520614221783755847368849),(1242,491571),(1243,8892267487368991350926),(1244,572010484225024017),(1245,3726571094801937383449),(1246,1842007985279541280),(1247,77078282337941882249027756),(1248,936832844864536709),(1249,72846562295392469364818062),(1250,999917329071923353),(1251,67077793030189),(1252,4649007398023202455628),(1253,72846488364282292471103628),(1254,436884902009708561),(1255,118761685950660),(1256,9445818464106941358256),(1257,13825794191),(1258,328789163828887577),(1259,77077913200374231879483552),(1260,495452589698629654),(1261,9445881489759759761553),(1262,9445881489757880590388),(1263,4685981958111276490793),(1264,106115691372716),(1265,8560320698773867495464),(1266,77077581330118790929023142),(1267,33854018585813373099032620),(1268,8523409190731657134287),(1269,1153045212618539182),(1270,1040455223679312073),(1271,972895730301067411),(1272,62129655373872),(1273,9408965501208202059959),(1274,12953559214),(1275,1031448570488528965),(1276,8523395679932774531204),(1277,1153045212618424494),(1278,302088200883787143912926838834),(1279,508962288934920244),(1280,69822679785517),(1281,38387490413869084560539692),(1282,463922444504735782),(1283,70126147164364874680680500),(1284,8892375584755567099944),(1285,70126220901798828529885329),(1286,1148550409083945012),(1287,1153027619761291424),(1288,67627347927110),(1289,8560329705973257527336),(1290,77380661380305078804144288),(1291,77380144799408473029337248),(1292,9445746396066469306528),(1293,77077507326918578766512161),(1294,972888031169290373),(1295,67077793423420),(1296,9076870067985173766183),(1297,391843407506776071),(1298,314473646348514927917832454188),(1299,3209994707843976339481),(1300,508946894630887441),(1301,378322711275036678),(1302,9445818439364641030196),(1303,1148544910854865071),(1304,463926292795432998),(1305,3099300731502251409431),(1306,9408879915220948369448),(1307,15089819498398605377561),(1308,378332608825958424),(1309,76775645023141755612676297),(1310,69827176489007),(1311,463918595878494230),(1312,9076843046387410083975),(1313,1826943),(1314,124807187562548),(1315,15235055668),(1316,9408852906269715513494),(1317,7084238830028674629696),(1318,141303418986622),(1319,328798508603850769),(1320,508966136420106257),(1321,9445881514498905792678),(1322,1148550409083887656),(1323,9408924967160811806772),(1324,860287595594170409),(1325,117661972824128),(1326,125906027847732),(1327,1108016912255041711),(1328,8892362092100639424552),(1329,1040435979809374248),(1330,55529699713065),(1331,1148541614467260563),(1332,117659959222405),(1333,1080943079768596521),(1334,9408852906269715611783),(1335,277329096538314923719679672328),(1336,990895283188793477),(1337,56631627399206),(1338,72845824385085578860331144),(1339,9408947495607329104049),(1340,8855473062466562695209),(1341,32946549349750620708782124),(1342,9445818439365110792232),(1343,8855337954475728314409),(1344,1044962114592628775),(1345,26296534892063838561370137),(1346,628941550225671781946043662496),(1347,972894626695389236),(1348,97926681115942210632744964),(1349,77380661402831873436532908),(1350,314473646348316744244521140240),(1351,31133566390131160221106180),(1352,118211795779737),(1353,250093509938992619872183500836),(1354,14647106647829904506884),(1355,34155881069802362142638084),(1356,62126769250321),(1357,824242854582960260),(1358,72846340952451042572828712),(1359,9408924968811891458255),(1360,117112149426308),(1361,7932924201697455186054),(1362,508929300297359377),(1363,454896551270432809),(1364,9445881489758954578080),(1365,508962287257034793),(1366,9076694401208206639236),(1367,463924642386616327),(1368,77077913371529712034717846),(1369,508960089106292761),(1370,7047444454062500708488),(1371,27203930345656096844718084),(1372,314466089602835076863066824728),(1373,7248584740),(1374,3136320334185749331972),(1375,508960089106317320),(1376,62128917159968),(1377,55531042054196),(1378,31131979875570177766735876),(1379,4990027426739226818096376073879702),(1380,12953354292),(1381,106115355779217),(1382,1787959290313760772),(1383,4685981958111746252841),(1384,27203967239142594794635270),(1385,1837530776884428881),(1386,495452590638030889),(1387,59380540940356),(1388,70126183859667699789512744),(1389,9408839394920943370390),(1390,387356300889464856),(1391,38386863166017186210103340),(1392,6107603012),(1393,30239925477401),(1394,3136297815087564136454),(1395,15089819488501457166344),(1396,572010484828921881),(1397,9408947495606255362220),(1398,8449577165794013380660),(1399,5838921747),(1400,3691192339),(1401,5167947836),(1402,69825498669088),(1403,65289632116567778698338437),(1404,106115690905654),(1405,8560194564996805632040),(1406,463918595274366998),(1407,105559626096665),(1408,454903699236659205),(1409,69827176046639),(1410,12617965620),(1411,14966317178),(1412,2474731300440585523099456342704172),(1413,9408812373322977894601),(1414,53330676416537),(1415,572017632728244265),(1416,1080994217462300832),(1417,12953329760),(1418,25389656068923175989297158),(1419,158883322904620),(1420,12953509940),(1421,12953329680),(1422,105560699969577),(1423,2140070039669958844441),(1424,328785314934104086),(1425,62129185767492),(1426,1837530777152921681),(1427,7933005275835657166888),(1428,8523751525),(1429,77380144799408472895103136),(1430,2361457992901419450412),(1431,486423947618140204),(1432,3800358072196287201305),(1433,68916889244808477935108256),(1434,14905216937577322717223),(1435,72543814187520866819375264),(1436,7584129060),(1437,463926292258414633),(1438,8523595835),(1439,401453),(1440,15235252276),(1441,483381),(1442,8523364153085175996551),(1443,8301994206003068969000),(1444,9408965508355497582782),(1445,77078245444448236198174892),(1446,125905154768936),(1447,9408924972109419585729),(1448,33853243727977340482420752),(1449,30239120171033),(1450,90712461066248),(1451,69822679752751),(1452,8523364146486898270248),(1453,33852284393686771224117264),(1454,59380406231045),(1455,9408852905719624155286),(1456,1040453574143418569),(1457,981902929958609095),(1458,3959873574),(1459,378330957209452548),(1460,9076798001594171465878),(1461,772461571086615318675390454077177970619084348372059209732),(1462,14160666692),(1463,56629546901545),(1464,118209782145156),(1465,7969898751338826875026),(1466,999917878961684551),(1467,968374537145335961),(1468,31133160660864922755940356),(1469,9408924972110560370878),(1470,6778396717),(1471,6778691661),(1472,532539),(1473,688378080897443154994013593618),(1474,1148541615004565708),(1475,1071983720276877513),(1476,9408924972110828986569),(1477,2069021205924277774537687931355140),(1478,120960709206212),(1479,1085491219885859022),(1480,360328107062009881),(1481,572024229395554336),(1482,132503634845736),(1483,7584129084),(1484,436896997912944648),(1485,378330957544996868),(1486,108312969494662),(1487,247720521641435143),(1488,2751774725),(1489,77078245412924138787963070),(1490,1040449725718405270),(1491,70126220946838673564442760),(1492,72845750562080487002808360),(1493,77077913200375332196450464),(1494,628946084029577262529404018841),(1495,132506252427473),(1496,972895723387936791),(1497,8412688192243150422148),(1498,463893304023654407),(1499,609133602681357536392912240786),(1500,69827176439887),(1501,1085497268072390852),(1502,109414628007944),(1503,45633423810585),(1504,1824027674583752780),(1505,1783495277937418316),(1506,8560329690577946796126),(1507,62129185620016),(1508,631424986976031819071848169606),(1509,53331481591825),(1510,436900845800923153),(1511,16845668404),(1512,9076798001593969721415),(1513,571990141984759834),(1514,70126220933327874010046517),(1515,12684271684),(1516,9445602248436759298064),(1517,884827),(1518,35737148137504),(1519,972878135564640403),(1520,72846304000439192561197189),(1521,1035858154086539272),(1522,463901001410486308),(1523,1013427027100229785),(1524,10133889062),(1525,8191327264450965594153),(1526,15033426007),(1527,11946803252),(1528,30830781623002576042795014),(1529,436892599463739424),(1530,292764215503224854),(1531,463926291318824992),(1532,463924644064911433),(1533,55531914502217),(1534,8560320671284064198696),(1535,7121298999746925633681),(1536,869289846576922764),(1537,2089231806845254059076751080964100),(1538,56631426162767),(1539,2555860939762476901350322098241609),(1540,1148538315999994054),(1541,436889300727111688),(1542,77078097798420452780507174),(1543,67077457584181),(1544,1076486768202145926),(1545,1013431426489106636),(1546,123709353959557),(1547,33853944789819433645621292),(1548,495452589698260999),(1549,436900845800595473),(1550,9445746393866841956512),(1551,972895729965523097),(1552,1148538315999994006),(1553,508962287794004021),(1554,508962288934920252),(1555,6494033127949890265128),(1556,1148550411634352305),(1557,62129185398825),(1558,4990042282926429514364092131991689),(1559,463909248217456662),(1560,968378385771323432),(1561,508960090515644448),(1562,569517707998593444808683348121),(1563,508966138030718993),(1564,62128916733969),(1565,69521167687169556727668870),(1566,972878135564640401),(1567,9445881489759759859872),(1568,67707778903695069574340641),(1569,463918595744276548),(1570,11006353460),(1571,436889300593090577),(1572,2662693),(1573,38387933077173461364097068),(1574,747672308222853157),(1575,571986635831251618216702820497),(1576,8892375604550803234868),(1577,62128917299273),(1578,1085497268072390820),(1579,116004785676310),(1580,9076770979996406718599),(1581,972861642218971176),(1582,9408708772935536533544),(1583,572019281391935567),(1584,1842020078028251140),(1585,571993588077164205907767263272),(1586,1153027620096917649),(1587,9445881505702342967468),(1588,1031443076353794181),(1589,1031448024424554697),(1590,15101255893),(1591,76775054691295452928295118),(1592,1076464776828543126),(1593,53332421566496),(1594,4362444832),(1595,1031442526463271045),(1596,33551454891329966674599942),(1597,7969961783588311982121),(1598,108314512900148),(1599,8117526774614506651700),(1600,123709756711065),(1601,77380144799411771899830473),(1602,1035950523265114279),(1603,68010268689594547875405984),(1604,9076883578784056991945),(1605,9408884439714182586569),(1606,9445881521099398504670),(1607,1085491219885859020),(1608,9445881510652964102334),(1609,103363018915880),(1610,8523368657784918974599),(1611,968389931851899012),(1612,972895731307323525),(1613,1085494517682479270),(1614,69823399006939383589814312),(1615,574468863618817452035002777672),(1616,9076770979996205965462),(1617,118761551708365),(1618,9408879927867479834831),(1619,53330676359185),(1620,2843685336058022055627456749924779373289062534),(1621,1031448024223228109),(1622,9076798002144061571207),(1623,574474001627545014367587459225),(1624,436889297707253777),(1625,8523620439),(1626,9445818456959444689056),(1627,8560329651539981819929),(1628,7969952816524184420392),(1629,8117549289861649940625),(1630,1130525566757953671),(1631,8302034751047589240992),(1632,972865490710994984),(1633,8523751527),(1634,1148518521837371432),(1635,1031448024491663561),(1636,120960776315027),(1637,8560320698774203703348),(1638,8892375573760316604456),(1639,972865490710093833),(1640,125906362728488),(1641,8892371075659052679208),(1642,131957301805245),(1643,9076798003793396162695),(1644,508967236401635369),(1645,508962286787223593),(1646,1040449724912705683),(1647,8892253978219376681096),(1649,574474001996506921287833665669),(1650,70126220906302428560302216),(1652,77380661380308926557970608),(1653,4990042282019735149658621567631494),(1656,62128917061649),(1657,72846340934460285912645768),(1658,968384431541919879),(1661,91816133935174),(1662,1148524020133838998),(1663,1085498917339742412),(1664,139653010940109),(1665,12282265652),(1666,30829748465705265861550086),(1668,8781695141205171814550),(1669,4362510368),(1670,8560329707621518287023),(1672,1144046262788145329),(1674,1040435979809603750),(1675,8781695141206782714022),(1676,67625804152854),(1678,100061396803607),(1679,34155954870293305093595161),(1680,79171347292193),(1682,391835709717291015),(1683,51682885427225),(1685,14832804046),(1686,8187715629),(1687,959377232287178888),(1688,574472188349523076264823423111),(1689,8302034750497363517593),(1690,55531042086985),(1691,3557179437),(1692,131957436235919),(1694,9408884439714383716527),(1695,495452588557656105),(1696,72846562344937562689806512),(1698,1837530776884404256),(1700,508936997214273540),(1701,125908511531209),(1702,77077913344508114606137545),(1703,631423777755100336306609701014),(1704,34156250045217882449068076),(1706,29140413947945),(1707,255041945181172799619350069264),(1709,8855482116403384426692),(1710,8523395679932774555780),(1711,122608030015634),(1712,62127776063527),(1713,436884902009765913),(1714,8523364151435908800665),(1715,9408924968811555397777),(1716,9445881518899099844731),(1717,123709555384530),(1718,62127776047145),(1719,463901001746030614),(1720,47833453633555),(1721,463918595274121235),(1722,33539064520742),(1723,56628540219439),(1724,554003234219024457),(1725,495452590638293065),(1727,4169450601101000327247),(1728,328789163828887559),(1729,51682885181459),(1730,1085491219550249153),(1731,3136207726600731697158),(1732,1148538315932745878),(1735,9224371956932157210771),(1736,125906363392052),(1737,247613700408777254503784169476),(1738,47832447107091),(1739,67075914219597),(1740,13503584176538181550119),(1742,968391028141875336),(1743,972895727750684819),(1745,9408965508355497320620),(1748,1080917243191697440),(1749,8187813933),(1750,10256777044790389964818),(1751,999917878961823879),(1753,572019281995980887),(1754,69826370789398),(1755,34156176055558711644823556),(1756,38386900045993434027507756),(1757,123709689569425),(1758,124809335447748),(1759,1080990362929848399),(1760,132506252222647),(1761,1144037465621504206),(1762,463924642588205063),(1763,7896107245602079424544),(1765,436896997912944672),(1767,21761550277852453192908804),(1768,17531416839961858464342022),(1769,508967237542551600),(1770,436896997912944708),(1771,222855504012178968679329153063),(1772,9445818439365111021713),(1773,56628540252207),(1774,999917878961954963),(1775,5172623587974540044265836049186988),(1777,8191327264454791602311),(1780,631421661064923781390836826246),(1781,61026586763311),(1782,2069028632356399463574783756935207),(1783,234200376306352132),(1784,1783478785128718412),(1785,13503521126143398363185),(1786,38085258954455229361668140),(1789,990909029500002437),(1790,47832447229977),(1791,963883583378350217),(1792,1148550411634647206),(1793,454892702644117512),(1794,9076870068535266394247),(1795,30830929165428868883472390),(1796,3800484190580187258921),(1798,463901001410486280),(1799,1004423677880828044),(1800,15053047622286076117036),(1801,77379554490087315307290784),(1802,124807321936022),(1804,463918594066161671),(1805,549493036447866899),(1807,8560329672983143260247),(1808,7969961814378463568008),(1809,8523409190181364228249),(1810,47833453879321),(1811,572013783363805225),(1812,968378385771577497),(1813,1315079681447624741),(1814,55531914371117),(1816,15053007084392475664460),(1817,31131795439656287464644612),(1818,27203967239144243995353134),(1819,25993934493259411985842180),(1820,1736791),(1821,1148550411231912081),(1822,2048766024654777453000669905854468),(1824,56628540153878),(1825,328789163828871193),(1827,311994743623349224523654709292),(1828,1035941177416278183),(1829,35737282355232),(1830,2398315446753523138568),(1831,508963389520125993),(1832,8523710524),(1833,67076719624269),(1835,126457260597391),(1836,255033179546553315131432206361),(1838,3320765255823653019654),(1839,3959857188),(1840,14647174208971610841094),(1841,277317913642401565425711497232),(1842,572024229798355023),(1845,55531444805705),(1846,454917444138770437),(1847,1040457422299799716),(1848,62127776047141),(1849,53331481927712),(1851,360328106927792153),(1852,8302034753247350694033),(1853,17531453724441157293981700),(1854,62126769537065),(1856,328798509677707281),(1857,7248240693),(1858,508963389520388169),(1860,7583834157),(1861,53330676457497),(1862,30829748429675369062522886),(1863,8188207181),(1865,1031444175731146949),(1866,15053052131384536809549),(1868,53330676514841),(1869,9445881521099398504638),(1870,67627347927078),(1871,252556090025577527100190015492),(1872,240189082819664412155060797484),(1873,15052980061144839979040),(1874,1787976884513071108),(1875,56630687752199),(1876,292766964819337257),(1877,118760209064086),(1879,218258762801158),(1880,88512363937800),(1881,30226466282644251840389124),(1883,319784162456428548),(1885,508960088569225241),(1886,4649065948117497135180),(1887,37936372719621),(1889,14499388562457818710020),(1890,1148524020133937302),(1891,100061397032985),(1892,123616465476733266517180420),(1894,97926681147474005497282564),(1895,53332421566486),(1896,69825095983126),(1899,454896551404675113),(1900,69824827506767),(1901,29017540436006924584230928),(1902,9445881521098123124919),(1903,15101305038),(1904,9076667379610442629270),(1905,3221561349),(1906,959377234501771400),(1907,217707664752672),(1908,9408924972109151125670),(1909,123705863905296),(1910,3468379745206075965444),(1911,62129655373895),(1912,7248191525),(1914,116011228913830),(1916,72846562326921515114274992),(1917,1148550411634647238),(1918,2576168111189524007851115193942074),(1920,9408695262138332397718),(1921,3800452665382795665449),(1922,508966136890007593),(1923,807160482324201356930176049158),(1924,243207575561093124),(1925,53332153073743),(1926,105565935550637),(1928,436889300727177233),(1929,62128917241935),(1930,30240126918697),(1931,454917443333464069),(1932,463922444773285961),(1933,1035927981531652233),(1934,495452590168531017),(1935,3800421132487614603289),(1936,900799096821628960),(1937,1044961021926613044),(1939,508963389520404559),(1940,62126769381408),(1941,1062975420302393508),(1942,8707903660214080577732),(1944,247722171512832004),(1945,900782054391398432),(1946,117112150016204),(1947,972878135094739076),(1948,819743653135564816),(1949,97926681115946059326627910),(1950,463918595274367001),(1951,1010192925337509784204096380972),(1953,8485894127209840713753),(1954,3800421132488487018521),(1955,1463717709329129476),(1956,132505782591689),(1957,40136872099845),(1958,1085494519158644788),(1959,1080995317645107374),(1960,62129185661001),(1961,9408852905719624179910),(1963,8302034751048126169233),(1964,9076811516241478590662),(1966,216195324652363781),(1967,13429734148748914237484),(1968,56630687965263),(1971,1753173),(1972,4990022472863264430258459691393032),(1975,9076811512392852299977),(1977,77077323021672859131453593),(1978,255033179288258360753170481156),(1979,47832447107097),(1980,9408884439714182652111),(1981,17593863946245),(1982,110511187370000),(1983,1148550411634647175),(1986,999917878962077875),(1987,117661972742198),(1988,3099287214106366590982),(1989,554004883889045550),(1990,572013783632502857),(1991,212949263467218826628199448582),(1992,1744480366323456614227411000934406),(1993,463926289976598566),(1994,11510574386814464906978967168718308914900758790182),(1995,77380661366794279854874822),(1996,4362510384),(2000,495452588758982663),(2002,1035942826683719814),(2003,62128111853641),(2004,4990022472863264961743147158880390),(2005,123709353918617),(2006,9445746396066402181280),(2008,1941631),(2009,34155696606866874814832713),(2010,222656809082886),(2013,62129185398829),(2014,10182994588038433275908),(2015,53332421566544),(2016,508960090314432585),(2018,69823436044574058253271172),(2019,1013427027905290373),(2020,216057591832582),(2021,3210111801432408637444),(2022,55529364168745),(2024,1085494519158907076),(2025,7637744768020833730696),(2026,7637821338010592051336),(2029,4169428067157797052452),(2030,62126769479721),(2031,35737819324452),(2032,1787969185918369801),(2033,4990022472863264430258460295430169),(2035,9445818456958974992544),(2036,8560329707622524969126),(2039,70126220870269782511984775),(2040,125909182619849),(2041,8302034749398523125920),(2042,1035932929870848134),(2043,9076811514592278274198),(2044,14698610901),(2045,15101239449),(2046,77077913376038260135559344),(2047,53332018831392),(2048,572013781216280623),(2049,569519521424225367047592394886),(2050,7674777889197714972805),(2052,9445602264932790157472),(2054,1153061705292841113),(2055,33853944789817235360546820),(2056,7969961830873016877108),(2057,9076798001594171441305),(2058,8191322758109136871577),(2059,77077913371533560258347208),(2060,8523395679382884892825),(2061,9408965510005369061569),(2064,62129320009796),(2066,968384433085481113),(2067,46734747738185),(2069,69825498570825),(2070,9408924967162288283820),(2071,118209782268051),(2073,1031445275242733715),(2074,8523395679932775022742),(2075,1013431426824708302),(2076,72846082639509208333557920),(2077,1031445275377049733),(2078,130307430523052),(2079,990911775527501957),(2082,255042852133814457168388366345),(2083,2398283912758494806020),(2085,1144046262788145343),(2086,139652204838999),(2087,123708816695429),(2088,116561655931021),(2089,9408911456361728368806),(2090,8523571287),(2091,8560329705973458854023),(2092,139652339761278),(2093,123708011634800),(2095,240187571588602907677344235552),(2096,1085493419445952713),(2097,14228324405),(2098,224854490456110),(2099,59380406329385),(2100,8154307659574887465100),(2101,572009935274688588),(2102,118761551708366),(2103,8412152194060115058713),(2104,27203967252656141717848108),(2105,9445746397715736674457),(2107,9408812373322709434566),(2108,2292184664664898370058439830601767),(2109,4169455097550714748936),(2110,77379554490089513793355921),(2111,9445746397715736690841),(2112,123709555384467),(2113,72542264440274665255387161),(2114,69219305198682468769243342),(2115,1044961020786016308),(2116,97927160843884165750923334),(2118,633902378211998715990318383280),(2119,441400596197974035),(2120,11006279731),(2121,69824290562056),(2122,4990062091780815136696132941717512),(2124,77380144830940816575168676),(2125,77380144857964064479494320),(2126,9408947487359112798260),(2127,12550701108),(2128,1148536116775346377),(2129,572019281995685910),(2130,123709488275657),(2131,463918594066292761),(2132,77078245480485829779923105),(2133,1153061708313092311),(2134,70126220951342271513641092),(2137,16577232948),(2139,1824027674583597088),(2140,216195324518277127),(2144,8412688192242478899332),(2145,743149470430699593),(2146,4169324478868675223593),(2147,631419243840446817494164095028),(2148,140204578554060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b1204ec09d0679 0x214613433d8592 0xb244a5800d0536 0x31740f0866f0ce2) (w 0x194c35f4c27946a 0x135421884d28ca7 0x35b46fa863489a7 0x1afe3b5838089ab)) (q (w 0x8142dd85cf1791 0x89c30f866b0cde 0x28d462e81e10446 0x309e19f8675184e) (w 0x31219ec1190679 0x25846d140c58cf2 0x339e5b2879499c3 0x17140df8b550b35))) (q (q (w 0x21ca5aace010afe 0x33b60df81c91c02 0x33be0f085c91fd1 0x5d618d8b1702e9) (w 0x3f821dec3bd0429 0x280c3534b179ae6 0x6742c64a038d06 0x764360419d8bda)) (q (w 0x3622360c32f1322 0x13721f3cc2107ce 0x33de1e48adb0a06 0x30c267cc1a50675) (w 0x77c5044c31867e 0x862683c07d089e 0x76c01e8229034a 0xcbc0d282d6807b)))) (q (q (q (w 0x153c854902d0cd6 0x343e50686770c32 0x294e30d81d914a5 0x344e1af8cf905bd) (w 0x346e275891f1165 0x344f78c851bb9 0x1e4042813d0faa 0x17340ee8762827b)) (q (w 0x1f560e4898c8ec7 0x263603482831c19 0x167a642c47720fd 0x33aa2cfc5d3169a) (w 0x33ae33b854914da 0x10245b186191f2d 0x152464185270a3e 0xf7c7b084b49907))) (q (q (w 0xe8c4158bfb1602 0x25744df482b8af6 0x1022691c6131ffa 0x2772694c4850c46) (w 0xa6c1af49dd831a 0x1a3c30f82291322 0x24b24c8c6bb0d7a 0x35742048493013a)) (q (w 0x206427786b10c46 0x206469444938a92 0x18a418590a88d63 0x3d6467584471c26) (w 0x152433b84a909ce 0x13046518c128617 0x24b633a823c8c53 0x1022609c1851969))))) (q (q (q (q (w 0x1fca395c8190e56 0xe7401f88b9153a 0x36246f4863f0bfa 0x152471d89872156) (w 0x22e647188308c7f 0x1aea311c6230e55 0x176a395c4032192 0x11dc30c864d09b2)) (q (w 0x261e4548b5e89b3 0xbac1ce85fd0206 0x15240e48b6f0faa 0x34ee0c29008953b) (w 0x102201ec03d0421 0x13d40c58b2b1ee6 0x14742a285729a87 0x1e5c4e88c8e8a8b))) (q (q (w 0x184c4c085cd0552 0x170c0238b5e8ae7 0x184c45486750b72 0x16e62a48c8d0cce) (w 0x120c647c5f50c95 0x16e62dc83bf0812 0x3409288c716bd 0x2f7c5a38894918f)) (q (w 0x102244ac4f50316 0x110c2044b47a132 0x110e0c58a171432 0x15d42b8851d08f9) (w 0x144628887c509e6 0x9b4069841b0195 0x106e2fe8d390c76 0x1e428ec0850019)))) (q (q (q (w 0x8fc12282188ae3 0x15d62b8813e848b 0x90c7e989d30195 0x22c14e8219042e) (w 0x25fe0d2897e8f8b 0xb6a50bc1190621 0x4944904a198356 0x17bc41b412583be)) (q (w 0x20bc418883b1ea2 0x256440741df905a 0x17bc2ec49219006 0x5a406687c51006) (w 0x20140908cc51242 0x77e40481df1002 0x1b6c42885ef10d1 0x296c40287c5801e))) (q (q (w 0x223a0efc1df1012 0x24864938203034a 0x249e0ef87ff0cee 0x20140078dc710d9) (w 0x296c7c3801d1012 0x77e83181df124e 0xd4c633831712fd 0x74160855d0a5a)) (q (w 0x21c24bfc801124f 0x214c43a8e8519a2 0x77c4bf885f10e6 0x164a0efc6d10ffe) (w 0x2d7e402897f8992 0x2f7e264812d15b9 0x164a633c1df100a 0x1dc46ab4d39801e)))))) (q (q (q (q (q (w 0x2184431885d08ca 0x296c0968d39109e 0x319e0ef8c671012 0x83c10b8b4d0bb1) (w 0x354e5e786b69a8f 0x202c045841b169a 0x158429681690f9a 0x2b0c33b846518a6)) (q (w 0x201c368880f0ee2 0x319c4028803001e 0x1d62633c8091002 0x2acc3f1475995e2) (w 0x2b941b88e109ab3 0x1bd47398c75085a 0x5bc51b89a50aba 0x77c6338d590fee))) (q (q (w 0x356607b8ecc83bf 0x218a0efc1df1005 0x77c42787ed1566 0x136a0efc80118ce) (w 0x1af43348cbd1822 0x2022608c6770d76 0x22c10c41df83be 0x1f3c2e98b4d0556)) (q (w 0x1b6c41b4c67906e 0x248463345ef8bde 0x24863b88ac30cee 0x13ec045817b0291) (w 0x200c3b889210fae 0x13ee00781df1a16 0x20ba3ebcac318cd 0x1c9c3d845ef8bde)))) (q (q (q (w 0x1c0c4cb8f5f0342 0xc844be86db01f6 0x18b40908cc50456 0x200a0d0c5ef0f8a) (w 0x5c40d08a1b0fae 0x200a0d0c1df09f6 0x34e40d044fb9586 0xb7c1b48bd68343)) (q (w 0x17be2e98b4d210e 0xda42cf47b19016 0x13ec3d8459f8bc2 0x342a0d0c1df0342) (w 0x1ec60d084fb815e 0x2b845ed859f106d 0x3ffc00789c91cd6 0x1f162b0855d085a))) (q (q (w 0x1a843e287930bb9 0x17764018353062e 0x1f160b7801d0fcd 0x15e44f145dd8bba) (w 0x1f5e5f9876906d2 0x2b845ed859f0fe5 0x167e00789c91cd6 0x167c51b8f3f0411)) (q (w 0x31d47ff800f0c5a 0x8262b0855d085a 0x3c407b8a8f201d 0x167e4e48ae117b6) (w 0x10b410488570fd6 0x3ffc63a85610aba 0x1774057800f0c5a 0x6840ef87b10d42))))) (q (q (q (q (w 0xf428e82188343 0x174c447909f0526 0xd4a0efcb4d0fc2 0x6844024209a0ca) (w 0x40c5ba8c0a8343 0x306c65880670a5a 0x20240d088008bbb 0x1ec609089068343)) (q (w 0x13bc0bf8e210ffd 0x502483ca670ae2 0x342c0b4892186ee 0x299c2778571120e) (w 0x1ec2483c1a11ece 0x13bc49047b189de 0x1ec4416817f0ae2 0x241c52d8a670ae2))) (q (q (w 0x5223d8c2bf0342 0x13bc0bf8de30a3a 0x684483c54914ce 0xf246c78fa89243) (w 0x101c202868d095e 0x334440544058cee 0x25f64078c250ffe 0x1c4c1f083730009)) (q (w 0x18cc173814f0266 0x1a1c18182bb060a 0xbea002caf10f16 0xbee6bb873d0742) (w 0xbea1b9c1830f99 0x18c47d042fb88aa 0x11fa002c303000a 0x3a247d3800505f6)))) (q (q (q (w 0xd4413a8af106a6 0x203c3f1897d101a 0x1e4c4ff8878800b 0x1e4c40542fb9072) (w 0xc5c17d8e850ffe 0xb7c2bd90c285f7 0x21fc41d879310f6 0x361a17dc31705f6)) (q (w 0xbaa23fc8ad134a 0x11fc0e7c12f039e 0xbec40683230636 0xd546bb8d8685f7) (w 0xbec407447f934a 0x1ec449087e3000a 0x201440188011ece 0x17d4052824a800b))) (q (q (w 0x1aec0d2868d0812 0x152436184031516 0xc4c1a3424b8cee 0x147c855851b0c36) (w 0x19dc2a486c3095e 0x102423b8ce885f7 0x1b0c2e98b4d2132 0x12be19a824a8627)) (q (w 0x69400e8c4506a5 0x140d087ff0e4a 0x1864325451b8f62 0x24843f145fb8bf6) (w 0xc4c2fd84088c37 0x5ac1368cb5091e 0xbec1a9835102d2 0x19dc2a486c31516))))))) (q (q (q (q (q (q (w 0xa7c78684ae8627 0x6843d880050626 0xc4e30d851b05c2 0x1024257c6192119) (w 0x32d424782ab0bf7 0xaae361816902d6 0xbec155847f1019 0xaae17086770a92)) (q (w 0xaac545829f0495 0x92e33b85490d86 0xaae2048477095d 0xc5c191831b0495) (w 0x684002861b0626 0x3d9c401851b0f62 0x30fa002c801100a 0x4842ba41a18536))) (q (q (w 0x92e3ff817d067a 0x14125897f01d5 0xc4e0c087d88497 0x19dc3608c930371) (w 0x143ff82bf08ff 0x1ca416c44af8496 0xe9c1d08f8515a2 0x4d455f83df073a)) (q (w 0x314c4ac852d01e2 0x20243f1880f08ca 0x140c26485931006 0x92e12584af101a) (w 0x27d2257c00514aa 0x12bc15f451b94a6 0x174c5a68b468aeb 0x1b1415487f31a1e)))) (q (q (q (w 0x2c6c5ec461b8ace 0x15d4561861b0bba 0x12bc28186c50d42 0x202440180050496) (w 0x12be14d833a8497 0x61419881a106cd 0xcec6b441a18d8e 0x15d618b832f0d36)) (q (w 0x1b1c35882bf0341 0x34ea2eec0050496 0xaa436388b9067e 0x17742a4902d0446) (w 0x186e002824b0c46 0x40c0df863f0555 0x1fd460988b11286 0x40b415486c70cee))) (q (q (w 0x186c07c86230a92 0xaae002824b0bba 0x92c15581a10009 0x164028f67100a) (w 0x310c1ef897b2089 0x92e1d1846506b6 0xaae36d8915106d 0x142eec4f100f5)) (q (w 0x1ecc006461b8ffe 0x203c67883fe8c47 0x40c46c81428c7f 0xafc5ef861a8d63) (w 0x1b063618c828c37 0x1c2a30dc61b1009 0x186c7b3470b8f86 0x14fa389c8050c37))))) (q (q (q (q (w 0x11ac79c453f89a6 0x1ec0b488350ac2 0x3203dc4f10e12 0x2a4394c2d7058a) (w 0x364c2ea8b4d0056 0x3c407b8a8f106e 0xd4c3e78317011e 0x15745608c39085a)) (q (w 0x1f9c41a816f0ac2 0x2022054c62d079e 0x1b4403d80a9124e 0x1ee3168713000a) (w 0x21cc41c86d1124d 0x1ee316871300f6 0x2b64054c1ab0019 0x5143d8c11f0236))) (q (q (w 0x167a3d9c09109e2 0x157421680bd18ea 0x1ecc3f3837902de 0x2f600783cf106a) (w 0x24d407b80f1208d 0x17bc3f1880b17ee 0x6946664379803a 0x2f42ee83788b3f)) (q (w 0x14350880f089e 0x2004406807b0e26 0x2f6284870880f7 0xf3c0578b8106fd) (w 0x248c71e4379817a 0xdfe2bd8b230036 0x5bc39388ad1dcd 0x6c19187f5033e)))) (q (q (q (w 0x178c34f837f1292 0x2e0405e83791672 0x1ec38980051012 0x5a418b8968817b) (w 0x24438482df0432 0x21ec3fb85d5169a 0x1f8c17087b286f3 0xff21bcc379089e)) (q (w 0x10b44e48ae10032 0x1bd42ae8fff18ea 0xf3c350837902de 0x325c4594379801e) (w 0x13c43d88c9309ba 0x1dd438545098122 0x15ec5fb8ee70e86 0xd4c18b85090fea))) (q (q (w 0x158463a852d085a 0x2e0400783cf0aba 0xb84407844f0d42 0x13c43d881468a13) (w 0x14240b480af0122 0xde4170880f089e 0x3c4547880c828f 0xde40a3816f01ee)) (q (w 0x1c4c00280bd1012 0x1ee7b3880100f6 0x2f62ab89050e11 0x60c1fb851f190d) (w 0x13b4245808f1cf2 0x2f605e87e2811f 0x1f920a3c5491039 0x175466584710c4e)))))) (q (q (q (q (q (w 0x19dc17981d90a92 0x2f400243798582 0x96c10c40bd80f6 0x2242ea879306f2) (w 0x41c431e425b8356 0x16621bccbdb13e2 0x180c1bc4471948a 0xa2423885e10c6e)) (q (w 0x1f3c18b83230636 0x18b4668808f2106 0x32245cb4d0baa 0x15240928ddd04b6) (w 0x122c41c425b89da 0x96e316854904b6 0xb7c6d18a5f1325 0x122e1608887179e))) (q (q (w 0x35442d590790b59 0x2f6c181869f0646 0x20dc4ab8b7f0af6 0x122a284c62d1072) (w 0x4946ee800d0356 0x152433b825b0a12 0x1784238425b89da 0xc5c18d837908e3)) (q (w 0x1f34495828904fe 0x1754047816b115a 0x2e5c405408f969a 0x178c1bf874c84ff) (w 0x9fc18d880d1016 0x152405e825b011e 0x2004389807b000a 0x23c360880e811f)))) (q (q (q (w 0x52203dc07b000a 0x9142fc408f82fe 0x278c2cc838507da 0x3d9a05ecb4d0baa) (w 0xda4320407b80f6 0x1ec4024245932e 0x13e4048808e80f7 0x8540258ad884b7)) (q (w 0xa2615388228097 0xe144688b0b20ed 0x278c66580bd0ce2 0xcc452288e905ae) (w 0x11c21bfcb4d0baa 0xdfc0024385862e 0xa221bfc07b0c36 0xb7c3ed81a50676))) (q (q (w 0x11e41988c390dce 0x202403d861b101e 0x1ec30d81a106fe 0x27aa0d0c8051ece) (w 0xd960c283650522 0x864108807d03e1 0x33e4154844f0cca 0x2c6436282a906be)) (q (w 0x1ec0d087130662 0x1b439a4005800a 0x3ec232837107c2 0x203c40088031016) (w 0x1ee40485c900db 0x16ec2df83c504d5 0x245440041a193a6 0x2024036800500f6))))) (q (q (q (q (w 0x1b448382be80db 0xc840c8824480db 0x296c00285c91fbe 0x21a203dc06d1f0e) (w 0x21b403d826b9036 0x1ee007806d14b6 0x245c52080490779 0x19d42bf85c91fd2)) (q (w 0x9ac002837f83c2 0x1ec0368a5b10da 0xe34295406d801e 0x78c1dc85cf07ea) (w 0x13c447f407b9192 0x9ae1dc85cf0122 0x1b41f6c0f90fc6 0x2792036cf67000a))) (q (q (w 0x2bec10b823b11f6 0x8ee0f085cf0122 0x1b41fac5cd1229 0x22945bb4471800a) (w 0x25e44cb448b83c2 0x13e424587e289f3 0x184c238832115ba 0x1324002806d0b9a)) (q (w 0x3d22238c80101f2 0x13c4245ccaf1812 0xee430981d10b9a 0x238a284cb890cda) (w 0xf3c31683210b12 0x142430981d103c2 0x1a74002806d08e2 0x1403684710a12)))) (q (q (q (w 0x15c45ca8cd288e3 0x342468a81190686 0x184c2e681e1114a 0xfd427c81d70687) (w 0x75e190800501f2 0x3e40eb800f15b9 0x74a0ebc47100da 0xfd4155823b0db6)) (q (w 0xf3c19085890b9a 0x1b4316800503ae 0x2e3a036c47114b6 0x32343338d231ef2) (w 0x74e4c086c30a92 0x1fac3fb8f510fe5 0x8420ebc5c901f2 0x187c4a5829b034e))) (q (q (w 0x19bc00681d7114a 0x30c48178e291dea 0x1ffc19f81e1146a 0x263a0ebc06d000a) (w 0x75a11dc37b08ca 0x19bc50941d792fe 0xfb40eb42ab946a 0x245a0ebcf67000a)) (q (w 0xcfc17882ab0092 0xaae51a866f03c2 0x1b14855888b0811 0x14b480d43ed8c26) (w 0x178434b855b0d02 0x20243cb864708a2 0xaa436286130b9a 0x75e036800503ae)))))))) (q (q (q (q (q (q (q (w 0x1b1c2b9826b0925 0x28d433589f287eb 0x3e41fa87e288e3 0x1403681d71ece) (w 0x107c66a82de80db 0x17245a685990b36 0x3d4442341d78afe 0xda444943f5907e)) (q (w 0x2d342cc859b0bc2 0x427c11444f98afe 0x15fc7a68b4d0ec6 0x1f4044800c8ae7) (w 0x2b9c05c83548b13 0x118c0b784590802 0x11662e484f88173 0x25b41b885e50761))) (q (q (w 0xc5442c887b1a6a 0x9d44f843b18992 0x67c391874f0dba 0x6c5ed869f1c5a) (w 0x2ce44a485e30b0e 0x118e5c087f316fe 0x23943b58b251ab1 0x31d422b8ee70e86)) (q (w 0x5bc37a88ad1ffe 0x9ac4078b8108c6 0x168422c83b1079e 0x1d72135c06d000a) (w 0x38b471583270e4e 0x26bc2c3869f0d0e 0x211c59c89490bc6 0x14135884b08b2)))) (q (q (q (w 0x266a135c80900da 0x9b458643b188b2 0x27245ed85e10c92 0x15747ff8451085a) (w 0x184c350816f0dea 0x14243f144638b9a 0x200426484630762 0x9ae002826b00da)) (q (w 0x173414981dd042d 0x3d9c13588088527 0xc448883484d7 0x2d3456443b18afe) (w 0x2b0c373885888c7 0x1403681d71016 0x322c20f907689f3 0x2d342cc859b017a))) (q (q (w 0xc541dc85cf0afe 0x1403684f9101e 0x17344e883ec817b 0xc5615486c50c26) (w 0x3d9c002826b017a 0xacc0df82e484d7 0x3c05e880689f3 0x142633a8572817b)) (q (w 0x296c46f816902c5 0x109418683070d86 0x19145ca903d1d36 0x120c4e8895d1a46) (w 0x74c284895f0812 0x184c2e689810d86 0x9ac0368005017a 0xa6c1978d12817b))))) (q (q (q (q (w 0x3d9c2a489910676 0x1b413580bd0d8e 0x1640280050cea 0xc0c72f85e30841) (w 0x8c413a872d0e86 0xc840b78d631a8a 0x7847148c2680db 0xe9402a40bd867e)) (q (w 0x58e57786d880ab 0x8c67398df11865 0x3352135c6fb1f79 0x31c46d14307883e) (w 0xbb2210c223068a 0xbc44778b491e9e 0xbc60e58d8085db 0x11941788419066d))) (q (q (w 0xc7c4068319050a 0x202440788031cfa 0x31047944337800a 0xcde19b80050ffe) (w 0xafa176c42105d9 0x3c403880f066e 0x31c4948d20866f 0x3e468587e302d2)) (q (w 0x170440640c78ffe 0xcde0028337084b 0x2002284c3a71305 0xfa40694337866e) (w 0xf9e61083e71b12 0xfa62968c531005 0x3b14176c66b05d9 0x1a8457c87ff0242)))) (q (q (q (w 0x15ce19b83e9057e 0xafc2788c1f0ffd 0x3c40383370ae6 0xcdc2e08004866f) (w 0xdec46e4337901a 0x203a2b9cd6f0a12 0x200219bc809066e 0x34a22c3c0051fba)) (q (w 0xcdc2c388190d8e 0xcde7b3880f057e 0x2004090833f0b6d 0x31c1f445879fba) (w 0x7ac12e40c79012 0x284278808d061e 0x32187c83f0fa2 0x7ac4e9820d0d26))) (q (q (w 0xcf467e88a3204a 0x11442358169061e 0x484629855b0aba 0x2946af815c83d7) (w 0x3b1445182c70666 0x7ac422817d067a 0x153c2a68409018e 0x1ffc09085870a5a)) (q (w 0x31e4bf8005066e 0x320f5c3171cf9 0x10246c78d89078a 0x250a106c4090d1a) (w 0xc3e0798b431cf6 0x161e36c8b430e79 0xafa2d5c0af1865 0x124a063c80f018e)))))) (q (q (q (q (q (w 0x124e363818b0bae 0x484610904f0811 0x3aa22dbc4ef1c46 0x1ffc40085bf8642) (w 0x13bc6ae84930b6e 0x140638549066e 0x31e0078807057e 0x3e4219bc01d06a9)) (q (w 0x2cec53989230062 0x38340e481950af6 0xa14406880b1fb6 0xa1419b87fe8927) (w 0x10222dbc0c7000a 0x35742b48c090106 0x8a22ebc3b909e2 0x2bc1aa45e5a13a))) (q (q (w 0x4d470645ef850a 0x4c0188dee8c37 0x7247068b6f05d6 0xa143ff880d1fb6) (w 0xc6794801d02de 0x180c0098db706f1 0xa143ea8fdb1c1a 0x31c01843799d12)) (q (w 0x3ac4004031800a 0x18de01880c70c4f 0x2f6c0e5805720f5 0x160407889c91b26) (w 0x1a843f180ad01ee 0x118422b84650992 0x15e406855d0ac2 0x9f432c8631165d)))) (q (q (q (w 0x9f630d812f04e6 0xb040dcca5d0371 0x14320c0ad0ffe 0x19663f184c9018e) (w 0x199601886371002 0x19943f1827d1019 0x31c002863700ae 0x17741fa40318062)) (q (w 0x1f4202bc0eb0006 0x1194235883f0bae 0x31c0758f290ac2 0x3cb213ec031000a) (w 0x17842f187f30afe 0x27245708bdb06d2 0x10b423284610fd6 0x1324350855d0ac2))) (q (q (w 0x1ffa13ec03104fa 0x3dc0788d93173e 0x1604232845708c2 0x9f43ad80ad0ac2) (w 0xc400284c9018e 0xfd600e87fe84fb 0x3ac1fa80571059 0x175e0168dee80af)) (q (w 0x3b8c6a4879d1bdd 0x27dc5ed45dd850a 0x1774313463795c2 0x140638057025a) (w 0x20b202bc27d0062 0x1f1432c87e90eb6 0xc413e80570992 0x268a2eec005018e))))) (q (q (q (q (w 0x7b40158fef157a 0x171c0df861f1742 0x196617088c9170e 0x2fc2332c0570fc5) (w 0x137425881270056 0x140c1ce843109b6 0x10c626483cf130a 0x11c1f389470811)) (q (w 0x18ec0f6826d00ee 0x17f430e861f0342 0xee44648b870b8e 0x19dc3e684311006) (w 0x156c2bf85a1000a 0x15c2ee82e102d2 0x2b413e816d0062 0x31c00284c90cca))) (q (q (w 0x7fc31980c280af 0x3c46c981c705d2 0x1184097813501ee 0x160402b846508ae) (w 0x9f42ee8665015a 0x15e00284c9018e 0x13c467a80830a55 0x3341f480778772)) (q (w 0x1dc3e8408382d2 0x156c2358083107e 0x3ac2ae816918a6 0x1ffa03bc2f90a5a) (w 0x1dc26487e30eb6 0x14063803100ae 0xfa432c87cc8107 0x11ac04187e3015a)))) (q (q (q (w 0x1dc2ad845108ae 0x15c29682f90816 0x1426480c70062 0x39f418d83788063) (w 0x1de53882d680af 0x186a018c0311011 0x26a435b4083850a 0x3c633582c31746)) (q (w 0x2d22049c09304b9 0x144c30e868f061a 0x15240b3815d1dbe 0x27a420441a18136) (w 0x2d2212ec6690d1a 0x6844c9861f156a 0x299c2a4807f0136 0x976277904f04ba))) (q (q (w 0x9f64f685690811 0xc427781470ffd 0x15245f54147818e 0x203402b8800861b) (w 0x31c002814701d6 0x23c444d880a80af 0x2004401825d0f9a 0x3400280eb00ae)) (q (w 0x152427780c71bc6 0x3d4a02bc03114ce 0xa41ce88d71e56 0x7241c681b7113a) (w 0xf3c264880d0926 0x21c081880104fa 0x3402b8cbf16e6 0x3ac2a480051bc6))))))) (q (q (q (q (q (q (w 0xc4277814714ce 0xa6018817f018e 0x261a02bc335082d 0x51e2a4861d077e) (w 0x9f206ac33b01a9 0x200212ec4ed197e 0x31c2db87ff0256 0x27fc405412b8062)) (q (w 0x4ac3ff80031006 0x7c16d427d818e 0x10741f8803b001a 0x12c423e84090ade) (w 0x27b42b48f851492 0x9f427683b912c6 0xc42a480c70256 0x4ae54e87f4803f))) (q (q (w 0x2f8a13ec0290fc5 0x1400f828500d6 0x20c42b437984fa 0x1400f8f2906f2) (w 0x2032041c80104fa 0x20c3638379953a 0x20e0188005003e 0x20c276830d1019)) (q (w 0x7e0028031003e 0x51c76f907d0419 0x64416f40838a92 0x31c0f582851c86) (w 0x51e13e8803000a 0x20020f5c2c30d21 0x226c47e4147828e 0x682106c28714a2)))) (q (q (q (w 0x97c04140098012 0x8343e580098012 0x20e19886c70fd6 0x2e4431d85df1501) (w 0xa1c234889b13aa 0x68400487cc8343 0x20c40183310d8e 0x19dc0a386c701aa)) (q (w 0x7c00280290a92 0x152412e80c70062 0x1db2004c01f0062 0x5a40c1826906aa) (w 0x61400280310012 0x2640780090062 0x339c5a98b9f1f69 0x3d9a00fc1c913aa))) (q (q (w 0x10cc66c40098012 0xa6035845507be 0x302004c0091009 0x2e8444b81310e46) (w 0x2b2c4fa80b08063 0x3b1433582c70842 0xb346a24083830e 0x35847df8dd6818f)) (q (w 0x423c36940d588ca 0xe043b386dd0afa 0x27540fe8273032e 0x35b403580d51376) (w 0x3561d283a308ca 0x3a0c0a3c63909a9 0x2e641d180d50bce 0x119403589851cee))))) (q (q (q (q (w 0xad451186f681ab 0x3c142088df084bb 0x1b642328f031886 0x38346ca80131b9e) (w 0xa140e48ea71fb6 0x5c423580a684d3 0x38341348d950026 0xa140e48ea71fb6)) (q (w 0x3e2c25289fc814f 0x2e640e082b10822 0x2f1c31e8ee316ce 0x5dc4ea8e771ada) (w 0x434767846500d6 0x9a67ae81fe82ef 0xa147448ee31e61 0x3f7419b427d821a))) (q (q (w 0xbac66781fe850f 0x33449488028563 0x19b46b242cd82d2 0x25c41b1430d9712) (w 0x8d219bcc291d36 0x8d642487f50d8a 0xd8e41680eb0fcd 0x1b1452b89a11459)) (q (w 0x484444438d8012 0xfa61c6880087cf 0x3d7c34f44118ffe 0x3e4c7ca4421932e) (w 0x2b5459d857b14e6 0x36417444318392 0x5cc2b04433857a 0x265a1ebc3d700d2)))) (q (q (q (w 0x304c3f444578032 0x124e82889ca88d7 0x11ae00486c308d5 0x212442385c1082d) (w 0x1cbc0d98492882f 0xd7a249c5f50bb6 0x1a6c18b84170546 0x184c340866b000a)) (q (w 0x19dc54586bb0d7a 0x1b0c00788070a92 0x304c42444178012 0x184c2fe800515aa) (w 0x1aec34684090d7a 0x3c40385490cee 0x105c00484030d86 0x19dc2a48a8a882f))) (q (q (w 0xc841fa44dd8d86 0x3032281c35506a2 0x2d0c56281fb05a6 0x2002289c0f301f6) (w 0x144c40645698a06 0x144e0048b7b000a 0x2024289838d0ffd 0x1ffa1c6c6770ad2)) (q (w 0x5a400486c512a6 0x15a4404852d0aba 0x175c706438d871a 0x4440145139dc6) (w 0x17840d685699016 0x2e8c55886810d2e 0x40c289880d0c26 0x245868ee31e62)))))) (q (q (q (q (q (w 0xd44190834d05c2 0x353a2bec38d000a 0xbac2fe839d0206 0x19dc0e487d516de) (w 0x209467688708b6f 0x2e2442987fb03f6 0x184c5d187e50cd6 0x242be85b710e6)) (q (w 0xd441908317069a 0x36b22bec38d000a 0x1c3406181c10866 0x114c200811711ca) (w 0x52c166804d0022 0x284798815d0206 0x5a40078ee30ab6 0xd4418d8321062e))) (q (q (w 0xd54057812d019a 0x1024404804d8816 0x15f4296854f0a9a 0xe3400280090c5a) (w 0x41842498c50819b 0x199c34680ad0812 0x1af435d87f50c32 0x1b14816857501d6)) (q (w 0x19dc00480051092 0x20940c8844c8297 0x17840d6884712aa 0x19ac340883f0d2e) (w 0x184c5bd8ba31562 0x3cc4081830f0296 0x242db88091dc6 0x33400282e1001e)))) (q (q (q (w 0x3ec187415d871a 0x168c1ea8b6a859b 0x7243ea8b6f085e 0xcda187c00f1c1a) (w 0xc3c40688010d8a 0x3b8c2ae855b02d2 0x14004862d0d42 0x3340ae88090a5a)) (q (w 0x2be440040cd871a 0x16c568415d8d42 0x334281815c861f 0x38047bf8a58866f) (w 0x20345588569071b 0xc8417080090a26 0x40c0028351161a 0x15340268408885f))) (q (q (w 0x3cc4217852d0a9e 0x334004862d1dc6 0x1364048337000a 0x10be70681310a25) (w 0x1b1407588a9158d 0x3b0c382444d8cee 0x36432d8dad05ca 0x2b422689550976)) (q (w 0x2034309838d1562 0xb840078009085e 0x10be08180051dc6 0xcec53b8451191d) (w 0x1ad4400855b0812 0x14b4357854f0a9a 0xb347718f31085e 0x1406686770012))))) (q (q (q (q (w 0x201c404804d066e 0xc8c1a8404d801e 0xc9438140cd809a 0x202420880050326) (w 0x200219bc04d019a 0xad46aa442f8676 0x1a6c11c8696889b 0x40b45d1814a8473)) (q (w 0x3a6a0a5c009100e 0x10bc004880d06b2 0x195434082e50392 0x334026822b0472) (w 0x1caa026c337000a 0x3362a486770d86 0x1a3c84688f505ad 0x11dc30c86b70cd6))) (q (q (w 0x32d406682fb0812 0xd440b4801d062e 0xd3400486c306aa 0x1347cc85490cee) (w 0x15244ad42fb9ece 0xcdc07c846a866f 0x152436180cd0806 0x1bb446343378012)) (q (w 0x137420186c10362 0x19ac33486bd0c26 0x19dc36185490d76 0x3c4038337105a) (w 0x304c02682fb0012 0x201c2a486c3019a 0x336004804d001e 0x1b0c2778c8520e5)))) (q (q (q (w 0xa8c4fd41b18a92 0x6c434e833b0682 0x20021acc0090d86 0x1a8457c842f85f6) (w 0x6c400440cd819a 0x30a41a085b88363 0x184c4c0842f0676 0xb8454e8417101a)) (q (w 0x1b0c17d8807019a 0x24002800f009a 0x3363bc8800809b 0x30e0618d97182d) (w 0x371217dc0eb0fe5 0x1cf434d8eaf0ca2 0xc8413c826f1702 0x11b42298e108683))) (q (q (w 0x10841a78fff0ac2 0x1b743a187910f5e 0x202420bcb810e82 0x18b42c0826f04f2) (w 0x13400282830012 0x2b1402981fc885f 0x3ec1698eaf046a 0x2d6c3d7842101f2)) (q (w 0x24316873d0dba 0x2d0c0268b3f01e6 0x3a7411a4053800a 0x7f207dc0f90d36) (w 0x365c25d82d3017e 0x16b474e85b10cae 0x2fe128824f01e6 0x1f7442481811755))))))))) (q (q (q (q (q (q (q (q (w 0x9c407d8317017e 0x1ffc029824f04a2 0x14026826d0012 0x1604208805382ba) (w 0x11b205fc809085e 0x443ca879107ea 0x105c5c086db16fe 0x9bc141800f20de)) (q (w 0x1440480fb84f2 0x2fc02680090c5a 0x15ec25c865c82bb 0x8d21fac839049f) (w 0x1a5416783f5049e 0x66455d870301f2 0x14e004800500a6 0x93e05683e906c5))) (q (q (w 0x2024007800500a6 0xb32029c0bf02ba 0xaec06140bf967e 0x35dc17286550cb6) (w 0x25b2061cb3f0392 0x2b42188e6d0942 0x35dc06185810af6 0x1a8405f880d0392)) (q (w 0x1402680090c5a 0x14e0298809001e 0x2cfc141826f082d 0x105c2c080fa8187) (w 0x3ee141826f04f2 0x5763468fd10811 0x156c20484511df1 0x3502166c52d0a9a)))) (q (q (q (w 0x25840ae84090be6 0x1de469e8ba30d1a 0x171416582cd0ffe 0x13413680530c26) (w 0x3341c6415d8012 0x13407d880702ba 0x1714007862d000a 0x1fa2066c00900a6)) (q (w 0x576416883f061a 0x20bc3f5817d0161 0x57436286470b96 0xc5c55d80f90bc2) (w 0x202c06f8fcd0332 0x201c029861304da 0x18b4002804d01f6 0x93c066800f0012))) (q (q (w 0x18b400280fb019a 0x336007804d0012 0x115c07e80d91e61 0x41bc008846d069e) (w 0x16045bf86fb0f22 0x30c5c0873d0e82 0x2cfc007828304de 0x1784237814a8023)) (q (w 0xe347a681ad059a 0x168413685c50596 0x201c17080530c26 0x13406680bf0022) (w 0x3c004862d000a 0x3f617d884681f7 0x25b40fa865b05c9 0x19b4245414b904a))))) (q (q (q (q (w 0x7445c483b909e2 0x184c3f4883f0b96 0x2d3c2e583ec82bb 0x52c0ae80eb0fd6) (w 0x201c07d80ad01fa 0x1406680bf0022 0x14c02680090c5a 0x10aa029c809001e)) (q (w 0x20947358e3503f2 0x2fe5bf826f06e2 0x16e2066c48d1415 0x88c36186131302) (w 0xd04360882e81f7 0x14c02680091072 0x3b7c27f40fd800a 0x143e984d90297))) (q (q (w 0x24361804d04da 0x1f720aec0530a92 0x13640ae83410296 0xa0c00486c304da) (w 0x140298549009a 0x2407e87250d82 0x149c2fd40fd80a6 0x1f3c24784ff1c76)) (q (w 0x52e2a486770d86 0x52c39282c100ad 0x134136828301fa 0x15e00280530012) (w 0x134002828302b9 0x15e02b880a81fb 0x2fe00280bf0099 0x1c9405f86c101f9)))) (q (q (q (w 0xa0c004826d0296 0x15c029804d000a 0x202c05f880280af 0x1714026826d1186) (w 0x15c004805303a6 0x13bc5f587dc80af 0x152400280091ace 0x4ac00f880c817f)) (q (w 0x15c05f80090d86 0x14c02680050506 0x14c00486c11006 0x303c2d38698803f) (w 0x1024241864b0bc2 0x258413085c3077e 0x1af4333866b0d02 0x184c4c08c8d01f6))) (q (q (w 0x24361826d003e 0x14c2a48677009a 0x7e7b3805705c2 0x200202bc359066d) (w 0x15c2a487ff14ae 0x14c00f800f100e 0x1b0c1bc40578012 0x24403800500ae)) (q (w 0x40b202bc053001e 0x184c35e833f01f6 0x25da05fc6c30a92 0x13442b687e317a2) (w 0x184c4548677000a 0x255441f85490d86 0x13413688c3017e 0x3c40381d30b8a)))))) (q (q (q (q (q (w 0x3f600f800900a6 0x170c3f4839d12ed 0x3ec4b082610362 0x2fc41f895501fa) (w 0x323435e85c50cce 0x9b430981d31186 0x19dc00286c3009a 0x2400f88070a92)) (q (w 0x201402b8053001e 0x7e1378a82800b 0x137a026c16f1ac6 0x328c17c805386ee) (w 0x1427584a90cee 0x12a433b805280af 0x28e47ef4053800a 0x15e02b87fe817f))) (q (q (w 0x32b42238b9d1aa5 0x32e417c84092026 0x15c54888ed083a 0x12a433b85670da2) (w 0x102202bc00509d6 0x1b4424280fb91ee 0x1427580572142 0x3f64d2875880af)) (q (w 0xe741ea896b15b5 0x1d4040800c8257 0x15e02b87e28103 0x3f8413a831b0e79) (w 0x2bc474c8b0d18ea 0x14b47b487ff02de 0x12a433b84651866 0x203c02b816f000a)))) (q (q (q (w 0x15e40088091006 0x13a42548d2b097d 0x1b4424284090706 0x15e00280572142) (w 0x140a5c9c50fc5 0x6c62758c3482bb 0x7463fb85ab0fd5 0x5120fcc15d00ad)) (q (w 0x30ec275812118b2 0x744127c677000a 0x1fc402b81f90a5a 0x200a0e8c057049e) (w 0x7440fcc80f1566 0x5bc2968f3283a3 0x744404424f901e 0x18945b841d19002))) (q (q (w 0x4284274867716d2 0x36744684261800a 0x48404883c309c2 0x1572166c4e90952) (w 0x200416682cf815e 0x744130852d0cee 0x15e404800500ae 0x3468589c11a41)) (q (w 0x32b472b8fa50236 0x19dc275901309be 0x74627d80050952 0x340ad8c990291) (w 0x23b46568cb92022 0x1f8c254867709d6 0x2004404800503a2 0x986745880883a3))))) (q (q (q (q (w 0x11c27242cd83a2 0x174c10942f99c92 0x27247904213969a 0x1024109850500ea) (w 0x1f5c84f85f1172a 0x200c3508b4d0ba6 0x4ac72342fb800a 0x1da45c0856118ea)) (q (w 0x5bc00286a10af6 0x101417c82fa861b 0x19dc26484090a42 0x142e985f10952) (w 0xec10942fb969a 0xcde1e084e5008e 0x3da45cd812b1e95 0x12a433b84b7026e))) (q (q (w 0x56416b4341800a 0x88c3bb80cf01a6 0x7c47fa826308f6 0x13c03382130f9a) (w 0x2e5417d83370682 0xc344058b4d213e 0x19dc4018e73134a 0x14096862d0952)) (q (w 0x15c3ff880d02de 0x33e40482cd03a2 0x299c00687bd106d 0x29b441d87e7172e) (w 0xc8445884e70952 0x52c00285b50206 0x22c44164159800a 0x29b40ac87e91876)))) (q (q (q (w 0x139c25485b50206 0xc5c1034159800a 0x3453382dd0fee 0x29b44e78b4d072a) (w 0x391a0e8c4a909ce 0x408456b8901046e 0xf6453387ea83e3 0x202c1ca81d1001a)) (q (w 0x273c1b486a103e2 0x12a42738a6d1702 0x33ac214880d000a 0x74600284e70952) (w 0x299c0068c77108d 0x74442587e91052 0xe740ac89cf06d2 0x15c2738a6d1eb2))) (q (q (w 0x56600284a90cee 0x346c0e8c0851235 0x15c448d41f189d6 0x1425481f0840f) (w 0x414a0acc1590fc6 0x7c620d89f503b2 0x19ac17a865f0985 0x111c4c58b4906d2)) (q (w 0x377a109c677073a 0x8de14d82910676 0xf24724803f1a8d 0xbe401d8d46859b) (w 0x1ba217cc2cd09ca 0x9b41538dd3012e 0x11c020803b1a8e 0x12a433b83c109ca))))))) (q (q (q (q (q (q (w 0x1b1c185403b800a 0x1463680568083 0x40c45887fe808f 0xe7409883de812f) (w 0x12a433b810309ca 0x22c417dc465000a 0x203c3ff880902b2 0x14c57c430b9006)) (q (w 0xc2c27386c71822 0x14e02380050d42 0x1f3459b808103e1 0x20242328cb11636) (w 0x1bb411b8cf70206 0xcfc0ac812d0cee 0x7c602380531862 0xa9c040809b1fa9))) (q (q (w 0x340818cb10f9a 0x19dc109867309ca 0xcfc0ac80050952 0x7c402980471862) (w 0x19dc17682f48103 0x203c040880883e3 0x7c409183cb1006 0x14029833f1862)) (q (w 0x14e0238159025a 0x6445a6893f1015 0xb1447482db062e 0xb3417c8fa88103) (w 0x142548677046e 0x111c1978b4a83e3 0x6ac27282df179e 0x7c401d800d024e)))) (q (q (q (w 0x4b425486770102 0x11c029804102b2 0x14c0208809000a 0x11fc4078005008e) (w 0xee401804700a6 0x4284274891301f5 0x3f201dc03b000a 0x106400837b02de)) (q (w 0x19dc275809709bd 0x20b2023c0050952 0x14e02387e31d16 0x2bc44a182ff0475) (w 0x104745884a81f7 0x104745883e8083 0x145b087e300a6 0x10640480470076))) (q (q (w 0x1427581d11ab9 0x2e32020c0410076 0x2dc1ef40539d26 0x10dc77787471866) (w 0x18d46f58df50e72 0x11942f18bc71d06 0x3f61bb84e4816f 0x142548677077e)) (q (w 0xec2d080fa824f 0xec0028b611006 0x1043ff87e3101e 0x56669b88e48083) (w 0x3572020c0411011 0x25c2da41d189d6 0x52c020c0050082 0xf1447c4097800a))))) (q (q (q (q (w 0x19dc5b884e51e02 0x3a2c04b41f183c2 0x2e3204bc8091002 0x69c10780211a56) (w 0x187430f894b0536 0x28d40f890530cde 0x7842548097067e 0x8600280410076)) (q (w 0x203c04bc32104fd 0x2dc42388801035e 0xec02080210b6a 0x28646ae4021800a) (w 0x19dc07887e309d6 0x8436880050076 0x2022020c02108f2 0x10401d8b6103f2))) (q (q (w 0x431a020c801000a 0xb645a081e3078a 0xcc46958c7f034a 0x2d2a078c4a91592) (w 0x3c40d2820b0c3a 0xec0028ac90662 0x18a2020c0410042 0x10425484e713d2)) (q (w 0x1401d8021055e 0xee06788008043 0x13a448988f716c5 0xec020c4e909b6) (w 0xee00284a90cee 0x3c443e68b1b1365 0x1b14154900d0fc6 0x2940b240cf873a)))) (q (q (q (w 0x33c07e40a58a52 0x1425487ff1006 0x104010867715d6 0x12a433b803b1012) (w 0x40c17340cf800a 0x12a433b84eb09be 0x2002078c2b5000a 0x3c43f181659d16)) (q (w 0x202401083150ffe 0x2fc3f440cf819e 0x7c656689a683c7 0x7e625486770081) (w 0xec57581a51591 0xee06780210cee 0x12a42758ca520d9 0xb5c3358ba28417))) (q (q (w 0x84e0d28f0d066a 0x8de002820b0fc5 0x8a484f80ed0151 0x1d24272824d078a) (w 0xd5463a8af10206 0x18b4254867703e6 0x19c10980050042 0x2bc4d2834100c2)) (q (w 0x1ffc11b88011006 0xec5b0820b062a 0xee0028021019e 0x1792030c1e30fcd) (w 0x38042bf8f4d03ba 0x144e284fa8153 0x45c74140cf8076 0xccc1af41e3843a)))))) (q (q (q (q (q (w 0xaa43628aeb067e 0x8433b80cf1002 0x59440440cf8076 0xb6c0d58b708417) (w 0x33c52b82c10622 0xee01086770076 0x2a7a067c5cd03a5 0x139c0678ceb0a4a)) (q (w 0x12a4010803b214a 0x3bc2c34021800a 0x35b420c80f50077 0x1f9c41c850908ca) (w 0x10ca067c83b105e 0x1fd43f585730392 0xbec40141d38fee 0x3f2109c0211ade))) (q (q (w 0x215c07ec985073a 0x1425486770426 0x2d0c60142138042 0x7fc0828d77043b) (w 0x21640e48d6f00d6 0x74c07a821310fe 0x132406782b5089a 0x10402388090042)) (q (w 0x33e00284a90cee 0x3c441d8c2b106d 0x842758d5d18d2 0x1f8a078c005019e) (w 0x14254867701fa 0x3c43ff88030042 0x203c067800516c2 0x17bc3f440cf9012)))) (q (q (q (w 0x3c60108005138a 0x3f62328aff1fc5 0x12a433b80f11006 0x3c60108005019e) (w 0x252c18b822720d1 0x15fc81d83950f42 0x106401d41058952 0x35b440680f50a12)) (q (w 0x3a7a01dc80308ca 0x202c0cc89bb006e 0x26c0778c01020a 0x13945b887cd01ea) (w 0xe740b4816d0ce6 0x119403589851fc6 0x168417084a90cee 0x3c40ae803b1006))) (q (q (w 0x203c0108005019e 0x1425486770082 0x12dc05f403b9012 0x10545c640cf800a) (w 0x10242fa864b0a52 0x1fd430981272156 0x1b1457585c10546 0x11c3f380cf0fd2)) (q (w 0xec0108677000a 0x1e0401986be808f 0x1e2c077845312ee 0x3d47f1812b1ce6) (w 0x19dc190816f1642 0x8400284a9096e 0x16fc41f40cf9002 0x3c601080cf105e))))) (q (q (q (q (w 0x41601084250ffd 0x22c457880f50065 0x2dec1c687ff1016 0x3c44018021020a) (w 0x19dc020803b008e 0x1f8a019c0050952 0x1401989c5019e 0xccc05240479006)) (q (w 0x1bb4002822502aa 0x1af434686190812 0x2bac19f8edd16f6 0xec33b80470d8a) (w 0x12a433b80410066 0xd02019c809000a 0x1ac0b7803b973e 0x262c40740418042))) (q (q (w 0x404c548839d06d2 0x200c3f18677000a 0x29607e883a808f 0x294020c0411001) (w 0x8400284a90cee 0x216475d883e814b 0x840198047014a 0x2960198479008f)) (q (w 0x33e01084c90c81 0x139408180191e61 0x261455f8d6d073a 0x14254867708ca) (w 0xea078c02100d6 0x203a01dc02100d6 0x11c05280cf01e2 0x4012023c8030066)))) (q (q (q (w 0xf643e7906d08a2 0xda43b8811b001a 0x2a4426f8cad073a 0x1f9c1b184eb2026) (w 0xefc69540a58952 0xe740818c2f101a 0x13ac80988ed09be 0x8400284a90cee)) (q (w 0x1433b80a50fc6 0x1c043b740a58066 0x45448101019f 0x2c841a080d90256) (w 0x20b43e280f19fc6 0x1425484b70cee 0x2b42c0806b025a 0x10602080210992))) (q (q (w 0xec0b6809f0f99 0x6cc2f989cb0ffe 0x2b40208aeb065e 0x8433b84c9014a) (w 0xee40180470066 0x10600281f90296 0x12dc33b801d01e1 0x160403580050952)) (q (w 0x200401084c9015a 0x132402080ad0372 0x7e401d82c10042 0x7e44018033000a) (w 0x12010c809000a 0x1f8a010c02118da 0x12019c00509d6 0x102400284a91946)))))))) (q (q (q (q (q (q (w 0xcc010854f0a9a 0x48453181b08067 0x50c1c8891e8077 0x153c2968bcd07fe) (w 0x1427580210a9a 0x200401085491012 0x82c00284b700c2 0x2472020c0210a92)) (q (w 0x15442758eab0722 0x153c2a6800509d6 0x11e02087e30042 0x2dc1268e831805) (w 0x27d406b85e31f76 0x14c23a88ab1016 0x34ac15a834d0d42 0x284407837b02d2))) (q (q (w 0x306c0208da90f9a 0x11c29680050ffe 0x842a7854d0812 0x18601085491012) (w 0xe40688aa90165 0x842a48808814b 0x2c6c05080a48167 0x1f3424386c50552)) (q (w 0x18405980471836 0x1534204852d0082 0x3f12020c0210a9e 0x4840f08c5b205e) (w 0x12a43f1805709d6 0x11e0108549000a 0x22ac4fa81d9205d 0x1f8a02bc0a10512)))) (q (q (q (w 0x14023833f0076 0x200201dc041079e 0x8401d83cf049e 0x22ac4e9902e808f) (w 0xa9c050818101a2 0x306c2af87df08a2 0x10242968c331a56 0x14010854f0a9a)) (q (w 0x1f34695805680c3 0xcfc030816902da 0x15342048005008e 0xec02080210a9e) (w 0xee01085491012 0x152440481650065 0x146c1af40478042 0x11c19f82a90d8a))) (q (q (w 0x328a01dc0410076 0x2002020c4a909d6 0x1042a4852d059e 0x842a7854d0812) (w 0x842a48809000a 0x1f346958cba808f 0x30cc0b4816d0102 0x10242968033101e)) (q (w 0x14010854f0a9a 0x5a42ae40578076 0x842968057141a 0x1524404803b008e) (w 0x314c407403b8042 0x24a023c0210a5a 0x2842948039207e 0x2bfc3e68487055a))))) (q (q (q (q (w 0x1574096840902d2 0x1402380331836 0x842a6854f0a5a 0x1524404803b079e) (w 0x13a447b40338042 0x153420480051006 0x8601980210a9e 0xce22780910869)) (q (w 0xe64a88d2d022d 0x19ca01dc0211021 0x13c2b883df073a 0x139422585c2808f) (w 0x7845bb890b0cde 0x15e1df867b0242 0x1ffc030c121027d 0x22c3e6408187fe))) (q (q (w 0x119c2648add0102 0x2a32040c7e30ac2 0x2012052c78f1372 0x206401818f0102) (w 0x14dc34180df0071 0x37ac35540398a62 0x1ffc02380608167 0x22340b4852d0ab2)) (q (w 0x132456e40478076 0x200c3f18081008e 0x86a023c80501f2 0x3bf4629406188ca) (w 0x40ac407868308ca 0x200c040cb4312a2 0xb4c74040b78076 0x26f420040d1939a)))) (q (q (q (w 0x35e298845b0ab2 0x37e1ec830f07bd 0x2092078cad116d9 0x3443e640fd8332) (w 0x6442ce40d1808e 0xac01b800d03fa 0x12ec1b48ad107a6 0xe7427286730936)) (q (w 0x14b429880d701be 0x2b7a015c1210cfe 0x16c0e182010326 0x1e043ca8eaf1b02) (w 0x116c4848b3d0efa 0x3cc815802b0ab6 0x1ffc01d804701a2 0x18241d08a108057))) (q (q (w 0x72c0fe40d19cca 0x3c4272405b80b6 0xa3a06bc39d074e 0xbc402d822d0c9e) (w 0x2f0c233874b1d5e 0x35c1b580df1782 0x3cc068852d0a62 0x1c6c484875480b7)) (q (w 0x1574233845b02e6 0x11c068805b0ab6 0x19fc01d80b70c5a 0xac3ff8121025a) (w 0x9c462589fc80b7 0x7f40ff819305a2 0xf4c38c803702e6 0x409c25d874f15a2)))))) (q (w 0x37c1ce84e50936 0x14b407e902b0ac2 0x116c01c40d18a62 0xec05b862d01a2) (w 0x1ffc090812d0cfe 0x11c079805b0056 0x200c15f803b111a 0x2b92fe)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,127008962437172),(2,2089172),(4,17114726612),(7,712789),(8,277327888387290093081353134121),(14,100609676443681),(15,26296534892065487828811801),(16,2089175),(19,990910679572586548),(20,4169319985165457760281),(21,7933054824773782773813),(23,47832446869511),(24,30225174866423560580309015),(25,72845750584600684364242984),(26,18611443501404090506708285361907638296),(29,1761406),(30,70124560519167615516966952),(32,118211795853465),(33,68010268689595097966780576),(34,42374010715946587046437488984683856004),(35,7933054824773782511656),(37,70126183936238790938525736),(38,29319661151890547633627161),(40,144128933447737351),(41,8449599697538193727694),(42,508954591547760647),(43,8523364149785433153576),(47,454889953395154949),(48,38387564200849227488174121),(54,34155733464312479104696345),(55,653661659850430338636724617220),(58,79723788034088),(59,8117414167029421744180),(60,84121834545192),(61,8523427204579470811176),(62,110510113611816),(64,1080933736067440693),(65,77077212224096680593768593),(66,84121834528808),(68,110510113595432),(69,84122371432488),(71,123709554892936),(72,110511187370024),(73,34564106562010543295006309156171841577),(74,132506520821961),(75,125351909400629),(76,628947897750361596845895303334),(78,869289846107152517),(81,123708816752773),(82,21103969164385073115175331396954947616),(83,279805582297411218033504231448),(84,631423777865821340842898915368),(86,8412152194057900466201),(87,123155503390753),(88,9408708775686329204896),(89,572008833413980207),(92,240187571588616422325120868369),(94,9408879915220948164648),(95,378338106518446104),(96,88255274414892394825711620),(97,33853612734920256263692329),(98,1148520721599004838),(99,34155733464305881229557785),(102,72846340961481333920702609),(103,2662677),(106,20937633086084302494315055600164479001),(112,155037179535383),(114,14362337377),(115,69823915677937673894011027),(116,67077122334797),(117,12953264180),(118,115461271502995),(125,279805280065893258483735003161),(137,67075779764269),(139,33853944789827131569438764),(146,968374534258720808),(156,7859002109165579575348),(158,569517405213601089508321861672),(163,2555863417153749595076360365481992),(168,65287897906426772071981094),(172,27203708975710116195483694),(175,8523751505),(177,1787976884512931844),(181,79169199546393),(186,237704134838071717271615766544),(187,153824579472819601674008217658437920956441),(188,499956188252135446),(199,14227513369),(206,55531914305581),(208,594281041702271853163058503697),(210,95118829191208),(211,95118829854760),(212,70126146939162904421793832),(213,90718635196456),(214,4888650045273899197649841059971124),(215,1040457422299242536),(217,125905692565556),(218,8449626707038510841989),(219,125905155432500),(221,1026915284114505769),(222,571997214338024133840117080104),(230,19345063864337629121290247),(231,31132976062808249782771737),(232,8523395679382884524164),(235,1080990919530283048),(236,100617059360808),(237,96218475716648),(238,127005338427432),(239,1085493414545752104),(240,127005875298344),(241,33853612703391211319681077),(242,15436079217),(244,4990069519723467428909853051076740),(245,9076816018191838306356),(246,819750800901324841),(247,69521425955105633276846121),(248,14646962521644497838084),(249,292764214496534550),(251,1753300),(257,9076766458802043297844),(258,77077544414117043620905126),(259,972883632652959784),(260,224854490333216),(262,5608319145300522631185),(263,792724804889280552),(264,1044931881714614312),(266,1044926384022028328),(267,1044931881714384936),(268,1044931881580167208),(270,2089224378600555436987787098865668),(271,69826572197948),(272,220455974060076),(280,14610330266468010762272),(282,77077913367004664346181656),(284,999469),(286,9408947495056700874935),(290,1044961018637885500),(291,8560320698772660527156),(292,125908377215129),(293,302091525540503078181456650265),(297,30239925592079),(299,4685968420920961056782),(301,123708548259880),(302,215426956307248636475016888324),(303,779210706599944244),(304,123149664821273),(306,123709488177236),(308,26391030841349),(309,14647106653876144766980),(315,980482665629869768148489871384),(317,1783457341564592145),(318,4169356009563759124505),(323,824220858578239529),(324,869299194304798760),(328,106114751782952),(329,1085494515534463016),(331,8892344059559652221088),(332,132503634845841),(333,106114751766568),(334,97318390079528),(335,132503030833192),(340,132504104607784),(341,631419546256441231028872732712),(344,65287897906374545269661734),(352,12282388532),(353,12550823988),(354,12013690932),(357,1085494519158989007),(363,103366039732276),(364,12617924660),(365,11946721332),(366,103365100068916),(367,12617809972),(375,132506520821832),(382,8523726907),(383,3691421703),(385,7248289851),(387,131957301747901),(388,66498188960755343365898293),(392,1107991073731559476),(393,1008912430208385040),(399,62126769479725),(404,125908376821832),(406,900789752046477365),(408,12953559092),(412,140750441865361),(413,140200686117036),(414,1148524020133732499),(417,9408924972107942797352),(420,76774538042836054099280019),(429,508963389251969103),(434,1153045212618539048),(439,38387490413867435091746860),(441,15100813328),(443,10133889077),(445,62128917127173),(446,38387527293850282663419974),(447,77077544427636639535652904),(450,8560320664683168636980),(451,1144039663906390076),(454,77077913371533558714646569),(455,125908578640077),(457,8523358261),(459,69218825511269061469970484),(468,69825901289551),(472,40878588658345834333469803795362250777),(477,8449622213886123122823),(478,74357498019799896817729576),(483,123709353959571),(486,117659958190103),(488,1157565304919687264),(491,713082781773040111422389026825),(493,6612318096553315727870111797805062),(497,8523472967),(498,990909030104375495),(499,9076766462650870865972),(503,574473397201542205999301558324),(505,8892344075504248758432),(510,33853612707891511942283268),(511,10805780496),(512,224306412503116),(513,1148550411231813822),(521,572010484829167641),(524,508963388110790697),(531,572024226576769071),(540,97927160843884165281136689),(541,572019280922140745),(544,628946084029577262529404018834),(545,77380144799408473029222553),(550,30240126902313),(551,132506789158952),(556,1040457413708644392),(559,15052948532648913477649),(561,125907033817128),(572,12952436760),(574,123709689569481),(576,1040449723704950919),(584,594278926820349147665411408005),(586,8855446084306689687696),(587,1071984270166769830),(588,1026939476592099475),(590,9408924968811891384480),(595,14757823148216879308818),(598,9408924972111030395086),(599,1148524020670799912),(601,120408805392531),(602,20937612818534210665140840690178269188),(613,8523219990610918957096),(614,2576135916889377861236767328682028),(617,47834259382294),(618,2555863417153749595076360365522985),(625,950360136958001204),(636,12013854775),(638,549501282114150408),(648,9445881507353623863456),(650,628947897159993720095716720790),(652,7933032307332046069895),(654,689131016531525672),(657,123709353992393),(661,8523364146484884848772),(670,3542202753600629358668),(671,866596112205286806849086701590),(672,77078097884011393944436902),(674,77380661308244186030014624),(681,69826572312624),(690,391859350760849433),(693,14430150752),(696,84122438541352),(699,9445881507354093748369),(706,56631425687559),(708,110510717607976),(709,69826572197941),(712,59380405968901),(713,47284704698421),(714,8597155632980245938341),(719,8892375573758436868136),(722,69824156344390),(734,463926291520200745),(735,35737819324457),(736,56628540252201),(740,128108608659496),(742,132506789404712),(743,128108608430120),(745,132506789388328),(746,128108474212392),(763,4685932415214894374937),(784,8560329705974398378119),(785,74356907868122318575288452),(786,972894631326457989),(787,10268180532),(789,2576143351179480430227712962314284),(795,1031448570488381525),(799,1080952431523405889),(801,636374026570292702559656329352),(807,69825900978223),(809,2292127712169610098342965421572120),(816,8523669551),(849,21103786592985056144139077716493352964),(852,1824027676261490764),(854,8892235973167118614568),(856,118757523980311),(857,9076883578784258318534),(860,8254824493),(874,4827785482278566801817606686490711),(875,216055242866692),(876,218254266122244),(878,213858904293420),(879,222652312633348),(880,33853944789827131770781740),(881,224853684854790),(882,959351393092788276),(883,7584129076),(885,3252489),(887,3350793),(888,33854018585804027250196524),(889,391858250309730311),(890,53331683188761),(891,378315564046663684),(892,56631627227183),(893,3252501),(894,2988701341749629755430),(895,972888032712851609),(897,4026966052),(899,3252503),(900,118210990178457),(902,3350807),(903,216060074876946),(906,3318043),(907,3350811),(911,3318049),(912,932347388990988431),(915,3252517),(916,846766898892800052),(921,1480759518735630159382039777918980),(923,224855832338438),(924,216057927548972),(925,14646976032994075500562),(926,217707194990636),(927,74357129228998971589320742),(928,222105241501740),(929,224854020571180),(934,59380540940324),(936,6778658893),(937,1085491218207924384),(939,14905478150204336472081),(943,67076987822125),(944,1144049557564473396),(945,9076883578784056729640),(946,1040435979809554582),(948,463924644199129120),(949,3252549),(953,463918595274096659),(954,3252551),(956,9408924972660920164535),(958,222657145061452),(959,218259904036963),(960,217709342736460),(961,224307217989731),(962,216060880781411),(963,463918595274367017),(964,9445818460806795624557),(965,745532),(966,77078097884011393944461478),(967,4362559520),(970,1819489987478298665),(972,38084963779533401053650969),(975,8523210791),(977,53881573171255),(978,3285359),(979,508962287793905705),(980,454900949786730537),(981,1148541615004664012),(982,8892371098750474723463),(986,72543814182997471216967728),(987,8892371100951109099721),(989,20937612838337926415639070233078210578),(991,8523364150336397279385),(995,77077913371533560258298049),(996,1148518522240204950),(1008,11007057972),(1021,103366038814757),(1022,9445881521099196784812),(1033,118478530806414892184436742),(1034,1148518514588811287),(1035,18611220419660878860834362446597111824),(1039,1013427024415604872),(1040,11945910333),(1043,594283158466672309414565298359),(1045,311994743623349229471658328089),(1090,463922444504809545),(1094,1040478),(1095,11678285876),(1096,609138438975003871652071530521),(1098,8301994206005082398760),(1100,77077913376038250873282585),(1101,1031386441974095889),(1103,463922444504735766),(1104,30239925592105),(1105,1040437629076996246),(1107,69827176570983),(1109,990911775527551116),(1110,62126769430560),(1111,51682885427222),(1112,3691421718),(1114,1040444),(1115,118211795820677),(1117,508967237810921513),(1118,106113677860960),(1119,66801010715975157009154181),(1120,977365238222061640),(1122,8006751703236677795904),(1125,125357748953229),(1126,69823436044574059461533828),(1127,8523726942),(1129,4685981962510329921594),(1130,1040494),(1131,16108069005),(1132,10805780544),(1133,16577429556),(1136,1013427027905683609),(1138,3320765255823988736044),(1139,29319956398883712532529156),(1140,12617670708),(1141,1819513626642726956),(1142,120960709206169),(1144,508962288129548305),(1145,8560262140434176327816),(1147,118761551667401),(1149,140200551833772),(1152,56631627382820),(1153,8117261030893900242997),(1154,10805780576),(1156,8523620443),(1158,633902378027517761154866208951),(1159,7969961796234306789479),(1160,69823768099481484590227666),(1163,631419546256495281921452195974),(1164,12885942325),(1167,118207768879236),(1169,508963389318815791),(1170,100615582834820),(1174,9408920468511134326967),(1175,70126147164355522254413862),(1176,38387527302859678928003094),(1177,69827176570927),(1178,463926289104052231),(1179,4169256924872855199766),(1180,8855482116403384385732),(1181,32989040255012),(1182,178676679950412),(1183,62129185456164),(1184,572010484829143110),(1185,3691421734),(1186,990911778010693765),(1189,77077544414123640489361580),(1190,454892702644117542),(1191,4169455102501000265774),(1192,1040492),(1193,1153054008711504032),(1199,9408924972660719100111),(1202,4685909891719534927897),(1203,67077793128493),(1206,55531042127945),(1207,1941626),(1209,1080989268317151304),(1210,3579060193706555678737),(1213,8187912261),(1215,118203204689973),(1216,1148550411634614491),(1218,4169401049959085973529),(1220,131407545245776),(1221,508960089106333764),(1222,3800358077694784905233),(1225,12685000756),(1226,679996),(1228,11946795060),(1230,972861642219077777),(1231,571986292754423816),(1234,328793011515498503),(1237,8560320698775009263749),(1238,47833453879318),(1240,454892702174330888),(1242,491571),(1243,8892267487368991350926),(1244,572010484225024017),(1245,3726571094801937383449),(1247,77078282337941882249027756),(1249,72846562295392469364818062),(1250,999917329071923353),(1251,67077793030189),(1252,4649007398023202455628),(1254,436884902009708561),(1255,118761685950660),(1258,328789163828887577),(1259,77077913200374231879483552),(1260,495452589698629654),(1261,9445881489759759761553),(1262,9445881507352281227316),(1263,4685981958111276490793),(1264,106115691372716),(1265,8560320698773867495464),(1267,33854018585813373099032620),(1268,8523409190731657134287),(1270,1040455223679312073),(1271,972895730301067411),(1272,62129655373872),(1274,12953559214),(1276,8523395679932774531204),(1277,1153045212618424494),(1278,302088200883787143912926838834),(1280,69822679785517),(1281,4685936914966969270316),(1282,463922444504735782),(1283,70126147164364874680680500),(1284,8892375584755567099944),(1287,1153027619761291424),(1289,8560329705973257527336),(1290,77380661380305078804144288),(1291,9076662876009137332276),(1294,972888031169290373),(1295,67077793423420),(1296,9076870067985173766183),(1298,314473646348514927917832454188),(1299,3209994707843976339481),(1300,508946894630887441),(1301,378322711275036678),(1303,1148544910854865071),(1304,463926292795432998),(1305,3099300731502251409431),(1306,9408879915220948369448),(1307,15089819498398605377561),(1309,76775645023141755612676297),(1310,69827176489007),(1311,463918595878494230),(1312,9076843046387410083975),(1313,1826943),(1315,15235055668),(1317,7084238830028674629696),(1318,141303418986622),(1319,328798508603850769),(1320,508966136420106257),(1322,1148550409083887656),(1325,117661972824128),(1326,125906027847732),(1328,8892362092100639424552),(1329,1040435979809374248),(1330,55529699713065),(1332,117659959222405),(1333,1080943079768596521),(1335,277329096538314923719679672328),(1338,72845824385085578860331144),(1340,8855473062466562695209),(1341,32946549349750620708782124),(1342,9445818439365110792232),(1343,8855337954475728314409),(1346,628941550225671781946043662496),(1347,972894626695389236),(1348,97926681115942210632744964),(1350,314473646348316744244521140240),(1351,31133566390131160221106180),(1352,118211795779737),(1353,250093509938992619872183500836),(1354,14647106647829904506884),(1355,34155881069802362142638084),(1356,62126769250321),(1357,824242854582960260),(1359,9408924968811891458255),(1360,117112149426308),(1361,7932924201697455186054),(1362,508929300297359377),(1363,454896551270432809),(1365,508962287257034793),(1366,9076694401208206639236),(1367,463924642386616327),(1369,508960089106292761),(1370,7047444454062500708488),(1371,27203930345656096844718084),(1372,314466089602835076863066824728),(1373,7248584740),(1375,508960089106317320),(1377,55531042054196),(1378,31131979875570177766735876),(1380,12953354292),(1381,106115355779217),(1382,1787959290313760772),(1383,4685981958111746252841),(1385,1837530776884428881),(1387,59380540940356),(1388,70126183859667699789512744),(1392,6107603012),(1393,30239925477401),(1394,3136297815087564136454),(1396,572010484828921881),(1398,8449577165794013380660),(1400,3691192339),(1401,5167947836),(1402,69825498669088),(1403,65289632116567778698338437),(1404,106115690905654),(1406,463918595274366998),(1408,454903699236659205),(1409,69827176046639),(1410,12617965620),(1411,14966317178),(1412,2474731300440585523099456342704172),(1414,53330676416537),(1415,572017632728244265),(1416,1080994217462300832),(1417,12953329760),(1418,25389656068923175989297158),(1419,14647178713120658104329),(1420,12953509940),(1421,12953329680),(1422,105560699969577),(1423,2140070039669958844441),(1424,328785314934104086),(1425,62129185767492),(1426,1837530777152921681),(1427,7933005275835657166888),(1428,8523751525),(1429,77380144799408472895103136),(1430,2361457992901419450412),(1431,486423947618140204),(1432,3800358072196287201305),(1433,68916889244808477935108256),(1434,14905216937577322717223),(1435,72543814187520866819375264),(1438,8523595835),(1441,483381),(1442,8523364153085175996551),(1446,125905154768936),(1448,33853243727977340482420752),(1449,30239120171033),(1450,77077913371533559049035784),(1451,69822679752751),(1452,8523364146486898270248),(1453,33852284393686771224117264),(1454,59380406231045),(1455,118211727515701),(1456,1040453574143418569),(1457,981902929958609095),(1458,3959873574),(1459,378330957209452548),(1463,56629546901545),(1467,968374537145335961),(1468,31133160660864922755940356),(1469,9408924972110560370878),(1470,6778396717),(1471,6778691661),(1472,532539),(1473,688378080897443154994013593618),(1474,1148541615004565708),(1475,1071983720276877513),(1477,2069021205924277774537687931355140),(1480,360328107062009881),(1481,572024229395554336),(1482,132503634845736),(1483,7584129084),(1486,108312969494662),(1487,247720521641435143),(1489,77078245412924138787963070),(1490,1040449725718405270),(1491,70126220946838673564442760),(1492,72845750562080487002808360),(1494,628946084029577262529404018841),(1495,132506252427473),(1496,972895723387936791),(1497,8412688192243150422148),(1498,463893304023654407),(1499,609133602681357536392912240786),(1500,69827176439887),(1501,1085497268072390852),(1502,109414628007944),(1503,45633423810585),(1504,1824027674583752780),(1505,1783495277937418316),(1506,8560329690577946796126),(1507,62129185620016),(1508,631424986976031819071848169606),(1509,53331481591825),(1513,571990141984759834),(1514,70126220933327874010046517),(1517,884827),(1518,35737148137504),(1520,72846304000439192561197189),(1522,463901001410486308),(1523,1013427027100229785),(1524,10133889062),(1525,8191327264450965594153),(1526,15033426007),(1527,11946803252),(1530,292764215503224854),(1531,463926291318824992),(1532,463924644064911433),(1533,55531914502217),(1534,8560320671284064198696),(1535,7121298999746925633681),(1536,869289846576922764),(1538,56631426162767),(1539,2555860939762476901350322098241609),(1541,436889300727111688),(1546,123709353959557),(1547,33853944789819433645621292),(1548,495452589698260999),(1549,436900845800595473),(1550,9445746393866841956512),(1551,972895729965523097),(1553,508962287794004021),(1555,77077544360071099111907368),(1556,1148550411634352305),(1557,62129185398825),(1558,4990042282926429514364092131991689),(1561,508960090515644448),(1563,508966138030718993),(1566,972878135564640401),(1569,463918595744276548),(1570,11006353460),(1571,436889300593090577),(1572,2662693),(1574,747672308222853157),(1575,571986635831251618216702820497),(1577,62128917299273),(1578,1085497268072390820),(1579,116004785676310),(1581,972861642218971176),(1582,9408708772935536533544),(1583,572019281391935567),(1584,1842020078028251140),(1585,571993588077164205907767263272),(1586,1153027620096917649),(1588,1031443076353794181),(1589,1031448024424554697),(1590,15101255893),(1591,76775054691295452928295118),(1593,53332421566496),(1594,4362444832),(1595,1031442526463271045),(1596,33551454891329966674599942),(1597,7969961783588311982121),(1598,108314512900148),(1600,123709756711065),(1604,9076883578784056991945),(1605,9408884439714182586569),(1606,9445881521099398504670),(1608,9445881510652964102334),(1609,103363018915880),(1610,8523368657784918974599),(1613,1085494517682479270),(1614,69823399006939383589814312),(1615,574468863618817452035002777672),(1616,9076770979996205965462),(1619,53330676359185),(1620,2843685336058022055627456749924779373289062534),(1621,1031448024223228109),(1624,436889297707253777),(1625,8523620439),(1627,8560329651539981819929),(1628,7969952816524184420392),(1632,972865490710994984),(1633,8523751527),(1634,1148518521837371432),(1635,1031448024491663561),(1636,120960776315027),(1637,8560320698774203703348),(1640,125906362728488),(1641,8892371075659052679208),(1642,131957301805245),(1643,9076798003793396162695),(1645,508962286787223593),(1646,1040449724912705683),(1647,8892253978219376681096),(1648,9408911456361258533036),(1649,574474001996506921287833665669),(1650,70126220906302428560302216),(1651,14905261975772955222054),(1655,1040457421293019176),(1657,72846340934460285912645768),(1661,91816133935174),(1663,1085498917339742412),(1664,139653010940109),(1665,12282265652),(1666,30829748465705265861550086),(1667,8892235973168259457064),(1669,4362510368),(1670,8560329707621518287023),(1672,1144046262788145329),(1674,1040435979809603750),(1675,8781695141206782714022),(1676,67625804152854),(1678,100061396803607),(1679,34155954870293305093595161),(1681,633902378396466153429483135184),(1682,391835709717291015),(1683,51682885427225),(1685,14832804046),(1686,8187715629),(1687,959377232287178888),(1688,574472188349523076264823423111),(1689,8302034750497363517593),(1690,55531042086985),(1691,3557179437),(1694,9408884439714383716527),(1695,495452588557656105),(1697,633902378027459203914215727257),(1698,1837530776884404256),(1700,508936997214273540),(1701,125908511531209),(1702,77077913344508114606137545),(1706,29140413947945),(1707,255041945181172799619350069264),(1709,8855482116403384426692),(1712,62127776063527),(1717,123709555384530),(1718,62127776047145),(1719,463901001746030614),(1720,47833453633555),(1721,463918595274121235),(1722,33539064520742),(1724,554003234219024457),(1725,495452590638293065),(1727,4169450601101000327247),(1728,328789163828887559),(1729,51682885181459),(1730,1085491219550249153),(1736,125906363392052),(1738,47832447107091),(1739,67075914219597),(1740,13503584176538181550119),(1743,972895727750684819),(1749,8187813933),(1751,999917878961823879),(1753,572019281995980887),(1754,69826370789398),(1755,34156176055558711644823556),(1756,38386900045993434027507756),(1757,123709689569425),(1758,124809335447748),(1759,1080990362929848399),(1760,132506252222647),(1761,1144037465621504206),(1765,436896997912944672),(1768,17531416839961858464342022),(1769,508967237542551600),(1770,436896997912944708),(1771,222855504012178968679329153063),(1772,9445818439365111021713),(1773,56628540252207),(1777,8191327264454791602311),(1781,61026586763311),(1782,2069028632356399463574783756935207),(1783,234200376306352132),(1784,1783478785128718412),(1785,13503521126143398363185),(1786,38085258954455229361668140),(1789,990909029500002437),(1790,47832447229977),(1791,963883583378350217),(1792,1148550411634647206),(1793,454892702644117512),(1794,9076870068535266394247),(1795,30830929165428868883472390),(1796,3800484190580187258921),(1798,463901001410486280),(1799,1004423677880828044),(1800,15053047622286076117036),(1802,124807321936022),(1804,463918594066161671),(1805,549493036447866899),(1807,8560329672983143260247),(1808,7969961814378463568008),(1810,47833453879321),(1811,572013783363805225),(1812,968378385771577497),(1816,15053007084392475664460),(1817,31131795439656287464644612),(1819,25993934493259411985842180),(1820,1736791),(1821,1148550411231912081),(1824,56628540153878),(1825,328789163828871193),(1827,311994743623349224523654709292),(1829,35737282355232),(1830,2398315446753523138568),(1831,508963389520125993),(1832,8523710524),(1833,67076719624269),(1836,255033179546553315131432206361),(1838,3320765255823653019654),(1839,3959857188),(1840,14647174208971610841094),(1841,277317913642401565425711497232),(1842,572024229798355023),(1845,55531444805705),(1847,1040457422299799716),(1848,62127776047141),(1849,53331481927712),(1851,360328106927792153),(1854,62126769537065),(1856,328798509677707281),(1857,7248240693),(1860,7583834157),(1861,53330676457497),(1862,30829748429675369062522886),(1863,8188207181),(1865,1031444175731146949),(1866,15053052131384536809549),(1869,9445881521099398504638),(1872,240189082819664412155060797484),(1873,15052980061144839979040),(1874,1787976884513071108),(1875,56630687752199),(1880,88512363937800),(1881,30226466282644251840389124),(1883,319784162456428548),(1885,508960088569225241),(1886,4649065948117497135180),(1887,37936372719621),(1891,100061397032985),(1892,123616465476733266517180420),(1895,53332421566486),(1896,69825095983126),(1899,454896551404675113),(1900,69824827506767),(1901,29017540436006924584230928),(1904,9076667379610442629270),(1905,3221561349),(1906,959377234501771400),(1907,217707664752672),(1908,9408924972109151125670),(1909,123705863905296),(1910,3468379745206075965444),(1912,7248191525),(1917,1148550411634647238),(1922,508966136890007593),(1923,807160482324201356930176049158),(1924,243207575561093124),(1925,53332153073743),(1928,436889300727177233),(1929,62128917241935),(1930,30240126918697),(1931,454917443333464069),(1932,463922444773285961),(1933,1035927981531652233),(1934,495452590168531017),(1935,3800421132487614603289),(1937,1044961021926613044),(1939,508963389520404559),(1940,62126769381408),(1944,247722171512832004),(1946,117112150016204),(1947,972878135094739076),(1949,97926681115946059326627910),(1950,463918595274367001),(1953,8485894127209840713753),(1954,3800421132488487018521),(1955,1463717709329129476),(1958,1085494519158644788),(1963,8302034751048126169233),(1968,56630687965263),(1972,4990022472863264430258459691393032),(1975,9076811512392852299977),(1978,255033179288258360753170481156),(1979,47832447107097),(1981,17593863946245),(1982,110511187370000),(1983,1148550411634647175),(1988,3099287214106366590982),(1990,572013783632502857),(1991,212949263467218826628199448582),(2005,123709353918617),(2006,9445746396066402181280),(2008,1941631),(2009,34155696606866874814832713),(2010,222656809082886),(2013,62129185398829),(2015,53332421566544),(2016,508960090314432585),(2019,1013427027905290373),(2020,216057591832582),(2021,3210111801432408637444),(2022,55529364168745),(2024,1085494519158907076),(2025,7637744768020833730696),(2029,4169428067157797052452),(2030,62126769479721),(2035,9445818456958974992544),(2040,125909182619849),(2041,8302034749398523125920),(2043,9076811514592278274198),(2044,14698610901),(2045,15101239449),(2047,53332018831392),(2048,572013781216280623),(2049,569519521424225367047592394886),(2056,7969961830873016877108),(2058,8191322758109136871577),(2059,77077913371533560258347208),(2060,8523395679382884892825),(2071,118209782268051),(2073,1031445275242733715),(2074,8523395679932775022742),(2075,1013431426824708302),(2076,72846082639509208333557920),(2085,1144046262788145343),(2086,139652204838999),(2088,116561655931021),(2089,9408911456361728368806),(2090,8523571287),(2091,8560329705973458854023),(2092,139652339761278),(2093,123708011634800),(2095,240187571588602907677344235552),(2098,224854490456110),(2099,59380406329385),(2101,572009935274688588),(2112,123709555384467),(2114,69219305198682468769243342),(2116,97927160843884165750923334),(2120,11006279731),(2121,69824290562056),(2122,4990062091780815136696132941717512),(2125,77380144857964064479494320),(2127,12550701108),(2129,572019281995685910),(2130,123709488275657),(2131,463918594066292761),(2134,70126220951342271513641092),(2137,16577232948),(2139,1824027674583597088),(2140,216195324518277127),(2144,8412688192242478899332),(2146,4169324478868675223593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc201cc1210fc5 0x17242cc405b84a2 0x3460488148816f 0x35e2a185472109) (w 0xefc0068d1117f9 0x284c310902f0b76 0x172433f857f03c2 0x283c14d89e081bf)) (q (w 0x13bc364844281e3 0x3f600588aa81e7 0x4061298d6104ad 0x41618e83250e79) (w 0xe2c20383b314e9 0x33ca093c6250112 0x340448219173a 0xee46714089889e))) (q (q (w 0x52e2b881448257 0x13c423983b31751 0x71432781fe82ab 0x151c81b80d682bb) (w 0x3408f8ca081af 0x84478d821882cb 0xb242c481bc8303 0x15fc05b4193946a)) (q (w 0x7842e485ba816f 0x5b402841b18afe 0x6e62928d4c80a3 0x18ec84486011279) (w 0x3c41b041c38c7a 0x3a9479840f18d96 0x72e3638510838b 0x15c20e9c61d1a2d)))) (q (q (q (w 0x42044ce41198232 0x5fc2038945124a 0x17e20fccfab09ea 0x82e10c85990536) (w 0x346407a810b0db1 0x2d0c39e894f0d2e 0x15dc3e642138a5e 0x89e7788aba8437)) (q (w 0x8de42d809510f9 0x243211dc2550b5d 0x32127c4030c32 0x14cc6034251a182) (w 0x3a340f842538a5e 0x37ac08041f18e7a 0x2ba44324101856a 0x53c566871084af))) (q (q (w 0x2cf418285311162 0x3bc49d80170d16 0x16945e04017856a 0x181429b86a4829f) (w 0xa3e33e81b084ff 0x3da2151c655138d 0x2012153cc1b0a5a 0x204408402b8056)) (q (w 0x133c78840819012 0x3ec3ff42af9962 0xafe010880681f7 0x16cc102c3330409) (w 0x19bc163828920a6 0x78419f8a350556 0xabc40688010f9a 0x30cc29682bf00da))))) (q (q (q (q (w 0x3ec1e780810042 0x4a4024820480db 0x19bc16382c90512 0xcfc51a8a6303c2) (w 0x5b4400880d0f9a 0x8407d806d02de 0x2c7a024c80f0102 0x20ca036c465218a)) (q (w 0x201a036c06d01aa 0x2d0c03682e101aa 0x8400484b70d42 0x239a024c0490102) (w 0x39cc692855d01de 0x124407406d81ea 0x8c40998d188093 0xf7c2978b170496))) (q (q (w 0x203c1d184651a3e 0x1240408021100e 0x11545c840499012 0x1243f14081873e) (w 0x179c13b863c8093 0x3bb46f88b431a6e 0x9ac38e817300aa 0x35623282b506f6)) (q (w 0xdec12e810f05cd 0x2df447540fb856a 0x3acc3b586f90872 0x543c0877d0386) (w 0x1a247d9401587be 0x2ce49981010166 0x17240d889890b2d 0x201a080c67d0afe)))) (q (q (q (w 0x1240c7812998da 0x70e63688048267 0xbca102c2b515c5 0x3f4049424b83b2) (w 0x3f633c823c8127 0x4cc1e7832d1021 0x1e0454a83dc847b 0x3c27e82779d66)) (q (w 0x11742f381468513 0x3c14482770d0e 0x89a0a3c08100d6 0x3d1c54442778bc6) (w 0xabe07e87fe8513 0x11a451483690201 0x6a2080c7d1108e 0x114255894b053a))) (q (q (w 0x34f430e8dff0016 0x17240d88cef122e 0x78433a857f035e 0x1166fe82ae8017) (w 0x6a64168a990f9d 0xa763ee8a991091 0x1b7c741875714a1 0x40402a85e31f76)) (q (w 0x2a643e640558fa2 0x37f40d4829d00aa 0x25c4004055808a 0x154763880d0016) (w 0xf3c07a80ef008a 0x8f400484c90092 0x380c43c400b8266 0x1ac3ee8a791136)))))) (q (q (q (q (q (w 0x1140d087cc808b 0x51a022c00b079e 0xc5c55580558f16 0x3bc07a86a113b6) (w 0x24a04bc18d0d8e 0x112049c0a10146 0x4cc11e800b012e 0xb4c02a40458092)) (q (w 0x3d40358e431c06 0x2c0228b1d01de 0x2e099823d0d42 0xa22022c995147d) (w 0xc740ac40498262 0x128c30086031d1e 0x276468c80450cb6 0x12202ac3a3147e))) (q (q (w 0x3c02a80f504ee 0x203c00581330746 0x22344f388d48017 0x25e5a18a2680ab) (w 0x196c5a18d371405 0x169420080f51d92 0x35cc1d183a91f1a 0x2e00587e28143)) (q (w 0x1cc406d850b0e1d 0x75418c8bd3167a 0xc7c17f80b31d1a 0x27f2051c2b505ca) (w 0x1a8c252810f1da2 0x394449d85e7032e 0x194a059c683056a 0x2aac05940db85a6)))) (q (q (q (w 0xa9a059c43b01b6 0x201a06dc16d08ce 0x8441e41018076 0x19bc240410f9066) (w 0x28241088aa30c42 0x4c60f085cd0552 0x8443541339002 0x78470f41479102)) (q (w 0x68632d8b8a831b 0x19ac4dd81bf0da9 0x23520d4c52d0cce 0x7563418b930c1a) (w 0x7544d28fc90f71 0x20241028683084e 0x3942102c00b0c5a 0x1ffa11ec3250bda))) (q (q (w 0x4cc4034205840a 0x2c1028393101a 0x2c0c3cf81fe8267 0x2d0c02a42058d06) (w 0x18b40358205133e 0x4ce099800b040b 0x1b24144cb131fcd 0xe4c0c785571002)) (q (w 0x4ce403800b0266 0x4ca14ecdc11001 0x14d426542a79d8e 0xa9c0998809101a) (w 0x125c5de8dbc8267 0xa7409942af8b76 0x2c102800b054e 0x8442141338726))))) (q (q (q (q (w 0x4c44374205909a 0x36a098c5cd0ef2 0x4cc080406780ce 0x219c010887681b7) (w 0x17341558ec6853b 0xf3c40688011022 0x36c26481330016 0x4cc408426184c2)) (q (w 0x426c14f87fc854f 0x6c42dd895f0cce 0x26046fe87ff03c2 0xa9c33a86130d86) (w 0x2c130880d0b9a 0x66453741b181b6 0x20043e3880a84c3 0x1b40b68b4304c2))) (q (q (w 0x2034408880900d6 0x4cc06d84c9079e 0x98600581b10c5a 0x2dec40581a91d35) (w 0x1ffc40087c715f2 0x203440886130d86 0x2c1e7809704c2 0x36c0d884c90266)) (q (w 0x1b60b7806c8353 0x2a9a130c01f1c99 0x405a0d0c1990342 0x144058525093a) (w 0x9840d081691022 0x3bc406806d1012 0x6a4190809701ea 0x36c26481b100d6)))) (q (q (q (w 0x1b600583cf0266 0x396200bc31d002d 0x280415a9001056a 0xe9c0a74097802e) (w 0x36e3a086df111a 0x2d0c06d86831a59 0x1b407780f50cc2 0x3bc10e40db9012)) (q (w 0xad48008a0101ea 0xa246e088308267 0x201c364813301f2 0x1b400580db0aae) (w 0x4041c981011002 0x10dc11d87ba81b7 0x28fc4ec86570946 0x4ce6b983a3113e))) (q (q (w 0x42c0248fc91025 0x28407a8dfd0266 0x36c00783a30c5a 0x1972085c06d0016) (w 0x12d4024414f894e 0x1034050813301ea 0x3d140078b911ec2 0x1b408580db0746)) (q (w 0x2e3f1800b0c5a 0x1a0c1f0836d0d51 0x28cc173406d88ce 0x28aa050c2b51cbe) (w 0x22c449d82ff0b26 0xb2477040db8642 0x672085c67f0246 0xdbc46a41338af6))))))) (q (q (q (q (q (q (w 0x6a615a8d368343 0x1140078a2b0e05 0x116c57983d88363 0x1a0c0898940843b) (w 0x5cc034806c8227 0x1d0438d87b903aa 0x66472f8f150e72 0x2c0c3cf894c80db)) (q (w 0x93c1c641738d06 0x405c2e284771922 0x57447241d58d86 0x169440b81e300d2) (w 0x66472f8a0283c7 0xea42d28cb303c6 0x78e1d1800f1f1a 0x305c79d8bdb1c61))) (q (q (w 0x1d0c3b783a3001e 0xf641eb83de8477 0x1d0438f823b08b6 0x1a440b424f8746) (w 0x78c099899f0226 0x3c7c683a90b4a 0x9bc1a841138746 0x1a6c3078d788267)) (q (w 0x8ec3a183fb0f86 0x38ca089c1131686 0x16f45188aa706ea 0x2b4c31e41138226) (w 0x8ee23e8ba683c7 0x98643e802110d1 0xa260d790330019 0xa7e43680211105)))) (q (q (q (w 0x2f540df852d1789 0x415c14442a79286 0x322c69542898afe 0xaae2e7857f0512) (w 0x235448488d312a1 0x280417f81f0858f 0x3d43418427002e 0x2e945938c62802f)) (q (w 0x203440387ff09d2 0x5c402800b1006 0x216a00bccb301f2 0x4020f8c8510042) (w 0xaac0c942cd802e 0x204440087ff0327 0x20346fe88030557 0xb3e0058017059a))) (q (q (w 0xb3c168c00510c9 0x3a2c00b82cd001e 0x25e04b8100802f 0x242420085eb044d) (w 0x399441b8a3d0e86 0x12cc5b142cd8d06 0x23dc00689ef0246 0x341c40384e9024e)) (q (w 0x2d0c16641279002 0x2540938837047a 0x200c04b8cc3101e 0x4040c7800b002e) (w 0x360c0a640979d16 0x14bc25186850a1a 0x49c4a781e2824f 0x1b7438a87450516))))) (q (q (q (q (w 0x2aba093c7430e82 0x3b2409b83ab0cae 0x3d46a28c610dc6 0x3a545bc414d81de) (w 0x3d460c89d90dc6 0x5340978ecf01de 0x253c192869e83c7 0x2d0c0f18603024e)) (q (w 0x5340b6812f1d9e 0x49e00b809706b6 0x5362998f610abd 0xa2e40180951015) (w 0x142166cc051e15 0x3a8c07a86e318c2 0x1d4414540519796 0x15742b0852f16a2))) (q (q (w 0x32cc168814d00a2 0x2de2028c80f001e 0xa2c72382270bd6 0x2d0c07780f5101e) (w 0x89e35c8d2c829b 0xa2c2bd82cd0299 0x1440978ecf044e 0x203c0078cb305a2)) (q (w 0x5c04b800b024e 0x99440340179d16 0x2c401880900a3 0x1204bc0f9002e) (w 0x211443b88350326 0x20ba093c87310a6 0x215c41f885b125a 0x2c4c0e58810829b)))) (q (q (q (w 0x416c3ff41939002 0x2024145c801044f 0x14b41f58ff2859b 0xa2426581bd098e) (w 0x20342e787ff0a4a 0x201440084f31626 0x3e44048dfd065a 0x20320dec017012e)) (q (w 0x37f4093814d0556 0x3e431681bd05a2 0x49e0058017012e 0x5c0938dfd0599) (w 0x306472e4127812e 0x1a0c6d985ff1d1e 0x5366fe82cd0752 0x20fc42d80fd105d))) (q (q (w 0x3c16888090326 0x3f60a68dfd0c5a 0x2be458983d114f9 0x203c145884510ee) (w 0x49c0a68dfd01fa 0x25e00b800b012e 0x20f407ec1850395 0xda46114127a0b6)) (q (w 0x149466384c71016 0x200c00782d109e6 0x202a0a6c58b1012 0x2e120c9c525198e) (w 0x149440881b9153e 0x6e6407852309e6 0x202400782d11006 0x25c00b814d0726)))))) (q (q (q (q (q (w 0x14440140978016 0x14607c80970016 0x202204bd0a5100d 0x204200bc01700a2) (w 0x25c4014051800a 0x1aa204bc18f0016 0x419c72f87410bd6 0x1a0c405819902e6)) (q (w 0x3e411e880a81f3 0x53640780951012 0x6f64338b43058d 0x6f46a580f91011) (w 0x3e6341814d138e 0x16f43a6890914f5 0x8f472f80551cca 0x536341819902e6))) (q (q (w 0x25c00b80f9031d 0x280a04bc00b1006 0x397c02a90550bd6 0x6640b9823d20ce) (w 0x20dc82d884680ab 0x1541c9880f012a 0x2544499894e80ab 0x2d0c20490550852)) (q (w 0x30ac291880b18d6 0x1566fe868300aa 0x3e629d8c5f1db1 0x25c40180551c71) (w 0x25c5f6800b002e 0x355204bc10100ab 0x49c40041738546 0x299400782d11bfa)))) (q (q (q (w 0x202c04a880e824f 0x200c00782d1024e 0x2c00b8055012e 0x5c6158192824f) (w 0x15404b800f05a2 0x49e0058803024e 0x136190804d10e1 0x21d43da816f003d)) (q (w 0xd34532804d012a 0x20040938097002e 0x349436c827a803f 0x1940b680f50402) (w 0x2be46ec88090f9a 0xc5c6fe801f0d8a 0x3bc72f88111f9a 0x25c02a80170332))) (q (q (w 0x254405880f024e 0x14826401f901e 0x2c00f8802809b 0x7e02a8097009a) (w 0x3dd40f186310d3d 0x2034381819702e6 0x39bc07781351686 0x202c06387030322)) (q (w 0x13400f82771012 0x5c04b8055024e 0x135c2998212809b 0x9cc5628d05006e) (w 0x4bc09a820103fa 0x31c07a80ef05a6 0x1340b98dfd063a 0x25c093801f1012))))) (q (q (q (q (w 0x1f8c0058803002e 0x11042588f6e8017 0x5e276867b1476 0x277c6b78bb11a7d) (w 0xde7fd800a803f 0x81a026cd231919 0xea02ac1430236 0x3cc00540658726)) (q (w 0x8ea04bc0651002 0x203a063c0910b9e 0x34204bc807012e 0x25c40440d189e2) (w 0x484817814a812f 0x3be00584ef03c2 0x1ffa063c9ed018d 0x3be403880d01de))) (q (q (w 0x31c07780a31005 0x201c0058097101a 0x5fc02a8800812f 0x201c04b800b09de) (w 0x3204bc8070076 0x209c10783c5034e 0x19bc82585710536 0x2ddc714902f1146)) (q (w 0x7840908b5900ae 0x202202bc00b0042 0x152c0264097812e 0x154005404d88ee) (w 0x2c44a880080ab 0x24469740a38ffe 0x2c1a18810818f 0x202c478880281df)))) (q (q (q (w 0x232c0b340f58f9a 0x37fc6868216824f 0xa3c6778099088e 0x15fc2e4867d03c2) (w 0xde01b8808825f 0x136361804d0959 0x2a097c37f025d 0x19d440841358286)) (q (w 0x3c01b88048297 0x32740a24037812e 0x12a464a87ff0242 0x25e005880709d6) (w 0x13243ff80ef025d 0x6343ff412f812e 0xdc2e4812f02e7 0x2f1a097c0970b42))) (q (q (w 0x119449f808b189a 0x202c40780f50642 0x3bc0f0800b1006 0x4bc2d080370ffe) (w 0x74c695408b8726 0xef449288111bf6 0x2443ff81e10cfa 0x5cc04585cf0016)) (q (w 0xdc04b808b0b9e 0x4b405f408b8b42 0x22c25b80978016 0x4b451582d48117) (w 0x12a481a40bf8016 0x13ac02a40ef89d6 0x9ac11840f5900e 0xdc005812d01aa)))))))) (q (q (q (q (q (q (q (w 0xad408880be81ab 0x352097c8b10223 0x200206ac03706f6 0x1741f041738116) (w 0x29341b3418d88ce 0x354401418f8552 0xc5c0be818f101e 0x12dc0458101025e)) (q (w 0x4be00581730b42 0x13dc15a86b105cd 0x4be045812f0016 0x2042078c0f11079) (w 0x4bc0b987ff184e 0x15a0c7c4c90016 0x2f4098886f01be 0x4bc0c7810f040a))) (q (q (w 0xdc659808b0016 0x5f402a40578b42 0x5f407a800a80ab 0x15e005817300ae) (w 0x22e0028cb32099 0x15c2d08037100e 0xa9a06fc03b017b 0x2f402385cf0772)) (q (w 0x37c2d0803700ae 0x11c5ac87fe81bf 0xdc02b80df017a 0x200202bc00b0b42) (w 0x21fa04bc4b7012e 0x220442b80d514aa 0x2f61a680570016 0x4b408887731629)))) (q (q (q (w 0x203a06acea70016 0xb9c752837b14aa 0x204408282b50016 0x12dc05e8ddb01aa) (w 0x4d205ec0971006 0x2c0c584f506ee 0x201c04b80bd1012 0x2447728096817b)) (q (w 0x4d204bc00b017a 0x2f600581490232 0x94a06ac0571019 0xe8c44f8d19143e) (w 0x2fc15b8dd081bf 0x2fec12a80df0b0a 0x15ec0ce8d7b1462 0x37e19084b71006))) (q (q (w 0xb454480cf01fd 0x6c4067c0d90002 0x2c09683a3008a 0xc8425b80df1006) (w 0x37e04b880101aa 0x1ffc07ac17f0179 0x37c404800b09ea 0x25c3ff40df812e)) (q (w 0x2f40b48d0a81ff 0x37c400800b09ee 0x295400540bd81fe 0x414a06fc0bd1022) (w 0x14b432b85fd19f6 0xe8c44f8a3f13b2 0x46645f84908223 0xcfc08181111005))))) (q (q (q (q (w 0xe540da40d581aa 0xa6c0d382190bb2 0x3406a8cc51c2a 0x317419e833f0ae2) (w 0x3c206ac00b00ae 0x39cc10e8169062e 0x11941ad898b002a 0x216c44183a31f82)) (q (w 0x15c06f80d51102 0x22544048097096e 0x5600580bd01fe 0x2f400a80911dc9) (w 0x32cc00ac8070016 0x2f60d481a0812f 0xdc1c9882d107e 0x200a04bc015012e))) (q (q (w 0xdc40480a3017a 0x25c1a680151966 0x3b9448c8014806f 0xde00580370122) (w 0x202400584f501e9 0x201c01b80151966 0x36c3ff401583ee 0x1324400800b025a)) (q (w 0x13c402a4037802a 0x2a04bc0150016 0x13ac02ac01500aa 0x2c00a8097008e) (w 0x13bc4044097806e 0x5400580550147 0x51201bc037012e 0xdc09084f10122)))) (q (q (q (w 0x3cda02ac0150016 0x13ac09a8c5b027a 0xdc0908057008e 0xd2a023c0150016) (w 0x40bc07682f503b2 0x25e33f82c90962 0x19fc02b8c2d0ae1 0x5400580370242)) (q (w 0x154023880880af 0x15c4828e20817b 0x540058037017a 0x11c0518055008e) (w 0x5600a800b00aa 0x37ec1f8843f1b85 0xde1dc8b610716 0x2002023c9cd0f99))) (q (q (w 0x21c295405580ca 0x1ffc2e0801480af 0x17fc00f801480cb 0x196032880c803f) (w 0x112c28c8b870735 0x2d144fc85151a02 0x19ec2788007023e 0xdc5af40078772)) (q (w 0x1c02b8cdd001a 0x1ffc005802109e2 0x154079803780ca 0x7c40640578016) (w 0x2c02b880f09e2 0x7e26481010ffe 0x13c43d68be10019 0x27b423e800b19ba)))))) (q (q (q (q (q (w 0xda43d3880a80af 0x15c4078bad0f7e 0x2c00a802109e2 0xdc00f89ed08fa) (w 0x1542788c1e803f 0x3ba00fc01f0016 0x12a433d8ca118de 0x30ac036403789d6)) (q (w 0xdc48f8c691016 0x8400a812d1006 0x168400f8055069a 0x4042ab800b09d6) (w 0x5422680650992 0x40e4615880e80af 0x3fdc06b84091016 0x328407788bd1012))) (q (q (w 0x19433d8055002a 0x15c254800b09d6 0x3eb4364880e80db 0x3f1c40584091856) (w 0x340c589e918d2 0x154036811b1012 0x1942548c95002a 0x201402b800b09d6)) (q (w 0x31ba02bc7ff12fe 0x13ac25489c51942 0x155c01581210cfe 0x15c00f80210016) (w 0x13bc0a1401f9012 0x48402a801f0316 0x39400fc00b00ae 0x20042df80148057)))) (q (q (q (w 0xdd437986f680ab 0x2a9c3d4865b0572 0x54005812d0332 0x15602a87fe80af) (w 0x196005812d0141 0xad445882ff017d 0x21e00f880680db 0x202c050c3290015)) (q (w 0x203433a878c8147 0x15e405ec8111006 0x250c00c81bf0b1e 0x228408282e71d4a) (w 0x28c0cc85c11dae 0x21c6598015056a 0x6345ad40bf901e 0xb9c75280191dc6))) (q (q (w 0x113415a831d020a 0xad4450806d002a 0xd3404380bf002a 0x924405406d896e) (w 0x1b407d80bf9006 0x21c005812d002a 0x540368c2b096e 0x203c6c2880280db)) (q (w 0xf8422f8b5a81ab 0x640318ee32126 0x386c32e825d0946 0x19439e87430efe) (w 0x6843418f15056a 0x2c0968015089a 0x17ac266815880cb 0x6648338e5f20aa))))) (q (q (q (q (w 0xd3425b80d500ca 0x1b4404844d056a 0x19604380151e2a 0x4b405f81a10165) (w 0x54615844d096e 0x19604380650016 0x1b244088a151a85 0x203c00584f50316)) (q (w 0x154032806d1012 0x226c292821a8167 0x2c27a80151016 0x2c05f88110d8e) (w 0x540598c2b00ca 0x1ffc02a806d1012 0x196c6aa824e80ab 0x19650282551686))) (q (q (w 0x15602a8e39010d 0x1892036c1871879 0x504492838b15ee 0x2ce27b808d811a) (w 0x3560be84f70dfd 0x7e206bcff91d25 0xc8402340db8a4a 0x3c22023c0151012)) (q (w 0x44c13c8ee3019e 0xb841d180450266 0x4b4190800f00aa 0x11600a80870016) (w 0x111422489b719c1 0x380477d847b03ce 0x2034067c613202e 0x9240bd801f1022)))) (q (q (q (w 0x284022880f0016 0x1544048cb30b02 0x2152022c047010e 0x15400a8a650166) (w 0x202a059c00b02f6 0x3c02280b300ae 0x3f7402380870642 0x1acc3ee4045802a)) (q (w 0x9bc53587d30226 0xfc11583510506 0x36c331881f0612 0x3a4c2608925001a) (w 0x14948408ff9072a 0xd3402a817f1f56 0x13d41908087002a 0xfe0058249008a))) (q (q (w 0x285459585450811 0xfc40540458d86 0x547ee801514ca 0x11e3628952807f) (w 0xf7c5aa83a30469 0x311c233806906d2 0x5402a800b025a 0x11c3e840b3810e)) (q (w 0x236402a88110166 0x284015880f0016 0x2042059c809007e 0x19478e40df8056) (w 0x54005812d110a 0x33c11a4065810e 0x15400f812d01be 0x1604032800b02f6))))))) (q (q (q (q (q (q (w 0x40c62b894a819f 0x2c46278bff0542 0x15419f800b010e 0x4743358ca88163) (w 0xcac3b28a2f03ce 0x15fc058833313ea 0x212c43f8679067e 0xac03280cf1106)) (q (w 0x5ec2c08055003e 0x11c40040658016 0x203c005817b1022 0x2cc05080650a6a) (w 0x202401f808700aa 0x1f32023c00b0492 0x542c080a31136 0xa5425e894a80cb))) (q (q (w 0x27408c84910afe 0x4ec088800d101a 0xcf40418103023a 0x2044400806d15f2) (w 0x2846598c530a5a 0x924023862d00ca 0x202401f805505c2 0x216a023c00b010e)) (q (w 0x3543628855029a 0x203c46c880112a6 0x19600a80550016 0x26c460582711bad) (w 0x1a41b68fbf1c06 0x1f444238c4708ce 0x54043805505c2 0x154526895280d3)))) (q (q (q (w 0xac46c8069101e 0x19601f800b00ca 0x5ec41f88c50119 0x1b14659885a80d3) (w 0x203c034833901aa 0x2c043800f00aa 0x59c7e98d2a80db 0x2002041c09f054a)) (q (w 0x20c4f0408d807e 0xc5c537835d009e 0x21f40cc80571cbe 0xfc00782ad0d8a) (w 0x5ec05a8015010e 0x20e02a800b0672 0xa840fd81bf0189 0xc5c59b826d1596))) (q (q (w 0x21ec441819900ae 0x1b4046802b0106 0x3c02a806502f6 0x11c0058809007e) (w 0x30da015c015010e 0x3543e98a7f12e6 0x15431680151002 0x30ac42a40658016)) (q (w 0x2c032806901aa 0x54043800f00aa 0x195c2998d7e80cb 0x393c72f858d09aa) (w 0x66459485e319b6 0x202c2328087002a 0xfc023802b00ca 0x145c2aa402b9012))))) (q (q (q (q (w 0xfcc33e8c89008a 0x203c42485790912 0x30ac2de858f1206 0x292c41f81991f9a) (w 0x155c00a800f003e 0xda4292817f09ea 0x1540058be71f56 0x7e043803f0056)) (q (w 0x11dc4268a430add 0x5fc27a80d7153e 0x2c5f385251f56 0x11e01f802b00aa) (w 0x211c02b8317024d 0x15e04383cf001e 0x36c425889b0fa1 0x7c02b80d7008e))) (q (q (w 0x547d5852517ce 0xac0bf84f500aa 0x3c402803f0016 0x42cc0b2400b810e) (w 0x13ac1248b4d1972 0x560058c770952 0x19ec64a83bf0c45 0xae0908760803f)) (q (w 0x1c1413c82690dad 0xaec0718115006a 0x182c17282eb074e 0x2c3c30481c916de) (w 0x11e00581ea807f 0x1d8c5308e930452 0x19ec2bf8f4d0596 0x2a8405440558016)))) (q (q (q (w 0x2c7bf8675035e 0x171c6ad83ee80af 0x2c2bf838909e6 0x4dc00c804880cb) (w 0x1260358f450746 0x32034c7e10019 0x335410588e91482 0x2dc0d789e3083e)) (q (w 0x2d3433d857f0b92 0x2c668406d8016 0x21e6a588028107 0x1024006850f19ad) (w 0x23663b90b30fc2 0x27600a84eb11da 0x13ac47680410119 0x2c5a687e3002a))) (q (q (w 0x2c5a6809c802b 0x5440340418082 0x23600581de802b 0x1f8a00accb30029) (w 0x286404809d9ff6 0x2c23c4015802a 0x13cc23e83ee8147 0x2c1c485d518d6)) (q (w 0xffc6f187288153 0x22d4653852d062e 0x2c600584eb111a 0x247c32280ef2005) (w 0x17841ff85951bc6 0x329c058852d0bfa 0x92444688d512a2 0x2c625484eb18ee)))))) (q (q (q (q (q (w 0x7445f588d310fd 0x22d429685310636 0x31dc44688d512a2 0x5440380b109d6) (w 0x200435085570d9e 0x2ce63688728163 0x2d6446852d17d6 0x34073801f1d25)) (q (w 0x2a4427584a9192a 0x2d627580b518ee 0x14b40bf85251509 0x32046558409111a) (w 0x1a8405a886709ea 0x1fea058c0b1002a 0x70417281fb0566 0xc5c18d805b0de2))) (q (q (w 0x235471388b51b56 0x18f205ac00b0d06 0xd440af831b129e 0x2d429c8607050a) (w 0x1024214888d11aa 0x202427a8cab1902 0x5405888011966 0x166a00ac0a30fc6)) (q (w 0x2d342e480b7060e 0x23440740b18016 0xf7c02e8eb2816b 0xd6c6218d57043a) (w 0x3f0440684650746 0x12dc2c08329016a 0x3fec4048317100e 0xb7c04680b10082)))) (q (q (q (w 0x1060058b4d148e 0x38340098b651b6d 0xa140e48fdb0832 0x25bc324405d8016) (w 0x10f45e48681137e 0x3dfc1c686750c26 0x17147a690171df6 0x1e1c40688110016)) (q (w 0x404264824905c2 0x1e0403181c4816b 0x3aca062cdd5157e 0x179c0628ebf1e26) (w 0x3f046b68f05018b 0x1604407828508ca 0x40419480b5096e 0x189a05ac0150082))) (q (q (w 0x2d605a80cf8016 0x263477580451021 0x203206ac47709ea 0x92406a881103aa) (w 0x13d465584090992 0x1e1c42440d59902 0x3ac06a884d03aa 0x35600584c90492)) (q (w 0x35e3e68dbb1ead 0x5d408181c102a1 0x3a2473e8355135a 0x36e4048eeb050a) (w 0x152c407889b01ad 0x13d465584091022 0x202419480d51902 0x540208101016a))))) (q (q (q (q (w 0x26b451082ea802b 0x2c0db89aa8083 0x5600a87e2816b 0x35600586c713b9) (w 0x35e1758b3505cd 0x2c340b78dab0149 0x352c42c40df8d06 0x39617780e390da)) (q (w 0x215c2fb806d107d 0x327a073cd4b10a6 0x330c07388510baa 0x3943168b4d0b02) (w 0x2002072c1010016 0x1a206fc01501be 0x3c8c108818103b6 0xb842e980df0552))) (q (q (w 0x3994407800b169a 0x1a640485a10d06 0x17dc06fcac91091 0x1a400a8b4d00aa) (w 0x1b442540e78016 0x54073887f0bee 0x15443a40e780d2 0x15603480e710e6)) (q (w 0x39e2fb8ac91085 0x2d34034805510ce 0x2c3202ac00b002a 0x5bc6d58bb9014a) (w 0x15408040698d06 0x29600580de80ab 0x17dc052806d1001 0x2c3168b4d1986)))) (q (q (q (w 0x330c073406d9012 0x1545a6806d10ce 0x2b22036c00b002a 0x2acc10240df8016) (w 0x154036829d01be 0x2c00a8b4d01ca 0x1b6177880e80ab 0x3dec02c81630f01)) (q (w 0x5bc7398dcb026e 0x212202cc10d1d9e 0x2134425805715fa 0x1665f68059021a) (w 0x8440df909105d1 0x4345a685d30552 0x37c02c40e58016 0x5402a8b4d00da))) (q (q (w 0x1e6443940598016 0x21d404a885300ae 0x545f6805910ee 0x8246a2405780aa) (w 0x200202cc16f115a 0x1545a6805901be 0x20240058057002a 0x15e636885080ab)) (q (w 0x15202cc2b305ad 0x16a442b40e78252 0x1a9c65b89ad05d6 0x2162076c10d0d06) (w 0x31e2077c2ef0152 0x36ac17582bb074a 0x3cf435382e7135a 0x2032078c10d0d06))))))))) (q (q (q (q (q (q (q (q (w 0x174c079c811009a 0x155c07780f10f32 0x3cf465b884881eb 0x3cf442440fb8ba6) (w 0x3d407d884d009a 0x203c07785d301ca 0x39602a801501ce 0x1e0c25380590cb9)) (q (w 0xc5c18d90650442 0x259c6618af11266 0x1604341821f111a 0x4040058b4d096e) (w 0x31b406f884280b3 0x1660058b4d00b2 0x428c07685c910ad 0x2c42073c10d01e2))) (q (q (w 0x2d342bf80b70162 0x14941b9880d0016 0x200c3cc810d149e 0x16431680a901ce) (w 0x37c41f40e78aae 0x89411f803c81db 0x107c16e85f9140e 0x172405b80b113c6)) (q (w 0x2c3168b4d0afe 0xf457e80a4807b 0x16408680e701da 0x5402a80e50152) (w 0x1f8201ec00b169a 0xf8c7c740558016 0x215c5b78e4b0f1e 0x424c378405983e2)))) (q (q (q (w 0x7040a388d50f1e 0x1ac09b80310392 0x2c5cf8bdd00b2 0x1e3c512888c80b3) (w 0x2042052c6831c96 0x4dc01881bf1c02 0x2f7405281f100d6 0x160404a80590b42)) (q (w 0x168402c40a98016 0xd4c19180a51a96 0x1604054829f10da 0xd3c4da82e480b3) (w 0x29603581c91c1a 0x200c05280b310d5 0x7044ea40a582de 0x36ac18d834f0de2))) (q (q (w 0x1a0c45a86a72126 0x1684401806b0202 0x21d2052c095014a 0x5bc052886d18da) (w 0x296794805980b2 0x2ba054c1e50201 0x15c42940b180ca 0x2c622835080af)) (q (w 0x2c402b8e430322 0xa14052816f0152 0x4b401e80590c5a 0x134c7834057802a) (w 0x1b642528d951ae2 0x1ac39e810d0eea 0x1e3c7bd8d2517ba 0x166086813717ea))))) (q (q (q (q (w 0x296177827d101d 0x21dc33a86130761 0x3cc054c00b0b8a 0x5bc7a185c5196e) (w 0x203c0528f1f00b2 0xf400a805704fa 0x1e943c2814e80af 0x2354446860d0f72)) (q (w 0x51c02cc6832126 0xc417181c90382 0x2c035813701b2 0x5741168e62814b) (w 0x1ac0e48b311c1a 0x2940b6880d0163 0x2ce2c084b700da 0x25ec0608c490701))) (q (q (w 0x2c405d8e770036 0x1ac0e48b311c1a 0x21aa058c00b0d06 0x2cc40480b118da) (w 0x160425b806d014a 0x16408040a58202 0x36401881c105c6 0x1ac25b8581026e)) (q (w 0x2c05285a100da 0x11c0a981e880b3 0xcc4695805302c2 0x15fc2e280b51e9a) (w 0x2004005867b0596 0x29402c880702d2 0x21c4034053901e 0x15c0f2805280b3)))) (q (q (q (w 0x2f0a043c015007a 0x22d444681cd1cc2 0x11944c28d6d0016 0x1ac34184fd2126) (w 0x201c2d080530ad6 0xf402b8059010e 0x39da029c101002a 0x8e408b840f12f6)) (q (w 0x1ac849868312a2 0x434768858100da 0x3ddc7298dec80b3 0x1b634189650a6a) (w 0x21e42985c7196d 0x21c032c0651005 0x3e4036862d101a 0x429c0868ed100b2))) (q (q (w 0x13f46598eda80db 0x1b4035889b026e 0x1a0c768805901f2 0x14c0868057007a) (w 0x390442b4059802a 0x25411b883f0f8e 0x4342648581101e 0x33fc0a5889080db)) (q (w 0x17142bf838f1ff2 0x155c280880d101e 0x3c7c1e784c9025a 0xf402b805900da) (w 0x2042043c01500a6 0x203c26480a903aa 0x1b478f880d079e 0x14c02b803d010e)))))) (q (q (q (q (q (w 0x59a036c059002a 0x165c49c88d70846 0x21e2bf83890b8e 0x200458d83311006) (w 0xf44ba90a7101a 0x1b4316801500a6 0x3e2204ac00b00ae 0x3a9c6ca80a58016)) (q (w 0x3f443940a98392 0x2c642b88811092 0x6440438aa50625 0x214c4228e6f0662) (w 0x2c4032800b0c5a 0x25431684b70152 0x16400a805300ae 0x2cba032c03d00da))) (q (q (w 0x641398eb30bce 0x119455f8d6d02ee 0x1ac08684b71d9e 0x202400580811e3e) (w 0x15c029806d00ca 0x562c08015007a 0x200440880d50f99 0x19444d8059002a)) (q (w 0x5601e805700da 0xae005867f0055 0x843ff803d8fc6 0x1ffa029c015100e) (w 0x285c54d4057802a 0x32cc40886790f92 0x3ac6818d910366 0x20243f1800b0582)))) (q (q (q (w 0x14e04e805300ae 0xc6a58cc310d5 0x330c42b40598016 0x166005800300b2) (w 0x1640f88d4b100d 0x2e0a02cc2ef01c6 0x1cf406c86fb0e0e 0x2f74725878f026e)) (q (w 0x2004005806b003a 0x1640418b19096e 0x14c00a80570016 0xbbc75d880e802b) (w 0x16602980570106 0x19642c8ff110e9 0x194036c285050d 0x15c041805905de))) (q (q (w 0x2c02b8b191002 0x74024880c80b3 0x2c6440040498016 0xc02480658016) (w 0x5402c8581096e 0x2c02980570106 0x9141c28950802b 0x340428ad88093)) (q (w 0x1fb402487f880a7 0x174c5a68015011a 0x15e00a80050016 0xfdc47980c90929) (w 0x86410a804b1b5e 0x1754048870900a6 0x2c5a687e100f6 0x2c024404b89e2))))) (q (q (q (q (w 0x253c3288bf88093 0x2e0434d869f18a6 0x7c40a388830c6e 0x93418b88b510ca) (w 0x544478a4705be 0x12c5a681d70016 0x2c2ab880700ae 0x1f8c02b80150012)) (q (w 0x332c003800c8013 0x2c2e8857f19ba 0x17440248100800f 0x213c01f88608097) (w 0x399401a405790ca 0x1a0c58786611b56 0xd631681011702 0x1661be8eb71e61))) (q (q (w 0x22d44468ee30646 0x4401a814710ae 0x54316858100ae 0x3ec40d640118016) (w 0x5434186a70bfa 0x31ec40640358016 0x454386877a80af 0x168c15e8585075a)) (q (w 0x2dbc17282eb0c12 0x72401fcb0f007e 0x6445f2880c80f7 0x18b42c080c30096) (w 0x142ab8007100a 0x402003c7ff002a 0x1c0028011006a 0x201c00487ff002a)))) (q (q (q (w 0x2eb402b40078fc6 0x40400a800509e2 0x4600380090fc6 0x254446a8b8111a5) (w 0x4600888068097 0x30c42c8ee300b1 0x36ac18d82c710c6 0x1604341888d116a)) (q (w 0x37ba02bc00b002a 0x37d40e08d491b02 0x10dc7828d6d00ba 0x2e042328c531dc6) (w 0x220c0f882851ba6 0x2c00a800500ae 0x16600a880480af 0x1c004801100ad))) (q (q (w 0x1e3f180cf0ffe 0x1e00380150115 0xff2004c62d00d1 0x272407b8ae1146e) (w 0x3ffc63a842d1c22 0x16400486f50aba 0x26316816f0b02 0x244188049021d)) (q (w 0x174c5a68007002a 0x1412b40098016 0x104c41e4011801e 0x4600280111062) (w 0xbf40e48b931be5 0xd4c3ca8ce70602 0x15e3e0816f06aa 0x1645cf8fb50202))))))) (q (q (q (q (q (q (w 0x44004862d02de 0x263ff8007002a 0x3ed4569874b0519 0x4242b080b90e6e) (w 0x7cc1a98b57045e 0x1760b7835515ea 0x15a040c0590202 0x15e0b78355050a)) (q (w 0x3ed402b8ebb1105 0x1402c8081173e 0x243ff816f002a 0x2600a80070022) (w 0x15742b085310dc1 0x2efc6cb40119726 0x444848bb9022e 0x1604341823912a2))) (q (q (w 0x4600380590c5a 0x44028c01500a1 0x3afc22c40118ffe 0x21243188ae50db2) (w 0x330c46a81cd0f02 0x179c13f8af11212 0x22d44a886830bd2 0x54002884d1096)) (q (w 0x2c23140578016 0x4402c80570103 0x2b9202bc0070012 0x73436c86311d7e) (w 0x22345e18af111aa 0x254413f82390bce 0x2c4078683116a 0x24008805900ae)))) (q (q (q (w 0x540028811000e 0x2c16f40078ffe 0x461b48ae08013 0x389c42e84ef18f5) (w 0x543f682d103be 0x54003885f0016 0x540ef87ec80af 0x2c1c2b740878016)) (q (w 0x1a0c42788c10912 0x5442f817f05a2 0x704828892e8117 0xc8c02d86f102ce) (w 0x223421b83170636 0x22c1e788d5116a 0x15fc075884105a2 0x5fc43188610b8a))) (q (q (w 0x2c00a800710be 0x270c2b1864c80b7 0x326c0f6826304b2 0x185423b87ad076a) (w 0x31541cb8bba8117 0x102404589510bc2 0x217c02d85270a3e 0x21842e282d1000e)) (q (w 0x21c005801510c6 0x543f6886300ae 0x16e00582da80af 0xb5a043c00b05b1) (w 0x2c162408b8016 0x2760058326812b 0xb02054c00b033d 0x2c16140b18016))))) (q (q (q (q (w 0x2d600581a28167 0x266205bc00b1325 0x2c39d40b98016 0x3060058b048177) (w 0x2b2061c00b16cd 0x2c5f740ad8016 0x3560058c7c8193 0x1b92071c00b14b9)) (q (w 0x2c6c840e58016 0x3b60058ac281cf 0x2052077c00b0dcd 0x2c46d40f18016) (w 0x3d60058b2c81e7 0xc4207cc00b11d1 0x2c12340fb8016 0xe005800281fb))) (q (q (w 0x2a1a07fc00b0359 0x2c68141058016 0x44600590108213 0x138a089c00b1631) (w 0x2c09c41158016 0x4660058f4c822f 0xcc2013c00b004d 0x2c84f411d8016)) (q (w 0x4be00590b2824f 0x278a098c00b0399 0x2c5a641338016 0x3ae00580ea826b) (w 0x6aa09cc00b04bd 0x2c00e413d8016 0x51600581a4803b 0x2bb20a3c00b0405)))) (q (q (q (w 0x2c649414b8016 0x53e0058a16829b 0x4920a8c00b0b3d 0x2c03b41258016) (w 0xc6005803080ef 0x14a005c00b07cd 0x4d402a85d50776 0x1402487f880a7)) (q (w 0x2342e98135002a 0x1c404415380ae 0x13bc63d803a82b3 0x416401f8a5a82bb) (w 0x3ac0e48005001e 0x54c0ac815d002a 0xaec584403f80ae 0x19841f18dab0cb6))) (q (q (w 0x1a0c0e48b6f05ca 0xfe01f87e282a7 0x4194728878b0c55 0x4bc39f415d9c22) (w 0x5742d28d970b52 0x14b43058dbf1b56 0xa7c341888d11aa 0x1604264805310b2)) (q (w 0x212c00388750b42 0x3c403813501d6 0x14e01f87f700ae 0x160400281531105) (w 0x1fdc075884b002a 0xfe02b803f00a6 0x235418d832313cd 0xac2029c8b5111a)))))) (q (q (q (q (q (w 0x14c13781c102fe 0xfc0ac808d09de 0x200402b800f0202 0x644045408d81d6) (w 0x3c0468806825f 0xd43f7408d80ae 0x1714026800f0ff2 0xfc02b808d0fea)) (q (w 0xbaa01fc80f02b2 0x8cc07a40318062 0x39440fe824d1aea 0x16ec2f081bf03da) (w 0x15fc00a80ff1c0a 0x2012026c67b0b8a 0x174c09a80150092 0x54c40640498076))) (q (q (w 0x542c08805006a 0x7da01ac03b0092 0xd601a8015802a 0xee01a80811001) (w 0x1edc40684ed18f5 0xec26481590202 0x16040e480308093 0x14f202bc03f0076)) (q (w 0x10242058fd10022 0x185c4678229008e 0x1f0a008c04d0bfa 0x71c0e0860d0e6e) (w 0x1ac84988d50062 0x124401403190ae 0x13240038010808f 0x19ec16581190afe)))) (q (q (q (w 0xc4023806b2126 0xec024805700b2 0x4042c0803f006a 0x1ffc40780150992) (w 0xc608e80868023 0xd64068cc30021 0x2f4c38b80e105cd 0x239420082bb0636)) (q (w 0xfe05982288077 0x88c07e84f90131 0x1664099841f0bf2 0xd42bf867b0b92) (w 0x1a84008862d026a 0x5e00b8802808f 0x215c2768c1d0085 0x18b41a686cd002e))) (q (q (w 0xf6a021c52d0022 0x1ccc00080631d7e 0x141c32e82bd0086 0x1e0c78288d30a0a) (w 0x41940b4815f0ef6 0x39f474483550636 0x235444685530c0e 0x56426486a10b02)) (q (w 0x1a0c02388a7050a 0x5c01a40018022 0x4431681590d42 0x18bc3189094802f) (w 0x235483585fd17b6 0x10e035868309fa 0x10c024c0cf0fc5 0xd42bf867b002e))))) (q (q (q (q (w 0x4402384c9000e 0x25400640018002 0x1440008014800f 0xd9425783668003) (w 0x46363811d030a 0x20c000c0010ffd 0xd3401c80fa802b 0x3ed200bc0010cfe)) (q (w 0x40018873176a 0x3ffc85b4003802a 0x5c07b80b50006 0x392c39e87410e4e) (w 0x742c08bdd0f1e 0xe00a800100b2 0x2c40738aad1a65 0x53c52180010cfe))) (q (q (w 0xd343f180010cfe 0x2ed402940038006 0x1c9c05a87411f6a 0x2f742c080f70e7a) (w 0x1640018e4b0f1e 0x5e00a8001003a 0x5c14290b91f69 0x1cf43a08727016a)) (q (w 0x2f743c78e4b01ee 0x16400e85810006 0x201c02880150002 0x5600780588007) (w 0x52a001c8010006 0x2c4403800301c6 0x1ffa000c0150002 0x522001c80d18f6)))) (q (q (q (w 0x4140a6801582b6 0x13ac25481551766 0x5e00088ed1a56 0x7c08881050029) (w 0x34ac00b8003192a 0x1f8c47684eb0952 0x332001c807101e 0xc40240158b96)) (q (w 0x405680688007 0xe40480031002 0x2e4c4dc8a8d06a9 0x5e341878f0ebe) (w 0x7e73990b70e81 0x202a01ac6a10079 0x7401a80ad002e 0x53400640178002))) (q (q (w 0x10e09e805a807b 0x5e40380170005 0x10c006812301f5 0x10e33f80b1024a) (w 0x1fa200bc0171011 0x210c0158043015a 0x1a840018017108a 0x22dc40140038002)) (q (w 0x5e08f811b001a 0x50c650815b01e5 0x340ad8cc08057 0xac08f811b01aa) (w 0x2a4447684a91a56 0x2b3c406402b89d6 0x1a8401b87ff017e 0x5c00187e30056)))))))) (q (q (q (q (q (q (w 0x406440640178fc6 0x314c030839d0a5a 0xac1b480171316 0x5e00187e31522) (w 0x200c274890f0bed 0x24dc3ff402b8ffe 0xae0b7802b0206 0xa0413a878f003d)) (q (w 0x5c0b7802b06aa 0x202440388050006 0x2b401a40039002 0xc40480010086) (w 0xffc0684003900e 0x3b45dc88031372 0x440587e30d06 0x34d455c896c802f))) (q (q (w 0x1f3440680151006 0x1ffc00b8ca700f6 0x43f1880f1016 0x2dfc83540158006) (w 0x5440440179cd6 0x54484804a802b 0x1743ff40159012 0x544048001015a)) (q (w 0x1b6200ac8010006 0x2dfc11c8bc30262 0x2bc407b8683116a 0xd2405b803c803f) (w 0x4840058147022a 0x49433f86a10fc6 0xae000880a8017 0x14b43f181152029)))) (q (q (q (w 0x417a01ac039111a 0x12dc5ee83870636 0x1a8444685370002 0xd400e8af51c96) (w 0x742ae400b8016 0x2ca40768b50806b 0x202c37a8fff1372 0x7457a80350a6e)) (q (w 0x54001800b0002 0xe40388011012 0x1ab2005c0f90079 0x203a00ac07d03b6) (w 0x202c00a803581de 0x21c05981450452 0x3e406f813d001a 0x85a01bc001023a))) (q (q (w 0x1d405586cb0c86 0x19c3e68b1b18ca 0xa440ed80371006 0x4f40598229001a) (w 0x3e404380f3028a 0x12a435080df023a 0x4f4085800c806f 0x201201cc125028a)) (q (w 0x202400180a3006e 0xf605680a2806f 0x202400080370006 0x11e0518002806f) (w 0xd34405801f1119 0xdc02380030002 0x1ffc01c8008803f 0x2024001801f023a))))) (q (q (q (q (w 0x7e000803c8013 0x160c3ae87a30139 0x3cc42838ae1159a 0x1a5c11c888d20d6) (w 0x2dfc34188b501ee 0xc00f8808806f 0x8a2001c8070012 0x2c0a280b3002a)) (q (w 0x2606f811d0062 0x332479a83b70019 0xcc6fd8ba90982 0x32cc001401589ee) (w 0x54401f80c88007 0x9a00fc5cd0526 0x6ea013ca1d02b6 0x19c45d940338172))) (q (q (w 0x406f8031027a 0x1b441b40318a02 0x24c201cc001108e 0x4346da89ad02f2) (w 0xe0018808807b 0x17c32e84a31525 0xfe36f80bb0336 0x4dc269806b075d)) (q (w 0x349408384a51ae2 0x12a46408910808f 0x2d4c1aa404b89de 0x1a0c3538b5704aa) (w 0x378c6cf851c809b 0x14b4277817f011e 0x200a028c003111a 0x1444034017802e)))) (q (q (q (w 0x4c0168e3680a3 0x7040ff81fb05ca 0x31ec029893104de 0x16840f740138056) (w 0xbdc44680530a5a 0x19fc0908e4b028e 0xc27780b1003a 0xc27780130ffe)) (q (w 0x33c3f1880700a2 0x12a424c8bb68027 0x4c3f1402d8002 0x1e8c0e78a8e8027) (w 0x14c24f857b01ee 0x10dc0268b7f0076 0x1a0c6d588d5111a 0x70c009802b15e2))) (q (q (w 0x994001403b8006 0x2e5409e8126809b 0x25a028c089001a 0x13b435080510246) (w 0xd343ff81250006 0xc636883080a3 0x5a021c34d0086 0x10c00bc0030aae)) (q (w 0x10e01d802b00a2 0x42b2028c9351f69 0xee446689ef0cda 0x14e27685cb0256) (w 0x1d0402980511019 0x1ffc00e878f1c96 0x1a0c3af8003009a 0xc094880480a3)))))) (q (q (q (q (w 0x10c028801700a7 0xee01d802b0026 0x1b24154878912a1 0x122422788010006) (w 0x155c01b40438006 0x4c02680430006 0xaa009c02b0076 0x4e0098053002e)) (q (w 0x27ea00bc03b1001 0x1b240c2811d052e 0xa01bc0030552 0x201c0098017044e) (w 0x13c1368cd28027 0x40c00e813706aa 0x2c433e81e105ee 0x4e009880e802f))) (q (q (w 0x201201dc1830125 0x4c001800f1ff6 0x16a471240438fc6 0x1ffc6da8f771262) (w 0x20040098d1d0056 0xac01e8012809b 0x360c05d865c807b 0x23946dc873d0946)) (q (w 0x15ec07486610752 0x7400b878f101a 0x1d7c01e834d009a 0x5e01580130d06) (w 0x200201bc0370099 0xdc028c00320b6 0xfa00bc043002e 0x3a41d48db91b06)))) (q (w 0x4c341802b0af6 0x29201bc7410e7a 0x1dec01b80471a0a 0x4c692800f0e86) (w 0x6f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,1835135),(2,2089172),(3,12013584516),(4,132504641609768),(5,12617564200),(7,712789),(8,140202833616936),(9,8523743318),(10,72845898158554923308097576),(11,132499674890280),(14,12281454625),(15,132506654408744),(16,2089175),(19,7969952817076759634053),(20,4169319985165457760281),(21,100),(22,609133602681357538043387887768),(23,47832446869511),(24,67707742064259466217586728),(25,1026918582649389097),(26,1966181),(27,2576143335763978908984736848543769),(28,864753257573433385),(29,37389000051368291164940508792081227817),(30,572018729689735193),(32,74357719596934544566444054),(33,8523743256),(34,77077913344504815601451168),(35,98531217826219024204374035),(36,524312),(37,1040455223410860185),(38,864791192537006105),(40,100613837684800),(42,1343635),(45,1458340),(50,1499200),(55,653661659850430338636724617220),(59,990895284061208709),(60,84121834545192),(62,110510113611816),(66,84121834528808),(69,12617924772),(72,110511187370024),(80,14294974488),(81,1581080),(82,378324911237775366),(83,279805582297411218033504231448),(84,1315075283132653572),(86,1026874047126118425),(87,123155503390753),(88,1499315),(91,1548462),(92,1458349),(94,8892348548311711268936),(96,1540279),(97,46180696375300),(98,1260140483446275300565345044389048875093426217),(99,959377232287178792),(100,1458350),(106,13221986438),(107,1819484488980570134),(109,294029388797260214945325910602614611050512),(114,117108324352147),(117,1581209),(119,925797),(120,140200013987863),(125,135252816617622),(128,1032278),(132,1499300),(135,100064014549046),(137,1581239),(139,959350843404001413),(142,1581245),(147,1532068),(151,12617924645),(156,95118494458001),(162,11611185192),(168,1085495065156059176),(177,1787976884512931844),(181,79169199546393),(220,1013427027636633712),(221,1026915284114505769),(238,127005338427432),(240,127005875298344),(262,5608319145300522631185),(293,9076653868811560542248),(296,8412688192242478792836),(297,2555860939762476932879918140325961),(301,123708548259880),(304,125352782102614),(318,4169356009563759124505),(332,132503634845841),(334,123153758814294),(340,132504104607784),(343,4990062092083231689621448895832072),(351,2089046),(360,14228111444),(385,7248289851),(413,140200686117036),(483,123709353959571),(486,117659958190103),(498,990909030104375495),(511,10805780496),(551,132506789158952),(574,123709689569481),(588,1026939476592099475),(590,9408924968811891384480),(617,47834259382294),(657,123709353992393),(671,866596112205286806849086701590),(672,77078097884011393944436902),(690,391859350760849433),(708,110510717607976),(712,59380405968901),(742,132506789404712),(743,128108608430120),(799,1080952431523405889),(878,213858904293420),(885,3252489),(887,3350793),(894,2988701341749629755430),(912,932347388990988431),(929,224854020571180),(934,59380540940324),(936,6778658893),(937,1085491218207924384),(943,67076987822125),(948,463924644199129120),(958,222657145061452),(963,463918595274367017),(967,4362559520),(972,38084963779533401053650969),(981,1148541615004664012),(1040,11945910333),(1045,311994743623349229471658328089),(1100,77077913376038250873282585),(1110,62126769430560),(1111,51682885427222),(1117,508967237810921513),(1120,977365238222061640),(1136,1013427027905683609),(1138,3320765255823988736044),(1147,118761551667401),(1149,140200551833772),(1152,56631627382820),(1169,508963389318815791),(1209,1080989268317151304),(1210,3579060193706555678737),(1234,328793011515498503),(1255,118761685950660),(1259,77077913200374231879483552),(1272,62129655373872),(1320,508966136420106257),(1332,117659959222405),(1355,34155881069802362142638084),(1359,9408924968811891458255),(1370,7047444454062500708488),(1371,27203930345656096844718084),(1378,31131979875570177766735876),(1387,59380540940356),(1408,454903699236659205),(1414,53330676416537),(1417,12953329760),(1424,328785314934104086),(1425,62129185767492),(1426,1837530777152921681),(1428,8523751525),(1433,68916889244808477935108256),(1454,59380406231045),(1483,7584129084),(1489,77078245412924138787963070),(1492,72845750562080487002808360),(1495,132506252427473),(1507,62129185620016),(1509,53331481591825),(1517,884827),(1518,35737148137504),(1524,10133889062),(1531,463926291318824992),(1533,55531914502217),(1536,869289846576922764),(1539,2555860939762476901350322098241609),(1546,123709353959557),(1556,1148550411634352305),(1593,53332421566496),(1594,4362444832),(1600,123709756711065),(1606,9445881521099398504670),(1613,1085494517682479270),(1619,53330676359185),(1647,8892253978219376681096),(1650,70126220906302428560302216),(1666,30829748465705265861550086),(1674,1040435979809603750),(1682,391835709717291015),(1683,51682885427225),(1685,14832804046),(1688,574472188349523076264823423111),(1707,255041945181172799619350069264),(1717,123709555384530),(1718,62127776047145),(1720,47833453633555),(1730,1085491219550249153),(1740,13503584176538181550119),(1786,38085258954455229361668140),(1795,30830929165428868883472390),(1796,3800484190580187258921),(1799,1004423677880828044),(1804,463918594066161671),(1821,1148550411231912081),(1824,56628540153878),(1829,35737282355232),(1848,62127776047141),(1856,328798509677707281),(1872,240189082819664412155060797484),(1880,88512363937800),(1886,4649065948117497135180),(1907,217707664752672),(1908,9408924972109151125670),(1931,454917443333464069),(1932,463922444773285961),(1935,3800421132487614603289),(1939,508963389520404559),(1940,62126769381408),(1946,117112150016204),(1950,463918595274367001),(1981,17593863946245),(1982,110511187370000),(2015,53332421566544),(2021,3210111801432408637444),(2025,7637744768020833730696),(2041,8302034749398523125920),(2044,14698610901),(2045,15101239449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x34143bd80470149 0xda01fcd250e86 0x1d7c00e8e4b0f1e 0x13401e802b0d06) (w 0xde00b8043069a 0x90c0dd403d8092 0x19c4021c0770116 0x3614023c1671666)) (q (w 0x155c5898525023a 0xe02680030002 0xa026c77d01ad 0x10c0b3400380a2) (w 0xc40240438002 0x4c0078037007a 0xcc02d4003802e 0xc40740138002))) (q (q (w 0x1b7439180a88007 0xc594802a802f 0x13042798b328007 0x14940c280430ce2) (w 0x402019c001023a 0xc40840378006 0x56c1db80d4807b 0x11cc00a8ba907f2)) (q (w 0x31c0488ff90812 0x5622784f711ee 0x2f2c2ae8c751d41 0x15ec3c78bf70ed2) (w 0x203c00a87e28087 0x5c2308e7080a3 0x2f6c181801b156e 0x3c9c591874d1246)))) (q (q (q (w 0x3c2bd80510bc6 0x2a7c59187f680a3 0x131c20487f906d2 0x1494291825b1ff2) (w 0x15ec028880909e6 0xdc015800f05a2 0x5c402140518006 0x14602888028087)) (q (w 0x119460382531e31 0x2fec0218d5708a6 0x14405080030af6 0xac01b800f05a2) (w 0x3b9a028c7ff0006 0x3cf402180710dd6 0x5bc5fb81371ef6 0x2022021ce19021a))) (q (q (w 0x14e00180430372 0xc0c00b83230d3d 0x1d34491801b0bc6 0x15ec02985e31646) (w 0xc02187991006 0x3c16880510ffe 0x3e00180370056 0x19e405883450495)) (q (w 0x2c401e80c9002f 0x2c4064400f801e 0x34c40064017802e 0x3fe447b8c150b12) (w 0x34ac1f2401b878e 0x2022021cee91936 0x96c06380150c7e 0x5601e80050fc6))))) (q (q (q (q (w 0x7740ab82af1005 0x3405b813b01ca 0x21403c800b04a2 0x1734309801f009e) (w 0x7e0008675000a 0x7c00080351015 0xf400a800f101a 0x5bc2b240158fc6)) (q (w 0x2024279801a803f 0x12dc40685cf003e 0xdc00787ff000a 0x226200dc015007a) (w 0x2f6c29f40358b9a 0x58c54b84a50f36 0x4344d28f7b0186 0x3af2027c0030bc6))) (q (q (w 0x18f44f88d2708ba 0x13c34f8003069e 0x4405880f0bc6 0x203401a801f1006) (w 0xf40078005096e 0x1ffc00a80370036 0xc00b8880802b 0x23ec0a2805a802f)) (q (w 0x5c0f08d15007a 0x200400a80b1001e 0x1f40a8833a801f 0x113c08e800b06be) (w 0x3ac00480308017 0xaa4362800a8013 0x203c01e800f1006 0x56077802a8017)))) (q (q (q (w 0x3ac018400b8016 0x155c01e8021001e 0xc00582d1079e 0x4400488748017) (w 0x3cf443c4009807a 0x3a008c001106e 0xb4401e80210012 0x2600a80030016)) (q (w 0xf400484b70009 0x2e00182d08013 0x502007ce410011 0x561ff84f71efa) (w 0x7244008ca717d2 0x5e00588030012 0x6e4008ca70011 0x20347be85cb19c9))) (q (q (w 0x23dc7fc840908e6 0x5c00d880309ee 0x202440787e30016 0x9a00bc7ff0146) (w 0x5ec065401b89ee 0x324131801b0fa6 0x9b414180090026 0x30418b801d06ae)) (q (w 0x42405880130046 0x6c41f401f8012 0x4c08b80c1003e 0x23ec17980eb01f6) (w 0xf433c800b0172 0x1f8c00480170162 0x11f43d58ff2802f 0x6e0bf8c8111c2)))))) (q (q (q (q (q (w 0x6c42c8baf0089 0x155c4608c8102fe 0x2c3f18017007a 0x3e007880c802f) (w 0x24056810d0b96 0x2264007401f8002 0x24056810d003e 0xf400b87ff0002)) (q (w 0x2402007c80f1012 0x1e3c0fa8ac50032 0x41c0b78bdd161a 0x2940008009015a) (w 0x202c083816f1a4a 0x660008009015a 0x203405e866d0085 0x6fc052401f8006))) (q (q (w 0x5bc6928019003e 0x5c0568107007a 0x158200fc0010012 0x1a1c47280278ea2) (w 0x2f742bd8bf70cba 0x9c70340318012 0x35c4269880b0062 0x3dec06184a501ba)) (q (w 0x5bc692801f18e6 0x240008017015a 0x203c00781131002 0x3cd2007c8031012) (w 0x14946b58523153e 0x203c01e800f09e6 0x3e00182d11006 0xe640128e0f1745)))) (q (q (q (w 0x102479a84c50d1a 0x1c8200bc0011a56 0x11ec7e980d3013e 0x5e14c8cdf002e) (w 0x1fc03980550019 0x34ac79a84c4801b 0x26c069839908f6 0x5c1a38ab504ce)) (q (w 0x49c14c800d19be 0x1c009400d8002 0x1e004807f00e6 0x4fc53481390375) (w 0xffc3e6800d000e 0x1e1c3f1880d194e 0xafc1e78021069a 0x1ffc00080091012))) (q (q (w 0x11a003c03d001e 0x32a006c0090002 0x9b413187cd07fe 0x45c011835705e6) (w 0x3244108e8111f6 0x64412080fb0026 0x2c41a681090182 0x1f8c004801d0cf2)) (q (w 0x1e01e800f000e 0x4b41e680af1641 0xf400780210012 0xe742a04013800e) (w 0x2c040df880d0af2 0x30c05280191e2e 0x19e40568d251016 0x3c035813701b2))))) (q (q (q (q (w 0x20240008009003a 0x1e0038013007a 0x27c60040138092 0x5a4614811d13ae) (w 0x25d4590880d0f9a 0x20043ff83cd1e3e 0x140424c80090042 0x41e7812d0042)) (q (w 0x4c01088071012 0x194003803d001e 0x203c00182d1000e 0x2ebc0bf8044800f) (w 0x2c3f18c8109ea 0x102009c007007a 0x184c33a8c8d0cce 0x102200bc8af0a5a))) (q (q (w 0x38ec247849d0076 0x5a4096816b0a4a 0x1ac08681370012 0xdc3ff8009079e) (w 0x152433b802c8033 0x64168401f89ce 0x1c01e8013001e 0x20ac40540198006)) (q (w 0x400182e1101a 0xd54137803e8043 0x842d08bdd0f1e 0xb840078013006e) (w 0x660048019003a 0x243ff8e091019 0xcc41640118022 0x7c1e686c3002e)))) (q (q (q (w 0x441e78009025a 0x4b41e7801f100e 0x1c007803d05a2 0x4600180190026) (w 0x20043a980f11d61 0x4401e800900d6 0x1c00780130032 0x11840264007901e)) (q (w 0xc8c0818bdb13e2 0x2e5c00a85e3178e 0x2414287e31016 0x244048ca70002) (w 0xbc2c8806e801f 0x18446cc88ad03fe 0x2c943be86ef0f82 0x22ec5ed89f108c2))) (q (q (w 0x3c42a8973178e 0xdc142862d014e 0x400180091012 0x1a007c0070ffe) (w 0x24007801d1e52 0x1f8a007c00305a2 0x200c01e800f0036 0x2b414e400b8016)) (q (w 0x3e00180090002 0xdc008c27d0ffd 0x2e0058009000e 0x740038f290011) (w 0x4130400b8016 0xa145e380138006 0x56004880908ca 0x2f1c31e80c5106d))))))) (q (q (q (q (w 0x11941428fbf1ada 0x4004800b000e 0x2c0038809002a 0xd345e38038802b) (w 0x2c0038465050a 0x202400a82e10012 0xda456b8880802b 0x21bc27a89cf0096)) (q (w 0xc00982d10ff2 0x36292800c802f 0x4c2f182bf002d 0x1bf200bc007002a) (w 0xc8c6fa80db0382 0x29442ab84f5172e 0x27c431e88bb0606 0x2470482850bc6))) (q (q (w 0x3200cc7e30006 0x1f3c0c48b97062e 0xa1452880190fce 0xac00485e3079e) (w 0x540058007002e 0x22ea00bc00305a2 0x70418180291bea 0x8040ff81950392)) (q (w 0x178c0358285021e 0x4e00980090006 0x5c00980110011 0x32008c00b000e) (w 0x83418b87cb0306 0xf3c14283571ff6 0x2c0038009003a 0xc00882d1002a)))) (q (q (q (w 0x80418b812e801b 0xa14004806b06ae 0x34004801d0162 0x2e003800b0022) (w 0x2c400400d8092 0x71c5ae8fca8023 0x1c08685e305d6 0x34007800d0012)) (q (w 0x42006c7ff0056 0x211a006c00d0226 0x3bc00080090066 0x1c00582d1001a) (w 0xf2000c4b70006 0x1000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h46 h52 h58 h59 h60 h62 h64 h79 h92 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3966 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2812⟩,⟨⟨Z179,Z4153,Z179,Z179⟩,Z1197,Z2050,Z3105⟩,⟨(R (R u10 Z484 10) u14 14),(R u21 Z1456 21),(R Z2274 u124 124),Z3420⟩,⟨(R u78 Z817 78),(R Z1737 u33 33),Z2541,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),Z2851⟩,⟨(R u78 Z288 78),Z1222,(R u57 Z2074 57),Z3211⟩,⟨Z548,(R u62 Z1513 62),(R u78 Z2362 78),Z3475⟩,⟨(R Z906 u17 17),Z1771,Z2594,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2900⟩,⟨(R Z376 u136 136),(R u121 Z1265 121),(R (R Z2166 u74 74) u122 122),Z3263⟩,⟨(R Z613 u74 74),Z1588,(R Z2408 u15 15),Z3524⟩,⟨Z941,Z1809,Z2645,Z3824⟩⟩,⟨⟨⟨Z156,Z4117,Z156,Z156⟩,(R u85 Z1166 85),Z2025,(R u121 Z2936 121)⟩,⟨(R u1 Z417 1),Z1341,Z2220,Z3326⟩,⟨(R u78 (R Z720 u74 74) 78),(R Z1655 u92 92),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3603⟩,⟨Z971,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3972 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2823⟩,⟨Z183,Z1202,Z2054,(R u57 Z3117 57)⟩,⟨Z520,(R u85 Z1481 85),(R u37 Z2290 37),Z3427⟩,⟨Z821,Z1752,Z2560,Z3689⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4041,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1958,(R Z2856 u117 117)⟩,⟨(R (R Z326 u5 5) u15 15),Z1226,(R u121 Z2093 121),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z560 u79 79),Z1527,(R u78 Z2373 78),Z3493⟩,⟨Z922,Z1782,Z2613,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2908⟩,⟨Z399,(R u121 Z1277 121),Z2170,Z3310⟩,⟨(R (R Z617 u74 74) u92 92),Z1601,Z2414,Z3547⟩,⟨Z945,(R Z1814 u97 97),Z2677,Z3868⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,(R u85 Z1170 85),Z2030,(R u121 Z2940 121)⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2251,Z3352⟩,⟨Z777,Z1712,Z2478,Z3633⟩,⟨Z981,Z1853,(R u62 Z2768 62),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z3980 u15 15) u79 79),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1037 u92 92),(R u37 Z1911 37),(R Z2832 u53 53)⟩,⟨Z187,Z1213,Z2058,(R u121 Z3150 121)⟩,⟨Z532,(R u85 Z1490 85),(R u101 Z2310 101),Z3445⟩,⟨Z883,Z1756,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z2863⟩,⟨(R (R Z350 u69 69) u79 79),Z1231,(R u121 Z2106 121),Z3251⟩,⟨(R u10 Z567 10),(R u78 Z1538 78),Z2385,Z3500⟩,⟨Z926,(R Z1791 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z146,Z4104,Z146,Z146⟩,(R u21 Z1133 21),Z2011,(R u57 Z2923 57)⟩,⟨Z403,(R u10 Z1296 10),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u78 Z650 78),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2430 u79 79),Z3555⟩,⟨Z956,Z1819,Z2685,Z3903⟩⟩,⟨⟨⟨Z164,Z4133,Z164,Z164⟩,Z1188,Z2042,(R u121 Z2944 121)⟩,⟨(R u10 Z463 10),(R Z1388 u92 92),Z2258,Z3372⟩,⟨Z797,Z1726,Z2484,Z3642⟩,⟨(R Z988 u81 81),Z1866,Z2791,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4023,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1041 u92 92),(R u101 Z1934 101),Z2840⟩,⟨(R (R Z272 u5 5) u14 14),Z1218,Z2063,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z541,Z1501,(R u101 Z2322 101),Z3469⟩,⟨Z898,(R Z1761 u97 97),(R Z2589 u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u37 Z1974 37),(R (R Z2882 u52 52) u184 184)⟩,⟨Z372,(R u57 Z1245 57),(R u10 Z2126 10),Z3259⟩,⟨Z596,Z1580,Z2394,Z3517⟩,⟨(R Z930 u81 81),Z1799,Z2641,Z3820⟩⟩,⟨⟨⟨Z150,Z4110,Z150,Z150⟩,(R u85 Z1156 85),Z2020,(R u57 Z2927 57)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2205,Z3321⟩,⟨(R u78 Z711 78),Z1636,Z2444,Z3598⟩,⟨Z967,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2694 u124 124),Z3909⟩⟩,⟨⟨⟨Z175,Z4141,Z175,Z175⟩,Z1193,Z2046,(R u121 Z3038 121)⟩,⟨(R u10 Z475 10),(R Z1392 u92 92),Z2267,Z3413⟩,⟨(R (R Z801 u14 14) u15 15),Z1730,Z2488,Z3649⟩,⟨Z1001,Z1870,(R (R Z2803 u117 117) u126 126),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3969 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,(R u101 Z1889 101),Z2813⟩,⟨⟨Z180,Z4164,Z180,Z180⟩,Z1199,Z2051,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z512,(R u21 Z1464 21),(R Z2275 u124 124),Z3422⟩,⟨(R u78 Z818 78),Z1749,Z2547,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z2852⟩,⟨(R u78 Z291 78),Z1223,(R u57 Z2076 57),Z3225⟩,⟨Z554,(R u62 Z1515 62),Z2366,Z3488⟩,⟨(R Z908 u17 17),Z1773,Z2606,Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1988 101),Z2902⟩,⟨(R Z377 u136 136),(R u121 Z1268 121),(R (R Z2167 u74 74) u122 122),Z3298⟩,⟨(R (R Z614 u74 74) u92 92),Z1592,Z2409,Z3525⟩,⟨Z942,Z1810,Z2646,Z3825⟩⟩,⟨⟨⟨Z157,Z4120,Z157,Z157⟩,(R u85 Z1167 85),Z2026,(R u121 Z2937 121)⟩,⟨(R u1 Z420 1),Z1355,Z2221,Z3327⟩,⟨(R u78 Z721 78),Z1656,Z2464,Z3604⟩,⟨Z972,Z1845,(R u62 Z2764 62),(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3973 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z1905,Z2824⟩,⟨Z184,Z1203,Z2055,(R u57 Z3118 57)⟩,⟨Z521,(R u85 Z1482 85),(R u37 Z2291 37),Z3428⟩,⟨Z822,Z1753,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1076,(R u37 Z1959 37),(R Z2858 u117 117)⟩,⟨Z332,Z1227,(R u121 Z2096 121),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z564 u79 79),(R u78 Z1529 78),(R Z2376 u126 126),Z3495⟩,⟨Z923,Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u101 Z1998 101),Z2909⟩,⟨Z400,(R u121 Z1280 121),Z2181,(R (R Z3311 u124 124) u126 126)⟩,⟨Z618,(R Z1603 u79 79),Z2416,Z3550⟩,⟨Z946,(R Z1815 u97 97),Z2679,Z3895⟩⟩,⟨⟨⟨Z161,Z4126,Z161,Z161⟩,(R u85 Z1171 85),Z2031,(R u121 Z2941 121)⟩,⟨(R u65 Z450 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2253,Z3353⟩,⟨Z794,Z1723,Z2479,Z3635⟩,⟨Z982,Z1857,(R u62 Z2770 62),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u37 Z1912 37),Z2837⟩,⟨Z191,Z1215,Z2060,(R (R Z3155 u117 117) u126 126)⟩,⟨(R Z533 u15 15),(R u85 Z1493 85),(R u101 Z2311 101),Z3446⟩,⟨Z894,Z1757,Z2574,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2875⟩,⟨(R (R Z352 u69 69) u79 79),Z1235,(R u121 Z2109 121),Z3252⟩,⟨Z570,(R u78 Z1540 78),Z2387,Z3501⟩,⟨Z927,Z1796,Z2626,Z3816⟩⟩,⟨⟨⟨Z147,Z4105,Z147,Z147⟩,(R u21 Z1141 21),Z2016,(R u57 Z2924 57)⟩,⟨Z404,(R u10 Z1305 10),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u78 Z651 78),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2432 u79 79),Z3557⟩,⟨(R Z957 u17 17),Z1822,Z2686,Z3906⟩⟩,⟨⟨⟨Z172,Z4134,Z172,Z172⟩,Z1189,Z2043,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u10 Z469 10),(R Z1389 u92 92),Z2260,Z3375⟩,⟨(R (R Z798 u14 14) u15 15),Z1727,Z2485,Z3644⟩,⟨Z989,Z1867,Z2792,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u101 Z1935 101),Z2841⟩,⟨(R u78 Z284 78),Z1219,Z2064,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z542,(R u62 Z1504 62),Z2325,Z3470⟩,⟨Z899,(R Z1763 u97 97),(R Z2591 u122 122),Z3753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R Z1983 u167 167),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z373,(R u57 Z1248 57),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3260⟩,⟨Z600,Z1583,Z2399,Z3519⟩,⟨(R Z932 u81 81),Z1800,Z2642,Z3821⟩⟩,⟨⟨⟨Z151,Z4113,Z151,Z151⟩,(R u85 Z1157 85),Z2022,(R u57 Z2928 57)⟩,⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2217,Z3322⟩,⟨(R u78 Z713 78),Z1642,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3599⟩,⟨Z968,(R (R Z1841 u52 52) u164 164),(R Z2697 u124 124),Z3910⟩⟩,⟨⟨⟨Z176,Z4144,Z176,Z176⟩,Z1194,Z2047,(R u121 Z3039 121)⟩,⟨(R u10 Z479 10),Z1393,(R Z2270 u124 124),Z3415⟩,⟨(R u78 Z814 78),Z1732,(R u57 Z2490 57),Z3651⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R (R Z2804 u117 117) u126 126),(R (R Z3963 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3970 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1018,(R u101 Z1891 101),Z2814⟩,⟨Z181,Z1200,Z2052,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z515,(R (R Z1470 u31 31) u157 157),Z2276,Z3424⟩,⟨(R u78 Z819 78),Z1750,Z2548,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R Z2853 u117 117)⟩,⟨(R u78 Z293 78),Z1224,(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z558,(R u62 Z1518 62),(R u78 Z2368 78),Z3489⟩,⟨Z920,Z1774,Z2607,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z2906⟩,⟨Z388,(R u121 Z1271 121),(R (R Z2168 u74 74) u122 122),Z3299⟩,⟨(R (R Z615 u74 74) u92 92),Z1597,Z2411,Z3545⟩,⟨Z943,Z1811,Z2674,Z3854⟩⟩,⟨⟨⟨Z158,Z4123,Z158,Z158⟩,(R u85 Z1168 85),Z2028,(R u121 Z2938 121)⟩,⟨(R u65 Z443 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2222,Z3328⟩,⟨(R u78 (R Z722 u74 74) 78),(R Z1657 u92 92),Z2467,Z3613⟩,⟨Z979,Z1846,Z2765,Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3974 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1031,(R u37 Z1906 37),(R Z2829 u53 53)⟩,⟨Z185,Z1205,Z2056,(R u121 Z3143 121)⟩,⟨Z522,(R u85 Z1487 85),(R (R Z2299 u46 46) u173 173),Z3430⟩,⟨Z823,Z1754,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4050,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2859⟩,⟨Z333,Z1228,(R u121 Z2100 121),Z3246⟩,⟨Z565,(R u78 Z1532 78),Z2382,Z3496⟩,⟨Z924,(R Z1787 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,Z1129,(R u101 Z2000 101),Z2910⟩,⟨Z401,Z1288,Z2183,(R (R Z3312 u124 124) u126 126)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1606,Z2420,Z3551⟩,⟨Z953,(R Z1817 u97 97),Z2680,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z162,Z4129,Z162,Z162⟩,Z1182,Z2034,(R u121 Z2942 121)⟩,⟨(R Z455 u74 74),Z1381,Z2254,Z3357⟩,⟨Z795,Z1724,Z2482,Z3639⟩,⟨(R Z983 u81 81),Z1859,(R u62 Z2771 62),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u92 92),(R u101 Z1932 101),Z2838⟩,⟨Z192,Z1216,Z2061,(R u62 Z3167 62)⟩,⟨(R Z534 u15 15),Z1496,(R u101 Z2313 101),Z3447⟩,⟨Z896,Z1758,Z2583,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u37 Z1971 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z353,(R u57 Z1239 57),(R Z2112 u97 97),Z3257⟩,⟨(R u10 Z576 10),(R u78 Z1543 78),Z2388,Z3505⟩,⟨Z928,Z1797,Z2630,Z3817⟩⟩,⟨⟨⟨Z148,Z4106,Z148,Z148⟩,(R u21 Z1142 21),Z2017,(R u57 Z2925 57)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2434 u79 79),Z3559⟩,⟨(R Z959 u17 17),Z1825,Z2689,Z3907⟩⟩,⟨⟨⟨Z173,Z4137,Z173,Z173⟩,Z1191,Z2044,(R u121 Z3036 121)⟩,⟨(R u10 Z473 10),(R Z1390 u92 92),Z2262,Z3384⟩,⟨(R (R Z799 u14 14) u15 15),Z1728,Z2486,Z3645⟩,⟨Z990,Z1868,Z2795,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u101 Z1936 101),Z2849⟩,⟨Z285,Z1220,(R u57 Z2067 57),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨Z546,(R u62 Z1507 62),Z2356,Z3471⟩,⟨Z901,Z1765,(R Z2592 u122 122),Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z374 u136 136),(R u57 Z1251 57),Z2144,Z3261⟩,⟨Z609,Z1584,(R Z2404 u15 15),Z3521⟩,⟨(R Z934 u81 81),Z1801,Z2643,Z3822⟩⟩,⟨⟨⟨Z154,Z4114,Z154,Z154⟩,(R u85 Z1158 85),Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R Z1339 u74 74) u122 122),Z2218,Z3323⟩,⟨(R u78 (R Z718 u74 74) 78),(R Z1653 u92 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3601⟩,⟨Z969,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2698 u124 124),Z3911⟩⟩,⟨⟨⟨Z177,Z4147,Z177,Z177⟩,Z1195,Z2048,(R u121 Z3040 121)⟩,⟨(R (R u10 Z480 10) u14 14),Z1447,(R Z2272 u124 124),Z3417⟩,⟨(R u78 Z815 78),(R Z1734 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3661⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1875 37),Z2806,(R (R Z3964 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3971 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u101 Z1895 101),Z2815⟩,⟨Z182,Z1201,Z2053,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z516,(R u85 Z1475 85),(R u37 Z2287 37),Z3425⟩,⟨Z820,Z1751,Z2551,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),Z1957,(R Z2855 u117 117)⟩,⟨(R Z296 u69 69),Z1225,(R Z2086 u33 33),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z559 u79 79),(R Z1521 u14 14),(R u78 Z2370 78),Z3491⟩,⟨Z921,Z1775,Z2610,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4071,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2907⟩,⟨Z395,(R u121 Z1274 121),(R (R Z2169 u74 74) u122 122),Z3300⟩,⟨(R Z616 u92 92),(R Z1600 u79 79),Z2413,Z3546⟩,⟨Z944,(R Z1813 u97 97),Z2676,Z3866⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R u85 Z1169 85),Z2029,(R u121 Z2939 121)⟩,⟨(R u65 Z446 65),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2250,Z3351⟩,⟨(R u78 (R Z723 u74 74) 78),(R Z1658 u92 92),Z2473,Z3632⟩,⟨Z980,Z1849,(R u62 Z2767 62),Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3977 u15 15) u79 79),Z35,Z35⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R Z2830 u53 53)⟩,⟨Z186,Z1206,Z2057,(R u121 Z3144 121)⟩,⟨Z528,(R u85 Z1488 85),(R u101 Z2304 101),Z3443⟩,⟨(R Z828 u79 79),Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4053,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2862⟩,⟨Z336,Z1230,(R u121 Z2102 121),Z3247⟩,⟨(R u10 Z566 10),Z1537,Z2383,Z3498⟩,⟨Z925,(R Z1788 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,(R u21 Z1130 21),Z2009,Z2911⟩,⟨Z402,(R u10 Z1294 10),Z2188,(R (R Z3313 u124 124) u126 126)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,Z2425,Z3553⟩,⟨Z954,Z1818,Z2683,Z3902⟩⟩,⟨⟨⟨Z163,Z4132,Z163,Z163⟩,Z1187,Z2035,(R u121 Z2943 121)⟩,⟨(R u10 Z462 10),Z1384,Z2256,Z3359⟩,⟨Z796,Z1725,Z2483,Z3641⟩,⟨(R Z985 u81 81),Z1865,(R Z2776 u53 53),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4019,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1040 u92 92),(R u101 Z1933 101),Z2839⟩,⟨Z193,Z1217,Z2062,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z538 u15 15),Z1500,(R u101 Z2317 101),Z3449⟩,⟨Z897,(R Z1760 u97 97),(R Z2588 u122 122),Z3750⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z370,(R u57 Z1242 57),Z2117,Z3258⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1548 u126 126),Z2390,Z3506⟩,⟨Z929,Z1798,Z2639,Z3818⟩⟩,⟨⟨⟨Z149,Z4107,Z149,Z149⟩,(R (R Z1154 u31 31) u151 151),Z2019,(R u57 Z2926 57)⟩,⟨Z406,(R (R Z1336 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u78 Z707 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3560⟩,⟨(R Z962 u17 17),Z1831,Z2692,Z3908⟩⟩,⟨⟨⟨Z174,Z4140,Z174,Z174⟩,Z1192,Z2045,(R u121 Z3037 121)⟩,⟨(R u10 Z474 10),(R Z1391 u92 92),Z2264,Z3412⟩,⟨(R (R Z800 u14 14) u15 15),Z1729,Z2487,Z3647⟩,⟨Z992,Z1869,Z2798,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u101 Z1937 101),Z2850⟩,⟨(R u78 Z287 78),Z1221,(R u57 Z2070 57),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z547,Z1511,(R u78 Z2359 78),Z3473⟩,⟨(R Z904 u17 17),Z1770,(R Z2593 u122 122),Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4067,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2891⟩,⟨(R Z375 u136 136),(R Z1256 u17 17),(R Z2164 u122 122),Z3262⟩,⟨(R (R Z612 u74 74) u92 92),Z1586,(R Z2406 u15 15),Z3522⟩,⟨Z936,Z1808,Z2644,Z3823⟩⟩,⟨⟨⟨Z155,Z4115,Z155,Z155⟩,(R u85 Z1159 85),Z2024,(R u121 Z2935 121)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2219,Z3325⟩,⟨(R u78 (R Z719 u74 74) 78),(R Z1654 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z970,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2699 u124 124),Z3914⟩⟩,⟨⟨⟨Z178,Z4150,Z178,Z178⟩,Z1196,Z2049,(R u121 Z3041 121)⟩,⟨(R (R u10 Z481 10) u14 14),(R u21 Z1452 21),(R Z2273 u124 124),Z3418⟩,⟨(R u78 Z816 78),(R Z1735 u33 33),(R u121 Z2516 121),Z3663⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1879 37),Z2811,(R (R Z3965 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
