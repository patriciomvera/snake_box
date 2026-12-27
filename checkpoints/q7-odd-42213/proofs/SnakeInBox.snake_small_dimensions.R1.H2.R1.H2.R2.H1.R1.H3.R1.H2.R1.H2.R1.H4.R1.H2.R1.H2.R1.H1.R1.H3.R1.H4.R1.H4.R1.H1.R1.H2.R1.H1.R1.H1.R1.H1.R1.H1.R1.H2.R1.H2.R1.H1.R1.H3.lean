import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691421747) (lf 6510321749) (lf 3211601)) (node (lf 7674566190327676371080) (lf 12953559213) (lf 56631426072614) (lf 139650191573046)) (node (lf 55528357437477) (lf 963883583378350214) (lf 9445818464107209818288) (lf 55528357437477)) (node (lf 1532079) (lf 8855446076609906966728) (lf 3252619) (lf 1532079))) (node (node (lf 13221601413) (lf 32988906012708) (lf 123710025195735) (lf 3285391)) (node (lf 47832446984211) (lf 1581121) (lf 132506789388489) (lf 123159530176596)) (node (lf 125905692565637) (lf 8560262138234951729288) (lf 2056371) (lf 125905692565637)) (node (lf 15906349229) (lf 5704933445) (lf 3326231) (lf 15906349229))) (node (node (lf 13356032135) (lf 1107986675685179542) (lf 53332622934048) (lf 139647641436176)) (node (lf 14563942537) (lf 55531042021381) (lf 132507057627309) (lf 139654083887216)) (node (lf 96218610196615) (lf 14027448519) (lf 8255135803) (lf 96218610196615)) (node (lf 1071953480082833550) (lf 423386199232135190) (lf 3162411) (lf 1071953480082833550))) (node (node (lf 13490004101) (lf 12685107355) (lf 59930162274341) (lf 109962437656616)) (node (lf 120958896832666) (lf 1630279) (lf 140203907735727) (lf 120958896832666)) (node (lf 26391030824968) (lf 1513271053890756624) (lf 1153061709118619886) (lf 26391030824968)) (node (lf 106114751783081) (lf 14564368585) (lf 3350935) (lf 106114751783081)))) (node (node (node (lf 1204357) (lf 3691405331) (lf 14832853205) (lf 3211615)) (node (lf 1204243) (lf 8523358267) (lf 9076870068535266394310) (lf 123158187999296)) (node (lf 29140078338053) (lf 44535120453701) (lf 1007699) (lf 29140078338053)) (node (lf 4094042157) (lf 6107603027) (lf 3350935) (lf 4094042157))) (node (node (lf 2617319431) (lf 101167217918116) (lf 140202833862863) (lf 3187075)) (node (lf 12282159251) (lf 141300197728441) (lf 1080992019110461640) (lf 126458199326806)) (node (lf 1368103) (lf 1695949) (lf 1126035161941164210) (lf 1368103)) (node (lf 3288719399) (lf 990910679573217476) (lf 3293473) (lf 3288719399))) (node (node (lf 40133315338247) (lf 12416639157) (lf 8302034753247350751392) (lf 1572928)) (node (lf 118757994446984) (lf 117111747322053) (lf 1957999) (lf 118757994446984)) (node (lf 127004935774343) (lf 14966972615) (lf 8255283261) (lf 127004935774343)) (node (lf 62125695688745) (lf 9076798002144061571222) (lf 3309867) (lf 62125695688745))) (node (node (lf 147335631970308) (lf 4362575931) (lf 59380406452260) (lf 105565196386356)) (node (lf 158333969637392) (lf 56630687883271) (lf 1080995317645164718) (lf 158333969637392)) (node (lf 6789194545579406164104) (lf 132506252353743) (lf 1148555360443678942) (lf 6789194545579406164104)) (node (lf 132503030849681) (lf 6376104027) (lf 3293509) (lf 132503030849681)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 14832804045) (lf 3228003)) (node (lf 3422740499) (lf 8523309111) (lf 9076870068535266164902) (lf 139650862661696)) (node (lf 10773348927599370608644) (lf 43985364631620) (lf 679987) (lf 10773348927599370608644)) (node (lf 7315365933) (lf 14430150867) (lf 3244301) (lf 7315365933))) (node (node (lf 4765048839) (lf 3691405351) (lf 1144037465621479630) (lf 100065222246416)) (node (lf 14429905047) (lf 1153027620096901280) (lf 1941613) (lf 126458870415456)) (node (lf 56628540153895) (lf 14027432133) (lf 16577781975) (lf 56628540153895)) (node (lf 7449468967) (lf 120960776315076) (lf 3260709) (lf 7449468967))) (node (node (lf 40134926016521) (lf 106115288703145) (lf 9445746396616225063072) (lf 1835104)) (node (lf 118759605141640) (lf 125907571875973) (lf 69826438291503) (lf 118759605141640)) (node (lf 1035923583082487942) (lf 14966972559) (lf 8188035132) (lf 1035923583082487942)) (node (lf 62125695672361) (lf 123709622509781) (lf 3178813) (lf 62125695672361))) (node (node (lf 13758505101) (lf 4362575917) (lf 1044961022799544484) (lf 105565330604086)) (node (lf 12953329809) (lf 118211393167559) (lf 62129722499121) (lf 12953329809)) (node (lf 8560118009301034123400) (lf 132505178579145) (lf 141303419248833) (lf 8560118009301034123400)) (node (lf 106114751766673) (lf 14832853147) (lf 3227975) (lf 106114751766673)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 69825498701911) (lf 3244397)) (node (lf 5704687621) (lf 1432213955031810102) (lf 128108608659625) (lf 125357748158536)) (node (lf 99517145063557) (lf 114912455614661) (lf 2023635) (lf 99517145063557)) (node (lf 15906250925) (lf 14430134419) (lf 3326229) (lf 15906250925))) (node (node (lf 11208351879) (lf 828762948696850582) (lf 53332690051105) (lf 123154966773776)) (node (lf 10805764233) (lf 1613893) (lf 7315693613) (lf 131956697071716)) (node (lf 10846928735012546469894) (lf 14832738501) (lf 1040507) (lf 10846928735012546469894)) (node (lf 16040468655) (lf 51682885648454) (lf 3227943) (lf 16040468655))) (node (node (lf 11342520455) (lf 864792845495992488) (lf 15504023779) (lf 2080894)) (node (lf 14832607387) (lf 125908377182341) (lf 140203907735783) (lf 14832607387)) (node (lf 26940786663433) (lf 53331750363153) (lf 8523735135) (lf 26940786663433)) (node (lf 62126769446953) (lf 15101272279) (lf 3211583) (lf 62126769446953))) (node (node (lf 113811198713999) (lf 12953559227) (lf 56631493189671) (lf 123157516910646)) (node (lf 15100813457) (lf 118210990497927) (lf 62129655382064) (lf 15100813457)) (node (lf 483375) (lf 132505178579089) (lf 3162371) (lf 483375)) (node (lf 132504104607913) (lf 1810525) (lf 3195211) (lf 132504104607913))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 1567305453124927572) (lf 3293521)) (node (lf 7674638256168252850316) (lf 12685058221) (lf 60480052314150) (lf 109964048269376)) (node (lf 29139809902597) (lf 1035941177416278150) (lf 9445818464106941382832) (lf 29139809902597)) (node (lf 12483674284) (lf 8855378520966094717072) (lf 3260675) (lf 12483674284))) (node (node (lf 13221798021) (lf 103916265447589) (lf 140202833862875) (lf 3309935)) (node (lf 47832446984199) (lf 4362575905) (lf 132506789388457) (lf 131955623329876)) (node (lf 125906229436549) (lf 8560262142083443769480) (lf 1859795) (lf 125906229436549)) (node (lf 15906218125) (lf 6241820741) (lf 3277083) (lf 15906218125))) (node (node (lf 7305658333200028598407) (lf 1107986125593821334) (lf 53332622835744) (lf 1376296)) (node (lf 14564139169) (lf 1459212463588810756) (lf 130307497500845) (lf 14564139169)) (node (lf 127005338443943) (lf 14966989007) (lf 17114816731) (lf 127005338443943)) (node (lf 1450033) (lf 119311441649815) (lf 3195179) (lf 1450033))) (node (node (lf 11342585993) (lf 1126003273486450842) (lf 59380406698052) (lf 123156577386536)) (node (lf 120958896832652) (lf 56630687899719) (lf 140203773452495) (lf 120958896832652)) (node (lf 92919941079177) (lf 123709085573321) (lf 1153061709118619870) (lf 92919941079177)) (node (lf 132503030849705) (lf 15101272265) (lf 3178821) (lf 132503030849705)))) (node (node (node (lf 9798992004) (lf 3959840787) (lf 123709890928845) (lf 3277151)) (node (lf 188435) (lf 4362526767) (lf 9076870068535266394278) (lf 125357211287616)) (node (lf 55528894341157) (lf 40136939708425) (lf 1007667) (lf 55528894341157)) (node (lf 7315267629) (lf 5704933395) (lf 3178761) (lf 7315267629))) (node (node (lf 4764803079) (lf 103366241173668) (lf 140202699612375) (lf 3219847)) (node (lf 14429642899) (lf 141300197695649) (lf 1049465172316979368) (lf 131955757547606)) (node (lf 30239724216359) (lf 1794253) (lf 17114783975) (lf 30239724216359)) (node (lf 401455) (lf 120960776315090) (lf 3326241) (lf 401455))) (node (node (lf 40134925950983) (lf 106115288719529) (lf 9445746397716005191840) (lf 1638472)) (node (lf 118759605141654) (lf 125907840344261) (lf 69826572574823) (lf 118759605141654)) (node (lf 127005875364007) (lf 16040714439) (lf 7315628093) (lf 127005875364007)) (node (lf 62126769446959) (lf 9076770979996205891734) (lf 3326251) (lf 62126769446959))) (node (node (lf 9731940485) (lf 4094124085) (lf 130307497435301) (lf 109963242962996)) (node (lf 1319057) (lf 1468220762355195910) (lf 1144046262788145326) (lf 1319057)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 141304358904033) (lf 8560118009301034123428)) (node (lf 106114751766697) (lf 8255168603) (lf 3342661) (lf 106114751766697)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 1826911) (lf 3309923)) (node (lf 10403111059) (lf 8523276335) (lf 9076870067985174806694) (lf 116561655005256)) (node (lf 99517413531813) (lf 40136872591368) (lf 67076786634802) (lf 99517413531813)) (node (lf 3984766962290204639244) (lf 14698586323) (lf 3178773) (lf 3984766962290204639244))) (node (node (lf 10134560903) (lf 3691307031) (lf 1144036915530088654) (lf 105562780467216)) (node (lf 118209782145171) (lf 1153027620096835744) (lf 7584194661) (lf 131956428636256)) (node (lf 56627600613383) (lf 14832771277) (lf 16577781943) (lf 56627600613383)) (node (lf 909359) (lf 1761367) (lf 3309861) (lf 909359))) (node (node (lf 9740061023700435124228) (lf 12953526453) (lf 1859683) (lf 1867876)) (node (lf 155035032051730) (lf 125908377247941) (lf 1648379043718676526) (lf 155035032051730)) (node (lf 1035927981531652230) (lf 16040714383) (lf 7248511036) (lf 1035927981531652230)) (node (lf 35737416605713) (lf 119311441764553) (lf 3244349) (lf 35737416605713))) (node (node (lf 13758472325) (lf 4094074925) (lf 1062975421309026468) (lf 109963377180726)) (node (lf 15100813457) (lf 127007486189767) (lf 62129789829200) (lf 15100813457)) (node (lf 8560118009301034107016) (lf 114912724066449) (lf 141304291786976) (lf 8560118009301034107016)) (node (lf 132504104607917) (lf 14967070931) (lf 3293511) (lf 132504104607917)))) (node (node (node (lf 11074084997) (lf 4094074931) (lf 69825364451415) (lf 3309933)) (node (lf 151736094441476) (lf 1432213955031810094) (lf 132506789404873) (lf 126457259802696)) (node (lf 125906229469349) (lf 8560262142083443769540) (lf 2023603) (lf 125906229469349)) (node (lf 12684992677) (lf 14698569875) (lf 3211543) (lf 12684992677))) (node (node (lf 13355835527) (lf 1107986675685277862) (lf 53332689952801) (lf 125353990062096)) (node (lf 12416458903) (lf 55531042054213) (lf 1639371844329701420) (lf 139653278580836)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 1007707) (lf 10847144907794660253702)) (node (lf 11745419407) (lf 51682885648406) (lf 3260711) (lf 11745419407))) (node (node (lf 13490004103) (lf 499771) (lf 1876069) (lf 98967321215016)) (node (lf 14832607393) (lf 954875284611965060) (lf 132507192058063) (lf 14832607393)) (node (lf 26391030841380) (lf 62127843385361) (lf 69827176546398) (lf 26391030841380)) (node (lf 62125695639569) (lf 14564384969) (lf 3277119) (lf 62125695639569))) (node (node (lf 113261375774854) (lf 12685107381) (lf 61029808136231) (lf 125356540198966)) (node (lf 15101075617) (lf 127007083520135) (lf 9445818464107210014928) (lf 15101075617)) (node (lf 163831125229612) (lf 132506252353737) (lf 3187075) (lf 163831125229612)) (node (lf 132503030800529) (lf 53332555817045) (lf 3244363) (lf 132503030800529))))) (node (node (node (node (lf 141838207991812) (lf 3557187603) (lf 123709890978005) (lf 3342673)) (node (lf 7674638256168252850312) (lf 864795044787683500) (lf 131407277777095) (lf 116561118134336)) (node (lf 55528894308389) (lf 1035945575865442438) (lf 9445818463007429755056) (lf 55528894308389)) (node (lf 1417261) (lf 1728595) (lf 3293443) (lf 1417261))) (node (node (lf 882795696314450053) (lf 846777897163571364) (lf 123710025162959) (lf 3342703)) (node (lf 1252030384766599174) (lf 4362477601) (lf 128108474212521) (lf 139652204838996)) (node (lf 810742502202318980) (lf 8560262142083443753096) (lf 1859763) (lf 810742502202318980)) (node (lf 8707709976289488437388) (lf 50583239802948) (lf 3178785) (lf 8707709976289488437388))) (node (node (lf 1122313) (lf 106115288719541) (lf 53332488618016) (lf 1474612)) (node (lf 14564139145) (lf 1459221259681832964) (lf 131957301805228) (lf 14564139145)) (node (lf 100616656707719) (lf 16040730831) (lf 17114816699) (lf 100616656707719)) (node (lf 35737416622121) (lf 9076798002144061571270) (lf 3244331) (lf 35737416622121))) (node (node (lf 13490069641) (lf 1548349) (lf 59380406698020) (lf 131952670539816)) (node (lf 1318945) (lf 47833655336967) (lf 140203773452463) (lf 1318945)) (node (lf 101716705222823) (lf 132505178595529) (lf 1153061709118554334) (lf 101716705222823)) (node (lf 106114751783057) (lf 1008925627905638600) (lf 3195205) (lf 106114751783057)))) (node (node (node (lf 1089541) (lf 11289668611578937106450) (lf 15101305045) (lf 3318163)) (node (lf 417811) (lf 8523358263) (lf 8781695141208057757862) (lf 126456722931776)) (node (lf 10773132750418941878276) (lf 44535120453641) (lf 811091) (lf 10773132750418941878276)) (node (lf 4094009381) (lf 6107619411) (lf 3211529) (lf 4094009381))) (node (node (lf 2617434119) (lf 103366442524836) (lf 140202699579599) (lf 1179664)) (node (lf 12282159239) (lf 869298094524989600) (lf 1080992019110232232) (lf 139652339056726)) (node (lf 56628003282983) (lf 1794255) (lf 17114783959) (lf 56628003282983)) (node (lf 7449485359) (lf 118761551708356) (lf 3178789) (lf 7449485359))) (node (node (lf 40133315338245) (lf 12953526455) (lf 9445746397716005126304) (lf 1736788)) (node (lf 118759605059720) (lf 125908377215173) (lf 62129856897071) (lf 118759605059720)) (node (lf 127005875298439) (lf 13893165199) (lf 8188166236) (lf 127005875298439)) (node (lf 35737416605737) (lf 9076798002144061472918) (lf 3178801) (lf 35737416605737))) (node (node (lf 95117487743109) (lf 35738221977645) (lf 1062977070778040516) (lf 123157382692916)) (node (lf 1581217) (lf 1468229558448218118) (lf 1974385) (lf 1581217)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 141304358904001) (lf 8560081976655523119240)) (node (lf 97318390276241) (lf 4501428942933745877018) (lf 3162439) (lf 97318390276241)))) (node (node (node (lf 303109) (lf 12550856883) (lf 53332690034775) (lf 3342691)) (node (lf 945853788618670227) (lf 1432179869768663086) (lf 132506789404901) (lf 117661166649416)) (node (lf 95119098552453) (lf 43985364631560) (lf 2056439) (lf 95119098552453)) (node (lf 11879686309) (lf 14295916691) (lf 3227925) (lf 11879686309))) (node (node (lf 11208302727) (lf 30239925518358) (lf 1843297) (lf 109960827043856)) (node (lf 118209782145159) (lf 1153027619828400288) (lf 62129722662957) (lf 139653010145376)) (node (lf 56628540203047) (lf 15906513101) (lf 16577650871) (lf 56628540203047)) (node (lf 11879702695) (lf 47834326425623) (lf 3326245) (lf 11879702695))) (node (node (lf 9740205138888510980100) (lf 12416622761) (lf 6913040483) (lf 1884262)) (node (lf 14698111123) (lf 117111747289221) (lf 1648386740367253550) (lf 14698111123)) (node (lf 1384489) (lf 1712209) (lf 2089087) (lf 1384489)) (node (lf 62126769446957) (lf 14564384981) (lf 3326269) (lf 62126769446957))) (node (node (lf 13758734477) (lf 11658630518499585720364) (lf 1062977070777794724) (lf 116560447045686)) (node (lf 15101075617) (lf 113812943986823) (lf 62129789829168) (lf 15101075617)) (node (lf 385069) (lf 132506252353741) (lf 141304291655872) (lf 385069)) (node (lf 132503030833297) (lf 14967070875) (lf 3342663) (lf 132503030833297)))) (node (node (node (lf 13221568645) (lf 3557187621) (lf 1576329145255452762) (lf 3342701)) (node (lf 151738241925124) (lf 1432213955031777326) (lf 132506789404841) (lf 131954818023496)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 2056419) (lf 125905424130181)) (node (lf 11611185293) (lf 1744981) (lf 3227927) (lf 11611185293))) (node (node (lf 11208417415) (lf 1107986675685277846) (lf 53332555735073) (lf 126453501706256)) (node (lf 12416376969) (lf 46734143692805) (lf 132507057823949) (lf 131956831289446)) (node (lf 10847144912193109417990) (lf 13758931085) (lf 1007675) (lf 10847144912193109417990)) (node (lf 16040452263) (lf 47834259308566) (lf 3309863) (lf 16040452263))) (node (node (lf 9731907717) (lf 4094124083) (lf 59930162520133) (lf 100066832859176)) (node (lf 103364831690892) (lf 1026932878649892996) (lf 132507192058031) (lf 103364831690892)) (node (lf 22542538801160) (lf 62128917192721) (lf 141304358985967) (lf 22542538801160)) (node (lf 62126769446929) (lf 123709622493385) (lf 3309887) (lf 62126769446929))) (node (node (lf 1187857) (lf 106115557138605) (lf 60480052543558) (lf 126456051843126)) (node (lf 1351717) (lf 127008023109831) (lf 9445818464107210014896) (lf 1351717)) (node (lf 1433773) (lf 132505178546321) (lf 3195139) (lf 1433773)) (node (lf 132504104607889) (lf 6510321755) (lf 3293515) (lf 132504104607889))))) (node (node (node (node (lf 1106053) (lf 3959873587) (lf 15101305051) (lf 3178845)) (node (lf 7674638256168252833928) (lf 4362559543) (lf 131407143297191) (lf 117660629778496)) (node (lf 55528088969221) (lf 1646665) (lf 1007715) (lf 55528088969221)) (node (lf 3288703013) (lf 5839167571) (lf 3326211) (lf 3288703013))) (node (node (lf 1543577607) (lf 103366442524850) (lf 140202833862871) (lf 3252619)) (node (lf 1252047976952643590) (lf 35738154827808) (lf 132506789159081) (lf 125358687682646)) (node (lf 1026915284316102788) (lf 2703450) (lf 1728691) (lf 1026915284316102788)) (node (lf 1433647) (lf 121510599237843) (lf 3244321) (lf 1433647))) (node (node (lf 22541129293831) (lf 101717107974313) (lf 9445746397716005191888) (lf 1490998)) (node (lf 101165808402568) (lf 1459221260487139332) (lf 130307430383788) (lf 101165808402568)) (node (lf 127005875314855) (lf 14027448463) (lf 8255283293) (lf 127005875314855)) (node (lf 26941189333009) (lf 8191327264458147414166) (lf 3260715) (lf 26941189333009))) (node (node (lf 13490266249) (lf 35738222026805) (lf 55531914428452) (lf 100067638165556)) (node (lf 53330676293649) (lf 56629748359175) (lf 1144046262788341966) (lf 53330676293649)) (node (lf 97318121808009) (lf 114912858284177) (lf 1153061708850118878) (lf 97318121808009)) (node (lf 132504104607919) (lf 1794139) (lf 3227973) (lf 132504104607919)))) (node (node (node (lf 73733) (lf 12282405043) (lf 15101305037) (lf 3162467)) (node (lf 679955) (lf 8523358255) (lf 9076843046387410583718) (lf 131954281152576)) (node (lf 10773348923201055662084) (lf 44535120437257) (lf 811059) (lf 10773348923201055662084)) (node (lf 7315234853) (lf 5839151123) (lf 3326217) (lf 7315234853))) (node (node (lf 4764917767) (lf 1499191) (lf 1008928926708973774) (lf 98965710602256)) (node (lf 14429642887) (lf 1153027620096901296) (lf 1080992018976014504) (lf 125359358771296)) (node (lf 30239321546759) (lf 14631420108) (lf 17114783927) (lf 30239321546759)) (node (lf 385063) (lf 120960574963908) (lf 3227941) (lf 385063))) (node (node (lf 40134925950981) (lf 12416639145) (lf 9445746397715736690848) (lf 1753174)) (node (lf 972878685320429704) (lf 117111478853765) (lf 69826572574767) (lf 972878685320429704)) (node (lf 819750800968704134) (lf 16040845519) (lf 8188166204) (lf 819750800968704134)) (node (lf 26941055115281) (lf 9076798001593970114710) (lf 3277107) (lf 26941055115281))) (node (node (lf 11611021453) (lf 4362575925) (lf 1062977070778040484) (lf 139650057355316)) (node (lf 1843361) (lf 1468229559387742214) (lf 62129856946257) (lf 1843361)) (node (lf 8560118005452542083208) (lf 123709085556937) (lf 141304358772929) (lf 8560118005452542083208)) (node (lf 132503030833321) (lf 14967087323) (lf 3211591) (lf 132503030833321)))) (node (node (node (lf 565253) (lf 12282388627) (lf 69825498701915) (lf 3178861)) (node (lf 5704687635) (lf 11732696719620588355630) (lf 128108608659657) (lf 123158724870216)) (node (lf 125905692598437) (lf 43985364615176) (lf 2023651) (lf 125905692598437)) (node (lf 12685025453) (lf 14698602707) (lf 3277077) (lf 12685025453))) (node (node (lf 13355786375) (lf 100617327796375) (lf 53332690051153) (lf 117657408552976)) (node (lf 963870385950048390) (lf 9445602263833815416992) (lf 7584194605) (lf 126459138850916)) (node (lf 56628540137479) (lf 14027432077) (lf 2056315) (lf 56628540137479)) (node (lf 11879702671) (lf 52232641372183) (lf 3211559) (lf 11879702671))) (node (node (lf 9731907719) (lf 12953526441) (lf 194620404039779) (lf 1966192)) (node (lf 119859250946194) (lf 125907840311429) (lf 1648386740300070958) (lf 119859250946194)) (node (lf 26940786663461) (lf 62128917192777) (lf 8523833439) (lf 26940786663461)) (node (lf 35737416572945) (lf 123709622509769) (lf 3162431) (lf 35737416572945))) (node (node (lf 918828891648401540) (lf 106115557187765) (lf 1892455) (lf 117659958689846)) (node (lf 12953329809) (lf 127008023060679) (lf 62129789599792) (lf 12953329809)) (node (lf 483373) (lf 123709085556881) (lf 141303352131776) (lf 483373)) (node (lf 106114751733905) (lf 9224371956933029675162) (lf 3162443) (lf 106114751733905)))) (node (node (node (lf 11074117765) (lf 4094074917) (lf 1576329145188302934) (lf 3211631)) (node (lf 1237015) (lf 1432213954629124142) (lf 128108608430249) (lf 139651399532616)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 2056403) (lf 125906229502117)) (node (lf 15906218149) (lf 6241820755) (lf 3277079) (lf 15906218149))) (node (node (lf 13355901063) (lf 9076626847213796245654) (lf 53332622934096) (lf 131951059927056)) (node (lf 14563860617) (lf 55530236715013) (lf 132507057823917) (lf 139653412798566)) (node (lf 100617059377319) (lf 15906480269) (lf 8523833435) (lf 100617059377319)) (node (lf 16040452239) (lf 51682885550102) (lf 3326247) (lf 16040452239))) (node (node (lf 11342520453) (lf 1007675) (lf 59930162520101) (lf 105564391079976)) (node (lf 120957017735308) (lf 1026937276964839556) (lf 140203907735759) (lf 120957017735308)) (node (lf 26391030841352) (lf 1513271052884049936) (lf 9445881521099734106334) (lf 26391030841352)) (node (lf 91882494649641645491191824) (lf 15101272277) (lf 3326271) (lf 91882494649641645491191824))) (node (node (lf 6493974569610265067656) (lf 12953559221) (lf 60480052543526) (lf 131953610063926)) (node (lf 29140078370853) (lf 127008023044231) (lf 8892402629997261095088) (lf 29140078370853)) (node (lf 1532077) (lf 132506252353681) (lf 3227907) (lf 1532077)) (node (lf 1466419) (lf 6241869909) (lf 3342667) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902361c2e30771 0xcba11cc2390a36 0x83c11e42418856 0x1b1e08c822c8d8b) (w 0x372364c3870775 0xe92365c19b033a 0x89a366c54d0a12 0x1b4613f86cf84a6)) (q (w 0x1b4e296842d0789 0x1b56240850f0469 0x5ea36bc2e3077d 0x160436cc5c50526) (w 0x122a36dc0050afe 0x157a36ec51b0a4a 0x35a36fc5190a3e 0x1b8606f80e304c2))) (q (q (w 0xf22371c5110775 0x14e42a846e58a5a 0xf1c28c83cc8dcf 0xf3621282f1078f) (w 0x197a2ddc6210b75 0x11f2374c25504a6 0x18ac2fc46eb88aa 0x1bbe07d86508ddb)) (q (w 0x1a82378c56f0895 0x1a4a350c69707c2 0x1a4e35083e307be 0x10a350c0fb0c91) (w 0x1434233404385f2 0x1a0c1f086848de7 0x1bde252846c8deb 0x197e32f824f0ce1)))) (q (q (q (w 0x197c12682570cb9 0x1be617b83ca8cbf 0x156a37dc5390ab5 0xf8c32846fd8a12) (w 0xbe41e346ff8c96 0x1c0e07686488e03 0x146c1134705819e 0x29e2cd80a68e0f)) (q (w 0x190a2cdc1eb0305 0x1c2e324870984ae 0xada386c2c90761 0xdec228470f83f2) (w 0x19a412b865a8e23 0x132c27b46698dd2 0x172430685fc8dd3 0x60a389c17b064e))) (q (q (w 0x84c113471589c2 0x1c6617c800a8e2f 0x172e0bd85890b95 0x8f238dc3910755) (w 0x143c233471d8a5e 0x1676313859c8e3f 0x1c8632d824f0ccd 0x1c8412a82490cb9)) (q (w 0xc8419883228e43 0x16862c485a08e47 0x10441d84725814a 0x7e40b947278592) (w 0x1cae22a84668e53 0x1cb607780ed0d11 0x1c02397c0ef0ca1 0x3bc06447018842))))) (q (q (q (q (w 0x1464293823e8e63 0x1cd6297823e8e67 0xcba2e4c5c902f5 0x3541fb47378672) (w 0x7bc0b940d58736 0xfde07680d08737 0x1ce605780ab0015 0x1cee05680a90015)) (q (w 0x1cf625381f902e1 0x11c239fc0650191 0x1bb430f4741859a 0x1d162698743864e) (w 0x17143a3c6270afd 0x67c2624749800a 0xeba3a5c46d08e2 0x1d1c2fd474d87f2))) (q (q (w 0x8823a3c327000a 0x189c2fd474f8402 0x1d4e28384648ea3 0x119a3aac4190771) (w 0x16242c34757820a 0x162610980948b0f 0x1d661d2850d08c5 0x56a294c2150a51)) (q (w 0x8540c1475b820a 0x1d7e1c383b88ebb 0x19fa3b0c5390a99 0xcba3b1c67b0966) (w 0x140c27e83410982 0x140c0cc84fa8ecb 0x1da627d84c70ecf 0xa9a3b5c5450305)))) (q (q (q (w 0x12dc2a7476d84de 0x1dc615d83a48edf 0x123b9c4b10a99 0x1a722bfc5810afe) (w 0x18922c0c6990966 0xaec33947758b96 0x1d7411e47778cf6 0xd5c18a475d8296)) (q (w 0x1d263a4817a8ef3 0xc423bdc3590889 0x17140bd477d86ae 0x1dfe28384628b8b) (w 0x60a2fdc5fb064d 0x9ec0c1478184ee 0x14242a847838506 0x11ba3c3c3a50f0b))) (q (q (w 0x7643ad44c38986 0x66e0cd82268f13 0x1e2e1ab835d0c69 0x15e62bd85790009) (w 0x11022bdc09f077d 0xa243ba478d8826 0x1e3e2ad81b309a6 0xeaa3c8c2010469)) (q (w 0xb64238479387f2 0x1e5e259854c8f2b 0x15423ccc10502b9 0x7d4041479b8a16) (w 0x1e7602e80808107 0x153a3cfc3910791 0x18223d0c4b704e6 0x107e20f83270dda)))))) (q (q (q (q (q (w 0xa12376c06b0f39 0x19c068426184c2 0x1e7604f83bc850b 0x1e023d1c1d7054d) (w 0x394226478184fa 0xae41d847a587f2 0x1ea61c883ac8f4f 0x1eae281833509f9)) (q (w 0x11f23d6c1bb00f5 0xac23d7c3bd0a1a 0xd6c18a47b184fe 0x1ed6265855a8f67) (w 0xf123dbc4e50305 0x9e40c147b9884a 0x65e15a82b1032e 0x1eee1cb84210789))) (q (q (w 0x14d405983990795 0x14d421385628f7b 0x9e414081828f7f 0x1f0e22a847e8f83) (w 0x8b22f2c62b0bc9 0xd2c27547c581fa 0x134626887128f8f 0x122a3e4c50d0901)) (q (w 0x6c11447cb88b2 0x79c0cb47cd81a2 0xdbc22847cf856a 0x1f4e1b4844e8fa3) (w 0x1f561b48425089d 0x1f5e21084070895 0x8f40da80ad02a1 0x18406847d98476)))) (q (q (q (w 0x1f76259854e8fb7 0x1f7e26482e10925 0xc5a3f0c4b308d1 0x52c11d47e386b6) (w 0x115417184808fcb 0x1fa6264847c8fcf 0x1b9a3f5c7c90779 0x14bc11d47ed87f2)) (q (w 0x1fc61e8879e8fdf 0x1efa3f9c01b0459 0x1f241dc47bf8ade 0xb8c1de47f585c6) (w 0x1fe601b848e8fef 0x8a23fdc4cb0df5 0x161c00247fd8a4a 0x1ffe21383c68b0f))) (q (q (w 0x116424a8531091d 0x200e02883169003 0x13e2402c1e70f01 0x53411f480786b6) (w 0x202e17184829013 0x8ea406c1230451 0x14cc3f2480f837a 0x204617d83228fcb)) (q (w 0x1b920cdc19b0451 0x1c05b4813884e 0x4a411c48158012 0x1f1613287c4902f) (w 0x18fa40cc4c90ad1 0x8e240dc1d903ae 0x7c071481d836a 0x208622a8480903f))))) (q (q (q (q (w 0x1582411c52f0d89 0x126c19148258ed6 0x76c31a482786f6 0x12cc32b48298d3a) (w 0x20b626584829057 0xad2417c4590911 0x741d6481d903a 0x18cc0ed868e9063)) (q (w 0xbee17d88269067 0x159c2b184e10ed5 0xc9c3a885e689c3 0x12cc41ac2c50ea3) (w 0xad440282b0906f 0x20e628e8472900b 0x15962b285150acd 0x159e1078213016d))) (q (q (w 0xf3201cc0390f59 0x91441143cd87ae 0x20ee1ea87a88f5b 0x1bb241ec25307ed) (w 0x14cc3ae46ed81d6 0x16162c280048ebb 0x122bec57d0009 0x17040bd40058b06)) (q (w 0x17062e1817a8b07 0x8320bdc5c702f5 0x17dc193420d8b9e 0x171e2fc83268b87) (w 0xc9a2e7c5fd064d 0x184422b43278bfe 0x17e630a84568bef 0x115a2fec61308ad)))) (q (q (q (w 0x18a42eb44578c1e 0x17b631485ec8baf 0x170a2c1c6290b05 0x18a422b45c38c52) (w 0x15f6315857c88af 0x171a2e0c62b0b81 0x189c2ca45c78c56 0x16be31385ae8b2b)) (q (w 0x179a2dcc6270b71 0x189c2f845e78c4e 0x17de31385f68be3 0x122d8c6210b61) (w 0x18840bd40058c42 0x16a630685a882f7 0x17ca2f4c60d0bd1 0x183430145f38c1a))) (q (q (w 0x161630685848bff 0x177a2e7c60d0b9d 0x17842da45df8bc2 0x16fe2f085be8b6b) (w 0x16622c7c5e10b1d 0x17842ea45998bc2 0x16ae2f085aa8bab 0x11ca2f0c75d0471)) (q (w 0x11a2301c5530962 0x1c7c110460d820a 0x10a4197460f820a 0xbee02d82fa8c23) (w 0x8a40cd801b024d 0xdec16883248c27 0x14cc24746158942 0x12f41ba84fa8c43))))))) (q (q (q (q (q (q (w 0x189e211861089f7 0x18a608d82130451 0x18ae0ee84b3100d 0x1c7e1bd84a70645) (w 0x111a3aec0ad0015 0x2a41fc42906d2 0x1b7411d4841872a 0x51c29784d9093a)) (q (w 0x211608282209087 0xb0a423c7dd0a16 0x141c2a648498bc6 0xe243a3484b88ca) (w 0xd5c18b484d8716 0x8b407e8466909f 0x1d22428c3a50a1a 0x60a429c12d0266))) (q (q (w 0x173a42ac1f103ca 0x4c43e14857882e 0x17042ec829e90b3 0x216e0ec82a6853f) (w 0xe9242ec45d0a25 0x105c220485f87f6 0x5e414e486187f6 0x91411341798532)) (q (w 0xbc43694299841e 0xfee1fd8326853b 0x8f2431c12f0469 0x12cc2314865848a) (w 0x21a6200844490cf 0x9d2435c5390fb9 0x212a2e8c5830ba2 0xc9a436c4b30802)))) (q (q (q (w 0x5ec2ed486f8a76 0x96c439c29b10e3 0x21de1fe832690eb 0x21e619e802105b9) (w 0x154243dc0e3075e 0x16142d9487d8a7a 0x2206296856890ff 0x572300c5c70c01)) (q (w 0x160c2e6488381fa 0x5c23441df83be 0x14c417b83c48b9b 0x221e178832e910b) (w 0x5c16185870bd5 0x173608385cc9113 0x172a445c5a1064d 0x1382446c3270512))) (q (q (w 0x15b412282af04fa 0x2d4059800a911f 0x224e22a85129123 0x21f244ac1890aa5) (w 0x117c289489784d2 0x6ac12d81de88bf 0x226e01784809133 0x22760d681a90f85)) (q (w 0x226a44fc45508c9 0x97c14d489b805a 0x228e26c85029143 0x572452c45508c5) (w 0x9fc11648a78466 0x22ae26c85649153 0x126c456c2f70911 0x115444d48af89b2))))) (q (q (q (q (w 0xdf61be831e9163 0x11a2459c2870b89 0x6242a748b58972 0x170c2c948b78972) (w 0x117e2a3845e9173 0x219245dc77f0a9d 0x8c0054865841e 0x22fe2a58468917b)) (q (w 0x22de25c8753116d 0x2252460c01502b9 0x13642bb48958316 0x1be2461c5630ad2) (w 0x16da462c39107a6 0x2192463c13d0b8e 0x15b415948658a6a 0x23260f381828567))) (q (q (w 0x27c1708413078d 0x233622984669197 0x195a0f4c1e90305 0x186c25d48cf8ada) (w 0x189426948d18b9e 0x2356138874891a7 0x172246bc53b0aa1 0x122a46cc1c5039a)) (q (w 0x138246dc4dd0296 0x15b4297888f03e6 0x237628e8568911f 0x138246fc3890749) (w 0x79c41248e18ada 0xa620f3c56d03e6 0xe44442482584fe 0xce416e488587a6)))) (q (q (q (w 0x24471c3ab075a 0x239e15c831291cb 0x1cde1d587370759 0x217a474c4170bf5) (w 0x135c27a485f8712 0x23b625984f891d7 0x2322477c34b0ad1 0x148411448c983e6)) (q (w 0x2144132878691e3 0x1004259875890a3 0x23ce29d854c8eb3 0xc8247ac271054d) (w 0xc6a47bc72305be 0xc6a47cc323003a 0x2d41e3431b85be 0xe6400540b585f2))) (q (q (w 0x1da626f876891f7 0x89a47ec07101c5 0xc417548ff8f06 0xb142f4861a9203) (w 0x4dc11a49038976 0x241e30f84d4920b 0xf120e9c1d3054d 0x63c08649098856)) (q (w 0x22be29688ae9217 0x141c2b484c908fd 0x153a486c5510a6e 0xd2c181490f84de) (w 0x244e202832e9223 0x24c06b49158816 0x160c30b84ba922f 0x142cf80a49233)))))) (q (q (q (q (q (w 0x167e02d800a800b 0x214248dc4130771 0x14cc40448518576 0xaec25988ba9013) (w 0x247e05880ca923b 0x20762b7881d032d 0x79e29584d903cd 0xc0a490c2bb0625)) (q (w 0xf241e58425006e 0x1fe601a87f89247 0x110a492c0b10791 0x174068492786ae) (w 0x24ae1ae84f89253 0x1e32496c05d0015 0xb8c188478d81ca 0x32c01980d0925f))) (q (q (w 0x24ce3fe84709263 0x24d62bc85e30589 0x1b0a49bc1f10559 0x27c11c81290f92) (w 0x11ba3e4c2e30dae 0x11ba49cc4bf023e 0xe141dd493b88b2 0x158c407876a927b)) (q (w 0xaec233480f8aca 0x25061e8871a927f 0x11024a1c1b502a1 0xa9a4a2c3fd082a) (w 0x113a4a3c271112a 0x944387494986f6 0x252e29c85128e1f 0x8b411382131179)))) (q (q (q (w 0x253e1008512929b 0x111a4a8c3df0755 0xec24a9c37b07ae 0xdfc2264955859e) (w 0x2566179848892af 0x256e29584d90abd 0xcba039c0730dc1 0x10a42b2495d86d2)) (q (w 0xf2a4b0c4df12bf 0x19c06649638a62 0x1be629886f892cb 0x259e08d82510459) (w 0xc6a4b4c2cd0759 0xd241e5431b91f2 0xce41d6496b8792 0xbf4369496d8756))) (q (q (w 0x25c620583b092df 0x25ce1e2803f0791 0x5c24bac03d0795 0x3324bbc05904ae) (w 0x25ca155c0c90556 0x11224bcc5150a3e 0xb2c18e497b86de 0x46c114497d86de)) (q (w 0x260616683b092ff 0xf361e68701065d 0xeaa380c427088d 0x18430a4983872a) (w 0xbe44be83cc8c2b 0x13121e6c05b015e 0xe544b4497d8346 0x261e02280c8930b))))) (q (q (q (q (w 0x12424c4c0610639 0x113a4c5c53105ee 0x9c43b7498d81f6 0x7741ad84f68edf) (w 0x26460d084c4931f 0x13da4c9c39712e5 0x9bc110499583b2 0x26661cc86f8932f)) (q (w 0x21a309c0670c25 0x174a1bcc37900e2 0x3f423a499b8b2a 0x12ae0aa84aa933b) (w 0xc724cfc2f30645 0x2bc1e3805b0686 0x268e26f85029343 0x26024d2c3030789))) (q (q (w 0x10041d2498187c2 0x1c6e1ea871a934f 0x33a4d4c3970791 0x4a424049ab80b6) (w 0x26be1958430935b 0x8a23cfc5350f3d 0x184c06649b1841e 0x26ce2dc813c8c27)) (q (w 0x26d61b085ff0b79 0x26de123811b1361 0x15ac19483690ed1 0x26e637182348ed3) (w 0xf1c1e482ff11f5 0x22c3a448fb8a62 0x26ee1458235050e 0x26f608d82110449)))) (q (q (q (w 0x8ea2cdc1e10b35 0xe1c1de49bf8a66 0x270e29584889383 0x122c24685310601) (w 0x271e1f48326938b 0x14a2462c5311189 0x14ac24845298a66 0xa4c38949c989b2)) (q (w 0x6c409c49cb8522 0x18b24e6c47d0902 0x2642c349cf81ce 0x10043c349d1812e) (w 0x16261ca858893a7 0xd8e1b1836f065d 0xdbe2088409065d 0xe5e29683971211))) (q (q (w 0x342484c2730aa1 0x1941f249d587c2 0xf1a4ebc0c70196 0x24624ecc0b107b2) (w 0x15442a7845f031e 0x28c431810e93b7 0x17242e285850b5e 0x277e0c7855293bb)) (q (w 0x27860df835309d1 0x278e13989df0441 0x28c11a80310779 0x279e19884fe93cb) (w 0x89c13287ed075d 0x27a621389d88fdb 0xeea3e5c14b0f95 0x149c11446fd8dfa)))))))) (q (q (q (q (q (q (q (w 0x22b622c88ac93d7 0x156a4f6c0fb0569 0x153a4f7c5390832 0x9dc4de49f18976) (w 0xc2421f49bd84a2 0x1d0e3a184d493e7 0x27d60568059018d 0x8ea4fbc4c909e5)) (q (w 0xf8c38849f9842a 0xa161f182848e23 0x32c063806707c9 0x27f603380c893f7) (w 0x144a4ffc34308a1 0x14cc3e54a018a7e 0xefc3ef86fc8f97 0x8e411d809f0a4a))) (q (q (w 0x2ac4cc46fd8a66 0x1be61ed86f88fbf 0x266607c837f089d 0x25f2501c24d0f9d) (w 0xf844c2433f867e 0x1f7e1ed87de92fb 0x20fa17dc3e305f5 0xf8c30a483f8ad6)) (q (w 0x25fe12a897e8c2b 0xf324c2c24f13e9 0x91440243cd87b6 0x20162b6880493eb) (w 0x23d245bc187116d 0x3d440e4a0583aa 0x203e297880e903b 0x1242461c52b1185)))) (q (q (q (w 0x25fa246c48d0a2e 0xe5447244918426 0x1d5e22a875691cb 0x96c045889b0e91) (w 0x8d40ad82210356 0x8824bfc1310402 0x8044bf815b0312 0x22740ad41898262)) (q (w 0x574007818892ff 0x4140c4c4550262 0x255e2b58956940f 0xfea504c1310469) (w 0xb8c23e4a0b93a2 0x111a507c455141b 0x2662508c37b07ba 0x120a4ccc42707b2))) (q (q (w 0xb9426583bd005a 0xc9c2e785870bfa 0x3d42284a138a1a 0x15c41bd83dd081a) (w 0x171c304841c942b 0xc9c1ff83a4942f 0x8d250cc587126a 0x235250dc0a10412)) (q (w 0x23561d28551002e 0x28762bc85930135 0x44250fc25513f5 0x16b40884a21830e) (w 0x289605580ca9447 0x289e1ef80fb01a1 0x22a612981191151 0x1962514c2dd075d))))) (q (q (q (q (w 0x28a2515c64f0832 0x28a6217832b07de 0x89c10989770015 0x2a4bbc1e104a6) (w 0x94c11382130282 0x28be2728568945b 0x28c622084131456 0xca45148a2f0ae5)) (q (w 0x28c41fc83af05ba 0x25dc25482ad01ca 0xf8445481e1145a 0x148428d896707aa) (w 0x94c13f82270a4e 0x44c11382110306 0x25de13f8253045a 0x89c108859b055d))) (q (q (w 0x25de4bb827f04a6 0x3b412981f90559 0x5a24bbc27f12ee 0x1d4c3ee4a298282) (w 0x25de4bb86508ea7 0x1642cd8a290305 0x9f413b82130016 0x22a4129822d0452)) (q (w 0x9dc0b1883c84ef 0x20ac4254a2992ee 0xeac1fc80fd0ca6 0x25b408d82dd0e7a) (w 0xeb400580591452 0x89c10989770a4e 0x9fc13b88a904a6 0x14ac3db849284ef)))) (q (q (q (w 0xd741ac869c8e7b 0x22a64ff844a9057 0x28724bbc401087d 0x11324ffc0a10146) (w 0x1542514c375081e 0xdc1e34a2d84e2 0xbdc3dd4a2f8066 0x106c2ad47bb8a62)) (q (w 0x17d41764a318a7e 0x28d620d87129467 0xdae1bb836b065d 0x10c251bc523075d) (w 0x125c4564a3987de 0x28ee1738480915b 0xc9a51ec3570d29 0x15e42c54a3f93a2))) (q (q (w 0x21fe43f810e9483 0x4e62e285b90271 0x20d2521c35709ed 0x143c23f4a4586ae) (w 0xf22287c131046a 0x291e1cc85350166 0x292607d83d908a1 0x292e0d181a101c5)) (q (w 0x322526c2490d89 0x8f2517c0af145e 0x14640588a4f849a 0x2c43cf4a518a4e) (w 0x170c30384028f3f 0x88400a887e94a7 0x2154036807e90ff 0x27442fc4a5580ba)))))) (q (q (q (q (q (w 0x88252bc2e305ca 0xf6c39f4a598216 0x29760458a1c94b7 0x203252fc4150bf5) (w 0xf841d84a618492 0xc02532c2cf14c7 0x12542454037806e 0x29a6082816094cf)) (q (w 0x29ae2fd85f105d9 0x8fa536c1310fcd 0x4c40af4a6f8162 0x29ce25b871294e3) (w 0x28ca2b0c52b0ac1 0xb842bd4a338b0e 0x2841dd457b8486 0x247e126891e94eb))) (q (q (w 0x113253bc0b1019d 0x9b452c4a79881a 0x29ee145871294b3 0x29f60c6819108c9) (w 0x29fe101820510a5 0x2a0613482710e25 0x152053c57d014d 0x28c3f54a419482)) (q (w 0x16bc2e247eb85d2 0x14ec1ff854c9507 0x2a1e0588238950b 0x25d2544c0970009) (w 0x1dd426a49758082 0x2a3602083029517 0x227a547c4cd0e25 0x153a548c4b3020a)))) (q (q (q (w 0xff42684a938a72 0x2a5e20c843e952b 0xec1814a9986ae 0x2a6e1fe843e8077) (w 0x1f22428c40110a1 0x242c23147c98832 0x80c110446388ce 0x22c645885849217)) (q (w 0x2a7615d83ff11bd 0x119a1b0c60106c1 0x2082300c1070582 0x144a54fc13305d2) (w 0x4bc2bf4aa18412 0xfa42a64aa38b8a 0x21dc2204aa58a76 0x14f4135854e954f))) (q (q (w 0x2aae12386c49553 0x2ab627b818b09e5 0x2abe09d85c10b6d 0x2ac614782890b91) (w 0x11fa559c01d0761 0x132c3da8ab58a0e 0x2ae60988a1a956f 0x13da55dc4150e25)) (q (w 0x10541934abd8366 0x2b06051857e957f 0x11fa561c1370fd5 0x28ea562c1af0366) (w 0xf6c4b24a3b8266 0x2b1e07680ca92cb 0x27f2379c2bb0de5 0x2642bf4ac987b6))))) (q (q (q (q (w 0xac018815e9597 0xbc52e4acd85da 0xe1c36483b9159f 0x2b3404589c095a3) (w 0x17ec2cc85f10136 0x2a9450b4acd864e 0x2b5600c816095a7 0x237a56bc2e90779)) (q (w 0x17ac19382c507d2 0x57c01389c095b3 0x56a4e0c13305d2 0xffc46b4adb835e) (w 0x2b7e0ec865695bb 0x4f2570c4b90a9d 0x2b8e0ae81610352 0x101c572c40f065d))) (q (q (w 0x2ba6018815c95cf 0x1c4c30b853d13e1 0x153a4f8c3ff0b86 0x5d409e4aeb8a7a) (w 0x2b8c510811102be 0xc9c2df8ae295db 0x19e2578c47b15df 0xa343244af38ade)) (q (w 0x16dc2d98aec95eb 0xc9a57bc57d0b0a 0x27dc2b44af98836 0x574510815e93ef) (w 0x4c185893495f7 0x14cc29786be95fb 0x9c45704aff847e 0x224e44982ec95c3)))) (q (q (q (w 0x1f0a580c2491045 0x108c1974b038366 0x16b42df8aec960b 0x1cd2583c4570bf2) (w 0x9a44f847358492 0x2baa4f8c3ff0e26 0xaf43a34aeb84d2 0x2c2e12682389613)) (q (w 0xac414c8af30d01 0xa84129872d04fe 0x199c126881c8533 0xa6614c866d0cde) (w 0x171240ec12d0e25 0x4c56a49b39366 0x2bce07682ac95ab 0x582460c00f1181))) (q (q (w 0x90a586c00f002a 0x18044f84b0f8a5e 0x9241078aff08f2 0xd8418b4aff8252) (w 0x3bc2b587110ce6 0x2bfc34086790cfe 0x75c0ec81cd07fe 0x54586815d038a)) (q (w 0xe8c1fc8ad1001e 0xe1c1dc86c9013e 0x2bfe07c862c8e23 0xbc1ff8af10df5) (w 0x2b44007801502ba 0x1b241c383b90432 0x3c00a815d0466 0x2bc610c86c915a2))))))) (q (q (q (q (q (q (w 0x1712588c02f0009 0x5c5674b13838e 0xe1c36483a50772 0x2bc65788219159f) (w 0x191258ac0991511 0x14fc1934af195e2 0x2c5e0c581608a7f 0xe1c1dc802f1511)) (q (w 0x2802544c0990d92 0xe1c15d8b0914ae 0xaec57b4b19812e 0xb8c5714af7802e) (w 0x3fc36d4b1b8616 0x88413986d88db7 0x2642bf82910db6 0x2bc454482010142))) (q (q (w 0xe1c36483b9005e 0x217c44580a48db3 0xee40178ad1002e 0x222e364808b070e) (w 0x229e0078015114d 0x222e364888b15a2 0x125426c84591385 0x293e2978a4e95e3)) (q (w 0xb8c58ec5cf0bf9 0x2c8612680ca963f 0x2c8e0e881c90b89 0x2c4a592c3ff0bf5) (w 0x29040ae41cf839e 0x15fc2e281cf0352 0x242e135890a839f 0x2bde171830b15ed)))) (q (q (q (w 0x73e42981cf02b5 0x2b8c0eb81d91369 0x3c00a8b0d062e 0x26d61718af715a2) (w 0xbc589c08b0009 0x2c9e36483870772 0x18bc1f180f90e7d 0x75c388866d0cd6)) (q (w 0x2c9c00b8b0d074a 0x22c04f86d9136a 0x1b241c383b9005e 0xb8c463462f9512) (w 0x1b6414c86488cd7 0x18bc54486c9013e 0x96c591815a8533 0x1b660d5815e8c5f))) (q (q (w 0x80452b886f0a25 0x2c943b84711870e 0x15fc2c383870e22 0x1c4605080a30132) (w 0x4140c4c1891465 0x1cfc1c38a188e7f 0x28c05080990e22 0x1cfe12986448e23)) (q (w 0x2b4212fc25f0a25 0x1b241c383b90e22 0xa6436488a70532 0x282c4f983a48533) (w 0xe1c36483b9005e 0xee40178a0a8e23 0x24d2437c6c9070e 0x21bc1d2808b0132))))) (q (q (q (q (w 0x1b241c383b9005e 0xa62388c2990e22 0x1c4456748a78802 0x3b45014711914e) (w 0x25c0c48b10914f 0xee4364802f0132 0xa644378771020a 0x8b20c4c711070e)) (q (w 0x222c14c471184a6 0xb9458441898312 0x21be1f189488533 0x572445c02b15d1) (w 0x222c1de802d004e 0x73e10181ce9117 0x1352463c0a10779 0x17f409884830366))) (q (q (w 0xfac56c851314ae 0x17f631283870402 0xef24a4c4d90ac1 0x16dc49a80051636) (w 0xe1c10e888b0afa 0x2c924dac0970132 0xe1c44589f38afe 0x2b4604b80991417)) (q (w 0xe1c10e89b5074a 0x26d61f58512843b 0x141de829914ae 0x295e1c380970132) (w 0x14ac22c84d914cd 0x2ba610f855294cf 0x27442f58a570589 0x154a52bc21d0132)))) (q (q (q (w 0x2b7450b4b098976 0x222c10f86e71623 0x6241c383a314ae 0x186c3bc84ba9637) (w 0x20d42e782e50096 0x87c58d84150aa6 0xe8c52b888b01fe 0x295e1c381890132)) (q (w 0x2c6e172804b0625 0x12ec09982e91059 0x14e4289854f0bee 0x171c30d8609083a) (w 0x10041c38b250b9e 0x3fc10f8a3f07d2 0x295c1d283e915a2 0x8761c38189043a))) (q (q (w 0x227c28984b9039d 0xfac1de8a3308aa 0x2b4451f80050ee2 0x4144458099012e) (w 0x73e0c48387043a 0x18ba10ec1310905 0x17e456e8131043e 0x16141f585fd0a26)) (q (w 0x2be404c80970afe 0xe1c10089e513a2 0x4ac0d5815a85d3 0x274417483268bfb) (w 0xe1c10089e50312 0x6ac3ad42e9839e 0x9cc2c285c90256 0x414110809704d6)))))) (q (q (q (q (q (w 0x80404c89e505d2 0x2bb20e7c387039e 0xba61de87f70616 0x12c57d802d0779) (w 0x173c41a85b305ca 0x16f4174402d8002 0xef2174c08b0b66 0x5c1c3800515ee)) (q (w 0xb42e782e9000b 0x5c41a8387002e 0x16ce24a846c85d3 0x161c00c801302b9) (w 0x3ec15846099436 0x2bea416c2530c5f 0x13e2097c12f0056 0x4c41764a5783b2))) (q (q (w 0x178c09786090bda 0x4be56c82c50b6a 0x17b610e84c90ac9 0x144a2d9c4590b65) (w 0x230450e4ad18462 0x97e103825e95db 0x26a450c8a10a25 0x228257bca1b1182)) (q (w 0x18242c3812b011a 0x17dc01685df002e 0x105420c832714be 0xb60e78189070e) (w 0x18262cb85b10221 0x10540e7802d05d1 0x63c088402d8312 0xe1c01689a69143)))) (q (q (q (w 0x144c12e820c805b 0x22842d685b108ae 0xba41f58aa515ba 0x73c4458003002e) (w 0x2c1a106c3870312 0x2341de85130616 0x73c1c380050116 0x115c2894005802e)) (q (w 0x2864162808d0bc6 0xe1c17483eb000a 0x83400b81cf0312 0x83645c809a800b) (w 0x285a12ec0030002 0x2345358b1f1296 0x115e5898a1d077a 0x115c007801515dd))) (q (q (w 0xe941f4845784ba 0x6240e78387000a 0xb9409748b9805a 0x6241c380a3077a) (w 0x96c2a8412f839e 0x144c2fc85df0536 0x272a2efca1707d6 0x106c37387610322)) (q (w 0x23450d812b0bbe 0x6241c3812f143a 0xe8c45c802d039e 0x6e43c0412f802e) (w 0x94c07d882d056a 0xfa450b45df8ade 0x2bdc2fb8ad09297 0x2be429c8b250b32))))) (q (q (q (q (w 0x252c0c481cf070e 0x4bc1d2802d0312 0x26a016c3871172 0x20d42cc87f70116) (w 0x2882097c017064e 0x165c44589c10b62 0x73c1c3809b143a 0x15bc2ef85648b2f)) (q (w 0x192441286468b63 0x2bb22efc1cf0c8a 0x4c450d87eb039e 0xba2016c5df005a) (w 0x269c0c48415039e 0x2ae42cb47eb870e 0x5844508552904b 0x16bc46c830b04e2))) (q (q (w 0x297c2e788350e26 0xef41458897082a 0x269c00b87eb13fe 0x73c0c483870802) (w 0x285c0c4430b805a 0x182404d47eb8616 0x56a304c0031116 0x16d42e588a1038a)) (q (w 0x1fdc2898ad908f2 0x22c0468a2d077a 0x1fac2cb83eb154a 0x225c0e78189000a) (w 0xe1c01683a5002e 0xfa41858a16800b 0x7644f847eb8312 0x22e658681c5039a)))) (q (q (q (w 0x1072002c7eb0009 0x171430585f7136a 0x23450d812b02f6 0x2c4220ec609143a) (w 0x225c185841d04e2 0x73c1d28017104a 0x6241c3802d000a 0x276c0ad40058fd6)) (q (w 0x2ac40eb82710ede 0x2bec02a828f0512 0xef43fb851308f2 0x9742cb8a5d011a) (w 0xc2c29c84570b9e 0x16d41c381cf0836 0x6240028af90b1e 0xba41d288b9005a))) (q (q (w 0x62420d81cf070e 0x14146802d000a 0xa2c2e44005805a 0x212c3e28552805b) (w 0x29f413a425d8966 0x20744bf871285d3 0x154c23084b90617 0x1154289853d05d2)) (q (w 0x22c04683bd14d6 0x16542ea809b0006 0xb0415d8a5f064e 0x73c1c38415134e) (w 0x25fa174c0050312 0xc2c535441d903a 0x12e44458a5d077a 0x15442a9853d08c2))))))))) (q (q (q (q (q (q (q (q (w 0xb043b881cf15ba 0xc2e0028387074a 0x222c289808d1439 0xfac552846108ba) (w 0x6240e78a1708af 0xe1c1d282c105d2 0x23428942e9800a 0x1d842cc845d0136)) (q (w 0xb04174853915f2 0x73c0c48387074a 0x252c0c442e9800a 0x165e013815e8b1f) (w 0x2b8a2eac1ab15b5 0x3c00a860108aa 0x1722304c09b0002 0x12e4289820b083a))) (q (q (w 0x82e22a84650a8e 0x2c0a20ec54710b9 0x9c456685cb025a 0x225c160830b11b2) (w 0x269c19385cf0ee2 0x6241c384150802 0x1d82185c005039e 0x23450b853910ba)) (q (w 0xe941608457041a 0x140e78189070e 0x92411444578616 0xc2c2c74547841e) (w 0x1822185c5df08ae 0x29aa2c7c5950b72 0x82e00185cf0416 0x24420e8a810a9d)))) (q (q (q (w 0x14e42ea820b077a 0x10760808ab08417 0x173c1c382bb0416 0x82e0c483e9000a) (w 0x173c23484b91561 0x173c105841d07d2 0xc2c22b83e9000a 0x17ec2c785df0312)) (q (w 0x73c0c4845707d2 0x285a105c5df000a 0x40445a430b9396 0x4c453582bb0616) (w 0xc0508a1b077a 0x1004002820b070e 0x282c20ec18907d2 0x163e00282c105d2))) (q (q (w 0x82c2c781010615 0xba41f48401000a 0xc2c0c4458f8312 0x100423484b90416) (w 0x163c174818907d2 0x541064005800a 0xba41f4841d000a 0x115c002c1cf0312)) (q (w 0x82c1468a16839f 0x6241f48401000a 0x6340864005839e 0x626259886d0aa6) (w 0x73e13f80f50e1d 0x82e10089e5147d 0xad415881e10f81 0x1432142e98ade))))) (q (q (q (q (w 0x107610089e48617 0x7e422bc0ed0569 0x622234c8cf0cae 0x16bc259886d15d2) (w 0x11a41d282c114be 0x62600283870616 0x624334820b0cbd 0x62620a8005070e)) (q (w 0x194414287710c95 0x12cc569420b8dde 0xe1c10586428583 0x1992105c189000a) (w 0x1dc4160866110de 0xe1c12b86630ade 0x82c3778413000a 0x27420c4c6490312))) (q (q (w 0x62432c420b883a 0x334170879c8313 0xb061f180670e3e 0x24ca234ca450889) (w 0x23822c7c11b0946 0x259c114827d0a36 0x12418a427d8236 0x274414c80e90093)) (q (w 0x5c19388350b56 0xae42c745ab812e 0x17561c38653134e 0x201407d827d0d5d) (w 0x12c44fb427d84ae 0x8a4239851b0a42 0x10ec329811b0ffa 0xe9415c801708d2)))) (q (q (q (w 0x95c2098387082a 0xe9415c86028bbf 0x46c4b387fd04ca 0x16c41c385df0d5e) (w 0x9f22d8c41304ae 0x104c2d886570baa 0x95c22b427d84ae 0xc2c32b856d03f2)) (q (w 0x5c2d584688b63 0x10ec3228387074a 0x10541d2801708d2 0x624185827d070e) (w 0x15bc32841898b62 0x285a13ec2570562 0x9f4132855107d6 0x1964185818901da))) (q (q (w 0x1ff413286028313 0x192213ec11b045a 0x14bc27041898312 0x16ae128864488d3) (w 0x148410887150ad1 0x82e1c3820a8b63 0xa1c2efc9470b91 0x225c2ef46038516)) (q (w 0x1826301865c8bbf 0x2732305c6030c8d 0x11541de86619136 0x210c18f865505c2) (w 0x1dc43258067094e 0x182c11786430baa 0x10ec52f85cf0b72 0xae420a800506aa)))))) (q (q (q (q (q (w 0x10d42bb8387074a 0x129c1be45d58542 0xae4318877700c6 0x182e25c855286fb) (w 0xa8c09d85c9025e 0xc50d828b050e 0x173c2ca85b90136 0x4be00b841514be)) (q (w 0x18c08c806b0049 0xdf44c289cf0016 0x165404d8089025e 0x27c1de82e114be) (w 0x39c321858f143e 0x8642ea844501ca 0xae400283b3073a 0x15dc1c383a5002e))) (q (q (w 0xdf60c482a1086a 0x278c2d78461021d 0x15442858a5f0442 0x196c2c7c26f0aa6) (w 0x177c0d582a68bab 0x180c33385df84de 0x173c2ef86448cb7 0x4ba2efc4150876)) (q (w 0xc9c32386658416 0x1c3e1c383a5082a 0x199c38ac26f0aa5 0x28fc56b86548e3f) (w 0x273c4eb8843013e 0x1114072870f0c8a 0xe741be85d50bbe 0x5c20a80050766)))) (q (q (q (w 0x10d42bb8387074a 0x18221bec1890542 0x1c8420a85cf025e 0xe9410c82550492) (w 0x118425d45df870e 0x154428589e30442 0x93c390871f04de 0x173c30d865b0cca)) (q (w 0x17541278415064e 0xe1c1d280170bbe 0xdf4304c0050312 0x10d4150857709da) (w 0x4bc301437d8312 0x142e78647025f 0x6241c383a5082a 0x9f433d46038432))) (q (q (w 0x203c089839a84fb 0x192c32b8067094e 0x26dc329877104ba 0xe1c1858603041e) (w 0x8821bec37d0826 0x1544087839b8a16 0x19fc13784b3096e 0x180e33286670e3e)) (q (w 0x141be858f0c89 0x6241c383a5002e 0x62400285de86fb 0x196c27686028b1f) (w 0xc9c2e786090b5e 0x5c20a800514be 0x6242c78387074a 0x173c097458f86fa))))) (q (q (q (q (w 0xe1c1d28219082a 0x19bc1058326825f 0x142c78681025e 0x28aa097c189082a) (w 0xecc124837d86fa 0x39c320458f825e 0x93c1d9837c8bbf 0x5c097858f0baa)) (q (w 0x6240028387074a 0x19fa1beca17025f 0x116c12e87770582 0x1432e867904fa) (w 0x9f61c383a50572 0x164c160c28b0b05 0x172c2fc458f8136 0x144c145845d08f2))) (q (q (w 0xef42c7808d1436 0xfac5528a2d13fe 0x62444b827d142e 0xe9400b8219025e) (w 0x954185427d870e 0x9bc588427d84fa 0x9f409786670b1f 0x118443f45d58312)) (q (w 0x1c5413789e30442 0xe9404b841d0402 0x17543228603870e 0x9f60c4827d000a) (w 0x4ea2eac3e313f9 0x994113460988f2 0xdf41f585510cb7 0x9f613e820f0492)))) (q (q (q (w 0x11841bec39b0aa1 0x163c13e864487d7 0x18b2097c12f0312 0x11141ae818981d6) (w 0x1004097427d81ca 0x163c4a5812e8b1f 0x163e0a28734825f 0x197603383e30199)) (q (w 0x144a332c5ad021d 0xd2c2af46098c12 0x27ea182c3050692 0xecc1ce844101ca) (w 0x95c364809f086a 0x1924097830b0802 0x42c0ea81928ccf 0x15042e2826d096a))) (q (q (w 0xa2c22a80690a26 0xc9c100859106be 0x15fc49a86051466 0x5c4e883091512) (w 0xe9456780e70116 0xee40178441087e 0x4bc20086c9070e 0x26dc35740698cce)) (q (w 0x14ec1f641938cda 0x198c3978a1e8613 0x163a1f6c3b3073a 0x58c3fe44b5841e) (w 0x127426c89c31392 0x195c32582e30caa 0x27c063865d05c2 0x18ec248800a82c7))))))) (q (q (q (q (q (q (w 0x124602c806300be 0x1f8424887e30c95 0xe8c52e801502c6 0x31c022865d005e) (w 0x58e397830b013e 0xfb40b182550c85 0xe1c1dc809f000a 0x58e3228acf0d92)) (q (w 0xfb632587710ca5 0x58e097806902c5 0x180a034c0690ca1 0x2642bf8b15164a) (w 0x124601780050116 0x3bc324825705d1 0x1a603480050c86 0x1b241c384910771))) (q (q (w 0x19640b1812f00d2 0x286c0d7813a80d3 0x4ee049800a825f 0x8d42ab82930c11) (w 0x195c2b881ce82c7 0x194c32582bb0fc2 0x259c07e8651050a 0x106413f86ef045a)) (q (w 0x2c7c28941cf80d2 0x12942cd817285d3 0xc2a248c11b137a 0x19240028669039e) (w 0x59c15641cf8c8a 0x27c063827f045a 0x19a40e780ed0d92 0x1914324830b000a)))) (q (q (q (w 0x15062998a4c839f 0xaf615e800f0625 0x8ea2c7c28d00d1 0x164632a8533028e) (w 0x2ac2301c58f039d 0x14e42e783a3145a 0x19e414286728c0b 0x64c14286988c13)) (q (w 0xc04688928327 0x5439582ec811b 0x64c046809b0002 0x23612a8609136e) (w 0x1fdc323820f0b21 0x14e412a83bd011a 0x1cbc20d85c70bde 0x404d408d8832))) (q (q (w 0x1814046808b014a 0x166420d830b070e 0x1a40e78af90b42 0x64e142864a811b) (w 0xb941de80270625 0x236301808c8617 0xa3c2ce8b2511a9 0xbc1448539014a)) (q (w 0x1a436483870772 0x14e41ff82e8814b 0x22c05242e9870e 0x163c0e7808d0d92) (w 0x28fa046c645039e 0x106c04683870616 0x93c0c940a580d2 0x1a405284190e5e))))) (q (q (q (q (w 0x64e39780c6814b 0x1a420c80a50ca1 0x73e0c78220814b 0x1432180a50c8d) (w 0xc2e2b887ce814b 0x284a052c3a30149 0xfb4325865708b6 0x144c32482850616)) (q (w 0x9bc39780970132 0xe1c29c86e70436 0x294127808d00d2 0x1944034841b0832) (w 0xba2052c0690832 0xa1615d8299040a 0x13d2052c0a50c8d 0x2943214299899e))) (q (q (w 0x2644f940a5800a 0x1d22174c3a5012e 0x232185c0970132 0xa52052c0a51512) (w 0xa121f6c5c10bb2 0xa161c382e907fe 0xedc0b185bf138d 0x1d1a174c201070e)) (q (w 0xba41de82bd0142 0x2941c3841d000a 0xaf6034841b011a 0x17cc289847905d9) (w 0x58c11a85bd0aae 0x163c0524163876e 0x1cbc2ea864a85d3 0xef404f83b7886a)))) (q (q (q (w 0x80400282bd02c6 0x2340348387083a 0xa140344479814a 0x2341c3841d0ebe) (w 0x1b2404f83b7014a 0x95c0c9428588f2 0xba404f868900ce 0xaf434b8163077a)) (q (w 0x107410080050832 0x2940468069070e 0x95c4fd4163850a 0x82c1fd86890e5e) (w 0x58c2c786c9013e 0x2341d9839d050a 0x2be40344163814a 0xa1604680a50416))) (q (q (w 0xb1419384551401 0xa143af8b1905da 0x26410585eb0bea 0x10741008163074a) (w 0x2940468069070e 0x122a002c0050c86 0xcfc01240698f8e 0x5c427408d88ea)) (q (w 0x6442e840a5801e 0x82e209881882c7 0x1dea142c4dd0915 0x1143f142bd81ce) (w 0xbb63bf879685d3 0xa621dbc7830459 0x4d423f42998356 0x138c1804135899a)))))) (q (q (q (q (q (w 0x11e6073835e883b 0x54a266c28714f5 0xd3418e4153836a 0x163e1ff87128aaf) (w 0x21d22c8c2650559 0x168611a859d835e 0x64a2dec37508a1 0x4dc3a44193808a)) (q (w 0x17561ae84f68ba3 0x26fc10a87b70db9 0x17d6541810e8be7 0xb2301c1dd1255) (w 0x994071402d850e 0x18261ba832e8c0b 0xd6418a463b86d2 0x199e08186da8cbb))) (q (q (w 0x8e2334c3591005 0x136c246466d837a 0x1b260dc87ca8cdf 0x1232034c069091d) (w 0xbcc33746db85e6 0x1c3e26d89588cdf 0x1c7e0de81b509f9 0x24ea02ac0e700a9)) (q (w 0x173c5584735892a 0x1d7e02587788e93 0x8823bdc4e50f95 0xfd406b477f81fe) (w 0x1ede025815e8f3b 0x22b23ddc3d70f75 0xf543cf47c78a62 0x1f2e1078a608f3f)))) (q (q (q (w 0x2662337c49b0cdd 0x14cc46d47cf8ad6 0x1c3e24d870e8fd7 0x1242407c52f0ad1) (w 0x15bc416449184a2 0x16c628d85b09033 0x19aa097c003025d 0xac57e466b85ca)) (q (w 0x209607b8a54903b 0x1d1a416c3410911 0x14841214747809e 0x16c19145158a2a) (w 0x1d1e3a38312906b 0x322421c77509ad 0xfd406f485d80ba 0x7540e585ca90db))) (q (q (w 0xc6419882da8397 0x145c292823c8633 0x123c292824290df 0x1d541dd82e1013e) (w 0x4f2449c4190a66 0xb8447340298052 0x22b6002864c827b 0x1d0622c84970e81)) (q (w 0x132424686dd0af5 0x106444985090ab6 0x28c4193457b8a66 0x8d401883be9127) (w 0x172c44948b58146 0x224e14785590512 0xcba45cc1d702c1 0x178c16348cf85a6))))) (q (q (q (q (w 0x41407f89dc91ab 0xcac21748db8402 0x74040442f8652 0xd6c02448e78042) (w 0x24ce1c683ba8093 0x164c04e49358836 0x54110493b8af2 0xe3c53a494b9276)) (q (w 0x2c4c1c783ba92b3 0xd1419749679276 0x28c431497f8662 0x218c148866690c7) (w 0x1e9c30746678402 0x234e2e588d28f4f 0x21124a5c2011295 0x81444449858402))) (q (q (w 0x26661008a089113 0x8ea4d3ca070ca5 0x192a4dac5190a4e 0x1fd24dbc62d06b2) (w 0x94415749bd8262 0x1444361425183f2 0x271e15c860c9383 0x1b0a4e4c42312b5)) (q (w 0x143450649cd871a 0xa442e449d18d86 0x22e602888b893b7 0x24ea41ac3e11069) (w 0x142436149dd92b2 0x4c455b47b58f6a 0x25a61f0896893cb 0x183a4f8c1b3053d)))) (q (q (q (w 0x134a444c8451112 0x12b2269c55b0366 0x156e239847508b2 0x58415c84b101fa) (w 0x76c028880309f2 0x16940744803860e 0x148c23949f38b86 0x143433083be93ef)) (q (w 0xc724fdc6c305c6 0x15c00549fd8b3e 0x28061c9832e93ff 0x18c2504c73b0199) (w 0x9dc3224a0b81d6 0x283604980b684ef 0xf8403384a50649 0x2845604a13859a))) (q (q (w 0xa2c1438aae942f 0x6c44834a19846a 0x241e50787e70b8e 0xc541888013058d) (w 0x28742f38a5e943b 0x15f41c788c6943f 0xc5400980530b1a 0x14e1718ac30622)) (q (w 0x90a249c51d0925 0x285c482457d806a 0xa1c01685c50b0a 0x231e5328a088b1b) (w 0x28861b28371065d 0xc02516c11b0c89 0x28ce244848b0082 0x11ca522c08b1275)))))))) (q (q (q (q (q (q (q (w 0x13a252ac12305b2 0x6f424384e98696 0x159428f8515079e 0x1d6228ac52f0ac6) (w 0x2c437c47598576 0x109c1eb83c48df3 0x12243b2818294bb 0x14742a185450fd6)) (q (w 0x15b426c81e70ac2 0x1d96079844c8ac3 0x15423f5c0610199 0xf441e24a618802) (w 0x39c3d14a6b8722 0x248e1cc89228f47 0x2a26dc4db105d 0x440ad482f91f2))) (q (q (w 0x29ee0958aa294eb 0x2a062bf8b251275 0x53a544c4b309e9 0x2a8e24584890082) (w 0x90a55bc0050c9d 0xcd41974ab98082 0x14b452e4ac18682 0xf2c1f9843094bb)) (q (w 0xbf44e143cb878e 0x225c2e243f389c6 0x19431649c3928e 0x2bc40208a66959b) (w 0x1dfe139877e8083 0x154a4b3c9dd12cd 0x2cc04a49dd8962 0x19d204ac399042e)))) (q (q (q (w 0x1a1a567c677000a 0xd6c4014ad1800a 0x14f429d8a7286b7 0x65e07a81969007) (w 0x2b4e1c6841b0d85 0x20ba120c42d0481 0x14c43ef83db12ea 0x97c2e0497585ee)) (q (w 0xbac4268ad78bde 0x227c0c5815a909b 0x81c2e04ad98202 0x135444d861f046a) (w 0x2972103c005109a 0x113a426c4270dbe 0xfa41dc4adb87b2 0x13c450e4ae3871a))) (q (q (w 0x76454444f18966 0xec41fc855295d3 0x25ea576c2b908c2 0x2b2412c497b881e) (w 0x25c5654ac98196 0x2bbe1a083029597 0x2b6a3e8c40b0fa1 0x11f256dc56f084e)) (q (w 0x23ca480c47f1202 0x10341d848f387fa 0x1fc621387f095ef 0x2bee21084050895) (w 0x153a4a0c40d1281 0x1816258833f0c0a 0xe6a57ec5390f2d 0x2c0e3d082730216))))) (q (q (q (q (w 0x2c1e24181af1469 0x2c461c68aa50771 0x2c561ab8415087d 0x1bc257bc3df15ed) (w 0x14241de46f181f6 0x49400d831e9633 0x1d2c236819f066a 0x1eb401e87ee8037)) (q (w 0x12d2092c20f048a 0x1154562431f815a 0x12d63cd8844866b 0x136a379c6f30749) (w 0x8c1d8479b85fa 0x21c1a3807e8f5b 0x1f02592c0f11647 0x7640ad4b2783ca))) (q (q (w 0x2cae2f382c29653 0x1afa596c201132d 0x2c9419748019002 0x1ee2592c4110812) (w 0x1eb23dcc53105fa 0x6c45454915922a 0x120622a84810dd6 0xcba2dec40b0b79)) (q (w 0x1bae3ea85bd15f6 0x2a2e0c8818b054d 0x372310c4590c41 0xfc406b40938126) (w 0xfc61358a7a81af 0x11221afc35f0889 0x9840714b2f87ba 0x10844d440df81be)))) (q (q (q (w 0x2cc620483aa84c3 0x2102597c40d165d 0x24c406883ab003a 0x2106077840d15ee) (w 0x25c2599c56b1145 0x103c039497185a6 0x6fc03d40738656 0x2cd61a686ec837f)) (q (w 0x1841b385570dd9 0x2cde0eb815e8aaf 0x13e2375c3d10dd5 0x2c9c15841d183a2) (w 0x14c43cd4b27856a 0x2ce625e85b28f37 0x2cee1cb89930605 0xf120dfc353037d))) (q (q (w 0x24921a9c39107aa 0x10418049258a6a 0x15b44ad4b3d95e2 0xaa615480dc967f) (w 0xd141a086df0da5 0x1b7e2f38a1c8da7 0x24125a0c45510cd 0x8dc1e749059136)) (q (w 0x6f424742378a4e 0x14c417b8459092e 0x167a273c4e709d6 0xca44d744eb80c2) (w 0x24de49b85e0935f 0x1e6a5a1c0150221 0xac177479b892a 0x23825a2c311062e)))))) (q (q (q (q (q (w 0xbfc4b14b478a5a 0x85c059823e92c7 0x7f4043423f8a6a 0x14c41e44b4981ee) (w 0x2d36205832e9697 0x96c38982710529 0x173c2ee86fb0366 0x2d462b885bc969f)) (q (w 0x11225a9c5430ac5 0x240394b5581e6 0xcf416d407381de 0x148411d4b578042) (w 0x1d1a5acc52f0ad2 0x1dfa5adc38d071e 0x1dd25aec76f0a16 0x28c4269825b0366))) (q (q (w 0xb0a3bac5390836 0x143433042c38026 0x23ba1dfc3bf0772 0x2a180c3010692) (w 0x1f2c0054661847e 0x2026056880891df 0x23be477820f0492 0x14cc12480a90d89)) (q (w 0x2adc32648ef91de 0x206e40d883296bf 0xcba419c24d0559 0xffc1844b618822) (w 0x9bc45d43098712 0x1fae1f087ea87ff 0xb2616483710649 0x225c15381ab0e25)))) (q (q (q (w 0x96c0b14371928e 0xdfc3b241638aa2 0x255e07989568ecb 0x1c4a3f8c52d0fe1) (w 0x2d962208b6387fa 0x14dc28387e90ad1 0x1b0c1c684d08fd3 0x2da61488b678ab2)) (q (w 0x28d41dc838d0e25 0x2db60d986fa96d7 0x2b6a412c17f1049 0x125426d4adb81f6) (w 0x1b4e21686d289b7 0x1582398c3df0e61 0xaec37945618a5e 0x2b261ed8ac88de7))) (q (q (w 0x1ea1adc15506b5 0x2060438081036e 0x1c541be84b11339 0x6de13782b90746) (w 0x267619f8a4b01bd 0x2a8a12ac2550c89 0x292e27f848b036a 0x27262b585431391)) (q (w 0x6d42454aa38cb2 0x2dbe295851d0ed6 0x134a58ecb1d0a25 0x14fe29f862515f2) (w 0x9cc549818f0e9d 0x29cc201876095f3 0x1542201c5c30c0e 0x1a12303c53b07d2))))) (q (q (q (q (w 0x109c4b94ad195a2 0xc645254b718a5a 0x14c424481230236 0x12542d9873508b2) (w 0x6bc0d984828237 0xc4e16383128633 0x1b52244c0610191 0xc0439e45b38262)) (q (w 0x1636145858c8e6b 0x1f3641885270f99 0x228a525c9310015 0xb3400d48a38ada) (w 0x23e200dc4590e82 0x10144a8474186c6 0xf6c4d549518726 0x289400549ab815e))) (q (q (w 0x204a4d5c9ab144b 0x204e1ec80ab0732 0x2a9a47ac1cd11e9 0x29f45494aa7957e) (w 0x10645b64a7d8972 0x10fc10584f6957f 0x2dce1ed80d08417 0x2122508c56b1421)) (q (w 0x1ce447d48498b86 0x2dde15c87e096eb 0x7a216ac2d50761 0x12ec54241e983ea) (w 0x1d820fac61d064e 0x20a0b1c53902c6 0x10944ec408380de 0x2acc51349d985fa)))) (q (q (q (w 0xe1448d85689567 0x12542b0491b8a3e 0x15ac27d832e96f3 0x14a227dc4d91392) (w 0x15a2294c1830ed6 0x120a243c3cf090e 0xb125bdc1a9035a 0x179c19388df002e)) (q (w 0xa2c50289c30b96 0x74625b81d091bf 0x13fa00dc4970035 0x105c53949c3897a) (w 0x2d562068b5496fb 0xc8201dc34d0075 0x1bde25286f71582 0x20123e9c4290fa5))) (q (q (w 0x1bc2129c64504a6 0x1912402c4050846 0x125449c47818f02 0xf4457d493988b2) (w 0x2bee2958b529583 0x9625bfc5191499 0x2e0606480cb00c6 0x43c2d7828b1165)) (q (w 0x259a5c1c0151167 0xd5c4bb4b85916a 0x1836259860c92ef 0x258a16ac40b05a9) (w 0x2e43e64963815e 0x10ac5a940b9817e 0x134626888d28f9b 0x1c625c3caf91395))))))) (q (q (q (q (q (q (w 0x3562a1842b01aa 0x12d243ec26b10f9 0x11844814b8987f2 0x278c1be85531717) (w 0x29842848099074a 0xec2284c2010802 0x152e1fc854b138e 0x27f2249c4930ad1)) (q (w 0x271e1ed87df05ee 0x80411a81af0ba1 0x12242cf80c88ba3 0x14b421589a88b3f) (w 0xf8c205870c9353 0x1c363ed89aa8817 0x25924d5c94d0f51 0xf6c06549658156))) (q (q (w 0x91432249fd8162 0x11a62138468848b 0x23e624d82f711f1 0x19125c6c0050d49) (w 0x5f426349f593ea 0x223e4478644898f 0x2e3e06e80d701c5 0x1b9a5c8caa90e25)) (q (w 0x79c4a14b938b22 0xe020f3c2af04a2 0xb5c1974251868a 0x4142a5884a85af) (w 0x94619b82508a97 0x172a19bc37708a1 0x2e243d3437784e2 0x24c4054892c88a3)))) (q (q (q (w 0x1d4a3d3c0cb01a2 0x131c27f47538966 0x24b61b783aa898f 0x2176064885d13fd) (w 0xbb2499c4151265 0x4bc04e42ed8966 0x12344bf8322825f 0x1e845c849438642)) (q (w 0xa34145884292ff 0x257e271895e93ff 0xfc24d5c9ab0c89 0xe4c59843f184e6) (w 0x22ec57687529663 0x1fe44084aed8966 0x204613289d28ff3 0xce019803d1285))) (q (q (w 0x1eb61d587ad13d5 0x1f8219bc0f3066d 0x1f1615d891d0f8a 0x2a6a31fc82b0c7d) (w 0x170c46a482b882a 0x112c4548b0491ab 0x73c2a74337866e 0xe8c2a941cf84e6)) (q (w 0x3bc22748a99176 0x250e2068982923b 0x2ca2454c4b31151 0xa1c16049eb8262) (w 0x2a6e2968b528583 0xea213fc27f0c89 0x12cc50e43a9919e 0x140429b8772919f))))) (q (q (q (q (w 0x89c32247738abe 0xeb628f83ac844f 0x100a4c5c49b1315 0x287651882910526) (w 0x13da178c2f11341 0x2cea4d0c4cf0356 0x1912518c32d0856 0xff422042138426)) (q (w 0x2cee28881ce9653 0xe6a16ac3df05a9 0x2a2c153890f030e 0xd5c0e8418784da) (w 0xef21cdc7130806 0xc645ad8b1d0122 0x2a24186830f0afe 0x133c0d589a10bf6))) (q (q (w 0xe6c027804b0a72 0x295c25985f68737 0x176c04882950a26 0x17140bd8585142e) (w 0xeec18681d10b92 0x106c1dc87b516da 0x12c29c839b071a 0x15bc369404b809e)) (q (w 0x2bc462404f95b6 0xa0e14186448123 0x1912089c1130c89 0x8a43224225844a) (w 0xa5636286448453 0x1912115c22b0c89 0x1b1c322422d845a 0x46608c86448737)))) (q (q (q (w 0x1912123c2470c89 0x83c32242498492 0x8461088644841f 0x191213dc27b0c89) (w 0x48c322411f823e 0x96610c82588247 0x1912111c2230c89 0x1e0c32243b9907a)) (q (w 0x1b163f986448807 0x19120cdc19b0c89 0x203432246c79046 0x1ed63fe86448f07) (w 0x19122b3c5670c89 0x219432246298c52 0x1ff647f86448fe7 0x19123d8c7b10c89))) (q (q (w 0x1fb4322480d929a 0x184e30986448fdb 0x19122c4c5890c89 0x293432248239362) (w 0x1f2e3e58644907b 0x1912428c8510c89 0x2c0432248659556 0x206640c8644918b)) (q (w 0x191212ec25d0c89 0x1b4432245b18b62 0x124624886448da3 0x19122a0c5410c89) (w 0xedc32247078e0e 0x1c5e38b8644876f 0x1912367c6cf0c89 0x196c32248ff94aa)))))) (q (q (q (q (q (w 0x1c4638886448cb7 0x37a4a6c2191591 0xc7c32240df8432 0x4960928644863f) (w 0x2672477c8ef0c89 0x46c322499d8432 0x23c647886448237 0x191200dc2190035)) (q (w 0x2dfc32245478a8e 0x86610c8b809363 0x191205cc0b90c89 0x24e432241e783ce) (w 0x1eb63d686449273 0x28c2322c7c50c89 0x30c22647c587b2 0xa644bf40c3888e))) (q (q (w 0xa6629c84b3150a 0x11d21adc4ed06b5 0xcc625e85050662 0x8aa282ca850e25) (w 0xea213dc21104f6 0x11c21d4c3d10722 0xf7c4204a4d8f6a 0xdde13483769083)) (q (w 0x262617b8989138d 0xf1428f84e30ad1 0x16124e3c2f70a62 0x228252aca7b0f6e) (w 0x228625984b71506 0x255e211840712ad 0xa761c883d30539 0x10341c883d70755)))) (q (q (q (w 0x28764f78a1c94af 0x157a541c2550459 0x2aae29685430856 0x9cc0ad818b1525) (w 0x2c44d8418b81fe 0x146c11449b1924a 0x8d448280a69593 0x2c5a580c5110716)) (q (w 0xccc3784b1781fe 0x1bca378c42715b6 0x11b245fc2bb117e 0xb2e16584bd0942) (w 0x16c1ed80af0191 0x12f63ed873a88db 0x2d9203bc01f00ed 0x3dc1564adb90ae))) (q (q (w 0x26845be4b5383ca 0x2d6e1ca88e29343 0x2df604c88b30e9d 0xcb419583810101) (w 0x24003806b0dc2 0x6dc4e9400981d6 0x12cc2fa41b784de 0x15444f185530a7a)) (q (w 0x17d60e48abc8703 0xcba370ca3d0889 0xaac12c4a3d8a86 0x92155c815019a) (w 0x48609084730346 0x68e182880f0555 0xaae1c883e10555 0x14e44858909160d))))) (q (q (q (q (w 0x19dc33e83c10996 0x1aa43aa86b0860b 0x1e4409880ed14f2 0xc161c88385060a) (w 0xc1404f80ed0191 0x131423980fd0cb2 0x195c291812107f2 0x68c15582e10c86)) (q (w 0x260428c851f0722 0xd2c1a482f50016 0x128424b8329063a 0x13ac50983e1064a) (w 0x1faa155c2cd12fa 0x2c1558259102a 0x284c166831d05ea 0xf841c8897d09d6))) (q (q (w 0xc1613786868557 0x1d541378af70d11 0x19641fc86e7060a 0x68c4c082e1070a) (w 0xd2c17a83490016 0xb3418e8325092e 0xe444be84eb1426 0x68e1f085190a3e)) (q (w 0xaac0d1824d07ed 0x68e4be84eb07c2 0x4840d184c511fd 0x148c19482f50016) (w 0xf8419284a1063a 0x2d84166897d09d6 0x68e1668a630726 0xaae21f85691455)))) (q (q (q (w 0x13dc26585690cb1 0x1ac4359863903b6 0xd0c00d82ab0cc6 0xd941a283670682) (w 0x14641fc8333065e 0xd8c1aa83910a3e 0xb3453183930346 0xf8416686f68037)) (q (w 0x25f427583930a46 0x6e00d81db8346 0x1acc35a881b0dd1 0x1a42155c6630d62) (w 0xaac2228a970bbe 0x193c1fc83550da2 0x157c36885768557 0xd0c19084970556))) (q (q (w 0xd941a283670682 0x6c4c08333065e 0x13ac0d1836303b6 0x147c29383930722) (w 0xf844be82cd0a32 0xfc55c401b92d2 0x76e28b88dc8347 0x1532155c9dd08e9)) (q (w 0x297c22142cd8a6e 0x10643fd43058afe 0xd9e1bd8b2e8667 0x161a1c9c56b12c1) (w 0x47c11543c18056 0x74e1bb81d2823f 0x2db2221c4171651 0x185c30d858310ae)))))))))) (q (q (q (q (q (q (w 0x104447e45178976 0x8840c784f48bbf 0x145a0eac26d03aa 0x10043b0825b0322) (w 0x235a28bc53914c2 0x13ea2c7c7130b1e 0xf6449244fb892a 0xe2e1c58aa08c37)) (q (w 0x14d41cc80b3079d 0x8044f18b7c8167 0x170c2d6463984de 0x14ec1be810f0b5b) (w 0x264137845b14c2 0x198e28589e28b87 0x170e1378a610b86 0x9bc38a83eb13a5))) (q (q (w 0x135448043eb8802 0x28fa26ac5ef0c3e 0x217c42783110056 0xbbc49046b586ae) (w 0x17bc23180010022 0xe2419385c70b6a 0x20b2177c50d127e 0x16ac1cd4463868a)) (q (w 0x1e603c81828737 0x28622f7ca550b91 0x1b4610080030116 0x8cc374c38f0fed) (w 0xa1c2f7458d8b1a 0x99c53d46f78516 0x1fae17185ec84cf 0x184e10782490c25)))) (q (q (q (w 0xcae196832b0705 0x14e43b788930ff5 0x17ec1b086de865b 0xe0e13788a886c3) (w 0x11f236fc3a3112d 0x141c55a8acb0062 0x9bc44b85510b8a 0xc4400783c08063)) (q (w 0x1dac105400f862e 0xb0404c86648783 0x276a23ec201132e 0x19d2332c29315f2) (w 0x100432647fb8802 0x95e12b87289037 0x123a394caa90b91 0x297220ec48b083a))) (q (q (w 0x13240ea482d85ee 0x80423e85690cae 0x20ec13f880c88fb 0x2bc563484f8e7e) (w 0x213e42783d50e7e 0x1b120b9c1730c85 0x3ec1ec80d104fe 0x1b16327873f0ca2)) (q (w 0xf6439f80fb1449 0x235e13f822c9127 0x193c36288930ca1 0x224e51686428d8b) (w 0x194407d83d91261 0x1b16327873f0d8a 0x1cfc076827f0559 0x9fc38848dd8386))))) (q (q (q (q (w 0x190c0b080fd11fb 0x2a46ec8dd008a 0x84c11448ff8fbe 0x193c1ed83b89203) (w 0x2bc09d43b991ba 0x213e427864c8277 0x154c15c84b10ab5 0x48c38882650f0e)) (q (w 0x214420082530ca6 0x15cc3d842538e7e 0x20022adc4350e7e 0x8d437381290262) (w 0x1e0c38881ff04ca 0x94c2ad86530246 0x190c39f88510016 0x2bc1e1864b0802))) (q (q (w 0x31c068809f0156 0x18fa129c84f0e7e 0x26dc22243c38f16 0x100412980e501ee) (w 0xd5c33f4253909e 0x3dc06380b10ce6 0x2144329455b8786 0x2c43f9463f8c96)) (q (w 0x23741dc82530c8e 0x31a129c6c50c9e 0x8442a282630276 0xe6c156859b02ce) (w 0x1cfc13f80ed11fa 0x46438c88f68277 0x19c25382570922 0x59e39f896507b6)))) (q (q (q (w 0x4ee129813b0c9d 0x31a12bc11911f9 0x95c07682638e72 0x95e32782530e7e) (w 0x192c32686f30ca5 0x2c31488fd01fa 0x10d413b81670e7e 0x94c12b805f00b2)) (q (w 0x9dc40d864f0d8a 0x59e362843504a6 0x9fc129c0ed0561 0x59c21a873f0ae6) (w 0x94a09dc6c50276 0x2c441e41678e7e 0x95e488856884a7 0x194a13bc521044d))) (q (q (w 0x2ddc1d7439b84ba 0x6c32543b987f2 0x1b2c42a80768923 0x10bc3ce82ad01ba) (w 0x4ec1d980ed0ad2 0x206439f82770e0e 0x1b3c10982110e22 0x60c0dc8af280ef)) (q (w 0x1dc36782110e7e 0x1dc0ca8af280ef 0x59c2b987110e7e 0xf7c456813a80ef) (w 0x32c2b3822682cf 0x4ec1d9873f1262 0x1dc0b3807701f6 0x84446482ac80ef)))))) (q (q (q (q (q (w 0x3b403b873f0d9e 0x164321407784fe 0x4ee107880880b3 0x2094043834700f5) (w 0x17407b817d03e2 0x103c1ba8a4880f7 0x19ec00d867282cf 0x9de25f85008373)) (q (w 0x1d1a0b7c16f0c85 0x178c3c882c7076a 0x40c082857907e2 0xe341c7820110c6) (w 0xd1c2fe8712868f 0xe3c1c6894b04d6 0xd1e100877f10c6 0x144c1dac53b0b9d))) (q (q (w 0x5c09887e10bf2 0x2a9452943f19182 0x144c2fc84b30f2e 0x285c4ac87f7076a) (w 0x17242e583f10afe 0x218c2fe890b0b8a 0x23aa1dac2010efe 0x55c28985391006)) (q (w 0x172c50d85f70c4a 0x40c10088db0b8a 0xfa458f4157820a 0x14f412f855112ce) (w 0x97e100886304d6 0x4ac0e4830d02bd 0xb8c12f81570bea 0x40c1a382010efe)))) (q (q (q (w 0x147459f4157820a 0x117a12fc42d07e6 0x934543430d873e 0xfa6391832e873f) (w 0x6921f8c0b11189 0xf6402741a583e6 0x10be00a8a44809f 0x83c11d813f0805)) (q (w 0x17403f445f848e 0x2a40dd800b00d6 0x117c3ec823b015a 0x14bc10784030d8e) (w 0x92410782270492 0x140607280e70c5a 0xa0c0378093171d 0x117c541409382fe))) (q (q (w 0x219222fc52f0232 0x14bc22f800b0152 0xe1c326431f863e 0x19441ef86ff0fee) (w 0x18b40228b36870f 0x4a41c3892901a2 0x2a4327800b0476 0x231404f80b1015a)) (q (w 0x924297820f0caa 0x394280831f0c86 0x9243f287fc863f 0x194218fc31f041e) (w 0xf645af4387939e 0x92407280cb07be 0x1cec05c8b5e88bf 0x117e124845f0162))))) (q (q (w 0xf7c06380b116bd 0x924072845f01a2 0x151c45e87ec88bf 0x141dd864d070a) (w 0x1964328864f1456 0x27c05880ad0152 0x117c124831f041e 0x159e22f86508777)) (q (w 0x18c32182a502c1 0x1f2431b459b808a 0x39c2cd863d0c6a 0x32c1f083d5018e) (w 0x151c07e865901ca 0x92418f83bb0a82 0x31f8ace 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(4,72543814309124651277680773),(7,1842016232959148050),(13,15369674953),(20,10847144912193109417993),(22,222105711337516),(24,272377941877222488447625052204),(25,574474001738252496559116836999),(27,963883583378350217),(28,13825794191),(29,126457260597391),(32,1148550411634647175),(33,64987179143083960426365063),(36,508946894765039623),(37,314470925343002514428791169033),(39,1148541614467702977),(41,31133049948873632766033936),(42,653661659850430338636724617220),(44,9195020328),(52,628947897750361596845895303334),(57,15101173893),(59,1581108),(60,932347388990988431),(61,7121222414911411372165),(64,62871743399174749788635270),(65,8892267487368991350926),(70,72544109497560029528653957),(72,1040449725718405255),(73,779210706599944244),(74,118209782169747),(82,62128917127173),(83,387322213545590788),(89,999917328065290387),(90,8191327264457543311495),(92,7859141720754028060724),(97,9445746397716005126329),(106,77077138554231571474866308),(107,121508518387858),(111,8117432178129396400181),(137,95119098552372),(140,92919806599220),(141,4888650045273899197649841059971124),(143,1031427680707649588),(144,8449626707038510841989),(145,125905155432500),(146,1148524020133584948),(151,727992162744884661441249214468),(154,508963389318815791),(156,17531416839961858464342022),(157,1040432681274368052),(158,109414628007944),(169,1035927981732978822),(171,2292127712169610170401659776475173),(177,572007734506324014),(179,9445818456958974927041),(183,8560118003803140194344),(185,8560118009300698333224),(188,174830805057590),(189,220455974060076),(195,35737685041184),(196,1318928),(197,571986292754423846),(201,101165136871433),(203,1153045212618490030),(205,101167016550452),(209,1107994922022486151),(210,72846488364282292471103628),(219,8560320627847918526517),(220,959366782899519542),(223,16040190086),(229,1842034374364053553),(231,67073766473773),(232,62127776047145),(233,15089729411561979904017),(234,4169459592355054501933),(237,140203706310878),(239,33852284393686771224117264),(243,5192928280799765094242450769231924),(244,132503634845841),(250,1837530227329900588),(259,11510574386814464906978965355292613942267603107844),(261,631424986975576898877453369392),(262,49481513058308),(263,12282388532),(264,12550823988),(265,12013690932),(268,65289078628657383081123893),(270,495452588557656105),(273,103916265316404),(274,846777896962129972),(275,103366442500148),(276,101167016476724),(277,103366039732276),(278,103366442385460),(283,74357129229051205103542439),(284,101167352037526),(287,968375087236694163),(288,140202699579596),(290,106115288719412),(291,101717107875892),(292,12416639028),(296,8855513638850856026253),(297,135254360121396),(298,12416524340),(299,631424986976103888760581185670),(300,864792845495894069),(302,828724460621889588),(303,77077913376038259464462529),(304,9076811514592278274198),(305,968375085692944516),(307,1318507669546836966703999601491972),(315,77380144857962414540718253),(317,12550701108),(318,88518270132316),(319,12953559092),(321,12684992564),(322,74357830281905344559308966),(330,1107986675685048372),(332,572019281861713973),(334,1148536116775346377),(335,567485442510143532),(340,9482495750330356285580),(341,8560320682279045922876),(345,9408924951217557602464),(350,436899746289295377),(352,213859374129196),(353,1459212463588810761),(356,72846340893926240267346056),(357,1085493419445952713),(358,16845209692),(362,123709353992325),(363,1031444175261311109),(372,617055276256231441),(374,62129185718340),(375,2069055869455447472104112944218152),(376,7969961827575354916999),(381,1085494518890438791),(384,77078245480472634164043910),(386,29319661219429146532298756),(388,51683154108442),(389,3136207730449156767750),(390,4021845122764042027045),(393,97926681115942210632744964),(396,6912786479),(397,574473094970082798742581878982),(399,959367330306359329),(403,3342426),(405,1080984321119551632),(406,572019281995948097),(408,77380144830940816575168676),(409,572019281996030039),(410,6913040431),(411,77380661308244735986761873),(415,16108069005),(419,26297236003461472692117545),(425,1108007568553976006),(429,1031386441974095889),(431,101553901355201107836796944),(432,277328795487595779609856622608),(433,123709689569481),(435,8892344075504248758432),(437,123709689569425),(439,14832804046),(440,414380648103903264),(443,224854490456110),(444,8892253978219376681096),(446,50581561843748),(448,2292140084315710142173144487862276),(449,508962288934854709),(451,123154966519841),(453,549493036313665555),(457,140203907621071),(459,1148538315999994054),(461,1026921877694283828),(463,118210453495974),(468,69219305198682468769243342),(470,138003206545604),(474,18777292767210844568589869808991150116),(475,101166748041268),(476,7859258793451202519076),(477,824241749299200033),(479,88859848194340626935234600),(480,5172623568025123707359615014010928),(481,1080973871396167761),(483,999917878962077846),(485,628947897159993720095716720790),(486,1031448024156020871),(500,70125741290955412197654664),(501,454916894383153205),(502,288262265613172780),(504,140202162446388),(505,9408884439714182652111),(507,118760209318024),(509,224306882388053),(511,486444289657151541),(513,12685000756),(517,123709353992393),(526,5172623585556725316543522345894022),(527,69275608629334),(535,46181971582982),(545,69825498669088),(552,7969952762092520382505),(555,140750441873584),(559,123707339472929),(561,9076843046387410673871),(564,77380661380305078736838828),(566,118210990178439),(572,101553901355195060523114529),(574,347129557624292552169910970642379984773160),(576,38085295852459621597265964),(579,5172633493308279950223075567788182),(580,972888031169265797),(582,1071984270166769830),(584,15369674824),(585,77078097870500594793889958),(597,1049465172316979241),(602,454914143926263849),(606,7969898764534979756183),(609,8560320698774472466596),(611,596759038582136548216446255279),(614,49482385776684),(616,38387527343386027790549036),(617,13503588686185794158686),(618,970583076095590593494317072430),(621,9076883578784258318534),(624,9445881518900375175340),(627,76775645059170552631640265),(628,1080995317645107374),(629,13490077833),(632,97927160843884165281136689),(637,9408924972111030395086),(640,77077507326918578766512161),(642,486435492892885036),(644,33853502000405471316860981),(647,495452587550908438),(650,77380661375799829842026646),(651,572018732038889557),(660,77077544414123640489361580),(671,1837538474472554583),(672,127005875159092),(675,12282265652),(677,65289853058609664890413097),(683,7969925795479465107589),(685,4868310679546705867946562291376182),(688,9408924972660920164535),(690,140754603065566),(700,213856219611140),(701,70126220757660545743331415),(702,9076622340863510519943),(703,218254266122244),(704,1080989268317151304),(705,213858904293420),(706,222652312633348),(707,224851335888900),(708,959351393092788276),(710,2089303612808252242256434259353604),(711,382838957568016428),(712,869295894964731965),(714,3252501),(715,216195324652478471),(716,3350805),(718,567488741514772519),(719,972888031169265810),(720,38083524775852071021019158),(724,3318049),(725,106115288604724),(726,2400346),(727,3252517),(728,9408924967159872192564),(729,463909248217456662),(730,3350821),(732,3252519),(733,3285287),(734,77380144799408472895103136),(735,3350823),(736,216057927548972),(737,69214582255665719229718568),(738,217707194990636),(739,3219546),(740,222105241501740),(741,224854020571180),(742,59380406231045),(743,3317850),(744,255033179546553311831286497284),(746,508967237542346769),(747,3187007),(751,959379433189539985),(752,1040432681274671254),(754,3219781),(755,3252549),(756,3318085),(758,77380661294669605875671081),(759,1480759518735630159382039777918980),(760,3252551),(761,77077581330115492394139814),(762,62127776063529),(763,218259904036963),(765,3244122),(766,30239724216356),(767,3318097),(768,454917444138770437),(769,508966138030858257),(770,1080994217462071418),(771,6376087612),(772,1085491219885859022),(773,55531511709741),(774,508962287793905705),(775,454900949786730537),(776,1148541615004664012),(777,8412688185644268306484),(778,1085493419378811013),(781,1013431976379170999),(784,8560329707622524969126),(787,140202833862860),(789,508962288129548305),(791,1153045212618522808),(796,30226540074116998070968360),(797,132506252427473),(799,8412616118698609647668),(802,6788910781414049914932),(813,101167015632948),(814,436889300727111688),(815,101709120978984),(816,7932928714642998476932),(817,67626139557933),(818,222109872087093),(819,38386604753960421074182162),(820,436889300593090577),(821,27204041003599790977957927),(822,1076461478293659798),(823,1085494517682479270),(841,119303454752840),(848,15100813376),(858,4169401056556357287989),(865,463922444504809545),(868,8560329707621518287023),(870,59379802611780),(872,30830006724629745713348627),(873,9445881502405955821775),(874,463909248217432086),(875,463922444504735766),(876,25841275027464),(877,8781695141206782714022),(878,1071984270166614182),(879,46733875224635),(880,64684910555972235048960032),(881,51682885394454),(882,9408839395470833500310),(883,8523579452),(884,463918595274096659),(885,9445818456958974992544),(886,114358941237381),(887,12953329760),(888,9408852906269715570881),(889,454914145604149284),(890,977386677893398592),(891,180758892809592302941532995588),(892,1040449725517078711),(893,8523726942),(894,69822255308813959751778391),(896,77380661308244735987212496),(897,1318976),(898,972878684649226304),(900,12953526312),(901,12415664168),(902,972895730502402208),(903,9076883578784056991945),(905,49481915940908),(906,59379802447925),(907,103366442246196),(908,968384434159108228),(909,14765711573),(910,1148519072331612310),(911,9445818463007429484711),(912,101708449873960),(914,1842001935952134150),(915,118761551667401),(916,1819513626642726956),(917,56631627382820),(918,10805313600),(919,1319008),(920,123709353541768),(921,950360688727212182),(922,347129557624270270462336029041352206762118),(923,981903480318476494),(924,14429642884),(925,12282159236),(926,77077544414117043620905126),(928,70125999554385140944257157),(929,567515133149659182),(930,504464188006678574),(932,69825028694060),(933,8855482116403384385732),(934,117112082825309),(935,32989040255012),(936,2662490),(937,62129185456164),(938,572010484829143110),(939,463926291520200745),(940,508962289740324937),(941,454892702644117542),(942,100615448576132),(943,4169401049959085973511),(944,8523710556),(945,1080989267109191734),(946,9445818456959444811921),(947,9445818464106941382829),(948,9408924972660719100111),(949,140204578291884),(950,35737685065760),(951,67077793128493),(952,454914145604223049),(953,5192928282312693481392688195829852),(954,38387527302854182846308396),(955,8412616117598292582454),(956,508960089106333704),(957,9408884439714383716527),(958,508960089106333764),(959,29140413947945),(960,106115557081140),(962,6174695484),(963,50583239688252),(964,4169419059958408093734),(966,122606351818844),(967,38387896282777701094793260),(968,30240126844950),(969,118761551708253),(970,8560320698775009263749),(971,67077793423452),(972,454892702174330888),(973,1085494519158989007),(974,122608030015634),(975,122060220833975),(976,67077793030189),(977,436884902009708561),(978,9445746397715198877729),(979,972878686864015505),(980,118761685950660),(981,9445818464106941358256),(982,8117540287062052216884),(983,495452589698629654),(985,508946894765039624),(986,124806919127092),(987,328789163828887559),(988,8523409190731657134287),(989,1040455223679312073),(990,972895730301067411),(991,9408965501208202059959),(992,12953559214),(993,60480052568102),(994,77078097834468499038855368),(995,1071983720276877513),(996,55617339782617703767531593),(997,125906363392052),(998,1153061708849963223),(999,1148550411231879313),(1000,77379554463064067738771616),(1001,77380661380305078804144288),(1002,77380144799408473029337248),(1003,9445746396066469306528),(1005,972888032779960453),(1006,67077793423420),(1007,127008023060627),(1008,62129185521700),(1009,508946894630821896),(1010,1040432681274720431),(1011,463926292795432998),(1012,9408947485154250383430),(1013,633902377325933420680554405929),(1015,1148519072331612326),(1016,1148541614467752086),(1018,463922444504735782),(1019,463918595878494230),(1020,609136625549358438073316745351),(1021,954863183070994486),(1022,101167016558644),(1023,9408852906269715513494),(1026,9408852907919050186945),(1027,508966136420106257),(1029,495452589698654246),(1030,887312493034127412),(1031,1148555359906676919),(1032,103910359081028),(1033,140202833797267),(1034,117659959222405),(1035,101167351906343),(1038,450399000030494729),(1039,990895283188793477),(1040,56631627399206),(1041,101167352021044),(1042,869289845570257029),(1043,72846304040972138493558920),(1044,8855337954475728314409),(1045,53332421566544),(1046,9408879932815282159817),(1047,70125667467947571359662214),(1048,972894631594369157),(1049,869298094457880736),(1050,8560248631284561657991),(1051,4169455102500597702660),(1052,1130533264211607716),(1053,14430150852),(1055,9408924968811891458255),(1056,15101239480),(1057,4649079462212430839852),(1058,454896551270432809),(1059,508962287257034793),(1060,405370150784114692),(1061,59380406648868),(1062,77380661366794279854874822),(1064,6788856736019498213428),(1065,31131979875570177766735876),(1066,106115355779217),(1067,222659628245087),(1068,495452590638030889),(1069,508942496047636512),(1070,972865490509774993),(1071,53332421550148),(1072,572010485097603104),(1073,391843407506776071),(1075,62129185767492),(1076,53332018855968),(1077,69826572492860),(1078,1004423677880828044),(1079,124806919282838),(1080,175375997321260),(1081,567488741313462316),(1082,567488741514788908),(1083,27381211229),(1084,125357748953229),(1085,68916889244808477935108256),(1086,6174498869),(1087,247606143699950350403966746630),(1088,1148555359906676951),(1089,90712461066248),(1090,1040453574143418569),(1091,981902929958609095),(1092,30528476322565931942617094),(1093,391858250309730311),(1094,572006635061755948),(1095,9408924967160811806772),(1096,118209782145156),(1097,125905154768936),(1098,6174416941),(1099,6174548027),(1100,4132358936425484615696),(1101,56631425687559),(1102,56631627227183),(1103,59380540940324),(1104,34156176055558711644823556),(1105,77077913376038258994585776),(1106,59380540940356),(1107,140753663172791),(1108,62129185660988),(1109,1153061708514517214),(1110,1736791),(1111,9408924972110828986569),(1112,14942326625993236824068),(1113,30225543814817483055210500),(1114,423386197420032007),(1115,6778396717),(1116,328798509677707281),(1117,59380406452284),(1118,108312969494662),(1119,454910296508047396),(1120,2751774725),(1121,9408965504507341160640),(1123,66498890031621681033175176),(1125,972895723387936791),(1126,124801348304932),(1127,97927160843884165750923334),(1128,504463088360833068),(1129,4132570628148563394604),(1130,450409446398009348),(1131,106115221454900),(1132,1819489987478298665),(1133,1764713253186938012756388855562244),(1135,2292159901028925955884932053524512),(1136,9408947495606255362220),(1137,8412688192243150422148),(1138,1026939476592099475),(1139,7674732831760427630725),(1140,217711825920095),(1142,62129185620016),(1143,127008962437172),(1144,138001058660404),(1145,7248552027),(1146,35737148137504),(1148,72846304000439192561197189),(1149,8523395679932774531204),(1151,1040449724912550020),(1152,101166076813364),(1153,33853944789817235360546820),(1154,463924641380319239),(1155,38085295852459622939680841),(1156,67076383744045),(1157,3959857188),(1158,77078097798372623286501414),(1159,67077457584181),(1160,1076486768202145926),(1161,1013431426489106636),(1162,8302007727800624390277),(1163,119859250946199),(1164,4132561619849797025836),(1165,9408947493956248854598),(1166,1153045214564909264),(1167,972895729965523104),(1169,4990042282926429514364092131991689),(1170,999917878962176183),(1171,508960090515644448),(1173,508966138030718993),(1174,118761551708366),(1175,463918595744276548),(1176,118759605141639),(1177,53332421566486),(1178,69825095983126),(1179,571986635757446627523355132049),(1180,1085494519158644788),(1181,46180696375300),(1182,116004785676310),(1184,15101255893),(1185,123709555384467),(1186,53332421566496),(1187,50581897322528),(1188,1153061709118578919),(1189,3099323250600973582342),(1190,64987179260195144132116533),(1191,549493036112338997),(1192,15101288661),(1193,77380144799411771899830473),(1194,990910679573143685),(1195,1148550411231912081),(1196,51682885427219),(1197,9445881521099398504670),(1198,1085491219885859020),(1199,1153061707843379407),(1201,1040450275608510599),(1203,423386199365828612),(1205,9076770979996205965462),(1206,118761551708365),(1207,9408879927867479834831),(1208,1031448024223228109),(1209,9076798002144061571207),(1210,70126220901799928511668391),(1211,508960090515742793),(1212,1130525566757953671),(1213,8302034751047589240992),(1215,4501514520122691592238),(1217,120960776315027),(1218,454896551404675113),(1219,118757994446857),(1220,8523368657784785150148),(1221,8892402627247341117606),(1222,9445746397715736690881),(1223,508967235931873297),(1224,131957301805245),(1225,9076798003793396162695),(1226,508967236401635369),(1227,35737685082148),(1228,463901001746030614),(1229,2597141),(1230,8855504629451436851253),(1231,70126220906302428560302216),(1232,38387564227870826728915002),(1233,77380661380308926557970608),(1234,4990042282019735149658621567631494),(1235,1026877343580725289),(1236,1148538315999994006),(1237,65289927318511757613383732),(1238,91816133935174),(1239,139653010940109),(1240,999917878961954868),(1241,30829748465705265861550086),(1242,116010826260646),(1244,423386197419933718),(1245,19647073935790005314174980),(1246,3800452665382795665449),(1247,1040432681274720422),(1248,463922444504735795),(1249,72846562326921515114274992),(1250,589329584920792348176835461254),(1251,77077544396112542662516937),(1252,1148550411634614491),(1253,69825028612140),(1254,463922444773285961),(1255,79171347292193),(1256,495452590168531017),(1257,53332018757692),(1258,959377233897848968),(1259,67707742059747068282585233),(1260,1040455223410811063),(1263,50581561778213),(1264,131957436235919),(1265,50581092057133),(1266,4685981958111276490793),(1267,72846562344937562689806512),(1268,1148541614467629239),(1269,4169428067157797052452),(1270,1153045212618490032),(1271,69826371133527),(1272,567514579836780588),(1273,49482318487568),(1274,9445818439364641030196),(1275,1062975420302393508),(1276,1107988325019869350),(1277,88859848194340627136561192),(1278,968384433152778400),(1279,4095636587263532916780),(1280,117112150016204),(1281,1153054008711504032),(1282,62126769414176),(1283,463926290647785513),(1284,972878686863818884),(1285,100066363097104),(1286,963870386218524806),(1287,495452590638293065),(1288,77077913344508114606137545),(1290,1085491219550249153),(1291,1787976884513071108),(1293,47832447107091),(1294,4685981961959097663543),(1295,247617327813474943094565183558),(1296,132505782591689),(1297,14315123789751604518916),(1299,1013427027100237960),(1300,9445818456959444689056),(1301,139652338819167),(1303,999917878961766535),(1304,77078097834465200302645448),(1305,609138438975003871660595593416),(1306,4685900884519474806828),(1307,124809335447748),(1308,1144037465621504206),(1309,463924642588205063),(1310,140204578554060),(1311,49483727937542),(1312,2656412220204165152772),(1313,508967237542551600),(1315,999917878961954963),(1317,972878685320396932),(1318,8560320682280388689972),(1319,1148524020133937302),(1320,118211661537463),(1321,52782799994964),(1323,123709488275657),(1324,454899300049502253),(1325,968384431541895313),(1326,9408852905719624179910),(1327,217709812637783),(1328,67076719550524),(1330,120960574890117),(1331,1148550411634647206),(1332,454892702644117512),(1333,9076811516241478590662),(1334,3800484190580187258921),(1335,9076766459352336187558),(1336,463901001410486280),(1337,508966687316852782),(1338,216195324652363781),(1339,7969961814929762943112),(1341,17531453724441157293981700),(1342,69825767161901),(1343,31131795439656287464644612),(1344,51128498700292),(1346,7248502869),(1348,62129789771824),(1349,59927746158624),(1350,1035941177416278183),(1351,4169464116847885893676),(1352,508963389520125993),(1353,8523710524),(1354,38387490413872933992087596),(1355,572010485164728400),(1356,4685981954812607651913),(1357,1153061707239350487),(1358,55531444805705),(1359,463926292795170823),(1361,1085494518890586238),(1363,224306882338848),(1364,7248240693),(1365,1153061708313092311),(1366,62129789599789),(1367,30829748429675369062522886),(1368,222109872169004),(1369,68010194893609953733836933),(1370,67627347927078),(1371,1753173),(1373,3579096240096901709868),(1375,69825498636335),(1376,9445746396066402181280),(1377,56630687752199),(1378,6913015855),(1379,118760209318038),(1380,135802035404852),(1381,218258762801158),(1382,13490003984),(1383,117661972742198),(1384,117661972824128),(1385,572013783632502857),(1386,37936372719621),(1387,12064612022053197168684),(1388,463926289976598566),(1389,122408425145856978944622624),(1390,6107603004),(1391,131945757810729),(1392,67076987822125),(1393,51133398310982),(1394,123709890969806),(1395,15101305038),(1396,508967237810921513),(1397,7248289851),(1398,972894625084514364),(1399,1035942826683719814),(1400,1148550411634647238),(1402,12885942327),(1403,15101239492),(1404,69822679785517),(1405,1153061707843354843),(1406,69826572492892),(1407,15100813328),(1408,255045269948591727323793113092),(1409,62129185398829),(1410,1148541615004565708),(1412,13429734143800574967852),(1413,106115154362518),(1414,3221561349),(1415,1148518522240155798),(1416,59379735519302),(1417,29688357502980),(1418,4169401060405856100425),(1419,490921499461754888),(1420,67625804152854),(1421,391853304319385607),(1422,4501464976128744243250),(1424,972883634666340502),(1425,7637744768020833730696),(1426,66801010715975157009186952),(1427,1153027619828269201),(1428,53332622925856),(1429,1787975236386856964),(1430,35737819324452),(1431,8302034749398523125920),(1432,14698610901),(1433,77077913376038260135559344),(1434,936862535302389893),(1436,1085494519158907076),(1437,67075779764269),(1438,77077913371533560258347208),(1439,9408965510005369061569),(1440,62129320009796),(1441,1315106070263595045),(1442,12027736550504988745796),(1443,9408924967162288283820),(1444,8892267498363100954760),(1445,8523395679932775022742),(1446,1013431426824708302),(1447,572008835762855990),(1448,72846082639509208333557920),(1449,869298094524981393),(1450,8302034751048126169233),(1451,116561655931021),(1452,9408911456361325715622),(1453,8412688192242478899332),(1454,508942495577907241),(1455,1753300),(1457,436900295038320684),(1458,3579091720553550413856),(1459,38387490413867435091771436),(1460,38387490413867435091746860),(1461,4685864846376607006764),(1463,77078282337941882249027756),(1464,9408852906269715611783),(1465,968384433152589960),(1466,1040453574210543748),(1468,9408924972111030132919),(1469,56629546852399),(1473,3689641578957212287013),(1474,3468379745208156700676),(1475,69825028612149),(1477,33853944663714794848952324),(1478,139652204838999),(1481,7121271971551084798044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9244eb85350529 0x117c072831f070e 0x2b8c529431f8776 0x163a1ddc6e705c6) (w 0x172c29f445f8512 0x159e2b587008a7f 0x22322cdc6071651 0x129c32144438886)) (q (w 0x4ee124813a894f 0x1f3211bc51b046d 0x2f405c451b8a5a 0x2f61ee87d08173) (w 0x28c2178c3db05e1 0x10b44e345e38a5a 0x18961ec86f08bf3 0x1c32314c0f1164d))) (q (q (w 0x15ac23446c587b6 0x1b1e29687c488d3 0x1ea365c3db1311 0x9bc32d407b800e) (w 0x1b3e0358b248cb7 0x29ca079c0f3066d 0x6c3094337899e 0x1076295841c899f)) (q (w 0x246a243c52b090d 0x3ac42e46138a32 0x1bfe08188da8de3 0x190a2a5c54b08a1) (w 0x7b432141eb83d6 0x7be0f7864283db 0x190a08ac1150c85 0x78432141138226)))) (q (q (q (w 0x7de0fb864283c3 0x190a0fcc1f90c85 0x126432144a38946 0x129625286428933) (w 0x190a24ec49d0c85 0x92c321449f893e 0x16ae2d586428497 0x190a0fdc1fb0c85)) (q (w 0x59432141e383c6 0x18e031864282cb 0x190a033c0670c85 0x464321405f80be) (w 0x93e12786428233 0x190a123c2470c85 0x504321413f827e 0x50e0a186428283))) (q (q (w 0x190a0a4c1490c85 0x45c3214147828e 0x47608e8642822f 0x190a0a2c1450c85) (w 0x5ac321425584aa 0x5a60b4864282d7 0x190a0b8c1710c85 0x5540a7416d82da)) (q (w 0x5460aa8150829f 0x12ba093c155024d 0x55425644af82aa 0x5560aa8258895b) (w 0x8aa12cc0051439 0x2c5c549464381fa 0x7e40b8470184e6 0x1a0c00d86848e0f))))) (q (q (q (q (w 0x15b432c470d8d16 0x7e438484568e23 0x92411344578ada 0x23c1064723841e) (w 0x1bcc54e8771020e 0x87c4e9408f8802 0x83615d84010de6 0x88444485111115)) (q (w 0x181e30383708e7f 0x1d1e4798761083d 0x19823c1c6070881 0x1c1a330c24f00be) (w 0x19c0b847078496 0x93c033816e8f17 0x1f1612589be8f63 0x1f3629a824f14dd))) (q (q (w 0x2c2c5278521090d 0xe843ab47d194a2 0x1c5620087148743 0x32c064815500cd) (w 0x474168808c8fb3 0x19c25383228fdb 0x51c12587ee8fe7 0x1fbe2b786588497)) (q (w 0xb74289845b0bed 0x171419e8021070a 0x99413580e30756 0xa440258498867b) (w 0x3f418b845908de 0x21ac3a784ef0ca6 0x181432a833d1526 0x96415c82930996)))) (q (q (q (w 0xf7c57b840d15f2 0x195c326864b0a72 0x193c19ec201000a 0x15c407d80770fde) (w 0x17c51343858c8e 0x18160548b2089df 0xf7c3028ab31495 0x1cea3f7c24d01f6)) (q (w 0x2bdc56380d1003a 0x20061ef824d01f6 0x1bf2239ca3708e5 0x16400546fd828e) (w 0x13bc302880381a2 0x20261ef824f0dde 0x19241378a530dcd 0x28ac32686511012))) (q (q (w 0x155412786fd0836 0xb944d9441b8766 0x7645b5804b02be 0x19241478b5d0512) (w 0x15cc314862c8097 0xfe432987ef06b6 0x13b42aa86e710d6 0x2afc32847ef849a)) (q (w 0x1fbc13583ed1002 0xa8432685390f42 0x12e117841b0096 0x194454c83fd170d) (w 0x191c1468703067a 0x192c002804b09da 0x93440b404b8caa 0x1ebc3248483013e)))))) (q (q (q (q (q (w 0x132c32582e3065a 0x964323432d8096 0x12e196804b0996 0x5a212cc0ed123d) (w 0x12cc2a5432d822a 0xd143fc882e867b 0x1f1c24b845909ce 0x25521a2c2f70a62)) (q (w 0x102406a441b86de 0x35614e841b072e 0x994137872d01c1 0x1026137845081c3) (w 0x16c00582170e39 0x120e05880cd00c2 0x14b437c85270485 0xe5c1f442438162))) (q (q (w 0xb4c1d843e98bf2 0x132444042d38822 0x5a224bc21d0823 0x151a0b4c0fd0386) (w 0x17c06644e78232 0x2b40a28b0a8a97 0x116408e8794828b 0xb643d447958932)) (q (w 0x1fe651c83aa8fdf 0x7840c182150f89 0x127c0a3817103d6 0x1be40a387328f8b) (w 0xd12399c24f0162 0xb6441d43458fbe 0x205e1a48a8c9013 0x1c6240cc1190459)))) (q (q (q (w 0x743d447198732 0x20be0a386609037 0x239410988930451 0x54c0b7483d84aa) (w 0x4fc0c1415382e6 0x213e38e82150472 0x208a0f7c1ef02e5 0x6c43ad48239126)) (q (w 0x1ea432c1c91512 0x85c527406d80da 0x7ac02f832c80f7 0x149c10b85290016) (w 0x92c0a281470a4a 0x2aa443942178e12 0xed2196c4b31606 0x210c27943b5868e))) (q (q (w 0x127c18044f383a2 0x1484292873d0916 0x51c0be818109ca 0x14ac10b824b028a) (w 0x1ee054807a82fb 0x27e20c0c2310b19 0x1dac40742178a5e 0x4a444184708463)) (q (w 0x14965338459092a 0x16360a384990c41 0x924107865b10b5 0x2b143894843863e) (w 0x42c232488388aa 0x79c11d44658972 0x496122820f024a 0xd40c1811302e5))))) (q (q (q (q (w 0x1b4c28140358282 0x1ce4372414189be 0x205c52341e787aa 0x304330800b0f7a) (w 0xa12060c05900be 0x29c2122c49d0286 0x1822142c05103ae 0xf643638567107e)) (q (w 0x19861b4891c8acf 0x14b42138b711349 0x18541e6800a8da7 0x221c26f884c8c2b) (w 0x254c2078407065e 0x1d9c5b74407884e 0x130a3b3c4d91666 0xcbc2728183022e))) (q (q (w 0x158c57d85650a8a 0x7ac157411788b2 0x151427281830f02 0xabe2d585630aca) (w 0x13c3128a9b065d 0x25b4489404f884e 0x1c244f644c38756 0x1ef607a8a288f03)) (q (w 0x109c1c98a3d0ac5 0x9dc25548178a5a 0x9de1b484df0a06 0xcba01ac03502d5) (w 0xf7c07d85bd100a 0x1014211844c82d7 0x228c3d5895c8847 0x13644e4849d03f2)))) (q (q (q (w 0x140e1ef898c889b 0x181412684ef1005 0xcba277c3df01f6 0x3ec3ea87d702ce) (w 0x112c202836282cf 0x2f431383dd089e 0x214128807e817b 0x13244f084f70386)) (q (w 0x112e02f800a84a3 0x67c0b9460580b2 0x1814063419f8332 0x2c8c01c807e8c4f) (w 0x7b40b98171033a 0x2a414a41ed80c6 0x1f5e08c82288fab 0x1fec3ac85c30cf5))) (q (q (w 0x19c433986750cfe 0x195c1ab88688ceb 0x10042e147598c96 0x3941c381ed0952) (w 0x93c058884f0eb2 0x194433a86490c9a 0xfac2e186a683db 0x193433ac0050802)) (q (w 0x7b60f6865115a2 0x1d660f683f10c8d 0x1420086e10d55 0x2b3c18f86510c9a) (w 0x7b60f6875915a2 0x3a0e5c1cb064d 0x18e2007c0970746 0x193431cc3eb0802))))))) (q (q (q (q (q (q (w 0x7b632881ed0c92 0x224c2afc8f10abd 0x18b4329806304a2 0x111420980e504aa) (w 0x2144296835712ee 0x195c20082bd04aa 0x192c002864f0aee 0x194432481ed0c9a)) (q (w 0x158c29b8a6083db 0x24441e242518546 0x158c2b2851f12f2 0x18c0b946e18a5a) (w 0x18c4251889303f6 0xfac33d41fb8cf6 0x1e0a2e1c7fb0b86 0x7ea3acc26f0802))) (q (q (w 0xaf4428825507e2 0x3421f8c40104aa 0x18dc1f2806301d6 0x100432582bd07e2) (w 0x140f6875904aa 0x7ee42881fa87cb 0x12ec08785af0c31 0xfac200809906fa)) (q (w 0x213c0c2826f0e2a 0x19d412784ed0162 0x7ec325410f8b86 0x39c08782550a02) (w 0x192a087c1ed07ca 0x18e408741fb90a2 0x8b415c8810821f 0x194c2518893149a)))) (q (q (q (w 0x43c12a81fb04aa 0x112c0b9410f83da 0xedc13d81e3006a 0x224c12a89010946) (w 0x43e087864c806b 0x19220f6c5071209 0x22c42e8410f821e 0x61c143802d1166)) (q (w 0x43c32841fb965a 0x2c407780ce821f 0x93c53b43b7849e 0xf64077864707cb) (w 0x19ea1f8c8130c0a 0x11f2280c67f1152 0x195c52c87a10a6e 0x32404f82870ba2))) (q (q (w 0x80429681fb01ca 0x18141f88655012e 0x264213881307b2 0xeda1f8c10f156e) (w 0x2a041c043b787b2 0x27c3c881af026e 0x2643a780970192 0x170e100860507b2)) (q (w 0x204c30283d90191 0x6bc09b830a8c33 0x9ac30c809f0f22 0x19c407785c304e6) (w 0x1a3c4098605076e 0x43c1f88ad10d1a 0xa5e4388296826f 0x342018ca8f0061))))) (q (q (q (q (w 0xf640778a2f0896 0x4dc213881304aa 0x91c4114137821e 0x13d423d82348617) (w 0x1dbc25b850b0fd2 0xede14582870b1e 0x8f209bc137156d 0x93c058861b0a4e)) (q (w 0xfc623d87e8847b 0x8f209bc1370c99 0x2b9211ec52d084e 0xf6436385670cc2) (w 0x4dc08784270ad6 0x4de5148816821f 0x43e002810f0c9d 0xcc419783691345))) (q (q (w 0xcc62b584a31126 0x14b4213856b09c1 0xfe426f87728897 0x43c326447b865e) (w 0x1ec0588626821f 0x128e32380ed0e12 0x298225bcadd147d 0x7b610084b703da)) (q (w 0x70c0f581e10781 0xd5c0f68265055a 0x194432b852d0802 0x128c03b870901da) (w 0x115c087864b0caa 0x15bc02741ed821e 0x193408781ed009f 0x290c3b58410821f)))) (q (q (q (w 0xab40e181eb03c2 0xf0628f83c483db 0x43e326810f156d 0x128e1f581b70cf5) (w 0x43c1ed824f0905 0x3943ac44b78c8e 0x12da2b3c64916e6 0x12de32886490c72)) (q (w 0x163e04f87030fb1 0x2a0eec1dd0ba9 0xf34252c4a50fda 0x9bc11e80670a02) (w 0x15ac48e423d9026 0xf5c213823d06f6 0x1e841f881d4847b 0x1e4414385d10cae))) (q (q (w 0x7ec072894d013e 0x756100822f0a5a 0x3bc35b846d0949 0x2640ea86bd0706) (w 0x204c0338427012e 0x1cbc22741d5847a 0x10d40ea837b0ad6 0x43c25b83d7084e)) (q (w 0x7ee2b5840683ab 0x2adc32681d50c91 0x19c12780d083ab 0x278a11ec3e301de) (w 0x19321e6c1870872 0xf345c241d583aa 0x2cb400a82011706 0x11141ae8a0a879b)))))) (q (q (q (q (q (w 0x120c07286790ff6 0x43c1ed82550d8a 0x46400543f183aa 0x95405780ab02a6) (w 0xf6c12a80cd0233 0xf6c241415380ce 0x44c0f74407848e 0x129c203815283df)) (q (w 0xfc40ea810f0cae 0x95413e86c482a7 0x225c46f427d8802 0x9f432843f18802) (w 0x1b9213ec1d5021e 0x46440c83c70e32 0x99403383db04aa 0x100422084130c0e))) (q (q (w 0x101e1178657094e 0xf6c12a8119019d 0x129c20380e500ce 0x9f4328822f0cae) (w 0x19240a981d5021e 0x1cbc36240cf956e 0x26c208cc43504aa 0x4640874153884e)) (q (w 0x342067c1d5019e 0x33c55b411981de 0x1e1c15c82aa819f 0x33e067864c83ab) (w 0xf8c03382550231 0x9f603383f68233 0x33c155c3db0e12 0x33e002864f021e)))) (q (q (q (w 0x274c56e88370aa5 0x33c326410f8802 0xad40f08196819f 0xaec35a40f581ea) (w 0x65e32b864b0ca6 0x6fa0f0c6510932 0xe4245848f05fe 0x7840db8648837f)) (q (w 0x65e3288197019e 0x2c40f0c24f0471 0xb5c23842b5828e 0x239c23a42d79352) (w 0x13d431883550962 0x2ec0e1898f09ee 0x122c0b7816d0992 0xbfe08e849908b2))) (q (q (w 0xcac0b28b5700fd 0x1124068808d065e 0xbfc0778ae700e6 0xb5c0df88130c0a) (w 0xf642138b75023a 0x14ac24c845907e6 0x157423e408d819e 0x1e44094848b022e)) (q (w 0x47416b809f011a 0x109c29583d916ea 0x116424c83f308b6 0x195c0cb864b019e) (w 0x45e1c18652811b 0x47645d830d0f0d 0x80415d8b2d04de 0x45c34e867f0d72))))) (q (q (q (q (w 0x22ca046c649011a 0x2d5c06f8117830a 0x3bc1fc899d08ea 0x9bc07e809903aa) (w 0x33c22d8499165a 0x2340cb8acf15a2 0x65e1c186a681bf 0x23456886ab01be)) (q (w 0xad4067408d800a 0xfc0f040df811a 0x116424c8621083a 0x65c06781bf828e) (w 0x23406f8ad10d56 0xf6c1f4408d800a 0x37e17b849f00ce 0x23655b80cf011a))) (q (q (w 0x1ec40b881950be5 0x51c24f8067049e 0xe64019800a832b 0xbdc41687ff0e82) (w 0x1942019c3d70f76 0x33c046849d036e 0x51c36e87cc832f 0x1ddc3fd878683ab)) (q (w 0xaec08e41e18cf2 0x2cb431c86970d5e 0x78208ec26f0402 0x65c137811d03aa) (w 0x33c046849d09b2 0xe5c51041978c92 0x12741ed81d592ea 0x148c17b84d91316)))) (q (q (q (w 0x2340cb82b5915e 0x12740db4197819e 0x1b7412789be85af 0xbfe26c849d028e) (w 0x9bc06782d703c2 0x33c32882d7023a 0x654251411d811a 0x9bc3288509093a)) (q (w 0x13b4067811d060e 0x4760cb8ad1011a 0x14743b383f30c11 0x27242b5842712b6) (w 0x127408e8ab7032b 0xe7a046c0cf011a 0x33c323811d828e 0x6ac1054197811a))) (q (q (w 0x29843a785370702 0x29410081ed04ca 0x111407289770826 0x14ac384840106ae) (w 0x65c32b808d019e 0x33c06f86510c96 0x97c1974197956e 0x78626c856d1556)) (q (w 0x10fc29b8413167d 0xd5425884010a9a 0x127432888a309fa 0x65c0fc856d09b2) (w 0x1efa0cbc08d019e 0xca0f6c24b0a42 0x13c55b4033893e 0x26fa046c08d032e)))))))) (q (q (q (q (q (q (q (w 0x83c1238197828e 0x12c415c86cc8417 0x1164449846f08e2 0x60c1088228848f) (w 0x116449c8893048a 0xaec17787708497 0x91e24c824684bf 0xb5e20082550735)) (q (w 0xb5c34e825f0d71 0x43212fc4010766 0x37c12f410d8b5a 0x2340678477048e) (w 0x16bc2e940df8802 0x37c328425f84ea 0x91c12a863e81bf 0x37c04682b50802))) (q (q (w 0x50c0b840df819e 0x1942123c49d03c6 0x78206fcab701be 0x15b426c849d0f56) (w 0x1c840cf41e183f2 0xcec26282db003a 0x1264449846f08e2 0x23406f803308b2)) (q (w 0x54086419f819e 0x2a1445d8271117e 0x1ddc33987630cf6 0x67c019820b0ce2) (w 0x43606780df011a 0x4a411a809f090d 0x5b40ff85210a4e 0x68416d801d0456)))) (q (q (q (w 0x11c419d84c50332 0x116424c889308de 0x191432b4199819e 0xcc329864b04aa) (w 0x109c019810d0332 0x193c06f808d019e 0x5941254033800a 0x27242958a670662)) (q (w 0xdd43b38948821b 0x15ac0868769065e 0x33c019849d1392 0xaba019c0df011a) (w 0xcc2b78ab7084e 0x33c295808d01be 0xb042c940338c9a 0x27fa046c015013a))) (q (q (w 0x180c0ee82871516 0x1b4404640cf81ce 0xe7c0be408d8216 0xb9402440df828e) (w 0x42e52f89268093 0x4362ca85b9025d 0x203a097c33b1321 0x13a411b41658cda)) (q (w 0x59411c871d1102 0x2a440db86528333 0x296c4e7419f8caa 0x191c3ac80e50162) (w 0x195c0cf84ad0343 0x1aa4562829e836f 0x3fc283853d000a 0x1004137837d0aa2))))) (q (q (q (q (w 0x19440198555036e 0x29c40228566836f 0xa8411781550caa 0x12b401981d9036e) (w 0xc20cfc033033e 0x1dfc56e828b112e 0x67c354840104de 0xcc0db8201000a)) (q (w 0x1c5414389188063 0x1af4503828b0efe 0xcc0db82010062 0x27c0c98a708063) (w 0x1ac4359899903b2 0x6dc11781550062 0x1d7a018c0330542 0xc4324419385ce))) (q (q (w 0x104c4bb864a833f 0x293c2908198836f 0x6dc32380b1049a 0x9643234199833e) (w 0x193c0cf819907b6 0x87c2fe4199800a 0x10043bf890d10ea 0x14b41008555036e)) (q (w 0xb8424b419f8262 0x14b41e483c70a3e 0xd7452d862c83bb 0x3b40ee8413087e) (w 0x27c0cf83db0802 0xcc01886491332 0x29a0cfc6550332 0x64e4cc8193014a)))) (q (q (q (w 0x43c017831910e9 0x140c98099014e 0x25c4cc82010efe 0x140cc819f0d52) (w 0x195c01880330aaa 0x6f40a840318ca2 0x149c0d18569161e 0x27a430d80b10a3e)) (q (w 0xc4213852d0c8e 0xf640ee410f8066 0x109c0878999013e 0x772018c0330062) (w 0x5464cc810f813e 0xc655b80310ca9 0x64e15085770a29 0x64c32480b10fa1))) (q (q (w 0x6840db41938162 0x53404041998ca2 0x18cc03880650486 0x2094005419f8d06) (w 0x27f40a680390786 0x93403d8b0b0bc2 0xd541ae80e5033e 0x10044bb843f0882)) (q (w 0x1e7406e40398162 0x178410a828100ea 0x3b4126807b149e 0xcbc0cc80390d12) (w 0x64c209842d0856 0xe601886470162 0x1e2452c809704cd 0x1d610089850132)))))) (q (q (q (q (q (w 0x17a432882c513a5 0x25c04c802d0dee 0x76403a877f04de 0x1d601c82010066) (w 0x9ac0a6c53d14c1 0x29c0e485968327 0x64c53d879110e6 0xecc2aa877f012e)) (q (w 0xe404c80750402 0xe632b86510066 0x2c44d48073065d 0x192a03ac3d913b2) (w 0x25c143828b0bde 0x7645ae872f0fb6 0x1d40aa86470c92 0xf645ba800d009e))) (q (q (w 0xe421384350062 0x1432786570066 0xac56b82ea8063 0x208408381351602) (w 0x29c4098810108aa 0x76432a865313d6 0xe6208850e8057 0xa7c0d7864302b5)) (q (w 0x148429b879707e2 0x99420983570ac6 0x281442d8441088a 0x225c0ec852d0aaa) (w 0x14b412840758802 0x2284282413580ea 0xa842bb81348333 0x20209ac0330062)))) (q (q (q (w 0x1c41b9806508da 0x10b412081b7070e 0x15dc03a80e5026a 0x1c601980310542) (w 0xc403ac0770c91 0xc7c323407180e2 0x9c413481988103 0x4d64f5885b0516)) (q (w 0x19420ccc81f0455 0x1484461407180e2 0x138c2a28880833f 0x38c06e8ae701ae) (w 0xcba06bc06b084e 0x37628f85430f72 0x35c20184e51101 0x1cc06e8813084e))) (q (q (w 0x17e4197407387b2 0x1143d940d78f76 0xf640a986468343 0x6820d1c03100e2) (w 0x32434d863d05c2 0x6860ee83c70de2 0x76409a82a3076d 0x68404f86550c92)) (q (w 0xcc0d180770a5a 0xc4517800b001a 0x1c4409842707b2 0x18ac1ad8652801b) (w 0x192432580730c5a 0x2c0198077001a 0x109c1ec8031145e 0x2972006c0711026))))) (q (q (q (q (w 0x94170833f13ee 0x4c416881230daa 0xc1c1d986550056 0x18404f864901ae) (w 0x2c006897b0b3e 0x1dc2138033145e 0x1c41ec81a31026 0x3603880ef0062)) (q (w 0x195a012c283023d 0x43c01c400d801a 0xac17083c08057 0x54a015c52d0bda) (w 0x3455b403187b2 0x1f04419400d8c9a 0x148410a816510aa 0xe607b824d149e))) (q (q (w 0x1c610088631275 0x26f2039c1031481 0x44520857f14be 0x2b0c4f58a711436) (w 0xc1206bc1d90262 0x286c00880e706ba 0x2b0c4f58a7101ae 0x57a06bc1d90262)) (q (w 0x43e1198a1714ea 0x185c0d787b70af1 0x3fc25d8903053e 0xdf41f586df0e2a) (w 0x26404b8785074a 0x13b42aa826f0802 0x47e3288033001a 0x48e45785230df1)))) (q (q (q (w 0x2e2a09ac2710c15 0x217c5428011061e 0x6bc20f815b02be 0x11144a38441053e) (w 0x155444b8647063e 0x1004019800d09da 0x194455b811f0766 0x3fc5628296823f)) (q (w 0x54e2a8837d0a0e 0x214c0b2c21f02b5 0x2640c9815304e6 0x229a0a9c401012e) (w 0x19c20d0c68d0ada 0x1e344fa41a380ee 0x6de006856d111e 0x191c3248b790ca5))) (q (q (w 0x5840d78028837b 0x682014c1050eb6 0x54c0148647037a 0x5e42ed85bb001a) (w 0xa60198555023e 0x191c0a9c1b70c91 0x1944200811f0052 0x1c543bf89188053)) (q (w 0x288a08fc20107d6 0x9c44ef41b78582 0x4c40ad8011036e 0x100458441b794e2) (w 0x7762e581f4837b 0x194a0fac28b050e 0x56c094865514ce 0x7d41388553031e))))))) (q (q (q (q (q (q (w 0xa2c08f8401036e 0x342768029050e 0x180410341b78066 0x216422a882115b2) (w 0xc02a41f58262 0x2c34230809b02c2 0x100415389d30aa6 0x26a001c5930b16)) (q (w 0x14ec22e8ad50716 0x1104389874710be 0xb042c980030546 0x1004047828b050e) (w 0x10041d981b7026a 0xa4143828b023e 0x2adc019800d09da 0x26401380a68007))) (q (q (w 0x29ec3c8815f012e 0x8040c980970efe 0x2d0c2fe40558132 0x185c30e85830b6a) (w 0x10042a881bd0a7a 0x56c12f8110814f 0x29e053825b0b3a 0x14f423085fd10e5)) (q (w 0x10042a889d30aa6 0x8240458234826b 0x9d44cd809a836f 0x4d412d859d036e) (w 0x1565868055014e 0xc3c02880e90889 0x17742f285a9058a 0x58404dc29b0bb2)))) (q (q (q (w 0x2c344e98553031e 0x29e0ba81770802 0x6440b0809b0d99 0x100458680a7031a) (w 0x212a04dc17502ee 0x15404d81010972 0x13b42aa83b30802 0xc0148033001a)) (q (w 0x24642a74003956e 0xe00186508053 0x15615387a50aa1 0x12ec2a683f90185) (w 0x89408885b50c3a 0x56c0af80fd0022 0x9bc134829f035e 0x13b42aa805504ca))) (q (q (w 0xdd429b85210066 0x14b42b18543065e 0xc1c9856b084e 0x1f0c32a4011801a) (w 0x154134829f035e 0x1364197801106ea 0x159429b85430992 0x155429684270ac6)) (q (w 0x3400183930ad6 0x175c0bc4011956e 0x13b42a784bb0c2e 0x20e45ab81a480ab) (w 0x147433d86710596 0x56c07e861b0982 0x99412d8297035e 0x14dc28f855500aa))))) (q (q (q (q (w 0xe4c2b18543065e 0x15ac296842709c2 0x44002800d0c9e 0x111a02ac0330006) (w 0xdd404dc3f907b2 0x19f4092868c814f 0xa5c0d7875b0f86 0x29c2a8826504b6)) (q (w 0x1324019855500aa 0x158c2a1832f0a6e 0x109c2b284d90726 0x34327856b0a5a) (w 0x460018011000a 0x13b448c809b0a99 0x216432a405586ea 0x14dc2a1832f00aa))) (q (q (w 0x15942b184c909b2 0xe4c2b5852d084e 0xa2c3278033001a 0x18543704055850e) (w 0x189440983d90d16 0x150c197856509b2 0x15ac213852d0ac6 0x34002864f0726)) (q (w 0x21643de868c8137 0x159426c84c90066 0x14b42b18543065e 0x15ac002864f084e) (w 0x15404d800d0726 0x4600180050022 0x440c2844b0c9d 0xe0068003000a)))) (q (q (q (w 0x1dfa008c0770d19 0x230c00840558402 0x46006864f168e 0x2b740e688d115d5) (w 0x141c51d409b84de 0x26c2e280291596 0xa613781cd038a 0x26e200889703b9)) (q (w 0x684429804702b9 0x6f404c821f1596 0x17142c181df0c2e 0x225404b800d09da) (w 0x1004019887d0006 0x154455a81a0808f 0x20740ae40998802 0x2dec28683a5043e))) (q (q (w 0x6a4200809708fe 0x3c41594097835a 0x99404b863d0d1a 0x6a40d681c70132) (w 0x70c0068647008e 0xd7a023c0330006 0x23c46c85ff0102 0x100404d889707d6)) (q (w 0x2060e681c503ae 0x3427680330ca2 0xe8428940978006 0x29e33e809988aa) (w 0x86c05380990341 0x414425837d0a92 0x10040068033008e 0x68c2008152808f)))))) (q (q (q (q (q (w 0x25c32880470133 0x6ac08f8872808f 0x25e20088950326 0x26c04781f50ca9) (w 0x25c2008895038a 0xcc00684ed0006 0x21d40a640a78aaa 0x100444a81ab10e6)) (q (w 0x19440018555014e 0x71404d4047808e 0xcba04dc401112a 0x270a053c5431672) (w 0x10ac21f832f06aa 0x12fc4f340c38826 0x150c3b580a7065e 0x191c2b0877b1186))) (q (q (w 0x100424a879b0186 0xc0e1804709b2 0x29e002864f001a 0x3c633881230d05) (w 0x126c33980ed1065 0x12c4078856d09fa 0x12d408282651096 0x13640e18653041a)) (q (w 0x2043278401008e 0x3427680330006 0x20404c80a7000a 0xc00684ed0066) (w 0x23c152835e8103 0x26c44b85c90bfe 0x100444a81d7038a 0x12c41668010811f)))) (q (q (q (w 0x1e6c49c811b0186 0x136423b81c3092a 0x193c1178401008e 0x2042aa8097011e) (w 0x3427680330006 0x1dc3454011800a 0x274c33488988133 0x148c0ea409b8576)) (q (w 0x262c45782f707b6 0x1dc26c86830936 0x193c00880990136 0x20404b8895011e) (w 0x13b401985550802 0x140238003001a 0x12d41d1860e8023 0x44328404784de))) (q (q (w 0xa40fd86728023 0xc00684ed0cfa 0x1d92040c0330022 0x18d413b808f95ce) (w 0x15ac00181c30066 0x25e0088427001a 0x25c014808f0c79 0x15ac0e184ed04ee)) (q (w 0x109c00181d7001a 0x11a40fd80330022 0xa6008800d0102 0x1d944ab840f08f5) (w 0x14b42b5863106fe 0x83c0124081884e 0x75c014808108d2 0x4400680030386))))) (q (q (q (q (w 0x202012c6530066 0x70c014c0470062 0xc01981d7001a 0x194a012c0250022) (w 0x70c01981d70052 0x440ca84950006 0x18f2012c025001a 0x15ac3e783d90056)) (q (w 0x942138033001a 0x44001803303ae 0x109c006856b1156 0x4da001cab70022) (w 0x193c213856b0d42 0x44002800d0006 0x41439f40038c9a 0x43c49985ce801b))) (q (q (w 0x9a4145802d0b8a 0x39c47a81d70f46 0xd4c4b982568023 0x961ea83910a5a) (w 0x9bc57682d30ca5 0xf5437082410cae 0xa62bb86490006 0x25cc1a588bd0abd)) (q (w 0x20f4120832f06a6 0x20ec38d82550672 0x14b42f185770052 0xa600183d50722) (w 0x15dc28d8727065d 0xc1ea8029053a 0xae3cf80028053 0x6ac38982870c8d)))) (q (q (q (w 0x9bc3b681870b36 0xc437689ce8063 0xec57780ab0016 0xf541a983c912e6) (w 0xc600183910a5a 0x2c06d881b01a1 0x9544b9883d1356 0xe4429683d50e36)) (q (w 0x192432880030062 0xb64409800a8067 0x1cac0c784808077 0x194a023cb41114a) (w 0xae42aa80470076 0xeac1fc88970f52 0xc1c883d116e2 0x2024345403b8caa))) (q (q (w 0x1a3c17688130016 0x1ea41fc82b90076 0x2dc453582e10756 0xe44296802907a2) (w 0x17c1fb40298006 0xf5438481e70077 0x20630283f6808f 0x11e0018391008d)) (q (w 0xeb446140298052 0x195c001877d0572 0x9bc576408f8c96 0x23c35986890d5e) (w 0xd4c5ba82e10f2a 0xa4442852d07aa 0xec5ba408f8006 0xa400183d50e12))))))))) (q (q (q (q (q (q (q (q (w 0x4a4249403b811e 0xbf41e7809f0f22 0xc1c8852d09c6 0x294c4f18712811f) (w 0x1d8c1ff867a812f 0x13dc32b40998ce2 0x70c05d844906aa 0x1324242816d02de)) (q (w 0x2643c881290ad2 0xcbc20283b10572 0xb543ca891501ba 0x13c4098b750c0a) (w 0xf443dc852d14d6 0x1fc404f80290722 0x194a027c0030076 0x26e137809995da))) (q (q (w 0x7b432487950cae 0xec1e887f11122 0xee0018029009e 0xf5412a87d716e9) (w 0xec0018029033e 0x130a01dc03b00ee 0x13e1c883d10f72 0xa600180290076)) (q (w 0xf4c06a8727110d 0x29e1e983c50077 0xc1c8852d0066 0x76c4e24033808e) (w 0xf2404f87910252 0xe4429683d512c6 0x11e0478003110a 0xa424e84d90c8e)))) (q (q (q (w 0x14b405340bb8066 0x9143b540c38722 0x35626c88c303b6 0x44c141819f0455) (w 0x78429680d481bb 0xcc0f080dd0052 0xae01580290176 0xce0bb88d11551)) (q (w 0x20fa05dc49d0329 0xf4405d86d3081a 0xe44014802b14ae 0x15dc37040298006) (w 0xaa2015c00307aa 0x245c01083f701da 0x15942a283ad1062 0xf24055800b004a))) (q (q (w 0x25cc181834b0bc6 0x14b41a9839107aa 0xd4c01d80030056 0x19ea012c0030a5a) (w 0x1de2015c67f067a 0xcf434c8a4302b2 0x1e4402384c90cae 0x27c1a982e10056)) (q (w 0x12bc29683910792 0xa41ea8b750fde 0xae0018025110a 0xac357833d0d65) (w 0xc1ea8b750fde 0xc3cf80250052 0xae018868c804b 0x23c46185430e6d))))) (q (q (q (q (w 0xa432381510056 0xae00183d50722 0xc618184ab0281 0x13644b78aab0e6d) (w 0x15b447081f30062 0x2ac00587ef0056 0xf541a983c912e6 0xa400183910a5a)) (q (w 0xe4429680a7004a 0x1944001879f0006 0x24b41aa8b34804b 0x2ac00583110c62) (w 0x25cc17082b9057a 0xd4c41d87930792 0xae1c881a307aa 0x16cc32a82fd06dd))) (q (q (w 0x1c6c1e482e1013e 0xe4429683d506a6 0x14b401580290006 0x17aa012c0250006) (w 0x9432540298b32 0x194400180c30f3e 0x944a08002804b 0xae1ea8002804b)) (q (w 0xc1c8896d0005 0x94216842b065e 0x51c11c40258056 0xe441ea896c8057) (w 0x129c03382c88063 0x11e00783fa8077 0x195c1ab84450c9a 0x1d8448488d0811f)))) (q (q (q (w 0x2ee0128658814f 0x181418a82e10165 0x23c32540b3808a 0x21840078326811f) (w 0x2c4063400f888a 0x62432380c3849e 0x376031862c81ab 0x3c1ac828d01aa)) (q (w 0x1ce40358b4881ab 0x3740c480c70c5a 0xd5406a86490e12 0x2ec047800f06b2) (w 0x1ae0358262801f 0x3e325800f0c99 0x105c29c820d014d 0x191c03180c2811f))) (q (q (w 0x39c072828d0c5a 0x11a053c00f0176 0x30a023c00f087a 0x104c21d86470166) (w 0x18c2ad40b381ca 0x2e4a061c3c30d1e 0xd5c061864903f2 0x39432f80b3087e)) (q (w 0x2ab44e540b38176 0x10ec20b85590cae 0x1c2403580868187 0xf0c347806303ee) (w 0x30c21f835506ae 0x1ae05d80b301ca 0x1992043c4ed011d 0x10fc1ac80e90b52)))))) (q (q (q (q (q (w 0x2cc05d806b010e 0x192c053800f008e 0x26844bb400f8c9a 0x64c3b0865706ae) (w 0x11e05d864b0802 0x1bca035c9f11329 0x3c2008517020a 0x192c05d804709da)) (q (w 0x21e14680ba808f 0x23e3bf88451231 0x2aa4135884511a1 0x29e1fe81770406) (w 0xb1a059c49908dd 0x10941d440c38032 0x15c437540d58842 0xf642b8816681bb))) (q (q (w 0x9ac13985c481e3 0x43e30280cc8203 0xca426d83650635 0x4b436c41118936) (w 0x10945a680d48227 0x2c057896a81ab 0x2ce22c80b28237 0x1264245411f8962)) (q (w 0x2842091c459028e 0x1d444674125881a 0x93c37e412d89f2 0xae127802a826b) (w 0x1b6a05ec56f0179 0x2a4302413789c6 0x3ce079862c8153 0x13320a0c437143d)))) (q (q (q (w 0x2d6c005414d9266 0x54e20a890682a3 0x2a4a0acc479087d 0x2d8c57e411f823e) (w 0x14cc091416184d6 0x59e28587a08247 0x30a023c0470c99 0x25fc5a2890b0966)) (q (w 0x10042f385f10b92 0x23a442b84170832 0x14e41ab8927088a 0x5b6012864e8187) (w 0x3a40248a5f12cd 0x126052810d0b4e 0xef42d081570e9d 0x29403883470142))) (q (q (w 0x1c61ab81d10402 0x1ca20abc3fd1629 0x179c44e84f1116e 0x17ec2e7812d11aa) (w 0x8ea096c3150026 0x24d458e416f827e 0x1d3c333838f0142 0xed20bac5390402)) (q (w 0x211c0ba4177843e 0x2ec327417582ee 0x19dc012868082ef 0x1afc01286a882f3) (w 0x61e0a3857a830b 0x14e426984171395 0x9cc25c8a92831b 0x64648583ec831f))))) (q (q (q (q (w 0x28da053c0a710f9 0x4f6245848d027a 0x64e34880250d0d 0x65629c8a350f1d) (w 0x272a0cfc45508c9 0x42454041a395a6 0x2b0c3a780a113c6 0x26ea050c2730402)) (q (w 0x2b0c59680150302 0x5043c241098402 0x1417186d70fee 0x6960a089c08303) (w 0xb8c217887f06fa 0x6a60c0808b000a 0x6b629c8b3b0ea9 0x6de13780050775))) (q (q (w 0x8040508b19039d 0x187c0c640a185c6 0x41448582930b82 0x6ac0d7875a831b) (w 0x27bc05388d2835f 0xa240ca41bd957e 0x257c59e4195851e 0x29c2e441c58ad6)) (q (w 0x44c38941cf957e 0x7561b0803300a2 0x754082890b1105 0x1456985cf039e) (w 0x2c4419341cf85c6 0x7562e582e31232 0x50421781330fe9 0xb8c002887d1216)))) (q (q (q (w 0x2aa457188d08267 0xd820a0c2e310fa 0x67c38081ad00a2 0xb8c0028ad3039e) (w 0x5060a081d4833f 0x1f9c42282bf14fd 0x1a9a0a0c1410eae 0x1a920e7c6bb004a)) (q (w 0x198c48441db8006 0x49441f8b0483bb 0x102c1ee840d0cb2 0x63c0c841258cae) (w 0x5820c8c105035e 0x14e43d0884710ca 0x3f4258847282c3 0x21f44858aa907f2))) (q (q (w 0x59e0b3877e835f 0x13420f0c26f0019 0x172442b86fb0612 0x2664465821c83cf) (w 0x3f408f41ed93ca 0x47e100826f0442 0x256a0f9c7091081 0x15c43c041f58ece)) (q (w 0x3ec06e41f783f2 0x32c055808081bb 0xa3432340818e12 0x9bc435865283f7) (w 0x2c411f810e83ff 0x191c1ec824f028e 0x43e146864f0caa 0xf6407780810c91))))))) (q (q (q (q (q (q (w 0x193c05d864f021e 0x81e137886a821f 0x7d2087c10f0ca1 0x13120fac3690852) (w 0x3f400a80b3022e 0x116c13789710e9e 0x1cec015411787be 0x51c4da83aa8413)) (q (w 0x63c0ca420b849e 0x1b9c1fc820b0cf6 0x43c32883df04de 0x82e08780050c9a) (w 0x1cec02f872d01a1 0x19441ef865f0056 0x8340fb8670841b 0x13bc347420d8ca2))) (q (q (w 0x836328820d0cfe 0x51c01580a90e0d 0x1a8c5678ad1093a 0x141d9820b041a) (w 0xa4c29f402b821e 0xac087829115f2 0x191c27786488057 0x83603389d48417)) (q (w 0x1924385804b01f6 0xac0ff810f0ca2 0xae08780050c9a 0xcba0ffc2ff0cb1) (w 0x209c01d82f31546 0x140ed83df00ce 0x28cc2918736842b 0x272429584d90ed2)))) (q (q (q (w 0xecc24e82150cb2 0x1401581db07be 0x85632b810f0ca2 0x18b4329862b0c95) (w 0xf7c04d82148437 0x1944002802b03b6 0x76c105809b821e 0x43c328802b000a)) (q (w 0x7de0fb8690842b 0x7dc2b5844d0c91 0x2f607d80bc83ef 0x2b1c4988a0d01c1) (w 0x2bb407d8709081a 0xecc35d86c10d22 0x140ed822f07be 0x2f4324421d8ca2))) (q (q (w 0x21e407140bd8ca2 0x3bc2068af7043f 0xf7c3458aed04ca 0x15bc384862e844b) (w 0x8d41328098846b 0x87405e8657044a 0xf7c04d821503ee 0x1944002802b03b6)) (q (w 0x1e54104402b821e 0x26c08f86468137 0x1b240b8409b8056 0x1634034834b006e) (w 0x93c29981470246 0x19fa034c4590932 0x7cc324404b8096 0x13ea04dc09b0ca2))))) (q (q (q (q (w 0x196405ec56b03ea 0x6fc034411f8932 0x26c08f864700d3 0xecc015801b0ca2) (w 0x47c08b4123821e 0x1944015809b0246 0x2f40f98690822f 0xfc24740bd8932)) (q (w 0xba4319411f8292 0x10720a4c2190192 0x27c08f87910252 0x25c43a582b90292) (w 0x1a44341868f0a56 0x1a41ef84590932 0x140a08fc01b017a 0x526295842908c6))) (q (q (w 0x1a7c36087e30c81 0xeac202832f0292 0x181403182b9072a 0x25c4513874b008a) (w 0x1a8408f8709070a 0x45c05e80690246 0xecc00d83df0136 0x116424c810f0ca2)) (q (w 0x43c002864d0056 0x20bc066402b8caa 0x258c323824f0162 0x26e32783d50722) (w 0xecc32381ff00d1 0x61c32340698136 0xac24c8069017b 0x23b2034c09b08ee)))) (q (q (q (w 0xd5c3a9806302d2 0x194c32b821b04de 0x93c0ff81470c96 0x1a423b802b0c8e) (w 0x63c1038194821f 0x43c20c81350cf6 0x26c23b802b00d2 0x299409b836e80d3)) (q (w 0x51c11c873b0cb2 0x1a424f8647049e 0x26c034849f017a 0xf32034c4770056) (w 0x11dc0158b2d011a 0x2360bb8069073a 0x2d2a04dc42f0441 0x1a205ec3d50722))) (q (q (w 0x202034c08d051a 0x42a046c64f07aa 0x1260158049021a 0x28e10080a30135) (w 0x80411080151709 0x540868a5f0217 0x5601582010442 0x12601580a50091)) (q (w 0xc5a086c0690c91 0xada087c359009a 0x192a08bc1f90e22 0x3b408b86570092) (w 0x1a40bb801504ca 0x4343848477073a 0x8bc2c785a0822f 0x5413983e10402)))))) (q (q (q (q (q (w 0x27c382411f873a 0x2752091c2010b42 0x1c24091413781da 0xe7400a8273023e) (w 0x5dc08b806707c2 0x196200ac06908ee 0x54086864702fa 0x47435641178766)) (q (w 0x45c0bc819301be 0x2a5a00ac069002a 0x2d94074835910ee 0x2afc2e485a90b96) (w 0x37e20c829115f2 0x37c37a87d90d05 0x2abc38189b9013e 0x8bc1ce8abf15f2))) (q (q (w 0x10641488201116a 0x7e42b940df8056 0x3b413282ad0562 0x10642aa84350216) (w 0xe7406f81178e12 0x11dc015801500d2 0x106437e867081bf 0x197c23b802b002a)) (q (w 0xab208ec06901be 0x37c0fc80690cbe 0x70208fc11d01da 0x50c2468037069a) (w 0x47c3e0824709ba 0x1a406f865f0766 0xde08e81f9093a 0x106401b86fd0095)))) (q (q (q (w 0x197c23b802b002a 0x191a00ac06901be 0x197c00a80670f8a 0x5608e806901be) (w 0x23201bc0ed0101 0x56086801501da 0x2e3414680050d09 0x54025c64f0006)) (q (w 0x2d7a034caf50176 0xf6c13e4081802a 0x1a43848081001e 0x1a600a84770056) (w 0x20400787330c8d 0x11dc015801500d2 0xb420a85ce802b 0xf3452c826f0216))) (q (q (w 0xb61ce86490402 0x192432580a10211 0x1af2034c02d0056 0x1afc34d804908ae) (w 0x252a024c2a1002a 0x20656180a30dd2 0x285c05284570cad 0x40415082010b42)) (q (w 0xc6405080810cb2 0x192c1ce804905c6 0x1c2407a404980d2 0x1a40248651070a) (w 0x492024c64f045e 0x9bc00d83e10132 0x12401686510c92 0x1a63848136805b))))) (q (q (q (q (w 0x193c0248067005a 0x34405480ca805b 0x20600a86548093 0x1b5c58c87dd02a5) (w 0x80c09c408d85c6 0x6c4046889b0136 0x11542328a0f0fce 0x236137839d0c96)) (q (w 0x9c18980290139 0x772000c08b0002 0x40d4809b034a 0x192c013c2e30302) (w 0x204137839d011a 0x122014c02d0c92 0x191c127808b81de 0xb4014865107be))) (q (q (w 0xb601686468053 0xf841b883f9118d 0x394033894504de 0x23612783e10092) (w 0x23404cc23d0ca1 0xa601680290c92 0x26e01484570cb1 0x143426489ad16b1)) (q (w 0x1b5c3fb87af0826 0x1b3c004409d85c6 0x27c04e864a814b 0x482054c0810e12) (w 0x4540b984a905b2 0x2a4427886f03d6 0x51403d86050016 0x1df2054c709002a)))) (q (q (q (w 0xb8c0ab8357025a 0x2a435f869f0d82 0x19441ce80150136 0xb6014802d09de) (w 0xa4016806700d1 0x2be45b440298c9e 0x27bc34686710d06 0x12e45698712805b)) (q (w 0x243c1448673004e 0xb4146826f0102 0x14e41ce8015157e 0x2840d140278052) (w 0x26e3388683005b 0x19ca050c02b051a 0xac04d80a1036e 0x171a013c029004e))) (q (q (w 0xb8c1df85b715a6 0x106408b867d0ce6 0xb4325409b802a 0x26c01586510416) (w 0x9c1508029073a 0x191c57a8028804f 0x9e013806700d2 0xae12787c90c95)) (q (w 0x194412783df0115 0x9c01480810056 0x12404687028053 0xa404c824f07c2) (w 0x9e5af864f004e 0x7ec32440298176 0x5da014c0290057 0x9a016c3b303f6)))))))) (q (q (q (q (q (q (w 0xdc01340498556 0x12400783d5006f 0x1942024c029004e 0x9c01b806987b2) (w 0x332014c0290092 0x2c412783db00ce 0x282201bc0270052 0xf54065854b0182)) (q (w 0x2c41278015001e 0x1812007c0270052 0x2c429a80151246 0x194200ac0270052) (w 0xf92024c037001e 0xa402480150e5e 0x1a401b800f004e 0x3e0138037001e))) (q (q (w 0x299418e83431471 0x5617b8885059e 0x9e1d9802b02ed 0xa61ea83db008d) (w 0x1fe201bc7a30c59 0xe444b5879f004a 0x12601385350162 0x2b7c0078165054d)) (q (w 0xb7c02184a10252 0xd0c17883510646 0xbe44d780e50796 0x1c02d80b508da) (w 0x2c429a8025001e 0x16e13687128087 0x3c147862d0f46 0x20603e818880d3)))) (q (q (q (w 0x2c03080c900d2 0xa241f383f5012a 0x94492896b0862 0x12402180b10a6a) (w 0xa2402d4043804e 0x193431688610f46 0x394040800f051e 0x10c1cc84eb0192)) (q (w 0x192402480270162 0x2ec3288049008e 0xa3c22f40278052 0x9e01386508053) (w 0x11432687010051 0x3244a0800f04de 0xb407783d90162 0x9e32480bb004e))) (q (q (w 0x11b2014c06111fd 0x79a016c02701da 0x5ec32685a301a6 0x4c40ae829101fe) (w 0x261c007811309da 0x27c244800b0112 0x9c07686471332 0x10e00d800f07b6)) (q (w 0x10c32389a7001d 0x132c0f6800e8087 0x10c32b86470093 0x19541d9817707b6) (w 0xb7a016c651005a 0x26bc1a782f10f8e 0x2bc04888fb0796 0xbdc29883db000e))))) (q (q (q (q (w 0x123c08288cc800f 0x27c3c881290ca6 0xc841e582b905a2 0x14c4007849b0222) (w 0x1f7c005801505ee 0x941ed80070052 0x195c0b08652800f 0x3c01283db068a)) (q (w 0xb432380070ca2 0x3c4003c3b302ee 0x12432a4015804e 0x191c00a865707b6) (w 0x2a00ac3b302ee 0x1f7c1ed82fb11f2 0x194a014c7bb06c6 0xd1436582b90c1a))) (q (q (w 0x941ed80290cae 0x543dd8363001e 0xf6c12c4007800e 0x11c003c007004e) (w 0x21dc48c8760802b 0x19540538a070b96 0xa6007829300aa 0x9c01480dd0ca1)) (q (w 0x3c4328402989da 0x5dc0148027002a 0x12432b40298766 0x1942014c0290caa) (w 0xa41ea83d9002a 0xa632383b302ee 0x14c44b587f90179 0x632016c3d50722)))) (q (q (q (w 0x1ce43f78653067a 0x11dc012800f005a 0xecc0bb843507aa 0xb600780550052) (w 0x194c5a8833d0cad 0x194413080d5065e 0x3c4b580bd0dde 0xf540148531004e)) (q (w 0x195a021c02d0722 0xcbc19e8ac10ae2 0x1ee43f782d50ca6 0x2ac328800b01f6) (w 0x258c00780270086 0xb41ea80290722 0x195a00ac015005b 0x54328802701e2))) (q (q (w 0xb6016864c802b 0x17dc4a783891395 0x11dc14c82910b8a 0xb400a80550052) (w 0x5dc29c800f0526 0x1fe200ac6470766 0xf541c8879f12d6 0x10d402380b10a6a)) (q (w 0x194400a8007004a 0x3ec1ec80ca800f 0x2c4013824d000e 0xa343434007802a) (w 0x10bc0a64015800e 0x8044318055132e 0x2bd40bb8649001e 0x1c9443b4027873a)))))) (q (q (q (q (q (w 0x8143718755005e 0xff419b808f0a22 0x10643738a930512 0x9bc0078abf13de) (w 0xafc445893a8053 0x21143078511040a 0x191a016c00f020a 0x540bb4027804e)) (q (w 0x2c00e8af6802b 0x224397893101a2 0xa2c143874f0dfe 0x19441ef800f04de) (w 0x3c0aa80150c92 0x193a00ac647004e 0x24cc5c3401d800e 0x17142bf88c10466))) (q (q (w 0xa4c20c829112b2 0x3c100886300aa 0xbe2488652804f 0x4144c285fd10e9) (w 0x9c0078055005e 0x77a021c2a1003a 0x285c00b8b0d021e 0x80413581010b42)) (q (w 0x21ca00bc00f00aa 0x5c05189330066 0xce013800f00aa 0x57c02880e9154d) (w 0x161c2bc81ab0b4a 0x4ac2fe8a1b0206 0x3c10088630066 0x26142fe80168067)))) (q (q (q (w 0x10c019800f020a 0xe74150801d004e 0x5c038802e802f 0xa8400e8027001e) (w 0x286c0394033873a 0x4ac2fe815f06ba 0x80443181c90bea 0xcb40194043801e)) (q (w 0xa8400b80710086 0xe7400e8027001e 0x195c50a864a802f 0x144c1c68326804f) (w 0xa442e285cb0bee 0x68c29c82930402 0x25a019c00f00aa 0x4144c2890b0eea))) (q (q (w 0xe7401381a30066 0x5c32880550402 0x9e00e800f0526 0xe7401781a302e9) (w 0xf7c007833d00aa 0x7400b80270ca2 0x19643e9816a804f 0x195c1ef80fb0ae2)) (q (w 0x5401380170ca2 0x1a7c00d86ba8067 0xd6c20680f28087 0x15bc1ef800f0ca6) (w 0xcf4013802f0cb2 0x19441ef800f0066 0x19aa00ac015002e 0x6b40c5890907fa))))) (q (q (q (w 0x14e4007819f037a 0x543234017957e 0x14443bf81d4802b 0x9e3fa81b10266) (w 0x2afc19989f30185 0xce007815702ce 0x11e0ab89f3124d 0x5600a88ad0039)) (q (w 0x12612680f70f4d 0x1cec16785570835 0xf8402ac0650192 0xf8425e8b2080b7) (w 0xda030c0ed049a 0xde007865104de 0x73458680011625 0xb8c0c083190282))) (q (q (w 0x9bc0028015045e 0x8c2000c00f003a 0x52c1a4834d0106 0x2cf45338af106da) (w 0x196432a806589b2 0x195c00d80eb000e 0xa422d84910002 0x7400a822f0ca2)) (w 0x1806e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8449617709181010714677),(1,2089172),(2,712789),(3,1761333),(4,72543814309124651277680773),(6,30528587057080167267999785),(7,434216),(8,3579060199205053472785),(10,1490997),(11,38387527280333984746618933),(13,15369674953),(14,704565),(18,2089175),(19,1248992833604466719483715580504943421959774231),(20,4685909891719199375413),(21,12886392959),(22,3726634162241298464821),(23,14295007304),(24,14430150861),(25,314470925711950906702267064336),(26,132506519502888),(27,123154966519861),(28,9408839382824301805713),(29,8892303538159263227944),(32,1148550411634647175),(33,1144031411797000264),(35,34155733495849772466569232),(36,118760209309841),(37,117661972824119),(39,127008694264021),(41,31133049948873632766033936),(42,7969952817076357038225),(44,9195020328),(45,959377233830740113),(47,9195003944),(48,117111478821047),(49,9731907624),(50,5172611205854027166809927972028561),(51,13490004008),(53,311995045006091760207533539369),(54,106114483101829),(58,524340),(59,1581108),(60,932347388990988431),(61,140200686051475),(67,14428938295),(73,779210706599944244),(78,77075810226467097499213846),(82,4868332966396680213510477327696005),(89,1062976521021718568),(92,959349742952816692),(103,4169423581151026929681),(107,34155954870289455326355497),(112,990876586859798581),(128,217707396374574),(140,123708547432488),(141,74356907868128919269032068),(147,1026915284114505769),(151,131957301747901),(154,8523219990610918957096),(157,127005875036212),(158,4990062092083231689621448895832072),(159,100617059360808),(161,127005338427432),(167,819750800901324841),(168,8412688192242478792836),(169,311994743623349234970693132361),(171,508960090314432585),(172,831929559901816493596096340001),(176,4685981957011966173225),(177,572007734506324014),(179,62125964107817),(182,2089046),(183,9076626847213796319272),(187,1032278),(194,126452293746774),(196,1318928),(200,4685927893472586932265),(201,105561572687936),(203,1040432681274720296),(204,8117414167029421744180),(205,101167016550452),(208,9408924971558186565696),(215,1031441425810022453),(220,959366782899519542),(226,77077913371533560996610248),(229,508956240278667313),(231,125352782102614),(232,62127776047145),(233,15089729411561979904017),(237,14228111444),(240,30528587057080167603544105),(241,132503030849576),(244,132503634845841),(247,72846340749789057327202344),(253,12214853697),(262,959377233897848872),(263,12282388532),(264,12550823988),(265,12013690932),(267,1148520721666203814),(271,8412706199493961810080),(273,103916265316404),(275,103366442500148),(276,101167016476724),(277,103366039732276),(278,103366442385460),(291,8892371076208741384232),(292,12416639028),(295,12416639016),(297,135254360121396),(298,12415565864),(302,828724460621889588),(317,12550701108),(319,12953559092),(322,3800358077694784905233),(330,1107986675685048372),(353,1459212463588810761),(384,77078245480472634164043910),(389,125906362728488),(396,6912786479),(399,100609676443681),(410,6913040431),(414,7969952768692341612585),(429,1031386441974095889),(433,123709689569481),(435,8892344075504248758432),(437,123709689569425),(439,14832804046),(443,224854490456110),(444,8892253978219376681096),(476,7859258793451202519076),(513,12685000756),(516,7969952762092855926825),(517,123709353992393),(529,77380661308244186030014624),(545,4685909879623296319520),(552,7969952762092520382505),(555,140203907358760),(584,15369674824),(588,128108608659496),(590,132506789404712),(595,132506789158952),(597,1049465172316979241),(611,596759038582136548216446255279),(614,49482385776684),(615,7969952817076356956212),(618,970583076095590593494317072430),(627,100614239846440),(633,311995046039276073616377495593),(658,77077913371533559049035784),(660,77077544414123640489361580),(672,127005875159092),(675,12282265652),(702,9076622340863510519943),(704,1080989268317151304),(706,222652312633348),(708,959351393092788276),(712,869295894964731965),(717,53332421345312),(725,106115287646248),(728,9408924967159872192564),(734,77380144799408472895103136),(735,3350823),(736,216057927548972),(740,222105241501740),(741,224854020571180),(742,59380406231045),(743,3317850),(751,959379433189539985),(752,1040432681274671254),(767,3318097),(776,1148541615004664012),(777,1148548761023864902),(788,140750441873553),(797,132506252427473),(813,101167015665725),(814,436889300727111688),(820,436889300593090577),(821,27204041003599790977957927),(823,1085494517682479270),(841,119303454752840),(865,463922444504809545),(875,463922444504735766),(883,8523579452),(886,114358941237381),(890,977386677893398592),(893,8523726942),(897,1318976),(900,12953526312),(901,12415664168),(902,864746109674258496),(903,9076883578784056991945),(904,141303418986622),(905,49481915940908),(907,103366442246196),(909,14765711573),(910,1148519072331612310),(911,9445818463007429484711),(912,101708449873960),(913,12617965620),(915,118761551667401),(917,56631627382820),(920,123709353541768),(922,347129557624270270462336029041352206762118),(925,12282159236),(926,77077544414117043620905126),(929,567515133149659182),(930,504464188006678574),(932,69825028694060),(934,117112082825309),(939,463926291520200745),(942,100615448576132),(965,8560194574893215694888),(967,38387896282777701094793260),(972,454892702174330888),(980,118761685950660),(982,8117540287062052216884),(986,124806919127092),(992,12953559214),(996,55617339782617703767531593),(997,125906363392052),(1001,77380661380305078804144288),(1002,1107986675685023796),(1005,972888032779960453),(1008,62129185521700),(1010,1040432681274720431),(1013,633902377325933420680554405929),(1017,8892303535410215698472),(1022,101167016558644),(1024,123709353894071),(1027,508966136420106257),(1028,125908511531141),(1029,495452589698654246),(1030,887312493034127412),(1034,117659959222405),(1036,846777893941313576),(1044,8855337954475728314409),(1045,53332421566544),(1049,869298094457880736),(1050,8560248631284561657991),(1054,7969952816524184420392),(1056,15101239480),(1057,824220858578272297),(1059,508962287257034793),(1060,405370150784114692),(1066,106115355779217),(1069,508942496047636512),(1070,972865490509774993),(1074,508962286787223593),(1075,62129185767492),(1077,69826572492860),(1078,1004423677880828044),(1083,27381211229),(1085,68916889244808477935108256),(1097,125905154768936),(1099,6174548027),(1103,59380540940324),(1106,59380540940356),(1116,328798509677707281),(1121,9408965504507341160640),(1130,450409446398009348),(1131,106115221454900),(1137,8412688192243150422148),(1138,1026939476592099475),(1142,62129185620016),(1143,127008962437172),(1145,7248552027),(1146,35737148137504),(1152,101166076813364),(1155,38085295852459622939680841),(1157,3959857188),(1173,508966138030718993),(1175,463918595744276548),(1179,571986635757446627523355132049),(1180,1085494519158644788),(1182,116004785676310),(1185,123709555384467),(1187,50581897322528),(1192,15101288661),(1203,423386199365828612),(1208,1031448024223228109),(1217,120960776315027),(1225,9076798003793396162695),(1226,508967236401635369),(1231,70126220906302428560302216),(1242,116010826260646),(1246,3800452665382795665449),(1254,463922444773285961),(1256,495452590168531017),(1271,69826371133527),(1277,88859848194340627136561192),(1279,4095636587263532916780),(1280,117112150016204),(1281,1153054008711504032),(1287,495452590638293065),(1293,47832447107091),(1295,247617327813474943094565183558),(1330,120960574890117),(1331,1148550411634647206),(1332,454892702644117512),(1334,3800484190580187258921),(1342,69825767161901),(1352,508963389520125993),(1353,8523710524),(1354,38387490413872933992087596),(1359,463926292795170823),(1368,222109872169004),(1373,3579096240096901709868),(1375,69825498636335),(1380,135802035404852),(1382,13490003984),(1383,117661972742198),(1384,117661972824128),(1388,463926289976598566),(1389,122408425145856978944622624),(1392,67076987822125),(1396,508967237810921513),(1397,7248289851),(1398,972894625084514364),(1400,1148550411634647238),(1402,12885942327),(1403,15101239492),(1407,15100813328),(1414,3221561349),(1421,391853304319385607),(1425,7637744768020833730696),(1429,1787975236386856964),(1431,8302034749398523125920),(1432,14698610901),(1438,77077913371533560258347208),(1447,572008835762855990),(1449,869298094524981393),(1450,8302034751048126169233),(1459,38387490413867435091771436),(1463,77078282337941882249027756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3c0f0805b0d31 0x3ac00e8005002a 0x16c016865280b7 0x7413780050002) (w 0xb40f04001806e 0x9bc00e8005001e 0xae458d8966806f 0x225c0d78b0d0872)) (q (w 0x14017835700d6 0xdc00a822f0052 0x442d816703b2 0x9bc007801d0ca2) (w 0x1cc2000c0370ca6 0x2c28c85270afa 0x250c16c83ab0e76 0xf7c00a8af7081a))) (q (q (w 0xcba01bc0010053 0x15ac3e985bd0846 0x102401b865280b7 0x6000800f07be) (w 0x5a01bc56d1405 0x5e00e8015045e 0xc5429282e30341 0x19a41ac80510572)) (q (w 0x1a600e800f002a 0x196403480370c65 0x5c32b8703002a 0x1a632880010922) (w 0x2742035c0170cb1 0x3c36b86c3004e 0x1940d04027803a 0x3ac00a800700d6)))) (q (q (q (w 0x14a2032c45b004e 0x2d4c0f8809f127a 0x93400e8833126e 0x148439a406b802a) (w 0x17843f2814b015a 0x1ac14087c104f2 0x1af4297824d08b2 0x9c03286c10d1e)) (q (w 0x116c00a8007002e 0xdc324402781d6 0x106432b80eb0cb2 0x540348491004e) (w 0x6c3288001003a 0xbc1ad862c804f 0x14a2017c00f08b6 0x2422c81e5074e))) (q (q (w 0x2c32a806d014a 0x27c05680bf013a 0x934024807b0072 0x11c20986590c92) (w 0xbc03e84910066 0x5400d802709da 0x2600e86510002 0x15b434c81910d3d)) (q (w 0x1c0c3248a0300c2 0x3c00a822f0cae 0x19740e3866a804f 0x1444158a690f32) (w 0x8bc319868b06b2 0xbe007801d002a 0x195c00a87111405 0x9c00b8703005e))))) (q (q (q (q (w 0x1bd402a40278002 0x32017c0eb0d06 0x7f403086990b22 0x3c32b802f049a) (w 0x3ac00e8005002a 0xce0008648801b 0x15b435d85910059 0x3ac00e800503fa)) (q (w 0xde00a824d0c52 0x21540ad8129042d 0xb413282ad0386 0xdc35c86c1020a) (w 0x34019824d002e 0x1400a802701d6 0x7400486510002 0x1604495400d801e))) (q (q (w 0x192403086351052 0x5e00a84ed001e 0x1f842e68b2b0201 0x1604082884710ca) (w 0x5c01780610d32 0x3c00e8005002a 0x242c279401789da 0x58425988651522)) (q (w 0x194c1ab800f020a 0x4004800d002e 0xfd421940098ca2 0xd9c299870f00b6) (w 0x195c346845306f6 0xcf43ab846701c2 0x1c34341810508a2 0x10d40078005000e)))) (q (q (q (w 0xae420680ef07be 0x2400a880115ee 0x22003c01d0002 0x99410f400d8052) (w 0xc1c002868b005a 0x2004003800d003a 0x3bc00a8af7081a 0x283a000c0010012)) (q (w 0x4326400796ce 0x46a000c01d000a 0x224c12a883d1592 0x20241c883d50036) (w 0xfbc4c940098002 0x2b24480832f0016 0x241ea871b1012 0xc4000889304aa))) (q (q (w 0x3600080348013 0x3e00082551081 0x403b40158ca2 0x11c200ecaf5002f) (w 0x224c24c80b3025e 0x3432b40278002 0xc5402688d48053 0xd5c171892f00a6)) (q (w 0x124401481570caa 0x1944327839d08b6 0x340138009001e 0x95444987b5045a) (w 0xa2c3a140298002 0x4c44de880b082a 0x15341bb8876805b 0x69c27f84b10a9e)))))) (q (q (q (q (q (w 0xc040a7853716de 0x10429584d90682 0x24e459e8af114ce 0x195432c8001092a) (w 0xecc00d822f005a 0x1d0a017c4ed02ee 0xb8c40584150632 0x8aa018c131137a)) (q (w 0x1534132874d08d6 0x2dbc27f84b10a9e 0xc0430985b10a6e 0x136417083490682) (w 0x2cf457880410a56 0xc43468939092a 0x1dc276802f0d22 0x40bb83b30036))) (q (q (w 0x55c0e884cc805f 0x1244017865706ae 0xbe00e802902ee 0xbc018c00100e9) (w 0x2bfc02d8658805f 0xce1b483df050a 0xcc32c81c50ca9 0x25c419783b30036)) (q (w 0x1a32019c95107be 0x10a40e2856b0fd6 0x6c03b80330d22 0xf7c4b8832f0766) (w 0x2d5200dc00112a2 0x195c1ad862d06d6 0x25c419786590852 0x124400d895107be)))) (q (q (q (w 0xa40bb802f0ca2 0x287c4de401b803a 0x265200ec35705c6 0xa614381d113fe) (w 0xbe00085ab11ad 0x58a019c0011201 0xc2c0dc40358002 0x1d1201bc00108b6)) (q (w 0x21dc1fe85bf13f6 0x10644f78441157e 0x24bc00988d48073 0xd5c0ab82e3062a) (w 0x34013867f0cfa 0x151c11687b50ca2 0xe7422d8721001e 0x193c01b80011126))) (q (q (w 0x14d412940098012 0x3e323800d8002 0x191a009c01b0c9e 0x1d2402140278036) (w 0x1c7413288f50b36 0x1cec3918249063e 0x116c03b870d0f96 0x24000820f073a)) (q (w 0xff44218744806f 0x2afc3e486e70d1a 0x994124807713de 0x1d72020c0010e46) (w 0x1964297871d0faa 0x23bc3e582490082 0x194401b8001041e 0x4c00d80270012))))) (q (q (q (q (w 0x412488408013 0x2601380090027 0x193200dc00104a9 0x411440278012) (w 0x1060008226806f 0x84a021c0010455 0x410740478002 0x13600082108093)) (q (w 0x100a028c0010445 0x40cd40558002 0x19600087fc80c3 0x1622034c0011019) (w 0x412e406b8002 0x1c6000829480db 0x1c5a039c0010a81 0x42a340758002))) (q (q (w 0x1ee00080b880ef 0x1eb203ec0010491 0x413f40818002 0x226000827a8107) (w 0x4ea045c0010125 0x418f408d8002 0x24600084ce811f 0x2062049c0010e45)) (q (w 0x408c40958002 0x2660008842812f 0x7ba04dc0010fa9 0x4273409d8002) (w 0x60008198813f 0x12a043c0870061 0x191c0438009002e 0x10604180408013)))) (q (q (q (w 0x2a025c04d0305 0x340044047808e 0x1401340098c9e 0x2b6c55840098012) (w 0x14e41448ae1051e 0x9e004808f0ca6 0xaa026c0950015 0x1a1a013c651004e)) (q (w 0x360158027001a 0x132013c0090ca5 0x5c006402b80ea 0x280417a800a801b) (w 0x29943f983ab1306 0x19201dc3e10076 0x1274123809d0096 0x136253878a8097))) (q (q (w 0x19434c813f03c6 0x6c33d80490f92 0x56422040758012 0x2ac454a80070bfe) (w 0x115437d828914fa 0x1d435c40078832 0x2a03ac009000e 0x234299809f0136)) (q (w 0x19cc07380388107 0x12c03180670c62 0x132031c01b0cfa 0x1cc34d404d8036) (w 0x78c02680390e76 0x23c04f8065027e 0xe600d80630092 0xe435e80830cfd))))))) (q (q (q (q (q (q (w 0x24201cc0750036 0x1a0c37a809f0e76 0xecc3e4800515a2 0x13409a868c809b) (w 0x106401c870b0ce2 0x20201ccaf5001a 0x1e3a026c7db01b6 0x106433d800715c2)) (q (w 0x1e004828d0a72 0x18e55f88f50885 0x34031808f000d 0x12c438f89b4800f) (w 0x8c53283af0956 0x99409387e51526 0x24c03b806100ca 0x2bd4338804900fa))) (q (q (w 0x1bec0d9803507f2 0xe420c80070d1e 0x242aa8575001a 0x8e031800c800f) (w 0xa34011808f159d 0x1c568800d0766 0x1e01c800d0766 0x1a011c061024d)) (q (w 0x23cc5a74007802e 0x9c259841910d6 0x1e003800d15ea 0x2434580990cf5) (w 0x194400b8006801b 0x193c146800e800f 0x1f40fd400f8062 0xd44208006806b)))) (q (q (q (w 0x1e00780050c9a 0x41c0ae82c30e55 0x172c2e485eb0b0a 0x1e0038030801f) (w 0x4021819d024d 0x6071887b0a4e 0x8e0048023006d 0x5da01ac01b0419)) (q (w 0x1c26a4037800e 0x1c32c40398b82 0x36c17a80688087 0xd9401d87f3064a) (w 0xd40338b31065e 0x129c00d83e10e4e 0x21dc0e987128077 0x251c55d406187fa))) (q (q (w 0xa1c19a80610882 0x18e01d865680c3 0x227c47980191091 0x115403184b310ce) (w 0x25c3284019800a 0x9c00281db0032 0x18200cc007006e 0x64325406181ce)) (q (w 0x241c0a989cc8033 0x1c030805306ae 0x140ed8019002a 0x191c0038027006e) (w 0x93c024816e800b 0x10c03280198a5e 0x16002824f0092 0x64127804900c9))))) (q (q (q (q (w 0x18b406786568033 0xd401d865101d6 0x191c0018005012e 0x4f432540358086) (w 0x2fc035814301b2 0xac0a8800b00aa 0x12c022805f00b2 0xc00d849d09b2)) (q (w 0x23b200dc0090a56 0xd5c0ab8aeb0396 0x192c32986570966 0x1432a801b0012) (w 0x540218037006a 0x1afa00ac0430006 0x140cb80070032 0x192400a824f0092))) (q (q (w 0x195c0218457000b 0x3f41dc806c802b 0x1c24020802f0a4e 0x540ed8005004e) (w 0xe740014005800e 0x76a002c043000a 0xa1c01c4015800e 0x11540988ad90516)) (q (w 0x6d42634019800a 0x19bc1798835029e 0x137c00c81850936 0x2cc4393832f06ca) (w 0x940c9869507c2 0x6600380050012 0x19241458287001d 0x2a7c0988a1b15b2)))) (q (q (q (w 0x540138019000a 0x19240088004801f 0x2b3424d899e8037 0x2cc419783650caa) (w 0x6c32583e10e4e 0x540138019001e 0x5c32880430cae 0xf84026400f8c8e)) (q (w 0x18d4075807e8033 0x8c03281bb0032 0xa9c0e181d7000a 0x7c0498265011e) (w 0x1dc024807d0046 0x64341401b800a 0x8c03d80930036 0x5411d801700e2))) (q (q (w 0x1f402480430a5e 0x2cba007c005001e 0x254420583630c22 0x18ec02d401781de) (w 0x254407780170d3a 0x3c02184350d26 0x148c39e400f802a 0x238c01e803f0112)) (q (w 0x205405b808b024e 0x1400488e510ba 0x8443688c28033 0x28041d7854305ba) (w 0x6e004836f065e 0x2c8c042806f00f1 0x7a41bc801b06da 0x15c019800a8043)))))) (q (q (q (q (w 0x22401080c500ba 0xd441b686ec8017 0x177c09388c30036 0x84028817f0a8a) (w 0x6e0048005018e 0x17402b80470045 0x49a010c005018a 0x8400d88150116)) (q (w 0x62431680190016 0xa8401686550022 0x19440b68307004a 0x191c0038009000a) (w 0x2005c043001e 0x1fa000c0050012 0x70c0dd862d0312 0x1ec00f82a70476))) (q (q (w 0x8c032865b1172 0x1dc03e80fd00e2 0x14047852f0092 0xc4021800f0016) (w 0x2e32b800703b6 0xf7c31d80ef00b5 0x2c021801512a2 0x9a44ff400b8cae)) (q (w 0xf845768ae904e2 0x35c00480050ca6 0x135a007c0050ca2 0x23cc2e786230516) (w 0x3c34c858115d2 0x194401b84ed01ae 0x191c0048007000a 0x994049400f8016)))) (q (q (q (w 0x23c00581d9054e 0x1c0ed800f000a 0x543258043002e 0x1c00481ce801f) (w 0xd5c0ec88ed0023 0xa200ac0050ca2 0x764476867b003a 0x14007800b06ae)) (q (w 0x2c32880150012 0x23b40064009801e 0x2c1ab81d90542 0x241178005001e) (w 0x229435f40098ca2 0xf7c3d4804f0572 0x1c00881db0d5a 0x62068000801b))) (q (q (w 0x44259816d0019 0x27fa006c00b0012 0x2bac1ef8aed04e2 0x1453684b315d2) (w 0x2bb413280008023 0x4431883df01f2 0x12cc18381d9100e 0x2c0068027000a)) (q (w 0x1c0ed8009001e 0x76c00980088003 0xe7401880070002 0x400180428003) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h14 h15 h28 h31 h38 h39 h44 h52 h58 h59 h60 h62 h64 h76 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1239 57),(R u62 Z2341 62),Z3690⟩,⟨Z401,(R u78 Z1540 78),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4064⟩,⟨Z896,(R Z1813 u97 97),Z2909,Z896⟩,⟨(R u85 Z1066 85),Z2058,Z3322,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2409,Z3823⟩,⟨Z528,Z1606,Z2685,Z4115⟩,⟨Z928,Z1868,(R u121 Z2941 121),Z928⟩,⟨(R u85 Z1111 85),(R u10 Z2126 10),Z3430,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u95 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3917⟩,⟨(R u76 Z609 76),Z1732,Z2795,Z4164⟩,⟨Z968,(R u101 Z1985 101),(R u57 Z3124 57),Z968⟩,⟨(R Z1180 u95 95),(R (R Z2196 u59 59) u171 171),Z3517,(R Z1180 u95 95)⟩⟩,⟨⟨(R u76 Z182 76),(R u85 Z1481 85),Z2560,Z4022⟩,⟨(R u78 (R Z720 u74 74) 78),Z1765,Z2841,(R u78 (R Z720 u74 74) 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2035 u38 38) u39 39),(R Z3259 u95 95),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1213,(R u76 Z2264 76),Z3613,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),(R u78 Z2362 78),Z3752⟩,⟨Z406,(R u31 Z1557 31),Z2641,Z4070⟩,⟨Z900,Z1819,(R u57 Z2924 57),Z900⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),Z3328,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1338 u74 74) u122 122),Z2416,Z3866⟩,⟨(R u76 Z541 76),Z1645,(R Z2694 u124 124),Z4126⟩,⟨Z936,(R u101 Z1889 101),(R (R u121 Z2945 121) u122 122),Z936⟩,⟨(R u21 Z1130 21),(R Z2164 u122 122),Z3473,(R u21 Z1130 21)⟩⟩,⟨⟨Z148,(R u76 Z1423 76),Z2483,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u76 (R Z613 u74 74) 76),Z1749,Z2806,(R u76 (R Z613 u74 74) 76)⟩,⟨Z972,(R u101 Z1995 101),(R u62 Z3167 62),Z972⟩,⟨Z1189,Z2219,Z3524,Z1189⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R u62 Z1504 62),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4035⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1785,(R Z2855 u117 117),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨Z1036,Z2045,(R Z3263 u95 95),Z1036⟩,⟨Z1218,(R u37 Z2278 37),Z3639,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u78 Z2373 78),Z3769⟩,⟨(R u1 Z420 1),(R u31 Z1566 31),Z2645,Z4078⟩,⟨(R Z908 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2928 57),(R Z908 u17 17)⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),Z3375,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u31 Z1352 31),(R Z2432 u79 79),Z3902⟩,⟨(R u76 Z548 76),(R Z1655 u95 95),Z2753,Z4134⟩,⟨Z945,(R u101 Z1932 101),(R u121 Z3039 121),Z945⟩,⟨(R u21 Z1142 21),(R (R Z2169 u74 74) u122 122),Z3493,(R u21 Z1142 21)⟩⟩,⟨⟨Z160,Z1431,Z2487,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u76 (R Z617 u74 74) 76),Z1754,Z2824,(R u76 (R Z617 u74 74) 76)⟩,⟨(R Z985 u81 81),(R u101 Z1999 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R Z985 u81 81)⟩,⟨Z1195,Z2250,Z3598,Z1195⟩⟩,⟨⟨(R u78 Z288 78),(R u62 Z1515 62),(R Z2591 u122 122),Z4050⟩,⟨(R u78 Z817 78),Z1796,Z2875,(R u78 Z817 78)⟩,⟨Z1040,Z2049,Z3310,Z1040⟩,⟨Z1222,(R u101 Z2311 101),Z3645,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,Z2388,Z3813⟩,⟨(R u10 Z479 10),(R u31 (R Z1576 u15 15) 31),Z2677,Z4106⟩,⟨Z923,Z1845,(R u121 Z2937 121),Z923⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),Z3420,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1388 u95 95),Z2439,Z3909⟩,⟨(R u76 Z596 76),Z1712,(R u62 Z2771 62),Z4144⟩,⟨(R Z957 u17 17),(R u101 Z1936 101),(R u62 (R u57 Z3106 57) 62),(R Z957 u17 17)⟩,⟨(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3501,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1442 u124 124),(R u121 Z2516 121),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u78 Z707 78),Z1758,Z2837,(R u78 Z707 78)⟩,⟨Z995,Z2029,(R u31 Z3231 31),Z995⟩,⟨Z1200,(R u76 Z2256 76),Z3608,Z1200⟩⟩,⟨⟨Z336,(R u78 Z1529 78),Z2610,Z4056⟩,⟨(R u76 Z821 76),Z1800,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u76 Z821 76)⟩,⟨(R u21 Z1050 21),Z2053,Z3317,(R u21 Z1050 21)⟩,⟨Z1226,Z2329,Z3663,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),(R (R Z2351 u14 14) u38 38),Z3694⟩,⟨Z403,(R u78 Z1543 78),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4067⟩,⟨Z897,(R Z1814 u97 97),Z2910,Z897⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2060,Z3323,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z71 65),Z1325,Z2411,Z3824⟩,⟨Z532,(R u31 Z1609 31),Z2686,Z4120⟩,⟨Z929,Z1869,(R u121 Z2942 121),Z929⟩,⟨(R u85 Z1112 85),(R u10 Z2135 10),Z3446,(R u85 Z1112 85)⟩⟩,⟨⟨Z139,(R Z1393 u95 95),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u76 Z610 76),(R (R Z1734 u33 33) u38 38),Z2798,(R u76 Z610 76)⟩,⟨Z969,(R u101 Z1986 101),(R u121 Z3143 121),Z969⟩,⟨Z1182,Z2205,Z3519,Z1182⟩⟩,⟨⟨(R u76 Z184 76),(R Z1496 u95 95),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4025⟩,⟨(R u78 (R Z723 u74 74) 78),Z1773,Z2849,(R u78 (R Z723 u74 74) 78)⟩,⟨Z1018,Z2042,(R Z3260 u95 95),Z1018⟩,⟨Z1215,(R u76 Z2267 76),Z3632,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1254 57),Z2366,Z3754⟩,⟨(R u10 (R u1 Z408 1) 10),(R u31 Z1558 31),Z2642,Z4071⟩,⟨Z901,Z1822,(R u57 Z2925 57),Z901⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3351,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1339 u74 74) u122 122),Z2420,Z3868⟩,⟨(R u76 Z542 76),Z1651,(R Z2697 u124 124),Z4129⟩,⟨Z941,(R u101 Z1891 101),(R u121 Z3036 121),Z941⟩,⟨(R u31 (R u21 Z1131 21) 31),(R (R Z2166 u74 74) u122 122),Z3475,(R u31 (R u21 Z1131 21) 31)⟩⟩,⟨⟨Z151,Z1425,Z2484,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u76 (R Z614 u74 74) 76),Z1750,Z2811,(R u76 (R Z614 u74 74) 76)⟩,⟨Z980,(R u101 Z1996 101),(R u62 Z3178 62),Z980⟩,⟨Z1191,Z2220,Z3525,Z1191⟩⟩,⟨⟨(R u78 Z284 78),(R u62 Z1507 62),Z2586,Z4038⟩,⟨(R u78 (R u76 Z814 76) 78),(R (R Z1787 u33 33) u39 39),(R Z2856 u117 117),(R u78 (R u76 Z814 76) 78)⟩,⟨Z1037,Z2046,Z3298,Z1037⟩,⟨Z1219,(R u37 Z2290 37),Z3641,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2382,Z3773⟩,⟨(R u65 Z443 65),(R u31 Z1571 31),Z2646,Z4103⟩,⟨Z920,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z920⟩,⟨(R Z1102 u150 150),(R u121 Z2096 121),Z3412,(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z116 65),(R u31 Z1358 31),(R Z2434 u79 79),Z3903⟩,⟨Z554,(R Z1656 u95 95),(R u62 Z2764 62),Z4137⟩,⟨Z946,(R u101 Z1933 101),(R u121 Z3040 121),Z946⟩,⟨(R u31 (R u21 Z1144 21) 31),Z2170,Z3495,(R u31 (R u21 Z1144 21) 31)⟩⟩,⟨⟨(R Z162 u12 12),(R u76 Z1432 76),Z2488,(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1755,(R (R Z2829 u39 39) u53 53),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R Z988 u81 81),(R u101 Z2000 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z988 u81 81)⟩,⟨Z1196,Z2251,Z3601,Z1196⟩⟩,⟨⟨(R u78 Z291 78),(R u62 Z1518 62),(R Z2592 u122 122),Z4053⟩,⟨(R u78 Z818 78),Z1797,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u78 Z818 78)⟩,⟨Z1041,Z2050,(R (R Z3311 u124 124) u126 126),Z1041⟩,⟨Z1223,(R u101 Z2313 101),Z3649,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u10 Z1294 10),Z2394,Z3816⟩,⟨(R (R (R u10 Z480 10) u12 12) u14 14),(R u31 (R Z1577 u15 15) 31),Z2679,Z4107⟩,⟨Z924,Z1865,(R u121 Z2938 121),Z924⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),Z3424,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1389 u95 95),Z2444,Z3910⟩,⟨(R u76 Z597 76),Z1726,(R (R Z2776 u38 38) u53 53),Z4147⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),(R u62 (R u57 Z3111 57) 62),(R Z959 u17 17)⟩,⟨(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3503,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u31 (R u21 Z1449 21) 31),Z2541,Z4017⟩,⟨(R u78 Z713 78),(R Z1760 u97 97),Z2838,(R u78 Z713 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2030,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1201,(R u76 Z2258 76),Z3610,Z1201⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u78 Z1532 78),Z2613,Z4057⟩,⟨(R u76 Z822 76),Z1801,Z2906,(R u76 Z822 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2054,Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1227,Z2330,Z3665,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1245 57),Z2356,Z3696⟩,⟨Z404,(R Z1548 u126 126),Z2626,Z4068⟩,⟨Z898,(R Z1817 u97 97),Z2911,Z898⟩,⟨Z1076,Z2064,Z3325,Z1076⟩⟩,⟨⟨(R Z87 u74 74),(R Z1336 u122 122),Z2413,Z3825⟩,⟨(R (R Z533 u12 12) u15 15),(R u31 Z1614 31),Z2689,Z4123⟩,⟨(R Z930 u81 81),Z1870,(R u121 Z2943 121),(R Z930 u81 81)⟩,⟨Z1128,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3469,Z1128⟩⟩,⟨⟨Z141,Z1421,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u76 Z611 76),(R (R Z1735 u33 33) u38 38),(R (R Z2803 u117 117) u126 126),(R u76 Z611 76)⟩,⟨Z970,(R u101 Z1987 101),(R u121 Z3144 121),Z970⟩,⟨Z1187,Z2217,Z3521,Z1187⟩⟩,⟨⟨(R u76 Z185 76),Z1500,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4030⟩,⟨Z777,Z1774,Z2850,Z777⟩,⟨Z1020,Z2043,(R Z3261 u95 95),Z1020⟩,⟨Z1216,(R Z2270 u124 124),Z3633,Z1216⟩⟩⟩,⟨⟨⟨Z35,(R Z1256 u17 17),(R u78 Z2368 78),Z3756⟩,⟨(R u10 (R u1 Z414 1) 10),(R u31 Z1560 31),Z2643,Z4072⟩,⟨(R Z904 u17 17),Z1825,(R u57 Z2926 57),(R Z904 u17 17)⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),Z3352,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1340 u74 74) u122 122),Z2425,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u76 Z546 76),(R Z1653 u95 95),(R Z2698 u124 124),Z4132⟩,⟨Z943,(R u101 Z1895 101),(R u121 Z3037 121),Z943⟩,⟨(R u21 Z1133 21),(R (R Z2167 u74 74) u122 122),Z3488,(R u21 Z1133 21)⟩⟩,⟨⟨Z154,(R u76 Z1426 76),Z2485,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u76 (R Z615 u74 74) 76),Z1752,Z2813,(R u76 (R Z615 u74 74) 76)⟩,⟨Z982,(R u101 Z1997 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z982⟩,⟨Z1193,Z2221,Z3545,Z1193⟩⟩,⟨⟨Z285,Z1511,(R Z2588 u122 122),Z4041⟩,⟨(R u78 (R u76 Z815 76) 78),(R (R Z1788 u33 33) u39 39),Z2859,(R u78 (R u76 Z815 76) 78)⟩,⟨Z1038,Z2047,Z3299,Z1038⟩,⟨Z1220,(R Z2299 u173 173),Z3642,Z1220⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u121 Z1274 121),Z2383,Z3774⟩,⟨(R Z455 u74 74),(R u31 (R Z1574 u15 15) 31),Z2674,Z4104⟩,⟨Z921,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2935 121),Z921⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),Z3415,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2435,Z3906⟩,⟨Z558,(R Z1657 u95 95),Z2766,Z4140⟩,⟨Z954,(R u101 Z1934 101),(R u121 Z3041 121),Z954⟩,⟨(R u85 Z1156 85),Z2185,Z3496,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u76 Z1434 76),(R u57 Z2490 57),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u78 Z651 78),Z1756,(R (R Z2830 u39 39) u53 53),(R u78 Z651 78)⟩,⟨Z989,Z2011,Z3211,Z989⟩,⟨Z1197,(R u76 Z2253 76),Z3604,Z1197⟩⟩,⟨⟨(R u78 Z293 78),(R Z1521 u14 14),(R Z2593 u122 122),Z4054⟩,⟨(R u78 Z819 78),Z1798,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u78 Z819 78)⟩,⟨(R u21 Z1044 21),Z2051,(R (R Z3313 u124 124) u126 126),(R u21 Z1044 21)⟩,⟨Z1224,(R u101 Z2317 101),Z3651,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u10 Z1296 10),(R (R Z2406 u15 15) u39 39),Z3817⟩,⟨(R (R (R u10 Z481 10) u12 12) u14 14),(R u31 (R Z1578 u15 15) 31),Z2680,Z4110⟩,⟨Z925,Z1866,(R u121 Z2939 121),Z925⟩,⟨(R u85 Z1108 85),Z2117,Z3425,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1390 u95 95),Z2450,Z3911⟩,⟨(R u76 Z599 76),Z1727,Z2791,Z4150⟩,⟨(R Z962 u17 17),(R u101 Z1938 101),(R u62 (R u57 Z3112 57) 62),(R Z962 u17 17)⟩,⟨(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3505,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1452 21),Z2547,Z4018⟩,⟨(R u78 (R Z718 u74 74) 78),(R Z1761 u97 97),Z2839,(R u78 (R Z718 u74 74) 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2031,Z3239,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1202,Z2260,Z3611,Z1202⟩⟩,⟨⟨Z353,Z1537,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4058⟩,⟨Z883,Z1808,Z2907,Z883⟩,⟨(R u85 Z1060 85),Z2056,Z3319,(R u85 Z1060 85)⟩,⟨Z1228,(R u62 Z2332 62),Z3668,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R u78 Z2359 78),Z3742⟩,⟨Z405,(R u31 Z1554 31),Z2639,Z4069⟩,⟨Z899,Z1818,(R u57 Z2923 57),Z899⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),Z3327,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1337 u74 74) u122 122),Z2414,Z3854⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2692,Z4125⟩,⟨(R Z932 u81 81),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),(R u121 Z2944 121),(R Z932 u81 81)⟩,⟨Z1129,Z2144,Z3471,Z1129⟩⟩,⟨⟨Z147,Z1422,Z2482,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u76 (R Z612 u74 74) 76),(R (R Z1737 u33 33) u38 38),(R (R Z2804 u117 117) u126 126),(R u76 (R Z612 u74 74) 76)⟩,⟨Z971,(R u101 Z1988 101),(R u62 Z3166 62),Z971⟩,⟨Z1188,Z2218,Z3522,Z1188⟩⟩,⟨⟨(R u76 Z187 76),Z1501,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4034⟩,⟨Z797,Z1775,(R Z2853 u117 117),Z797⟩,⟨Z1027,Z2044,(R Z3262 u95 95),Z1027⟩,⟨Z1217,Z2276,Z3635,Z1217⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u121 Z1265 121),(R u78 Z2370 78),Z3765⟩,⟨(R u10 (R u1 Z415 1) 10),(R u31 Z1562 31),Z2644,Z4075⟩,⟨(R Z906 u17 17),Z1831,(R u57 Z2927 57),(R Z906 u17 17)⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),Z3359,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1341,(R Z2430 u79 79),Z3901⟩,⟨(R u76 Z547 76),(R Z1654 u95 95),(R Z2699 u124 124),Z4133⟩,⟨Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3038 121),Z944⟩,⟨(R u31 (R u21 Z1140 21) 31),(R (R Z2168 u74 74) u122 122),Z3491,(R u31 (R u21 Z1140 21) 31)⟩⟩,⟨⟨Z157,(R u76 Z1428 76),Z2486,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u76 Z616 76),Z1753,Z2815,(R u76 Z616 76)⟩,⟨(R Z983 u81 81),(R u101 Z1998 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z983 u81 81)⟩,⟨Z1194,Z2222,Z3559,Z1194⟩⟩,⟨⟨(R u78 Z287 78),(R u62 Z1513 62),(R Z2589 u122 122),Z4049⟩,⟨(R u78 (R u76 Z816 76) 78),(R (R Z1791 u33 33) u39 39),Z2862,(R u78 (R u76 Z816 76) 78)⟩,⟨Z1039,Z2048,Z3300,Z1039⟩,⟨Z1221,(R u101 Z2304 101),Z3644,Z1221⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u121 Z1277 121),Z2385,Z3810⟩,⟨(R u10 Z469 10),(R u31 Z1575 31),Z2676,Z4105⟩,⟨Z922,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2936 121),Z922⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),Z3417,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1381,Z2437,Z3908⟩,⟨(R Z564 u79 79),Z1658,(R u62 Z2768 62),Z4141⟩,⟨Z956,(R u101 Z1935 101),Z3105,Z956⟩,⟨(R u85 Z1158 85),Z2188,Z3500,(R u85 Z1158 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u76 Z1437 76),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3977 u15 15) u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),Z1757,(R (R Z2832 u39 39) u53 53),(R (R Z670 u69 69) u79 79)⟩,⟨Z990,Z2028,(R u31 Z3227 31),Z990⟩,⟨Z1199,Z2254,Z3606,Z1199⟩⟩,⟨⟨(R Z296 u69 69),Z1527,Z2594,Z4055⟩,⟨(R u76 Z820 76),Z1799,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u76 Z820 76)⟩,⟨(R u21 Z1046 21),Z2052,(R (R Z3316 u124 124) u126 126),(R u21 Z1046 21)⟩,⟨Z1225,Z2325,Z3661,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u10 Z1305 10),(R (R Z2408 u15 15) u39 39),Z3820⟩,⟨Z512,(R u31 (R Z1579 u15 15) 31),Z2683,Z4113⟩,⟨Z927,Z1867,(R u121 Z2940 121),Z927⟩,⟨(R u85 Z1109 85),(R u10 Z2124 10),Z3427,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1391,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3914⟩,⟨(R u76 Z600 76),Z1728,Z2792,Z4153⟩,⟨Z967,(R u101 Z1941 101),(R u57 Z3117 57),Z967⟩,⟨(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3506,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u31 (R u21 Z1462 21) 31),Z2548,Z4019⟩,⟨(R u78 (R Z719 u74 74) 78),(R Z1763 u97 97),Z2840,(R u78 (R Z719 u74 74) 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2034 u38 38) u39 39),Z3258,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1206,(R u76 Z2262 76),Z3612,Z1206⟩⟩,⟨⟨Z400,(R u78 Z1538 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4061⟩,⟨Z894,Z1811,Z2908,Z894⟩,⟨(R u85 Z1062 85),Z2057,Z3321,(R u85 Z1062 85)⟩,⟨Z1235,(R u62 Z2335 62),Z3670,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
