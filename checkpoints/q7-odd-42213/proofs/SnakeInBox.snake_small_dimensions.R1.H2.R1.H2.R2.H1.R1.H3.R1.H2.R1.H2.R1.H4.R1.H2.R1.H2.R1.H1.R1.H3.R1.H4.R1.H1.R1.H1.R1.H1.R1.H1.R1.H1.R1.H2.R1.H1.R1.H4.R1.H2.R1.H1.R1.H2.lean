import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2752651 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228243495) (lf 1761367) (lf 3408183)) (node (lf 112709673787525) (lf 101717107875993) (lf 17114587351) (lf 3539303)) (node (lf 10268876937) (lf 117111747322053) (lf 15906676941) (lf 116558702215196)) (node (lf 125905692565637) (lf 14027432133) (lf 1144052309766652090) (lf 14362894422))) (node (node (lf 4630683653) (lf 3288670225) (lf 136903762043081) (lf 3342663)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 1279039888305635340) (lf 56630687948871) (lf 9372022478413690945710) (lf 14362632278)) (node (lf 127004935774343) (lf 13893165199) (lf 17047683296) (lf 15772221512))) (node (node (lf 1368199) (lf 12550856883) (lf 12765696389844703002650) (lf 3391829)) (node (lf 117108257235091) (lf 140200551866551) (lf 125909249589412) (lf 13087408144)) (node (lf 6509830173) (lf 1646665) (lf 2023651) (lf 125355600674856)) (node (lf 6789194545579406164104) (lf 14027432137) (lf 3178773) (lf 139652339056726))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 1826911) (lf 3490145)) (node (lf 1253523) (lf 680003) (lf 57731273498665) (lf 1597592)) (node (lf 1859747) (lf 972891882211803272) (lf 17114783927) (lf 12214362166)) (node (lf 3288703013) (lf 14698602707) (lf 3424553) (lf 2031851)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 188022797295686) (lf 3522871)) (node (lf 918828892453707908) (lf 136901614280873) (lf 53332689952801) (lf 3211631)) (node (lf 14563942553) (lf 125907571875973) (lf 1957999) (lf 16644276252)) (node (lf 1368103) (lf 15906480325) (lf 25502367852) (lf 15436636262))) (node (node (lf 13221568645) (lf 11879686313) (lf 136904298930389) (lf 3457353)) (node (lf 14161240211) (lf 103916332548252) (lf 59930430972003) (lf 3539325)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 1958065) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 53331750412361) (lf 3219847) (lf 123159530176596))) (node (node (lf 22541129293831) (lf 169328347856932) (lf 16846151899) (lf 3539285)) (node (lf 86321931657349) (lf 17114325175) (lf 13208364209916567371846) (lf 123154966773776)) (node (lf 15100813469) (lf 12101532526851584983048) (lf 2056403) (lf 100067638165556)) (node (lf 828759099802173576) (lf 14027399313) (lf 3391773) (lf 15772418144))) (node (node (lf 110512261111941) (lf 1396149973036711974) (lf 69825498701911) (lf 3309923)) (node (lf 1499289) (lf 1728707) (lf 909419) (lf 15033630816)) (node (lf 55528894308389) (lf 1794253) (lf 16712130777) (lf 117659958689846)) (node (lf 11879686309) (lf 186922681647172) (lf 3162411) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 14967038151) (lf 3440961)) (node (lf 1187857) (lf 1116994424628740264) (lf 1585320401457250336) (lf 3359091)) (node (lf 119307280490633) (lf 125908377182341) (lf 13503584176538449985582) (lf 12080930868)) (node (lf 56628540203047) (lf 15906480269) (lf 1720444884832075838) (lf 17046683715))) (node (node (lf 13221666949) (lf 1466419) (lf 136903762026649) (lf 3244363)) (node (lf 29139004465157) (lf 4228341815) (lf 59930162274341) (lf 3441023)) (node (lf 1319055) (lf 118210990497927) (lf 130857723101360) (lf 2031779)) (node (lf 10920940892388331929636) (lf 53331750395921) (lf 3326211) (lf 16644735060))) (node (node (lf 9740061023700435124228) (lf 169328347742228) (lf 123709890978005) (lf 3473751)) (node (lf 117108257235077) (lf 21475344432) (lf 131407143297191) (lf 139647641436176)) (node (lf 123705863938201) (lf 110514274869385) (lf 1728691) (lf 116560312827956)) (node (lf 1433773) (lf 6107603027) (lf 3227941) (lf 15772450916))) (node (node (lf 110512261243017) (lf 101717107957927) (lf 15101321435) (lf 3457381)) (node (lf 14429905049) (lf 55530505183301) (lf 1958123) (lf 1925272)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 1040507) (lf 12214689846)) (node (lf 15906218149) (lf 186922681532436) (lf 3326251) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 136903762043093) (lf 3178821)) (node (lf 7674638256168252850316) (lf 12819325107) (lf 15101305041) (lf 3449251)) (node (lf 12550643867) (lf 1630279) (lf 17114718383) (lf 1597603)) (node (lf 96218610196615) (lf 7449731143) (lf 2089209) (lf 123158724870216))) (node (node (lf 4765048839) (lf 3691405331) (lf 136903761928345) (lf 3178833)) (node (lf 10182836931262867980292) (lf 8523341871) (lf 13134568224772871192612) (lf 85771570872336)) (node (lf 999903581619568782) (lf 7896134315035445444742) (lf 811091) (lf 100066832859176)) (node (lf 92919941079177) (lf 14027448521) (lf 3514795) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 103915996881045) (lf 123709890928797) (lf 3318163)) (node (lf 117110136348821) (lf 21475229728) (lf 1108012517094375590) (lf 11275534376)) (node (lf 811043) (lf 7969930299079227113608) (lf 16712130775) (lf 126455917625396)) (node (lf 1532079) (lf 6107586579) (lf 3227943) (lf 15772467302))) (node (node (lf 15944059559941) (lf 9076653869361651925158) (lf 14967070935) (lf 3408231)) (node (lf 1499271) (lf 55531042086981) (lf 7315693645) (lf 98966515908636)) (node (lf 125906229469349) (lf 7315529805) (lf 8255135803) (lf 13423370312)) (node (lf 1433647) (lf 990910679573217428) (lf 3473717) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 1540282755446358086) (lf 3424567)) (node (lf 95118293082253) (lf 136901614297257) (lf 17114587343) (lf 3244397)) (node (lf 12416393365) (lf 125907840344261) (lf 15906676909) (lf 117658213859356)) (node (lf 125906229436549) (lf 14832771277) (lf 25502367852) (lf 15033172035))) (node (node (lf 9463472261) (lf 11879702697) (lf 119311441666201) (lf 3375433)) (node (lf 1466515) (lf 103916399665309) (lf 15504023779) (lf 3416479)) (node (lf 1279039888305586188) (lf 56630687883271) (lf 1958125) (lf 15033172003)) (node (lf 127005875364007) (lf 16040845519) (lf 3162371) (lf 16644636744))) (node (node (lf 1630343) (lf 12550824083) (lf 14967087323) (lf 3424597)) (node (lf 99516339626131) (lf 17114325179) (lf 1062975421309026468) (lf 109960827043856)) (node (lf 6509830161) (lf 40136939708425) (lf 2023635) (lf 15771959336)) (node (lf 828759099802173604) (lf 15101206733) (lf 3227925) (lf 125359358771296))) (node (node (lf 110510650499205) (lf 846777897163456660) (lf 53332690034775) (lf 3514795)) (node (lf 12282175635) (lf 811075) (lf 57731273269289) (lf 13423018056)) (node (lf 1351717) (lf 12175328519692063703106) (lf 16577781975) (lf 13087719478)) (node (lf 7315267629) (lf 14698569875) (lf 3457321) (lf 17046683755)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 1540282755446358086) (lf 3350935)) (node (lf 9731956871) (lf 136901614280857) (lf 193520556818512) (lf 3244399)) (node (lf 12416393353) (lf 125908377247941) (lf 69826438291535) (lf 139648446742556)) (node (lf 30239724216359) (lf 13758931085) (lf 3113068) (lf 1597547))) (node (node (lf 11074117765) (lf 11879686289) (lf 123709622493337) (lf 3490121)) (node (lf 1220629) (lf 103916332482716) (lf 57731139264549) (lf 3359103)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 1941713) (lf 1335403)) (node (lf 1384489) (lf 53331750412305) (lf 3227907) (lf 125358553464916))) (node (node (lf 40134925950983) (lf 169328347856916) (lf 14698569883) (lf 3359063)) (node (lf 99516339658901) (lf 17114325167) (lf 13208364209916567371814) (lf 125353990062096)) (node (lf 10805780625) (lf 12101532530700077023240) (lf 2056371) (lf 12080144436)) (node (lf 828759099802157192) (lf 15101206673) (lf 3440925) (lf 16644833376))) (node (node (lf 92919001391241) (lf 170428463505458) (lf 69825498701903) (lf 3342691)) (node (lf 1761433) (lf 1859779) (lf 876643) (lf 15302066276)) (node (lf 55528088969221) (lf 1695939) (lf 16711884985) (lf 123157516910646)) (node (lf 12685025453) (lf 186922681647124) (lf 3195179) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 9076798002144061571270) (lf 3506497)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 193520556703776) (lf 3391859)) (node (lf 7969822190145161560200) (lf 7822338331541218279556) (lf 17114718439) (lf 12214255651)) (node (lf 56628540137479) (lf 1695823) (lf 1720444884831944766) (lf 17047249022))) (node (node (lf 13221798021) (lf 3691421747) (lf 136904298930377) (lf 3293515)) (node (lf 46731190509573) (lf 8523341883) (lf 13134568226422340206660) (lf 3506559)) (node (lf 1826977) (lf 127007083520135) (lf 1007715) (lf 17046683683)) (node (lf 10920940888539839889416) (lf 53331750363153) (lf 3350935) (lf 139652204838996))) (node (node (lf 84122371432583) (lf 101716973740181) (lf 123709890977949) (lf 3490135)) (node (lf 117110136316053) (lf 21475344416) (lf 1108016365720846534) (lf 10470227996)) (node (lf 303139) (lf 119310502125705) (lf 1126035161941164210) (lf 117659824472116)) (node (lf 1417379) (lf 5704933395) (lf 3309861) (lf 16644866148))) (node (node (lf 6198790635083801870468) (lf 105015777091751) (lf 15101321431) (lf 3506533)) (node (lf 1499283) (lf 55531042054213) (lf 1925347) (lf 2031768)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1007707) (lf 15772074038)) (node (lf 15906349229) (lf 121510599237829) (lf 3375413) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 3288719377) (lf 119311441764505) (lf 3227973)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 8302034753247350751392) (lf 3187075)) (node (lf 14698127515) (lf 47834058006599) (lf 16040714415) (lf 13423108168)) (node (lf 127005338443943) (lf 14027448519) (lf 17114800353) (lf 125357748158536))) (node (node (lf 1122439) (lf 12282405043) (lf 9150593986187843240136) (lf 3244369)) (node (lf 10182981046450943836164) (lf 69823216705591) (lf 13134568226422339960868) (lf 10939924496)) (node (lf 1318945) (lf 8486430125394151096454) (lf 811059) (lf 13087604776)) (node (lf 101716705222823) (lf 114912858284177) (lf 3547567) (lf 14362173526))) (node (node (lf 110511187370119) (lf 846777897163571364) (lf 121510330736797) (lf 3375457)) (node (lf 117110136283269) (lf 1597507) (lf 1108016365720617126) (lf 12080840756)) (node (lf 1351843) (lf 936859236700815496) (lf 16712130743) (lf 15772057652)) (node (lf 1925295) (lf 14430150867) (lf 3309863) (lf 16644882534))) (node (node (lf 42333143965709) (lf 101717107974313) (lf 17114587355) (lf 3424615)) (node (lf 1761415) (lf 55531042021381) (lf 7315693613) (lf 100066027552796)) (node (lf 125905424130181) (lf 7315497029) (lf 17114816731) (lf 14227767363)) (node (lf 3288719399) (lf 972894631594852500) (lf 3506485) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 188022797295698) (lf 3473719)) (node (lf 112710479126669) (lf 136901614297241) (lf 9371954918371161194702) (lf 3309933)) (node (lf 14563877013) (lf 125908377215173) (lf 130307497500845) (lf 123155772080156)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 25502367852) (lf 15033983072))) (node (node (lf 10000343173) (lf 11879702673) (lf 136903762043033) (lf 3408201)) (node (lf 1728659) (lf 103915996946589) (lf 8634112179769926238370) (lf 3441021)) (node (lf 121508719730829) (lf 98531217785703672605851654) (lf 16040960177) (lf 15033720928)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 3187075) (lf 139651399532616))) (node (node (lf 13356032135) (lf 6863008549520194945170) (lf 16846135515) (lf 3473749)) (node (lf 117108525670547) (lf 12819292335) (lf 129757741613220) (lf 116557896908816)) (node (lf 10805813401) (lf 12101532530700077023300) (lf 2023603) (lf 16644374568)) (node (lf 792726454291169416) (lf 14027432081) (lf 3293461) (lf 126458870415456))) (node (node (lf 92919001325701) (lf 1499191) (lf 69825498701915) (lf 3539297)) (node (lf 14429659283) (lf 1614019) (lf 57731139051561) (lf 14228324436)) (node (lf 29140078370853) (lf 1695949) (lf 16577781943) (lf 109963377180726)) (node (lf 7315234853) (lf 8043744303020015894674) (lf 3506473) (lf 17047576702)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 14564384967) (lf 3375425)) (node (lf 11745239183) (lf 136901614182553) (lf 193520556818464) (lf 3342703)) (node (lf 14563877001) (lf 117111747289221) (lf 69826438291503) (lf 11275624488)) (node (lf 30239321546759) (lf 15906611405) (lf 2089087) (lf 2031683))) (node (node (lf 13221601413) (lf 11879653521) (lf 136903762026697) (lf 3162443)) (node (lf 29139004465171) (lf 103915929829532) (lf 59930162520133) (lf 3383707)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 1941681) (lf 1925283)) (node (lf 26940786663461) (lf 53331750395977) (lf 3252619) (lf 126458065109076))) (node (node (lf 40134925950981) (lf 1387137825643986964) (lf 16846119067) (lf 3408215)) (node (lf 117108525703317) (lf 4228259873) (lf 13208337187768711561254) (lf 15771762704)) (node (lf 15100813465) (lf 12101532530700077006856) (lf 1859795) (lf 13087703092)) (node (lf 876591) (lf 1728595) (lf 3522845) (lf 139653010145376))) (node (node (lf 110511187435657) (lf 170427993702438) (lf 69825364451415) (lf 3391845)) (node (lf 12282175623) (lf 1613893) (lf 1007723) (lf 15436284006)) (node (lf 55528894275589) (lf 1794255) (lf 136905708208312) (lf 125356540198966)) (node (lf 12684992677) (lf 1531270608053633044) (lf 3244331) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 123709622509781) (lf 3522881)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 123710025212121) (lf 3539315)) (node (lf 1269787) (lf 8412634141899923931268) (lf 16040911055) (lf 12215148598)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 17114816735) (lf 116561655005256))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 123709622395033) (lf 3342667)) (node (lf 46732801187861) (lf 4228309039) (lf 13134568226422340206628) (lf 3539327)) (node (lf 1269903) (lf 127008023109831) (lf 1007699) (lf 17046986878)) (node (lf 10920940892388331929608) (lf 12396576851988690042896) (lf 3416479) (lf 123159664394326))) (node (node (lf 92918464454791) (lf 103915996995749) (lf 121510733455517) (lf 3539287)) (node (lf 99516339626117) (lf 175926021586976) (lf 1108016365720846502) (lf 1245219)) (node (lf 319523) (lf 114912455598217) (lf 17114800375) (lf 123157382692916)) (node (lf 1532077) (lf 6107619411) (lf 3326245) (lf 139653278580836))) (node (node (lf 7379454313395251101828) (lf 12416639143) (lf 15101321423) (lf 3539301)) (node (lf 1761427) (lf 46734143692805) (lf 2056427) (lf 17046896766)) (node (lf 95119098552453) (lf 1679437) (lf 1007675) (lf 16644489270)) (node (lf 15906218125) (lf 121510330671253) (lf 3391797) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 3288703017) (lf 123709622509769) (lf 3293509)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 1859683) (lf 3219847)) (node (lf 981886983818403986) (lf 56630687899719) (lf 140203773452495) (lf 14228414548)) (node (lf 100616656707719) (lf 14966972615) (lf 2089185) (lf 126457259802696))) (node (node (lf 11208302727) (lf 12550840499) (lf 8265118743802991411352) (lf 3342673)) (node (lf 86321931657363) (lf 69823216672815) (lf 129757741859012) (lf 98965710602256)) (node (lf 2214830097) (lf 8486466154191170060422) (lf 679987) (lf 117659019165736)) (node (lf 101716168335497) (lf 15101206735) (lf 3383707) (lf 15772336214))) (node (node (lf 110512261111943) (lf 846777897163571348) (lf 1008927827197264028) (lf 3408225)) (node (lf 6641530511650192507012) (lf 565315) (lf 9076870067985174806694) (lf 12215058486)) (node (lf 1368227) (lf 972888033719779464) (lf 17114783975) (lf 16644472884)) (node (lf 1532067) (lf 14698586323) (lf 3375401) (lf 139653412798566))) (node (node (lf 86321394720901) (lf 101717107974297) (lf 140202699579599) (lf 3457383)) (node (lf 1761463) (lf 97926090784102505085681668) (lf 7315497005) (lf 13087506460)) (node (lf 99517413499013) (lf 7315496973) (lf 17114816699) (lf 14228676692)) (node (lf 4228259887) (lf 990909030104334484) (lf 3522869) (lf 4228259887))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 188022327492678) (lf 3506487)) (node (lf 112710479093893) (lf 101716973658265) (lf 1843297) (lf 3342701)) (node (lf 12416458905) (lf 117111478853765) (lf 1067481769849749676) (lf 125354795368476)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 3113082) (lf 15302418532))) (node (node (lf 11074084997) (lf 97318390276241) (lf 123709622493385) (lf 3424585)) (node (lf 12013756563) (lf 103916332548268) (lf 1876069) (lf 3506557)) (node (lf 6936696433977169445004) (lf 98531217821735768159698950) (lf 1958097) (lf 15302156388)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3195139) (lf 117661971955796))) (node (node (lf 1122313) (lf 1482805) (lf 14967070931) (lf 3490133)) (node (lf 117110136283283) (lf 140200551833775) (lf 1892455) (lf 117657408552976)) (node (lf 10805813393) (lf 12101424440460528091144) (lf 2056419) (lf 139649252048936)) (node (lf 828755251310133384) (lf 15101206729) (lf 3293467) (lf 15033262176))) (node (node (lf 110511187370117) (lf 1396149973036711974) (lf 53332690001999) (lf 3195235)) (node (lf 1253511) (lf 1630403) (lf 893035) (lf 14362542166)) (node (lf 55528357437477) (lf 1679555) (lf 16577650871) (lf 116560447045686)) (node (lf 7315234829) (lf 1744981) (lf 3522857) (lf 17047683198)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 135804653068487) (lf 3408193)) (node (lf 13892722831) (lf 833265998702641304) (lf 1585320401457250336) (lf 3482023)) (node (lf 14564139161) (lf 125907840311429) (lf 13503516619794991923246) (lf 12080021539)) (node (lf 56628540153895) (lf 14832738445) (lf 1720444884832075870) (lf 2031811))) (node (node (lf 11074183301) (lf 797232803100295312) (lf 119311307448473) (lf 3195211)) (node (lf 46732801122323) (lf 1564735) (lf 59930430971973) (lf 3408255)) (node (lf 14966595739) (lf 127008023060679) (lf 1712305) (lf 2031651)) (node (lf 22542605918217) (lf 44535388905489) (lf 3293443) (lf 15772319828))) (node (node (lf 40134926016521) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3424599)) (node (lf 99516071190661) (lf 175926021586976) (lf 127008828350631) (lf 16644177936)) (node (lf 88521223381137) (lf 114912455614661) (lf 1859763) (lf 109963242962996)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 3178789) (lf 126459138850916))) (node (node (lf 110512261177481) (lf 170428463505446) (lf 69825364418639) (lf 3424613)) (node (lf 14429659271) (lf 46734412161093) (lf 1941739) (lf 1245291)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 2056315) (lf 126456051843126)) (node (lf 11611185293) (lf 1531270608053633044) (lf 3309867) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 119311441764553) (lf 3547567)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 123709890961569) (lf 3252619)) (node (lf 1270064576834265106) (lf 8412670172895966150788) (lf 16040911023) (lf 1335363)) (node (lf 100617059377319) (lf 6375989319) (lf 9408965512754617893054) (lf 117661166649416))) (node (node (lf 4764803079) (lf 3959873587) (lf 136904298930329) (lf 3391821)) (node (lf 46732801122309) (lf 8523341879) (lf 13134550210374361710628) (lf 10201726992)) (node (lf 1826971) (lf 127008023044231) (lf 1007667) (lf 98967321215016)) (node (lf 10920940892388331913224) (lf 123709085573321) (lf 3449251) (lf 125358687682646))) (node (node (lf 110510650499207) (lf 101716973625493) (lf 123709890928845) (lf 3440987)) (node (lf 117108525670533) (lf 175926021586976) (lf 1071983720075411622) (lf 1335448)) (node (lf 417827) (lf 972891882211819716) (lf 16712130791) (lf 125356405981236)) (node (lf 1925293) (lf 5839151123) (lf 3211559) (lf 15435915366))) (node (node (lf 1155085) (lf 12819292327) (lf 140202699612375) (lf 3359079)) (node (lf 14429905043) (lf 55530236715013) (lf 1941613) (lf 10940022812)) (node (lf 99517145063557) (lf 5436448837) (lf 8523833435) (lf 139650191573046)) (node (lf 8707709976289488437388) (lf 990910679573217476) (lf 3424565) (lf 8707709976289488437388)))) (node (node (node (lf 2483200005) (lf 3288702993) (lf 136904298930391) (lf 3227975)) (node (lf 1220755) (lf 16845856923) (lf 6913040483) (lf 3375485)) (node (lf 1286173) (lf 47833655336967) (lf 140203773452463) (lf 14362001443)) (node (lf 127005875314855) (lf 16040714439) (lf 2040033) (lf 13422649416))) (node (node (lf 13355786375) (lf 12148170899) (lf 1794139) (lf 3375445)) (node (lf 99516071190675) (lf 12819325111) (lf 129757741858980) (lf 100065222246416)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 1666398938913718322) (lf 123156577386536)) (node (lf 101716168319113) (lf 14027448465) (lf 3211529) (lf 16644751446))) (node (node (lf 84122371432581) (lf 828761849185206420) (lf 995415378645057692) (lf 3440993)) (node (lf 7822122132367603810436) (lf 581699) (lf 57731273498697) (lf 1245251)) (node (lf 1466531) (lf 972891882211819656) (lf 17114783959) (lf 139650057355316)) (node (lf 1053944579064430754) (lf 14295916691) (lf 3408169) (lf 2031723))) (node (node (lf 95117487743109) (lf 136901614297269) (lf 14967038159) (lf 3506535)) (node (lf 14429905031) (lf 97926681079912863791333380) (lf 13429720636300764741676) (lf 109961632350236)) (node (lf 125906229502117) (lf 12249124497688531337228) (lf 16846119099) (lf 14362001475)) (node (lf 7449485359) (lf 990910679573102740) (lf 3359031) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x100a3f4c31d0805 0x197a3f5c32108ce 0x5dc13147ed8d32 0x15c42c947ef81aa) (w 0x1fce1e784048fe3 0x1fd60f681ef024d 0x1fde2c1853507d1 0x5a3fcc5350b25)) (q (w 0x19b23fdc05b00ce 0x11f4209466d8d46 0x1ab4325447d8abe 0x1ffe35685fe8ffb) (w 0x1974400c6a30d41 0x15142a784d49007 0x164c29b826a900b 0x16dc2dc86b10c0e))) (q (q (w 0x1012403c64f0ca6 0x31400b48098a7a 0x202e1fb83f90062 0xfaa406c54907f1) (w 0x33c00b480f879e 0x1ab43554811817e 0x5a40ac69f1027 0xfea40bc0e101ce)) (q (w 0x206e06d8819860e 0x207621884390f29 0x20743d1842f0f61 0x1b8c21686e4903b) (w 0x1e6240ec81d0de6 0x1e8a40fc439086e 0x207e40f87cb086a 0x1bcc37184330dd1)))) (q (q (q (w 0x1a8c2e44821903e 0x34c1fc45c98cba 0x192c356863e9047 0x209e351860e904b) (w 0x1aac414c6ad0cb5 0x16f4348853e8d57 0xa1c14587448d23 0x20b634c85f69057)) (q (w 0x20be33e868f0ca1 0x12da418c7ff0be5 0x1a8c32048338a72 0x192a41bc65d106b) (w 0x198c33048299052 0x17d241cc6130cc3 0x1a64321483b904e 0x48c1f785cb107b))) (q (q (w 0x172e29a858e87df 0x20ac39b828d0eb9 0x20fe15b85929057 0x77a420c7ff0c19) (w 0x34c380484382e6 0x151412e48458df2 0x212618083fe908f 0x15b22ffc5ff04d1)) (q (w 0x34c3d9484b8ab6 0x1964319484d8ebe 0x213e0e783630bde 0x2146278851903bd) (w 0x98a429c0c7002d 0x16cc2f8485582e6 0x15642b645f1839e 0x21663fc840290af))))) (q (q (q (q (w 0x1d4242dc53b096d 0x211642280cb019a 0x217622a845b06e5 0xe061ae838106bd) (w 0x17d242fc1e903bd 0x1e3c00b48618d46 0xa343ba478f8e62 0x198c2fd48638502)) (q (w 0x10e43df48658c8e 0x10943cb48678846 0x1912433c8670f46 0xfb4434c6710d1e) (w 0x20dc24943ed896e 0xb0616081de90d7 0x191a435c86b07e1 0x5740e3486d8cc6))) (q (q (w 0x1ab433b486f82b6 0x15de2bb85928cef 0xdca2f7c5ef039d 0x1012356c443070e) (w 0x39400b48718ff2 0x1e0440b487381de 0x5a40bc0eb0e42 0x1e4c3bb80ed01c6)) (q (w 0x21de42082d290eb 0x202a416c82d0d49 0x1a64352480b90ba 0x21e6416858690bb) (w 0x36c429487b84a2 0x21f62cc87c090a7 0x161a43fc2d3056e 0x16643e088818ae2)))) (q (q (q (w 0xd8401382609107 0xc041ff83830556 0xf741ef8373002e 0x11142a948858aa2) (w 0x5c1b9823f110f 0xfec1fc83070602 0xffa429c853110a 0x5c22d830101ae)) (q (w 0x202c1ee83df06e6 0x222622d8848910b 0xffa445c3dd06e6 0x1fec18083610706) (w 0x1fee1ee83df06e6 0xd3c446c5070a61 0x1fec1fd8301060a 0x30400b434f85ce))) (q (q (w 0xd3e173834f01a2 0x50c363810b0135 0x111422e47fb8276 0xfec1fc880b061a) (w 0x21cc1228553111f 0xfe2439c10301ca 0x1602356c3fb0d5a 0x76c0ec84490b2a)) (q (w 0x1ab412985529123 0x1a7a129c1db1122 0xadc2c382670ffe 0x165c37a82678ae2) (w 0x3d400b80db111e 0xa3c37283db04a6 0x94e0ed8265090e 0x1bd2447c5990f65)))))) (q (q (q (q (q (w 0x9fc36e48918b32 0xa2c3a448938db6 0x9a2449c893050a 0x225615b887790ee) (w 0xb4c413c8270d41 0x22660648112912f 0x18462f086990c21 0x1140ae832b069d)) (q (w 0xc14260434f89a2 0x58c0b486eb1137 0x227e2bf8552913b 0x21ee1fd80ab10f5) (w 0x228618083c106c1 0x214c40580d91115 0x202e0d381d103b2 0xa3a429c8790491))) (q (q (w 0x2282445c2650356 0x10b444586d9037a 0x214c2b888909117 0x165c37a48a3913a) (w 0x100c2308469114b 0x161c34f85bd0c96 0x9cc36c88a30a6e 0x1b6c44586dd0506)) (q (w 0x202a139c42d0ada 0x15b40ae828904fe 0x1524139480b885a 0x228c29b853d10f6) (w 0xa0c36c889d0602 0x10b42b6888b0dba 0x92a139c3190db6 0x192c2fb84030a7a)))) (q (q (q (w 0x1a7c35285bd0b6e 0x1bd405584690b0e 0x15bc222857b07f2 0xabc43b487b87ba) (w 0x50413386f50b2e 0x8c421686f10d5a 0x2292356c3dd0aa6 0xfdc0a08443112a)) (q (w 0x5c12283070532 0x9c436e86ad0142 0xf7443d85530462 0x202c36d827306e6) (w 0x1b9c2b688850da6 0xb9c197832b085a 0x6240ae85570632 0x1bc426784d1008a))) (q (q (w 0x16f432d848c8143 0x5a138c4030c96 0xfdc1fc8031013e 0x2242139c3db088a) (w 0x1b74356c23304ce 0x15b413a86db0312 0x1a7c2c3480b8aae 0x100c32585bd10ef)) (q (w 0x1bd4234857110f7 0x1ac43298858910b 0x180c30385b70b72 0x216615b846904d2) (w 0x1ac4445c6990c9d 0x14f441f889d8806 0x216623488590a6e 0x8c42a982730b01))))) (q (q (q (q (w 0x1b9c19a83db04a6 0x8342cc86f510b2 0x9fc44981a703b2 0x15b440582470512) (w 0x5742ab831905ce 0x133c26880450312 0x189a129c3e70de2 0xd2c139c65f0d32)) (q (w 0x180a405c4910c4f 0x9a4301c6b10d32 0x1a5c2d548a38b26 0x229e25e86ea914b) (w 0x4e2454c5810aa5 0x110424681150276 0x16a4317836307aa 0xabc15c850f0d12))) (q (q (w 0x197c35887f10b1e 0x11a436f86ef0cae 0x229431844418ae2 0x10222d4c3630006) (w 0x110432bc5b70c9e 0x13dc2c24441875a 0x110623484408cbf 0x22962de869f0b05)) (q (w 0x192c2de865b0915 0xc64220840908d2 0xe4c37186e708d2 0xb9c19c839d0742) (w 0x94c20c84c7008a 0x1a842c340a18142 0x161a220c5b504a7 0x22b624988ab9006)))) (q (q (q (w 0x922421c84304bd 0x1a5c31848af8466 0x22ce11d825e9163 0x100a050c0a11121) (w 0x13dc45348b588d2 0xfa42c182ed05e6 0x192c2de863f0d3e 0xf3c23485710806)) (q (w 0x19043518624914f 0x1b944538890916f 0x229e05084cf0632 0x12da45cc23304d1) (w 0x16cc2d848bb82d2 0x16ce29681ca8b63 0x22f61448179097e 0x15b2435c14310d5))) (q (q (w 0x1ab436d8289081a 0x161a356c6dd0312 0x190435083e90a6a 0x67c35648bf8b6a) (w 0x154a356c6e70aae 0x3f40d348c18482 0x1ab4373804502ba 0x180413746ad914e)) (q (w 0x94e2b88252914f 0xadc12985b5114d 0x1ab40d186dd04a7 0x1ab60c485990dea) (w 0x1ace35986610915 0x194a453c7fd0d3d 0x231630388c38cc6 0x154a463c1690361))))))) (q (q (q (q (q (q (w 0x166444248c98896 0x1b8c19786e7079e 0x28437283190d5a 0x15c41e7887a8143) (w 0x21ee15b88b88d5b 0xfaa442c2b71145 0x200c24948cb816a 0x5a427284b69007)) (q (w 0x233e28084bc919b 0x161a468c3cf0805 0x20ec1694897912e 0x2356455848c91a7) (w 0x6ee10381bb034d 0x161246bc57d03bd 0x23141364827904e 0x1794331862a918b))) (q (q (w 0xfa21a5c1b50696 0x20f435245e585e6 0xbb42c183f10c57 0x236625f84c109ee) (w 0x236e2c3853507d5 0x16dc2dc86a50c8e 0xa2dcc5f70bf6 0x17fa2d5c5ad0b56)) (q (w 0x190c1f545ad8b7a 0x92c352853d0b6e 0x227a2dec5b90b0e 0x1a942c345f787c2) (w 0xfa42ffc6430b6e 0x23762f8868c8c8f 0x183a46fc37b0b05 0x238e16b88e18882)))) (q (q (q (w 0x238a472c21705ad 0x8ec12d48e38ae2 0x17863f685e091cf 0x179a14dc29b0aa5) (w 0x16ec30445e78b76 0x1fb611f80168c13 0x17f2474c19b03bd 0xe2418945bb8b76)) (q (w 0x22f425f84c10052 0x9fc45945fd82f2 0x9ce139849291d7 0x14dc476c5b90495) (w 0x23c62cc875e91df 0x9a22f6c5ed039d 0x18ac1f548f38a76 0x18c6318836291eb))) (q (q (w 0x23de15282a303bd 0x98c12e81770fd9 0x23e62cc87e48fdb 0x13d42a582971085) (w 0x11ec08d844e9087 0xbc12e48fb8af6 0x23fe0f6825c91fb 0x912314c68f0c51)) (q (w 0x9fc47340a7814e 0x16942d180029203 0x169634785e28b47 0x1ab22f1c8c5080d) (w 0x216447846ad88d2 0x240e29b8586918b 0x165a46bc4f511ad 0x236a482c57b08f6))))) (q (q (q (q (w 0x236e2da86410d42 0x16d4441c6a11105 0x6ea43fc87f0c1e 0xacc46e41bb82ba) (w 0x163c2c982050a1e 0x241e119826c91bb 0x20fa484c42d0ad9 0x11a432785b70d62)) (q (w 0x193e45a85b78ae2 0x1302485c5990e8d 0x60c446490d8622 0x974131823f002e) (w 0x15c415b8896911b 0x24460418098921f 0x17d435089030495 0x16643bb45b58b6a))) (q (q (w 0x102441484908beb 0x244e18883fe8d43 0xe742ca84490909 0x16040ea85068893) (w 0x165627a85990a62 0x11a448ac57111a9 0x1d4c2cc875f122f 0x246e16185969233)) (q (w 0x124a48ec90f11e1 0x248616b891f9072 0x252491c4250ad9 0xf942a9492580be) (w 0x24a6218856c924f 0x26a495c4390ad9 0x194c203492d80d6 0x241c329c6070cc6)))) (q (q (q (w 0x198e3e083cf0632 0x47608e80a90aa5 0x922476c0b511d9 0x50446a48d391a6) (w 0x4762c0811c925f 0x47608e844d1191 0x22a2226c28d1251 0x229432548a9848a)) (q (w 0x15c418c84690812 0x1fec11988948c97 0x14c427b864b0ed2 0xb9c0c483390736) (w 0x21ca325c0450376 0xd3c325833507b6 0x69c0e881d9041e 0x24a4142828d0376))) (q (q (w 0xb9c2ab815d0862 0x121c26884cf008a 0x249a325c2470142 0x91408e811b0b02) (w 0x83407580e10272 0x41c0d381d9041e 0x91c0ae8285051a 0xa7c14e8552820f)) (q (w 0x4e414c829a823b 0x3841f288a9023a 0xce41b683a101d2 0x15b421284390212) (w 0x155c0ae864b020e 0x284267804505ce 0x7640d34107848e 0x154c2b68245051a)))))) (q (q (q (q (q (w 0x111c21c80e901c2 0xe7422484850672 0x114173815d0822 0x916146892a8213) (w 0x3a407581a70672 0x42408381db06de 0x114173855702ba 0x91c0508487099e)) (q (w 0xc642f187c0820f 0x22a41b683388213 0x1ecc07083cd069e 0x62407586630212) (w 0x133c02282e702ba 0x1ddc11987e5048e 0x15ac0d381d903a2 0x574142828d0376))) (q (q (w 0x41c05080450aae 0xc640c485e28213 0x1ecc3e083cf0533 0x109407487770466) (w 0x41c08489290ada 0x2492083c0a10aae 0xa54153410980fa 0xa6e2be891a852b)) (q (w 0xb6214fc0710225 0x166408342a78442 0xd3e145856c820f 0x1d7c0c482531125) (w 0x1664212834f0ada 0x104608380a10aae 0x224c14588c50ea5 0x41c05083190312)))) (q (q (q (w 0x1ab447844478822 0x15f63a883190893 0x155c05084471252 0x41e08384110ea6) (w 0x223a325c1ed0555 0x6240d1876710b2 0x50448b888e8cc7 0x57433188f70e02)) (q (w 0xb9c19c836f0632 0x24a420887a7008a 0x41c1a78439088e 0x2232331c0a10aae) (w 0x5c0d3817d040e 0x98c12e823f0476 0x1da20bec15d0fda 0xfa41e787c104ce))) (q (q (w 0x1a9417686990c86 0x13dc283858b0982 0x152c12a85970a62 0x60c2ca46438462) (w 0x24a400b83e50aa6 0x154a2cac81104be 0x16542cc8581014a 0x81c10681a30c86)) (q (w 0x133c0c481d103b2 0xe6c0be866306da 0xce41b78365073a 0x2044208834f0872) (w 0x111c08380a102ba 0x155c173804509a2 0x190e116892c8b2b 0x52c32180e9034d))))) (q (q (q (q (w 0x197424983b30d8e 0x220c38186a30282 0x190e1a7815d10ce 0xa5c2a980a507c9) (w 0x8ec47581ed03be 0x133c173855702ba 0x1a8c32684068fdb 0xbcc1f486418c82)) (q (w 0xf3c35687a50faa 0xd3c21c85990c86 0x23dc3f681a70bfa 0xe840be86630b2a) (w 0xdbc1b2836d0736 0x20441a784390672 0x10442238929020e 0xb9c18c855702ba))) (q (q (w 0x28426884cf008a 0xaa40ea82ac8143 0xb5c420826e820f 0x75625f87d482fb) (w 0xaa62608389097d 0x1f32156c437069d 0x1046050836f8b3e 0x162c223c62b07d1)) (q (w 0xfea268c2f3099f 0x1664208459587b6 0x17f620c856c8823 0x190e20385390991) (w 0x1362331c08d0135 0xd323f6c5570946 0x217433747fb916e 0x2402420c5851023)))) (q (q (q (w 0xfaa42ec23b11fa 0x161a439c7f3104a 0x22362b8888391ea 0x1332447c82f080d) (w 0xf1c1b048a58a72 0x22de25184d49153 0xf3c18e8641101d 0x44c013825e8c83)) (q (w 0x14f420548c5819e 0x23d631585889193 0x12d2337c6990cdd 0x13ec0b385891022) (w 0x21a643484b291fb 0x137233ec68f0cf9 0xabc3f844dd8632 0x12ee42084ba9237))) (q (q (w 0x15b2338c68f0ce1 0xa4c325468f8aae 0x9e2325c25f04ba 0x229420349258346) (w 0x249e08c82a0914b 0xfaa42fc20910bd 0xfc26c492d8156 0x24ce06983fa9263)) (q (w 0x24ca49ac54f04bd 0x16c4001493787b6 0x24e62ae84d48b63 0x27249dc04f0699) (w 0x22c04d493d8056 0xb0616382c0927f 0x132a4a0c18304bd 0xccc1af4943893e)))))))) (q (q (q (q (q (q (q (w 0x23fe47f825e928b 0x154a4a3c59d0fcd 0x185c30a4949852e 0x252e015812c8c2b) (w 0x253618e849f0999 0x9e24a7c3c706bd 0x1a6433d49518082 0x140418184bc8cf7)) (q (w 0x254e25184d28d33 0xfea439c3cf10e5 0x34408989558052 0x15c42c849578a86) (w 0xd8c458861a92b3 0x7bc0c348b185fe 0x16024adc15b0056 0x13c429044f589ea))) (q (q (w 0xcfe173833e8a43 0x129219dc2e70675 0xb9c19c44a585d6 0xf9617483e48673) (w 0xc4a18bc2e5062d 0xb9418a431385ca 0x69e0ae81a6862b 0xcf20d4c15d0351)) (q (w 0x13bc283433d85ce 0x61e0ad81868a0f 0x29a0c2c15b0309 0x15642fe40a7853a) (w 0x160620d8936853b 0x13fa2fec15b10bd 0x5540ca44ff89ce 0xbfe16e82fe832b)))) (q (q (q (w 0xc92193c2df064d 0x54c0b7432585be 0x1446274851082df 0x143a17ec2dd05f9) (w 0x13ac250450f89d2 0x5c60a981708943 0x217242fc73510e9 0x53c084485d84fe)) (q (w 0x21d626f894c8213 0x215a425c2831095 0x16bc00149378842 0xe2d380028b5f) (w 0x73a2d3c5e9039d 0x18b41b141cf8bd6 0x17ae31783628bd3 0xd8a316c63306c5))) (q (q (w 0x18dc1bf43638c6a 0x18be33584a086ff 0x1282319c6670941 0x1a4c29f44a18cd2) (w 0x14fe34a853e8c6b 0x18d21bfc6a306fd 0x185c2e646358d46 0x169e34d85a68b9b)) (q (w 0xa2f4c69b0bd1 0x1a740e740038d3a 0x17ae34e85ea839f 0x170a30bc69d0c65) (w 0x1a5c2e845c38d2e 0x176634b85d88ba3 0x187a30dc6970c35 0x19642e2461f8d2e))))) (q (q (q (q (w 0x171e32c85c68b8b 0x16ba30ec6590c39 0x196431645af8cb2 0x175630585d48c5b) (w 0x5a1b5c36b002d 0xb9400b42e985d2 0x182e3c5801685cb 0x5a16dc2db002d)) (q (w 0xbac00b42e785ce 0xd9e1b3801685d7 0x5a1b8c371002d 0x1e1c00b46338e76) (w 0x19663bc80168c6f 0x5a333c77d002d 0x1e0400b46698f26 0x1a4e3b180168cd7))) (q (q (w 0x5a34ac789002d 0x1e1400b46978dc2 0x1a763a680168d37 0x5a351c6c1002d) (w 0x541b940178dfa 0x1b0638c8372802b 0xdca005c00b06e5 0x1cb436040118022)) (q (w 0x12960b084a486e7 0x182a053c15f014d 0x1c5c16d460b8e56 0xbae0b082ea85b7) (w 0x1282317c1590c5d 0x56430b44a182b2 0x185e386863282b3 0x1962319c7270c6d)))) (q (q (q (w 0x1c7433346378e36 0x199e39a86688cb3 0x1a4a334c7210cd5 0x1ca434a466b8e2a) (w 0x1a5636b86968d27 0x1a7234bc7250d35 0x1aec351469b8e22 0x5e37b80168d3b)) (q (w 0x1a8e0b4885b0491 0xf1c35dc30506c1 0x23fc01381868d83 0x19b435146e184be) (w 0x543c746a390c2 0x1bde3f0800b0022 0x1bf61e3830906c1 0x1c6607680e30f1d))) (q (q (w 0x67c38ec56509b1 0x1cb6304826a8e57 0x192c13c473b8d6a 0x8f428182aa8c97) (w 0x98c12f874d897e 0x213a3b1c179126a 0x12dc27381e306f6 0xc743ac4779896a)) (q (w 0xc7c2d5477d8e9e 0x1e06202840907ae 0xbc403d83af06fd 0xbcc3d2437f89f2) (w 0x5dc12f43af8faa 0xb923c3c23b0f0b 0xffc411878987be 0xbec03c83ee8f17)))))) (q (q (q (q (q (w 0xfbe40387f280f3 0x1e4e07680e30d35 0x24a42dc19f09a9 0xbf2109c2090426) (w 0xf442d446198c32 0x9cc1a645a987a6 0x16f647785bc84e7 0x250a2bbc4650aed)) (q (w 0x8f449348ef831e 0x1aae355848c924f 0xb624a6c23904d5 0x63c266495d8c2a) (w 0x258606c83f892bf 0x9b223ec32908f9 0x443334963831a 0x2724b2c7e50016))) (q (q (w 0x24fa4b3c07d00c6 0xb418a493f80ae 0x36409683fd0716 0x25ae276858292d3) (w 0x1e3a4b6c5750b0d 0x164249fc967127e 0x18e24b3c1fd03fe 0x12d22f4c3b50bd2)) (q (w 0x14ec26644eb89d6 0x25be0fe82688c73 0x14c24b5c4e712d5 0x7ec4a149718a26) (w 0x127c25941fb83fe 0x13b4274858e9287 0x25d61e4835a92e7 0x1612275c4e709d5)))) (q (q (q (w 0xacc169497789f6 0x25ee01982e492f3 0x165a4bec1e30b15 0x56c4bd497f8a26) (w 0x260631d83b492f7 0x164a345c68b0a1d 0xe1c22e459388d6 0xefc04c498387f6)) (q (w 0x1a342874985811e 0x86410e85ee8d1b 0x145c0d184d4930f 0x2c00886689313) (w 0x24fa4c5c7bd002a 0x2574332493f828e 0x18440da495d8926 0x1aa4440498d85ae))) (q (q (w 0x26464008880931f 0x1aac41f49938c1e 0x26562a385968d57 0xd624cbc58d0b41) (w 0xec37b83c10602 0x157c23e841308ee 0x124a198c33107b6 0xe64266447d8c4e)) (q (w 0x63c24f84e111de 0x27409880968c4f 0x4c6197835e812f 0x26661dc83c10ded) (w 0xfe41fd83870629 0x267600380c71337 0xefc22e81470129 0x1e924cfc36d011e))))) (q (q (q (q (w 0x145c26d49a18b32 0x59c27d84ba9347 0x12ee304868082cf 0x209c16949a584d2) (w 0x11ac2328630904f 0x26a62cc8790934f 0xb3a4d5c5ad0bb9 0x544b242cf8c22)) (q (w 0x16643ea46118fca 0xf6c20c83f892cb 0x20e641c848c935b 0x96a4d7c39f0b2d) (w 0x5a4d8c15f02b6 0x3ec4d9c0d901b6 0x18343ff826a936b 0x26e61ed881a936f))) (q (q (w 0x11fe194847f0825 0xd724ddc05706bd 0xb921c0c381062e 0x26d41fd830106e6) (w 0x26e4209847901ea 0x26ca4dac3db08fe 0x11541b949b3818e 0x26b4180801705ce)) (q (w 0x26e44da89b307f6 0x108407a83db08fe 0x8440d340178ab2 0xd7a23fc4d909a6) (w 0x12924d9c0570792 0xa41ab44a589e6 0xc5c1ab49b586be 0x17862f081b4937b)))) (q (q (q (w 0xfea4dfc18f02f9 0x15c42c749c1818e 0x5e07d80169387 0x972492c2c51249) (w 0xd7a4e2c0d911ee 0xe5c24849c78632 0x12da4e4c3a9068a 0x7ec16b49cb82de)) (q (w 0xbc427c84b2939b 0x8a411181de85e3 0xd124e7c5310536 0x144c4e749d1864e) (w 0xbfc30e8684939f 0xbe43fb42ff89fe 0x1a16400883509f2 0x14423fbc19304d9))) (q (q (w 0x8c04c49d38d12 0x65c13c49d58136 0x11de23b841293af 0x14cc2cb85090995) (w 0x13524ecc5870ade 0x163426984118822 0x8c04449db8aaa 0x1232011c0990136)) (q (w 0x33c08940898282 0xf4498409980ce 0x277641484049263 0x110435749df891a) (w 0x1fc44f0c5710883 0x279629a88d493c7 0x18c24f3c05f0225 0x16c17449e98636))))))) (q (q (q (q (q (q (w 0x27b601d811293d7 0x235646a853513bd 0x162a4f7c9350981 0x23fc0c348039006) (w 0x2724f9c25f13e3 0x5fc25f49f58106 0x28426a49f78a06 0x20942f249f989a6)) (q (w 0x128c25f49fb8fd2 0x27fe18e86ac93fb 0x13dc500c4a30979 0x23410380929407) (w 0x2542503c1a7140b 0x27e24a8c23b0ab6 0x15b2504c5570946 0xbcc1f64a0b8842))) (q (q (w 0x1ff433b864287db 0x28360f580928c87 0x4a2507c2f307e1 0x277a099c133026e) (w 0xb6209bc46307aa 0x8cc125497d92fa 0xfdc01883f89423 0xd8429584c49427)) (q (w 0x22660328898942b 0x98c12e823f12f5 0x28662cf8782942f 0x220250dc2b7100d) (w 0x10ac4114447888e 0x35c18383fe9047 0x1bf603386fc943b 0x134a4bfc55d12fd)))) (q (q (q (w 0x157428e8a1f8656 0xa1c0bc82629443 0x8cc34888769447 0x273a512c2e305c2) (w 0x2d412549cf8aba 0x28a61d98272944f 0xfea515c1f10309 0x26d44de4a2d860a)) (q (w 0x28be2dd8674937b 0xfea518c28b04b9 0x722519c3f9070e 0x260c1fc4a35845a) (w 0x28de4db82d29307 0x20fa51cc22105ad 0x167c3c6483f8ae2 0x28f622b83fe9477))) (q (q (w 0xf6c20c80430825 0xc4c2604a3f8ab2 0x141628281849483 0x193a4edc51313b5) (w 0x1dfc4d482e105be 0x193e0c7885885c3 0xd824d4c469107d 0xc5e18b8a438772)) (q (w 0x72c0e382230351 0x291e1ef83f8948b 0x1302524c3df1459 0x11d424d4a4b8946) (w 0x293e15b826a949b 0x29460b188610491 0x294e23f804109b1 0x2956251832f0ab2))))) (q (q (q (q (w 0x16643c885711449 0x1d842ac834f0e96 0x28ec3c1876105c2 0x1d2c21282e08e97) (w 0xb8651d87830ec2 0x2161e280850139 0xb863c682e10dbd 0xb4a3a5c1630989)) (q (w 0xcec20947618282 0x1e0e142856c8677 0x28962608a2b0979 0xa143c64a2b8a9a) (w 0x292252bc2e11477 0x148c25e4a498182 0x1664356879094b3 0x156c16f89290ef6))) (q (q (w 0xb8451d878d05c2 0xb842b3856c85bf 0x1dfc52b878d084a 0xb7e3c68a1905be) (w 0x24a22b3c0d304bd 0x1e0a3bdc55b050a 0x286621c87838ab6 0x97a51dc523097d)) (q (w 0x61252bc179017e 0x9ec12e4a5b83de 0x9ec0bc88b294bb 0x297e03183589167) (w 0x23dc493c2c3124d 0x8ac11281df11ae 0x66c11181c894c3 0x29962ab892a94c7)))) (q (q (q (w 0xd22533c55d09a5 0x6be43a831d035e 0x136a460c5651181 0x213a534c5130aba) (w 0x61215dc2bb057a 0x12f40f682bd8066 0x72c10381c694d7 0x2bc05b85b094db)) (q (w 0x4400a869494df 0x702538c6f10016 0x11da539c02f004a 0x5c223bc55f07c2) (w 0x17b42d785d112c6 0x7942c54a758bde 0x79640088610492 0x54e0a981570491))) (q (q (w 0x102253bc60d05a1 0x29e618e8875105e 0x1332539c1eb14e5 0x3a436a488f911e) (w 0x29f618e84cc94f7 0x1e1253fc4311265 0x105c4dc478581b6 0x2a0617984b69373)) (q (w 0x22da541c3c906c1 0x159449248b78346 0x172e2e58404924b 0x28b2542c55104bd) (w 0x1b52543c3db082e 0xe241894a898516 0x215e54488569517 0x1b5642b84250da9)))))) (q (q (q (q (q (w 0x215e49485450acd 0x2a262b884690b1d 0x1ccc2b884691109 0x1c4c0ab81550b32) (w 0x1c8c36a871f14f6 0x140418941558b3e 0x124a0abc4bf0982 0x66c4d146d58766)) (q (w 0x5560aa872e8e27 0x135438fc39f0671 0x166444087328e47 0x1cbc0a985bb0d52) (w 0x24a20a9c1550e1e 0x21b41f541558aae 0x10d414f470f8bf6 0x15262a483fc853f))) (q (q (w 0x263a397c565116d 0xc641ae47338b76 0x46c27a8552910b 0x1b7a053c11d014e) (w 0xb8c250411d85be 0x1286171862e85bf 0x25420acc2e302b1 0x10bc52442e384fe)) (q (w 0x18be21386c089eb 0x282a360c55713f1 0x10d437e46df8aae 0x22de1438a568dfb) (w 0x1e2a42bc28b10ad 0x50444b478b81a6 0xcc620b8330912f 0x267a03cc0b300f1)))) (q (q (q (w 0x150426d441786ca 0x8fc45b44d789ae 0x22de27088ee89b7 0xe02477c3df1339) (w 0x22ea4a8c35d0062 0x16ec12448bb893e 0x26ac0d8499d8466 0x63c27081fb040a)) (q (w 0x1ffc13641fb916e 0x267e0c782330bba 0xbf42b983d30a7d 0x741a1837b0b5e) (w 0x19d425b84b50ef2 0x6cc0d88037133a 0xb842f7861d133e 0x1384266862704ca))) (q (q (w 0x8cc0fd849f031e 0x54c45b84e902d2 0x15e41ec853e83f7 0xbf42d4853e87b3) (w 0xdec318861b0aea 0xf4430c42fd82a6 0x15e41ec853f0b46 0xdec0f181fb05fa)) (q (w 0x19d425b84b50686 0x189c13282e1133a 0xdc0d888b709d2 0x63c27084cd0366) (w 0x10120f1c153093e 0xf3c43b81fb8ffa 0x5b60b6824c85fb 0xbcc1a1c7fb07d1))))) (q (q (q (q (w 0x6bc25b43d9879e 0x191433b86290ce2 0x127c1e785e50c7e 0x93451784b6835f) (w 0x14dc29e8882849b 0x15e647984ca896b 0x132624f831d0991 0x16a607780e50ccd)) (q (w 0x9b230cc31d080d 0x237c1f442398472 0x2e230dc801106a 0x2e60a985a30b82) (w 0x159a30ec0cf13cd 0x165a2b3c0d313e2 0x38434b451f8a3e 0x8cc133462781ce))) (q (q (w 0x2c00a869c8ff7 0x1fca366c6cd0022 0x2972414c48b1052 0x26dc16848838476) (w 0x297a46fc2b70466 0x188419248f3860e 0x23760a988dc933b 0x168a3bcc1530ef1)) (q (w 0x54c00145a382a6 0x16c60a985b08007 0x16ba2d5c1530b55 0x54c2f745af82a6) (w 0x17c60a985f08bdf 0x169a2f6c1530bd9 0x54c0e745a782a6 0x1e060a98780839f)))) (q (q (q (w 0x261a427c153109d 0x54c15d498782a6 0x267e0a98a6e8577 0x1efa0a9c15314e9) (w 0x1b9a20dc6f30836 0x106e20d84190862 0x268e3d384250dc9 0x213a4d5c5af0bdd)) (q (w 0x268a4dbc5e9043e 0x128c42d441b8836 0x268e03881ca90b7 0x279e0f881e90a61) (w 0x27c60b885af0ba5 0x1f721f6c49f07d9 0x2a224fcc5550aae 0xd8a220c5710882))) (q (q (w 0xac44c34a2f8b62 0xd124c3c2d305b2 0x132a524c3a90636 0x295e33b826d0a76) (w 0x4ae095812f0259 0x4be26b815d11d1 0x924125801f13e1 0x239e13d88e691d3)) (q (w 0x18c623384630c61 0x27c6067827d1281 0xffa517c2ef145d 0x297618380d1085e) (w 0xce242dc56510b5 0x15444994a5f807e 0x34c4f6825d142e 0x135402284d2942f))))))))) (q (q (q (q (q (q (q (q (w 0x15c423482fc94df 0x29d60c788b885fb 0x156451f83db0675 0x177c43088ae8677) (w 0x267253dc1b102d2 0x17c4346499d8b62 0x1a3618c84088be3 0x12f2546c163097d)) (q (w 0x75c15ec4bf057a 0x1f22547c4f309de 0x13c43608a918b3e 0x159a549c7e109e6) (w 0x1f8213ec23b04fa 0x14bc1ad45678b3e 0x2a5e2cc87e0952b 0x2a663de89ff0f41))) (q (q (w 0x2a4c3ec84250872 0x1f843d786f10f92 0x159e2b38a970fca 0x1ff440987f90fd1) (w 0x159c21886f09537 0x264c16845678fc2 0x1f9410b8993856e 0x2a5c2b3884b0ee6)) (q (w 0x32c15545678fc2 0x29ea54ec25b04be 0x29ee270818f02d2 0x1bc43d0806d06bd) (w 0x1ef442c8319063a 0x167c29785590f92 0x1f2654987d90ada 0x1f263e4828b0de1)))) (q (q (q (w 0x85c3e88a7b0eb6 0x63c0ed81d7045e 0x1f463a18a930fb2 0x63c3e887c9151d) (w 0x8bc3a18a930fb2 0x1bc20ebc1db03ae 0x15b40eb8773050a 0x159c0eb87730ab6)) (q (w 0x10e454c87ae83af 0x2a4c3ec8431084a 0x75e54881d70de2 0x1f820edc5b10c41) (w 0xc8c45241d783ae 0x75c54b87e4845f 0x159e31c826883af 0x6ba31cc045067d))) (q (q (w 0x156c3b941af89c6 0x1f462ac89228f93 0x1dec3b986b3107d 0x13c40eb8531074e) (w 0x1f443de846909de 0x1f22359c5990fca 0x10e4409856d107e 0xc7424587a10cb6)) (q (w 0x1f6435987af0d5a 0x14c41d384f30d82 0x11a427784f103ae 0x16643f287d10f7a) (w 0x63c3fd88f883af 0xa2c3b987430eb6 0x1f640eb8285051a 0x2a4427984f10d82))))) (q (q (q (q (w 0x11a424541d78de2 0x13c61e783e889df 0xfdc1fd80cd08b9 0x1ace41c82d889e7) (w 0x20fc40388090e75 0x18ae31585e48de3 0x20c4124473b8b06 0x9223a1c23314ea)) (q (w 0x8d4124475b82d2 0x11ac285858e846b 0x11cc20a849a8ee7 0xbec25b441588b2) (w 0xeb424942fb82d6 0x17b40c685aa88e7 0x1ebe02183388f43 0x29f230dc3cf0c35))) (q (q (w 0x35c48947bd8312 0x1f46038894e8f93 0x17b2265c5330995 0x6b445c47d98562) (w 0x64c11741ad85a2 0x1f961798832845f 0x50c51c48078bca 0x20ce05b85aa9063)) (q (w 0x270a0ebc1d70fc1 0x1f8623784030732 0x164241cc0390365 0x186c1b14859856e) (w 0x2296236846f0ae2 0x136245cc2370bdd 0x128c53348f9834a 0xdec2c549138a26)))) (q (q (q (w 0x253e29b85829247 0xde20380371071 0x9e241cc02b14b5 0x13fa51cc15f02ba) (w 0x135227fc58b06f6 0x296e2ae84a30a26 0x23da0efc1d703bd 0x75c2fe48f783ae)) (q (w 0xb060eb82c08bfb 0x42005c1d70015 0x75c00a401183ae 0x27160eb89c4802b) (w 0x29824e7c1d7139d 0x75c0974a6183ae 0x15d411b8690825f 0x299e005869a83af))) (q (q (w 0x19aa2f7c2b50bdd 0x186253dc00b002a 0x1c44544a7d904a 0x27be0bc89ee9153) (w 0x299e00a801114cd 0x2a3e18980650395 0x165a548c2cb03bd 0x21462a5823d10a2)) (q (w 0xb42549c5370491 0x78612488e903c2 0x161a474c151053d 0x10d43e84a939526) (w 0x2a5e18f84068fa3 0x97a14fc14d053d 0x22a254cc15f02b6 0x2d436d48a9886a)))))) (q (q (q (q (q (w 0x22142034a9f8da6 0xb2c28f410f821e 0x534382451f8aba 0x52c35c4885828a) (w 0x5e452546b9828a 0xb0447b88549543 0x32434b42c7858e 0x8a40ef40bd817a)) (q (w 0x173c0b840c98446 0x2a8e0bc88e690ab 0xafe16282bf03bd 0x1a52473c17311cd) (w 0x2a9636980c301aa 0x65253dc01114f5 0x8e44a682018402 0xbd617a8a2e954f))) (q (q (w 0x28be07980f90d2d 0xb42554c1a1038d 0x2dc4d5496792ce 0x32c47449ab815e) (w 0x23d647a88ca91d3 0x192a441c8f71105 0x23ac398464b8476 0x275a388c15b0e22)) (q (w 0x97447f88f7057e 0x1e3a4ebc23b0ab6 0x1e1c4eb80f901e6 0x186441788748f0f) (w 0x2ab62cf875c9557 0x1e1e05587110f0e 0x15b2391c72309b1 0x2aac34944338866)))) (q (q (q (w 0x6240cf86370c66 0x10cc0bb80f901e6 0x1bcc2ad88eb0c96 0x3a43c38a9f1166) (w 0x3a437483cf0156 0x65c441478788d2 0x1f9c2b082c704f2 0x20bc30c42c78476)) (q (w 0xb1e4eb82c6905f 0xb1c441c8f10eb9 0x7ac16042c78e22 0x2abe2b082790382) (w 0x1bd2558c0e90de5 0x5dc2cc826510be 0x220c0558ab111d6 0x275a3c3c78710bf))) (q (q (w 0x264432649d78e22 0x1e1c559c7f31323 0x154c05282e88f0f 0x1e1c42f4ab5894a) (w 0xafc47b88e68f0f 0x14cc3bc42c5858a 0x217e1e7888c8ef3 0x1a9c4ec48e78f0e)) (q (w 0x18fc43684610cee 0x1f6c1e783eb10e6 0xb2413c8189033e 0x239c3f385610476) (w 0x32c4eb45618f0e 0x65c162827893b3 0xb162ad823b11ee 0x11a44144ab78dae))))) (q (q (q (q (w 0x10cc1ad8a2f074e 0x6e434983ed0c6e 0xb9c3198279033e 0xf3c07c82bf12f6) (w 0x5cc11d81630ab6 0x2adc4808aa31362 0x1e1c4eb80c301aa 0x235a0dcc56113b2)) (q (w 0xba413c8553032e 0x3e415f866705d6 0x8ec162890102e6 0x30e06a80c30ab6) (w 0x30c39a82c91471 0x15840dc82c70ab6 0x67c4218ab48187 0x29cc15f4197832e))) (q (q (w 0x16cc26241b984ee 0x65c2ad864a858b 0x8ec12e88b30ab6 0x7220cbc8eb02ee) (w 0x67401d82930bfa 0x23ac12e819705c6 0x199a0cbc23b0e22 0x8ec0678101155e)) (q (w 0x37a080c259013e 0x40604f81010372 0x240433381730581 0x8ec13c810110ba) (w 0x18da080c09f0ab6 0x37c34982450c82 0xc6454a419d87ce 0x1e943fe84070396)))) (q (q (q (w 0x1f741f586410c7e 0x940188599079e 0x27c2ad8259033a 0x1e1c0cb8101033e) (w 0xf9c2b080c311ce 0x6e442e819c8373 0x156c1f38101033e 0x30c4738197013e)) (q (w 0x37a080c7870ac2 0x37e04f800501da 0x74c0ee82ab1361 0xf9c0cb80df0202) (w 0x21ca061c0c30ac2 0x2ab43aa80df88d2 0x1d7447880c30f0e 0x167c3aa40c38186))) (q (q (w 0x14cc24e88d88203 0xa0c13d875c832f 0x2aac3ed40c38186 0x88c0e081890336) (w 0x5dc3f7806511ee 0x1cc407080e70f1e 0x6e63158880833b 0x2234055829f0de5)) (q (w 0x384073878e84b3 0x11a450d87f284f7 0xf3c0dc87a2853f 0x1f2c1e782590583) (w 0x9660618775053e 0x1e8a163c51709a9 0x235c493419d833a 0x9644a342c983be))))))) (q (q (q (q (q (q (w 0xf3c0ce86f287db 0x10ce0a186d4833b 0x5dc3f78a6d11ed 0x1bcc398807104f6) (w 0x27343ed419d833a 0xe9c42789cf056a 0x124c4b6846108c6 0x19e43538a490112)) (q (w 0x13e430786250cba 0x22fc43684f709f6 0xf3c17985e509a2 0xd6a2b0c1410e62) (w 0x101c1f4831905da 0x1a941d387fd107a 0xf3c2c588030d3e 0x14cc4e545b38282))) (q (q (w 0x1a9c2f4858700f2 0x191443684930ce2 0x50445f83e90cba 0xad410d82d480f3) (w 0x196c30a81d7109e 0xf2424986cf0cca 0x64442742d5874e 0x200433e896d099a)) (q (w 0xc64203864d0ca2 0xb544e7835b0fb6 0x174403c82ed095a 0x13dc27d84f90c62) (w 0x4dc23084670b66 0x1cc40d583cf13be 0x15843d180710282 0x1f9c38483ed0f96)))) (q (q (q (w 0x67437982e104b2 0x1bda03cc0c30eea 0x11ec37b419d88ea 0xf3c53e85e484b3) (w 0xe241118a8e85ab 0x24d44f788f7097e 0x5e447480cb04c6 0x84410581c087db)) (q (w 0xb2c3c7859700ca 0x1f443d1420b81ce 0x101c02287db063a 0x1643fe81c71552) (w 0x33c496878f0c7e 0xf3c1f383ed0ec6 0x84626d81790e62 0x1d321f6c64d0c31))) (q (q (w 0x1f4a23ac25f126a 0x8463e586f30422 0x10ec37b830313dd 0x82c44c848308f6) (w 0x23dc26d814504f6 0x152c2a2873104c6 0x82e0bc80cb04be 0x213c0e582b511c9)) (q (w 0x25b42c5837d03ce 0x18542e686a70246 0x1e3c324886d00b2 0x1d8c05580cf125a) (w 0x50409b89df08ce 0xf9c26d820b0e12 0xf3c24381790802 0x48e14f87e70de6))))) (q (q (q (q (w 0x8420f3c2ed117d 0x30c3ba82e10246 0x102a03cc0790fa6 0x38433541238ffa) (w 0x84631585868417 0x6e21bec59f00f1 0x30c3b285f5079e 0x194536440b80f2)) (q (w 0x152e1e78210895b 0x15862c38815107d 0x15c42a5879908d2 0x16ce2cc87cc8a97) (w 0x17f625b85330421 0x72c02c806b0d39 0x6400d83d90766 0x17540ef816f03d6))) (q (q (w 0x12dc427836303f2 0x15cc2ba84fb09f2 0x8fc10884d10a66 0x2a64131825f047a) (w 0x19c406182e10356 0x29241e785e50c8a 0x18ae17988bf0c4a 0x3240e580590ccd)) (q (w 0x8b436840c98b32 0xd3c08881cb0b32 0xd241d9831d13f2 0x17540b7801b07b2) (w 0xbc425b836309f6 0x84429985730966 0x30c17081ab0c56 0x1794322867100f2)))) (q (q (q (w 0x22fc3128a49079e 0x58c2fe411185e6 0x179432286710222 0x1e41e782f30b66) (w 0xd8c11785b08223 0x4444d044b38fd6 0x102c1be80790a96 0xbb427b84ce8223)) (q (w 0x5e449a84c1097e 0x102e06583cf0eda 0x22f225bc0e10c65 0x39c49a869700ca) (w 0x32c3e1817909b6 0x12b4064429f853e 0x97c47b82a3047e 0x3260658a9904c6))) (q (q (w 0xa7c064817912c9 0x1e4061840b0b3e 0x11d451140c98222 0xbf44b2429f82f2) (w 0xa7c2cf840b8f86 0xf3c44687d4853f 0x12b654584be88eb 0x11d4156854102ad)) (q (w 0x1f720abc3e70b36 0x16455481c70f7a 0x65c2cc87a50cce 0x217c1f5863f0cee) (w 0x2fc06781570816 0x3241e7829f0156 0x12da064c0790222 0x5e40bb80cf81ce)))))) (q (q (q (q (q (w 0x98a064c1110192 0x18c2088c0cb11ee 0xd9418b41578b56 0x254402281a8832f) (w 0x268c0e3825f040e 0x155c2a2843900e2 0x10c19f429f848a 0xa7c0bb8381032e)) (q (w 0x10e42a08557117a 0xf9c064824500e2 0x32603c80c30802 0x267214fc8370bc9) (w 0xc454543178072 0x97c205c4c1097e 0x158223ac5410a8a 0x133e23484b78ae2))) (q (q (w 0x1ba4061854b8dba 0x1e4448837d0192 0xae43f840798192 0x8f40b981de8187) (w 0x32647b825d04c6 0x1d721bec0e10d35 0xbf447845618202 0x1e603c875d0ac2)) (q (w 0x1e8a2b0c86907d1 0x16743e5459b85aa 0x209454b45ab8fce 0x160a2d8c3cf0bca) (w 0x158443685330d4e 0x175627c82f907d2 0x1e441582890de5 0x16643ae45fd8356)))) (q (q (q (w 0x1e441586da8c57 0x131203cc5fd0356 0x9622fec5010606 0xbcc2b042598906) (w 0x192e25189da8ac3 0xb062ce82c10fcd 0x22a4089803104f5 0x1bcc40f8071029a)) (q (w 0x1f4c1608341090e 0x1d3615c89668dab 0xadc18c865304d5 0x1bcc43187d10466) (w 0x16743f38079079e 0xb063e986d50582 0x194e43686a70b15 0xd741b0839b067d))) (q (q (w 0x1e1e28484d68dab 0xb12160c59f0581 0xb16034817b0612 0x9244b682b502a5) (w 0x16ec40081e504d6 0x8cc32a864d0c12 0xb7c117899e82a7 0x19f4461862d0496)) (q (w 0x218445286350c36 0x1814303846f08da 0xadc13583ef0c02 0xb7e11983cf0ae2) (w 0x1dd43c684a7128e 0xb061608ab100f2 0xfbe2fd886d101d 0x82a160c59f0581))))) (q (q (q (q (w 0x384333420b81ce 0x29241b1446d81ce 0x22fc2b9899f0c4a 0x175417982110b62) (w 0x12c42c54363879e 0x218440088bf0492 0xe40ab45b18466 0x193413684070fe6)) (q (w 0x2bc05b85b10c02 0x3a43ba82330b7a 0xe6379878d079e 0x18f40abc1430769) (w 0x118c4cf848d0916 0xf3c259822f0fd6 0xc5a117c0b7015e 0x101c3f9826d072e))) (q (q (w 0x175401c4317879e 0x1f2c03c83cf0fa6 0x43c16240398582 0x1f6c18e87a30612) (w 0x19420383191226 0x2bc05b827b02a6 0xf3c07487750b7a 0xe425386f30f1a)) (q (w 0xe616080790b42 0x85c3008a510395 0xadc03288df04d6 0x1dac3e686970466) (w 0x16f41b187d482a7 0x2bc18b436385fa 0x197433c85bd045e 0x6411986010c9a)))) (q (q (q (w 0x199c3bb85d50b62 0xf3c1b182fd0faa 0x3a407380e102a6 0x47414680790b32) (w 0x1ba20a9c0390582 0x2242117c1530582 0xe40a9822f05fa 0x8be1e789fa82a7)) (q (w 0x8cc4658865144d 0x28bc162843c86c7 0xa0c20083e701d2 0xb0401c81531096) (w 0x166407486f4858b 0xe416282fd072f 0xe416f85b2858b 0x1dac1708153094e))) (q (q (w 0x1e603c82c50582 0x29b42948a090351 0x1940bd81cb038e 0xa3407380e10cce) (w 0xb7e10381a88583 0xe40a985990581 0x224403c82fd058a 0xe603c803905fa)) (q (w 0xd6203cc18904d9 0xbb450141538742 0xb1608d81288583 0xed60ad815d0385) (w 0x67c39583530391 0x12ce18c878686a7 0x6522d8c08f0135 0xc8c2f14195856a)))))))) (q (q (q (q (q (q (q (w 0x8cc52745d58326 0x17be15885ee8c0b 0x1c2a303c2c703bd 0xc7c2f1461b816a) (w 0xa64269418d831a 0xa7c245429989aa 0x18d61d9893a853f 0xbd231ec71f08fd)) (q (w 0x142436042f585ba 0x1e1e28a84d68e57 0x1ef618481830981 0x1c6e38d807110dd) (w 0x1e1a3e8c32b09ad 0x145430847878656 0x89433147ef8a26 0x205628a8a1e8cc7))) (q (q (w 0x7a615e81e9097d 0x193a161c2c31521 0x26240ef464f863a 0x20960fa8126903f) (w 0xda414c3ab0921 0x92241bc5df0c9a 0x112c1f2484382ca 0x230415080a98152)) (q (w 0x14c3c742418482 0x217611d89f08897 0x22ea105c0e90415 0xa344d1485f89c2) (w 0x10560a4841490c7 0x2e2432c5651311 0x106419d40b9823a 0xb2647b82c88677)))) (q (q (q (w 0x22c2064ca990191 0x151442842dd85ba 0x60008aa690a3 0x23720f1c16903c5) (w 0x42c087486992e6 0xc5e08e8316821f 0x6ba264c4df0991 0x57c42841af85e6)) (q (w 0x21be0a7811290a3 0x1b72439c59f0ed5 0x78a446c28d0506 0x6720f1c6770b4a) (w 0xe7c3d7419d88e2 0x226602d835e8b4b 0x1b4a452c4bb0999 0x217438c48a98282))) (q (q (w 0x22ce30d875e9163 0x1944304867d0acd 0xedc52645678caa 0x128c53589fc876f) (w 0x195623481fa8ca3 0x58439a85131271 0x297c097467d82ba 0x4be0ec851714c6)) (q (w 0xffa0ecc0e706f9 0xdf6188890d005e 0x22ee03e80d70259 0x77a460c4a31135) (w 0x1a3426b42098412 0x195429a858f0a12 0x67c40987fd08d2 0x4400a82e48cab))))) (q (q (q (q (w 0x1a36188830b06e6 0x172c3c083990d15 0x8143fc43998812 0x8161cc85cb080a) (w 0x18142db860310e1 0x8121ccc469056e 0x2ea102c7fd1026 0x168e08e85a30b82)) (q (w 0x58c0b488c10dd5 0x17061eb84048b6f 0x22c04a45cb8b46 0x1a2e146868e8c07) (w 0x5b23c0c2330eb5 0x62453c416d8162 0x14e445247f984f2 0x13622f1c5e304da))) (q (q (w 0x276c394407980f2 0x63c43a487182c2 0x23061dc835e914b 0xba2461c09f01b9) (w 0x14f430c437386e6 0x23661d685ea9197 0x8a46ec21905ad 0x10bc44c4023811e)) (q (w 0xae615c88dc9133 0xd8246ec22503bd 0xb6246fc42f00da 0x17c31b48e5843a) (w 0x168e00f85a291cf 0x1f5e27484c90fad 0x21d42f5820313a5 0x1e2101c7d70992)))) (q (q (q (w 0xeec2d840798632 0x16c6182835a8993 0x17ae0ad81611135 0xd5a3ebc3dd11f5) (w 0x1bd2474c361007e 0x1fdc2d748fb909a 0xf0400547f78bde 0x20bc26649018772)) (q (w 0x20be0df8360899b 0x249e2a2854f08fd 0x130e0c183110985 0x1d6a496c3d504e1) (w 0x20ee0a082d91076 0x1362396c2330e59 0x21042754939865e 0x139e27684e702d2))) (q (q (w 0x254a275c0db1281 0x26d417244ed8a2a 0xf0429089e69083 0x2472290c1d106ca) (w 0x40414588930282 0x1e82080c28b0df2 0x10343d747a18316 0x103626a84d90a2a)) (q (w 0x92c2c4c82d0b11 0xbcc4a1491d816a 0x12fc0f782bc9277 0x1f5e22a87d69283) (w 0xb924a8c3050989 0x100a4b2c0ff01ee 0x254a201c9c30966 0x1b43a744b38aae)))))) (q (q (q (q (q (w 0x38434e49538d7a 0x239a34ec06d00ce 0x27b434e86c301c2 0x11452d469d8226) (w 0x24d448648e79226 0x86c2f449678306 0xb9c17484128bd3 0x144c2c8866692e7)) (q (w 0x142422049898a12 0xb3c0db499d8d82 0x21da0dbc221009e 0x9fc2b642cf8ae2) (w 0x268623089c290ef 0x13624d1c5070a61 0xcbc4d8c15d02c2 0x21024e1c7210ac6))) (q (q (w 0x39421183570082 0x1ccc3ad4841865e 0x2a724e6c2331397 0x7740ad815f03a6) (w 0x74e304860482bf 0x4c15b89890d6a 0x1ca42b8800f0012 0x5a415b874283bb)) (q (w 0x57e145815e8c0b 0x12ee53a84bb1149 0x85c2348a9b14ed 0xa342cf83b50e4a) (w 0xed615b84bb0e1a 0x185a25dc0090415 0x24009871b139a 0x181430b470d801e)))) (q (q (q (w 0x4c1da870d051a 0x1cd425d800f0012 0x57c34d80eb0e42 0x16640098009001e) (w 0x21c40ee8734876b 0x584398855709aa 0xed425d872902ba 0x3c398815f0d36)) (q (w 0x13520eec0130012 0x5742ab83b58a46 0x18160b0815b097e 0x8cc386c18f04cd) (w 0x19ac30b87350e37 0x4c50c82450b32 0x1c92394c00f0012 0x19ac39a86170c9e))) (q (q (w 0x1dec2cc828d0b3e 0x1ca431b83131252 0xe2400780090026 0x5840ad84c1097e) (w 0x29d40c981e08713 0x18242dd887b129a 0x8cc2c286a90c2a 0x1cd425d82b70ae2)) (q (w 0x181434983890aaa 0x77439384bf09ee 0x1c8438b816102b6 0x1cc40af869b01d6) (w 0x1b5c0098009001e 0x574007872282bf 0x56c25f400f82c2 0x28cc18a41dd82c2))))) (q (q (q (q (w 0xe26057883283c3 0x199a25dc3ad109d 0x56c15446058b32 0x78c2fc416182c2) (w 0xffa0f1c2330be6 0x158c49c42a988b2 0x1c5e1198a368c2f 0xfda391c41907f5)) (q (w 0x10c42794725885a 0xaa621582a889e7 0x158629a85330ac1 0x160a393c0d107f5) (w 0x3b433445618ac2 0x194334458381c6 0x20042c5472980b2 0xcac4de47438c1e))) (q (q (w 0x21c64008a929067 0x93e2dc84b5049d 0x218440089030eb5 0xa9e0a182a68b73) (w 0x27f2438c86110e1 0x1f941f4487b89ee 0x15b23f2c8350cda 0x2296218828b108e)) (q (w 0xfec481c5430ad9 0x10c414589f30066 0x240a12ac8a504aa 0x60c23648a58862) (w 0x240c1fc425584aa 0x10c40f08a7e9207 0x24e60bb846c83c3 0x1d7c3d9884d04aa)))) (q (q (q (w 0x21362ab890884ab 0x1bd24c4c5231401 0x241a12ac7e704aa 0xc145154907831e) (w 0x23c1df8094939b 0xcc45283fa812b 0x28b2452c43101a2 0x1dec3bb49cd939a)) (q (w 0x2296452846c939f 0xa9a4e9c1450259 0x1f7248fc3b3123e 0x1ff4203861900f2) (w 0x17cc45740798ffe 0xd8203cc23300f2 0x1e43d285f39202 0xf342a182850eee))) (q (q (w 0xf6c3e083dd0a9a 0x1e6068843107f6 0x178e0c7831d0bc5 0x11b4013803300f1) (w 0x1f9c37a8163114a 0x229610f85ee80f3 0x240623383a90d41 0x1c8a4ebc3db0e45)) (q (w 0x1c8e1ed8033005e 0x1e63d9807904a9 0x158c26983a30825 0xe8e22a870a84ab) (w 0x276622d84550015 0x27024f3c0eb0de9 0xa5409649c187be 0x4f416c41298252))))))) (q (q (q (q (q (q (w 0x27be28b88f6852b 0x1c9a4f8c425069d 0x3343854727860e 0x27ee22a83f893e7) (w 0x23d2154c0cd0551 0x12ca47ac5370a7a 0x104625189f90822 0x612259c06706c1)) (q (w 0xa43c449f98fea 0xaa44f6811307f2 0x1172154c15108b2 0x1b6a3c4c36506da) (w 0x28f2501c14312a6 0x1d0c14a430b8616 0x3bc072869a9437 0x294c021869a943f))) (q (q (w 0x40234dc54d07be 0xcac460410188aa 0x266c1fc810114ce 0x24a4085869b1466) (w 0x1e4c218868b0aae 0x294c51685a49183 0x230450484a30d36 0x167c3aa8793143e)) (q (w 0x1696218868b0aae 0xecc0a1804f04e5 0x13943aa84170d7a 0x299c39b87570e9e) (w 0xbb4188802d060e 0x284c1fd8a330202 0x10c42d2868b0b3e 0x4062ab89290216)))) (q (q (q (w 0xc3452e838306c1 0x1b041cf8a670672 0x15341ed83dd14a6 0x24a43c1810b0202) (w 0x1a2c2ab859f0eaa 0x4062d280050862 0x19c1dd81530211 0xeee330867282a7)) (q (w 0x25ca2d2c4250d15 0x372339c0fb01ea 0x19ec2bc469b800a 0x3f414745798c12) (w 0x22ac245467b81d6 0x1ad42bc86b08f27 0x3e438f45798b22 0x156c0508279100a))) (q (q (w 0x29e05480a68143 0xfe422280a30aa5 0x128c2b183db013e 0x2a62808a008147) (w 0x111648988e70671 0x156420c83db0825 0x1d7c4d487488a03 0x161a38fc5550ab6)) (q (w 0x43c34e48058a66 0xfa41f582ed0156 0x1abc35888351116 0x10e41e780910682) (w 0x43e03389ea8123 0x180a177c2ef07d1 0xea4245405380a6 0xcb42d843a988d6))))) (q (q (q (q (w 0x3444aa43eb80ba 0x28fc04f82e68b63 0x3434d45018a02 0xb1622a82c48d37) (w 0x106450985011359 0xadc418469d87b6 0x230618389649157 0xe2e016838b0625)) (q (w 0x7ae14981eb0411 0x268a101c4c70405 0x1c4c09783650736 0x153c4e2812f8446) (w 0xa24426829d0d82 0x195c35842098aae 0x28d2149c31d08d2 0x26ba32bc06b051a))) (q (q (w 0x23e21cec339073a 0x221a389c5650666 0xf8c44f488787c6 0x8ec13a825c87c7) (w 0x5434c833884eb 0x1c7426a839f01ee 0x2942a9857f001a 0x362b284a30476)) (q (w 0xa5c006809f04e9 0x128c2b280a50aa6 0x27dc0ef400d8476 0x3400984a30346) (w 0x12fc0f98260814b 0x27c303827582fe 0x1594009800d014a 0x2522006c23b0946)))) (q (q (q (w 0xdb413081df07ca 0x12fc19c840b0a06 0xb9c00281830f7a 0x134c397815d034a) (w 0x8ec251856509aa 0x1c4c1724013801a 0x9d426080310816 0x3411d84a302fe)) (q (w 0x694021871c814b 0xb9452c42758946 0x4c00684a304ea 0x9d40c18a3a84eb) (w 0x28ea13ac0130946 0x128c009827502b6 0x9d62f5800e8027 0xb9214bc5150f5d))) (q (q (w 0x29621b6c4c1121a 0x13640d2836d12f6 0x9d400684a3052e 0xdb214bc5650026) (w 0x134c0d282e70306 0x9d400684a309aa 0x296213ac5650026 0x4c13a8297060a)) (q (w 0x148c26940138946 0x60c4bd82e7097a 0x1594251800d06da 0x5741da81dc84eb) (w 0x7762b284a304ea 0x9d62b2833711f1 0xb9418785150015 0x2940ef85f714b2)))))) (q (q (q (q (q (w 0x136426989b10346 0x774006823b0aca 0x68e251801304ea 0xc3c00585f7103d) (w 0x29417381830982 0x774006823b0aca 0x68c19a84a304ea 0x584520400d8026)) (q (w 0xcbc006800902b6 0x4c13a81dd0346 0x2d425a400d8946 0x1a3425e401391da) (w 0x1d744768708814b 0x115434d40b58f62 0x5861ee83fb07ee 0x1a3405285051495))) (q (q (w 0x21c435740a58946 0x1b042a683fa8347 0xf242938073004a 0x776216835706ba) (w 0xd7213ac2210529 0x213a14bc2e705ca 0xb4c2c581fd06f2 0x7f64be896d05b2)) (q (w 0xc3e1b283690909 0x1d8c26a819b11ed 0x5e420584751446 0x9b21b6c2870946) (w 0x1bda100c26b0402 0x69a1bcc45108ae 0x46409c420f841e 0xe7e2ac89f08233)))) (q (q (q (w 0x10421dac0f10b05 0x36c4b343e5898e 0x95619a82548823 0x17c225ac5630ce5) (w 0x57442044d989d2 0x78606981e082bb 0x2402274c3651065 0xbcc3f2431b8636)) (q (w 0x7360e685e88a0b 0x10322a9c4e30bc5 0x50c48f440d8aca 0x7360e689b68ac7) (w 0x1d2a0fec96b03f9 0xbb42c5887109ee 0xc0c05445659002 0x235c10384d48b07))) (q (q (w 0xe922a3c55d0a8e 0x5e425645e3877a 0x72a256c4a31542 0xdb425f80290a4a) (w 0x128c5508179095a 0x3c43354287850e 0x1f0c42f87c486db 0x15641448a0a8bd3)) (q (w 0x17de2b985868be3 0x1302303c96f0361 0x31452346738612 0x1c76144868e8e27) (w 0x113e08d8453089d 0x6b630486150359 0x67e0cf83530819 0x27f216ec37705b9))))) (q (q (q (q (w 0xc8c44743538a46 0x1cbe110898c881b 0x11461ee84511045 0x34c2d880271509) (w 0x1d2e2cf87be8b63 0x14f41e882bb04d5 0x13c27282728577 0x1b9c43383b305e6)) (q (w 0xb62139c1430f6e 0x1d0e10e84fb0e86 0x7d60fa83910a0d 0x26ea061c4690185) (w 0x13e439d43918666 0x1d8e11b8a368e77 0x23723d7c8c904d5 0x185445547e58456))) (q (q (w 0x3ac36d481f8d6a 0x28ac013889a9067 0xc643d748418a9a 0x22ac35e83c906be) (w 0x1ac430a86091116 0x11a44d482b70d6a 0x1dec31587490ebe 0x20cc3a9859f0eaa)) (q (w 0x133c3af462b8db6 0x286412287490aaa 0x1d4c2cf87550db6 0x26a447847af9066) (w 0x223e1f4863f1026 0x21be37c884510dd 0x11fa44dc14112b9 0xd7244fca5f1262)))) (q (q (q (w 0x167c3aa862b0afa 0x1aaa2bec8330ea6 0x16643af857108d2 0x167c3aa857d1406) (w 0x1d3c41987531126 0x26a22bec6db1056 0x254c44186ab903e 0x1d4c449859f0eaa)) (q (w 0x207e36d882b1066 0x18ac3a883cf111d 0x1d3c2be82ed103e 0x20cc3a9859f0eaa) (w 0x15f644986db1056 0x1d4442281010eb1 0x16643af82fd0c9e 0x20cc3a9859f0eaa))) (q (q (w 0x15f444986db1056 0x21bc0a780908203 0x1c7c35586bd12a6 0x1d543c1856d0e92) (w 0x1d7c37c86db0b3e 0x1d4c080874f0b32 0x1ebc39b40919066 0x1d22048c74f0122)) (q (w 0x1d6414989a901d2 0x1d4c048810102aa 0x1d442cf87551066 0x15b2149c8f10db6) (w 0x179431f88130e3e 0x2440808293079e 0x167c3aa88330ea6 0x11243aa42938eae)))))))))) (q (q (q (q (q (w 0x404347877d0b3e 0x2441a088330ea6 0xfec18881d88123 0x1d44422856d0a86) (w 0x1b6c08082930122 0x50441989188123 0x2462cf87550122 0x1d442cf82fd0ea9)) (q (w 0x24421287530862 0x1974239409191e2 0x118c49641018d0a 0xa4e408894283b3) (w 0x21a2048c0910db5 0x7f4249444992ee 0x246048875c8afb 0x15f2315c2b50b4d))) (q (q (w 0x1a160a0808908c6 0x6a22bec1410af9 0x21741da46bd807a 0x18242f38606876b) (w 0x128c4fb46078316 0x253415a87d88db7 0x174c2e885c50176 0xb4a0b8c01f02e2)) (q (w 0x10b418a45c58286 0x1baa18ac3f907fa 0x1f4a067c07d019e 0x6b445743fd8b3e) (w 0x4342d841ad8b76 0x35e06b88188b63 0x210a0f4c52503d1 0x11c4227452590f2)))) (q (q (q (w 0xbfe1bd82fe889f 0x34c1bdc4571091 0xcb41ab4457886a 0xe361c68506865b) (w 0x141a238c32f1369 0x109c1bd450783a2 0x1746012836a86f7 0x942081c103051d)) (q (w 0x1a3a2c2c585105a 0x7cc41245d3911a 0x68a0f9c7f5097e 0x1ddc25f8a8902c6) (w 0x1b0428485990a46 0x2443b484a30ed6 0x91c44946f98b3e 0x294a37cc68f0df2))) (q (q (w 0x27040524337866e 0x19ac0518a7b0d1a 0x174c1ed833704aa 0x2432051c5570946) (w 0x28e25180a30e46 0x167c29186c10ed5 0x128c25f80a58946 0x60405282bc84ab)) (q (w 0x174c25182550306 0x128c3608872814b 0x1bec09584b48303 0x91c00981030ca2) (w 0xe2c18983871126 0x2940c08523097a 0x1be452a80a30ece 0x174c34787150946))))) (q (q (q (q (w 0x1ddc251899c8147 0x1b72052c8730c96 0x28c0528769084a 0xa0c294819e8147) (w 0xf8c00a40a58946 0x4ae22086f48207 0x3a437241818862 0x60620d8181033f)) (q (w 0xe1c54489d30e15 0xcc45f83130d5e 0x12fc328894105da 0x142450c8523097a) (w 0xf9c25189db0d82 0x2442de80ab0026 0x1b04284812b001a 0x1b9a095c4a313b6))) (q (q (w 0x276c0c0812b01fa 0x128c36080a50a12 0xcc09a89f884ab 0x12f425f82bd1222) (w 0x148c29386c70d72 0x219c381873d0ac6 0x2ac0958255084a 0x7a40c080130b7a)) (q (w 0x276c3608509014a 0x4e00680910946 0x2a2437389a10969 0x24437a88710d5e) (w 0xcc0b1815b001a 0x148c25e84a3097e 0x14244ed80130f06 0x4e05184a30d82)))) (q (w 0x1ba2052c0a51095 0x1ba2095c77b0852 0x15c42c2418181d2 0x2c1d084ec83d3) (w 0x90208cc4530232 0x464083845f0afe 0x342518497092a 0x233)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440069153259539),(1,1769950938648330244),(5,119860593524869),(6,127008962437301),(7,1108012516289085603),(8,119860593524871),(9,1121523316176986166),(10,119860593524883),(11,9187446939738720083996),(17,515045625780947561594479673489),(27,846840451219166216171825692679),(28,761166618121920597),(41,7674566194725924208775),(60,139649050722388),(66,7563957791726800871560),(68,193520556818461),(72,1474612),(74,932333093527847048),(75,936845489248239752),(76,65289410679069454651039877),(80,5050891984292326724582805433933921),(81,1121523316177682486),(82,9187555036027260690601),(83,5152341174139057664331136896311451),(84,127008962617540),(90,1117009267901300786),(92,1918587496001439842308),(94,8264848494286016135264),(97,1720444883154165807),(100,6789217066326523355284),(103,1026907036435193956),(107,7969952822025367298181),(111,572010484829167636),(128,3726679198787596525600),(129,74357276762474696936931475),(131,12685050012),(132,7674552683927042113669),(135,7785431311701242953865),(136,55617266207344130883035289),(140,22473163721769099774265438039272608734386559836293),(142,67),(145,1860038328989663302),(148,66497561681378247422673036),(149,1121515618522554464),(151,40878588655869047007023972055757717673),(152,8523368657784785150088),(153,1004423673719980172),(155,53332421566496),(169,534852666298923245296348700805),(170,1121523315103957145),(171,101553347880813606199689249),(172,216060880781411),(174,8523364150336397041817),(175,163),(176,66196658576715274691739783),(179,4501473983876278100009),(182,11363649242107862032389),(183,10773132750418941878276),(184,51509735019696874480715452671364136981),(190,279253416688271392),(192,15033884768),(194,810742502202318980),(195,1026915284316102788),(198,26297162171439285639913479),(202,88859811161223296868212742),(203,68916741666350639430566020),(206,136354543165644),(207,14228578388),(209,25703129124),(211,819750800968704134),(212,1035927981531652230),(214,1950092727203307561),(215,3800484190580992712745),(219,31434764813860839438417937),(220,572012683718180937),(221,833265998501306502),(230,2150158271677774314972788484948017),(231,1769972931565568044),(233,238052790689845),(234,9372008963212332482660),(235,1860040527677186103),(236,436899197473046560),(237,1472713363241877508),(238,41376907132847162643800009874454134881),(239,102266259734690),(240,616563056195096252048049643652),(241,93393320049403090404974596),(242,229251731570733),(243,27986010197),(244,572016529861017620),(245,105016045478050),(249,69219341880469543971930260),(250,15906668685),(253,227055460081746),(254,114859759184965447629422624),(256,93702598165046504173404166),(257,59485508650031222213458178638443257922),(258,1022576859608056048778350182404),(260,338960786671930494340168389144995450560609),(261,10268737590),(263,819747502366515334),(264,549494685581328457),(265,7047444454062500708488),(279,3800484194429417726025),(282,169328750534692),(284,170427993604115),(288,5071174397523272421231499501068471),(290,1121531560635736217),(294,257522057164172478927826354196),(295,46732801245204),(297,8523276326),(300,140204377366732),(307,69822679760934),(312,3579091736498885148704),(313,564566250035490858982976069649),(314,175924612145169),(317,16644251780),(318,68916630855267512113897604),(323,571997516975338931219116343449),(329,14056905430107952029764),(330,175925081907217),(331,65289410579971019784634500),(332,609138438938087789090121900082),(333,1148553160883421371),(334,136903627808952),(335,30528956037004786034933833),(339,175928370339857),(340,557138307531822040482724389012),(342,1121531562246447257),(348,1441221702901375008),(349,51510160965154134901844632827945476140),(350,8707894651362471149736),(351,105015642783906),(352,127008961830981),(353,140200551743650),(354,8080633258976881049740),(355,1108012517094187174),(356,9408654724793481052317),(359,3375231),(362,463926292795531337),(365,80273342496835),(366,262473514794769751731304177668),(367,1035927981732978822),(368,1491011),(369,1121500773102297223),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(375,1531270608053706825),(376,13134550210374361784393),(378,262470492295739760873408970758),(381,107598235323386772274356229),(382,69825498636373),(383,4021840607618468773892),(389,8449622214436684669076),(391,1144037465621446861),(393,954875284611965060),(394,616563056453364185377967079556),(395,56830784619348350871534151682574401540),(397,436896997912944672),(402,12027736546106405347334),(403,12027736550504854511622),(406,7969930302377963323527),(408,9408956488511255027847),(412,963883583378350214),(413,75264118773201901591314632),(414,1035945575462789254),(415,1035945575865442438),(417,31435207625812043975131144),(421,257515709381291302889053274120),(423,1121531561642467481),(425,131407143542948),(433,382851051994652701),(435,923326993851793540),(437,932334193106534532),(438,7932789082711437377590),(439,139654687866976),(440,986377388634980484),(441,65894242622850078675615876),(444,1117016417478811854),(445,1013427027905683604),(446,8449626720235536687237),(447,15385039463372227321873),(448,68916741666347340694356100),(452,14647097636781151133702),(454,130307430523052),(456,8523368653936024232071),(459,16711606398),(460,572010484828921909),(462,631424986976031819071848169606),(463,136903627546777),(465,9371941405372919562268),(468,1585336894332985417),(471,9371972920119111884869),(474,1031424932129742934),(475,8302025743848468717728),(477,2924897),(492,31435797944143150066507784),(498,1121527164602982526),(501,69218862422775455957721223),(502,1873554075674099785),(503,169880385658900),(510,15302664292),(513,945889561694751010234621943890),(517,8449626715836416032917),(518,31435871780660140451348487),(520,1031441425005715589),(522,1013428127954239645),(523,8265136754348713410696),(525,136903760986196),(537,193520556646417),(546,9408879935014238273736),(547,69824693289028),(548,945901042652916409753165086798),(549,9150274191577006022788),(550,1121531561441042585),(551,1126023616599310493),(552,1013430326977274009),(555,8301994212603360354457),(566,139648245465214),(568,8523368657784785150085),(569,1585320400316342304),(570,74659618924862195027583140),(571,1148538315999994054),(574,31435650338658765257310216),(575,74357461319984127709347974),(592,224307217989731),(594,15436906723),(598,69823915646403678127333508),(601,7969930299079092543621),(602,8523395679932774629508),(603,8523595831),(605,17614238560735380225243086713983975468),(609,8707894651364685815941),(612,7637857366808617689224),(613,13208422760010325221414),(614,257522661627167870579796131878),(615,69825498636343),(616,486444290798141513),(619,130857387475110),(620,4095636594410358423596),(621,1031423831812808851),(622,9076870067985174544455),(627,481942341511716905),(628,69823878770936528099729609),(629,8449568153646822473861),(631,1585336894333050960),(632,186922815889476),(633,616561847453757594453954560153),(634,1031441426146336915),(639,1711567976228495404),(640,75263823593770421912248452),(642,15385052987366054633508),(643,130307430383791),(647,1648378493358686254),(648,1648386740299874350),(655,1148555359436914863),(656,9371981930072179581093),(658,549468294953148457),(671,1945622115810689074),(675,77078282337941328869294242),(676,1130524467044843668),(677,819738703588761687),(681,3800421132487614677033),(688,14020011941960398577737),(689,53331213230097),(690,229263542886453),(691,103669226418631032005124134),(699,1720444883154198590),(700,314473646274736963220564008998),(702,940940827135368202111934808093),(704,968391031027835033),(705,127008962617545),(708,20737638508),(713,14093884496543492988990),(714,972895731307806868),(717,9150485837117039239253),(721,3099219652963989602310),(722,1121523315238051993),(723,1751958533056086060),(724,1144032513120829566),(725,16644030560),(726,1860020734655873062),(727,1823994134176776196),(728,7859141737247776252037),(729,136904231075936),(730,27984830484),(731,69823325301027326650556453),(732,229254952820777),(733,3547445),(734,5704687636),(736,188022797295635),(737,3252501),(738,175928370511889),(739,3318043),(740,2892061),(741,846779399838072838405339791364),(742,3547421),(744,7637681711578803675270),(746,3800421137435417001991),(748,3252519),(752,13023869716791220813832),(753,8781663611061588770958),(754,1531279404348096585),(755,3547433),(756,881482829618542753614930550825),(757,125908377215139),(758,1783483730447679532),(759,1819512527802261548),(760,1121514518205604009),(761,8043753304170949574789),(762,136901412503606),(763,3113051),(766,125907840344228),(767,2793594),(769,7674566190327542120583),(770,1121476580557750398),(771,130870057143776410199203876),(772,3547447),(773,80273342496875),(776,1144034165945630846),(778,3547457),(779,1040455773166575782),(780,1540287703248683081),(781,9371648620261259255829),(782,65288783476248604302254213),(783,3252551),(787,123155571048544),(788,3481929),(789,14352044305545041469484),(790,14942340130748496445506),(791,1031448024021803144),(792,119687567288493311217205314),(793,1026900988382969956),(794,99135754568056224505733137),(795,900800198816596040),(796,1035945575865442471),(798,4990064567660894311008860789604486),(800,463918596079820820),(801,15237506058024617959494),(803,67075914219588),(807,38387195238940657974698025),(809,2793580),(810,124830114095224165166227543),(811,1121489227089125521),(812,954843394345042004),(815,25503309946),(816,3514721),(817,936844940499099784),(819,1143994578694602878),(820,963850593599782998),(821,819735405523927094),(822,3416421),(823,3449189),(824,3481957),(825,1031448572972007557),(827,3383655),(829,118209916600488),(830,15503483006),(834,940940827135368200462667366429),(837,1121523315305160857),(839,136904701575352),(840,1860053722890649650),(841,1035908187637710950),(842,83572682702980),(843,1008886589873487968),(844,125909249663177),(845,810733705035423879),(846,9187478468785342161058),(848,3579091736498750930976),(849,15385052987364913618985),(853,4685909891718528180241),(854,572010484829167686),(857,53332622573600),(861,8449581680390435315848),(862,1035927981531652233),(864,1121527164602957921),(870,981897982155816976),(874,69521204585161854402232454),(877,127008962420909),(879,1121523315238314168),(880,68915560935102388437680265),(888,572008835561537591),(891,136354073264332),(894,1031448023216103557),(902,572013781216280617),(903,169880251416596),(904,100616253898804),(905,990910679572783251),(907,34088551882784),(908,136351724019844),(909,572013781216305193),(910,1121523315305259177),(913,1121514519010779269),(914,9187469457737461080260),(915,7969952822025367265413),(916,7895967656007152246870),(917,1121523315975774305),(918,238048428613685),(919,31434358890913976117501960),(921,2531455),(925,4501460464282242752585),(929,55528357437472),(933,15101247574),(934,1720550988039798831),(941,1387164214124494889),(944,175928370511901),(945,34088820334624),(953,14093884496543895789647),(956,484582529485472254924809638596553153560612),(957,136903493345433),(960,1387164214258737193),(961,136903694672025),(962,7859141737249454235781),(963,127007486189734),(964,123160135065756),(965,544758907138954726934582444164),(967,136349240836228),(969,67076719624272),(976,2150098843603716459575852614696964),(990,1031448572972146821),(996,8449599696438547423365),(1000,1071983718800367782),(1003,140202431127709),(1008,14094852773211485651023),(1010,102266460979345),(1012,12618036868861838114889),(1013,12618036870511105556559),(1014,1121523316177813670),(1015,1076487319165960318),(1016,210015244501054),(1017,188022797295701),(1019,51509735027119074845436918762754424836),(1020,40877614983828106289944744062851145801),(1021,69822679785510),(1022,3383639),(1023,3383607),(1024,3416445),(1025,59380138115104),(1026,3113059),(1027,107606942200102011332534308),(1028,188022797295667),(1029,257520848090832965900962103304),(1030,1130524467246309524),(1031,186922815889428),(1033,3383679),(1034,1108012517094449353),(1035,10268737622),(1036,7969952822025367224453),(1037,7969952822025367494789),(1038,14563311688),(1040,14563409992),(1041,8302025742199402438809),(1043,67077457559584),(1044,12986944728737727643665),(1045,101715093651496),(1047,65289669010055928265121957),(1048,1441205211233591313),(1050,3416405),(1051,125732122554547016065908743),(1052,98967322140813),(1053,30528955852337957577236509),(1054,3449173),(1055,210015244501047),(1056,567040921078029975302104744073),(1057,1387137825644060713),(1058,689132662241525788),(1059,1112492474403037332),(1062,1121523315104096440),(1063,262470492037476332793191841836),(1064,9408839381174900383916),(1065,67073766473764),(1066,14315123785353289572356),(1067,1121513417351659673),(1068,1720444884832075831),(1069,1071983720276615337),(1070,1031424932129742981),(1071,13134545706772720951337),(1072,3416373),(1073,9187383869000824160409),(1074,127008761110703),(1075,119307279974472),(1076,115457101795687044351639596),(1077,3579051200253008183313),(1078,3514709),(1080,27984830500),(1082,13208332683068834390054),(1083,1121531561642483893),(1085,127008962281581),(1086,136903559987286),(1087,1121513960731238432),(1088,3113087),(1090,88520954478620),(1091,9076816019291618295955),(1092,7969952819276588228756),(1093,3449175),(1094,136901614182454),(1096,16711352446),(1097,136901613240372),(1098,571987392601571360),(1099,67076719362077),(1100,7859249834636969451655),(1101,53331683049501),(1102,1724930340168548422),(1103,4990044759108665712519609887031433),(1104,972894631259349128),(1105,38387896201690914952200230),(1106,14905446627756126642193),(1107,3121495),(1108,85772108308513),(1110,67076719509536),(1111,169328482099236),(1112,1117018613951668377),(1113,9371756723147742289941),(1114,12618144956902162448454),(1115,13208364209366676987945),(1116,14905446623357811671084),(1117,66498779238544706290983045),(1118,9187509997278986576008),(1119,27985092676),(1120,7933059328929877647522),(1121,810733705035423876),(1122,65288783476258500376731781),(1123,89464348029142593159110694),(1125,1540287703248609331),(1126,107598124629397786098835497),(1127,125909249663172),(1128,1540282755446382662),(1129,279252317310844960),(1130,53332622893088),(1131,1148555905367113890),(1132,973052910991602402545413726274),(1133,27985092628),(1135,7859249834636835233937),(1136,2629754),(1137,69823149506592),(1138,175924880678944),(1139,140203236565127),(1140,972891882211803271),(1141,1121496924677243028),(1143,8412688192242479177875),(1145,65289853509024612403519621),(1146,486435492557381661),(1147,851279847053607069),(1149,1143996227424780340),(1150,4501473983878291365929),(1151,828761849185280148),(1153,9187469459386929709204),(1154,1148553160883396798),(1155,1396172513025105961),(1156,1121531561441304760),(1157,136900472979496),(1158,1031448573777313925),(1159,8523276320),(1161,140203236565190),(1162,69825498693664),(1163,69825498636320),(1165,210019539738718),(1166,4501491989477687967773),(1168,436893148481191968),(1169,25501999173),(1170,1040432681274720431),(1171,8523287574847604195462),(1172,1121531561441165465),(1173,1121531560635859097),(1175,67076719624221),(1176,1108012517093875847),(1177,7969952822025031950489),(1178,1022418282630906004),(1179,136903627710648),(1180,9371761233896813043838),(1181,107598382910852910686052425),(1182,62870636617056572025143429),(1183,74961075566961964667256977),(1184,8707894651362471116941),(1186,8523368653936024158343),(1187,16644841598),(1189,66497856797758229383905413),(1191,25502253107),(1192,1062975420436652196),(1195,74659139314011080502747269),(1196,210015244632126),(1197,125355601207437),(1199,108202698242201285109932073),(1200,8117540287063797440669),(1201,1396146124410396679),(1204,4624934147632914851794182187778205),(1206,3113019),(1208,1148547662855405744),(1210,905332389907144840),(1211,208915397386285),(1212,175930383753248),(1213,108312969494662),(1215,1148555359436914878),(1216,14610186140833836236816),(1217,67707889651730002742575252),(1218,932341890627543180),(1219,14906410421715883860000),(1220,131407143542980),(1221,981902380337037398),(1223,3539071),(1224,2809983),(1225,8523276336),(1226,9408947493957323702462),(1227,16644833407),(1228,136354073288905),(1229,68916741670855888258367620),(1231,15089819494550180372486),(1234,1616826354777866278),(1235,119688342092277903713206338),(1236,1720444883154165815),(1237,2150145887743171664255145149112326),(1238,1121517267924459668),(1241,972888033719361671),(1242,972891882211819653),(1244,968391031363379333),(1246,68916741666351189388239046),(1247,3800308532600855928864),(1248,972894630655205523),(1249,127007083225174),(1250,64382089111547529435299997),(1251,972891882211311687),(1252,871608923411475773052359835680),(1253,572012681570435113),(1254,567041827846181653771925487748),(1255,9372067502859924521014),(1256,54504960150234700186573878032471719942),(1258,7674638256168252850309),(1259,1121514519011033236),(1260,995412629462950021),(1261,140204444541154),(1262,194070111248466),(1263,436900846740586528),(1264,3137663),(1265,8523595838),(1266,53332622860320),(1267,17047412862),(1268,980480550969046753614878007362),(1270,7969822190145161560199),(1271,8818584102663085113501),(1273,9371905340287721914396),(1274,62870636653085369849487496),(1275,125909249466541),(1277,8080646798916378140820),(1279,4685936918815998386249),(1280,129757876101316),(1282,6457112614906776092808),(1283,450660955346235410771977764998),(1284,1121527164602982497),(1286,57128128270896396512624776),(1287,1531279404348022804),(1288,169328482099220),(1289,990910679573217413),(1290,8449581673792559939720),(1291,65289853418943272866545817),(1292,136902688039065),(1293,59376849362961),(1294,8117540287063193264261),(1296,1148544913740783817),(1298,8449626707038980866180),(1300,31435650307130816536387592),(1301,8449559153044570308740),(1302,8449581680390569533588),(1304,9187325324955051303060),(1305,972894631594926228),(1307,34088551858208),(1309,131407009300644),(1311,1121518367436087431),(1313,972891332455989384),(1314,69520023849408354581545094),(1316,99135754568063921825587268),(1317,127008962543780),(1321,9076838540037124964520),(1323,124833028351989302738477094),(1325,140203236565158),(1326,990909029500002437),(1328,9408654726442077364369),(1330,1121523314298650777),(1332,140203236311206),(1335,1108016365720846471),(1336,119860593524888),(1341,981897982156128310),(1344,107598235323386772274618404),(1345,972888033585143944),(1346,950360688592978068),(1347,1031442526463664276),(1348,1720444884026662999),(1350,129757741858853),(1353,208927879241764),(1355,1540278906820042759),(1359,810733705034899477),(1360,1040457421158785193),(1362,815235105438089244),(1368,2031799),(1369,69825297309781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752651,get4 s2752651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2443858a9f03d1 0x9560a4812883d3 0x2440f488f51239 0x41c120856f0dca) (w 0x107c15f811904aa 0xbc0ef8181086e 0x140c0ad81631072 0x292c51288cf09ee)) (q (w 0x276c00685571402 0x3609584a310ca 0x10941f483cf0f69 0x220435286e9107a) (w 0xbb42cf87cd0f52 0x128c4ed812b001a 0x4662cf86e8801b 0x4c051800d0f06))) (q (q (w 0x34052885a801b 0x15c4429400d8146 0x17e433888068027 0x1daa051c5fb10da) (w 0x3d433540a58302 0x2962cf80a48257 0x56e1e78469053d 0x12c314861f13a1)) (q (w 0xd0c322846b134e 0x139439d83e9053e 0x56e0ad857105e6 0x6063b4839f0db9) (w 0x2440b480a30491 0x139429e83cf0302 0xbcc2b886470eda 0x17d4006876d0ece)))) (q (q (q (w 0x62410e88c68303 0x1abc3f0840310d2 0x11a42dc85df0c9a 0x29426385f50ae2) (w 0x7a6006876d09ca 0x7a43b4867b0539 0x7a60c081ab048e 0x90636e889302a9)) (q (w 0x6020f4c18103d2 0x4c2fa41818482 0x1db40b481e90a7a 0x1da2009c181001a) (w 0xf3c0558113084a 0x17941f8806b0296 0x1a94219883d0d7e 0x15c445f85870cba))) (q (q (w 0x17d4226876705e6 0x2942ab86dd111a 0x4c39c800d0eda 0x74428b82088027) (w 0x1bea0c0c0d90192 0x82606281e9925e 0x9061dc83c114f5 0x4c4238803b0255)) (q (w 0x1da421084790482 0x4c2095c0130eca 0x294c30b8241037a 0x104c2b6854d07c2) (w 0x1da4210832f0256 0x4ae00987650aae 0x1ab453d83010ecd 0xd841af83190656))))) (q (q (q (q (w 0x1a9c3f084488263 0x18fc43687fd1026 0x11a42b883cf07d2 0x6f401e820e84ab) (w 0x29ec28a8787074a 0x9543b389090602 0x155c263835705da 0x904098800d0eda)) (q (w 0x1d9409585990eee 0x9c2107c0a50026 0xf341ef810f1152 0x11a438a83fb1112) (w 0x9410482e684ab 0x1ab453d876704aa 0xc6401f832b06a2 0x15c438a8131041e))) (q (q (w 0x4ac2cc877708d2 0x4c3b28241014a 0x1d9421c86dc807f 0xe9c4ee84ee8413) (w 0xf3c3568319137a 0x83e23487650ece 0x6841af852709ad 0x334199828f00ba)) (q (w 0x1c4c18a837101b2 0x1c54006845501ae 0x1d942ab890906d2 0x83c12ac1e907ba) (w 0x11a4104803f06d2 0x342cc87770ae2 0xfe09580a50026 0xfc23082550149)))) (q (q (q (w 0x16643bb8571085a 0x14c212ac0130eca 0x6ec0d3829f8a0e 0x4c401e81bd062b) (w 0x121412085150f0e 0x16643bb830f04aa 0x342ab8909085a 0x4c3b280a5090e)) (q (w 0x4c601f812b0802 0x342cc84e90909 0x90410480a5090e 0x4ac20080130eca) (w 0x82201fc131007e 0x83c3bb41bd8026 0xfc1b481bd0b32 0x34009812b0262))) (q (q (w 0x68c5444013814a 0x1b6437586e702d2 0x2764509403f850a 0x145419a84d68257) (w 0x8ec49289c48263 0x153440a89d88347 0x4a06bc0d7143a 0x3f400941bd81d2)) (q (w 0x83e0de86e70413 0x90600980e90db1 0x83c0098655059d 0xdc2e54255814a) (w 0x1d6c12882f70a7a 0x179c2dd86a31116 0x139435a86af0d62 0xb34246403782d2)))))) (q (q (q (q (q (w 0x8142ee865b118e 0x6240d286950032 0x100426380a109ae 0xabc07984e5023a) (w 0xdc54485090fe2 0x34009877b0dd6 0x24bc12a824107ce 0x29410784690ae2)) (q (w 0xe4c47e84d88033 0x3e42b586950256 0x1b042a6849d0032 0x2a2406182b30a12) (w 0x139407980370fe2 0xf9c3bd86eb0da6 0x24bc009800d098e 0x15c4052820f08d2))) (q (q (w 0x81200cc2550482 0x161c2de869f016e 0x131c08e8019033e 0x15c410784690026) (w 0x3a43714019814a 0x10f200cc0190026 0x3c05284870346 0x155c009827f0ada)) (q (w 0x3c49786d2801f 0x15c400c8091037a 0x294107840108d2 0x24bc23486e6801f) (w 0x1c0a00cc571014a 0x27c06f866901aa 0x245c38140378156 0x1c4449288f71152)))) (q (q (q (w 0x28611d824704ba 0x67c05080f9006d 0x1b7c4268a650032 0x3c00980a504fe) (w 0x1b9c43387828033 0x28623487f2806f 0x161c34f87fd006e 0x2941048571033e)) (q (w 0xde00783410026 0x3fc4e188c103b9 0x1dec0528401065e 0x4c2ab89090506) (w 0x1534395803e8187 0x10b4052800d07f6 0x1ccc12880ab0186 0x242414186d90b6e))) (q (q (w 0xdc3bd8557001e 0x3600c80910026 0x3418380f30d29 0x4c01b877b01f2) (w 0x6f437a400d801e 0x1bd2006c599001a 0x24e40e5400f8872 0x10cc368822d00d6)) (q (w 0x1f542f288350cba 0x1cd4243843d050e 0x3c3d283cf07ce 0x4e1b782890f82) (w 0x6645f8565075d 0x2a5c00185d70401 0x2dc00c86010c9a 0x99417085bd015e))))) (q (q (q (q (w 0x8cc3d281ab079e 0x131c00780130122 0x1bd2007c7c1001a 0xf92007c00f0d16) (w 0xa2c37a40139312 0xf9201bc68f0033 0xbb41d780a90fde 0x17fc1e7803f87d2)) (q (w 0x18fa052c43f0ae6 0x2a63e083cf03f6 0x249c26b89ef1461 0x101c13683190312) (w 0x1cd413285870a6e 0x32c073800d0f82 0x2a4233857d0e16 0x18243fe865d0d4e))) (q (q (w 0x18fc41a886d0c2a 0x3c13282e10c92 0x2943e683cf001a 0xdc37a84370872) (w 0xbb400940a58f82 0x2942f283e90faa 0xf3c37a84390f4a 0x32009c0370f82)) (q (w 0x2443e083ef1422 0xc4c51240378026 0x210c30385ec814b 0x179405182350c92) (w 0x28e11984e502d2 0x1a44468857313d1 0xf3c13282e10ffa 0x2a431f803e8153)))) (q (q (q (w 0x12841ba83690c62 0xe24051899f098e 0xb8401b8233031a 0x4c04882650f4a) (w 0x1f041e7800f0e8e 0x29201fc00d0fc6 0xf9401f863d000a 0xe2405187d50946)) (q (w 0xb842ab87a5031a 0x1d1c1e783e70fc6 0x2441198265001e 0x1f0401b800d0026) (w 0x29c0f982bc807f 0x128c1f28523028a 0x28e00682650aae 0x21c4300864d062d))) (q (q (w 0x2bc0068233098e 0x1f540b48341016e 0x2ac459803f0146 0xf9c3e086f5006e) (w 0x4c048800f0e8e 0xd4c1f2400f86de 0x2a8401488bc8027 0x3a01bc4a3095a)) (q (w 0x113437a400f93ce 0x155c00787b3007f 0x994236828e8147 0xd3c37a4007800e) (w 0x242421680a3000e 0x3400787b30aae 0x18c02b8666800f 0x8cc0b4824c814b))))))) (q (q (q (q (q (q (w 0x10b419989b2814f 0x2a0a054c00f0f66 0x1cd40548297060e 0x1c00787b3085a) (w 0xffc06d828e8153 0x226c3e640c394ba 0x1c2c24c80df874e 0xcac14b80c313b2)) (q (w 0x1cd41b0835d0666 0x6363a386d10442 0xee430880df0745 0x1b44110819f8932) (w 0xccc1af83010e8e 0x2a40c68307052e 0x9942ab89090146 0x10b439a8007001a))) (q (q (w 0xa3a0d1c00f0f66 0x1c2c1fc80cd01b2 0xee430880df07ba 0xc043a386d10442) (w 0xc1c14b833306be 0x242405180a9031a 0x1c00682650aae 0x3c3d9842d0e6a)) (q (w 0xba2054c59f0346 0x1c94061854d1262 0x155c484800d04ca 0xe0c0cf40c3885a) (w 0x1ecc39a83550186 0x2943688221001e 0x28c3a380070152 0x199c03386f4814b)))) (q (q (q (w 0x1ecc21683570666 0x29400380a9001e 0x199c02d86f4814b 0x3c3d980a5060e) (w 0x23ea003c0a9000e 0x214a052c00f048e 0x13940b480a70a66 0x3411980070f4a)) (q (w 0x29c00987d4814f 0x3c03c80a50122 0x28c3a340a58156 0x29617680a50147) (w 0x213c1ba87ef0531 0x9941708557043a 0x1f52053c00d0fc6 0x1d6c0c483190fda))) (q (q (w 0x1ff4430826d080e 0xb64306860f0ffe 0x4dc15a82b1014e 0x1c3d2831b146e) (w 0x2832053c00d0466 0xb43088129011e 0x11b408588bb061a 0x5040a1870b0da2)) (q (w 0x2440aa80a70276 0xfe41ee854d079a 0x1f0405186f50862 0x1ecc05287cd135a) (w 0x2a141fc40a3801e 0x18b2053c4310516 0x29c37a40a986ea 0x1e43d980a50146))))) (q (q (q (q (w 0x242051c59f001e 0x1e400940198032 0x20144664013801e 0x17e42dd86710d52) (w 0x1f5400c82330eb6 0x2962f78a368033 0x4c00c803f0e8d 0x1e9400685570ada)) (q (w 0x28c1f982ed000e 0x16a2009c00f0f66 0x4c4eb86f501a2 0x180a00cc00f0f66) (w 0x149c31e889f071e 0xf7436085150fde 0x155c1fd83ff0a9a 0xa9c368814b04ca))) (q (q (w 0x2443a385b90c1e 0x1ecc34581550516 0x1f5400c859f0f9a 0x1c00980791496) (w 0xfe37a800d001e 0x119c23182190ef1 0x22441d885312da 0x1aa401f80cd0e16)) (q (w 0x17e42dd865d0ce2 0x8cc0b482490b72 0x13940aa828b0122 0x1f3437a868b0e8e) (w 0x3413282e10b3e 0x1f5400387a50f66 0x3c03c80131496 0x1bd2003c0190f82)))) (q (q (q (w 0x3c3d980070862 0x266a007c599000f 0xac43b140138256 0x28e18f8408807f) (w 0x15c449781810da5 0x129c2cc800708d2 0x1ba414e86e70dae 0x29e372868f0852)) (q (w 0x128c50481791475 0x10a437480a70dd6 0x1a053c6e50d1e 0x29c04885990732) (w 0x1a3c37384290dd2 0x29e372800d053a 0x342cc84cf000d 0x1c4c22d8a708187))) (q (q (w 0x4ac25a869508f2 0x62436980fb0262 0x15c415b87fb112e 0x106c1ed85990032) (w 0x1b5c00680c30dce 0xa3414480910dca 0x135428488588033 0x99c34f81891026)) (q (w 0x46206fc5711102 0x1e9a00cc28d0032 0x64053844d0b4a 0x1714362410b8aae) (w 0x62435a86570c2a 0x167c3d487fb1352 0x1134006810b056e 0x42e2ab8019014e)))))) (q (q (q (q (q (w 0x9b2095c1890ff5 0x3a0aac2330c12 0x145c097410b8216 0x211438080c903a2) (w 0x1c2b88469125e 0x106c20080190b32 0x1ea438e881d0682 0x42c04886e5055a)) (q (w 0x57c37282870aae 0x24438e881d0682 0x113405340c98216 0x6600c85570192) (w 0xf3c119872d0a7d 0x22ba053c2b70ae2 0x29c25584a90b12 0x128c06f40a78ae2))) (q (q (w 0xe405387c30193 0x343e385570466 0x1f0a01cc599000e 0x91441082870422) (w 0x15c401c80910e3a 0x1ed41e78599000e 0xf9c2ab859f0dd2 0x1a01cc15f0032)) (q (w 0x30c01c40a781be 0x4be17e800e8217 0x50c0c0c90f001d 0x4ac003418d801a) (w 0x1b1c00685990cae 0x205a095c091031a 0x1ac11681cb02ee 0xecc456418d851a)))) (q (q (q (w 0x15c40c686c70286 0x219c0958599000e 0x42e34580390216 0xe408580c30dcd) (w 0x24d42cc80a68073 0x342ab84b902c6 0x1c1d482ba814f 0x29c27c84fb0b32)) (q (w 0x283c29e85390156 0x20f4337866107d2 0x1aa435286a70c12 0xa24006826505c2) (w 0xdc37582f30dde 0x642f886e307ce 0xe7c38e841f0dd2 0x220400740198072))) (q (q (w 0x74c35440198032 0x24400780379102 0x162a00cc00d0032 0xe640088bf0582) (w 0xadc00340a78c1e 0x1642085c599001a 0x8dc357846f09b2 0x86406f80391566)) (q (w 0x128c05382d1043a 0x42c2ab84c70f86 0x1c2b880190e7e 0x10943da800d0b32) (w 0x84408c84310f52 0x10c43da87a9079e 0x15c408c84251042 0x263a01cc599000e))))) (q (q (q (q (w 0xd3c04880a7835a 0x42c08c85570072 0x1c00680190e7e 0x27ea01cc59f0b32) (w 0x30c01c40df87ba 0x52c02941198dce 0x1b4294809c80a7 0x155c2518a090c7a)) (q (w 0xe400c800d04ca 0x4ac09787aa8257 0x464029814b0072 0x63615b80a6825f) (w 0x16641a780070122 0x6400685570e82 0x14c097812b0862 0x2502029c1190296))) (q (q (w 0x155c21c834f0a46 0x14a404d412b8946 0x4ac31e89310116 0x9942ab84a31412) (w 0x52c01c8019001a 0x1c1c0a081808117 0x34029808b019e 0x18f2029c1190072)) (q (w 0x34132855701ce 0x282425181190032 0x24c44a2408b8072 0x11fc07082e6819f) (w 0x155c0458439019e 0x57c00c800d04ca 0x12ca045c4a30232 0x1431e84390612)))) (q (q (q (w 0x155c2518a090116 0xe400c800d04ca 0x28c4048408b8232 0x1b2c355800e819f) (w 0x64029808b0e82 0x1a3a029c039001a 0x1eac04884310516 0x1c15b82fd014e)) (q (w 0x6400687410b32 0x2822045c1190072 0x14c04580390a4e 0x18f4002881680a7) (w 0x9942ab828b14ca 0x128c00680190232 0xe402987b71412 0x276c0c680068117))) (q (q (w 0x128c0458091001a 0x64029873d0f6e 0x1cf4053800e80a7 0x1b02045c00d0032) (w 0x3413285570c7a 0x852095c0390032 0x145c112808d0426 0x28c44ad8a0711ee)) (q (w 0x4ac2a789350dc2 0x52c38180cb01ce 0x9cc2b886c7112e 0x29942cc841b000e) (w 0x22c048828b069e 0x57c13285570216 0x14c25381190072 0x30c00680190e7a)))))))) (q (q (q (q (q (q (q (w 0xae426c40538072 0xf4c0ed408b92f2 0x56c025804d064e 0x22c244834d068a) (w 0x1fc42c8859302ce 0x139413282e10ae2 0x3c357862505e6 0x1bbc085800d098e)) (q (w 0x10041cf80190db2 0xbcc45f803900a6 0x13607a86948097 0x10841978391136a) (w 0x1adc02586e30792 0x1b6408580391062 0x12e00c8053073e 0x25dc26c818b04dd))) (q (q (w 0x131c2b885910b26 0x6436c810b001a 0x25b430688130ffe 0x14c1cf860f1002) (w 0x12c007808b8072 0xefc02083148097 0x37c53885150262 0x1b4c35b80d91466)) (q (w 0x15c404588971062 0x16642b683db000e 0x1b64025841b0dca 0x641328557073e) (w 0x14c2008039001a 0x1b62020c4a70216 0x14c053804b81d6 0x6408580410122)))) (q (q (q (w 0x1e2cc8007001a 0x8cc05380c90e81 0x642ab839f0122 0x1c0858053001a) (w 0x14244f08590801b 0x15c400686eb1412 0x3c003810b0072 0x2341658138800f)) (q (w 0x49c04182c8801b 0x2c1b9400f801a 0xe63f289848033 0x225a00cc0110031) (w 0x40a020c2b70ae2 0x13dc54640538486 0x242041c82711a6 0x20bc2fe408b8512))) (q (q (w 0xe02046c3c10606 0x7240bb81970c72 0x1c4144800710c6 0x30e158862a814f) (w 0x242064c7e513a9 0x3344444103942e 0x4661e2809c8217 0x242093c5f703f9)) (q (w 0x159445f40d981b2 0x4be2ea83888257 0x242065c0cb0121 0x8fc0484131869e) (w 0x56e4f282708273 0x3a439c84cf1215 0x12e02586d90e7a 0x60627c83b11005))))) (q (q (q (q (w 0x2420cbc2a50121 0xa2c048417382e6 0x68e12d8090833f 0x2420d2c25f0121) (w 0x9fc04841ad84ba 0x34e0698090837b 0x2420e9c2610121 0x91c06e41db84c6)) (q (w 0x35606a809081bb 0x24205fc0bf0121 0x36c04840c7818e 0x77612b809081b7) (w 0x2420bbc1770121 0x8f404841f38476 0x7f6151809083f7 0x2420bcc1790121))) (q (q (w 0x60c048417f82fe 0x80612382908307 0x41a0c2c2470309 0x22f40484107848e) (w 0x82647b8090840b 0x242107c8eb0121 0x160404842139266 0x89647f8090842b)) (q (w 0x24211dc8c50121 0x1e2c048423d926a 0x9064b48090847f 0x242121c8ef0121) (w 0x271404842459036 0x93617180908493 0x24204cc0990121 0x208c0484017802e)))) (q (q (q (w 0x95e3c2809084ab 0x24212dc2471455 0x136c048425d9372 0x986530809084bf) (w 0x242131c8570121 0x9f404842738c3a 0x9fe42e809084fb 0x242143c8510121)) (q (w 0xb240484289954a 0xa3e42380908517 0x242088c1110121 0x22c4048429188ea) (w 0xa663de8090852f 0x242151c4c30121 0x91c51242a58822 0xace12388c2855b))) (q (q (w 0x24215cc39f0121 0x91c09441e183c2 0xaee4e080908253 0x24205ac2470169) (w 0x91c0b042bd93ee 0xb06123869a82c3 0x242164c4eb0121 0x91c42042cd88a2)) (q (w 0xb461da8090859f 0x242171c8770121 0x91c4e642f78b62 0xc0622b8090848f) (w 0x242181c6db0121 0x2584048400f801e 0x2460538090861f 0x29e3d880070f59)))))) (q (q (q (q (q (w 0xa52189c4a30ce5 0x7f40e942958c1e 0x10ac154431583f6 0x3c00682088553) (w 0xc5e29a892e801f 0xf6c20e8a130565 0x9742cf878e8567 0x27e04f82b301f6)) (q (w 0x57c1fb80ef05c9 0xf6c20e8a5d0182 0x27c1e384148567 0xf6c20e83f90566) (w 0xd6401d85d0813f 0x20641b542b387ea 0x1cc419483db0566 0x3d404f841d01f6))) (q (q (w 0x167c1bc859f078e 0x14ec4af409f813e 0x692134c67704d2 0x2ac0d242b38a8a) (w 0xc7e27285048637 0x1b9a193c90f0ed1 0x1cf438d876901d2 0x1ee400387be8653)) (q (w 0x7442f43298652 0xadc2bc401d8366 0x1ca410241b3831e 0x195c363420584be) (w 0x1fec04181890286 0xadc3a587b50466 0x1efc10287bf0ae2 0x5e408281a48107)))) (q (q (q (w 0x15042a7856d006e 0x20e3df828d0106 0x8b40e58177102d 0x197421986c700d6) (w 0x4c443382f3117e 0xa3422687a7006e 0x4163df874b0f6a 0x205c07381771489)) (q (w 0x1efc0038265051a 0xbcc1d9886a840b 0x1c403587970d8e 0x20c3db87b5040a) (w 0x50c47142058e96 0x97e10b822d0d8e 0x2ac035814b0225 0x197421982050d8e))) (q (q (w 0x2443cb82f3117e 0x41412f856907ce 0xa3415b80830f6e 0x2463a587b50f7e) (w 0x2443d38257102d 0x1edc0828545051a 0x20e01b87bf0106 0x266a048c5990f7d)) (q (w 0x30c42a410587be 0x81604887c08187 0x58c12740838106 0x20c0748768849f) (w 0x1efc09d887e8107 0x81212bc0e90ed2 0xc6a102c0830652 0xe44c5425f82c6))))) (q (q (q (q (w 0x116c09282f700ea 0x240c08989ed03fa 0x1e9c20d810301be 0x67c12b80830e42) (w 0x213a01cc0cb0f7e 0x14f411b821d05de 0x99c2bb87730362 0x204c41e818f056e)) (q (w 0x1a7c35287690bce 0x22040fc80e90d52 0x69406781630412 0x67c3bf87210f76) (w 0x32c041873d09c6 0x1c3dc82050ae2 0x1d63a587b50f7e 0x8c40f9870d0ed1))) (q (q (w 0xe404887c100ea 0x20c39e8341040a 0xe63df80070f72 0x1da40c7889510f9) (w 0x1cf4102823103e6 0x1efc00387b90106 0x1ed401c87030282 0x97c54040758e96)) (q (w 0x8ec13e40cf941e 0x19bc06787a70836 0x127c44086a5107a 0x8140cf82570f6e) (w 0x1ee4041873d09c6 0x81416887bf000e 0xc9c04887c100ea 0x1c0c0a080910f82)))) (q (q (q (w 0xe63a587b50072 0x1e5c4338099102d 0x8140cf82570072 0x32c08940398f7e) (w 0x20e0fa809c80eb 0x17ac087842f0d75 0xe0c22e409189ea 0xe141cd8018819f)) (q (w 0x10bc18284bd06ba 0x17ac08783dd0a9a 0xab2048c09109ea 0xb9c175835d00e2) (w 0xc1410984f50bd6 0x24621780910e4e 0x24402d804306b9 0x12f2021c305085e))) (q (q (w 0x40e18280918a56 0x25440df856d0de5 0x40c2a080430a56 0xf74516802500e6) (w 0xe0c1e383c908ba 0x10c182835d06ae 0x941678a2c80e7 0x2852034c30500d2)) (q (w 0x2a1c1828025005e 0xbc28086f2805f 0xbe54380430bd6 0x15b4290808d0309) (w 0x9c37985fd0b32 0x117406785fd06c2 0xcbc0178443081e 0x1cc0218305013e))))))) (q (q (q (q (q (q (w 0x23602186f2805f 0x1c19f859f0f11 0xbe039802f011a 0x17434c862f08b9) (w 0x58451682470a9a 0xc1401780050582 0xdf406e402f8086 0xfdc1ff854d07be)) (q (w 0xbe0218305005e 0x1a6402e8a430021 0x15341ee825b05d2 0x17ac1fb87c90e26) (w 0xfaa02ec02f060a 0x6412d82e90772 0x1ce18285eb07be 0x27e00883b90659))) (q (q (w 0xb9c175809106ad 0x17ac0398a2d018a 0x17422d8455013e 0x17ca039c305005e) (w 0x17422a807300d2 0xdaa017c305005e 0x153400c809f0532 0x3644448a2d01be)) (q (w 0xc1401782bb0bd6 0xfdc1e3845c80bb 0xb9c1b382e906ae 0xc1401782bb0bd6) (w 0xf04474405d80ba 0x15341224069813e 0x1a402e40738532 0x1760178073060a)))) (q (q (q (w 0x15b429581dd0989 0xdc44748541011a 0x28b415d85eb00e6 0xc14017805d07ba) (w 0x1741b888e90122 0x17ac01782bb00e6 0xf7400c402f860a 0x15044ca401987be)) (q (w 0x200a034c48300bb 0xd0440e407389ee 0x14c2017c02f07ce 0x5fc0e9408d8a36) (w 0x98403e89848123 0x3162cf8744813f 0x31439f804b0e89 0x3162ad82e28097))) (q (q (w 0x21c2067c395024d 0x20042c588bf0962 0x96012859481bb 0x24ea081c04f0e5d) (w 0x4fc401410f89be 0x49e0e5804a824b 0x69209fc1790095 0x1e3a05fc0bf0272)) (q (w 0xa2a077c0e501de 0x586331826113ea 0xd2a02cc0590095 0x10c3b24179831e) (w 0x334154417f8eda 0x71e0e3804a837f 0x1bca0e5c0070f95 0x22a437441dd800e))))) (q (q (q (q (w 0x7f609e86ce83f3 0x9e2102c1430dd1 0xafc1048027140a 0x8940d681a500fa) (w 0x1bcc14486950ab6 0x3cc08f81f302be 0x4ec10286b701f2 0x167c37941ad81d2)) (q (w 0x6b60d680e90427 0x3a40d6821303f1 0x6b40de8ab0835b 0x7e60af82e4835b) (w 0xcea102c2050d6d 0x240644231800e 0x64e0c9840c8193 0x3a11bc5710e99))) (q (q (w 0x2404f400f828e 0x27e146804a8013 0x12a113c2270095 0x5d402542298452) (w 0x5ce0b9804a82eb 0x12a11dc2830095 0x88c025422d845a 0x1ae035804a8447)) (q (w 0x12a037c06f0095 0x194025407180e2 0x186030804a80cb 0x12a02ac0550095) (w 0xa04025417782ee 0x6660cc804a848f 0x12a0cdc19b0095 0x5ec02541a18342)))) (q (q (q (w 0x22e045804a82f7 0x12a0e1c1c30095 0x72402541c18382 0x12e0e2804a8393) (w 0x61a0d3c1ab034d 0x6ac0c241878356 0x6ae0d58200830b 0x6120e2c13f0981)) (q (w 0x61625e84c103e2 0x25d20f8c09f0ad9 0x1c41ae406f80de 0x83610681a68403) (w 0x44c09380ab049d 0x1b34116806b0296 0x220435386610866 0xae417e8668849f))) (q (q (w 0x18dc2cc8667049e 0x27c1b582e70402 0xba41b384f30cb2 0x1a5c0af837103f2) (w 0x1812100c78f0b3e 0x18dc127c31d0d5a 0x80421284390cd2 0x167c34b84f30cb2)) (q (w 0xd9c174869303f2 0x1e3c003815f06e2 0x18dc12786588403 0x10e421886690d2e) (w 0x1c3498425086e 0x8d44d5424f8f1e 0x8dc1e78837101e 0x19a447e85bb107a)))))) (q (q (q (q (q (w 0x1aa4352860f0d5e 0xdb40b484e1093e 0x1c6c31988810b72 0xbac30582db030a) (w 0x166433385710402 0xd9c27986590d26 0x57c1b881f905d2 0x6163c7859f000e)) (q (w 0xae433584cf0cd1 0x1a5c3338185018a 0x93c3c7859f0b32 0x19f417384d2830b) (w 0x7e633382eb0a26 0x7e2100c1850d29 0x2720fcc6670aba 0x89e03f822700c2))) (q (q (w 0x49a08cc22d0231 0x1a9c54942298452 0x8d6324886d0b76 0x80211bc07106bd) (w 0x2e00a80110016 0x4607380e10401 0x135a00ac55503e1 0x49a0d0c3330342)) (q (w 0x22c2b641f1845a 0x95e1888594849f 0x12fa10ac3110429 0x80212dc1270a5a) (w 0x1c8c10740ff81fe 0x8ec2b6425f81b6 0x96014802484cf 0x16c03380e30d2d)))) (q (q (q (w 0x5448787cc8053 0x189a00ac7830ed6 0x16e04f892912ae 0x5602d813b0029) (w 0x16e09f82910ad9 0x15b42aa81b90f99 0x16c3e187a9013e 0x1ea41e78799013e)) (q (w 0x194089405b802a 0x22140738627017a 0xf3c02d83630e0a 0x1e0c3b580150f52) (w 0xb7c0e34015813e 0x189c0bd805b824e 0xb543e180e901ce 0x27c00387c5021a))) (q (q (w 0x5421887a90f32 0xcc074805a802b 0x1c20080050daa 0x5421c8071013e) (w 0x17a415940158c4e 0xbb418480310cda 0x9bc36a897b0c02 0xadc31380e701c2)) (q (w 0x156c3e6876b031e 0x1f14200892b0aaa 0xc621c8015000e 0x8842cc89930f99) (w 0xa4036876b0d92 0x67a014c0150062 0xa143b5818f0ff6 0x1c3e280150052))))) (q (q (q (q (w 0x38c10040298b66 0x232c2a9403181da 0x1dac0c782b70ace 0xc7400a84e301d2) (w 0x1c3e280290f32 0x154a00ac5990f9a 0x543e540298466 0xabc02e84dc802b)) (q (w 0x18603081f08067 0x2f62ad842d04cd 0xf3c0b4870f04a1 0x3b628981a081c7) (w 0xf40ef8173024d 0x66c163403d8332 0xf601e81c2821b 0x8020d0c3bd0015))) (q (q (w 0x16602c81b980ca 0x4420f8c0150f69 0x214005425182e6 0x9f60d686dc84f3) (w 0x88c01e81b9024d 0x2fc0658111062a 0x2a01ec13f1056 0x9441454111811e)) (q (w 0x5cc11441b99056 0x20ac0a8807482e7 0x70203ac43500e2 0x16a0e0c27703d6) (w 0x1ba2022c1c7008a 0x38402c41c783e2 0x6920f5c11300b3 0x43420581df03f6)))) (q (q (q (w 0x57c2518303027e 0x88c0cd81c88453 0x77c02981f88337 0x160c189810d1442) (w 0x16342518303027e 0xa6a029c0ed0aba 0x252c0e940ed88c2 0x65c04840d581aa)) (q (w 0x436099851e8123 0x3e23d811b001d 0x46e0f282ff0b15 0x4ce40084ff117d) (w 0x22fc2c5802105fd 0x832010c80111b6 0x210a0cbca5b11ce 0x17c13c41c98466))) (q (q (w 0x119c41440098012 0x83609f804a83f3 0x2282068c0d10309 0x44404d418580e2) (w 0x8b404dc147010a 0xefc005411180d6 0x8b4042809b04a3 0x8ec12386f28137)) (q (w 0x26e0a3809a8477 0xe9c1d981110d9d 0x7fe0ff84d88223 0x2a123c9f30de9) (w 0x1bda13bc45b08aa 0x57c0ef4279930a 0xa060af88d683bf 0x922104c15f0411))))))))) (q (q (q (q (q (q (q (q (w 0x57c130424982be 0xa0e0af828a84c3 0x1a72142c15f0585 0x57c2a3428982be) (w 0xa360af87e48517 0x6fa11fc15f047d 0x57c0b041bf82be 0xf60af803c82c3)) (q (w 0x7020dcc15f0371 0x57c02941c182be 0x3e0af800e80a7 0x2d20afc0eb0de5) (w 0xdc4a340b58466 0x26640ae42a98f96 0x4ca0aeca6908ee 0x1f4a0b2c87102ca))) (q (q (w 0x1dd2156c0dd0256 0x108c0ae42b381d2 0x3a43b3415d865e 0x70c35e81268577) (w 0xafe07e86dc8387 0x213a160c6f5006e 0x166416042c388ca 0x6343b7415f82be)) (q (w 0x57e075815e8583 0xb1e1e4822d127d 0x202a167c89d0b1d 0x1f9a168c31d09c6) (w 0xb560af87bf099e 0xaca060c0c101a1 0xb42068c6f305aa 0x112a159c04f0766)))) (q (q (q (w 0x105c13b42d180be 0x8ac042827885ab 0x1bcc06682c50252 0xaca094c48705aa) (w 0x2c4061422b8286 0x16d4438837f05a6 0x19742ba884f0c2a 0x22b410f821b0cca)) (q (w 0x1f7c3c6889b0866 0x119c23187750282 0x1e8c1d9815f0f7e 0x30e04081188163) (w 0x5d41d3807303ed 0x8a039c22700fe 0x17240904023877e 0x24c1d380770926))) (q (q (w 0x1de08a813513aa 0x165c293893d0095 0x77c0d482a10a8a 0x15ec4bf8077001a) (w 0x1cc14280230dee 0x52c08f80050186 0x3613d822d00d6 0x118405886cf020e)) (q (w 0x50408f80d10de6 0x57c3df814111aa 0x22b429284ba8097 0xabc15a897f0ade) (w 0x154c38b803f0fb6 0x1e8c06887df0f1a 0x8cc0a0815f0f7e 0x1dd4230846308ce))))) (q (q (q (q (w 0x2354025815f0f7e 0x3a40a0815f0f7e 0xc5c138404b8de6 0x17c13d40738282) (w 0x16f405580778226 0xb4c45282d880ff 0xf5c30c80008127 0x2844457801f0176)) (q (w 0x183c3ff87fd10c2 0x170c2ec80930c1a 0x119c23186310c5a 0x16d40b888708003) (w 0x197427c84fd0c12 0x7e23988030cca 0x168a04dc06b0135 0x284445785c10146))) (q (q (w 0x199432d85bb0ffa 0x26c36780010922 0xf9c3eb8111003e 0x34437987df0f1a) (w 0x1efc02587090f46 0x18c4246400182be 0x197454b84730712 0xf3c2de82ad0c9a)) (q (w 0x1f7c3c680010f62 0x60af87bf0f46 0x183c43081c90149 0x9ea00fc233130e) (w 0x1bdc1df808f0212 0x158c367862d06ea 0x1e8c3c6846308ce 0x1c24000801f0fae)))) (q (q (q (w 0x1bcc025877501a2 0x23543ef815f0f7e 0x1b3a00fc15f0f7e 0x16f42b180ab00ee) (w 0x6ac00f87b10876 0x1e8c37981450002 0x57c0258709090e 0x176c0ca40018eea)) (q (w 0x16bc135826d0c32 0x2bc300864d152e 0xf3c2de80b7055a 0x1e3404d87d70f62) (w 0x1efc3d180d10de6 0x8cc0af804b0e12 0x40a186cf0eea 0x17c03e8128803f))) (q (q (w 0x50c367813b0de6 0x1bcc13d804b0e12 0x10ec03f404b8002 0x7c0d5804b0f62) (w 0x409d81430d9e 0x3a4243815f0de6 0x5a411a40018de6 0x15d444b401f8bca)) (q (w 0x12e316884f0bde 0x183c0f285ef0e2d 0x8cc0c0862d0126 0x1b3a03bc46708c6) (w 0x1f7c3c68077001a 0x1f4c0af87750f7e 0x10bc0c28259005e 0x3606880010de6)))))) (q (q (q (q (q (w 0x92c09080ad022d 0x162c35485bb0b9a 0x17bc27c807b0b8e 0x1ee15a82330096) (w 0x1f60f2821f0529 0x9ea03dc23300f6 0xf2404b88df005a 0x1dd203fc6cf045a)) (q (w 0xc6409140938e2e 0x26642c382370d3e 0x1efc21f857307aa 0x4379842f02be) (w 0x5b405687f6812f 0x18242dd85b50fb6 0x15ec332865d12fe 0xe4c1d586f7091e))) (q (q (w 0x1f7c3c6809700f6 0xbc3e9823301a2 0x1bcc000842f030a 0x1f43ba82b1055e) (w 0x24c03f87750466 0x61412c8107001a 0x421780d100e2 0x44a006c7090de6)) (q (w 0x52c03dc0e70182 0x20ec11086cf00da 0x8cc384800d0356 0x1f4c379842f0eea) (w 0xd82006c001005e 0x266413d8067060e 0x10bc068800d0fae 0x54a006c6f30002)))) (q (q (q (w 0x1f5c37b827b060e 0x50436787090216 0x1bcc217800d0286 0x13c2006c00101a2) (w 0x7343528377107a 0xb6424982b1019e 0x118c307865d05a6 0x37408d406788ce)) (q (w 0x16f405b8801117e 0x1974033848c80fb 0xd043ef878d00fa 0x1ec43ba82330002) (w 0x1fe0af87bf001a 0xc92049c0e1058d 0x267c3108407120e 0x1e34233809312c6))) (q (q (w 0x1bcc05a85bd079e 0x180403f81430d9e 0x343d8807d0c9a 0x41a087750466) (w 0x19343f9815f0f7e 0x8cc00687b100fa 0xd040af87bf0eea 0xc1c46f40018002)) (q (w 0x2ac4000400d8792 0x1fe032827a8003 0xaa2049c51d0fa1 0x14c2000c7750002) (w 0x3a400040978cbe 0xc740bc40018de6 0x4f448740a389c6 0x2b64708274814b))))) (q (q (q (q (w 0x1ac04f843100f5 0x1ecc37a86d10296 0x2c650c86f480f7 0x99a05ac0390dcd) (w 0x5140f540bb8ab6 0x30e07c82008183 0x33e066809f0181 0x47c37a82470181)) (q (w 0x34604f89290aaa 0x1dda070c17f0db9 0x4bc32040f98176 0x2ea083c3cf0466) (w 0xd1a05dc6dd087a 0x18c417a8051075a 0x1fa43f5843308c6 0xf3c312864d0cba))) (q (q (w 0x4ca001c0030b7e 0x1a1c00180dd03ca 0x8cc2ea899f0712 0xe05b80af079e) (w 0x9b434181650c01 0x6bc119818f020e 0x1f4300826c80a3 0x1dba03ec233031e)) (q (w 0x1bb401b80af81d2 0x2de15d86e4806f 0x41e3778a190ee1 0x4263d2802f0fa9) (w 0xf2447989b30401 0x142c19082ce822b 0x1664000411788de 0x46e2cf80008233)))) (q (q (q (w 0x1dba08ac3190229 0x1f743d6877b0732 0x57c05a80070dda 0x33406041218002) (w 0x57c1cc80b4819b 0x1bec21880ce8247 0x11a403981230dba 0x57c05a831d0002)) (q (w 0x13dc03b81d4819f 0x1c2c2a0812500e6 0x34449481430766 0x1e403d8431013e) (w 0x33c37a87770fc6 0x484000831d023a 0x1022067c15f016a 0x3464c88469063a))) (q (q (w 0x4067877b0dea 0x33e0af80b50242 0x33c3d98123016d 0x33606686fa819f) (w 0x1932090c9cf0de9 0x272c29e88b50b72 0x2d2091c15f016a 0x1bb4068c15f01a2)) (q (w 0xb02092c001000e 0x494067800701d2 0x2da068c0d10002 0x49600387ad0c9e) (w 0x400380290fb9 0x33c068815f016a 0x406887b30242 0x802014c0010b32))))))) (q (q (q (q (q (q (w 0x119c10140cf820a 0x50c03b40d188c6 0x1ec3f181090242 0xa4000811d08d2) (w 0x1baa03bc15f016a 0x1b72017c6e3005e 0x1bd203dc6e3017a 0x4160af80b50732)) (q (w 0x49c022852f046d 0x12dc03c87a500e2 0x1c1328105013e 0xa440e80770002) (w 0x1dec49780cc808b 0x48403d8571013e 0x440e8077008a 0x133c05b40458052))) (q (q (w 0x57c05a80450f66 0x1f72022c0010b32 0x1de0008007031a 0x78c33a85df0039) (w 0x13843c081550b72 0x63c38d810902d2 0x454091401d80ee 0x183c07982a70d6e)) (q (w 0x1bd401786dd0b72 0x1dec070402f8dc6 0x11a440489ca80ef 0x1934090815f016a) (w 0x7401780770b72 0x114014881d0002 0x1eca00ec0010b32 0x1c3d680b70e36)))) (q (q (q (w 0x11400e85990002 0x167c0e3401d8002 0x57c000801d0053 0xc7400185bc803b) (w 0x400387dd0fc6 0x57c05a82fd023a 0xe0008599003a 0x400380510fb9)) (q (w 0x57c05a82fd023a 0x400e80030b32 0x166401b87dc8007 0xc2017c001000e) (w 0xbb427b84c502f6 0x1ddc40088bf0b16 0x2d4017831d0d5a 0xfb4001801d02be))) (q (q (w 0xc7435683cf0faa 0xc05d80b5005e 0x741f384870682 0x42cc800102be) (w 0x13e433c82028063 0x134445f846308ce 0x1ab401882f3045e 0xf3c08e802f063a)) (q (w 0xbe00e815f016a 0x4ac3ee864d0141 0x400387cf0b32 0x57c05a83cf003e) (w 0x1dda00fc01d005e 0x1ab400186f501d2 0x2d400e801f063a 0x57c014811902be))))) (q (q (q (q (w 0xbb427840038002 0x814352806f107a 0x1ab448b88810632 0x7400186e3038e) (w 0x42cf815f016a 0x101200fc0011122 0xbe234812b0c9a 0x7437a86eb079e)) (q (w 0x71c2cc815f016a 0xc60af80010236 0x18c424681570915 0x194c27840378c76) (w 0xda022c2f909f2 0x197441b87eb0712 0xf3c02280dd0c9a 0x1bbc07184e102d2))) (q (q (w 0x2d400e8003003e 0x1c376803102be 0x57c014811d0002 0xbc3d2401f8002) (w 0x2d400183cf0f36 0x19a017c01d02be 0x277c3ea80f90256 0x1c4089813b122e)) (q (w 0xf3c08e802f0872 0x7c000809f0006 0x57c05a85bd0156 0x133c083402f803a) (w 0x4017879f0fc6 0xbe0af80b50006 0x1e94018c0b10eed 0x42cc802e80a3)))) (q (q (q (w 0x1f7450c82c0805f 0xc00080070f3a 0x229c2024067803e 0x402884691102) (w 0x57c05a8003079e 0xc033807d003a 0x42cc801d005e 0x57c05a801f002a)) (q (w 0x1f7426780ae805f 0x2d400f8015000e 0x2602028c00102be 0x1e4c2de81430712) (w 0x11a408b89170646 0xf3c08e85710d5a 0x7c00a80450006 0x57c05a801d005e))) (q (q (w 0x2ac060861a80df 0xc3d284390b7a 0x7400f8001013e 0xda028c05100de) (w 0x1fac41b838909ce 0x193432e806709c2 0x1440b480dd0b7a 0x11400183cf023a)) (q (w 0x74017801f002a 0x42cc815f016a 0xf0c0d040018236 0xeb449183448007) (w 0x288428e8068803b 0x64227800a803f 0x109c1bd83b7101a 0x26a00cc14908b2)))))) (q (q (q (q (q (w 0xa8c13d402f8fae 0x66402a820c806f 0x93a022c0010446 0x3dc07f40518002) (w 0x10642ac805080ab 0x1a606d825680cf 0x401e82bd0555 0x8f40ed81a503f6)) (q (w 0x409f80d31056 0x168203bc6f300df 0x3ba03ec58d090e 0x26e01c8001042a) (w 0x126a04fc54314dd 0x10ac0a88459033a 0x243c04781fc8143 0x674073833d0bc6))) (q (q (w 0x6cc28480a10e12 0xef420085710fb6 0x28600082cd0016 0x1f2412a809f047d) (w 0x4251842b08b2 0x286c0b1887a813f 0x2ae09e8221036e 0x1b3c011852d006d)) (q (w 0x1c240a680ab006f 0x128c28a8303013e 0x10c3d182b70142 0x34c18582cd0016) (w 0x403e80150856 0x53405280368143 0x1454181809f0e12 0x28427187db0946)))) (q (q (q (w 0x34c18582cd0016 0x1e8c03e80150856 0x1dc04d80010086 0x2400840158de6) (w 0x43eb814504c2 0x15bc1458096806f 0x1574289839b073a 0x111448988e7032e)) (q (w 0x28a03bc0010606 0x1f61d9804f0442 0x183404bc7ff04d1 0x22b204fc18f0ec2) (w 0x1444299868911b2 0xb8433b864312be 0xc740ec84e304ca 0x239400e884e8143))) (q (q (w 0x284306869f0c46 0x119c04f82b50562 0x1c240a0807303b2 0xc7403e86cf006e) (w 0x1f7c13282e109c6 0x60c486401d8fce 0x1f6c251827b0002 0x10040f887a3003a)) (q (w 0x1f9c04d859d0086 0x22e200ac01500de 0x10e137826b0316 0x69200ac0150de5) (w 0x1a2037c139018e 0x403740698002 0x5414b877480df 0x13200ac6f30002))))) (q (q (q (q (w 0x1363f88461147e 0x1ad404dc60904dd 0x1bb415b818f009a 0x1c14e82b91126) (w 0x5403380690002 0x166415c86f4809b 0x2d402680678002 0x13600a83e70836)) (q (w 0xa2034c2b70de1 0x13400a8401099e 0x1bd403c82628053 0x400a83e70b32) (w 0x14ec29e84cc809b 0x27e18e818f0aa6 0x295a014c0290099 0xa94105404d8ffe))) (q (q (w 0x400a86dd1126 0x3cc06140298052 0x540de81f30592 0x1bca00ac0010052) (w 0x16a014c0011056 0x1aa2032c20100ca 0x10ca04dc2b70136 0x28602782210bc2)) (q (w 0xb4c30685370b59 0x802051c141112e 0x3ac3df40a581ea 0x39c03240ab8de6) (w 0x4fc05f805300cb 0x8a403240538002 0xa405f80530522 0x133c3f386f3027e)))) (q (q (q (w 0x405580150eea 0xaf42a7809080a7 0xa6413d40918002 0x176000828500ba) (w 0x1acc32e821d0041 0xb72044c1410112 0xf3c40783e90166 0x1854353857c815f)) (q (w 0x124c057864910da 0x82057c141026e 0x199432e861511ca 0x5040448467015e) (w 0x17f40c1827a8043 0xa0c28c805d04b2 0x8438480cb0122 0x1ec43ef84a70682))) (q (q (w 0x9ea010c001002a 0x32c130800f0012 0x1da004c001028a 0x10cc3ed865d1002) (w 0x1dd426787e700fa 0x8a02ec7a30802 0x239c0d3820706ca 0x41818a5b088a)) (q (w 0x1de271809e8047 0x52c00480230fb6 0x843d1805d0d9e 0x1f9c37982e100a6) (w 0x2ac2008775099e 0x40a381608043 0x4fc038825a8047 0x150402840538002)))))))) (q (q (q (q (q (q (w 0x4045843900a6 0x14c2a586f480a7 0x22c49b8599016a 0x42029c0010042) (w 0x10e409885410532 0x19a02ec0010042 0x1c376818f04a6 0x2d4267889080cf)) (q (w 0x14c02e86dd00ce 0x1cc38040538042 0x49418e8469007a 0x5405387950f66) (w 0x42cc82b90072 0x4fc05f8064807b 0x40108007033e 0x133c3ee87a500ee))) (q (q (w 0xe402980070b32 0x17600080210572 0x1dbc3b289ff0eed 0xe42cc803d00ba) (w 0x8402980070572 0x11405240398002 0x1adc11680610386 0x220435386610866)) (q (w 0xbf405a813f0116 0x5401080070dca 0x63c129403d8002 0x1c37686dd007a) (w 0xe402986e30042 0x8601080391122 0x53c4f682730401 0x80201cc0010196)))) (q (q (q (w 0x1ec201ec05700c6 0x8400a87a90b3e 0x11600081a2802b 0x74a029c0010349) (w 0x406c40578002 0x18e00080c680bb 0x4e2033c00101b5 0x40b740898002)) (q (w 0x27e00081f28123 0x224a052c00103f5 0x410440af8002 0x2ce000820e8163) (w 0x90205dc0010449 0x412140c18002 0x31e00082448187 0x932066c0010491))) (q (q (w 0x404c40d98002 0x5e00080168133 0x98206dc00104b9 0x405c40dd8002) (w 0x38600082628173 0x9fa071c00104e5 0x414340ef8002 0x3de000828e81e7)) (q (w 0x78207cc0010571 0x406241058002 0x41e0008300818b 0xb32084c001061d) (w 0x40cf41158002 0x32e00080ca822f 0x22a069c00101a5 0x409f408b8002))))) (q (q (q (q (w 0x46e000882a8233 0x6b2090c00102ed 0x405f41238002 0x1d60008074817f) (w 0x5ca092c0010371 0x40e241278002 0x4ae000825e8253 0x352097c00104f9)) (q (w 0x400740d58002 0x3e10986e88003 0x46408d80bf00c9 0x196010800f098e) (w 0x840e380f90f95 0x46637e8010817f 0x4642cf80770f45 0x63c04b4077816a))) (q (q (w 0x2fc0758076812f 0x3e010800f00ca 0x1f12032c0990021 0x1de00780210396) (w 0xf3c09482ed088d 0x167c2ce87e70946 0x1a240ac81d68133 0x2564237850f03fe)) (q (w 0x87434f88130fe2 0x2644c988810432 0x2d41e784a7056e 0x16743f3801501d6) (w 0x1dc2cf800f0fb6 0x540ee86ec802b 0x167c3ba400f801e 0x3e010800f0ed6)))) (q (q (q (w 0x15e429b89a50995 0x8607e800e802b 0x1bcc00780ef0e31 0x26601080b480ef) (w 0x48c2cf8917038d 0x26400780770042 0x1dc1cb800e8043 0x19c100400f8042)) (q (w 0x484029402180c6 0x1e84451406380ce 0x25b40b5853d07a6 0x20d4400831f07d2) (w 0xbcc15b883f0d5e 0xeec23940678ae2 0x484030407785e2 0x10cc35b80fb0402))) (q (q (w 0xbcc45f80f50cba 0x3e420d86eb0dc6 0x22c2ac856d0842 0x18605a8997001e) (w 0x265c3da80f90dd1 0x1e24118406180c2 0x1744cd40998512 0x2fe00783db0832)) (q (w 0x5e4cb811f002d 0x2fc39180e10dc5 0x1b7200bc997002e 0x45c077c6d30082) (w 0x265c06d8055053a 0x1043b24055802e 0x1bfc371804181e2 0x1ada00bc01700aa)))))) (q (q (q (q (q (w 0xadc0c782050206 0x1bb436e841709c2 0x265c00381170dd6 0xb414e800f00c2) (w 0x275c009812b004a 0xf6c02e8109017e 0x5c1a089970832 0x4ac07f4013801e)) (q (w 0x106406180eb01de 0xd04009800f132e 0x271c04b4013802e 0x1a7c07a803d0792) (w 0x13844878587040a 0x1bac3768571056e 0x1840038117015e 0x15b400789970842))) (q (q (w 0x5e4cb84210ab2 0x1d92012c2b7137d 0x8840a1802501e2 0x1bfa012c0390d86) (w 0x45c07280250082 0x5c3ce86e3084a 0x5e4cb8061000e 0x25b403384f90585)) (q (w 0x26c2b881670ac2 0x142c28682f30dde 0x1bac270818f002a 0x1bb408e800f056e) (w 0x1843728997000e 0x4c00b80eb057e 0x1ba407c89968027 0x1f4a009c0b50026)))) (q (q (q (w 0xee40464015801e 0x266c1118277071a 0x17406681090176 0x4a00bc00f00c6) (w 0x151400b4025899e 0x22c21689090a86 0x41200bc0bd03d2 0x24a407085430242)) (q (w 0x246a016c00f0116 0x27c2ad87f913c2 0x1bac37686dd00f6 0x3c045800708d2) (w 0xf400b802c807b 0x265c009857108d2 0x5140324017804a 0x1b7437d802d8872))) (q (q (w 0x1060918914807b 0xf62b8892f007a 0x1db43b7822f0ec9 0x11a401e8041001e) (w 0x22c01ec0b7000e 0x265c01280170026 0x1dd40918916802f 0x61a020c013099e)) (q (w 0x3dc49440558176 0x31c0c34061822e 0x384030854303da 0x34c08b842d1252) (w 0x31436e8061801e 0x4c2348069085a 0x1afa033c041002e 0x1d943b780390456))))) (q (q (q (w 0x10c406180c503d2 0x245201cc00f000e 0x940578039025e 0x5c009846900ce) (w 0xf200bc5710082 0x10400b84cf015e 0x36401040178026 0x4c20081c6804b)) (q (w 0x3c1fe8013802e 0x46c0a681ea802f 0xe606980130856 0x6fa00cc05d0031) (w 0x3ac109403d8236 0x7aa020c013016a 0x19e0a6842b01a6 0x19201cc0390de5))) (q (w 0x179437987a31042 0x53444086a5107a 0x1bcc08d8013090e 0x10401c87b1079e) (w 0x39802e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1148538312040022161),(1,15101280465),(3,2040039),(4,1148554254958665873),(5,14631420108),(6,959377231817351301),(7,229),(8,1253508),(9,1835135),(10,2031716),(11,1040484),(12,123709353959581),(14,41210388401425706850928720753027637289),(15,1148544912465666238),(16,14295408774),(17,1148532264726044808),(18,1121513417955795093),(20,16644513832),(22,1121506820483162265),(23,9408798830634432864296),(24,1144051208039678006),(25,631423777755140872549398274111),(27,1148535013505179793),(28,16644038696),(30,1013427024684064808),(31,3959873568),(32,1040470),(33,122112945239818895620407337),(34,103366442500260),(37,17614238560734473457059868201753870365),(38,15237506058024617697318),(40,136905708208168),(41,101167016476820),(42,68915560921584441387679785),(43,103366039732372),(44,10268778536),(45,69520023849405603923410984),(46,14295474325),(48,1121513418693746729),(49,959367887646138408),(51,1013427026496004136),(53,84122371432488),(55,117110337732755),(56,110511187370024),(57,436900846740488221),(58,1013420427614298152),(59,31435797993689342836023328),(60,139649050722388),(62,31133418915280304348667921),(63,136349710622760),(65,71637267464309880411791496),(66,7563957791726800871560),(68,1466515),(69,16711622696),(72,1315075283132653572),(73,1148544912465666214),(74,932333093527847048),(76,75263897412273017076646044),(79,1499315),(80,3837359656630367862801),(81,436883252406698013),(82,1532083),(83,14227914836),(84,14942785995908504469570),(85,2031702),(86,67072960995345),(88,12685000861),(89,136901479923860),(90,1753174),(92,126112335646474244),(96,564567156693471051244406833309),(100,7674683292164526555269),(101,10537345173),(103,68916741670850387210453124),(104,59485508650031222471748629415198269506),(105,14295441557),(106,8117414167029421940869),(107,74357461274956379047829637),(109,118211795820677),(110,140199612096657),(111,986407079945412756),(112,136903493189785),(113,7969822190145161535621),(118,1148553160883134559),(121,1148539963522310316),(124,16711868569),(128,3726679198787596525600),(131,1013427027905683609),(133,7969952819276588228761),(134,631424986422656504711611580556),(135,13134568225872584286281),(136,614084151735684356859524358184),(138,123709756711065),(139,16711622809),(142,67),(144,11074052136),(145,1499169),(146,1148513573028438056),(147,101166680703016),(155,53332421566496),(173,436900846740488224),(174,9408956497307482267801),(190,279253416688271392),(195,1026915284114505769),(201,31435871780660140451487751),(205,1040432680737505320),(211,819750800901324841),(215,3800484190580992712745),(221,833265998501306502),(224,57733181584621353059811368),(231,1769972931565568044),(235,1860040527677186103),(239,12483674284),(243,27986010197),(250,15906668685),(252,12986944724889436946449),(256,9798992004),(257,59485508650031222213458178638443257922),(264,549494685581328457),(284,170427993604115),(285,12416639016),(296,119860794851473),(314,175924612145169),(315,121510330744989),(317,16644251780),(320,140204578291884),(322,17114325164),(326,12483698833),(329,14056905430107952029764),(333,1148553160883421371),(335,8781677114163687981231),(339,175928370339857),(360,1116976830026489993),(368,1491011),(381,107598235323386772274356229),(408,9408956488511255027847),(412,963883583378350214),(444,1117016417478811854),(471,9371972920119111884869),(492,31435797944143150066507784),(537,193520556646417),(574,31435650338658765257310216),(594,15436906723),(612,7637857366808617689224),(619,130857387475110),(632,186922815889476),(648,1648386740299874350),(655,1148555359436914863),(676,1130524467044843668),(689,53331213230097),(702,940940827135368202111934808093),(717,9150485837117039239253),(723,1751958533056086060),(725,16644030560),(727,1823994134176776196),(754,1531279404348096585),(759,1819512527802261548),(772,3547447),(778,3547457),(788,3481929),(790,14942340130748496445506),(794,99135754568056224505733137),(816,3514721),(817,936844940499099784),(822,3416421),(824,3481957),(827,3383655),(834,940940827135368200462667366429),(848,3579091736498750930976),(857,53332622573600),(929,55528357437472),(1003,140202431127709),(1023,3383607),(1024,3416445),(1025,59380138115104),(1031,186922815889428),(1033,3383679),(1034,1108012517094449353),(1038,14563311688),(1050,3416405),(1063,262470492037476332793191841836),(1068,1720444884832075831),(1078,3514709),(1082,13208332683068834390054),(1088,3113087),(1091,9076816019291618295955),(1100,7859249834636969451655),(1115,13208364209366676987945),(1119,27985092676),(1130,53332622893088),(1154,1148553160883396798),(1168,436893148481191968),(1191,25502253107),(1206,3113019),(1208,1148547662855405744),(1215,1148555359436914878),(1217,67707889651730002742575252),(1219,14906410421715883860000),(1225,8523276336),(1228,136354073288905),(1252,871608923411475773052359835680),(1258,7674638256168252850309),(1265,8523595838),(1293,59376849362961),(1300,31435650307130816536387592),(1316,99135754568063921825587268),(1344,107598235323386772274618404),(1368,2031799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x35402b81ef030d 0x15e007805d025a 0x85c367806d0991 0x2c3848993015a) (w 0x4542b881070032 0x275200cc013029a 0x88406786cf011e 0xde44c980e7042e)) (q (w 0xc4f184610936 0x34c08a814d0032 0xadc01c80130856 0x14c2001c00f0de6) (w 0x1e8c036809d03ea 0x3c1e586f3029a 0x204c42c85090422 0x85c110869f0d9e))) (q (q (w 0x1ec41e789931102 0x15c400987750006 0x3a40208039002e 0x154402b40038de6) (w 0x15402940178182 0x167c0014019801e 0x1fc08940038026 0x169c2e780908027)) (q (w 0xa604580288073 0xfe44c18089110d 0x1ec2010c0210402 0x1bcc01e80750b36) (w 0x106090805a807b 0x1bcc01480e704f6 0x119c190807280a7 0x1c4263805280ab)))) (q (q (q (w 0x118407940538de6 0x44436781430d42 0x49416581d1005e 0x18c00187e70fae) (w 0xa437987a304f6 0x121c0a280130876 0x1e8c18e80290802 0x1bcc06580ab00a6)) (q (w 0x4c01e87ca8027 0x15f2009c0ab002a 0x19fc30a88010cc2 0x1dc10186810cf2) (w 0x1cc0a0805508c6 0xc18e84df093e 0x1bcc0148066805f 0x4c384802f0f96))) (q (q (w 0x5405580530f46 0x13ec01c401385c2 0x2a0408781910036 0x18a433888750692) (w 0x18fc322867703ae 0x1ec41e782f307d2 0x1e8c26f831d0026 0x2ac00a849f00a6)) (q (w 0xa4a009c7750fbe 0x13e4401858b06ee 0x4e55880128037 0x77c052806304f5) (w 0xa402c819b024e 0xe600987db0de6 0xc6432e81e706b5 0x11844cc815b091a))))) (q (q (q (q (w 0x1c244bf89050282 0x49c0928281050a 0xa42ae80710336 0x2ac01c80a70de6) (w 0x1f9c00987db0a26 0x38c13d403d8006 0x197421986cf0296 0x1e8c21d85e5106a)) (q (w 0x100437980290fa6 0xe405383cf090e 0xf400780ab0026 0x702009c0030b56) (w 0x1bc02282010076 0x382014c23b013e 0xe600183e700f2 0x1e941d984df07b1))) (q (q (w 0x11c03580710da2 0xee00780030faa 0xec00880e70081 0x3e405a80390f66) (w 0x1f74045859f0f9a 0xc37a8013000e 0xf621c80508077 0xee00985990075)) (q (w 0x156c3d2803d0de9 0x166400180130076 0xa4012403d8026 0x1ecc03c80630166) (w 0x4c01d809f0116 0x9600985990006 0x1f04014c0f90de9 0x197433c848d01a2)))) (q (q (q (w 0xec0918101117e 0x941a083af0f22 0x1f5400980070fba 0x16640078003007a) (w 0x167c00940258026 0x166400180250f9a 0xc3f340138026 0xee03087e6804b)) (q (w 0xc37a87a50f66 0x16643d8403d8026 0x5ac02485ae8083 0x18240d881b50472) (w 0x22dc02686810bba 0x17bc0e786890a22 0x5f401f82b50e86 0x8843ef818f09c2))) (q (q (w 0xfe0a180030026 0xe4c01f80370d9d 0x1e8c06f810b0016 0x5402e811d103a) (w 0x6ec14f403f8082 0x153c44c8019034e 0x35c40a80930656 0x157428989990016)) (q (w 0x1e8c3ed80df0216 0x10402e803f103a 0x663798013001e 0xcc406d84a50041) (w 0x1efc0ae83db0abe 0xf4020881d0f46 0x42010c6f3001e 0x62c051400d801a)))))) (q (q (q (q (q (w 0x213a01fc013056a 0x25b42c3857303f2 0x286c400866109f2 0x9d4110860f0c26) (w 0x11600981410e86 0xfc022800d0d9d 0x4743ef87a30e12 0xf402087cb002a)) (q (w 0xf400c86f30042 0xf42cc87750f96 0xf42cc86f301d2 0x1bd401d87a4801b) (w 0x3200ac0130006 0x1bca006c0150b3a 0x1043d940158b32 0x36001800d0033))) (q (q (w 0x374011808504a1 0xe43f34021828e 0xd201cc0030dea 0x135a01ac30d0102) (w 0x15ec28f803b834e 0x144c19c800b08f6 0x32201ec013000a 0xefc241808f0536)) (q (w 0x4402f8035007a 0xd6289855d01a6 0xf41e286630075 0x4c00285130672) (w 0x44013802b012a 0x3c00b4005806a 0x152408640118026 0x4418680870162)))) (q (q (q (w 0x1741a082770016 0x62401940118fae 0x13c050847d1242 0x15740a182210766) (w 0x9ec00884830026 0x139403e87db0a26 0x1f2c3e98775016a 0x5142cc80eb0d9e)) (q (w 0x540078013006e 0x1b3c0a580048023 0x2d400e85630fb6 0x166407587cb0eea) (w 0x1600180130682 0x2d200bc4810131 0x1c3768017005e 0x1bac37486d30de6))) (q (q (w 0x341a08011000a 0x16007811d0072 0xe400280e90029 0x140018018800b) (w 0x142cf87e6800b 0x16002859d0006 0x8a006c2a70025 0x2e2008c06d0792)) (q (w 0x19b411c880f05f6 0x183430787ff106a 0x127c0c78193001a 0x360028013079e) (w 0x241400f80a90015 0x2e2ae82af0bde 0x183431687ff0085 0x2c49082d70762))))) (q (q (q (q (w 0x144c46a846308ce 0x50c3a1800d0fb6 0x47c00886cf0442 0x1bcc3c687d30fbe) (w 0x12a006c00f0026 0x1d0c01f80550036 0x560098141026e 0x3c1e4808312e1)) (q (w 0xa3407686b2802f 0x144c00bc017042e 0x52c00a87db0aba 0xfc02286cf00da) (w 0x1f7c00687090282 0x3c37987d30f1a 0x1dd43e580ab0f46 0xa9c367400d804a))) (q (q (w 0x9aa00cc0130022 0x118c233894f0016 0x1984278848d095e 0x184c3ff88351002) (w 0x1d0c00c860d0c1e 0x1f7c00886cf0286 0x13843ed85130f1a 0x3c00980050fa6)) (q (w 0x1b40a580168017 0x50401f80450d9e 0x1574289800b0e12 0x1bcc00684e10fb6) (w 0x1e8c3e9878d0fbe 0x943ba87cb0156 0x28a2005c00f0026 0x82006c013009e)))) (q (q (q (w 0x6065800105a2 0x436781430019 0x1f4c27282f301ea 0x3c00280250de6) (w 0xf4410840018026 0x261c4e4862d0ae6 0x22fc30786250cba 0x438481410202)) (q (w 0xbcc3ba878d0fbe 0x4c00287d309ca 0x2c3e587bf001e 0x1c2400486f28003) (w 0x292431a86cf0d0a 0x1854314865d0d4e 0x1924322883510da 0xbcc272800109e2))) (q (q (w 0x1f2c3e9878d0016 0x3c0028013004a 0x6012859d1562 0x2600080030051) (w 0x2600485990001 0x1bd438581170059 0x13843c887e3002a 0x1f743ea81af0f4a)) (q (w 0x243e08001000e 0x3c00280130006 0x1f340d787a50062 0x1c3ea87dd0f82) (w 0x4c00280010012 0x42cc800f0006 0xc2cf80008007 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h30 h32 h44 h46 h58 h59 h62 h64 h75 h79 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752651 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),Z2170,Z3574⟩,⟨Z286,Z1428,(R u79 Z2427 79),Z3792⟩,⟨(R u75 Z593 75),Z1749,(R u120 Z2791 120),Z3950⟩,⟨Z928,(R u101 Z1932 101),(R Z3155 u126 126),Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1199 32),Z2257,Z3651⟩,⟨(R u65 Z440 65),Z1496,Z2511,Z3874⟩,⟨(R (R Z695 u30 30) u46 46),Z1782,Z2858,Z3998⟩,⟨Z972,(R u101 Z1997 101),(R u128 (R (R Z3313 u96 96) u126 126) 128),Z4109⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u121 Z1274 121),(R Z2299 u46 46),Z3708⟩,⟨Z489,Z1592,(R (R Z2591 u116 116) u122 122),Z3905⟩,⟨(R u32 Z793 32),Z1818,(R u121 Z2936 121),Z4026⟩,⟨Z1036,(R u120 Z2049 120),Z3412,Z4132⟩⟩,⟨⟨Z179,(R Z1339 u122 122),Z2382,Z3762⟩,⟨(R u79 (R u75 Z539 75) 79),(R u37 (R u1 Z1677 1) 37),Z2651,(R Z3927 u12 12)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1870 u116 116),(R u121 Z3038 121),Z4051⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),Z3510,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3579⟩,⟨(R Z298 u69 69),Z1435,Z2444,Z3820⟩,⟨(R u75 Z598 75),Z1754,Z2806,(R Z3958 u60 60)⟩,⟨Z936,(R u101 Z1937 101),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62),Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1221 120),Z2261,Z3656⟩,⟨(R u65 Z450 65),(R (R Z1549 u96 96) u126 126),Z2542,Z3879⟩,⟨Z719,Z1796,(R u128 (R u120 Z2894 120) 128),Z4004⟩,⟨Z988,Z2016,Z3320,Z4115⟩⟩,⟨⟨Z147,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2316 101),Z3715⟩,⟨Z496,(R u79 Z1598 79),(R Z2615 u59 59),Z3909⟩,⟨(R u79 Z807 79),(R Z1842 u44 44),(R u121 Z2940 121),Z4034⟩,⟨(R Z1040 u116 116),(R u120 Z2056 120),Z3452,Z4136⟩⟩,⟨⟨Z183,(R (R Z1363 u28 28) u59 59),Z2388,Z3773⟩,⟨(R u79 (R u75 Z544 75) 79),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3931 u12 12)⟩,⟨Z898,(R u101 Z1891 101),(R u128 Z3084 128),Z4055⟩,⟨(R u85 Z1103 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3517,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R u75 Z2214 75),Z3616⟩,⟨Z353,(R Z1442 u96 96),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨Z606,Z1758,(R Z2830 u56 56),Z3984⟩,⟨Z954,(R u101 Z1941 101),(R (R Z3233 u59 59) u64 64),Z4101⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2265,Z3665⟩,⟨Z476,(R u32 Z1554 32),Z2560,Z3883⟩,⟨(R u79 (R u75 Z755 75) 79),Z1800,(R u120 (R Z2908 u116 116) 120),(R Z4012 u60 60)⟩,⟨(R Z1011 u28 28),Z2026,Z3327,(R Z4121 u60 60)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2356,Z3721⟩,⟨Z500,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2639,Z3917⟩,⟨Z816,Z1848,(R u121 Z2944 121),Z4039⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3491,Z4143⟩⟩,⟨⟨Z187,Z1369,(R u79 Z2412 79),Z3780⟩,⟨(R u75 Z548 75),Z1724,(R u101 (R u85 Z2742 85) 101),(R Z3935 u12 12)⟩,⟨Z906,(R u101 Z1898 101),(R u62 (R u57 Z3106 57) 62),Z4059⟩,⟨(R u85 Z1109 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3525,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1187 32),Z2252,Z3632⟩,⟨Z403,(R u85 Z1484 85),(R u128 Z2475 128),Z3861⟩,⟨(R u79 Z647 79),Z1765,(R u120 Z2841 120),Z3992⟩,⟨Z968,(R u37 Z1970 37),(R u128 (R u120 Z3295 120) 128),Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1251 57),Z2269,Z3689⟩,⟨(R Z480 u12 12),(R u32 Z1562 32),(R Z2566 u58 58),Z3896⟩,⟨(R u79 Z774 79),Z1813,(R u57 Z2926 57),Z4018⟩,⟨Z1018,(R u120 Z2043 120),Z3337,Z4126⟩⟩,⟨⟨Z175,Z1331,Z2368,Z3756⟩,⟨Z504,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2644 u116 116),(R Z3922 u12 12)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1866,(R u121 Z3028 121),Z4043⟩,⟨(R u85 Z1066 85),(R u57 Z2083 57),Z3501,Z4149⟩⟩,⟨⟨Z258,Z1389,(R u79 Z2421 79),Z3786⟩,⟨(R u79 (R u75 Z555 75) 79),Z1729,(R u62 Z2770 62),Z3944⟩,⟨Z924,(R u37 Z1908 37),(R u57 Z3124 57),Z4080⟩,⟨Z1129,(R Z2166 u122 122),Z3568,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨Z287,Z1429,(R u79 Z2428 79),Z3813⟩,⟨(R u75 Z594 75),Z1750,(R u120 Z2792 120),Z3951⟩,⟨Z929,(R u101 Z1933 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1215 120),Z2258,Z3652⟩,⟨(R u75 (R u65 Z446 65) 75),Z1532,(R u121 Z2516 121),Z3875⟩,⟨(R (R Z697 u30 30) u46 46),Z1785,(R u128 (R u120 Z2887 120) 128),Z3999⟩,⟨Z980,(R u101 Z1998 101),Z3317,(R Z4111 u60 60)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u121 Z1280 121),(R u101 Z2304 101),Z3710⟩,⟨Z491,(R u79 Z1595 79),(R Z2592 u122 122),Z3906⟩,⟨(R u32 Z797 32),Z1822,(R u121 Z2937 121),Z4029⟩,⟨(R Z1037 u116 116),(R u120 Z2051 120),Z3415,Z4133⟩⟩,⟨⟨Z180,(R Z1340 u122 122),Z2383,Z3763⟩,⟨(R u75 Z541 75),(R u37 (R u1 Z1678 1) 37),Z2657,(R Z3928 u12 12)⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u121 Z3039 121),Z4052⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),Z3512,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R (R Z2196 u11 11) u59 59),Z3613⟩,⟨(R u79 Z331 79),Z1436,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3821⟩,⟨(R u75 Z599 75),Z1755,Z2823,Z3960⟩,⟨Z941,(R u101 Z1938 101),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1224 120),Z2262,Z3658⟩,⟨Z459,(R (R Z1550 u96 96) u126 126),Z2545,Z3880⟩,⟨Z722,Z1797,(R u128 (R u120 Z2899 120) 128),Z4007⟩,⟨Z989,Z2020,Z3321,Z4116⟩⟩,⟨⟨Z151,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2320 101),Z3716⟩,⟨Z497,(R u79 Z1599 79),(R Z2616 u59 59),Z3910⟩,⟨(R u79 Z808 79),(R Z1843 u44 44),(R u121 Z2941 121),Z4036⟩,⟨(R Z1041 u116 116),(R u120 Z2057 120),Z3454,(R Z4138 u60 60)⟩⟩,⟨⟨Z184,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2390,Z3774⟩,⟨(R u79 (R u75 Z545 75) 79),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z3932 u12 12)⟩,⟨Z899,(R u101 Z1894 101),(R u128 Z3097 128),Z4056⟩,⟨(R u85 Z1104 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3519,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),Z2217,Z3618⟩,⟨Z400,(R u85 Z1475 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3835⟩,⟨Z617,Z1760,(R u120 Z2837 120),Z3985⟩,⟨Z956,Z1958,(R (R Z3234 u59 59) u64 64),Z4102⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),Z2266,Z3668⟩,⟨Z477,(R u32 Z1557 32),(R Z2562 u58 58),Z3885⟩,⟨(R u79 (R u75 Z757 75) 79),Z1801,(R u57 Z2923 57),Z4015⟩,⟨(R Z1013 u28 28),Z2029,Z3328,Z4123⟩⟩,⟨⟨Z172,Z1317,Z2359,Z3722⟩,⟨Z501,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2641 u116 116),(R Z3918 u12 12)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1853,(R (R u121 Z2945 121) u122 122),Z4040⟩,⟨(R u85 Z1061 85),(R u57 Z2074 57),Z3495,(R Z4145 u60 60)⟩⟩,⟨⟨Z188,Z1372,(R u79 Z2415 79),Z3782⟩,⟨(R u79 (R u75 Z550 75) 79),Z1726,(R u101 (R u85 Z2745 85) 101),(R (R Z3937 u12 12) u60 60)⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u62 (R u57 Z3111 57) 62),Z4060⟩,⟨(R u85 Z1111 85),Z2154,Z3563,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1190 32),Z2253,Z3635⟩,⟨Z404,(R u85 Z1488 85),Z2483,Z3866⟩,⟨(R u79 Z648 79),Z1770,(R u120 Z2842 120),Z3994⟩,⟨Z969,(R u101 Z1985 101),(R u128 Z3296 128),Z4106⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u121 Z1265 121),Z2270,Z3691⟩,⟨(R Z481 u12 12),Z1566,(R Z2567 u58 58),Z3899⟩,⟨Z777,Z1814,(R u57 Z2927 57),Z4021⟩,⟨Z1020,Z2044,Z3339,Z4127⟩⟩,⟨⟨Z176,(R Z1336 u122 122),Z2373,Z3758⟩,⟨Z505,Z1659,(R Z2645 u116 116),(R Z3923 u12 12)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1867 u116 116),(R u121 Z3029 121),Z4045⟩,⟨(R u85 Z1068 85),(R u121 Z2093 121),Z3505,(R Z4151 u60 60)⟩⟩,⟨⟨Z262,Z1422,(R u79 Z2424 79),Z3787⟩,⟨(R u79 (R u75 Z556 75) 79),Z1732,(R u62 Z2771 62),Z3945⟩,⟨Z925,(R u37 Z1911 37),(R u121 Z3143 121),Z4081⟩,⟨(R u21 Z1130 21),(R Z2167 u122 122),Z3569,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3577⟩,⟨Z288,Z1430,Z2429,Z3816⟩,⟨(R u75 Z595 75),Z1752,Z2798,Z3952⟩,⟨Z930,(R u101 Z1934 101),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1218 120),Z2259,Z3653⟩,⟨(R u75 (R u65 Z447 65) 75),Z1543,Z2537,Z3876⟩,⟨Z717,Z1788,(R u120 Z2889 120),Z4000⟩,⟨Z982,Z2009,Z3318,Z4113⟩⟩,⟨⟨(R u65 Z130 65),Z1282,(R u101 Z2310 101),Z3712⟩,⟨Z492,(R u79 Z1596 79),(R (R Z2593 u116 116) u122 122),Z3907⟩,⟨(R u79 Z804 79),(R Z1839 u44 44),(R u121 Z2938 121),(R Z4031 u60 60)⟩,⟨(R Z1038 u116 116),(R u120 Z2053 120),Z3418,Z4134⟩⟩,⟨⟨Z181,Z1341,Z2385,Z3764⟩,⟨(R u75 Z542 75),(R u101 (R u65 Z1692 65) 101),Z2663,(R Z3929 u12 12)⟩,⟨Z894,(R u101 Z1889 101),(R u121 Z3040 121),Z4053⟩,⟨(R u21 Z1083 21),Z2112,Z3514,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R u75 Z2205 75),Z3614⟩,⟨(R u79 Z334 79),Z1440,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3825⟩,⟨(R u75 Z600 75),Z1756,Z2824,Z3982⟩,⟨Z944,(R u101 Z1939 101),Z3211,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1227 120),Z2263,Z3661⟩,⟨Z465,(R (R Z1552 u96 96) u126 126),Z2547,Z3881⟩,⟨Z723,Z1798,(R u128 (R u120 Z2900 120) 128),Z4008⟩,⟨Z990,Z2022,Z3322,Z4117⟩⟩,⟨⟨Z157,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),Z3718⟩,⟨Z498,(R u32 Z1614 32),(R Z2618 u59 59),Z3913⟩,⟨(R u79 Z810 79),(R Z1844 u44 44),(R u121 Z2942 121),Z4037⟩,⟨(R u21 Z1052 21),Z2064,Z3458,Z4140⟩⟩,⟨⟨Z185,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2394,Z3776⟩,⟨(R u75 Z546 75),Z1712,(R u37 (R u21 Z2720 21) 37),(R Z3933 u12 12)⟩,⟨Z903,(R u101 Z1895 101),(R (R Z3102 u116 116) u122 122),Z4057⟩,⟨(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3521,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,Z2250,Z3619⟩,⟨Z401,(R u85 Z1481 85),Z2462,Z3841⟩,⟨Z618,Z1761,(R u120 Z2838 120),Z3986⟩,⟨Z959,(R u37 Z1960 37),(R u128 Z3240 128),Z4103⟩⟩,⟨⟨Z87,(R u57 Z1242 57),Z2267,Z3670⟩,⟨Z478,(R u32 Z1558 32),(R Z2563 u58 58),Z3886⟩,⟨(R u79 (R u75 Z761 75) 79),Z1808,(R u57 Z2924 57),Z4016⟩,⟨(R Z1014 u28 28),(R Z2034 u56 56),Z3331,Z4124⟩⟩,⟨⟨Z173,Z1319,Z2362,Z3724⟩,⟨Z502,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2642 u116 116),(R Z3920 u12 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1857,(R u121 Z3026 121),Z4041⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3496,Z4147⟩⟩,⟨⟨Z190,(R u75 Z1375 75),(R u79 Z2417 79),Z3783⟩,⟨(R u79 (R u75 Z551 75) 79),Z1727,(R u101 (R u85 Z2746 85) 101),(R Z3939 u12 12)⟩,⟨Z921,Z1905,(R u62 (R u57 Z3112 57) 62),(R Z4062 u60 60)⟩,⟨(R u85 Z1112 85),Z2161,Z3564,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1193 32),Z2254,Z3639⟩,⟨Z405,(R u85 Z1490 85),Z2488,Z3868⟩,⟨(R Z669 u69 69),Z1773,Z2849,Z3996⟩,⟨Z970,(R u101 Z1995 101),(R u128 (R u120 Z3298 120) 128),Z4107⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),Z2271,Z3696⟩,⟨Z486,Z1571,(R (R Z2588 u116 116) u122 122),Z3901⟩,⟨(R u32 Z791 32),Z1815,(R u57 Z2928 57),Z4024⟩,⟨Z1023,(R u120 Z2045 120),Z3341,Z4128⟩⟩,⟨⟨Z177,(R Z1337 u122 122),(R Z2379 u126 126),Z3759⟩,⟨Z506,(R u37 (R u1 Z1666 1) 37),Z2646,(R Z3924 u12 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1868 u116 116),(R u121 Z3036 121),(R Z4047 u60 60)⟩,⟨(R u85 Z1069 85),(R u121 Z2096 121),Z3508,Z4153⟩⟩,⟨⟨Z284,Z1423,Z2425,Z3789⟩,⟨(R u79 (R u75 Z557 75) 79),Z1734,(R u62 Z2773 62),Z3948⟩,⟨Z926,(R u37 Z1915 37),(R u121 Z3144 121),Z4082⟩,⟨(R u21 Z1131 21),(R Z2168 u122 122),Z3570,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3578⟩,⟨Z291,Z1434,Z2435,Z3817⟩,⟨(R u75 Z597 75),Z1753,(R Z2804 u126 126),Z3953⟩,⟨Z932,(R u101 Z1936 101),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z64 65),Z1220,Z2260,Z3654⟩,⟨(R u65 Z449 65),(R (R Z1548 u96 96) u126 126),Z2541,Z3878⟩,⟨Z718,Z1791,(R u128 (R u120 Z2893 120) 128),Z4002⟩,⟨Z983,Z2011,Z3319,Z4114⟩⟩,⟨⟨Z141,Z1288,(R u101 Z2313 101),Z3713⟩,⟨Z495,Z1597,Z2594,Z3908⟩,⟨(R u79 Z805 79),(R Z1840 u44 44),(R u121 Z2939 121),Z4033⟩,⟨(R Z1039 u116 116),(R u120 Z2054 120),Z3447,Z4135⟩⟩,⟨⟨Z182,(R (R Z1362 u11 11) u28 28),Z2387,Z3767⟩,⟨(R u79 (R u75 Z543 75) 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),(R Z3930 u12 12)⟩,⟨Z896,(R u101 Z1890 101),(R u121 Z3041 121),Z4054⟩,⟨(R u21 Z1086 21),Z2117,Z3515,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),Z2213,Z3615⟩,⟨(R u79 Z335 79),(R Z1441 u96 96),(R (R Z2459 u46 46) u64 64),Z3830⟩,⟨(R u75 Z601 75),Z1757,(R Z2829 u56 56),Z3983⟩,⟨Z945,(R u101 Z1940 101),(R (R Z3232 u59 59) u64 64),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1229 u96 96),Z2264,Z3663⟩,⟨Z469,Z1553,Z2553,Z3882⟩,⟨(R u79 Z754 79),Z1799,(R u128 (R u120 Z2905 120) 128),(R Z4011 u60 60)⟩,⟨Z992,Z2024,Z3325,Z4119⟩⟩,⟨⟨Z160,(R (R Z1313 u30 30) u58 58),Z2325,Z3719⟩,⟨Z499,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2636,(R Z3915 u60 60)⟩,⟨Z814,Z1845,(R u121 Z2943 121),Z4038⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3488,Z4141⟩⟩,⟨⟨Z186,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2399,Z3778⟩,⟨(R u75 Z547 75),Z1723,(R u101 (R u85 Z2736 85) 101),(R Z3934 u12 12)⟩,⟨Z904,(R u101 Z1896 101),Z3105,Z4058⟩,⟨(R u85 Z1108 85),(R (R Z2142 u46 46) u58 58),Z3524,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2251,Z3620⟩,⟨Z402,(R u85 Z1482 85),Z2474,Z3854⟩,⟨(R (R Z644 u5 5) u15 15),Z1763,(R u120 Z2839 120),Z3991⟩,⟨Z967,(R u37 Z1969 37),Z3263,Z4104⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1248 57),Z2268,Z3672⟩,⟨Z479,(R u32 Z1560 32),(R Z2565 u58 58),(R Z3895 u12 12)⟩,⟨(R u79 (R u75 Z763 75) 79),Z1811,(R u57 Z2925 57),Z4017⟩,⟨(R Z1015 u28 28),Z2042,Z3333,Z4125⟩⟩,⟨⟨Z174,Z1328,Z2366,Z3737⟩,⟨Z503,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2643 u116 116),(R Z3921 u12 12)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1865 u116 116),(R u121 Z3027 121),Z4042⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3500,Z4148⟩⟩,⟨⟨Z247,(R u75 Z1384 75),Z2420,Z3784⟩,⟨(R u75 Z554 75),Z1728,Z2753,Z3942⟩,⟨Z923,(R u37 Z1906 37),(R u57 Z3117 57),Z4064⟩,⟨Z1128,(R Z2164 u122 122),Z3566,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1196 32),Z2255,Z3645⟩,⟨(R u75 (R u65 Z434 65) 75),(R u85 Z1493 85),(R u57 Z2490 57),Z3873⟩,⟨Z671,Z1774,Z2850,Z3997⟩,⟨Z971,(R u101 Z1996 101),(R u128 (R u120 Z3307 120) 128),Z4108⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),Z2276,Z3707⟩,⟨Z488,(R u79 Z1591 79),(R (R Z2589 u116 116) u122 122),Z3902⟩,⟨Z792,Z1817,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩,⟨Z1029,(R u120 Z2047 120),Z3352,(R Z4130 u60 60)⟩⟩,⟨⟨Z178,(R Z1338 u122 122),(R Z2380 u126 126),Z3760⟩,⟨Z507,(R u37 (R u1 Z1672 1) 37),Z2650,(R Z3926 u12 12)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1869 u116 116),(R u121 Z3037 121),Z4049⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3509,(R Z4156 u60 60)⟩⟩,⟨⟨Z285,Z1424,(R u79 Z2426 79),Z3791⟩,⟨(R u75 Z558 75),Z1735,(R Z2776 u56 56),Z3949⟩,⟨Z927,(R Z1931 u46 46),(R u121 Z3150 121),Z4083⟩,⟨(R u21 Z1133 21),(R Z2169 u122 122),Z3572,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
