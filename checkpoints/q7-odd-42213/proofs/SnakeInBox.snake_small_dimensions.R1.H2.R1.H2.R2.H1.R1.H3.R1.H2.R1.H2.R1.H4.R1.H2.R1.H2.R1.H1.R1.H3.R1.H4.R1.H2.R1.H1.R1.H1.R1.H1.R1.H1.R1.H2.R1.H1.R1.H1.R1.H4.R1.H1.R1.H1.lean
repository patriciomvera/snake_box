import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2691909 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 7449747535) (lf 125356405981236) (lf 141838207991812)) (node (lf 12282159239) (lf 14967070935) (lf 12282159239) (lf 12282159239)) (node (lf 12684992677) (lf 17181884648) (lf 12684992677) (lf 12684992677)) (node (lf 1564735) (lf 3522881) (lf 1564735) (lf 1564735))) (node (node (lf 10134560903) (lf 101553901283135817486237712) (lf 1753174) (lf 10134560903)) (node (lf 4362346513) (lf 1603340847750348836) (lf 4362346513) (lf 4362346513)) (node (lf 62126769446953) (lf 1720442135247568958) (lf 62126769446953) (lf 62126769446953)) (node (lf 1153027620231151776) (lf 3490133) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 13490266249) (lf 1531274456545656852) (lf 13490266249) (lf 13490266249)) (node (lf 55528894308389) (lf 62129722662957) (lf 55528894308389) (lf 55528894308389)) (node (lf 12550856883) (lf 3514795) (lf 12550856883) (lf 12550856883)) (node (lf 954875284611965060) (lf 3457381) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 12147925139) (lf 53332555817045) (lf 12147925139) (lf 12147925139)) (node (lf 100616656707719) (lf 1007667) (lf 100616656707719) (lf 100616656707719)) (node (lf 1107989974220161174) (lf 3457327) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1044949476249747592) (lf 3539327) (lf 1044949476249747592) (lf 1044949476249747592)))) (node (node (node (lf 2483200005) (lf 100949364644900102929432590) (lf 109963377180726) (lf 2483200005)) (node (lf 14429905047) (lf 1585320401457348688) (lf 14429905047) (lf 14429905047)) (node (lf 7449468967) (lf 2056315) (lf 7449468967) (lf 7449468967)) (node (lf 4228341815) (lf 3424585) (lf 4228341815) (lf 4228341815))) (node (node (lf 13355901063) (lf 132506252353737) (lf 1966192) (lf 13355901063)) (node (lf 1319057) (lf 1062977070778040516) (lf 1319057) (lf 1319057)) (node (lf 106114751783057) (lf 17248952545) (lf 106114751783057) (lf 106114751783057)) (node (lf 46734412161093) (lf 3424599) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 13892706439) (lf 117112082825364) (lf 13892706439) (lf 13892706439)) (node (lf 10773132750418941878276) (lf 15906676909) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1387141674136125476) (lf 3178789) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 47834058006599) (lf 3359091) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 14295670933) (lf 15101305051) (lf 14295670933) (lf 14295670933)) (node (lf 10920688686960707141640) (lf 1666398938913718322) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12819325083) (lf 3506485) (lf 12819325083) (lf 12819325083)) (node (lf 1794253) (lf 1179664) (lf 1794253) (lf 1794253)))) (node (node (node (lf 13221568645) (lf 53331750412361) (lf 109964048269376) (lf 13221568645)) (node (lf 10738647176) (lf 1153045214564941984) (lf 10738647176) (lf 10738647176)) (node (lf 12819226791) (lf 17248788669) (lf 12819226791) (lf 12819226791)) (node (lf 12819325111) (lf 3244363) (lf 12819325111) (lf 12819325111))) (node (node (lf 40134926016521) (lf 14698586323) (lf 40134926016521) (lf 40134926016521)) (node (lf 15101075617) (lf 15638241481) (lf 15101075617) (lf 15101075617)) (node (lf 3691421747) (lf 3187075) (lf 3691421747) (lf 3691421747)) (node (lf 55531042021381) (lf 3375457) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1220629) (lf 1540282755446358038) (lf 1220629) (lf 1220629)) (node (lf 125906229469349) (lf 7584210991) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996881045) (lf 3408169) (lf 103915996881045) (lf 103915996881045)) (node (lf 113263121064070) (lf 3187075) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 47832446984211) (lf 14832804045) (lf 47832446984211) (lf 47832446984211)) (node (lf 128104447385737) (lf 2023603) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738221977645) (lf 3473719) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241787981) (lf 109962437656616) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1105927) (lf 62128917192777) (lf 1638472) (lf 1105927)) (node (lf 855771900466610318) (lf 59930162520101) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 62126769446959) (lf 140754267373756) (lf 62126769446959) (lf 62126769446959)) (node (lf 1441187619047702560) (lf 3178833) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 9731907717) (lf 1744981) (lf 9731907717) (lf 9731907717)) (node (lf 1351717) (lf 15638012073) (lf 1351717) (lf 1351717)) (node (lf 3691405331) (lf 3326211) (lf 3691405331) (lf 3691405331)) (node (lf 125908377215173) (lf 3514795) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 3556941829) (lf 1108007568553951382) (lf 3556941829) (lf 3556941829)) (node (lf 1026915284316102788) (lf 132507057856689) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 103366241058964) (lf 3195179) (lf 103366241058964) (lf 103366241058964)) (node (lf 1477224663142137864) (lf 3383707) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 14429642899) (lf 6510338127) (lf 14429642899) (lf 14429642899)) (node (lf 12483674284) (lf 2023639) (lf 12483674284) (lf 12483674284)) (node (lf 12685107381) (lf 3408193) (lf 12685107381) (lf 12685107381)) (node (lf 14832738501) (lf 131952670539816) (lf 14832738501) (lf 14832738501))))) (node (node (node (node (lf 1204359) (lf 7449731143) (lf 1474612) (lf 1204359)) (node (lf 14429642887) (lf 14967038159) (lf 14429642887) (lf 14429642887)) (node (lf 15906218149) (lf 2097398) (lf 15906218149) (lf 15906218149)) (node (lf 4362592315) (lf 3547567) (lf 4362592315) (lf 4362592315))) (node (node (lf 11208302727) (lf 123709085573321) (lf 1835104) (lf 11208302727)) (node (lf 6509830161) (lf 130307766132933) (lf 6509830161) (lf 6509830161)) (node (lf 62125695639569) (lf 2105585) (lf 62125695639569) (lf 62125695639569)) (node (lf 1153027620231053472) (lf 3539285) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 7379454313395251101828) (lf 121510330671253) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 55528088969221) (lf 16175177957) (lf 55528088969221) (lf 55528088969221)) (node (lf 12282388627) (lf 3547567) (lf 12282388627) (lf 12282388627)) (node (lf 1026932878649892996) (lf 3375473) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 14295408787) (lf 6510321755) (lf 14295408787) (lf 14295408787)) (node (lf 95668787273862) (lf 811091) (lf 95668787273862) (lf 95668787273862)) (node (lf 1107986125593821334) (lf 3375413) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1044949476249731208) (lf 92368640737296) (lf 1044949476249731208) (lf 1044949476249731208)))) (node (node (node (lf 4630683653) (lf 14027448519) (lf 125356540198966) (lf 4630683653)) (node (lf 87970997764232) (lf 1585320401457348640) (lf 87970997764232) (lf 87970997764232)) (node (lf 91277957943850287122137102) (lf 1007707) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4228309039) (lf 3457353) (lf 4228309039) (lf 4228309039))) (node (node (lf 13356032135) (lf 132506252353681) (lf 13356032135) (lf 13356032135)) (node (lf 1581217) (lf 1062977070778040484) (lf 1581217) (lf 1581217)) (node (lf 106114751766697) (lf 17248952545) (lf 106114751766697) (lf 106114751766697)) (node (lf 55531042054213) (lf 3473751) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 18143082831881) (lf 120960574849172) (lf 18143082831881) (lf 18143082831881)) (node (lf 10773348923201055662084) (lf 1080994217999302828) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1387141674136125460) (lf 3309861) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 47833655336967) (lf 3391859) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 117110136283269) (lf 14832853205) (lf 117110136283269) (lf 117110136283269)) (node (lf 1333091880732508196) (lf 2056439) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1548349) (lf 3522869) (lf 1548349) (lf 1548349)) (node (lf 1794255) (lf 131951059927056) (lf 1794255) (lf 1794255)))) (node (node (node (lf 11074183301) (lf 62127843434569) (lf 1572928) (lf 11074183301)) (node (lf 10738630792) (lf 1153045214564843680) (lf 10738630792) (lf 10738630792)) (node (lf 1450033) (lf 15906611389) (lf 1450033) (lf 1450033)) (node (lf 12819292335) (lf 3293515) (lf 12819292335) (lf 12819292335))) (node (node (lf 9731907719) (lf 14295916691) (lf 9731907719) (lf 9731907719)) (node (lf 12953329809) (lf 15638241449) (lf 12953329809) (lf 12953329809)) (node (lf 3959857203) (lf 3227907) (lf 3959857203) (lf 3959857203)) (node (lf 11953868503918762827780) (lf 3408225) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 3556941843) (lf 1540278906820018198) (lf 3556941843) (lf 3556941843)) (node (lf 125906229502117) (lf 1974385) (lf 125906229502117) (lf 125906229502117)) (node (lf 103366241173668) (lf 3424553) (lf 103366241173668) (lf 103366241173668)) (node (lf 117661570228358) (lf 3219847) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 47832446984199) (lf 1826911) (lf 47832446984199) (lf 47832446984199)) (node (lf 1044928033423917192) (lf 1859795) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362575925) (lf 3506487) (lf 4362575925) (lf 4362575925)) (node (lf 7315628109) (lf 117659019165736) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 2617319431) (lf 53331750363153) (lf 131954818023496) (lf 2617319431)) (node (lf 999887088542466190) (lf 1603340847750594628) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 35737416605737) (lf 210014909087838) (lf 35737416605737) (lf 35737416605737)) (node (lf 11806208975238779502624) (lf 3375445) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 11342520453) (lf 1531274456545771588) (lf 11342520453) (lf 11342520453)) (node (lf 29140078370853) (lf 1080992018976014504) (lf 29140078370853) (lf 29140078370853)) (node (lf 12282405043) (lf 3350935) (lf 12282405043) (lf 12282405043)) (node (lf 117111478853765) (lf 3539297) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 5704425477) (lf 1108003719927611542) (lf 5704425477) (lf 5704425477)) (node (lf 30239724216359) (lf 9445818464107209818288) (lf 30239724216359) (lf 30239724216359)) (node (lf 1396149973036711974) (lf 3244331) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 128106595147913) (lf 3408255) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 1237127) (lf 6376087639) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 2023607) (lf 1417261) (lf 1417261)) (node (lf 12953559221) (lf 3440961) (lf 12953559221) (lf 12953559221)) (node (lf 15906480325) (lf 100067638165556) (lf 15906480325) (lf 15906480325))))) (node (node (node (node (lf 9798992004) (lf 5302181903) (lf 131953475846196) (lf 9798992004)) (node (lf 14429905047) (lf 1843297) (lf 14429905047) (lf 14429905047)) (node (lf 15906349229) (lf 2015464) (lf 15906349229) (lf 15906349229)) (node (lf 4362592311) (lf 3342661) (lf 4362592311) (lf 4362592311))) (node (node (lf 13355786375) (lf 123709085556937) (lf 1867876) (lf 13355786375)) (node (lf 6510092321) (lf 130307766132901) (lf 6510092321) (lf 6510092321)) (node (lf 62126769446929) (lf 2105569) (lf 62126769446929) (lf 62126769446929)) (node (lf 1153027620096835744) (lf 3359063) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 1216014781417381894) (lf 120960574963908) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 55528894341157) (lf 16175177901) (lf 55528894341157) (lf 55528894341157)) (node (lf 1482805) (lf 3383707) (lf 1482805) (lf 1482805)) (node (lf 1026937276964839556) (lf 3457393) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 12147925125) (lf 53332555767885) (lf 12147925125) (lf 12147925125)) (node (lf 100067236438150) (lf 811059) (lf 100067236438150) (lf 100067236438150)) (node (lf 1107989974220062870) (lf 3391797) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 181425459019852) (lf 100065222246416) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 10000343173) (lf 14966989007) (lf 1490998) (lf 10000343173)) (node (lf 10738647188) (lf 1585320401457250336) (lf 10738647188) (lf 10738647188)) (node (lf 11879702695) (lf 1007675) (lf 11879702695) (lf 11879702695)) (node (lf 12953575611) (lf 3490121) (lf 12953575611) (lf 12953575611))) (node (node (lf 40133315338247) (lf 5839167571) (lf 40133315338247) (lf 40133315338247)) (node (lf 1843361) (lf 1062975421309026468) (lf 1843361) (lf 1843361)) (node (lf 106114751766673) (lf 17248952513) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734143692805) (lf 3490135) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 1543675923) (lf 1761367) (lf 1543675923) (lf 1543675923)) (node (lf 99517413531813) (lf 1957999) (lf 99517413531813) (lf 99517413531813)) (node (lf 1387137825643986964) (lf 3211559) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211393167559) (lf 3252619) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 954862087049461892) (lf 15101305045) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1333091880732491784) (lf 2023651) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 35738222026805) (lf 3359031) (lf 35738222026805) (lf 35738222026805)) (node (lf 14631420108) (lf 98967321215016) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 13221666949) (lf 53331750395977) (lf 131954281152576) (lf 13221666949)) (node (lf 119859250946194) (lf 1153045214430625952) (lf 119859250946194) (lf 119859250946194)) (node (lf 35737416622121) (lf 140754267504860) (lf 35737416622121) (lf 35737416622121)) (node (lf 1581121) (lf 3342667) (lf 1581121) (lf 1581121))) (node (node (lf 11342520455) (lf 14698602707) (lf 11342520455) (lf 11342520455)) (node (lf 15100813457) (lf 16175145161) (lf 15100813457) (lf 15100813457)) (node (lf 3557187603) (lf 3252619) (lf 3557187603) (lf 3557187603)) (node (lf 117111747322053) (lf 3440993) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 5704425491) (lf 1108007568553951430) (lf 5704425491) (lf 5704425491)) (node (lf 125906229436549) (lf 1657386792661942320) (lf 125906229436549) (lf 125906229436549)) (node (lf 103366241173652) (lf 3457321) (lf 103366241173652) (lf 103366241173652)) (node (lf 1646665) (lf 3416479) (lf 1646665) (lf 1646665))) (node (node (lf 1237139) (lf 6510338139) (lf 1237139) (lf 1237139)) (node (lf 1044931881915941000) (lf 1859763) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362575917) (lf 3522871) (lf 4362575917) (lf 4362575917)) (node (lf 14027432133) (lf 123156577386536) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 2617434119) (lf 62127843385361) (lf 1736788) (lf 2617434119)) (node (lf 999903581619536014) (lf 1603340847750594596) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 35737416605713) (lf 210014908956734) (lf 35737416605713) (lf 35737416605713)) (node (lf 1441187619047604256) (lf 3391829) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 13490004101) (lf 1531274456545771540) (lf 13490004101) (lf 13490004101)) (node (lf 55528357437477) (lf 1941613) (lf 55528357437477) (lf 55528357437477)) (node (lf 12550840499) (lf 3416479) (lf 12550840499) (lf 12550840499)) (node (lf 125908377247941) (lf 3342691) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 5704687637) (lf 1108007568553853078) (lf 5704687637) (lf 5704687637)) (node (lf 1324087980348203014) (lf 1007715) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1396149973036711958) (lf 3309867) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 128106595131529) (lf 3441023) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 1499287) (lf 6376054863) (lf 1499287) (lf 1499287)) (node (lf 7315234853) (lf 16577650871) (lf 7315234853) (lf 7315234853)) (node (lf 12953559213) (lf 3473729) (lf 12953559213) (lf 12953559213)) (node (lf 15906611405) (lf 109963242962996) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1409359877) (lf 7449731087) (lf 105565330604086) (lf 1409359877)) (node (lf 14429642899) (lf 53332689952801) (lf 14429642899) (lf 14429642899)) (node (lf 4228243495) (lf 2097384) (lf 4228243495) (lf 4228243495)) (node (lf 4362592303) (lf 3375433) (lf 4362592303) (lf 4362592303))) (node (node (lf 11208417415) (lf 132506252353741) (lf 131956697071716) (lf 11208417415)) (node (lf 53330676293649) (lf 128108474179749) (lf 53330676293649) (lf 53330676293649)) (node (lf 106114751783081) (lf 2105537) (lf 106114751783081) (lf 106114751783081)) (node (lf 1613893) (lf 3408215) (lf 1613893) (lf 1613893))) (node (node (lf 11745222791) (lf 120960574963860) (lf 11745222791) (lf 11745222791)) (node (lf 55528894275589) (lf 15906676941) (lf 55528894275589) (lf 55528894275589)) (node (lf 33538661720085) (lf 3244303) (lf 33538661720085) (lf 33538661720085)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279))) (node (node (lf 14295408773) (lf 6510321749) (lf 14295408773) (lf 14295408773)) (node (lf 1384489) (lf 679987) (lf 1384489) (lf 1384489)) (node (lf 8254890043) (lf 3473717) (lf 8254890043) (lf 8254890043)) (node (lf 1695949) (lf 105562780467216) (lf 1695949) (lf 1695949)))) (node (node (node (lf 11074084997) (lf 14966972615) (lf 131953610063926) (lf 11074084997)) (node (lf 10067542152) (lf 1585320401323032608) (lf 10067542152) (lf 10067542152)) (node (lf 12819243183) (lf 2056411) (lf 12819243183) (lf 12819243183)) (node (lf 12953575599) (lf 3162443) (lf 12953575599) (lf 12953575599))) (node (node (lf 40134925950981) (lf 14430150867) (lf 40134925950981) (lf 40134925950981)) (node (lf 12953329809) (lf 16175145189) (lf 12953329809) (lf 12953329809)) (node (lf 1466419) (lf 3162371) (lf 1466419) (lf 1466419)) (node (lf 55531042086981) (lf 3318163) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10134659219) (lf 1540282755446358086) (lf 10134659219) (lf 10134659219)) (node (lf 99517145063557) (lf 7584211023) (lf 99517145063557) (lf 99517145063557)) (node (lf 1387141674136010772) (lf 3375401) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 118210990497927) (lf 3449251) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 1237015) (lf 15101305037) (lf 1237015) (lf 1237015)) (node (lf 128104447402121) (lf 2023635) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575931) (lf 3424567) (lf 4362575931) (lf 4362575931)) (node (lf 5436448837) (lf 100066832859176) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 13221798021) (lf 62128917192781) (lf 123158724870216) (lf 13221798021)) (node (lf 14966841505) (lf 23757357155) (lf 14966841505) (lf 14966841505)) (node (lf 35737416622097) (lf 140754267504828) (lf 35737416622097) (lf 35737416622097)) (node (lf 1441187619047702576) (lf 3359055) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 13490004103) (lf 14430134419) (lf 13490004103) (lf 13490004103)) (node (lf 15101075617) (lf 16175145129) (lf 15101075617) (lf 15101075617)) (node (lf 3959873587) (lf 3293443) (lf 3959873587) (lf 3959873587)) (node (lf 125907840344261) (lf 3490145) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 46732801122323) (lf 999917328870719638) (lf 46732801122323) (lf 46732801122323)) (node (lf 810742502202318980) (lf 1657386792527724592) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99517749035156) (lf 3506473) (lf 99517749035156) (lf 99517749035156)) (node (lf 1477224663142154308) (lf 3359103) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 12282159251) (lf 6510338135) (lf 12282159251) (lf 12282159251)) (node (lf 163831125229612) (lf 1728691) (lf 163831125229612) (lf 163831125229612)) (node (lf 12953559227) (lf 3375425) (lf 12953559227) (lf 12953559227)) (node (lf 15906513101) (lf 1376296) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 4764917767) (lf 62128917192721) (lf 131955623329876) (lf 4764917767)) (node (lf 1318945) (lf 1603336999258325028) (lf 1318945) (lf 1318945)) (node (lf 35737416572945) (lf 210014103650366) (lf 35737416572945) (lf 35737416572945)) (node (lf 1441187618913386528) (lf 3473749) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 13490069641) (lf 1531270608053633044) (lf 13490069641) (lf 13490069641)) (node (lf 29139809902597) (lf 62129722662989) (lf 29139809902597) (lf 29139809902597)) (node (lf 12148170899) (lf 3449251) (lf 12148170899) (lf 12148170899)) (node (lf 125908377182341) (lf 3391845) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 46732801122309) (lf 1810525) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617059377319) (lf 1007699) (lf 100617059377319) (lf 100617059377319)) (node (lf 855784546461073558) (lf 3326251) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1044945627757707400) (lf 3506559) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 1761431) (lf 15101321423) (lf 1761431) (lf 1761431)) (node (lf 11879686309) (lf 17181884648) (lf 11879686309) (lf 11879686309)) (node (lf 12685058221) (lf 3506497) (lf 12685058221) (lf 12685058221)) (node (lf 5436465223) (lf 123157382692916) (lf 5436465223) (lf 5436465223))))))
set_option maxRecDepth 65536 in
private def p2691909 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57e0af82f102c9 0x9420b2c13b02c1 0xb7c18e442b845a 0x10be1ea83be885b) (w 0xdb2218c3d90749 0x36c0ad436d87b2 0xd6c06580f70316 0xccc19883350692)) (q (w 0x70a065c001065e 0x91412382c3002a 0x62e118830f062a 0xdcc18e82e102b9) (w 0xeb419f834107ba 0xf641eb430f8752 0x1d403d8004865f 0x95c177825c8663))) (q (q (w 0x976175831484af 0x3e219fc0ad0121 0x91a0c6c18d031e 0xae4183418f80d2) (w 0xe941ec839a8693 0xeb61ea837886e7 0xf5c219c3d90761 0xd141e482e8886b)) (q (w 0xd141eb831c8793 0xd24204443786ee 0x10ee171829e8873 0xecc21ec3d50739) (w 0x93c21983a4887f 0x11061dc83b68867 0x1116146844386fe 0xeb41b244478336)))) (q (q (q (w 0xd041b4814c8893 0xb7c18d444b8742 0xecc147444d849e 0x912227c39d067a) (w 0xde40cf41b5836a 0x114e222819e88a3 0xdda22ac1850639 0xddc0ce445787b2)) (q (w 0xdda22cc3d7068a 0xad4183445b86da 0x117e178815488bb 0xa52230c12b01f1) (w 0xbec18242298452 0xd741d7839288c7 0xc0a232c0f703ca 0xbec181446785f2))) (q (q (w 0x814103844c88d3 0x81e15c8304840b 0x5820e7c1cf0009 0xcec1af444d8302) (w 0x8bc123435f81ee 0x11b6172829e88d7 0xedc1a0837f0339 0x77c0fa81e08683)) (q (w 0x3fe07f80f883c3 0xda20fac3d506c9 0x8fa1dbc3a10772 0xf1c1cf446f8896) (w 0x11c614f823f0782 0xc7a22bc45707ad 0x11240cf445988b2 0x906227824088e7))))) (q (q (q (q (w 0xc721d0c3b90741 0xb8418e44758616 0xd761ae80f688ef 0xd9418e82e10299) (w 0x11e61a2833d07ae 0xf5c216c42d04a1 0x6621ebc345074a 0x6140cc445b88b6)) (q (w 0xd9419e837908f7 0x22a1b2c1310296 0x6140ad408b807e 0x61422d815a88fb) (w 0x11fe13b824e88b7 0xea2173c2e70295 0xf3c1c443a9879e 0xf3c1b74389876a))) (q (q (w 0xf34199436f87ba 0xd6e000835b076b 0xd4a0bfc17f01f1 0x5e40bf4353879e) (w 0x41da839082f3 0xb7414e417f83ca 0xed609d81568723 0xaa21e6c267051d)) (q (w 0x4c40ad42c7858e 0xce619d833882b7 0xefc11d82e30535 0x3e2171c33d073a) (w 0x55c0aa81910202 0x3aa19dc13b02ca 0x50407c40eb8182 0x56e0c2815a867b)))) (q (q (q (w 0x99c1dfc05d0479 0xa8606082a0879f 0x120614584430331 0x662219c4330515) (w 0x12160a584838892 0xd5e1ab83b90719 0x21c6c1ab0475 0x54a199c3350666)) (q (w 0xd0c1ba43358276 0xd0e1a1836a86eb 0xa3a1adc35b01ed 0xf1c1e2436b8712) (w 0xf1613382408773 0x552075c12101d5 0xf1c1c544878202 0xf3610c83cc8717))) (q (q (w 0xa2a244c2c90555 0xf1c1aa448b84ce 0xd141d8848a86ab 0x8b413b847f074a) (w 0xe9613b8432868b 0x92a1cec3ad0739 0x9dc1f941bf837e 0xfce0548090875b)) (q (w 0x120c0a44433807e 0x123611782588907 0x92a247c11f033d 0x8bc1244491834e) (w 0x534172829c8927 0xc5c1528152892b 0xc1c18182eb05e2 0x10ac1b9823c854b)))))) (q (q (q (q (q (w 0xa4015816286e7 0x126608880e2892f 0x2421e1c3c305a9 0x125c24c449b8046) (w 0x21412d816302c2 0x9bc11282948933 0x9be1e383c0844b 0x36048800d0119)) (q (w 0x6840d2812d0319 0x127616183168783 0x56409e810f01fd 0x92207fc1a502aa) (w 0xbd40a9410f80d2 0xce619c800085eb 0x58a06ac0d502ad 0x44609d81650222))) (q (q (w 0xfaa243c48702ad 0xe0224fc121023e 0xc4c16d43818706 0xcee088833a85b7) (w 0x2c6058818d0345 0xa421c1c26d048d 0x5dc07c44a184e6 0x8b41b944a382fa)) (q (w 0x24c008824886e7 0x1052008c2ef00ce 0x1282091c3e70246 0x3fc0d0441584be) (w 0xbec18040ff82f6 0x129617c83048943 0xf02253c32b08b9 0x9f410240af815e)))) (q (q (q (w 0x619b8000840b 0x42a07bc35901ed 0xe3c0f2410b86c2 0xd661c981e4866f) (w 0x8220f2c39503c9 0xef414b4209872e 0xba61e582e8852f 0xba2104c3d90411)) (q (w 0xf1c08542e987aa 0xcde1e883368217 0x207bc3d301ed 0xebc1ac4001875e) (w 0x62e0f4818a86b3 0x12520f4c2fd0931 0x1dc00243618182 0x11b40a440778102))) (q (q (w 0x4cc1ad438f8182 0x3c06c4133826a 0xe3a1adc157090e 0xc621c7c1f5085e) (w 0xe4e18a82cb020a 0xe560c782330009 0xe5e12281fb0725 0x5221d7c30f0855)) (q (w 0x4c0a943bd88e6 0xf1e10c81d88783 0xb2a1b5c36b03b1 0xc640a981fd0206) (w 0x40e17582f1062e 0x4a6096812901f1 0x67a096c27508e9 0x10d414541fd8242))))) (q (q (q (q (w 0xf2e1308275025a 0xa2a09cc13902b9 0x6d2131c26304ea 0x1ac12341b584e2) (w 0x88419b839887a3 0x6cc19c83848443 0xc3418e41b38016 0x7ce0f9829a866f)) (q (w 0x9e414682010635 0xc6e00b80048403 0x762162c2c501b1 0x6620ecc28d0712) (w 0x110c1454385886e 0x7360e681ec8713 0xe661bb836d02b9 0x7860f081c503bd))) (q (q (w 0x5521e9c43f0479 0xb140a943c18782 0xbac17883170782 0xf060fd81c2858b) (w 0xc1a064c0fd0191 0x122a07ec2b5065a 0x88c149432d814a 0xc94181422384fe)) (q (w 0xf4032809287ab 0x10d617d83d487b3 0x10a21bc26d0495 0x942021c06d0006) (w 0x23a036c3b10862 0xa2a011c1630046 0xe4049406d80da 0x11b619383028887)))) (q (q (q (w 0x12239c3230605 0xac41824475806e 0x96410781d08917 0x125617c823704b6) (w 0x2a424cc07b0121 0xb1408140338066 0x5c15380d88207 0x2340108092858b)) (q (w 0xb4418684648043 0x93c18f831d0406 0xc02254c431065e 0x8bc12d44ab855e) (w 0x12ae19184aa895b 0xb3c0e482050411 0x12aa102c32f0862 0x912104c2c304ba))) (q (q (w 0x121c162425d845e 0x12be0dc8244858b 0x91a258c18502b9 0xc6a259c245002a) (w 0xc6e0ac8155027e 0xc3e13b8185061d 0x52a196c2770659 0x29423d43b7876e)) (q (w 0x1740a5447b82e6 0x12de0558092896b 0x57225cc1b90491 0x2ac0d0415d8302) (w 0x964107825a8977 0x12f605b808c841f 0x22a25fc2f904b1 0xd8c0a5408b8152))))))) (q (q (q (q (q (q (w 0xbac23644c18792 0x91c0fc82488987 0xe661cc8198898b 0x8bc12a802904b1) (w 0x8bc0da425585f2 0x12e611984b8836b 0xa521dbc3b7047d 0x4c425844c7815a)) (q (w 0x49410e82d48963 0x1326191845c85ab 0x962265c06908d5 0x58a11ac2350502) (w 0x18c25c44cd8286 0x133e01b80908973 0xc02011c0810045 0x1a40ab40818646))) (q (q (w 0x34403081568603 0x134e020809089a3 0x135603080650009 0x4f6068813d02a5) (w 0x712093c12708c1 0x35a121c0150486 0x17c19c4461802e 0x5a404a405780ae)) (q (w 0x4ce099814a80bf 0x92202fc05f0135 0x24a04dc2ef00c6 0xec41964169815a) (w 0x135e13b842b0862 0x11b226cc06501a9 0xc9423344db85f6 0x137e17b815689bb)))) (q (q (q (w 0x138618282f10601 0x522271c21b051d 0x97c1df44e58686 0x139e13b8288877f) (w 0x68a248c0510921 0x83414a40b38166 0xba618582e8841b 0x8040ff82df08fd)) (q (w 0xb7e0b9814e8403 0xa4a0e0c0170381 0x90a149c0b50456 0x8bc25f424383f2) (w 0x8261918208897f 0x12520c5c26b0315 0x9f410244958006 0x134609f84d0840b))) (q (q (w 0x782102c2130409 0x79200ac1df002a 0x5a2274c26104ca 0x2020b4c2f106b6) (w 0xb14180435b856e 0xc0c17782f1021e 0x7e40e042c580d2 0xb0c10482a90556)) (q (w 0x8fc02b84e88383 0xa9c0e14057871a 0x19422141f9802e 0x1e4030808c8413) (w 0x8361068290854f 0x7c614681f10515 0x1092148c2f908e5 0xc8c20f44438566))))) (q (q (q (q (w 0x88408e8464883f 0x13a617d8080823b 0x13ae15c804101e9 0x13400f81ff02fd) (w 0x10ac144800b035e 0x110411e823b049e 0xf741ef843d0752 0x7e13b822d07b6)) (q (w 0x7fe10881c903ad 0x57c0b080df0679 0x5cc25a40df85f6 0xcf60d4817e849f) (w 0x122a1d4c2fb08e5 0xac418343db85f2 0xaac23082a887bb 0x9e013849a8553))) (q (q (w 0xfe01f807d07e5 0xf7e0b6817106bd 0xf82224c449032d 0x95a1f0c17309ca) (w 0xbc40a9446180fe 0x74601581d082a7 0x67a239c21909cd 0xafc23243898712)) (q (w 0x522160c2c108cb 0x6ac11f448b8182 0xa7c064829a8937 0x30c0d8829e8193) (w 0x61c0c1835c8187 0xa6e0d5843a8363 0xd6405ec0bd06b9 0x6bc0f9823a853f)))) (q (q (q (w 0x7ce06082de835f 0xb7e0b880c5029d 0x7260d681c902fd 0x3b20b3c1670791) (w 0x792004c0070012 0xc7c18e82030616 0x6260c483368407 0x30409880bb0195)) (q (w 0x32e18982ac8177 0x6a60d481cb0391 0x59a09cc0710271 0x405e4137826e) (w 0x49e09381a2817b 0x1ec024805f0139 0x5b40b8835c8093 0x1cc0e5825280bf))) (q (q (w 0x64c0c880f8813b 0x694095818c82cf 0x6b419e412b8976 0xce414b82e88323) (w 0x64e0d681ab0322 0xf4a0d1c07d0675 0x726116832d04ce 0x58c07084d50675)) (q (w 0x100c17d813b00fa 0x94e133837281c3 0xa52156c0a709c5 0x1192174c3290456) (w 0x5d40b7827b05a2 0x66c21582d505ae 0xe0421882050772 0x8741d1839b073e)))))) (q (q (q (q (q (w 0x494050822d071a 0x86422740a1830a 0x6bc101416f871a 0xb7419c843d085e) (w 0xe9418e805b0766 0xcb41e58277003e 0x99c11681850392 0x1c4039801f814a)) (q (w 0xc3c215417589ae 0x122407c419b84ee 0x4340bc813d05ea 0x1207ac0f301ea) (w 0x1ec19f407580ea 0xcac183407b806a 0x63425d413d856e 0x7160e281e2835f))) (q (q (w 0x43400a802b01c9 0xae427580f302ae 0x5610382f10082 0x7840f3820b0389) (w 0x99c052816e8057 0x106411684290826 0x5ec15b80e58846 0x55c17883d502b2)) (q (w 0x3cc04080e481e7 0x55c0bd82f107aa 0x7dc26340f382b2 0x12086c393062a) (w 0x11b4072407b80f6 0xc8c183416f86b6 0x54c0bd80e5056e 0x184032807b02de)))) (q (q (q (w 0x110c18340f381e6 0x3ce079842482a7 0x3961ad83d501c9 0x39419380ab01fd) (w 0xcb421f838c81cb 0x2841f440ff84ce 0x23c049806f016a 0x43421480f104be)) (q (w 0x286192813d060e 0x104c05080ff0845 0xbac070822d081a 0x39420c845f02f6) (w 0x99c23940a181e6 0x6ba05ac4230852 0x105c0e48411064e 0xc9c0c084ba81cb))) (q (q (w 0x9dc1978413063a 0x108c16e839b0392 0x8b40d58471047e 0x1840a8807b01ca) (w 0x33405c80a100a2 0x1ee21280f3019e 0x12050c0d101e9 0x1344050803b006a)) (q (w 0x108a03dc07b0566 0x24404f8325068a 0xac0e381d30052 0xc1c00a80cf03c2) (w 0x1ec15c80410142 0x56070824d0472 0x1b2014c37502b9 0x154052801f00e6))))) (q (q (q (q (w 0x7e13b822d04ce 0x100a015c1b10951 0xe1c0ff4015802a 0xb240c64041840a) (w 0x37a036c3170342 0x125c002407b82ce 0x2e602e81c88143 0xacc25040cd802a)) (q (w 0x37e0b983b681a3 0x52070c2b70851 0x8b406f40e580ba 0x67206fc1310356) (w 0x6a2079c0a7024a 0x111407940f584c2 0x49a079c21f014e 0x4ac0be8177031a))) (q (q (w 0xc9421140ff8156 0x4ae0e581d6824f 0xc9c20980cd024d 0x103421a8422819b) (w 0xe2c0958056824f 0x8b41d383ab087a 0x38418340578356 0xce414b40e1819a)) (q (w 0x13040d681ab0257 0xd2420c413d876e 0xd6407d802a82a3 0x1bc132826100f6) (w 0x15c1d9842b08e6 0x8fc020839b087a 0x103406884250356 0x9dc07280cd002a)))) (q (q (q (w 0x8b407081270432 0x33423484388057 0x37c0a9402b8056 0xac00a80e5019a) (w 0x540668150802b 0x33407f8412802b 0x10605f80ba8057 0x5dc05881290085)) (q (w 0x130c18c405782fa 0x52c11e816b04be 0x15c057804280f7 0x1bc25e8091001a) (w 0x3040d5846e8087 0x94420a823c80af 0xd8c1b484310742 0xa40d040af845a))) (q (q (w 0x52c03d816b0746 0x8e405b8043015e 0x108c0988145045a 0x11fa014c05d03aa) (w 0xd8c18584310352 0x8b40a583b7027a 0x8f407a823e8087 0xda421883a108fe)) (q (w 0x10203dc22d06c6 0xe8c1cd8375026e 0xce414b83cf0083 0x10c03d814d017e) (w 0x4c402b807100e6 0x17413b8253045a 0xa6015802907ee 0x97c060844b0479)))))))) (q (q (q (q (q (q (q (w 0xf741c9805d084a 0x106405b8225094e 0xfdc18182eb0846 0xe841e740438262) (w 0x4ac020407b86d2 0xd0c0a5814d017e 0x1061e781310746 0x104060807b0299)) (q (w 0x1cc0388131045a 0xfdc02e827704a6 0xac11680290086 0xbec20640298826) (w 0x10e26d840c8083 0x10a03dc2af0849 0x11a420340438052 0x100a014c0290086))) (q (q (w 0x40c201404382f6 0x2c622f8402815f 0x11b405782a50805 0x104c014802b0086) (w 0xae19384128053 0xb9423840298052 0x15e06081ab00ae 0xd8205bc26903d9)) (q (w 0xe8c1cf834304de 0x129c1fe40bb847a 0x35a05fc3ff080a 0x17402b40cd8202) (w 0x3460db82c680af 0x105a05cc0b90051 0x13a415a80b9086a 0x97c02e80ba81af)))) (q (q (q (w 0xc8c18b8319057a 0xad417f82eb084a 0x2ee191822d0832 0xa206fc2b509d1) (w 0x100406f83fb02ea 0x2ec05fc0bf07fa 0xefc11440bb85a6 0x5241b480ad0742)) (q (w 0x8b420684230262 0x106405c84250182 0x2ec0b5832301ae 0x35e22b84768177) (w 0x37e0c2845b0332 0x2ee16980bb017d 0x127415481010555 0xc8c16182eb05da))) (q (q (w 0xabc17f80bf855e 0x2ee05d832301c3 0x2da072c0b907d9 0xfd205bc223044a) (w 0x2ec1f884a701ca 0x2ec11680568177 0xc8c0708403084a 0x12c0ce405787ee)) (q (w 0x42c1bb80e9008a 0x56c1b8836d06aa 0x17c1a382d101b6 0x61409080010666) (w 0xa2025c147008b 0x2e4211405f8392 0x49c098824e8173 0x5cc0c284488177))))) (q (q (q (q (w 0x10a409081270176 0xfdc01480b9050a 0x81416783c28173 0xd5c1e340bb8426) (w 0x100a003c0070012 0x114a004c0570172 0x35c2424057814e 0x614224814a8173)) (q (w 0x4ec26c40d78262 0xe001804881c3 0xb2a024c2af0381 0x70c18c810508ba) (w 0x7ec18382a30966 0x9b418a82ef048a 0x396192830305d6 0x202001c1eb0005))) (q (q (w 0xbb40244081856a 0xf5421140498956 0x108a02fc2fb00be 0x2bc18140e98392) (w 0x3a401440af828a 0x8f41ce819681eb 0x43412f84290242 0x2bc1ea816b05d6)) (q (w 0xa40c2822d01ea 0x2bc19280e8815f 0x103426483dd0052 0xfa2057c00900be) (w 0x66c079806f0866 0x614211842904ee 0x1324057832501d3 0x106402f8029081a)))) (q (q (q (w 0x10d40e483f4815f 0x2dc08640fb87de 0xbac0e483f5015a 0x2de26483dd0606) (w 0x3cc037843307c5 0xc941fa82770336 0x61426483f9016e 0xa405783f101f6)) (q (w 0x17e02f840c815f 0x61405a80a50681 0x2d601484290242 0x30c23880db0179) (w 0xb8416e830d08fa 0x2f60cb8028816f 0x2b411582db05d1 0x30e19083e9059a))) (q (q (w 0x30c139829307d1 0x2dc05e8113023e 0xcbc1378139013a 0xe7c1c083750862) (w 0x6ac24d83a30736 0x5ac0148185045a 0xf54081830700f6 0x12402f80f5064a)) (q (w 0xc1a03dc1d50472 0x3d419281d50576 0x64c11f40b780f6 0x1c4197843d08ee) (w 0xebc1bb837900e6 0x8b421480bb032e 0x64411f40bd830a 0x10c421e8139013a)))))) (q (q (q (q (q (w 0x65c1bb837906da 0x2f413d827d045a 0x484214409d830a 0x2dc152816b013a) (w 0x17c07a832500f6 0x2405783f70052 0x5600a802880bf 0x11e41a7405f80be)) (q (w 0x2e40cc407b86a2 0x1440d18008813b 0x1032057c2fb00be 0x2bc01484c901d2) (w 0x103400f8424816f 0x7e11c80490052 0xfdc20680b50831 0x2dc0578423003e))) (q (q (w 0x5a41ea401f80be 0x2400f805f00a2 0x2b4198808c8053 0xa41ea82f101aa) (w 0x2400f805f00a2 0x31c0994009802a 0x37200ac2df029e 0x41c07b834d0036)) (q (w 0x7b200fc16d02e2 0x92a014c26b04e2 0x80414640138026 0x2be0de81ec80bf) (w 0x12c4187836f0859 0x2ba05ac277030a 0x2c00340b78462 0x12c0528446800f)))) (q (q (q (w 0x1c05d8073009a 0x9dc0908185016a 0x48422940078432 0x19c002400b8432) (w 0x89c0f6404b80c6 0x8a414a820d0316 0x136056832904da 0x2e61c78491029d)) (q (w 0x6ca05ec2c5060d 0x912061c14f026a 0x35618a84b30782 0x36e18b82d90349) (w 0x63425180470131 0x5dc04a8331000a 0x70c04d80db02fa 0x35413880ab0022))) (q (q (w 0xbac17780bf0316 0x11e236845d060e 0x25617582ef01a9 0x2661fb81730915) (w 0x2fe0c381150339 0x30424580c3071d 0xcbc218805e8187 0x356052841280bf)) (q (w 0x1202015c02b060d 0xeb4052818502e6 0x29424140db87ea 0x109406080dd82e6) (w 0x4c406d81850846 0x25412f8403049a 0x11204ac02b05fe 0x2ec06b80ed005e))))) (q (q (q (q (w 0x48403d807300e2 0x3040c280b5000e 0x108c212842904ee 0xc8c20c83f70806) (w 0x1032003c02b012a 0x104a003c00708c6 0x1c15d8323008e 0x9bc1c884548057)) (q (w 0x2641b18367065e 0xbe0608131057a 0x97c0b580d50901 0x1160ca8315062e) (w 0x11418483e108a9 0x3040c28277005e 0xfdc2118131084a 0x1c15d83230806))) (q (q (w 0xc8c234840d0056 0x1e07280070576 0xc44123402b817a 0x1a418282ef08be) (w 0x1c01583230576 0xae1c78450800f 0x24c046803900e9 0xbe05480330096)) (q (w 0x8f201cc1d102bd 0x2420e404585ce 0x45c08c8220808f 0x25626281c280f7) (w 0xa04cc32708cd 0x922001c27f015a 0x7e412440ad80ce 0x29c24740bb898a)))) (q (q (q (w 0x10bc14d823a814f 0x25408740bd887a 0x4e00b8012812b 0x2b200bc281015d) (w 0x73412d40ad8376 0x8bc0da848d0502 0xf423a40898112 0x9e41088288807b)) (q (w 0x12fc027800481ab 0x4241ae404f84aa 0x12cc027846a81af 0xb9c1e7404f845e) (w 0x10f41dd834300ba 0x9dc02f40db8766 0x3a624f812280bf 0x2f204ac0690129))) (q (q (w 0x7d406140bd8356 0x1ee03d811c8187 0x28207ac1730731 0x28609d806500c2) (w 0x17a07bc083099d 0x3ee1bb837f0882 0x10a2080c13b0601 0xdc24c410381fa)) (q (w 0x40e0818418820b 0xf6415380f70009 0x42618d8492820f 0x140a1823703d1) (w 0x21407b84d3001a 0x22617e8088801b 0x2e606081f50171 0x674075801f01d9))))))) (q (q (q (q (q (q (w 0x3041bc835103fa 0x1d4046401f8242 0x15e092805680eb 0x83a046c1090805) (w 0x82403a40f780de 0xa7a019c0a90066 0xb7416b829d042e 0x4b422a81890582)) (q (w 0xb3c197842f0772 0xddc1bc837d05a2 0x614090819d08b2 0xf12084c0a500eb) (w 0x137a085c219014a 0x4e1e8806b0026 0x1ae15081ef05ad 0x21e11b808704b1))) (q (q (w 0x12da057c0af0489 0x63c201410d83ba 0x44e09f8402821f 0x100a08ac1570805) (w 0x554201411782ca 0x1a603484028233 0x100a08ec1590805 0x194201406180c2)) (q (w 0x33e067840280cb 0x100a091c13b0805 0xcd420140d381a6 0x49e1da8402824b) (w 0x100a095c4870805 0xcec201412d82f2 0x44608884028267 0x100a09ac3950805)))) (q (q (q (w 0x138420141378996 0x38607084028273 0x33204ac0950805 0x28420140cd828a) (w 0x40608084028143 0x100a083c1070805 0x4c20140338066 0x9c07780e28027)) (q (w 0x1082013c09102c6 0x4ee20e80e38012 0x582033c067037d 0x45207cc0f90282) (w 0x10f4022413d85e2 0x4c407a404583ea 0x4f609e830281eb 0xc1c09e82ef0175))) (q (q (w 0x3fa09ec0690606 0xac40f140ff864e 0x12e401e81b9027f 0x34410581ec8283) (w 0x6e415882f303be 0x12e41188141007a 0x12bc1058028807b 0xac40ef40d1807a)) (q (w 0x12e4002803701a2 0x4fc0dc803d015a 0x6e425c8005006e 0x67a01bc03d015a) (w 0x5cc1b2403d80f6 0x346021811880f7 0x107209fc0e50275 0x4a4059414184ce))))) (q (q (q (q (w 0x4a617b81188167 0x18603081130229 0x902088c0850221 0x108208ac1ab0436) (w 0x4a412d41438132 0x96041808f004a 0x84049800f0009 0x47405580d10226)) (q (w 0x2ac082400f8086 0x10e00481428043 0x107201ac03507ed 0x3e00780690086) (w 0x91203cc0790929 0xc40ec81a70196 0x63405983e90146 0x440be8177019a))) (q (q (w 0x9dc10c80ab00da 0xabc21484230832 0x108400783f7000e 0xbb417580e50132) (w 0xc9c183846d05de 0x3e1cb8314800f 0x12003c0ff000d 0xbbc056809b0042)) (q (w 0x432008c00708da 0x3c18380110486 0xbac17780fd006e 0x1074193800708da) (w 0xdc20440078086 0x46c1af400f8816 0xf7c0cc819f0306 0xbec0114011817e)))) (q (q (q (w 0x8e10f80568043 0xfda018c2bf00d5 0xacc1fb4043856e 0x1ae15c83f680af) (w 0xfda01dc03b07ed 0x3bc1fb406d819e 0x26607883f68127 0xaea04dc0e701b1)) (q (w 0x1c20940ab81ce 0x24c26680048167 0xe2049c03b006a 0xbf411784ad041e) (w 0x15e02b84a48073 0x1201cc0850071 0x8617b82330042 0xc1205fc06d0201))) (q (q (w 0x10c18340cb80d6 0x8405d40cd8646 0x8623180690202 0x1ac23140bb81c2) (w 0x2640308004819f 0x12030c0350076 0x24201ac0350076 0x21408b403b8126)) (q (w 0xc44012808c8127 0x792012c13700d2 0x9d410a82870022 0xe403d840c8023) (w 0x20c048809f012e 0x18c0658035000a 0x13c23584b300a2 0x97c17c8141045e)))))) (q (q (q (q (q (w 0x18e0b380f8800b 0x5a041c2f90195 0x29401584250506 0x13c12e81a702e6) (w 0x97c0a080178242 0x161488429000a 0x2cc00284dd0845 0x8d401480ae800b)) (q (w 0xa3a015c22f041e 0x113423b404f81b6 0xde4008408d825e 0x114027828b01aa) (w 0x174052817301b6 0xe41b2840c8023 0x23c25f809700a2 0x2940b9807f0122))) (q (q (w 0xd603c80350166 0x10940d5805d0215 0x10a402b80b3083a 0x106426e8423006a) (w 0x29407b80f4806b 0x8bc17c80170052 0xac0554017830a 0x5c206808508c6)) (q (w 0x107200bc0b305f2 0x108c00b80b30022 0x10a4002803509ba 0x461ed80058832) (w 0x13740c280dd0845 0x2cc04180c10262 0x107402e81f2802f 0x27c00f81f50112)))) (q (q (q (w 0x109400b840d001a 0x1404180b30852 0xf2002c2910022 0xa340f8805f04c6) (w 0xda40fa844106f2 0x61c0c1801506c6 0x11ea006c173013a 0x5fa008c0a5088a)) (q (w 0x3ec10a80590616 0x11ec008807b070a 0x61413b80a502e6 0x5605a807300e2) (w 0xcbc00080d7063d 0x314029801d061a 0x3d41c28377018e 0x11ec06e807b01be))) (q (q (w 0x61409880a502e6 0xde412f80b8802f 0x9dc08f80a70712 0x30a00ec173014a) (w 0xc407580ed0036 0xdf421783530772 0x5cc0fe837906f6 0x6e0608121014a)) (q (w 0x9dc054802307d1 0x108c003841302e6 0x7e21480050842 0x118c03e800b0075) (w 0x864008840d0082 0x5cc002842104ee 0x106400384130852 0x108c0038413014a))))) (q (q (q (q (w 0x14210400b803e 0xdc00b84248023 0x5e002813b0166 0x2c008840d04ee) (w 0x6c01b8424803f 0x6e20e80cf03aa 0xef405384570119 0x1f406083eb01d2)) (q (w 0x9dc01b8427005e 0x2cc0ca81730036 0xbec004841d019e 0x136c01f83e68037) (w 0x7c00d80a50146 0x2e21180110016 0x2e0058005027d 0x2a008c0150819))) (q (q (w 0x2c02183070646 0x6e1d48406802b 0x2c19184690021 0x4600284210166) (w 0x7e00282770841 0x4400f80170831 0x12c00c800c802f 0xcc41f2808b00a2)) (q (w 0xbbc05680a5003a 0x11a4204800f0102 0x5400d801f0646 0x4400b82d30206) (w 0x107400284210016 0x108c026800a801b 0x1084004841d001a 0x2dc1c14005800a)))) (q (q (q (w 0xbe4012400b886e 0x4f2006c00508ce 0xdc007c0050646 0x3cc01983e88023) (w 0x1413b81850852 0x1401b80ba802b 0x1a40088015081a 0x4d2008c421000a)) (q (w 0x9b400580670006 0x1403480110846 0x38a001c00d0166 0x107c183400b894a) (w 0x2e00182b10016 0x2c21480030091 0xe001841c8017 0x4600480570841))) (q (q (w 0xdfc22083cd0831 0xf6c0088121033a 0x24210800b030a 0x103405980a50006) (w 0x4600281188017 0x48a00bc00500c9 0x140694019800a 0x76002810e8037)) (q (w 0x49a00fc0050249 0x140954023800a 0xa6002812c804b 0x382015c0050271) (w 0x14099402f800a 0xce00280b08063 0x32201ac0050129 0x140344037800a))))))))) (q (q (q (q (q (w 0xee00280a08073 0x4a01ec005020d 0x140364013800a 0x860028020807f) (w 0x182020c0050221 0x1405f4043800a 0x160028092808b 0x2e26e800b0845)) (q (w 0x2e00580e30005 0xa400f801b00c5 0xbf401780770082 0xa005c4210016) (w 0xda001c00b0012 0xb8c00082990696 0x154016842f017a 0x4541b583b300b6))) (q (q (w 0x294133821b055a 0xec12b40018356 0x1082004c2fd0062 0xc212400b801a) (w 0xfa403f83f2801b 0x107425280010086 0x2c00680830832 0x1c21184130842)) (q (w 0xc1415a84288003 0xa4420d400b85f2 0xc8c055400b8016 0xc0ea84a508ce) (w 0x23a005c0010016 0x21c0e781db002e 0x1d4139807f08c2 0xf404f80b3084a)))) (q (q (q (w 0xb4c17c84a50156 0x25c01340178006 0x21400280410012 0x5c20684a50032) (w 0x108c00582f90002 0xc4400e40018842 0x1ac18382ef0066 0x33421440058196)) (q (w 0xbbc01f80348013 0x2e00183050056 0x103a00bc4c90851 0xe4055801508c6) (w 0x400b8003001e 0xc4400940098012 0x8c01280110136 0xe00184690032))) (q (q (w 0x402380090825 0xe40024009800e 0x104a007c419000b 0x1bc1eb40118212) (w 0x10c146808f0762 0x294007800b0432 0x9dc0c28039000a 0x2e20980090002)) (q (w 0x413b80110019 0x82004c00b0012 0x14204800b808a 0x754005840c800b) (w 0xc2064005800a 0xe00480050072 0x1c00180470001 0x137421040018846))))) (w 0x39400040038002 0x402380028003 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2691909 : (runProg 5 (evenMask 217) (s2691909,get4 s2691909 0) p2691909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h14 h28 h44 h51 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h115 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have u124 := (R (R (R Z4151 u51 51) u60 60) u115 115)
  have u126 := (R (R (R Z4152 u51 51) u62 62) u115 115)
  have good : Claims4 f s2691909 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1961 37),Z4042,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z546 76),(R u79 Z2421 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u85 Z1107 85),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1553,Z3619,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z116 65),Z2034,(R (R Z4126 u51 51) u115 115),(R u65 Z116 65)⟩,⟨(R u14 Z791 14),(R (R Z2567 u52 52) u58 58),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1200,(R u63 (R Z3237 u59 59) 63),Z1200,Z1200⟩,⟨(R Z1655 u92 92),Z3713,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z2143 u44 44) u58 58),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z898,Z2766,Z898,Z898⟩,⟨(R u121 Z1274 121),Z3337,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1760 u97 97),Z3780,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u76 Z488 76),Z2330,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z970,(R u57 Z2925 57),Z970,Z970⟩,⟨(R Z1390 u92 92),Z3540,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z1869 u108 108),Z3886,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1983,Z4053,(R u1 Z43 1)⟩,⟨(R u79 Z557 79),(R (R Z2456 u44 44) u64 64),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u21 Z1142 21),Z3105,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u63 Z1566 63),Z3654,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z129 65),Z2054,(R (R Z4150 u51 51) u115 115),(R u65 Z129 65)⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z2588 u122 122),(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨Z1216,(R u126 Z3304 126),Z1216,Z1216⟩,⟨Z1723,Z3719,Z1723,Z1723⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2167 u108 108) u122 122),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z904 u17 17),(R u126 Z2797 126),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3488,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1770,Z3833,Z1770,Z1770⟩⟩,⟨⟨(R u76 Z501 76),(R u126 Z2358 126),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1010 u28 28),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u85 Z1487 85),Z3569,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z1891 101),(R (R Z3911 u51 51) u115 115),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2016,Z4067,(R u65 Z65 65)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z2484 u108 108),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u85 Z1166 85),(R u126 Z3200 126),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u79 Z1591 79),Z3665,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨Z160,(R u121 Z2096 121),Z160,Z160⟩,⟨(R u79 Z813 79),(R u124 Z2687 124),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u57 Z1239 57),Z3318,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1732,Z3758,Z1732,Z1732⟩⟩,⟨⟨Z459,(R (R Z2193 u44 44) u59 59),Z459,Z459⟩,⟨Z924,(R u63 Z2815 63),Z924,Z924⟩,⟨Z1331,Z3509,Z1331,Z1331⟩,⟨(R (R Z1814 u97 97) u115 115),Z3866,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩⟩,⟨⟨Z528,(R u126 Z2372 126),Z528,Z528⟩,⟨Z1031,(R u121 Z2938 121),Z1031,Z1031⟩,⟨Z1511,Z3577,Z1511,Z1511⟩,⟨(R u37 Z1907 37),Z4022,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨Z88,Z2028,(R (R Z4107 u51 51) u115 115),Z88⟩,⟨(R u79 Z771 79),Z2548,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨Z1191,(R u126 (R Z3207 u122 122) 126),Z1191,Z1191⟩,⟨(R (R Z1629 u28 28) u64 64),Z3689,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z178 76),Z2117,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z883,(R u124 Z2693 124),Z883,Z883⟩,⟨(R u57 Z1251 57),Z3327,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1752,Z3763,Z1752,Z1752⟩⟩,⟨⟨(R u14 Z476 14),(R Z2219 u108 108),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z932 u81 81),Z2898,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3519,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3881,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z542 76),(R u63 Z2390 63),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 (R u121 Z3028 121) 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u126 Z1533 126),Z3615,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u101 Z1936 101),Z4030,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u37 Z1970 37),(R (R Z4043 u51 51) u115 115),(R u65 Z25 65)⟩,⟨(R u76 Z547 76),(R u79 Z2426 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u85 Z1109 85),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u63 Z1557 63),Z3620,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z117 65),Z2042,(R (R Z4134 u51 51) u115 115),(R u65 Z117 65)⟩,⟨(R u14 Z792 14),Z2579,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨Z1201,(R u126 (R u124 Z3301 124) 126),Z1201,Z1201⟩,⟨(R Z1657 u92 92),Z3715,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z190,Z2161,Z190,Z190⟩,⟨Z899,(R u126 Z2790 126),Z899,Z899⟩,⟨(R u121 Z1277 121),Z3339,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1761 u97 97),Z3826,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u76 Z489 76),(R u14 Z2333 14),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z985 u81 81) u115 115),(R u57 Z2926 57),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R Z1391 u92 92),Z3563,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z1870 u108 108),Z3900,(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1985 101),Z4057,(R u1 Z44 1)⟩,⟨(R (R u76 Z613 76) u108 108),(R (R Z2458 u44 44) u64 64),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1154,(R u63 (R u57 Z3117 57) 63),Z1154,Z1154⟩,⟨(R u63 Z1571 63),Z3656,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z130 65),Z2057,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z2589 u122 122),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1219,(R u124 Z3307 124),Z1219,Z1219⟩,⟨Z1726,Z3721,Z1726,Z1726⟩⟩,⟨⟨Z358,(R (R Z2169 u108 108) u122 122),Z358,Z358⟩,⟨(R Z906 u17 17),(R Z2802 u117 117),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3495,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1774,Z3835,Z1774,Z1774⟩⟩,⟨⟨Z505,(R u126 Z2361 126),Z505,Z505⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2935 121),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1500,Z3570,Z1500,Z1500⟩,⟨(R u101 Z1895 101),Z3914,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2017,(R (R Z4072 u51 51) u115 115),(R u65 Z69 65)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z2486 u108 108),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1182,(R u126 Z3204 126),Z1182,Z1182⟩,⟨(R u79 Z1596 79),Z3668,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z2100 121),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u76 Z820 76),(R u124 Z2688 124),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u57 Z1242 57),Z3321,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1734 u33 33),Z3759,(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z2194 u44 44) u59 59),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z927,Z2859,Z927,Z927⟩,⟨(R (R Z1336 u92 92) u122 122),Z3510,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z1817 u97 97) u115 115),Z3868,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩⟩,⟨⟨Z532,Z2382,Z532,Z532⟩,⟨(R Z1039 u92 92),(R u121 Z2942 121),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u14 Z1512 14),Z3578,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u37 Z1913 37),Z4024,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2029,Z4110,(R u1 Z91 1)⟩,⟨(R u79 Z772 79),(R (R Z2562 u52 52) u58 58),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨Z1193,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1193,Z1193⟩,⟨(R Z1630 u64 64),Z3707,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z2138 u44 44) u58 58),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z894,(R Z2696 u115 115),Z894,Z894⟩,⟨(R u121 Z1265 121),Z3328,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1753,Z3764,Z1753,Z1753⟩⟩,⟨⟨(R u14 Z477 14),(R Z2220 u108 108),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z941,Z2909,Z941,Z941⟩,⟨(R (R Z1363 u28 28) u59 59),Z3521,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z1854,Z3882,Z1854,Z1854⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R u63 Z2394 63),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1076,(R u124 (R u121 Z3029 121) 124),Z1076,Z1076⟩,⟨(R u126 Z1539 126),Z3616,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u101 Z1937 101),Z4034,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1971 37),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u76 Z548 76),Z2435,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u85 Z1111 85),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u63 Z1560 63),Z3641,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z118 65),Z2048,(R (R Z4141 u51 51) u115 115),(R u65 Z118 65)⟩,⟨(R u14 Z793 14),Z2580,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1202,(R u126 (R u124 Z3302 124) 126),Z1202,Z1202⟩,⟨(R Z1658 u92 92),Z3716,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R Z2164 u108 108) u122 122),(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,⟨Z901,(R u126 Z2794 126),Z901,Z901⟩,⟨Z1288,Z3341,Z1288,Z1288⟩,⟨(R Z1763 u97 97),Z3829,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u76 Z499 76),Z2340,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z988 u81 81) u115 115),(R u57 Z2927 57),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z1392 u92 92),Z3564,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3902,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1986 101),(R (R Z4058 u51 51) u115 115),(R u65 Z63 65)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R (R Z2460 u44 44) u64 64),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R u85 Z1156 85),(R u63 (R u57 Z3118 57) 63),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u79 Z1582 79),Z3658,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨Z148,(R u57 Z2067 57),Z148,Z148⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z2592 u122 122),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1222,(R u124 Z3308 124),Z1222,Z1222⟩,⟨Z1727,Z3722,Z1727,Z1727⟩⟩,⟨⟨(R u1 Z408 1),Z2170,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z920,Z2806,Z920,Z920⟩,⟨(R (R Z1312 u28 28) u58 58),Z3500,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1796,Z3854,Z1796,Z1796⟩⟩,⟨⟨(R Z510 u78 78),(R u126 Z2367 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2936 121),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1501,Z3572,Z1501,Z1501⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4017,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2022,Z4075,(R u65 Z70 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z2487 u108 108),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1187,(R u126 (R Z3205 u122 122) 126),Z1187,Z1187⟩,⟨Z1606,Z3670,Z1606,Z1606⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z2102 121),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u76 Z821 76),(R u124 Z2690 124),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u57 Z1245 57),Z3322,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1749,Z3760,Z1749,Z1749⟩⟩,⟨⟨(R u14 Z466 14),(R Z2217 u108 108),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z929,(R (R Z2884 u52 52) u64 64),Z929,Z929⟩,⟨(R (R Z1337 u92 92) u122 122),Z3512,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1818,Z3875,Z1818,Z1818⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R u63 Z2385 63),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1041 u92 92),(R u121 Z2943 121),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u14 Z1514 14),Z3579,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u101 Z1932 101),Z4025,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2030,(R (R Z4117 u51 51) u115 115),(R u1 Z102 1)⟩,⟨(R u79 Z775 79),(R (R Z2563 u52 52) u58 58),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1196,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1196,Z1196⟩,⟨(R (R Z1631 u28 28) u64 64),Z3708,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z2140 u44 44) u58 58),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z896,Z2753,Z896,Z896⟩,⟨(R u121 Z1268 121),Z3331,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1755,Z3774,Z1755,Z1755⟩⟩,⟨⟨(R u14 Z478 14),(R Z2221 u108 108),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z962 u17 17) u51 51),(R u57 Z2923 57),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3524,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1860,Z3883,Z1860,Z1860⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u63 Z2399 63),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u21 Z1083 21),(R u121 Z3041 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u126 Z1541 126),Z3617,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u101 Z1939 101),Z4038,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u37 Z1974 37),Z4050,(R u1 Z37 1)⟩,⟨(R u79 Z551 79),Z2444,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u21 Z1140 21),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u63 Z1562 63),Z3652,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z128 65),Z2051,Z4144,(R u65 Z128 65)⟩,⟨Z797,Z2583,Z797,Z797⟩,⟨Z1213,(R u126 (R u124 Z3303 124) 126),Z1213,Z1213⟩,⟨Z1712,Z3718,Z1712,Z1712⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2166 u108 108) u122 122),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z903,(R u126 Z2796 126),Z903,Z903⟩,⟨Z1305,Z3385,Z1305,Z1305⟩,⟨Z1765,Z3830,Z1765,Z1765⟩⟩,⟨⟨(R u76 Z500 76),(R u14 Z2342 14),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z989,(R u57 Z2928 57),Z989,Z989⟩,⟨(R u21 Z1456 21),Z3568,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1889 101),Z3903,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1995 101),Z4061,(R u65 Z64 65)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z2461 u44 44) u64 64),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u85 Z1157 85),(R u126 (R u121 Z3137 121) 126),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u79 Z1587 79),Z3661,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨Z157,(R u121 Z2093 121),Z157,Z157⟩,⟨(R u79 Z811 79),(R u124 Z2684 124),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1235,Z3317,Z1235,Z1235⟩,⟨Z1729,Z3756,Z1729,Z1729⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2191 u44 44) u59 59),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z923,(R u63 Z2814 63),Z923,Z923⟩,⟨(R (R Z1314 u28 28) u58 58),Z3508,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1800,Z3861,Z1800,Z1800⟩⟩,⟨⟨Z512,(R u126 Z2369 126),Z512,Z512⟩,⟨Z1025,(R u121 Z2937 121),Z1025,Z1025⟩,⟨(R u14 Z1503 14),Z3575,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u37 Z1906 37),Z4018,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2025,Z4105,(R u65 Z71 65)⟩,⟨(R u79 Z760 79),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),(R u79 Z760 79),(R u79 Z760 79)⟩,⟨Z1190,(R u126 (R Z3206 u122 122) 126),Z1190,Z1190⟩,⟨(R (R Z1628 u28 28) u64 64),Z3680,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z176 76),(R u121 Z2106 121),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z822 76),(R u124 Z2691 124),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u57 Z1248 57),Z3325,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1750,Z3762,Z1750,Z1750⟩⟩,⟨⟨Z469,(R Z2218 u108 108),Z469,Z469⟩,⟨(R Z930 u81 81),(R (R Z2885 u52 52) u64 64),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3514,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3880,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z541 76),(R u63 Z2388 63),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2944 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u126 Z1530 126),Z3614,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u101 Z1934 101),(R (R Z4027 u51 51) u115 115),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2031,Z4120,(R u1 Z103 1)⟩,⟨Z777,(R (R Z2565 u52 52) u58 58),Z777,Z777⟩,⟨Z1199,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1199,Z1199⟩,⟨(R (R Z1632 u28 28) u64 64),Z3712,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z2141 u44 44) u58 58),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z897,Z2765,Z897,Z897⟩,⟨(R u121 Z1271 121),Z3333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1758,Z3776,Z1758,Z1758⟩⟩,⟨⟨Z479,Z2329,Z479,Z479⟩,⟨Z967,(R u57 Z2924 57),Z967,Z967⟩,⟨(R Z1388 u92 92),Z3525,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z1868 u108 108),Z3885,(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u79 Z2417 79),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u85 Z1103 85),(R u124 (R (R Z3099 u108 108) u122 122) 124),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u126 Z1544 126),Z3618,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u37 Z1959 37),Z4041,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2691909 ok2691909)
