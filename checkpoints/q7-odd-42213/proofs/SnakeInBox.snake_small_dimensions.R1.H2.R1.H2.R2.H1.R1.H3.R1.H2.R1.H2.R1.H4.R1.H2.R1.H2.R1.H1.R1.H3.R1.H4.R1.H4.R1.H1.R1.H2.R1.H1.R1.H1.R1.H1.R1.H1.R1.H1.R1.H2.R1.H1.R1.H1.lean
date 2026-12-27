import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963377180726) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 119311039013001) (lf 1080992019110232232)) (node (lf 110512261111943) (lf 11215908654132681310224) (lf 101553901283135817486237712) (lf 67076786634802)) (node (lf 99516071190661) (lf 4501284810151336230938) (lf 999917878962176150) (lf 3211543)) (node (lf 53330676293649) (lf 46734412161093) (lf 6510215200) (lf 3162463))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 5436448837) (lf 62129856897071)) (node (lf 9731940485) (lf 132503030800529) (lf 132505178546321) (lf 17114816699)) (node (lf 10256777044238822162438) (lf 12953559227) (lf 1008925627905540248) (lf 3227941)) (node (lf 29139809902597) (lf 125908377247941) (lf 194620404039779) (lf 3342703))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 7449747535) (lf 140203773255855)) (node (lf 44533509529617) (lf 12282388627) (lf 14698586323) (lf 140204578824383)) (node (lf 2147688456) (lf 11732696719620923932726) (lf 14832853205) (lf 3211569)) (node (lf 125906229436549) (lf 12027664488512367419398) (lf 1062977070777794724) (lf 92369177608216))) (node (node (lf 40133315338245) (lf 11745419407) (lf 8781650092566125265038) (lf 132507192074449)) (node (lf 10134659219) (lf 34088551858214) (lf 990910679573217476) (lf 3187075)) (node (lf 12550627475) (lf 35738356260897) (lf 12913288357382577635406) (lf 3342661)) (node (lf 100617059377319) (lf 1035945575865442438) (lf 1044962122311188646) (lf 1736788)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 26391030841352) (lf 8560262138234951729288) (lf 7584194637)) (node (lf 92919001325701) (lf 132503030849705) (lf 114912858284177) (lf 1859795)) (node (lf 14295408773) (lf 12819325083) (lf 123709622509781) (lf 3326231)) (node (lf 10805780625) (lf 46734143692805) (lf 141302345474265) (lf 3342687))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 14832771277) (lf 69826438291503)) (node (lf 112711552868493) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 8188166204)) (node (lf 118207768879239) (lf 12953559213) (lf 549490837693284378) (lf 3211559)) (node (lf 1315079681179164676) (lf 954875284611965060) (lf 59930162520101) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 139653010145376) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 7449862223) (lf 1144045712428351662)) (node (lf 114910844690577) (lf 32988906012708) (lf 14698569875) (lf 1153061709118423230)) (node (lf 119307280507017) (lf 106115691405495) (lf 14832804045) (lf 3178813)) (node (lf 1368103) (lf 127007486189767) (lf 56631493189671) (lf 116558433779736))) (node (node (lf 22541666230281) (lf 16040452239) (lf 62128917192783) (lf 9445818464107210014928)) (node (lf 14161207443) (lf 100617327796375) (lf 990910679573102740) (lf 3260675)) (node (lf 12684894349) (lf 35738289143840) (lf 140202833862871) (lf 3342663)) (node (lf 127005875314855) (lf 44535120453641) (lf 128108608659657) (lf 1884262)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 745549) (lf 132507057823917)) (node (lf 110511187435657) (lf 106114751766697) (lf 123709085556937) (lf 2056315)) (node (lf 30238247673875) (lf 9224227824150620029082) (lf 123709622509721) (lf 3326235)) (node (lf 15100813457) (lf 11953868503918762827780) (lf 9445746397716005191888) (lf 3342691))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 15906480325) (lf 140203907735783)) (node (lf 1216014783430647814) (lf 3557187603) (lf 5839167571) (lf 69827243663423)) (node (lf 819738705199775878) (lf 69823350956091) (lf 14832853147) (lf 3326247)) (node (lf 95119098552453) (lf 47834058006599) (lf 59380406698020) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 14966989007) (lf 62129722499121)) (node (lf 7674638256168252850316) (lf 103366241173668) (lf 696402) (lf 141304358904001)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 69825498701915) (lf 3162431)) (node (lf 56628540153895) (lf 127007083520135) (lf 56631426072614) (lf 126454038577176))) (node (node (lf 79790579942186610048679940) (lf 26941189333009) (lf 44535388905489) (lf 9445818464106941382832)) (node (lf 99516071190675) (lf 100617260679318) (lf 47834326425623) (lf 3350935)) (node (lf 990879889287708812) (lf 141300197744801) (lf 1008928926708973774) (lf 3293515)) (node (lf 127005338427527) (lf 40136872591368) (lf 128108608430249) (lf 116559507521576)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 1794253) (lf 130307430383788)) (node (lf 7379454317793297612932) (lf 132504104607917) (lf 123709085556881) (lf 8523833435)) (node (lf 47832447000599) (lf 4094124085) (lf 119311307448473) (lf 3293473)) (node (lf 123708011454617) (lf 125907840344261) (lf 9445746397715736690848) (lf 3342701))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 8707854109071898083468) (lf 140203907735727)) (node (lf 113261375783055) (lf 12282405043) (lf 5839151123) (lf 69827176415294)) (node (lf 18143619768329) (lf 69823216705591) (lf 16846119067) (lf 3260715)) (node (lf 125905424130181) (lf 47833655336967) (lf 1062977070778040516) (lf 126453501706256))) (node (node (lf 22541666164743) (lf 12819243183) (lf 16040714439) (lf 62129789599792)) (node (lf 1812127763) (lf 103366241058964) (lf 119311307530389) (lf 141304291786944)) (node (lf 972865490711117960) (lf 1144019871287689390) (lf 69825364451415) (lf 3350935)) (node (lf 56628540137479) (lf 127008023044231) (lf 128108608413863) (lf 1474612))) (node (node (lf 92918464454791) (lf 35737416572945) (lf 53331750363153) (lf 1007667)) (node (lf 117110136283283) (lf 4228358203) (lf 47834259308566) (lf 3326217)) (node (lf 1318945) (lf 9445602264933595480224) (lf 53332689952801) (lf 3293521)) (node (lf 1035927981531652230) (lf 119310502125765) (lf 132506789159081) (lf 116560312827956))))) (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 8560262142083443769540) (lf 1080992018976014504)) (node (lf 84122371432581) (lf 11216124826914795094032) (lf 101553901350691461298487312) (lf 2056419)) (node (lf 117108257235077) (lf 12819341499) (lf 972895731106496662) (lf 3227927)) (node (lf 1297071879269580816) (lf 55530505183301) (lf 123710025212121) (lf 3211615))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 7315529805) (lf 69826572574799)) (node (lf 95117487743109) (lf 132504104607889) (lf 132506252353681) (lf 16846119099)) (node (lf 100615582834835) (lf 12685107381) (lf 1008925627771322520) (lf 3309861)) (node (lf 55528894308389) (lf 117111747289221) (lf 15504023779) (lf 3252619))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 6375989319) (lf 1144046262788341966)) (node (lf 2951695233922430500872) (lf 12550824083) (lf 14295916691) (lf 140203773386943)) (node (lf 88520954929301) (lf 11732696719620923932718) (lf 123709890928845) (lf 3244337)) (node (lf 810742502202318980) (lf 12027736546106405347334) (lf 1892455) (lf 100065759117336))) (node (node (lf 22541666164741) (lf 16040452263) (lf 1712209) (lf 132507057660081)) (node (lf 12013707411) (lf 34088551858198) (lf 990910679573217428) (lf 3195139)) (node (lf 14698111123) (lf 35738356162593) (lf 123710025195735) (lf 3211591)) (node (lf 96218610196615) (lf 1646665) (lf 1071984270166769830) (lf 1753174)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 26391030824968) (lf 8560262142083443769480) (lf 7315693645)) (node (lf 110511187370117) (lf 106114751783057) (lf 132506252353743) (lf 1859763)) (node (lf 14295670933) (lf 16845889723) (lf 119311441764553) (lf 3195163)) (node (lf 12953329817) (lf 55530236715013) (lf 141302345474257) (lf 3162467))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 15906513101) (lf 13503521126143398363182)) (node (lf 13758472325) (lf 1466419) (lf 8855446076609906933904) (lf 999484)) (node (lf 118209782161559) (lf 12685058221) (lf 14967087323) (lf 3227943)) (node (lf 1315106069458231300) (lf 1026932878649892996) (lf 55531981545509) (lf 1179664))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 7449731087) (lf 1974385)) (node (lf 6493974569610265067656) (lf 4026966066) (lf 981902380739747986) (lf 1153061708313116862)) (node (lf 119307280490633) (lf 140200686117051) (lf 1008927827197329612) (lf 3195197)) (node (lf 30239724216359) (lf 113812943986823) (lf 61029808136231) (lf 117657945423896))) (node (node (lf 40133852274697) (lf 8781505959783715618958) (lf 53331750412305) (lf 9445818464107210014896)) (node (lf 14161240211) (lf 105015642742935) (lf 1761367) (lf 3293443)) (node (lf 14832607393) (lf 35738289045536) (lf 140202833862863) (lf 3162443)) (node (lf 127004935774343) (lf 44535120437257) (lf 128108608659625) (lf 1966192)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 745551) (lf 132507057627309)) (node (lf 110512261177481) (lf 97318390276241) (lf 132505178579145) (lf 1040507)) (node (lf 47830433718291) (lf 1548349) (lf 119311441666201) (lf 3178785)) (node (lf 15101075617) (lf 11953940561512800755716) (lf 8302034753247350751392) (lf 3178861))) (node (node (node (lf 1543577607) (lf 126458065109076) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 13758931085) (lf 132507192058063)) (node (lf 96216999387271) (lf 3959873587) (lf 6107603027) (lf 69826438225983)) (node (lf 963853893275631750) (lf 35738356211759) (lf 14967070931) (lf 3162411)) (node (lf 125905692598437) (lf 56630151028807) (lf 55531914428452) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 139653412798566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 16040730831) (lf 62129789829200)) (node (lf 7674638256168252850312) (lf 103366241173652) (lf 5704925252) (lf 141304358772929)) (node (lf 972865490711134356) (lf 140200551866551) (lf 53332690001999) (lf 3211583)) (node (lf 56627600613383) (lf 127008023109831) (lf 60480052314150) (lf 131951596797976))) (node (node (lf 79791760533807327459983364) (lf 62125695688745) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 117108257235091) (lf 104465886920854) (lf 52232641372183) (lf 3178761)) (node (lf 990895282853200020) (lf 869299194305052832) (lf 1144037465621479630) (lf 3342667)) (node (lf 127005875298439) (lf 43985364631560) (lf 132506789388489) (lf 117659019165736)))) (node (node (node (node (lf 306264566675865605) (lf 126456722931776) (lf 306264566675865605) (lf 306264566675865605)) (lf 1044931881915957412) (lf 1794255) (lf 1957999)) (node (lf 7379454317793767399558) (lf 132503030833297) (lf 132505178579089) (lf 8523833403)) (node (lf 47832446984211) (lf 4362575925) (lf 123709622395033) (lf 3326241)) (node (lf 123708011454609) (lf 125908377215173) (lf 9445746396616225063072) (lf 3211631))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 1695823) (lf 140203773452495)) (node (lf 113261375774854) (lf 12550840499) (lf 6107586579) (lf 69826371108926)) (node (lf 2147688470) (lf 69823216672815) (lf 9224371956933029675162) (lf 3309867)) (node (lf 99517413499013) (lf 56629748359175) (lf 1062977070778040484) (lf 131951059927056))) (node (node (lf 40133852209159) (lf 11879702671) (lf 13893165199) (lf 62129655382064)) (node (lf 3422740499) (lf 1499191) (lf 121510330785941) (lf 141304291655872)) (node (lf 1269787) (lf 1144019321196298414) (lf 69825364418639) (lf 3178821)) (node (lf 10846928735012546469894) (lf 963883583378350214) (lf 131407143297191) (lf 1490998))) (node (node (lf 110510650499207) (lf 62126769446953) (lf 62127843385361) (lf 811091)) (node (lf 10268876933) (lf 4094124083) (lf 51682885550102) (lf 3195149)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 6510329936) (lf 3162451)) (node (lf 1384489) (lf 119311039013063) (lf 1080992019110461640) (lf 117659824472116))))) (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 26391030841380) (lf 7969930299079227113608) (lf 1941613)) (node (lf 92918464454789) (lf 11216124835161333678096) (lf 123709085573321) (lf 2056403)) (node (lf 117110136316053) (lf 12685107355) (lf 999917878962077846) (lf 3277079)) (node (lf 1297089471455625232) (lf 42336097181701) (lf 141302345490653) (lf 3293535))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 7315497029) (lf 69826572574767)) (node (lf 11611021453) (lf 8855301943827497320616) (lf 8855446076609906966728) (lf 139654822838458)) (node (lf 118207768879251) (lf 106115557138605) (lf 1794139) (lf 3326245)) (node (lf 55528088969221) (lf 125907840311429) (lf 1876069) (lf 3187075))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 7449731143) (lf 1080995317645164718)) (node (lf 114909770817679) (lf 1482805) (lf 14698602707) (lf 1153061709118554334)) (node (lf 119307280507029) (lf 11732696719620923899950) (lf 15101305045) (lf 3309873)) (node (lf 1026915284316102788) (lf 12027736550504854511622) (lf 61029808365639) (lf 105563317338136))) (node (node (lf 40133852209157) (lf 12819226767) (lf 53331750412361) (lf 141303419314385)) (node (lf 14161191059) (lf 30239925518358) (lf 972894631594852500) (lf 3227907)) (node (lf 119859250946194) (lf 35738221944865) (lf 140202833862875) (lf 3227975)) (node (lf 127005338443943) (lf 44535120453701) (lf 1071983720075411622) (lf 1835104)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 8560262142083443753096) (lf 1639371844329701452)) (node (lf 110512261111941) (lf 132504104607919) (lf 123709085573265) (lf 1728691)) (node (lf 117110136283269) (lf 12550824091) (lf 119311441764505) (lf 3277083)) (node (lf 15100813465) (lf 55531042086981) (lf 141302345441489) (lf 3228003))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 14027432077) (lf 13503584177088541343790)) (node (lf 13758734477) (lf 3691421747) (lf 8855446076609772716176) (lf 884796)) (node (lf 118209782145171) (lf 1564735) (lf 14832853203) (lf 3260711)) (node (lf 1315106070263537668) (lf 1026937276964839556) (lf 59930162274341) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 131956697071716) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 4058707078566841466894) (lf 62129856946257)) (node (lf 7674566190327676371080) (lf 3557179428) (lf 1744981) (lf 1148555359906676926)) (node (lf 119307817394313) (lf 106115691372719) (lf 1826911) (lf 3244349)) (node (lf 56628003282983) (lf 127008023060679) (lf 60480052543558) (lf 123155503644696))) (node (node (lf 40134926016521) (lf 1450033) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 7748434236364146507923) (lf 104465887019174) (lf 52232641470535) (lf 3318163)) (node (lf 14832279693) (lf 35738154827808) (lf 140202699612375) (lf 3195211)) (node (lf 100617059360903) (lf 43985364631620) (lf 132506789404873) (lf 2080894)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 128104984289445) (lf 181425459019852) (lf 130307497500845)) (node (lf 110512261243017) (lf 132503030833321) (lf 114912724066449) (lf 1007707)) (node (lf 30238247673863) (lf 35738222026805) (lf 123709622493385) (lf 3211553)) (node (lf 106113677861009) (lf 11953940565911115702276) (lf 9445746397716005191840) (lf 3195245))) (node (node (node (lf 2617319431) (lf 131955623329876) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 15906611405) (lf 132507192058031)) (node (lf 113809185431687) (lf 3691405331) (lf 5704933395) (lf 69827176546398)) (node (lf 963870385950048390) (lf 69823350956087) (lf 14967070875) (lf 3195179)) (node (lf 99517145063557) (lf 43435608825863) (lf 59380406452260) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 4058562945784431820814) (lf 14027448463) (lf 62129789829168)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 696388) (lf 141303419248833)) (node (lf 972861642219094152) (lf 140200551833775) (lf 69825498701911) (lf 3277119)) (node (lf 30239724199943) (lf 118211393151111) (lf 131407277777095) (lf 139648178307096))) (node (node (lf 79791760605864921497911300) (lf 62126769446959) (lf 53331750395921) (lf 1007715)) (node (lf 12147925139) (lf 855784546461073558) (lf 51682885648454) (lf 3211529)) (node (lf 990895282853200012) (lf 1153027620231151792) (lf 1144036915530088654) (lf 3211601)) (node (lf 819750800968704134) (lf 43985364615176) (lf 132506789388457) (lf 123156577386536)))) (node (node (node (node (lf 9463472261) (lf 131954281152576) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 14631420108) (lf 69826572574823)) (node (lf 7379454317793767399556) (lf 106114751733905) (lf 132506252353737) (lf 8255135803)) (node (lf 47832446984199) (lf 1423172670715281460) (lf 1008925627905638600) (lf 3178789)) (node (lf 1008911880453030032) (lf 117111478853765) (lf 1859683) (lf 3285391))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 5436465223) (lf 140203773452463)) (node (lf 1187857) (lf 12148170899) (lf 12470404365078758055954) (lf 141304358887615)) (node (lf 1677901832) (lf 11732417495893935570990) (lf 123709890978005) (lf 3326251)) (node (lf 125906229502117) (lf 56630687948871) (lf 1044961022799544484) (lf 139647641436176))) (node (node (lf 40134925950983) (lf 16040468655) (lf 16040845519) (lf 141303419363565)) (node (lf 5570224147) (lf 34638307680279) (lf 117112149942421) (lf 141303352131776)) (node (lf 155035032051730) (lf 1581121) (lf 12913153249393756520526) (lf 3227973)) (node (lf 10847144907794660253702) (lf 1035941177416278150) (lf 1071984270166999238) (lf 1572928))) (node (node (lf 92919001325703) (lf 62125695639569) (lf 62128917192721) (lf 811059)) (node (lf 12147957909) (lf 8254890043) (lf 119311441649815) (lf 3293455)) (node (lf 53328528744465) (lf 1153027620096835744) (lf 6510329888) (lf 3227987)) (node (lf 26940786663461) (lf 119310502125705) (lf 1080992019110461608) (lf 139650057355316))))) (node (node (node (node (node (lf 141838207991812) (lf 123157516910646) (lf 141838207991812) (lf 141838207991812)) (lf 22542538801160) (lf 8560226109437932765320) (lf 7584194661)) (node (lf 110510650499205) (lf 106114751783081) (lf 132505178595529) (lf 2056371)) (node (lf 12147925125) (lf 16845873339) (lf 999917328870719638) (lf 3293463)) (node (lf 1297089473536073744) (lf 55531042054213) (lf 141302345490649) (lf 3318163))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 19998916654) (lf 14027432133) (lf 69826438291535)) (node (lf 13758505101) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 999532)) (node (lf 100615582834823) (lf 12953559221) (lf 6376087635) (lf 3162407)) (node (lf 55528894275589) (lf 125908377182341) (lf 59930162520133) (lf 3219847))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 4228259887) (lf 5302181903) (lf 1144046262788145326)) (node (lf 114910844559501) (lf 33538661834789) (lf 14430134419) (lf 1153061709118554302)) (node (lf 88520954929289) (lf 11732696719070832541742) (lf 15101305037) (lf 3227955)) (node (lf 1026919682631049348) (lf 118211393167559) (lf 61029808365607) (lf 109961363914776))) (node (node (lf 40134925950981) (lf 16040583343) (lf 62127843434569) (lf 132506789224625)) (node (lf 10403111059) (lf 34088551759894) (lf 990909030104334484) (lf 3252619)) (node (lf 14832607387) (lf 35738289143856) (lf 123710025162959) (lf 3293511)) (node (lf 100616656707719) (lf 40136939708425) (lf 132506789404901) (lf 1867876)))) (node (node (node (node (lf 9798992004) (lf 139650191573046) (lf 9798992004) (lf 9798992004)) (lf 92919941079177) (lf 647245) (lf 132507057823949)) (node (lf 92919001391241) (lf 132503030849681) (lf 132505178595473) (lf 137454121795762)) (node (lf 1237015) (lf 16845856923) (lf 123709622509769) (lf 3293467)) (node (lf 12953329809) (lf 55531042021381) (lf 123709622460577) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 117661971955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12483674284) (lf 14832738501) (lf 13503584176538181550126)) (node (lf 918828891648401540) (lf 3959857203) (lf 1728595) (lf 2089087)) (node (lf 118209782145159) (lf 35738356244535) (lf 16846135515) (lf 3309863)) (node (lf 99517413531813) (lf 1630279) (lf 59380406698052) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 139653278580836) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 14027448519) (lf 62129856946225)) (node (lf 7674638247921714299016) (lf 4026966052) (lf 5704925252) (lf 141304358904033)) (node (lf 720660063086346376) (lf 140200686117047) (lf 53332690034775) (lf 3277117)) (node (lf 30239321546759) (lf 118210990497927) (lf 60480052543526) (lf 125354526933016))) (node (node (lf 40134926082057) (lf 35737416622121) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 10268876947) (lf 104465887019158) (lf 52232641470487) (lf 3326211)) (node (lf 846764701211852940) (lf 141300197744829) (lf 140202699579599) (lf 3244363)) (node (lf 127005875364007) (lf 360328107062231048) (lf 132506789404841) (lf 105564391079976)))) (node (node (node (node (lf 2483134469) (lf 123158187999296) (lf 2483134469) (lf 2483134469)) (lf 128104447385737) (lf 1695949) (lf 131957301805228)) (node (lf 7379454313395251101828) (lf 106114751766673) (lf 132506252353741) (lf 1007675)) (node (lf 47830433718279) (lf 4362575931) (lf 123709622493337) (lf 3244321)) (node (lf 123705863905425) (lf 117111747322053) (lf 9445746397716005126304) (lf 3309933))) (node (node (node (lf 4764803079) (lf 139652204838996) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 15906480269) (lf 140203907735759)) (node (lf 113811198713999) (lf 11289668611578937106450) (lf 6107619411) (lf 69827176546366)) (node (lf 1253401) (lf 69823350956079) (lf 14698569883) (lf 3244331)) (node (lf 125906229469349) (lf 56630687899719) (lf 130307497681061) (lf 125353990062096))) (node (node (lf 40133315338247) (lf 11879702695) (lf 14966972615) (lf 508967238280806448)) (node (lf 1204243) (lf 846776247694688404) (lf 121510599237843) (lf 141304291786976)) (node (lf 972865490711134344) (lf 864796144299327662) (lf 69825498701903) (lf 3309887)) (node (lf 56628540203047) (lf 127007486173319) (lf 131407277777063) (lf 1376296))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 62128917192777) (lf 1007699)) (node (lf 14295408787) (lf 1531963) (lf 51682885648406) (lf 3227913)) (node (lf 990895282853150860) (lf 1153027620231151776) (lf 1843297) (lf 3260753)) (node (lf 1035923583082487942) (lf 114912455614661) (lf 128108474212521) (lf 139649252048936)))) (node (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 1679437) (lf 62129856897103)) (node (lf 147339658526733) (lf 132504104607913) (lf 123709085524113) (lf 17114816731)) (node (lf 10256777027746147745798) (lf 106115557187765) (lf 977398781112287384) (lf 3195173)) (node (lf 1351717) (lf 125907571875973) (lf 6913040483) (lf 3309935))) (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 6376005711) (lf 131407143362735)) (node (lf 26940249612297) (lf 12550856883) (lf 14430150867) (lf 141304358756543)) (node (lf 17593863946248) (lf 96114251527134608856891438) (lf 15101305051) (lf 3178801)) (node (lf 125905692565637) (lf 56630687883271) (lf 1062975421309026468) (lf 1245208))) (node (node (lf 13745036271621) (lf 12819226791) (lf 16040714383) (lf 132507192107217)) (node (lf 369322658980085779) (lf 34638307581975) (lf 121510599237781) (lf 3162371)) (node (lf 155037179789339) (lf 35738356260913) (lf 12913288357932669026382) (lf 3293509)) (node (lf 10847144912193109417990) (lf 1035945575462789254) (lf 1071984270166999206) (lf 1638472))) (node (node (lf 110511187370119) (lf 62126769446929) (lf 101553310987325458780586000) (lf 679987)) (node (lf 14295441557) (lf 8254906427) (lf 999917878962176198) (lf 3162391)) (node (lf 53330676293657) (lf 1613893) (lf 53332622835744) (lf 3277139)) (node (lf 22542605918217) (lf 119310502109321) (lf 1049465172316979368) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107242bc3b709e9 0xcac16c48598ada 0xbba42dc1070376 0x6d416c485d8572) (w 0x1a4c35c485f820e 0x8dc11c816e90c3 0x1a9c33b84ce90c7 0xd2c1a8822e90cb)) (q (w 0x219e33b86b88697 0xb4a434c2ad0595 0x15bc27f486b864e 0x174433e82e490db) (w 0x21c61db84fa90df 0x21ce02c8063000d 0x89c19d81cb05c1 0x1b9c38e87370356))) (q (q (w 0x1c36f86e50dc2 0x21de34585de90eb 0x1ada43cc1190275 0x1a14362487b8c3a) (w 0x5dc182816490fb 0x19e4171430582e2 0x220633f84f690ff 0x1aaa441c2ad05c5)) (q (w 0xf1c28248858d26 0xe7427248878ace 0x1e743964889821a 0x222e2cf85cc8e5b) (w 0x1db2446c10509c5 0x6643f2488f8f4e 0x224e36985949123 0x225641285191061)))) (q (q (q (w 0x225428d85171041 0x225e33d85b2912b 0x1fbc40885f71031 0x204428c88128fdf) (w 0x226e2fb85b89133 0x140a44ec3cd0bc1 0x1a4c35a489f879a 0x228e15682cc9143)) (q (w 0x13d4452c6770d69 0x22a61cb84e0914f 0x22ae3ef851b0fc9 0x1412456c6930d6d) (w 0x146440148af879e 0xcd435c48b19002 0x22d62b488ae9167 0x1f72385c7a70e15))) (q (q (w 0x1c0408f48b78316 0x22ee148822e9173 0xb8245ec0131145 0x13a2126c251049a) (w 0xa7c1be48bf872e 0x230e196836a9183 0x20da376c6ed0e0d 0x1962383c7fd020a)) (q (w 0x1e1c3b847fd8c3a 0x231611384150e76 0xbc2463c639045d 0xaf416948c983ce) (w 0x229a466c0f91197 0xdd2223c4470896 0xf3c007444b853e 0x233e0d782d8914f))))) (q (q (q (q (w 0x1cf611386f10e79 0x16ca468c4bf09c5 0x1e8c38148d38cfa 0x3f407f87f88e07) (w 0x1024213840a91ab 0x1c26378870891af 0x13a246cc231045d 0x236e1cb854901ee)) (q (w 0x3a46ec33506d5 0x78417948df8582 0x238e1a9822e91c3 0x88a472c6070f9d) (w 0x167c2d948e7853e 0x6340c5881691d3 0x23b60c687e491d7 0x542457c563115d))) (q (q (w 0x1a6435c48ef831a 0x23ce34682f091e3 0x89a47ac67f09a5 0x187435d473b8e76) (w 0x192622c864891ef 0x14ea47cc42f0839 0x88a47dc4c902c6 0x56247ec291035e)) (q (w 0x3a47fc18b01fa 0x240e0948901824a 0x24160938123001d 0x241e2fc829f0441) (w 0x542484c549117d 0xcd4170490b8122 0x243e13f836c921b 0x16f2488c0fb02b1)))) (q (q (q (w 0x1a8c34749138736 0x245633f82ca8d47 0x245e20a888f0f35 0x22ca48cc19f0409) (w 0x1b43d4491b8cf2 0x247e3d186e4923b 0x185a490c0070e6e 0x248e2dc85bd0476)) (q (w 0x1054003891f0edd 0x24963d1876e923f 0x13d2493c6750b61 0xab417049298aaa) (w 0x24b605380cc9257 0x1bba497c1a30b65 0xaf407646ef8de2 0x133c33d85ae8de3))) (q (q (w 0x24ce15f868e9263 0x812465c0f51195 0xafc11749358346 0x24e634986a6926f) (w 0xdda49dc3351255 0xe1c408493d8692 0xc4c1bc493f9032 0x2024303880c9283)) (q (w 0x251623b85809287 0x19ac22786130839 0x8d433449478ce2 0x19a430c89498ce2) (w 0x2536350822e9297 0x13ea4a7c31b06d9 0x9b41b649518232 0x255632786a892a7)))))) (q (q (q (q (q (w 0x133a4abc10f027d 0x18143534959870e 0x257633b84d092b7 0x257e37386e5000d) (w 0xb344b0c67f09a1 0x97c12b837892c7 0x259e18986aa92cb 0x25a641386071055)) (q (w 0x1a8a4b5c069027d 0x1bc1f8496d898a 0x25c618d86aa92df 0x4ea4b9c73d0f41) (w 0xe1c4004975821e 0x109435349779012 0x7bc49b82ee92f3 0x25f615c82d092f7))) (q (q (w 0x1ada4bfc1e5045d 0x11dc1f94981865a 0x89a4c2c06f1307 0x6f44be49219242) (w 0x262623c8580930f 0xc6c4c5c6790595 0x11dc1f6497192e2 0x1cde39b8226931b)) (q (w 0x1a9a4c7c67d05c1 0x16ba4c8c4d10cee 0x5e40a049938cea 0x1dbe3b78414932b) (w 0x8ba4cbc31f045d 0x1aaa4ccc32b0646 0x2676267899b8cee 0xb324cfc6150b75)))) (q (q (q (w 0x8dc16949a191ea 0x11dc23e87b09347 0x1b9c3728872934b 0x1b9e1bf84d28dcb) (w 0x1a439c6790d71 0x13ea36fc6e10dbe 0x15342be46e1821e 0x26a608a813e934f)) (q (w 0x25ca48cc9190b79 0x1ae4129862b0662 0xab417249ab8d6a 0x13e433f82e4935b) (w 0x26c61d385bc935f 0x1a9a4d9c67f09f1 0x68c10349b58c0e 0x26e605280d0936f))) (q (q (w 0xb2c4ddc6790d55 0x26fe14d80d0937b 0x26da4e0c3a709d1 0xb0434749c380de) (w 0x29c25249c58986 0x271e0c480cb01a6 0x14024e4c0830199 0xc3434749cb897e)) (q (w 0x223c3c1430d861e 0x27362b0888f882a 0x1b324e4c0a11391 0x8b435081f506a6) (w 0x274613c836c939f 0x16ea4cbc325132d 0x12fc27249d38c0a 0xb3433e85b093ab))))) (q (q (q (q (w 0x19c4215866a93af 0x276e13080ba93b3 0x17324eec06f0411 0x278627c89df8cf6) (w 0xddc1be82970695 0x11ec1f949e3864e 0x279e30e86b493cb 0x27a6114822b06b1)) (q (w 0x27ae1a4834d045d 0x27b600580090265 0xa9a4f7c63d045d 0xdec1bb825d0466) (w 0x27ce2b384fe93e3 0xddc1198321045d 0x158c27f49f586f6 0x131c28149f7898a))) (q (q (w 0x8c416c49f9825a 0x15a436449fb86fa 0x1a43d849fd869e 0xca411749ff80de) (w 0xdfc2df4a018642 0x28162cf85ce9407 0x8ac15d81c505a1 0x28260c9837c940f)) (q (w 0x282e027805105e1 0x191a506c19f05b1 0x18a44624a0f88b2 0x19ec2e84a118c4e) (w 0x28562d185de9427 0x55a50bc25f03ed 0x282c50b4a198086 0x4ac28182f105de)))) (q (q (q (w 0x56401082d4942f 0xa341bd4a1b8202 0xdf41a68a00943b 0x280449e4a1f86f6) (w 0x287c14c828d045e 0x288633a85cc927b 0x1662511c4910b35 0x159c2cc4a258916)) (q (w 0x14fc2ca4a278916 0x49c0fb4a298ac6 0x28ae17682ef04ae 0x1aa2516c08b1221) (w 0xebc2f24a2f8c0e 0x2182519c61b1463 0x7c0a94a35865a 0x13c2f24a3782ae))) (q (q (w 0x28ee23d83f49473 0x8ba51ec25706f5 0xdf41a4834d0532 0x7bc1764a3f86ee) (w 0x167c1db85d09483 0x291650984f89487 0xbb21a4c349045d 0x14244e54a47869e)) (q (w 0x7c01082d89493 0x27f636989fc9497 0x29361db8a1309e9 0x97c175804d03e9) (w 0x20d430e8832949f 0x294e1db84f894a3 0x178246cc25911b1 0x4142724a55808a))))))) (q (q (q (q (q (q (w 0x29662a6886094af 0x1b1a52dc61d1141 0x297e2f28a5d8d06 0xb52530c68b05a1) (w 0x12fc52b4a638d16 0x1bbe377800694af 0x1412532c5630a09 0x179c2f04a678ad2)) (q (w 0x1b41fa4a698b46 0x29b6146899694d7 0xbb2537c47b0cb5 0xbc251ec34d147a) (w 0xd344cb4a7183e6 0x29d61be837b14e7 0x174a53bc49f01a5 0xc0c1ac4a79876e))) (q (q (w 0x238e1aa88e294f7 0xbb253ec1c105a9 0x97c1784a7f84c6 0x29ec540c2b910ba) (w 0xf442054a7b90ba 0x268e4d182d49507 0x4d2542c5690a01 0xbca543c00b0012)) (q (w 0x2832544c1c9065a 0x186c3664a0d8626 0x9ec13c87ba9517 0x2a3e183868e951b) (w 0x5da548c8e310b9 0x167c2e84a93804a 0xae453d82d2952b 0x2a5e1a7885c94f7)))) (q (q (q (w 0x102a54cc94d0d8d 0x32a54dc49d0bda 0x1ec254ec0430092 0x1faa54fc82b04fa) (w 0x1a1c3634aa18c0e 0x2a962d185dc9547 0x2072553c02309c9 0x2a6a554c7af04fa)) (q (w 0x18e44a64a9b87a2 0x1d72555c6cb0d92 0xe4c492c415124a 0x2abe3038609155b) (w 0x28fe53a8a6d147d 0x29b6192829906f9 0x4d253ac6830b7d 0x712558c2b9057a))) (q (q (w 0x276a559c0250472 0x143c44349db8092 0x295e2868a56910f 0x22d2435c0fd10d5) (w 0x6244e448b58a1e 0x111e2ad84469393 0x1a375c6eb000d 0x1ba400346e38dc6)) (q (w 0x1ba63998226800f 0x89a399c735044d 0x1d1c15b42278e72 0x1cd63b58414856f) (w 0x105239cc76d0829 0x1dcc20a47478ee2 0x1dae3be84bc882b 0x12f23b6c77f0979))))) (q (q (q (q (w 0x1e342d044bd8ef6 0x1dce3c885a08ee3 0x16823bdc78f0b41 0x1e943a845a18f16) (w 0x1bfe3d286fe8ea3 0x1e02393c7a50e4d 0x1e94374477d8f4a 0x1cd63d287348dd3)) (q (w 0x168225ec7a50979 0x1e9c37d45a18f4a 0x1c7e3d3871e8df7 0x1e523a5c7a70e95) (w 0x1e9c371477f8f4e 0x1cce3d387328dc7 0x1bda39cc7a70e71 0x1e8c39046f78f46))) (q (q (w 0x1cae3d1872a8e43 0x1d923aec7a30eb9 0x1e8c15b47658f46 0x1dae3d1876a856f) (w 0x1dda3b8c7a30ee1 0x1e7400347778f3a 0x89e3ce8226800f 0x1c3a37ec7870df9)) (q (w 0x1e1c38c470f8f0e 0x1d7e3c3875e8e33 0x1de23b3c7870ecd 0x1e1c3c247798f0e) (w 0x1bae3c386ea8f03 0x1c923a3c7870e8d 0x1d6438847258eb2 0x1cc63ac87308e23)))) (q (q (q (w 0x1c6a37cc7590df1 0x25ec179471b8eb2 0x1e1633e82cc8eb3 0x16d23c3c1a313ad) (w 0x15ac20e478b8346 0x1e3e03f8a9a8f1b 0x1e4615882af1241 0x1e5616782cb0342)) (q (w 0x17cc24e839f0819 0x1e8e0f485e08f3b 0x1e9630784970cd1 0xaa23d3c5650f19) (w 0xaf416a42a984b2 0x238c177497b836e 0x3cc081800e93af 0x9fc3038a6e9537))) (q (q (w 0x2ade21288c4956b 0x257a55cc5b10b66 0x13dc27d84b90772 0x2af613f836a9577) (w 0xb5255fc127001d 0x1642560c2b9036a 0x3a561c56b0916 0x1a41054ac58986)) (q (w 0x68c1644ac784fa 0x2b2e1a8837a9593 0xddc14582970691 0x5fc4a2434986fa) (w 0x96413280ca959b 0x2b4601482d0959f 0xe42503ca070576 0x2acc0bb4ad38eb6)))))) (q (q (q (q (q (w 0x19d43534ad585b2 0x12cc48f4ad78b62 0x11dc1fa4ad9896a 0x2b76239858095b7) (w 0x248256fc8f50595 0x812570c1cd03a6 0xbb40cf8ae38392 0xb4a572c2b912fa)) (q (w 0x8ba503c2bb140e 0x352573c2970516 0x67c559820b00aa 0x4444af4ae983f6) (w 0x2bb6196837295d7 0x167c30e81d10b9d 0x23c62a888f095df 0x2bc623484730829))) (q (q (w 0x3a579c2df0279 0x8041734af581ea 0x7445024af7827a 0x1c382812095f3) (w 0x1ccc3a983468e0b 0x4fc16f8208868f 0x2bf613d836c95f7 0x2b9a57fcae70f59)) (q (w 0x109426a4a07940e 0x2c0e088813a9603 0x2c1603180590ddd 0x1bbc159811105c5) (w 0x6940e781cb0e7a 0xb8a583c20b0412 0x2c2e0888b09856a 0x2c165858b05160d)))) (q (q (q (w 0xd12583c5510af9 0x13521a0c341044a 0xd3c3f643458032 0x5940b74b0d8fb6) (w 0x2c4633f82e2961f 0xe42589c17f0fb9 0x2c562d785b1034a 0x3a58bc54d0d71)) (q (w 0x7442e84b19821a 0x2c7608584e29637 0x138a58fc3c710d9 0x16b432d4b21821a) (w 0x1bc23b83f50416 0x2c9633c82e09647 0x194a593c1cf05c9 0x122406a4b298c0a))) (q (q (w 0x2cae0508087083a 0x2baa596c18f0f55 0x2cbe1728aeb822a 0x69459782dd0279) (w 0x1bc09f42dd840e 0x2cc60378140965f 0x16ba599c61d0ca5 0x1a4c5174b358c0e)) (q (w 0x1ba43a4831c966f 0x1ab435382fd0e93 0xdcc1a786d685fb 0x181c56b4b3986fa) (w 0x2cf630389909677 0x1aac59fc2f90e91 0x2bde57b895d1683 0xb825a1cb3d0fcd))))) (q (q (q (q (w 0x80c0fe873705ba 0x19e433a86970b62 0x2d165a187e085bb 0xd0c5a3c2270ea9) (w 0x1cea5a5c2f91693 0x2c525a6c1cb0566 0x2c5633a8695124a 0xeaa5a7c32d06f1)) (q (w 0x139c5a8c433004e 0xbf25a9c10b02ee 0xb1413d82730c0e 0x42c28584e296ab) (w 0x1aac34a89cc96af 0x2d543f34b59910a 0x2d6e17c886096ab 0x11a42398b150d4d))) (q (q (w 0x2c563038b230cb6 0x1aaa591c2b30d01 0x1bac3914b5d8d2e 0x2c5658a87e696bf) (w 0x2c525b0c34b0d99 0x2c565a284cd16aa 0x2d1631081cd0b9d 0x2d5612382490d6d)) (q (w 0x2d8e12382490d75 0x2d9635b861b0cdd 0x1dd25b3c0690281 0x2dae2408b698e72) (w 0x2d525b6c19f040d 0x2c961238245164a 0x2dbe39c87410509 0xa145b8c6e90e7d)))) (q (q (q (w 0x2dd619c82e096e7 0x10725bbc3cd09fd 0xacc5ba4b79878e 0x2dee15c82d296eb) (w 0x2df625f850b0a01 0x1da25bfc0630281 0xe2c3714b818dde 0xdd41928aaa9707)) (q (w 0x17425c2c6d1069e 0x4b40074b878cfa 0x182c5b74b89825e 0x15442ab86a716aa) (w 0xc9c1b94b6f8d26 0x5e43ee8b8b961a 0x9141734b8d82fe 0x2bde57b8b8f848e))) (q (q (w 0x81c3a082450509 0x13541c785ad0dc6 0x2bdc09c8111022a 0x2dbc57bcb8d1322) (w 0x5f40bf826d058a 0x45400d895e9723 0x27c2d385a90272 0xbec37d868105c6)) (q (w 0x2dcc58587410e86 0x81a00dcb4b050a 0x4e408a8007034a 0xc7458582e70e9e) (w 0x6c1128247048a 0x27345ac86950a4e 0x91c17040078c16 0x19e416e81fd013f)))))))) (q (q (q (q (q (q (q (w 0x12f216ec6a715ae 0x1aac00d8b4b1616 0xa145b9873f0d2e 0x257c3a644bd8c16) (w 0x81c35581a5063a 0xb8409c81150cf2 0x91c1228b0b05ce 0x104c25e85a9844a)) (q (w 0x2dbc5c682dd000e 0xb140bf817d1722 0xc5c462400784da 0x10fc4428b5516de) (w 0x1a9c30585510b02 0xb7658a8b670d26 0x182c25989590901 0x1df43bc86a70ac2))) (q (q (w 0x2dcc39f87450d2e 0x12022b0c43f050a 0x133c3a783870eee 0x27345ac84b3063a) (w 0x24c237dc581087e 0x1bea39fc60b071a 0x1cfc2c08561044a 0xe1c3bc84808ac3)) (q (w 0x12cc18b84cf0e76 0x1bee21f89cd16b2 0x16023a7c31716b9 0x1cfc2b0826f0df6) (w 0x2cc4240456196ce 0x1de4353860b0df7 0xa145b987450d2e 0xc723bbc581087e)))) (q (q (q (w 0x1bc24087750e96 0x10fc1628b590282 0x264c353474b8b02 0x1d2a3bec60b0842) (w 0x16043be8777044a 0x1de437d4225800e 0x16043be843f0e76 0x1c112826f0e9e)) (q (w 0x1f845be87de844b 0x4fc087854d0df7 0x1584112806908f2 0xb14003858105ba) (w 0xbe45b94007962a 0x896442886116c6 0x5fc13682c515ed 0x104c25e42dd82fa))) (q (q (w 0xbf43a287790902 0x2e0c2d944bd850a 0x12ec17081fd039e 0x6c39c8b4b0cf6) (w 0x1a5c15984650d56 0xbf45b984bd0e82 0x5f40bf85a9050a 0x89416e8b8d0efa)) (q (w 0x15f42bd817f02fa 0x9b458a82c5000e 0x6e01d85d0800f 0x89612482451409) (w 0x2b62142c59f0b61 0xb7626884d5071a 0x110c25ec4490b99 0x6e01c801a8ac3))))) (q (q (q (q (w 0x1d0a2d4c1791715 0xcb4170474392be 0x1d2e31886708e8b 0xbb23bbc59f0b5d) (w 0x1a6c35c4af78572 0xc9c16c4b598662 0x2dbe31886ca96c7 0x17b45c1c3cd0bb9)) (q (w 0x167c00d4b918c62 0x2e5625f84e69727 0xfca5cbc2010281 0x110435a4b9980de) (w 0x21825cdc5570afe 0xcc41b44b9d8672 0x2d5e25f8b56973f 0xfca5d0c9930d51))) (q (q (w 0xb40074ba388ca 0x1f7c5ab87e0974b 0x2e9e0a0806f16af 0xbd25d4c47907e9) (w 0x1644d44bab83de 0x1e00387e6975b 0x1b2436686310db9 0x694031820a975f)) (q (w 0x12fc285889e9763 0x2ed631885e29767 0x8ba5dbc6d106f1 0xcb435c4bb9851a) (w 0x2ef62a685049777 0x2dfc0a0805905b9 0x2efe2c0857d087e 0x43c5dec3af1779)))) (q (q (q (w 0x2e9e5df8ba69783 0x2c1434e8b4b0d55 0x1d8c3b487390e66 0xfc41fa8465078a) (w 0x73c17e85ad0c16 0x8240bf81d10396 0x1eb234ec06f0416 0x2bdc582c80d0546)) (q (w 0x1a745c58bc3961a 0x7240be8179058a 0x25ca5c5c06f0412 0x94c2e5862b05f2) (w 0x15e423286b50d72 0x1a9c2d683f107ea 0x8245c588850d26 0x2d5c5c5c06f0416))) (q (q (w 0x2c540038ba71626 0x2f162ab86b896af 0x2e345868af715fd 0xbdc17c82e3178a) (w 0x1d34102831d0392 0x1a9c355895f0b5a 0x135433f8677096a 0x16409c82dd09a2)) (q (w 0x2ec40be817f058a 0x2ec62d684d495ff 0x82c10481cb05fa 0x5f45e18b8c85fb) (w 0x1a4c5d886a6971b 0x8240e482fd171a 0x5fc1628aff0416 0x2c545d38b571626)))))) (q (q (q (q (q (w 0x25d437d4b57800e 0x504037857d0a9a 0x2e9e34d86b68df7 0x16ca5e1cb1f0839) (w 0x2efc37d4bc78b3a 0x2efe21a841c8df7 0x1bea5e4c28f045d 0x2b945824bcb9626)) (q (w 0x5f42d48b0d064e 0x1f7c2858bc28b53 0x15042a487ed097e 0xb142d4869d0fc2) (w 0x8240e48b8c8b53 0xb142d48aff05fa 0x1bec0bf8b57162a 0x34a17ec0071796))) (q (q (w 0x3c03d841d016a 0x2cac57482d7057a 0x1f7c3d58a070942 0x42c2a0854903f6) (w 0x186c4c045a98dae 0x1284151866f06f2 0x16a43f587df0f56 0x1abc34986a70c0a)) (q (w 0x16a60be81790aee 0x1f8457f8bb10415 0xc9c2d486930d4e 0x1bec5e582fd1716) (w 0x1f9c0038b1516ae 0x10842118864800f 0x1d1c3cb860c85fb 0x18aa34ec4230b53)))) (q (q (q (w 0x181433946fb8f42 0x281e34a86aa9303 0x2b962f686310bbd 0x1cea574c317173d) (w 0xcdc1b54aff84de 0x18d40f785de960b 0x1e00387e2962b 0xd3c5c282991555)) (q (w 0x1a242ee4b2b8da2 0x17b41e686310a0e 0x2e16291850096af 0x293c5c5c6830d99) (w 0x18c45da8b570bba 0x4bc2814b8d879a 0x12fc2834b9f879e 0x2f2e5ac88c49787))) (q (q (w 0xb8a5e6c4b3099d 0xd2c555491b9236 0xd2c54c4bcf8da2 0x2a663688299051a) (w 0x2dea5e8c38b07e1 0x81a5e9c3270216 0x17b45c64bd583a2 0x2be422285d0971b)) (q (w 0x27625ebc1d10b3e 0x18c454c85ed0c62 0x12fc5bb4bd98da2 0xebc2824b778a16) (w 0x139421783aa97b7 0x2c07c8bdd89c6 0x2f8621f857c97bf 0x13925f1c37f07e1))))) (q (q (q (q (w 0x1d1a47cc4e311f2 0x1dba5f2c5570aa2 0x1aea5f3c5570aa2 0x18bc32a4be98c36) (w 0x2fb6303865a97d7 0x16025f7c4590d99 0xa645dc447588ea 0x2fc623c857e9773)) (q (w 0x141a5f9c68705a9 0x2fde0878bf5875e 0x2fe628386890bc1 0x1eaa498c6071261) (w 0x3425fdc7ed13c6 0x12fc444428f851e 0x2ff634a86a69113 0x2ffe46b83ad0811))) (q (q (w 0x246a58cc0f91631 0x8c201491b866a 0xeb42014c018816 0x301607c84e49807) (w 0x812568cad105a5 0x99c3224c0783a2 0x302e02084049813 0x3036282810f05cd)) (q (w 0x1412607c61d0fd1 0x3a608c3cf025e 0x18dc4a54c13898e 0x42c4cc82d29297) (w 0x2acc34682d6982b 0x306621d841c982f 0x15fa5d4c06b1751 0x306e23283ed0886)))) (q (q (q (w 0xdaa4b3c69112cd 0xecc25e4c1d844a 0xe0c30585ae897b 0x15862b0857e8b5f) (w 0x1e5a60fc03d0781 0x18341c98c218ebe 0x2f865f085809847 0x309619981d705c1)) (q (w 0x2bac613c1d905c9 0x30a639d87370dd6 0x30ae220843d0b99 0x1e6c31645618ac2) (w 0x34c00e80d0985b 0x30be2b684fe803b 0x173a618c38f09a9 0x1a4433a86cd0c36))) (q (q (w 0xc6c3544c338d56 0x30de22c83dc986b 0x150c61cc53d0839 0x39c0b24c3b89c2) (w 0x1ba43c9860c987b 0x31060be8bf0987f 0x1662621c33506d1 0x5b40664c45890a)) (q (w 0x311e22b83e082db 0x562624c07f001d 0x27ea625c08b0202 0x27ee369834b064a) (w 0x54a626c38709a9 0x18c454c4c4f8256 0x314e1c383f098a3 0x140c2b3804507b9))))))) (q (q (q (q (q (q (w 0x10c52a4c558a02 0x315e307867294ab 0x15fa62cc12b0a01 0x20c0ac4c5b88ee) (w 0x4ac479850298bb 0x318623e865a98bf 0x3a631c45707b9 0xecc2e64c658106)) (q (w 0xd2c1bb4c678c3e 0x269a635ca6d18d3 0xedc1f64c6d82f2 0x54c020815898df) (w 0x1b7c3ad839298e3 0x31d60bc857c98e7 0xdca63bc4c109cd 0x284c42b4c79852e))) (q (q (w 0xcb408782f30392 0x284e1db886110e2 0x31ee30881bd0b75 0xdca63ec4770af5) (w 0x3ec0074a35946a 0x168c2dd4c7f81de 0x320e25784f69903 0x140a53fc26714fd)) (q (w 0x1340fb4c85897e 0x3226026800e990f 0x1bba645c6230d69 0x2aec646c113022e) (w 0x1132647c76f082a 0x188c1d88447888e 0x63c573837c889b 0x324e390876e9923)))) (q (q (q (w 0x1b2c3648a7f1299 0xe1c2d94c9591c6 0x14541cd84e0992f 0x326e28488d09933) (w 0x7da64ec06b1475 0x12743394c9f84ae 0x279603589e49943 0x2bd2651c10714f9)) (q (w 0x153c2be4ca5820e 0x143c24e8598994f 0x32ae29384d09953 0x22b2656c11909f1) (w 0x2362657c61b065a 0x32c61be83770612 0x32ce270802b09c5 0xb6416982bd1749))) (q (q (w 0x32de0bf813a996b 0x42c1938cb509cd 0x25564aa86b69973 0x1642446c5171119) (w 0x13a265dc49d0a1e 0x165a65ec109073a 0xf242ee4cbf8946 0xb62661c63b1983)) (q (w 0x18c43624cc5836e 0x2ae0558304998f 0x33262b384850b25 0x1b2a665c48b0839) (w 0x333e31b8ccd8ad6 0x552668c23b0385 0x18ec2f24cd3812a 0x32c665882d899ab))))) (q (q (q (q (w 0x300a66bc39b09c9 0x168c4894c039802 0x336e1cd85c099b3 0x140a66ec48d0b31) (w 0x15f266fc50108ae 0x10bc2724ce182fe 0xf4c4364ce389c6 0x339e13c836a99cb)) (q (w 0xc3e18783090d91 0x165a459c6931165 0x150c2744ce98326 0x13fc027850099d7) (w 0x33be18d886899db 0x4fa678c04d0a05 0x30243644cf380d6 0x15544594c098d8a))) (q (q (w 0x33de03e822099eb 0x103267cc1c905cd 0x29c1824cfb890e 0x33fe3428cec99fb) (w 0x1012680c4910b25 0x22b2681c4910732 0xe6c2744d058c3a 0x1072684c1051a0f)) (q (w 0x1642457c887115e 0x130c2714d0b8ad2 0x1e76045879c9a1b 0x4a41e78d03115d) (w 0x8fc30b48af80fe 0x343e2618cd69a07 0x542688c5a30b79 0x34560878d1380aa)))) (q (q (q (w 0x14ea68bc33506cd 0x101229dc5650d3e 0xf342f14d198116 0x347619a82e29a37) (w 0x8f430b4d1f855a 0x348e2628cec9a43 0xb22692c27b0cb1 0x131c44f4d278636)) (q (w 0x34ae05380d49a53 0x121c3384d2d8936 0x34c6050816e9a5f 0x17fa699c19f0b81) (w 0xf242054d3583f6 0x1fc22884049a6f 0x19c269cc1290a0a 0xf7427f4d3b8c6e))) (q (q (w 0x34fe0f5821e9a7b 0x2342684c5191a11 0x1402468c1050a1a 0x60455e4d41898a) (w 0x16f466885b8957b 0x12742064cd18d12 0x343e0798d0e9a87 0x18b26a2c07f02ad)) (q (w 0x7242e84d47849e 0x352e1a782f29a93 0xb526a6c1e905e1 0x11462f4d4f820a) (w 0x10642b94d518086 0x355615c82d49aa7 0x70a6abc09502ad 0xc6c1b44d598472)))))) (q (q (q (q (q (w 0x105c245894a9ab7 0x2204172494b8d9e 0x3c4080800e9abb 0x14041ec8c129abf) (w 0x29c0b84c138a0a 0x9743234d618a8e 0x6dc15d82d09ac7 0x22ee14388ba9acb)) (q (w 0x359e19c833b1189 0x17342e8824f03b5 0x1e8e2d187a29ad3 0x35ae1f981390afd) (w 0x1efa6b6c1810f55 0x3e43784d6f82fe 0x124420e4d718986 0x22041714491890a))) (q (q (w 0x150420e48818232 0xb2a6bac5491ae7 0x131461747918f22 0x4ac2888504985f) (w 0x35e630a85be9aef 0x22a23d1c5eb0f45 0x35ee34488a98a86 0x1c8408e8b270355)) (q (w 0x35f639d87370dd6 0x35fe134845f0c89 0x19b26c0c6871479 0xc4c4424d83884e) (w 0x361e08282d31b0b 0x22226c4c12f1191 0x15a46bb48898a16 0x6d400f821e9b17)))) (q (q (q (w 0x28560f78a149b1b 0x55a452c8a509ed 0x1a3416a4d8f9aa2 0x12fc2858cd69b23) (w 0x36562d18b829b27 0x21ea6cbc42507d9 0x15343654d99866a 0x10c41d44d9b8c36)) (q (w 0x367e34285069b3b 0x6641bd4da18d9a 0x3696192834a9b47 0x369e34985550d69) (w 0x28726b2c31f1ac9 0x31ac53689970696 0x29b61cd84e6943b 0x16e2635c6371a5d))) (q (q (w 0xafc1764d2f8856 0x36ae228859a9b53 0xdb2670c55519c1 0x4946944dad82fe) (w 0x36be289889e9a53 0x36c60cb84a30b31 0x340a6d9c6910d91 0x14646874d03886e)) (q (w 0x35ee28a8d7a9a1f 0x1e3a694c5131a51 0x1b3c561478f8a36 0x33262878cc89587) (w 0x35823cec51b0f39 0x144c4574d618322 0x28763688a1c915f 0x272226c55b0899))))) (q (q (q (q (w 0x12aa04dc09b0012 0x2f7a04ec4ad082e 0x119c22644ab8986 0x10240158bfe889b) (w 0x2f7e0d188a2895b 0x36d6217843302e9 0x1f1a6dbc59f125d 0xb3248ec9ff123a)) (q (w 0x16410349ff834e 0x1b3c65f4db983a6 0x36ee0e882e4997f 0x166a6dec7790f2d) (w 0x44c27c4dbf893e 0x370e1db8dc18972 0xb826e2c7430505 0x173a6e3c2f905f6))) (q (q (w 0x924123898f931e 0x372e1db85cc9b93 0x46409e4dcd8b3e 0x127428a85909b9f) (w 0x15a42888db09ba3 0x374e33d84d09b63 0x166a6eac11309ed 0x127428a85450326)) (q (w 0x79c10f4dd78daa 0xef448f4dd980fa 0x1ce43c1855e9bb7 0x139c1fc84e29bbb) (w 0x131428343f99632 0x46c15a82e49bbf 0x378e4bc84ce9bc3 0x31726f2c24f0c5d)))) (q (q (q (w 0x3c40a94c5d8202 0x4646ae4de7824a 0x145c0cc81589bd3 0x4140da8b629bd7) (w 0x37b643087ec96c7 0x37be3f185550fd9 0x3a6f8c8850fd9 0x41416982bd19ee)) (q (w 0x78c0074cf7850e 0x37ce08282d3057a 0x15346f7863d0d99 0x37d62be8def0696) (w 0xdcc09a82671471 0x5e46fa4135829e 0x33dc10b85fb026a 0x14645b182871be6))) (q (q (w 0x1a1c5bd8cc50a1a 0x6bc16982bd0d16 0x8bc082832705b2 0xb640d782d30576) (w 0x37b209ac105064e 0x2eec1b942179bde 0x143436882169473 0x62c14f8373065a)) (q (w 0x230210bc327026a 0xc9c09a82170316 0x85e0f18218826b 0x1f92460c927145d) (w 0x85c1174135826a 0xaf4007807d1176 0xb6416a8325063e 0x23fa10bcb63020a))))))))) (q (q (q (q (q (q (q (q (w 0x83e09a8217041e 0x67c3f38aa115ad 0x338c0db83ab120e 0x1394007807d041e) (w 0xb4c15e81350d1a 0xc9c082821716c6 0x83e4f785e4826b 0x85e23e84791055)) (q (w 0x2b62493cdab0b29 0x182426884d50712 0x2a862b4850693df 0x2d8e24b85470b2d) (w 0x19625ddc5270af5 0x322a662c245049e 0x149c3b64c8b8cee 0xb8401c811e8edb))) (q (q (w 0x1442824cf785c6 0x1142824dab809a 0xf344fb4ded8082 0x1a642ac86b493ef) (w 0x21fe43f86b69be7 0x23126fac7690785 0xb2a6fbc5590ab6 0x123420e4df9855e)) (q (w 0x1a242734dfb8932 0x37fe29585709bfb 0x2142700c0f7001d 0x772701c6230c4e) (w 0x15ca702c6eb0e5e 0x336441e4e078a56 0x365266cc8231076 0xeec2e84d958bd2)))) (q (q (q (w 0x382e23b88229c13 0x177a706c87705e1 0x383e2d181e90bd6 0x384611d82310cd9) (w 0x1d4709c6df0de5 0x2d7e5af81aa9c2b 0x76e39b872b03b5 0x1aea70bc4770cb1)) (q (w 0xec41f64e198aaa 0x28045044e1b88ca 0x38760c783789413 0x387e172867d0b9d) (w 0xcec4954e2183a2 0x4b42804e2383ae 0x68c1664e25898e 0x664288859a9c4f))) (q (q (w 0x4a46f681509c53 0x1a3409582ee9c57 0x38be09589ca9c5b 0x20c57380a30195) (w 0xf7431884a69c63 0x10fc3294e33889e 0x242a71ac6230d6a 0x153c3b74e378a26)) (q (w 0x9243154e398aa6 0x275c0f089369c77 0x40453e4e3d85e6 0x390647186cc9c7f) (w 0x13a2721c381123d 0x39161ce81030a32 0xb8a518c1c91461 0x2182723c2ad0232))))) (q (q (q (q (w 0x1141ed4e498aaa 0x39362f385de9c97 0x1772727c1a30415 0x373a728c5df00a2) (w 0x1d941e14e5380de 0x7445214e558ede 0x396609582f09caf 0xb822e3c5c705c1)) (q (w 0x7441044e5b83a2 0x396e1568e5a9cbb 0x397e0ab80e102b1 0xbba23fcb6908fd) (w 0x822643c2ed190e 0x1acc1734e6180d2 0x37ae0818dea9cc7 0x562732c31910d1))) (q (q (w 0xebc2f14e678206 0x37d63778df49cd3 0x1b8617a83af0dc1 0x19fc6564e6b8bca) (w 0x39be08c8e6d85ca 0x1a02738c4b90d01 0x3ec0a74e738ee2 0x39de08d84f69ceb)) (q (w 0x55250cc04d1431 0x55a73cc12501e6 0x46448d4e7b8256 0x3bc007491b8aaa) (w 0x39fe2a285969cfb 0x32b2740c87305c1 0xb9a741c1191622 0x2442054e8589e6)))) (q (q (q (w 0xabc1588ae09d0f 0x7445c3890c9d13 0x2e065c083c0970f 0x22e2743c5131d0d) (w 0x3a2e15a88b98dc6 0x2912709ce1300e5 0xdaa522c3bf023a 0x1c8439b4e8d82fe)) (q (w 0xbca748c1a91d1f 0x15347404e938256 0x3a5e0e882e69d2b 0x3a0274cc06f0415) (w 0x74419a8b871d0a 0x33c60288cf09d03 0xf72742c9730c59 0x8342e04e9b80a2))) (q (q (w 0x188446242118422 0x181c0d182849d3b 0x3a8634986a89d3f 0x11dc1db8d6b09f5) (w 0x3a8e19a8d049ad7 0x1cbe6b486eb0e5d 0x3a9627f83af1309 0x11dc753c5550af5)) (q (w 0x3aae07f81529d53 0xf72756c4af09a1 0x2bac39b4eaf8096 0x3ace01481c29d63) (w 0x284a4a8c55512a1 0x3743404a138aaa 0x3ade0d485b29d6b 0xf1275cc2af0591)))))) (q (q (q (q (q (w 0x2dd45b94ebb8eca 0x155c31386b496eb 0x3afe2ac891e9d7b 0x1c12760c3871799) (w 0x2da42414ec38562 0x6941c785b28907 0x74c1df8a9496d3 0x19402d87429d8b)) (q (w 0xcc45d347438506 0x3b2632688ac9d8f 0x37e2765c2f91159 0x92c7304ecd8632) (w 0x3b46037813c9d9f 0xfd2769c2b50d01 0x127c2c94ed580de 0x3b6612582089daf))) (q (q (w 0x3b6e39b81cf12bd 0x1aa276ec27b06cd 0x1b2a76fc6970632 0x189439b4ee1865a) (w 0x167c1c38b349dc7 0x356e0bf8d5a9dcb 0x46401b80351cd9 0x3ba639987289dcf)) (q (w 0xfb2775c6090d4d 0x772776c43f0886 0xcc439d4ee99dd2 0x288443d4eef866e) (w 0x11ec6624ef18c3a 0x270608489c09de7 0x279c77ac6750b9d 0x19940694ef78c3a)))) (q (q (q (w 0x3bee2a788c49df3 0x105277ec2530cb1 0x4744af4eff8a9e 0x29160ec8a449e03) (w 0x3c0e12582530b9d 0x3822782c10302a9 0x144c66941d383a6 0xe1c3c2892e99a7)) (q (w 0x144c6ab47858346 0x355e0c58eaa925f 0x141a44bc387112d 0x6046734e098d1a) (w 0x3aae0cf88a299cf 0x3c1e02c81170279 0x3c26224843f0cb1 0x82a785cbfd1bb9))) (q (q (w 0xefc27c4f0d8032 0x196a787cc8d0dde 0x11143164f118c12 0x2282789ca05152a) (w 0x156c27a8f15888a 0x82c12281de9e2f 0x151c20e4f19840e 0x61a78ec53f1e37)) (q (w 0x1aa278fc4150e36 0x64c3f24f218d2e 0x3c960d682069e47 0xf9e00a83e718e5) (w 0x3c22639c5cb05cd 0x5fc2c04f2784e6 0x3cae47186c69e53 0x3cb62f6849d0805))))) (q (q (q (q (w 0x2b52797c5650839 0x1dca798c0fd064e 0x2fa42f14f338e4a 0x3c8618b8f2097d3) (w 0x36961be8da506f5 0x3c3279ac5a30bc1 0x62c7984f0d802a 0x3cde1a782ee9e63)) (q (w 0xdca798cf310fb1 0x7cc2f04f398316 0x3cf64f582ee9e77 0x2ed279fc2b905e1) (w 0x65c3d54f418bda 0x3d163948f189e87 0x3d1e21e84450ca5 0x3d260d182ad10e9))) (q (q (w 0x9cc104824f0cad 0x179c3188aa48caf 0x1dee3a3877a9e97 0x3ae27a6c2730e6d) (w 0x1cc40ef4eb98632 0x3d3e1d883b7082a 0x2c27a8c1a11145 0x109435640b184a2)) (q (w 0xb8417f86809ea7 0x3d5633c86a685ff 0x35627abc18b1279 0x2b842e74d59804a) (w 0x3d6e08d84f89eb3 0x39327aec6310d8d 0x1b22726c5a30c62 0x7442e94f5f869e)))) (q (q (q (w 0x3d8e3af87229ec3 0x2c227b2c5e70b71 0x27ec1bb4b098236 0x9ec32d49fb8332) (w 0x3da60e883c29ecf 0x186c33e87450d95 0x3dae0e88f610ba2 0xbfa7b2c5a31ec9)) (q (w 0x9cc32d42ff8566 0x2c8a7b6c6530c5e 0x28f46434b238d2e 0x1cea51ec2b9069e) (w 0x28343564f6f8666 0x822506c60715ae 0x92c4564ad78066 0x21743ec4f71849e))) (q (q (w 0x3dd66b38ddc9ee7 0x3dde36986d1108d 0x31a27bcc5ef1769 0x36941438291132e) (w 0xdf4148834a9b4b 0x18442dd4f7b86ee 0xfca7bec5f50366 0x9dc0c1405780ae)) (q (w 0x6cc30885c09eff 0xcc1f94f818bea 0x1c5c7bf87369f07 0x3e164718aaa9eff) (w 0x3e1e1a588bb06f5 0x1a1c15d88c70d99 0x3e2600d8d68918f 0xb227c5c31b0d59))))))) (q (q (q (q (q (q (w 0x6043de42c98cf2 0x34462f58d109f1b 0x1aaa7c7c3150e75 0x3e462d682c98592) (w 0x1eaa7c9c61b0d95 0x160423e8f958312 0xc5c1b44f9782f2 0x238c4cc88ce9f33)) (q (w 0x217c00748cf86aa 0xc841948f869f37 0x8ba7bdc6d31ef6 0x1f727c3c289052a) (w 0x6dc4be4f9d8326 0x3e8654b87dc9f3f 0x24aa71ec8e31c79 0x25244714fa3865a))) (q (q (w 0x1f640878fa09f4b 0x3e9e21584069f43 0x23227d4c6950a51 0x9b446148c98572) (w 0x353615c8d4c9187 0x3eae199827506d5 0xfc27d6c24b03b9 0x39c0074faf8712)) (q (w 0x17dc45d82229f63 0x390a7d9c1b71aca 0x266416b4e438712 0x3ede31286b69f6b) (w 0x3bbc35b864f06cd 0x3ee6349831b0d52 0xd9a7ddc6d51279 0x189432a4fbd96aa)))) (q (q (q (w 0x1ccc3a9833c9f7f 0x3f0e0d582cc9f83 0x177a7e2c4b109a1 0x8cc4714fc7941e) (w 0x29ea7e4c2ed0432 0x3f2e15c89a31e7a 0x2a2a7e6c2530e91 0x18d42ef4fcf8a9a)) (q (w 0x26260c089889fa3 0x34fa7e9c42307d9 0x63c1b94d3f8be2 0x264e4c989b49fab) (w 0x3f5e07e899905b1 0x37a7eccb551f7d 0xac6ce4fdb82be 0x34fa6cec5bd0b76))) (q (q (w 0x75c2e74d3f8102 0x18244624fdd8c42 0x2ca630d8b289fbf 0x3f865168e5f001d) (w 0x1952702ccc51c09 0x33ca7f1c65b0882 0xe642e04fe582f6 0xcdc7de4fe78c1e)) (q (w 0x3efe13a8fbe9f7b 0x178a7f4c05b0279 0x18ec1ed4feb8c36 0x3fbe00c8ade9fdb) (w 0x3a7f8c1810901 0x95c0fc4ff39416 0x3fde111821f1feb 0x5da7fcc45b0809))))) (q (q (q (q (w 0x16ac2694ffb9a06 0x2bb61898aec8b57 0xb947fec24b1695 0x1cea800ce471fff) (w 0x5ec48750038e32 0x401624b859a921f 0x401e02a83af080d 0x397e0ab8e5f157d)) (q (w 0x3dea804c12305e1 0x28041be4f7b8326 0xefc6ed500b8316 0x7660ec89209bb7) (w 0x1962490c3af1fd5 0x3a3c0d54feb88fa 0x3dbe1978f6ea01b 0x122c807c4970839))) (q (q (w 0x404e23c83f2a023 0xfd27a4c1a11e91 0x940b7501588da 0x406623c8a6aa02f) (w 0x2d9a4b5c17d12d5 0x98c1794b6782fa 0x407631985e2a037 0x16f280fc2370385)) (q (w 0x177a810c39f0382 0x97450a50238c7a 0x3f1e7e385e0a04b 0x1f6a813c3c90bc5) (w 0x6ac45150298232 0x40761e4901ca057 0x25fe117897f2045 0x1ca660c6331981)))) (q (q (q (w 0x72449040738302 0xbde17b8afe9243 0xa92640c5e71901 0x408e06a80cd04b6) (w 0x3bba816c46b0afd 0x16409f502f8e8e 0x40ce0c880d2a063 0x196281ac2370b7d)) (q (w 0x1744c150378d66 0x40ee13a8f8ea073 0x3a7281ec63d1429 0x14d40b24e9d8c3e) (w 0x410602e8208a07f 0x377a4fbc50f13ed 0x14347174ddf8ada 0x38fe15c8e3e9c5f))) (q (q (w 0x40727f3c5f31fcd 0x1b3c6d8501d8bda 0x39e62868e789b63 0x3eea660c5ed1981) (w 0x1b4c4fd50438326 0x37260eb8dc893f7 0xf9a7a7c3b91e9d 0x65471843e7806e)) (q (w 0x11bc033891e9c63 0x41161d485c0923f 0x502823c3cb080d 0x412e0bd904980d6) (w 0x102a826c68705e9 0x18746fa504f80fe 0x73c72a50518c46 0xfb448f83f09cab)))))) (q (q (q (q (q (w 0x414e4b9862e923f 0x54282ac1a10599 0x14d40b850578106 0x416e1b0898aa0b3) (w 0xfde1fb84270751 0x25fa82ec68b05dd 0x1aea7c3cf87128e 0x1a2c30d82f5065a)) (q (w 0xebc08785e10bc6 0x417e2aa892909ee 0xb32830c3150595 0xd40ef50638562) (w 0x2f8e1d78be2a0cb 0x13a2833c6350ce1 0x3f143f050698052 0x41b60f7822ea0d7))) (q (q (w 0xdaa837c26f1609 0x3c6281dc3692076 0x14546df4f198342 0x28408481769b7f) (w 0x168c2f48912a0e3 0x1f5c03487aaa0e7 0x96411750758282 0x178c43b86e0a0ef)) (q (w 0x219c35a832d0c36 0x1b862aa905f0cee 0x69c4ff838b11a5 0x1f7c03587aa91a7) (w 0x1c2c0af505f8282 0x238c15f82f4a0f3 0x179434582eca0f7 0x219c1d7861b065a)))) (q (q (q (w 0x41f627b84fb114a 0x21fc30d8e691d05 0x33e608c8cf90232 0x92c77382f91dd1) (w 0x391c1728dcf10d2 0x2292734c119055a 0xf427d4ee79242 0x107283fc11d05ca)) (q (w 0x14546835081889e 0x420e13c820a9a0f 0x37d2842c3a10839 0x1b8c7a24df5806e) (w 0x421e0bc813e9e8b 0x40c2844c75b0729 0x68c6be5031822e 0xda41988afe9afb))) (q (q (w 0xab46be508b86da 0x423647d841c9afb 0x13dc27c85531be9 0x105c20c85709beb) (w 0x9c01180cc8ae3 0x15e23d8056a11f 0x1564848c4b709ed 0x11bc7718658a127)) (q (w 0x39da771c76f1e9a 0x72c4954e778972 0x28cc27a50958676 0x425e01383049467) (w 0xf5c2f2845f00a5 0x219c51986baa133 0xaa64f482a89467 0x27a621384530839))))) (q (q (q (q (w 0xb3a08ec11d164d 0x1cf437d4b278346 0x426e4f587588df7 0x2b22501c6051405) (w 0x5c0d5509d855a 0x36ee1568dbaa13f 0xbb2850cbdf0fcd 0x31ac20e50a38d1a)) (q (w 0x1eac23c87dea14b 0x42a60e88a4ca14f 0x1a3a4b5c11912d5 0x8ac1ab50ab8982) (w 0x19fc49450ad8452 0x42c61228b72a15f 0x139a859c06b2025 0x331a85ac5bf1d66))) (q (q (w 0x41416950b78aca 0x42ee25b8856a173 0x372a85ec3511999 0x39ba85fc8570cf6) (w 0x42f2737c1d1076e 0xcb47c950bd8c82 0x3e4e08c8e8313c2 0x4647c9854d09f5)) (q (w 0x430619c873a9f27 0x15fa6cdc32d1b35 0x1b484150c3a14e 0x413e28c904ea107) (w 0x279e4f3867710ad 0x2d3a862c1f305d9 0x74477b4b4f84da 0x431e28c8cd69def)))) (q (q (q (w 0x139a864c253068d 0x398c6f450cb820a 0xaac08782ee9cc7 0x2d4c60b8176a19b) (w 0x433e08287d8982f 0x222a868c0631919 0x2cc2869c61f077a 0x94c31550d582fe)) (q (w 0x19dc43390d78d6a 0x146407f84e890cf 0x17042d18600a1b3 0x18140cf90db8b7e) (w 0x29ac32d820b06fe 0x29ae1f1827d00da 0x437639a87130305 0x101286fc6890b7d))) (q (q (w 0x1dc00750e19892 0x439662d87dea1c7 0x37ca873c4c10839 0x24140aa50e98c3a) (w 0x6243d650eb81fe 0x4d609a87d8a1db 0x30b2780c11b1e01 0x37345218739049e)) (q (w 0xfb400a8394985b 0x12e47ad50ef87e6 0x5403886f50dc6 0xedc52283ed07e6) (w 0x3d6e34185e480e3 0x32da878c3b71f25 0xe6c20350f38232 0x542da50f58bee)))))))) (q (q (q (q (q (q (q (w 0x39bc3f445b58026 0x43e61db896ea1ef 0x1f5281ad0352169 0x10c17a47078e0e) (w 0x2c465888a52a16b 0x43ee24384930839 0x37525e8c06517a1 0x370c3974dd58972)) (q (w 0x64476b472f876e 0x278416f85d29daf 0x43fe33a8dcaa1fb 0x3a0c4f086b309f5) (w 0xabc83051018232 0xe1403283f0855f 0x157c6ee87830dc6 0x278427d84b70892))) (q (q (w 0xedc08c8a45195a 0x6dc3ec46e39b86 0x418619a8cf88f07 0x2bda881c06f0fbd) (w 0xe9c2df4af783d2 0x2dc414151058382 0x2fc60c08bf0a20f 0x176c884c4590c89)) (q (w 0x1a14826850704c6 0x24c2885c6c90d96 0x4ac6d7510d870e 0x15a428784fe9b5f) (w 0x17744a3822ea21f 0x1a0c34f86a1162a 0x1b443188c510d8e 0x1a148875111869e)))) (q (q (q (w 0x44560c88596a227 0x445e5fc86c30bc5 0x3c1288cce9b05e5 0x43453e511b8116) (w 0x12fc28484fea23b 0x27460c089d0a23f 0x4f262ac4c718a9 0x448e2839121821e)) (q (w 0x33a2552c6331549 0x30040074ce98daa 0x449e0098204a24b 0x30d276dc1cb1db5) (w 0x109430651298c0a 0x10fc33d84f4a257 0x181c32a512d9856 0x177402881f4a25f))) (q (q (w 0x3f143f151318bbe 0x4fc5fb83f2a267 0x1941568ec2a26b 0x4ec0a082cb0066) (w 0x44de01981409d87 0x1f7489cc17b0f55 0x44f602882f4a277 0x107289fc3c709fd)) (q (w 0x44fa8a0c44f0856 0x449289fc5670a1e 0x12141e38c111c4a 0x258a242c5670a1e) (w 0x41b42f251438346 0x440c09e506d8b46 0x31128a2c10f2207 0x1792622c50f0ace))))) (q (q (q (q (w 0x13fa8a3c4ff0d12 0x159c66e51498d12 0x299420e4cdd883a 0x140c299857294cb) (w 0x13f41ef45738a0a 0x18ec1e985dca297 0x453e3a78736a29b 0x4ec0a0803305b9)) (q (w 0x2443d542dd9862 0x3d2c0288e4ca2a3 0x70453189b0a2a7 0x455e30286aca2ab) (w 0x1344019801515b1 0x456609d814109aa 0x4fc01a80370ba1 0x1d3c462515b9726))) (q (q (w 0x326e0858c9aa2bb 0x131c160812d01d9 0x458634684fea2bf 0x458e4028fc51005) (w 0x29aa8b2cfc51029 0x23541694a6b88f6 0x279a46ac2c50626 0x1a547ef51678aaa)) (q (w 0x64c4fa51698d2e 0x45ae070813293eb 0x45b625b855910ad 0x67c33c91290b81) (w 0x44a618d82cf0596 0x449242cc56f10b1 0xf34694851319e2 0xf043b2873699e3)))) (q (q (q (w 0x1d8c17f8732a2df 0x2b661e08ad905ff 0x1e6c17282b30e65 0x3f1456c862d0036) (w 0xdc06d8b8095b3 0x3c0c72e82e705c2 0x443a5c0c1d11b92 0xd9a8b8c56910fa)) (q (w 0x14442cc51738636 0x45de2a28592a2eb 0x45e6303865121dd 0x21fa447c88f0ab9) (w 0x9ec897487f866a 0x38bc6318502a2f7 0x318e28684bf0256 0x34028bec5ad0d59))) (q (q (w 0x110c4624d018a8e 0x460625a84d0a2ff 0xf728c1c3dd0a0d 0x150c5115185889e) (w 0x266e4cd84d09447 0x45d6369856922e9 0xa028c3cbe51ddd 0xce45d34b7196e2)) (q (w 0xe043048864974f 0x462e0988506a313 0x307e2e78c1f0b99 0x29228c6c54509d1) (w 0x4c4280518f8ad2 0x158c29e8594a323 0x46563028938a327 0x345a64dc5451935)))))) (q (q (q (q (q (w 0x2556349833512aa 0x464422c834f0d95 0x4646369856907ba 0x13928cbc0350279) (w 0x1a4c4da51998a12 0xddc46c837c936b 0x46763038786a337 0x372a8cfc2b90d1d)) (q (w 0x7a430151a18c3a 0x15ea8d1c5e50bba 0x469e23b91a58a9e 0x33b28c6c5172319) (w 0x158c67651a98ace 0x224e0cc8892a357 0x1a7c3508f870bb9 0x331c31885ef0d06))) (q (q (w 0x19dc27c4f878d9e 0x1a3c29c841ca35b 0x29f28d7c5a307a6 0x1a7c85551b18572) (w 0x34be6978922a367 0x10ac0e18021080d 0x10ae49185b90476 0x46d678486231141)) (q (w 0x291a8dbc67712b1 0x2a5e15c8a97009a 0x3072464c1271191 0x133a60ec59f1e06) (w 0x16c3974897912e 0x11b42c0472f80ca 0x46ee1e98aa4a373 0x32a016c02d20d1)))) (q (q (q (w 0x63c834c0d508aa 0x46fe30785b8a37b 0x8128e0c28b1401 0x9ec8b951c384f6) (w 0x471e1568d26a38b 0x420249bc9371e79 0x16542cc853d0a86 0x29a65348852a103)) (q (w 0x10725eac06f17a9 0x47262a48541237a 0x3a124f9c3d313e5 0x167c2e8888b049e) (w 0x40162a190049d0b 0x289c80291930839 0x26a602d89a8a397 0x5ba8e6c32d1105))) (q (q (w 0x5928e7c0e101ce 0x3bfc2be45318a62 0x30162618c049dff 0xd1a8e8c3191db5) (w 0x151468351d38496 0x15f421f8480a3ab 0x14542c951d78b02 0x476e7ff82e2a3b3)) (q (w 0x35028eec4210729 0xf3479651df8ac6 0x47862a084e29e5b 0x46328f1c0ff09c5) (w 0x15148ec518d81fe 0xa4071800ea3b3 0x138c0118ac481c7 0x15148c68c7102b2))))) (q (q (q (q (w 0x1b3c3a54ac5831a 0x479e17e8580a3cb 0x12a28f4c1250a05 0xe8467544a988a2) (w 0x10642a380aa99d7 0x47ae07d81508157 0xd6a134c2690175 0x27c4363435b8606)) (q (w 0x47b622d89c893e3 0x22c2448ff91391 0x47be13c82089ff3 0x3db28e5c5092395) (w 0x28041bc4917922e 0x47c61598eda9edb 0x47ce0c58acb2015 0x39828dbd1b70d4d))) (q (q (w 0xcec3a44e6184fa 0x47041a451f58672 0x2e0456c4349943e 0x315e2498c569703) (w 0x3d92076c2c301d9 0x348c1ee51c18c1e 0x117c13451f7985e 0x19402d895e84d3)) (q (w 0x1fec7e287f8a3f3 0x47ee28885170ff3 0x47f625f850d09fd 0x47fe7a5915307b5) (w 0x21b2900c6d1198d 0xcd48fa486d90fa 0x114c227886ca3eb 0x480e19a86b690db)))) (q (q (q (w 0x43ba902c6111ec9 0x167c59a52078eba 0x309e00d8c26a413 0xba634682e90a0d) (w 0x168c2f482630bc1 0x190e3218647079a 0xc02905c08b1891 0x105c6a943018566)) (q (w 0x31e663c87589aa7 0x46ea70ec2a31c39 0x435c35c51bb8bce 0xfd401b83c4a1af) (w 0x11942bd520d87da 0x2282908c557241f 0x218444282f91f9a 0x484e1ec85029f9b))) (q (q (w 0xbc2621c17f1885 0x43d290ac2c1025a 0x139a87ac0810796 0x485e1cd84c301ee) (w 0x23ba553c103154d 0x42470048ef81fe 0x486e2a1841ca433 0x3f3290ecf030d6d)) (q (w 0x231290fc57d02fe 0x1ae4450825316b6 0x1b5480252218d26 0x33ce0be8cf2a447) (w 0x2e52604c69f1811 0x1b445b75225874e 0x489e04e843896df 0x164a914c00b0609))))))) (q (q (q (q (q (q (w 0x47e43b7522b8322 0x48be0368182a45b 0x2eca918c2670c8d 0x2aa919c39d1712) (w 0x48d60c6800b01f6 0x2a4407881bd1aa9 0x9c21983a8a46f 0x7c020800ea473)) (q (w 0x1a1c176523b81c2 0x10f4896523d8d9a 0xc0c1199076a25b 0x12dc25c891ea0ef) (w 0x490645e8140a47f 0x16b48958c2123b9 0x94c4b94c218032 0x37cc43090d716b6))) (q (q (w 0xe425adc6930ab2 0x19ec7c44391802a 0x2fba7c4c4fb09ea 0x36fa5f7c3db08ae) (w 0x3cea6dfc1910a8a 0x1324351524387a2 0x1a8e13382f48993 0x2dea922c1ef142a)) (q (w 0x3a442e52478606 0x2172923c0e5248e 0xc1c1858b7b01c2 0xae42d192470d1e) (w 0x8f407a82d6a48f 0x7bc11781bd0b76 0x492692382b90b46 0x492415c80e105e1)))) (q (q (q (w 0x16ec11e82d6a497 0x13ec420423d837a 0x49363f28def1142 0x492c11e8a7f045d) (w 0x168c92392490bbe 0x132c54752478572 0x184420d82d7045e 0x40842dd83db1b3a)) (q (w 0x20da547c0090382 0xcb43f18fc5115a 0x43c15c81f305ea 0x40846ce8fb4a493) (w 0x4924925c00f0382 0x168c926810f248a 0x492a924d2470572 0xebc2f081ef03e6))) (q (q (w 0x491c15c85a32492 0xe9411e8616a493 0x2a3c2de85bb1b3a 0x7cc00781c12042) (w 0x168c2ef85dd142a 0xea250ad2470572 0x16ec0e08ba52486 0x132c20c86171246)) (q (w 0xae42d1894d0d1e 0x2a3e50a8631248e 0xac6ce9243001d 0x168c0de823d0b7a) (w 0x1782925d2470572 0xae42d181f31416 0x1642926d247001e 0x1a3c20e85330a5a))))) (q (q (q (q (w 0xc1c319865d0cbe 0xb5c924851f0c2e 0x16f42dd8d9d074a 0x493471f81c12042) (w 0xae42d1822f151e 0x14b69258a150c36 0x13c007902107b5 0x7bc31f92450bc2)) (q (w 0x491c15c85a30a5a 0x46fc20e452d942a 0xc2c34784c1210a 0x176c1ed804f05ea) (w 0x2c5463d822f0572 0xc2e319852d0b46 0x7cc299c1c1001d 0x197e4d8800e8cbb))) (q (q (w 0x178432ec1f30cba 0x14b42d192470616 0x3c0e0865e8617 0x168c32e85de8cbf) (w 0x16f232ec52d248e 0x1a3c0de823d09ba 0xbd450786c111c6 0x7cc2f0804f248a)) (q (w 0x491c15c85a30cbe 0x3a11ec65d0a5a 0x8f418592432042 0x8f692385a30cba) (w 0xc2e2d192470cbd 0x185a26ec3d91e75 0xe942dd841d0c66 0x14b62d1800f174a)))) (q (q (q (w 0x25b429685330b79 0x17740f7924b045e 0xc2c92382b90bc2 0x14b62d1823d09ba) (w 0x8bc0f78fd10c2d 0x16ec1d2841d12da 0x492c00781c10b7a 0x137418592470572)) (q (w 0x8f429683d30b46 0x8f42f387ea847b 0xe9624c90328617 0xae490a8ca31fe5) (w 0x3a296c23d0bb2 0x4cc1784533a42a 0x13e232ec2b91416 0x1d8439a8c8d096e))) (q (q (w 0x477423784670eb6 0x25bc74c8b990032 0x3844d14a0f84f6 0x197417682f113d6) (w 0xae43e48a0f1026 0xbc250ac82f075e 0x208450a8e3f120a 0x17a415c85a50fe2)) (q (w 0x14b411e85d90bd6 0x38fc8048ff2942b 0x3a644114a8f8572 0x2c567e287f30f96) (w 0x285629691331429 0x1fcc3e5896f1045 0x40267e2883e9e77 0x179c2968a15106a)))))) (q (q (q (q (q (w 0x29cc176452d847a 0x197615c865d119a 0x1efc3eb8a0f0fbd 0xebc2f585e90b4a) (w 0xc2c547852d099a 0x4f2507c23d0bb2 0x195412781df0072 0x16fc3ad86050e4e)) (q (w 0x2e640cf801923ba 0x1bc1bf89dd1d32 0x1f2c4118f3b04f6 0x169416d8a0f0fe6) (w 0x17ac2f485a30b86 0x2a3c29684cd075e 0x1f74185823d0bb2 0x8f42ec8a8f0cba))) (q (q (w 0x14bc5df41df8a5a 0x139a297d225220a 0x35c48d783a10a92 0x1a3c297800f025a) (w 0xf641e984bf1632 0xae42d1852d03be 0x41b40f786a283bf 0x139e0ef82b9045e)) (q (w 0x265c296ca7f20d9 0xae45bd89a3063e 0x14b4117452f83be 0x23344d183070bb3) (w 0x271407c81df0572 0x1a84107465d8b46 0x77c15c85d88d47 0x82c0cf8fb48bb3)))) (q (q (q (w 0x1efc3ef806f04f6 0xae43eb87dd0fd6 0x8f42f585e70bd2 0x35e2507c5d9045a) (w 0x49c5074a15837a 0x179432388e305ea 0x8f42f382b903e6 0x1764116841703be)) (q (w 0x14bc2d183a1142a 0x3c71f8a0e8bb3 0x285432e852f0bb2 0x4ea2ecc5a30742) (w 0x42c2ec4647a276 0x283e47192308bb3 0x261e4f58997130d 0x18ec36090ab0839))) (q (q (w 0xcb430d88ad103e 0x10748d9923094e7 0x5e473f8848951f 0x349459886d908ee) (w 0x22b43fb8855105a 0x2a3c22e863b08a6 0xcb4133898714e6 0x17642f385eb0572)) (q (w 0x168c0f985e50c36 0x176611e85e903be 0x17a42f591030fad 0x176417a810f047a) (w 0x17663df82b903e6 0x1764539c12714e1 0x4348d845d98572 0x176632e85d9001e))))) (q (q (q (q (w 0xae48628a7f130d 0x77c2d181f30bca 0x217454089868cbb 0x265c192852c951f) (w 0x3840078ad1063e 0xae4297865d151e 0x4bc538452d83be 0x14e455086a48a5f)) (q (w 0x457c3478523061a 0x2662186c4c713f2 0xb5c2f282f504ce 0x2c544ee819f0392) (w 0x3f1415c830d0f96 0x4b43f1426784f6 0x29ea133cfc504ce 0x168c1338123246e))) (q (q (w 0x77c11e85eb0bd2 0x99e185852d0bb2 0xae471f8a73001d 0x3c0978b14861b) (w 0xae416a8a7d033e 0x17ac185827b0bd2 0x1976133830d047a 0x42642f28a0f05e9)) (q (w 0x81400780550392 0x67c0e081bd0416 0x8f42f382b90b46 0xcac27346a583be) (w 0x197435282d70646 0xc2c13d82b904ce 0x8f42f487de84cf 0x275c53d426784ce)))) (q (q (q (w 0x1b7232ec2b91346 0x7cc4e786c70ad2 0x238c35082f50bae 0x179c2f582b909ce) (w 0x1f5a273c52d047a 0x99e11e85eb04ce 0x99e13385d90fc1 0x349432a846713dd)) (q (w 0xc40f985e50c36 0x1f843ef827b194a 0xc36078830c8d4b 0x1a3c50a84af0dcd) (w 0x139c31d86c1083a 0xcb445687f71bbe 0x7cc2f282f50c36 0x1fc47e287f3194a))) (q (q (w 0x17a415c85a30d4a 0x17ac18585d903be 0x32920efc267047a 0x3f148a287cb025e) (w 0x208476887c88617 0x77c08787d70616 0x17ac2f48267061a 0x1f720efc5d9047a)) (q (w 0x1f820efc1df0a5a 0x2a34554423da266 0x179436182f484cf 0x163c61e81748617) (w 0x35640e184390456 0x42142a185bf203e 0x49c097851f0a42 0x17a43d1841d03be)))))))))) (q (q (q (q (q (q (q (w 0xc360f985a30bc2 0x126404d80b900a5 0xbca04dc5430872 0x148425f85070d86) (w 0x18f42f085e90136 0x16fc6ac81f30bca 0x26e3d181df0b46 0xbd205cc34f06e5)) (q (w 0x1072273c68f0d82 0x3140ba452d8a92 0x27403b805302ca 0x26c28b852d0872) (w 0x407c6ac81c30456 0x10740ef90850b7e 0x168c2f085e90f46 0x14e007830d03e6))) (q (q (w 0x20fc3f991c51029 0x1b0c28387fb0137 0x352c17988f3065a 0x1e6489540c583e6) (w 0x17947e280c48bb3 0x3c0f987a30b46 0xc3402987e103be 0x238c6d44053801e)) (q (w 0x14c30a822f018b 0x7cc2d185e50c7a 0x8ba029c00f083a 0x344481e81b320f6) (w 0x163c21c430d8bd6 0x185481a80ad02ea 0x23cc15f88e302ca 0x150c1868a0b05e6)))) (q (q (q (w 0x77c2d1851f210a 0x10741ec83d1009e 0x1484007805303e6 0x3c02983d107b2) (w 0x15244e392268b1f 0x35640e182310c2a 0x1141e8841d03be 0x421400780530096)) (q (w 0x1d62352c58f0a2e 0x1a942df861511c6 0x13c20e85a3210a 0x165a352c00f00a6) (w 0x16e41fb842f031a 0x238c36186bd0c2a 0xf4428e804f05e6 0x168c0f985df07b2))) (q (q (w 0x26e835809a8c2b 0x185420e46c1a3f6 0x3c029858f0d4a 0x1b342c386c68c2b) (w 0x1b0428e4587a09a 0x161c196834f03be 0x1a9428e86150baa 0x13c1e883d903e6)) (q (w 0x147600780530b1e 0x17ac71e81b31bb1 0x14c027858f0a3a 0x26c3fc4053801e) (w 0x7cc0ef82f3065a 0xc1204dc04f07b2 0x26c007419d833a 0x3c02781f31a96))))) (q (q (q (q (w 0x1a342a484e08137 0x107404d90851fe6 0x4214186405380a6 0x16ec0d9897e8137) (w 0xc342738431057e 0x132c70785eb0b46 0xf6402780530136 0x14e007841d03e6)) (q (w 0x26e0f983d719a9 0x2212186c4b31f51 0xafc46c43d78636 0x139e28c911a8997) (w 0x103228ec39b2409 0x2312249c3970926 0xda435682470846 0x26ba2c3c74f06da))) (q (q (w 0x24322c7c037006a 0x351c44546158cf2 0x128c88a46a5952a 0x1b9e0c88cbe8d83) (w 0x1f923d1cc9b0fb1 0xb923f8c7d91936 0x25ca3fbc2e31f5a 0x3f4a3fcce3b164a)) (q (w 0x1cec3758939070a 0x2c8a1c2c6291422 0xe1427782b30b8e 0x21845848b110ab2) (w 0xe12277ca45076e 0x1acc73b8857096e 0xedc52284ef0672 0x18341c583ec870b)))) (q (q (q (w 0x13be3a3844d0882 0x171e49c84231b2d 0x13bc2208f8312bd 0x13d425b84b9118a) (w 0x37dc3cc88a109f6 0x13be39d873d0e6e 0x21843fdc2531141 0x25fe36990bc92e7)) (q (w 0x38c24d7c04f2295 0x4348aa49c78456 0x22a628a88a8939f 0x2a924f7c19922e9) (w 0x13148d54a0f8bce 0x29ee2f98c5694e3 0x3cb2547c4c723d1 0x12fc8cc4aa58a1e))) (q (q (w 0x21b62b7886c9553 0x261a477c51711dd 0x2c055434d869a 0x261e0938d8e8157) (w 0x225a351c6830d45 0xac84b4897870e 0x2c260858c168057 0xf7a397c06f0e5d)) (q (w 0x7ec53543dfa322 0x2c5607b88be94d7 0x354066825b0175 0x2dee24e91e484b7) (w 0x44c25dfc3992381 0x305e33685df04ae 0x315e367869f216d 0x1f5264dc53f19d1)))))) (q (q (q (q (q (w 0x95c2ef4cbfa14a 0x118266ac683129a 0x1dec3404ce98916 0x34467ef89388ef7) (w 0x46ec4fb83990839 0x2c0c3774aa5954a 0x2c0e0a0806500b6 0x460a21cc6130871)) (q (w 0xbb26a3c00d025a 0x3404c4d7993d6 0x45944094d8f8016 0x27e04f82049b2f) (w 0x36a62f4839f0b79 0xb8a6ecc129001d 0x227217dc2fb05f2 0x33b244ec5a30bd2))) (q (q (w 0x3dc6864e0f8ad2 0x6dc1fb8c169a1b 0x32042d185dd0382 0xa3a0dbc5e71eca) (w 0x32ac447428f8946 0x305e2218f1487ef 0x38c6220843f1141 0x41744708f7d045d)) (q (w 0x1ca470c2ef057e 0x94c2e9407382fe 0x47741f84e3b8496 0x18f44a64e3d87e6) (w 0x3cb604591ea9e2b 0x2aa279dc5451979 0x7444374aa9874e 0x3e0e6808b789efb)))) (q (q (q (w 0x3ea6260853d1931 0xa9a7d6cbef041d 0xddc11989f11b02 0x9aa119c34f06f6) (w 0x179c0f885e30096 0x2a9c3468a1a854f 0x3606638800e93e3 0x1d2a2c7c0330b1d)) (q (w 0xf34743474b8da2 0x29b41fc8eb29d0f 0x41cc1cd842a9d67 0x1244600442b8b46) (w 0x16e27e9c9f71f6b 0x22327d3c3991f4e 0x3032446c4c10a7a 0x3642606cb87075e))) (q (q (w 0x407e0828aa70042 0xae408080f11fe5 0x12cc25a8e42a067 0x351281ac4d509a2) (w 0x3a6a2c1290a26 0x379c007504d8042 0x312e2898c4b1a8a 0x144409284c71509)) (q (w 0x41ee7ef86a6a0db 0x22b418b8bc50ff2 0x23c459285c30d26 0x310c0bf88dd066a) (w 0xf2c20547f98fd2 0x16bc33d89589887 0x359c3848cf6a12f 0x19fc25984b5082a))))) (q (q (q (q (w 0x4ec8688140a133 0x153c5788580a14b 0x3fc0ac50ab8afa 0x8fc21b8618a16f) (w 0x42f62aa8972886f 0x3f3e2bd8fcf0cb1 0x37427f0cd451fc1 0x1cd45694dd18d9e)) (q (w 0x43161f5820895a7 0x13d2868c9031825 0x2ff457851159e8e 0x1df41fa511b8c0e) (w 0xec45d151458706 0x26ce4d982e29747 0x2f221d1c3a309d1 0x106c2a544e98536))) (q (q (w 0x84489454b882e 0x17625e4c68919a2 0x11942bf45d98e7a 0x19144a686cca297) (w 0x10543068bfca2ab 0x1a4c5a0515f8f32 0x26fe05289be9683 0x45961e985671aed)) (q (w 0x107288bc3cd222d 0x18c462b86cf0f4a 0x8bc4a689328f4b 0x141c2ed86cc9267) (w 0x415e07d90568bb7 0x16028bad12d0829 0x9242e945878b0e 0x464671d836b048a)))) (q (q (q (w 0x46662bd84230d4d 0x457a8d5c0a701a1 0xd2411951af8e7a 0x1742119c6d31ef6) (w 0x12bc33d82e517ee 0xccc3744bf78cfe 0x1cf46558af09ef7 0x46c67d5857d0b02)) (q (w 0xc0634d83390601 0xa02215c5e90855 0x183c33640bf817e 0x46ce2a88fde8503) (w 0x11a48dfc5530af5 0xcd40e88c0ca3d3 0x2e0e8a48b82981b 0x457a8a4c04303f1))) (q (q (w 0x1941fa51eb9d82 0x3fa608a8fe8a3f7 0x3022902c5452455 0x143c7c14c098836) (w 0x2dc65b88658a44b 0x3aba731c1191cc5 0x37bc4304eaf88b6 0x226c8a08408a44f)) (q (w 0x72c04f489b8bee 0x28962b58a24813f 0x44c250eca1d0fb1 0x44c631885a30bce) (w 0x450629e85651125 0x1f624cbc9970fb1 0x185435b4d659aca 0x30a230ac33503a2))))))) (q (q (q (q (q (q (w 0x46a420e522b8222 0x257c7714a7194e2 0x168c2f38c7aa353 0x464e2849192a46f) (w 0x4916192829706f1 0x2e0a923c69f0d91 0x8ba5c1c3cd0a1e 0x25e44624307860e)) (q (w 0x3044043800ea493 0x127c28789f9080a 0x48cc2044087879a 0x492e909800ea467) (w 0xe8a3c5c6070f15 0x4a4909524d8a86 0x5240a389f0a49f 0x27c615a91f0828f))) (q (q (w 0x30228f8c2b91a9d 0x44ac26a52518ada 0x495612f81f8a4a7 0x228a92bca110df5) (w 0xce408881151e92 0x49660e8892b1b76 0x18a40eb8dc904a9 0x2baa92dc33b049a)) (q (w 0x2c9412a525da482 0x15b447d88a6a4bf 0x39941a148fb8d3e 0xef48cc87470eae) (w 0x13dc27d8677096e 0x46417281d71c8e 0x15142ca4343855a 0x109461147578326)))) (q (q (q (w 0x1b32931c5ad24c3 0x16b46114f5b9eb6 0x228c4c884d50032 0x34a41e690e09847) (w 0x92c0ec50e18a26 0x766156888305ca 0x31267968c4902a1 0x22fa6a0c56d1a81)) (q (w 0x146c08288bf8a86 0x49961e58402820b 0x275216ecbe105b9 0x4946694be1996a) (w 0x131c50b526781e2 0x28dc00782c11a52 0x4ac2898d45125e 0x285e1588e70925f))) (q (q (w 0x10126a2cdf710c1 0x3e12738c0510086 0x10d430c4f858ad2 0x17b41e68c00a4d3) (w 0xf1c2b38460a4d7 0x49be09e87d4a4db 0x20da938c5151e75 0x49d642092739f8a)) (q (w 0x1814699c37f1a65 0x32862f98ca0a4ef 0xbca51fca3f0fb1 0x186293cc0430082) (w 0x477c5bc527b8452 0x49f6287812d13f2 0x1f6245fc515117d 0x410c3f54b2b9656))))) (q (q (q (q (w 0x25e425985a8a4ff 0x14c40bb528189aa 0x4a16194928382de 0x2312943cf0d15c1) (w 0x2f4c3ec52899dbe 0x21740968f9a97a7 0x183242ec2b91b12 0x36f621184811b7a)) (q (w 0x5e41b982a30f55 0x24e45b38dbd0b02 0x1aac2d28313069a 0x1a4c3f587d7000e) (w 0x141a7cdc5570aaa 0x131c09688fd07fa 0x217400789eb1c4a 0x37bc6c4832710be))) (q (q (w 0x3e6c2fc854d0572 0x487c35787df0fd6 0x2bb4442485d8fb2 0x21ac3df48fd90c2) (w 0x1f943ec82b910ba 0x314464f485da4fe 0x362652383750896 0x1fb41a786d1152e)) (q (w 0xae43f5885d064e 0x3e3c845485d8fb2 0x132420e4f8fa0de 0x3e6e22984a48993) (w 0x491a845d03d1265 0x10b47cd528b8aca 0x32f4686800e885b 0x166e24c859a9f37)))) (q (q (q (w 0x8ca48ac31b1229 0x1e1440842338326 0x2902946c8191026 0x2e249254a4186aa) (w 0x4a3e85290aaa497 0x3192003c0070fb1 0x54c0ac8c710246 0x230630388c098cb)) (q (w 0x5da52ec63114b9 0x49ec33652919332 0x4a4e1d884eea4f7 0x35d465952959356) (w 0x227e5c4889e9967 0x256294bc2fd1189 0x3e416b4915922a 0x415c8715299857a))) (q (q (w 0x153c848505782a2 0x438e4f988f8a123 0xe8a4c9c6071325 0x3e621d1c41d1aea) (w 0x27a4205529b865e 0x2fe24f4c4090bc6 0x347c49d810f0392 0xcd419990529a3f)) (q (w 0xb8c4f882e6a53b 0x333631d8ccc93e3 0x16521f7c3c507dd 0x4a860c6929f9e3a) (w 0x36025f0cbe10fb1 0x3f41938de71496 0x47826c0c18b11fe 0x45f446051e18982)))))) (q (q (q (q (w 0x2a0a8bec6071742 0xc4c4ce4a8394aa 0x4a9608c87e2a547 0x27a6020804d13d1) (w 0x2c84086802d1b21 0x166e0c8859a805b 0x6442cd8a2919b9 0x85e10b87ba9643)) (q (w 0x3f1a66ec6231fbd 0x170c0e48ee90486 0x4a9e617841c9b23 0x220a161c2c30991) (w 0x1ac59644c995d6 0x2ed2954c1790282 0x1cd48444bb58392 0x4aae24c8596a113))) (q (q (w 0x166c2ca89271e5d 0xf412281da8b37 0xdfc89449278caa 0x4abe0c68598a55b) (w 0x1eb2958c5451a19 0x310a959c80d121e 0x470a621c41d0922 0xcbc7bd51c383a2)) (q (w 0x4ad619387d89ef7 0x43ba95bd08509c1 0x7295cc6070c12 0x18442ff52bb84ba) (w 0x113c1e989470cde 0x19bc348895a8bff 0x3fc48449478d8a 0x63c1518d2aa57b)))) (q (q (w 0x15242858b149a57 0xc9c43487d8962b 0x2e3c77e43278626 0x2b4656887d8971f) (w 0x4f2272c68509c9 0x17b468d4efd80ca 0x38c42ab857a9a37 0x156c19d8d10a57f)) (q (w 0x37cc45088ad174e 0x34e61e38d389a23 0x19f433d85ab0599 0x32c02291848b57) (w 0x26e675780a51372 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412152194057900466201),(13,56631425687559),(14,7674638256168252850309),(21,8117549285463603429509),(22,990910679572979845),(41,42374010715946587046437488984683856004),(43,508946894765039623),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(67,571996308418521763055471616145),(77,9408879933364500881543),(78,1080987069898621072),(79,247725470450524196),(85,1013422626838839429),(88,1216014784571498502),(92,9408708775686329204896),(95,91880723694654925293494281),(98,1148520721599004838),(113,98417364869254),(118,7748474768760792842387),(130,8301994212603360354457),(142,391843407506776071),(154,8265100717856723771444),(163,7859128211055597133957),(182,66800826099900788803485832),(206,4543804510728801145635251411878028),(219,596759038729724023150413791413),(233,463924642588205063),(236,31131979925116369596727300),(237,2140065532221638107142),(239,127008962437301),(263,77077544414117043620905126),(264,8707894634869595381927),(267,8855337954478413062225),(274,56631627227183),(275,26911129646),(281,1148549861475885239),(286,1753300),(294,30239925592079),(301,62871743399174749788635270),(307,1080969473349263401),(308,16040190086),(320,72846562326921515114274992),(322,59380540940324),(327,72846082454832482526281868),(339,596759038545247553771170816135),(340,9372026958920956649616),(343,4362559541),(347,14646976032994075500562),(353,1017926779175133331),(356,4026966052),(366,454916894382882841),(372,8191322751510859112615),(379,1819557058157355049),(381,33539064520726),(382,5704917069),(383,12064612022053197168678),(384,571990141984759834),(386,8117549265121833009292),(387,138001394286764),(389,5172586445541862751690318784282774),(390,51683154108442),(391,1153061707239088283),(403,12953559095),(416,1432213955031851062),(417,2555838655028122767142953408700441),(418,5704556549),(419,567488191557713966),(420,1153027619761160337),(421,140200686117036),(422,1031430430359216309),(429,1144019321397625006),(450,4685972950911552135223),(456,11953868503918762827785),(465,8043753310768690528389),(466,8301958167859664371848),(491,8523358261),(495,347126234128313063458570337420229009883270),(499,3689691127350883926025),(503,6612318096553315727870111797805062),(507,3542202751401538994252),(508,66498779337646440900370566),(522,224306412503116),(533,594281042772633439780231086248),(534,8855513638850856026253),(539,15906668685),(540,72845898136035275568423052),(547,38387453479846891496267846),(549,9445818439365111021737),(550,572019280922140745),(570,53331481591825),(575,29017540449518823783596048),(577,33853465129440271045066768),(578,8560302678328783478967),(584,123709689569481),(585,72846340893926240267346056),(596,8855446084306689687696),(597,8412688192242479177875),(598,574473094970082794893888102536),(606,463924644064911433),(612,14646994047942407692292),(613,860288146155643045),(622,8560329705974398378119),(626,1130522268021588116),(627,959377231817392261),(628,132503634845841),(631,314469716417146871003402944558),(654,8892371100950303678637),(662,121510666346702),(663,1040449723704950919),(664,121508518387858),(665,968374536339767428),(669,9408852908469007302810),(677,123160135106767),(688,463924644199129120),(696,123160269340877),(697,76775054659769705311027350),(707,3579073717151432409120),(711,47832446869511),(717,77380661308244735986761873),(720,213861857525859),(724,4132561619851944771660),(725,55531981676597),(727,55531914502217),(730,59380405968901),(739,69824156344390),(748,4132561619850535321646),(749,5172633488774476053746941877870742),(767,348489191548167299690793469059296006611112),(778,4685968447310448222249),(801,76775645059170552631640265),(803,105562780147734),(804,1144045712428294318),(811,4169450593401734242312),(814,864791745917010068),(815,70126147164364877029589126),(846,4132561619851944796238),(849,9408970008105223291046),(850,110621361578704934185582662),(864,9445818456959444811921),(879,213856219611140),(880,70126220757660545743331415),(881,38084963779533401053650969),(882,1787951593732325385),(883,9408924968812025708689),(884,26105823278),(885,222652312633348),(886,3318039),(887,224851335888900),(888,7748447747163028619411),(891,3252489),(892,3350793),(893,4132570628149905670190),(894,3318031),(895,3186967),(897,3252503),(898,3173083187703512612868),(899,9371617095063800545304),(900,3350807),(901,3219739),(903,3318043),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(914,3350821),(915,3186983),(917,3252519),(918,3285287),(919,31133455808768451700531209),(920,3350823),(921,26374258734),(922,213861052039244),(923,26575585326),(924,216060075294796),(925,27112456238),(926,27448000558),(927,6778691661),(929,2271810629665761323893946283327497),(930,105007051849766),(931,222657145061452),(932,288263915149099054),(933,77077913376038258994585776),(935,532539),(936,3187007),(939,9445746397715736731841),(940,1040435979809554582),(942,3252549),(943,3318085),(946,3252551),(947,3318087),(949,14647120165776485146642),(950,14757823148216879308818),(951,217709342736460),(952,218259904036963),(953,224307217989731),(955,59380540940356),(956,3318097),(957,302088200883787143912926838834),(958,6778658893),(959,3219821),(960,3318111),(961,125905424130100),(962,454910296507981865),(963,59380406329385),(965,508962287793905705),(966,1148541615004664012),(967,8892371098750474723463),(968,270245117787422724),(970,270245117787709446),(974,8892362091551219982469),(977,123709488275508),(978,77077913376038260404134094),(979,140202833862860),(1015,8597047484457519939624),(1016,118211794960436),(1019,88859811125191751070040070),(1020,4685932415214894374937),(1021,69825297113135),(1022,572019281995890736),(1067,463922444504809545),(1068,140202699579596),(1069,12148121733),(1070,869295340913229876),(1071,103366241099909),(1072,8523595838),(1073,779213455983067284),(1074,7248453700),(1075,110621398472192531379150926),(1076,4026982453),(1077,106115020243097),(1078,9445881502405955821775),(1079,463909248217432086),(1080,463922444504735766),(1081,69825297104947),(1082,2576113625203072971356835363733508),(1083,1071984270166614182),(1084,47832447057945),(1085,572024230469492798),(1086,1153061708313116883),(1087,572017630178107414),(1088,423386197889835033),(1089,34088551882774),(1090,1040444),(1091,1013428127551529110),(1092,968391031363379333),(1093,60480052568134),(1094,1013430326977274009),(1095,3542202753600629358668),(1096,106113677860960),(1097,77077323035185857238147225),(1098,977365238222061640),(1099,55531042054180),(1100,8006751703236677795904),(1101,4645231414028416622768143690178696),(1102,1040457422434017446),(1103,69823436044574059461533828),(1104,8523726942),(1105,3691421732),(1106,572017632124526614),(1107,968384434159108228),(1108,1013427028241260745),(1109,119307280056392),(1110,8523726910),(1111,8449622213886123122823),(1112,8006706667240404090934),(1113,69825297129527),(1114,9408852905719019782279),(1115,10805780544),(1116,3172948079714691497988),(1117,106115355779241),(1118,30240126607365),(1119,1013427027905683604),(1120,62129185456164),(1121,105015239254048),(1122,405366852517576750),(1123,77077913330979720920457388),(1124,824258248953766023),(1125,12617949331),(1126,117110606307475),(1127,9408699765738161119380),(1128,990910129817165977),(1129,55530236583941),(1130,815249399357276221),(1131,8560262140434176327816),(1132,105015844151461),(1133,972894631259349139),(1134,571992890495336480),(1135,100617327526020),(1136,8892362072308558667926),(1137,140200551833772),(1138,1026904285508378648),(1139,8892375584755768656008),(1140,56631627382820),(1141,88520954478656),(1142,10805780576),(1143,1013427024415604872),(1144,69825498669118),(1145,116010759012502),(1146,5704810547),(1147,572019281996005438),(1148,8043753310768959438996),(1149,77077138554231571474866308),(1150,869291495844208734),(1151,972883634532065416),(1152,968358042658717828),(1153,118207768879236),(1154,100615582834820),(1155,8892235973167320187016),(1156,972894631259349140),(1157,65289410570967669760229521),(1158,571992890495352870),(1159,508942496047505425),(1160,972865490711019653),(1161,8560320698775009566884),(1162,454910296508080181),(1163,2555863417153749640113457493278761),(1164,70126147164355522254413862),(1165,4685909891719199383577),(1166,900803498021822473),(1167,2292135137996457148764911801876486),(1168,1044962114592628775),(1169,8855482116403384385732),(1170,178676679950412),(1171,279807698323351851813774360615),(1172,572010484829143110),(1173,34088551882790),(1174,7674768860557446594696),(1175,968384433085481113),(1176,62129185660996),(1177,9408857406568660320428),(1178,454892702644117542),(1179,869295345074798742),(1180,1040492),(1181,571992890495377446),(1182,1153054008711504032),(1183,8412616123095850721344),(1184,9445602264932790042685),(1185,1080989267109191734),(1186,62128917127200),(1187,77380661380312226032386224),(1188,9445818464106941382829),(1189,9408924972660719100111),(1190,140204578291884),(1191,35737685065760),(1192,4685909891719534927897),(1193,97311141625888),(1194,572019279445590071),(1195,83015275585544),(1196,55531042127945),(1197,1941626),(1198,1007701),(1199,218254266122244),(1200,696371),(1201,5704687652),(1202,9445602263833211363488),(1203,2056381),(1204,1080989268317151304),(1205,3579060193706555678737),(1206,1017933926738911410),(1207,328801260268757017),(1208,532533),(1209,8523595823),(1210,10133700633),(1211,8412616117598292582454),(1212,8187912261),(1213,1031423831812767891),(1214,103366375415972),(1215,1148541613930717359),(1216,9445818460806795624557),(1217,508960089106333704),(1218,4169401049959085973529),(1219,7969961814378463568007),(1220,53331213426705),(1221,8254881845),(1222,508960089106333764),(1223,495452588020785190),(1224,884821),(1225,7584129092),(1226,10804731912),(1227,106115557081140),(1228,12685058222),(1229,696380),(1230,5704810556),(1231,8560320698774472466596),(1232,46733808017444),(1233,99517749108884),(1234,900799097895395409),(1235,14966071328),(1236,328793011515498503),(1237,38387896282777701094899777),(1238,30240126844950),(1239,1035947224730230935),(1240,8560320698775009263749),(1241,391851654649405462),(1242,8523751525),(1243,454892702174330888),(1244,69520614221783755847368849),(1245,491571),(1246,491573),(1247,8892267487368991350926),(1248,1031445275444158597),(1249,3726571094801937383449),(1250,1126024165952250003),(1251,7121222419309793493125),(1252,936832844864536709),(1253,999917878962200726),(1254,4649007398023202455628),(1255,1044961021927006341),(1256,436884902009708561),(1257,1044961022799282285),(1258,972895731307806868),(1259,1148518522240204950),(1260,9445818464106941358256),(1261,13825794191),(1262,328789163828887577),(1263,60480052420678),(1264,495452589698629654),(1265,9445881489759289999505),(1266,508946894765105169),(1267,4685981958111276752969),(1268,574474001738252496559116836999),(1269,106115691372716),(1270,117657945956485),(1271,9408852905719489896601),(1272,279253416218378244),(1273,8523409190731657134287),(1274,1153045212618539182),(1275,1040455223679312073),(1276,972895730301067411),(1277,77077322904563873509220500),(1278,9408965501208202059959),(1279,55528894382085),(1280,12953559214),(1281,1031448570488528965),(1282,60480052568102),(1283,745532),(1284,1153045212618424494),(1285,109413689344135),(1286,99515735351397),(1287,1085494519158923462),(1288,4685972950911753486394),(1289,6752080344761731047497),(1290,8449626711987857039533),(1291,549493036447866899),(1292,972869339471618183),(1293,7969808689242353901701),(1294,1148550409083945012),(1295,1153027619761291424),(1296,67627347927110),(1297,77379554463064067738771616),(1298,77380661380305078804144288),(1299,77380144799408473029337248),(1300,9445746396066469306528),(1301,69520245214845787398537369),(1302,972888031169290373),(1303,67077793423420),(1304,1071983720074371111),(1305,69823804758733514997424190),(1306,7121289985949594280030),(1307,972865490711134341),(1308,58337607564899076342235230),(1309,508946894630821896),(1310,633902377621486702610177392800),(1311,9445818439364641030196),(1312,1148544910854865071),(1313,463926292795432998),(1314,56630687752199),(1315,1148524020133937318),(1316,1013431976379195542),(1317,103366240837765),(1318,463922444504735782),(1319,105014636109975),(1320,8855473099851636269140),(1321,463918595878494230),(1322,1044962122310688903),(1323,968391031027835033),(1324,14966317118),(1325,69826572509278),(1326,9445881516150925058238),(1327,77380661366797577248817318),(1328,124807187701924),(1329,124806717800596),(1330,68010047315149916877668502),(1331,9408852906269715513494),(1332,76775681907605658057818214),(1333,8855468541822558871569),(1334,8449599694789079015572),(1335,508966136420106257),(1336,8302007728900404772999),(1337,1040432131183157383),(1338,1130533264211607716),(1339,68009493737162027396350088),(1340,495452589698654246),(1341,9445818459157327061168),(1342,1031423832416747653),(1343,131403921899695),(1344,100617462079638),(1345,70126220951342822947627143),(1346,9408852906269715611798),(1347,117659959222405),(1348,100615380787239),(1349,1148555358832672879),(1350,1080943079768596521),(1351,972895730300821651),(1352,1148518522441531542),(1353,8117414159882596286597),(1354,56631627399206),(1355,1148524020133961863),(1356,1148550412104114353),(1357,117108257235078),(1358,6494006103054195196039),(1359,8855337954475728314409),(1360,9408852905719624155286),(1361,1153061708312854707),(1362,8892371100951109099721),(1363,7969952822022145908869),(1364,8449622213886928388229),(1365,9445881516150320775340),(1366,30226466255621554296102916),(1367,34156176199688195116933124),(1368,963869838073323654),(1369,125355601207437),(1370,508962288129548305),(1371,4021795574920730066990),(1372,30528992912474685042966564),(1373,14647138180724011745284),(1374,508960088569397265),(1375,824242854582960260),(1376,824258248953725061),(1377,9408924968811891458255),(1378,1013428677709602964),(1379,508929300297359377),(1380,454896551270432809),(1381,9445881489758954578080),(1382,508960089106292761),(1383,7047444454062500708488),(1384,103366039478324),(1385,27203930345656096844718084),(1386,68916889132202542184530068),(1387,216195324652478471),(1388,94294625376784096517971699047349349416032334577451012),(1389,508960089106317320),(1390,62128917159968),(1391,46733808074805),(1392,3800290510505160884228),(1393,91812442480676),(1394,9408924972110828871846),(1395,106115355779217),(1396,69823350923296),(1397,1787959290313760772),(1398,869291495843684413),(1399,4685981958111746252841),(1400,1837530776884428881),(1401,283757015711555592),(1402,99515802632324),(1403,1040435979809628329),(1404,495452590638030889),(1405,19042611016973841802141704),(1406,508942496047636512),(1407,1819489987478298665),(1408,7315562573),(1409,1842012383460196377),(1410,571992890025566240),(1411,69825498669088),(1412,564567156693426008650593665184),(1413,34088551653395),(1414,106115690905654),(1415,65893393982526506367336588),(1416,3800421132488084480022),(1417,105559626096665),(1418,968391031631978643),(1419,122604070322238),(1420,117110136283270),(1421,463924642386993193),(1422,990910679573217461),(1423,9408812373322977894601),(1424,9445746396616225120401),(1425,53881573171255),(1426,69822679752751),(1427,55529364168745),(1428,131407545245776),(1429,9408924967160811806772),(1430,12953329680),(1431,328785314934104086),(1432,40134926139417),(1433,572019282331623504),(1434,62129185767492),(1435,69826572492860),(1436,72543814187520866819375264),(1437,7584129060),(1438,7584129109),(1439,288265014862053422),(1440,571992341276426286),(1441,15301746773),(1442,508963389318750249),(1443,21408202798),(1444,567488741649104942),(1445,567488741649129518),(1446,1819484489450332199),(1447,9445602263832203878449),(1448,125357748953229),(1449,564567156693471051244407005344),(1450,69827176046639),(1451,77077913371529712034717846),(1452,69825297129531),(1453,38387527302854182846447677),(1454,491579),(1455,3689528979069178265604),(1456,9408965508355497402540),(1457,9445818456959444689056),(1458,633898146602546530435076145214),(1459,53329065615377),(1460,454917444138770437),(1461,33853243727977340482420752),(1462,90712461066248),(1463,9408924972110560370878),(1464,279807697290302658488111005712),(1465,4132358934776217190416),(1466,314470622262866765796719509520),(1467,1040453574143418569),(1468,981902929958609095),(1469,77077913376038260135502000),(1470,999917329072070806),(1471,22542136057861),(1472,772461571086615318675390454077179179581869514790004899844),(1473,71939646596775861007605961),(1474,554664240915893805352257519766),(1475,4685936903971114770473),(1476,118209782145156),(1477,1148548762098712766),(1478,77077913371529712034717864),(1479,4169324483266855952406),(1480,9408924972110828986569),(1481,56631627014151),(1482,990910129817288852),(1483,220698924347031577),(1484,360328107062009881),(1485,572024229395554336),(1486,69825297080375),(1487,7969961829224622252167),(1488,59380406452284),(1489,436896997912944648),(1490,108312969494662),(1491,69826370822199),(1492,436889300592959505),(1493,8523251546600273993878),(1494,247720521641435143),(1495,77078245412924138787963070),(1496,59930162405413),(1497,1040449725718405270),(1498,9408924972660920205351),(1499,77077913200375332196450464),(1500,132504104681649),(1501,53332421533776),(1502,972895727079120967),(1503,1085494519158907081),(1504,972895723387936791),(1505,999917329072046230),(1506,572024229395554366),(1507,124801348304932),(1508,4706086068968265568331064403099785),(1509,38386863166017186210258990),(1510,6107603012),(1511,1148550411030372524),(1512,454903699236659205),(1513,117110941868084),(1514,3800358072196287201305),(1515,463926292258414633),(1516,9408924972109419585729),(1517,999917878961684551),(1518,68916741670855888258367620),(1519,55529028624425),(1520,65289927318511755197464628),(1521,109414628007944),(1522,1824027674583752780),(1523,1783495277937418316),(1524,70126220825214540153864254),(1525,906210194089666827543604756526),(1526,62129185620016),(1527,77078245336349749439611014),(1528,436900845800923153),(1529,138000857333908),(1530,999917328870326343),(1531,8191322699277344890918),(1532,70126220933327874010955926),(1533,9445602259983913697296),(1534,884827),(1535,574473094970082794893887996036),(1536,8560262142083443769477),(1537,574473094970082798742581878982),(1538,972894630655205523),(1539,463901001410486308),(1540,9445881515601102094555),(1541,65289669010057028514799751),(1542,549710667369639997507639894057),(1543,126452360945775),(1544,8191327264457543311495),(1545,8523395679932774531204),(1546,117110136520878),(1547,8523472967),(1548,14631403599),(1549,436892599463739424),(1550,463926291318824992),(1551,98531513046213137300832328),(1552,4132561611055247695909),(1553,4132453520265540198453),(1554,463906499438460975),(1555,463924641380319239),(1556,255033179546539802132117340164),(1557,56631426162767),(1558,2555860939762476901350322098241609),(1559,1148538315999994054),(1560,6778691589),(1561,9408839381169664917542),(1562,67077457584181),(1563,1076486768202145926),(1564,1013431426489106636),(1565,8302007727800893161668),(1566,119859250946199),(1567,4132561619851005083694),(1568,436900845800595473),(1569,574472188349523076264823423111),(1570,9445746393866841956512),(1571,1035950524204638342),(1572,65289410570967669760229522),(1573,968384432951263385),(1574,6778691657),(1575,7969961814378463568020),(1576,1148550411634352305),(1577,454910296508121096),(1578,569520428118590073068315631753),(1579,1148550411634614491),(1580,8191327264458147291289),(1581,508960090515644448),(1582,7969808679346279424133),(1583,7969961822626344386713),(1584,508966138030718993),(1585,69521167687169556727668870),(1586,7969817686545534189713),(1587,508963389319012425),(1588,9445881489759759859872),(1589,77380661380308926490812592),(1590,14966595681),(1591,463918595744276548),(1592,972865490711117959),(1593,4095641094161963606038),(1594,10805321822),(1595,990912328840544404),(1596,571986635831251618216702820497),(1597,8892375604550803300525),(1598,62128917299273),(1599,10268876934),(1600,1085497268072390820),(1601,116004785676310),(1602,972895731307823254),(1603,8486358058452854882472),(1604,91819355553924),(1605,572019281391935567),(1606,1842020078028251140),(1607,232759931426677612220204130308),(1608,1153027620096917649),(1609,161084493905996),(1610,9445881505702342967468),(1611,454917444139032612),(1612,8449622216635707965641),(1613,8892344075504651468993),(1614,508946894630887441),(1615,1035925232349929606),(1616,77380144848955216427032752),(1617,125906229543045),(1618,12147925126),(1619,53332421566496),(1620,77380144799411771564171424),(1621,6376087637),(1622,391858252256043033),(1623,16040583295),(1624,77378373745324965554774164),(1625,972894631594934405),(1626,887312492832915590),(1627,53330676228118),(1628,8117526774614507036806),(1629,77380144799411771899830473),(1630,990910679573143685),(1631,42540184500301860198256344425569435672),(1632,1085494518957596873),(1633,9408884439714182586569),(1634,62127776063527),(1635,9445881521099398504670),(1636,8302025743298712903840),(1637,1085491219885859020),(1638,9445881510652964102334),(1639,9445881516150522241214),(1640,70126147096801536703266948),(1641,7933005268139210096788),(1642,77078282337941882249027756),(1643,8449581680390569533588),(1644,574468863618817452035002777672),(1645,8707908163812835532964),(1646,38387564236884622717698094),(1647,972895731106570390),(1648,572010484829003801),(1649,972894631594926228),(1650,9408879927867479834831),(1651,436884902143926289),(1652,72846562295392469364818062),(1653,8449622214436684669076),(1654,999917878962176135),(1655,4362526773),(1656,574474001627545014367587459225),(1657,436889297707253777),(1658,572010484829003831),(1659,84023517582450822507331602),(1660,70126220505415531538866201),(1661,72846340893922941463986312),(1662,66498963782546636447826065),(1663,1130525566757953671),(1664,8302034751047589240992),(1665,16108069005),(1666,69826572509246),(1667,8449622216635707891860),(1668,8449599694788474871961),(1669,77380661308244735987212496),(1670,120960776315027),(1671,1031441426146336915),(1672,572019282465710135),(1673,7969714099905612644361),(1674,7969714099905477402633),(1675,571992890830938160),(1676,65289669010057028514816133),(1677,8892402627247341117606),(1678,571992890495352854),(1679,4706091023448653364388929567383605),(1680,131957301805245),(1681,999919528296767623),(1682,508967236401635369),(1683,35737685082148),(1684,1040449724912705683),(1685,8892267504963391987848),(1686,8892253978219376681096),(1687,8855482116403384426692),(1688,6936696432327499325573),(1689,1062977070776754213),(1690,1049465172316979241),(1691,70126220906302428560302216),(1692,65289927291497307480203399),(1693,77380661380308926557970608),(1694,569519521424225367597751271558),(1695,1040442026183917703),(1696,1148538315999994006),(1697,72846340934460285912645768),(1698,4685864849675410423854),(1699,569519521387309359252769267859),(1700,91816133935174),(1701,1148524020133838998),(1702,1040432131384615062),(1703,959366238378950809),(1704,7969961814377993674887),(1705,139653010940109),(1706,100617461989524),(1707,972894630453649558),(1708,98967322140813),(1709,436884902144024601),(1710,423386197419933718),(1711,99516071190662),(1712,1013422626436186257),(1713,1144046262788145329),(1714,1031430430090666036),(1715,4685878361574743728183),(1716,88859848212345678522023942),(1717,34155954870293305093595161),(1718,79171347292193),(1719,83569393803297),(1720,959366236768223379),(1721,121510330745036),(1722,14832804046),(1723,8302034750497363517593),(1724,869295345343234214),(1725,1022440824767094985),(1726,1764713253186938012756388855562244),(1727,131957436235919),(1728,972895729965506713),(1729,72846562344937562689806512),(1730,1548415),(1731,959366238378860671),(1732,5192928280799765103251850121330822),(1733,9408852905718818726041),(1734,8560104494653659848837),(1735,900812294652584073),(1736,5152326320672602221470503659692038),(1737,1031442526463664276),(1738,1071983720276877513),(1739,117661972824128),(1740,4686022496006085025847),(1741,1153061699789250623),(1742,70126147164364328548991125),(1743,1130525566690705558),(1744,77077802650529023699435670),(1745,9445746381771072995481),(1746,9445881489759290073248),(1747,69826371133527),(1748,8523427210626784854149),(1749,999917878961823879),(1750,436884902009765913),(1751,8523364151435908800665),(1752,9408924968811555397777),(1753,1153061707239112827),(1754,923346238124064922),(1755,463926291520200745),(1756,463893304023654407),(1757,463901001746030614),(1758,33853944789822183767080976),(1759,1153045213960806545),(1760,47833453633555),(1761,463918595274121235),(1762,277313379838496069447845986308),(1763,33539064520742),(1764,56628540219439),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1768,77077913344508114606137545),(1769,811093),(1770,51682885181459),(1771,1085491219550249153),(1772,968358042658816132),(1773,31133160660864922755940356),(1774,4649011904371877331020),(1775,1148538315932745878),(1776,47832447107091),(1777,67075914219597),(1778,13503584176538181550119),(1779,7969961813278951940243),(1780,423386197419933721),(1781,8301994206003068993669),(1782,999917878961578119),(1783,139652338819167),(1784,2080828),(1786,2069045966237253913933491984211972),(1787,4685900884520682864686),(1788,4027015221),(1789,123709689569425),(1790,1022438075987951764),(1791,1008928926910300366),(1792,117107988676740),(1793,1080990362929848399),(1794,279805279438555332391464910852),(1795,1144037465621504206),(1796,999917328065257622),(1797,7896107245602079424593),(1798,8781695141205171814550),(1799,9408852906269715611783),(1800,8892402627796626940069),(1801,21761550277852453192908804),(1802,21762140573662811898560516),(1803,508967237542551600),(1804,572017632325853246),(1805,436896997912944708),(1806,9445818439365111021713),(1807,495452587550883862),(1808,495452587550908438),(1809,572013781216305199),(1810,999917878961954963),(1811,55528894382121),(1812,77379554481079565961142425),(1813,67103352950413652806238343),(1814,968389931113570457),(1815,999917329071923353),(1816,8523489359),(1817,631421661064923781390836826246),(1818,572024230469533775),(1819,64987179116064012466552977),(1820,1783478785128718412),(1821,56629546967087),(1822,97926681115942210632744964),(1823,1031424932129742981),(1824,9408965508355497320620),(1825,27203967239142594794635270),(1826,990909029500002437),(1827,391847256133115929),(1828,69825498636350),(1829,963883583378350217),(1830,1148550411634647206),(1831,454892702644117512),(1832,1071984270166999175),(1833,391853303446970393),(1834,2069028632356399463574783756935207),(1835,3800484190580187258921),(1836,968374537145335961),(1837,463904850171043881),(1838,463901001410486280),(1839,7969817686545534091396),(1840,508929300431577105),(1841,4685972942113311342617),(1842,3959873589),(1843,7969952794534355206277),(1844,3763527634444456624153),(1845,4827785482278566801817606686490711),(1846,3210048751038498021398),(1847,3800421132487614603289),(1848,7969930299079092658311),(1849,14647264289761727758386),(1850,720660063086248069),(1851,51682885427219),(1852,968391028141875336),(1853,7969961814378463568008),(1854,84122639843460),(1855,9445746397715535364256),(1856,4685936913316963606569),(1857,391851654649405465),(1858,38085295852459622134235194),(1859,70126220901798828529885329),(1860,3800267998004716560388),(1861,25993934493259411985842180),(1862,436884902143983641),(1863,19663372334),(1864,2140056525022383349764),(1865,968378385771577497),(1866,1004372540053184550),(1867,463904850170945558),(1868,328789163828871193),(1869,1035941177416278183),(1870,4169464116847886041146),(1871,508963389520125993),(1872,8523710524),(1873,572019281995767863),(1874,4503229787095153064152411465392153),(1875,69825498636368),(1876,572019281593294921),(1877,11073413173),(1878,1728597),(1879,126457260597391),(1880,2140070035820258713604),(1881,38053614036881952986953939160868888710),(1882,549493033964593171),(1883,88255311515560969450618884),(1884,3959857188),(1885,14647174208971610841094),(1886,572024229798355023),(1887,314465485176787228646323568644),(1888,55531444805705),(1889,3173168776439746789401),(1890,463926292795170823),(1891,69826370871355),(1892,572019282398552126),(1893,69826370838587),(1894,483381),(1895,2324505951910792208401),(1896,40134926082070),(1897,549493036112338963),(1898,360328106927792153),(1899,8302034753247350694033),(1900,283753167957860360),(1901,2140070033072419127300),(1902,508942496182009897),(1903,7248240693),(1904,1153061708313116735),(1905,980486898678163469707078221865),(1906,508963389520388169),(1907,574473998380395573308752715798),(1908,3763397025106588131334),(1909,8188207181),(1910,52232104517700),(1911,222109872169023),(1912,572019281995808830),(1913,508946893221715985),(1914,67627347927078),(1915,4685981958111276490793),(1916,636374026570292702559656329352),(1917,29319956398884815936897070),(1918,40133852315653),(1919,15052980061144839979040),(1920,1787976884513071108),(1921,56631426015279),(1922,7969952790685863182469),(1923,47831507476487),(1924,62128782958640),(1925,4649065948117497135180),(1926,37936372719621),(1927,123616465476733266517180420),(1928,62127776309296),(1929,110621361578704934185320486),(1930,1148555909729673388),(1931,69824827506767),(1932,727939572700690847966047551493),(1933,123709890969806),(1934,15101305038),(1935,29017540436006924584230928),(1936,7248289851),(1937,12953329760),(1938,88255274414892394825711620),(1939,508958989997170729),(1940,53331683188761),(1941,9445881521099196784812),(1942,7969898751338826875013),(1943,1148541615004565708),(1944,8412706195643724668980),(1945,161085299392611),(1946,1044962122512515238),(1947,1148524020133937302),(1948,869299194305052825),(1949,1013428677709996165),(1950,869295345343234198),(1951,100617462005910),(1952,9408924972109151125670),(1953,123705863905296),(1954,252556090025577527100190015492),(1955,62129655373895),(1956,314454301432251563378183651334),(1957,1148550411634647238),(1958,1783487578738401321),(1959,222855504012178968679329153063),(1960,30240126869509),(1961,5167947836),(1962,884787),(1963,1153054008711504025),(1964,33249260510066138543177732),(1965,77077802691065268636467366),(1966,9445881521099398504638),(1967,9445881521098123124919),(1968,495452588557656105),(1969,2662693),(1970,1085497268072390852),(1971,508966136890007593),(1972,807160482324201356930176049158),(1973,77380661294669605875671081),(1974,9445602264932790157472),(1975,222105711403063),(1976,8523210791),(1977,104465886789684),(1978,29017724957491957525372983),(1979,1157565304919687264),(1980,9408924972108949561510),(1981,213859374194743),(1982,463909248217456662),(1983,119687825394271211932098584),(1984,1085493417432424617),(1985,557140121105163047491669123232),(1986,77380661380305078736838828),(1987,9408924972110761935017),(1988,88859848194340626935234600),(1989,7248289845),(1990,9371594577066536214561),(1991,14905541204447678767136),(1992,490947889351589941),(1993,77380660758732454125559833),(1994,10805780496),(1995,88520954617953),(1996,35738289135648),(1997,990910679573143686),(1998,15100813376),(1999,1031427681043259561),(2000,1148518514588811287),(2001,105007051874342),(2002,633902378027517761154866208951),(2003,70126147164360480325681288),(2004,1031448024424554697),(2005,508942495712141344),(2006,347129557320021743379874106165446780960902),(2007,382846105198592005),(2008,85222285688964),(2009,8449514115399096279176),(2010,70125999554385140944257157),(2011,572024230469156911),(2012,1819524076029878325),(2013,1085491218207924384),(2014,572024227247915055),(2015,572019282331312175),(2016,288265014660743214),(2017,10773348928149529100292),(2018,712789),(2019,76775645027646455489609894),(2020,631406548532830796058300022920),(2021,1144014922813980820),(2022,69825297121332),(2023,77078245228215522780905520),(2024,8892375605650314879142),(2025,574474001996506921287833665669),(2026,869299194305052817),(2027,99517480599705),(2028,572024230469533743),(2029,85232591066091683173285907),(2030,508963389318815791),(2031,4169455102501000265774),(2032,7969961824274068217992),(2033,62129655373872),(2034,328798508603850769),(2035,1085493418036633764),(2036,40135865606151),(2037,508967237542346769),(2038,77077839584549018143350918),(2039,382838957232398341),(2040,6815166954715201037145109479039009),(2041,896316943107244164),(2042,1035927981732978822),(2043,70126183859670450447646854),(2044,65289632116567778698338437),(2045,8855504629451168415892),(2046,567488741649129511),(2047,38083524784862569146236950),(2048,2555799030972009993923365389410326),(2049,19394936878),(2050,77380144799408472895103136),(2051,8560226109437797523465),(2052,131955757547605),(2053,1153027619291512985),(2054,3689610048811749908484),(2055,1085491219885859022),(2056,132506252427473),(2057,436889300727111688),(2058,436891499952111624),(2059,6936718953624573739141),(2060,436889300593090577),(2061,1076464776828543126),(2062,1085494517682479270),(2063,7969952806079227306117),(2064,8560320698774204096645),(2065,4868293345967529398097962876371080),(2066,8560329707621518287023),(2067,8781695141206782714022),(2068,100061396803607),(2069,10773348929249242054660),(2070,436900846203306001),(2071,4685878361574743744575),(2072,391835709717291015),(2073,896316943308628117),(2074,46734479269894),(2075,4685981953712290521136),(2076,4169401049959085973511),(2077,14905478154053499658272),(2078,9408884439714383716527),(2079,122608030015634),(2080,328789163828887559),(2081,132506252222647),(2082,584377824689800799288105926788),(2083,70125372315538792245166215),(2084,40134322102289),(2085,40136536694801),(2086,90719508308102),(2087,70125556787483129102409863),(2088,314470926228392185669124931588),(2089,4649079462213773115438),(2090,29140413915141),(2091,65287897906426778783727761),(2092,8228238769199743402124),(2093,553978492522766369),(2094,124807321936022),(2095,109960826716185),(2096,70126220505415531740192793),(2097,3557064723),(2098,10847144912193109417993),(2099,77380144830941916288123055),(2100,7637744768020833730696),(2101,1736791),(2102,1148541614467260563),(2103,571992889958408224),(2104,8117526762517664243845),(2105,1040457422299799716),(2106,92368640671769),(2107,12819341489),(2108,216060075130907),(2109,4501514510226281676846),(2110,69822218338743175975985174),(2111,423386197420032007),(2112,77379554490087315307290784),(2113,328798509677707281),(2114,1031444175731146949),(2115,88512363937800),(2116,30226466282644251840389124),(2117,631419546256508799318075302060),(2118,9224371956932157210771),(2119,7674732831760427630725),(2120,53332421566486),(2121,69825095983126),(2122,571987392802971689),(2123,55531042086985),(2124,314462765019928638537383469080),(2125,1040437629076996246),(2126,454896551404675113),(2127,1315106069458231309),(2128,125348016988201),(2129,116011228913830),(2130,1842020079102066713),(2131,109960827248721),(2132,3800452665382795665449),(2133,1837530776884404256),(2134,105565935550637),(2135,572010484829044787),(2136,4132358934776217133072),(2137,436889300727177233),(2138,7010587004608040738951),(2139,972894628239057032),(2140,959370086871089305),(2141,463922444773285961),(2142,69825498636335),(2143,495452590168531017),(2144,1819524072674353198),(2145,900799096821628960),(2146,2988701340650118127654),(2147,8449568167941815607444),(2148,567514580172357686),(2149,8117526774614708363417),(2150,104465885978647),(2151,117108257234996),(2152,8523395679932774555780),(2153,508963389520404559),(2154,436889300391763993),(2155,110621398517234025747955790),(2156,990909029500354713),(2157,72544257071514820376068260),(2158,27203708975713413387976720),(2159,1062975420302393508),(2160,69823399119555766512722052),(2161,571996308270952321763145040020),(2162,900782054391398432),(2163,117112150016204),(2164,572019281995980887),(2165,7969952807178738925700),(2166,819743653135564816),(2167,97926681115946059326627910),(2168,77380660758732454326886425),(2169,436896996973273113),(2170,69218862422775455957721223),(2171,8485894127209840713753),(2172,3800421132488487018521),(2173,132505782591689),(2174,4058747614811174461495),(2175,554003234219024457),(2176,4685936913317299150873),(2177,109953914445846),(2178,8707894651364685815941),(2179,4132331908230449266704),(2180,1080995317645107374),(2181,633902377990552206066352316566),(2182,62129185661001),(2183,9408852905719624179910),(2184,9408924972660920164535),(2185,9408970004807829496006),(2186,4169450601101000327247),(2187,631419546256445735178121560214),(2188,69520835587228885514117270),(2189,1837530777152921681),(2190,1031441424804364421),(2191,1013431976379195590),(2192,10133643272),(2193,8191322758108934250504),(2194,70125667467947571359662214),(2195,216195324652363781),(2196,1044961020785205301),(2197,1639371844329701445),(2198,56630687965263),(2199,62129789771824),(2200,77077913371533558110601384),(2201,1753173),(2202,549710364953505967435875033096),(2203,17593863954439),(2204,79169199546393),(2205,105562780213273),(2206,7342659925882862485639),(2207,1013428127752904905),(2208,77077323021672859131453593),(2209,55531041890345),(2210,55530505183240),(2211,71939609662750368669941926),(2212,1035927981531652233),(2213,436900846203641888),(2214,9408884439714182652111),(2215,26575642670),(2216,110511187370000),(2217,1148550411634647175),(2218,631421964071223004235155488940),(2219,1941564),(2220,382848854380511257),(2221,3800484196624749502471),(2222,405366852517634094),(2223,1837530227329843276),(2224,999917878962077875),(2225,117661972742198),(2226,8523409190181364228249),(2227,4685981958111478079561),(2228,554004883889045550),(2229,963853893275656326),(2230,572013783632502857),(2231,25994783138088235672387590),(2232,77380661366794279854874822),(2233,35738289086512),(2234,15053007084392475664460),(2235,8302034751048126169248),(2236,802219301633099083632540696625),(2237,508967237810921513),(2238,7584129084),(2239,3505286739757485211694),(2240,696339),(2241,569519521387309359252768997510),(2242,1035942826683719814),(2243,4685909896117984174143),(2244,62128111853641),(2245,549710364954037452123342520454),(2246,123709353918617),(2247,1148541614467752086),(2248,463909248888594464),(2249,9445746396066402181280),(2250,1941631),(2251,21442154643463),(2252,67076719624269),(2253,9445602263833949544608),(2254,62129185398825),(2255,1126024165750923445),(2256,4685981958111545188425),(2257,594283158466672309414565298359),(2258,53332421566544),(2259,508960090314432585),(2260,21103786568223535939442643953273323524),(2261,7674768869354546274446),(2262,67625804152854),(2263,4132521075359730843694),(2264,34155733455305280185622560),(2265,314470926154717812563137478702),(2266,69826572312624),(2267,59380406591561),(2268,53331481927712),(2269,1085494519158989007),(2270,7637821338010592051336),(2271,53332153073743),(2272,1085494519158907076),(2273,4169428067157797052452),(2274,508942496181952553),(2275,35737819324452),(2276,66801010715975157009186952),(2277,9445818456958974992544),(2278,105007051874326),(2279,846764701010518156),(2280,18438148129684525821345796),(2281,567488191557713959),(2282,1031448024021803156),(2283,101553901355192311743774736),(2284,8302034749398523125920),(2285,4648867770489754763286),(2286,11953940565911451246596),(2287,1013430327178879126),(2288,120411020501140),(2289,990910679573217433),(2290,77077913376038260135559344),(2291,53332018831392),(2292,62128917241935),(2293,123314566081238987329601609),(2294,7674777889197714972805),(2295,292756518317727752),(2296,959367338091905177),(2297,1153061705292841113),(2298,571991791386419252),(2299,631418941461512557183219908808),(2300,1787969185918369801),(2301,360328106927661061),(2302,999917329072046233),(2303,77077913371533560258347208),(2304,9408965510005369061569),(2305,572024230267854903),(2306,8302034751048126169233),(2307,119989577323913041765015622),(2308,62129320009796),(2309,110511187443849),(2310,98531217821736868141146180),(2311,53332622827593),(2312,69825498570825),(2313,8523368657784918950023),(2314,118209782268051),(2315,1031445275242733715),(2316,14295408774),(2317,1013431426824708302),(2318,4686022494356817854511),(2319,572010485298659353),(2320,4685896382570457301053),(2321,72846082639509208333557920),(2322,68010268689594547875405984),(2323,1144031961619898430),(2324,8117549265121832960133),(2325,255033179546539802132117381124),(2326,27203708975718360653381641),(2327,87045352525140980528250889),(2328,1144046262788145343),(2329,4706091021635264702561671072637064),(2330,123708816695429),(2331,1085494519158710445),(2332,116561655931021),(2333,10134659209),(2334,9408911456361728368806),(2335,2292127711867563191954186176897030),(2336,247727118711201797),(2337,8560329705973458854023),(2338,77378373754332165681971345),(2339,1153061707239350462),(2340,4501410920837178409006),(2341,69823436044574058253271172),(2342,8302007727800557142149),(2343,8523368657784918974599),(2344,9445881515601102069975),(2345,1639371844329701461),(2346,1035932929870848134),(2347,314470623997018350657307361326),(2348,4685936895723972141081),(2349,572013781216280623),(2350,14646962521644095184919),(2351,38387453335714109019439118),(2352,4132561619850736738308),(2353,4132561604457372360708),(2354,70125667467950870096281735),(2355,7933005274737353629843),(2356,130307430523052),(2357,72846304000439192561197189),(2358,71939388270291888180371598),(2359,1143997876691714056),(2360,123709353959557),(2361,139652204838999),(2362,139652339761278),(2363,1044961014946766885),(2364,104465886683271),(2365,596759038582136548216446255279),(2366,8302003219252859297939),(2367,123708011634800),(2368,36876370059866041437806670),(2369,6936813529216345849996),(2370,58337533764411984031400076),(2371,31132385766994042585145362),(2372,3984902086773780684846),(2373,1153061707440677054),(2374,68916594038346598693904425),(2375,4169401057653721137177),(2376,8117382639633007018124),(2377,314469716417160383451753824302),(2378,1416263396513154963661489470905409151537987630),(2379,3320796783771501674542),(2380,959370086870974611),(2381,35738087776288),(2382,33551454981413505637761079),(2383,9445746397715736674464),(2384,9445746397715736674457),(2385,12684271684),(2386,117651435364375),(2387,9408812373322709434566),(2388,106113677205529),(2389,77379554490089513793355921),(2390,1044961012262379573),(2391,9445746397715736690841),(2392,123709555384467),(2393,72542264440274665255387161),(2394,12953559092),(2395,69219120722233432773116110),(2396,97927160843884165750923334),(2397,72240992355726661814173829),(2398,972894631259349145),(2399,8523620431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c6f9c5a91271 0x157a960c5570aa2 0x1a5c50b455f940e 0x2dee2f68b7aa587) (w 0x48b2962c10b0fb1 0x154c8a5522d9b86 0x3f607e87d8a297 0x47de20d856d23ed)) (q (w 0x4a4215ec2bd0fb1 0x40c926410b8216 0x370475f524d8a2e 0x196275fc5c709f6) (w 0x3f6a948c62516aa 0x1c3c2ac84ed0562 0x1cdc39d8abb12be 0x3afc1f492911d9a))) (q (q (w 0x1c3e226805b0d26 0x440255dd03706d5 0x41e437a4ebf876e 0x25e423783f48deb) (w 0x1dec06d84f89fb7 0xfac4af8e3b247e 0x3b8c775912f07d2 0x18945aa8fb72522)) (q (w 0x19c02e844d0d26 0x3b8e226869320f6 0x1a047b386070ee1 0x3c043aa80db067a) (w 0x1cec39b82270dd6 0x279c4b984f707d2 0x12dc2ac84f510c2 0x19c02e86931dc6)))) (q (q (q (w 0x27bc369886c81b7 0x279e0948bb2867b 0x39607280e11509 0x1f62195c32b0fb1) (w 0x6bc3ec41bb8376 0xb4616887d8835f 0x1f6216ac2d50fb1 0xb4c3ec485b90b6)) (q (w 0xc7e18f87d885a7 0x1f62192c3250fb1 0xb643ec42d785ae 0x217e42f87d885b3) (w 0x1f62083c1070fb1 0x3c43ec40f581ea 0x3e607c87d881e3 0x1f62080c1010fb1))) (q (q (w 0x6d43ec410d821a 0xae615c87d8836b 0x1f6215dc2bb0fb1 0x6f43ec43238646) (w 0x7060e087d8837b 0x71a0e1c2c50385 0x23fc3ec41c7858a 0x25f64be87d891ff)) (q (w 0x1f624ccc9990fb1 0x295c3ec4a4b9496 0x268e4d187d894af 0x1f62542ca910fb1) (w 0x286c3ec4a819502 0x29f653e87d89437 0x1f62530ca610fb1 0x2b043ec4a6394c6))))) (q (q (q (q (w 0x2ac655887d89523 0x1f624bdc97b0fb1 0x12ac3ec4ac196a6 0x2c6658c87d88957) (w 0x1f625a9cc150fb1 0x2b543ec4bfb97f6 0x305668487d895ab 0x1f62652cca50fb1)) (q (w 0x32c43ec4cb5996a 0x328e65187d89963 0x1f6265cccb90fb1 0x36343ec4d099abe) (w 0x361e6c387d89abf 0x1f626a7cd4f0fb1 0x35c43ec46f18de2 0x33461628cd09ae3))) (q (q (w 0x1f62444c8890fb1 0x23443ec4d559aaa 0xfe61fc87d891a3 0x1f626c6cde70fb1) (w 0x38fc3ec4c5d98ba 0x27ee4fd87d89bcf 0x1f6271fcf3f0fb1 0x3f2c3ec4a0d941a)) (q (w 0x231e46387d89dc7 0x1f6251eca3d0fb1 0x3ecc3ec486b90d6 0x35366a687d89e7f) (w 0x1f627cfcf9f0fb1 0x233c3ec4da59b4a 0x3ece7eb87d8919f 0x1f6257acaf50fb1)))) (q (q (q (w 0x40843ec48cb9196 0x3f5e85c87d89f97 0x1f6257bcaf70fb1 0x44143ec4b099612) (w 0x235646a87d8a043 0x1f624e7c9cf0fb1 0x432c3ec5037a33e 0x232646487d8a0f3)) (q (w 0x1f62602cc050fb1 0xb146ac48cd919a 0x2a5e54b87d89ab3 0x1f621a6c34d0fb1) (w 0x197c3ec465d8cba 0x285650a87d88cbf 0x1f6263dcc7b0fb1 0x77c3ec507ba23a))) (q (q (w 0x223644687d883bf 0x1f620dbc1b70fb1 0xb142154bf397e6 0xb161628bc88857) (w 0x1f625e4d0330fb1 0x47c43ec501fa03e 0x312e62587d8a067 0x1f6285cd2450fb1)) (q (w 0x51c3ec50cba532 0x440693387d8828f 0x1f62082c1050fb1 0x36043ec5105a46e) (w 0x278e4f187d89b03 0x1f62016c02d0fb1 0x42c3ec4b1d963a 0xe3c47a89fe8217)))))) (q (q (q (q (q (w 0x5400989a0871f 0x447628891f68fb3 0x4a226d4c5a31b51 0x181c71a8bfd1fb2) (w 0x223a7ecc73f0d26 0x1a4c35b88610892 0x38c460b83f2a33f 0x48de575813ca3e3)) (q (w 0xb3a557cf0d155d 0x192c5354fef9fde 0x82451883f294d7 0x59481f8c089463) (w 0xb9484a8eb0a47f 0x19ec2e74eb1855a 0x3d2619c8f48a48b 0x183c33984270b81))) (q (q (w 0x24ac19c8eb0a4cf 0x2d544624eb18342 0x38d432a8bfd05f2 0x1a4c77588ad1d42) (w 0x4b1e4ec841ca533 0x2ff4462838d1325 0x233c57b438d8c0e 0x217c0738c88a593)) (q (w 0x233c15c8f7305da 0xaec19182d69913 0x3a740d08f58a597 0x12444fb8c089eb3) (w 0x4b362b485991952 0x4ade28484bf256d 0x2c6432f868919ad 0x3014201840d008a)))) (q (q (q (w 0x4b3e53185bc8807 0x1cf2562c5171589 0x346487052d1862e 0x293c3664d19879a) (w 0x330c31d85f1228e 0x13fc34486850a0a 0x175c60050e1879a 0x36ac527800f0d9a)) (q (w 0x13fc26386850a0a 0x410437545d7879a 0x3a3c0d64c019db6 0x14fc3734e8f8c0e) (w 0x142c58f50418aca 0x32f47005147897e 0x2e7c79d800ea5a7 0x49f25cfc50f097e))) (q (q (w 0x321258acb9f162a 0x12fc4544b9f9816 0x302e30e887e9153 0x4c48ef8b790a05) (w 0x2992538c50f14e2 0x4a41e7850f110e 0x22a472280f3001e 0x299407b8a7094cb)) (q (w 0x138c4548b15097e 0x22a62a284bf0a1e 0x29966ae8ee709f5 0x29c60e88e631c3d) (w 0x46467c86b314c9 0xb8433e8b1a94cb 0x387e08082d8962b 0x3b9e36283710d99))))) (q (q (q (q (w 0x1b1279dcd671159 0x164293ec69f0ada 0xf4c20e84971e3a 0x293c34185e509fa) (w 0x315c7c38cc70d96 0x293e2b486310d9e 0x36527c3c1df000d 0x137400752d58c86)) (q (w 0x4b66095865ca5af 0x1a4c26a89791845 0x26445808c22a5b7 0xb9461388b89847) (w 0x2c5296ec67f096a 0x8ac9424b1583a2 0x27bc2148892a50b 0x17cc2dc48938ad2))) (q (q (w 0x54296fc3990c1e 0x4b8603f85130252 0x4262971ca2d1209 0x4b9626884d5084a) (w 0x15f2973c025015d 0x16410552e997ca 0x17dc3c185c0a5d7 0xa2c0ca8372a5db)) (q (w 0x1b441468374a5df 0x17cc87d840ca5e3 0x4bd694891b2a5e7 0x96a97bc4c317b9) (w 0xc1420d8419094a 0x2c00480fb0142 0x67c64b44a58312 0x4bee1b28204a5f3)))) (q (q (q (w 0x4bf612782531255 0x83a97fc2730cb2 0x382c2c053018576 0x4c0e15e82d29c17) (w 0x47a982c0fd02b1 0x2434173803b056a 0x1bec38181d1162a 0x107208fc3350e6e)) (q (w 0x3fc86353078d3e 0x4c265438154a18f 0x6fc2df823f005d 0x8fe7209308837f) (w 0x205a984c31b1029 0x4c24494831b231a 0xebc25787ed110a 0x3c34481bf047e))) (q (q (w 0x11641e584571536 0x343c905839b080a 0x8fe28c8685097e 0x8fc494c18b02b1) (w 0x146420283cb1536 0x8fe1cd8d0f2416 0x6fc11f86172041 0x105c1e58a9b001e)) (q (w 0x10342f984050d12 0xe6c687920b0a32 0xe6c86c84c10a5a 0x1b741b89284847f) (w 0x24a628c892886e3 0x196430e86c50fd9 0x1fbc40d86dd04ce 0xb2418d89290fd6))))))) (q (q (q (q (q (q (w 0x185c2df819f07c6 0x482c34285a5037e 0x114c24884db08c6 0x1a2449184510912) (w 0x121c227842b0736 0x343c2608429083a 0x5e463842c9847e 0xdc436647ef8b02)) (q (w 0x1fb46ac81c30d8a 0x1964302861d0b7e 0x211c3da827d0cb6 0x3c3f787f5108a) (w 0x113c228842b0592 0x107424384530912 0x14641cd84db0852 0x124423186890d0a))) (q (q (w 0x436468784c1047e 0xe6c44d42c98736 0x482c26086890a32 0xb241b8c23f1a1e) (w 0x212413387fc8593 0x10ae3fa8845108e 0x16047538f8d103d 0x1f8c231886b0856)) (q (w 0x1b1443586dc8857 0x114420485e90856 0x121c2298489089e 0xb2460a8429083a) (w 0x482c11f849106e2 0x1a1434684c1097e 0x431c28c8d0f0736 0x7c1628cd6847f)))) (q (q (q (w 0xf82162c39b011a 0x1072164c417177e 0x3c96f808119f6 0x343434484c119a2) (w 0x17cc1cd84e11382 0x3c24390f486e3 0xe6c261841d19a2 0x121c93244298be6)) (q (w 0x380466b442b883a 0x15242a0842b0852 0x12261cd85f306e2 0x150424482c525e5) (w 0xb162f9839b06e2 0x1a242158fcb001d 0x4b144848cd723c2 0xe6c1628c050be6))) (q (q (w 0x40a49528804858b 0x1efc0be87aa86e3 0x1efa215c4a1047e 0x8fc250842b20ea) (w 0x142c75387e28857 0x44a2244c2c508c6 0xd2c22544db8736 0xb3c18987dd0da2)) (q (w 0xe6c7c085f309b6 0x1fb42158783033e 0x198c111444b8912 0x10042f9844b0b82) (w 0x1f94162839b0856 0x1f92200c2c50a2a 0x411a215c2c50a2a 0x1226007844b8102))))) (q (q (q (q (w 0x101c22b8e411fed 0x29ea225c6370896 0xb3a331c29f0da2 0x15345e747ef8636) (w 0x10c02082f48feb 0x13c89e47fd880e 0x18440de85c09137 0x3c0f88fd09253)) (q (w 0x228c97641f1845e 0xe6c8ca85c1033e 0x3aac2e04a7b8be6 0x30162f9839b232a) (w 0x74410390070ba1 0x1fce3f9883d182b 0x3f32538c11914e1 0x1fcc668c55519ea))) (q (q (w 0x16740cf8a7b180a 0x46542dc8f650b82 0xb1428585f30736 0x1fa23f9c42b0802) (w 0x10042f9839b182a 0x256c2dc4a7b8fae 0xe6c53d86750b3a 0x3c843994a7b8be6)) (q (w 0x18b4368879b0f8a 0x8241368dc90ce2 0xef430d840700aa 0x74458d85cf075e) (w 0x192c3e087d50fa2 0x4647aa82e48f83 0x1f5c0e887e8980b 0x18143e08605180a)))) (q (q (q (w 0x67c48985c10b3a 0x17cc11f839b14f6 0x1a3a3e0c7f30802 0x349c348852b118e) (w 0x3d5435387c5083a 0x95c12f874b180a 0x39348738eb30392 0x330c8a98f4b2262)) (q (w 0x14740cf87ed0c0a 0x168c8398bbf1eca 0x10042f9839b0f82 0x1f8c11f82db0fe6) (w 0x1e0a347c2c50a16 0x1f8a3e0c19f238e 0x1efa53dc2c50a16 0xa7c10e4c15a54a))) (q (q (w 0x4f465b87dd00aa 0x30543df8c050392 0x29ec2f985c10c0a 0xb14285842b0d1e) (w 0xd0a602c39b047e 0x1fa43e087dd0fea 0x30143df87830b46 0x3e043f9842b047e)) (q (w 0xd0e53d868f0736 0xd0e1a187f30fd9 0x1e0a214c4c10851 0x1a3c2f989131d56) (w 0x455c2e043438686 0x1f062f984da8d1f 0x15043688663197d 0xa7c2f9823f0d5e)))))) (q (q (q (q (q (w 0x15f40bc88fc8fe7 0xa7c3f987d50aaa 0x8fc3e587c10f8a 0x1f0621582c50a16) (w 0x19b430d8da70fc5 0x1fb414f89390c0a 0x1004162850b0be6 0x31ac6b947f38856)) (q (w 0x17cc3f986d10cc6 0x19242034663853e 0x19cc33482130512 0x1fbc3ff46498db6) (w 0x84610882ec8fdf 0x84433686370a59 0x19243f788e30a82 0x3d942e0868b033e))) (q (q (w 0x100428a85f30b72 0x198c1cd8f810686 0x1a443534211858a 0x27142448d728a5b) (w 0x67c3f7852d0b6e 0x181430781b90686 0x17cc20086630422 0x44ec2be44898736)) (q (w 0x18dc0498e410a9a 0x1a0c2a0841d0896 0x37bc589857c8897 0x1ffa225c50b0896) (w 0x41cc489844b1f16 0x844302860f0912 0xe6c7c087c10cc6 0x10ac20082c50be6)))) (q (q (q (w 0x1b443ee42118686 0x150420e86370d8e 0x3e2c3f6868311c6 0x181430887db1272) (w 0xe6c7f389130b82 0x1b6a225c3430be6 0x19a43458c9f1af2 0x11648ca85b90cda)) (q (w 0x8420380090792 0x10042f9839b0386 0x145422587ed0422 0xbba244cd75058a) (w 0x115c366868713da 0x238c2a0841d08b2 0x8420382c90912 0x17cc1cd81c30012))) (q (q (w 0xb1411f84010a16 0x321a164c2110896 0x38643f144898d7a 0x12243f68c87065a) (w 0x16e4339861b0d16 0x147430882311c22 0x17cc1cd82c90452 0xb1421584010a16)) (q (w 0x4882108c2110896 0x8443ed42c9a332 0x155490f42118686 0x8fc40287c3101e) (w 0xb141a1842b0a16 0x37bc450444b8422 0x24e430286690c36 0x112c42e86db0fda))))) (q (q (q (q (w 0x1454285864b07c6 0x844162842b0802 0x14b481b444b8be6 0x181410882c509ae) (w 0xb6418986ac8c93 0x84426f86490b6e 0x2e2a26fc605058a 0x35bc31b857d0a9a)) (q (w 0x1f742a48541083a 0x24a447184df0b72 0x217411f839b0be6 0x10ac10883e30c96) (w 0x8461a187db0896 0x2e2a1a1c3430fb5 0x19ca225cc470c6e 0x1a2c1188e110912))) (q (q (w 0x147430885b90b82 0x17cc1cd82291f02 0x1ff2244c3430802 0x12c20344df9136) (w 0xa240f0808104d6 0x244c11781c30c72 0xe6c26f868b057e 0x122447184010be6)) (q (w 0x23840e1451d8686 0x45ac1a1848911c6 0x8fc162850b0a3a 0xf8622583e08b6f) (w 0x45ac2db905d1225 0x142c2f9823f0a3a 0xd0c24488e3058a 0x244c1f084068897)))) (q (q (q (w 0x112c0048029003e 0xb1428585f30736 0xd0c24488e30802 0xf842d1908a87c3) (w 0x13641a185f30912 0x42bc16643e1858a 0x244c0148e008897 0x241c40a44898be6)) (q (w 0x101c1d7844b09b6 0x70c24481e70102 0x67c01487ed0c22 0x17cc1cd89130b72) (w 0xf841a1842b0802 0x489a0e1c2c50a16 0x3dc00784df065a 0x1a2c1a184010be6))) (q (q (w 0xf8421587ed0052 0x70c1cd82c50a16 0x27ac913881e8053 0x137c70040f7865a) (w 0x1844084912901ee 0x70c34580290b82 0x142c2f9839b07c2 0xd0c2158401058a)) (q (w 0x390449c87ec8053 0x842038c4708b2 0x18143088cc10012 0x4b7c34290e70852) (w 0x37f453689130b72 0x142c2f9839b0052 0xd0c1088401058a 0x1ec057819c8053)))))))) (q (q (q (q (q (q (q (w 0x439c00783cb080e 0x31dc96f8fcb0986 0x145411f8dfd14da 0x17cc49482110802) (w 0xf8c325885d0736 0x4b1416283430052 0x11d471c40298052 0xbca057c95f0afe)) (q (w 0x2e247b940f7869a 0x222407c800e833b 0x193451041c39b26 0x13d2108c6ad0d56) (w 0x154c30f83bd13be 0xd0e2aa88a4858b 0xda21f0c49d23b1 0x1b3c66744019dde))) (q (q (w 0xcac0dd82d6880f 0x2f943fd88f08377 0x1e4c3cb85a90dd2 0x1ada214c60d2422) (w 0xf40ed442ba5fa 0x466417c84288897 0x1a4c43086ab1272 0x122650388c48853)) (q (w 0x130e18d92ad15bd 0x5da26cd1f90281 0x1e9226dc0a1020e 0x12442eb44df8bce) (w 0x13d64fb85690a1e 0x316228ec43f22bd 0x280c26a45b78a22 0x192625a8ed28baf)))) (q (q (q (w 0x18749488cc51de9 0x30fc2248ec68cc7 0x91477a46738b52 0x2e2488546db96aa) (w 0x7040de8f8511c6 0x1e9631488ac8f2f 0x1f06263812d0a0d 0x6ac25983811925)) (q (w 0x258c26884d50032 0xb9c0ea87488fdf 0x220a0eac11505f6 0x45623f9c92b0072) (w 0x26723fac4d50842 0x1fee18d8f8b1f22 0x1e6c3fec62d183d 0x38d41c648a58ec6))) (q (q (w 0x181c3498f211f7e 0x2386776920e871b 0x400983c518a5 0x1ce439287631d6e) (w 0x19ec64b84b3082a 0xfd421e8c52878b 0x1c960e083a8887b 0x1182489c1b505b1)) (q (w 0x2dc11749298c36 0x277e600873a938b 0x10aa510c3b71ed5 0x1bac7c7442b8676) (w 0x5fc4a74a6d96fe 0x29ee40e87d3108e 0x300615c88cf05d9 0x3bac76383371bed))))) (q (q (q (q (w 0x1a4c30e8d0514b6 0x1dbc2419206980b 0x189c2ad84468907 0x7c4ea44479c62) (w 0x2e0e2f68b82982b 0x3b5a60fcf830a09 0x3e7c3eb4c478a1e 0x31664a68fce98a7)) (q (w 0x45608881150dbd 0x26b409e80350fed 0x40ac38e8727022a 0x1c9e19d90c0822b) (w 0x17823fbcedf0e75 0x4a82635c5df1fda 0xf348874c778a22 0x324e1568114990f))) (q (q (w 0x2c1264bc63d06ad 0x105420092d116aa 0x60423a8b070e8e 0x4ad465a44018d26) (w 0x355a582d0cf14ae 0x2c142868cbf8252 0x88e11187d6960b 0x564667d2b51495)) (q (w 0x4043f281990a22 0x36340074cd78fc6 0xb6267dc5110332 0x33ec3f24d0fa56a) (w 0x67266bc7e319ae 0x378c8d74cfb869a 0x356634582d29a4f 0xdf23c1c7830fad)))) (q (q (q (w 0x1fa2146c6d5051a 0x3f46384d739cba 0x1f940cc85111c03 0x1ef266bc7e319ae) (w 0x23f4060800f0106 0x3804136857d0af6 0x333c0074e019b1a 0x3634700854d1bda)) (q (w 0x3c15e886a9bdb 0x1a341694ccf999e 0x23f4189854d0a0e 0x153470448fd910a) (w 0x1ef423c857b10d6 0x1dc02288fd105a 0x37b40a58149199e 0x460a0a5c18b04da))) (q (q (w 0x7242ef854b001a 0x180c798928501d6 0x6f411c8863040e 0x1af40cf850d0292) (w 0xb646c0834b0d7e 0x47cc50e8d5906e6 0x52c0c580fd256a 0x9b43eb80550aee)) (q (w 0x3ac2898d8081d7 0x343a075ccd70fc6 0x82c0cf814b81fa 0x3ae07580550fae) (w 0xb523decd29001d 0x333e07888fd857a 0x213a4d3c9a70a09 0x229c4d34d81910a)))))) (q (q (q (q (q (w 0x1f8c28988fe934f 0x4afc84c48ff81d6 0x38060948fb09bdb 0x436a582cb050fc1) (w 0x2674356837f0c0a 0x1f9c0e082d90626 0x405a704cc4d143a 0x1b5c95a814b1962)) (q (w 0x7445344cb18aee 0xc4c17288850392 0x70453e82d90556 0x3c7048cb10fce) (w 0x13f43ef87d7189a 0x56408781250252 0x85a27ecb05029e 0x429c2c04217934a))) (q (q (w 0x13f627e8179032a 0x1f7c4d2cc4d0fcd 0x4ac7b9834d14d3 0x3f458284fd0fb6) (w 0x335c3f180eb11fe 0xc44700814e81d7 0x22ec10982bb0d42 0x244c0d7834b06e6)) (q (w 0x3f495a818b0296 0xc4610b85808427 0x5e40808143134d 0x2ffa1a6c5132202) (w 0x239c79f81b5114e 0x440428980950bf2 0x3ac10987e289fb 0x239e0da814a8427)))) (q (q (q (w 0x3f40c58903029d 0x239e3f180eb11ce 0x1f7c3f088970fcd 0x3c44bd814b033e) (w 0x15dc09a84fd001e 0x3ac473808900fa 0x334a27ec7e319ae 0xc42473c9131bb2)) (q (w 0x385a188c179032a 0x269441b883514a2 0x83410a8fc691ff 0xa1c07e814b1ab2) (w 0x1f7c47f88bb063e 0x4d413688bb1aca 0xc441be41358aee 0x8341898df0841b))) (q (q (w 0x4d62bb86d7026a 0x239c1898a0d1b01 0x25479f834d0fd6 0x13f409a91011896) (w 0x335c3f180eb0426 0xddc15d88d881d7 0x52c09ac86b06fa 0x3c4981414b8316)) (q (w 0x84e0958a80841b 0xb4210ac8a70a05 0x27342be43118d1a 0x1a1c169431fa372) (w 0x13f650687e6869b 0x4b9a45dc23f0fbd 0xdcc0b7886315ce 0x466c35f8571207e))))) (q (q (q (q (w 0xd2c11c92848ae3 0x13ac0c585710d9a 0xb644fd834d01d6 0x15c616982bd0576) (w 0xaec117825d1e71 0x3ce2431c57105a6 0x8c616c88630462 0xd4446c86bd2015)) (q (w 0xb4c15d85710462 0x52c36b823185b2 0x145c83580ea8297 0x54c55882d28ae3) (w 0x66407584eb18e2 0x52e0a585710296 0x15c6638904d02b1 0x28e45dc82bb10d5))) (q (q (w 0x1f946f7869318ea 0x3ac27582310296 0x4d2075c2310fda 0x52c07581990daa) (w 0x28f2075d2b505b2 0x3aa09ac6d31b4a 0x1f43eb40eb81fa 0x35422a80ba80fb)) (q (w 0x6541148297138e 0x125c714414b8106 0x3fc56242318a8e 0x218e308866e88ab) (w 0x21ae73c8cbf001d 0x1f5a10fc21f0fad 0x13c448f48e7920e 0x1d6c4d6846723ba)))) (q (q (q (w 0x35f436f91d125fe 0xab408e81a10346 0x228c18c84b70972 0x45a45f544f190d2) (w 0x1e840fe86810d26 0x1cdc39e8de10ee2 0x68c0d082ad1afa 0x241e1f4820891ff)) (q (w 0x47fc628844f0ce1 0x179c3688f4b0c62 0x453434192009227 0x724736491f8ade) (w 0x4642ee85df075e 0x269e1d78bb492f7 0x2e2c1968e8305ce 0x27ee318811912f6))) (q (q (w 0x1b1e36388c313b1 0x1072461cb1905ad 0x4ac5424a3991ae 0x294614c8240947b) (w 0x1bea19ec5110679 0x2b169018ab18892 0x2cca582c67910e6 0x7844cc4b338c12)) (q (w 0x32a5dac2b905da 0x98400780a10106 0x28ac17681270246 0x26644718a85176a) (w 0xae416982b90656 0x6046b780fd0f56 0x12648d54a2b82f2 0x5d429c86cc97d7))))))) (q (q (q (q (q (q (w 0x3c74322841d0f4e 0x33414d848d0932 0x12402180a5153a 0x128c496841c953b) (w 0x1634604492d880e 0x1234251841d23c2 0xe961d280d30f4e 0x8a412e85391c81)) (q (w 0x42c0b883050f4e 0x151400680c70932 0x4c1c72040c7a58a 0x1b9c152825d08c2) (w 0x33405280a70f4e 0x151496283a5018e 0x2948e79282818f 0x4ac212ec22b0656))) (q (q (w 0xbac5da43a58a2a 0x22470f814f1f92 0x5e415c8101036a 0x3dcc07888ce8933) (w 0x232424c800f0246 0x145c11e44998f7e 0x7dc0288a191b16 0x1f8229cca811c7e)) (q (w 0x145c4558a530962 0x1548f744b18fca 0x12c462e81590f56 0x216c47182ed0392) (w 0x49c09187e3001e 0x14e407e810f0256 0x1f5c15c87e50fd2 0x5e451587bf0932)))) (q (q (q (w 0x1f7c02a8a768933 0x1fac13d89dd0412 0x1072258c6cb0d9e 0x12c42b2856b17d6) (w 0x327c1aa826104c6 0x98e3eb81c903ee 0x3f142a3810b0fc1 0x15942b587e3083a)) (q (w 0x2941aa81790ad2 0x5da258d13911c6 0x363c5874539994a 0x29419580cd194a) (w 0x2a842c4887c9157 0x22ac22f845b0a0a 0x12347e287e3110e 0x151c2a2841d0fc2))) (q (q (w 0x29425885390a7e 0xbd447183530656 0x44e409b817904c6 0x1f9a131c4990572) (w 0x1fac300910d0b82 0x8d414d87df0752 0x5b4068807b11b2 0x1f840b7848d016a)) (q (w 0x151c2a28531083a 0xcac004800d0a7e 0x12c06640b5814a 0x33b46ef858d008a) (w 0x302429b8fc50fc6 0x1f8481f81650dce 0x29405a810b02ea 0x238c1a983550656))))) (q (q (q (q (w 0xa94069404b801a 0x377c364858d125a 0x25343f185691b56 0x26643f08a9d1f8a) (w 0x10c02481ed018e 0x98c02582f51136 0x5e41ae82b92272 0x216c57a40498932)) (q (w 0xbc454288cf03ce 0x1f9415c80491ee6 0x41aa024c49902fe 0x164c23089af23b2) (w 0x15ac24680b70c82 0x5cc29d841d1332 0x45ac07380e91ac2 0x12e3f189ed001e))) (q (q (w 0x13c02080c720d5 0x12e3f1804b008e 0x300205ac54520d5 0x1f849628b5303c2) (w 0x1f8c05a804b1f8a 0x4aea025c35d0572 0x47dc366858d04d2 0x2664191923f0d3e)) (q (w 0x311c3738171060a 0x284083856909b6 0x44342df87e6816b 0x3345c587df0042) (w 0x2dc320926d211e 0x238c20387eb0ad2 0x9a4152801c816f 0x25340b786cd1912)))) (q (q (q (w 0x101c30b80b71332 0x2d429f8f1d1bf6 0x28412e80ab11c6 0x4bc3f0800f020e) (w 0x12c3d18569025a 0x5fc02487e52272 0xd740bc8499026e 0x126864917a803b)) (q (w 0x35ec301404b9e42 0x39042f185e50f4e 0x9748bd86a30c36 0x1fac7e287e1258a) (w 0x5e489c87e70fc6 0x1343eb801d03be 0x2ae09987bf009e 0x8bc2c18589061d))) (q (q (w 0x15c40128ad502de 0x3c7d9899910b6 0x2ac53980fd1482 0x740ef81790572) (w 0x30f41158f2a8157 0x2664559816f069a 0xae407e8a411f66 0x125c21c40b583be)) (q (w 0x1e9c6da8547015a 0xd4c362832b187a 0x179452f868311c6 0x2d4099804d009e) (w 0x2ac3188c570d9e 0x2a42055c01d02f2 0x3de42f78ff31abe 0x4a7a05ac1e90572)))))) (q (q (q (q (q (w 0x147c04d86c30d7a 0x3fcc69f8a612346 0x41c65280fd035e 0x233c471899916a6) (w 0x2ac57b8a41016a 0x740ef81790572 0x473c55982d88137 0x77c15c8a411332)) (q (w 0x1072055c0e12592 0x2ac04d40b59a02 0x408a04dc01d02f2 0x1b3c56a8a4b0b16) (w 0xae45208c951332 0x97405092c903be 0x1efc0079139020e 0x4ac2b4812d025e))) (q (q (w 0x740bc835d0136 0x2ae6b787e48137 0x26c05540b78256 0x2ebc1a98530818f) (w 0x152c5598dff02de 0x2d4c7d9834d15aa 0x3f452092c91332 0xd7415c80c70246)) (q (w 0x2dc00e81df02f2 0x13d43ef409b8136 0x1f847e291b70fc6 0x58400740b78a8a) (w 0x5dc052822f09b6 0x266430380b702e6 0x1f9c0f981ef194a 0x1f7a05bc7eb03be)))) (q (q (q (w 0x46dc1d687e3010e 0x181c3f0800b1f8a 0x5dc2a385450a62 0x21e0ef87e702de) (w 0x1f8c88688b50fbd 0x329496287e11f8a 0x12c44cc80a5010e 0xbd41a9835511c6)) (q (w 0x353415c87eb016e 0x5e404d87e72272 0x1072043c01d03be 0x2d8c14d8aa10bfe) (w 0x15a47c28b8d10fa 0x2de3678c570c62 0x2c242588bab1331 0x1f842a28dbf1cfe))) (q (q (w 0x128c05b87e31f8a 0xae489c80870d9e 0x7404d8d4d03be 0x21e05587bf02f2) (w 0x197205bcd6d0fc9 0x26c04380c781fa 0x361c3f0408786ba 0x4ac3f687e31f8a)) (q (w 0x31a04dc0870572 0x141a04dc09b06ba 0x21842a680c79d5a 0x4bc5058f73065a) (w 0x1f7a066c7ed0572 0xe344ee87eb1706 0x1f5c0fb81df0fce 0x3860e48fc50fc6))))) (q (q (q (q (w 0x3c07a84c70de1 0x1f8c71f80e110be 0x41c69840e19f8a 0xc24070812d001e) (w 0x44e40bc835d06b2 0xd941898fc50fc6 0x1534456861b1be2 0x26c3df832d10c2)) (q (w 0x32a070c0870fda 0x4b400780a11496 0x384540826504b2 0x44e40bc8df10626) (w 0x1efc7e287e3019a 0x1faa070c0870136 0x1f9c130828f071a 0x67c97d888481cf))) (q (q (w 0x266442f82d90fae 0x41c53e80a101ce 0xbb409681c9001e 0x1f8c06680e11ee6) (w 0x44e40bc82b91f8a 0x21c3f6809b0f7e 0x4b146c282d2819b 0x1fb415c80cd0fc2)) (q (w 0x5fc3da4087810e 0x6043e640cd8f52 0x21c05540e182f6 0x25e43bb40878136) (w 0x3b2449c409b8c16 0x1572073c88506c2 0x22a43f040e99956 0x42e01487de81eb)))) (q (q (q (w 0x1c3a0b6c2c3001d 0x4f20f6c4f300ca 0x1dbc81a91f90036 0x32ac63384b50702) (w 0x9666e984d109aa 0x40d2131cf290f85 0x1b3c685428f8fe6 0x2e6c5838bca854b)) (q (w 0xc8e2fc87d68587 0x3321c6c0eb0f7d 0x3ac32e40cd81c2 0xe8e08483a281c3) (w 0x34e21d4c5151445 0x126c69544398a26 0x11862b790e088bf 0x224a246c50f2599))) (q (q (w 0xd4497844998a22 0xd260c783488963 0x351a26dc2b91af1 0x18d415344f5898e) (w 0x147e3678f84854f 0x4b6229bc5131a31 0x240a5454b81d6 0x15c618d88d48297)) (q (w 0x166a2c1c0a12391 0x92436d45898322 0x166e3128cdc8b1b 0xaa2fcc34b248d) (w 0x1a4c7de402b8016 0x19060c490568bff 0x35f21dec3bd088d 0x18248bc44478342))))))))) (q (q (q (q (q (q (q (q (w 0x1b6e2cf915a8d47 0xd32373c41316b5 0xc1e34389a3060e 0x1f5a148c2910fad) (w 0xa543eb42938526 0x6c60d887d6852b 0x1f5a0d7c1af0fad 0xa743eb4287850e)) (q (w 0xa7e14f87d6853b 0x1f5a2fac5f50fad 0x17dc3eb45eb8bd6 0x17be2f787d68bef) (w 0x1f5a2f8c5f10fad 0xa243eb42a18542 0x23e04787d68513 0x1f5a049c0930fad))) (q (q (w 0x2243eb4095812a 0x21604287d68113 0x1f5a03cc0790fad 0x6d43eb40818102) (w 0x7860f087d6836b 0x1f5a0f1c1e30fad 0x7ac3eb41e583ca 0x7a60f487d683d7)) (q (w 0x1f5a0d9c1b30fad 0x2343eb41b98372 0x79e0f387d6811b 0x1f5a10dc21b0fad) (w 0x8843eb42198432 0x87610e87d68443 0x7da0fac1fb03e9 0x7ec0e241f783f6)))) (q (q (q (w 0x180e0fd8602838b 0x17f2300c1fb0c01 0x7ec04b45fd83f6 0x2660fd8098812f) (w 0x16f20fdc2b3023d 0xa7c11046f18f06 0x1f5e0f485e08e1f 0x102242fceab0b79)) (q (w 0x4872443c513012a 0x8fc40948938c52 0x3a455c8191022 0x1b443f648b583ce) (w 0x233e55182ec9193 0x2356368829f23e5 0x1aa2496cbe521ad 0x67c2df86051316))) (q (q (w 0x97c0fa45bf859e 0x282e15c8fd693db 0xbca50cc5f50de1 0x42c41034a2383d2) (w 0xf7c88f4a2b8416 0x142445484bf0ad2 0x297e14f837a87bf 0x1e52536d03114d9)) (q (w 0x441a539c31b2062 0x93c5824a7796aa 0x29f617182e70566 0x160421f8a070b0d) (w 0x2ff449c89cc9503 0x2a46540857c950b 0x1a9425b8f0f0f41 0x1a966e183b7185a))))) (q (q (q (q (w 0x1a4c19a8a7d2405 0x424c6b3888094fb 0x4c1664a9d8232 0x6cc10e4aa3827a) (w 0x14ca56ac2951567 0x2242994af58042 0x2bde0468b888a67 0x27aa066c0cd0281)) (q (w 0x2c1610f82ed0362 0x3eba584cb93232d 0x329416c4b0f8fb2 0x3cdc34385da96b7) (w 0x17ba2edce2d1a96 0x1a0c2ee85e503ea 0x6ea2eeccc70c62 0x1baa0ddc687020e))) (q (q (w 0xa241174b8da302 0x79c62f4b93852a 0x254191840a9757 0x291e0f48a46976b) (w 0xe8630783a10b81 0x27ac1ed804f0eb1 0xfc068460f8fae 0x3c54364403f81aa)) (q (w 0x4b1468740d58d96 0x32b42e489ac9797 0x2622e4c67b0232 0x1b4c3f64beb803e) (w 0x24e417d859a9803 0x1fac6889093110a 0x1f8c36a8c010fb6 0x16943b84c0986e2)))) (q (q (q (w 0x9c25783ab0d02 0x5dc27187370866 0x187444283130632 0x151407f8d110856) (w 0x1f843498517231a 0x10ce1568fc50fd6 0x6640758c010fc6 0x1f6c60486d50f7e)) (q (w 0x30f607981529813 0x30f2623c0891bd5 0x8c4824c3d8246 0x463407f8d5702b2) (w 0xb2a62ec5170332 0x3bac277867d0632 0x18741db91a12532 0x13be3f587df0d26))) (q (q (w 0x17ac3f589b50fcd 0x31c6176868b1f8e 0x303e4568c0f0fd5 0x22b43ef83b71c75) (w 0x1f8c63ac6d509de 0x32263f48c010c3a 0x2144277862918e9 0x300436a8c89107e)) (q (w 0x30067668fc089df 0x32264b98c7590c2 0x1a4c2e381ed1fb5 0x7b47668df683db) (w 0x31c264fc7df0f7e 0xa741bd84ef03d2 0x11ec4ee87ab0336 0x4a443ed832d0496)))))) (q (q (q (q (q (w 0x90c2158b551f6e 0x1d1c7dc87dd193e 0x15646f781ed0fca 0x1efc32586af09d6) (w 0x7b63ef844d0d26 0x3bac277cecd1189 0x31c64b98693089a 0xb3c326801907e9)) (q (w 0x47e44af831b186a 0x322264fc7371f82 0x2a7408b8c9f16b2 0x375463884112126) (w 0x7b4450897310c2 0x1efc3ef8693089a 0xcb43458a3283db 0x41f408782f305e2))) (q (q (w 0x1f40074a3383d2 0x311c61e8a9d9cbe 0x311e28b8891187b 0x311c638c3d70fb9) (w 0x28cc6f787e10fca 0x3512623c4eb0d5e 0x1a4c06d8fc11fb6 0x317485e87e481b7)) (q (w 0x1f84442831901b6 0xb6c6238c7106ba 0x10cc75487e481b7 0x192c3ed83d7116e) (w 0x3f140f680db03da 0x2a2206dc7e90fbe 0x27842e98c0f021e 0x170c32587df076e)))) (q (q (q (w 0x1f6a0f6c0db0c3a 0x7b406d861d1a22 0x7b6766873281b7 0x39f2219c1b90435) (w 0x62c6278a37130e 0x6c410c4a898256 0x311e03e886a981f 0x313e0f3812f05e5)) (q (w 0x12fc6428cdf2231 0x327e04781569913 0x190c2298a832249 0xf346ca85e90b46) (w 0x3a2401c8f4488a7 0x389c469813d0562 0x190e4e1806f0346 0x234e01b803b0279))) (q (q (w 0x32f2541c34f06f5 0x150447d4cb19aea 0x23ee8a38cb1185e 0xc4c18d88eb02e5) (w 0x32f618d8b2691d7 0x4854177835503ed 0x1fc0078d290582 0x4ac0aa808b012a)) (q (w 0x1a241858504997f 0x4ac6d783cd0d1a 0x11846178a388617 0x3b60b080ec9473) (w 0xb620b0cd130411 0x36ac0fb4cd38626 0x32260958c8899af 0x1b3266ec32d175d))))) (q (q (q (q (w 0x2c6c30d867d0e8a 0x178a3a2c1d11ec2 0x86258dc3d103d6 0x3c12685c19f04da) (w 0x1a3410a4d0f8112 0xb6416881010286 0x79c6a5420d841a 0x6e44d84215824e)) (q (w 0x48ca0dcc5eb0b46 0x67268cc5f1079a 0xe9c4ea419d869e 0x246a8886a9a57) (w 0x34c670384e290d7 0x2c12623c009188d 0xa1c0e3822f057e 0x7a4110821f0522))) (q (q (w 0x7a447941c78be2 0x2eaa582c12b1b5e 0x2ef47784bab914e 0x34a422948f791ee) (w 0x34e61d38a56977b 0x303269fc24f1dd1 0x397a606c1d11d2a 0x115c74d4d459cce)) (q (w 0x4040da82d89a8f 0x354626388a69a9b 0x3052642c0451909 0x1046424c158046) (w 0x357e0f48532990b 0x12ac15e878305a9 0xbbc12f81f68957 0x3586160812d242a)))) (q (q (q (w 0x54c0ab807d18fd 0x35e604481589acb 0x35ee1118ff5043d 0xbcc17884cb0441) (w 0xbcc0f0822e8997 0x35f64eb88e3057e 0x35526c0c2950445 0xa1c1174d558f06)) (q (w 0x7a42f782209b0f 0x44bc12789349b1f 0x28c0a54da584e6 0x52e1608f368147) (w 0x3c1488089181d 0x1a2c34682c11266 0x303e523821503d2 0x2d226d7c0191145))) (q (q (w 0x111a6dac6071dbe 0x111e45188690632 0x13e627c844309ed 0x2fba6dfd0530ca5) (w 0x1a2c10785df0be2 0x8a4116863d0d0e 0x303c523821503d2 0x3bac7ba422d869e)) (q (w 0x52e091814a981f 0x16f26ecc94d1c81 0x168c2f381c916da 0x17ac79a4b6d9c9a) (w 0x15c457e4deb83d2 0x6126f7c0870572 0x87a0c2c3172006 0xcdc3d24dff8996))))))) (q (q (q (q (q (q (w 0x1600287908f4b 0x45fa700cdc323f1 0x1adc44588a11e06 0x3826349859f1422) (w 0xd3c15c8a971b11 0x24dc02681f6952f 0xa7c5dc8299018a 0x7de1a783750962)) (q (w 0xc944cb81e109b5 0x35041fd8dde89b7 0x2f0c291850487f7 0x6bc1a5493787ba) (w 0x313e1a78c4e9773 0x2c6a5afc38916bd 0x88a58dc3230c62 0x78c021822f035e))) (q (q (w 0x18dc43686709b13 0xc940d782d090db 0x15bc7738bcf0d0e 0x233a70cca1d0c6e) (w 0x1402467c63903c2 0x389270fc50d1206 0x14cc00789f91a8e 0x53603e8089029a)) (q (w 0x14ce2f781e51fa1 0x39724c7c1d1131d 0x152a6a3c06d04f2 0x19ec00d454b9792) (w 0x1bc09e84d1206a 0xa94561900e9c4f 0x4aba152c511223a 0x1e0c2e04e298916)))) (q (q (q (w 0x383c69e4e2d8bea 0x389c3f74d3d8ad2 0x399e6268f1d0876 0x10745bc863722e1) (w 0x15a465d85470a7e 0xfcc89686a49977 0xedc39785af17a2 0x252466a46a58b3e)) (q (w 0x278a397c63123ca 0x6cc4cf49e38336 0x1a8420e863d045e 0x168c36492470d96) (w 0x265c1488374933f 0x1b2c350863d045e 0x28c2fc49978d92 0x1264868841d094e))) (q (q (w 0x15a419e851113de 0x17e60cd90b8894f 0x42044bf83071dcd 0x34f470784591632) (w 0x15a425f8509223e 0x1b2c22c8d3c860f 0x15a425f8509223e 0x27be0cc837c92ff)) (q (w 0x2c642718ce31871 0x3334945841c97a3 0x200c62688089873 0x39f60c98b629cdb) (w 0xcf619e911d0839 0x1144458ad50f9d 0x38cc330861b075e 0x410464d927d1bbe))))) (q (q (q (q (w 0xc4c52846618ad2 0x17041bf923915be 0x39b42fa81b30c22 0x126419e488b9006) (w 0x101c98386c8867b 0x19c44318d348933 0x2a82431c48b0c6e 0x186c0878ad590fa)) (q (w 0x3dac4c782e7075e 0x3db256fc56903a2 0x362410d4c9b8326 0x40148a0841c9b13) (w 0x165a719c5170332 0x332a2b2c53d0aca 0x17bc14f874b13b2 0x2a822cbc63118ae))) (q (q (w 0x21f42ee85e5009a 0x15a466386830c62 0x332e309866e8bbb 0xf4c20e8e6d892e) (w 0x226c55045dd8bba 0x30f244dc00f025e 0x323a61ec5170332 0x215c33f84b720aa)) (q (w 0x323e933841c90af 0x289c51482310839 0x184464042318332 0x14f424841b38366) (w 0x1e9c28a85990b2a 0x10b406543a98752 0x35fc32c826d01a6 0x224007442d8c36)))) (q (q (q (w 0x88a2cac07d0a7b 0x22d211dc2350476 0x1652265c4cb0362 0x3c432e45998582) (w 0x286c54e40f18246 0x40445a47a78572 0x22d6078865d1c7e 0x40ea50dc1b505a9)) (q (w 0x4bc71f4a278dd6 0x25143f5412f83ce 0x25c43ee4a298fbe 0x84c0d78fb2953b) (w 0x28f654e87db147a 0x1f847e28e0b107d 0x365c8b180870fca 0x28a251eca9d147a))) (q (q (w 0x28f43f287dd1ade 0x28f66528d549453 0x86411087830bf5 0x35fe5f986c49adf) (w 0x3f4047842d0f06 0x15340bc87ab0fce 0x313423b8c7d0b02 0x1f7c36e87eb1312)) (q (w 0x1f943ee8a9d0fc2 0x289e5858a269c17 0x457a73fcacd0f7d 0x46e421f84d5070e) (w 0x5fc581857d1e52 0x28a47058e7f0fa6 0x2b3441a4a298fbe 0x382c51488210f92)))))) (q (q (q (q (q (w 0x30dc27f4a298fba 0x1b24365868519fe 0x28a651487e4986f 0x1e9a548c31b1521) (w 0x22d407881450286 0x31343ef41439aaa 0xb641bf92a2828b 0x1f9c2fa8783259e)) (q (w 0x18141bf8e2c8f4f 0x51407e87a6916b 0x2a420a2ca2912e2 0x20223d3c1450156) (w 0x3b045e68bfd116a 0x10fc8f38fc5139a 0x2692548c5810afa 0xc4c3578a9118a6))) (q (q (w 0x26963ef857d1502 0x2a460bf80870f85 0x167437849a5934a 0x33fe60d856106fe) (w 0x2f345fe88b50f9d 0x22d67e289cd1d82 0x22d458191eb063d 0x10fc8f38fc50c96)) (q (w 0x1f1a18fc5810afa 0x15f421f831f22b2 0x135218fd1e70b02 0x2ac18f48b586fe) (w 0x28a43d386af134a 0x14f41114145828a 0x3ecc96582891b12 0x1e0c66785f501fa)))) (q (q (q (w 0x5160a287e0863f 0x15340878bdb2025 0x1e9e6208cf300d6 0x91c14181ed0e81) (w 0x26960bf8d5b129e 0x13520a2c1450fb9 0x28a64b1899124ee 0xcfa0a2c1450fc9)) (q (w 0x374c633433f968e 0x2d1e77287ef1607 0x2f6e4b8881b103a 0x2f6e5ed89711021) (w 0x634715853d02b1 0x15a4836851101fa 0x28f2705c14517b6 0x42348c54a3d825e))) (q (q (w 0x106434f84c507ba 0x6443d544198836 0x122423386589c5b 0xcbc8c48a071d3a) (w 0x44344254e7f8666 0x133a425c80b18a6 0x464432c867b07ca 0xd7c1a386211e06)) (q (w 0x1f9a1f2c31706c2 0x212c77287db18a6 0x167c97c44cf8626 0x314c652884d05b2) (w 0x133c428880d025e 0x136439b44cf8626 0x3fa4581903489b3 0x1362267c4cf0fd2))))) (q (q (q (q (w 0x1366585836b1b92 0x1efc4cd84cf0fd5 0x133e8998bdb1c16 0x1f7a269c3eb09a5) (w 0x3c6a267c7e1099e 0x144488e82a51c52 0x51426785690d9e 0x184c0568240854b)) (q (w 0x1b240d7869f083a 0x15a436784071556 0x18e418783569097 0x131429f927d0a76) (w 0x34ea187c5690d9e 0x1e0c933841d0916 0x212a262c6cf0bea 0xda4196853b8656))) (q (q (w 0xc4c4be4639852a 0x147c0d780870c72 0x25c426781450fb6 0x186431b866e8c73) (w 0xa9615287be8c33 0x128c26286190839 0x5e489c826d16c6 0xcb4187836906ce)) (q (w 0x13162b486cf1556 0x131414a90ad0a75 0xb6c0a28971099e 0x251a262c2a50c72) (w 0x186620e853b8c6e 0x44e45b184a30542 0x1fa2150c6cf02f2 0xcb418782a109b2)))) (q (q (q (w 0x212a150c2db0ad2 0x1b3c1508aab052a 0x122c29d42a18ad2 0xc5c15044d9883a) (w 0x133c15284c50626 0x1f7c31c8971028a 0x76a0a2c7e12266 0x44ec82441db849e)) (q (w 0xa8673386c10f5e 0x31a20a2c1450fb9 0x165473a42a58522 0x313c0a5812b001e) (w 0x3162262c7db0316 0xdcc1368291050e 0xcb4581828e899f 0x11dc4348313099e))) (q (q (w 0x3ac0c587e50fd6 0x5143ef87e9098a 0x13160c787b4851f 0x1f7c3f5825918f9) (w 0xa3c3f487bf0fca 0x133e0a288d5051f 0x132e6be84cb0445 0x7dc29dc8cf1401)) (q (w 0x18e636887c3069e 0x1f6c3d38b2d1279 0x323a3dac6d10c72 0x1f9c0cf843b0bea) (w 0xa7c62688a30fde 0x148c3da86d123ee 0x1ed60a2828f099e 0x38642fa8783191d)))))))) (q (q (q (q (q (q (q (w 0x47dc368829f0f9e 0x1e9c5968bfa9097 0x1abc3da8c4d1096 0xa3c26785230da2) (w 0xa3e3f287df028a 0xdf2267c2910695 0x1b4c0c992b5054a 0x1a841488d86854b)) (q (w 0x28ea3d3c6c906f2 0x2d1c3f447b580c2 0xd2c6d9484b8fd6 0x233e18983250d56) (w 0x514147884b0549 0xd3c64d484b8fbe 0x8a414f86d31116 0xa3c4258569179e))) (q (q (w 0x198426c488b828a 0x220c495810f0392 0x1f4473e8c9b065a 0x2f3c114829f0da6) (w 0x411219ec33d0ad2 0x1f9c00885f50c22 0x75c6268e7d1852 0xcb4585892b0fd2)) (q (w 0x67c76692a90f4e 0xcf443488a30626 0x2f3c369888b055a 0x514147884b0ad2) (w 0x5161528144867b 0xa3c0a2833d0fbd 0x253454541458fc2 0x9b414882871c2e)))) (q (q (q (w 0x22f456d428f86e6 0x1a1427f42a59b5e 0x13660c58910867b 0x5163f081452265) (w 0x31bc1f989792459 0x19861db8477058a 0x3bc07d8bab001d 0x212e547800e81f7)) (q (w 0x222e08788b702a5 0x22f632583e31845 0x4ea488c27f1fd5 0x3d8c0d5497da4ba) (w 0x121478e43938726 0x2a3e3678cba9477 0x3c7426884af227d 0x477c08786469607))) (q (q (w 0x340476b8cc9083a 0x3e2a323c5690a1e 0x11d45a3cecd187e 0x91c0f687410506) (w 0xc6c0bf8dad06d2 0x1ff63d087fc8507 0x63404a8a2d1cbd 0x11f48764bab8a36)) (q (w 0x2f6e0bc88070b02 0x2f6c0978d09197d 0x1fd25edc5131896 0x16045fdc57d087e) (w 0x1f0c4038c5982fe 0xc4c0d78b5a98d3 0x15f42a68a81192a 0x4bc3f280870572))))) (q (q (q (q (w 0x51436e8bdb18d2 0x3a5adc64b153a 0x4946bd8bdb836a 0x3f40aa4c698252) (w 0x323e04a851318d2 0x1f0c131817f17f5 0x12b2131c807191e 0x144c0a18cbf1792)) (q (w 0x1fd43df4143812a 0x21c2c0857d087e 0x2f260d78d80895b 0x98c0a184ad0fc9) (w 0x2a740a287eb0646 0x23a20a1c7dd16b6 0x3e5c6254263802a 0x2ac3a791b0895b))) (q (q (w 0x3f7474844ad895a 0x2d6e2cf8b350032 0x2a740a284ad0fc9 0xc4c4a944ad8286) (w 0x312c106822302f2 0x17dc3c180950a26 0x16a2106c84d0fa6 0x16044c8843f1956)) (q (w 0x55c0bc91e70afa 0xb6c04a851318d2 0x316410683230f7e 0x14146a88500841b) (w 0x2542898c691a9a 0x1cf43b287fc92a7 0x1f442cf8c1d229e 0x10fc540831312a6)))) (q (q (q (w 0xf8c2be85810a9a 0xc8c357874f1f8a 0x55a3fec2db0fd6 0x2ac04a851318d2) (w 0x1fac19187fd02f2 0xb723fec20d05b6 0x1f9410687fd02fe 0x50c54e8145095a)) (q (w 0x362a0a1d1330fba 0x23b4625420d8a96 0x14fc91242dd8aee 0x24c76b81910816) (w 0x1efa24fc50f093e 0x19145c542dd85ba 0x15a42fb8fcb090a 0x121615c82ed03c2))) (q (q (w 0x2a740a182dd0289 0x121483b822285bb 0x6d404685f718a6 0x3f8c94b865a890b) (w 0x22d42e044ad97fa 0x195431084ac8a97 0xc5c13f854b0c0a 0x28f424f92b30f5a)) (q (w 0x17063c185f70c96 0x4bc7128485001d 0x202a242c50f0ad2 0x192c2b484850b82) (w 0x390453f8998890b 0x329442d8bf305b2 0x249c2e745c18572 0x2ff47908e9d0b9a)))))) (q (q (q (q (q (w 0x20244a1873f0b3e 0x1702322c64b1016 0x4bc712800f036a 0x143c2b484850c8a) (w 0x152e302854a890b 0x243c13f8317095a 0x127c89c8fab0f56 0x1f9a24fc7830bee)) (q (w 0x2d6c14245c1a2fa 0xc5c3f487e70c0e 0xb74242849f0b82 0x2a740a181450ad2) (w 0x2a3c3f542dd8fba 0x50e0a1814505ba 0x185a16ec18d2609 0x16ec1cc83ff0476))) (q (q (w 0x8ee3c185f70de2 0x1a3a0a1c1432265 0x1f821ffc99d06fe 0x16744e941438286) (w 0x146c04a82dc890b 0xbac83b8218893f 0x87c0288d7a85d7 0x13644818d6480a3)) (q (w 0x146e28980950316 0x19160a285f71451 0x1f3a347cb430fd5 0x191434747fd967a) (w 0x216e14e8fd48c8b 0xe644538b1f254d 0x1bc47e5823b0d1a 0x4ad453088cb05a2)))) (q (q (q (w 0x19140a287830bee 0x1f84899868f0286 0xb2c866813a8733 0xdec14389f48c8b) (w 0x3b3480648b58326 0x47cc3df49279146 0x7e24a9c6d1053e 0x12c4111821b0102)) (q (w 0x1f6a258c29f0646 0x22f61cc8145117a 0x2540a5812b0995 0xb6c14f83230c72) (w 0x22f41cc81452266 0xc4c0bc86450286 0x22f41a781f706f6 0x50c1cc86d1053e))) (q (q (w 0x2ee425841f78fc2 0x2174368829f06ea 0x7dc95a83e30c96 0x50e0a281430732) (w 0x177c2f083d904d1 0x357c6ff414593b6 0x168c26e81e90256 0x17ac26141f78bd6)) (q (w 0x33bc3e142698286 0x9a448a87e686f7 0x1ef2134c7dd0fbe 0xf342f88887073e) (w 0x28e21ccc89d03d6 0xf342f880950a26 0x332265c7bf0963 0x1cda049c0550126))))) (q (q (q (q (w 0x24ac199836112fa 0x67c049821f0392 0xabc3ed88691146 0x24e25884cb0be2) (w 0x1efc4ba911705e9 0x7a43eb868b0156 0x12c41e685f10126 0x44cc0a182690fba)) (q (w 0x131c4f4800e8127 0xf346438a671f6a 0x1f8c066c50f13ee 0x3f140a182690be2) (w 0x30bc87d40938126 0x17bc289826999e2 0x1a241e686311a36 0x2e4c6c744cb9722))) (q (q (w 0xbb409183530b2a 0x17bc0f488771c1a 0x453480743538c62 0x15a466386830e5e) (w 0x1f3a31ccc570d9e 0x19163e387d3221a 0x86a347c5eb0d1d 0x18f449982910362)) (q (w 0x1a2c007868f10ee 0x291c62792152146 0x50c3ed834f03d2 0x11dc702468f8126) (w 0xc4c4cd4877854a 0x5e463e854d051e 0x21da147c4770b02 0x221e49587f32302)))) (q (q (q (w 0x170c443832d051d 0x324a147c0930286 0x1faa1a2c2cd068a 0x1f943ef868f051e) (w 0x291c34587d6851f 0x264451489428d1f 0x24c2f883cd0d1e 0x36bc08a48878286)) (q (w 0xab41a287be917b 0x22f21a2c5c30b4a 0xab44c884d50c0e 0x170c44383450ffa) (w 0x50c14784b10fd6 0x13c635428fa266 0x7a41a782f30d1e 0x10721a2ca470d16))) (q (q (w 0x18c4368927d123e 0x1a442a692008d1f 0x118c30286a70af6 0x17bc3f2874b0cd6) (w 0xa3c14f86d10c62 0x129a147c0930286 0x19ae36985970962 0x1d2e523868713f9)) (q (w 0x17ac8a68b0d133d 0x200488688090b46 0x1abc4068193091a 0x1d2c2b486d30b2e) (w 0x50c049828f2266 0x3362f880cc8ffb 0x1fac443d10d0fcd 0x165c2f588bd8fbe))))))) (q (q (q (q (q (w 0xa3c89980cd0da6 0x1efa48ac1430126 0x2c3c08a466b8cd6 0x1fac5fc910d075e) (w 0x24ac44181c9021e 0xc4c95487a7065a 0xab433588690fbe 0x1b4c2cb85690ffa)) (q (w 0xa3c89980cd0b86 0x24e48a81430126 0x36742188d2105b1 0x17ac3c185bb0b7a) (w 0xdfc43241158b46 0x1e0c2dd85bd0c0a 0x4b2c117428f8b46 0x44143c185331b3a))) (q (q (w 0x3a335c5ef0b46 0xa3a3d3c081011a 0x3f427e428f8bd6 0x11a44b48a8489fb) (w 0x3ca4566857d23ce 0x13ac27e864502fe 0xe1c47083c489fb 0x20ac426909712b2)) (q (w 0x3f8a1e2c4eb09fa 0x1c7439a86e904ea 0x181c00c8bfd0352 0x1f3c39f8b3b1262) (w 0x11a43fa44fd8e9e 0x1fac27e817f1e52 0x170c14783c50962 0x1d321e2c0930286)))) (q (q (q (w 0x2062258c31d0e42 0xf1440e828f167a 0xf163f280930286 0x337227ec28f14d1) (w 0xa541448e8d129a 0x2ff4302866d04da 0x118c2a6843f139a 0x5fc794857d23ce)) (q (w 0x1cd62f786310d5e 0x1cd427e84cb0f7d 0xf1404987dd09d6 0x79411043c58286) (w 0x1f92144c5ef0512 0x8ba1e2d133078a 0x36a42998cc302da 0x168c8828783177e))) (q (q (w 0x201a0b6cb1b0bde 0x132e2d181df12f6 0x50c04981151179 0x330c21892a689fb) (w 0x1e0c2dd85bd0476 0x2d0c1e685f10b46 0x50c04984fd0fd6 0x17bc4ec868e8477)) (q (w 0x13f614f86d10c62 0x44cc0a183c50476 0x3f1411d87e2878b 0x5b60b6866a8477) (w 0x365c363817902e9 0x10dc18483030d9e 0x19a45c992691eba 0x125c4ec89490e5e))))) (q (q (w 0x18e40b6894b083a 0x18c42f78c570d9e 0xf1404981430476 0x5e482f864482db) (w 0xd2c148832506fa 0x15a40668997022a 0x1b4c899859713c6 0x24c1e2816d01d6)) (w 0x4a72049c7e10286 0x24442bf8f09065e 0x60413f847d157a 0x19b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,270245117787529220),(3,8412152194057900466201),(13,56631425687559),(14,9408875406115842981921),(20,132506520821961),(21,990911778010693765),(22,990910679572586548),(31,7674638256168252833927),(36,311995045780855014052382294057),(37,311995046039271561770748526633),(40,70126183936238790938525736),(41,42374010715946587046437488984683856004),(43,508946894765039623),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(60,79723788034088),(62,84121834545192),(64,110510113611816),(66,79723788017704),(67,100609676443681),(68,84121834528808),(70,110510113595432),(71,84122371432488),(73,17114497064),(74,110511187370024),(75,7379346223155702169641),(76,7379382251952721133609),(77,67077122334797),(78,1080987069898621072),(79,247725470450524196),(81,869289846107152517),(85,123155503390753),(87,240186664709563568393329623044),(88,1216014784571498502),(90,68010268689595097966780576),(91,123154966519841),(92,9408708775686329204896),(95,91880723694654925293494281),(98,1148520721599004838),(99,999917328065019989),(102,4169423581151026929681),(106,9445881510652762636460),(109,900789752046477365),(112,824242854515867700),(113,98417364869254),(114,9408852906269715112083),(115,572019280519372833),(116,12913153249393488076878),(117,12953264180),(118,945858736152543379),(120,864791744037937204),(122,123709488177236),(123,8449478081103512387636),(124,117107988783156),(125,65289927264465811225616424),(126,10268876852),(128,84122639835188),(130,8301994212603360124980),(131,10000310324),(133,132506520821832),(134,117107988668468),(138,72544072604080680617803816),(142,391843407506776071),(143,172882053839338143530159276793478911434776),(151,968374534258720808),(154,77077507516122547593936948),(162,8560329705974398566543),(163,7859002109165579575348),(165,1148524020133732499),(166,569517405213601089508321861672),(176,534838459649448171789720297510),(194,29016618022225550686486544),(206,9408807857626910064692),(215,95118829191208),(216,95118829854760),(217,1085494519158644776),(218,90718635196456),(219,596759038729724023150413791284),(220,1040457422299242536),(221,138000320208948),(222,125905692565556),(223,69219341984059481622904965),(224,125905155432500),(225,8449577176790337634356),(226,1026915284114505769),(227,571997214338024133840117080104),(233,463924642588205063),(234,19345100784849024108929031),(236,31131979925116369596727300),(237,4095438422831406571526),(239,127008962437172),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,26374217774),(248,596757225156504618829234716804),(250,819750800901324841),(251,8523427204578262851624),(253,172882053839338143530159263280481006067736),(262,9408852905717811847220),(263,77077544414117043620905126),(264,508963388178087996),(265,968374536943902772),(266,9408708772935536533544),(267,1080973871396167761),(268,792724804889280552),(269,1044931881714614312),(270,8560081975006121230376),(271,1044926384022028328),(272,1044931881714384936),(273,1044931881580167208),(274,56631627227183),(275,26911129646),(278,77077544360071099111907368),(280,77380144799408473029222553),(281,1148549861475885239),(286,1753300),(287,125908377215129),(294,30239925592079),(300,4169428083652484997145),(301,62871743399174749788635270),(302,6383294108466945335348),(305,463926289372356613),(307,1080969473349263401),(308,347128061958821274958578015818966711459993),(320,72846562326921515114274992),(321,33853612734909260342034457),(322,59380540940324),(323,106114751782952),(324,1085494515534463016),(326,8892344059559652221088),(327,1040457413708644392),(328,106114751766568),(329,97318390079528),(330,132503030833192),(334,106114751537192),(335,132504104607784),(336,348489191284505871408475133055497694257177),(338,4169401049958079438853),(339,72846304058972241673969799),(340,9372026958920956649616),(343,4362559541),(347,14646976032994075500562),(348,12282388532),(349,12550823988),(350,12013690932),(353,314473645795076566464636239904),(354,508963389251969103),(356,38387896215219308369395773),(360,103366039732276),(361,103366039601204),(362,97867541938228),(363,846774597487591476),(364,103365100077108),(366,1013428673682931764),(372,8191322751510859112615),(373,57733181580107307199561768),(379,1819557058157355049),(381,33539064520726),(382,5704917069),(383,12064612022053197168678),(384,571990141984759834),(386,8117549265121833009292),(387,5192928277476399803536073022775348),(389,631419243471588509309004464281),(390,51683154108442),(391,631422266118196961304408219830),(392,116011094540340),(399,1085493414545752104),(401,132506789158952),(402,106115557072948),(403,12953559095),(405,12684992564),(414,1130525566757953734),(415,4648867771589467750446),(416,1432213955031851062),(417,572017632325853206),(418,631419546256441231028872732712),(419,567488191557713966),(420,140750441865361),(421,140200686117036),(422,138001326964788),(425,9408924972107942797352),(429,1144019321397625006),(440,117659958190103),(445,819738699427651608),(450,4685972950911552135223),(454,12952436760),(455,55531041890309),(456,11953868503918762827785),(457,30225949719762042225991684),(460,8523427204579470811176),(464,8892375604549931081892),(465,981903480318443653),(466,123709353959571),(468,9445881507353623863456),(478,69825901289551),(491,8523358261),(495,5172583969359257645680422563233926),(496,8892344075504248758432),(498,2555863415641965099727223890878518),(499,3689691127350883926025),(503,6612318096553315727870111797805062),(507,3542202751401538994252),(508,66498779337646440899985460),(509,9408825884121792848022),(511,1044961018637885500),(512,572010484225024017),(513,574473397201542205999301558324),(515,1148550411231813822),(522,224306412503116),(524,42373807869564909776436292742097862790),(532,4685977452862583324745),(533,572024226576769071),(534,39881687938962874232937166036769054800),(537,8560320671284064198696),(540,7933032307332046069895),(542,3726625152293264719880),(547,3209981195945112838162),(549,2619698896935045103655),(550,572019280922140745),(553,628946084029577262529404018834),(554,15101239449),(559,1085480223091335304),(560,9408879927867479810249),(570,53331481591825),(575,29017540449518823783596048),(577,18611220419660878860834362446597111824),(578,1044961018638082147),(580,351322556403761198),(582,9445881507353758081184),(584,123709689569481),(585,72846340893926240267346056),(588,77380661380305079206772926),(591,1013420427345035304),(594,594278926820349147665411408005),(595,5192928280498935758538626259493017),(596,8855446084306689687696),(597,65289853472966674903105576),(598,4169450596151251566638),(600,1319589879285760052),(606,463924644064911433),(609,1044961013336121397),(610,1008912430208385040),(612,14646994047942407692292),(613,4827787959671241677736691741655065),(615,1148524020670799912),(617,382851053739646985),(620,972883632652877957),(621,869298644212678696),(622,8560329705974398378119),(623,9408924972111030395086),(626,1130522268021588116),(627,959377231817392261),(628,132503634845841),(631,405366852517535790),(632,279800746114499403599894192169),(634,69521425950597087592112275),(636,47834259382294),(638,9408924972110090608680),(653,968384433756512296),(654,15053047622287217008716),(655,9408924968811555643564),(662,2056300),(663,1040449723704950919),(664,121508518387858),(665,1085494518957334568),(667,8523364150336397279385),(668,8117414157132474925108),(669,633902378027315076080615219240),(670,689131016531525672),(677,1044961018638082133),(687,12913288357932668928060),(688,463924644199129120),(690,77380661308244186030014624),(696,801724851949150269),(697,76775054659769705311027350),(705,66801010715975157009154181),(707,3579073717151432409120),(708,9445881507354093748369),(710,69825900978223),(711,47832446869511),(714,84122438541352),(716,824257148368265256),(717,4685981962510329921594),(720,213861857525859),(724,4132561619851944771660),(725,55531981676597),(727,55531914502217),(730,59380405968901),(731,8302034750498168823961),(735,1031448572635611189),(736,15301746748),(739,69824156344390),(740,3800475183379724541977),(747,1031448570488528981),(748,4132561619850535321646),(749,5172586444332641761656360746033302),(750,2854842513474000277851872620734457832185118893),(757,128108608659496),(759,132506789404712),(760,128108608430120),(762,132506789388328),(763,128108474212392),(764,77379554359468629777588276),(766,1080992019110461481),(767,69823350931503),(768,1080992019110232105),(769,1080992018976014377),(775,38552297673994586739378987887391768616),(778,4685968447310448222249),(780,633902378027445695864246993072),(796,9408924972660920426711),(800,7969682573058819375249),(801,3726571095352498528281),(803,631417430230433039955522748441),(804,549493036313665555),(811,4169450593401734242312),(814,864791743836618804),(815,70126147164364874680680500),(816,302091525540503078181456650265),(817,572019281995890735),(821,72846304058984337911480360),(825,2576143351179480430227712962469934),(839,77077913376038259464437953),(846,4132561619851944796238),(849,97927160843884165281136689),(850,311994743623349229471658328089),(864,9445818456959444811921),(877,463926289104052231),(879,213856219611140),(880,70126220757660545743331415),(881,38084963779533401053650969),(882,1787951593732325385),(883,4685977453961692241981),(884,26105823278),(885,222652312633348),(886,3318039),(887,224851335888900),(888,8560320698773867495464),(890,145691330953243),(891,3252489),(892,3350793),(893,4132570628149905670190),(894,3318031),(895,3186967),(897,3252503),(898,3173083187703512612868),(899,9371617095063800545304),(900,3350807),(901,3219739),(903,8892375584755567099944),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(914,69218825511269061469970484),(915,222109872152631),(917,3252519),(918,3285287),(919,633902378396466153429483135184),(920,3350823),(921,26374258734),(923,26575585326),(924,216060075294796),(925,27112456238),(926,27448000558),(927,6778691661),(929,2271810629665761323893946283327497),(930,77078245372325211486478377),(931,222657145061452),(932,288263915149099054),(933,77077544409622790312222760),(935,532539),(936,3187007),(939,9445746397715736731841),(940,1040435979809554582),(942,3252549),(943,3318085),(946,3252551),(947,3318087),(949,14647120165776485146642),(950,14757823148216879308818),(951,217709342736460),(952,218259904036963),(953,224307217989731),(955,59380540940356),(956,3318097),(957,302088200883787143912926838834),(958,6778658893),(959,3219821),(960,3318111),(961,125905154768936),(962,454910296507981865),(963,59380406329385),(965,508962287793905705),(966,1148541615004664012),(967,8892371098750474723463),(968,270245117787422724),(970,270245117787709446),(971,5192928277174168380158711491239988),(974,8892362091551219982469),(977,123709488275508),(978,69825901109295),(979,110510717607976),(986,508946894630821893),(990,8523364146484884848772),(992,999917328065290387),(1003,8560329705973257527336),(1004,46732801024005),(1015,3689731663596089679912),(1016,118211794960436),(1017,34088551882759),(1018,382850503782170649),(1019,222108597002286),(1020,4685932415214894374937),(1021,55531041988661),(1061,7969961822624330858628),(1067,2089320948200522316165638569402393),(1068,140202699579596),(1069,869299194304798760),(1070,869295340913229876),(1071,8560320698773867520053),(1072,8523595838),(1073,42540468476322859581028254412111716393),(1075,110621398472192531379150926),(1076,4026982453),(1077,65289927318514506325500039),(1078,633902378027490730761478856880),(1079,463909248217432086),(1080,463922444504735766),(1081,69825297104947),(1082,2576113625203072971356835363733508),(1083,18777414486423941722101818540110790662),(1084,47832447057945),(1085,572024230469492798),(1086,1153061708313116883),(1087,572017630178107414),(1088,423386197889835033),(1089,34088551882774),(1090,1040444),(1091,125351909564489),(1092,968391031362986036),(1093,972861642084188183),(1094,1013430326977044532),(1095,3542202753600629358668),(1096,106113677860960),(1097,572024229798363183),(1098,977365238222061640),(1099,55531042054180),(1100,8006751703236677795904),(1101,5172571586936365671812076296880260),(1102,1040457422434017446),(1103,69823436044574059461533828),(1104,8523726942),(1105,3691421732),(1106,7951016559375078141905445860212782),(1107,968384434159108228),(1108,123709488275657),(1109,7084238830028674629696),(1110,8523726910),(1111,8449622213886123122823),(1112,8006706667240404090934),(1113,69825297129527),(1114,1153045212618539048),(1115,10805780544),(1116,3172948079714691497988),(1117,125908376821832),(1119,1013427027905683604),(1120,62129185456164),(1121,7859159749997756465204),(1122,405366852517576750),(1123,77077913330979720786182196),(1124,141303418986622),(1125,12617670708),(1126,117110606028852),(1127,9445881505703014146100),(1128,990910129816936500),(1129,4764934151),(1130,1148550409083887656),(1131,8560262140434176327816),(1132,105015844151461),(1133,972894631259349139),(1134,571992890495336480),(1135,100617327526020),(1137,140200551833772),(1138,1026904285508378648),(1139,8892235973167118614568),(1140,56631627382820),(1141,66496602365111420441829429),(1142,10805780576),(1143,1013427024415604872),(1144,69825498669118),(1145,116010759012502),(1146,5704810547),(1147,65289927034751441219412030),(1148,8043753310768959438996),(1149,9408825884671951413449),(1150,90169886793780),(1151,153824579269983124423156527872610989842469),(1152,968358042658717828),(1153,118207768879236),(1154,100615582834820),(1155,2988701341749629755430),(1156,972894631259349140),(1157,65289410570967669760229521),(1158,571992890495352870),(1159,508942496047505425),(1161,77077913371533560258298049),(1163,2555863417153749640113457493278761),(1164,70126147164355522254413862),(1165,4685909891719199383577),(1166,900803498021822473),(1168,1044962114592628775),(1169,8855482116403384385732),(1170,178676679950412),(1171,3689596541861561171972),(1172,8191291231262276173935),(1173,34088551882790),(1174,8215282099975579702837564225994828),(1175,968384433085481113),(1177,9408857406568660320428),(1178,454892702644117542),(1179,4665508873080800064286121509699718),(1180,1040492),(1181,571992890495377446),(1182,1153054008711504032),(1183,8412616123095850721344),(1184,9445602264932790042685),(1186,62128917127200),(1187,77380661380312226032386224),(1189,9408924972660719100111),(1190,140204578291884),(1191,35737685065760),(1192,4685909891719534927897),(1193,1148550409082961944),(1194,572019279445590071),(1195,83015275585544),(1196,55531042127945),(1197,1941626),(1198,1007701),(1199,218254266122244),(1200,696371),(1201,5704687652),(1202,9445602263833211363488),(1203,2056381),(1204,1080989268317151304),(1205,3579060193706555678737),(1206,1017933926738911410),(1207,328801260268757017),(1208,532533),(1209,8523595823),(1210,10133700633),(1211,8412616117598292582454),(1212,8187912261),(1213,71939646596776401702412313),(1214,1787959292192882713),(1215,633902377621630835392587038910),(1216,9445818460806795624557),(1217,508960089106333704),(1218,4169401049959085973529),(1219,7969961814378463568007),(1220,53331213426705),(1221,8254881845),(1222,508960089106333764),(1223,495452588020785193),(1224,884821),(1225,7584129092),(1226,10804731912),(1228,12685000756),(1229,696380),(1230,5704810556),(1232,46733808017444),(1233,97868145918004),(1234,33853501910323032066564112),(1235,9408924972660919164967),(1236,328793011515498503),(1237,38387896282777701094899777),(1238,30240126844950),(1239,1035947224730230935),(1240,8560320698775009263749),(1241,391851654649405462),(1242,8523751525),(1243,454892702174330888),(1244,69520614221783755847368849),(1245,491571),(1246,491573),(1247,8892267487368991350926),(1248,1031445275444158597),(1249,3726571094801937383449),(1250,932347388990988431),(1251,7121222419309793493125),(1252,936832844864536709),(1253,999917878962200726),(1254,4649007398023202455628),(1255,1044961021926613044),(1256,436884902009708561),(1258,972895731307806868),(1259,1148518522240204950),(1261,13825794191),(1262,328789163828887577),(1263,180756777189407978439988887556),(1264,495452589698629654),(1266,508946894765105169),(1267,8523364153085175996551),(1269,106115691372716),(1270,860287595594170409),(1271,9445746381770938777753),(1272,279253416218378244),(1273,8523409190731657134287),(1275,1040455223679312073),(1276,972895730301067411),(1277,631422266376505425373113540633),(1279,55528894382085),(1280,12953559214),(1281,1031448570488528965),(1282,60480052568102),(1283,745532),(1284,1153045212618424494),(1285,959370087005102132),(1286,81371444584500),(1287,1085494519158923462),(1288,4685972950911753486394),(1289,6752080344761731047497),(1290,8449626711987856973876),(1291,549493036447866899),(1292,8892362092100639424552),(1293,801722106458308648),(1294,1148550409083945012),(1295,1153027619761291424),(1296,633902377325933420680554405929),(1297,1040435979809374248),(1298,77380661380305078804144288),(1299,2292073236158125441925010654543876),(1301,33852284393682372506288136),(1302,972888031169290373),(1303,67077793423420),(1304,589329282504212405109125357576),(1305,8523219990610918957096),(1306,7121289985949594280030),(1307,972865490711134341),(1309,8560302681627855233207),(1311,9445818439364641030196),(1312,1148544910854865071),(1313,463926292795432998),(1314,56630687752199),(1315,9408879915220948369448),(1316,1013431976379195542),(1317,103363288014900),(1318,463922444504735782),(1319,9408924972110761877655),(1320,72846488364282292471103628),(1321,463918595878494230),(1322,1044962122310688903),(1323,968391031027605556),(1324,14966317118),(1325,69826572509278),(1326,9445881516150925058238),(1327,9445818439365110792232),(1328,124807187562548),(1329,124805576818740),(1330,70126220505428727356121113),(1331,9408852906269715513494),(1332,15302459477),(1333,1031386441974095889),(1334,314463066513378650913555816466),(1335,508966136420106257),(1336,4685936913316292403225),(1337,26296534892063838561370137),(1338,1130533264211607716),(1339,38387896282753508818878480),(1340,495452589698654246),(1341,72543814182997471216967728),(1342,4685977453959947149334),(1345,9445881489759424348320),(1347,117659959222405),(1348,972895729965523097),(1349,1148555358832672879),(1350,1080943079768596521),(1351,1148550411231879369),(1352,5608247083309310836769),(1353,8117414159882596286597),(1354,56631627399206),(1355,77380661380287484738854964),(1356,1148550412104114353),(1357,117108257235078),(1358,1572917),(1359,8855337954475728314409),(1360,9408852905719624155286),(1361,238718269719232517),(1362,8892371100951109099721),(1363,7969952822022145908869),(1364,8449622213886928388229),(1365,9445881516150320775340),(1366,30226466255621554296102916),(1367,279807395427845694397916512297),(1368,4132570628151046520878),(1369,70126146939162904421793832),(1370,508962288129548305),(1371,4021795574920730066990),(1372,30528992912474685042966564),(1373,38387564164811084083363872),(1375,824242854582960260),(1376,564567156693471051244406833204),(1377,9408924968811891458255),(1378,2576168110887034289506732560801838),(1379,508929300297359377),(1380,454896551270432809),(1381,9445881489758954578080),(1382,508960089106292761),(1383,7047444454062500708488),(1384,103366039478324),(1385,27203930345656096844718084),(1386,633902377916778744420364763286),(1387,216195324652478471),(1388,94294625376784096517971699047349349416032334577451012),(1389,508960089106317320),(1390,62128917159968),(1391,633902377437118297076432035881),(1392,3800290510505160884228),(1393,91812442480676),(1394,9408924972110828871846),(1395,106115355779217),(1396,69823350923296),(1397,1787959290313760772),(1398,869291495843684413),(1399,4685981958111746252841),(1400,1837530776884428881),(1401,283757015711555592),(1402,7932924201697455186054),(1403,7933005275835657166888),(1404,495452590638030889),(1405,19042611016973841802141704),(1406,508942496047636512),(1407,1819489987478298665),(1408,7315562573),(1409,1013431426623283285),(1410,8523364146486898270248),(1411,69825498669088),(1412,463926289573814279),(1413,34088551653395),(1414,106115690905654),(1416,3800421132488084480022),(1417,105559626096665),(1418,463909248687333417),(1419,122604070322238),(1420,117107988676660),(1422,990910679573217332),(1424,9445746396616225120401),(1425,53881573171255),(1426,69822679752751),(1427,55529364168745),(1428,131407545245776),(1429,9408924967160811806772),(1430,12953329680),(1431,328785314934104086),(1432,40134926139417),(1433,572019281995890765),(1434,62129185767492),(1435,69826572492860),(1436,72543814187520866819375264),(1439,288265014862053422),(1440,571992341276426286),(1442,508963389318750249),(1443,4132521074259480977454),(1444,567488741649104942),(1445,567488741649129518),(1446,1819484489450332199),(1447,9445602263832203878449),(1448,125357748953229),(1449,117109935161396),(1450,69827176046639),(1451,77077913371529712034717846),(1452,69825297129531),(1454,491579),(1455,247613700224278270978386182150),(1456,9408965508355497402540),(1457,9445818456959444689056),(1458,633898146602546530435076145214),(1459,53329065615377),(1460,454917444138770437),(1461,33853243727977340482420752),(1462,77077913371533559049035784),(1463,9408924972110560370878),(1464,279807697290302658488111005712),(1465,4132358934776217190416),(1466,314470622262866765796719509520),(1467,1040453574143418569),(1468,981902929958609095),(1469,9408924972110761762992),(1470,999917329072070806),(1471,22542136057861),(1472,772461571086615318675390454077179179581869514790004899844),(1473,72846562322415717403254985),(1474,554664240915893805352257519766),(1475,4685936903971114770473),(1476,118209782145156),(1477,1148548762098712766),(1478,222656808927236),(1479,4169324483266855952406),(1480,9408924972110828986569),(1481,132503634845736),(1482,990910129817288852),(1483,220698924347031577),(1484,360328107062009881),(1485,572024229395554336),(1486,69825297080375),(1487,534855084593338399711531925639),(1488,59380406452284),(1489,436896997912944648),(1490,108312969494662),(1491,69826370822199),(1492,436889300592959505),(1493,1013420429359128616),(1494,247720521641435143),(1495,77078245412924138787963070),(1496,59930162405413),(1497,1040449725718405270),(1498,72845750562080487002808360),(1499,77077913200375332196450464),(1501,53332421533776),(1502,628946084029577262529404018841),(1504,972895723387936791),(1505,999917329072046230),(1506,572024229395554366),(1507,124801348304932),(1508,8892375573758436868136),(1509,117110941712436),(1510,6107603012),(1511,1148550411030372524),(1512,68010047306144916779876404),(1513,117110941868084),(1514,3800358072196287201305),(1515,463926292258414633),(1516,9408924972109419585729),(1517,743174211857973288),(1518,68916741670855888258367620),(1519,55529028624425),(1520,65289927318511755197464628),(1521,109414628007944),(1522,1824027674583752780),(1523,1783495277937418316),(1524,70126220825214540153864254),(1525,7379382258549992243241),(1526,62129185620016),(1527,77078245336349749439611014),(1528,436900845800923153),(1529,137999716352052),(1530,999917328870326343),(1531,8191322699277344890918),(1534,884827),(1535,574473094970082794893887996036),(1536,288265014392299566),(1537,574473094970082798742581878982),(1538,572019281995948097),(1539,463901001410486308),(1540,9482639881464035418294),(1541,4685981958109330333718),(1542,534855081420025466296696496169),(1543,302091525282239653949664124983),(1544,8191327264457543311495),(1545,8523395679932774531204),(1546,972895731307323525),(1547,8523472967),(1548,14631403599),(1549,436892599463739424),(1550,463926291318824992),(1551,557140121105163047491668803734),(1552,4132561611055247695909),(1553,504449892341964853),(1554,463906499438460975),(1555,463924641380319239),(1556,255033179546539802132117340164),(1557,56631426162767),(1558,2555860939762476901350322098241609),(1560,6778691589),(1561,9408839381169664917542),(1562,67077457584181),(1563,633902377621617325143594959038),(1564,9445881510652964077758),(1565,8302007727800893161668),(1566,8301994206005082398760),(1567,4132561619851005083694),(1568,436900845800595473),(1569,574472188349523076264823423111),(1570,9445746393866841956512),(1571,65289927318514504312086568),(1572,65289410570967669760229522),(1573,968384431541919796),(1574,6778691657),(1575,9408807857626910089256),(1576,1148550411634352305),(1577,1031427681042202664),(1578,569520428118590073068315631753),(1579,1148550411634614491),(1581,508960090515644448),(1582,1013427027100229785),(1583,7969961822626344386713),(1584,508966138030718993),(1585,69521167687169556727668870),(1586,7969817686545534189713),(1587,508963389319012425),(1589,631419546256495281921452195974),(1590,14966595681),(1591,463918595744276548),(1592,12885942325),(1593,4095641094161963606038),(1594,4685896368275195338798),(1595,9445746397715669565593),(1596,571986635831251618216702820497),(1597,8892375604550803234868),(1598,62128917299273),(1599,10268876934),(1600,1085497268072390820),(1601,116004785676310),(1602,972895731307323527),(1603,9408879932815282159817),(1604,569517707998593444808683348121),(1605,572019281391935567),(1606,1842020078028251140),(1608,1153027620096917649),(1609,30831297996714905113403396),(1610,9445881505702342967468),(1611,77077839584536922911359158),(1612,8449622216635707965641),(1613,9445746381771072995502),(1614,508946894630887441),(1615,7969714099905612619816),(1616,77380144848955216427032752),(1617,125906027847732),(1618,10000318516),(1619,53332421566496),(1620,77380144799411771564171424),(1621,6376087637),(1622,391858252256043033),(1623,16040583295),(1624,972894631326457989),(1625,972894631594934405),(1626,887312490618208308),(1627,53330676228118),(1628,8117526774614506651700),(1630,55529699713065),(1632,1085494518957596873),(1633,9408884439714182586569),(1634,62127776063527),(1635,9445881521099398504670),(1637,77380144857950869467300013),(1638,9445881510652964102334),(1639,90170222338100),(1640,572010484828921908),(1641,90169886089268),(1642,77078282337941882249027756),(1643,69521425955105633276846121),(1644,574468863618817452035002777672),(1645,8707908163812835532964),(1647,972895731106570390),(1648,572010484829003801),(1649,972894631594926228),(1650,9408879927867479834831),(1651,436884902143926289),(1652,72846562295392469364818062),(1653,8449622214436684669076),(1654,999917878962176135),(1655,4362526773),(1657,436889297707253777),(1658,572010484829003831),(1659,84023517582450822507331602),(1660,70126220505415531538866201),(1661,8449577165794013380660),(1662,66498963782546636447826065),(1663,4706086035718599121773173225619488),(1664,8302034751047589240992),(1665,16108069005),(1666,69826572509246),(1667,8449622216635707891860),(1669,747672308222853157),(1670,120960776315027),(1671,7969952790685863157800),(1672,572019282465710135),(1673,7969714099905612644361),(1674,7969714099905477402633),(1675,571992890830938160),(1676,571993588077164205907767263272),(1677,8892402627247341117606),(1678,571992890495352854),(1679,4706091023448653364388929567383605),(1680,131957301805245),(1681,999919528296767623),(1682,508967236401635369),(1683,302091223198313662487726604334),(1684,1040449724912705683),(1685,8449581681490282053765),(1686,8892253978219376681096),(1687,8855482116403384426692),(1688,628941248031092350388593606804),(1689,1062977070776754213),(1690,1049465172316979241),(1691,70126220906302428560302216),(1692,8449577176787116400692),(1694,631418941572179510276503748808),(1695,4095636583414034128902),(1696,1148538315999994006),(1697,72846340934460285912645768),(1698,7969952807179208827016),(1699,3800358077694784905233),(1700,91816133935174),(1701,1148524020133838998),(1702,846760851511083048),(1703,959364588171894836),(1705,139653010940109),(1706,1031424929914322984),(1707,972894630453649558),(1708,124807187431476),(1709,436884902144024601),(1710,423386197419933718),(1711,69823399006939383589814312),(1712,8486470648441458442281),(1713,1144046262788145329),(1714,972865490711134248),(1715,4685878361574743728183),(1716,88859848212345678522023942),(1717,34155954870293305093595161),(1718,79171347292193),(1719,594280739471100727415955423272),(1720,959351393092788276),(1721,1035858154086539272),(1722,14832804046),(1723,8302034750497363517593),(1724,7969714099905478303784),(1725,70126183859667699789512744),(1726,1148518521837371432),(1727,77380661366792627164446772),(1729,72846562344937562689806512),(1730,1548415),(1732,70124560519167615516966952),(1734,7969961801733610037300),(1735,8892371075659052679208),(1736,5152326320672602221470503659692038),(1737,1031442526463664276),(1738,1071983720276877513),(1739,117661972824128),(1740,4686022496006085025847),(1741,1153061699789250623),(1742,70126147164364328548991125),(1743,1130525566690705558),(1744,77077802650529023699435670),(1745,9445746381771072995481),(1746,508962286787223593),(1747,69826371133527),(1749,999917878961823879),(1750,436884902009765913),(1751,37936842579973),(1752,9408924968811555397777),(1754,38085332736920228326711342),(1755,463926291520200745),(1756,463893304023654407),(1757,463901001746030614),(1758,33853944789822183767080976),(1759,311995046039276073617719771182),(1760,47833453633555),(1761,463918595274121235),(1762,277313379838496069447845986308),(1763,33539064520742),(1764,56628540219439),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1768,77077913344508114606137545),(1769,811093),(1770,51682885181459),(1771,1085491219550249153),(1772,9408911456361258533036),(1773,31133160660864922755940356),(1774,4649011904371877331020),(1775,1148538315932745878),(1776,47832447107091),(1777,67075914219597),(1778,13503584176538181550119),(1779,1031424930250530868),(1780,423386197419933721),(1781,1040457421293019176),(1782,314466089602835076863066824728),(1783,55314001460008781609336873),(1784,2080828),(1785,4685977452862113431628),(1786,2069045966237253913933491984211972),(1787,4685900884520682864686),(1788,4027015221),(1789,123709689569425),(1790,1022438075987951764),(1791,8560113500202573299752),(1792,14647178713120658104329),(1793,1080990362929848399),(1795,1144037465621504206),(1796,4685936921015222894650),(1799,9408852906269715611783),(1800,8892402627796626940069),(1801,21761550277852453192908804),(1802,21762140573662811898560516),(1803,508967237542551600),(1805,436896997912944708),(1806,9445818439365111021713),(1807,8191322759759008047236),(1808,495452587550908438),(1809,572013781216305199),(1810,999917878961954963),(1811,3800412128038346891289),(1812,77380144799411771631329433),(1813,67103352950413652806238343),(1814,15100813328),(1815,999917329071923353),(1816,8523489359),(1817,633902378027459203914215727257),(1818,572024230469533775),(1819,64987179116064012466552977),(1820,1783478785128718412),(1821,56629546967087),(1822,97926681115942210632744964),(1823,100616455241780),(1824,9408965508355497320620),(1825,27203967239142594794635270),(1826,990909029500002437),(1827,391847256133115929),(1828,69825498636350),(1829,963883583378350217),(1830,1148550411634647206),(1831,454892702644117512),(1832,1071984270166999175),(1833,391853303446970393),(1834,2069028632356399463574783756935207),(1835,3800484190580187258921),(1836,968374537145335961),(1837,463904850171043881),(1838,463901001410486280),(1840,508929300431577105),(1841,4685972942113311342617),(1842,3959873589),(1844,3763527634444456624153),(1845,4827785482278566801817606686490711),(1846,77380144857960215316136109),(1847,3800421132487614603289),(1848,7969930299079092658311),(1849,14647264289761727758386),(1851,51682885427219),(1852,968391028141875336),(1853,7969961814378463568008),(1854,9445818456959444689089),(1855,2292167326553098730456914594291760),(1856,4685936913316963606569),(1857,391851654649405465),(1858,38085295852459622134235194),(1859,70126220901798828529885329),(1860,3800267998004716560388),(1861,25993934493259411985842180),(1862,436884902143983641),(1863,34156176055558711644823556),(1865,968378385771577497),(1867,463904850170945558),(1868,328789163828871193),(1869,1035941177416278183),(1871,508963389520125993),(1872,8523710524),(1873,572019281995767863),(1874,4503229787095153064152411465392153),(1875,69825498636368),(1877,11073413173),(1878,1728597),(1879,126457260597391),(1880,38385424153325907137044505),(1882,549493033964593171),(1884,3959857188),(1885,14647174208971610841094),(1886,572024229798355023),(1887,4685936913317500477465),(1888,55531444805705),(1889,3173168776439746789401),(1890,463926292795170823),(1891,69826370871355),(1893,69826370838587),(1894,483381),(1895,2324505951910792208401),(1896,40134926082070),(1898,360328106927792153),(1900,283753167957860360),(1901,2140070033072419127300),(1902,508942496182009897),(1903,7248240693),(1904,1153061708313116735),(1905,1144014920733589556),(1906,508963389520388169),(1908,3763397025106588131334),(1909,8188207181),(1911,222109872169023),(1912,572019281995808830),(1913,508946893221715985),(1914,67627347927078),(1915,4685981958111276490793),(1916,636374026570292702559656329352),(1917,29319956398884815936897070),(1918,40133852315653),(1919,15052980061144839979040),(1920,1787976884513071108),(1921,56631426015279),(1923,47831507476487),(1924,62128782958640),(1925,4649065948117497135180),(1926,37936372719621),(1928,62127776309296),(1929,110621361578704934185320486),(1931,69824827506767),(1932,727939572700690847966047551493),(1934,15101305038),(1935,29017540436006924584230928),(1936,7248289851),(1937,12953329760),(1938,88255274414892394825711620),(1939,508958989997170729),(1940,53331683188761),(1941,9445881521099196784812),(1942,7969898751338826875013),(1943,1148541615004565708),(1945,161085299392611),(1946,1044962122512515238),(1947,1148524020133937302),(1949,4685968440164495228983),(1950,869295345343234198),(1952,9408924972109151125670),(1953,123705863905296),(1955,62129655373895),(1956,314455812589526081664652034054),(1957,1148550411634647238),(1958,1783487578738401321),(1959,222855504012178968679329153063),(1960,30240126869509),(1961,5167947836),(1962,884787),(1963,1153054008711504025),(1964,18777434771314564161862141452050800658),(1965,77077802691065268636467366),(1966,9445881521099398504638),(1967,9445881521098123124919),(1968,495452588557656105),(1969,2662693),(1970,1085497268072390852),(1971,508966136890007593),(1972,807160482324201356930176049158),(1973,77380661294669605875671081),(1975,222105711403063),(1976,8523210791),(1977,104465886789684),(1978,29017724957491957525372983),(1979,1157565304919687264),(1981,213859374194743),(1982,463909248217456662),(1983,119687825394271211932098584),(1987,69822218027972258880102425),(1988,88859848194340626935234600),(1989,7248289845),(1993,77380660758732454125559833),(1994,10805780496),(1996,35738289135648),(1997,990910679573143686),(1998,15100813376),(2000,1148518514588811287),(2001,105007051874342),(2002,633902378027517761154866208951),(2003,70126147164360480325681288),(2004,1031448024424554697),(2005,508942495712141344),(2006,347129557320021743379874106165446780960902),(2009,95668518723636),(2011,572024230469156911),(2013,1085491218207924384),(2016,288265014660743214),(2017,10773348928149529100292),(2018,712789),(2019,76775645027646455489609894),(2021,8560320698774203703348),(2025,574474001996506921287833665669),(2028,572019281861713973),(2029,549501282114150408),(2030,508963389318815791),(2031,4169455102501000265774),(2032,7969961824274068217992),(2033,62129655373872),(2034,328798508603850769),(2036,40135865606151),(2039,46733271146501),(2040,6815166954715201037145109479039009),(2041,896316943107244164),(2044,65289632116567778698338437),(2045,8855504629451168415892),(2046,567488741649129511),(2047,38083524784862569146236950),(2048,2555799030972009993923365389410326),(2050,77380144799408472895103136),(2052,131955757547605),(2054,3689610048811749908484),(2056,132506252427473),(2057,436889300727111688),(2058,436891499952111624),(2060,436889300593090577),(2061,1076464776828543126),(2062,1085494517682479270),(2063,7969952790684990742580),(2066,8560329707621518287023),(2067,8781695141206782714022),(2068,100061396803607),(2070,436900846203306001),(2071,4685878361574743744575),(2072,391835709717291015),(2073,959367336950964276),(2074,46734479269894),(2076,4169401049959085973511),(2078,9408884439714383716527),(2079,122608030015634),(2080,1148550411231912081),(2081,132506252222647),(2084,40134322102289),(2085,40136536694801),(2087,70125556787483129102409863),(2088,314470926228392185669124931588),(2089,4649079462213773115438),(2090,29140413915141),(2092,8228238769199743402124),(2093,553978492522766369),(2094,124807321936022),(2096,70126220505415531740192793),(2097,3557064723),(2098,10847144912193109417993),(2099,77380144830941916288123055),(2100,7637744768020833730696),(2101,1736791),(2102,1148541614467260563),(2103,571992889958408224),(2104,8117526762517664243845),(2105,1040457422299799716),(2107,12819341489),(2108,8117526774614708133940),(2109,1031441424602669108),(2111,423386197420032007),(2113,328798509677707281),(2114,1031444175731146949),(2115,88512363937800),(2116,30226466282644251840389124),(2118,9224371956932157210771),(2120,53332421566486),(2121,69825095983126),(2122,571987392802971689),(2123,55531042086985),(2125,1040437629076996246),(2126,454896551404675113),(2127,1315106069458231309),(2128,125348016988201),(2130,1842020079102066713),(2132,3800452665382795665449),(2133,1837530776884404256),(2134,105565935550637),(2137,436889300727177233),(2138,7010587004608040738951),(2139,972894628239057032),(2141,463922444773285961),(2142,69825498636335),(2143,495452590168531017),(2145,900799096821628960),(2146,2988701340650118127654),(2148,567514580172357686),(2149,959370085729984564),(2151,117108257234996),(2152,8523395679932774555780),(2153,508963389520404559),(2154,436889300391763993),(2155,110621398517234025747955790),(2158,27203708975713413387976720),(2159,1062975420302393508),(2161,571996308270952321763145040020),(2162,900782054391398432),(2163,117112150016204),(2164,572019281995980887),(2165,7969952807178738925700),(2167,97926681115946059326627910),(2168,77380660758732454326886425),(2169,436896996973273113),(2171,8485894127209840713753),(2172,3800421132488487018521),(2174,4058747614811174461495),(2175,554003234219024457),(2177,109953914445846),(2178,1085494519158644788),(2180,1080995317645107374),(2181,633902377990552206066352316566),(2182,62129185661001),(2183,9408852905719624179910),(2184,9408924972660920164535),(2185,9408970004807829496006),(2186,4169450601101000327247),(2189,1837530777152921681),(2191,1013431976379195590),(2192,10133643272),(2193,8191322758108934250504),(2195,216195324652363781),(2197,1639371844329701445),(2198,56630687965263),(2199,62129789771824),(2201,1753173),(2202,549710364953505967435875033096),(2203,17593863954439),(2207,1013428127752904905),(2209,55531041890345),(2210,55530505183240),(2211,1148536116775346377),(2212,1035927981531652233),(2213,436896997912944672),(2216,110511187370000),(2217,1148550411634647175),(2218,631421964071223004235155488940),(2222,405366852517634094),(2223,1837530227329843276),(2224,999917878962077875),(2225,117661972742198),(2226,8523409190181364228249),(2227,4685981958111478079561),(2230,572013783632502857),(2231,25994783138088235672387590),(2233,35738289086512),(2234,15053007084392475664460),(2235,8302034751048126169248),(2237,508967237810921513),(2238,7584129084),(2240,696339),(2242,1035942826683719814),(2243,4685909896117984174143),(2244,62128111853641),(2245,549710364954037452123342520454),(2246,123709353918617),(2247,1148541614467752086),(2249,9445746396066402181280),(2250,1941631),(2252,67076719624269),(2254,62129185398825),(2255,4685905389770248912958),(2257,594283158466672309414565298359),(2258,53332421566544),(2259,508960090314432585),(2260,21103786568223535939442643953273323524),(2262,67625804152854),(2265,314470926154717812563137478702),(2266,69826572312624),(2268,53331481927712),(2269,1085494519158989007),(2270,7637821338010592051336),(2271,53332153073743),(2272,1085494519158907076),(2273,4169428067157797052452),(2274,508942496181952553),(2275,35737819324452),(2277,9445818456958974992544),(2278,105007051874326),(2280,18438148129684525821345796),(2281,567488191557713959),(2282,1031448024021803156),(2283,101553901355192311743774736),(2284,8302034749398523125920),(2285,4648867770489754763286),(2287,1013430327178879126),(2288,120411020501140),(2289,990910679573217433),(2291,53332018831392),(2292,62128917241935),(2294,7674777889197714972805),(2296,69824290562056),(2297,1153061705292841113),(2298,571991791386419252),(2299,9408875425917187055816),(2300,1787969185918369801),(2301,360328106927661061),(2302,999917329072046233),(2303,77077913371533560258347208),(2305,572024230267854903),(2306,8302034751048126169233),(2308,62129320009796),(2310,98531217821736868141146180),(2312,69825498570825),(2313,8523368657784918950023),(2314,118209782268051),(2315,1031445275242733715),(2316,14295408774),(2317,1013431426824708302),(2319,572010485298659353),(2321,72846082639509208333557920),(2324,8117549265121832960133),(2325,255033179546539802132117381124),(2327,87045352525140980528250889),(2328,1144046262788145343),(2330,123708816695429),(2331,1787959290313637892),(2332,116561655931021),(2333,10134659209),(2334,9408911456361728368806),(2336,247727118711201797),(2337,8560329705973458854023),(2338,60480052420646),(2340,4501410920837178409006),(2341,69823436044574058253271172),(2342,1013427027905290373),(2343,8523368657784918974599),(2344,9445881515601102069975),(2345,1639371844329701461),(2346,1035932929870848134),(2347,314470623997018350657307361326),(2348,4685936895723972141081),(2349,572013781216280623),(2351,38387453335714109019439118),(2352,4132561619850736738308),(2353,4132561604457372360708),(2357,72846304000439192561197189),(2359,1143997876691714056),(2360,123709353959557),(2361,139652204838999),(2362,139652339761278),(2364,104465886683271),(2365,596759038582136548216446255279),(2366,1153061708313092311),(2367,123708011634800),(2368,36876370059866041437806670),(2371,31132385766994042585145362),(2372,3984902086773780684846),(2373,1153061707440677054),(2374,68916594038346598693904425),(2375,4169401057653721137177),(2376,572024230469304367),(2377,314469716417160383451753824302),(2378,1416263396513154963661489470905409151537987630),(2380,69826572566636),(2381,35738087776288),(2382,33551454981413505637761079),(2384,9445746397715736674457),(2388,106113677205529),(2389,77379554490089513793355921),(2392,123709555384467),(2394,12953559092),(2395,69219305198682468769243342),(2396,97927160843884165750923334),(2398,972894631259349145),(2400,38387527293850282663419974),(2401,441400596197974035),(2402,14295408692),(2403,77380144857964064479494320),(2405,102815344263220),(2408,224854490456110),(2409,8117540287063193198726),(2410,76775645023141755612676297),(2411,70126220951342271513641092),(2413,4685977444614568075317),(2414,2089330851418863430236513182613508),(2415,1085493419445952713),(2416,7933005263191407755399),(2417,7969898763983680381079),(2418,38387416550328847412158488),(2420,1824027674583597088),(2421,216195324518277127),(2423,7121298999746925633681),(2426,2576168111189524007851115193942074),(2427,68916741670850387210559620),(2430,61026586763311),(2431,4169324478868675223593),(2432,631419243840446817494164095028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42ac13a8ecd0e79 0x50e18d817f1b5a 0xd3c0f48e930459 0x15e1dc805682db) (w 0x8ee8dc8e3918b5 0x1c8c0d58f7f17d9 0x39dc37588a31d9a 0x2e3c6da892684ff)) (q (w 0x37fa181cf011106 0x3cd46358045009e 0xf160f485a30bd6 0x390221bc4311a41) (w 0x165e11483552036 0xbbc366910905d1 0x1b22174c59705e6 0xcb408783af1b3e))) (q (q (w 0x191672d8dbb1ed6 0x19a61668d3309a9 0x34a363c3bb2071 0x35041fd8ddf07fa) (w 0x153463e87de87f7 0xba634382e887fb 0x182433d84b31eb1 0x3b3426889632302)) (q (w 0x1cd63f480931322 0x1d123fecbf709a1 0x14042828685075e 0x1ff60e887fc8e8b) (w 0x1f7239ac7350fd5 0x43c3a2486599de 0x176a470cdbb117b 0xcb488545db869e)))) (q (q (q (w 0x24461ae91c50dba 0x24443ee812b0bb5 0xed41f945db8256 0x96a1dac46700ba) (w 0x144c048830b03e6 0xc2e40887af014e 0x276c10b89c7001d 0x352c84d892f03e6)) (q (w 0x11f40bc830b0296 0x31f42bd857d08c6 0x40fc0b742178256 0xafc19480ad18fe) (w 0x352c79b909b03e6 0x85c40b818b0296 0x15bc2b6841d12e2 0x1f6c09585db0a9a))) (q (q (w 0x228a0f9c0930e6a 0x33bc0f9421783fe 0x377c1ec800e8617 0x107434f841d211a) (w 0x22e41398ad68bb7 0x3b6c49589ad1692 0x13ac35791811d9a 0x7cc7a8830b026e)) (q (w 0x3b3439b41f38126 0x316a185d18112be 0x3a943ef49118156 0x19a42f4852307fa) (w 0x18143f382c7095e 0x26448ce896309a2 0x7cc39a87bf137a 0x4448e841f38126))))) (q (q (q (q (w 0x1f92163ced113ba 0x129a0f9c7eb03e6 0x129e3698199091a 0x4ac6a092350839) (w 0x1f6a334c51122ca 0x129c334891590ca 0x15a439a851121a2 0x1234881466983e6)) (q (w 0x43c36985771e46 0x1b4c1a7910b0f7e 0x15a44b887db0fba 0x1cd6334809303e6) (w 0x2bac7a6491f99de 0x191a163ced1058e 0x3b3416388111606 0x1f147ce886920aa))) (q (q (w 0x3b341634647855a 0x1f7c4349055125f 0x1b4c791848d0f7e 0x1cd4156891f0c8e) (w 0x7cc2bb80930cd2 0x7ce7e287e30fd6 0x4b7401b82ff0781 0x2f5c54a81a51fba)) (q (w 0x470c72e81d10b3e 0xde13d87e90fce 0xb9c710832d1515 0x32ac4e642ff83a2) (w 0x15f42c0843f0c8f 0x19a627586af23ce 0x1f6c39ac7fd0fd1 0x12b248fc669010e)))) (q (q (q (w 0x188400989319d1e 0x9ec4c791c31cba 0x24c0f9891e9287 0x3f4970825a923f) (w 0x2dc05384950122 0x15bc42c83fd0156 0x7cc3348179123e 0x247e07587dc87fb)) (q (w 0x6724a4c3fd03e6 0x265e3ed82b91946 0x13ac0f98093000e 0x25243ee899f8f7e) (w 0x1cd6049873507fa 0x2644268864d2489 0x1efc003899703a2 0x1f743f484eb0af6))) (q (q (w 0xff439a854d123e 0x2aba1fec09303e6 0x11dc4c884d50ca2 0x252604387da8e6b) (w 0x15ec22486090c8d 0x1cd24cbcd251ece 0x11a623484d10966 0x1cd627586af132e)) (q (w 0x2ff22ebc5d71321 0x247a4cbcbcd1406 0x1cd604981f30e6a 0x267c3e28f870ffd) (w 0x19a439a84eb1522 0x267e04981f307fa 0x191a39ac7350f7d 0x13ac8c489850886)))))) (q (q (q (q (q (w 0xfec7d3841c8887 0x7d4136807b009a 0x18ec31e81450cb2 0x22746ca85e90c36) (w 0x1eac22187df079a 0x15ec2d180930d5e 0xff44cf82db02f2 0x1cd4003866902fa)) (q (w 0x11a40f9809309d6 0xc5c498407b8126 0x51613d8afd1f56 0xfee76e83171285) (w 0xb5a0a2c1452385 0x1f921fec1071526 0x325c362407b80f6 0x110e34382bb175e))) (q (q (w 0x9ec1b58b8d1edd 0x96a234cb7f175a 0x2e9416b40998132 0x14c45bc82bb080a) (w 0x5dc0b7853f0b16 0x1a8418486cc84b7 0x5bc78e85310c76 0x28400485690a72)) (q (w 0x1a7c4f9841c8613 0x2b3c36645318d0a 0x28418489990c7a 0x40483685690106) (w 0x40628892350a62 0x14c64fb84610839 0x7cc03d820d0fb5 0xbfc1d791128a73)))) (q (q (q (w 0x1d1408785691efa 0xd8473f458b8ad2 0x1f7413d83fb028a 0x14e407587e90fbe) (w 0x38ac00780110126 0x15a428881f301fa 0x1f9a008c07b20da 0x4043d58ab514d6)) (q (w 0x3ac00887dd0fbe 0x3f4715800f0126 0x41b42b4851103e6 0x437c887401180f6) (w 0x21bc01783af1a06 0xdc0e8839f0382 0x14c41f184eb0fd2 0x3124045810f0fba))) (q (q (w 0x38ac00780111a02 0x4dc2b4809301fa 0x144429c906d01d6 0x1ec0c681f300f6) (w 0x15a46a08c1e8023 0x18ec1e98ad4805f 0xd2c06a40378ad2 0x143c680853081ab)) (q (w 0xdac1f28afc8203 0x1f6c04387e90fbe 0x24c0f986af04f6 0x1f6c09a87dc828b) (w 0x4d603d81f3028a 0x1a412d80a10f55 0x2bf409f831300aa 0x21c7128b89194a))))) (q (q (q (q (w 0x43c3ee87db1822 0x1234680802f0da6 0x7cc3df81350a1e 0x4403d85690126) (w 0x77c44387de805f 0x4d60f9802f0fb6 0x3c00f802105a9 0x164c21784050082)) (q (w 0x299c2638491083a 0x321c4fb846122c2 0xbc09a850f079a 0x8603d856903e6) (w 0x29ac3508ae70f51 0xcb43e786c906f2 0x1f443e38adf1dca 0xbe36980930ad2))) (q (q (w 0x35ca09ac0110f7d 0x24c010827b00de 0x1ff44144145826a 0x24c0108569028a) (w 0x27720a2c7dd00f6 0x1f7c0e88adf169e 0x4ad401786d30fd2 0x8400881f3028a)) (q (w 0x1fa2017c07b0126 0x84017850f0b16 0x82a017c09300f6 0x186c0cf8d2509a6) (w 0x1a3425786cd05a2 0x17920a2c27b0d0a 0xb4435e819f15c6 0x51613d868d028a)))) (q (q (q (w 0xdc78e92ab0bb5 0x51455040378ad2 0x329409e83d9021e 0x1bc2b48a6105b2) (w 0x51613d8e99033e 0x5141898af31db9 0x840f9806f13ba 0x24c13d802f00f6)) (q (w 0x43c1888aa0828b 0xb64652813d07b2 0x3b7431e8ee084b7 0x67c12d83131332) (w 0x1f7c0378e99028a 0x1ec2b481f304f6 0x51609a8093005e 0x1f7212dc2bb12d9))) (q (q (w 0x29ac4724145828a 0xc22188c27d14de 0x23d2083c00b020e 0x43c4f882e30712) (w 0x17e41968107006e 0x1b4c3e383110f52 0x180c4904309a56a 0x29ac4ee8b990cb2)) (q (w 0xda13ec27d08f6 0x9f43d581072242 0x1f7c95a86d300de 0x51436980d50612) (w 0x24c01080110ad2 0x4040f9807b005e 0x86017807b0ad2 0x5e40c8891d0281))))))) (q (q (q (q (q (q (w 0x1ec00880210f7e 0x3b3c1a340118126 0x2bf41b583171c5a 0x99c7ce81790d5e) (w 0x1ec09a80210322 0x11a440d402f8126 0x143c2c5802102f2 0x24c03d81350022)) (q (w 0x25d4282402f805e 0x15a409a802f079a 0x44287802102f2 0x1ec010819300f6) (w 0x22f417f40118fd6 0x841d7833c8043 0x111471340219ed6 0x2cc41b1898f162a))) (q (q (w 0x44ca017c1d113ba 0x111469240118022 0xde037846707e6 0x2e2008c0110fc1) (w 0xafc2cb8ae71402 0x1ee0ca8f370d0e 0x11dc66291a51e9d 0x168496186de81ab)) (q (w 0x6841ca875b0dd2 0x270c4ee820704e6 0xee41db806f01aa 0x3b7c32b8dbe81ab) (w 0x2e8c1db80d50c12 0x11dc03789851daa 0x3d9c2128e3881ab 0x257c23b90a918de)))) (q (q (q (w 0x39746f080131c26 0x9ec0e88a452386 0x60423e80ae8203 0x39740808de10026) (w 0x9ec0e88a452386 0x4060bf928e815f 0xb9c17282b31691 0x3c048938208820f)) (q (w 0x3c242af413585be 0x7ce0318dce828b 0xf0c1b0806f15f5 0x39dc6e08f09028a) (w 0x9ec0e881cf1db6 0x3dbc3c08767065e 0x8242c786ea828b 0x7cc7b781451bc2))) (q (q (w 0x4640f989f104f6 0x4714043836a828b 0xb9c68a820884cf 0x68478689a085ff) (w 0x2dc71b87de8613 0xfac931433d82f2 0x8245e68bfd0026 0x10fc12589cd040a)) (q (w 0x16048f3857d068e 0x1abc3a787db010e 0x13ac04980110c96 0xf963f2913312e2) (w 0x31447ae896706f1 0xcfc6e98f0287f7 0x1b447ab44259d9a 0x1f0a222c81b0fa2))))) (q (q (q (q (w 0x28fa230c7ff01d6 0x443688b2b18da 0x12360958f7288d3 0x24d4105824b20c9) (w 0x494c4c844d38346 0x192c21284d30a63 0x1cb43a9877f0022 0x1abc1f283410eaa)) (q (w 0x11a43ee44258126 0x109429cc7db09a7 0x26721f2c7e507ca 0xc6c3fd8f8b0bb2) (w 0x267489586ac884b 0x15f428e85808abf 0x1e4c2af836123ce 0xccc1978f7b0e7a))) (q (q (w 0x1476008864b07ca 0x167c54a8b6915b1 0x162e0e88af917ae 0x160421f8cab1189) (w 0xcbc4cd83610afa 0xf9428e873f0666 0x22e40378c22887f 0x8248c08f510066)) (q (w 0x3b348c08edb135a 0x12c40d6451d9ea2 0x266c17c8ffd040a 0x165e78684d48963) (w 0x1a5c2d6809f1691 0x1aac4ce86ad0cf2 0x17665d889908b43 0x12c42d08ffd040a)))) (q (q (q (w 0x1602258c5970a3a 0xfae1f5806d0306 0x192c35784eb0961 0x10fc1f280930022) (w 0xb421f2c7e52266 0xd1c1258205033e 0x1aac189831b062e 0x1a4434380930d5e)) (q (w 0xcb436785690d92 0x10fe899801107ca 0xd02258ce7d0f89 0x1aa430687930ea2) (w 0x29421a0c41f0c96 0x4b7c53a851da472 0x184c34188090ffe 0x4436784b08b43))) (q (q (w 0x206496f88108963 0x16dc258806f24fe 0x814104819f0b42 0xc4c17c833f0496) (w 0x1a1434186af0682 0x1b2434f841d0d22 0x1b3c2b48aab080e 0x4432587e3065a)) (q (w 0x24c1f2843f1f8a 0x202c54b881a8683 0xcfc1258935140a 0xd04355831305f2) (w 0x1a4430d80930d5e 0x15a436586310d92 0x443f1832d0d9e 0xcfe1f2843f1f8a)))))) (q (q (q (q (q (w 0x107c3258c3f0d4d 0xd0457c87e88683 0x18c4348869f083a 0x15a436586c90c36) (w 0x24c00884070d9e 0xcb419783330fc6 0x19140de82d08683 0x147221fc81b1032)) (q (w 0x184c69a8a15037a 0x10fc14c83748a3b 0x1a1c04986ab0626 0x1b2436586310d22) (w 0x3f143f185691556 0x206a21fc0110d9e 0x186c0498af91cfa 0x1a7c20e86cb0c62))) (q (q (w 0x3f143f185690d92 0x10fc00884070d9e 0x3f1419f8341087f 0x2aaa19fc32d07ca) (w 0x25221a0c6cf0ad2 0xf961b583670636 0xf9c2e845a1867e 0x135433b867b12f2)) (q (w 0x2b8449a820909a2 0xf9e8c083091d9a 0x1fa22d0c5a10fb9 0x445b7809307ce) (w 0x11a623487da87cf 0xf9e2d087e507ce 0x2b840d190c524c1 0x3b344b184d51322)))) (q (q (q (w 0x4432587e90612 0x1534049857b2302 0x15342be817907f6 0x1f9423480110da2) (w 0x29a2184c3e70b42 0x1a443538605036e 0x1fa43188baf16ae 0x165c4f8810f0ffa)) (q (w 0xc6c1ae82db0022 0xc2419f809306ce 0xebc0878da087cf 0x263c58a82e70c36) (w 0x16a44c8446983a2 0xcf41868c4d08ca 0x27c40b7810f02b6 0x165c2bd80fd014e))) (q (q (w 0xd9c18d831302f2 0x107c1b580ab016e 0x15b420e87e5016f 0x192c1f3854d0ade) (w 0xc24049833f0022 0x3b348c08eda82b7 0x147463d416f9256 0x1a7c003841d25be)) (q (w 0x1b243e886370d06 0x2f3c46780eb0d96 0x44049881b0da2 0xf9e49f84d4867b) (w 0x1a443538605036e 0x18c45b78baf16ae 0x27c4087816f067a 0x4423487e50b2e))))) (q (q (q (q (w 0x56c04982db1f8a 0x5ba234c33f0612 0xfa45c0451d9ea2 0x263c58a84410b8a) (w 0x11067e28e5d03a2 0x1fa43ee86d107f5 0x15f42bd81790882 0x4432586af0b2e)) (q (w 0x107c2a68093067e 0x1f942b6856f083a 0x56e184815b08d2 0xc263578b0d0fb9) (w 0xc2202ec05d1c85 0x56c1f2c33f07ca 0x39348a989ec87f7 0x1fa45ab8a690883))) (q (q (w 0x24c16d80110ffa 0x2dc20e4469821e 0x11a42a6856f0ada 0x44325859713e2) (w 0xfec19f809302b6 0x21f45c240b78fca 0x2d5c1f386d101d6 0x1ff43f486310882)) (q (w 0x43c04982db0022 0x2a642318cca87cf 0x1f742bd841d0696 0x1afc2b7856d0d86) (w 0x165c4f883e70a9a 0x56c19f80110a3a 0x1f9405b83fb0126 0xcf205bcfc50fc6)))) (q (q (q (w 0x56e0088bcf175e 0xcf62b486cf0931 0x1a844a388d905a1 0x122c31b86c50d0e) (w 0x2d8c19e830f083a 0xd9c0bc80870626 0xd7400886cf06d6 0xcfc05b91730ad2)) (q (w 0x15a463b430fa266 0x2a3c150881087cf 0x1b2c318881b0543 0x12c473e85690d9e) (w 0x1b3c19e840707ce 0x226a1f3c0110ad2 0x101c54781bb09ea 0x1a1436586310682))) (q (q (w 0x1b3c2b486c90d0e 0x3f143f183e70ffe 0x39f405b830f0022 0x1f8c2b486cf067a) (w 0x6ee00880b71f8a 0x1b3c2888e292541 0xa843e243418ad2 0xa862b486cf1036)) (q (w 0xd2c1a882991411 0x4436783410542 0x31441a88a088543 0x18e45c185e7251a) (w 0x15a436782a10c62 0x1f72150c0930022 0xf940dd43fb861e 0xd061a080108377)))))))) (q (q (q (q (q (q (q (w 0xd2c62883510bb9 0x1fa43188c5707f6 0x6ec16d8adf087e 0x2dc367830f0fc6) (w 0xcfc00880931f8a 0x6ee88887dc816f 0xc3e7aa8de3187d 0x74a19fc0eb0f9d)) (q (w 0x9bc35587910cea 0x457a0e9c31b1fde 0x479c2c091d708ca 0x1de43c9855f06ca) (w 0x1d3c39d86e90e7a 0x169413787e506a3 0x24c13c80110c96 0x1e4c29843e5816e))) (q (q (w 0x3b34008864b0dd2 0x10fe6e985ce87f7 0x2eda122c249048a 0x9143dc881b031e) (w 0xfec13889bd0626 0x24c05b826d0022 0x169429c82458612 0x475a184c7e507ca)) (q (w 0x313457f87791292 0xd443a787fb0e7e 0x1f941f2c26f04f2 0x2dc008864b0126) (w 0x24c8a1824487f7 0x1c2698460848b 0x3f14049824508d3 0x91618483fb0fca)))) (q (q (q (w 0x5bc12384251691 0x1fa20b7cf511d9a 0xd4439f8c4d0b16 0x192c05b827904de) (w 0xc2635780930022 0x19e433f82b3061d 0x2d245a58b5c861f 0x7446e4830f05c2)) (q (w 0x2da496e8958861f 0x1cfc2cf80070b16 0x7446e4830f0b4a 0x1abc0b783090fd2) (w 0x24c05b80110c96 0x91612287e51f8a 0xc2613c826f06a1 0xc3e34f91c10839))) (q (q (w 0x15ec20e84630501 0x360a140c54d0ada 0x2534187841d0c22 0x444481e8baf0d3e) (w 0x179c8dd82810fb6 0x2dc13682450c62 0x6ec220430f8022 0x2dc1f287e3061e)) (q (w 0x179c7e2864b0126 0x1f9a0ddc011048a 0x11a40dd80932286 0x192c04983e50376) (w 0x6ee7e280b70022 0x31348eb83651335 0x1d3c39d873f0ef2 0xc3e13c826f0612))))) (q (q (q (q (w 0xa04302852d02b5 0x46ec2209105036e 0x18c42e1826d0bce 0xc3c3f182db048a) (w 0x2dc0dd86af02de 0x3f14008864b0126 0xa0619f881882b7 0x371c170824716e5)) (q (w 0x267480c81fd0cfe 0x7f61c3889712b2 0xf34289868904d1 0x20442f68d1b1722) (w 0x1a3a134c6310f8a 0x3ac3e38bd90bda 0x1c14081fd04d2 0x5bc18787e302b6))) (q (q (w 0x192c04986af0376 0x3f1412280b70022 0x80c21e415b8fca 0xe1c44b8ec122ba) (w 0x1cda0b7c73f04de 0x128474341bba46e 0x18c462b85dc83fb 0x2002122c2290d9e)) (q (w 0x4440581d3151e 0x9a6049815b016e 0x218c140cf1d0d81 0x2dc13680930f62) (w 0x56c2b480110d9e 0x74c14087b8861f 0x1b3c1368863061e 0x15a405b82790022)))) (q (q (q (w 0x147c547809302b6 0x74e0ad801104d2 0x1b0482085470c31 0x15a436787ad0946) (w 0x29459887a884d3 0x74106832b0482 0x147c30885690f2e 0x1b3c13c81d304d2)) (q (w 0x56c00880b704da 0x9e4187401d8126 0x740e9c0b70126 0x147c36786111942) (w 0x56c049827904d2 0x1f9c00880b704da 0x24c0b780b6803b 0x5bc54781d282df))) (q (q (w 0x4413682690a3e 0x56c05b809304f2 0x5bc3ef401d803a 0x2dc1368b7b0fce) (w 0x440ad86390bce 0x843dc401d803a 0x443678db10a22 0x30ca010c5690126)) (q (w 0x74456f832d06be 0x1fa20b7c5690fa2 0x44367816f005e 0x24c13c801d0042) (w 0x2a3c3ef815b016e 0x712010c15b0022 0x1aa418982d115a2 0x125c3378605186a)))))) (q (q (q (q (q (w 0x97c2f283d3083a 0x1a0c3438691129a 0x331c12286cb0bce 0x84318863918ae) (w 0x24c00886cf04da 0xb6c0ad8569016e 0xf9a00ed133003a 0x2cac3ee40218542)) (q (w 0x1f8c01085690fb6 0x440ad801d1f8a 0x2b7c196833c8043 0x1b3c7ce87e916c6) (w 0x1f8c04980210ad2 0x56c7e28011003a 0xd3c1228bce8043 0x1b3c2b486310d96))) (q (q (w 0x1efc5fa896e805f 0x21f404985b7149e 0x20442b486cf0c62 0x9b45bd802f127e) (w 0x1f8c31c85e7016e 0x74008815b1f8a 0x1f141d7896e82df 0x253412f83410bca)) (q (w 0x204449f816f048a 0x1b2c2f38683005e 0x18c431c8b7b198e 0x24c36780b704da) (w 0x4400e87e30ad2 0x1f84010815b1f8a 0x861378a72803b 0x40b2017c17f1b5a)))) (q (q (q (w 0x4d484887470aa6 0xc5c1998f6f0e6e 0x9e44e88ce708ea 0x43c8e640938302) (w 0x7425f8c370a02 0x11645d28d7e816f 0x216420e91fd19da 0x2344867842f0956)) (q (w 0x47dc36e891514ae 0x4d600e850d097e 0x1b7492892bd0839 0x742868135228e) (w 0x30949158cb6826b 0x5fc18a9241055a 0x255c5e1415b90d2 0x1d0a0b7c3af07d2))) (q (q (w 0x21400741d380d6 0x4d43df408580f2 0x3dbc00286ea826b 0x1b2c30d8e1706be) (w 0x15345138fab065a 0x4d2106c17f18b6 0x1f943ef87eb159a 0x35d427041358fba)) (q (w 0x10741cb850b097e 0x4d48a386dd24a2 0x38bc3df4135803a 0x3222122c01d0483) (w 0x24443e3425f8a1a 0x91409a42698fa6 0x321407f81548503 0x74631850d0256))))) (q (q (q (q (w 0xa042a682690543 0x4d415087cd026a 0x13ac18d8ec284d3 0x268a140c7df02fe) (w 0xae40978c951632 0x4d436e801d0502 0x1534872428184d2 0xa04150c7eb02fe)) (q (w 0x9a63ee87e504d2 0x2df4140ccb11711 0xc3e00e91470a16 0x139c2818e79114d) (w 0x142c25f812b012a 0xcfe055857c867b 0xc3c2a687dd067a 0x1f9400e813504d2))) (q (q (w 0x231419787da826b 0x281c3ef82472372 0x9a618d894f06d2 0x10ec13489c91ad9) (w 0x461409283dd001e 0x47f42808ced1d5e 0xc3e00e84bf0a1a 0x30540ac433d86f6)) (q (w 0x12ac5f0800f02d6 0x143446890cf19da 0x7419e87bf097e 0x74a19ec7dd0fca) (w 0x306c89a8015000a 0x2ea44d2400588ca 0xa0c75c8edf0b5a 0x356c1238801068e)))) (q (q (q (w 0x1abc677817f129e 0xcf409a87e50c96 0x3a6c026850683a7 0x1e0c2fa821c8507) (w 0x1e44e690c2843b 0x2e4c20e821d0a4a 0x17d467f92cb0742 0x4b143ef86af0f06)) (q (w 0x5bc7424341803a 0x167c2b0874f0b02 0x5be0bf801d0d5e 0x150420c82830681) (w 0xe8425f84eb083a 0xd063c1801d0bea 0x141c02680410439 0x5a4461435187aa))) (q (q (w 0x8a446380cf01a6 0x7e492a8261091e 0x154035821d0f56 0x2e4c1a083510282) (w 0x5bc3f387832596 0x12fc3ef91b9258a 0x5fc00e81370c96 0x74c19e81350fd2)) (q (w 0x2aa440440cf8fca 0x45f48368a9b001e 0x12fc707880d0f86 0x7418d88690a12) (w 0x20620b4c01d0482 0x13941bf83a72412 0x1ffc441832d0d9a 0x318c8368a9b001e))))))) (q (q (q (q (q (q (w 0x5a440e881b0f8a 0x11648c7810f1c1e 0x447c28484bf1a7a 0xc4c1084169803a) (w 0x3c83690cb0fa6 0x2c644ea8783074e 0x5be25f85091c1e 0x1f1a0e9d2091d09)) (q (w 0x5bc00783ed20da 0x1abc0e987e7074e 0x2c643a789d506fe 0x7425f85091c1e) (w 0x12fc69e843b0fd2 0x286a0b7c01d0a12 0x20620e9cb890572 0x264c836800f1a72))) (q (q (w 0xdfc0b7881d0f8a 0xebc0b48b1913aa 0x4d42848e0f223e 0x13620b4c01d097e) (w 0x143470f816f8112 0x165426c800e83f3 0x7425f81f88423 0x48f20b4c1690f7e)) (q (w 0x7e62168a0103c2 0x26bc5c4810909c9 0x1b341bf868705de 0x8761d78459131a) (w 0xa44143834b22a9 0x3a6c0228d6e867b 0x1046b7434187ba 0xa0e1a085070506)))) (q (q (q (w 0xa7470b809d1251 0x11c0208d6f04da 0x12fc1ea8507009a 0x1b4c1834047803a) (w 0x136c568819c809b 0xc6c7fe409d8572 0x1f6c44189ad10d2 0x4d48c7810f0d5e)) (q (w 0x45f43db4307803a 0x3f942a292051382 0x43c28487dd0636 0xc1c5c487eb0fbe) (w 0x447c227918f02d2 0x7428484bf1a7a 0x7409a87a3026a 0xd465a582ca860f))) (q (q (w 0xdee4d6824b055a 0xebc1f981391289 0x7425f810f0a0e 0xdec44143a188ee) (w 0x5a41ae86af0742 0x1fac3ed87e5060e 0x2dc586437b8fbe 0xdec28486d3186e)) (q (w 0xdee183801d0d5e 0x1eac59c808503f1 0x1f9423b8cf3165a 0x13d419e8937021e) (w 0x313c1a78169026e 0x46f20fcc30706f6 0x1eac14e80850142 0x141c007810f19e6))))) (q (q (q (q (w 0x7425f821d0f82 0xc1c627834f02d2 0xbba042c1f906f6 0x2143f241f985d2) (w 0x4b41ef87df0fd6 0xdec1a78c4f03f2 0xc1c0b48137003a 0x1e0c46087e6810b)) (q (w 0x233416a8313033e 0x462a0fcc0f9057a 0x12fc19e83410506 0xc945b0421d803a) (w 0x141c16c8bf308b2 0x3c098810d036a 0x12fc0fc821d008e 0x2140268169026e))) (q (q (w 0x1343f2801d060e 0x1fac00e8307010a 0x1f7c1838085013a 0x4c446d841c808f) (w 0x451c285851b11f6 0x142c6768b7d003a 0x744548135097e 0x451c5be8281008e)) (q (w 0x11e00e80470a16 0x2eba026c17d2091 0x2634196837f09ca 0x1fac00e87db1106) (w 0x33bc40340858fbe 0x40c0878085102e 0x47f48688501075e 0x11c5bb84bf0a1a)))) (q (q (q (w 0xabc1a34085803a 0x356c18d8dad04ea 0x1efc357880d0ffe 0x26a4106409d810a) (w 0x21da0b4c2a502fe 0x836585892b0fe6 0x87636e81690fb9 0x46e419780051189)) (q (w 0x356c18d8247140e 0x87440e8a7b02fe 0x204210ec01d097e 0x27410e828199de) (w 0x11c00e8b770f7e 0x4342042c7e5010a 0x11c00e850d02de 0x421442f409d810a))) (q (q (w 0x2fc1f9416f8bd6 0x11247a3874118b6 0x194c97e90530e66 0x11dc3038bed1dbe) (w 0xcb40e48f5a817f 0x141c0878883135a 0x7425f863b07a6 0x19641238350843b)) (q (w 0xd7435786cd0c36 0x8341968477055a 0x740b787e68507 0x2fc34f8683008e) (w 0x8741ae86af0506 0x2ddc3ef80470b86 0x1efc3f58047003a 0x1f9404e80850fb6)))))) (q (q (q (q (q (w 0x27667787c4810b 0x150c61d84270b21 0xcb448a86d31872 0x14244f987db1106) (w 0x463c0878047097e 0x904042c01d010a 0xf6446f40bf803a 0x7a45c4850705ea)) (q (w 0x6e451787e682df 0xcb45d7816f0d22 0x11c25f8d5b0636 0x1f74042801d017e) (w 0x2e5205fc7e50fd6 0x86400f80231aea 0x18f449982910362 0x5bc91e868b0c76))) (q (q (w 0x12fc05f834f148e 0x74042804703d2 0x1fac18d85c0803f 0x2e243a587dd0372) (w 0x11c042801f231e 0x6d46a7401f803a 0x110c3df850d21a2 0x7c36e801d008e)) (q (w 0x1faa011c01f071a 0x1f943ef8085959a 0x74011804716ee 0xf6498040238fba) (w 0x6bc1698d5903d6 0x4ad49628d751972 0x2d8205fc4bf1796 0x2fc0d7834d0c76)))) (q (q (q (w 0x745e592b5258a 0x8e011801f008e 0x38fc007810d03a5 0x2fe0f4812f242a) (w 0x142470789f317a1 0x7c05f8023097e 0x1f7200fc01d008e 0x236c5bc4023819e)) (q (w 0x142c65888fb114e 0x142c27f8047a28e 0x7425f8023017f 0x1eac59689b88047) (w 0xa7c8f987bf2166 0x2942067c3af0da2 0x107430980ad1d56 0x1b24365869f0c6e))) (q (q (w 0x141c0878883065a 0xca43ed87df019e 0x2f3c368801d097e 0x8c3f280bf003e) (w 0x177a067c01d097e 0x26b419681c91716 0x1434280810f05c6 0x5be156801d097e)) (q (w 0xdb413483330009 0x1f7c0bf831b1ab6 0x1f6c0b787bf0fba 0x17bc318864b097e) (w 0x745bb801f09fa 0x26b2067c0cf0fca 0x12fc05f41d395d6 0x2f3c0d78bca83d7))))) (q (q (q (q (w 0x74067801f0046 0x338c8f0841c8047 0x12fc28690cf19ca 0x2e2c299894c84d3) (w 0x2eba141c631175e 0x42b419582d70d0e 0x9a43df42e9835e 0x3b45ed4307803a)) (q (w 0x90c1ec822f2596 0x2c2c0878dc50a0e 0xa0c196813b06d6 0x7c27e864b097e) (w 0x1ac174801d258a 0x26a40a092c500ca 0xc1c3ee87df0156 0x2ddc13484fd0fb6))) (q (q (w 0x7400f80cf0046 0x27604e87c28047 0x144e68bf11349 0x7425f86af09d6) (w 0xda4123801f0c96 0x46e418d8a0706da 0x1f7c00e8e2f0f7e 0x8c00e8e2f0156)) (q (w 0x33e2d48ede800b 0x2f3c1a7832906e9 0x143ee829f0da2 0x2fc3f28023003e) (w 0x2e22002c01d097e 0x2c6432e82d5036a 0x14595812f0572 0x1600f801d0046)))) (q (q (q (w 0x2b0a011c5ef0c71 0x14240118d3d0a8a 0x12fc00f80051152 0x1b7405b4005803a) (w 0x7e00e850d0fb6 0x4940078aa709b1 0x12fc2868ced0a02 0x47f4023801d003e)) (q (w 0x5fc57e401f803a 0x8e40687ff0636 0x214441481691035 0x1404e80230c8a) (w 0x201c32288448047 0x1400f86dd0046 0x2761d791228047 0x1f0c05bc98500de))) (q (q (w 0x5a625f880d1002 0x11dc97f8b4b0f29 0x1f443e38e5b0d8e 0xe843ef42698fa6) (w 0x20a2141c0051b76 0x7425f8283016e 0x3b346144283800a 0x1bc10481111b92)) (q (w 0x214441581d11b76 0xab413490550506 0x1400e86af02d2 0x7c01187e506ba) (w 0x7e00e84bf017e 0x8e406919d1011 0x209c70b82011305 0x5bc30d87eb233a))))))))) (q (q (q (q (q (q (q (q (w 0x47f41d78023135a 0x180c25f8501021e 0x143486881031a56 0x7400f8b77000a) (w 0x210c8ce88468047 0x43440818d2b0046 0x7c002801d0a1a 0x7425f80b70f7e)) (q (w 0x745bb87df000a 0x7e3f287eb003e 0x2da011c09d1309 0x7c12287df097e) (w 0x2fc3f58005003a 0x7e3f2801d097e 0x206a04ec75b1c79 0x1a7c47c40b7861e))) (q (q (w 0xcb405b821d175e 0x143ed88e11106 0x4940078103021e 0x143425f8ced0a02) (w 0x34d443640b7803a 0x49f447c416987ba 0xa640b4863119ca 0x34ac05b86d1179e)) (q (w 0x33b4092800f0206 0x12fc28691fd0a02 0x2de00f8005003a 0x2dbc2208bdf0f9d) (w 0x1f1436886450fa2 0x1405b87c319de 0x435400240b7803e 0xa0440041698fba)))) (q (q (q (w 0x19143f4416f82d2 0x87636880050fb6 0x2dbc22090a10fb5 0x2dc0b78005043a) (w 0x7425f80bf003e 0x38bc0b487be816f 0x5be3ef801d016e 0x1524056899502e9)) (q (w 0x1bc11581650652 0x13d43ef801d0f7e 0x1b2c34f8637083a 0x2f3c1a78f5f16de) (w 0x7c002816f0da2 0x2fc05b801d1c5e 0x7e3f2801d097e 0x2cc2056cb310009))) (q (q (w 0x26343f540b7810e 0x47f452b83af06fe 0x1f7c00f87bf003a 0x7425f8022817f) (w 0x2fc3f5800500de 0x118c8f640238fbe 0x3c1f687ad1966 0xebc1bf8989024a)) (q (w 0x47f452b850119da 0x12fc3e184610a1a 0x1fa41e98d74817f 0x14041d7810f1efa) (w 0x12fc28691fd11a2 0x1efc002801f003a 0x2fe00f801d017e 0x2b40be80a50f55))))) (q (q (q (q (w 0xc940de861114a2 0x2fc0038169179e 0x8c00f800509d6 0x7ac12080238fbe) (w 0x2dc00240ad803a 0x41ec0ce40bf8fba 0x13ac0568007017e 0x7ac01182b9000a)) (q (w 0x7ac3ef801f003a 0x1ffa00fc7e5003a 0x203418d86cf0eae 0x34ac404919d164e) (w 0x1f0c836800f0206 0x8e28484bf1c1e 0x3dec0d081ff0139 0x1f742668cbd238e))) (q (q (w 0x220c4d6911f075e 0x748c7810f0046 0x4c204ec005003e 0x10742538ce301ca) (w 0x25fc9458ccd16de 0x220c196809d0da6 0x12fc70788a90046 0x7c8c7810f0a12)) (q (w 0x147688005003a 0x7400f918f021e 0x1f7c00f801d0f46 0x91400e801f1152) (w 0x5e423191768047 0x8c037813f1732 0x463c0878509000a 0x7c00e911f075e)))) (q (q (q (w 0x7400f88a90fbe 0x4ac511825e800b 0x8e8428b94803f 0x14346ab83a31201) (w 0x15b400e850d188e 0x24543df80050ade 0x153463e87ea813b 0x15a43f280ad800a)) (q (w 0x2b2c05d40bf800a 0x1f9205dc03f01a2 0x2ea072c0050ad2 0x1b4414f8b2d014e) (w 0x27462087ab0936 0x153448a80bf01ca 0x142b7856d083a 0x343c90a924a813b))) (q (q (w 0x4d4286812b03d2 0x15a400e84bf0f7e 0x78490a40bb800a 0x29c42d83051402) (w 0xd3c00f87be817f 0x2741f1801d0176 0xf8c15087dc803f 0x485205dc005003e)) (q (w 0x63c068830513b6 0x1eec231829d014e 0x35d490c8c410afe 0x15b420e854d18b6) (w 0x313c00e80050ade 0x35d490c80be81cb 0x3940bc817d0f56 0x7405d8c4f069e)))))) (q (q (q (q (q (w 0x142b7856d083a 0x15a43f2801f013a 0x14348f1401f800a 0x10742a484bf0f7e) (w 0x74002856f0ada 0x2fe19f87dc8177 0x142a681370ad2 0x142b487e50176)) (q (w 0x1b4429d837481cb 0x7c072834f053e 0x433c671401f813a 0x1efc04ec4bf0a1a) (w 0x15bc2b6841d003e 0x2fa072c01d000a 0x7c04e85690a9a 0x142b7856d083a))) (q (q (w 0x142b487e5003a 0x4b146ba8cfc817f 0x5e40be81f90f56 0x153407287eb18b6) (w 0x142b7856d083a 0x254a072c01f003a 0x2fc0728a1d2552 0x142b487e5003e)) (q (w 0x2645f59228803f 0x117c0538549007e 0x2c4c3d5849b0546 0x2cc409b841d02f2) (w 0x7405680bb1882 0x142b6856f0a9a 0x15a43f2801f07c6 0x254249401f800a)))) (q (q (q (w 0x7c3ef403f8646 0x43c02385028133 0x142c05d84bf0276 0x2e7a04cc01d0132) (w 0x11c48492d3092a 0x1eac28583970a92 0x15b420e817d0fbe 0x7405d80990ade)) (q (w 0x15a43f2801f000a 0x7e3f68005800a 0x1a2c283845d0bc9 0x4ac0f48e5911e6) (w 0x100453b404787a6 0x31346f9409995d2 0x1fba053c5510aae 0x143f69211189a))) (q (q (w 0x13546268b5e815b 0x2b43ef40bba302 0x21ec06c8876815b 0xcd434d83150602) (w 0xab468e893b0072 0x2b605687e0817f 0x2e9c19c861d0419 0x1ad482d86ba81b3)) (q (w 0x11dc97a8c7c81cb 0x24e490887eb0d26 0x7c3ef81319d9a 0x349486491c4826b) (w 0x5a638d841482cb 0x5be0878ed10f7d 0x1761f6805d07e5 0x484402e83af018d))))) (q (q (q (q (w 0x29a02ec5510a9a 0x4d4325805d08da 0x46043ed812b003e 0x2b43c28429015a) (w 0x17600f81350c96 0x15340b78ead0a01 0x17429187850852 0x192c0568577003e)) (q (w 0x7a02ec7df026a 0xec4d640a78262 0x10a4960830b23a2 0x1e148c08f51110a) (w 0x29c325801f212a 0x1763ef805d015a 0x29e31282731c2d 0x482063c12b0f7d))) (q (q (w 0x92437d41318036 0x5be2f585ba826b 0x327a0bac0951fc1 0x9dc32c419d832e) (w 0x203c5ef884e83d7 0x87600c839483f3 0x284190903f02e1 0x424005818f20e2)) (q (w 0x42610e82cc8017 0x5c62b18567256d 0xf4c0078d630865 0x1f5c26e92150bbe) (w 0x47ea0c7c5a303d2 0x17ac0c7421d8712 0x9061d9855c831f 0x91650f829113d5)))) (q (q (q (w 0x8c2124c6d52395 0x497a118c5110daa 0x97e19d824d198a 0x16a2134c3190e6d) (w 0x135435384b30702 0x4154930428189a2 0x134426a86a70cfe 0x2e946a1428392ba)) (q (w 0xc8c007808d0446 0xa661e68fd2811b 0x34aa079c0f30b29 0x38c10c41038206) (w 0x165415483d902aa 0x121c1e38bb481c7 0xc647ef42a18a26 0x283c2438c028553))) (q (q (w 0x822174c5ed082e 0x2c2a180c1cd0b1a 0x5c2088c1111ffe 0x337a182c5672436) (w 0x2cca183c00f0252 0xc3e2a88be515e2 0xc9610d91490445 0x177c114863f0c1d)) (q (w 0x168c2f581e91f8e 0xcae0c390a48453 0x156443089731f81 0x4641569000867b) (w 0xb043d381c6867f 0x168c0b74341948e 0x177a1a6c60502df 0xd462d181e90bd6))))))) (q (q (q (q (q (q (w 0x326a1bdca171851 0x37421c0c6d520ce 0x187c49243898a8a 0xe5e32d86592572) (w 0xdda1d0c519216d 0x37fa122c6d7048a 0x17bc0f482f10b32 0xece78089f08747)) (q (w 0x409a1d4c6d30751 0x48c2ca43c78c76 0x241495886408247 0x145c0c6841b0056) (w 0x185a015c0ff231a 0xf5611185bb0522 0x207440d91671021 0x4a24154886887bb))) (q (q (w 0x11dc59985510aae 0x376a154ca5b1c46 0x4644a88aa32122 0xf7e2aa8dd5055a) (w 0x213a1f2c5890f55 0x1e521f3c82d0052 0x18dc7d243fb8bfe 0x4bdc0074417880e)) (q (w 0x153c2a98c2c8833 0x10967f8857a8837 0x3a82213c33b2019 0x364213434d869a) (w 0xb343f5820d054a 0xf471e40d9855a 0x257c57591f905ca 0x1fb2213c7370eba)))) (q (q (q (w 0x74a06cc7e501b2 0x10ac13481d39dd2 0x3fa44ff86930632 0x10b606c8429855a) (w 0x2d2c97e82471c2d 0x8362168855041a 0x21220e9c1d30e6d 0x36606c820d0852)) (q (w 0x83615692fd04bd 0x36643480d90f7d 0xcbc12fc9a903a5 0x49041b68369048e) (w 0x10be3f98ee8885b 0xcd449d88dd164a 0x3eac0e9443382fe 0xc5421988551352))) (q (q (w 0xc560bf9241085a 0xc5618a83d71091 0x2fc49d820d085d 0x1f343ea8477066a) (w 0x2fe06c83150fa6 0x3663f682a90fd5 0x181c64e82590211 0x296c94c81871dd6)) (q (w 0x1cdc3ae897d0d26 0x18745d3873b0e32 0x3a8c084c2ad24b6 0x2fc06c88471092) (w 0x8361878a5a81b3 0x1f4c3e682a90fa9 0x48205fc0bf01b2 0x155409e83f311a6))))) (q (q (q (q (w 0xb2c158887323f2 0x1cdc7e0870308ee 0x155c35a40d99bf2 0x262c94842598c46) (w 0xfca154c47701b2 0x4832187c05b11a6 0x1d944788e492492 0x1a4c18c82691f82)) (q (w 0x11dc15486250c46 0x22b49488fc0862b 0xaa418a8ecb0d26 0xaa605f87eb08ee) (w 0x44d2114c18f0451 0xaa218acc410a9a 0xfca154c7ed010a 0x362216c3bb00b6))) (q (q (w 0x341206cc4770cc6 0x198c06c8ecb1f82 0x2143f584770c3a 0x1f9405f82a90fda) (w 0x24bc43440858f7e 0x2fe3ed8085054a 0x31d202ec05d0fc1 0x154427740d9814e)) (q (w 0x1a4c7ed8c1701b2 0x1bc4c280bf05b6 0x1fac3f68085014e 0x2163f2808521aa) (w 0x29e4ee80390f29 0x2fe1398ed91f6d 0x61c01b831b0911 0x3f6c76687330e2a)))) (q (q (q (w 0x3660378693017e 0x42ca042c0850f7d 0x4ea154ccf309e6 0x10be042800506e2) (w 0x1f6c219c33f10d1 0x1abc217817f0fc6 0x1f8a217c085000a 0xca4107443d800a)) (q (w 0x216c91e85d5041f 0x291c1a2868b057e 0x1f743d581e9069e 0x10f40a182a90fd2) (w 0x2140028c5b0a9a 0x83a0a1c42f07c6 0xb0442d8133009e 0x288c0f4868b057e))) (q (q (w 0x1fa43d5834f148e 0x50c0bf817d0fba 0x1fac0428005085e 0x21a40888426809f) (w 0x11dc97f82a5055a 0x44406a88048223 0xb6c06a87e28223 0x2cc40bf8ecd0222)) (q (w 0x4426686af233a 0x1fac0278085000a 0x1cdc5a484c8809f 0x4e48d640d59d9a) (w 0x153c70086610476 0xedc23b8d6b07e6 0x21400287e30fd6 0x48477e404f809e)))))) (q (q (q (q (q (w 0x13c3f240858006 0xec42338b98809f 0x319c25b8c0e8223 0x17246568871235a) (w 0x4ce1db81191c8e 0x196a027c04f0f7d 0x38e476686091efe 0x1c5c0c1805704fe)) (q (w 0x15e23b82a50606 0x1d7411286a30fed 0x1dbc3a383972112 0x16e200ac3f3002a) (w 0x168c2f583511652 0x10ac76681d28287 0x83e34989a92482 0x3c3d585430015))) (q (q (w 0x477c90980d7083a 0x19408787051492 0x41240a0813b00b6 0x2e28484bf13e6) (w 0x2284231854d22ed 0x89634986252522 0x1fb4107800b0fd1 0x151459087aa8017)) (q (w 0x1b6418d890f0a12 0x61a005c00b0fba 0x74c38c8daf0f6a 0x10ac7668fe90e76) (w 0x9fe2bb87ed0d26 0x15344f283af223d 0x3f0438c8861030e 0x89476685770e76)))) (q (q (q (w 0x1424005827f02f2 0x3fa40e9400b8fda 0x2c18d8df0844b 0x3ccc340400b8fc6) (w 0xac483184b50356 0x50402d80650e0a 0x1f84349910d0276 0x83e027800b041e)) (q (w 0x130c3ee8229101d 0x213c03285eb1926 0x214c41b910d0282 0x13c00583e3041e) (w 0x4a44187830a841f 0x9fe349847b043a 0x18948da83f71141 0x61c38a81ed16aa))) (q (q (w 0x1f84349918904fe 0x13c2bb820f0016 0x119c0b442a987ae 0x1ed410e8bcd030e) (w 0x8a44078c931b5e 0x213c2f584c3103e 0x214c41b9189221a 0x15dc1f1820f0552)) (q (w 0x6ea005c04f0016 0xab482a81699d9a 0x3c740b887e68377 0x3b440878a4919be) (w 0x13c284919d097e 0x9fc06c41718016 0x36602785770fc2 0x3b347a882c710d1))))) (q (q (q (q (w 0x1c648e28186841f 0x40d210ec73b068e 0x2774662803908ce 0xf8c13e821d04e6) (w 0x20dc937820f1d9a 0x2cc40b880d910a6 0x2c037804f0aee 0x9ec18d80a68017)) (q (w 0x4f439d8719030e 0x1f8a053c06f1d9a 0x1a64120400b8016 0x187419a92031de2) (w 0x173422585ce81b3 0xb2c1b0887a82e3 0x3640b8867d0cea 0x3b1c072873b0f02))) (q (q (w 0x78417640d98c3a 0x198c1f48e3a81cb 0x3b0c18d81091f82 0x83e6828ecd0282) (w 0x1bfc042c0850355 0xb3438a87130e3e 0x11ec33e83bb030e 0x3f043318f031c76)) (q (w 0x4a643038d050212 0x426766820f0c3a 0x42410787a501b1 0x2c02785770fda) (w 0x29c0bd8fc081b3 0x1a4c05f8b311d9a 0x1fb40378d0524b2 0x2c027857701b2)))) (q (q (q (w 0x3c644af400b887a 0x36c3f640a78e56 0x3bcc4ee40d987c6 0x1c5c39b8f4d030e) (w 0x277412591728213 0x29c39b8f4d0212 0x394c783813d0226 0x38ec7e041099662)) (q (w 0x2a0bdcecd1a0a 0x8cc3ed40d981b2 0x2c73480d9009e 0x202c0b78808841f) (w 0x1ee4825881a843b 0x1ffc82587ac8453 0x32741bf81428483 0x50e3d7881908f6))) (q (q (w 0x18143db819f02dd 0xc6c7c5904b059e 0x9dc82941438286 0x279453786530762) (w 0x181c7c587af08f6 0x3b3411482410286 0x67c10e41439cd2 0x3e2c16786050c0e)) (q (w 0x2aca10ec7ff0636 0x14c26089330526 0x40f431d8e4b001a 0x17ac1a88deb18d6) (w 0x360f485a30372 0x1f9c3038f8b0fb9 0x50c3f4821d001a 0x13ac1f18e69041e)))))))) (q (q (q (q (q (w 0x36400886af0016 0x1bc7668108801b 0x13c2bb800b001a 0x14e11987ac801b) (w 0x2c00681330fb5 0xa74541804f0aee 0x36436980530336 0x279402785770266)) (q (w 0x2a74005800d076e 0x3b349438a7880a7 0x37745fe864d0ca2 0x4445cc846f10ae) (w 0xedc6e1805321f2 0x2c06c86af001a 0x2e3f5804f0aee 0x22b2006d0950375))) (q (q (w 0x13e7e088611562 0x28444628e3b1159 0xedc1de916d0b8e 0x2c3df40539d9a) (w 0x12cc1da8d668017 0x1924340887519ee 0x3b3413487030ee2 0xab434988691146)) (q (w 0x3d448869189212a 0x3b3427888fe81b3 0x42684a844d1146 0x4ce0be84790629) (w 0x50e41880ad105d 0x203a0cdc01f0fc5 0x14ba107c805000a 0x86c57a84dd0d16)))) (q (q (q (w 0x7a42f7829f0e1e 0x20f2114c7dd043b 0x1b82120c853000a 0x724735427783d2) (w 0x153434186871386 0x18ac2a88f3a84fb 0x1a4c8dc8b9b21ae 0x1db4209886684ff)) (q (w 0xc11242938ed6 0x89c3b886810526 0x1e6c434831904d2 0x1a4c21582ad03da) (w 0x896214888483db 0x7b611284cd03d9 0x50c4518fe90175 0x97a05dc3e303da))) (q (q (w 0x192c05d4143a482 0x1f8a05dc7db0016 0x2ec1eb87e90452 0x1bc00640bb8016) (w 0x822006c0bb0fb6 0x7b63498b551ee2 0xf5c112cecd009d 0x892114c06f03da)) (q (w 0x97e325806f03da 0x2c32582db0451 0x3e8a006c0bb001a 0x3b347f483791dd2) (w 0x3c8c8e540bb864e 0x8a62bb87dd0daa 0x10ac36a829f0175 0xf5c7ce87dd0d26))))) (q (q (q (q (w 0xe0205dc00b001a 0xa7636a8671195e 0x1f7205dc0bb0fb5 0x3400582a9a086) (w 0x892006c3d70176 0x2c0f6864b0376 0x361eb800d00de 0x3405dce690fb5)) (q (w 0x1fa42aa8a328377 0x8960dd800d0fca 0x177c2f18be31bf9 0x6ec1548224857f) (w 0x394c12f41bb8016 0xf5c005800d0376 0x207c0028814801b 0x444410e88408377))) (q (q (w 0x1ac09942258bde 0x4ce006819a80d7 0x356c19783330285 0x14424414382fe) (w 0xd1405d425f9072 0x1fa43ee87ed0bde 0x13ac006800b07c6 0x3b341a340bb8266)) (q (w 0x36b4167c247058f 0x1f9418d81431ab6 0x1fb205dc0bb001a 0xcb452e4143801a) (w 0xc2e3188e4712f6 0x1a0c96382951e55 0x7a41a885df1296 0x1b3c62b830b0fb6)))) (q (q (w 0x1fa42f781430c62 0x2ee099800b0176 0x1f9a0a1c1a31455 0x3b340a187dd1226) (w 0x1f940378b3102fa 0x13ac1f187e90fda 0x2ec325800d0266 0x9f47ae41438016)) (q (w 0x244c5868b6f0fce 0x18c436787db0fba 0x394c0a187e90fda 0x13ac006800b07c6) (w 0x364b881330176 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089175),(3,8412152194057900466201),(5,131951596478517),(6,684603223352713241),(8,17114726612),(10,153824745484334778713953667798286746558517),(13,56631425687559),(14,2089172),(15,1761406),(16,26296534892065487828811801),(17,69219120722232883017269396),(20,132506520821961),(21,68010194880095855645499537),(22,990910679572586548),(23,29319661151890547633627161),(27,4169319985165457760281),(31,72845750584600684364242984),(35,8523364149785433153576),(36,311995045780855014052382294057),(37,311995046039271561770748526633),(38,53331213099025),(39,38387527302839337493119022),(40,70126183936238790938525736),(41,572013783363952693),(43,171521090241202602708550894646589969932312),(46,968390481539768373),(53,7933045760948068098065),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(60,79723788034088),(61,77077212224096680593768593),(62,84121834545192),(64,110510113611816),(66,48522460603633246981032435677359448070),(67,100609676443681),(68,84121834528808),(70,596755108982805375526905102376),(71,84122371432488),(73,3579060199205053472785),(74,110511187370024),(75,7379346223155702169641),(76,2576168110886849745504801195884576),(77,67077122334797),(78,968391031631585332),(79,247725470450524196),(81,869289846107152517),(83,982955220793479184595938246662),(85,123155503390753),(86,7933054824773782511656),(87,279805582297411218033504231448),(88,1216014784571498502),(90,68010268689595097966780576),(91,6751837129488111837209),(92,9408708775686329204896),(95,4686022496002326732808),(98,1148520721599004838),(99,118209782145048),(102,4169423581151026929681),(103,33853612703391211319681077),(106,38083524748829373476577284),(108,21103786597936515176720419271572004888),(109,900789752046477365),(112,824242854515867700),(113,1557195079943776963564925630339763399852693563626738548776),(114,855784546461147176),(115,572019280519372833),(116,12913153249393488076878),(117,12953264180),(118,945858736152543379),(120,864791744037937204),(121,959350843269783592),(122,123709488177236),(123,8449478081103512387636),(124,117107988783156),(125,65289927264465811225616424),(126,10268876852),(128,4169401057655331823641),(129,8449581681490282094725),(130,8301994212603360124980),(131,4648867767190615801878),(132,2576145824943459151767802097344553),(133,132506520821832),(134,117107988668468),(136,4169356017261548478489),(138,72544072604080680617803816),(142,391843407506776071),(143,172882053839338143530159276793478911434776),(145,824242854582886440),(151,968374534258720808),(152,84024144933895957916082194),(154,4132570628149905670193),(162,311995045596486653606399123481),(163,7859002109165579575348),(165,1148524020133732499),(166,569517405213601089508321861672),(173,3800466164085841895449),(176,534838459649448171789720297510),(178,311995045006091760207533613097),(180,2029380564178746540036),(182,9408879915220948164648),(183,1062976521021718568),(184,33249260510066139415822376),(186,7969961824274068217896),(189,38387564200834383477129269),(194,29016618022225550686486544),(199,76775645023141755612487720),(205,1032278),(206,8302007694811517296680),(215,95118829191208),(216,95118829854760),(217,1085494519158644776),(218,90718635196456),(219,596759038729724023150413791284),(220,1040457422299242536),(221,105561572687936),(222,125905692565556),(223,69219341984059481622904965),(224,125905155432500),(225,8449577176790337634356),(226,1026915284114505769),(227,571997214338024133840117080104),(233,2068949397241713069115047063633924),(234,19345100784849024108929031),(236,31131979925116369596727300),(237,4095438422831406571526),(239,127008962437172),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,508967236401487889),(246,69822142816264),(248,596757225156504618829234716804),(249,391843406902665221),(250,819750800901324841),(251,8523427204578262851624),(252,9371972910223506972713),(253,172882053839338143530159263280481006067736),(254,72846340961481333920702609),(262,15054367191822651678817),(263,100064014549046),(264,7969862718693047320616),(265,968374536943902772),(266,9408708772935536533544),(267,247727119315296265),(268,792724804889280552),(269,1044931881714614312),(270,8892371093252379959336),(271,1044926384022028328),(272,1044931881714384936),(273,1044931881580167208),(274,72846303896838803441762344),(275,26911129646),(276,1085491219684565056),(278,77077544360071099111907368),(280,1085491219684401305),(281,1148549861475885239),(285,14610330266468010762272),(286,1753300),(287,125908377215129),(288,126452293746774),(290,628946083771160700515574349864),(292,8892344071655957995680),(294,30239925592079),(300,572024230469443663),(301,1017933926738911284),(302,6383294108466945335348),(303,123153758814294),(305,463926289372356613),(307,6752017273473877803049),(308,217707396374574),(315,70126220757639103253241896),(319,7423676385560176383644471709253664),(320,4501510012124682371145),(321,4132521079207753064489),(322,59380540940324),(323,106114751782952),(324,1085494515534463016),(326,8892344059559652221088),(327,1040457413708644392),(328,106114751766568),(329,66469452812068939642549872732802801682),(332,70126220946839223790018693),(334,596757225156500127325644783743),(335,132504104607784),(336,8892299031260832145448),(338,4169401049958079438853),(339,72846304058972241673969799),(340,132506252140608),(343,4362559541),(347,14646976032994075500562),(348,12282388532),(349,12550823988),(350,12013690932),(351,4827787959670909586842256069435400),(353,314473645795076566464636239904),(354,508963389251969103),(355,567488191289270318),(356,38387896215219308369395773),(359,567488191289270321),(360,103366039732276),(361,103366039601204),(362,97867541938228),(363,846774597487591476),(364,103365100077108),(366,1013428673682931764),(372,72846304000437543226646726),(373,57733181580107307199561768),(379,1819557058157355049),(381,33539064520726),(382,5704917069),(383,4381396661448205249019374645616678),(384,572013780679335944),(385,65965495154237256270164715441632903172),(386,8449622218285310992597),(387,65289927305011402011459716),(388,33853612734920256263692329),(390,51683154108442),(392,5608319145300522631185),(399,1085493414545752104),(401,132506789158952),(402,70126183859674299409661992),(405,1012721998336620028675001360400),(414,4685882870121368076342),(415,38084373339593559413006361),(416,631419243914247312285203079208),(417,572017632325853206),(419,567488191557713966),(420,140750441865361),(421,140200686117036),(422,8523427176536957485096),(424,1071983720276615208),(425,9408924972107942797352),(429,1144019321397625006),(440,117659958190103),(445,166074910855755261218143567635769282732036),(450,4685972950911552135223),(452,9408924968812025651401),(454,12952436760),(455,55531041890309),(456,11953868503918762827785),(457,30225949719762042225991684),(460,8523427204579470811176),(464,959377232287178888),(465,8892371075657509290024),(466,123709353959571),(468,9408852904619508506784),(473,14647106641781517000708),(478,69825901289551),(482,77077544427636639535652904),(483,9408884439712907468966),(490,4868352778273971338294168334172200),(491,8523358261),(494,594280739471172763566899650624),(495,314467903397401871777993760793),(496,8892344075504248758432),(498,9445881507354093748240),(499,9372031474061093404744),(501,713082781773040111422389026825),(503,6612318096553315727870111797805062),(507,3542202751401538994252),(508,66498779337646440899985460),(509,4685765761686911131654),(510,8117414167029421744180),(511,1044961018637885500),(512,572010484225024017),(513,574473397201542205999301558324),(515,1148550411231813822),(522,224306412503116),(523,633902378027490735708811419831),(524,68916741670850387210453124),(525,2555860939762476932879918140325961),(530,6815166954715680652491025927381025),(533,572024226576769071),(534,463914746983424007),(537,4648971354930451750937),(539,131957301747901),(540,7933032307332046069895),(542,2089046),(543,60480052437030),(544,77077913371533558714646569),(546,77077913367004664346181656),(547,3209981195945112838162),(553,628946084029577262529404018834),(554,15101239449),(570,53331481591825),(575,29017540449518823783596048),(577,18611220419660878860834362446597111824),(578,1044961018638082147),(582,968378385771470900),(584,123709689569481),(591,1013420427345035304),(594,594278926820349147665411408005),(596,8855446084306689687696),(597,65289853472966674903105576),(598,4169450596151251566638),(606,463924644064911433),(610,1008912430208385040),(613,4827787959671241677736691741655065),(615,1148524020670799912),(620,972883632652877957),(623,9408924972111030395086),(628,132503634845841),(636,47834259382294),(665,1085494518957334568),(667,8523364150336397279385),(670,689131016531525672),(677,1044961018638082133),(688,463924644199129120),(690,77380661308244186030014624),(696,801724851949150269),(697,76775054659769705311027350),(705,66801010715975157009154181),(707,3579073717151432409120),(711,47832446869511),(714,84122438541352),(715,46732465741829),(717,4685981962510329921594),(724,4132561619851944771660),(725,55531981676597),(727,55531914502217),(730,59380405968901),(735,1031448572635611189),(739,69824156344390),(740,3800475183379724541977),(747,125909249327189),(748,6778691621),(757,128108608659496),(759,132506789404712),(760,128108608430120),(762,132506789388328),(763,128108474212392),(766,1080992019110461481),(768,1080992019110232105),(778,4685968447310448222249),(801,3726571095352498528281),(803,4649007395824112091212),(814,864791743836618804),(815,70126147164364874680680500),(821,72846304058984337911480360),(825,2576143351179480430227712962469934),(846,4132561619851944796238),(850,311994743623349229471658328089),(877,463926289104052231),(879,213856219611140),(881,38084963779533401053650969),(882,1787951593732325385),(883,4685977453961692241981),(884,26105823278),(885,222652312633348),(886,3318039),(887,224851335888900),(888,8560320698773867495464),(890,145691330953243),(891,3252489),(892,3350793),(893,4132570628149905670190),(894,3318031),(897,3252503),(898,3173083187703512612868),(899,9371617095063800545304),(900,3350807),(901,3219739),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(914,69218825511269061469970484),(915,222109872152631),(917,3252519),(919,633902378396466153429483135184),(920,3350823),(921,26374258734),(923,26575585326),(924,216060075294796),(925,27112456238),(926,27448000558),(927,6778691661),(931,222657145061452),(932,288263915149099054),(935,532539),(940,1040435979809554582),(943,3318085),(946,3252551),(947,3318087),(949,14647120165776485146642),(950,14757823148216879308818),(951,217709342736460),(952,218259904036963),(953,224307217989731),(955,59380540940356),(956,3318097),(957,302088200883787143912926838834),(958,6778658893),(960,3318111),(961,125905154768936),(963,59380406329385),(965,508962287793905705),(966,1148541615004664012),(967,8892371098750474723463),(970,270245117787709446),(974,8892362091551219982469),(977,123709488275508),(978,69825901109295),(979,110510717607976),(990,8523364146484884848772),(1004,46732801024005),(1016,118211794960436),(1017,34088551882759),(1018,382850503782170649),(1020,4685932415214894374937),(1061,7969961822624330858628),(1067,2089320948200522316165638569402393),(1069,869299194304798760),(1070,869295340913229876),(1072,8523595838),(1074,12885352501),(1076,4026982453),(1077,65289927318514506325500039),(1080,463922444504735766),(1084,47832447057945),(1087,572017630178107414),(1088,423386197889835033),(1089,34088551882774),(1090,1040444),(1092,968391031362986036),(1093,972861642084188183),(1094,1013430326977044532),(1095,3542202753600629358668),(1096,106113677860960),(1097,572024229798363183),(1098,977365238222061640),(1100,8006751703236677795904),(1103,69823436044574059461533828),(1104,8523726942),(1105,3691421732),(1106,7951016559375078141905445860212782),(1108,123709488275657),(1109,7084238830028674629696),(1110,8523726910),(1111,8449622213886123122823),(1112,8006706667240404090934),(1113,69825297129527),(1114,1153045212618539048),(1115,10805780544),(1117,125908376821832),(1119,1013427027905683604),(1120,62129185456164),(1122,405366852517576750),(1124,141303418986622),(1125,12617670708),(1126,117110606028852),(1128,990910129816936500),(1129,4764934151),(1130,1148550409083887656),(1131,8560262140434176327816),(1134,571992890495336480),(1137,140200551833772),(1139,8892235973167118614568),(1140,56631627382820),(1141,66496602365111420441829429),(1142,10805780576),(1143,1013427024415604872),(1144,69825498669118),(1147,65289927034751441219412030),(1150,90169886793780),(1153,118207768879236),(1154,100615582834820),(1155,2988701341749629755430),(1156,972894631259349140),(1157,65289410570967669760229521),(1158,571992890495352870),(1161,77077913371533560258298049),(1162,12886392885),(1163,2555863417153749640113457493278761),(1164,70126147164355522254413862),(1165,4685909891719199383577),(1166,900803498021822473),(1167,10268180532),(1169,8855482116403384385732),(1171,3689596541861561171972),(1173,34088551882790),(1174,8215282099975579702837564225994828),(1177,9408857406568660320428),(1178,454892702644117542),(1180,1040492),(1181,571992890495377446),(1182,1153054008711504032),(1184,9445602264932790042685),(1186,62128917127200),(1192,4685909891719534927897),(1194,572019279445590071),(1196,55531042127945),(1197,1941626),(1199,218254266122244),(1200,696371),(1201,5704687652),(1202,9445602263833211363488),(1204,1080989268317151304),(1205,3579060193706555678737),(1208,532533),(1209,8523595823),(1210,10133700633),(1211,8412616117598292582454),(1212,8187912261),(1214,1787959292192882713),(1216,9445818460806795624557),(1218,4169401049959085973529),(1219,7969961814378463568007),(1222,508960089106333764),(1224,884821),(1227,1031448570488381525),(1228,12685000756),(1233,97868145918004),(1235,9408924972660919164967),(1237,38387896282777701094899777),(1238,30240126844950),(1240,8560320698775009263749),(1241,391851654649405462),(1242,8523751525),(1243,454892702174330888),(1245,491571),(1246,491573),(1247,8892267487368991350926),(1250,932347388990988431),(1253,999917878962200726),(1255,1044961021926613044),(1256,436884902009708561),(1258,972895731307806868),(1259,1148518522240204950),(1261,13825794191),(1262,328789163828887577),(1263,180756777189407978439988887556),(1264,495452589698629654),(1267,8523364153085175996551),(1269,106115691372716),(1271,9445746381770938777753),(1272,279253416218378244),(1273,8523409190731657134287),(1275,1040455223679312073),(1276,972895730301067411),(1277,631422266376505425373113540633),(1279,55528894382085),(1280,12953559214),(1282,60480052568102),(1283,745532),(1284,1153045212618424494),(1285,959370087005102132),(1286,81371444584500),(1287,1085494519158923462),(1288,4685972950911753486394),(1289,6752080344761731047497),(1291,549493036447866899),(1292,8892362092100639424552),(1296,633902377325933420680554405929),(1298,77380661380305078804144288),(1301,33852284393682372506288136),(1302,972888031169290373),(1304,589329282504212405109125357576),(1305,8523219990610918957096),(1306,7121289985949594280030),(1307,972865490711134341),(1309,8560302681627855233207),(1312,1148544910854865071),(1313,463926292795432998),(1314,56630687752199),(1317,103363288014900),(1318,463922444504735782),(1321,463918595878494230),(1322,1044962122310688903),(1323,968391031027605556),(1324,14966317118),(1325,69826572509278),(1327,9445818439365110792232),(1328,124807187562548),(1329,124805576818740),(1330,70126220505428727356121113),(1333,1031386441974095889),(1334,314463066513378650913555816466),(1335,508966136420106257),(1336,4685936913316292403225),(1339,38387896282753508818878480),(1340,495452589698654246),(1341,72543814182997471216967728),(1342,4685977453959947149334),(1347,117659959222405),(1348,972895729965523097),(1350,1080943079768596521),(1352,5608247083309310836769),(1354,56631627399206),(1357,117108257235078),(1358,1572917),(1359,8855337954475728314409),(1361,238718269719232517),(1362,8892371100951109099721),(1366,30226466255621554296102916),(1368,4132570628151046520878),(1370,508962288129548305),(1371,4021795574920730066990),(1372,30528992912474685042966564),(1373,38387564164811084083363872),(1375,824242854582960260),(1376,564567156693471051244406833204),(1377,9408924968811891458255),(1378,2576168110887034289506732560801838),(1379,508929300297359377),(1380,454896551270432809),(1382,508960089106292761),(1383,7047444454062500708488),(1384,103366039478324),(1385,27203930345656096844718084),(1389,508960089106317320),(1390,62128917159968),(1392,3800290510505160884228),(1394,9408924972110828871846),(1395,106115355779217),(1396,69823350923296),(1397,1787959290313760772),(1398,869291495843684413),(1399,4685981958111746252841),(1400,1837530776884428881),(1401,283757015711555592),(1403,7933005275835657166888),(1406,508942496047636512),(1408,7315562573),(1410,8523364146486898270248),(1411,69825498669088),(1412,463926289573814279),(1413,34088551653395),(1414,106115690905654),(1416,3800421132488084480022),(1418,463909248687333417),(1419,122604070322238),(1420,117107988676660),(1422,990910679573217332),(1425,53881573171255),(1427,55529364168745),(1430,12953329680),(1431,328785314934104086),(1432,40134926139417),(1434,62129185767492),(1435,69826572492860),(1436,72543814187520866819375264),(1439,288265014862053422),(1440,571992341276426286),(1442,508963389318750249),(1443,4132521074259480977454),(1446,1819484489450332199),(1448,125357748953229),(1449,117109935161396),(1450,69827176046639),(1452,69825297129531),(1457,9445818456959444689056),(1458,633898146602546530435076145214),(1459,53329065615377),(1461,33853243727977340482420752),(1462,77077913371533559049035784),(1464,279807697290302658488111005712),(1465,4132358934776217190416),(1466,314470622262866765796719509520),(1467,1040453574143418569),(1471,22542136057861),(1475,4685936903971114770473),(1478,222656808927236),(1481,132503634845736),(1483,220698924347031577),(1484,360328107062009881),(1485,572024229395554336),(1486,69825297080375),(1488,59380406452284),(1489,436896997912944648),(1491,69826370822199),(1493,1013420429359128616),(1494,247720521641435143),(1495,77078245412924138787963070),(1497,1040449725718405270),(1498,72845750562080487002808360),(1501,53332421533776),(1502,628946084029577262529404018841),(1504,972895723387936791),(1506,572024229395554366),(1507,124801348304932),(1508,8892375573758436868136),(1509,117110941712436),(1510,6107603012),(1513,117110941868084),(1514,3800358072196287201305),(1518,68916741670855888258367620),(1519,55529028624425),(1520,65289927318511755197464628),(1522,1824027674583752780),(1523,1783495277937418316),(1524,70126220825214540153864254),(1526,62129185620016),(1527,77078245336349749439611014),(1531,8191322699277344890918),(1534,884827),(1535,574473094970082794893887996036),(1536,288265014392299566),(1538,572019281995948097),(1539,463901001410486308),(1540,9482639881464035418294),(1541,4685981958109330333718),(1542,534855081420025466296696496169),(1545,8523395679932774531204),(1547,8523472967),(1548,14631403599),(1550,463926291318824992),(1552,4132561611055247695909),(1553,504449892341964853),(1555,463924641380319239),(1557,56631426162767),(1558,2555860939762476901350322098241609),(1560,6778691589),(1566,8301994206005082398760),(1567,4132561619851005083694),(1569,574472188349523076264823423111),(1570,9445746393866841956512),(1573,968384431541919796),(1574,6778691657),(1577,1031427681042202664),(1578,569520428118590073068315631753),(1579,1148550411634614491),(1581,508960090515644448),(1582,1013427027100229785),(1583,7969961822626344386713),(1584,508966138030718993),(1586,7969817686545534189713),(1591,463918595744276548),(1592,12885942325),(1593,4095641094161963606038),(1594,4685896368275195338798),(1596,571986635831251618216702820497),(1598,62128917299273),(1599,10268876934),(1600,1085497268072390820),(1601,116004785676310),(1605,572019281391935567),(1606,1842020078028251140),(1608,1153027620096917649),(1609,30831297996714905113403396),(1612,8449622216635707965641),(1617,125906027847732),(1618,10000318516),(1619,53332421566496),(1620,77380144799411771564171424),(1621,6376087637),(1624,972894631326457989),(1626,887312490618208308),(1630,55529699713065),(1632,1085494518957596873),(1633,9408884439714182586569),(1635,9445881521099398504670),(1638,9445881510652964102334),(1639,90170222338100),(1640,572010484828921908),(1641,90169886089268),(1642,77078282337941882249027756),(1643,69521425955105633276846121),(1644,574468863618817452035002777672),(1645,8707908163812835532964),(1647,972895731106570390),(1648,572010484829003801),(1651,436884902143926289),(1652,72846562295392469364818062),(1653,8449622214436684669076),(1655,4362526773),(1658,572010484829003831),(1660,70126220505415531538866201),(1661,8449577165794013380660),(1665,16108069005),(1666,69826572509246),(1667,8449622216635707891860),(1669,747672308222853157),(1670,120960776315027),(1671,7969952790685863157800),(1672,572019282465710135),(1673,7969714099905612644361),(1675,571992890830938160),(1676,571993588077164205907767263272),(1678,571992890495352854),(1679,4706091023448653364388929567383605),(1680,131957301805245),(1681,999919528296767623),(1683,302091223198313662487726604334),(1684,1040449724912705683),(1686,8892253978219376681096),(1687,8855482116403384426692),(1688,628941248031092350388593606804),(1691,70126220906302428560302216),(1692,8449577176787116400692),(1695,4095636583414034128902),(1698,7969952807179208827016),(1699,3800358077694784905233),(1700,91816133935174),(1702,846760851511083048),(1705,139653010940109),(1706,1031424929914322984),(1709,436884902144024601),(1710,423386197419933718),(1711,69823399006939383589814312),(1712,8486470648441458442281),(1714,972865490711134248),(1715,4685878361574743728183),(1716,88859848212345678522023942),(1720,959351393092788276),(1722,14832804046),(1723,8302034750497363517593),(1724,7969714099905478303784),(1725,70126183859667699789512744),(1726,1148518521837371432),(1730,1548415),(1732,70124560519167615516966952),(1734,7969961801733610037300),(1735,8892371075659052679208),(1736,5152326320672602221470503659692038),(1737,1031442526463664276),(1738,1071983720276877513),(1739,117661972824128),(1740,4686022496006085025847),(1741,1153061699789250623),(1742,70126147164364328548991125),(1745,9445746381771072995481),(1746,508962286787223593),(1747,69826371133527),(1749,999917878961823879),(1750,436884902009765913),(1751,37936842579973),(1755,463926291520200745),(1756,463893304023654407),(1757,463901001746030614),(1758,33853944789822183767080976),(1759,311995046039276073617719771182),(1760,47833453633555),(1761,463918595274121235),(1763,33539064520742),(1764,56628540219439),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1770,51682885181459),(1771,1085491219550249153),(1772,9408911456361258533036),(1774,4649011904371877331020),(1776,47832447107091),(1777,67075914219597),(1778,13503584176538181550119),(1779,1031424930250530868),(1780,423386197419933721),(1781,1040457421293019176),(1782,314466089602835076863066824728),(1783,55314001460008781609336873),(1786,2069045966237253913933491984211972),(1787,4685900884520682864686),(1789,123709689569425),(1791,8560113500202573299752),(1793,1080990362929848399),(1795,1144037465621504206),(1796,4685936921015222894650),(1800,8892402627796626940069),(1802,21762140573662811898560516),(1803,508967237542551600),(1805,436896997912944708),(1806,9445818439365111021713),(1808,495452587550908438),(1809,572013781216305199),(1813,67103352950413652806238343),(1814,15100813328),(1815,999917329071923353),(1816,8523489359),(1817,633902378027459203914215727257),(1818,572024230469533775),(1821,56629546967087),(1822,97926681115942210632744964),(1826,990909029500002437),(1827,391847256133115929),(1828,69825498636350),(1829,963883583378350217),(1830,1148550411634647206),(1831,454892702644117512),(1832,1071984270166999175),(1833,391853303446970393),(1834,2069028632356399463574783756935207),(1835,3800484190580187258921),(1836,968374537145335961),(1837,463904850171043881),(1838,463901001410486280),(1840,508929300431577105),(1841,4685972942113311342617),(1842,3959873589),(1844,3763527634444456624153),(1845,4827785482278566801817606686490711),(1846,77380144857960215316136109),(1847,3800421132487614603289),(1848,7969930299079092658311),(1849,14647264289761727758386),(1851,51682885427219),(1853,7969961814378463568008),(1856,4685936913316963606569),(1857,391851654649405465),(1858,38085295852459622134235194),(1860,3800267998004716560388),(1861,25993934493259411985842180),(1862,436884902143983641),(1865,968378385771577497),(1867,463904850170945558),(1868,328789163828871193),(1871,508963389520125993),(1872,8523710524),(1873,572019281995767863),(1875,69825498636368),(1880,38385424153325907137044505),(1882,549493033964593171),(1884,3959857188),(1885,14647174208971610841094),(1886,572024229798355023),(1887,4685936913317500477465),(1888,55531444805705),(1890,463926292795170823),(1894,483381),(1898,360328106927792153),(1902,508942496182009897),(1905,1144014920733589556),(1908,3763397025106588131334),(1909,8188207181),(1911,222109872169023),(1914,67627347927078),(1915,4685981958111276490793),(1916,636374026570292702559656329352),(1917,29319956398884815936897070),(1918,40133852315653),(1919,15052980061144839979040),(1920,1787976884513071108),(1921,56631426015279),(1923,47831507476487),(1925,4649065948117497135180),(1926,37936372719621),(1928,62127776309296),(1929,110621361578704934185320486),(1931,69824827506767),(1935,29017540436006924584230928),(1936,7248289851),(1937,12953329760),(1938,88255274414892394825711620),(1939,508958989997170729),(1940,53331683188761),(1942,7969898751338826875013),(1943,1148541615004565708),(1949,4685968440164495228983),(1950,869295345343234198),(1952,9408924972109151125670),(1953,123705863905296),(1956,314455812589526081664652034054),(1957,1148550411634647238),(1958,1783487578738401321),(1959,222855504012178968679329153063),(1960,30240126869509),(1961,5167947836),(1962,884787),(1966,9445881521099398504638),(1968,495452588557656105),(1969,2662693),(1970,1085497268072390852),(1971,508966136890007593),(1972,807160482324201356930176049158),(1975,222105711403063),(1976,8523210791),(1978,29017724957491957525372983),(1979,1157565304919687264),(1988,88859848194340626935234600),(1993,77380660758732454125559833),(1994,10805780496),(1996,35738289135648),(1997,990910679573143686),(1998,15100813376),(2000,1148518514588811287),(2004,1031448024424554697),(2005,508942495712141344),(2006,347129557320021743379874106165446780960902),(2009,95668518723636),(2011,572024230469156911),(2013,1085491218207924384),(2016,288265014660743214),(2017,10773348928149529100292),(2018,712789),(2019,76775645027646455489609894),(2021,8560320698774203703348),(2028,572019281861713973),(2029,549501282114150408),(2030,508963389318815791),(2031,4169455102501000265774),(2033,62129655373872),(2034,328798508603850769),(2041,896316943107244164),(2044,65289632116567778698338437),(2045,8855504629451168415892),(2050,77380144799408472895103136),(2052,131955757547605),(2056,132506252427473),(2057,436889300727111688),(2058,436891499952111624),(2060,436889300593090577),(2062,1085494517682479270),(2063,7969952790684990742580),(2066,8560329707621518287023),(2068,100061396803607),(2071,4685878361574743744575),(2072,391835709717291015),(2073,959367336950964276),(2074,46734479269894),(2087,70125556787483129102409863),(2088,314470926228392185669124931588),(2089,4649079462213773115438),(2090,29140413915141),(2092,8228238769199743402124),(2094,124807321936022),(2096,70126220505415531740192793),(2097,3557064723),(2100,7637744768020833730696),(2101,1736791),(2103,571992889958408224),(2105,1040457422299799716),(2107,12819341489),(2108,8117526774614708133940),(2111,423386197420032007),(2113,328798509677707281),(2114,1031444175731146949),(2115,88512363937800),(2116,30226466282644251840389124),(2120,53332421566486),(2121,69825095983126),(2122,571987392802971689),(2123,55531042086985),(2125,1040437629076996246),(2126,454896551404675113),(2127,1315106069458231309),(2128,125348016988201),(2130,1842020079102066713),(2132,3800452665382795665449),(2133,1837530776884404256),(2138,7010587004608040738951),(2141,463922444773285961),(2142,69825498636335),(2143,495452590168531017),(2149,959370085729984564),(2151,117108257234996),(2153,508963389520404559),(2158,27203708975713413387976720),(2161,571996308270952321763145040020),(2163,117112150016204),(2164,572019281995980887),(2165,7969952807178738925700),(2167,97926681115946059326627910),(2168,77380660758732454326886425),(2169,436896996973273113),(2171,8485894127209840713753),(2172,3800421132488487018521),(2174,4058747614811174461495),(2175,554003234219024457),(2178,1085494519158644788),(2186,4169450601101000327247),(2189,1837530777152921681),(2197,1639371844329701445),(2198,56630687965263),(2199,62129789771824),(2201,1753173),(2203,17593863954439),(2207,1013428127752904905),(2210,55530505183240),(2213,436896997912944672),(2216,110511187370000),(2217,1148550411634647175),(2223,1837530227329843276),(2225,117661972742198),(2230,572013783632502857),(2231,25994783138088235672387590),(2234,15053007084392475664460),(2237,508967237810921513),(2238,7584129084),(2243,4685909896117984174143),(2244,62128111853641),(2246,123709353918617),(2249,9445746396066402181280),(2250,1941631),(2252,67076719624269),(2254,62129185398825),(2255,4685905389770248912958),(2257,594283158466672309414565298359),(2258,53332421566544),(2259,508960090314432585),(2260,21103786568223535939442643953273323524),(2262,67625804152854),(2265,314470926154717812563137478702),(2266,69826572312624),(2268,53331481927712),(2269,1085494519158989007),(2271,53332153073743),(2272,1085494519158907076),(2274,508942496181952553),(2281,567488191557713959),(2282,1031448024021803156),(2284,8302034749398523125920),(2285,4648867770489754763286),(2287,1013430327178879126),(2288,120411020501140),(2289,990910679573217433),(2291,53332018831392),(2292,62128917241935),(2296,69824290562056),(2298,571991791386419252),(2300,1787969185918369801),(2302,999917329072046233),(2303,77077913371533560258347208),(2305,572024230267854903),(2306,8302034751048126169233),(2308,62129320009796),(2312,69825498570825),(2314,118209782268051),(2315,1031445275242733715),(2316,14295408774),(2319,572010485298659353),(2321,72846082639509208333557920),(2327,87045352525140980528250889),(2328,1144046262788145343),(2332,116561655931021),(2333,10134659209),(2334,9408911456361728368806),(2336,247727118711201797),(2337,8560329705973458854023),(2342,1013427027905290373),(2343,8523368657784918974599),(2347,314470623997018350657307361326),(2348,4685936895723972141081),(2349,572013781216280623),(2352,4132561619850736738308),(2357,72846304000439192561197189),(2360,123709353959557),(2361,139652204838999),(2362,139652339761278),(2364,104465886683271),(2365,596759038582136548216446255279),(2367,123708011634800),(2368,36876370059866041437806670),(2375,4169401057653721137177),(2376,572024230469304367),(2377,314469716417160383451753824302),(2378,1416263396513154963661489470905409151537987630),(2380,69826572566636),(2381,35738087776288),(2382,33551454981413505637761079),(2392,123709555384467),(2394,12953559092),(2398,972894631259349145),(2402,14295408692),(2405,102815344263220),(2408,224854490456110),(2410,76775645023141755612676297),(2411,70126220951342271513641092),(2413,4685977444614568075317),(2416,7933005263191407755399),(2417,7969898763983680381079),(2418,38387416550328847412158488),(2420,1824027674583597088),(2421,216195324518277127),(2423,7121298999746925633681),(2430,61026586763311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc34084bb1c11 0x3bf40ec89270b3e 0x2ee156925b0d26 0x11b4099cc3f1271) (w 0x4e46d789ff07ea 0x1cdc4be80bb15d6 0x50e73282ad24b6 0x27fc1fa84710265)) (q (w 0x2bac09c81871b5e 0x1cdc05d871912fa 0xab492d8ecd0e76 0x212099c1430177) (w 0x24e4236860b085a 0x1bb4390886117ca 0x3b3439d87371f82 0x47e4098813c810b))) (q (q (w 0x224c39d87370dda 0x4c683182cd0cfa 0xcb4165831306e5 0x18a444988ad0cfa) (w 0x1a4c5968131010a 0x2c3258133053e 0x1f940068ecd009a 0x15dc32580ba810b)) (q (w 0x18148088b648177 0x189c2ae852517fa 0x1cec45688610f02 0x4c62bb86931f82) (w 0x19f41658f231281 0x18a4456832d1e06 0x3b3436a85770262 0x2c04280bb053e)))) (q (q (q (w 0x189c0744085801a 0x1cec45688610f02 0x2143ee40bb9f82 0x2160cd83d70336) (w 0x1b7c3af805b1c79 0x76a02dc71d0e46 0x372c2e88a530072 0x6ac166867d0cfe)) (q (w 0x3bf40ec4039876e 0x3a67668dc30232 0x19f46e581db0ba1 0x1941f88019059a) (w 0x19676683b70002 0x1a94032805b0071 0x3f141db8ecd01d2 0x214029864b1b86))) (q (q (w 0x22b201cc00d0016 0x2dcc7e082090b96 0x1bc18092591d9a 0x16e598817f009a) (w 0x16c5cc857918e9 0xc0492c8b3102fe 0x19f400d405b80de 0x2ff200dc7950596)) (q (w 0x189c2ae8411187e 0x3f0435c86b70f02 0xc6c18c86930e76 0xc04321805b0036) (w 0x66c037813d24b2 0xe4006800b0c96 0x1c6c138832a8037 0x1e6474c8ecd187e))))) (q (q (q (q (w 0x192c5fe912b1842 0x37744b884211f8a 0x39bc59885790c86 0x44b487c842110ae) (w 0x6c02983b71732 0x1efc005800d0072 0x305c1c1892c8017 0x11e4349901307ea)) (q (w 0x1a4c6fb9294801b 0x4b41608f3c8037 0xef41c28f3a8073 0x14e8b683b70b8e) (w 0x16e2368f5307d9 0x9fc0c1806d0019 0x1ccc39d87150f36 0x360d18eb9212a))) (q (q (w 0x1a4c5aa8f711269 0x2e8c38a922e80cb 0x3b342be86fb0e66 0x21685e85551b4e) (w 0x122c66684170881 0x3a636791ff0bce 0x4c685e8ecd0e75 0x33c03683011189)) (q (w 0x3822067c5c70906 0x4c406781a31d72 0x45b41de85c70e8e 0x45d2067c3b71f8a) (w 0x3f1461f90ef17fa 0x4c639e8761076e 0x11b41f683eb07e5 0xedc39d87190262)))) (q (q (q (w 0x9bc71d83668267 0x1aac31690fe8287 0x4c439e840f0f42 0x3a22098c0cf1d9a) (w 0x36dc5218ac90716 0x48455141318262 0x193432780c283b3 0x9f689b813a83b7)) (q (w 0x4820f5c47d03d5 0x9f403a427f8006 0x2f9c2bc86f70282 0x213c002883a852b) (w 0x76600181d88597 0xc2e0dc9217001d 0xc3e408821d1001 0x87640b821d100d))) (q (q (w 0xc5641f800510a9 0xc9e6498daf09a9 0x2fa2195c9f908a5 0x24ec68f81c90a9a) (w 0x490c1854345866a 0x330c6ba430b8b46 0xe062f885a30616 0x4f402a8d190fb5)) (q (w 0xe2e5d9810f0a16 0x4644d682171b9d 0x5fc6ea8a6c842f 0x25847e143978aaa) (w 0xec45c687228763 0x234c5848a948763 0x35a431383c0876b 0x1ca439d876702e2)))))) (q (q (q (q (q (w 0xec20b8c3b50e66 0x4ec0a087d90066 0x73477a86b48763 0x193449c41cd8c52) (w 0x1dac3b68bbb1142 0x6ac3b880030d02 0x9a411389b50e42 0x21a445182ad1d9a)) (q (w 0x26b21dac6930856 0x74c0b48aeb006a 0xd643482691d9a 0xc4ff82931ce5) (w 0x89c1da879b006a 0xab476682690e66 0x74e349842b10d2 0x4b6c0e989b5064d))) (q (q (w 0x1f8a0e9c00b03a6 0x74c3f483278716 0x24e20e9c00b0fbe 0xe2e45688f10b36) (w 0x9f409d870304fd 0x7ac2bc8be7052a 0x18949488eeb1142 0x3b34349838b1f82)) (q (w 0x49842ab8c8a83d7 0x17644bc8019155a 0x26444b184b309aa 0x2c0e987e109a2) (w 0x2bdc68c41d38d26 0x1f8c3ed850b1766 0x9fe00587df0fd2 0x39a42aa90bd18e9)))) (q (q (q (w 0x20b20e9c3d703a6 0x66a14ac823000a 0xe041a043b583a6 0x1fb43ee87db0683) (w 0xed43f48e690fbe 0x20da1c0c00b03a6 0x3f141c083bb803a 0xb1a1c0c1d3076a)) (q (w 0x356c6d682471cd2 0x74c1da83810636 0x309c03a816883a7 0xab492d859f13fe) (w 0x1f9c01487e08703 0x5f43f592db0702 0x1cec379897d041a 0x496c37487370e7a))) (q (q (w 0x66c3ef8e65055a 0xe062fb8cda841b 0x5c20f5c20d03d5 0xa43f3859f1126) (w 0x83476681eb0fd6 0x2c0e987df0d26 0x258c2ec928082e3 0x7ac3f084d11322)) (q (w 0x5c43498ebd0016 0xb1a0b8c19b03a6 0x36b40ad824707ae 0x74c0b8831b1ab6) (w 0x46641ef8c0082e3 0x42f42aa83d710c2 0x2a8c06a41eb8d26 0x4644d681d7055a))))) (q (q (q (q (w 0x13cc2be40d583d6 0x4c166867d1ad2 0x50413e8731191a 0x572106d0ab0276) (w 0x12dc34a85291baa 0x216c3d5427d8a9e 0x7ac0be87dd161a 0x35410689bd0626)) (q (w 0x15fa06ac1d302e2 0xb32106c553225a 0x17c0098dbd1eaa 0x385423a841480bf) (w 0x13cc742805f191a 0x8342be85810a9e 0x45c0a08ecd03d6 0x1f9a02fc13b0226))) (q (q (w 0x98a08bc7df0052 0x1bd406f41a7834e 0x69c70a80750562 0x153c27984ed027a) (w 0x1c2c3ba4075877e 0x1df45b5848104fa 0x7ac74280750af6 0x30ac8df40759d9a)) (q (w 0xeec08b859f00ea 0x5f43f58fc503d6 0x5c400580d500be 0x56c167405f83a6) (w 0x17c18d8d5b1b5a 0x17e0e9817103d6 0x1a4c01ac42b0069 0x1fa419387de80eb)))) (q (q (q (w 0x490401a40d58016 0xac475a40358d26 0xec43ec85ab0e0a 0xcc01a80d50fc2) (w 0x66c349813b0282 0x2c40ed8938806b 0x1dac3b684131142 0x77434081871256)) (q (w 0x1dcc37e87190e56 0xc0008013002e 0x1cf439d8737044e 0x228c215807513fe) (w 0x5e7668693055a 0xd40cd84cd04fe 0x135400b40b180be 0x5e0cd80751b5e))) (q (q (w 0x38c4061909f12c5 0x22841288cab0aba 0x2d543128fb7030e 0x1c7c39987890e2e) (w 0x48438087090e06 0x41c787d9027a 0x30e76686930006 0x258c26a86090725)) (q (w 0x1f840618fd91272 0x17c0cd80b1002e 0x20a200bc0350016 0xa4a01ac823061e) (w 0x1e843b986811846 0x1cf439b82270006 0xab4215807513fe 0xe0cd8ecd0d26))))))) (q (q (q (q (q (q (w 0x12743ee829f0539 0x17bc0018035043a 0x5c3f587e90fc6 0xe005805f0336) (w 0xf0200bc2291041 0x1d9c16f85d3182e 0x249c39380011546 0x6aa01ac2ad24b6)) (q (w 0xb3438f870903b2 0xf0433e87630ed2 0x300460b88d31e06 0x181c682803502f6) (w 0xd60cd861d2532 0x5e3f280f5002d 0xd43f587e31846 0x1b5451d87fe80eb))) (q (q (w 0x12742878ca90b26 0x5e43f287df0646 0x92c2a68a050762 0x2ec31488ad1142) (w 0x1f8c766801700ea 0xc0cd80350fd6 0xc2a001c05f0016 0x17c43ed87e70a8a)) (q (w 0x26d43f08e690fd2 0x5e3f280db1f8a 0x212440383410039 0xd64228825102e) (w 0x204441682331001 0x3c8c1d487ec80eb 0xeec03ac0750fba 0x192c00b80351f8a)))) (q (q (q (w 0x49fc40040179cd2 0x49fc3ed40359022 0x1f94061c7dd0163 0x2c00b8e6901ab) (w 0xdea00bc00300be 0x172471183391546 0x1a4c1568e470232 0x19f45518fc2822f)) (q (w 0x1cf40bd8f0309e6 0x1dbc20a8ecd0e42 0x296c94c8eeb0c0e 0x1a4c68290e90c3a) (w 0x45c06a8117077a 0xeec03a87e481ab 0x354219864b1f8a 0xd601a882480eb))) (q (q (w 0x2c347918f7714bd 0x1fac06188171092 0x5c06a843300ea 0xe02f800b0006) (w 0x203c00bc1930751 0x341c3f3405fa4fe 0x2b0c79740758a8a 0x14542a287ed0712)) (q (w 0xa06ac7eb117e 0x22a43f1400392e2 0x48600e87ec822f 0x45e00581170fbd) (w 0xfda0adc3cd0655 0x296c05d8eeb1e4e 0x1fa205dcecd0d26 0x143c35787e702b6))))) (q (q (q (q (w 0x3f6405d87db0c96 0x25c43f185770186 0x2ee00181170fc2 0x228c0b481ff1d61) (w 0x2ec7a8842b0187 0x157205dc0030d26 0x22b43c08cab0c46 0x56e7e0873b10c2)) (q (w 0x46d44508eeb07ed 0xd40ad82730c4a 0x30a01acecd0d26 0xd4061cf51212a) (w 0x45c05d882112e2 0xd6001800b0aee 0x418c51586e504d1 0x1f9c0d18065164e))) (q (q (w 0x1fac01487e516ce 0x1dea05dcecd07ae 0xf0415880dd02f6 0x15e43b2895f0276) (w 0x2284775855117ce 0x1894948806300b2 0x3b341c58fc103da 0x1663498259233a)) (q (w 0x30c1eb80bb0fca 0xa144788ab68177 0x13c7e08ebd1b6e 0x1a4c0d180651d72) (w 0x37414187e081bb 0x1f941eb805907ae 0xd400580030176 0x2c3ef80030186)))) (q (q (q (w 0xcf43058e08806b 0x1943c38eb9009e 0xfea027c1a3197a 0x49fc40c40598636) (w 0xf5c3f580291012 0x18c053404f809e 0x34143b98a170dd6 0x300439d873d0e6e)) (q (w 0x1a4c78380591d9a 0x1a4775847e80cb 0x25cc05f92910ab6 0x3b3402c833d00ca) (w 0x13c8ce86931e0e 0x3c5a027c2170aee 0x41aa02cc55b1916 0xc01a87df009e))) (q (q (w 0x3004724404f8016 0x1f9485e83970186 0xd60018035009e 0x17c3ee404f8336) (w 0x2c9c7e283bb067e 0xa43f5405f997a 0x3f141dd805f0fce 0xc01a804f0fbe)) (q (w 0x43c178405f8016 0x3e748ec854d09ee 0x85c3ed85bf0636 0x1a3425786891ce2) (w 0x12442a28c991f36 0x46743f3839b1f52 0x3f141dd80030a2a 0x1f7c02f8035009e)))))) (q (q (q (q (q (w 0xbc421405f8016 0x5fc010402f8636 0xbc014884714f6 0x13c001835d197a) (w 0xbe3ee802180be 0x38743f28b670f55 0xcfc01786d1161a 0xc3f68b270626)) (q (w 0x1fac02f804f006a 0x1fac01487e70042 0xbe00e92728043 0xbc00580210fbd) (w 0x3f7a010c035009e 0x89c38686a704fa 0xb1433c867d168a 0x2b847a6820880cb))) (q (q (w 0x3c1c09e811312be 0x10545788f1080d3 0x57c25c80de8177 0x424405d87110dde) (w 0xb3403482030272 0x196162806520aa 0x1a610580a71e99 0x1a403181391be9)) (q (w 0x3c1c83182cd0cfe 0x67c83987e880d3 0x4a3c783806500d2 0x26f419f83190fce) (w 0x2c8ce89710fca 0xd402f802f0042 0x2c3ef8003009e 0x11ac92b40038f7e)))) (q (q (q (w 0x15ec450830d0306 0x1c4c39d8be50afa 0x131c89f400b8dd2 0x8628792d508a6) (w 0x3bdc6dd8bc11ec1 0x49c3ce83da805f 0x1f9441f83a3120a 0xd446f581f708b2)) (q (w 0x115400140358006 0x17e3978cc6809f 0x1b546d1835b13dd 0x142998c71053e) (w 0x186c5d340658006 0x1fcc0e48d910bbe 0x922034c3351276 0x4a410840a78332))) (q (q (w 0x7a05dcd65024a 0x8c400140c387ae 0x45e06187dd01bf 0x4e64c38d5f1cf5) (w 0x45e3f181170fd5 0xfb20adc51302e9 0x1f920afcc171c62 0x2cdc3f34117822e)) (q (w 0x38c17941698636 0x48540ce8e5918be 0x144400281e90256 0x5a408b40e38006) (w 0x38c0cc8138822f 0x1f72071c0030a22 0xc288818d0176 0x7c3f181170273))))) (q (q (q (q (w 0x6c400741178fc6 0xa448d1821907b2 0x426c34592310b2a 0x11c72c8e93242a) (w 0x140f4812b160a 0x45c3f240478006 0x122c2b5805e822f 0x168c032881c80bf)) (q (w 0x19406f87ea80cb 0x1f8c08b803507ae 0x1f8c00287e90fda 0x1a407187da806b) (w 0x1962d185eb000a 0x4e2034c0bb0005 0xd4325811700ca 0x1f8c00f87e90fc6))) (q (q (w 0x30f43ee40358fca 0xe82032c7db0006 0xd4c3f640bb812a 0x2ad43ef40df8006) (w 0xa071c7ab0fce 0x2d440bb411781fe 0x392c81282208273 0xd446f58fc708b2)) (q (w 0x5a62d185eb03d2 0x1f9206dc0db1019 0x17c26f404f809e 0xf140b4405f8d9e) (w 0x54c079815682d3 0x13c3f040f38006 0x55201ac0351f8a 0x2a6c3ed812b1abe)))) (q (q (q (w 0x1f8c28684bf249e 0x37c0b4404f8006 0x5a602784eb0fb6 0x5a40b8c2770fb5) (w 0x13c2e180350bd6 0x23c6858bec82d3 0x38c18d84771182 0xc3ef87e70fd6)) (q (w 0xd43ed80df03d2 0x23e1eb81690b86 0x1fb472283c71ae9 0x1f6c0f48dff120a) (w 0x23c2f88003012a 0x13c04785f102e2 0x13e67785c3006a 0x1a2047c50d1395))) (q (q (w 0x8ea06fc7e30a1a 0x4dc23b80570606 0xd415280350006 0x38e02787dc80af) (w 0x5a614f88c906f9 0x5a43f580570fbd 0x66c43483130316 0xc07185c3009e)) (q (w 0x45c44591da82d3 0x21a40018519055a 0x5d60c583a082e3 0x5a6027817102d1) (w 0x1fb20b8c245101d 0x5a407187db045a 0x11a0bdc4eb0006 0x5b41128841031e)))))))) (q (q (q (q (q (q (q (w 0x5a40bd820f0376 0x3a9a023c04f0006 0x4dc2be818308f2 0x42f439d87190006) (w 0x54a0b4c555173a 0x357408781691132 0x45c85e8ee9116e 0xab483f84cd0006)) (q (w 0x45e01a8555173a 0xdcc1bb829f0dad 0x21a40c5832d0626 0x1554357857710c2) (w 0x13c08b81698006 0x45e2e18035008e 0x11c2aa8a330ffd 0x13c08b85c3006a))) (q (q (w 0x11c2aa8a34809f 0x62c14f85c3006a 0x19c20b6c04f0006 0x116c227826b06de) (w 0x18d40f285e31c96 0x13ac0b68a010512 0x5b6027829f0bde 0x15540b68a3301b5)) (q (w 0x45c2e18035008e 0x2540e387da808f 0xc08b8047047e 0x62c0344047809e) (w 0x62c06f8002809f 0x11e00180e3008e 0x49cc67a8fc51025 0x170c01a87e3003a)))) (q (q (q (w 0x36e00f8069808e 0x17c41e683450fb9 0xd40238069015a 0x8f2034c0db0b86) (w 0x13645ff40db808e 0xe6404a85f1079a 0x1a406d80ad0a26 0x11c2e180350006)) (q (w 0x2b458287da80d3 0xd4023806901b6 0x952023c0030b86 0x9346e492fd1c76) (w 0x2142034c2ad03ae 0x214c414805711aa 0x15e1ae80470006 0x3c0415288d50fd5))) (q (q (w 0xd74156800323b6 0x1a443487ed04d2 0x21943ef8057076e 0x220c19688b480af) (w 0x66428b80f3021e 0x15c3f28c090006 0x15e3f182db10ca 0x15c04a817510c9)) (q (w 0x48c07940578006 0x1fa2034c0031a8a 0x63403440db808e 0x38e02b87da81bf) (w 0x3e5208bc31b0b0d 0x45c2a9857f08d6 0x14640348179194e 0x2eac3f241178006))))) (q (q (q (q (w 0x1fb446a80028247 0x352491e416d953a 0x27842a6867b0c36 0x5ee1db887114a6) (w 0x1f7a0c7c5830949 0x36c1a7810f02f6 0x17ec1d381be833b 0x417414881b10446)) (q (w 0x1654007819d1afa 0x8540a5834f1536 0x5c20cec003008e 0x46e402d81790626) (w 0x11dc162898d002a 0x20b442a83b7234e 0x11c0b6819d10a6 0x30f43f28057099a))) (q (q (w 0x560018a9d01c6 0x2a7400a809502e9 0x204200ac7e30006 0x369c40d87ff070a) (w 0xef48b688c480af 0x33d406d8b591002 0x155485e919900ae 0x15e00a8693008e)) (q (w 0xf5c3ff80531021 0x15e00a8057006a 0x3e24394916d0e71 0x22841db86270b8e) (w 0x15540b4880b1002 0x14c3ef40e3808e 0x38c01a87e500ca 0xd602b835d002a)))) (q (q (q (w 0x2540ba8c710029 0x1f7a01ac003006a 0x145c06f40579426 0x36c02b87e50006) (w 0x22da00ac035002a 0xc28c8069022e 0xc01a80150246 0x13a00ac23d0fc6)) (q (w 0xd600a80030a26 0x13e00a804f0005 0x5401a80ad0a1a 0x1f9201ac9150006) (w 0xc02780578a22 0xd648a8035002a 0x144c04a80fb02a9 0xc01a804f8256))) (q (q (w 0x5348754065802a 0x2b428680f31a1e 0xc01a812b008e 0x7841ac4069802a) (w 0x131c90a80ed05de 0x31542ca40ad8582 0xc01a812b008e 0x1a43f24047802a)) (q (w 0x23b473d40db80ca 0xc01a80db008e 0x15c0328069002a 0x54001806500d2) (w 0x10142288e06802b 0xf345bb839d1c8a 0x11e4e887aa806b 0x1f7202bca9b1a61)))))) (q (q (q (q (q (w 0x22c3de40658186 0x102c228857280d3 0x1414002807f0be6 0xc28983cf0252) (w 0x153477b87da8117 0x144c1e781290a0a 0x66c3f580150006 0x22e04587e909d6)) (q (w 0x218419689410f29 0xeb420286650cce 0x62c97080ff17fe 0x1fc018800900ca) (w 0x4a4282854d1aa6 0x540018513079e 0x540e6808b000a 0xf3c09485050a9a))) (q (q (w 0x83a018c0030a26 0x13ac01882cb17be 0xc63f4808b002a 0x546db8ef71011) (w 0x10241bf81f90fd2 0x22c01887eb0bfa 0x1fc1e785050a9a 0x1400185130252)) (q (w 0xbf40054031802a 0x3d840ae86b30af6 0x89c3f0803b0e1a 0x396c10383391e92) (w 0xc09b8dbb03a2 0xc04325806506ba 0x3bc689400b802a 0x3cb400780d70016)))) (q (q (q (w 0x62c3ed8dbb021e 0x8fc00a851300ca 0x428400a400b8006 0x52005c00b0fb6) (w 0x1f6c017c61d005e 0xc289800b0fd6 0xc43f484eb0336 0x36541d6400b8fca)) (q (w 0x15cc6a9845d0872 0x2409489e71826 0x2f1a004c3cd0a26 0x7243f385e10346) (w 0xdfc1cf810f135a 0x17b417484090ae6 0x3c01a83cd002a 0x144c00480691a52))) (q (q (w 0x4282018c003000a 0xc0028513177a 0x2c3ed8031002a 0xc03282310017) (w 0x144c01787e88063 0x1f6c00180310fd6 0x3a018c4eb0336 0x34a4289878f24d6)) (q (w 0xd64fb84910006 0x14dc1bf878b0fcd 0x144c01a87eb177a 0x12440018015000a) (w 0x2e005803113ee 0xc03285131511 0xc602e800b8016 0x1541bf9015187d))))) (q (q (q (q (w 0x43c0a889d51272 0x3fc7668dbb17be 0xc0c587df0fd2 0x5484a800b00ca) (w 0xd405387e4806b 0xd632580650006 0xc01882310fc9 0x143401a403b80ca)) (q (w 0x13ac0cd80030076 0x1fa401787ea806b 0xc43f2402f806a 0xc017850d0a22) (w 0xbe3ed84eb0336 0x2a6c66f8d31011d 0xd628684bf249e 0x40c3f3919d0019))) (q (q (w 0x4dc3ef80351206 0x1941ae8005002a 0xc28685c30016 0xbc275819b0aee) (w 0x488c8ce87ea801b 0x477c182841d0fce 0x337c04788910fca 0xc2868065002a)) (q (w 0x1faa01dc00d097e 0x10748ce91930daa 0x27cc081924d0fce 0x4943f2800f0332) (w 0x493c00a80650076 0xc286802f097e 0xc6018800d801a 0x1f9403282310fd5)))) (q (q (q (w 0x1f82018c0030062 0x3643ef400d801a 0x2c2758003026e 0x34018802f0b86) (w 0x1f6c275819b002a 0x21ac66f8056801b 0x4ac28684bf1c5e 0x14001857700ba)) (q (w 0x1f94006800b00ca 0x107405480d0805f 0x48541e9829713b6 0x37ec4fc8d610072) (w 0x55c4c38097001e 0x66428891df146e 0x1940058015005e 0x2e001800d0256))) (q (q (w 0x1f8a006cb270029 0x39dc223402f8016 0xc600a90950aaa 0x1f9c01dc8bb0005) (w 0x1f7c57287e880af 0x2f7c02b405d8fda 0x46c2234065802a 0x21a400a82ad23b6)) (q (w 0x452c77f40318062 0x82403681832372 0x1bbc36f82470e26 0x27c6f0892b0342) (w 0xc09b80310396 0x19400a82ad023a 0x1f9a018c35d005e 0x1f7a032c7df047e))))))) (q (q (q (q (q (q (w 0x111a034c7eb1bae 0x3b3439b8771142e 0x540298693212a 0x182c94988c480ff) (w 0x42743c38eb90dce 0x1a4029807f0346 0x5484a80310fca 0x14c0844069805e)) (q (w 0x548ce84cd00ca 0x14e01780690006 0x1b543f68a251c65 0x1fac00185170332) (w 0x245402980310fca 0x29ac2a283e480d3 0xc28b80150fce 0xc03287ed0da6))) (q (q (w 0x54034919d00a6 0xc648a80310fca 0xc09b80cf0109 0xc43ed4053802a) (w 0x93c76681328063 0x43744a24069949a 0x1a4c2aa82592332 0x1fe8d38003026e)) (q (w 0xc6018906b005d 0x32c2042c19518c9 0x544482839d1ff2 0x4b8c0a9408b8122) (w 0x24607f818b0a32 0xaa04bd1e12109 0xc6c023402b8a8a 0x2d1a023c0150fca)))) (q (q (q (w 0xc6c1db814300b6 0x376204fc015005e 0x7bc22b845b137e 0x47fc7268f4b091e) (w 0x1fb43f480a78c62 0xc11f81890016 0x169401d809f0fd6 0x11c01887e507ae)) (q (w 0x11c00687e6808f 0x32f400a40478636 0x11dc1578164813f 0xc416d83d700ae) (w 0x543f28047013e 0x4c450787b8808f 0x9e41378a8d0f62 0x10c17a832d06ce))) (q (q (w 0xac34688ef008a 0x42142718905001e 0x151495891e1074e 0x5401880ff231a) (w 0x11c28b831b005e 0x1072021c003047e 0x1b3c51290050aca 0x32f402187e6808b)) (q (w 0x42d44774043802a 0x138c482800f0d1a 0x3fc28b83a72562 0x27e2a28003231a) (w 0x11c65e80310fce 0x5402191c5065a 0x11e368893c8087 0x1112029c053005d))))) (q (q (q (q (w 0xdfc1f98b6d076e 0x4dc80c847900da 0xbc00a80310006 0x2a402387ae8153) (w 0xc45b80310fda 0x10c01d80530fd6 0x14c3f640a98fca 0x4dc03490be8187)) (q (w 0x1a601780150006 0x4dc06180a70889 0xc0c480310016 0x24ca053c5a500d2) (w 0x4bbc14b810f1906 0xc01780b918f2 0x3eb205cc031069e 0x29040f781270d0e))) (q (q (w 0xca450083210eb2 0x21441a785a30172 0x1a40538855103a 0x1694018800b00a6) (w 0x1f72034c0030312 0xc0c487ed008e 0xec03485550fd6 0x10c01780310152)) (q (w 0x11e001823f0fca 0x169402b8a6b0f55 0x135c4994057802a 0x63c25285a30516) (w 0x5ec00787e90146 0x1ec08781270292 0x1f740428b0d0296 0x1fc63e854d0fda)))) (q (q (q (w 0x192c02b80bd0076 0xc416d823f008e 0x3fc01787e50086 0x374416403b8006) (w 0x24f404886d1104e 0xc3f588b70fba 0x11e00a803105b6 0x26dc80982711e9d)) (q (w 0x1b41c191a51c9e 0x1ebc40c901908f2 0x54017803105b6 0xc4464893c80af) (w 0x14c45b80570fd6 0x11e0218003008e 0x3fc40888990115 0x2bb472440578312))) (q (q (w 0x1b44413882d164e 0x15c1a482a30122 0x3f1401880150fd6 0x1a60018189005e) (w 0xa6c0bb90691ae9 0x10c3ee406d814a 0x15403689ea80f7 0x3ae41898a2b06e6)) (q (w 0x1b4442781a3001a 0x5407f80430546 0xc1a48189017a 0x724062406d8062) (w 0x9b45738297040a 0x68c00683131672 0x14c036884d10aa 0x11c0c4806900f6)))))) (q (q (q (q (q (w 0xc3f280430062 0x3182023c0150076 0x2443d88a9f12d2 0xc432580150fba) (w 0x25a43c340538006 0x14c02b8091104e 0xbc7e280310006 0x4452029c64b002a)) (q (w 0x16c46df867b0aa6 0x181c6d28e9f1d72 0xbc00a81a3136a 0x11c02987e708ee) (w 0xee3f280430076 0x330402285350ae9 0x206c2ce849d07c2 0x36dc2d988eb0fd6))) (q (q (w 0x20440d18b27233a 0x547e2800b1156 0x3fc0c685170aee 0x31748c6837f0a8a) (w 0x10c01d80310006 0x29642c9400b805e 0xcb4561848b103e 0x63428b809f012e)) (q (w 0x31742a2918d01fe 0x10c01d80310006 0x341898138808f 0x1eba006c3e31032) (w 0x11c015881d14d6 0x3174005800d012e 0x5407f918d0a8a 0xec0c685170062)))) (q (q (q (w 0x2842001c0430006 0x1f82005cdcd22da 0xe0178fc50006 0xc1a006c3351819) (w 0x143411f90cf0956 0x560018d39097e 0xae92783d31095 0x2432017c12b1dc5)) (q (w 0x744314803183f6 0x96a01dc6150c4e 0x421411780438006 0x44148dd85331432) (w 0x4142023c0030b46 0x188c17d803d2352 0x424c7418b0b05ce 0x46419a887f1a2e))) (q (q (w 0x100a01ec27b03e6 0xe6c28a85e91a5e 0x3a029c0030b46 0x3a02bcb1911fa) (w 0x34841ea88cd14aa 0x5bc0dc86f10862 0xc3c185a30bd6 0xf3c040840880d3)) (q (w 0xe6c0e1850b0bee 0xc05b406d8006 0x1fe00187f080f7 0x1074007852b1a45) (w 0x2344042cd39199e 0x212045c0150a1a 0x5428688d1013a 0x5600187830f7e))))) (q (q (q (q (w 0x27400187830115 0x543f140858006 0x22e001831e802b 0x22c67a834d07b9) (w 0x433c11f82d90626 0x1f12048c0030f06 0x5600a809119ea 0x2463f284550f7d)) (q (w 0x29842dd4015802a 0xe3204bc3130c0a 0x1244201409d8006 0xe6c2fb8fa90a2a) (w 0x27400a409f8006 0x1534481808e802b 0xcd40018d3910c2 0x2112047c7dd0fc6))) (q (q (w 0xc66840a38f46 0xaac0cf82d6814f 0x1bec0e5890d040a 0x22141898317026a) (w 0xc19a88ad1d02 0xc5c7ef865a8153 0x9ec1b58d1701ce 0x22b405485590c4a)) (q (w 0x223420e843b10c2 0x1f9428b90cf19d6 0x1f740018335014e 0x2743df8015011e) (w 0x5bc21b85bc802b 0x23e00187830bd6 0x4222053c08b0fd5 0x1c402d83f300c2)))) (q (q (q (w 0x11dc1db82c518de 0x22ec05391a70fd2 0xc4c3f184cd0b4a 0x23c04284550fca) (w 0x1e0c53182d90116 0x16a030c003219e 0x1e6c3d0873925a2 0x153c58a83330c5a)) (q (w 0x42a41db8a790aa6 0x256c336408583a2 0x113c5f7869119aa 0x3d2c8a984410c62) (w 0x29e2f3910523fe 0x2143f487ed0006 0x66c275823f05b6 0x2cfc02d40a98c96))) (q (q (w 0x38ec316879b0e72 0x29e42a9854f162a 0xc0e890a9076e 0x16c053881a80b7) (w 0xb6c32580a9103e 0x66c275823f01d6 0x3dbc1d9405b8006 0x2b6c3b7874700ce)) (q (w 0x47a484440a79c36 0x29e30480a71e1a 0x9ec23b91a71ece 0x16c26685a50fd6) (w 0x54030819b1176 0x2a6001891e80b7 0x1143f6405b80b6 0x122c28b8d471e86))))))))) (q (q (q (q (q (q (q (q (w 0x1fb407487e8816f 0x1074275823f016e 0x2234867851719d6 0x288440d40b78006) (w 0x207c2b580e90d9e 0x13ac11f80eb016e 0x433c28b8ceb083a 0x481205bc003111a)) (q (w 0x58205cc7ab1bf6 0x26cc0c2810f0396 0x3d0c13d8edd06d6 0x29ac05c40bd8fca) (w 0x10743f6856b0fd6 0x2234867851719d6 0x16c3f288bb016e 0xc00a80610336))) (q (q (w 0xc0e089b0802b 0x5600a87be80b7 0x1861738b4d05c5 0x5fc2008f9914ed) (w 0x2de34983351d1a 0x42c41f806d1055 0x4a6412c91b28173 0x4a62061c693104a)) (q (w 0xcec06183810c0a 0x341430e8a5b0672 0x2042061c0030f06 0x209441487f900d2) (w 0x17dc66c406d80da 0x1694061806d1046 0xc05c864b0f06 0x2dc3ee406d8336)))) (q (q (q (w 0x3e416a40b7802a 0x78c02b40b9857a 0xa7c4e7821b064a 0x1e0c16d85f5016e) (w 0x1a4c75e87eb0006 0x206a02bc7e50b86 0x11c3fc80b79796 0xc02b80150f06)) (q (w 0x1fe4034881c8187 0x15c00a80c310a2 0x211402388468187 0x2052023c0570186) (w 0x11c41c87f91796 0xc00a878300ae 0x2f1404c8e8c808f 0x15e349833502fe))) (q (q (w 0x2dc2023c0470335 0x187419a8339009a 0x1a4c23b92911a0a 0x26600180b6809b) (w 0x1fe404c80690fb9 0xc3258783009a 0x54023806d0fca 0x1a60018bca809b)) (q (w 0x97c0348acd0375 0x1e0c0368047009a 0x1faa023c003002a 0x1546e7404d8216) (w 0x1e0c2fa829f0446 0x1a43ee406d8006 0x54023878321e6 0x208a023c7e50006))))) (q (q (q (q (w 0x1e8c3f140b78f46 0x4b1416b40c38006 0x11a067c2ab018b 0x172c41440d18186) (w 0x480c83089b305ce 0x35e08c8693066a 0x366085809f1055 0xb9c15983b91a7d)) (q (w 0xcd49018d1d1366 0x36e08c86931d7e 0x3763f6805f0fd1 0x36406d86e30bea) (w 0xa9c11740df8aee 0xaec06240e39726 0xc4c865800f01c6 0x33e4302832d1d42))) (q (q (w 0x206c0b781b90366 0xc2fa87831d7e 0x1b3c878881a818b 0x37c062881f00be) (w 0x1fac06c85f500da 0x1b6023801501a2 0x1dcc3b680cf0d01 0xc4c18b92d1044e)) (q (w 0x22cc6828b0b1f6e 0x1694349833512aa 0x66c0018783099a 0x1e8c0348814818b) (w 0xc3c180c50006 0x35c2f58828818b 0x33e08c80db1816 0x168c0b7808f1ff5)))) (q (q (q (w 0x1fa400192c50f06 0x4647f285451c5a 0x27c06787df0dc6 0x33e2bb80c50c96) (w 0x2042068ca651a21 0x187c7ba40d780d2 0x43f48d68eeb096e 0xedc4388b1114a6)) (q (w 0x8ac11a8d8881b3 0x10c486586170cbe 0x17ac0b7808f0de2 0xc32587830b46) (w 0x23c06c8098811f 0x31408c80cf01ae 0x11c2bb806d013e 0x11e0018783002a))) (q (q (w 0x45ba036c0030171 0x2e1c8378ae9182e 0x2eb459882951052 0x2ba456288b2811f) (w 0xa5204cc69320de 0x23c2e180991662 0x170c047409f8052 0x20fc96280991b26)) (q (w 0x23e001809f062a 0xd8c1b289bb05c1 0x26603781d11cba 0x1f7c04c80a31079) (w 0x277204cc00302fe 0xc5c1b286fb0396 0x1a4c442920323e2 0x170c3ef806f0336)))))) (q (q (q (q (q (w 0x211a04cc0290132 0x5fc04c883f0f46 0x66a047c003011e 0x266047827b11ba) (w 0x66c3498d990fd1 0x28e02980aa813f 0x2de00180b71049 0x97c68b92c519a5)) (q (w 0x3a640cf80c30006 0x5fc04f80a3016e 0x23c325827b0132 0x23e00a8137008e) (w 0x37846e084f91ed1 0x4643b2895f0972 0xf601e81448133 0x21e40bf810b0fd6))) (q (q (w 0x212431884ca813f 0x418406e80030bce 0x21e40bf90f70bce 0xf43f5809f1cde) (w 0x54047887902fe 0xc045ba408f808e 0x27e03781d11cba 0x134598817d0fd2)) (q (w 0x3c947b183948147 0x30476a801912f2 0x7445ea8e5d013e 0x27e001869300de) (w 0x1f9404f87a31079 0x13340268b310146 0x28e0cd80030b4a 0x7c205ccb310099)))) (q (q (q (w 0x8c0b9804302c6 0x441496292b51aea 0x46ec2d185e700b6 0x1f8c0bc87dd0006) (w 0x2cc2011c0a30172 0x8c3f5405b813e 0x4b146c987de8047 0x173a04fc7e30006)) (q (w 0x18740cf9299090a 0x8c3f481d117aa 0x27c1f1864b0c02 0x54023808f0046) (w 0x75475d8be68147 0xc442921f1682 0x3f6c05f91f1130a 0x8c03f806f0d26))) (q (q (w 0x27c05187e30b86 0x66c00a8047011e 0x108c4bc8ed48047 0x47c434989390b52) (w 0x424c2d2804d00de 0x466472a404d8232 0xd0c4a885551cc6 0x34203fc6930232)) (q (w 0x1f7a04fc8250bd2 0x1fa404f805380a6 0x13402c807f0c96 0x1fe53881192126) (w 0x3f6c78f8d671c91 0x1fc0378a6b027e 0x1a4c849804d00b2 0x8c08c808f008e))))) (q (q (q (q (w 0x366c6f4404d802a 0x20a40e88e971c42 0xf9c40889130da2 0x13ac2d287eb0052) (w 0x23c0268e530232 0xa600a8023008e 0x7447108621020d 0x10d40bb40598232)) (q (w 0x17a42dc89231a06 0xc96285a30736 0x2cb495a87df00ff 0x25ac02c87e90fba) (w 0x192c00a8023008e 0xc047804d0052 0x61c04c871680b3 0x398443c813d00c6))) (q (q (w 0x26608c81d1148a 0x214c40d80171089 0x2b1c26240179052 0x41cc95a819f00fe) (w 0xc3258825102e 0x192c04c801700a6 0x54011808f00b2 0x394c0238029009a)) (q (w 0x5600a80470046 0x1efc00190cf005d 0x8e00a87da802f 0xa600192c523a9) (w 0xbe0018d851415 0x1fb44eb80f1157d 0x40cc6f381bd005e 0x1efc00182b901d6)))) (q (q (q (w 0x41dc93c402f8046 0x11e0f3821b043e 0x13600192c51aa9 0x14e4158d93107d) (w 0x341452d8add230d 0x20e441e88151522 0x2f4c0ef80291b26 0x2f9202cc003258a)) (q (w 0x341452d8eef1dd6 0x16441480b71022 0xc5e981df0d26 0xa546c987e280b3) (w 0x4dc085805300b2 0x1f72029c003258a 0x14c0268bd300f6 0xbc00a80230006))) (q (q (w 0x42c08087ea80a7 0xbc011804d00a6 0x1fa460287ea80b3 0x20ac014884680ff) (w 0x67c8e982048053 0x99c189831705ae 0x1fc014827b15fa 0x77c04380590216)) (q (w 0x54011804d0572 0x1f7400192c500a6 0x56001802317a6 0xa60018bd30fb9) (w 0x8c026801500f6 0x151458e4015805e 0x152c49c40238006 0x3c0448d7a805f))))))) (q (q (q (q (q (q (w 0x24e404b83fe809b 0x5404587c90faa 0x7400185f50f06 0x3242544053802a) (w 0x1446d5840b11ae 0x312c0268223043e 0x333c1cc85f7012a 0x14628980030f06)) (q (w 0x31f47ef86750979 0x265c3a786ab0d5a 0x20dc14a824110aa 0xb641218313110a) (w 0x5407e8fb314c6 0x1e0c00a81150006 0x15dc3f1805300a2 0x14c00a80110006))) (q (q (w 0x2400740118f7e 0x17cc2d18d291f96 0xbc0cd40098006 0xec41940518be6) (w 0x3af408f4053906e 0x1d3c34986150f4a 0x4b9202cc64b0336 0x90441489392422)) (q (w 0x54325805300b2 0x186c8ca81b680a7 0xc00a86932406 0x1ee00687e880b3) (w 0x1440cf8c070fd1 0x1f8432585a50612 0x5400e85770012 0x1640cd40098fb6)))) (q (q (q (w 0x54004801d00a6 0x1efc3f180110fb6 0x144c5de807a8013 0x1efc0cd8015003a) (w 0x166a028c0090022 0x14e49c88ad0e9e 0x20aa028c0510fc5 0xc5c1c588350502)) (q (w 0xcd43498885178a 0x191a03dc0150b4a 0x385c63e91890892 0x20dc42a829504f6) (w 0x1ee00a801d00f6 0x1ea03fc0150fc1 0x1f6c004801100a2 0x3bd435882e08013))) (q (q (w 0x2405440118cf2 0x33d48b140098f7e 0x7493984eb002a 0x365a028c009002a) (w 0xc00a84eb01d6 0x2602880090f7e 0x3f1400e891b106d 0x144670880e80a3)) (q (w 0x155c3fa4051803a 0x1ee0bf857d0b02 0x24028807f0336 0x154434e4051802a) (w 0x23e5cd857d0b02 0x23c45e28b010b51 0x1a4c355893923ea 0xc03f864b0b4a))))) (q (q (q (q (w 0x1e0c53085d6812f 0x5409040998006 0x3a04bc097013f 0xc95a88cb1496) (w 0x25e04b87da8147 0x13544af8f0d051d 0x7543b7881b0c9e 0x2c2c4788d05115a)) (q (w 0x1a4c304825923ea 0x207c40e88851272 0x2de0018015003a 0x2dc00192b50131) (w 0x24028809700fe 0x257c32785968133 0x2f9c58588ad03aa 0x24e4304921f23ea))) (q (q (w 0x26400187eb110a 0x24028809700fe 0x1f6c00a801d0fda 0x28c0408d9c8013) (w 0xa7c16c8a610446 0x17d43c18015256a 0xdfc5e640518006 0x20bc288800c812f)) (q (w 0x204c1dd831f1d02 0xc00a87c901d6 0x26600a80091062 0xc00a831f0f91) (w 0x127458b85928147 0x204c19a8821112a 0x6341dd869301d6 0x2de00180151062)))) (q (q (q (w 0x5dc0e592391231 0xc4c18b81350df6 0x22b444288610892 0xeec19a80b707c6) (w 0x179c2d180eb1026 0x20c40c688351066 0xc07e80150012 0x33a42c28670816f)) (q (w 0x40740fa826104ae 0x18cc245878f0792 0x32043928f648173 0x107405c89390c0a) (w 0x20c405b85470a7e 0x20cc2f383bb0012 0x28c0018015106a 0x543e488350132))) (q (q (w 0x28e00182d08133 0xb4a05bc00305a9 0xc16b40b98006 0x30600182d8817f) (w 0x3e2062c0032589 0xc08640c98006 0x34600182bc819f 0x6a206bc0030639)) (q (w 0xc15c40d98006 0x37600182ba81b7 0x266206fc0030359 0xc52b40e38006) (w 0x3b600189a281d3 0x2b02077c003056d 0xc00340f38006 0x3e60018b52800f)))))) (q (q (q (q (q (w 0x32d207dc00315a1 0xc65140ff8006 0x4260018d708207 0x2342085c0031111) (w 0xc1fc410d8006 0x46e0018d8c822f 0x283208ec0031bcd 0xc7d0411f8006)) (q (w 0x49e0018ca48247 0x232a098c0030e91 0xc38341338006 0x4e600187a2826b) (w 0x41e209ec00323e9 0xc46641438006 0x52e001865c828b 0x6da0a6c00303bd))) (q (q (w 0xc5a041538006 0x55e001901e82ab 0x2f820aec0032065 0xc42e41618006) (w 0x38600180e082c7 0x4120a3c003028d 0xc88241058006 0x5a60018bd282cb)) (q (w 0x3f20b6c0031119 0xc86740fd8006 0xb6001802c82df 0x4b2a0b8c0032569) (w 0xc07b41738006 0x5d600181d481ef 0x3aa0bdc0030f05 0xc12e40eb8006)))) (q (q (q (w 0x60e00181b482fb 0x6ba043c003010d 0xc10941858006 0x63e0018cce8317) (w 0x35520cac00318a5 0xc67d41998006 0x6860018a0a833b 0x127a0d1c0031a99)) (q (w 0xc16e41a78006 0x6ae0018dee8353 0x2f22078c00301e1 0xc09741ad8006) (w 0x4560018114825f 0xff20d7c0030cd5 0xc24641b18006 0x17dc457804c8007))) (q (q (w 0x1f52026c17b031e 0x5ec00a801d005e 0x63e04c808b0bea 0x7a0d9c0090fc9) (w 0x6d60548511001a 0x185431486270061 0x747e292751b2e 0x6d400a80eb03a2)) (q (w 0xc604c818f0366 0x305c33f82b31a4d 0x7445c3890d0f4a 0x9b4104418f8d26) (w 0x5c470e8379123a 0x1efa0dac6d50326 0x281c33940318062 0x6de8af92d11d42))))) (q (q (q (q (w 0x171c6f185cb17ed 0x15343148e03036e 0x1a4c19a8861115a 0x13ac026882b062a) (w 0x2442385c30b4a 0x3f143f180eb103a 0x13601887d30132 0x169400e818f10a9)) (q (w 0x1f4c075881d002a 0xc604c8031009a 0x218445683171561 0x3f417f404d910a) (w 0x13413781cb031a 0x6cc0458511066a 0x2647e2819b0062 0x3f143f180eb0fba))) (q (q (w 0x540d7408b8132 0x39444b281f4835f 0x2d8c20e41b78bbe 0x2284117854d0086) (w 0x5c40db861b0c6a 0x1f140d786d50326 0x1f2c55291bb00b2 0x179c02f8fc50faa)) (q (w 0x22c3e885a302ca 0x1fac0d980310132 0x17e09e88848063 0x4c2045c96105c1) (w 0x7d475082431b8e 0x39442ef86050392 0x179c2d1801502a6 0x5401787e08133)))) (q (q (q (w 0xbe00f85f502f6 0x1f8402c818f0fd1 0x7c01780150b4a 0xbe00a823c803f) (w 0x1443ee401f803e 0x2f0458a4051803e 0x74400886b905ce 0x16619d81548023)) (q (w 0x2a943f4850f0022 0x13ac00f81b30336 0x16c410401180a2 0x22a02dc0150b4a) (w 0x7c02d81d100be 0x16e01880510022 0x107c8e08097111d 0x22841178043083a))) (q (q (w 0x10e04c861b0c6a 0x5948dd806f23e2 0x2440d88110b46 0x73c81a405f89d6) (w 0x22e03791f10116 0x1bc09b8af30369 0x20a4045832d1052 0x25e00887de8117)) (q (w 0x168c27580090085 0x1bc8f891bb02ca 0x1fc02f808b012e 0x7c028801100b6) (w 0x13ac0cd80310366 0x463ed87eb005e 0x10fa00fc1710171 0x452018c1d10c3a)))))))) (q (q (q (q (q (q (w 0x3a8c00840438042 0x4402c8d0480a3 0x8ba028c7e900a2 0x10c028405b81ba) (w 0x1abc008864b002a 0x843ef40438366 0x1c640c38b308043 0x17e139873a80a3)) (q (w 0x17c4ee81cb0e75 0x311405a405180a2 0x1b6401088290a1e 0x1534008864b06ba) (w 0x19c78683ee80bf 0xad402f89df0002 0x166c29285270d02 0x39c3b487731ece))) (q (q (w 0xdac18b92d102f2 0x21848da86251dba 0x13ac35785a5115a 0x366413d83350366) (w 0x600886930086 0x543f080310fd1 0x84018c0110086 0x4432581b30d5e)) (q (w 0x19343278a308043 0x22b48cf861b17fa 0x1efa02fc6931fb6 0xce402840678152) (w 0x29ac033806f00be 0x2401885a30042 0x4008804309d6 0x26068800e8003)))) (q (q (q (w 0x604f8001005d 0x64c45a84cf06f9 0x1f6a008c6d302e2 0x17d402340018002) (w 0x5441a87c918fe 0x40cc819502f6 0x66409781268043 0xc6899802f8002)) (q (w 0x11c09340218042 0x5ec00a88350bea 0x10e00081950332 0xcb417981e101c5) (w 0xc4c09d810f06d2 0x840008087032a 0x28040f0821a8043 0x542fa8d97053e))) (q (q (w 0x84000819502f6 0x10c0179009005e 0x20bc60283ba8043 0x40a68833005e) (w 0x8601880150042 0x78410c923b01ed 0x544098a01050e 0x40cc819502f6)) (q (w 0x24e200ac0310042 0x52a010c693011e 0x31c01087cd01fa 0x4043835d0b4a) (w 0xc58387cc8043 0x46d4256832d1fbe 0x2ba4010827b04ce 0x4043807f20de))))) (q (q (q (q (w 0x36e45c64021802a 0x54000814d108a 0xbc8f392e8805f 0x1c840108b7f01be) (w 0x2ba483787370e76 0x403f80870b4a 0x3fcc6bb4021802a 0x296400080db023a)) (q (w 0x400180f1065a 0x86010835d0f7e 0x36e4975835f0099 0x1c8406f873b171a) (w 0x16943558b7f0e6e 0x848378ae90d26 0x54000808700fe 0x9ec9758b8c805f))) (q (q (w 0x1cec39080df005e 0x2ba48378b7f0e6e 0x1fc04385a50042 0x1f8c04f80150002) (w 0x867e2807e802b 0x67200ac7dd002a 0x36c3f180150206 0x1f6a000c0210002)) (q (w 0x563f487dd001a 0x68c010c16b02b1 0x12fc1508bdd02ae 0x4346ba850d02de) (w 0x55c010402f8002 0x54927802b02c2 0x5bc25f8d75005e 0x1fac3df810d0a1a)))) (q (q (q (w 0x17b40fe40158fc6 0x5600a87e08043 0x400380570fb5 0x563f280150fba) (w 0xae8dc92e90e75 0x3a00bc6af002d 0x4bc6c2814501f6 0x406d8017000e)) (q (w 0x60c05b402f8fc2 0xbc00a4031819e 0x4b40a540158fc6 0x4bc018800f0192) (w 0x543f2402f81b6 0x3c08587de802b 0x35e2018c129024a 0x49407f800f02d6))) (q (q (w 0x12fc6ba8cdf0252 0x1434074810d02de 0x19457787e88087 0x10c35780350fb6) (w 0x1efc01880150f7e 0xebc2a691fc8063 0xdfc018898d18fa 0xc600a87bf01d2)) (q (w 0xcd428588f70ff1 0x5fc4ba87db0fbe 0x9d4574802a806b 0xd423b8c5b1576) (w 0x1f8400a803102fe 0x563ee87e50fc6 0x40178007002d 0x1f8c3f080150fca)))))) (w 0x2b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,118210252169369),(2,2089175),(3,1026874047126118425),(4,12013584516),(5,38387195256955056685654074),(6,65289926931155452428738601),(8,140202833616936),(10,1008911878170787924),(13,21103766332862907852124274679737696302),(14,2089172),(15,12953469076),(16,8892371093252916584593),(17,123709555384530),(20,14295687232),(22,120960776315013),(23,968391030759415848),(27,4169319985165457760281),(28,968380035039068307),(29,314470623701852423931210047512),(30,34155696570824331819819033),(31,72845750584600684364242984),(34,77077913344504815601451168),(36,311995045780855014052382294057),(37,311995046039271561770748526633),(38,4685977453959947206702),(39,968384433085423656),(41,572019281123352638),(44,69823283847223),(45,12013912236),(46,8892348548311711268936),(48,1819488338009464854),(51,524312),(52,14295769252),(53,7933045760948068098065),(54,14295531667),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(58,1013427027636813924),(60,79723788034088),(61,572010484694786073),(62,84121834545192),(64,110510113611816),(66,2555860939762329313879236085735465),(67,12281454625),(68,84121834528808),(70,596755108982805375526905102376),(72,14294974488),(73,3579060199205053472785),(74,110511187370024),(77,67077122334797),(78,1581080),(81,12617924772),(83,1260140483446275300565345044389054373121359913),(84,1253440),(85,123155503390753),(86,628938526804151431476477583400),(87,279805582297411218033504231448),(88,123708011053110),(91,11946721428),(92,12617924756),(93,959377232287178792),(94,19731978312440815498382849707136428345121126416400),(95,103366039732372),(96,12617810068),(97,15101239382),(98,1745045),(99,118209782145048),(102,4169423581151026929681),(106,8301994210400779878512),(107,173727132655674),(108,160531382312964),(109,1499315),(110,1532083),(112,100615582826644),(113,1548462),(114,855784546461147176),(117,1581209),(118,11946795156),(119,1787960941527588882),(121,68916889244808477935108256),(122,123709488177236),(124,14295646382),(126,1253525),(127,108314513014918),(128,4169401057655331823641),(130,1013427027905683609),(131,4648867767190615801878),(132,117108324352147),(136,4169356017261548478489),(139,8117526774615044055174),(141,972895727750684819),(143,9933037669),(144,1736830),(145,140200013987863),(147,1220742),(151,118209782013992),(153,1540243),(154,1143996227424780312),(156,15101255893),(158,69823216721975),(161,990909030104334489),(162,14295728275),(163,959350843404001413),(165,105565398417556),(170,69823283847214),(173,968384431541919784),(174,117110270623897),(175,69824290562116),(177,106115153920072),(180,14295769271),(182,123709756711065),(183,14295441557),(184,1581245),(185,12550701204),(186,2361462498150515417095),(190,779210706599968913),(193,11074052136),(194,11611185192),(197,118209782341785),(205,1032278),(208,117110606323865),(211,123708548259880),(212,123709554892936),(213,6752197443848728223785),(214,1085495065156059176),(216,990895284061208709),(221,105561572687936),(226,1026915284114505769),(241,96218475716648),(242,127005338427432),(244,127005875298344),(249,391843406902665221),(250,819750800901324841),(263,100064014549046),(272,1044931881714384936),(288,126452293746774),(303,123153758814294),(322,59380540940324),(323,106114751782952),(324,1085494515534463016),(326,8892344059559652221088),(330,109959619199048),(332,70126220946839223790018693),(335,132504104607784),(340,132506252140608),(351,4827787959670909586842256069435400),(353,314473645795076566464636239904),(356,38387896215219308369395773),(357,125352782102614),(373,57733181580107307199561768),(379,1819557058157355049),(392,5608319145300522631185),(401,132506789158952),(419,567488191557713966),(421,140200686117036),(440,117659958190103),(456,11953868503918762827785),(466,123709353959571),(477,14228111444),(478,69825901289551),(507,3542202751401538994252),(512,572010484225024017),(515,1148550411231813822),(524,68916741670850387210453124),(525,2555860939762476932879918140325961),(530,6815166954715680652491025927381025),(542,2089046),(554,15101239449),(570,53331481591825),(584,123709689569481),(628,132503634845841),(636,47834259382294),(670,689131016531525672),(688,463924644199129120),(696,801724851949150269),(711,47832446869511),(727,55531914502217),(730,59380405968901),(759,132506789404712),(760,128108608430120),(850,311994743623349229471658328089),(877,463926289104052231),(881,38084963779533401053650969),(884,26105823278),(885,222652312633348),(892,3350793),(921,26374258734),(923,26575585326),(925,27112456238),(926,27448000558),(927,6778691661),(931,222657145061452),(955,59380540940356),(956,3318097),(966,1148541615004664012),(978,69825901109295),(979,110510717607976),(1072,8523595838),(1084,47832447057945),(1087,572017630178107414),(1088,423386197889835033),(1090,1040444),(1098,977365238222061640),(1103,69823436044574059461533828),(1104,8523726942),(1106,7951016559375078141905445860212782),(1110,8523726910),(1112,8006706667240404090934),(1119,1013427027905683604),(1122,405366852517576750),(1137,140200551833772),(1139,8892235973167118614568),(1140,56631627382820),(1144,69825498669118),(1155,2988701341749629755430),(1156,972894631259349140),(1157,65289410570967669760229521),(1158,571992890495352870),(1163,2555863417153749640113457493278761),(1166,900803498021822473),(1180,1040492),(1196,55531042127945),(1199,218254266122244),(1204,1080989268317151304),(1211,8412616117598292582454),(1216,9445818460806795624557),(1218,4169401049959085973529),(1235,9408924972660919164967),(1237,38387896282777701094899777),(1241,391851654649405462),(1242,8523751525),(1250,932347388990988431),(1258,972895731307806868),(1272,279253416218378244),(1276,972895730301067411),(1277,631422266376505425373113540633),(1284,1153045212618424494),(1302,972888031169290373),(1335,508966136420106257),(1342,4685977453959947149334),(1347,117659959222405),(1372,30528992912474685042966564),(1377,9408924968811891458255),(1383,7047444454062500708488),(1385,27203930345656096844718084),(1396,69823350923296),(1397,1787959290313760772),(1406,508942496047636512),(1411,69825498669088),(1413,34088551653395),(1425,53881573171255),(1430,12953329680),(1431,328785314934104086),(1432,40134926139417),(1434,62129185767492),(1435,69826572492860),(1452,69825297129531),(1459,53329065615377),(1461,33853243727977340482420752),(1471,22542136057861),(1478,222656808927236),(1481,132503634845736),(1483,220698924347031577),(1488,59380406452284),(1495,77078245412924138787963070),(1498,72845750562080487002808360),(1506,572024229395554366),(1510,6107603012),(1518,68916741670855888258367620),(1523,1783495277937418316),(1526,62129185620016),(1534,884827),(1548,14631403599),(1550,463926291318824992),(1558,2555860939762476901350322098241609),(1560,6778691589),(1569,574472188349523076264823423111),(1574,6778691657),(1579,1148550411634614491),(1593,4095641094161963606038),(1608,1153027620096917649),(1643,69521425955105633276846121),(1648,572010484829003801),(1651,436884902143926289),(1658,572010484829003831),(1670,120960776315027),(1686,8892253978219376681096),(1691,70126220906302428560302216),(1722,14832804046),(1735,8892371075659052679208),(1739,117661972824128),(1760,47833453633555),(1767,47832447000584),(1770,51682885181459),(1771,1085491219550249153),(1776,47832447107091),(1778,13503584176538181550119),(1780,423386197419933721),(1782,314466089602835076863066824728),(1787,4685900884520682864686),(1800,8892402627796626940069),(1808,495452587550908438),(1813,67103352950413652806238343),(1818,572024230469533775),(1826,990909029500002437),(1833,391853303446970393),(1835,3800484190580187258921),(1841,4685972942113311342617),(1845,4827785482278566801817606686490711),(1846,77380144857960215316136109),(1857,391851654649405465),(1861,25993934493259411985842180),(1862,436884902143983641),(1872,8523710524),(1888,55531444805705),(1890,463926292795170823),(1911,222109872169023),(1916,636374026570292702559656329352),(1917,29319956398884815936897070),(1921,56631426015279),(1925,4649065948117497135180),(1929,110621361578704934185320486),(1936,7248289851),(1937,12953329760),(1940,53331683188761),(1952,9408924972109151125670),(1966,9445881521099398504638),(1993,77380660758732454125559833),(1994,10805780496),(1996,35738289135648),(2005,508942495712141344),(2013,1085491218207924384),(2018,712789),(2030,508963389318815791),(2033,62129655373872),(2056,132506252427473),(2062,1085494517682479270),(2068,100061396803607),(2071,4685878361574743744575),(2072,391835709717291015),(2087,70125556787483129102409863),(2089,4649079462213773115438),(2092,8228238769199743402124),(2100,7637744768020833730696),(2103,571992889958408224),(2113,328798509677707281),(2115,88512363937800),(2120,53332421566486),(2123,55531042086985),(2130,1842020079102066713),(2141,463922444773285961),(2142,69825498636335),(2153,508963389520404559),(2161,571996308270952321763145040020),(2163,117112150016204),(2169,436896996973273113),(2189,1837530777152921681),(2199,62129789771824),(2210,55530505183240),(2216,110511187370000),(2225,117661972742198),(2237,508967237810921513),(2238,7584129084),(2252,67076719624269),(2255,4685905389770248912958),(2258,53332421566544),(2259,508960090314432585),(2284,8302034749398523125920),(2285,4648867770489754763286),(2288,120411020501140),(2289,990910679573217433),(2291,53332018831392),(2308,62129320009796),(2316,14295408774),(2360,123709353959557),(2365,596759038582136548216446255279),(2367,123708011634800),(2381,35738087776288),(2382,33551454981413505637761079),(2398,972894631259349145),(2411,70126220951342271513641092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f7c2008f9502b5 0x1efc3498c4d178a 0x5e00083350fce 0x1f7c84b8ded12b1) (w 0xec3d587e90042 0x1f6c19a801719ce 0x43df87eb0fce 0x1cfc8cf4017802a)) (q (w 0x5c3f240219d82 0xcd44788052802f 0x5e3f287db002e 0x5400b807b0fc9) (w 0x5d44af40178fba 0x221439f813d17ce 0x4f4585402b9862 0x382015c8850056))) (q (q (w 0xc63df812b01fa 0x15f201ac0010fcd 0x31345b5403b810e 0x3ca48f38401136a) (w 0x2c1c01d85570fce 0x540188001010e 0x1f8c3ee87e5002e 0x3c0c180c0802b)) (q (w 0xc60a29219002f 0xee04081e311cd 0xec021c11f0fd5 0x3740c2822f0fce) (w 0x60c00780c50172 0x40b8813300d2 0x1b5c77c8220808f 0x2cb464880790166)))) (q (q (q (w 0x11c3ef806b0f56 0x8bc007828703c6 0x2e40c2818301ba 0x31403481710266) (w 0x5a023c4bf0d5e 0xe40074017828a 0xe609781850306 0x5404e80470fc1)) (q (w 0x7e062801e808f 0x272023c0470fc9 0x11c00a8051800e 0x52023c7e50002) (w 0x4f44304053813a 0x1f9c34986ab0056 0x14c00a800106ba 0x49c060402b808e))) (q (q (w 0x5c43ed812f0072 0xae3f280150056 0x35a01cc00100a1 0x2bac2d3874d1646) (w 0x467c4f88527179a 0x30c4353813d10c2 0x11e39f8693110a 0xac00a80390fc9)) (q (w 0xec11740158fc6 0x7c00b818501ba 0x5e062806902e2 0x343487383cb001d) (w 0xfc7228bb523c6 0x16c07c402b8a32 0xe62f78289035a 0x2c3bc84250af9))))) (q (q (q (q (w 0xcc431391991dde 0x1a4c2aa88611142 0x1f7467080148017 0x28b40b5802c8077) (w 0x4af460c89aa805b 0x1f0c458800b23c2 0x133434985551012 0x41f180c519ea)) (q (w 0x466485e82c2807f 0x2002028c5550d26 0x3a84005801b007e 0x14404383611012) (w 0x42f44308b592332 0x1a4c00a855519ea 0x94c0aa400b8002 0x155400588611142))) (q (q (w 0x14400a400b802a 0x2e01d800a8037 0x33d400d808722c5 0x2c6cb801509d6) (w 0x712005c01509d6 0x1a345ee401b81da 0x1a4062801f0306 0x218200fc5210002)) (q (w 0xd742aa90bd02aa 0xb22005c0150016 0x155471a8b3717fa 0x5401a86070d26) (w 0x6ac404400b8016 0x5600088190f9e 0x21fc4d98c7314f9 0x1f9201dc119066a)))) (q (q (q (w 0x12dc55c400b8016 0x1bac07781a50d02 0x13e403783c2807f 0x44c25c8dc1027e) (w 0x5b48714051a062 0x14e28884bf02de 0x2c09c84550f95 0x38ac08d853c80af)) (q (w 0x144407e818d0352 0xcd400588610a9a 0x1f7c196802080b7 0x1f8406d804f05de) (w 0x2c2bb87db018e 0x1f8c02b803500b6 0x4c0198e8a809f 0x72c1048205121a))) (q (q (w 0x340268a7d04de 0x170c66b400d866a 0xcb4430804d0a9a 0x41bc001818b05e2) (w 0x144406d80870256 0x144400687db0016 0x1efc3f1804f0016 0xfda001c7bf0152)) (q (w 0x112400585770e7e 0xcd401a88ad10c2 0x3409c87e0801b 0x3d4005400d8016) (w 0x2e4c0c181728027 0xce093808d001e 0x49c019812d0159 0x4bc005850f0d5e)))))) (q (q (q (q (q (w 0x200a019c35d0fb6 0x1f82026c00b0272 0xbe1ae804d005e 0x84760815f205d) (w 0x2c2bb880112ee 0x2312026c0010e7e 0xe1c760833702be 0x2c2bb87df0042)) (q (w 0x1340438ae90e7e 0xd4019802f009b 0x1b6c5c6402f801a 0x27e434492d68067) (w 0x17b414c83cd113e 0xcc3f4404f8a1e 0x41bc5bf873b009e 0x4c3ed808715d2))) (q (q (w 0x30c3f040338016 0xcc026804f8016 0x3401a8003005e 0xa7c4c08938801b) (w 0xc8c3ee800b0daa 0x11a017c00b093a 0x4c017800b0aee 0xe01a800d0006)) (q (w 0x15dc3ef80590041 0xc02780350016 0x343ee4003801a 0x5c41468a08801b) (w 0x2c14f86d50326 0x34058800a8027 0x363a001c7e30006 0x4fc1b5805504da)))) (q (q (q (w 0xcb4178810f010e 0x3606d81e905da 0x1f82001c0030fd5 0xc0058fc508aa) (w 0x172c74140218f7e 0x21fc19a8e6314fa 0x1f7400190290fb6 0xce01d8002805f)) (q (w 0x12dc6ea80ef0d01 0xef44628df70e6e 0x1fa42cf809b0f4a 0xbc043800d15d2) (w 0xc349803306ba 0x4c017400d806a 0x4c154800a8027 0xfa006c021001a))) (q (q (w 0x26c1de8df71baa 0xc34980350b3e 0x257a009c73b0e6e 0x4c01dc05116fe) (w 0x40c439e87370ed2 0x1da401d40138006 0xee818873d0e6e 0x21c8378ae90025)) (q (w 0x841ae802f0066 0xe444744013801a 0x1d8437581a5040e 0x19a010c73d0e76) (w 0x8e40e240338026 0x1a3401fc1b1017e 0x5c46eb817701e6 0x15dc7918545018a))))) (q (q (q (q (w 0xbe017800b0002 0x1f72023c74700c1 0x2e017800b24fe 0x4062803f02ed) (w 0xcc00587e0805f 0x340018fc50026 0x3cc346802e8007 0x400d80b68017)) (q (w 0xe00187ea801b 0xe00189b50069 0x4e374871d01b1 0x1a34271851501e5) (w 0x15140628193005e 0x1d200dc00102e2 0x143ea402f818a 0xc78940338f96))) (q (q (w 0x136001819a807f 0x2b4a019c0030065 0xc452404f8842 0xc3f640518e66) (w 0x5ac1e580fe80af 0x121c0158bb5081a 0x2ec04a91e1083a 0xc8c0628519257a)) (q (w 0x11d477d857c8057 0x167c94d8c1d0ac2 0x1fac01587be80b3 0x3c8400c801280b7) (w 0x181c59a82851fba 0xeec2cf805b0027 0xc02680351f8a 0x1660c0805880b7)))) (q (q (q (w 0x42ea02dc05b0fbd 0x119423b8c2d0836 0x167c2d7805900e2 0xeec02d80910006) (w 0xc01a804d1f8a 0x3543f240598fb6 0x4c00190f3018a 0x43cc37187df0b3e)) (q (w 0xeec02c87db0006 0xc02680351f8a 0x36c1aa80e48027 0x36c02b80f900b3) (w 0x4e00181210026 0x16602c80db01f1 0x49c43d38c43001d 0x3141d291e11212))) (q (q (w 0x40746ba811680b7 0x3343f5405f9e82 0xac3f281890f56 0x1efc00981a70176) (w 0xae02b87db003a 0x7940b382bf0fbd 0x3c07181490212 0x22403e80310832)) (q (w 0x17bc318803900aa 0xe6000801d02de 0xe400080430fcd 0x5bc01580130fd2) (w 0xae3df8057003a 0x13ec0e483af1e81 0x4644fd854d1bd2 0x1f9428a805a8073))))))) (q (q (q (q (q (q (w 0x743f485f121e6 0x15c02680130fb6 0x269c27d40438056 0x17bc4fd854d1bd2) (w 0x11bc78540558232 0xd8432d8fe31102 0x21e4356800306ca 0x43f387eb0c0e)) (q (w 0x1fa402a90f30fbe 0x13402180570026 0x72015c7db0056 0x10e001885300b2) (w 0x2dc17580412431 0x7447181850146 0x7a417882ed00ae 0xac06d80130086))) (q (q (w 0x6b41a540138fba 0x5c401883750102 0x5c00f402b8646 0x1b44015401781d6) (w 0x15c00987df053e 0xae00187eb0776 0xeec01a80c5023d 0xae001802b0063)) (q (w 0x1400980eb003d 0xeec1f1857700ae 0x211a00fc0030056 0x4c02b8011002e) (w 0x7c1dd8057000a 0x4600180310006 0x2e8459a867d23b5 0x72009c0030c0e)))) (q (q (q (w 0x4602b8011099a 0x14200bc0030775 0x242a00fc333065e 0x339c08787b30312) (w 0x167c0e8801f05ce 0x49ea00fc0111046 0xf2482781f504ae 0x7c12085ed203a)) (q (w 0x107421d84870c6e 0x208c28c91e1257a 0x400280c50376 0x41a00fc0030022) (w 0xc0e882e71e06 0x45440a8402b8022 0xc67ca8519018a 0xcbc33c809b0041))) (q (q (w 0x43c17382e50666 0x37843ee80930062 0x1f7c0088ec503a2 0x8600b8035003e) (w 0x1063ee80930021 0x1fa48a885ed1a6d 0x3148f0841d090e 0x1043ef8519257a)) (q (w 0x5c01a801f0042 0x1f9402b87eb0f7e 0xb200fc7db013a 0x62406540218a32) (w 0x3e413080210f62 0x9e4008816f001a 0xc4c043836d04da 0x5bc00680250342))))) (q (q (q (q (w 0xb6008815d01b6 0x68401680211021 0x3ac0a5800d028e 0x5bc07688e305da) (w 0x7c06d8057002e 0x476200fc7bf0022 0x5b408284910f1a 0x40440224021831a)) (q (w 0x5b40c680211056 0x7c02b8577112a 0xb6346800c803f 0x7e00b801f0f7d) (w 0x400890f3000d 0x38842e2802a8083 0x17b4015c7e91f26 0x400880070232))) (q (q (w 0x10c01c802a8087 0x46402087dd0da2 0xae0008011000e 0x1f6a01ccb670021) (w 0x1f9402b801f0056 0x2e5c746402b8fd6 0x36c0e482f5065a 0x106008810f02fe)) (q (w 0x10401f90a50f41 0x1c3f3817f183a 0x17a01fc0010022 0x1747a0868907a2) (w 0x8ba020c0030fd2 0x3844375820505ee 0x50405f8063033e 0x1040e481ef01c6)))) (q (q (q (w 0xfc3f486310bda 0x36c01c87ab0942 0x15c062817f2062 0x4400f80070226) (w 0x7c0bf813b0002 0xac0b187dd0056 0x7e3ef87e50fd6 0x8c45f8ac321cd)) (q (w 0x7c28a80c50a8a 0xeec3ef87eb00ae 0x41645d7401f8006 0x50c34f83ab004e) (w 0x5bc6ba841d21ce 0x2944e240278002 0x9c247906901a6 0x3a013c4e91a5a))) (q (q (w 0x3e041807700da 0x123c6ba90e70285 0x99405080d30756 0x34b40138357159e) (w 0x5bc0b984e9001e 0x24006400f8002 0x26008808300ee 0x712013c16f029d)) (q (w 0x240138a8702fa 0x24c7ca87ab001e 0x2143df87e902de 0x10f41f1800506ba) (w 0xc00080110fca 0x2602b801f0fb6 0x2e00880010015 0x9843d58f950195)))))) (q (q (q (q (q (w 0x941b682ed04da 0x15c484188e3028e 0x8dc0a5800d01f2 0xd740ae81a1033e) (w 0x44062808701b6 0x15c00f80090f7e 0xdc40558b2e8013 0x7c0028011026e)) (q (w 0x7a006c00900ae 0x3400880871662 0x3603380098012 0x3e0088e530fb5) (w 0x7c00680050fc6 0xeec004802900ae 0x112002c7eb0006 0x5b428b9011031a))) (q (q (w 0x1402b80170f7e 0x13a448e82088013 0x7bc1178e6d04da 0x1a842a68e6b0392) (w 0x3d74365841d0d06 0x1b3c06d863118ae 0x132006c011080e 0x3e004801f001e)) (q (w 0xb6c3f486a50fcd 0xea012c0010006 0xcb47cc836b04de 0x13401285c3001a) (w 0x7c004813707c6 0x140078057010e 0x48c843400d8022 0x4403787dd1f76)))) (q (q (q (w 0x24006800f00ae 0x163f58005003e 0x3f8c239929d008d 0x45ec18b810f17fa) (w 0x45f4018860717da 0x4413d87bf0fce 0x1f9405780930002 0x16d403940098022)) (q (w 0x37947d582090b1e 0x1d1c37c879f0c5e 0x2ff47f184732236 0x209c4b48bed22f6) (w 0x9ec32580af0012 0xc00887e5009a 0x2600287db0002 0x440008101000d))) (q (q (w 0x3401e825e801b 0x83a006c0030022 0x4400688070202 0x64027400d8006) (w 0x48241428bed17fa 0x1f3c01990d30c0e 0x9ec1b683130342 0x440008087000a)) (q (w 0x3f8c1299052801f 0xdac30383170caa 0xd74007801515fa 0x21c16d800504f6) (w 0xeec00880030012 0x843df40098006 0x5c3ef80570012 0x4003825e8013))))) (q (q (q (q (w 0x210a003c0030022 0xbe416d81010092 0x21c57e827b06d6 0x40018011000e) (w 0x24006c005001a 0x5e01e87da801f 0x440028577009a 0xba00cc00f0012)) (q (w 0xbe41a38253225e 0x4413d836b06da 0xb6c002800f0006 0xdaa00cc019010e) (w 0xf440080870096 0x644138969052a 0x9ec325800f0aee 0x440018009000a))) (q (q (w 0x2600183bb0002 0x3e00180010595 0x1f9423b827b17da 0x29c40440198022) (w 0x9ec8d28bed0cb6 0x44004800508ee 0x143f280190002 0x2fb400a40198012)) (q (w 0x1423b827b06ba 0x6416d80110012 0x214a006c00d0fca 0x2754029837f0eee) (w 0x1f5409a88410a2e 0x56001800f0776 0x52005c5450015 0x340078607087a)))) (q (q (q (w 0x72c4834015800a 0x145c94e9053017a 0x3c84537857702de 0x181c7f1865b22f6) (w 0xc0088e5704f6 0xc4c00540198f7e 0x1f0c3d6819722fa 0xf8c13d8a6f0032)) (q (w 0x5401a80110c0e 0xeec0068009000a 0x414c8bd40158006 0x7440e58f21006e) (w 0x1bc13d820f0412 0x3c00880030c0e 0x442bb8016801f 0x240028015001e))) (q (q (w 0x644005400f801a 0x115418883130f52 0x21c1f1827b06da 0x3400480050022) (w 0x2e001800f0776 0x2c0438b310021 0x19c004c009001e 0x3600487dc8017)) (q (w 0x3f8c0f9847315a5 0x44002860717da 0x41c1008dce801f 0x24009800f04e6) (w 0x4400281192122 0x1c3f2800b0006 0x3e3ed80350016 0x361dd81690019)))))))) (q (q (q (w 0x2022007c00f0006 0x4008800b1ca6 0x181c8a289168003 0x11dc4c283b70002) (w 0x2c088806f234e 0x60018011000a 0x1bc0008dcf100d 0x44005800f000e)) (q (w 0x8a000c003001a 0x14540629271005a 0x2400d80111022 0x4400180010776) (w 0x13472987fe800b 0x44004800b000a 0xc00083bb0036 0x1334001800d0022))) (w 0x400e80568003 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  intro h10 h14 h15 h22 h28 h44 h46 h52 h58 h59 h60 h62 h64 h79 h92 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4053,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1862,(R Z2698 u124 124)⟩,⟨Z177,(R Z1203 u22 22),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z499,(R Z1470 u157 157),(R Z2219 u123 123),Z3424⟩,⟨Z797,Z1723,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3750⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),(R u37 Z1906 37),Z2813⟩,⟨(R u78 Z284 78),Z1227,Z2056,(R u121 Z3144 121)⟩,⟨(R Z538 u15 15),(R u78 Z1529 78),(R Z2274 u124 124),Z3491⟩,⟨Z897,Z1755,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u37 Z1961 37),Z2852⟩,⟨Z373,(R u121 Z1277 121),(R u121 Z2096 121),Z3252⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1576 u15 15),(R u78 Z2362 78),Z3546⟩,⟨Z929,(R Z1787 u33 33),(R Z2593 u122 122),Z3922⟩⟩,⟨⟨Z154,(R u85 Z1167 85),Z2009,Z2891⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2164 u122 122),Z3318⟩,⟨(R u78 Z650 78),Z1609,(R Z2408 u15 15),Z3641⟩,⟨Z967,(R Z1817 u97 97),(R Z2644 u123 123),(R (R Z3970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1868,(R u62 Z2767 62)⟩,⟨Z181,Z1215,Z2044,(R u121 Z2942 121)⟩,⟨(R u78 Z503 78),(R u85 Z1487 85),Z2250,Z3430⟩,⟨(R u78 Z814 78),Z1727,Z2473,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z2824⟩,⟨Z289,Z1232,Z2061,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z547,(R u78 Z1540 78),(R (R Z2299 u46 46) u173 173),Z3500⟩,⟨(R (R Z904 u17 17) u22 22),(R Z1760 u97 97),Z2548,Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R Z2858 u117 117)⟩,⟨Z399,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R Z3260 u123 123)⟩,⟨Z600,Z1580,(R u78 Z2373 78),Z3598⟩,⟨Z936,Z1797,Z2610,Z3929⟩⟩,⟨⟨Z158,(R u85 Z1171 85),Z2019,Z2906⟩,⟨(R u65 Z447 65),Z1381,(R Z2169 u122 122),Z3323⟩,⟨(R u78 Z711 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2414,Z3651⟩,⟨Z971,Z1825,Z2676,(R (R Z3974 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z1022,(R u37 Z1875 37),Z2792⟩,⟨Z185,Z1219,Z2048,Z3105⟩,⟨Z515,Z1496,Z2256,Z3449⟩,⟨(R u78 Z818 78),(R Z1734 u33 33),Z2482,Z3774⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z2837⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1245 57),(R u57 Z2067 57),Z3226⟩,⟨(R Z559 u79 79),Z1557,(R u101 Z2311 101),Z3506⟩,⟨Z921,Z1770,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u101 Z1986 101),Z2875⟩,⟨Z403,(R (R Z1336 u92 92) u122 122),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),Z3299⟩,⟨Z613,Z1588,Z2385,Z3606⟩,⟨Z945,Z1801,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3933⟩⟩,⟨⟨Z162,Z1188,Z2024,Z2910⟩,⟨Z488,(R (R Z1391 u92 92) u123 123),Z2185,Z3328⟩,⟨(R u78 Z719 78),Z1642,(R Z2430 u79 79),Z3668⟩,⟨Z981,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2683,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1036 u92 92),(R u101 Z1891 101),(R (R Z2804 u117 117) u126 126)⟩,⟨Z191,Z1223,Z2052,(R u57 Z3117 57)⟩,⟨Z522,(R u62 Z1507 62),Z2264,Z3473⟩,⟨Z822,Z1750,Z2486,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),Z1957,Z2841⟩,⟨(R (R Z350 u69 69) u79 79),(R u121 Z1265 121),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z570,Z1566,(R u101 Z2322 101),Z3522⟩,⟨Z925,Z1774,(R Z2588 u122 122),Z3911⟩⟩,⟨⟨Z149,(R u85 Z1157 85),(R u101 Z1996 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z417 1),(R (R Z1340 u92 92) u122 122),Z2147,(R (R Z3312 u124 124) u126 126)⟩,⟨(R Z617 u92 92),(R Z1603 u79 79),Z2394,Z3613⟩,⟨Z956,Z1811,Z2630,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z173,Z1199,Z2029,(R u57 Z2925 57)⟩,⟨Z495,(R u21 Z1449 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3359⟩,⟨Z777,Z1656,Z2444,Z3694⟩,⟨(R Z988 u81 81),Z1846,Z2692,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,Z1865,(R Z2699 u124 124)⟩,⟨Z178,(R Z1205 u22 22),Z2035,(R u121 Z2939 121)⟩,⟨Z500,(R u85 Z1475 85),(R Z2220 u123 123),Z3425⟩,⟨(R (R Z798 u14 14) u15 15),Z1724,Z2462,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u92 92),(R u37 Z1908 37),Z2814⟩,⟨Z285,Z1228,Z2057,(R u121 Z3150 121)⟩,⟨Z541,(R u78 Z1532 78),(R Z2275 u124 124),Z3495⟩,⟨Z898,Z1756,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u37 Z1969 37),(R Z2853 u117 117)⟩,⟨(R Z376 u136 136),(R u121 Z1280 121),(R u121 Z2100 121),Z3257⟩,⟨Z592,(R Z1577 u15 15),Z2366,Z3547⟩,⟨(R Z930 u81 81),(R Z1788 u33 33),Z2594,Z3924⟩⟩,⟨⟨Z155,(R u85 Z1168 85),Z2011,Z2901⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2166 u122 122),Z3319⟩,⟨(R u78 Z651 78),Z1614,Z2409,Z3644⟩,⟨Z968,Z1818,(R Z2645 u123 123),(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1869,(R u62 Z2770 62)⟩,⟨Z182,Z1216,Z2045,(R u121 Z2943 121)⟩,⟨(R u78 Z504 78),(R u85 Z1488 85),Z2251,Z3443⟩,⟨(R u78 Z815 78),Z1728,Z2475,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4110,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R Z2829 u53 53)⟩,⟨(R u78 Z291 78),Z1235,Z2062,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z548,(R u78 Z1543 78),(R u101 Z2304 101),Z3501⟩,⟨(R (R Z906 u17 17) u22 22),(R Z1761 u97 97),Z2551,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u37 Z1974 37),Z2859⟩,⟨Z400,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2112 u97 97),(R Z3262 u123 123)⟩,⟨Z606,Z1583,(R Z2376 u126 126),Z3599⟩,⟨Z941,Z1798,Z2613,Z3930⟩⟩,⟨⟨Z159,Z1180,Z2020,Z2907⟩,⟨(R u65 Z450 65),Z1384,Z2170,Z3325⟩,⟨(R u78 Z713 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2416,Z3661⟩,⟨Z972,Z1831,Z2677,(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,(R u37 Z1879 37),Z2795⟩,⟨Z186,Z1220,Z2049,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z516,Z1500,Z2258,Z3469⟩,⟨(R u78 Z819 78),(R Z1735 u33 33),Z2483,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4117,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z2838⟩,⟨Z332,(R u57 Z1248 57),(R u57 Z2070 57),Z3231⟩,⟨(R Z560 u79 79),Z1558,(R u101 Z2313 101),Z3517⟩,⟨Z922,Z1771,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z404,(R (R Z1337 u92 92) u122 122),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3300⟩,⟨(R Z614 u92 92),Z1592,Z2387,Z3608⟩,⟨Z946,Z1808,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨Z163,Z1189,Z2025,Z2911⟩,⟨Z489,(R (R Z1392 u92 92) u123 123),Z2188,Z3351⟩,⟨(R u78 Z720 78),(R Z1653 u92 92),(R Z2432 u79 79),Z3670⟩,⟨Z982,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2685,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4072,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R Z1037 u92 92),(R u101 Z1895 101),Z2806⟩,⟨Z192,Z1224,Z2053,(R u57 Z3118 57)⟩,⟨Z528,(R u62 Z1513 62),Z2267,Z3475⟩,⟨Z823,Z1752,Z2487,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),Z1958,Z2849⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1268 121),(R u57 Z2083 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1571,Z2325,Z3524⟩,⟨Z926,Z1775,(R Z2589 u122 122),Z3914⟩⟩,⟨⟨Z150,(R u85 Z1158 85),(R u101 Z1997 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1341,Z2150,(R (R Z3313 u124 124) u126 126)⟩,⟨Z618,(R Z1605 u79 79),Z2399,Z3632⟩,⟨(R Z957 u17 17),(R Z1813 u97 97),Z2639,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z174,Z1200,Z2030,(R u57 Z2926 57)⟩,⟨(R u78 Z496 78),(R u21 Z1452 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3373⟩,⟨Z794,(R Z1657 u92 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3697⟩,⟨Z989,Z1849,(R Z2694 u124 124),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1866,Z2753⟩,⟨Z179,(R Z1206 u22 22),Z2042,(R u121 Z2940 121)⟩,⟨Z501,(R u85 Z1481 85),(R Z2221 u123 123),Z3427⟩,⟨(R (R Z799 u14 14) u15 15),Z1725,Z2464,Z3755⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u37 Z1911 37),Z2815⟩,⟨(R u78 Z287 78),Z1230,Z2058,(R (R Z3155 u117 117) u126 126)⟩,⟨Z542,Z1537,Z2276,Z3496⟩,⟨Z899,Z1757,Z2541,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R Z2855 u117 117)⟩,⟨Z388,Z1288,(R u121 Z2102 121),(R Z3258 u123 123)⟩,⟨Z595,(R Z1578 u15 15),(R u78 Z2368 78),Z3550⟩,⟨(R Z932 u81 81),(R Z1791 u33 33),Z2606,Z3925⟩⟩,⟨⟨Z156,(R u85 Z1169 85),Z2016,Z2902⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2167 u122 122),Z3321⟩,⟨(R (R Z670 u69 69) u79 79),Z1620,Z2411,Z3645⟩,⟨Z969,Z1819,(R Z2646 u123 123),(R (R Z3972 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,Z1870,(R (R Z2776 u22 22) u53 53)⟩,⟨Z183,Z1217,Z2046,(R u121 Z2944 121)⟩,⟨Z505,(R u85 Z1490 85),Z2253,Z3446⟩,⟨(R u78 Z816 78),Z1729,Z2478,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4113,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u101 Z1935 101),(R Z2830 u53 53)⟩,⟨(R u78 Z293 78),(R u57 Z1239 57),Z2063,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z554,Z1553,(R u101 Z2307 101),Z3503⟩,⟨(R (R Z908 u17 17) u22 22),(R Z1763 u97 97),Z2560,Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R Z1983 u167 167),Z2862⟩,⟨Z401,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2117,(R Z3263 u123 123)⟩,⟨Z609,Z1584,Z2382,Z3601⟩,⟨Z943,Z1799,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩⟩,⟨⟨Z160,Z1182,Z2022,Z2908⟩,⟨Z455,(R (R Z1389 u92 92) u123 123),Z2181,Z3326⟩,⟨(R u78 Z715 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2420,Z3663⟩,⟨Z979,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2679,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798⟩,⟨Z187,Z1221,Z2050,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z520,Z1501,Z2260,Z3470⟩,⟨Z820,(R Z1737 u33 33),Z2484,Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u101 Z1939 101),Z2839⟩,⟨Z333,(R u57 Z1251 57),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z564 u79 79),Z1560,(R u101 Z2317 101),Z3519⟩,⟨Z923,Z1772,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,(R Z1154 u151 151),(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z405,(R (R Z1338 u92 92) u122 122),(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),Z3310⟩,⟨(R Z615 u92 92),Z1597,Z2388,Z3610⟩,⟨Z953,Z1809,Z2626,Z3939⟩⟩,⟨⟨Z164,Z1191,Z2026,(R u57 Z2923 57)⟩,⟨(R u78 Z491 78),(R Z1393 u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u78 Z721 78),(R Z1654 u92 92),(R Z2434 u79 79),Z3690⟩,⟨(R Z983 u81 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2686,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4075,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2811⟩,⟨Z193,Z1225,Z2054,(R u57 Z3124 57)⟩,⟨Z532,(R (R Z1521 u14 14) u22 22),(R Z2270 u124 124),Z3488⟩,⟨(R Z828 u79 79),Z1753,Z2488,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u37 Z1959 37),Z2850⟩,⟨Z353,(R u121 Z1271 121),(R Z2086 u33 33),Z3246⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1574 u15 15),Z2356,Z3525⟩,⟨Z927,Z1782,(R Z2591 u122 122),Z3917⟩⟩,⟨⟨Z151,(R u85 Z1159 85),(R u101 Z1998 101),Z2887⟩,⟨(R u1 Z421 1),Z1353,Z2152,(R (R Z3316 u124 124) u126 126)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1606,(R Z2404 u15 15),Z3635⟩,⟨(R Z959 u17 17),(R Z1814 u97 97),(R Z2641 u123 123),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1201,Z2031,(R u57 Z2927 57)⟩,⟨(R u78 Z497 78),(R u21 Z1456 21),Z2205,Z3388⟩,⟨Z795,(R Z1658 u92 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3701⟩,⟨Z990,Z1853,(R Z2695 u124 124),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1867,(R u62 Z2764 62)⟩,⟨Z180,Z1213,Z2043,(R u121 Z2941 121)⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),(R Z2222 u123 123),Z3428⟩,⟨(R (R Z801 u14 14) u15 15),Z1726,Z2467,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),(R u101 Z1932 101),Z2823⟩,⟨(R u78 Z288 78),Z1231,Z2060,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z546,(R u78 Z1538 78),(R u37 Z2287 37),Z3498⟩,⟨Z903,Z1758,Z2547,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R Z2856 u117 117)⟩,⟨Z395,Z1293,(R u121 Z2106 121),(R Z3259 u123 123)⟩,⟨Z596,(R Z1579 u15 15),(R u78 Z2370 78),Z3557⟩,⟨(R Z934 u81 81),Z1796,Z2607,Z3928⟩⟩,⟨⟨Z157,(R u85 Z1170 85),Z2017,Z2904⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2168 u122 122),Z3322⟩,⟨(R u78 Z707 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2413,Z3649⟩,⟨Z970,Z1822,Z2674,(R (R Z3973 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4064,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1018,(R u37 Z1873 37),Z2791⟩,⟨Z184,Z1218,Z2047,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z512,(R u85 Z1493 85),Z2254,Z3447⟩,⟨(R u78 Z817 78),Z1732,Z2479,Z3773⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),(R Z2832 u53 53)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2064,Z3211⟩,⟨Z558,Z1554,(R u101 Z2310 101),Z3505⟩,⟨Z920,Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2863⟩,⟨Z402,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3298⟩,⟨(R Z612 u92 92),Z1586,Z2383,Z3602⟩,⟨Z944,Z1800,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨Z161,Z1187,Z2023,Z2909⟩,⟨(R u78 Z486 78),(R (R Z1390 u92 92) u123 123),Z2183,Z3327⟩,⟨(R u78 Z718 78),Z1636,Z2425,Z3665⟩,⟨Z980,(R (R Z1841 u52 52) u164 164),Z2680,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1031,(R u101 Z1889 101),(R (R Z2803 u117 117) u126 126)⟩,⟨Z190,Z1222,Z2051,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z521,(R u62 Z1504 62),Z2262,Z3471⟩,⟨Z821,Z1749,Z2485,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z2840⟩,⟨Z336,(R Z1256 u17 17),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z565,Z1562,(R u101 Z2320 101),Z3521⟩,⟨Z924,Z1773,Z2574,Z3910⟩⟩,⟨⟨Z148,(R u85 Z1156 85),(R u101 Z1995 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z406,(R Z1339 u122 122),Z2144,(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z616 u92 92),(R Z1600 u79 79),Z2390,Z3611⟩,⟨Z954,Z1810,Z2627,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z172,Z1192,Z2028,(R u57 Z2924 57)⟩,⟨(R u78 Z492 78),Z1447,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3353⟩,⟨(R u78 Z723 78),(R Z1655 u92 92),Z2435,Z3692⟩,⟨(R Z985 u81 81),Z1845,Z2689,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),Z1905,Z2812⟩,⟨(R (R (R Z271 u5 5) u14 14) u22 22),Z1226,Z2055,(R u121 Z3143 121)⟩,⟨(R Z534 u15 15),Z1527,(R Z2273 u124 124),Z3489⟩,⟨Z883,Z1754,(R u57 Z2490 57),Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1112 85),(R u37 Z1960 37),Z2851⟩,⟨Z370,(R u121 Z1274 121),(R u121 Z2093 121),Z3247⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1575,(R u78 Z2359 78),Z3545⟩,⟨Z928,Z1785,(R Z2592 u122 122),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z152,(R u85 Z1166 85),(R u101 Z2000 101),Z2888⟩,⟨(R (R Z429 u10 10) u137 137),Z1358,Z2156,Z3317⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1608,(R Z2406 u15 15),Z3639⟩,⟨(R Z962 u17 17),(R Z1815 u97 97),(R Z2642 u123 123),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z176,Z1202,Z2033,(R u57 Z2928 57)⟩,⟨(R u78 Z498 78),(R u21 Z1462 21),(R Z2217 u123 123),Z3422⟩,⟨Z796,Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨Z992,Z1859,(R Z2697 u124 124),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
