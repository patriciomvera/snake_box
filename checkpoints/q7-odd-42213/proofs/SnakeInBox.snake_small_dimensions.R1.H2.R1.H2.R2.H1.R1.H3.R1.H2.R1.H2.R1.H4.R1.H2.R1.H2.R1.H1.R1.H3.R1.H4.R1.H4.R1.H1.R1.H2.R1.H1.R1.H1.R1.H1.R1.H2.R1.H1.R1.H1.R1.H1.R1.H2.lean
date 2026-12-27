import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1884262) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 5436448837) (lf 1049465172316979368)) (node (node (lf 110510650499205) (lf 131955757547606) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 114912724066449) (lf 1085498367919587536)) (node (lf 47830433718279) (lf 532533) (lf 16846135515) (lf 3260675)) (node (lf 29139809902597) (lf 125908377247941) (lf 53332622934096) (lf 3342675))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (lf 892973) (lf 14832738445) (lf 132507057823917)) (node (node (lf 112161729912964) (lf 139654083887216) (lf 112161729912964) (lf 112161729912964)) (lf 3959873587) (lf 6107619411) (lf 1859795)) (node (lf 963870385950048390) (lf 69823216672815) (lf 6510321749) (lf 3195173)) (node (lf 125905692565637) (lf 56630687883271) (lf 15436906723) (lf 3244399))) (node (node (node (lf 13355786375) (lf 125356540198966) (lf 13355786375) (lf 13355786375)) (lf 4058562945784431820814) (lf 16040730831) (lf 69826572574767)) (node (lf 7674638256168252850316) (lf 99517749035156) (lf 121510330785989) (lf 2072701)) (node (lf 87971199090824) (lf 1144019321196298414) (lf 1008927827197329612) (lf 3178801)) (node (lf 10847144907794660253702) (lf 1035945575462789254) (lf 1044961022799544484) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 123158724870216) (lf 40134925950981) (lf 40134925950981)) (lf 62125695688721) (lf 62128917192781) (lf 1080995317645164718)) (node (lf 99516071190675) (lf 516155) (lf 51682885550102) (lf 69827176546366)) (node (lf 6510092321) (lf 42336097181701) (lf 123710025195735) (lf 3211591)) (node (lf 26940786663461) (lf 128106595131529) (lf 1071984270166999206) (lf 117657945423896)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 483375) (lf 7315497029) (lf 68727060930661)) (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607917) (lf 123709085524113) (lf 1085498367650955440)) (node (lf 10256632912558071889926) (lf 1024065) (lf 14967070875) (lf 3350935)) (node (lf 55528894275589) (lf 1026937276964864197) (lf 123710025212065) (lf 3318163))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 5436465223) (lf 139104127590605)) (node (lf 95667176464518) (lf 12550840499) (lf 14430150867) (lf 2056315)) (node (lf 2147688470) (lf 11732696719620923932718) (lf 68725718556749) (lf 3162407)) (node (lf 1026919682631049348) (lf 118211393167559) (lf 55531981545509) (lf 3252619))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 13893165199) (lf 13503584177088541343790)) (node (lf 1812127763) (lf 34638307581975) (lf 120960574963908) (lf 139105067180253)) (node (lf 14631256219) (lf 4362477601) (lf 1135030266232471756) (lf 3309875)) (node (lf 127005338443943) (lf 40136939708425) (lf 61029808365639) (lf 125353990062096))) (node (node (node (lf 40134926082057) (lf 138551887888456) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 62127843385361) (lf 62129856946257)) (node (lf 117108257235077) (lf 12819325083) (lf 122060220809366) (lf 140204578824383)) (node (lf 53330676293649) (lf 55531042086981) (lf 140202833862863) (lf 3162443)) (node (lf 26391030841380) (lf 1044945627757707400) (lf 132506789404901) (lf 131951596797976)))) (node (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14027432133) (lf 68727060930605)) (node (node (lf 6198790635083801870468) (lf 126459138850916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607889) (lf 8855378520966094717072) (lf 1007667)) (node (lf 118207768879251) (lf 1024045) (lf 53332555817045) (lf 3195149)) (node (lf 99517413531813) (lf 1630279) (lf 123709958095008) (lf 3228003))) (node (node (node (lf 1543577607) (lf 131953475846196) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 7449731143) (lf 1080994217999302828)) (node (lf 26939175837705) (lf 12550824083) (lf 14430134419) (lf 8523833403)) (node (lf 88520954929301) (lf 140200686117051) (lf 105181121531399715726983244) (lf 3309863)) (node (lf 56628003282983) (lf 118210990497927) (lf 55531914428452) (lf 3277179))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 8781650092566125265038) (lf 132507192058031)) (node (lf 10134659219) (lf 34088551759894) (lf 120960574849172) (lf 139105000063196)) (node (lf 761889) (lf 12953567408) (lf 53332690001999) (lf 3326271)) (node (lf 127005875364007) (lf 360328107062231048) (lf 60480052543526) (lf 139647641436176))) (node (node (node (lf 84122371432583) (lf 125358553464916) (lf 84122371432583) (lf 84122371432583)) (lf 91880723694654925561987088) (lf 101553901350691461298487312) (lf 62129789829200)) (node (lf 954846693886673028) (lf 1126004372998078618) (lf 6376104027) (lf 140204511576254)) (node (lf 123708011454609) (lf 11953940561512800755716) (lf 1144037465621479638) (lf 3293515)) (node (lf 92919941079177) (lf 745549) (lf 132506789404841) (lf 1474612)))) (node (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 401453) (lf 14832738501) (lf 13429788193594314162220)) (node (node (lf 9887797121270329483268) (lf 131956831289446) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 1728595) (lf 67076786634802)) (node (lf 118209782145171) (lf 35738356211759) (lf 6241869909) (lf 3293463)) (node (lf 125906229469349) (lf 56630687899719) (lf 1859683) (lf 3195245))) (node (node (node (lf 4764917767) (lf 109963377180726) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 7449731087) (lf 69826572574823)) (node (lf 114910844690577) (lf 3557179428) (lf 6174711890) (lf 16980598971)) (node (lf 720660063086346376) (lf 140200551866551) (lf 123709890928845) (lf 3244331)) (node (lf 30239724199943) (lf 127007486173319) (lf 128108474179749) (lf 92368640737296))) (node (node (node (lf 40134925950983) (lf 138551351017536) (lf 40134925950983) (lf 40134925950983)) (lf 1450033) (lf 62128917192783) (lf 140203773452495)) (node (lf 10403111059) (lf 104465887019158) (lf 52232641372183) (lf 69827243663423)) (node (lf 4362346521) (lf 12953452704) (lf 69825364418639) (lf 3227973)) (node (lf 1035927981531660455) (lf 114912455614661) (lf 128108608413863) (lf 100065759117336))) (node (node (node (lf 110511187370119) (lf 139652204838996) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 132506252353743) (lf 132507192107241)) (node (lf 1237015) (lf 483381) (lf 8255168603) (lf 3187075)) (node (lf 123158188531856) (lf 112713432342661) (lf 1843297) (lf 3244369)) (node (lf 792726454291169416) (lf 1794253) (lf 128108474212521) (lf 1736788))))) (node (node (node (node (node (lf 155653) (lf 1966192) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 6241787981) (lf 1080992019110232232)) (node (node (lf 92919001325701) (lf 138552827412566) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 132506252353741) (lf 1085498367919587504)) (node (lf 47832447000599) (lf 8389140533) (lf 14832853147) (lf 3293443)) (node (lf 55528894308389) (lf 117111747289221) (lf 53332622934048) (lf 3342685))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 15906480269) (lf 139104396091597)) (node (node (lf 96216999387271) (lf 139654889193596) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 5839151123) (lf 1859763)) (node (lf 1253401) (lf 11732417495893935570990) (lf 68725987057741) (lf 3227941)) (node (lf 125906229436549) (lf 12027664488512367419398) (lf 1876069) (lf 3285391))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 14027448463) (lf 69826438291535)) (node (lf 7674638256168252850312) (lf 12148048020) (lf 121510330785941) (lf 8389615709)) (node (lf 1270064576834265106) (lf 1581121) (lf 1135030266232520916) (lf 3211569)) (node (lf 10847144912193109417990) (lf 1035945575865442438) (lf 1062975421309026468) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 125357748158536) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 53331750395921) (lf 1144046262788145326)) (node (lf 117108257235091) (lf 483379) (lf 122609976631495) (lf 69827176415294)) (node (lf 35736342700049) (lf 55531042054213) (lf 140202833862875) (lf 3227975)) (node (lf 22542605918217) (lf 1044949476249747652) (lf 1044962122311188646) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 163831125229612) (lf 5167947789) (lf 62129722662989)) (node (node (lf 110511187435657) (lf 131956428636256) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 132505178546321) (lf 1085497268139327664)) (node (lf 10256777027746147745798) (lf 434221) (lf 16846119067) (lf 3178761)) (node (lf 10773132750418941878276) (lf 954875284611965060) (lf 123709890896033) (lf 3342687))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 6376005711) (lf 139104127590573)) (node (lf 113261375783055) (lf 12148170899) (lf 14698586323) (lf 8523849851)) (node (lf 1677901832) (lf 11732696719620923899950) (lf 6241820749) (lf 3211559)) (node (lf 1368103) (lf 127007486189767) (lf 59930162274341) (lf 3162491))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 16040845519) (lf 13503584176538181550126)) (node (lf 3422740499) (lf 34088551858214) (lf 120960574963860) (lf 139105000063196)) (node (lf 270363) (lf 35738289045536) (lf 1826911) (lf 3211583)) (node (lf 100616656707719) (lf 44535120453641) (lf 56631493189671) (lf 126453501706256))) (node (node (node (lf 79790579942186610048679940) (lf 139651399532616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446953) (lf 62128917192721) (lf 62129856946225)) (node (lf 117110136316053) (lf 16845889723) (lf 118211594469526) (lf 140203773386943)) (node (lf 106113677861009) (lf 46734412128261) (lf 140202699612375) (lf 3195211)) (node (lf 22542538801160) (lf 1044949476249747592) (lf 128108608659657) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 12483674284) (lf 14832771277) (lf 62129722466349)) (node (node (lf 7379382255801213173892) (lf 131956697071716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8855301943827497320616) (lf 8855446076609906966672) (lf 811091)) (node (lf 100615582834823) (lf 1564735) (lf 68725987057755) (lf 3211543)) (node (lf 95119098552453) (lf 47834058006599) (lf 1013431976714698912) (lf 3309923))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 5302181903) (lf 1135039063399170220)) (node (lf 44531361882121) (lf 837769598330101906) (lf 14698569875) (lf 13946306041455445753914)) (node (lf 88520954929289) (lf 106115691372719) (lf 123709890978005) (lf 3326247)) (node (lf 30239321546759) (lf 127007083520135) (lf 59380406452260) (lf 3309947))) (node (node (node (lf 13745036271623) (lf 125357211287616) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 1712209) (lf 140203907735759)) (node (lf 10403094675) (lf 105015642841239) (lf 1761367) (lf 16980476124)) (node (lf 50579682574348) (lf 12953567392) (lf 69825498701911) (lf 3350935)) (node (lf 127005338427527) (lf 40136872591368) (lf 56631426072614) (lf 1245208))) (node (node (node (lf 92918464454791) (lf 126458065109076) (lf 92918464454791) (lf 92918464454791)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 62129789829168)) (node (lf 954862087250813074) (lf 4362559541) (lf 6241869907) (lf 140203706269886)) (node (lf 105563922038928) (lf 11953940565911115702276) (lf 1144037465621479630) (lf 3342667)) (node (lf 128104447402149) (lf 745551) (lf 128108608430249) (lf 1490998)))) (node (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 15906480325) (lf 13429788191944442740780)) (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 5839167571) (lf 2056419)) (node (lf 118209782145159) (lf 69823350956087) (lf 8389369947) (lf 3326231)) (node (lf 125905424130181) (lf 47833655336967) (lf 6913040483) (lf 3309933))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 4058707078566841466894) (lf 62129856897103)) (node (lf 6493974569610265067656) (lf 12148162724) (lf 5704925252) (lf 17114816731)) (node (lf 87971199107220) (lf 140200551833775) (lf 139103322218709) (lf 3260715)) (node (lf 56628540203047) (lf 127008023044231) (lf 130307497435301) (lf 98965710602256))) (node (node (node (lf 13745036271621) (lf 139650862661696) (lf 13745036271621) (lf 13745036271621)) (lf 35737416622121) (lf 62127843434513) (lf 140203773452463)) (node (lf 12013723795) (lf 100617260679318) (lf 51682885648454) (lf 69827243532351)) (node (lf 6509830169) (lf 1613893) (lf 12913153249393756520526) (lf 3293509)) (node (lf 1035923583082487942) (lf 110514274869385) (lf 131407143526599) (lf 105563317338136))) (node (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849705) (lf 123709085573265) (lf 132507192107217)) (node (lf 30238247673875) (lf 8389091381) (lf 6376087579) (lf 3195139)) (node (lf 1351717) (lf 125908377215173) (lf 53332690051153) (lf 3293521)) (node (lf 1044931881915957412) (lf 1794255) (lf 132506789159081) (lf 1753174))))) (node (node (node (node (node (lf 155655) (lf 2064508) (lf 155655) (lf 155655)) (lf 385069) (lf 7315529805) (lf 1080992018976014504)) (node (node (lf 110511187370117) (lf 139652339056726) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833321) (lf 123709085556881) (lf 8892402629997261095088)) (node (lf 47832446984211) (lf 532525) (lf 14967070931) (lf 3318163)) (node (lf 55528088969221) (lf 125907840311429) (lf 53332622835744) (lf 3211615))) (node (node (node (lf 13221601413) (lf 109963242962996) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 8707854109071898083468) (lf 139104396091565)) (node (lf 113809185431687) (lf 11289668611578937106450) (lf 6107586579) (lf 1728691)) (node (lf 18143619768329) (lf 96114251527134608856891438) (lf 6510321741) (lf 3309861)) (node (lf 810742502202318980) (lf 12027736546106405347334) (lf 59930162520133) (lf 3309935))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 14966972615) (lf 69826438291503)) (node (lf 7674638256168252833928) (lf 1499191) (lf 117112149942421) (lf 8389501021)) (node (lf 12483518610) (lf 4362592305) (lf 1135030266232520908) (lf 3326257)) (node (lf 100617059377319) (lf 1646665) (lf 1062977070777794724) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 126457259802696) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 62128917192777) (lf 1144045712428351662)) (node (lf 117110136283283) (lf 1007675) (lf 122609976631447) (lf 69826371108926)) (node (lf 53328528744465) (lf 46734143692805) (lf 123710025162959) (lf 3293511)) (node (lf 26940786663433) (lf 936859236700815496) (lf 1071984270166769830) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 7315628109) (lf 62129722662957)) (node (node (lf 110512261177481) (lf 138553498501216) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 132506252353681) (lf 1007715)) (node (lf 10256777044238822162438) (lf 8389042221) (lf 9224371956933029675162) (lf 3211529)) (node (lf 10773348923201055662084) (lf 1026932878649892996) (lf 123709958095056) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062946280693858444) (lf 7449747535) (lf 130307497500845)) (node (lf 113261375774854) (lf 12550856883) (lf 14295916691) (lf 8389615707)) (node (lf 17593863946248) (lf 11732696719070832541742) (lf 8389369941) (lf 3227943)) (node (lf 30239724216359) (lf 113812943986823) (lf 59380406698052) (lf 3187075))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 14966972559) (lf 140203907735783)) (node (lf 5570224147) (lf 34088551858198) (lf 117112082825364) (lf 16980590828)) (node (lf 761883) (lf 106115691323553) (lf 53332690034775) (lf 3277119)) (node (lf 127005875314855) (lf 44535120437257) (lf 61029808136231) (lf 131951059927056))) (node (node (node (lf 79791760533807327459983364) (lf 117661971955796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 101553310987325458780586000) (lf 62129856716849)) (node (lf 117110136283269) (lf 12550824091) (lf 122060220711062) (lf 140204511707358)) (node (lf 123705863905425) (lf 55531042021381) (lf 140202699579599) (lf 3244363)) (node (lf 26391030841352) (lf 1044949476249731208) (lf 128108608659625) (lf 139648178307096)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 15906513101) (lf 68726792429645)) (node (node (lf 7379454313395251101828) (lf 138553766936676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855234388183685070992) (lf 8855446076609906933904) (lf 811059)) (node (lf 118207768879239) (lf 35738356244535) (lf 6510321755) (lf 3227927)) (node (lf 125905692598437) (lf 56630151028807) (lf 123709957996704) (lf 3342691))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 7449862223) (lf 1135037413527748780)) (node (lf 44533509529617) (lf 1482805) (lf 1744981) (lf 17114833147)) (node (lf 88520954912905) (lf 140200686117047) (lf 139103322218715) (lf 3162411)) (node (lf 56628540153895) (lf 127008023109831) (lf 130307766132933) (lf 83572547584016))) (node (node (node (lf 22541666164743) (lf 126456722931776) (lf 22541666164743) (lf 22541666164743)) (lf 16040452239) (lf 53331750412361) (lf 140203907735727)) (node (lf 12013707411) (lf 105015642742935) (lf 52232641470487) (lf 2089087)) (node (lf 1318945) (lf 106115624206496) (lf 69825498701903) (lf 3178821)) (node (lf 127005875298439) (lf 43985364631560) (lf 60480052314150) (lf 92369177608216))) (node (node (node (lf 110510650499207) (lf 131955623329876) (lf 110510650499207) (lf 110510650499207)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 62129789599792)) (node (lf 954862087049461892) (lf 532539) (lf 8255152219) (lf 1148555359906676926)) (node (lf 123156108083344) (lf 117111747322053) (lf 1144037465621446862) (lf 3178833)) (node (lf 128104447385737) (lf 181425459019852) (lf 132506789388489) (lf 1572928)))) (node (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 368677) (lf 13758931085) (lf 139104396091621)) (node (node (lf 112709673787525) (lf 139653412798566) (lf 112709673787525) (lf 112709673787525)) (lf 3959857203) (lf 6107603027) (lf 2056403)) (node (lf 819738705199775878) (lf 69823350956079) (lf 53332555767885) (lf 3244315)) (node (lf 99517413499013) (lf 56629748359175) (lf 194620404039779) (lf 3342701))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 14027448519) (lf 62129856897071)) (node (lf 7674566190327676371080) (lf 12148162708) (lf 50583239802948) (lf 17114816699)) (node (lf 84122707067016) (lf 864796144299327662) (lf 139103322218701) (lf 3309867)) (node (lf 56628540137479) (lf 963883583378350214) (lf 1062977070778040516) (lf 100065222246416))) (node (node (node (lf 22541666164741) (lf 116561655005256) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 53331750395977) (lf 131407143362735)) (node (lf 12013756563) (lf 104465886920854) (lf 51682885648406) (lf 69826438225983)) (node (lf 4362346513) (lf 46734412161093) (lf 12913288357932669026382) (lf 3342661)) (node (lf 1035927981531652230) (lf 128106595147913) (lf 131407143297191) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 125358687682646) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783057) (lf 123709085556937) (lf 132507192107185)) (node (lf 47830433718291) (lf 1024059) (lf 4501428942933745877018) (lf 3227907)) (node (lf 29140078370853) (lf 117111478853765) (lf 53332690051105) (lf 3342673)) (node (lf 8560081976655523119240) (lf 14631420108) (lf 1080992019110461640) (lf 1835104))))) (node (node (node (node (node (lf 141838207991812) (lf 2080894) (lf 141838207991812) (lf 141838207991812)) (lf 483373) (lf 6241755205) (lf 1941613)) (node (node (lf 110512261111941) (lf 125359358771296) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766673) (lf 132506252353737) (lf 1085498367919390896)) (node (lf 47832446984199) (lf 8389140525) (lf 16846151899) (lf 3326211)) (node (lf 55528894341157) (lf 125908377182341) (lf 53332488618016) (lf 3293535))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 1695823) (lf 132507057627309)) (node (lf 113811198713999) (lf 12282405043) (lf 12470404365078758055954) (lf 137454121795762)) (node (lf 17593863946248) (lf 11732696719620923932726) (lf 8389402717) (lf 3326245)) (node (lf 1026915284316102788) (lf 12027736550504854511622) (lf 59930162520101) (lf 3342703))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 16040714439) (lf 13503521126143398363182)) (node (lf 1204243) (lf 30239992635415) (lf 121510330671253) (lf 68727664902236)) (node (lf 14631002258) (lf 4362592289) (lf 1135028616763703500) (lf 3227955)) (node (lf 96218610196615) (lf 44535120453701) (lf 1892455) (lf 123154966773776))) (node (node (node (lf 40134926016521) (lf 131954818023496) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 53331750363153) (lf 1974385)) (node (lf 99516071190661) (lf 8254906427) (lf 122060220809414) (lf 140204578824415)) (node (lf 53330676293657) (lf 55530236715013) (lf 140202833862871) (lf 3342663)) (node (lf 26940786647049) (lf 8560226109437932765320) (lf 1071983720075411622) (lf 126454038577176)))) (node (node (node (node (lf 9798992004) (lf 109962437656616) (lf 9798992004) (lf 9798992004)) (lf 1532077) (lf 3984911095072614285324) (lf 68727060930637)) (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 8265082710607389065360) (lf 1007699)) (node (lf 100615582834835) (lf 1024053) (lf 1810525) (lf 3326217)) (node (lf 10773348927599370608644) (lf 1026937276964839556) (lf 1013431976714698912) (lf 3195235))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 6375989319) (lf 139104127393965)) (node (lf 1187857) (lf 12282388627) (lf 14698602707) (lf 8523833435)) (node (lf 2147688456) (lf 106115691405495) (lf 8389369933) (lf 3260711)) (node (lf 25841275035655) (lf 127008023060679) (lf 59380406698020) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 16040714383) (lf 132507192058063)) (node (lf 369322658980085779) (lf 30239925518358) (lf 990909030104334484) (lf 16980590812)) (node (lf 270349) (lf 106115624206496) (lf 69825498701915) (lf 3309887)) (node (lf 127004935774343) (lf 43985364631620) (lf 60480052543558) (lf 138548129792016))) (node (node (node (lf 79791760605864921497911300) (lf 123159530176596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 62129722499121)) (node (lf 810731505810817156) (lf 16845856923) (lf 999917328870719638) (lf 140204511707326)) (node (lf 123708011454617) (lf 11953868503918762827780) (lf 1008928926708973774) (lf 3260747)) (node (lf 26391030824968) (lf 647245) (lf 132506789404873) (lf 1376296)))) (node (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 14027432077) (lf 13429734148748914294828)) (node (node (lf 5167521805) (lf 139653278580836) (lf 5167521805) (lf 5167521805)) (lf 8855301943827497320592) (lf 8855446076609772716176) (lf 679987)) (node (lf 118209782161559) (lf 69823350956091) (lf 68725718605909) (lf 3277079)) (node (lf 99517145063557) (lf 43435608825863) (lf 123709823778976) (lf 3178861))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 6375989263) (lf 1957999)) (node (lf 97317584773257) (lf 3557187621) (lf 50583239802948) (lf 16980599003)) (node (lf 720660063086346376) (lf 140200686117039) (lf 139103053766869) (lf 3195179)) (node (lf 56627600613383) (lf 118211393151111) (lf 130307766132901) (lf 1179664))) (node (node (node (lf 40133852209159) (lf 131954281152576) (lf 40133852209159) (lf 40133852209159)) (lf 8781505959783715618958) (lf 62127843434569) (lf 132507191861423)) (node (lf 14161191059) (lf 104465887019174) (lf 47834326425623) (lf 69827243663455)) (node (lf 2214797329) (lf 106115624206496) (lf 69825364451415) (lf 3195205)) (node (lf 819750800968704134) (lf 43985364615176) (lf 131407277777095) (lf 98966247473176))) (node (node (node (lf 92919001325703) (lf 138552693194836) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 114912858284177) (lf 62129655382064)) (node (lf 954862087250813060) (lf 8389140539) (lf 6376087635) (lf 3162371)) (node (lf 123158188531864) (lf 125907840344261) (lf 1144036915530088654) (lf 3211601)) (node (lf 128104984289417) (lf 1695949) (lf 132506789388457) (lf 1638472)))) (node (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 15906611405) (lf 132507057823949)) (node (node (lf 112711552868493) (lf 138554572243056) (lf 112711552868493) (lf 112711552868493)) (lf 3557187603) (lf 5704933395) (lf 2056371)) (node (lf 963853893275631750) (lf 69823216705591) (lf 68725987057749) (lf 3178789)) (node (lf 125906229502117) (lf 56630687948871) (lf 15504023779) (lf 3211631))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 14966989007) (lf 69826572574799)) (node (lf 7674638247921714299016) (lf 99517749035156) (lf 6174711876) (lf 16846119099)) (node (lf 87971199107208) (lf 1144019871287689390) (lf 139103053717709) (lf 3326251)) (node (lf 10846928735012546469894) (lf 1035941177416278150) (lf 1062977070778040484) (lf 105562780467216))) (node (node (node (lf 40133852209157) (lf 117661166649416) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446959) (lf 62127843418185) (lf 1144046262788341966)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 47834259308566) (lf 69827176546398)) (node (lf 6509830161) (lf 55530505183301) (lf 12913288357382577635406) (lf 3162439)) (node (lf 1384489) (lf 128107132035269) (lf 1071984270166999238) (lf 116558433779736))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 132505178579145) (lf 132507057660081)) (node (lf 30238247673863) (lf 4362510381) (lf 14967087323) (lf 3252619)) (node (lf 55528357437477) (lf 125907571875973) (lf 53332689952801) (lf 3277139)) (node (lf 1044928033423917192) (lf 1679437) (lf 1080992019110461608) (lf 1867876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xff2452c39909b5 0xa9c16c48a78ad6 0x22ae35586e29153 0x12da456c49b09b9) (w 0x84a457c6c70d1e 0x1b8a458c331066e 0x15b427348b38d1e 0x174c34a82ce916b)) (q (w 0x22e61cc84e0916f 0x82c19081ad0595 0x1bfc38f8739031a 0x1c37b86fd0df2) (w 0x22f635185e09177 0x1b8245fc1030251 0x29405f48c18c72 0x1bb2052c3fd0142))) (q (q (w 0xa41c648c38d3a 0x1b2c26484cb0c3a 0xb32462c4ab0d6e 0x1a5c26e48c78d22) (w 0x1b2c34e84ca9193 0x233614d82cc9197 0x12e2467c6b50d95 0xea427648d18936)) (q (w 0xdf426648d38aca 0x1e8c39748d581da 0x20cc30e882c8e5f 0x166c2e748d79062) (w 0x236e35a86ce91b3 0x233a46ec0eb0995 0x216c42b88530c3a 0x1ebc3b548df90b2)))) (q (q (q (w 0x238e0b787fc91c3 0x236c3f648e5827e 0x2142474c7eb11cf 0x5bc3fa48eb91ca) (w 0x23ae09f88eb11db 0x1bba477c3b1009d 0x1ad419a88f18c9a 0x200440288071006)) (q (w 0x1a4c2d848f38fe6 0x212c2fc885291eb 0x17e42de48f7901a 0x23ee1d785e291f3) (w 0x1b7a47ec3af09d5 0xa6c15c48ff8d56 0x240e34786de9203 0x154c2c2490589b6))) (q (q (w 0x242629084be920f 0x1b82485c3750991 0x1ad4366490d8d56 0x24461d884ec921f) (w 0x84a489c31b0dc5 0x1c4c08549158322 0x24661418212922f 0xb2a48dc0131201)) (q (w 0x134211cc23d0472 0xa341ac423d86ea 0x247e2438596923b 0x1b42490c3130695) (w 0x249628789238c0e 0x249e42e80eb1049 0x1c62494c61d0da5 0x1a7c36647058e0a))))) (q (q (q (q (w 0x20d407588788e33 0x20c407588749257 0x24be35486e2925b 0xfd439e87890ee1) (w 0x72c16d49318416 0x39415582bc9267 0x10cc21c8904926b 0x10e614683508867)) (q (w 0xb6249bc3b1001d 0x1c2439f49398626 0x12a4265473f8416 0x24f602681fe9277) (w 0x12ea49fc1cb05b9 0x22c41a849418936 0x1a542d849438322 0x251e35c8212928b))) (q (q (w 0xfaa38ac7a90e29 0x16124a4c3e90822 0x1c2438d494b8a96 0x253611182128e37) (w 0xd2a4a7c6230da5 0x71416e49518636 0x255619c821292a7 0x1faa4a5c94b09d1)) (q (w 0x5bc41149578a3e 0x5bc42749599056 0xa34101495b90f6 0x257e2cd85b092bb) (w 0x24424b0c6070da5 0x1abc37149638ac2 0x259e30e868092cb 0x14324b4c6a505b5)))) (q (q (q (w 0x14f42c6496b8d6e 0x25be34b84ba92db 0x1b9239ec73d0415 0x73c10049718c72) (w 0x111c33249738be6 0x25de20c83fc92eb 0x25e62cd86390b9d 0x25ee31282850d15)) (q (w 0x3a4bec8b309b9 0x3a4bfc1150222 0x8024c0c113021e 0x21224c1c5fb051a) (w 0x140435349859302 0x114c02883ec930f 0x262e045813e9313 0x17024c6c31b0595))) (q (q (w 0x1afc353498f86f6 0xfd4470879e8d7f 0x264e34889129323 0x1bb24cac553131a) (w 0x19c3da49978d6a 0x266e3d486fc9333 0x18ca4cec0070e72 0x267e2de85c10452)) (q (w 0xfd4003899b0ed9 0x26863d4876c9337 0x80a4d1c55309b5 0x18a42de49a580fe) (w 0xac435c86a6934f 0x26a614d82ca8563 0x1c1a4d5c1830b61 0xaac06f47078e12)))))) (q (q (q (q (q (w 0x26b634985ac8e13 0xab435349af896e 0x24be189892e9363 0x84a4d9c18303d1) (w 0x126c26d49b5855a 0x26e635586c6936f 0x1a9a4ddc31b1351 0x148425c49bd8d6e)) (q (w 0x214c1b1884a937f 0x210430488449383 0x271623285869387 0x1a0c21e862707f9) (w 0x89434049c78d12 0x9ac1a549c98d12 0x1a044e486349397 0x273e35e8212939b))) (q (q (w 0x16124e8c0f90259 0xd8c25b49d388d6 0x1bfc37e800693ab 0x92c12183508dfb) (w 0xae434b84b88dff 0x2766121835493af 0x114c34449db8496 0x218c304886693bb)) (q (w 0x2786031812c93bf 0xf4a35fc4af0d7d 0xd8c41649e380d2 0x1cfc3d349e5904a) (w 0x27a607c812893cf 0x27ae42083631071 0xb624f6c4090d8d 0xaea4f7c1d1136a)))) (q (q (q (w 0xbac35349f1854e 0x74410989ef055a 0x27d60e4821293e7 0x19ac1a783130dc1) (w 0x11941ea49f784b2 0x218a4fdc06913f3 0x82a4fec36d06ca 0x11941e7499d933a)) (q (w 0x1ce639c820a93ff 0x1b1a500c6950595 0x16b2501c4b90d1e 0x5540974a058d1a) (w 0x1db63b683f4940f 0x4ba504c363079d 0x3741594a0b80a2 0x119423587c081bb))) (q (q (w 0x1a403287b8941b 0x283e31585be8f73 0x1a508c6910dc5 0x160a37bc6f90dee) (w 0x56c2c146f98a42 0x285607c84e09427 0x4b250bc54b0b05 0xab41784a1981fe)) (q (w 0x287635a86ee9437 0x8fc323831713cd 0x4ba50fc6df0dc6 0xa6c1674a2180be) (w 0x137c34b82ce9447 0x289e1c385c0944b 0x1b1a514c69709bd 0x60c0f54a2b8c12))))) (q (q (q (q (w 0x28be2a584e8945b 0x28c63fb80690fdd 0x1a9a519c0691459 0x234251ac4ad055e) (w 0x12a42744a378a42 0xbbc17686a69473 0xfd4470878485df 0x50251dc55f11c3)) (q (w 0x3e426f4a3d811e 0x290630487fe947f 0x11944014a439006 0x291e32086de948b) (w 0x1332524c35b09a1 0x1a542d74a4b8952 0x14b44684a4d8572 0x1a2420a8682949f))) (q (q (w 0x294e12680ac94a3 0x173a52ac06903d9 0x3c252bc4df0d26 0xa1c4584a5981a2) (w 0xaea52dc35306b2 0x894366869f0446 0x297e23483d494bb 0x12e2530c6390dbd)) (q (w 0x83c19f4a638a5a 0xccc1094a65841a 0x2408f4a67865e 0x15942734a698016) (w 0x29b631c867494d7 0x29be257856109cd 0x29c608c84b109d5 0x29ce1b188f50975)))) (q (q (q (w 0x29d61ac82230585 0x29de19a85670de1 0x29e603480630f81 0x174253dc9c10975) (w 0x1ebc3ab4a7d8b36 0xaea53fc7770eaf 0x2a0610782a9034e 0x2a0e025804d05b5)) (q (w 0x1632542c17b0585 0x111c3314a878a8e 0x190c32289309513 0x2a3634985d29517) (w 0x76a547c59f0bc1 0xfc09f4a918496 0xb645418a909527 0x2a4608b84eb05b6))) (q (q (w 0x165a54ac68d0b9d 0x2a6629e8a9788fa 0x2a6e23c85650b29 0x18dc54ec3910bcd) (w 0x2a8630485b2953f 0x2a8e0d580f905b5 0x2a9609f801b0275 0x19c553c46907ad)) (q (w 0x2aae34f82bc9553 0xcbc19982890425 0x174a556c35306b2 0x137a557c59b0732) (w 0x18dc36f4ab1951a 0x2ad619782129567 0xb0a55bc33505ad 0x136a55cc01b003a))))))) (q (q (q (q (q (q (w 0x75a546c399151a 0x92c16a8abb8092 0x2afe30e86cc957b 0x2b0643a863910e5) (w 0x2532561c39909bd 0x1042f1494d848a 0xb0c154894c958b 0x1332563c359057a)) (q (w 0x152c4554ac981d6 0x2b3631c88fe9597 0xafa567c6a30575 0x12a45644ad18d46) (w 0x2b5612486ee95a7 0x1a2256bc4150b2d 0x1a56cc5f5090e 0x159c27647078e0e))) (q (q (w 0x167c2f485e295b7 0x2b7e03383d695bb 0x19da570c31306a5 0x276416b4ae388d2) (w 0x75416d49d98666 0x255619d895495cb 0xb5a573c1a3057d 0x92c16d4ae9849e)) (q (w 0x84c575c2a71152 0x11a45364aed8d72 0x2bbe1d983ea94db 0xb72578c56709d1) (w 0x19ca579c1ab0626 0x9a43e64af58c72 0x90c16e4af784d6 0x2bee4aa88a895f3)))) (q (q (q (w 0x1b3257ec59b0ba5 0x1aa43684aff8d52 0x2c0e15382bc9603 0x2c163da826d0fd1) (w 0x1bba583c3351151 0xdec0d34b09939e 0x1f0c13688749617 0xfc02280ba961b)) (q (w 0x219c13687c0961f 0x2c4e30488029623 0x2c56006800901e1 0x1ed258bc04905ad) (w 0x14ec2654b1988d2 0x2c762cf85c29637 0x177a58fc69f0ddd 0x2be41ab4b218b3e))) (q (q (w 0xc244024af98666 0x2c9618488469647 0x1bcc3788655139d 0x2ca6184889a964f) (w 0xb34595c3130de1 0x1d62596c6910d52 0xdc44d0c3f51342 0x2cc61448358965f)) (q (w 0x1b2c599c69b0b85 0x2b1e5638352966b 0x2cde43483631129 0x48615382ab0241) (w 0x2ce60118227034d 0x372022c04514a5 0x1ec4b940dd85da 0x10ce2ac843285db))))) (q (q (q (q (w 0x1a381c703000d 0x1c0400346fb8df6 0x1c0639a820a800f 0x82a39ac7370415) (w 0x1d1c152420b8e76 0xa963a482a48e6f 0xfd239dc76907e9 0x1dbc1fa47478ed6)) (q (w 0x1da63b883f48e93 0x129a1fac77307e9 0x1e04253476b8efe 0x1dbe3c8859c894f) (w 0x16723b8c7950b39 0x1e4c2ce47738f1e 0x16763c6859c8eff 0x1aca3c0c7b10d65))) (q (q (w 0x1eac359478d8f66 0x1ca63d687288d67 0x1c023afc7ad0ebd 0x1eb439d47018f5a) (w 0x16763d6859c8e77 0x1c42359c7ad0d65 0x1ebc39047118f5e 0x1e3e3d787988e43)) (q (w 0x1cd237dc7af0df5 0x1ebc3a347358f5e 0x1dce3d787728e8f 0x1cb2391c7a90e45) (w 0x1ea43ac472d8f52 0x1d8e3d487628eb3 0x1dba39bc7a90e6d 0x1e8c003476f8f52)))) (q (q (q (w 0x82e3d1820a800f 0x1d6a3a4c7a30e91 0x1e243b2475b8f12 0x1dee3c4877a8ecb) (w 0x1c0a3c3c7890f0d 0x1e243b447038f12 0x1d463a987508ed3 0x1cca393c7530e4d)) (q (w 0x1d4c38747338ea6 0x1d163a987448e1f 0x23123a9c9ef05b9 0x24052478987f2) (w 0x1e4634a82b8814b 0xff23c9c1831499 0xff23cac8c30ca6 0x188c3ca87998ad2))) (q (q (w 0x14ec26588cb0956 0x12b41be800e8f2b 0x1e8e29d84cb09a2 0x121c2fa837b07d9) (w 0x121c1bf83ec8f53 0x7342f147ab8bea 0x187c24186808f5b 0x1e662b187988f5f)) (q (w 0x14ec265869d0d9d 0xa5e12282968f63 0x3a3d9c95505b1 0x232e07188c581d2) (w 0x25ce24385fb07d5 0x16c410d84091261 0xe6441749ef8b5e 0x94c19e4a4d904a)))))) (q (q (q (q (q (w 0x294e35a89970de2 0x1384251839b0df9 0x18e44174b3b89ba 0x9bc1a54b3d9062) (w 0x2d06089800e967f 0xa9c5a1c197057d 0x2d1e0e5800e968b 0x11e42c64b4992d2)) (q (w 0x3a5a6c5691697 0x236a5a7c8dd095a 0x18c0f74b518a76 0xa1c55a4b5384da) (w 0x2ad61ac835304fa 0xb6a5aac35b099d 0x1b82587c11b161e 0x1a6c35485e70c6e))) (q (q (w 0x2d660b389c496af 0x2d6e12282510175 0xaa45aec0270575 0x9141098a819502) (w 0x2b1c1ac835314ba 0x2d863aa836e96bf 0x2d8e2d7868d0d8d 0x2d9624f849d1335)) (q (w 0x161a5b3c46507ad 0x8a43184b6988c2 0x2db602a8b6496d7 0x13ba5b7c41f16d5) (w 0x8944a34b718a96 0x26724a3c6d30d9e 0x1bc25b9c1b1036e 0x8a40d34b758d6a)))) (q (q (q (w 0x1a7c15d82bd004e 0xaf25bbc6d30d9e 0x84a540c2a91502 0x1bf25bcc28704fa) (w 0xc4c1a74b7b81f6 0x18e40da85d096fb 0x5fc39e4b7f8b36 0xc84164831f03d2)) (q (w 0x2e0e2a789649703 0x2e1622c846107e9 0x19dc2aa860b07e9 0x2e045c18b850b0a) (w 0x15407d87070e06 0x2e1e097812900ba 0x2e1227ec6af09f9 0x1abc36f4b898e0e))) (q (q (w 0x2e3630586709717 0x2e2a5c7c69d09d5 0x2e2e3368b850a9e 0x153c36e8b8d07e9) (w 0x1cfc5c585850aaa 0x1ac439f4b91863e 0x2e0c3368b850dc2 0x2e560da8a7c9727)) (q (w 0x2e5e00387170219 0x24962c389250ced 0xcb639a874b0659 0x2e6609682c903d9) (w 0x1bb25cdc0fb1335 0x19cc2c186370a96 0x243c36786070a1e 0x1aa43674b9d8d6a))))) (q (q (q (q (w 0x3ec3818b80973f 0x2e64094805d00aa 0x2e6601b8b969703 0x4bc25c805d16d9) (w 0x11642308b6d8a42 0x1da43cd861a9743 0x2e9620484be9747 0x4a25d3c49d0971)) (q (w 0xa8c1664ba981f6 0x27a25d6c0fb1757 0x144425b4baf82aa 0x2ece0aa83529763) (w 0x14445dac54f0b05 0x2ee60e181e8976f 0x2a8c0944bbb8b52 0x243c4034aa383d2))) (q (q (w 0xc9c104832a977b 0x1fcc19a8806864f 0x2efe20f86308657 0x1fd25e0c6970599) (w 0x143c25c4bc382ce 0x2f1e02881ee978b 0x2da25e4c6b90d9d 0x14545da4bcb8a3a)) (q (w 0x2f3620e80a0976b 0x2e1e4038b870ffd 0x16b42d7818506dd 0x27c40bd8aa2979f) (w 0x2e1c3f94aa3854e 0x56c5ce815b1546 0x2e762a586e2970f 0x13aa5e8c0ed001d)))) (q (q (q (w 0x174a5e9c3af13d2 0xeb41f24bd5836a 0x22d25ecc3fd17af 0x14fc4854bdb8752) (w 0x2f7e07684ca97bb 0xf5c0f785ab0ced 0xb2a5f0c06908ca 0xd8c1eb4be38d22)) (q (w 0x6cc1674be580d2 0x2fa6303867097cf 0x1d463a886b10645 0x161a5f5cb0f001d) (w 0x161a5d0c5211742 0x9ac3fa4bed8a42 0x2fc646d880697df 0x1fe25f9c65907f9))) (q (q (w 0x2dea5d0c15b1742 0x1a40964b7b81fe 0x9c0728bea97eb 0xa9c4f882bd1672) (w 0x9640ef87f30f6e 0x1a40974beb84da 0xb2c0f2812e97ef 0x14941fa873f0542)) (q (w 0x13c4132825d1722 0x2e462c285550b0e 0x139c07280ed126d 0x2fdc5c888630996) (w 0x152c2c3850f0952 0x79c2d94b918b0a 0xc7c39f4bf9825e 0x9745c88b8b1726)))))))) (q (q (q (q (q (q (q (w 0x3e44884b9184ca 0x3940768129001e 0x152c46d886b0996 0x12a42c385850a1e) (w 0x168415586a69223 0xec444e811d0d6a 0x12a427384e9075e 0x48c5ca87f717f7)) (q (w 0xebc3304bfd858a 0x2dd419b84e717b6 0x2ff444b8863132e 0x2f4c44e4bfd8952) (w 0x236c44b886b172a 0x2ff42a585830a1e 0x19b6488866d0952 0x2fdc3338beb1722))) (q (q (w 0x2f4e4f484e89723 0x2fae25485850a96 0x2e1c3fd8b9117dd 0x1cfa5c8c15b1742) (w 0x2fac5c58b9305c2 0x3a5c5c26504ba 0x13a401380e50236 0x212415382bb057a)) (q (w 0x2f6c3304b938952 0xcdc41c8bfb0b8e 0x1ad43788997066a 0x16ca5c9c4a91726) (w 0xaec264817b06b6 0x236c44b8849054e 0x2e4c2a585830a1e 0x48c5f789110cde)))) (q (q (q (w 0x2e2c2548bf70cce 0x5dc333866c9223 0x48c5fb8b8b1222 0x56c5c887fb0af2) (w 0x16b20bbcba1170e 0x147c2c3466d8c12 0xb9439f8b849223 0xb9636385870d5a)) (q (w 0x2e1e304851f16c5 0x1ffc28f86091405 0x2e2e0bb87f9100a 0xca4105c20b0e99) (w 0x2f3a5c8c2e10653 0x268634686ad1342 0x11844d085270d8d 0x18245f0867708b2))) (q (q (w 0x56c29382e49343 0x2014132825d0c12 0xdba172c1770ffe 0x1ffa5c9c5b300ba) (w 0x12d417288051342 0x280a0bbc1771716 0x6c42e842e58a3e 0x8d437049a18c7a)) (q (w 0x8d43724b8b8466 0x2e9c39d4ba18466 0x101421586190f2e 0x86c0ad85870b06) (w 0x18944588b7497c3 0x1d1c3bb4beb921e 0x4b401b81ea97df 0x18944584bfd80aa))))) (q (q (q (q (w 0x30065f7846e97ff 0x2db2601c063025d 0x56c2c385830856 0x5dc5f089af06d2) (w 0x18643c7874296db 0x2f8610d840504ea 0x1862602c3630fed 0x1014603c73b0f2e)) (q (w 0x86c6034c098436 0x8c45f18b8a9817 0x191c36f4be38466 0x85c4f7868d0b36) (w 0x1d0c3cf8275040e 0x1c043a04c0d8e8e 0xb2a608c275181f 0xebc2734c13863e))) (q (q (w 0x16b42cd8801182b 0x12a46048c010802 0x10ac2a5854f0ff2 0x86c30c4c09878a) (w 0x166c5fd87f8982f 0x1d5c3c78c17179e 0x10ac2a5846f0eee 0x2e4c0974bcf878a)) (q (w 0x1e3c4f88c1702f6 0x11bc5e787770eae 0x2e4e1e2842b0246 0x2fe25e7c1e7025d) (w 0x30245c98401080a 0x2fe61d483fc9727 0x1d725fdc2a11825 0x304e1b78c098e0e)))) (q (q (q (w 0x161c2c18c031725 0x4b40f282ce9727 0x306e02e812e9833 0x157e37d87850abd) (w 0x56c5b681771725 0x28c6518812e96db 0x2e4e4248beb1089 0x1d9a518c1df1461)) (q (w 0x2db45184beb8e0e 0x191c3704b6d82b6 0x307e19a8350983b 0x3a610c6950ba5) (w 0x2012611c11b0232 0x8c41684b6d96da 0xbf44984c258466 0x2e2c2a785870856))) (q (q (w 0x1aac36386150432 0x18541b489ae984f 0x30ae17e8c109853 0x54a616ca391075) (w 0x11bc3bb87110132 0x13ec097806900ba 0x2662c3842b1476 0x18542008a050d8d)) (q (w 0x1c4410c80988e23 0x11ba04cc15b0b0e 0x169c34c4c2f94fe 0x309c60180988b4f) (w 0x284c5b6817702b6 0x2db601c85d28133 0x309e11a823114f9 0x2d92618c59b0b5d)))))) (q (q (q (q (q (w 0x30ce25c84bf06d2 0x2db261ac4350b9d 0x2f842d74b6d806e 0x306461281e70d2a) (w 0x10041b74c37825a 0x30ee18982ca9873 0x16b261ec64d0d11 0x1a40f54c3f8b36)) (q (w 0x11543b64c418386 0x107c2b683fc9887 0x236c4878b9309fe 0x2e4e42388371092) (w 0x3116203840d0b65 0x81c623c3230dc1 0x1e945c582750c8e 0x1da4346874d0e8a))) (q (q (w 0x30c42d7874907ea 0x15f45e78c451816 0x15f4601855509e2 0x1ccc6208c388e8b) (w 0x1e7c3d385110eae 0x1b7c2168647181a 0x16bc2d9868d1836 0x2f845e78bfd1862)) (q (w 0x300c2c284031742 0x5dc04c874502b6 0x3fc07d86fa8a23 0x61413a812d0e86) (w 0x30620f3c21703ce 0x16bc34a8c1b1736 0x2f3c5fe8c451816 0x9d62be84f10aaa)))) (q (q (q (w 0x1b7c3d0842d0c8d 0x3ec3468c1b0dfa 0x30dc61885af17fa 0x300c5f18be103ce) (w 0x144413a815b0b0a 0x1b3a0f3c09902ee 0x144616082758d3e 0x2f3a3a2c40d1815)) (q (w 0x1e7c60e474982ce 0x1a344988747062e 0x1d2462285af1862 0x5dc27885550e8a) (w 0x79c131825b0132 0x305c39f879c8eaf 0x2e6e34686de8f4b 0x1e943a283171705))) (q (q (w 0x30c43468a1e8e8b 0x16ba3a2c7450b5e 0x1b7c18b868d0f4a 0x100c3a2842d0dca) (w 0x5dc3ab85850e92 0x98c12d81670132 0x1ac437141e783ce 0x16b23a4c3170e8b)) (q (w 0x19343794757881a 0x143c5f888048f4b 0x177a0f3c09903ce 0x19342f78a1f875e) (w 0x2f862cd8b6c979f 0x1cf25fec48b07cd 0xf52605c70305ea 0x10b436f4c0d80d2))))) (q (q (q (q (w 0x3a60bc5550b0a 0x149c0f34c198056 0x18940d340998132 0x307602a8a1883cf) (w 0x1ffa61bc6a9182d 0x17438140998132 0x311606684b89883 0x31260c2805d03dd)) (q (w 0xb3a625c4a911f9 0x5ec0f74c4d83c6 0x26455187f2989f 0x314e32685e498a3) (w 0x21ac3b68b9f182d 0xff262ac86911b6 0x1adc2758a39088a 0x13241ba86cf0952))) (q (q (w 0x3e462a88050952 0x21e262ac6fd0252 0x1db446d86cf186e 0x1a462a4c3790ee) (w 0x4bc60e86fd186e 0x149c28a85251752 0x143c04c8c511892 0x314613f8212986f)) (q (w 0x30de0ad8521186d 0x13ba62ac3130dc5 0x152c2764c57809a 0x1bec07d8c2c98b3) (w 0x16ca616c0f90a96 0x10144d74c5b82f6 0x1de42374c5d8802 0x127c02a80630dfa)))) (q (q (q (w 0x10ac62e84b9025e 0x5dc60d85870b06 0x31661c88c588ef3 0xf4c2c18c5f81f2) (w 0x1de40348363025a 0x10046174779986e 0x30b40944c2f9872 0x30b6215846f0eee)) (q (w 0xb2c07d8b810abd 0x16cc34a81e3059e 0x30b41f884050b5a 0x10ac0318c2f00aa) (w 0x157e55187f31892 0x4ba551c6b10dc1 0x2fdc2c385830abe 0x26661b809902ee))) (q (q (w 0x15120bbc5990b61 0x2e06266855f8832 0x243a616c653132d 0x1de404c4c2f8c4a) (w 0x22ba04cc7ff02b6 0x185a3bcc401080a 0x191a61bc7690f36 0x114c1f54c618f4e)) (q (w 0x3196303868a98c7 0x1cf2633c51f0b05 0xd2a634c25b04c6 0x7442f04c6b863a) (w 0x2643fd4c6d8ca2 0x307c1448b268133 0x1a6c37a4c1f866a 0xec408d84ea98df))))))) (q (q (q (q (q (q (w 0x30bc4aa86f098e3 0x12a42774c738d6a 0x31de24e84b698eb 0xb3263cc6b90da1) (w 0x22c459349939326 0x9fc4588b0898f7 0xd9c1e94b098512 0x31fe0da81ea98fb)) (q (w 0x1b1a640c2a10599 0x10c42e94c838c2a 0x32160da859b172a 0x2c242f7864d14a1) (w 0x12a460a4c878c9a 0x32261c884ec982b 0x17bc645c3af07d5 0x133420c838c991b))) (q (q (w 0x2c0728c8f8996 0x324e35c86cc9923 0x1b3264ac42b0b05 0x47264bc2130c4a) (w 0x326627484e70096 0x160a64dc35b07a5 0x25dc2664c9d8a4e 0x153c3b449778996)) (q (w 0x153c3b64c9f8aaa 0x12745d84ca18aaa 0x328e31b86e49763 0x161a652c50f0b05) (w 0xa24628446388c6 0x329e233858498a3 0x22c2654c4670f85 0x1a7c15f4cab985e)))) (q (q (q (w 0x32be1c884ee995b 0x1a842f14cb181f2 0x10042d64cb389de 0x32de25488d4996b) (w 0x13b265cc37907d9 0xe3c1f44cbb875e 0x3945e84cbd9292 0x264e18d899297a3)) (q (w 0x178c2ef824f03ad 0x1d424583ea997f 0xfac4a484929983 0xfac00f83e29987) (w 0x331e1c783e2998b 0xaf2664c0e50999 0x6d40f44b5d96ba 0x333612986609997))) (q (q (w 0xf92667cb75132e 0x3e41684cd1807a 0x12041f24cd389da 0x2002040c08106f2) (w 0x46c2764cd58c72 0x12c40074cd78762 0x336e32989cc99b3 0x3376311853f119d)) (q (w 0xb0266fc42707f9 0x11043314ce1898e 0xf3c217858499c7 0x309c1a54ce588aa) (w 0x33a61ca8c3499cf 0x33ae1af86150b59 0xe8a676c41b0719 0x1d6c3cd4cef8076))))) (q (q (q (q (w 0x161a678c61706e2 0x6ec1654c95992a 0x6f41674cf38632 0x1ce43818b7b19eb) (w 0x10a42e74cf78e7a 0x1e7c3244cf9885a 0x30c00c80c099f7 0x33fe2b584e699fb)) (q (w 0x12fa680c21f0315 0x111c1df4d0386da 0xff22ebc5d71a0b 0x342629c8d078a66) (w 0x150e2a483f90a85 0x152638087970c2d 0x342e00387170211 0x1be2653c165194d))) (q (q (w 0x3e416e4d0d82c2 0x11cc2ca4d0f8356 0x344e22283c29a23 0x38468ac079001d) (w 0x50268bc13b027e 0x22c268cc08501ce 0x16243674a7594ea 0x347629d84d09a37)) (q (w 0x25268fc61d0d95 0x4ec09f80f5001a 0x89414a4d21954a 0x349619a83529a47) (w 0x348e1ac8d230da5 0x2c22693c363097d 0xd8c1e94d298c9a 0xefa696c3991a57)))) (q (q (q (w 0x13a427585650082 0x2b1601f8ac49a5f 0x4f2698c61f0d15 0x16b2699c2db007e) (w 0x13a269ac59b0c0e 0x19f44874d37822e 0x161233eca1d06a2 0x25a42754d3988ca)) (q (w 0x11ac33b4d3b822e 0x34fe23585869a7b 0xefa6a0c2ab001d 0x35162748d43888a) (w 0x351e31d83950b9d 0xd4a6a4c54b0df1 0x35365988d4b9162 0x285a6a7c1bb14f9))) (q (q (w 0xf40a04d5182aa 0xdf45854d538276 0x355607c88ac9617 0x355e37b875506e1) (w 0x160a6acc4310749 0x1ac44984d5b82aa 0x1b9437184310c82 0x67c2df4d5d89b6)) (q (w 0x11942c04d5f8c42 0x358e2cf85be9ac3 0x13aa574c25315d1 0x32ac33e4d658952) (w 0x196c58f8ab68cfb 0x1240ed4b1f83a2 0x301e10f8c069acf 0x35a607e81010e0d)))))) (q (q (q (q (q (w 0x35ae3b683f51676 0x10ea6b6c22506a1 0x18fc1c984338866 0x35be391876c8877) (w 0x13226b8c35b0991 0xd8c2d84d738952 0x35de1bd84c89aeb 0x25326bcc065154d)) (q (w 0x90c0ed4d7b865e 0x27c26bfc2dd1afb 0x14ec3694d7b9af6 0x360e243868a9b03) (w 0x2ad252fc06514bd 0x46c6b24d8582e2 0x362624385949b0f 0x362e27884f70971))) (q (q (w 0x1a9a6c6c10309bd 0xa42654d8f8b3e 0x56c2c34d918992 0xaf41558c189b27) (w 0x56c0944d958586 0x36660b381289b2f 0x16326cdc5531a19 0x12342c94d9d890e)) (q (w 0x36861d585de9b3f 0x19343764da38cb2 0x369e23c83fc9b4b 0x194c6d4c5690de5) (w 0x36b611481a49b57 0xb0a6d7c08f0279 0x16ec2674db18332 0x36ce1bd84cc8b77)))) (q (q (q (w 0x188c663ccc5198d 0x243a6dacd83090e 0x167c4c74db78c56 0x36ee1bd85c49b73) (w 0x16526dec6290da1 0x11142754dbf88f6 0x59c2c14dc189d2 0x13ac22285729b87)) (q (w 0x10642664dc589d2 0x2e042654dc78996 0x37261da88b49703 0x244a6e5c2690695) (w 0x9645be4dcd8d56 0x139c02584e89b9f 0x374e1db84ec9ba3 0x13aa6eac61d0b7d))) (q (q (w 0x152c2c64dd78092 0x188c1c64dd988a6 0x1940964ddb8c3a 0x1bb466686f09bbb) (w 0x377e2a98dcc999b 0x274a6f0c4a917b9 0x6ac1684de382ca 0x379e2878d5a9bcb)) (q (w 0x37426f4c3b307d1 0x2b5c3694deb8d3a 0x37b60b7859095af 0x37be23e837707c9) (w 0x1a2a6f8c6391219 0xdec2684df3851a 0x37a6fbc0eb1beb 0x44407082ab0962))))) (q (q (q (q (w 0x234c4b183fc9bf3 0x324e30e8c9292c7 0x15946e9c1151ba5 0x1eae04287aa9bf7) (w 0x4541d88def12c5 0x12b46d94def80f2 0x37fe2cf85c09bfb 0x14324b5c56112d5)) (q (w 0x380625585630d76 0x1b2a701cdd1001d 0x10542648e058d3a 0x2141f24e078822) (w 0x382e1d785e49c13 0xa6c706c31b0599 0x9bc23486749c1f 0x384e2578dd09c23))) (q (q (w 0x23f270ac26b0ce9 0x11d43444e178962 0x4bc4c485869c33 0x17d41bd83e29313) (w 0x1a0a70dc3a908ea 0x77c3004e1d8cae 0x1e421f83e49c3f 0x139a710c11509da)) (q (w 0x3ac49d4e23877e 0x35ce1bd8d729c4b 0x13a2713c31305bd 0x38ae2a58e29895e) (w 0x29da716c6a10b79 0x36b42de4e2f8d6a 0xfb26d6c6a10b82 0x7340ff4e31890e)))) (q (q (q (w 0x37f60718dfc9c67 0x44c71ac079027d 0x34ce0898d329c6f 0xb7271cc23b0c91) (w 0x14ec2644e3b866a 0x233e29d88ce9c7b 0xafa71fc1cd05b5 0xa409e4e4181d6)) (q (w 0x10469d4e43803e 0xfe42b94e45807e 0x39260758b029c8f 0xafa6b6cd6d121d) (w 0x38415f4e4b854e 0x23c09f4e4d8332 0x30b62b48c2c9c9f 0x392a113c2270349))) (q (q (w 0x106c1c74e518332 0x336a729c3e3198a 0xb3a66dc3f708f2 0x39c0074e559192) (w 0xeec66c4e5781c2 0x198a66cc4ed09d2 0xaa415d4e598492 0x9dc48c4e5b8332)) (q (w 0x72413d82009233 0x111c02083c29cbb 0xe3a72fc3e307da 0x24c2730c029098e) (w 0x692731c31f0642 0x8ec0df4e658056 0x1eb2733c5cf0ba6 0x59c3e94e698b3e))))))))) (q (q (q (q (q (q (q (q (w 0x12b407287089cd7 0x60c181861a8e13 0x14d4257896a9cdb 0x11cc23e83fc92d7) (w 0x39c64aa8a1c9cdf 0x66011801903f1 0x13b267fc4af19fd 0x18b42e14e73822e)) (q (w 0x39a62f68e689ceb 0x63273bc5391215 0x1c0c391810717ce 0x198273cc73d0e72) (w 0x137a12ac255089e 0x39ee08382cf0076 0x25f273ec4290749 0x1e324bec31b0aa6))) (q (q (w 0x10443424e7f8ed2 0x2d0e0768b429d03 0x3272499c11b1265 0x159c7394e8382c2) (w 0x248649082d89d0b 0x4a2743c0e71689 0x18245b14e8982b2 0x72c06c811e9d17)) (q (w 0x2a3e0e88a8e9d1b 0x1372747c7630f41 0x391409f49039206 0x3a4e29d8e249d23) (w 0x1b3274ac6a5057d 0x36ca74bc53d0c62 0x193450e4e998952 0x11ac0b489249d37)))) (q (q (q (w 0x167c50f4e9d84de 0x3a8620483ce9d3f 0x2302751c19103f5 0x152c3794ea58636) (w 0x106c1c54ea78c6e 0x3aae34e84ee9d53 0x3e42774ead8dea 0x3ac60758a3c9d5f)) (q (w 0x1922759c157025d 0x111c1de4eb59322 0xdec2674eb78bc2 0x3ade75b87ac9d73) (w 0x80a70cc6531c31 0x10542de4ebb8326 0x3afe15682d69d7b 0x370a760c43f0b2d))) (q (q (w 0x1a3c4d14dc38aa6 0x2872761cc170852 0x8943184ec5866a 0x385e0888e169d8f) (w 0x1a0c34584410cc9 0x3b2e015838a9d93 0x3b3631184830d15 0x174a56bc53d15ad)) (q (w 0x12342ca4ecf9912 0x12a458d4ed182da 0x398620c8e609da7 0x3972703c4131c0d) (w 0x14dc3c44e5d8be2 0x30a62948c288f13 0x39b2641c4031905 0x156421d4e6d843a))))) (q (q (q (q (w 0x125c1fb84948877 0x3cc00580f6892b 0x15c41fd857481e7 0x125e1558e4c81ef) (w 0x31722b8c4ad1921 0xcec58f45758806 0x1c462018710963f 0x10ea3bcc5290ef1)) (q (w 0xa465e443b88ae 0x60c4804c5d87d2 0x39360c889f09923 0x16ea76ac59b1355) (w 0x1b3c36985110d3a 0x29e44cc87dc8b77 0x29e63b886989333 0x7aa76bc1890571))) (q (q (w 0xb3a76cc1b700aa 0x1dec3cd4edb836a 0x3b7e20d86d29dbb 0x165a4eec63713b9) (w 0x10647654ee18912 0x128c07e84de9d97 0xb2a772c3991dc7 0x3ba61708ee785c6)) (q (w 0x8cc500ca010ba1 0x1dc0074eeb846a 0x3bbe1cc85ce9ddb 0x40c0954ef18b36) (w 0x3bd635a86a69de7 0xff277bc6250da5 0x12e277cc5350a7a 0x3f426e4efb8d26)))) (q (q (q (w 0x3400480f49dfb 0x3f41cf899a9dff 0x1572780c8ad09b6 0x161a781c7470f0a) (w 0x182c2d64f058a1e 0x132a783c69306be 0x12bc2774f0997a2 0x41415182ce9e17)) (q (w 0x14a44f684b69e1b 0x3c4610b818e9e1f 0x3c4e08880e10275 0xaf278ac1031ca9) (w 0x5bc0a04f1781d6 0x3ac0cb82c29e33 0x3c760af85869e37 0x201a78fc52708ce))) (q (q (w 0x200a790c7fb0aa6 0x22ac4024f239a72 0x3c9e79085829e4b 0x482794c0eb0585) (w 0x12415e8d9515a6 0x3ca407581f1027a 0x1ffc5898b6283e3 0x2374287817b100a)) (q (w 0x371c0cc838d1306 0x1334007807703e2 0x3c6c15e82ab0d4a 0x3c9a589c0eb1e52) (w 0x18c408a8b13121e 0x1dc4c18155027a 0x3c1c6850f1aa6 0xaac6e384cd11ba)))))) (q (q (q (q (q (w 0x3c6c07582bd0d4a 0x3ca40c881990ffa 0x57c3db41f183e2 0x11ac23388669627) (w 0x3b0676085909e37 0x2d92795c51f0b01 0x183c25c84bf06ca 0x159c2774f2d8d8a)) (q (w 0x8c411d86749e5f 0x19d410d8ba29e63 0x13dc3b54f338ce2 0xb2c01b810a8ed7) (w 0x1342764f35859a 0x1042764f378092 0xebc5374f39807a 0x1abc2ab86de94df))) (q (q (w 0x231e46386e09e77 0x24c279ec7670749 0xff279fc5570ab2 0x160a7a0c48508f6) (w 0x22627a1c5850806 0x7027a2c63f0c86 0x15ca7a3c7030e62 0x13ac2228f4989fe)) (q (w 0x21f46dc887e9e97 0x17ac74f4db990be 0x7342f685e09d3f 0x60c4094f4d8b3e) (w 0x1bdc3854f4f90fa 0x6fa7a8c06f0e17 0x1b927a9c7390e5a 0x119433a4f558ab2)))) (q (q (q (w 0x30cc27a8e7e9eaf 0x1a542e84e7f8d32 0x3d6e0da8f59859e 0x3d76258811909d1) (w 0x150276fc4191dbd 0x3d7e36686d30d6e 0x3a7b0c1830571 0x740fd4f63810e)) (q (w 0x2c643ee4f658402 0x5bc2cb4b198fd2 0x1a8c2f985e09ecf 0x27d64fa85e49ed3) (w 0x45479b8f3911dd 0x1a9408b82d89ed7 0x3dbe08b8a389edb 0x1f45bc809b0175))) (q (q (w 0x1b7c21586709ee3 0xd8c25d4f738c7e 0x15641c984da9eeb 0x3de61dd85e29eef) (w 0x3dee2a8854d0ed9 0xb743d981c51369 0x3dfe0738ae69efb 0x5027c0c35d1335)) (q (w 0x3e0e1c5801f0052 0x3e161be80e909a1 0xdf4268801b07c9 0x1a6c35182f09f0f) (w 0x2a760d58a9c9f13 0x3e2e14d81030599 0x12e27c6c1ab0bcd 0x1041de4f8f8a3e))))) (q (q (q (q (w 0x3e4e2f485e09f23 0x2b227cac18303dd 0xaf46ca8f978d4a 0x177a7ccc0eb1aa6) (w 0x3bca7cdc5e1009a 0x1d8c1d24f9d80d2 0x45c16d4f9f8eda 0x3e8e0da82ca9f43)) (q (w 0x3e8a7d2c1b503d9 0x3440a04fa38536 0x2a2c3704fa7827e 0x34fe0b28d3e9f53) (w 0x17527d5c15f17d9 0x18444984c899912 0x3ebe0da89b29f5b 0x359e16b8d6705b1))) (q (q (w 0x3c627d8c6dd05a1 0x34f278cc08501d2 0x13c44984d3d8c12 0x3ed60b885969f67) (w 0x3cf27dbc3910bc9 0xe4450a4f3d8e0e 0x1a5c6c64a1585be 0x3eee0818fb9859e)) (q (w 0x39962df8e650b79 0x13727dec6db0d31 0x38c0074fbf820a 0x2a4e0248a929f83) (w 0x3f0e08880e30279 0x3a7e2c117027d 0x266a069c02901a6 0x28441654fc78856)))) (q (q (q (w 0x40c5e08d8c9f93 0x3f362548e3c9f97 0x3f3e29d84a91b21 0xb5a7e8c96909d1) (w 0x13641684fd3854e 0x16ba7ebcafd1fab 0xfaa7ecc21d0442 0xa7c5b9408b8116)) (q (w 0x30844c64fdb853a 0x2fac1d14c21836a 0x245e37d891697d7 0x2ac2385c70b00d9) (w 0xd2a558c3a1020e 0x1c8c39c4fdd82ce 0x1b1a7f0c18b1fbf 0x26527f1c6ad0a2e))) (q (q (w 0x45c16e4995836a 0x3f9e2a58fc89fcb 0x7ba7f4c1b505a1 0x3f547e44feb80d2) (w 0x3f560da831b1842 0x19226ebc04d1bad 0x1341df4fed93ce 0x3fc631e89309fdf)) (q (w 0x3fce30481831861 0x37c27fac5531a71 0x1c0c3984ff78636 0x27ea7fdce671ff3) (w 0x16027fec4e70722 0x24c27ffc4650aa6 0x4fa800c60d0c16 0x126425c500380e2))))))) (q (q (q (q (q (q (w 0x11e02383bea00b 0x692803cb7b0e71 0x147c6935009804e 0x16c468085aca017) (w 0x403607d88ba9a03 0x1b7a5fdcbfb1821 0xdca807c5550c86 0x31da808c7070eba)) (q (w 0x98c0f750138a2e 0x2fbc238501582fe 0x2fbe07e812a88e3 0x405e0c2836d0b61) (w 0x40660db83a115f9 0x11741eb84070b0d 0x407618b8aa2a037 0x4aa80fc6691219))) (q (q (w 0x3104097502180d2 0x408e03483d69883 0x1bf2812c23703d9 0x1b1a813c7390366) (w 0x2e12356c6ad09e2 0x40a62c185850a26 0x1ce2815c3130de5 0x864498502d8c82)) (q (w 0x166c1b1866ca05f 0x19d410d8670a063 0x40d62938a12a067 0x3ee281bc51d0b0d) (w 0x40e608180350066 0x19c281dc7350e55 0x40f630786c70806 0x40fe215842f079d)))) (q (q (q (w 0x1cf281dd03b0381 0x2302820c31d062e 0x3c3a821c639152a 0x10c41fa50458936) (w 0xf741ed85c4a08f 0x412634685d087b7 0x161a825c63914c2 0x1534498504d82c2)) (q (w 0x118e2918462a09f 0x1742558c1bd1561 0x4f2828c237047e 0x14464d505381d2) (w 0xd8c3c889aa9937 0xd9425f47918306 0x415622983e49357 0x23d282bc2210ced))) (q (q (w 0x5a46e548f586c6 0x416e2188674a0b3 0x1bec3b08e7d074a 0x22b426d80fd0202) (w 0x404095505d8936 0xec0f6505f80aa 0x1d1a830c3a5006a 0x41843b090638a32)) (q (w 0x137a832c49b09b6 0xfd43b08d6920c2 0x10a482d50678e8e 0x419624d84db20ca) (w 0x41a621a842b0ce9 0x2cfa833cd8b20ce 0xc14820506b82c6 0x41be3568f02a0db))))) (q (q (q (q (w 0x12ec203906720b9 0x2eea82ec49b0972 0x1abc79d86990c82 0x1bec3a387330196) (w 0xe483087610ece 0x419e00b81ee9777 0x1d9c8308e7d20b5 0x22b426d80390e0e)) (q (w 0x22b4082905b8936 0x41c60838706a0c3 0x35a438383a109bd 0x41d617182a4a0e7) (w 0x1d5e1b48757096d 0x41de1fa85570e91 0x30d283cc4f50d31 0x30d61fa8f01073e))) (q (q (w 0x30d283dc49b20e6 0x56428c81291ad2 0x12e4203859b2032 0x30d624d84bb06da) (w 0x1ba83ec43111fd 0x30d4400507f82c6 0x410474d8806986b 0xd2c1898305100a)) (q (w 0x3f408081590e06 0xd6c1f4839109be 0x42062f7849b0976 0x144841c159025d) (w 0x1a62840d081210b 0x16a438190750d86 0x2fbc09581ef0202 0x7a2843c36d0936)))) (q (q (q (w 0x1a642d4873d046e 0x41d417086c3060e 0x3f409287030696 0x1541f4839109be) (w 0x17bc840908700a2 0x12ec1b6835b0972 0x417440146c38936 0xdb41b182b50d86)) (q (w 0x1b0e2e3849b0976 0x41761c8908507d1 0x137c07e81011815 0x12ec1b6835b20ba) (w 0x17bc12d82630936 0x30d4361826b1006 0x126c60284ba8d87 0x34b2361c7ef0d86))) (q (q (w 0x3c344cd4c0580d2 0xdb481c8f9f036a 0x3bcc6c5840706c6 0x363421784b90976) (w 0x302e08188ad0936 0x12e2361c6c30fde 0x1d5c83d849b0a32 0x3f424d859b202e)) (q (w 0x212261ac8ad0202 0x1fd419588db1152 0x34b45cf86de9a5b 0x12e428780f90d86) (w 0xd8c1b68f3d0862 0x22b407e81010976 0x417624d84db186a 0xcac840c8a90fe5)))))) (q (q (q (q (q (w 0x417440288ff0fea 0xd8c1b68f3d0862 0x126c26d86c30976 0x22b408080fd01f2) (w 0x8c40e14c35986a 0x3c282ec1eb03de 0x421658189f1004e 0x1ef441f84890b25)) (q (w 0x143c25a90851072 0x4a403181550afa 0x41ec06380fd17de 0x152c09184b91b16) (w 0x405c6029019186a 0x1d5e24d859b0eae 0x1c1c5f7c0550255 0x141d24c059ad2))) (q (q (w 0x35a4602876109be 0x34b283dc3f50e8e 0x10bc2ac84df01f2 0xcac07c9080a10f) (w 0x126c217855909be 0xd8c1b687f520f6 0x12e425d8d8b080e 0xec0f5507b8936)) (q (w 0x30d43ab907aa113 0x1b0e3f78c0b0d86 0xa923abc15700dd 0x1a64103c18f040e) (w 0x1cac39284f520ba 0x1dc403483931ad6 0x35a46ab86fb0e06 0x136c08080fd0206)))) (q (q (q (w 0x56460d42a5880e 0x30d61cc8d571817 0xad461a8c0b0549 0x40407e849b09b6) (w 0x12e425d87f5080e 0x70a605c8ad0936 0x3c440c781ed040a 0x8740c74c35a0ba)) (q (w 0x302e3618c0aa0f7 0x7bc0aa825906b1 0x422e00a80171836 0x40407e83991aae) (w 0x12ec20384db115a 0xa92846c49b0972 0x22b415a908d2116 0xa9624d84b90976))) (q (q (w 0x2012845c73320b9 0xa94605508d949e 0x10ac1fa42a58d86 0x3f46b48d57181a) (w 0x5643fa4c0b89b2 0x101c6058c1b211f 0x1b0c25d8d8b20be 0xd64152849b0972)) (q (w 0x306c0f7815504b2 0x1b0c6058015002e 0x101c82f82a51b16 0x424624d84b90976) (w 0x10bc034805d165d 0x101c84884df0256 0x126c25c84bb1b16 0xd52152c2a50d86))))) (q (q (q (q (w 0x9ac0f646c384b2 0x1e363c68698a123 0x1c0c39587251869 0x3c440f650938df6) (w 0xf246ab4f1183d6 0xf245975095802a 0x137c095842f002a 0x426600a812ea12f)) (q (w 0x425a152c2a50fdd 0x12ec20388ad1b16 0xb4284dc49b0972 0x427e463909d8b9a) (w 0x42863f886c50f25 0x31a4836d06d0695 0x14646b550a38e92 0x3c0483250a58726))) (q (q (w 0x186439e851904ba 0x60c15c8221053a 0x1e741b187f10f26 0x40407e87031ad2) (w 0x12e425d8407115a 0x42946ab50658936 0x40426d80fd20ca 0x12e425d8407115a)) (q (w 0xe4c6b550658936 0x419428b90a11aae 0x3f425c84bb080e 0x126c26d88ad0202) (w 0x42962e6905ca0cb 0x429e47f84311261 0x12e2854c39f1261 0x126c8328c1b02a2)))) (q (q (q (w 0x417c6055065854a 0x12e425d84071b16 0x41a2605d09b0936 0x1e741fa861904ba) (w 0x3f6460287030e7a 0x169415c829f053a 0x417c3f887930306 0x12e425d84071b16)) (q (w 0x302c8508c0b0936 0x4194152849b0972 0xa9615287f08b4b 0x10d439585cf20b9) (w 0x7bc11889310e6a 0x1a5414e821903d6 0x13640f782a50572 0x3bcc0958407002e))) (q (q (w 0x17425c84bb1b16 0x126c83285a50002 0x3ccc39990a4854b 0x355a2d2c1eb07ea) (w 0x13d48234c058802 0x1c0c82086e30dca 0x251c4ed82de9817 0x8fc853504786aa)) (q (w 0x1fba832c8ff1156 0xd483f42a5854a 0x35a426f812b0252 0xd43ab507f8e1e) (w 0x35a426f812b0252 0x101c2ac83f50e1e 0xd8c1b68d8b0972 0x428a3abc49b0976)))))))) (q (q (q (q (q (q (q (w 0x4202850c76902a2 0x10c47aa83130636 0x101c07c87f52142 0x1fc4456849b09b6) (w 0x126c25d84b90a32 0x428646d886aa103 0x1f4a852ca9907f9 0xbd473f50a7854a)) (q (w 0x32c1d2859b0fea 0xfd43b687070ec6 0xdb401c84b9080e 0x39fe24d84bb06c6) (w 0x42ae2f7848707c5 0x121c1f185ef1001 0x19c4856c7f71006 0x201c35a86cb0c0e))) (q (q (w 0x143c402836306b6 0xe7c21884290722 0x12e425d85191cfe 0x126c26d88ad2102) (w 0x4206070800e9cff 0xf8a73fce7f0ff9 0x293c73f50af8bde 0x2cdc68c8d169cff)) (q (w 0x223268bc16f16ee 0x22b407c8d1716ee 0x41845dd4d178b46 0x22b433a84310c72) (w 0xd8c1b6849b09b6 0x20d42b183fc9777 0x12243dd826d1776 0x20c42cb8ec108a6)))) (q (q (q (w 0x256448f8ded1532 0x345c41589e51066 0xd0c2d182a50fa6 0x101c2878e7f149e) (w 0x20ce24d84bb0972 0x3cec1d285c90d31 0x1b25ddc3f309ea 0xe7c8518c3502ba)) (q (w 0x1c9c3878bbb165e 0x1d743ad87290ebe 0x355c1b880cb0eaa 0x345e26d8039080e) (w 0x1db438f872d1869 0x17d43454e7f8e76 0x41461a50618c3a 0xfd439387330e0e))) (q (q (w 0x428e1c983c90732 0x42c634c82c71e21 0x1dc438f87331869 0xe6434c90b38b3a) (w 0x342c68b80cb0792 0x42d626d80391226 0x101c6ab81051a2d 0x13d485184db0072)) (q (w 0x136c01c8407216a 0x345e24d88ad0fea 0x6ac851c2a705b5 0x328e65185e4a16b) (w 0xb240da88550bd6 0x214c42590b5106e 0x136c1c880f91046 0x42a285ac1ab0936))))) (q (q (q (q (w 0x1ce439b81c31776 0x1b925ddc7350e56 0x2eec18d8fd51ab2 0x1d241318c690eca) (w 0x7bc0f58231216a 0xc1b28015002e 0x136c01c84071a2e 0x2cba5ddc8ad0936)) (q (w 0x345e203839f0a32 0x1acc83d82091771 0xfcc036869904d2 0x345c1d28c350efe) (w 0x4143ad80cb0936 0x1d7c39480391aae 0x1d7438787270eaa 0x39fa036c40706e2))) (q (q (w 0x32c859869909ea 0x13d48584bb9a126 0xfd468bc7710e4a 0x2ee408287070e06) (w 0x1b41c983c90732 0xe4203849b0fea 0x1db438a810880db 0x172c84587709ab3)) (q (w 0x1c140844e7f83d6 0xe7c82e907b8e62 0x356601c85191ab2 0xe9434c87650efd) (w 0x42b2845c3f309ea 0x17ac629509384d6 0x218444788891116 0x35640da9093110e)))) (q (q (q (w 0x7ac0d587f504d6 0xd9400a801703de 0xd6c456806d0006 0x126c26d8391080e) (w 0x5c0f5406d9776 0x42541cc81b51aae 0xd941c9899a9777 0x12ec527806c9ab3)) (q (w 0xa94419849b0972 0x1c9c2e58f1080db 0x32c27a875d0d32 0x101c6ab8b2f06e2) (w 0x5bc1ac45cb8072 0x2234494888aa127 0x11b2854d093110e 0x42a40f785a504da))) (q (q (w 0x173479d873b0eea 0x5c0f781eb04b2 0xe4203850f0b96 0x136c1cf8399115a) (w 0x172479d45a58936 0x2cbc06584f50d32 0xe7c2d28015212a 0x136c01c84070732)) (q (w 0x30d227ac8ad0936 0x1d543ae87290e4e 0x186c33845a586e2 0x39f421890a904ca) (w 0x1cc43c78765074a 0x7bc82e82590e56 0x2ee22d2c5a5002e 0x126c2d283650726)))))) (q (q (q (q (q (w 0x169601c84070a1e 0x1a6435486cf1009 0xdc406587550b3a 0x169400a83c9212a) (w 0xe4203850f09ea 0x13d6456849b09b6 0x422c7cf84311ea9 0x5c0f582c9058e)) (q (w 0x4145dd90951aae 0x345a2cec4070072 0xd946ac87070e06 0x4145dd90950936) (w 0x16742d2c4070072 0x22b424d84db09ea 0x201469687f089eb 0x16761a1850f01f2))) (q (q (w 0x424c44688db111d 0x355c00b81ef04b2 0x167408285a5212a 0xe4203850f09ea) (w 0x293c456849b09b6 0x12ec15287d300da 0x1b6419849b0972 0x24c227ac7071815)) (q (w 0x419a2cec39f0362 0xcd416c45a5802a 0x12e4290806c8b97 0x2bcc4b8406d8936) (w 0x7542f14775a096 0x1b3c49783528f1f 0x1aa462a82d89067 0x2bce53382d8925f)))) (q (q (q (w 0x1b4c288860718b5 0x2ee60b687b68a23 0x19c25ddc72b20b9 0x342a605c4290862) (w 0x22b424d84db0072 0x316e0b78ac698ab 0x1b8c21886af07e9 0x3cec5974d178dca)) (q (w 0x34b61cc839f0c72 0x259273ec3010fe9 0x355c45d8d59063e 0x414480818302fa) (w 0x22b426d80390536 0x126c25c84bb080e 0x3d5673e806c92cb 0x2596480818112c9))) (q (q (w 0x419e4208aad1125 0x1b3c422869f15e5 0x5bc83389290c56 0xb8439c50678da6) (w 0x1a6452386e30ede 0x419c69686cf0d52 0xa7c15c818302fa 0x136c45680f918aa)) (q (w 0x12e425d84070a1e 0x29840e1476f8936 0x8c439a90670e56 0x7ac348829d0432) (w 0xdb400a82b903de 0xe407c876f0302 0x143c25d88ad09b6 0x1dbe4b2849b0972))))) (q (q (q (q (w 0x4172523c6410dc9 0x1d12696c3c90732 0x5f445d4745863e 0x1dbc85350678536) (w 0x1dbe0368f55054a 0x1ff27aac18320cd 0xbec832476f8ede 0x101c26d88050a2e)) (q (w 0x419624d84b90976 0x1cb482e85190b39 0x419e11882190e72 0xae40f581ef053a) (w 0x136c01c8181002a 0x12e425d8407115a 0x5f4832508b8936 0x422c62a829f0572))) (q (q (w 0xa943b7806d12ca 0x1ac417086e28edf 0x1dbe51b876e92cb 0x31562f4864d1641) (w 0x60c6ab85191ab1 0x416a832c4070302 0x97428c81e90b3a 0x3f6436286190e72)) (q (w 0x1cac6968d570f26 0x1c1c37e86fb0f3a 0xe425c84bb080e 0x1a54456849b09b6) (w 0x7ba2cec2b9053a 0x167400a81eb20ce 0x101c83282b9053a 0x136c01c84b90976)))) (q (q (q (w 0x1dfa2cec8ad0936 0x18661c983990ed2 0xe4c30c87690f19 0x416e3bf86988f1b) (w 0x1d543ad839f0d66 0xbe43c68371165e 0xae40c18a630a32 0x101c2ce8003053e)) (q (w 0x126c26d84b90976 0x1ce22cec76f00da 0x186a359c26504ba 0x17d42e2476f881a) (w 0x1dfc83c478d8c3a 0x12ec0c184071ab2 0x126c14d89010972 0x101c6ab50658732))) (q (q (w 0x24026abc4b90976 0x41946ab50678302 0x419c381849b1922 0x1a62845c107020a) (w 0x1b1a84ac2cb05ce 0x422c03650a98d22 0x126c2ce88ad09b6 0x1676581884880db)) (q (w 0x25545ba508b906a 0x347c36588450c56 0xe6c6ac50ad8d6a 0x1adc1fe4d5986ba) (w 0x422601a9088a163 0x137c01b803103d5 0x42b44505089a112 0x89a859c89f1126))))))) (q (q (q (q (q (q (w 0x2dd2113c5c30046 0x210442990b5866a 0x42e65b985d0a16f 0x1fd41958b75100d) (w 0xc0403688050a96 0x42f602c83d4a177 0x154c2a58ded0ff9 0x12e428787f50fa6)) (q (w 0x1b418082a50936 0x41406750bba176 0x10d42ea877e819f 0x41941fa81ad0d32) (w 0x1c1c7aa8e790f02 0x33c00387031aae 0x39ec83382f9029a 0x12ec203829b1b16))) (q (q (w 0x24040be849b0972 0x6d436d8a78819f 0x1b20a6c2cf059a 0x42ec64890bb019e) (w 0x167c3268f92819f 0x1e0619a86f08db7 0x33e24d8a63019d 0x30d253cc1b50ba9)) (q (w 0x32c26f8ac30792 0x41d21e4c3710e0e 0x1cc43aa83c90006 0x1da439d83f50e4a) (w 0x12e425d84071b16 0x1cbc82e43c98936 0x342c38b8017002a 0x137c2e780cb0212)))) (q (q (q (w 0x1a541e4842f086a 0x81a1e4c49b0976 0x10ac85e42078e4a 0x1d6c3b48371085e) (w 0x140009089040e 0x12ec6c584070792 0x1b4152849b0972 0x101c7814207819e)) (q (w 0x347c57688488793 0x385485690b31dee 0x1fc440280f90ffe 0x10bc215843509be) (w 0xf26287854b0792 0x28fa46bc8d70da5 0x2cd40bd8aed1a5a 0xd6c30e8ef71a3e))) (q (q (w 0x1fcc2878803147f 0x2cbc28788d70ffe 0x235e20387690e62 0x31a42e690411545) (w 0x7bc0f584df04c6 0x5c00a810920ba 0x235a696c7310006 0x1d1c3898d2d019e)) (q (w 0x1b42ac849b0ed2 0x416a46bc407054a 0x7ba73cc6d70c72 0x19cc1e68ba3043e) (w 0x1da41358e791c2a 0x3e4c46b88049f27 0x1d1c3898d2d165e 0xa941e485590ed2))))) (q (q (q (q (w 0x1b46c58207019e 0x126c25c84bb080e 0x235e3ad87248793 0xf547888d2d86e2) (w 0x10ac26f8031006e 0x137a7c9c001085e 0xe6c02c8f11006e 0x3e4c3b48b2f0e4a)) (q (w 0x28fc42b4f938002 0x35ec1ac4a3f90a6 0x28fc84288e306a6 0x21044948844947f) (w 0xc8a51fc7f1147e 0x6c434686e105c2 0xf1c61a8f110b9e 0x28fc73c8f33079a))) (q (q (w 0x12d43838b2f018e 0x1da43a787310e4a 0xfd43a387850aba 0x12e428784071f26) (w 0xf1e24d84bb1b16 0x137c73f8b9f0d31 0xc00b80150212 0x3e4c3a38713078e)) (q (w 0x362c25c850f080e 0xf24402849b0976 0x362c25c84071f26 0x1b406782070976) (w 0x2012084c49b054a 0xf2408487f1210e 0x362c28784071f26 0x1b424d84b90976)))) (q (q (q (w 0x16f2084ca37019e 0x5441a542078d36 0xf1e2f485bc854b 0x3ef41e4c1051755) (w 0xb1c26f474f8546 0xd9400a81eb074a 0x1d3c34c8707002e 0x1d3e2ac849b0efe)) (q (w 0x1c1c00b801503d5 0x2e7c3a7477f9e1a 0xfd43b0877f036a 0x126c7c987690e8e) (w 0x143c6c58bf10ab2 0x126c25c84bb080e 0x316c42d474f900a 0xd4a3bfc7ed111e))) (q (q (w 0x69251fc16f14ea 0x9ac33b41a58c56 0x1a5461d86f294eb 0x6d453c85d30c6e) (w 0x2eae29a83fc973f 0x1b4067874f0211 0x4263bf883480db 0x1b21e3c59f078d)) (q (w 0x4252036c1df0d82 0x97433b474f8542 0x20123bfc6710c96 0x238c3e94c359372) (w 0xcd44ec8d6698b7 0x1b484649d9854e 0x35ee18c873c80db 0x39fe3048a8516c5)))))) (q (q (q (q (q (w 0x20127c9cc1f0fb1 0x77c06787f116ee 0x143c527806d0b46 0x3be446d406d91a2) (w 0x18dc8158fd6819f 0x2fc27decb95036a 0x1b43f74fd78a1e 0x39ee14d8e7aa057)) (q (w 0x352e1ac82831a95 0x416e04785fb1c61 0x246282ec955164d 0xb0c15e89430552) (w 0x32ae65584389287 0x251c72d86b91d2d 0x247413b8a5d1232 0xcbc48c4e9786b2))) (q (q (w 0x294a832c35906a6 0x2c0c15e8a538552 0xbc474682d6a0eb 0x3a367be8213055a) (w 0x399a843cb030fe5 0x17b46ff508996da 0xbcc17f873c9bff 0x6ac57e889aa11b)) (q (w 0x25ce0478972a12b 0x42b62fb861d0b89 0x1bca859c62907f9 0x11ac3da50bb8c6e) (w 0x17ec6c150bd8b0e 0x430646d8804a17f 0x430e468850f0a5a 0x431614785fb0401)))) (q (q (q (w 0x84a49fc113127d 0x1fd2863c27b050a 0x39a442a50c9a16a 0x43360cc89f0a197) (w 0x2aa861d0c3100d 0xf94027847304a2 0x433e58387f48157 0xd4413b82831d19)) (q (w 0x14482a4e8d866a 0xdb47808854a0ab 0x212c24d88f70be6 0x3c060b0858291ef) (w 0x2dd450e844b0add 0x3df64aa8f7ca1a3 0x433a869c9c912a9 0x1a22867c7f101f2))) (q (q (w 0x211a86ac4870bf6 0x356425d50d79682 0xb6286cc5190936 0x436e07c87f50656) (w 0x1a0a746c6b51d19 0x43762f8864d050a 0x38fa86fc48507f9 0x97c1a550e1854e)) (q (w 0x1a8c3d650e38632 0x7023d6c5f31c7e 0x181c2d750e5846e 0x43a645f87f2a1cf) (w 0x43ae0aa8c5b1606 0x2b1a876cb03107d 0x397c86a50eba1d6 0x2bca877c28d0bf6))))) (q (q (q (q (w 0xa9c726908501a2 0x55462d90e9096a 0x1ff474b8804a1e3 0x293c87590f121e7) (w 0x1fc43fa902b146e 0x43c655586cea1d7 0x80a30cc6190d31 0x66472d85f91232)) (q (w 0x238c52790f2a1eb 0x430c2a990eb2056 0x238a879c7f10fea 0x4ea471d0eb146e) (w 0x43ac87988e31aaa 0x3c03b813e946f 0x38407388ad01f2 0x43ac81588e3146e))) (q (q (w 0x238e3f887f521e6 0x7e410085f70351 0x35560088706946f 0xdac1d290d9096d) (w 0x1cc43a386fb0eca 0x8ec01d81c10e56 0x137c46382d10b9a 0xd947c050d98936)) (q (w 0x1bec1b584ba9f03 0x8ec0e0872b0e8e 0x3f2435784310b9a 0xc6c48981050dca) (w 0x126c26d803900da 0x41fa1b5d0c3115a 0x425c036849b06da 0x425e1b1909a9227)))) (q (q (q (w 0x2344203891307e9 0x430c2ac85570976 0x1f4c25d90970936 0x4262489c8e30936) (w 0x101c1fa907f02b2 0x41fe46884bb1f02 0x41fa84bce510ffd 0x244c3e980fd0202)) (q (w 0x155c471806d0936 0x4362489d0c30ab2 0xf242ac855700da 0x1b8283fd0c30636) (w 0x425c3f950998c82 0x26046d7509786c6 0x1fcc5a2cb450fee 0x244c24d84bb212e))) (q (q (w 0x1a3446050d9a056 0x43ce86687fea1d7 0x43de0e785ed03fd 0x1754460831d037d) (w 0xe6473386390d1a 0x42b442290f71086 0x3c0cc802f00ee 0xd8c87989eb108e)) (q (w 0x39c070806d078a 0x399e24d84bb06b6 0x2bd44bc83050c35 0x2ac13788010722) (w 0x5b45dc880321c2 0x416c49f81cb0226 0x1fdc007808f1c6e 0x399c3f980ab8ffa)))))))))) (q (q (q (q (q (q (w 0x1da4398879b149e 0x234425d835b080e 0x126c86c80e101ce 0x15642ab855311c6) (w 0x1e6e489902b2186 0x126c856cf810975 0x238c861831b0792 0x36bc43150d9820e)) (q (w 0x55459f8bb8a1e7 0x23c09f90f79006 0xd6c3fe87f720b6 0x41fc07c90d90976) (w 0x1564489879b0636 0x238c24d85530aae 0x18623cdd02b2186 0x186624d86ab0a2e))) (q (q (w 0x40ac24d90970975 0x399c831872a9227 0x23442038f77149e 0x244c861849b0976) (w 0x20e2489d02b11c6 0x293e8798e511b5e 0x168c5a28daf13d5 0x126c25d80f9149e)) (q (w 0x244c815879b115a 0x20041cf873a949f 0x1fcc87080ab0f2e 0x3e4861852d0a32) (w 0xd6c456849b09b6 0x234425d8d9b080e 0x244c52780e101ce 0x238c24d879b2056)))) (q (q (q (w 0x420c3e940aba186 0xc1427a4913802a 0x13d624d84db0072 0x101c27a80ab1225) (w 0x238c3cd88ad11a2 0x1f4a27ac9412186 0x2ac45684f501fa 0x238c3cd836b0f36)) (q (w 0x2a247a640ab8fe2 0xc04055436b9cd2 0x143c6f68e7c89eb 0x1ff4468854b0156) (w 0x18623cdd0c30aa6 0x18661b18d59053e 0x4ba471c6410ce5 0x426c6b4801502a2))) (q (q (w 0x101c1fa806d0eae 0x1f4c86185590aae 0x23443abc79b1282 0x1fd40b790648f37) (w 0x81a489c0ab0602 0x293e68f85f70c3a 0x316a53dd0cb14f5 0x29ec28c90651ad6)) (q (w 0xf141b28f770732 0x136c1c88579080e 0x55c3df4a7b8936 0xfa4028808d025e) (w 0xd6c3ed884b11ee 0x23de24d84db0722 0x17ec097805107d1 0x41943fb880302aa))))) (q (q (q (q (w 0xe441ad88f70fa6 0x23de24d84db0072 0xc8a3a8c2370ea1 0x1ac45a2c7350e96) (w 0x1b7c3728ba10436 0x10a42188c0b0cea 0x146447b87751f3e 0x136c01c84f514f6)) (q (w 0x1b424d88ad01f2 0x2504203879b2186 0x6a40fd48f79226 0x14843fe49139eca) (w 0x1b9247bc7f311ee 0x10a421886751b9e 0x234647b88d09283 0x411425d85170c31))) (q (q (w 0x348a30cc49b0d56 0x20746c28aad15f2 0x13d4406816f0c32 0x202c85380ab2186) (w 0x22b424d84db01f2 0x143c3cd806d11a2 0x1dd44a08f9e8c33 0x101c28c891f1036)) (q (w 0x13d4406816f0976 0x430c2878619101e 0xe407c880b214e 0x2344456849b09b6) (w 0x126c25c879b00da 0x186610e818c89eb 0x126c27a89bf1029 0xf3a036c06d11a2)))) (q (q (q (w 0xc8468b44038806 0x87438386fd0e72 0x101c15c8965002e 0x26dc45681050976) (w 0x126c73d829b0eae 0x12e403680ab2186 0x31441aa406d8936 0x126e54485e08157)) (q (w 0x3da416e82531511 0x13d60e687ad1c7e 0x1d5e23e837907c9 0x344004811301e1) (w 0x1eb61e183e68f37 0x4312405c195141d 0x19442f048ad811a 0x9ec0e3820091a3))) (q (q (w 0x250631c8a9491ef 0x24f24dbca0f0425 0x24f604789730bf6 0x26da53dc16f1d2d) (w 0x80c1218e5b159e 0x23c2fc89b783fe 0x28145154a958332 0x2be60418eec940b)) (q (w 0x345e37086370bc1 0x238a4dbc199136d 0xa47544d239716 0x84a6acc5c10b7e) (w 0xaa448a4d9b845e 0x174248ac2bd0586 0x399e31e8dcf8376 0x3d1a73dc60f1f59)))))) (q (q (q (w 0x10b43394ea99e62 0x2be44db4eed8cee 0x265a24bc4970bee 0x13fc2a049b78cb2) (w 0x238a7b4c41f15f3 0x15c0954fad84be 0x411631b85e4a057 0x3a82dc39912f1)) (q (w 0x90c0ee50639506 0x420e12c8674a0ff 0x425e29485171261 0x2e4284dc5a90975) (w 0x430e16790a7846e 0x1a2a862c4830b2d 0x394c6c150cb88fe 0x4fc7d38b40a1b3))) (w 0x2ece1898bb2a1e7 0x411287cc1bd1339 0x1a3437150458722 0x21f7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,792726454290980997),(34,13825794191),(35,1035941177416278159),(54,712789),(64,923348437818286213),(69,8560226109437932413073),(76,8412530502476195242009),(82,539804728798110070748749037703),(85,1085473625820577952),(103,140204712927438),(105,108312298430598),(110,100067639189659),(121,116560313385109),(123,139653010940118),(132,76772250349281104523329560),(144,963869838073323654),(166,8275537585286510760625446454632470),(187,124801348304932),(210,76473302878739515617616004),(243,76473450488747290592059524),(248,8265100717857529208985),(259,1130533264413204676),(261,175375997321260),(275,71335072983970160288530573),(284,30239925592079),(286,990909029768831124),(298,131957436235919),(314,16980345011),(331,8855301951524280041616),(338,51131653275696),(344,1139534964633067667),(370,68726725288021),(374,1040442026653720711),(375,124258908332187),(403,1432213955031851062),(404,4648867771589467684908),(405,106115690905654),(406,4648863265240792809516),(437,76775645023141753464930473),(483,1085497268072390852),(484,47832917008403),(493,8707894637619850805385),(506,224306412503116),(513,418877101442646084),(537,38387453479846891496267846),(540,132504104714409),(541,572019280922140745),(561,563003284902903825),(568,33853465129440271045066768),(586,1080987069898621072),(587,9335137994713458876569),(589,628946084066479763372562038950),(595,15052948535398095282194),(634,76775645023126360302100630),(638,4685896383670841393178),(648,9335043392730789879876),(673,138553499295956),(676,33853944789819433645621292),(687,1135030266232520901),(696,1026937826452086931),(698,55531042119757),(718,1144013821087563830),(722,37936372719621),(723,4501496501875354517541),(733,9335083946572275687572),(741,1148524020133937302),(747,1076488417469587590),(780,1315106069458231300),(822,563012082607079492),(830,140204713058497),(854,68726725271643),(857,1783487578738401321),(863,1017933926738911410),(865,106115624075313),(877,1148550411634647206),(891,213856219611140),(892,53332622876704),(893,216055242866692),(894,218254266122244),(895,12953444519),(896,213858904293420),(897,222652312633348),(898,3318039),(899,224851335888900),(900,959366236768223379),(901,21761550277852453192908804),(903,3350793),(904,68726255394893),(906,3252503),(908,16980476083),(909,3350807),(912,3219749),(913,3252517),(915,3350821),(916,3186983),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,213861052039244),(926,222105241501740),(927,224854020571180),(930,69825297080375),(931,216060075294796),(932,69825297129531),(935,441397847418920998),(936,123617351082568498106777639),(937,1040435979809554582),(939,8301958181607116439685),(940,3252549),(941,3318085),(943,3187015),(945,3252551),(946,3318087),(948,222657145061452),(949,14757823148216879308818),(950,217709342736460),(951,13429788191944442880044),(952,224307217989731),(953,216060880781411),(954,6752183940748373975134),(956,68725181653069),(957,3318097),(959,906210194089666827543739220009),(960,1148555358832697527),(963,3318111),(964,1139543211574468808),(966,9335137994714801275044),(967,8560329705973257527431),(968,454910296507981865),(969,59380406329385),(970,9408979020803848446100),(972,140202833862860),(973,954863736451145863),(977,9335065928324669931654),(978,1148550411634589886),(980,8892362091552025682056),(981,8892362091551219982469),(982,4706088545150464936051577227116678),(983,8892402627798036652237),(984,139103322153108),(985,1148518522240204950),(988,756683907134595081),(1029,9335097462319832473769),(1049,9335043399328665165918),(1106,463922444504809545),(1107,1148540514956067020),(1108,104465887043734),(1109,69827377741886),(1110,1085478022457639057),(1111,563009333223923780),(1112,140200686117036),(1113,69825297276990),(1114,1148536116574019782),(1115,463909248217432086),(1116,463922444504735766),(1117,21103522817663573781386730943262277636),(1118,1071984270166614182),(1119,47832447057945),(1120,572024230469492798),(1121,140203706269907),(1122,959350843269857414),(1123,572017629976780822),(1124,51682885394454),(1125,117108257235078),(1126,34088551882774),(1127,1148557009039925461),(1128,8892375605650314879142),(1129,1013428127551529110),(1130,959382182841196677),(1131,2662693),(1132,60480052568134),(1133,17114833116),(1134,990909030104211609),(1135,66498004196050639363276864),(1136,192970331111500),(1137,572019282331172911),(1138,869278850789474400),(1139,1139531662205370392),(1140,990875489361952792),(1141,689133215487361088),(1142,123705863905344),(1143,64987179143083960426365063),(1144,1148555360108077246),(1145,7121010734182173556790),(1146,454910297179234340),(1147,8892375574860163776647),(1148,8707894651363880632489),(1149,8560329705974398525606),(1150,1040449725517078678),(1151,69827377872990),(1152,3691421732),(1153,572017632124526614),(1154,572017632124526662),(1155,572010484829126688),(1156,6510256196),(1157,990909030104408265),(1158,69827377872958),(1159,17114833132),(1160,563003285440167968),(1161,70126110063690805182537894),(1162,99517480640660),(1163,3172948079714691497988),(1164,106115355779241),(1165,30240126607365),(1166,132504104542368),(1167,1085491220020011168),(1168,6752310054179102392352),(1169,139104999932013),(1170,76473781971622239651889184),(1171,7379386762146062336052),(1172,139104396026076),(1173,9371635122109512581172),(1174,8855126288044705611828),(1175,9261089781600605954142),(1176,3320765255823988736044),(1177,968374537145360519),(1178,14295670931),(1179,968384434159108228),(1180,100617260548159),(1181,120960709206164),(1182,72846082571931021915398279),(1183,855784545856987271),(1184,572024780225306694),(1185,1148524019999645844),(1186,55529901023268),(1187,139102986313902),(1188,1044947826982305928),(1189,7933045790086737297440),(1190,105015844151461),(1191,139104395952333),(1192,571992890495336480),(1193,855784546259771542),(1194,140200551833772),(1195,9297843613625530097688),(1196,6641553030194527731764),(1197,7895931627206777421888),(1198,8892375584755768656008),(1199,56631627382820),(1200,16980344941),(1201,8302003219252859027591),(1202,8523595835),(1203,9335137999664684245200),(1204,116010759012502),(1205,1139534415481462938),(1206,1139534415682732237),(1207,5704810547),(1208,572019281996005438),(1209,8892344063958369771673),(1210,1144045712428294318),(1211,981901830849675412),(1212,572019281996062790),(1213,9335137996364538290345),(1214,4685909891719199383574),(1215,118207768879236),(1216,100615582834820),(1217,8892235973167320187016),(1218,9371635123209427206198),(1219,1017935026519163058),(1220,70125114011524982825549849),(1221,905311496300576913),(1222,571992890495352870),(1223,8560320698775009566884),(1224,201766424133708),(1225,572008834085085206),(1226,38387195238940657437827113),(1227,140204713033950),(1228,900803498021822473),(1229,3320765255821304053764),(1230,2140029502323630850052),(1231,76171182117838041390874820),(1232,508963389318750249),(1233,572010484829143110),(1234,8560081976655388745861),(1235,9335097462319832735940),(1236,34088551882790),(1237,50583239729157),(1238,59380406575172),(1239,486444291267928132),(1240,1126024165750956215),(1241,454892702644117542),(1242,100617327853740),(1243,1148557008704356559),(1244,69827377856604),(1245,571992890495377446),(1246,1139534965237235890),(1247,6510256210),(1248,8412616123095850721344),(1249,8855464076159572877366),(1250,508960090381426720),(1251,72846562326915467196104877),(1252,1085498367650955437),(1253,508942496181854240),(1254,76171219038349435975893196),(1255,140204578291884),(1256,83015275585544),(1257,508960090515308561),(1258,454914145604223049),(1259,50583239565348),(1260,77077507372001861825790112),(1261,106114617499808),(1262,1085495065357181009),(1263,8855464086055177527368),(1264,184665178586136593),(1265,328801260268757017),(1266,8412616116498780954676),(1267,201764276387884),(1268,10133700633),(1269,8412616117598292582454),(1270,563017029805252677),(1271,250093509938992619872183500836),(1272,12282405028),(1273,69823804956922690162450582),(1274,71939646596761015184359593),(1275,58336574326533675205632049),(1276,508960089106333704),(1277,4169401049959085973529),(1278,1026930671908069381),(1279,508960089106333764),(1280,495452588020785190),(1281,68726725247061),(1282,4612194984565687418948),(1283,10804731912),(1284,454910296977907782),(1285,9194176537),(1286,900799097895395409),(1287,9335097462319832473764),(1288,69825297104947),(1289,53332622934041),(1290,60151070112832410555760727),(1291,122602056810528),(1292,247715573369208839),(1293,1126004372998119578),(1294,140204713033918),(1295,8781695141208057897161),(1296,40134322102277),(1297,30240126844950),(1298,391851654179504150),(1299,8560320698775009263749),(1300,47833453846550),(1301,563017031214735452),(1302,454892702174330888),(1303,118211594076255),(1304,109953914503193),(1305,3726571094801937383449),(1306,1126024165952250003),(1307,596741507091464576815783280772),(1308,122060220833942),(1309,4649007398023202455628),(1310,905316444572688532),(1311,9408852893623049724052),(1312,125352715100269),(1313,131956697178221),(1314,131947905556553),(1315,572019281391763503),(1316,120960574455877),(1317,118211795779732),(1318,8486403092793753395252),(1319,9335137994716076343465),(1320,1085498367650930864),(1321,77078356052838589528449203),(1322,328789163828887577),(1323,495452589698629654),(1324,954846694020915332),(1325,140200685863057),(1326,139100369068205),(1327,508946894765105169),(1328,572024230469492830),(1329,8389304402),(1330,139650863194285),(1331,106115691372716),(1332,117657945956485),(1333,1013428127752904902),(1334,4685981958109867147281),(1335,1040455223679312073),(1336,118210789040275),(1337,55531042054180),(1338,508966136890007593),(1339,9408965501208202059959),(1340,495452588557656105),(1341,9335065917328211648665),(1342,60480052568102),(1343,2761029),(1344,125356876406952),(1345,109413689344135),(1346,12147916837),(1347,76170628670473785577177292),(1348,1144046262788087982),(1349,38387490413869084560539692),(1350,463922444504735782),(1351,8781695141208258961583),(1352,69521167673649411661299865),(1353,91819959591047),(1354,9335083936124767641753),(1355,1013430876196380832),(1356,1139534414541824160),(1357,1085491219684516000),(1358,1071983720074371111),(1359,1040455769877504071),(1360,563012082606833700),(1361,69826370846779),(1362,87971199107205),(1363,508946894630821896),(1364,508946894631018513),(1365,16845807764),(1366,132504104657056),(1367,463926292795432998),(1368,56630687752199),(1369,131400163344478),(1370,106115154313361),(1371,1148524020133937318),(1372,12147826821),(1373,819750800968704151),(1374,105014636109975),(1375,139105000104165),(1376,8855473099851636269140),(1377,463918595878494230),(1378,1044962122310688903),(1379,106115020095636),(1380,959382182505652377),(1381,122604070346814),(1382,572025879736934494),(1383,15235195044),(1384,124806717800596),(1385,968391031027835033),(1386,1148555356685082799),(1387,139103322087584),(1388,8892402626148500578480),(1389,1148541614467629206),(1390,1085494519158849702),(1391,360328106927792145),(1392,12953321535),(1393,508966136420106257),(1394,1040432131183132807),(1395,1031423832416747653),(1396,131403921899695),(1397,100617462079638),(1398,9335183005420965167254),(1399,8560329696077853819015),(1400,1148541614467727510),(1401,869295345343234198),(1402,572019282331623472),(1403,1080943079768596521),(1404,1008928926910283980),(1405,1148518522441531542),(1406,56631627399206),(1407,16980476027),(1408,139104060407931),(1409,12282405012),(1410,8855121781692070961176),(1411,1148524020133961878),(1412,1148550412104114353),(1413,7859218307238809895077),(1414,8855391997672062066729),(1415,532369531816794499237045960839),(1416,8855337954475728314409),(1417,9664471073),(1418,116558434312327),(1419,855784546460950663),(1420,8855337958878606925848),(1421,1139534415078768788),(1422,1062976521021980836),(1423,1148544911525994671),(1424,1071984270167023814),(1425,2064449),(1426,138550679445558),(1427,1148550411030347948),(1428,138553900974145),(1429,140204511576127),(1430,1148539959025000470),(1431,30226466255621554296102916),(1432,132504104575136),(1433,1130533264211607716),(1434,9335115476717939490980),(1435,9298185943824139460677),(1436,125355601207437),(1437,14647138180724011745284),(1438,8855473082259450224692),(1439,508942496181780497),(1440,824242854582960260),(1441,959366238378991749),(1442,2361467000100808409132),(1443,824251651749724292),(1444,7785350250756039655556),(1445,1085491220154384591),(1446,1148550411231920335),(1447,8117526758668903694468),(1448,140204712927445),(1449,508929300297359377),(1450,990909030103941189),(1451,9261305965378909757502),(1452,4169401060404647960601),(1453,7047444454062500708488),(1454,12148162693),(1455,9335079428127093751968),(1456,14315051745353585434628),(1457,563009333827960868),(1458,3136320334185749331972),(1459,508960089106317320),(1460,508960090381459488),(1461,1080994217999302821),(1462,56631425687559),(1463,1080994217999442085),(1464,968389381894357087),(1465,31131979875570177766735876),(1466,140204712902846),(1467,1139536064815734952),(1468,106115355779217),(1469,1787959290313760772),(1470,106114684551231),(1471,4685981958111746252841),(1472,9298167939327208341652),(1473,69825498669118),(1474,1837530776884428881),(1475,4612194980717128228900),(1476,34155733477832071730741252),(1477,69827176046639),(1478,508967237811044429),(1479,138003139313814),(1480,567488741649006636),(1481,64986477986650878703566902),(1482,495452590638030889),(1483,3173083187703512612868),(1484,3173083196499941277700),(1485,69826371149918),(1486,122604070322238),(1487,9408839333338694475817),(1488,69825296998447),(1489,37480722248671019093557292),(1490,59929558425677),(1491,6174761045),(1492,30238717452307),(1493,1139534415615606988),(1494,34088551653395),(1495,10805764121),(1496,53332421550148),(1497,12952526881),(1498,69825498669088),(1499,572010485097603104),(1500,123705863905296),(1501,118478493701241618152095750),(1502,16980476030),(1503,1080994217999442092),(1504,45633893752854),(1505,105559626096665),(1506,14831755346),(1507,75319768064036),(1508,16980345019),(1509,508960089911697440),(1510,108313439215748),(1511,9408924972110828986569),(1512,117110136283270),(1513,999917328869359641),(1514,463924642386993193),(1515,7674777890300112208007),(1516,65894131933376791251583111),(1517,1148536116574019785),(1518,1139527817807634633),(1519,990909030104211589),(1520,56631627014151),(1521,69822679752751),(1522,3726625152843020312601),(1523,247725470047715335),(1524,130299712094288),(1525,25994783138088232987705348),(1526,53332018855968),(1527,22541666271239),(1528,16980344958),(1529,1148549312122929356),(1530,328785314934104086),(1531,40134926139417),(1532,981902929958609095),(1533,2576143337577404545406726624821264),(1534,72846340826363998915141768),(1535,9408979020804653588671),(1536,33853243727977340482420752),(1537,22542136057873),(1538,30226134187202777844858884),(1539,37480832969667857997201445),(1540,178671847522308),(1541,62129655373895),(1542,360328107062009881),(1543,167679415926828),(1544,33852284393686771224117264),(1545,25390246441303524050518020),(1546,1040453574143418569),(1547,572024229395554336),(1548,108312969494662),(1549,22542136057861),(1550,247720521641435143),(1551,1148550411030372535),(1552,4685936903971114770473),(1553,118209782145156),(1554,30239858483222),(1555,56631627227183),(1556,68726255427661),(1557,37783064221886989923090448),(1558,1148557009375469775),(1559,140204713058477),(1560,59380540940324),(1561,3726656680789526233092),(1562,138546988810332),(1563,33853944789827131569438764),(1564,11953868506667541897220),(1565,105007051849766),(1566,9408924972660920287408),(1567,59380540940356),(1568,14942047364883322912774),(1569,14610258205025279508553),(1570,50583239319571),(1571,787368252881775604444546121774),(1572,454889953395154949),(1573,1040449725718405270),(1574,2029367050631890780169),(1575,90712930852872),(1576,132504104681649),(1577,9408924972660920205478),(1578,1148550411634647238),(1579,8191322758106854899847),(1580,118207567093831),(1581,106113677393944),(1582,70126110207819738898407560),(1583,118203875909655),(1584,15053047628335000698926),(1585,1044945627757215825),(1586,1085495067505197165),(1587,563003286044188704),(1588,1819489987478298665),(1589,571992890025566240),(1590,8892375605650314944687),(1591,1148548762098712766),(1592,968389382095954055),(1593,1148557009375445175),(1594,999917329072046230),(1595,50583642480708),(1596,139104060407995),(1597,1148550411030372524),(1598,454903699236519941),(1599,463901000940683272),(1600,34088820334614),(1601,563017030409265229),(1602,463926292258414633),(1603,9408924972109419585729),(1604,8191322725117680476198),(1605,8560329699926614810760),(1606,8892371093253386739848),(1607,8412674679794329354372),(1608,55529028624425),(1609,139104396026043),(1610,53332488609824),(1611,1139548160852967598),(1612,8191322758107861549202),(1613,108311089848390),(1614,68725987065888),(1615,1824027674583752780),(1616,1783495277937418316),(1617,70126220825214540153864254),(1618,121502545199136),(1619,436900845800595473),(1620,7822068058931142991945),(1621,1148557009375207593),(1622,138000857333908),(1623,999917328870326343),(1624,999917328869679127),(1625,70126220933327874010955926),(1626,486444291670548557),(1627,968391031363379333),(1628,8560226111637156855941),(1629,1040453574143320214),(1630,70126110207819738898301060),(1631,70126220951332925597876358),(1632,8892375589155761168519),(1633,594281344819589377503037358216),(1634,1044949476249747589),(1635,70126110207823587592184006),(1636,959382182505652371),(1637,463901001410486308),(1638,9408965509455546138830),(1639,9408979020254428250318),(1640,7674750867053080666247),(1641,8191322751502737924134),(1642,126452360945775),(1643,999917328266616967),(1644,1040453574142902404),(1645,77078319244940828349309135),(1646,1148557009375371469),(1647,14631403599),(1648,8154420255614295228580),(1649,1144046262788169902),(1650,436892599463739424),(1651,3800484178484821090336),(1652,463924644064911433),(1653,563005485335814217),(1654,1067478469435760772),(1655,12027664488512367419431),(1656,277331515718200808123054522372),(1657,463906499438460975),(1658,463901001544548359),(1659,2089231806845254059076751080964100),(1660,56631426162767),(1661,14462814868921438027822),(1662,7674638256168252850309),(1663,140202431144134),(1664,88255311515560969450618884),(1665,55531511914501),(1666,1076486768202145926),(1667,1013431426489106636),(1668,123709890928846),(1669,1992356458997280194564),(1670,53332622876737),(1671,104465885880343),(1672,1013431975842226336),(1673,1035950524204638342),(1674,905307647540011140),(1675,70126220951315329720467518),(1676,905323041642455173),(1677,1139548159779528865),(1678,1139534415078654100),(1679,1139548160853319900),(1680,524947029589566527259999912080),(1681,572024230469533743),(1682,140200686051488),(1683,55531511914569),(1684,1148550411634352305),(1685,454910296508121096),(1686,10810242428942808555524),(1687,69521536631063728872407177),(1688,8892375604549595537584),(1689,824256598612541575),(1690,130299040931908),(1691,999917328870596761),(1692,508960090515644448),(1693,968382783818088601),(1694,4612194980717127925777),(1695,508960090381033489),(1696,99517815898244),(1697,1035950523265114246),(1698,69521167673658758919274630),(1699,508963389319012425),(1700,122602056753184),(1701,140200685936800),(1702,140203907358880),(1703,495452590638030895),(1704,122606351818844),(1705,87971199090823),(1706,224859053506566),(1707,30226281806193013062418436),(1708,70126147164364328548991125),(1709,88517196365916),(1710,2576145822525718206518734099038252),(1711,8892375604550803300525),(1712,508960090515800137),(1713,1062977070912282788),(1714,118211795796118),(1715,8486358058452854882472),(1716,1842020078028251140),(1717,232759931426677612220204130308),(1718,1148557006153957549),(1719,161084493905996),(1720,120960574963781),(1721,1031445275377049801),(1722,454917444139032612),(1723,1031445275242807497),(1724,508946894630887441),(1725,14905261980171605827628),(1726,1035925232349929606),(1727,69520245214845237038596230),(1728,139104060448981),(1729,8892393620598513279152),(1730,123708011634833),(1731,968391031162069127),(1732,1085491220154228896),(1733,6376087637),(1734,391858252256043033),(1735,1126026915805282482),(1736,120960574963845),(1737,53332488618009),(1738,108314043252870),(1739,6509764630),(1740,53330676228118),(1741,12483657775),(1742,1085491220154384585),(1743,8892344075504718184593),(1744,8781695141208057831625),(1745,9408884439714182586569),(1746,1148555360108077278),(1747,1085491219885859020),(1748,1148548761964372158),(1749,1148550411231813822),(1750,70126147096801536703266948),(1751,905316444102901908),(1752,125906229469332),(1753,1031441426750709908),(1754,5132046386948918436923737523142832),(1755,140204712960173),(1756,574468863618817452035002777672),(1757,8707908163812835532964),(1758,1139548160047939789),(1759,1013431975841890449),(1760,118211594543254),(1761,4685909894469454929945),(1762,9371954915622180765846),(1763,117112082899092),(1764,1148544913002610895),(1765,292768063391268881),(1766,572025878461554743),(1767,495452590436704303),(1768,122060220809351),(1769,999917328669024391),(1770,9335137996365948010660),(1771,118211594215559),(1772,123709822853201),(1773,9335137999112780685444),(1774,328780366661992465),(1775,4686035998007800373303),(1776,1139528917520589001),(1777,508960090515251217),(1778,91813382119446),(1779,121506840191070),(1780,8560329692229227577479),(1781,138003609215111),(1782,1013431976714576025),(1783,8449622213886123122823),(1784,572025879736934462),(1785,8892393620597372362921),(1786,1031445275242733716),(1787,8449599694788474871961),(1788,968373436022988947),(1789,1013428127551135879),(1790,1031441426146336915),(1791,1040457421158686884),(1792,9408852908469007327386),(1793,999917328870293636),(1794,139104060408019),(1795,139102516814029),(1796,7674750867053080682629),(1797,8781695141207319584934),(1798,571992890495352854),(1799,571992890495377430),(1800,508967235931873297),(1801,122060489285767),(1802,508967236401635369),(1803,1040449724912705683),(1804,9408924972659309617328),(1805,8892362086054467592393),(1806,8892393620597305114799),(1807,1049465172316979241),(1808,64987400661665223802036359),(1809,69521425950599287018160262),(1810,990910129817165977),(1811,824256599484973119),(1812,122060489285782),(1813,120410952876127),(1814,1062977070777917636),(1815,9408979012007084171447),(1816,8892375602350102446216),(1817,8560329682331811217544),(1818,905311496300576903),(1819,905324141154082951),(1820,13503584177088541343783),(1821,1148524020133838998),(1822,1139534415078768836),(1823,1040432131183288470),(1824,959366238378950809),(1825,108312164221061),(1826,968374535467376775),(1827,1144037465621381325),(1828,117110270763161),(1829,100617461989524),(1830,100617462063273),(1831,905316444572688534),(1832,1031424932129874068),(1833,71637415128354257066598598),(1834,423386197419933718),(1835,99516071190662),(1836,1144046262788145329),(1837,125906632220841),(1838,1085494515534733448),(1839,72241878047169870420320452),(1840,125359158239381),(1841,38386715538020300621275180),(1842,71335183677961894102401192),(1843,508963389318815791),(1844,1040457421293019305),(1845,83569393803297),(1846,110016271317448632945680421),(1847,123709689569481),(1848,1148557009173799084),(1849,999917328065290393),(1850,8449626711987856973988),(1851,1013427028241260745),(1852,1000293939306824141793743487026),(1853,37783101318059662709833774),(1854,1572917),(1855,6678387956154769383516),(1856,72846562344937562689806512),(1857,68725987065921),(1858,9408852905718818726041),(1859,824258248953766021),(1860,4362280982),(1861,563012082607030308),(1862,77078356016810342332309656),(1863,3006791),(1864,7932924198398115102855),(1865,9335065929424987136153),(1866,116010624778388),(1867,9335065917328211648672),(1868,1031442526463664276),(1869,1148557009375518910),(1870,9335178463332792803345),(1871,1071983720276877513),(1872,490936345016475718),(1873,8560104498502420471974),(1874,4686022496006085025847),(1875,140200484135007),(1876,279805279438555332391464910852),(1877,1130525566690705558),(1878,77077802650529023699435670),(1879,999917328870719511),(1880,7859218298442515480729),(1881,1677860872),(1882,38085295888482371839295534),(1883,4706091024657542299553403883536518),(1884,8449599694789079015572),(1885,8560081978854747472005),(1886,8560320698774741164228),(1887,104466155495590),(1888,123709823770784),(1889,4685909891720273322016),(1890,1148557009173881015),(1891,1080994217999302833),(1892,76775681939149551442460846),(1893,995412079304810661),(1894,9335137996365679403184),(1895,8191322725117210673190),(1896,1085491220153835665),(1897,1139534415213011092),(1898,463926291520200745),(1899,55528894382085),(1900,463893304023654407),(1901,463901001544704022),(1902,2990417),(1903,16980222149),(1904,1013430875927609489),(1905,47833453633555),(1906,463918595274121235),(1907,34088820334630),(1908,3959873574),(1909,463901001477644326),(1910,62129655373872),(1911,495452590436966473),(1912,495452590638293065),(1913,47832447000584),(1914,1148557008368713906),(1915,139104395952301),(1916,139103322218702),(1917,6644531285),(1918,423386199231766547),(1919,116560313360519),(1920,53332622934081),(1921,4649011904371877331020),(1922,121502545084448),(1923,508962288800735305),(1924,990909030104211590),(1925,999919528229519510),(1926,47832447107091),(1927,563017029335531597),(1928,88255274414892394825711620),(1929,968373436425642131),(1930,423386197419933721),(1931,117110136520857),(1932,8301994210403799998597),(1933,1080973868241920017),(1934,53332488618001),(1935,68725986893841),(1936,139652338819167),(1937,1080917243191697440),(1938,138546988695614),(1939,1144031959606591520),(1940,117110136406169),(1941,563003286044188752),(1942,37783101318056913930887174),(1943,9408852905719624155286),(1944,62127776063527),(1945,307043285955912527111399260236),(1946,84023517582450822507331602),(1947,122060220457095),(1948,122060220211335),(1949,69826371084375),(1950,30830486416546749686530052),(1951,38386900045993434027507756),(1952,123709689569425),(1953,53332622811168),(1954,1080990362929848399),(1955,30829305680793252013326340),(1956,1144037465621504206),(1957,76775054691298201841582230),(1958,1071983720276615337),(1959,8412679160296561352741),(1960,21762140573662811898560516),(1961,17531416839961858464342022),(1962,2576009637333004807194080471728132),(1963,508967237542551600),(1964,495452587550883862),(1965,495452587550908438),(1966,122060220588179),(1967,1139540463130935500),(1968,55528894382121),(1969,905316443633033350),(1970,1044931881915957381),(1971,1013430876397641881),(1972,1067476271956205780),(1973,8191322753158112985223),(1974,968389931113570457),(1975,999917329071923353),(1976,477901076598062975933941399685),(1977,572024230469533775),(1978,55531042127945),(1979,572004986935435337),(1980,8560329705974398238855),(1981,1783478785128718412),(1982,1148518521837527190),(1983,1031423832416788613),(1984,27203967239142594794635270),(1985,7822338331541218001049),(1986,990909029500002437),(1987,8117526773515532419205),(1988,124807321968794),(1989,391847256133115929),(1990,1071983720075411495),(1991,68725986992210),(1992,963883583378350217),(1993,77077913330981368240717848),(1994,454892702644117512),(1995,959374484917608601),(1996,117110136373401),(1997,1071984270166999175),(1998,391853303446970393),(1999,30830929165428868883472390),(2000,968374537145335961),(2001,463904850171043881),(2002,463901001410486280),(2003,87971199082632),(2004,314473646016419480950440149036),(2005,53332018855953),(2006,572019282331312175),(2007,3800484172986658979881),(2008,4685972946511357853718),(2009,28715419661567709145317420),(2010,1013430876397641873),(2011,1071984270166507591),(2012,3210048751038498021398),(2013,391851654179504153),(2014,631416519219016747096922841129),(2015,423386199232012307),(2016,959350843269759108),(2017,968391028141875336),(2018,968374535937269896),(2019,28715308994614063085436932),(2020,572008833883758630),(2021,391851654649405465),(2022,1139534415213011140),(2023,1139534415213011077),(2024,999917327058518166),(2025,104465887043750),(2026,4685936913316963606569),(2027,16979574877),(2028,6778798125),(2029,31131795439656287464644612),(2030,436884902143983641),(2031,161082346160172),(2032,17531343052985563626119172),(2033,68726725238869),(2034,968378385771577497),(2035,1004372540053184550),(2036,463904850170945558),(2037,328789163828871193),(2038,38085295888475773427105836),(2039,1035941177416278183),(2040,279808000370424894123485380652),(2041,4612194981816908029993),(2042,4685981954812271992864),(2043,4686036006804967137335),(2044,162179173105668),(2045,255045269358156281734655688708),(2046,549710364953654599420469387289),(2047,4685981954812607651913),(2048,34156176249234388490338350),(2049,720660063086321799),(2050,14160724053),(2051,17531453733450004876681220),(2052,810742502202318997),(2053,563005485268770889),(2054,172880058922299996417120099891054009958404),(2055,572024229798355023),(2056,30226244885681618611650564),(2057,68725584339012),(2058,454899299512557576),(2059,454917444138770437),(2060,463926292795170823),(2061,436891499951816712),(2062,69826370871355),(2063,4686036006805369921598),(2064,40134926082070),(2065,360328106927792153),(2066,283753167957860360),(2067,143617668984422448746939432964),(2068,15053106176229332729888),(2069,40133852315655),(2070,14610393325660497461292),(2071,3320765255823988760622),(2072,4612194981816908292169),(2073,62129789599789),(2074,68725987065881),(2075,436895898468458528),(2076,391843405828792327),(2077,30829748429675369062522886),(2078,563017031214809165),(2079,52232104517700),(2080,1819524072808636460),(2081,572019281995808830),(2082,1044962118283944007),(2083,626464157919780220701913645206),(2084,67627347927078),(2085,572019281996005414),(2086,53332488618049),(2087,240189082819664412155060797484),(2088,56631426015279),(2089,959350843336884357),(2090,905332389906620425),(2091,62127776071725),(2092,436884902143926289),(2093,4685981958111746515017),(2094,1148550411030290604),(2095,47831507476487),(2096,9335137994715271078064),(2097,896316943107244164),(2098,106115154387104),(2099,30240126869509),(2100,62128782958640),(2101,508942496181723153),(2102,1819524072808513568),(2103,38085775490320789081276492),(2104,15089828495700107870212),(2105,123616465476733266517180420),(2106,9408979010356273127572),(2107,123315119465542951681663035),(2108,441403896880578610),(2109,10883822211064196644870),(2110,572025878461669447),(2111,1035927981732978822),(2112,815235655193903236),(2113,97314363261008),(2114,954863738464436370),(2115,12147916854),(2116,88859848212345678522023959),(2117,1143995677668720692),(2118,222105711321134),(2119,12885172249),(2120,508942494772543496),(2121,123708011577497),(2122,9298194932881452474438),(2123,37782363340203724858834988),(2124,572024230469156911),(2125,454917993894920229),(2126,4095641094161963606038),(2127,4685936904520669257750),(2128,1139531665426595912),(2129,100617462005910),(2130,9335065931073784979616),(2131,567488741648990247),(2132,68726725247027),(2133,8892371098750475092164),(2134,27203967257159742351622150),(2135,8892371089404626256068),(2136,139105066926284),(2137,1139541013222342862),(2138,1148557008100139191),(2139,77078356079876674463203382),(2140,272377942098461808596523040772),(2141,140202632265839),(2142,45944494316609227370790936),(2143,8892393616748611764393),(2144,17114562684),(2145,38083524784859270275760150),(2146,1085491220020043936),(2147,132503634845865),(2148,1148557008100057152),(2149,8892393620597171101872),(2150,125906363785385),(2151,1148518514588811287),(2152,9408979011457529856190),(2153,77077913403060406514606263),(2154,8892402623947866505385),(2155,76167972019532010070442038),(2156,4888635187575354696363356712386736),(2157,6752310040984895799319),(2158,9408924974859943256233),(2159,1013429776953229457),(2160,1040432131384615062),(2161,508942495712141344),(2162,10847144917140509089798),(2163,130298906689572),(2164,100061396860953),(2165,572019281996046398),(2166,1008905832266203190),(2167,4888630234908097343743416488960169),(2168,139102986346644),(2169,824246703007793284),(2170,8449514115399096279176),(2171,8855450553817697361982),(2172,255033179546521786635035754500),(2173,69825632911422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c327efcfdf0319 0x17cc719470d8e42 0x35ee18a8d7a9c67 0xff287ec95521a1) (w 0x440623c90ff8906 0x18a41bb82070d95 0x18945338350840f 0xe8452b5103851a)) (q (w 0x99c7a951058202 0x442635c8918a20f 0x251a7aac1811ea9 0x3e43ba510b848a) (w 0x119c56f510d89ba 0x36de6db88b0a21f 0x112c5ba51118de2 0x2782889c6b50dde))) (q (q (w 0x59460149e182ca 0xb5c37f8d66a22b 0x42c685886cea22f 0xf9a88cc9610f25) (w 0x193c344511b871e 0xac76f838aa23b 0x18742f485bd0b7e 0x6942e0511f8b3e)) (q (w 0x2ffc34141a58b7a 0x2ffe694864d1d36 0x44861bf81a30b81 0x1a2a891c64f07f9) (w 0x31441bb83fd08ea 0x802892c5bd0d6e 0x1a6c89251279232 0x449630e8abf1926)))) (q (q (q (w 0x236c5ba84ff21a1 0x3da448751299b6e 0x299c08787529ed3 0x44b61248660a257) (w 0x178a897c6b91435 0x299c16b449b8936 0xa9c0e68e4d2263 0x44d60318eb2a267)) (q (w 0x299a892c5f52249 0x121c83051379c9a 0x44e601e8092a0c3 0x4a289dc1030fe5) (w 0x14ac25c513d82aa 0x45060aa8b7ca27f 0x244a30cc6191201 0x324c6284913838a))) (q (q (w 0x437631290dca287 0x44724d3c377134d 0x2a543ed511d88ea 0x18941094a95901a) (w 0x1ae463686d3228b 0x36828a3c6cf0d36 0x188c1fe4da18c9e 0x39c632a8e70a293)) (q (w 0x84a822c1ab2089 0x452e34d86b918da 0x28726b1c5e91ac5 0x1c0c846514d8cc2) (w 0x1b2c34d8e64a29f 0x454622c8ba29ccb 0x45328a9c4051745 0xd94381514da226))))) (q (q (q (q (w 0x455e31586d2a2ab 0x19d267ecf4119f9 0x97c84651598dba 0x457632d8a8ea2b7) (w 0x7b27f8c63b1fe1 0x945e6515f80b2 0x3c2e2b58f0a979b 0x3dfa8b0c2a71685)) (q (w 0x17bc6d04f7f854e 0x294e1538a529b43 0x3baa6dad0611b69 0x1a7c4974eeb8376) (w 0x436e16290da925f 0x436a7b8c16b1ee1 0x10f42ef50db8daa 0x459611486cca2c7))) (q (q (w 0x19d28b3c151097d 0x1ae48a25169a2a6 0x1a228a2c6cf0da6 0x3e2a8b5c4750cae) (w 0x194097516d8636 0x1a028b8c16322df 0x14d436751739cbe 0x3b1c1ac51758d6e)) (q (w 0x10643654ec78d9a 0x45e634f82dea2ef 0xfaa7bec04b1ef9 0x18e479e517b80f2) (w 0x884339517d8c7e 0x3a3e7478646a2ff 0xae2325c9e70c95 0x39841f249e78302)))) (q (q (q (w 0xdfc87951818282 0x1a6c50785c307c2 0x299c4a6862b0d9a 0xf861ac8353065e) (w 0x160a507c5691a21 0x2afa8c1c6fd1ef6 0x5bc5af51858d6a 0x462631783fca30f)) (q (w 0x462e133825f0e7d 0x1b928c6c0f921c1 0x154c4d18fc9208a 0x46466d083fca31f) (w 0xf661ec84110715 0x3a6e74d90dd12a9 0x18dc16f83130dc9 0x3e42f185e50d46))) (q (q (w 0x154c4d184dd0722 0x14f461683fca1bb 0x3a1c4c251938a6a 0x2f241094985858a) (w 0x3a1e0ac88be9793 0x194472e8f9113e9 0x1a6c36749f58422 0xdae129836a9cbb)) (q (w 0x4a27c8c29f0571 0x404094519581fa 0x466601981c2a32f 0x1b2a8cdc6b70d9d) (w 0x9c68e519d8d6e 0x17ac1bd898f034a 0x14fc1fe519f8b3e 0xcd488951a18a6e)))))) (q (q (q (q (q (w 0x46963288688a347 0x289c8d3c02709a1 0x9f44a351a9870e 0x265c40351ab86aa) (w 0x14dc29f88032246 0x370c2c1854b0ff2 0x1fe26e1c06d0a1e 0x17bc8a3512380da)) (q (w 0x24be2a9892ea28f 0x24bc43591471141 0x3e46e186cf0d6a 0x370e097812900d2) (w 0x19cc2c1823f209d 0x118422c86070a1e 0x1a7c49286cd0d9e 0x3e43a982d9042a))) (q (q (w 0x3f74094831305c2 0x20826e1cdc304d6 0x370e3f78dc30602 0x1b042c1855311e5) (w 0x11848c148f38b8e 0x4a42c3805d01fa 0x1fd4479905f025e 0x1fdc8a3880291e7)) (q (w 0x12845c4504f97ee 0x161422c8f3d1346 0x17407e8bf10aa6 0x413c82f812f0252) (w 0x23cc2878bf70b8e 0x56c3f987ef1b86 0x20c43c9889291e7 0x370e76185849713)))) (q (q (q (w 0x240a827c4311e79 0x451e2a984e122fa 0x1f4a8becca511b5 0x96c63548f391e6) (w 0x14ec1808850a307 0x18ac1358b88a35b 0xc4c4f9834b0c4a 0x1a7c30382d905b6)) (q (w 0x397436786d30d3a 0x1b43fc91ad0fea 0xd2a4f9c7ef01f2 0x39768208b89a2b6) (w 0x1fcc3f888f313e5 0x181c3c949f38252 0x27ce84789f2a2b7 0x232426f842f1e79))) (q (q (w 0x263a79ec697053e 0x132a847c59f0bd6 0x7448bc51ad81de 0x251e1aa86cf128e) (w 0x1ffa8d7c8f30ff9 0x3604303862b0f26 0x251c199832f0426 0x46aa4a3c53b01f2)) (q (w 0x467c3e451b18a76 0x18ac53351b39332 0x46cc77091b110c6 0x3cf415c81831b02) (w 0x4ac034806300ba 0x417c29d85c7128e 0x1eda4a3c7ef0fe2 0x3b8609787ef00c6))))) (q (q (q (q (w 0x251c79ec15502e2 0x251e4f99123235e 0x417e1a9910b06b1 0x417c885c15521d1) (w 0x251c41d883f0a76 0x1f4c479806d13e6 0x3d9411481a891e7 0x73475b494783f6)) (q (w 0x3ade22f867093e7 0x299c366822903f5 0x38fc16e869f069a 0x1fc27b2d065039a) (w 0x22f450a51af8602 0x1b7c18986370bca 0x154c86e868f1166 0x16bc2048f3e942b))) (q (q (w 0xadc50890990b62 0x3d3286ec6910d2a 0xa7486e436b86d6 0x46bc3fa50dd8572) (w 0x3fd60b38ff4a367 0x1cf28dacced0da1 0x103a8dbc2f5060a 0x103e305835f08be)) (q (w 0x13f62ab84a109f9 0x3cec1fa860b1d6d 0xbe4185873c9d6f 0x1c0c75b86412373) (w 0x3ade08080fd1ad2 0x62476b83671289 0x1fdc03287b6928b 0x41940aa91bb825e)))) (q (q (q (w 0x55483251bd9b0a 0x10ec75b51bf8252 0x1fdc3ff832b128a 0x46fc07c82dd1006) (w 0x17cc2f887f1039a 0x3e47b24eb78bda 0x3adc83281550252 0x16c2479c8f32366)) (q (w 0x8148464eb7802a 0x23cc3f94e5d9cba 0x367c0ae87b491e7 0x23ce47987d29b3f) (w 0xc4c2f386a305ad 0x240c45983910c6e 0x3f2a7b2c4dd09c2 0x40c46386371f6e))) (q (q (w 0x40ea6f2c1031bca 0x8dc81c821d05c2 0x24047c582cf1de6 0x240a7dbc1030536) (w 0x31347db5039a08a 0x1fc4081829b1202 0x23ce47985c71de6 0x1f4a626cf6110a5)) (q (w 0x3cc412048f391e6 0x154c459918ea08b 0xb3c01d84e0a31f 0x455c73251b3820e) (w 0x1a6c3548d16a2af 0x46fe21e83fc9a2f 0x3d341c886371209 0xe041fe49059cd2))))))) (q (q (q (q (q (q (w 0x28560e68a149e9b 0x101433951c18be2 0x2eee37d8bbaa387 0x413a8e2c1550259) (w 0x1384481806900aa 0x17cc50a504f825a 0x41b6135906c942b 0x128478383930ed9)) (q (w 0x2cee26e84e11676 0x15be1fb83f90add 0x7e012801f0179 0x155c8e3c4a109b9) (w 0x367e0aa8d9ea393 0x19dc33a86132059 0x1ace3b686b308be 0x310a7dfc4a31f7d))) (q (q (w 0x310e7a18585176a 0x40b619081ad1351 0x136a8e5c35b1c79 0x389c86e51cd953e) (w 0x113c0274e278532 0x1a7c1b591b4809f 0x25a416d82dd1c7a 0xdae074853b039a)) (q (w 0x2d5c30283b91e99 0x33b2302c6b71a2e 0x181435386d10b3e 0x9d40ea82df0626) (w 0x216a13ac3c50a76 0x9d471e4605a0be 0xee402785e684eb 0x18144b48274809f)))) (q (q (q (w 0x3c0ea83c506d6 0x9d629d80e301d2 0x20344b491cb1551 0x9d40b6816f0f7e) (w 0x3c0ea83c506d6 0x417a13ac0e301d2 0x14ec13a885702de 0xdae27a836a84eb)) (q (w 0x60c7b08e2710ad 0x20348cf830b10a6 0x14ec302905f1096 0x467c14c8c4c89eb) (w 0x5bc425880d05b6 0x3c0ea836b09ea 0x9d447980e301d2 0xc0407180e91682))) (q (q (w 0x390c007427591e6 0x2c6c25686a51a66 0x37b43fa436b9a3a 0x2aa626e84f58a96) (w 0x2c6c24c836b01f2 0xc04479853b04ea 0x22cc8e686e484eb 0x1fc413a87fc86d7)) (q (w 0xa5e532829684eb 0x3efa5a0cb010dc5 0x3d5433a83c90dba 0x212c17c826d08d2) (w 0x417c42b87bf101a 0x417c41b4b579202 0x31345ab8604989b 0x4fc038807700f2))))) (q (q (q (q (w 0x9d400788ed005e 0x3a407183010a76 0x23b409d427591e6 0x1fc4479830104ea) (w 0x104422083fc84eb 0x4c482f87f48c0b 0x12645544b578a76 0x14ec1808b571636)) (q (w 0x1fc413a80f911e6 0x53411b873e84eb 0x41478683c91f7e 0xa6c6488f550946) (w 0x2f9a082c901043a 0x41614d8105020e 0x6cc26a87031cf1 0x2a8c4b282cd0792))) (q (q (w 0x604082831f1dd2 0x41614d89011922 0x43fa0a6c2750ff9 0x247c2cb8ec10f12) (w 0x5bc55642758a76 0x9d418088ec9553 0x31820a6c8f3029a 0x5343fe4b578e7e)) (q (w 0xe3471e414d8fe2 0x1b40a687f897cf 0x318676083fc989b 0xdec2fa8e2d1b65) (w 0x14dc3674d178c3a 0x34ce35a833521a2 0x389e29b84ab0991 0x1a1a716c30b1721)))) (q (q (q (w 0x44ec6cb4e79887e 0x1f4c86ec2c51e1b 0x3b6e14d8edaa33f 0x1ffa8dac53711b5) (w 0x1fbc55f91cb9922 0x47363fa86b51956 0x134c19591b521a1 0x1fd48e686d50af2)) (q (w 0x260e0478982a39b 0x21928e7c6a505ad 0x1fda8e8c7cb08ce 0x43428e9c7b708ce) (w 0x189446d85371162 0x43462698579121e 0xaea4f0c10313c1 0x33842e151d58322))) (q (q (w 0x475e02080a499c3 0x4766106820f0681 0x1a9a8edc0eb158d 0xc0441b51dd8956) (w 0x478623587c8a3bf 0x478e106820f0679 0x1ef28f2c69b157d 0x1adc7a651e780ca)) (q (w 0x2fda527cd1f149e 0x5bc13a51e982b6 0x47b629d9118a3d7 0x293477889dd1819) (w 0x20b44048601105e 0x1a7426449dd904a 0x47be8f687fe949b 0x402426751f18fde)))))) (q (q (q (q (q (w 0x158c6d250098b86 0x27c45ae81a6a3e7 0x461c3e951f5854e 0x14ec89e891ea3ef) (w 0x47ee7ce87f6a3f3 0x1b3c34e8b550a21 0x40c8fc91fa8a23 0x47d43f791f70fe6)) (q (w 0x21225aac53b1dee 0x47de07587951c92 0x1fb43ec8e711791 0x39c629d8ef723ee) (w 0x30b40a28e0107f9 0x1e540728cdd0a76 0x27ba0a2c8071502 0xd9c2d84c2d83c2))) (q (q (w 0x5645fb4185830a 0x3e2c8a081289c03 0x387410951418206 0x1a6c35c880b218e) (w 0x466a70ec5f70c3a 0x120c34350c78a76 0xa3486383fd0c46 0x1b2c33c8946a18f)) (q (w 0x1f728fbc53b0d6e 0x36028fdc7e71de2 0x93c8fb83fd0c46 0x14ec8a2828d218e) (w 0x37760ab8ddca18f 0x17ec5349139146d 0x299c48981c512a6 0x28de106828d1b0a)))) (q (q (q (w 0x201a89cc8db1069 0x3d1c16751f796a2 0x38c49e800ea3fb 0x15dc0d484ab0996) (w 0x1cb43d0493d9f0a 0x1a945a1838c8f43 0x14ec46e80eb1a3a 0x11448eb83c09687)) (q (w 0x14ec6c88be68783 0xfdc05383c097cf 0x387452743c187f6 0x475e0c187fe9c3b) (w 0x47fe0da83991f75 0x165c8ba8e0707f9 0x224a900c53b02de 0x14ec3675203a232))) (q (q (w 0x481e0b78ec0a40b 0x4ac0aa80f9208d 0xee42f35047825e 0x4b20e9c65d03a6) (w 0xee60818f8b1766 0xee44248a67208d 0x3604315869f106a 0x1a746bb886b00d2)) (q (w 0x207c3f6853b240a 0x411e89e8e968773 0x2c5c0075209906a 0x39348b08aed01ca) (w 0x482e36782a7226e 0x422e41a88492116 0x1b3c0cc869f0575 0x295c18990baa41b))))) (q (q (q (q (w 0x163285dc1031f96 0x344077520f88e6 0x14ec9039200a423 0x47543188d80a403) (w 0x475629d86cf0d3e 0x2f9a909c47d0b19 0x19943434be78d3a 0x1b3c7038be6a42b)) (q (w 0x381471e4be78a76 0x381629d8f4d2166 0x13824dbc569136d 0x42ce08190bb0a96) (w 0x45f285dc3131d4d 0x20046d2854b02c2 0xb24459517d8d6a 0x485e54688b9114a))) (q (q (w 0x161290cc16b0fa1 0x379c5af521ba3a6 0x144607585111bcf 0x46da90ec15b0fcd) (w 0x14942c3521f845e 0xd2a911c45d2443 0x48968db831904b6 0xfd4600805b0e0d)) (q (w 0x2ed40979195232e 0x465e2a985851e86 0x160c913c50f2231 0x201c86887f4a453) (w 0x55455687f2a1a3 0x48b60ad87d2a457 0x1fd42a9922b2451 0x14443e952299922)))) (q (q (q (w 0x1fc2288c15b0fe2 0x154c2c1850f16ee 0x1fbc91485530a22 0x1ff43ff90d10fea) (w 0x36947de88008a23 0x2fc428785830a96 0x1fbc40386b502c2 0x1fcc61790fc97e3)) (q (w 0x201c26988db0a6e 0xe925f8c51117e2 0x173411d84311d1e 0x1b9450882cb1346) (w 0x25f418d81071166 0xc1449843a58aa6 0x4514117897d9d86 0x16142c18f430a1e))) (q (q (w 0x154c3a48161176a 0x14463ff851117e2 0x16147a18bb512f9 0x1ff23a4c5530e92) (w 0x465462045118a22 0x4064080904e92fb 0x46dc4be80050002 0x13640f18afc800b)) (q (w 0x181c094812f1862 0x4472002c0050da6 0x450c343497d8bde 0x2afc35486df0c6e) (w 0x160422987f50c3a 0x43442a989290a1e 0x18745de49a38a22 0x2ef42a98f00977b)))))))) (q (q (q (q (q (q (q (w 0x14444d189290a1e 0x46640f445118ffa 0x5ac8d549a383de 0x44645bb8834977b) (w 0x3b1a5f8c8db112e 0x160c40381550d6a 0x1ffc3c987f09883 0x134c790890f0c0e)) (q (w 0x2fc429f850f1882 0x5545af4c418fde 0x43741954e8f8b06 0x3ca43e9854b16ea) (w 0x14fc48786310452 0x1fbc5f88c411bce 0x31046f384d31e42 0x2fc63fa87ef17e2))) (q (q (w 0x22443e48bbd11e5 0x154c4498a6113a6 0x1eea620c6cf0d52 0x2cf44e988f3177a) (w 0x1b7c62091191062 0x1aa42a986e30626 0x5544194c418d9e 0x1fbc5bb85531882)) (q (w 0x20c2620c51117e2 0x16b40c184011aba 0x35726f3c8b30b5e 0x8546f3889308c2) (w 0x1a3436686070c62 0x1b8c5c188b30d52 0x160c2c08bb30aa6 0x57c3da4d5d8aa6)))) (q (q (q (w 0x14fc7478d5c9bcf 0x154c3f78c410a1e 0x2fc63fa851117e2 0x46da620c8db1141) (w 0x8fc28a8d5d8ed2 0x116436986070ce6 0x160c2c28f430a1e 0x3572747c26b0696)) (q (w 0x29d43398461047e 0x357613586d30c0e 0x19cc303890f1e41 0x9ac2698931047e) (w 0xc142a8854d08c2 0x3574287858705c2 0xd2c74785510a9a 0x5843f7880304d6))) (q (q (w 0x41b45da87689abb 0x35745f84e8f9e86 0x14444014bf18a22 0x3b1e4aa91129abb) (w 0x1fd45f884d32251 0xb9c1914f01900e 0x2982173c97114c2 0x1d464b8904b0ea2)) (q (w 0x4432491c6a91245 0x2292794ca610d1e 0x3c5a7deca610d1e 0x35dc78d4f979f2e) (w 0x1b8c1898bbd0f9a 0x143c367869d0d52 0x219a827c5830b0a 0x465a836c7e917ee))))) (q (q (q (q (w 0x1614761906d078a 0x154c82787e90aa6 0x14445f88f010fde 0x35dc5de87c09d87) (w 0x5d25dec6cf0d3a 0x2ef4419835116f2 0x1aa435c86e30626 0x160c4e9850f0d9e)) (q (w 0x154c5f88ec31a72 0x9b433b48339e02 0x2fc60ea82d6977b 0x3b0e0aa8ab51625) (w 0x1fca526ca4d0d9d 0x4163f781051d86 0x4140aa91db0fe1 0x3c0e983fc820b))) (q (q (w 0x3b0e0da904a83a7 0x144440181052459 0x4163fa88331e02 0x143c3398ea70b05) (w 0x1ad448786cf0c0e 0x9ac1a58313100e 0x357408287ef02c2 0x161422c8e8e9067)) (q (w 0x20cc3f781610aa6 0x4163fe81051aba 0x20ce530892315e9 0x1a74301837b2011) (w 0x181c3658e650d36 0x2e8a491c5c715ea 0x3cec33a84050616 0x20cc2ac863915ea)))) (q (q (q (w 0x3ec478a4d5d8d82 0x443426b89029ccb 0x43ca26bc63912f2 0x1cbc3a64e8f9f0a) (w 0x8dc08182e7037e 0x29f44b889030742 0x3f72481c63912f2 0x1d263a4831d1742)) (q (w 0x1fc2753c4612441 0x3e643f84f0181d6 0x3ec67df90709f33 0x1c1c7d888c92365) (w 0x35a409448c99f7e 0x40261fa8fb19836 0x413e31d839f11b1 0xb9a836c5790209))) (q (q (w 0xb9e8258971046e 0x136c26e80391f3d 0x17142cf86029f3f 0xd6c303817b0b86) (w 0x19c56f867703de 0xf4a56fc3c504da 0x22941cc84991ae2 0x41c647988009ae3)) (q (w 0x1a4c868d08909c1 0x160a879c8a50732 0xf9287ec54d0a2a 0x22cc452510d9a2a) (w 0xa9c58b8aeca23b 0x128475a8eee962f 0x2a3445281bb0d26 0xd0c8e6889c9d6b)))))) (q (q (q (q (q (w 0x1a243289144a253 0x466614685f1232b 0x3ad48cc9129105d 0x3d0c22984550a1e) (w 0x199c83685850b06 0x46660aa8358a253 0x7c4894906d051a 0x4652894d06d0af2)) (q (w 0x16142c184530a1e 0x46540aa8356a32b 0x20042f8918f0626 0x41b41469129242e) (w 0x201c1a191cca253 0x260c1278688a32b 0xa348a287f70bf6 0x476e0bd8900a357))) (q (q (w 0x1fdc04785fb0406 0x7c414691290fe2 0x201a894d06d0af2 0x160a90bc1551a96) (w 0x3f5e83692171fae 0x488623281510b01 0x14545c252299a72 0x1ffa915c5850b06)) (q (w 0xa6c91588c91dae 0x4fc07c91469193 0x1fdc3ff808d1dae 0x48a446481551626) (w 0x200c7df829b2366 0x1fc483691291fae 0x2326836857903e2 0x3efe3f991c11001)))) (q (q (q (w 0x77c621872d21e6 0x160c229850f2356 0x23248ca91990b0a 0x7c43f8906d051a) (w 0x22827ebd06d0af2 0x352a8a3c8451a66 0x465642487bd02d6 0x46548328d332431)) (q (w 0x16142bc914708d6 0x41b490b906d09a6 0x285426b87caa28f 0x274c3de87c10f92) (w 0x55483287f293a7 0x4fc021800ea32b 0x466641c8f851f4e 0x16b2747ce8f10c5))) (q (q (w 0x3b5c36f836f0cd2 0x3e7c34b868f0d26 0x16145da873b0eaa 0x466474784d71e86) (w 0xa2c044816b0186 0x143c791880313a6 0x370c2c2858308a6 0x3a3e0a88ffe93a7)) (q (w 0x1ffc50a84d71001 0x200c74787f30fee 0x451c836806d13a6 0x7c43f888c91fae) (w 0x201a26bd06d0af2 0x115475a87f522fa 0x16147a1866709ae 0xc048e6885a9193))))) (q (q (q (q (w 0x3e1447b8b4e93a7 0x1fdc8a2808f0bf6 0x23244e988f78fe2 0x160c28784d720da) (w 0x274e0b087f49193 0x274a464c4d71192 0x1e843234b4f89ae 0x8ec4528f770382)) (q (w 0x3f2437288b3020e 0x77c3fa831b1326 0x232433384d720da 0x41c1d287f4820f) (w 0x41e33384d71192 0x22e401b84a320f5 0xe9654688a521e6 0x216c41b8e9b10aa))) (q (q (w 0x135c091906d03be 0x43cc44e4647820e 0x191e18086468f43 0x261439690e10f41) (w 0x236c42488350eda 0x1154287851503be 0x274c2c285831e86 0x41c26b906d0c8e)) (q (w 0x1cb4807876c8c8f 0x2294879868f0942 0x191c1d28fbe8f43 0x41c091906d03be) (w 0xff46178ec6874b 0x216c41b8cdd236a 0x135c08383010c8f 0x1a242fd88389193)))) (q (q (q (w 0x167413d86551606 0x143c89c80eb122a 0x5842c2858308a6 0x135c83686471192) (w 0x208a2cec3a5020e 0x4342323c8371c92 0xfac41783910b36 0x208404785fb142a)) (q (w 0x23260ef882d104a 0x3ac4c2d21f1229 0x1db43b4872d1192 0x114c7a18dc3176a) (w 0xe9473e86470b0a 0x167483684d7020e 0x38dc7d388c48b3b 0x212c41b808f147a))) (q (q (w 0xe942ce815502c2 0x41e26b906d020e 0xc041d2c4d70fe9 0x3ac3b4898489af) (w 0x167640187f108b2 0x191e3b490e3236d 0x161483690fd0b39 0x41c1d284d71e86)) (q (w 0xe964c0813c820f 0x46e2083cb4f020d 0x237c4118b410642 0x187424b87691be6) (w 0x3d0c2d186c10bee 0x161422a84531a72 0x200c2c185150a1e 0x135e083906d1a72))))))) (q (q (q (q (q (q (w 0x135c4018497235d 0x135e083906d1a72 0x5442c084530d15 0x187489487bf051e) (w 0x584083906d0bee 0x200a26bc4d702be 0x24a226bc4d72452 0x1fd22cec5830a1e)) (q (w 0x41b42ce8161232a 0x22822cec4d7020e 0x39a44f9880b1efa 0x22642cf85ed120a) (w 0x21141fa873321e6 0x3d0c69c84550a2a 0x77c26985850b06 0x7c43f84515878a))) (q (q (w 0x1454910880283e3 0x135c083906d0b3a 0x14562fc83ec89af 0x14522cec4d70fed) (w 0x167428ac37b011e 0x41b4083858508a6 0x114c28a87f68b3b 0x41b42ce81510b02)) (q (w 0x293a083c4d7020e 0x1a0c22984411e0a 0x18742fb828d1be6 0x20c44968e5089af) (w 0x236c790459d908a 0x7c43fa480b89a6 0x1d1c11d8cfa9193 0xdca46fcef1155e)))) (q (q (q (w 0x24161ea83cf002a 0x1fd24c2d0c90fe5 0x143c40549939a96 0x1edc401846b0b0e) (w 0x1fd40aa816b239a 0x202e083906d1326 0x23224c9c6a1134d 0x202e83685791016)) (q (w 0x3ac83a48c98602 0x191a4f9c3430fe2 0x152c4f94a159d4e 0x3c84464880b020e) (w 0x42ca083c10709a6 0x41c8cf480b8732 0x27ce08387d29193 0x17ec8a2897b1225))) (q (q (w 0xb5a26bc4d7051a 0x4734401491392aa 0xcac4a9914c947b 0x4a436a80f90fea) (w 0x41b451e866721d2 0x41c47989f31192 0x20846998822947b 0x23242bc84d3147a)) (q (w 0x370c3d09196947b 0x293e7a181df1092 0x41b40ef87a1100d 0x135c3fb47a19192) (w 0x143c22987a10fea 0x293c2c285831e86 0x41b446489f3147a 0x3cec3a344d79006))))) (q (q (q (q (w 0x201c17386390e96 0x16147a184d708b2 0x41c226bca3d1192 0x1fca26bc4d7020e) (w 0x46bc26b47a19192 0x152c464898489af 0xc0426b84d31e42 0x43a44f944d78fe2)) (q (w 0x26147268afa930b 0x41b426b812901f2 0x22b41e0498593e6 0x1bfc129862307fa) (w 0x451477b86d30d6e 0x329421c828d0d9e 0x3dc0ba890708a6 0x212441b8845123a))) (q (q (w 0x41c836857909a6 0x44dc21c40f79192 0x41b426b87f5020f 0x2c5c87386d08783) (w 0x5ec449800f0b36 0x44dc4f890cd01ca 0xf0442b8b031c9a 0x41b48b085830a1e)) (q (w 0x3de26b85c701ee 0x232442487512455 0x3d421e0c98501ee 0x138444b80351d6e) (w 0x1a4c2518f29024e 0x1376235846509ba 0x137407c8b4705b9 0x27c486680e502f6)))) (q (q (q (w 0x27cc0ef8b03226e 0x41b426b9161130a 0x3ca442d44dd8b0a 0xf044c280f709ba) (w 0x23243a4884881ef 0x3de4f9898501ee 0x27c40c88aed0d9d 0x4a428780f901ee)) (q (w 0x135c4f9906d0b06 0x6444f487b281ef 0x3c821e0c2a713e2 0x3de26980f7130a) (w 0x438444e892f0d9d 0x143c1e0812901f2 0x1e8407b89f30b06 0x3c8207bd06d09ae))) (q (q (w 0x134c3d080f70782 0x56c26b89f320da 0x389c1fe40f793e6 0x105420885bc8783) (w 0xff44c98bdc89af 0x145471383e9087a 0x469226ec37b011e 0x3afa3a4d14504f6)) (q (w 0x214a3a8d127065e 0x47ac4ac880d23da 0x47b43eb47a184ea 0x1e863d087d50fca) (w 0x1f6a3ebd1eb0fe9 0x14443d087d716aa 0x47c44ee47a181ee 0x144429d914504fe)))))) (q (q (q (q (q (w 0x47b441147a18f42 0x14443d0880d10a6 0x221c648882a8a23 0x1ec23d0c815107e) (w 0x14ec5bb47d781d6 0x45ac2bb480d820a 0x1b3c46d827f0d6e 0x1fbc8f787f09057)) (q (w 0x1e8607b87a1115b 0x12ac8bd83ad0aed 0x3ac46e87a30f2a 0x1e5629d8d9d090e) (w 0x278a3d0c80d0f41 0x360408247a38732 0x342a082c7a10c3a 0x1e8645288b90946))) (q (q (w 0x1442464c0f70ff9 0x1446464853b1252 0x14ec483cef723e9 0x24a446481050a22) (w 0x2322288c8c90a76 0x14ec49488ad915a 0xbd4616491d9192 0x155c36e8d9f0696)) (q (w 0x190c0c287a10a96 0x40648fd8aaf045e 0x1f9473891450b36 0x14ec16287dd0fce) (w 0x41448e87d70a22 0x41da0c2c7ef1192 0xd9c67c8b730e0e 0x166c80c8aaf202a)))) (q (q (q (w 0x40460447a18802 0x56460d812d06e6 0x1e8c60684010f42 0x24be1cc80691dca) (w 0x45140ac822f0009 0x24be036892f10c6 0x5144978e0110c9 0x144429d87ef030a)) (q (w 0x14ec49488c9123a 0x17d48b941459192 0x22b20c2c61d06f6 0x61429d8105120e) (w 0x134c4648145090e 0x114c5f49156820b 0x480c41841458b26 0x20d48f68896830b))) (q (q (w 0x144482d87fe8a23 0x61629d8b51030a 0x1446412911910c5 0x22420c2c53b030a) (w 0x4140c2882f2232 0x6163f788c90a76 0x22941ad84991c79 0x1644229854b079e)) (q (w 0xe6429d816f0b2e 0x152c62d8144905f 0x1fa41dc8fbd0c72 0x2d4429d80f7105e) (w 0xff4303919c828b 0x165c2298e070ce2 0x1f7431c816f240e 0x14ec0a2886b10ce))))) (q (q (q (q (w 0x35540d2414596a2 0x17542cc81b707ea 0xd6c200843b1dde 0xe643d18ee5181a) (w 0x82a456c6391e76 0xb9c0d886b104ca 0xb9e8258a611066 0xee440188ad0fed)) (q (w 0x5165a881450246 0x1fd21dcc4f51f79 0x180c0c28801028a 0x5163f788c9020a) (w 0x2c14189817106a9 0x18e457a86e104b2 0x55482f418591d2 0x5c48d848ad97ee))) (q (q (w 0x2bd43708b110626 0x614456886b0c72 0x236c36088030fde 0x23746c086070d52) (w 0x51429d86cf0d3a 0x22a20c2c1051192 0x4ac42180f914ce 0x1a4406862b1f3a)) (q (w 0x61440c88650fce 0x1b3c6c0869d11ba 0x1fd40a288c90a76 0x5141808808828b) (w 0x414438191b6830b 0x1a4c2518b6d00c2 0x229445c8d710696 0x5540b6854b15ee)))) (q (q (q (w 0x14ec5f385970b1a 0x206682d88e69013 0x14ec40487e50fd2 0x3102404c53b0a22) (w 0x1fc23d0c8930f42 0x1c1c3ae83730306 0x7b40f781b7002e 0x303420087a104d6)) (q (w 0xe640348ee50f46 0x614404851100da 0x514464853b020a 0x416c5a8881e830b) (w 0x1446407881b102e 0x1f943f488190fb9 0xd9c17a8b728e0f 0x1e8c3ff8aaf202a))) (q (q (w 0x42823d0c0691dca 0x5641a59051000a 0x219c431826b0b36 0x14443eb87070f42) (w 0x232429d8105030a 0xc0441a4005828a 0x144610a9152830b 0x248c57a8e151e76)) (q (w 0x236c0c286390876 0x14ec360880304d6 0x14420c2c7ef0b46 0x2bd470a8f3b0ab2) (w 0x21ac31c88331246 0x203c433826b11b6 0x168c29d86c1030a 0x4144648145000a))))))))) (q (q (q (q (q (q (q (q (w 0x14463eb87d2830b 0x4b41b98d690eb9 0x303420081591836 0x14443f780690f46) (w 0x1fdc2d1806d0732 0x5144648005030a 0x41ac23640059002 0x1da43a390410eee)) (q (w 0x19cc33a860d0c16 0x214c90087e4828b 0x144690087d2830b 0x14443ed87d71045) (w 0x61629d81852232 0x224c3f491191259 0x39bc8bd451180da 0x45d44bc800f0722))) (q (q (w 0x1b47c2892b01c6 0x3852383c7b10a76 0x1fb431c88331bb2 0x9ac88c88db0e0e) (w 0x1c1e29d87b10a22 0x2d444168d5d112d 0x9ac38387e50fae 0x17fc29d87b10a22)) (q (w 0x143f788c9030a 0x376433a4185820a 0xb9a288c6391066 0x14440f2812b09b2) (w 0x18e44bc8b7f14fa 0x14ec3f78b51100e 0x41446481851006 0x1041f141858ffe)))) (q (q (q (w 0x144440342e787da 0x14ec401826b11b6 0x23243f78105030a 0x35dc34e9204820b) (w 0xdec52641858a76 0x23240c281048a23 0x24ac3f64005800a 0x160028800820b)) (q (w 0x1f4c46492010fe9 0x1fdc6ee87b6830b 0x6ac32b8257014e 0xb3c1899145218e) (w 0x14ec14d81031f16 0x1fca053c2b5051a 0x48c2699145146e 0x29e05382b50a76))) (q (q (w 0x1fc474b8155117d 0x208212bc005014e 0x41c3f94657946e 0x48c26982570cae) (w 0x140c280a7228a 0x4512053c8c90a76 0x29c2fd8d9d1056 0x232429d800509a6)) (q (w 0x442436740a78fea 0x195e29d914104af 0x1c1e77886dd1171 0x1dde41c905b1089) (w 0x195e32b8807237a 0x1e86412905b1061 0x2d440819209208e 0x206629d908a9013))))) (q (q (q (q (w 0x1ddc3d0920b1605 0x14ec32b88091032 0x195e3ff88c916a2 0x1dde54c8ec12161) (w 0x4a448184d912f1 0x5548fb81df1006 0x1ffc32b853b0eee 0x29c0c280051192)) (q (w 0x135434c40a78fea 0x166c778911d0dae 0x13565e08ac2830b 0x2abc26a82c70309) (w 0xb1e26c88c6830b 0x2b0c2508f071e05 0x33b226cc2c91172 0x36043d88a4d01d2))) (q (q (w 0xf1447b46578a76 0x195e29d83010cae 0x21ac82784d9155d 0x1fda26cc31b1142) (w 0x1b5e401880720b6 0x347407c8c9b0279 0x21ac082839909aa 0xb1c4b8477780da)) (q (w 0x219c31c82c792f2 0x3dc26c8777030a 0x136618d8806830b 0x5540b68b3f0fa1) (w 0x1dde45088351d62 0xb1e4188b3d058d 0x1ddc16390f71d61 0x2d44180818509b2)))) (q (q (q (w 0x232405380050cae 0x1c1a0c2c7d30ffe 0xb1e2cd83992112 0x13666ce8d1312e5) (w 0x1fdc5578d0f0e0d 0x1fcc3ff893f09b2 0x163232bc4d30626 0x1fdc88e854b2202)) (q (w 0x24f23bbc53b0f12 0x13643ca897b075a 0x17ec2438d9d12e6 0x14ec00284d30eee) (w 0x14ec00286570daa 0x61446491f70fa6 0x195e8fb88c889b3 0x46ba36bc6d50dad))) (q (q (w 0x23c7c283a501d6 0x1ffc29d87f30dae 0x40041338af4874b 0x29f479d83a11ea6) (w 0xc5c31c8979209e 0xe943e946d7863a 0x140c284d90cae 0x3f2a0c2c8c9014e)) (q (w 0xe96081831b213e 0x136623a847f07f9 0x1c1c1638be11ff1 0x17c63e42c79dca) (w 0xb1e1cc82c70e0f 0x3e489d89531791 0x47e42fd848712f6 0xc4c16387f70a76)))))) (q (q (q (q (q (w 0x5ec4f742c783be 0x5641a582f513e2 0x191432185570fe6 0x1fc43fb8ef1223a) (w 0xe9418082c70b36 0x61405388c90cae 0x96486a4777800a 0x554372834b0c6e)) (q (w 0x1ddc6ce891f0a96 0x14464853b058e 0x29c0c28657074a 0x128c77e42c78ffe) (w 0xe647728ffa8947 0x77c36b88028eef 0x309c88346d7874a 0x29f455183a1028a))) (q (q (w 0x413c4bc905b1e76 0x3dc36b88030c72 0x195c3ff83a503be 0x140538185058e) (w 0x14ec70e8d1e814f 0x6162fc84dc828b 0xb1e52b82c90ba9 0x1fdc1cc88030c72)) (q (w 0x140538145030a 0xe9646486570fa6 0x215c41b84f51e51 0x6143fb853b105e) (w 0x1f4c00280a7028a 0xe964648657074a 0x13d642b882f10cd 0x1b843468eef0fed)))) (q (q (q (w 0x5140c284f50c72 0xe943e98005014e 0xe9618086571192 0x99c3a3861315e9) (w 0xdc0df8f530e56 0xe6421d8a570baa 0xc7418b86391e76 0x13d68758eee862f)) (q (w 0x1b45a881050211 0x29ec42b410981ee 0x29ec42546139062 0x42430983b9104a) (w 0x23240a2853b074a 0x42600280a7030a 0x20d458d81991d29 0x18e427a4105820a))) (q (q (w 0x13d618d88030773 0x249c0cc8e9511b9 0xc5c1dc46d7904a 0x41436b84f50b3a) (w 0x1b40c2810916a2 0x51429d83a503be 0x1f4c00280a71192 0x22e436e8a56820b)) (q (w 0x4261cc81031f16 0x1bec22f805f07a9 0x8dc0df872b0e8e 0x3bbc2ea868d0dc2) (w 0x18e421d91051e76 0x3b9432b81091006 0x23240a281df0732 0x14ec28887f68213))))) (q (q (q (q (w 0x1382084c8c90212 0x40c7e58a570dba 0x14ec90687f0828b 0x29c08281091192) (w 0x17c1e94005800a 0x45a47d640a786c2 0x1bea082c20504be 0x15747818785014e)) (q (w 0x295c27084a1086a 0xe640818ab11b1a 0x6643f840a79dca 0x1600288008213) (w 0x37920c2c32f1435 0x2d4446441bf8636 0xc5e00280f7189a 0xb021b0c8c90fae))) (q (q (w 0xc5a1d2c6d116d6 0xd843e943b9901a 0x10ee03487f686c3 0xe9227aca210e05) (w 0x347434e86a506ea 0x354a1d2c53b1636 0x34741c1800f11da 0x23240758b430ae2)) (q (w 0x3a5a075c3b9062e 0x3dc07587db18b6 0x3ae1dc83171192 0x3a5a1c1c2112289) (w 0x143fa91332216 0x3ac1dc83171192 0x17cc243874881d7 0x11cc72c82ec8a23)))) (q (q (q (w 0x1ec2f283eb16a2 0x3b400783b3039e 0xbb628883a501ca 0x14ec00280eb0be6) (w 0x3ae1dc83171192 0x45143a4847913e9 0x134c29d8ef70be2 0xe961dc88c9000a)) (q (w 0xc6c16682990579 0x3ac18b81030cae 0x3f427a451186c2 0xc5c28890868abb) (w 0x3a248c688488a23 0x7347e9459d91b6 0x3a242ae91b68caf 0x20e4007802f02b2))) (q (q (w 0x1576189831d0cae 0x438441c84f50e79 0x40407e830504be 0x3a2417a834b01f2) (w 0x16742ae880302b2 0x144407280ed1d0e 0x14ec00283a506c2 0x3ac1dc83171192)) (q (w 0x17cc29d82ec81d7 0x1418b83b901d6 0x2d440a640eb9192 0x16ea07bc00501ee) (w 0x3ac46480f70a76 0x18ac0e98212829b 0x1b4c35c86b70c52 0x394076859f0d9e))))))) (q (q (q (q (q (q (w 0x232407b853b029a 0x9ca002c00501d6 0x7941eb40eb981e 0x1774223866081ef) (w 0x1a748bc84ef049e 0x23f20a6c6f10de6 0x159c27341d3822e 0x177c4e3821283cb)) (q (w 0x1a6c35d86bd18da 0xcd43268d290dde 0xc5e34e81e485db 0x3fbc16e436194ee) (w 0xee60429052874b 0x139a288c0ed15cd 0x152c372455d8952 0x167616e8fd10626))) (q (q (w 0x4aa2ddc4b11a5d 0x193c59046d781f2 0x1e56662800e8e93 0x7a23d0c49909dd) (w 0x6b481347b18026 0x22543d48868835b 0x185a3ebc88d10ee 0x1a4c26d48098812)) (q (w 0x75a406ccf90856 0x20662f085df009a 0x213a40dc06d0ff5 0xf52410c84d000a) (w 0x1fe2411c12d1962 0x20b63fd882b800a 0x1eda417c031025d 0xb7a418c7f502c6)))) (q (q (q (w 0x1b44144833809a 0x1b44154835904e 0x1e062b18780915b 0x23263e1806510b9) (w 0xd4a46ed06516bd 0x239e4f8819f14ce 0x14ec0838a372289 0x23b648c835091d3)) (q (w 0x450c14a86ff05ad 0xa9c0cf8a6706a2 0x421247bcd8513e2 0x162443689039eba) (w 0x23dc46e8b770a76 0x18c51648dd915a 0x1f0c4088871104e 0x312c67649078fbe))) (q (q (w 0x76c4838fcd1b02 0x2bcc16d820d0356 0x3400588dd0232 0x47b443e4907855e) (w 0x241c414886d1026 0x241e6c288dd115a 0x2c6a48ec3a909cd 0x248e2548fcf01de)) (q (w 0x20a4409911910f9 0x241c3fc853b1246 0x1b4a46ec8dd115a 0x159490749078c52) (w 0x15947ae8e029257 0x1fec2548fcf1c0a 0x22b446e87f922ea 0x1ae453388ec91bb))))) (q (q (q (q (w 0x23746c086cf0c56 0x27a471f492d8a76 0xc4c370863910fe 0x1aa435c891906a2) (w 0x3a3436788850d3e 0x220483281550a76 0x1f8449688dd11d2 0x3b7c8ea48e9915a)) (q (w 0x3b7c1fe492f820e 0x248c7ae8565127b 0x24b44748fcd125e 0x1b32474c8dd22ea) (w 0x139c439869d1a6a 0x21c1d4802b1c66 0xff41c4838f0aca 0x21c48ba835b1dbe))) (q (q (w 0xf9466b8f628713 0x15947ae84730752 0x24b64648a069247 0x18bc533825706a1) (w 0x248c1fe8ef90da6 0x41948ba8389125a 0x3be448342579b0a 0x2324097438987fa)) (q (w 0x335c7ae800e9193 0x1594464892306fe 0x36148ba82570712 0x2bca12bd06502aa) (w 0xa9c72690850232 0x21b412b87de8713 0x95e45688dd11d2 0xb6406f832f0291)))) (q (q (q (w 0x232615784b10232 0x13a42c491890da5 0x159427448dd91a6 0x45d446e84eb1fde) (w 0x282c10148dda0ca 0x440c1fe88d30bfa 0x1b340c9853d0c56 0x237434e8b490d9e)) (q (w 0xb6457982db069a 0x232483281551c7e 0x346c27448dda2ea 0x419446e869f0d4a) (w 0xab416988ec91bb 0xd44178891885a7 0x23b6028812691d3 0xb54491c22903f2))) (q (q (w 0x1b344748a67069a 0x45d40a3906502aa 0x8b2169c2d301f2 0x1b2400781930032) (w 0x23a61b18aa68d93 0xb5436489230da5 0x1ae448c835114ce 0x3e4832815505a6)) (q (w 0x23748ba88c90236 0x10f420a83fc85a7 0x1b261b18c3e8d73 0x12d41c480f305a5) (w 0x44bc48c42d384ae 0x23a43f248dd869a 0x144043862b0fba 0x64c00c81f9045a)))))) (q (q (q (q (q (w 0x18e482486e091d3 0x6ac0e687e71247 0xd441898a6711d2 0x346c7e8492d8fd2) (w 0x46c49981cb0d3e 0x23a43f4492fa0ca 0x64c00c822d2206 0x23a649687ec8033)) (q (w 0x13b4496c4470d0d 0x14f42c4858b07fa 0x51c46e91030da6 0x12d41c480f31192) (w 0x23a4832917504ae 0xd44533801905aa 0x23746c287b51c5e 0x24bc0079065028e))) (q (q (w 0x12d41c480f31192 0x668ba82d304ae 0x64079c81b04ad 0xb4e2b2891c8033) (w 0xea466b8f5d0f29 0x240a1c4c56508e6 0x162e0798257096a 0x2794464c18313ad)) (q (w 0x205a46ec7ff097e 0x162c46e880f1a4e 0x3cc00c82570aca 0x45d429e83fd0a1e) (w 0x2ddc88c87f08b17 0x23763ff80190b16 0x1b4c25d86071359 0x203c40b88e986c6)))) (q (q (q (w 0x642c5825711ba 0x4a40ab87b68b17 0x1ee44cc880e902f 0x2c6456f47b9825e) (w 0x1f543ee87b50fd2 0x5c449487b911bb 0x642c5905f02aa 0x162c47b87f09207)) (q (w 0x2e640f648f78032 0x10ec12c82c50256 0x60425c849f06aa 0xc2c0c6491d93ae) (w 0x12743b68723125f 0x12fc25c836506ba 0x203c213893f93ae 0x10ec095480f87fa))) (q (q (w 0x20024a9c0f90877 0x299c5b6862b163a 0xd6c34982c5172e 0x60425f84b9188a) (w 0x247421d89d702f6 0x143c2d19175101e 0x642c589030a7a 0x10ee47b825700da)) (q (w 0x1fa42e8911f0fcd 0x6bc0f6825d046a 0x2d943b480592372 0x12e41ae8693093a) (w 0x109c4eb8181097e 0x12d43ea87dd07fa 0x5540b887b88fab 0x14f447b87d50876))))) (q (q (q (q (w 0x45d42c589030a1e 0x241a21dc2570032 0x143c802458b8a7a 0xff449582d30fab) (w 0x3cc8ba858b101f 0x1eea2c5c2570876 0x1fbc60187c92232 0x162c407853d16ee)) (q (w 0x648ba815502e2 0x6612b80f30876 0xff412bc5651a21 0x45d400c8a990b17) (w 0x663e980f30876 0x3ce00c816f07c1 0x16542228bc72301 0x11cc7a7826d07c3))) (q (q (w 0xff441488810f8a 0x5bc2c5443b9026 0x2a64036843a8b17 0x11cc0c183e08877) (w 0xff44088871161a 0x20d45548d850876 0x14ec8ba8a990b16 0x640b780f316be)) (q (w 0x318400c816f20ca 0x640b791751532 0x165c56b849081e7 0x2aa4079816f1d82) (w 0x21f21f0c0191b0a 0x19c553836315be 0x22043e2885f08d2 0x2aa4079806d1026)))) (q (q (q (w 0x640b790651b0a 0x419447391868877 0x21ca2c5c01902de 0x2c343e18c4d14da) (w 0x21e442e88751022 0x10ec436480f80da 0x41946c2858b101e 0x3cc1f0853b1552)) (q (w 0x15e400c816f1a4a 0x10ec08b8d208877 0x14ec8328d850b16 0x640b780f307c2) (w 0x3d404a81408033 0xf864ed8aba81e7 0x10ee27386a10bcd 0x139a2c5d00509cd))) (q (q (w 0x20a62e0880f8d42 0x209c4398faf1075 0x162c4388811161a 0x180c013858b9052) (w 0x50400e858a9053 0xf8421d86031052 0x15942ca843d0882 0x44407983fd1536)) (q (w 0x647c18d21022a 0x14d429e850f02de 0x18e4136867481e7 0x21c46278b3487c3) (w 0x10440338b0d1f2a 0x1f0c4138483082a 0x3d9c42e83fd1022 0x5bc2c885611d82)))))))) (q (q (q (q (q (q (q (w 0x3b0456b83fc8b17 0x5bc2c885610c07 0xff424280f381e6 0x16442b08ec11ece) (w 0x3be2242c4b502de 0xbe445d482788f6 0x20d62b283fc9053 0x14d429e816f0b2a)) (q (w 0x12d441380f291cf 0x121624288e7090a 0x3be42b28dbf01e5 0x1242079c16f0a76) (w 0x437c2c582751c0e 0x3d9c2c88ec10ac2 0x3ce0b7848501e6 0xff413ac5651b7d))) (q (q (w 0x417c1228535052a 0x29748a1835315ae 0x5bc0799093230e 0x5bc145835881e7) (w 0xff40b78ad6848b 0x181c3664295a2ea 0x20e43de884515c6 0xc4c27680f9119a)) (q (w 0x184c57187ba890b 0x641a18485104a 0x9641a982451d2e 0x181c54d80f306b2) (w 0x5bc2ca843d0d9a 0x246417582950aca 0x5bc079835906a6 0x95c8ba90a481e7)))) (q (q (q (w 0x3ce0b780f3048b 0x1b3214ad17507f9 0xf941f5838f0b6a 0x159429d8deb1e72) (w 0x3c73783fd1256 0xf92242d17517f2 0xec423e803d1dbe 0x14f45c786ce8b17)) (q (w 0x1214007858b0762 0x95c5d788d2890b 0x184e004811c8b17 0x1eee18483111721) (w 0x13b427585050ae5 0x155431f86e48a0b 0x19641da85de904b 0x6f41d08fba904f))) (q (q (w 0xc1c17b87388743 0x23de2b38b7491cf 0x4a409780311865 0x13436d49039a06) (w 0x2b44513490798aa 0x545b2491d8346 0x4bc25f84b90062 0xd42e949598252)) (q (w 0x25ce5f0812d0066 0x20ea4bcc6a509cd 0x261641e897b80da 0x20844c9c06d109d) (w 0x271e2348ade9043 0x186e39f879d0c35 0x31424edc4611719 0x3fc433849dd855a))))) (q (q (q (q (w 0x12842ab88a493cb 0x1b4002886e93df 0x246472d85fc93e7 0x27d60fc81ff051a) (w 0x1e52453c56d114d 0x281e1d78e171bae 0x2d943b0874f0e69 0x86c0f4474f8746)) (q (w 0x1cd20bfc17f1862 0x2db43cf82cf0542 0x1d3e036874f0c92 0xb2c01a80cb17d5) (w 0x3bac8288fa505a2 0x18746b1479f836a 0x100e20384029437 0x265a470c8e10ab5))) (q (q (w 0xc6c4634a218ace 0x3dbc6a184ea945b 0xf3a51bc4a9022e 0x170a51eccf9072a) (w 0x10bc4984a4d8c52 0x295e24f8f34949f 0x29b60de839d0ba9 0x13ba53dc49f0971)) (q (w 0x10f41df4a8d877e 0x2a5e29c8a96954f 0x2aa62e8842f1735 0x9c2557c5670b29) (w 0xc7c5514ab1981e 0x2b5e08e84ee9577 0x2b7e2e88cef0b9d 0x1642576c5671471)))) (q (q (q (w 0x26e257bc5610a66 0xcc0954b058c0e 0x143c4b085ac962f 0x2c861538ef4963b) (w 0x2b7a59ac6ab1455 0x25341ac4b3d8ec6 0x348c4984b3f86a6 0x14bc28d82fd0622)) (q (w 0x128435684da9683 0x11942a6858089b7 0x2d1e2b28dd09687 0x137a5a4c5611ba1) (w 0xa9c5734b4f8d1e 0x1c2425682ee96a3 0x2d5635d91dc85df 0x23fa5afcebd133d))) (q (q (w 0x1cfa5b5d0690c7e 0x12347da4b738622 0x2e3607484cc96ff 0xa9c5838049156d) (w 0x26e47b98b409733 0x2e6e30486ab1683 0x339a5d7c52d1a4d 0x12da5e0c59b20a2)) (q (w 0x15c3bb48f591ea 0x148c2c3477780be 0x1d225e4c45d178f 0x8a47644bdd876a) (w 0x3d5a111c20d0446 0xac8d34be184d6 0x2fa61bd8dac97cf 0x36ca5f5c61f0b79)))))) (q (q (q (q (q (w 0x9ac0f44be997d2 0x26d64da8af29813 0x303e223844b09d9 0x208a616c06918fd) (w 0x31062a58c3380d2 0x2f9a535c3b514d5 0x2fdc4354c459a12 0x236411d8fec989b)) (q (w 0x4312627c59b0ba6 0x2bdc1fe4c618a72 0x286254dca9b18c2 0xc4c4664a1980ae) (w 0x31f62cf85e295ef 0xf9a63fc4ad1991 0x11ba1f3c3b300ea 0x326e2c385830856))) (q (q (w 0xdca652d0c30599 0x15847144cc98802 0x33b61d790aa99cf 0x132a5c6c37d1719) (w 0x3a677c4ad01ca 0x161a013c02701aa 0x1cf267dc51f0ef2 0x189c8654d03993e)) (q (w 0x343e08884ea9a17 0x34461fb83fb0a89 0xfb268ec43f0925 0x3d1c7744d1f8826) (w 0x348e00480ee9a43 0xd2a699d211191d 0x199269ac6e50afa 0x2692340c68104fe)))) (q (q (q (w 0xeec6c349a58516 0x35560b580c49a87 0x3576377912d06a1 0x6b23bfc9910efd) (w 0x27741a849918542 0x1a06340868a93bb 0x1d3a6b8c2650ced 0x2c4c2c1479f8f3e)) (q (w 0x34c623f8d309b0f 0x13a46c6c5070d4d 0xf1a06ac0d101aa 0x384c1df4d9f8c3e) (w 0x15c37e4dbf99fe 0x241c1de4dc380be 0x6b41674dd998aa 0x22d26f9c697093e))) (q (q (w 0x380e220843d1186 0x19b2702c31b0dc1 0x11948264e078b36 0x33d65b68cf49c3b) (w 0x173a717cdb72225 0x126434984e70722 0x17ac12785e29c67 0x197c33183af0b3e)) (q (w 0x38f61358fdc8cbf 0x333a71fcc1907d1 0x106c8bb4e4d8ace 0x3452728c4e307ca) (w 0xfdc7234e5b810a 0x39a62b689969c8f 0x17a45ee4e718ca6 0xf5c01a83a697bb))))) (q (q (q (q (w 0x11542c04e87879e 0xeec2754e8d8aaa 0xabc08c82da9d1f 0x3ac629c83fc9d37) (w 0x348a2d9c21d0b65 0x34c2864d23801a 0x8641a540d38992 0x310e6508c428a1b)) (q (w 0x2b275ac6bb1999 0xc6c4914eb784a2 0x3afe12986629d7b 0x3b1e1be8c231895) (w 0x166c61389731339 0x9420e838a92e7 0x18244d68f74804b 0xebc71f4c2786c6))) (q (q (w 0x10a44064e3f9c2e 0x2b6c258811c901b 0x4ba764c56709ce 0x18dc7c64ef19236) (w 0x3bd61358e1503da 0x1e3a113c2270849 0x12cc4c344258766 0x261e0cf89f08967)) (q (w 0x744547825305bd 0x3bf606b8b02951f 0xbac58180d11151 0xa9c2cf8efd0d4e) (w 0x3c16184884c9dfb 0x3bf40e889870425 0xa9c06882da83a3 0x67c1604f2383a2)))) (q (q (q (w 0x3d0e57482129e53 0x7442f08f231e52 0x746153859f1dfa 0xff277ed1230ff5) (w 0x1a9c2558f4d17d6 0xef402582df05d6 0x357c10982a70bba 0x193c77e859f18da)) (q (w 0x17760d1800e85d7 0x289c0074beb83aa 0x2fae0ea8beb18db 0x167c0e882eb0bc6) (w 0x68c63642eb9dfa 0x2fac2f04c6d801e 0x2fae77e81d10b3e 0x67c79484c50b81))) (q (q (w 0x2a2437489550d4e 0x178c0258a8f05be 0xa9c2cf8c6d03aa 0x13165f58efd03a2) (w 0xbac2129121001d 0x7442cf8beb098a 0x10961dd878e85d7 0x3c0148c190581)) (q (w 0xa42ee85c08053 0xbac21281d1054e 0x17a440140298b3e 0x12bc4de41d18052) (w 0xff41c28a4c85d7 0x5641a544c58346 0x1e3e74d800e8bbb 0x1ee646e88310f71))))))) (q (q (q (q (q (w 0xa9c74d8b5d20c5 0xb6a46ec0290bb2 0x26f61538a83023e 0x26f416d80d10579) (w 0x260416d49bd854e 0x176415389bd1efe 0x217a2ecc8dd0052 0x1b440987e11fd6)) (q (w 0xbbc285814891bb 0x12a435381190e12 0x3afa177c59f054e 0x179c16f844b0dce) (w 0x142e08d81d509de 0x142c28882ef001d 0xa9c2cf84a90d4e 0xbbe2ec80290bd2))) (q (q (w 0x2c8a285c53f0da1 0x380443446e7800a 0x42444404709903a 0x67c73a49bd9026) (w 0x8444898662949b 0x179c7a181d5054e 0x2c0c076800f03aa 0x176401485e9054e)) (q (w 0xe0452683f7126a 0x255475f42118b3e 0x244e4c38a668703 0x196437491dd07f9) (w 0x208442c890d10b6 0x3afa374c3130c6e 0x228a410c3fd16aa 0x261e44280050612)))) (q (q (q (w 0x1c264c3890d0e11 0x41439681c31379 0x217c44086b300d2 0x1abc38480051026) (w 0x261c486901d0dc2 0x1ba441084270cb2 0x168c16283131226 0x17a42f682a70b8e)) (q (w 0x179c31b802f0422 0xbbc2ec859f03aa 0x75416b80290bd6 0x2b92082c7d3054e) (w 0xa9c08281c38226 0x3c0768b50820b 0x2fc2082c935020a 0x22a2108c2a71226))) (q (q (w 0x2d7400742ef9226 0x84417780d10d67 0x2b92108c2a71606 0xc2444142ef8236) (w 0x1ba62ec806d14e2 0x3dfc0e1c1c3001d 0x46c46e4709854e 0xafc573817b001e)) (q (w 0x74413585eb054e 0x1ba438480290bda 0x179c1c082de9043 0x3c02881ab009e) (w 0x68c0cf81ef03d2 0x17a4153859f02f6 0x208472585d90052 0x1fbc0e8826b0dd2))))) (q (q (q (w 0x1fe2027c0290bda 0x2012027c04f020a 0x179c31b86731e5a 0x3bd401b81ab08ae) (w 0x9ac034812b14aa 0xe0418487ea8703 0x1c221c0c7f90fee 0xc2440e46e981c2)) (q (w 0x17642f5859f0702 0xa42f681d1020a 0x1fd2027c04f0dd2 0x2c0a027c04f0422) (w 0x68c15d41d18dd2 0xe06153811b001e 0x1ba63ef806d0fc1 0x1b4409481d92a6))) (q (q (w 0xe04408c81d1022 0xa42f685eb0e12 0x43c4084381820a 0x17b42f583810232) (w 0x3bf21c0c1050052 0x1c262ec810514e2 0x7542f38ebf05bd 0x3bf417584c5001e)) (w 0x17a42ec81050702 0x167c153804f0052 0x8118e12 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,220453289377796),(12,139103321989303),(15,7674732831760427630725),(18,116561655931021),(19,98417364869254),(20,1044962122512392373),(34,13825794191),(35,1035941177416278159),(39,1135034115059802293),(54,712789),(64,923348437818286213),(69,8560226109437932413073),(76,8412530502476195242009),(82,539804728798110070748749037703),(83,38084963779533401053650969),(85,1085473625820577952),(103,140204712927438),(105,619037123143232547231437594758),(106,8338914727846705537171),(110,100067639189659),(117,33852062992223840661471248),(121,1139534415212847257),(123,2951807851953010319399),(130,1040457422299652277),(131,1085473625350774953),(132,125905424130100),(144,963869838073323654),(162,4685936913317299150873),(166,77077876437505318000713878),(187,124801348304932),(191,463926289976598566),(194,1126006022265561242),(210,626467786025566774630070681732),(214,17531453724441157293981700),(223,70126220505415531740192793),(225,8523220018652425371780),(232,1040457420286369945),(233,8523364151435908800665),(242,1148541614467727558),(243,76473450488747290592059524),(248,8265100717856723771444),(259,9335097462319430082761),(261,175375997321260),(264,1040457420957474997),(273,9372031484513433788581),(275,4787215711312213236697871265726632),(284,30239925592079),(286,990909029768831124),(290,1139534415212912800),(298,131957436235919),(299,1013428127551529120),(314,1013428127551193233),(330,139103322095820),(331,9372026958920956649616),(338,51131653275696),(344,1139534964633067667),(355,4058747614811174461495),(361,1013428127752904905),(370,68726725288021),(371,1044949476249731207),(373,1139534965237276850),(374,9408924972660920164535),(375,1040449723704950919),(395,1148555908790018246),(403,1432213955031851062),(404,4648867771589467684908),(405,106115690905654),(406,4648863265240792809516),(432,9408852905718818807991),(437,69823804758733514997424190),(448,1040457420286369943),(449,139104395952315),(452,8560302678328783478967),(464,463918594066161671),(466,69520835587228885514117270),(476,959377231817392261),(480,1139527817539190980),(483,1085497268072390852),(484,47832917008403),(492,954878033323925636),(493,8707894637619850805385),(496,4685981958110336851985),(499,70126220870269782511984775),(506,224306412503116),(513,51132458672198),(519,4169419074803425943564),(530,8560329705974398378119),(537,38387453479846891496267846),(540,132504104714409),(541,8781690632659889864870),(561,563003284902903825),(568,33853465129440271045066768),(578,9335065929424181543044),(586,1080987069898621072),(587,9335137994713458876569),(589,76775645027646455489609894),(593,51682885181459),(595,15052948535398095282194),(601,1017935026518900883),(610,76473007717344430653874309),(618,3800421132488084480022),(619,1044961022799651021),(620,132505782591689),(621,563009333156831302),(622,76473118411316922678583449),(634,14942191480071398768646),(638,572007736318550042),(642,9371954913972309246102),(645,1139548160517644493),(646,35738289020960),(648,1031441424804364421),(650,8449568166842304110745),(673,138553499295956),(676,33853944789819433645621292),(686,122060220833990),(687,1135030266232520901),(695,123160269340877),(696,1026937826452086931),(698,55531042119757),(709,1013428127551528985),(718,7932924201696448471150),(722,37936372719621),(723,4501496501875354517541),(729,59380406452269),(733,69521536631058227958800521),(741,1148524020133937302),(747,1076488417469587590),(748,1040457421360128181),(750,35738289045529),(769,1139534415548596384),(770,131406270963909),(777,819738705199775877),(780,10773348929249242054660),(781,37480722248663321169739820),(803,34155475169369098644021280),(805,38085258954455229361668140),(811,1040435979809628329),(815,76775645059170552631640265),(822,563012082607079492),(830,140204713058497),(832,628946386445513125418786996417),(854,68726725271643),(857,99517748887686),(860,130306759336135),(863,1017933926738911410),(865,106115624075313),(868,486445391383535689),(875,10133643272),(877,1148550411634647206),(883,14294900801),(884,117661972496408),(891,213856219611140),(892,53332622876704),(893,216055242866692),(894,218254266122244),(895,12953444519),(896,213858904293420),(897,222652312633348),(898,3318039),(899,454903699236659205),(900,1040457420286369939),(901,21761550277852453192908804),(902,2400521),(903,3350793),(904,68726255394893),(906,3252503),(908,16980476083),(909,3350807),(912,3219749),(913,3252517),(915,3350821),(916,3186983),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,213861052039244),(926,222105241501740),(927,224854020571180),(930,69825297080375),(931,216060075294796),(932,8892375605650516467910),(935,772461571086615318675224158595885870416136884858881622020),(936,8560158545545971155080),(937,1040435979809554582),(939,8301958181607116439685),(940,3252549),(941,3318085),(943,3187015),(945,3252551),(946,3318087),(948,222657145061452),(949,14757823148216879308818),(950,217709342736460),(951,13429788191944442880044),(952,224307217989731),(953,216060880781411),(954,6752183940748373975134),(955,255045269985431156331758428169),(956,68725181653069),(957,3318097),(959,2555863417153749640113457493278761),(960,9408965501208470495415),(963,3318111),(964,1139543211574468808),(966,9335137994714801275044),(967,968374536339767428),(968,454910296507981865),(969,59380406329385),(970,8560226109437932355718),(972,140202833862860),(973,954863736451145863),(975,6328005190341552690588798599800251839134675065161369608568836),(976,999917328065019987),(977,3800421132488487018521),(978,1148550411634589886),(980,8892362091552025682056),(981,8892362091551219982469),(982,4706088545150464936051577227116678),(983,8892402627798036652237),(984,216195324652363781),(985,1148518522240204950),(988,72543998686488999322910864),(989,69277621674030),(1002,14832787541),(1003,623994622598536329341751165000),(1028,13429734148748914237484),(1029,9408303396187145691161),(1030,56630687965263),(1031,124809469681862),(1032,9371986446866282111157),(1035,9663881238),(1036,71939646596776408078729384),(1037,1753173),(1041,549710364953505967435875033096),(1042,572019281593229374),(1043,9408884439714182652111),(1044,21103522810235329082764641979280179204),(1045,16979255380),(1046,16980295764),(1047,17593863954439),(1048,105562780213273),(1049,7342659925882862485639),(1050,1013432526336352460),(1106,463922444504809545),(1107,140202699579596),(1108,104465887043734),(1109,69827377741886),(1110,2072663),(1111,563009333223923780),(1112,140200686117036),(1113,69825297276990),(1114,1148536116574019782),(1115,463909248217432086),(1116,463922444504735766),(1117,21103522817663573781386730943262277636),(1118,1071984270166614182),(1119,47832447057945),(1120,572024230469492798),(1121,140203706269907),(1122,959350843269857414),(1123,572017629976780822),(1124,454914145603985449),(1125,117108257235078),(1126,34088551882774),(1127,1148557009039925461),(1128,8892375605650314879142),(1129,1013428127551529110),(1130,959382182841196677),(1131,2662693),(1132,60480052568134),(1133,17114833116),(1135,2555860939762476901350322098241609),(1136,3542202753600629358668),(1137,572019282331172911),(1138,869278850789474400),(1139,217711691440174),(1140,1139531658782482505),(1141,689133215487361088),(1142,75318694191126),(1143,64987179143083960426365063),(1144,1148555360108077246),(1145,1139537711398584407),(1146,3726656680789191196708),(1147,1148557008301646014),(1148,8707894651363880632489),(1149,8560329705974398525606),(1150,1040449725517078678),(1151,69827377872990),(1152,3691421732),(1153,3726656680789526446105),(1154,97926681115946059326627910),(1155,1148550411634647175),(1156,6510256196),(1157,990909030104408265),(1158,69827377872958),(1159,17114833132),(1160,563003285440167968),(1161,1031430430359216309),(1162,99517480640660),(1163,3172948079714691497988),(1164,106115355779241),(1165,30240126607365),(1166,8560320691626036068485),(1167,1085491220020011168),(1168,6752310054179102392352),(1169,572019281995743270),(1170,76473781971622239651889184),(1171,7379386762146062336052),(1172,139104396026076),(1173,1013430876867518665),(1174,8892393607403165769904),(1175,10773348928148857987076),(1176,3320765255823988736044),(1177,968374537145360519),(1178,14295670931),(1179,968384434159108228),(1180,100617260548159),(1181,120960709206164),(1182,139102852333765),(1183,30226540074124146104508456),(1184,572024780225306694),(1185,1148524019999645844),(1186,55530236583941),(1187,71637415128336662732808358),(1188,1044947826982305928),(1189,7933045790086737297440),(1190,105015844151461),(1191,139104395952333),(1192,571992890495336480),(1194,140200551833772),(1195,9297843613625530097688),(1196,3394583758416938008601),(1197,7895931627206777421888),(1198,8892375584755768656008),(1199,56631627382820),(1200,16980344941),(1201,8302003219252859027591),(1202,8523595835),(1203,9335137999664684245200),(1204,116010759012502),(1205,1139534415481462938),(1206,1139534415682732237),(1207,5704810547),(1208,572019281996005438),(1209,2089338270595290063989420543066116),(1210,1144045712428294318),(1211,981901830849675412),(1212,122060220711091),(1213,116560447070262),(1214,1085494517682479280),(1215,118207768879236),(1216,100615582834820),(1217,8892235973167320187033),(1218,117661972742198),(1220,70125114011524982825549849),(1221,905311496300576913),(1222,571992890495352870),(1223,8560320698775009566884),(1224,16624611785777595736539140),(1225,117660629770304),(1226,38387195238940657437827113),(1227,140204713033950),(1228,900803498021822473),(1229,3320765255821304053764),(1230,2140029502323630850052),(1231,76171182117838041390874820),(1232,508963389318750249),(1233,88859811120687052333850660),(1234,8560158537849054044293),(1235,9335097462319832735945),(1236,34088551882790),(1237,50583239729157),(1238,59380406575172),(1239,486444291267928132),(1240,1126024165750956215),(1241,454892702644117542),(1242,869295345074798742),(1243,1148557008704381135),(1244,69827377856604),(1245,571992890495377446),(1247,6510256210),(1248,8412616123095850721344),(1249,8855464076159572877366),(1250,508960090381426720),(1251,72543998542330374161506321),(1252,1085498367650955437),(1253,508942496181854240),(1254,76171219038349435975893196),(1255,140204578291884),(1256,83015275585544),(1257,12885696545),(1258,454914145604223049),(1259,50583239565348),(1260,77077507372001861825790112),(1261,508967237811183693),(1262,1085473625820553395),(1263,8855464086055177527368),(1264,3579060193706555678737),(1265,328801260268757017),(1266,279807093676060184251115978796),(1267,29140413915141),(1268,10133700633),(1269,8412616117598292582454),(1270,563017029805252677),(1271,572013783632502857),(1272,12282405028),(1273,139103254085719),(1274,569512871483514114816647397512),(1275,58336574326533675205632049),(1276,508960089106333704),(1277,4169401049959085973529),(1278,1026930671908069381),(1279,508960089106333764),(1280,495452588020785190),(1281,68726725247061),(1282,4612194984565687418948),(1283,574474001627545014367587459225),(1284,454910296977907782),(1285,9194176537),(1286,900799097895395409),(1287,1148541613930782880),(1288,69825297104947),(1289,53332622934041),(1290,34155733477830425617817632),(1291,122602056810528),(1292,328793011515498503),(1293,1139543212379906212),(1294,140204713033918),(1295,8781695141208057897161),(1296,1148557009174143191),(1297,30240126844950),(1298,391851654179504150),(1299,8560320698775009263749),(1300,47833453846550),(1301,563017031214735452),(1302,572017630178107414),(1303,118211594076255),(1304,109953914503193),(1305,3726571094801937383449),(1306,1126024165952250003),(1307,69521167687169556727668870),(1308,122060220833942),(1309,4649007398023202455628),(1310,463924642991120452),(1311,9408852893623049724052),(1312,125352715100269),(1313,131956697178221),(1314,131947905556553),(1315,572019281391763503),(1316,120960574455877),(1317,118211795779732),(1318,8449626711987857039533),(1319,28715308972093318854197292),(1320,1085498367650930864),(1321,9408979010356273127603),(1322,328789163828887577),(1323,688320656884113472759416635416),(1324,954846694020915332),(1325,140200685863057),(1326,139100369068205),(1327,508946894765105169),(1328,572024230469492830),(1329,8389304402),(1330,139650863194285),(1331,106115691372716),(1332,117657945956485),(1333,1040455223410835663),(1334,495452588758982663),(1335,1040455223679312073),(1336,118210789040275),(1337,55531042054180),(1338,508966136890007593),(1339,9408965501208202059959),(1340,495452588557656105),(1341,6174711827),(1342,60480052568102),(1343,2761029),(1344,125356876406952),(1345,109413689344135),(1346,12147916837),(1347,76170628670473785577177292),(1348,1144046262788087982),(1349,38387490413869084560539692),(1350,569519521387309359252768997510),(1352,69521167673649411661299865),(1353,91819959591047),(1354,626466878298031264889001279512),(1355,1013427027905683616),(1356,1139534414541824160),(1357,1085491219684565152),(1358,1071983720074371111),(1359,1040455769877504071),(1360,563012082606833700),(1361,69826370846779),(1362,87971199107205),(1363,1035942826683719814),(1364,4685968447311387877414),(1365,16845807764),(1366,132504104657056),(1367,1148541614467711136),(1368,19344953156848290564997136),(1369,131400163344478),(1370,106115154313361),(1371,1148524020133937318),(1372,12147826821),(1373,69826370822199),(1374,105014636109975),(1375,139105000104165),(1376,8855473099851636269140),(1377,463918595878494230),(1378,1044962122310688903),(1379,106115020095636),(1380,959382182505652377),(1381,122604070346814),(1382,572025879736934494),(1383,15235195044),(1384,124806717800596),(1385,968391031027835033),(1386,1148555356685082799),(1387,549710364954037452123342520454),(1388,8892402626148500578480),(1389,1148541614467629206),(1390,1085494519158849702),(1391,98531513046213137300832328),(1392,12953321535),(1393,508966136420106257),(1395,1031423832416747653),(1396,131403921899695),(1397,100617462079638),(1398,1148541614467752086),(1399,8560329696077853819015),(1400,1148541614467727510),(1401,869295345343234198),(1402,572019282331623472),(1403,105007051874326),(1404,1008928926910283980),(1405,1148518522441531542),(1406,56631627399206),(1407,16980476027),(1408,139104060407931),(1409,12282405012),(1410,130300651741276),(1411,1148524020133961878),(1412,1148550412104114353),(1413,7859218307238809895077),(1414,8855391997672062066729),(1415,532369531816794499237045960839),(1416,8855337954475728314409),(1417,9664471073),(1418,116558434312327),(1419,21442154643463),(1420,8855337958878606925848),(1421,1139534415078768788),(1422,1139466237639368772),(1423,1148544911525994671),(1424,9408979012556504359093),(1425,2064449),(1426,138550679445558),(1427,1148550411030347948),(1428,138553900974145),(1429,140204511576127),(1430,1148539959025000470),(1431,30226466255621554296102916),(1432,132504104575136),(1433,1130533264211607716),(1434,572025879736918108),(1435,9298185943824139460677),(1436,125355601207437),(1437,34155881069802362142638084),(1438,119989946344372805151866952),(1439,106115355680928),(1440,572025880340996204),(1441,4169401060405856100425),(1442,2361467000100808409132),(1443,1013428127752904839),(1444,1013430327111729287),(1445,1085491220154384591),(1446,1148550411231920335),(1447,67625804152854),(1449,508929300297359377),(1451,33854018585804027250196524),(1452,4169401060404647960601),(1453,7047444454062500708488),(1454,12148162693),(1455,76171182117838041390915780),(1456,14315051745353585434628),(1457,563009333827960868),(1458,3136320334185749331972),(1459,508960089106317320),(1460,508960090381459488),(1461,572025879736737840),(1462,56631425687559),(1463,1080994217999442085),(1464,968389381894357087),(1465,224858516963374),(1466,140204712902846),(1467,1139536064815734952),(1468,106115355779217),(1469,1787959290313760772),(1470,106114684551231),(1471,1085491220019945617),(1472,9298167939327208341652),(1473,69825498669118),(1474,1837530776884428881),(1475,4612194980717128228900),(1476,14905478154053499658272),(1477,69827176046639),(1478,959382182840967301),(1479,138003139313814),(1480,567488741649006636),(1481,64986477986650878703566902),(1482,495452590638030889),(1483,3173083187703512612868),(1484,1148524020133961863),(1485,69827377897573),(1486,122604070322238),(1487,9408839333338694475817),(1488,69825296998447),(1489,37480722248671019093557292),(1490,59929558425677),(1491,6174761045),(1492,30238717452307),(1493,1139534415615606988),(1494,34088551653395),(1495,68726255427657),(1496,53332421550148),(1497,12952526881),(1498,69825498669088),(1499,572010485097603104),(1500,123705863905296),(1501,252556090025577527100190015492),(1502,508966136889810961),(1503,1080994217999442092),(1504,463926291318824992),(1505,105559626096665),(1506,14831755346),(1507,563003285104599072),(1508,563003284903239712),(1509,508960089911697440),(1510,13221855373),(1511,9408924972110828986569),(1512,117110136283270),(1513,999917328869359641),(1514,463924642386993193),(1515,7674777890300112208007),(1516,65894131933376791251583111),(1517,1148536116574019785),(1518,1085494519158989007),(1519,990909030104211589),(1520,4169459609948582846505),(1521,69822679752751),(1522,3726625152843020312601),(1523,120960574595205),(1524,574473397090807682966138028164),(1526,53332018855968),(1527,22541666271239),(1529,1148549312122929356),(1530,328785314934104086),(1531,40134926139417),(1532,981902929958609095),(1533,2576143337577404545406726624821264),(1534,72846340826363998915141768),(1535,9408979020804318355649),(1536,33853243727977340482420752),(1537,22542136057873),(1538,30226134187202777844858884),(1539,37480832969667857997201445),(1540,508942494772543524),(1541,62129655373895),(1542,360328107062009881),(1543,131406069620886),(1544,33852284393686771224117264),(1545,25390246441303524050518020),(1546,1040453574143418569),(1547,572024229395554336),(1548,108312969494662),(1549,22542136057861),(1550,247720521641435143),(1551,1148550411030372535),(1552,4685936903971114770473),(1553,118209782145156),(1554,30239858483222),(1555,563012082606973001),(1556,68726255427661),(1557,37783064221886989923090448),(1558,3800358072196287201305),(1559,140204713058477),(1560,59380540940324),(1561,549710364953505967436479070233),(1562,138546988810332),(1563,33853944789827131569438764),(1564,11953868506667541897220),(1565,105007051849766),(1566,9408924972660920287408),(1567,59380540940356),(1568,532377689003484988348226076697),(1569,14610393316862055751712),(1570,1013427027972497541),(1571,787368252881775604444546121774),(1572,454889953395154949),(1573,1040449725718405270),(1574,9371846778641910595609),(1575,311994743623349224523654709292),(1576,132504104681649),(1577,9408924972660920205478),(1578,1148550411634647238),(1579,8191322758106854899847),(1580,118207567093831),(1581,106113677393944),(1582,70126110207819738898407560),(1583,118203875909655),(1584,1085491219550281888),(1585,1044945627757215825),(1586,1085495067505197165),(1587,563003286044188704),(1588,1819489987478298665),(1589,571992890025566240),(1590,70126147164364877029589126),(1591,1148548762098712766),(1592,968389382095954055),(1593,1148557009375445175),(1594,999917329072046230),(1595,50583642480708),(1596,139104060407995),(1597,1148550411030372524),(1598,1044962122512515238),(1599,117111143178387),(1600,34088820334614),(1601,563017030409265229),(1602,463926292258414633),(1603,9408924972109419585729),(1604,8191322725117680476198),(1605,8560329699926614810760),(1606,8892371093253386739848),(1607,8412674679794329354372),(1608,55529028624425),(1609,139104396026043),(1610,53332488609824),(1611,1139548160852967598),(1612,8191322758107861549202),(1613,831929559901807477600748306448),(1614,68725987065888),(1615,1824027674583752780),(1616,1783495277937418316),(1617,70126220825214540153864254),(1618,4648867767190884286486),(1619,436900845800595473),(1620,7822068058931142991945),(1621,1148557009375207593),(1622,138000857333908),(1623,999917328870326343),(1624,999917328869679127),(1625,70126220933327874010955926),(1626,486444291670548557),(1627,968391031363379333),(1628,8560226111637156855941),(1629,1040453574143320214),(1630,70126110207819738898301060),(1631,70126220951332925597876358),(1632,8892375589155761168519),(1633,594281344819589377503037358216),(1634,1044949476249747589),(1635,70126110207823587592184006),(1636,11953940565911451246596),(1637,463901001410486308),(1638,9408965509455546138830),(1639,9408979020254428250318),(1640,7674750867053080666247),(1641,8191322751502737924134),(1642,126452360945775),(1643,999917328266616967),(1644,1040453574142902404),(1645,77078319244940828349309135),(1646,1148557009375371469),(1647,14631403599),(1648,584376917884796161217141293220),(1649,1144046262788169902),(1650,436892599463739424),(1651,123709756727446),(1652,463924644064911433),(1653,563005485335814217),(1654,8892371098751414640836),(1655,120960574726291),(1656,277331515718200808123054522372),(1657,463906499438460975),(1658,463924641380319239),(1659,2089231806845254059076751080964100),(1660,56631426162767),(1661,563003285440143392),(1662,68010120926460533521105029),(1663,140202431144134),(1664,88255311515560969450618884),(1665,38386973868998525884678188),(1666,1076486768202145926),(1667,1013431426489106636),(1668,123709890928846),(1669,8892375591354986004653),(1670,53332622876737),(1671,968389381894381715),(1672,138553499295951),(1673,1035950524204638342),(1674,905307647540011140),(1675,9335137994715606622356),(1676,905323041642455173),(1677,1139548159779528865),(1678,8855446084306689687696),(1679,8560284658432313163912),(1680,252557601699405927542098542596),(1681,98966248267911),(1682,140200686051488),(1683,55531511914569),(1684,1148550411634352305),(1685,454910296508121096),(1686,10810242428942808555524),(1687,69521536631063728872407177),(1688,8892375604549394178224),(1689,564565040962561214207287812228),(1690,38387453493360987906490416),(1691,999917328870596761),(1692,508960090515644448),(1693,968382783818088601),(1694,4612194980717127925777),(1695,508960090381033489),(1696,99517815898244),(1697,1040449725718257799),(1698,69521167673658758919274630),(1699,508963389319012425),(1700,122602056753184),(1701,140200685936800),(1702,140203907358880),(1703,495452590638030895),(1704,122606351818844),(1705,87971199090823),(1706,62871263855890825760309384),(1707,30226281806193013062418436),(1708,70126147164364328548991125),(1709,88517196365916),(1710,77078245453459832895447230),(1711,8892375604550803300525),(1712,508960090515800137),(1713,1085497268072390820),(1714,118211795796118),(1715,8486358058452854882472),(1716,1842020078028251140),(1717,232759931426677612220204130308),(1718,1148557006153957549),(1719,161084493905996),(1720,508966136889843753),(1721,1031445275377049801),(1722,454917444139032612),(1723,1031445275242807497),(1724,508946894630887441),(1725,1819489987813892140),(1726,1035925232349929606),(1727,69520245214845237038596230),(1728,139104060448981),(1729,8892393620598513279152),(1730,123708011634833),(1731,79171347529820),(1732,1085491220154228896),(1733,6376087637),(1734,1017936126030790834),(1735,1126026915805282482),(1736,120960574963845),(1737,53332488618009),(1738,108314043252870),(1739,6509764630),(1740,53330676228118),(1741,12483657775),(1742,1085491220154384585),(1743,1085494519158907076),(1744,1085494518957596873),(1745,9408884439714182586569),(1746,1148555360108077278),(1747,1085491219885859020),(1748,1148548761964372158),(1749,1148550411231813822),(1750,70126147096801536703266948),(1751,905316444102901908),(1752,125906229469332),(1753,1031441426750709908),(1754,626470506219336877185846263984),(1755,1148557008569901247),(1756,574468863618817452035002777672),(1757,8707908163812835532964),(1758,1139548160047939789),(1759,77077507502626044510847176),(1760,118211594543254),(1761,1787969185918369801),(1762,9371954915622180765846),(1763,117112082899092),(1764,1148544913002610895),(1765,292768063391268881),(1766,572025878461554743),(1767,495452590436704303),(1768,122060220809351),(1769,999917328669024391),(1770,9335137996365948010660),(1771,118211594215559),(1772,77077913371533560258347208),(1773,9335137999112780685444),(1774,40133852315665),(1775,4686035998007800373303),(1776,1139528917520589001),(1777,508960090515251217),(1778,70126220505415531538866201),(1779,684626314707345432),(1780,8560329692229227577479),(1781,138003609215111),(1782,1013431976714576025),(1783,8449622213886123122823),(1784,572025879736934462),(1785,210474894029341685010047090692),(1786,1031445275242733716),(1787,8449599694788474871961),(1788,968373436022988947),(1789,1013428127551135879),(1790,1031441426146336915),(1791,1040457421158686884),(1792,40136536825881),(1793,1148539965200277711),(1794,572024230267854903),(1795,563012082741321796),(1796,7674750867053080682629),(1797,8781695141207319584934),(1798,571992890495352854),(1799,571992890495377430),(1800,508967235931873297),(1801,122060489285767),(1802,508967236401635369),(1803,1040449724912705683),(1804,9408924972659309617328),(1805,8892362086054467592393),(1806,508960090381426753),(1807,1049465172316979241),(1808,64987400661665223802036359),(1809,69521425950599287018160262),(1810,990910129817165977),(1811,139102919499972),(1812,122060489285782),(1813,120410952876127),(1814,567488741649063982),(1815,1148557008570015937),(1816,8892375602350102446216),(1817,999917322159054931),(1818,905311496300576903),(1819,905324141154082951),(1820,13503584177088541343783),(1821,1148524020133838998),(1822,4169401045560502591513),(1823,574474001627504458328219648134),(1824,959366238378950809),(1825,108312164221061),(1826,968374535467376775),(1827,139653010940109),(1828,117110270763161),(1829,100617461989524),(1830,77078356133924276428005582),(1831,905316444572688534),(1832,5132068667149062801237260077965448),(1833,71637415128354257066598598),(1834,423386197419933718),(1835,99516071190662),(1836,1144046262788145329),(1837,110511187443849),(1838,14905541230836763238432),(1839,72241878047169870420320452),(1840,125359158239381),(1841,38386715538020300621275180),(1842,38387490341792246518718486),(1843,508963389318815791),(1844,1148557009174061263),(1845,83569393803297),(1846,110016271317448632945680421),(1847,123709689569481),(1848,1148557009375387855),(1849,999917328065290393),(1851,1013427028241260745),(1852,8892402629996657107120),(1853,37783101318059662709833774),(1854,1572917),(1855,6678387956154769383516),(1856,72846562344937562689806512),(1857,68725987065921),(1858,9408852905718818726041),(1859,98531217821736868141146180),(1860,4362280982),(1861,563012082607030308),(1862,572010485164662857),(1863,1040449725516660871),(1864,7932924198398115102855),(1865,9335065929424987136153),(1866,116010624778388),(1867,9335065917328211648672),(1868,1031442526463664276),(1869,118209782268051),(1870,9335178463332792803345),(1871,1071983720276877513),(1872,490936345016475718),(1873,8560104498502420471974),(1874,4686022496006085025847),(1875,62128917159968),(1876,279805279438555332391464910852),(1877,1130525566690705558),(1878,77077802650529023699435670),(1879,999917328870719511),(1880,1013431426824708302),(1881,1677860872),(1882,9408920467961177399502),(1883,113262516625542),(1884,8449599694789079015572),(1885,8560081978854747472005),(1886,4685981958109330333734),(1888,123709823770784),(1889,4685981958111276490793),(1890,1148557009173881015),(1891,8523364153085176357047),(1892,77077323003648562936610950),(1893,995412079304810661),(1894,9335137996365679403184),(1895,8191322725117210673190),(1896,1085491220153835665),(1897,1139534415213011092),(1898,463926291520200745),(1899,55528894382085),(1900,463893304023654407),(1901,463901001746030614),(1902,2990417),(1903,16980222149),(1904,92368640671769),(1905,47833453633555),(1906,463918595274121235),(1907,34088820334630),(1908,3959873574),(1909,56628540219439),(1910,62129655373872),(1911,495452590436966473),(1912,247727118711201797),(1913,47832447000584),(1915,139104395952301),(1916,139103322218702),(1917,6644531285),(1918,1753300),(1919,116560313360519),(1920,117108257234996),(1921,4649011904371877331020),(1922,116561118470228),(1923,508962288800735305),(1924,990909030104211590),(1925,1148538315932745878),(1926,100062068400153),(1927,563017029335531597),(1928,88255274414892394825711620),(1929,968373436425642131),(1930,423386197419933721),(1931,117110136520857),(1932,8301994210403799998597),(1933,1080973868241920017),(1934,53332488618001),(1935,68725986893841),(1936,139652338819167),(1938,138546988695614),(1939,1144031959606591520),(1941,563003286044188752),(1942,37783101318056913930887174),(1943,9408852905719624155286),(1944,62127776063527),(1945,307043285955912527111399260236),(1946,84023517582450822507331602),(1947,122060220457095),(1948,122060220211335),(1949,69826371084375),(1950,1013416030306050073),(1951,38386900045993434027507756),(1952,123709689569425),(1954,1080990362929848399),(1955,30829305680793252013326340),(1956,1144037465621504206),(1957,76775054691298201841582230),(1958,1031444175731146949),(1960,21762140573662811898560516),(1961,17531416839961858464342022),(1962,314454301432251563378183651334),(1963,508967237542551600),(1964,495452587550883862),(1965,495452587550908438),(1966,122060220588179),(1967,1139540463130935500),(1968,55528894382121),(1970,69822218338743175975985174),(1972,9408979011457865457876),(1973,8191322753158112985223),(1974,968389931113570457),(1975,999917329071923353),(1976,58337533764408135539343493),(1977,572024230469533775),(1978,55531042127945),(1980,8560329705974398238855),(1981,1783478785128718412),(1983,1031424932129742981),(1984,27203967239142594794635270),(1986,990909029500002437),(1987,8117526773515532419205),(1988,124807321968794),(1991,68725986992210),(1992,3557064723),(1993,77077913330981368240717848),(1995,117111143178393),(1996,117108727029812),(1997,1071984270166999175),(1998,391853303446970393),(2000,968374537145335961),(2001,463904850171043881),(2002,463901001410486280),(2003,87971199082632),(2004,314473646016419480950440149036),(2005,53332018855953),(2008,1842020079102066713),(2009,28715419661567709145317420),(2011,3763527634444456624153),(2012,3210048751038498021398),(2016,959350843269759108),(2017,968391028141875336),(2018,968374535937269896),(2019,28715308994614063085436932),(2020,572008833883758630),(2021,391851654649405465),(2022,1139534415213011140),(2023,1139534415213011077),(2026,4685936913316963606569),(2028,6778798125),(2029,31131795439656287464644612),(2030,436884902143983641),(2031,30225285519868054475153412),(2032,17531343052985563626119172),(2033,68726725238869),(2034,968378385771577497),(2035,1004372540053184550),(2036,463904850170945558),(2037,328789163828871193),(2039,1035941177416278183),(2040,34156250045217882449068076),(2041,4612194981816908029993),(2042,38387564173822132165812249),(2043,4686036006804967137335),(2044,162179173105668),(2046,549710364953654599420469387289),(2048,34156176249234388490338350),(2049,720660063086321799),(2051,17531453733450004876681220),(2052,27204041026120537021349913),(2053,563005485268770889),(2054,172880058922299996417120099891054009958404),(2055,572024229798355023),(2056,30226244885681618611650564),(2057,68725584339012),(2059,454917444138770437),(2061,436891499951816712),(2062,69826370871355),(2063,4686036006805369921598),(2064,40134926082070),(2065,360328106927792153),(2066,283753167957860360),(2068,15053106176229332729888),(2069,40133852315655),(2070,571987392802971689),(2071,3320765255823988760622),(2072,4612194981816908292169),(2073,62129789599789),(2074,68725987065881),(2075,436895898468458528),(2076,574473998380395573308752715798),(2077,30829748429675369062522886),(2078,563017031214809165),(2079,52232104517700),(2081,572019281995808830),(2082,34156213048131548558516238),(2084,67627347927078),(2086,53332488618049),(2087,508963389520404559),(2088,56631426015279),(2089,959350843336884357),(2090,905332389906620425),(2091,62127776071725),(2092,436884902143926289),(2094,1148550411030290604),(2096,9335137994716411928752),(2097,896316943107244164),(2099,30240126869509),(2100,62128782958640),(2103,38085775490320789081276492),(2105,123616465476733266517180420),(2108,441403896880578610),(2110,572025878461669447),(2111,1035927981732978822),(2112,815235655193903236),(2113,97314363261008),(2118,222105711321134),(2119,1040457422299799716),(2121,123708011577497),(2122,9298194932881452474438),(2123,37782363340203724858834988),(2124,572024230469156911),(2125,454917993894920229),(2126,4095641094161963606038),(2129,100617462005910),(2131,567488741648990247),(2132,68726725247027),(2133,8892371098750475092164),(2134,27203967257159742351622150),(2135,8892371089404626256068),(2136,139102986551500),(2138,1148557008100139191),(2139,77078356079876674463203382),(2140,272377942098461808596523040772),(2141,140195182403647),(2142,45944494316609227370790936),(2143,8892393616748611764393),(2144,17114562684),(2150,125906363785385),(2151,1148518514588811287),(2153,77077913403060406514606263),(2154,8892402623947866505385),(2155,76167972019532010070442038),(2156,4888635187575354696363356712386736),(2157,1148518522239320087),(2158,53332152868889),(2160,1040432131384615062),(2161,508942495712141344),(2162,10847144917140509089798),(2166,1008905832266203190),(2167,4888630234908097343743416488960169),(2168,139102986346644),(2170,8449514115399096279176),(2172,255033179546521786635035754500),(2173,69825632911422),(2175,1085491219885859022),(2182,62871559102898836952203396),(2183,436889300593090577),(2184,9408979025751919280321),(2186,53329065615377),(2187,8486371573100363268264),(2188,1139531658782220329),(2189,4706083592785844875715963922743428),(2192,8560320698774204096645),(2193,1736791),(2194,1139543212245459137),(2197,8523265057398753271955),(2200,869295345343234214),(2202,2751668241),(2205,100061396803607),(2206,10804731926),(2207,5704925261),(2209,1139543212245393585),(2210,139104395952302),(2212,1139543212782469326),(2213,76473819441645366543835308),(2214,9408979020254427988142),(2215,2398315445652467793924),(2216,2515298598248603998723620597235756),(2218,14942245545809868374022),(2220,4685981953712290521136),(2221,130298906320937),(2222,9408884439714383716527),(2223,328789163828887559),(2225,8781695141208057848015),(2226,139104999547045),(2227,5704810529),(2229,8892375592454497632431),(2230,4685864843627626668057),(2231,40134322102289),(2232,40136536694801),(2234,16980386011),(2239,62129789337645),(2241,571992889958408224),(2242,140204713058533),(2245,1842034374364053553),(2247,70126220505421030774784055),(2248,8892371099301371805897),(2249,1148557009375469789),(2253,16980345051),(2256,139103053717710),(2257,1148557007093506231),(2260,8560320698775479427205),(2262,66498779337634892873875588),(2267,27112513582),(2268,27112415278),(2269,109960826716185),(2271,119860794851527),(2273,508967236468842544),(2274,88512363937800),(2275,51683154124822),(2276,69825095983126),(2277,125348016988201),(2279,116011228913830),(2280,8486403073003550941265),(2281,109960827248721),(2283,125347882672165),(2284,139650796011693),(2285,11073413173),(2287,105565330522165),(2288,8412363878087015538769),(2289,105565935550637),(2290,139104396026083),(2291,6715263401312416636937),(2292,53331213230105),(2297,9408965510005369086171),(2302,2068941968090061800866585428148228),(2303,3800421132487614603289),(2307,1013430876330533017),(2312,810731505945059460),(2313,1013431976714674377),(2314,628946386445504106124769886382),(2317,900799096821628960),(2318,1035911484024823841),(2321,53331481927712),(2322,1819489987276906528),(2323,1139466237303496745),(2325,1837530776884461600),(2326,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c3dc8021017d 0x18ac160829301e2 0x113c22086cd0b6e 0x1a7438482a70cba) (w 0x3bf4408856509de 0x844027838103a2 0x17642f585e9020a 0x1aca014c0290bda)) (q (w 0x176401485e703aa 0xa6384859f054e 0xa45c785410d9d 0x3bf4175881107ee) (w 0x13c2ec81050702 0xb7a014c59f054e 0x3c0ea85e70dd6 0x3bf4175856d098a))) (q (q (w 0x13c2ec81050702 0xa4384859f054e 0x4141c08efd09da 0xc3c42c40298bb2) (w 0x2c4c3fe404f8602 0x7463ce8808820b 0x1332108c30f10d1 0x2532149c4ab1a46)) (q (w 0x11fc1f64381855a 0xcc51244c586ea 0x5c413a45b7806a 0x176631786d284eb) (w 0x18741e38ecb1435 0x18be348898c8c57 0xb0c0d18d410579 0x18742fa85be8d67)))) (q (q (q (w 0x2bf471c88d88e13 0xb3487282ce8f73 0x1bdc24f8f749023 0x207602b805f0e3e) (w 0x2086834845f11c1 0x100c4dc84051d41 0x22ac11f88fe91bb 0x254e1078f70929b)) (q (w 0x24724c3c5392425 0x5bc557491d81da 0x1e0635d8780937b 0x2d223a4c5e90e91) (w 0x17d46984a25895e 0x2abe2588d0e951f 0x2012572c56d1c05 0x44c7484b498032))) (q (q (w 0x2d461808e2c8227 0x1dda47ac36311e9 0x1a74728477780d2 0x2fae0b08a1496ab) (w 0x2b24e3c1df138d 0x2f606280bd048e 0xcbc53389191d45 0x3a123c1cd0cae)) (q (w 0xa340fd40c7818e 0x246618788468caf 0x367a5f8c16f1b11 0x90c40c4d0f86ee) (w 0x47ca40cc6850bc2 0x13fc48f4d318d76 0x30f248fc16f17e2 0x90c2f04d419a52))))) (q (q (q (q (w 0x1142701c69b139e 0x2dcc1fa4e2d88f2 0x29bc1bb83fc96e7 0x21c271ccced17ba) (w 0x117481b4e5180da 0x3408c8a8c88bb 0x264e4c9884c951b 0x8fc334842d16ad)) (q (w 0x22ac47f85811516 0x17ac1bf85c09ceb 0xb8c17082cc9d23 0x167c2f588fa85c7) (w 0x3a8607382c291f7 0x3a8e30e8b33157d 0x206275fc5671ba1 0x177c0d1819907b2))) (q (q (w 0x17a41e38d630b3e 0xf660ae8dca8333 0x2066036800510e5 0x21fa6e5cd8b11c1) (w 0x10bc83e4ecb9032 0x10b421588fe9deb 0x8dc11f85d49e47 0xf5466483d29e53)) (q (w 0xa6c57082cc9993 0x3d3e57285949e87 0x9be0b1826f12a1 0x3af27b1c65b139d) (w 0x10646634ebd836a 0x2c540ed4f6787c6 0x3dde1c38a4a9ee3 0x35da7bec1b5116d)))) (q (q (q (w 0x3aea7c1c4ab0a66 0x66c1014ebb810e 0x3e3608790d69f17 0x211a7cac5ef0785) (w 0xc42db4f8d9f1a 0x22e1d7808a8b6f 0x48aa7cfce6f1989 0xe446694f7b9ef6)) (q (w 0x3848314cd39842 0x3e027d6c2a701ce 0x12fc25c849d093e 0x38d608a8e349f5f) (w 0x346471a8f13001d 0x4442588af09f6b 0x48945d487029f77 0x2faa7dec1591836))) (q (q (w 0x4bc02d8273104a 0x46dc38087030e82 0x3ec4a88b8317c6 0x366417a830501fe) (w 0x3fc7de831b02ce 0xeb41f54beb9b32 0x2ab40aa8f269f7b 0x398c38d8f349e4f)) (q (w 0x1a5c24e849f07ea 0x1d460e687509f7f 0x15341fa8b85178d 0x18d22a8d0290aa2) (w 0x160a115c22b0846 0x154c28984fd0296 0x108e0b5898a8297 0x336227ec73b16c1)))))) (q (q (q (q (q (w 0x59c488473b92fe 0x2a861ad8aa09317 0xf5a26dc4db1335 0xb324cdc35f0e22) (w 0x2ba46b34a299452 0x2f1e0438cb896c3 0x1a846d6801d131d 0x74639f81d0931f)) (q (w 0x1bd265cc4550b09 0x3f8a6b3c661139e 0x36b63ce83f50c2e 0x34027e8c5651ce5) (w 0x3dd402f881d0d26 0x149c6c9481d825e 0xff27e9c4651b27 0x1ebe3268d310f5e))) (q (q (w 0x26c610989cf1361 0x3f5e46d8e712341 0x148c2c084050d8d 0x3fee7b68d369fdb) (w 0x36b27c5c0871f15 0x32c42e94fff8e7e 0x1a5c24c8693059e 0x295e34b8a56a00b)) (q (w 0x39ea80ac61f0d09 0xe443d050198a9e 0x3a3d0ca091eea 0x6d466950278042) (w 0x203c50f4cd38636 0x20760ac881c901f 0xf5a814c03f03b9 0x3fc815503780be)))) (q (q (q (w 0x47f2820cfaf2057 0x309434b85b700be 0x137c7718c0d07aa 0x137e081839320d2) (w 0x20422dbc3fb1d69 0x86c5584c258546 0x399210dc6710cea 0x11240234ab18206)) (q (w 0xc2c2168e62808f 0x127420088b30dbe 0x16044df84bf0d1e 0x105c0504e658a42) (w 0x83413e8b5b0186 0x450c5408c508143 0x24a45bb40c3851a 0x23e435c83e884fb))) (q (q (w 0x283c1fe44178bf2 0xa5235cca9922ea 0x233c2cb8ec1082a 0x10bc2e748cf8a76) (w 0x121c2f78d4091f3 0x2dde24390ee941f 0x1b824f6c40713d9 0x18be18d81b50c5e)) (q (w 0x33da6a0c0051009 0x2d1c1fe4eb581f6 0x17a46af4a25944a 0xa1c1aa4b478b3e) (w 0x411e35d86f09dc7 0x412e293852110ed 0x3942407c3af101d 0x426461b4e51800a))))) (q (q (q (q (w 0x22ac37084351262 0x3cae2328f2aa0b7 0x2a7e1e78a9f0ce9 0x298282fce8f001d) (w 0x3f3c7e049419282 0x3a3a530c4a91636 0x2aac3f84fc1822a 0x264615189909557)) (q (w 0xaf2832cd91001d 0x30c1ac506ba102 0x41c62b585b6a0db 0x77283ac809097d) (w 0x3d5448050778496 0x3b6c18f80fb01fe 0x9027aac1b51352 0x8e432281bb1dd6))) (q (q (w 0x3bc45bd507b8642 0x9065f18240a0fb 0x4206002806d10e9 0x421627784991f1d) (w 0x421e2d5840919e1 0x12fc00b85ab19e1 0x4432678c9011406 0x43e2844ce17075e)) (q (w 0xa6c46682cf046e 0x42462b58e28a117 0xf8a11ec5390479 0x41542c3509f875a) (w 0x3f1a82ac3b1025e 0x127400a840101fe 0x4a42c3812f093e 0x14844df89090df2)))) (q (q (q (w 0x10ac2c34fc782b6 0x240e64a8902a143 0xbc264acd951495 0xbc610988b1139e) (w 0x429607081111b5d 0x243c46d8b6f0585 0x65c4d2817496df 0x385c2588a90934b)) (q (w 0x393c552800f055e 0x4ea548c1171c6a 0xfc1f24e4f9196 0x12c1f250b3809a) (w 0x430e85982dd007a 0x18d23a8c5f30ea1 0x360c7c58bc71d76 0x121c00c828d0bf6))) (q (q (w 0x3aee2b3905c978f 0x299c16e86ff1369 0x27764ee91169f17 0x331282ec41f0c69) (w 0x151a662c5ef075e 0x24ae2b2892b0aba 0x19944ba83f707f6 0xea42b2845092eb)) (q (w 0x1fac50187dea18b 0x3e428785330252 0xff42b08ce70b1a 0x1a1c3038627218a) (w 0xcd419980a912ea 0x5bc0b8834d14ce 0x2455689dd02aa 0x2f1c2438cc50032))))))) (q (q (q (q (q (q (w 0x1bcc34f8b6092eb 0x2d8619a856714ee 0x225a662c30f0fd5 0x24aa40fc81f0f26) (w 0x24ae1fb83fb0752 0x1eb2862c2891a15 0x242fd80870ea2 0x20123a8c37907ee)) (q (w 0x3e543ab47ad861e 0xfdc00480851c62 0x300c3e2475786f2 0x5540b891231026) (w 0x121c3a886e9155a 0xf0a3a8c9750eae 0x14e47c38577190e 0xfdc1fc8751130e))) (q (q (w 0x1d464ba8009090e 0xcd43c08dab07f9 0x6c2f78e308eaf 0x14cc7c384d10786) (w 0xdf4004848707fa 0xeae1d590aa9f0f 0x207a6bfc34d1afd 0xb407687f1186a)) (q (w 0x181c11586350452 0x1a243438ad907ba 0x36742878a691afe 0x344c2238bf10b2a) (w 0x643ab8009090e 0xdf47c383ab178e 0x8ae55c87f0805b 0xf9400c8805061e)))) (q (q (q (w 0xb6243837d005a 0xf762ca84ff0b2d 0x221440fc06d10f1 0x1d440168efc94d3) (w 0x2c12016c80312ea 0x17ec77047518a5a 0xb5406f497582aa 0x251c0a48351055e)) (q (w 0x1ec48a820f001e 0x13041f58e610c6a 0x397c2238d9d06f6 0x42fc8b5897d0896) (w 0x25d479e828d21aa 0x5c41fe84870032 0x316a06fcefd155a 0x2b8445542d58af2))) (q (q (w 0x3e3471b8e4e8983 0x16542a584c10fd6 0x64162880705aa 0x3bf43ab80df090e) (w 0x19940e6865681bf 0x42fc31a820d0452 0x6414685fb21aa 0x344f891ac85ab)) (q (w 0x3a260c3eb0122 0x13041d985db146a 0x141c25586350452 0xb5400c89cd1b3a) (w 0x14cc5bf83fb1f06 0x314216ac487123e 0x1d5c16a8d83030a 0x14cc6ce85090a0e))))) (q (q (q (q (w 0x1a04106863485ab 0x644e682d50cca 0x3e0c1fd8757090e 0xb544ba87d285ab) (w 0x247c29983dd16fe 0x200c77e848701be 0x339c1fe40df805a 0x29c46738bf885ab)) (q (w 0x46c4b144c18232 0x1424260800e8a13 0x485206fc02d01be 0x299c1998c510c4e) (w 0x3e2a284c3f7065e 0x176e2fd90c51846 0x17bc3438b610cc9 0x8341448d0b0c4e))) (q (q (w 0x176c1fb84871f16 0x2e6408f45db9846 0x5bc06892110aee 0xfdc4c38a97047a) (w 0x39da31acefd07f2 0x15dc58380ef095a 0x261c54b823d02de 0xfe42ed86351dfa)) (q (w 0x200c01680df07ee 0x1a1c30f8600805b 0xb43fb40df8d12 0x8f6083827c805b) (w 0xbf45458b3d1941 0x166c2c38c830622 0x154c355887f10fa 0xd3a2edc5550a9e)))) (q (q (q (w 0x22a408c800f134a 0x3ea231ac2a71266 0x320c18882fd0626 0x20043ff85870c6a) (w 0x17ec12390cd0bb6 0x56c3558123051a 0x3b7430b42478a9e 0x161c88a840508de)) (q (w 0x2642d183111372 0x154c2aa82470fde 0xb4401815b1426 0x201429387f10fee) (w 0x26e47f68e74848f 0x1aac18882fd0296 0x385c0ed414b8a4e 0x395c0078daf08df))) (q (q (w 0x42cc723838e8bb7 0xb6c57585db19ae 0x3a8230bc2a7022e 0x11d4282419d833a) (w 0x2bac2ed86170762 0x674153811705b6 0x22a44da89131e2e 0x1b54153811715d6)) (q (w 0x185e5be88aa8bb7 0x160c0aa8b130522 0x176c36a8f210a4e 0xb43fb87f10fa6) (w 0x3c8464e42919006 0x91c14888048bb7 0xa46237800e848f 0x91e01682470ff9)))))) (q (q (q (q (q (w 0xd4421c8d291af9 0xcd45cc846f956e 0xa9c4018247100e 0x17bc28442478fe2) (w 0x142619a847f1a16 0x122c1f28075001d 0x392449a817520c6 0x69c31285091ebe)) (q (w 0x2d7489283511cc2 0x2c0c83680c3047a 0xa9c123810713e2 0x1fdc01688030fe2) (w 0x18dc370832a820f 0x1aa435b84d90d0e 0x314418982c50d9a 0x1fdc5338625065e))) (q (q (w 0x489c4eb423d9006 0xcbe21c89dc848f 0x1fea284c803047a 0x27cc43d4635800a) (w 0x1d5e086812a8caf 0x21b2123c183048d 0xe442708f270a42 0x1b4c790867f198e)) (q (w 0xfe428186571f0a 0x51c07c81171302 0x31448958753030a 0x17bc89283510512) (w 0x188c281854087f3 0x312c06c8146922b 0x245436640d98a06 0x456c36640d981b2)))) (q (q (q (w 0x451406c881310fa 0x23cc21c9125030a 0x5d206cc2b507f2 0x84c312868b0916) (w 0xfe406c8c510156 0x43141fe40ab8bde 0x1a6c35b914b1b42 0xb428485ef0156)) (q (w 0x200c3fb823d020e 0x36613f83508157 0x2ae11e88030156 0x39720c2c563208d) (w 0x27ac25d423d993e 0x9fe42089eb135a 0xa9c07380e10385 0xfe6183873e8387))) (q (q (w 0x1542284cc2320bd 0x7544b449159f62 0x35b20eac509001e 0x2643f84509866a) (w 0x193c1da85e48133 0x23f661188fc923f 0x24c24a3c0f91021 0x39416047798ef2)) (q (w 0x15348e342c18556 0x25f63048a0492eb 0xfa42f2860507d5 0x261e0d58cb28c0b) (w 0x269670789bb01f2 0xb424d6c11109d1 0x36a24c8c2cd1322 0xe9c1e849dd8cb2))))) (q (q (q (q (w 0x281664a87f087a3 0x2e1a55ccac515dd 0x5841a54a85950a 0x2b8617a893095b3) (w 0x1812577c1030ff5 0x3a52302c03d0092 0x2c165ef80ed17ce 0x238259ec309109d)) (q (w 0x19647344b618d5e 0x2e1e5d686fc96fb 0x39ea5e3cf1b0f99 0x14844814bdf8c7e) (w 0x468446d4be782b6 0x3d0477c859697e3 0x398a2cbc17104ea 0x6ac6294c3586ba))) (q (q (w 0xfdc2208a8698a7 0x2a1e2db8ccd0dda 0x320e1fe8e6f1f79 0x132a604c1b51811) (w 0x34e35b853701a6 0x129634c84a50df9 0x241264acf4d0991 0xaea64ec6090c1e)) (q (w 0x14dc8cd4cb3833e 0x22d422389969a17 0x2d743f848b58ada 0x133634e84cc96bb) (w 0x382a6b6c05f0255 0x16ac25f4d7d8bde 0x15641908b729aff 0x23fc4868abb207a)))) (q (q (q (w 0x38826d0c6ab1e76 0x426c15c4da98752 0x19d2705c6950d26 0x25b25d0c6411742) (w 0x3d341e34e218906 0x15ac6df4e378c3a 0xaac3f84dbf87f6 0x392628985828557)) (q (w 0x393e3208b8b0ce9 0x1b0a730d1590695 0xe640a24e6982aa 0x27b422f83d6828b) (w 0x39ee57289bc9ceb 0x2bc274ac1151895 0x1fc276ec0d701a2 0xad415941918322))) (q (q (w 0xaee15d87f08567 0x1fc215fc2bf0fe1 0xaf43f848a99152 0xb0e16187f0857b) (w 0x3d2077c2b501dd 0x3843f840f5856a 0x39607287f081c3 0x1fc2073c0e70fe1)) (q (w 0x65c3f840ed81da 0xa9e15387f0832f 0x1fc2154c2a90fe1 0x68c3f8419f833e) (w 0x6a615a81a88347 0x3724f8c9f10fe1 0x2c1c3f840dd856a 0x2b2656487f0960f)))))))) (q (q (q (q (q (q (q (w 0x1fc2569cad30fe1 0x2c0c3f84a5d94ba 0x2bee57d87f09607 0x1fc2575caeb0fe1) (w 0x2b3c3f84ae795ce 0x2b4656887f0959f 0x1fc2090c1210fe1 0x24d43f845718ae2)) (q (w 0x235646a87f0926b 0x1fc25e8cbd10fe1 0x36c43f84df79bee 0x36566ca87f09b63) (w 0x1fc26fccdf90fe1 0x395c3f84e939d26 0x390672087f09caf 0x1fc265bccb70fe1))) (q (q (w 0x38943f84e4b9c96 0x3b8678487f09c4b 0x3bfa784cf130fe1 0x34643f84eff856a) (w 0x3c4e7bf87f09a33 0x1fc251fca3f0fe1 0x39fc3f84f1ba146 0x3c8687687f09cff)) (q (w 0x1fc2529ca530fe1 0x43d43f849d993b2 0x3cee87087f09e4f 0x1fc279ed0cd0fe1) (w 0x2b1c3f84e979d2e 0x3dfe87887f0958f 0x1fc24a1c9430fe1 0x2a543f84497892e)))) (q (q (q (w 0x69615a81a4952b 0x1fc2540ca810fe1 0x3c5c3f84f87a242 0x338667087f09e2f) (w 0x1fc27c5cf970fe1 0x27d43f8491d923a 0x23ce15a88f293eb 0x1fc27c6c2b52421)) (q (w 0x31fc3f84cef99de 0x34ce15a8d3298ff 0x1fc25cccb990fe1 0x244c3f84b219642) (w 0x31b663687f09227 0x1fc2526ca4d0fe1 0xad41134d5f9abe 0xa4e15a8292844f))) (q (q (w 0x1fc2691c2b51a45 0x14443f846b38d66 0xa601487f08a23 0x1fc20ccc1990fe1) (w 0xad44c74cad995a 0x3a8675087f0931f 0x1fc27cacfad0fe1 0x3ed43f841c38386)) (q (w 0x3ea683687f09f2f 0x1fc2160c2c10fe1 0x41ac3f8419d833a 0x30e06187f09f5b) (w 0x2fa213ec27d0fe1 0x42943f842b5856a 0x2d1e5a387f097d3 0x1fc25b7cb6f0fe1))))) (q (q (q (q (w 0x2c143f84a85950a 0x1fc665987f0960b 0x2544659cbe3236d 0x25bc76b4fb182b2) (w 0x1a5c15c436d86da 0x54009896f8976 0x3ef613681ee9f6b 0x2fba77fceff1aa5)) (q (w 0x167c7484bef81fe 0x37fc2cf85eb034a 0x37fe21a88e0834b 0x3a4635586e11156) (w 0x3fb67918ef507a9 0xf5282fc667138d 0x3aca54ec1ed153a 0x40b4803506b80ca))) (q (q (w 0x1712836c29b059e 0x104630f868b0822 0x5f44d4831f20d9 0x2e2c817506d8302) (w 0x3dcc33986ad05c2 0x1aac81e88ff121a 0xe3c2da890e9ee7 0x2479c8c8307ca)) (q (w 0xfdc8ba85671d92 0x2884726844708e6 0x2ba657486609907 0x16da281c5030291) (w 0x16546c48e6f14de 0x12a464a45b78ace 0x31b43508db2992b 0xf8c1f6804117a2)))) (q (q (q (w 0xbdc1fc4d8998fe 0xebc704908887f3 0x10ec55e86f49d93 0x13b46d186590be6) (w 0xebc27386a10d3a 0x6b48af87028cb3 0x368e2548bda957b 0x419273bc4a91ced)) (q (w 0x1302817c4a918e2 0x242a73bd02f1cee 0x33446b2490b8952 0x339c5fc84ea99a3) (w 0x39dc2548a25023a 0x234c16a4e779216 0xb5673b890b01a2 0x258a512ca25001d))) (q (q (w 0x3e14071800f022a 0x12a426582d51216 0xff425482d285ab 0xb5616a85330a72) (w 0x242e29a853d17f1 0x13824b1c26912a1 0x3d6272ace552072 0x395273bc1b51562)) (q (w 0x39560818de50dba 0x3d66165869517a9 0x25f417e80171fc1 0xb0a7f0c60916c6) (w 0x5ac6a6502f8346 0x1aec2b586eca073 0xf6e1ed84e6a07b 0x36047e78ddb1f99)))))) (q (q (q (q (q (w 0x643fa4d8185aa 0x20143fe8ddb8fe6 0x422600c87f2a0cb 0x419618e832120c9) (w 0x3f346e08ce71e99 0xa404c509b8952 0x429632f8e9ea147 0x3d3a855c979057d)) (q (w 0x2e946784f4f8ace 0x33d448b4ba59406 0x33c634b849f059e 0x37b27acc1b51eb1) (w 0x37b62b389bd0826 0xddc30f85f50b79 0x1e408a8138a167 0x12fc2048fbe8273))) (q (q (w 0x271c4404fbf8972 0x431e02a81eea17f 0x43262fc81090b89 0x26a2865c69319e1) (w 0x19d4866c23b047e 0xaac15e50d184ba 0x170e0cf85c2a1ab 0xb4401c82a30215)) (q (w 0x1c540da8f59131a 0x1c5618d873916ae 0x401e17c830b200d 0x13a86bc301109d) (w 0x435e25490d7000a 0x1fec78c80051a21 0x3c6fa84a921ae 0x396c1f283ad1196)))) (q (q (q (w 0x3c573837b1bfa 0xf9435283ad1196 0x37d61bd8dfd1cb6 0xf0c0258f010279) (w 0xfb42f584a91bea 0x37f472d837b07ca 0x12c261813c9e33 0xfb42f584a90786)) (q (w 0x37d472d837b07ca 0x18a43d644c39bfa 0xff478c84c3044e 0x1a841bd85151bea) (w 0x104c2a242278956 0x1a841bd84168987 0x89c6fe8e5b0956 0xfa44d391be882f))) (q (q (w 0x10542854df58d42 0x3c66255869d07fa 0x204c44083e10f89 0x265c40380051d96) (w 0x2ef43e243e18952 0x2ef600288131102 0x110423b843f07c1 0x37d42fa85eb1e32)) (q (w 0x114c72d837b0f5a 0x105c6fe84ab044e 0x1fec00284c287c3 0x89c73783e11bee) (w 0x2212113c4ab0952 0x9b433a890f0c72 0x204c44087c50c0e 0x34440028ecb177a))))) (q (q (q (q (w 0xf8622984130926 0x1f3c20bc46b1e39 0x2232409c30f113e 0x46844098bbd861e) (w 0x143c1f083e5075a 0x14e47378bd8875b 0x1e46bb837b1f06 0x89c5c68dfd001e)) (q (w 0x11de23b8bd687c3 0xeb423b91a10f59 0x17ac6f443ad80f2 0x468427f84c29027) (w 0xec46d484ed07ca 0xeb61d68079022a 0x124c09f80b90401 0x3444209804b009a))) (q (q (w 0x17e426e851507d2 0x1e44098ac9075a 0x2e346fe800f07c2 0xeb61bd82271aee) (w 0x161a1f0cd1507d9 0xc3c3eb44939626 0x1e41fe85370926 0x143c25a83c50b46)) (q (w 0x122c6bb841308a6 0x2e342fa83e108ea 0x89c56483ad1bfa 0x89c5c6800f06f6) (w 0x3acc3f542279bfa 0x379c2c343ad8f9e 0x89c18783ac87c3 0x11d41fe853700a2)))) (q (q (q (w 0xfa41f184130916 0x363a1d6c5f506f6 0x12ac2808db3004e 0xf0c8478d0f0a8a) (w 0xeb426980051a22 0x37841e043c38af2 0x26221e0ce1b06f6 0xf043f583e382b6)) (q (w 0x17d4113837b061e 0xf8c3f044dd8a1e 0x89c1bd83c309ba 0x195a1e1c50f0bea) (w 0xf0c5de83e38a76 0x1406418812e89bb 0x5c46d9801b0121 0x344c5bb8595131e))) (q (q (w 0x121c2fa822706f6 0x167c8c845158f52 0x14404685008faf 0x165405b86888a03) (w 0x344c11385010122 0xdec2fa84871cbe 0x3e0c29c87d70a2a 0x2de1d684dd0f52)) (q (w 0x21c00d898f1b65 0xc0c3ed450186f6 0x1fac1d585150faf 0x14e428080b707fa) (w 0xf8c26e87a91f06 0xeb42fa822706f6 0xf045de40b78786 0x2de1e180b705aa))))))) (q (q (q (q (q (q (w 0x1ec85987a90a89 0x36cc68b82b50d42 0x2dc0048d230526 0x2de2fa822706f6) (w 0x1a8425691a901dd 0xdec05b84c909a2 0x427a05bc5f5044e 0x3a149c3fd08ea)) (q (w 0xdec05b82b598fe 0xa4c23f82e68757 0x3e1c35088d48527 0xdec14983aa875b) (w 0xa4e2fa80b7075a 0x20521d5c3e10fc5 0xeac24987c7226a 0x143c7c1822708a6))) (q (q (w 0xeb400782e70916 0x2dc2648c7f0bea 0xf0614984ab06f6 0xf0e89d8aef1079) (w 0xf04864867f0401 0x3c1738041009a 0x17d405b8c7f075a 0x2c4c3e343c186f6)) (q (w 0x89c1d5812f02ae 0x122c229850f1f06 0x14425582e70992 0xa4c00783c107d2) (w 0x2dc63f85f5075a 0x12c41940b786f6 0xb9e15586a68527 0x39da1d5c5271371)))) (q (q (q (w 0x3e46cb43ad8206 0xeae30383aa8783 0x22a203ac07508ed 0x39400743e19846) (w 0xae21f1ce99196e 0x52a23bc1e31fb6 0x153c724414b8aa6 0x12ae86686e088ff)) (q (w 0x3d4a268ce6f0b19 0x99c8bf403b8076 0x137618e8a4684cf 0x19c2280c5e90f5d) (w 0x115c338451588ca 0xd6c0bd896e8a73 0x3ec22a2c5bd0b7e 0x3a1a33fc15909ea))) (q (q (w 0x3cc482447a98ec2 0x2b7a3d7c6391c9e 0x1b8439a868d0ec2 0x8c482448139546) (w 0x191448648159716 0x12741ae8d6e9063 0x12e425f8017031a 0x6e44d4483393ae)) (q (w 0xdc46641b98642 0x398c52b496f9352 0x12743a387131f8e 0x263e659834a9313) (w 0x291e25f840112b1 0x295e007837f1c11 0x1ea2324c64915bd 0x8842d947a98e8e))))) (q (q (q (q (w 0x4c1d38d2a8b67 0x1c9c3b08d010002 0x35d424e83f50e8e 0x10a469543a78d26) (w 0x45d4268442987ae 0x337c7d744d18ace 0x14d6287853d0a6a 0x2fca3a3c53d129d)) (q (w 0x13445108c830a7a 0x25b41fe494f85aa 0x201c2b3896d9ce2 0x201a564d175090e) (w 0xb148ba8ac9129e 0x22b43fd4ac98246 0x1ae2564cac915bf 0x233a35cc7df02de))) (q (q (w 0x1ae400287e112b6 0x1ae61a185791036 0x45d44a7848712d9 0x1ae635c80f30ace) (w 0x14ec9038d0b07f9 0x2a640368879119f 0x1fb4079816f110a 0x1ae61628ac90d72)) (q (w 0x3bf40b78a99119d 0x1f8400286e8919f 0x162427348cf919e 0x253e36686d30d3a) (w 0x15e44678c5b0489 0xebc50583e4848b 0x55420d847d048a 0x274427548cf9532)))) (q (q (q (w 0x17fc04384850962 0x91472983e500a2 0x55423e841b05aa 0x18a446786231532) (w 0x1ae44a0880092b7 0x16342a586231006 0xe44467847d0a7a 0x47641a8447d92b6)) (q (w 0x17ec0fb8631119f 0xe3c00683e50122 0xea47298275090a 0x7de16a829508e6) (w 0xfaa309c00b0c25 0xfaa318c5f911da 0x18c404883e50b6a 0x184c24281f7001a))) (q (q (w 0x95c13a80f902aa 0xa541d4847311a6 0x1ae436a82c508fa 0x95a048c2450246) (w 0x7de04883a9129e 0x91614a853d0da5 0x3bf4048c09103ee 0x7dc048863483ef)) (q (w 0x7de1e1913c8123 0xf0c0944257858a 0x3b040aa82c50aca 0x3e3427644738a76) (w 0x10f412b8fcf08fb 0x3b0490384730b1a 0x12a40fb42578a76 0xb1476082570996)))))) (q (q (q (q (q (w 0x10f423e41f78a76 0x3f3c254858d0996 0x7dc00287e10aca 0x3bf20fbc53b240e) (w 0x95e3e981f701e6 0x1b8437284f90ab5 0x7de0fb87f888e7 0x1b3c095869d1d5d)) (q (w 0x11ec21e87b700ca 0x410223dc5650b26 0x95c213847b0a1e 0x1eda0fbc1f71036) (w 0x11ee0aa817122de 0x2443fb825703ee 0x25ac06e82ea83ef 0x95e70585ac81bb))) (q (q (w 0x11f63fb87ff06c6 0x24436989290c0e 0x1d1c3fc81f71756 0x146c087fa890b) (w 0x24f2242c4850b6b 0x1fec0fb8fcd22ea 0x143c8584631800a 0x18a43ff46b9897e)) (q (w 0x16b40fb86b911a7 0x12fc28786d30c0e 0xa5235cc4bb0d26 0x234c36941f783ee) (w 0x11f20fbc1f70a7a 0x16ac35c447d8b46 0x24448081f708fa 0x1fe20fbc6310ff2)))) (q (q (q (w 0x206c563847d9e02 0x18c60fb80f302de 0x289235cc44122c5 0x3f347e78edf19de) (w 0x14ec367869d105a 0x1f4a416c1f70ff2 0x5540b888d3a376 0x45d404886310c06)) (q (w 0x14f48ba88348c07 0x79c36648358c06 0x34427441e7957e 0x20d40fb84b121aa) (w 0xedc4bc82bc81a3 0x7dc06880f1001e 0x20d41fe882d096a 0x18c48ba86030a7a))) (q (q (w 0x3c60cb82c281a3 0x65c115907713e9 0x1a1c30e86010872 0x303c1da80c30d12) (w 0x344004861309da 0xb1441a83fd08f2 0x45d40fb86310122 0x1f92068c6030a7a)) (q (w 0xf5e1eb89c706c6 0x4ac3ee87e90f6a 0x114c21e84ed01f2 0x2c641eb46019332) (w 0x26643ee87e90f6a 0x16540aa8999025e 0x18c404887ef0c02 0xff413a8565105a))))) (q (q (q (q (w 0x180c29e917501a2 0x3a5c0aa88d281a3 0x14f41fe827501a2 0x18c40fb91750c06) (w 0x18dc22840918122 0x7de0bd8ea281a3 0xd0213acabd0e79 0x24440d43d784a6)) (q (w 0x2eb433f4451905a 0x3c04581453d9432 0x543058c128c03 0x1b3a00ac5b10b5e) (w 0x12aa2d7c6cd177e 0x308c3d944ab8642 0xa9c4f88b5d0322 0x190c2ac84328c07))) (q (q (w 0x17bc40744339e46 0x18c679e87ee8ab3 0x19fe702868f0975 0x203e07d80ff0ded) (w 0x288c09580331021 0x186438f8729101e 0x1ca628f87f88067 0x792408c5211075)) (q (w 0xa6c01941e5875e 0xcf632d833c8067 0x488c02f8b7b1885 0x1502416c12f0252) (w 0x20f241ac3f707f6 0x1ba469c4510032 0x31aa476c10d0006 0x11fc1fa83f91716)))) (q (q (q (w 0x5a6355816908c6 0x118e7808d9515a5 0x4f423fc0411ac9 0x118c49ecf01022a) (w 0x253e33e8b6e9283 0x502101c2030fdd 0x39c3fe816f0456 0x5bc784800e92b7)) (q (w 0x256e3fd895b0ffa 0x3ffa4b6c91307c1 0x2be436749c79e1e 0x27d62768b8f1c8e) (w 0x282e46d841f121d 0x105620d841507c9 0x7bc352817b0575 0x14403b87ef1d1e))) (q (q (w 0x51c1784a25822a 0x2a6608487ee85e3 0x22ac7d28a251139 0x212403b87ef00a2) (w 0xd6418982591156 0x3ce42a5856706a6 0x201408a813f0226 0x256c3fe816f01e6)) (q (w 0x2d43e843538ff6 0x149c2c185810c2e 0x1f424adc25900e2 0x185c05a800f00fa) (w 0x1ca412c85830b02 0x118e784895b08c6 0x152c79c822b001d 0x1fda231cf0908c6))))))))) (q (q (q (q (q (q (q (q (w 0x118c0b587b71e3e 0x161c254904a88c7 0x119c3db47299296 0x4cc3fb86c10e52) (w 0x218a394c15502d6 0x3c0708e7f0d66 0x2c44401807100fa 0x2dc2359cd4d0a4e)) (q (w 0x16041c881110962 0x252e23289f9001e 0xb2c0bd82990575 0x144118823303d6) (w 0x1f44a58c2a92b7 0x1441a180af00e2 0x3c7c60840af8432 0x252e10c834305fa))) (q (q (w 0x2bc4a58a0d0925 0x2be39486b312b6 0x2bc2878e252095 0x2be3f784630d82) (w 0x3c2588a1709d1 0x149c7cb81550266 0x1fec0578079010a 0xaac15f40af86a6)) (q (w 0x3c0bd813381c2 0x1fbc02881ef0456 0x160c2a58f3888c7 0x118c03885271626) (w 0x2be1a987fb015e 0x4352231ce17001d 0x1ca600786b381c2 0x1f44a5cf1f0f79)))) (q (q (q (w 0x2ad24adc8390e52 0x256c115809502d6 0x3c6c4a5883892b7 0x256c08a8071007e) (w 0x22a419982909297 0x1e43f981171e36 0x1fec057894b010a 0x17fc65e40af86a6)) (q (w 0x39c7808f950386 0x41c09e89130cce 0x1fec1e281171152 0xa4650b84ec8387) (w 0x4448558c1907c9 0xe442c38453022a 0x3e440081b5116e 0x1fbc0738d1902aa))) (q (q (w 0x34f443843338a4e 0x161a2ffc7c3161a 0x200c2ff8a8523c2 0xccc3f945ff8fde) (w 0xd4c3fd80af0386 0x34642938155142e 0xcce3fd897f06a6 0xebc65f8e3f15a1)) (q (w 0x22dc2f785fe916f 0x3464293815502d6 0x3c0738cb7205e 0x70c08881150666) (w 0x70e3fd8353015e 0x149c148c9370521 0x4f458980e701c2 0xd4c3fd81c30846))))) (q (q (q (q (w 0x115461b41c3815e 0x12743fb8f2b1a4e 0x280c20282210972 0x2c1a199c54b0b02) (w 0xccc23e45ff822e 0xcce1a985270386 0x22de08a8f952109 0x2024193825d2089)) (q (w 0x1d3439e8437086a 0x1c0c36385810f2e 0x3a3422a86f7000e 0x3ebc1b2868f093e) (w 0xbf425f84b91a4e 0x149c1a1802f0622 0x395c45b883906a6 0x2192193c3530ff6))) (q (q (w 0x13bc1c883bb17aa 0x42c1718df2886f 0x10dc1b280070e2e 0x12fc091802f022a) (w 0x12e424f86930932 0x280c3fd800f0442 0x149c07080e7064e 0x3c0419987f906a6)) (q (w 0x2812003c1c30fde 0x32a42c342e3927a 0x1fe2193c15502d6 0x40bc3ff42e385c6) (w 0x4543fb800f2016 0xcce17181370222 0x161a21bca0d178d 0xccc0aa816b23a6)))) (q (q (q (w 0x1ffa171c2e30a3e 0xb8a199c7f72016 0x1fec05781c3000e 0x45c4fa400786a6) (w 0x2422057cb031f2a 0xd4c3ff87f706c6 0xb8e7d587c08387 0x13bc2a585210b01)) (q (w 0x3c08a81370082 0xb0c35282ab0346 0x1f4238bc437057a 0x161c7d7815f1d1a) (w 0xbc21b82e30a42 0xd4c07380e1001e 0x1c5c0aa8bec85c7 0xd4c0e1843705c6))) (q (q (w 0xf5c06f42e38ff6 0xd44057862b0826 0x1874649827d1ebe 0x1fec0e182e30186) (w 0x1c40283530af2 0x29143fb40df896a 0xb2c1ae80f68387 0x19dc6b886dd1312)) (q (w 0x3de34b85550a2a 0x6cc2cf8f81153d 0x18e416588010356 0x3dc4fb8f570dba) (w 0x153c34b868f093e 0x200c3f984b90aaa 0x70c2c088070fee 0x37c0b58fa90fde)))))) (q (q (q (q (q (w 0x3de1a98007100a 0x3da0d9c1a31d41 0x22a207bc3530a42 0x45407b81c39226) (w 0x1acc3fd81b3001e 0x2ce45878fac81ef 0x6ce15389f116ba 0x1c41a080a30141)) (q (w 0x84a050c16b0012 0x674750802316b6 0x6cc050800f0456 0x3dc5408b79069e) (w 0x37c0b586b30ff6 0x1fec4a087f88047 0x1ffc61888008143 0x5ec34f86cd0c0e))) (q (q (w 0x35f40078ea116ba 0x1bfc12882531ed6 0x2a0441a83411e92 0x30c892827d06a2) (w 0x15e44a080af0d66 0x161c23587b68147 0x28c40180af8a42 0x8c7cb815502d6)) (q (w 0x1c40283530142 0x67439d40238ff6 0x2be48388b751162 0x236c505883507fa) (w 0x20144a080230cfa 0xd4c2bc87fb000e 0xff457c8e28800f 0x236c5058131106a)))) (q (q (q (w 0x8e0f889431a96 0x161a050c54b1b0d 0x37e0aa80a3886e 0x55407381310521) (w 0x3c400740f797d2 0x3de07b8daf022a 0x352c0b580df17d2 0x15e401188050a4e)) (q (w 0x37e49b8cbc8047 0x17ec4ae8f27032e 0x2820d9cbe9011e 0x28681c8c7b0a4e) (w 0x8c65588050322 0x10e479b907684a3 0x35340aa85830a96 0x25740fc85f10a4e))) (q (q (w 0x201414685ff04a2 0x1c3fd80231956 0x1af4478425186a6 0x37040a483bf0662) (w 0x12c46fc8aaf2122 0x94403b800f0222 0x15e40f880230366 0x5263fd800706a6)) (q (w 0x20140a4819d0141 0x1c3fd80231956 0x39c078402386a6 0xbf41888a8a8143) (w 0x224424e835d0ba2 0x12e425f8efb112e 0x340c30b40f19a4e 0xc4453e86150c8a))))) (q (q (q (q (w 0x21cc19389b905fa 0x149c078887910e2 0xbc4fe8b6481e3 0x12fc3558c29201e) (w 0x218c432800f0972 0x384078892710d6 0x17c42fb81ab0586 0x284146895d03f2)) (q (w 0x149c01187fb0366 0xd4c2bc800703e2 0x1fe469387fe805f 0xbc08485270fee) (w 0x1fec2bc81f10366 0x1f0a017c353000e 0x2862c3846711ea 0x125c0d987ff0fee))) (q (q (w 0x5ac0aa857903e2 0x3c60bd88051f52 0x4c434e86b71b89 0x325a084cf7f0d9e) (w 0xaec125869f0552 0x42428780f103f2 0xbc4028fa906a2 0x8c1a985790ff6)) (q (w 0x1ca2011c007051a 0x8c003808300ee 0xbe29087f88047 0xba078c52110b9) (w 0x28a017c57903e2 0x124a051c15502d6 0xa2c21b828b005e 0x42405183588213)))) (q (q (q (w 0x3dc7cb40a3805e 0x8c01780a317d2 0x1e1a987fb000e 0x13aa011c11715d5) (w 0x341437a402f926e 0x3de0b590028147 0x21c443a904b1cfd 0x1a084c06d10de)) (q (w 0x67678b8149a246 0x22c41098ad506a1 0x15bc21f848e8367 0x20020f8c6ed0d0e) (w 0xd6c7c5425192be 0x19340a4817b04a2 0xaa40d9819f0ffe 0x946161819d1556))) (q (q (w 0x1a1c0f883df1f15 0x8a40a482510d06 0x134c81c8c510366 0xb0c51f8aab000e) (w 0x133a0a4c19d0552 0x39fc0f8c50f1542 0x4240f88e8a84a3 0x5ec0cf87ff1006)) (q (w 0x2c2c7c541f18d82 0x3ef4437806710c2 0x1c0bd81df00da 0x21bc8258d8684a7) (w 0x89c3fb427d8d82 0x94458987ff1a72 0x1f1a13ec06d04fa 0x2aac0d9425384a6))))))) (q (q (q (q (q (q (w 0x2012148c19d0552 0xa440cf894f03e2 0x1a941618a3f000e 0x1a0a4c149033a) (w 0x1ffa0f8c805115a 0x42478b86a504a2 0x200c36082c302f6 0x9f2084c00703e2)) (q (w 0x5ac40382530aa6 0x1fbc35282a9167e 0x4246d8819f057a 0x5ec00381f11006) (w 0xaf2084c1490586 0x134c6a9813b0242 0x426084816f000e 0x4860038f992245))) (q (q (w 0x55426985db0ff9 0x7c600381490242 0x1472880a110b9 0x2afc28784d30cae) (w 0x7c4402806d0d9e 0x424161817b1556 0x1c090816b02aa 0x48682585828143)) (q (w 0x1fe2128c5271ab5 0x1bfc4c181e711aa 0xd4435282a90682 0x1b40618b03057a) (w 0x1c05081f1100a 0x4240a482c31556 0x2cfc154819c8143 0x28616180a102de)))) (q (q (q (w 0x2762003c06d000d 0x1dc3f740c39a96 0x284003847c80ef 0x31422180ac800f) (w 0x5ac106828712a6 0x3adc1a740a180fa 0x2b605d80c50886 0x299c4508ef71145)) (q (w 0xb747a48d391e3e 0x375c6e0854b10d6 0x1f444478f6f18e2 0x2ee08a80f71092) (w 0x3c7c4228cdd108d 0x20fc3de88391a72 0xff42a58e3b126e 0x13a46eb8d651b82))) (q (q (w 0x42600781152122 0xb7418986cf1e49 0x15cc7a485070fe6 0x37446eb8dc10a96) (w 0x5bc07b81090176 0x3c08a813f02aa 0x7fc3f740bb9f86 0x52608a84e88213)) (q (w 0x55407b854b2435 0x3de0a48115027e 0x3de07b811511c9 0x3f0c0a4c9371ac9) (w 0x3c07bc0f7022a 0x10f4344419d9f86 0x31543268dd91a52 0x1a6c6d241e78bd2))))) (q (q (q (q (w 0x3ee20f8c56d104e 0x177c2f083910356 0xe4462941ff8206 0xc4c7e582d104a7) (w 0x193408181ff18de 0xa461708aa284fb 0x2bea15ec94907f9 0x34c5fc42e3822e)) (q (w 0x34e1d884a91bc2 0x2d5a116c2890459 0x28447028327886a 0x419484c43418d22) (w 0xf5e202861a86a7 0x3a421efc2a716b9 0x1eda21bc5170a52 0x5643e9443982ba))) (q (q (w 0x11f673587fc8887 0x3c0ae807d0f6d 0x4ec6a98141021e 0x1c421c407d82aa) (w 0x3c0472b879b027e 0x1c6221815500fa 0x30fa03eca730fb9 0x26e20aec61513da)) (q (w 0x164c2878347203e 0x1fe221cc15508a6 0x8a44f8448f85aa 0x124e47b8955121e) (w 0x20041358f3b0fdd 0x6ac18989230696 0x1c44f48f1b1152 0x125e4028493100e)))) (q (q (q (w 0x1fbc1ef8c231e75 0x248a267c4d32146 0x3c6c45481ab0626 0x180c1ef88071846) (w 0x2d7418983e08a0f 0x141c3f7826b1fba 0x1ff415384cf1002 0x125e4028adf092e)) (q (w 0x2bac5818c8d1ee1 0x4bc07c80511e36 0x1fdc24382d50252 0x1fec091807117ee) (w 0x125c40187ef115a 0x127c4df4507900a 0x17405b8b970ff2 0x4bc09487f700aa))) (q (q (w 0x26403882c517ee 0x141c3fe88ad0fde 0x15640284971006 0x1eda24bc0b70fed) (w 0xac410945079806 0x27c479e81910b42 0x4642588aeb1e76 0x15449983df001e)) (q (w 0xa9c40288ad0ff6 0x34c7e7886080ab 0x12a46e884e7001e 0x121c2fa89668563) (w 0x243c2b5914887bf 0x30bc738895516ea 0x20f400289848a2f 0x370c5b6812a8adf)))))) (q (q (q (q (q (w 0x127c1ae876d1f5e 0x12e425f8d8b1a8e 0x25bc7d745db9df6 0x17ee2fd87ee8bff) (w 0x1962301c0070fa5 0xcdc06c46178ada 0x19660038f9281b3 0x2a3233ec6b52221)) (q (w 0x2405046b78962 0x1c5e16a8db48143 0x352394c6451a9d 0x45d42cb40d581ae) (w 0x8d611a881481af 0x411a2cbc64117bd 0x308c0ea474d9162 0xe7e1cf843283ab))) (q (q (w 0x1fba141c2830fdd 0x64c3f74285850a 0x6460c887ee8327 0x1fba13bc2770fdd) (w 0xa343f7428b8516 0x10ce2fb87ee851b 0x1fba2f6c5ed0fdd 0x17c43f745f78bf2)) (q (w 0x17ce2f987ee8be3 0x1fba147c28f0fdd 0x9e43f7427b84f6 0x22604487ee84f3) (w 0x1fba046c08d0fdd 0x20c3f7408f811e 0x1fe03f87ee8107 0x1fba039c0730fdd)))) (q (q (q (w 0x65c3f7407b80f6 0x7160e287ee832f 0x1fba0e3c1c70fdd 0x73c3f741c98392) (w 0x7360e687ee839f 0x1fba0cac1950fdd 0x21c3f7419b8336 0x7d60fa87ee810f)) (q (w 0x1fba0f9c1f30fdd 0x7ec3f741cb8396 0x7e60fc87ee83f7 0x1fba100c2010fdd) (w 0x77c0ec41fd83fa 0x75e0ef81d683b3 0x69a0edc1df03b5 0x77c04a41a783be))) (q (q (w 0x77e1508714812b 0x8022fcca990b81 0x7342f1476d851a 0x1f0e04783e88f37) (w 0x1fbe2fd808d17f9 0x80a404c1cb001d 0xcd41974135826a 0x20568668dce865f)) (q (w 0x17e2438c24b03ad 0x2e2c07548b78866 0xa8411d834081d7 0x1e9a166c2cd05a2) (w 0x237c3dc84a120e6 0xb321a0cee50732 0x1aac18d8e05060e 0x1ee64568804859b))))) (q (q (q (q (w 0x235609580130571 0xa3c0e685f103f9 0x239600e878e91bf 0x299a3c7c0830f1d) (w 0x243e08482d70326 0x4a4493c15114f5 0x24ce815880f0dee 0x177c2f381d70be1)) (q (w 0x177e6d2864d0d36 0x24c249eca7b0e05 0x9ec10949419c9e 0x17ec1f54943850a) (w 0x73455b494b811e 0xef40258752929f 0x14e2025c79b14ce 0x3d8c37843bd8c76))) (q (q (w 0x22b43d645398de6 0xd5e14583568ea7 0x254e3f580050fbd 0x256e26988f31d95) (w 0xb6c18986a306d5 0x7347b280f905ba 0x257618187f486d7 0x3da4b3c19b03f5)) (q (w 0x46c16e498380ee 0x37041d249d98396 0x4fa1d2c4a91aca 0x643ec49f58112) (w 0x110455c879493ef 0x3a7c2f5859f0cbe 0xdc5dd4441875e 0x2514095829f1fb6)))) (q (q (q (w 0x28cc03481831ec2 0x3fac6248c128cbf 0xd401c812a8f2b 0xad665b82b48073) (w 0x16841578d8d17f1 0x3b1c274800f1aca 0x31c41be83751846 0xcec0ed49458952)) (q (w 0x385c1578e9b05b2 0x2140478079001e 0xaf219dc117027a 0x76a15ec61719fe) (w 0x45c1d249f999ae 0x1a5461d86f4874b 0x6d453c8bd50c6e 0xecc0e785e493fb))) (q (q (w 0x283604190528bcb 0xfb4022841d017d 0xfdc2fd828f0402 0x1a94017441d8902) (w 0xb0c15d80e70262 0x35146b2402f8d66 0x167c0cd8a268903 0x138c666419b8bda)) (q (w 0x2ef2271c69d0752 0x284634e80070d96 0x139634e84e51999 0x28442a1841316a9) (w 0xff420a84e509da 0x104e42884e3095e 0x104c41a86cf1779 0x104e42880070d3a)))))))) (q (q (q (q (q (q (q (w 0xf8220acbbd000d 0x251415a43e1866a 0x152c0d58c88856b 0x139631c87750b3a) (w 0x12a40048e4501ed 0x150e2548dd081ef 0x150c2b9844b1cf1 0x260a2a1c61d2286)) (q (w 0x243a2b9c0090952 0x9dc0d48213055a 0x73410081090506 0x7344b441a98be6) (w 0x250a0e9c11703a6 0x16767d08201055a 0x1b3e4b88c592085 0x2b4a3bace170881))) (q (q (w 0x8ec81d4835870e 0x6d47f38cd2921f 0x25a60738ae6928b 0xb0a222c4451fdd) (w 0x28460738983832e 0x12a463883e30569 0x28962588936856b 0x11fa240c4a90901)) (q (w 0x7343c7447f807a 0xaac54c82be944f 0x92c0ed4a338ae2 0xabc08c8e9b05b2) (w 0xb664f9888c8497 0x27ce101907f0211 0xb7416d83810401 0xb740e282128703)))) (q (q (q (w 0x28fe3d98955055a 0x392a540c2850405 0x17c41004a859532 0x26c0504a8d839a) (w 0x172e15785ca8143 0x1b1a54fc0171201 0x172a201c60f0806 0x4cc007410f821e)) (q (w 0x7d603b808303ea 0x98c6348d7b1dcd 0x7342f68c7c8b97 0x2a8e1c081089543) (w 0x293a18ec31d1061 0x1b8446c88ff20a2 0x20c6355859b1516 0x88a496c43d1259))) (q (q (w 0x28dc7af41f383e6 0x108416d81cb039a 0x3bdc312822d0e32 0x45c146835114ce) (w 0x275c76f81f68843 0x18744378a4f9ebe 0x11ba55ac9290a1e 0x11be19a82a71732)) (q (w 0x275a55cd1850b41 0x1ffc55ec1830a42 0x257c51e8c06958f 0x34da364c59b0d92) (w 0x1ce251ec56b095e 0x29ec17c86fd102a 0xa6c4808ed7030e 0x64445841878b36))))) (q (q (q (q (w 0xf4310911a902b 0xff42b58f0b18f6 0x19e40068009126e 0xcd44ec400d8cf6) (w 0x84c0c882028cf3 0xff201fc1c7007e 0x2b94344467ba07a 0x64415d49d98ca6)) (q (w 0x15b43768c7b0d3e 0x20541614ac98ca6 0x11147ae4ad586a2 0x20c3c7800f14e2) (w 0x7cc210444580ee 0x7ce08b81c5136a 0x7e434f916514cd 0x11140f982db1fca))) (q (q (w 0xa340558117078a 0x23c5c6819c83e7 0x1874527419d8952 0x12d455e8521112e) (w 0x71c23f81f88843 0x1a7c154800f192e 0xb0416182bb01da 0x724468447f851a)) (q (w 0x2df45f8478f8be2 0x143c5368fae91a3 0x478c2d74a4f91b6 0x28060da8a0095cf) (w 0x295e2588f6b14ad 0x2c0a575c5651695 0x9340544aef9f2a 0x38b47688dd30876)))) (q (q (q (w 0x210a054c565076a 0x1a4c5b6424d8032 0x114400c88388877 0x114400c883a95f3) (w 0x2df40674afb909a 0x3a1452b8ae6819f 0x22d457286b51cf6 0x159c5108ef9089e)) (q (w 0x113e47b84d11216 0x9fe494896104fd 0x2a6452bd1e51ba9 0x10ec7d74ae58866) (w 0x349c49f443b8972 0x18740148198927f 0x1884142868a9617 0x2a642e24b0d8866))) (q (q (w 0x3afc7114b0f8866 0x37bc0074b118ace 0x28f44f947ab8f56 0x38c460c83790a8e) (w 0x252c04783b1126e 0xde67dd84870bf6 0x1c1c1ea880d0681 0x166c1cc877719d6)) (q (w 0x30f44e48e028683 0x6c04945478c9a 0x41c46f683fc8e0f 0x27260b88a5a8eef) (w 0x196c109828306a1 0x28f637886f30d7a 0xff424880a10e99 0x39ec4de8ded0e76)))))) (q (q (q (q (q (w 0x5c477140a18ace 0x6841c28b328923 0x39ec3bb41a18c5a 0x2f4455586ec870b) (w 0x15745888ebf088e 0x2c42316c5670952 0x12a42ae86f3088e 0x371c683474d8ace)) (q (w 0xff23bbcbd10996 0x26f66f68e7b1b7e 0x18dc07c88c31e5d 0x2e7c50082d10722) (w 0x24a52dc567036a 0xfc0fd4093838e 0x30f45288da6807f 0x193469885f1051a))) (q (q (w 0x179c0248f2e9673 0x1a6c32688c30bbe 0x1a1a2efc5671b4a 0xff424185e78c4e) (w 0x3cba2efc5df076a 0x684007811b0526 0x3aec313868b1c3e 0x29dc35b869d0d3e)) (q (w 0x36ac1fe84830ace 0x1f3a0d0c781066a 0x35aa241d06b1b0a 0x229434b84a113ce) (w 0x27c40c88a668d17 0xff235bc28d06a2 0x14cc73744118822 0x2a5c3cc85950b22)))) (q (q (q (w 0xebc34f8ae88b23 0xcd41b08a770de6 0x7740fd47818ace 0x31ec8628229001a) (w 0x38646c18a0f0ace 0x121c14686890caa 0x300c3de400d8bf6 0x112c2bb42298fb2)) (q (w 0x31842ca83dd139a 0x1dc041800e87bb 0xe040c988088aef 0x16560c889f08703) (w 0x20223ccc0e11605 0x1e645818f1b01ce 0x22960cb82be9013 0x27360e5807303f1))) (q (q (w 0x3c6a507c7031711 0x201208dc1cb0236 0x18c42d74a978606 0x45c40445af8b2a) (w 0x16be35a85ae9013 0x415a574d18b07e9 0x2a642fe4b3f8432 0x19c25a5c1f90402)) (q (w 0x143c51d843512c2 0x117469c858709e2 0x25860b0846500da 0x200c5aac8050daa) (w 0x2d6e65686ec96af 0x2d5c401851f1c39 0x1ff43fa87f90fee 0x283e5d68a0e96af))))) (q (q (q (q (w 0x186630c89330e3d 0x1a746f58d0509cd 0x1a9a499c6f10de6 0x15ac2578a531572) (w 0x1ad47388a0b07fa 0xd8c5d886c89573 0x21fc42f887d08ba 0x1b048c283011572)) (q (w 0x2d5c591806d0cce 0x282c1fe46c982c2 0x2dbe7388dbf16af 0x1f625b8c2ff1d69) (w 0x41e25bbc16700e2 0x1b243fc44f389e6 0x23da364c7fd0fea 0x2012573c6b515ce))) (q (q (w 0x1f5445a4b7d95be 0x264c42c8e4d11b6 0x1f5618786c90602 0x3bea105c20b0649) (w 0xc966a383bd0d8a 0x303c54c81312155 0x28845738f4f088e 0x159c40288091c9a)) (q (w 0x18dc52787d88263 0x393451085af084e 0x291c33848098fd6 0x1b34287860702b2) (w 0x288446d84270c6e 0x2072366c6b51c9a 0x211c3188895166e 0x29b429a46cd8d9a)))) (q (q (q (w 0x14d651088db0c6e 0x4c440486cd100a 0x16bc29a88448263 0x2df44008131113e) (w 0x4c618487d50d92 0x14b481583251f5d 0x1fdc09887f48a6b 0x464c46d41318ff2)) (q (w 0x39c431282448b5f 0x84c174896a848b 0x1d1c122865507fa 0x91647b8a211ce2) (w 0x1b240988655900a 0x4c63fc881b0612 0x1fd2364c23b1ea5 0x93c7f241318262))) (q (q (w 0x468c76283350cc2 0x1b3609888050fe6 0x12fc67a8d471f01 0x1484349849f093a) (w 0xa6c3fe8803137e 0x4c436687f7000e 0xc3c00346cd9002 0x1b3609886cd0fab)) (q (w 0x201485a815b1a91 0x1fcc3fe88098fa6 0x1ff240ec6cd0262 0x20743e9896b9f8e) (w 0xa0c178481d8d9a 0x8ac0e285fd0406 0x2adc3188119032e 0x8ae1538b0707c2))))))) (q (q (q (q (q (q (w 0x200c28f85db1e55 0x20043e987fd0fee 0x2042178c81d0d9a 0x349c42045db865e) (w 0xcbc1a888471b6e 0x4c4178828d0bb6 0x17f6197883e8bb7 0x17f42ed832f1071)) (q (w 0x1ffa2edc2f10262 0x20148c28521030e 0x17f61a8831312de 0x5542fe91d117d9) (w 0x143c0c345fd86b2 0x223455a8ef7110e 0x5ac4b785fd1112 0xd441ac83131162))) (q (q (w 0xbc414680070bb6 0x1f5409845db8262 0x2dbc40245db8bb6 0x1f6431887e48bfb) (w 0xcd458688408d9b 0x152c22989331162 0x1b340ad8c671222 0x1042366c30f2016)) (q (w 0x1ffc0bd84270866 0xc3480589011066 0x1b3428f8dbf051a 0x4c417885db0bfa) (w 0x10cc54c84108fab 0x36fc14687e51592 0x1b343ea900b1f8e 0x4c417885db0bfa)))) (q (q (q (w 0x1faa178c7fd0fee 0x23dc402441193ee 0x17f636a832b0bb7 0xc9421d46cd861e) (w 0x1942968157024e 0x8aa093c8450f7a 0x49c3ec422ba0e2 0x27242fe822b1086)) (q (w 0x2012093c3850d9a 0x175c797422b88a2 0x2c546ac86ed023a 0xb0c34f86a50556) (w 0x2a642b382bb159e 0x1fa43f390310fca 0x49c115830f058a 0xc9609882f1070a))) (q (q (w 0x14d480281bb0a91 0x102418882fd14c6 0x10ee29684bf1406 0x46ec21d81570f95) (w 0x8ac4e48325175e 0x4c41788567024e 0x120c42341278fee 0x49c12287ac864b)) (q (w 0x1c1c0fc443b85e2 0xd4456a8b1520ee 0x1c60f81911392 0x31ec21d8131051a) (w 0x4c41788567024e 0x18dc37a41278ff2 0x9dc7ab89cf0263 0xbc61a782590506))))) (q (q (q (q (w 0x10ee54f891b16cd 0x144c29186c513c9 0x1fe4093881a8baf 0x1b36557800e824f) (w 0x4a2383c30d1749 0x39c477c47d5a0fa 0xde62b38d9d06f2 0x308a324c7a70c91)) (q (w 0xa9c2ca87b316ba 0x39f440ec7f30f4f 0x319c2158a469237 0xbaa488c1671222) (w 0x65c00742eb94a6 0x279608a811113e6 0x28ea4fbc1911501 0x161c2158a219b16))) (q (q (w 0x1b42908d0d148f 0x1ff47cb81551796 0x293e73e81270daa 0x293c529cfc70fa5) (w 0x200a527c7fd1236 0x3e5a540c8051572 0x224c3f48a99005e 0x10ac6c58c36805f)) (q (w 0x160c2c3830705ca 0x279409f815519f6 0x1f4c28f82c5011e 0x147c488802f0bf6) (w 0x13b451284e8805f 0x244604789e51422 0x239c39f87630c91 0x24443f3859b1782)))) (q (q (q (w 0x161c183854b0856 0xbdc03683c50b06 0x200c2fd86d50a3e 0x279409f4649858a) (w 0x19240aa847d011e 0xbc16288030bf6 0x19240b389028c93 0x1ff4540851f005e)) (q (w 0x246c73e8127149e 0x320a017c81b0fea 0x113e093844f0f4e 0x19da324caef1d09) (w 0x1d8e7f18eed0ef2 0x181c2e2835b097d 0x199c2278b228ef3 0x3fc2473ce7d005e))) (q (q (w 0x38cc17e831113da 0x14b425f868f093a 0x239c3fa490394c6 0x200c1bc87d291cf) (w 0x12645e94379824e 0x36742db8155178a 0x159c47383791006 0xbe40d802f024e)) (q (w 0xde64468fc7108d 0x27ca017c02f0ff1 0x802026c109009a 0x45343778277049e) (w 0x24da377c6b51b6e 0xfac1bf84e3135a 0x160c229854b07da 0x17dc377904b0b0e)))))) (q (q (q (w 0xfb60178127011e 0x3e9c14590270159 0x5545898eff0282 0x23c377841507da) (w 0x1fec093802f0bee 0x3fc471940ad80da 0xbe4185849d0a96 0xfb65e589bf0df2)) (q (w 0x55409f80f91e85 0xbc093808f07da 0xff428785d887db 0x33d483888b1030e) (w 0x2f6c2cd86b51aba 0xfb42098887082a 0x200c1a187f30536 0x49c017808f015a))) (q (q (w 0x2b603687fb1002 0x2b403683850ff5 0x41c45ab40ad805e 0x33d40c343ed9c5e) (w 0xa6c3f285210b36 0x1ff40568a52830f 0x4a466244138fe6 0x2a1c34e8af101f2)) (w 0x320c2b385b702aa 0x2b4209806d0ff6 0xad824e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980287575),(3,12953264180),(6,5172611204040121919547271514865704),(10,2292162378722356362563332591394822),(12,139103321989303),(15,7674732831760427630725),(17,968374536943902772),(18,116561655931021),(19,98417364869254),(20,127008962437172),(22,1013416031312281672),(23,1148544363045322792),(25,30831297996714905113403396),(28,4764934151),(29,21460573363691889757585447),(31,70124560519167615516966952),(34,13825794191),(35,126457260597391),(37,38552297673994586739378987887391768616),(38,70126183936238790938525736),(39,16913006645),(42,824226905892225049),(54,712789),(56,100609676443681),(57,79723788034088),(58,932355636938809479),(59,84121834545192),(61,110510113611816),(62,7379382232158222712856),(63,79723788017704),(64,923348437818286213),(65,84121834528808),(67,110510113595432),(68,84122371432488),(69,70126220901798828529885329),(70,110510650499112),(71,110511187370024),(72,1139534415212847159),(73,495228912380657396922425835560),(74,7379346223155702169641),(76,8412152194057900466201),(80,631421964108130008129930272921),(81,631424986385772037510161481862),(82,539804728798110070748749037703),(83,38084963779533401053650969),(84,72846562322415716933427353),(85,9372085506265330876488),(86,631421964071177955037694828584),(87,648580475258576928),(91,132506520821961),(93,532378599941109787018038116406),(94,62871743399174749788635270),(97,9408875411621320851508),(99,8993669139),(103,1148557008704381143),(104,8191291231262276173935),(105,9335052418626105188551),(106,1017933926738600083),(107,1139534415212847249),(108,140203907358895),(110,76472897032376939128995893),(111,574473094933189306742979231876),(112,84122639949876),(114,117107988783156),(115,84122639835188),(117,314473646348316744244521140240),(118,117107988668468),(119,684629066775560245),(120,954873078675644488),(121,1139534415212847257),(122,954845044417790005),(123,7933059324530891366535),(130,15033565217),(131,869295340913229876),(132,1044926384022028328),(135,1148524020133732499),(137,968374535937269895),(141,968374534258720808),(144,1135023660840239136),(147,1148544363045388328),(152,1148555358832672879),(153,90170222338100),(154,70124191530241297738801192),(156,7933005263191407755399),(162,4685936913317500477465),(164,7933059328926723227780),(165,69827377766487),(166,77077876437505318000713878),(174,563017030543646797),(180,4686035998007196393489),(187,124801348304932),(191,463926289976598566),(194,140202833830078),(195,564546600895744936343597654040),(200,95118829191208),(201,95118829854760),(202,125905692565544),(203,90718635196456),(204,596759038729724023150413791284),(205,1040457422299242536),(206,7933059328929608966184),(207,125905692565556),(208,42374030995879101583010048414406017065),(209,125905155432500),(210,76473081517822177854128181),(211,1026915284114505769),(212,571997214338024133840117080104),(214,17531453724441157293981700),(217,1148555356886483116),(220,571987392802971655),(223,70126220505415531740192793),(225,1031430429822074932),(226,100617059360808),(227,96218475716648),(228,127005338427432),(229,100616522227752),(230,127005875298344),(231,127004801294376),(232,33853944789815585354924076),(233,8523364146486898270248),(234,1040449723704688772),(235,819750800901324841),(236,1035927981531652137),(237,1035923583015108649),(239,1416249785051858071799064684793700401908359192),(242,9408879932815282159817),(243,77077913371533560258298049),(248,9408924972660920344783),(249,345768926515670411449171898812971581571112),(250,1049422835011190824),(251,1139543212245418021),(252,792724804889280552),(253,1044931881714614312),(254,8560081975006121230376),(255,71939646596776401702412313),(256,1044931881714384936),(257,1044931881580167208),(259,9335097462319430082761),(261,38083524784860919811653676),(264,138551887462453),(269,279807697290302658488111005712),(273,9372031484513433788581),(275,125908377215129),(276,6715299469142098518048),(277,123708011151415),(278,8892393599154546573452),(282,69825900978223),(284,30239925592079),(286,314470925711986937148620578848),(288,38387453335714109019439118),(290,1148557009375469783),(291,1139466236766625833),(293,8486470648441458442281),(294,9335088452919339302966),(296,88519075438686),(297,9408924972660919164967),(298,131957436235919),(299,486444290798026805),(307,62129789476909),(311,4685981937217938071569),(314,1480759518735630159382039777918980),(315,106114751782952),(316,97318524297256),(317,132503030849576),(318,631422266376505425373113540633),(319,76473450412170704702840886),(321,106114751766568),(322,132503030833192),(325,106114751537192),(326,132504104607784),(327,132503030603816),(328,8523726907),(329,896320791733747847),(330,139103322095820),(331,9372026958920956649616),(338,51131653275696),(339,12282388532),(340,12550823988),(341,12013690932),(344,76472749413385050012778568),(345,837769598262722613),(346,968391031363395636),(349,11946721332),(350,77077581330132536032542856),(351,97867541938228),(352,117108995416116),(353,11007066164),(355,4058747614811174461495),(358,38388006963242141405863958),(361,1013428127752904905),(362,123709488275657),(364,123153624596567),(369,9408807852128613900340),(370,68726725288021),(371,1126024165750628404),(373,631425892932562806338800320564),(374,9408924972660920164535),(375,1040449723704950919),(376,5172564152646299946740540894683176),(395,1148555908790018246),(398,572025879065534511),(402,76170628539817710007533593),(403,33854018585813373099032620),(404,4648867771589467684908),(405,106115690905654),(406,4648863265240792809516),(407,1148550411567243447),(409,1026930674592653397),(413,9408807862024956747924),(414,77077839584536922911359158),(416,2555893128923655251886275522117657),(425,4686031508153813434415),(427,869299192425750568),(432,9408852905718818807991),(437,8523219990610918957096),(438,55531041890309),(444,9298167919530025328665),(448,574459492967980442753128529960),(449,139104395952315),(450,77077876473539614255620249),(452,8560302678328783478967),(463,572025879065714767),(464,463918594066161671),(466,69521167687169557197676697),(467,138851988951687378464763212895256414945320),(469,130300651741281),(470,4685936913316292403225),(476,959377231817392261),(478,508966138433626185),(480,10134233113),(481,117659958190103),(483,1085497268072390852),(484,47832917008403),(488,6612318096553315727870111797805062),(491,37480722248666069948809260),(492,35738288988177),(493,584376917737195185381775278217),(494,42208100630148424231462375054489813152),(495,9335137999664482885833),(496,9408807857626910064692),(497,8449577176790337634356),(499,70126220870269782511984775),(502,77078356133924276696441025),(506,224306412503116),(508,224858517020718),(513,4612235519709502054470),(519,4169419074803425943564),(520,8301904111468586385432),(522,1135030264352940128),(523,62128917282833),(526,8892253991962265321512),(528,5152358509833448030735015505993769),(529,905329638242435217),(530,8560329705974398378119),(532,3726625152293264719880),(537,132506789388328),(539,38388006891179600975142974),(540,557140117747445742427292835873),(541,4169401049958079438853),(544,76775645023141755612635282),(545,10201079841),(546,69521167628613413709619240),(551,5172640919135090053105432796758056),(552,139103321989175),(558,436895898267099168),(561,8523364146484884848772),(567,1148550409084133428),(568,33853465129440271045066768),(569,105785695184723516353790014),(571,31131795408129440671145988),(573,1013416029835567129),(574,123155503390753),(575,626470505592093525036348375080),(576,8486470664937689759878),(577,76170628539850149023260697),(578,9335137992515239993397),(583,123709488177236),(584,1013416031782543505),(585,9408979012007084089396),(586,1080987069898621072),(587,132506520821832),(589,76775645027646455489609894),(593,51682885181459),(594,119990389043708725337047044),(595,15052948535398095282194),(597,572024226576769071),(601,1017935026518900883),(608,8302003219252859297939),(609,1135030266232520913),(610,8892375595753301155976),(614,138003005079700),(615,8523364136585521430553),(616,9408979012007419896009),(618,3800421132488084480022),(619,1044961022799651021),(620,132505782591689),(621,2535568621801959056138523656634372),(622,572019281391788079),(623,2292164853695851285129792976248857),(626,7932924192898811830375),(633,53882311630898),(634,14942191480071398768646),(638,27203930345656096844718084),(640,9408924972111030395086),(641,14832582811),(642,9371954913972309246102),(643,79167588925465),(644,1148557006153900205),(645,1139548160517644493),(646,35738289020960),(648,1031441424602669108),(650,508967238280945737),(651,1148557009375387831),(666,37783101291035315830972441),(668,1148544913472209068),(670,38386088290167302222250009),(673,42208120912557121041162610792547754119),(674,8707908163813706997813),(675,9408970013605063614672),(676,33853944789819433645621292),(680,15053106176229332672544),(684,8892402627247810994377),(686,122060220833990),(687,1135030266232520901),(695,139102583701558),(696,1026937826451808308),(697,7933059324528877953064),(698,55531042119757),(699,84122438541352),(709,1013428127551528985),(712,1148541614333436064),(714,100616924201000),(715,38388006967750691788636218),(718,596757224566015142690160705576),(722,37936372719621),(723,4501496501875354517541),(727,140204713058529),(729,6778552365),(730,139104395993301),(731,1148541614467653792),(733,69521536631058227958800521),(737,8707894651363544899636),(741,14905261975772955222054),(747,309519165776215361479648952364),(749,1148541614467563644),(750,35738289045529),(751,347128062080515735300681835467559419625645),(754,8781695141206379520040),(755,8892402614602286104749),(758,128108608659496),(760,132506789404712),(761,128108608430120),(763,128108474212392),(764,8560320698773867495464),(765,132506789158952),(766,9408852905718482698294),(767,27808430148949908912529461),(768,117110270533684),(769,12952436760),(770,70126220915305778919956615),(777,100065759912069),(779,1148544913002586313),(780,247613700224215227730629959684),(781,37480722248663321169739820),(789,76473450461726246140805320),(790,77077507516134644235436084),(791,4685968447310448222249),(792,125906362728488),(794,16980295893),(803,34155475169369098644021280),(804,9408852905717811847220),(805,38085258954455229361668140),(810,1148550411231879292),(811,139103255052384),(812,77077913330981361664032792),(815,30528070413127668145135641),(822,563012082607079492),(828,9408807857626910089256),(829,1148548761293275340),(830,1148557008570138817),(831,4685968437415044980791),(832,628946386445513125418786996417),(837,2089320948200522316165638569402393),(854,68726725271643),(857,10268860468),(859,1085473625349718056),(860,1044962122311278799),(863,1017933926738911410),(865,106115624075313),(868,33549831559837081724575750),(870,968382781804560516),(871,7932775561465785278526),(875,10133643272),(877,1148550411634647206),(883,14294900801),(884,117661972496408),(887,5172640919135163862607421078831144),(891,213856219611140),(892,53332622876704),(893,216055242866692),(894,218254266122244),(895,12953444519),(896,213858904293420),(897,222652312633348),(898,3318039),(899,37783064348007572443684917),(900,9335137994716479037604),(901,21761550277852453192908804),(902,2400521),(903,3350793),(904,68726255394893),(906,1416249785051858071799064795492179242675150872),(907,626470506219336878835113705648),(908,16980476083),(909,3350807),(912,3219749),(913,3252517),(915,3350821),(916,572013784303329327),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,1040453574142926980),(926,222105241501740),(927,224854020571180),(930,69825297080375),(931,139104395993293),(932,1085494519158923462),(934,77077507516134644235436222),(935,772461571086615318675224158595885870416136884858881622020),(936,130300651741269),(937,712757),(939,84023517546405530666336262),(940,3252549),(941,3318085),(943,3187015),(945,309519165960628739777614954540),(946,3318087),(948,222657145061452),(949,14757823148216879308818),(950,8892375584755567099944),(951,13429788191944442880044),(952,224307217989731),(953,216060880781411),(954,76775645023141755612635289),(955,8301994215352474583092),(956,8560320664683168890965),(957,3318097),(959,2555863417153749640113457493278761),(960,631421963886724038301406732471),(963,3318111),(964,1139543211574468808),(966,9335137994714801275044),(967,1085494518957334568),(968,454910296507981865),(969,59380406329385),(970,16783207357379011348564428296804253702),(972,100615582801972),(973,8560329705973257527336),(975,6328005190341552690588798599800251839134675065161369608568836),(976,67103315764159089451073609),(977,3800421132488487018521),(978,1148550411634589886),(979,1148536114760810536),(980,252566972018359216770139103300),(981,72846230253995293899169938),(982,2064437),(983,572019281995890735),(984,216195324652363781),(985,1148518522240204950),(988,1015895),(989,69277621674030),(993,8560194582591139160104),(1002,1787959292192882713),(1003,864774699727888408),(1015,8892235975917911023656),(1016,125906028175412),(1028,77076142267887364789248085),(1029,9408303396187145691161),(1030,56630687965263),(1031,1751930493294796804),(1032,954863183070994486),(1033,2576138397605417973879515526840364),(1034,9408708777334387671080),(1035,9663881238),(1036,139103656788055),(1037,1753173),(1038,1148536106103767080),(1039,139652204838999),(1040,279803466603453438483109584944),(1041,549710364953505967435875033096),(1042,572019281593229374),(1043,9408884439714182652111),(1044,21103522810235329082764641979280179204),(1045,16979255380),(1046,4685909884021946712089),(1047,17593863954439),(1048,314474552710833739215743172652),(1049,247615816287225004888133304360),(1050,8449577176787116400692),(1080,860287595594170409),(1106,801722106458308648),(1107,140202699579596),(1108,104465886789684),(1109,69827377741886),(1110,2072663),(1111,563009333223923780),(1112,140200686117036),(1113,69825297276990),(1114,1148557007630516431),(1115,8892362092100639424552),(1116,463922444504735766),(1117,21103522817663573781386730943262277636),(1118,1071984270166614182),(1119,47832447057945),(1120,572024230469492798),(1121,140203706269907),(1122,959350843269857414),(1123,572017629976780822),(1124,454914145603985449),(1125,117108257235078),(1126,34088551882774),(1127,1144020420439441581),(1128,1148557008704299221),(1129,1139534415145738326),(1130,238718269719232517),(1131,2662693),(1132,60480052568134),(1133,17114833116),(1134,572025877320769606),(1135,72846303851792363083071528),(1136,3542202753600629358668),(1137,572019282331172911),(1138,7932924201697455186054),(1140,1139531658782482505),(1141,689133215487361088),(1142,46196027622608640038666204618059489286),(1143,64987179143083960426365063),(1144,1148555360108077246),(1145,1139537709519003701),(1146,454914145604149284),(1147,1148557008301646014),(1148,495452590437032015),(1149,1040457422434017446),(1150,8523364151435908800644),(1151,69827377872990),(1152,3691421732),(1153,8191322711373986455637),(1154,97926681115946059326627910),(1155,1148550411634647175),(1156,6510256196),(1157,9335065932723656401095),(1158,69827377872958),(1159,33551454891329966674599942),(1161,1031430430359216180),(1162,37783101264014815430705177),(1163,3172948079714691497988),(1164,138550679355445),(1166,1044961021926613044),(1167,8892375605649576943782),(1168,6752310054179102392352),(1169,572019281995743270),(1170,76473781971622239651889184),(1171,5704523795),(1172,139104396026076),(1173,1135030815585591497),(1174,1085497266461532336),(1175,10773348928148857987076),(1176,3320765255823988736044),(1177,9408875427566387265726),(1178,14295392308),(1179,968384434159108228),(1180,100617260548159),(1181,120960709206164),(1182,1824008432324231172),(1183,3394583758416736854056),(1184,2576168111188822955005774448246828),(1185,132503634845736),(1186,64984448741187540274831401),(1187,88861619117782906542817286),(1188,1044947826982305928),(1189,8892267502764704342056),(1190,69827377741871),(1191,9408879915220948369448),(1192,571992890495336480),(1193,684615318920396824),(1194,140200551833772),(1195,9297843613625530097688),(1196,3394583758416938008601),(1197,1139494275454263349),(1198,12885925941),(1199,56631627382820),(1200,76469207179091960018837569),(1201,4685765758937326682129),(1202,8523595835),(1203,8560320671284064198696),(1204,1031422181471461428),(1205,123151007014937),(1206,8449577165794013380660),(1207,34088551882759),(1208,572019281996005438),(1209,2089338270595290063989420543066116),(1210,53332421566486),(1211,981901830849675412),(1212,122060220711091),(1213,116560447070262),(1214,563012082607030340),(1215,118207768879236),(1216,100615582834820),(1217,81372786360360),(1218,117661972742198),(1219,70126220933327874010824743),(1220,2576106206026424949663344349339692),(1221,4612122914325856264217),(1222,571992890495352870),(1223,14905541204448282861600),(1224,2287643987311497232388),(1225,117661972824128),(1226,38387195238940657437827113),(1227,140204713033950),(1228,900803498021822473),(1229,563005483926495240),(1230,2140029502323630850052),(1231,76171182117838041390874820),(1232,508963389318750249),(1233,88859811120687052333850660),(1234,4706091023448653364388929567383605),(1235,9335097462319832735945),(1236,34088551882790),(1237,50583239729157),(1239,486444291267928132),(1240,9408857406568660320428),(1241,454892702644117542),(1242,869295345074798742),(1243,1148557008704381135),(1244,69827377856604),(1245,571992890495377446),(1246,77077507516134643362963609),(1247,6510256210),(1248,8412616123095850721344),(1249,8855464076159572877366),(1250,508960090381426720),(1251,20771662165439751099645084773223088172),(1252,140202833617041),(1253,508942496181854240),(1254,6752301054681798467624),(1255,140204578291884),(1256,83015275585544),(1257,12885696545),(1258,454914145604223049),(1259,50583239565348),(1260,9408924972659846537392),(1261,508967237811183693),(1262,1148544913673674942),(1263,8855464086055177527368),(1264,3579060193706555678737),(1265,328801260268757017),(1267,29140413915141),(1268,10133700633),(1269,8412616117598292582454),(1270,68727664648261),(1271,572013783632502857),(1272,12282265652),(1273,70126183859667699789512744),(1274,720660063086321704),(1275,8892375573758436868136),(1276,569519521387268814209994252329),(1277,4169401049959085973529),(1278,77078245372325211486478377),(1279,508960089106333764),(1280,495452588020785193),(1281,68726725247061),(1282,968391027806224436),(1283,574474001627545014367587459225),(1284,454910296977907782),(1285,17114833101),(1286,959350843336859688),(1287,2292073236158125441925010654543876),(1288,84121565429800),(1289,53332622934041),(1290,34155733477830425617817632),(1291,122602056810528),(1292,328793011515498503),(1293,1139543212379906212),(1294,140204713033918),(1295,8781695141208057897161),(1296,4649007395824112091212),(1297,30240126844950),(1299,69823399006939383589814312),(1300,391851654649405462),(1301,563017031214735452),(1302,572017630178107414),(1303,118211594076255),(1304,109953914503193),(1305,7859213776699468972072),(1306,1126024165952250003),(1307,69521167687169556727668870),(1308,122060220833942),(1309,4649007398023202455628),(1310,9408879931164538159144),(1311,1148518521837371432),(1312,125352715100269),(1313,131956697178221),(1314,131947905556553),(1315,311990209856337236487303692320),(1316,120960574455877),(1317,118211795779732),(1318,8449626711987856973876),(1320,1085498367650930864),(1321,83569393967159),(1322,328789163828887577),(1323,1139543212447015076),(1324,954846694020915332),(1325,77077323003596328080433193),(1326,139100100599860),(1327,508946894765105169),(1328,9335065929424986906758),(1329,8389304402),(1330,139650863194285),(1331,106115691372716),(1332,139652339761278),(1333,1040455223410835663),(1334,495452588758982663),(1335,1040455223679312073),(1336,118210789040275),(1337,55531042054180),(1338,508966136890007593),(1339,9408965501208202059959),(1340,495452588557656105),(1341,6174711827),(1342,60480052568102),(1343,2761029),(1345,109413689344135),(1346,1031424929914322984),(1347,631425591586632689060843077844),(1348,1144046262788087982),(1349,38387490413869084560539692),(1350,8892371075659052679208),(1351,1085493418036633776),(1352,968384433085481113),(1353,91819959591047),(1354,626466878298031200566765748248),(1355,16911966261),(1356,125905154768936),(1357,1085491219684565152),(1358,589329282504212405109125357576),(1359,37936842579973),(1360,1040457421293019176),(1361,8560113500202573299752),(1362,87971199107205),(1363,1035942826683719814),(1364,4685968447311387877414),(1365,16845537332),(1366,132504104657056),(1368,4685972942113311342617),(1369,131400163344478),(1373,69826370822199),(1374,454916894383054889),(1375,139105000104165),(1376,8855473099851636269140),(1377,463918595878494230),(1378,1044962122310688903),(1379,1026874047059107881),(1381,122604070346814),(1382,572025879736934494),(1383,15235055668),(1384,124805576818740),(1385,968391031027605556),(1386,9408708769086909612072),(1387,549710364954037452123342520454),(1388,53330676531248),(1389,1148541614467629206),(1390,1085494519158849702),(1391,2072790),(1392,3320765255824458498092),(1393,508966136420106257),(1394,1139543212244238376),(1396,34155475169369098644045873),(1397,1085491220020125903),(1398,1148541614467752086),(1400,1148541614467727510),(1401,869295345343234198),(1402,572019282331623472),(1403,105007051874326),(1404,1139534414206214216),(1405,1139534415010627648),(1406,56631627399206),(1407,16980476027),(1408,139104060407931),(1409,12282134580),(1410,120960574332980),(1411,1148524020133707828),(1412,1148550412104114353),(1413,76473450493252543580897332),(1414,1085493418237730856),(1415,8892393618947298459688),(1416,77077507516134644034158792),(1417,9664471073),(1419,21442154643463),(1420,8855337958878606925848),(1421,1139534415078768788),(1422,1139466237639368772),(1423,1148544911525994671),(1424,9408979012556504358964),(1425,2064449),(1426,138550679445558),(1427,1148550411030347948),(1428,138553900974145),(1429,140204511576127),(1430,1148539959025000470),(1431,30226466255621554296102916),(1432,132504104575136),(1433,1130533264211607716),(1434,572025879736918108),(1435,9298185943824139460677),(1436,9408924972110761697320),(1437,34155881069802362142638084),(1438,117660630098006),(1439,7583957037),(1440,572025880340996204),(1441,4169401060405856100425),(1442,2361467000100808409132),(1443,1085494519158644788),(1444,123708011634812),(1445,594280739471100727415955423272),(1446,1148550411231920335),(1447,67625804152854),(1448,69273460842542),(1449,508929300297359377),(1450,77073596301922979767984193),(1451,140204712870094),(1452,4169401060404647960601),(1453,9408911456359983251508),(1454,11946467380),(1455,76171182117838041390915780),(1456,38387933104204405648506956),(1457,563009333827960868),(1458,3136320334185749331972),(1459,508960089106317320),(1460,508960090381459488),(1461,572025879736737840),(1462,56631425687559),(1464,17115128945972698464917962596919992324),(1465,4612091385279905480750),(1466,140204712902846),(1467,5608247083309310836769),(1468,106115355779217),(1469,1787959290313760772),(1471,1085491220019945617),(1472,9298167939327208341652),(1473,69825498669118),(1474,1837530776884428881),(1475,14646994047940528488452),(1477,69827176046639),(1478,959382182840967301),(1479,138003139313814),(1480,567488741649006636),(1481,64986477986650878703566902),(1482,495452590638030889),(1483,3173083187703512612868),(1484,1148524020133584948),(1485,69827377897573),(1486,122604070322238),(1487,9408839333338694475817),(1488,572019281391910959),(1489,37480722248671019093557292),(1491,6174761045),(1492,30238717452307),(1494,34088551653395),(1495,68726255427657),(1496,53332421550148),(1497,12952526881),(1498,69825498669088),(1499,572010485097603104),(1500,123705863905296),(1502,138553498271797),(1505,105559626096665),(1506,14831755346),(1508,563003284903239712),(1509,508960089911697440),(1510,13221855373),(1511,9408924972110828986569),(1512,117107988676660),(1518,1085494519158989007),(1520,4169459609948582846505),(1521,69822679752751),(1522,3726625152843020312601),(1523,55531847458841),(1525,572010483352526873),(1526,53332018855968),(1527,30239321432071),(1530,328785314934104086),(1531,40134926139417),(1532,981902929958609095),(1533,2576143337577404545406726624821264),(1535,9408979020804318355649),(1536,33853243727977340482420752),(1537,22542136057873),(1538,30226134187202777844858884),(1540,4169428067157797052452),(1541,62129655373895),(1542,360328107062009881),(1544,33852284393686771224117264),(1546,1040453574143418569),(1547,572024229395554336),(1548,108312969494662),(1549,22542136057861),(1550,247720521641435143),(1551,1148550411030372535),(1552,4685936903971114770473),(1553,118209782145156),(1554,88859811125186252303917062),(1555,563012082606973001),(1556,68726255427661),(1558,3800358072196287201305),(1559,140204713058477),(1560,59380540940324),(1561,549710364953505967436479070233),(1562,2576088874563385199977861585756204),(1563,33853944789827131569438764),(1564,11953868506667541897220),(1566,9408924972660920287408),(1567,59380540940356),(1568,532377689003484988348226076697),(1570,1013427027972497541),(1571,787368252881775604444546121774),(1573,1040449725718405270),(1574,9371846778641910595609),(1575,311994743623349224523654709292),(1579,8191322758106854899847),(1581,106113677393944),(1582,70126110207819738898407560),(1583,118203875909655),(1585,1044945627757215825),(1586,1085495067505197165),(1587,563003286044188704),(1590,70126147164364874680680500),(1593,1148557009375445175),(1594,999917329072046230),(1595,50583642480708),(1596,139104060407995),(1597,1148550411030372524),(1599,117111142899764),(1600,34088820334614),(1601,42374274409554657715039705481042378904),(1602,463926292258414633),(1603,9408924972109419585729),(1605,8560329699926614810760),(1607,8412674679794329354372),(1608,55529028624425),(1609,139104396026043),(1610,8449599697538193727694),(1611,1139548160852967598),(1612,8191322758107861549202),(1613,831929559901807477600748306448),(1614,802222928558244474498941788230),(1615,1824027674583752780),(1616,1783495277937418316),(1617,70126220825214540153864254),(1618,4648867767190884286486),(1619,436900845800595473),(1623,999917328870326343),(1624,999917328869679127),(1626,486444291670548557),(1627,968391031362986036),(1628,436900846203641888),(1629,1040453574143320214),(1630,70126110207819738898301060),(1632,8892375589155761168519),(1633,594281344819589377503037358216),(1634,138548666081304),(1635,70126110207823587592184006),(1636,97926681115942210632744964),(1637,463901001410486308),(1639,9408979020254428250318),(1640,64987622054120955110260871),(1642,126452360945775),(1644,1040453574142902404),(1645,77078319244940828349309135),(1648,584376917884796161216939851828),(1649,1144046262788169902),(1650,436892599463739424),(1651,123709756727446),(1652,463924644064911433),(1653,563005485335814217),(1654,8892371098751414640836),(1655,120960574447668),(1656,2089330851418863430236513182613508),(1657,463906499438460975),(1658,463924641380319239),(1659,2089231806845254059076751080964100),(1660,56631426162767),(1661,563003285440143392),(1662,68010120926460533521105029),(1663,140202431144134),(1668,123709890928846),(1670,53332622876737),(1672,138553499295951),(1677,1139548159779528865),(1678,8855446084306689687696),(1679,8560284658432313163912),(1680,252557601699405927542098542596),(1681,83572884037685),(1682,140200686051488),(1683,55531511914569),(1684,1148550411634352305),(1686,10810242428942808555524),(1687,69521536631063728872407177),(1688,1148550411634614491),(1689,564565040962561198814057758773),(1690,38387453493360987906490416),(1691,999917328870596761),(1692,508960090515644448),(1693,968382783818088601),(1695,508960090381033489),(1696,14295203927),(1697,1040449725718257799),(1699,508963389319012425),(1702,140203907358880),(1704,122606351818844),(1706,62871263855890825760309384),(1707,30226281806193013062418436),(1708,70126147164364328548991125),(1710,77078245453459832895447230),(1711,8892375604550803234868),(1712,508960090515800137),(1713,1085497268072390820),(1714,118211795796118),(1715,631421964071223004235155488940),(1716,1842020078028251140),(1718,40133852315653),(1721,1031445275377049801),(1724,508946894630887441),(1725,1819489987813892140),(1726,8892402627247341117606),(1727,490947890895298597),(1728,1139543211977138389),(1732,70126147105815334437290036),(1733,6376087637),(1736,120960574963845),(1737,68725986951193),(1739,6509764630),(1740,53330676228118),(1741,12483657775),(1742,1085491220154384585),(1743,1085494519158907076),(1744,4686036006805437079607),(1745,1148536116775346377),(1746,1148555360108077278),(1748,7933032307332046069895),(1749,1148550411231813822),(1750,1010196855121254340687550840876),(1756,574468863618817452035002777672),(1757,8707908163812835532964),(1758,1139548160047939789),(1759,1148544363515273416),(1760,118211594543254),(1763,117112082899092),(1764,1148544913002610895),(1765,3542202751401538994252),(1766,572025878461554743),(1768,122060220809351),(1769,999917328669024391),(1770,9335137996365948010660),(1772,77077913371533560258347208),(1773,139103320932406),(1774,40133852315665),(1775,4686035998007800373303),(1776,1139528917520589001),(1777,508960090515251217),(1778,70126220505415531538866201),(1779,684626314707345432),(1781,138003609215111),(1782,9408852905719288570009),(1783,8449622213886123122823),(1784,572025879736934462),(1788,968358592548855860),(1789,1013428127551135879),(1791,4095609582160590848076),(1792,40136536825881),(1794,572024230267854903),(1795,563012082741321796),(1797,55531981676597),(1798,571992890495352854),(1799,571992890495377430),(1800,508967235931873297),(1801,122060489285767),(1802,508967236401635369),(1803,1040449724912705683),(1804,9408924972659309617328),(1806,508960090381426753),(1807,1049465172316979241),(1808,1139543211977195725),(1810,990910129816936500),(1811,139102919499972),(1813,120410952876127),(1815,1148557008570015937),(1816,8892375602350102446216),(1817,999917322159054931),(1818,968384431541919879),(1819,76473450461726245939486926),(1820,8892371100951109099721),(1822,4169401045560502591513),(1824,959364588171894836),(1825,108312164221061),(1827,139653010940109),(1830,77078356133924276428005582),(1831,572024230469304367),(1834,70126220505428727356121113),(1836,1144046262788145329),(1838,14905541230836763238432),(1840,38387564164811084083363872),(1841,38386715538020300621275180),(1842,4685909895568832258101),(1843,508963389318815791),(1844,106115623165985),(1846,110016271317448632945680421),(1847,123709689569481),(1848,1148557009375387855),(1849,999917328065290393),(1850,4612235519709502054408),(1854,1572917),(1856,72846562344937562689806512),(1857,68725987065921),(1859,98531217821736868141146180),(1860,4362280982),(1862,572010485164662857),(1864,38388006891177951707627582),(1865,9335065929424986906676),(1866,8523364153085175996551),(1869,118209782268051),(1870,9335178463332792803345),(1871,1071983720276877513),(1873,1139543212245418148),(1874,4686022496006085025847),(1875,62128917159968),(1876,279805279438555332391464910852),(1877,1130525566690705558),(1878,77077802650529023699435670),(1879,999917328870719511),(1880,1013431426824708302),(1881,1677860872),(1884,8449599694789079015572),(1886,4685981958109330333737),(1887,1148541614467727495),(1889,4685981958111276490793),(1890,1148557009173881015),(1891,8523364153085176357047),(1892,8523364150336397279385),(1893,139103657705574),(1894,9335137996365679403184),(1895,8191322725117210673190),(1897,1139534415213011092),(1898,463926291520200745),(1899,55528894382085),(1900,463893304023654407),(1901,463901001746030614),(1902,1148541614467227795),(1904,990909030103826484),(1906,463918595274121235),(1908,3959873574),(1909,56628540219439),(1910,62129655373872),(1911,495452590436966473),(1912,247727118711201797),(1913,47832447000584),(1914,69827377619015),(1916,139103322218702),(1918,1753300),(1920,117108257234996),(1921,4649011904371877331020),(1922,116561118470228),(1923,508962288800735305),(1926,100062068400153),(1927,563017029335531597),(1928,88255274414892394825711620),(1929,1031424930250530868),(1930,423386197419933721),(1931,117109934989364),(1933,100616455241780),(1936,1008887686834339892),(1937,69827377635407),(1940,56629546967087),(1941,4612194978517903646793),(1942,37783101318056913930887174),(1944,62127776063527),(1945,307043285955912527111399260236),(1946,84023517582450822507331602),(1951,38386900045993434027507756),(1952,123709689569425),(1954,1080990362929848399),(1955,30829305680793252013326340),(1956,1144037465621504206),(1957,76775054691298201841582230),(1958,1031444175731146949),(1959,1148541614467702944),(1960,21762140573662811898560516),(1961,17531416839961858464342022),(1962,4685936895723972141081),(1963,508967237542551600),(1964,463909248687333417),(1965,495452587550908438),(1968,55528894382121),(1971,70126110248358183530209478),(1972,9408979011457865457876),(1974,968389931113570457),(1975,999917329071923353),(1977,572025879736991852),(1978,55531042127945),(1979,1031442526463230085),(1980,8560329705974398238855),(1981,123325043930958643830816800),(1982,463909248217456662),(1984,27203967239142594794635270),(1985,1031448024424554697),(1986,990909029500002437),(1987,8560320698774203703348),(1988,124807321968794),(1990,684630166488514613),(1991,68725986992210),(1992,3557064723),(1994,896316941429547060),(1995,968384431541919796),(1997,1071984270166999175),(1998,391853303446970393),(1999,8560302679977648242821),(2000,968374537145335961),(2001,463904850171043881),(2002,463901001410486280),(2004,1139543209829204020),(2007,414377900197355526),(2009,28715419661567709145317420),(2010,46732801024005),(2011,3763527634444456624153),(2013,1148541614467260563),(2015,2576135918400793430707230954848280),(2016,1040449725516685447),(2017,968391028141875336),(2018,968374535937269896),(2019,53332018651161),(2020,572008833883758630),(2021,391851654649405465),(2022,1139534415213011140),(2023,1139534415213011077),(2024,8302003220901925413017),(2025,563012082338439193),(2026,4685936913316963606569),(2027,1148557009375387861),(2028,6778798125),(2029,31131795439656287464644612),(2030,436884902143983641),(2031,30225285519868054475153412),(2032,309519165702405844644403707944),(2033,68726725238869),(2034,968378385771577497),(2036,463904850170945558),(2037,328789163828871193),(2038,572025877454987272),(2039,1035941177416278183),(2041,4612194981816908029993),(2042,38387564173822132165812249),(2043,4686036006804967137335),(2044,162179173105668),(2045,999917327528419481),(2046,549710364953654599420469387289),(2048,34156176249234388490338350),(2050,8191322699277344890918),(2051,2029380564178746662916),(2052,27204041026120537021349913),(2053,563005485268770889),(2054,172880058922299996417120099891054009958404),(2055,572024229798355023),(2056,30226244885681618611650564),(2057,68725584339012),(2058,72846562326921515114274992),(2059,454917444138770437),(2060,2576175538829759720132764454305838),(2061,436891499951816712),(2062,69826370871355),(2064,40134926082070),(2065,360328106927792153),(2066,283753167957860360),(2068,1035927981531652233),(2069,40135865606151),(2070,571987392802971689),(2073,62129789599789),(2074,68725987065881),(2075,360328106927661061),(2077,30829748429675369062522886),(2078,140203706245335),(2079,52232104517700),(2081,572019281995808830),(2084,67627347927078),(2085,138552692973661),(2086,53332488618049),(2087,508963389520404559),(2090,532374972646880869498979876889),(2092,436884902143926289),(2093,21104030036376312445122396702735024172),(2094,1135037413527888044),(2095,1031386441974095889),(2096,9335137994716411928752),(2097,896316943107244164),(2098,572025328839942191),(2099,30240126869509),(2100,62128782958640),(2101,4899151889),(2102,38385424153325907137044505),(2103,38085775490320789081276492),(2104,1148549861811642583),(2106,110016382146551106977308716),(2109,572013781216280623),(2112,139104327958615),(2113,97314363261008),(2115,33853944663714794848952324),(2116,139103321989174),(2117,255033179546553311831286497284),(2118,222105711321134),(2119,1040457422299799716),(2121,123708011577497),(2122,9298194932881452474438),(2123,37782363340203724858834988),(2124,572024230469156911),(2125,9335083949321189236886),(2126,4095641094161963606038),(2128,436901396831920160),(2130,76775645023141755612676297),(2131,567488741648990247),(2132,68726725247027),(2134,27203967257159742351622150),(2135,8892371089404626256068),(2137,1085493419445952713),(2138,1148557008100139191),(2139,77078356079876674463203382),(2140,272377942098461808596523040772),(2141,140195182403647),(2142,45944494316609227370790936),(2143,72543998749481113613574161),(2144,17114562684),(2145,7674750865953166647431),(2147,216195324518277127),(2149,255041643134230372695291396100),(2150,61026586763311),(2151,1148518514588811287),(2152,4169324478868675223593),(2153,77077913403060406514606263),(2156,4888635187575354696363356712386736),(2157,1148518522239320087),(2158,53332152868889),(2161,508942495712141344),(2173,69825632911422),(2175,1085491219885859022),(2183,436889300593090577),(2186,53329065615377),(2188,1139531658782220329),(2193,1736791),(2200,869295345343234214),(2202,2751668241),(2205,100061396803607),(2206,10804731926),(2207,5704925261),(2209,1139543212245393585),(2210,139104395952302),(2214,9408979020254427988142),(2215,2398315445652467793924),(2216,2515298598248603998723620597235756),(2218,14942245545809868374022),(2222,9408884439714383716527),(2223,328789163828887559),(2227,5704810529),(2230,4685864843627626668057),(2231,40134322102289),(2232,40136536694801),(2234,16980386011),(2239,62129789337645),(2241,571992889958408224),(2242,140204713058533),(2247,70126220505421030774784055),(2256,139103053717710),(2257,1148557007093506231),(2267,27112513582),(2268,27112415278),(2269,109960826716185),(2273,508967236468842544),(2274,88512363937800),(2276,69825095983126),(2277,125348016988201),(2279,116011228913830),(2283,125347882672165),(2285,11073413173),(2287,105565330522165),(2289,105565935550637),(2291,6715263401312416636937),(2292,53331213230105),(2303,3800421132487614603289),(2318,1035911484024823841),(2321,53331481927712),(2322,1819489987276906528),(2325,1837530776884461600),(2326,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28fc1c082830269 0x43c08b8a910676 0x2340ba410f811e 0x17dc0878d250dde) (w 0x181c1728804821f 0x5ec25f835b0b8a 0x43c5de904b13ae 0x49c01780ad0bee)) (q (w 0x3b140908414821f 0x7140aa854b0cc2 0x45c5488ffb1b82 0xcd40938f6d1fca) (w 0x468c6ae4121805e 0x225209ac3350d6a 0x1f4c09a830f17ce 0xbc08781210ffa))) (q (q (w 0xea43c0410f815a 0xbc093810f06c2 0x80a056c81b015a 0x42f2087c28b011a) (w 0x3f1c3de41219bce 0x48682581211a7e 0x223429687791405 0x2a641f6810f0242)) (q (w 0x1c09388030bee 0x1502087c02f015a 0x48650588db20e2 0x270c363868f1f1d) (w 0x180c1bc8fc70a3e 0x4843fe802f015a 0x43e05687a7021e 0x2bc408e8edd1555)))) (q (q (q (w 0x24ac34e8deb0f02 0x43c2b3844f150e 0xbc0568007024e 0x2da2056c7f91036) (w 0x56c753410f8a46 0x18841ed82028243 0x15ac2578c7b032a 0xa3470c8a8f07fa)) (q (w 0x476c10141358bf6 0x61c3f34195811e 0x17ec09a81950fc6 0x2b409387f3051a) (w 0x77209ac81b005e 0x36410181fb00f6 0x1fca06cc28d0bf6 0xcbc09a818792d6))) (q (q (w 0x3209ac02f015a 0xf1409a881b005a 0xbc0568667024e 0x205406c400d8ff2) (w 0x199c083828d06a2 0xbc056800d078a 0x2ec451d400d824e 0x1ffc69c8363207e)) (q (w 0x2a8a017cbcb0fee 0x10940e68117144e 0x1ffa056c5ed0b3e 0xdfc23140d99eea) (w 0x73c1d785f30f86 0x23c15e412791f6 0x3a09ac3af0be6 0x2b6c7cf84b10c0a))))) (q (q (q (q (w 0x65653783af03ca 0x7767388a0b0cf5 0xaf65038cff09b1 0xebc3268d7d0be2) (w 0x43fa197cbcf0d42 0x369434d8547104e 0x6ca19dcd310ace 0x1a7c15688050a12)) (q (w 0x39f400687f3129e 0x17b452182e48367 0xa0c0c981fa86c3 0xd8445e865b1362) (w 0x3a6c8e786a3001e 0xcd40e6894f0cf2 0x6cc73e800d0fe6 0x127c06c41938ffa))) (q (q (w 0x10ec2328ea881b3 0x26a44b780d90367 0x15ac2a040d98626 0xd8633e88db1416) (w 0x152c7ab8e691a71 0x36450e8b750c6e 0x39f400685c706c2 0x1fdc4018193100a)) (q (w 0x3cac2a582f081b3 0x147c232858702aa 0x25bc53d81b285e3 0xc4c17843799352) (w 0x39f400685c706f2 0x3640c988030a3e 0x64a06cc7fd0fee 0x3406c813514a6)))) (q (q (q (w 0x14244d840d98ffa 0x253c58f91cf0d46 0x206a0c9c335039a 0x7c41fe40d981b2) (w 0x36920f8c64d207a 0x1b1c2c086a90a96 0x114c30388050a3e 0x1ff461e868317fe)) (q (w 0x364146864d0be2 0x28206cce7d001a 0x29da178cb39026a 0x95a1bcc94f0d3e) (w 0x134436989eb0c0e 0x26dc77c867d216e 0xde448c85670686 0x3473e80d91036))) (q (q (w 0x1cac4a387a084af 0x3c1c5b286fb08ae 0x225425d8ed7093e 0xde6434829b166e) (w 0x186400b91671de1 0x21a481583790b46 0x6521bcc901113e 0xde43f541958be6)) (q (w 0x159c12b8451061e 0xbc40ca85c71672 0x3473e80d91036 0xb0a12bc81d01b3) (w 0x167c2f68a991ab2 0x181c1ad88ae85e3 0x2a641bcc5bf0b82 0xaa415f43818b3e)))))) (q (q (q (q (q (w 0x2a643c78d590426 0xf6e2f8859f168e 0x224c23285212099 0xaa415d43ed90c6) (w 0x33941d344138426 0x14840b09223096e 0x3dd220ac86706c6 0x113e2958363074e)) (q (w 0x38440c5870d00d5 0x302c1cb84310c1a 0x10a422b80131412 0x3c1c1d3406b86c6) (w 0x29cc035844f13aa 0x222c430888706c6 0x584017406b90a2 0x171c36a83ed082a))) (q (q (w 0x36409a82f109a6 0x40fc1d3402f801a 0x14844ea85811e0e 0x212c42989c108ca) (w 0x134c2e3802f10ae 0x3406c813505e2 0x48c09a82f100d6 0x134c06c800d0b8e)) (q (w 0x1b544b087f6805f 0x1ec043800e80d7 0x34348508646826b 0x95a1cbcbcb0a42) (w 0xbe3fe802f14a6 0x201212bc5ed0701 0xe9e326838183ba 0x95e28f82570665)))) (q (q (q (w 0x9ec7ee89cf1655 0x181c3428259050a 0x152c2158a3b1fc6 0x262c2c18cfb08a6) (w 0x17c432686d502ce 0xcbc3e9427b8a3e 0xe9c269827b04ae 0x3401780d90fea)) (q (w 0x20fa017c81b0ffa 0x7fe2cf802903fe 0x180a12bc2a7129d 0xbc12b87f31f8e) (w 0x7c2017c00d01b2 0xa3432685f114a2 0xbe01787fc84af 0x3401780cf1009))) (q (q (w 0xa1618487f484f7 0x309c3ff427b84f6 0x1b413d87fa865f 0x1f9461387dc84f7) (w 0x55440291bb0fd2 0xbc4458828306b2 0x159c0ca80cf147a 0x1c40d8b391392)) (q (w 0x3406c802f04f6 0x6dc8af400d8ff2 0xe4475586f0805f 0x3b6c5cf831301f2) (w 0x3f9440440d99f46 0xcac762914d049e 0xc0436a87f50fe6 0x1a4c4df41958d82))))) (q (q (q (q (w 0xc4c50e86370ba2 0x65440081b51f46 0x1eb4006806d0ff6 0x1a741c889fc832b) (w 0x1ff213dc4e909da 0x38cc5e24195832a 0x159c4cb863711b6 0x76a199c195100a)) (q (w 0xa4c37a82df049e 0xe144ae833283b7 0x110c1a54293832a 0x9ac40288f70626) (w 0xa4c0ca87f5001a 0x17f40ca42df92ba 0x1f7482f87b48667 0xd664cc812b0fca))) (q (q (w 0xe160b88b7919f9 0x39bc7198bc50b19 0x18dc12a838506b2 0x53437980f91846) (w 0x159c53b83350d7a 0xccc7f9819520e2 0x1fcc006829305be 0x340ca856701b2)) (q (w 0x65607c827a829b 0x206c400814d1005 0x9567a78e4c829b 0x15b4149c56b16ad) (w 0x43445a889a885bf 0xcce17c8465035a 0xd663fa83610ffd 0xd621c2cb3f1721)))) (q (q (q (w 0x341808805048e 0x115c7c04247861e 0x2821accc0d13c6 0x532050c16f0b6e) (w 0xc3c4028247019e 0x167c2f589a6829b 0x1b40a687fa848f 0x1c408b8920829b)) (q (w 0x1ac40243ed854e 0xb3c151870a80d7 0x9ec4fe80f9006a 0x152c6864035836a) (w 0x3e940098035082b 0x9ac35a88011812 0x1fcc091806b078a 0x3474e826b07da))) (q (q (w 0x1ff40a688050d6a 0x20420a873a806b 0xebc30b8cff07fa 0x3a743db8b550fee) (w 0xd601a88050d6a 0x1a5c1b281ad0595 0x54425c84bf14f6 0x1ff2035c2f5060a)) (q (w 0xc4c0984035806a 0x2060da82d11eb6 0x53400380350fe9 0x4c6776846c806b) (w 0x1b442878a210b05 0x116431b86730c0e 0xd2c18989250de6 0x9ac26986d51796))))))) (q (q (q (q (q (q (w 0xd423e86b5001a 0x2641b087f487db 0x53400683ed0fa6 0x1ff416f803509a6) (w 0x291c2c14035900a 0x147c26986d519f6 0x1fd216fc03502c2 0xb7c0a68361800e)) (q (w 0x11644ac87d285bf 0x48b428f858708c2 0xd63fe803505be 0xaa4378833d0dd9) (w 0x1b1449e42df8d3e 0xc1c17b8d7b0ec6 0x307413590e30696 0x33c12a433d9836))) (q (q (w 0x2041c8831684ab 0x9ec07c85671efa 0xa14402427b8ace 0xd40038255062f) (w 0xc4c47b4255829a 0x2ee43fa83d91646 0xd40a6800704aa 0x22c429c4255801a)) (q (w 0xfb6481885487b3 0x15220acacf1ab1 0x30c3fa87d30612 0x10c63f98255029a) (w 0xa43fb832f1009 0xd421880cf0fe6 0x7415f432f829a 0xf9401e800f0036)))) (q (q (q (w 0x39bc1fe858f0832 0x185c4bc8adb0962 0x6e1d781e514de 0x159c0a68431065e) (w 0x9543e9401d806a 0x21a40348fa483cb 0xc4c52d432f9136 0x1f6c184880511ee)) (q (w 0x1ac4e544318fce 0xc4c52d886510aa 0xc24197406b91ee 0x14d4425432f84d6) (w 0x1ac197885910aa 0x4014531406b8862 0x20042b3832f836a 0x9540358451100a))) (q (q (w 0x16dc0068035003a 0xaa435f406b806a 0xa1470088588863 0xd403587d3019e) (w 0x212a227c00d04aa 0x33c22788690612 0xd62227c03500d6 0x126424e80f9195e)) (q (w 0x298c5f7812b14f6 0x159c03488050a5a 0xd6c2cf85c286b3 0x280c25f860713be) (w 0xf641ac88690a5a 0x9542b387d3089e 0x1ac067800d003a 0x1ac00d814d006a))))) (q (q (q (q (w 0x6e01a8567029a 0x6c3e981551461 0x76a00ec00d04aa 0x159c5788adb0d3a) (w 0x211c1538e8901f2 0x9ac1a5831311ee 0x2164249883680d7 0x6c0f2815500d6)) (q (w 0x1ae006814d006a 0x159c035830907d9 0x27a4276406b806a 0x159c03580cf875e) (w 0x79400e801b02aa 0xcf444d406b806a 0x55412a8c8310aa 0x79400e827b0036))) (q (q (w 0x1ac162800d006a 0x5542b381e5019e 0x7601a801d0036 0x740b8850703c9) (w 0x3401a801b02aa 0x654040401b9006 0x1fe400d881a803b 0xd63d881ec8037)) (q (w 0x11b2035c05d1de5 0xdc425d40818e22 0x2dd47b488da819f 0xb8a0a6c313100a) (w 0x65640287d3185e 0x2640edd1851009 0x1b43fd819503cb 0x22320cac00d0036)))) (q (q (q (w 0x1fec5c981950a2e 0x6c33386d500da 0x348c28ac6832b 0x6543fe88050036) (w 0x9ee181814c84ab 0x3f8c00983cd210d 0x28ec0f481ed1762 0x160c196842b046e)) (q (w 0x1c42c3830719f6 0x199c36a82f70fe6 0x134c28f800d0036 0x1ff440d814d04f6) (w 0x9ee69483548027 0xb8e41b80070fb1 0x6c60f8d511559 0xd6608b88a8867b))) (q (q (w 0x1fcc1e6c33d0fe9 0x53428f801307b3 0x39c414940138ffa 0xa4e402814d96ea) (w 0x113e18983ed8036 0x2bf40bf90170e9d 0x6d45ca8c850b36 0x206c184844e82ff)) (q (w 0x1b414987fa889f 0x1c1a249c3130036 0x419c018891700d2 0x6b451181ed14f6) (w 0x419c17d8a7b061a 0x41d417244af8a3e 0x63c393879d0a3e 0x12fa268d0a703d2)))))) (q (q (q (q (q (w 0x35fc17244d98b4a 0x134485381e90a3e 0xc4428f84d9095e 0x6c33386d509a6) (w 0x124c2278013001a 0x176a009c7fd1036 0x1fec00982e58626 0x682227c30900da)) (q (w 0x21640168289078a 0x6c333800d108e 0x96012822c8343 0x210441b90b31666) (w 0x1962116c6270d36 0x124e00d87db198a 0xb442990b31095 0x8b469b849300d2))) (q (q (w 0x8dc0f481ed02f6 0x1a6c36a82e10416 0x1bc435d83fd0d3a 0x23dc2b38b271b56) (w 0x6c33387fb0626 0x34009844f00da 0x210c2378854845b 0x82c11b89b314fa)) (q (w 0x3436a822d05c2 0x159c379864d0c6e 0x1b400d87fb0626 0x2c8a105c013089e) (w 0x8b618987fb11ee 0x215442980d90fe1 0x29340cf8024889f 0xd42012c6271c3e)))) (q (q (q (w 0x1a7c006844f0512 0x2c9c37886f30c9a 0x6c03687fb0ace 0x12440aa8506889f) (w 0x37b414487e706aa 0x2c9c0068b9510aa 0xff4379864d0c6e 0x1fec2b386f10d76)) (q (w 0x113c00d8dab00da 0x1b4105822d089f 0x2c9a105c3130026 0x8543fd822d8ace) (w 0xc4c009806d0416 0x2b643fe40138036 0x475c4eb420b8026 0x188c8c286d30a1e))) (q (q (w 0x2dd4738856b07fa 0x6c0068195100a 0x11be10587f4832b 0x1ff428f833d0fe5) (w 0x656105819508de 0x3ab219ecfa31001 0xb4431b839101f2 0x11be0da8a011eb2)) (q (w 0x6b2249c30907d9 0x147c4d482fb14f6 0x42cc0128d5e835b 0x1a6c35d809907fa) (w 0x1bcc37887e70ca6 0x3442a8c7b000e 0x13640d687a50036 0x6c23787fd0a3e))))) (q (q (q (q (w 0x124c1f6800d00da 0x1e7a012c013032a 0x3d6421685c90796 0x1b47d281b51402) (w 0x200413d87f4885b 0x160c2c08155085a 0x199c36a851f09b2 0x152c00680130036)) (q (w 0x15ac2b683fd07fe 0x124c1f680250ffa 0xcd442c4025832a 0xcac3fa4195908e) (w 0x9ee012820b0daa 0x10b636d890710e1 0x201219ec33d0019 0x6c19e864d132e))) (q (q (w 0x265c31b8a00867b 0x794301880510aa 0xcf41d3801b001a 0xe020f2c06d0036) (w 0x79600d81e50dd6 0x200432688c309d1 0x4c0f2801b065e 0x179a197c0f9001a)) (q (w 0xff44588b0908a6 0x15ac37587f50b02 0x2644197854b0ada 0x6c0f2851f09b2) (w 0x9ec00680250026 0x1b43fd87fd0416 0x95428f83d8804b 0xcbe10587fd04f7)))) (q (q (q (w 0xfb219ec8b10fe9 0x79603687fb03ca 0x20021c0c2210d8d 0x6d419e801b11e2) (w 0xe0434886a90596 0x85400981e50a3e 0xcbc006820b004a 0x195400d40258ffa)) (q (w 0x82e40d8309004a 0x8b4379864d0341 0x6542b3801b16ea 0xc3c0cac01b048a) (w 0x48c32482e28343 0x29ec34990b8865f 0x14b453182fd09b2 0x8b410a819510aa))) (q (q (w 0x159c379864d0c6e 0x3400d806d0ff6 0x8a20cac0250416 0xa24248835502aa) (w 0x6841978195183e 0x1fec2b3822d001a 0x6c012806d0416 0x68610587f4832b)) (q (w 0x6560ca86d50656 0x212c1228baf10b1 0x6c2b3864d0ab2 0x34a419b85de8453) (w 0x193469881a11162 0xb1452d844f1002 0x9410587fb032a 0x4c00d800d00da)))))))) (q (q (q (q (q (q (q (w 0x9617687f48027 0x6568548f0f0a91 0x211a0d0c0070fc9 0x30bc402420ba30a) (w 0x6c1f6820b12aa 0x326c22a8dac8417 0x1dec1a48cfb0b0e 0x147c17b873d0e7e)) (q (w 0x96c13187fd045b 0x9a400d86670b46 0x9ec1058013001a 0x1bac175420b8ffa) (w 0x53450581dd07fa 0xc040a6c8051ce2 0xd0c10585a10036 0x147c1e641dd8612))) (q (q (w 0xc3c122c09905c6 0x9543fe806d001a 0x1b43fd820b03ba 0x76e0ed801a83bb) (w 0x16840a691cb0019 0x206c1a1801b03b6 0xc4c149414d83ba 0x5343fd81dd03ca)) (q (w 0x5363fe806d0036 0x6b411983030651 0x6b610c906705f6 0x1a4434b82a10329) (w 0x6545c882ca832b 0x147c10c81b51dd6 0x405c67889d4832b 0x30a42cd809902fe)))) (q (q (q (w 0x6d477581950b46 0x147c0d683091002 0x4c00d86670daa 0x5343fe806d001a) (w 0x96c116414d83ba 0x5320bfc21904d2 0x1b43fd801b074e 0x1aec6cf83fc832b)) (q (w 0xff4229901483b7 0x7762a5856b0b02 0x76c1fe86211d01 0x457437886bb139e) (w 0x17a45ee81dd0fe6 0x9640a6864d0a3e 0x10b20edc01b0026 0xc243fd81db004a))) (q (q (w 0x17a4036800d032a 0x652012c01b029a 0xc240128245061e 0x960ca806d001a) (w 0x181c37886a90d8d 0x2f74216819903ba 0x53432682590bd2 0x6b43fd82c50a3e)) (q (w 0x4c0ca80250daa 0x76e036801b001a 0x30420d0c1a110a5 0x1a5c77482cb0466) (w 0x23d44ea910f03c2 0xaf20eec51f06c6 0x35f45e783af0d42 0x19343ed884b0bde))))) (q (q (q (q (w 0x321c2f781f083c3 0x7740f080070fba 0x1fec0ed80990342 0x940d682190612) (w 0x6c333800d0daa 0x654036814d0026 0x122c04540258ffa 0x942d7801a8117)) (q (w 0x34c42ef414d900a 0x5320cac20d0c9a 0x307c3fa414d8612 0x1b43fd85670fe6) (w 0x6b600d8025029a 0x1fec52d8313089d 0x34012806d029a 0x31ea006c1ad1002))) (q (q (w 0x19343798335032a 0x8a442941958ace 0x96419d85e9032a 0x6c0a687fb0026) (w 0x1fe4006802500da 0x15746e880a2801b 0x106c28540138952 0x2bda012c53f0992)) (q (w 0x13a400980a381f2 0x342548025114e 0x28c27440138d6a 0x28e00684a91266) (w 0x152c40181611a71 0x1fd43fb87fd0146 0x30645ad414d8fe6 0xff42ae8dd1088e)))) (q (q (q (w 0x3c0420c8a33114e 0x36fc0a68ad31c4a 0x15720a6c00d0952 0x6566f088a701a6) (w 0xff41ba804f15a5 0x5346d1819520e2 0x2dc46cc404f801a 0xbcc778829b19e6)) (q (w 0xef450a414d82ce 0x143c27886d30c0e 0x6b62328d390b0e 0x1c0c3968b7b1849) (w 0x18dc8198d7b0e72 0xc4c18a83190dea 0x97c690873c83b7 0x2eb47ee850d0e06))) (q (q (w 0x208c02b805f03b6 0x342548465035a 0x31d20d6c1670d6a 0x76e1c883cb13a2) (w 0x776039807f001d 0x3d5a027c04f0fa5 0xc4c3798637068a 0x59c69c854b141e)) (q (w 0xe542cd890483c3 0x35ec51d875b1a8e 0x18dc3389033081a 0x13c436a83130de6) (w 0x97c8db41e58a96 0x15c5d68fdd0e06 0x1d6c48241f180be 0x28ec6bd8609085e)))))) (q (q (q (q (q (w 0x18dc5e483070ce2 0xc4c0f286f31136 0x208c3f981ad03e2 0x119469c84f10a96) (w 0x134c25a86d516b2 0x13c0b3800d0952 0x6b677591b6809f 0x1ff43fb804f1005)) (q (w 0x1ec1f2404f8fea 0x31fc2618937001e 0xdd42548cb70992 0x65454b41e587fa) (w 0x41c40f287f5001a 0x340278da3032a 0x7c67b787d2809f 0xc043d3420b801a))) (q (q (w 0x24da027c7f5009e 0x23c1dc84eb1f86 0x157a114c4a9022e 0x8b65698e251b7e) (w 0x13c4028fd70019 0x3fbc02484ee848b 0x916184824484ab 0x15742238997152d)) (q (w 0x381c429425b801a 0x1bd4266835b070e 0x3c41b88cd0626 0x1f6c51b8fbb1196) (w 0x96c42b885510b2 0x265c57680f91d7e 0x15742548b11088e 0xb04007425b801a)))) (q (q (q (w 0x292c54c838704f7 0xa262548ebf17a2 0x30fc4af821f189d 0xa243ff421f9c0e) (w 0x292c1ad86d5043e 0x12a475f8bd105ee 0x2c442138801001a 0x87e402800d0952)) (q (w 0xa2661182a71149 0x3eec007883510a5 0x87c42b87db12fa 0x132c525850f06b6) (w 0x265c12d880517a2 0x3afc2ae84470722 0x34254804f1622 0x15742b983be843f))) (q (q (w 0xa4e66787eb04b7 0xaf625488b5108d 0x232c4ff8d111491 0x1fac2ae85730722) (w 0x4c446889f10d2 0x87c0068293057a 0xbae17d85d68527 0x87c006825b0fa5)) (q (w 0x15cc4658b8084b7 0x1f4c1fd800d0952 0x87c14986c104b6 0x26f405187d884b7) (w 0x340f8821f04b6 0x9dc4588d6683e3 0x1045a5425b8506 0x2d2a020c3bf1fde))))) (q (q (q (q (w 0x1042778255007a 0x3d5c24a80d08527 0xf45a582590516 0xedc27780490086) (w 0x180a01ec00d0952 0xf82021c21f03e2 0x1fd2024c2a716ba 0x2bb402180f91d12)) (q (w 0xaca027c04f001a 0x111c35384ef01b6 0x2dd44cb85a10662 0x34625486b51c5e) (w 0x49410c82eb1389 0xe4464e83d50cee 0x3e440784ef0eaa 0x119400684a9096a))) (q (q (w 0x28c19540db8876 0x28e02786d51266 0x2b5a092d0b51009 0x12a412d80410526) (w 0x3b44c14041801a 0x24d4020803d001e 0x28c31680430246 0x18b43fe800d009e)) (q (w 0x124401800d0146 0xf63fb804f0146 0x3401e81951009 0x365c3f54041861e) (w 0x1aec2d082e68087 0x32dc0f283e3126e 0x6546e884e70082 0x12a401e82d51b46)))) (q (q (q (w 0x46846c8403d801a 0x106254873b1b92 0x20da024c16522dd 0x28640f0404f8606) (w 0x6ca051c43b02ce 0x7865d689a912de 0xf400688d11009 0x1440fc41e5861e)) (q (w 0x87e02087d283e3 0x1f4c39d81971c81 0x794006803d05be 0x201212dc1e50c06) (w 0xf446884651b26 0xf460a87f7001a 0x200c12d87fd001a 0x3c076828884b7))) (q (q (w 0x73408d8e9b1e36 0x3afc53587768513 0x73c7bc42938952 0xa24149825a8567) (w 0xf6006803d03ca 0x1eb20f2c2450fe9 0x91601e800d1fae 0x201212dcb7b1445)) (q (w 0x12cc5c042899fae 0x2f4477082ab0527 0x374427385a1126e 0x3f5c25480b7196e) (w 0x194c12a81f885bf 0x1a7c00786ed00e6 0x2b5415d817501da 0x31ec0c88b31126a))))))) (q (q (q (q (q (q (w 0x8b425481e5051a 0x91401e8fd705be 0x95c18b4073801a 0x3401e80731fae) (w 0x5d65d484f480e7 0x34ca021c0431119 0x41748f190930c26 0x250c4ec892d0866)) (q (w 0x194c5a686ed0d7a 0x3f5c2548b110e9a 0x7962ae8aed05aa 0x2fa116c5f10675) (w 0x5cc699809b00fe 0xcd47b78943161a 0x2bb40f2833912aa 0x2a9c023874d1536))) (q (q (w 0x12a4116855d1d7e 0x2f44555404785aa 0x2c4432986ed008e 0x1cc16a8ebf045a) (w 0xf600684a9007a 0x4e402801323bd 0x34415e8edb1135 0xf427480f90026)) (q (w 0x12a46e8855d077e 0x3a45c04013801a 0x36fc2748111001e 0x1b0400684a91ba2) (w 0x4440078b8d0026 0x3425484e91ba2 0x3b6c65889fc8027 0x21945f08854808f)))) (q (q (q (w 0x1bd431b80471132 0x3425486b523be 0x28c42c4073807a 0x1fac423889f10d2) (w 0x215471e87e680ff 0x1cc02383131132 0x12a403f86b523be 0x1ce01e8013001a)) (q (w 0x20fc44486b5008d 0x3446674047911a 0x3b6c65889fa80ff 0x211c44d889f10d2) (w 0x11c039807f0fd6 0xf4009800d0952 0x21940518854808f 0x1f5c02780d91132))) (q (q (w 0x364444404f807a 0xf4009804f107e 0x3ff43ec404f808e 0x1ce25488451072) (w 0x3e8c23290d10709 0x1fe3f487e70fba 0xf476d80db0fed 0x26c7fe88648137)) (q (w 0x26e01e800d0952 0x3ec77582fb19ed 0x6d476d806903da 0x279c04d889910ce) (w 0x1cc14d830d00fe 0xd0c01e800d0daa 0x4c023804f0ffa 0x3e41878042808f))))) (q (q (q (q (w 0x4c02381951472 0x1043d64013801a 0x3ff43e9800d0026 0x1fdc01e800d0952) (w 0x200c009800d182a 0x11f41a540138ffa 0x385431b86f50626 0x1f6c35a846504d6)) (q (w 0x347b787eb0fba 0x2f0c6194041807a 0x1043fb804788ca 0xf400680130952) (w 0x2fda020c013024a 0x42d442b804f82ce 0x3dbc44f88670fd2 0x4c020803d001a))) (q (q (w 0x28e407c80428083 0x340098f6f032a 0x214423e8bf68087 0x218444687e3216a) (w 0x3dbc01e80430082 0xa24187800d0026 0x13c01e4013801a 0x4e18780128083)) (q (w 0x27fc422801d1131 0x1574569839106b6 0x1ad43e9803d001a 0xf200ec013100a) (w 0x7600e815b17ee 0x10e006821f1009 0x10c0208ffd10ad 0xf400684a9003a)))) (q (q (q (w 0x763fb800d0512 0x215c020c07117ed 0x3dbc25487d3008e 0x34144803d001a) (w 0xb84182832c8087 0x21941358fdd1342 0x2c8426788670b32 0x21a442587dd18e6)) (q (w 0x741628f6f0086 0xf400684a90daa 0x19f4402401d8026 0xf426986030132) (w 0x308a00ec013003a 0x34c40240438a22 0x34254801d09ce 0x278c60d9010803b))) (q (q (w 0x406c60e81db01f6 0x12a425a8c3317ea 0x2642d18069001a 0x72023c03d09a6) (w 0x13e0098603050a 0x13c3f9815b008d 0xa4a023c7f70026 0x2f4477082ab0b42)) (q (w 0x3744273893707c6 0x1ce2548c15196e 0x264142851107c1 0xa9c01e84d3009e) (w 0x743608073008e 0x4e3fe8013001a 0x3afc4238a610fb1 0xb94466401d8952)))))) (q (q (q (q (q (w 0x4c57680f9003a 0x1b0448c401d801a 0x13e4ae801c808f 0x2846e38edd0239) (w 0x6144ee87a507fa 0x2334189804f0e9a 0x3afc16a801d008e 0x4c57680f90952)) (q (w 0x3e401e9021001a 0x76006801315da 0x3a023cb2505c5 0x1f2c7dd816d003e) (w 0x19c0238f7d0fce 0x112457680f907a6 0x292c1ad89e3087a 0xff45358ed30722))) (q (q (w 0x2f4426585331b8e 0x12a42ae8ebf003a 0x1fdc01e8013001a 0x82c006801305aa) (w 0x2bb407c803d2042 0xb543fb8013001a 0x92009c00d0026 0x12a4402800d0d6a)) (q (w 0x15b42b583fd001a 0x23140a0401d8026 0xa1400e401f9f86 0x2c4c044801e804b) (w 0xc3c00e401f82aa 0x12a47808dc6807b 0xff401e87d3009f 0x34009856d0ad6)))) (q (q (q (w 0x200c0ad8d3880cf 0x19e009854b00ce 0x152c03382511a99 0x1ff40128013003a) (w 0x763fb80130ace 0x3342012c3af215d 0x13245e889370986 0x37841ba8dc718fe)) (q (w 0x12a401e801d196e 0x15ac1fe8567001a 0x34e2009c0130ada 0x4c403401d993e) (w 0x19e180885a807b 0x4da039c52110f1 0x43ec2d6407f822e 0x349c49789d68137))) (q (q (w 0x2fb42bd8faf0002 0x155422e87690e4a 0x1fe437c803d0a9e 0x1b0c33a40a18fee) (w 0xc8486686e48147 0xc4c36e80a2817f 0x12fc54f86fa8147 0xa6c4b78f350e26)) (q (w 0xbfc81d40d194f6 0x1dc42d48e8681a7 0x1ccc34c82b90eca 0x6cc0e080cd0e62) (w 0xa6c3588abb0c72 0x18e40f040d99e62 0xd5a06dcabb063e 0x57c42d87d10656))))) (q (q (q (q (w 0x4760aa801302c2 0x3352092c3470dc9 0xd743ff8f33015a 0x2ab425f8d271006) (w 0x5543e987f5061e 0x15fc3f9854f0aaa 0x28408e81610afa 0xabc49c40ad8fee)) (q (w 0x8425c80f51166 0x45c044807f018a 0x8455687e88043 0x55458989d30516) (w 0x1604232858108a6 0x47405687f30a42 0xa2c010407f8142 0x1f74425815f0f82))) (q (q (w 0x14842c0845300fe 0x4740aa80ad0fe6 0x2840ad80a102c2 0x1fe0b080a08043) (w 0x3443e8831306ad 0x134c039806702be 0x282033c1550026 0xc2c61a40ad82a2)) (q (w 0x26fc2ff84bf093a 0x2622062c84b1d1a 0x2ecc06840f586ba 0x1fc03380ad018a) (w 0x56c26980a10042 0x2502010c7f90142 0x1a3c24e82f906ba 0xc2c4df84bf1d1a)))) (q (q (q (w 0x4c40384650a42 0x7aa033c7f71006 0x7b203fc059036e 0x108445140a19716) (w 0x7da056c579061e 0x6bc05040c586b6 0xd7417c80591262 0x26fc25f8faf0d1e)) (q (w 0x2d1202cc54f0616 0x22cc17c86df047e 0x16418589bf0d1e 0x2b429083011d1a) (w 0x166009802100ce 0x275c43180c510d1 0x3c455e830f097e 0x166010806700b2))) (q (q (w 0x40b418d896f229d 0xc2c19988a080cf 0x12fa050d067015a 0x3a3418589bf01ea) (w 0x134c2908a7b0142 0x28601080590026 0x1004751867110cd 0x327c0bd835b1f7e)) (q (w 0x218c06885550dba 0x39948dc8901097e 0x40b455e830b1f8e 0x28443580f10422) (w 0x8400984d300b2 0x28608b87d280b3 0x35cc1fe85a101a9 0x3bc2408dc11bc2))))))))) (q (q (q (q (q (q (q (q (w 0x2b62548f8d1a46 0x1512062c5ed0b7d 0x3562cf85e90c3a 0xff2077c24303b1) (w 0x3c6710917515d6 0x1f7a07ac16d13e9 0x98433a411d92ae 0x364476380ac826f)) (q (w 0x5b6254893b0992 0x32520b9c01706e5 0x259a0c2c5610aca 0x17841da800f1cb2) (w 0x7343cd84251d36 0x73469741958b3e 0xd9481b41af9d36 0x6562f681948367))) (q (q (w 0x1f7a0edc52d0ff1 0x3cc412041e58a5a 0x1ce20fbc3210472 0x283a105c2fb061a) (w 0x84618d8e0f01fe 0x12a40ee8119035d 0x80c60c8e30835f 0x21e2fd800f010e)) (q (w 0x87e29d818501e1 0x45d47668bf90e2d 0x8e64858f66845b 0x3dda071c0e30aed) (w 0x347c10340e981d2 0x10fc764420786ee 0x75465d85051c86 0x8fe70b83af022e)))) (q (q (q (w 0x7e2103c5f7040d 0xa5c1dd813d004e 0x193c05440278aee 0x11d41d4894a8153) (w 0x1d2423a8cc68483 0x7b2121c5ef07ee 0x612122c1b1046a 0x3702128c5651d62)) (q (w 0xe8a12ac00f022a 0x40a4101425781fe 0x1e44420428983f6 0x1e4444b42939076) (w 0x12a14bc86b10f2 0x126c2f0820d0cba 0x12e2cf85ed039a 0x155c455894d1689))) (q (q (w 0x6a609a81a88557 0x1782062c59f0189 0xaf62cf81cd0bda 0x80c2df82830c65) (w 0x2e8c12e88e285bf 0x35a437e8f7a85c3 0x3f6753810101fa 0xff2080c45110ad)) (q (w 0x225a03ace2700ea 0x434a171c86b016e 0x3f7a172cdab0ca6 0x78421d80db0642) (w 0x56c41642e79006 0xae410e82e685d7 0xb9e3fe88070536 0x82c12dd03b04b5))))) (q (q (q (q (w 0x82e35582fb0956 0xe1486682331ead 0xbac450846503c2 0x96e12d873883c3) (w 0x41a4471860b11c1 0xd4c05f8be309f2 0xbb610e82f904b6 0xae476b821d0416)) (q (w 0x82e14d8fb72056 0xb9c0f0888b111e 0x76911801c83c3 0x53c6b0840f193d) (w 0x7da0a7c01d02a2 0x46e20fbc29b219a 0x7843e9414f829e 0xb9e4b7903a83c3))) (q (q (w 0xc6c4dd895117c6 0x438c12d431582ce 0xbcc18a88a11432 0x96e0b38ef105fe) (w 0x2fc79884f91041 0xbcc81d835317c6 0xc0c18ac96f05fe 0x223c18d916d1376)) (q (w 0x34a12dc25b1116 0xbcc4dd81f712de 0x1f8c3f684650636 0x34e0f0825b0fd2) (w 0x36c31c906b0435 0x200c14d907b08ca 0x43347758f5681b7 0x53406d880683c3)))) (q (q (q (w 0x166c35784a481b7 0x19cc30d89311dae 0x86c138845708be 0x1d0439c8a6d20d6) (w 0x2aec14d907b0e02 0x45fa0a6c30f0c72 0xc040a6425b8432 0x222c447863904b6)) (q (w 0x63206dc0d301b6 0x10ec14d82b9029e 0x119481987390e46 0x1fb431c81e11576) (w 0x34c06d87e90fc6 0x211c1b5889a81a7 0x1b7a06dc95b0aa6 0x720a6c63f0aaa))) (q (q (w 0x2d9a00ec73d02b6 0xf520a7c05f002e 0x7201cc0570072 0x19042328b3f05f2) (w 0x1c7c3af8e8683c3 0xc665d1818d0812 0xc644ed85ab0f51 0x155434882b9029e)) (q (w 0x745d08e4f0a9e 0x14542328b3f01b6 0x393c5a240db8522 0xa4406d86ab121a) (w 0x36e2328b3f03c2 0xae40bd81f1025d 0x34c06d8802829f 0x12e0ca804a81a7)))))) (q (q (q (q (q (w 0x15543b284071d0d 0x3fd469c8e5d047a 0x36e0b3846516b2 0x656653854b1045) (w 0x201c06980db1005 0x40cc148801c81a7 0x200c23286390f5e 0x1f4c3fe80d3100e)) (q (w 0x11946208d38803b 0x16602c87f881a7 0x20a200ed1e90039 0x240407d80ff13ce) (w 0x36e185829b1922 0xe40d98927172d 0xe6034812b01b6 0x426200ec01d0ff9))) (q (q (w 0x1f4a0d9c25d204a 0x4c31a401d803a 0x74402801b03c3 0x7c600987fa803b) (w 0x226a00ec30f0039 0x115c606423d9d96 0x144c5a143198726 0x24604888048657)) (q (w 0x7e2196c9e91ac9 0xa2c74d81d5188a 0x211c3e78a6b039a 0x1441ad8fcd1136) (w 0xe4452f83d5079e 0xcbe2548091065a 0x35e00c80d70f79 0x2f474d809d03a9)))) (q (q (q (w 0xeec0e68171035e 0x35c44d88470f9e 0x3e46738dc107fa 0x11a4048832d0252) (w 0x12a41e2832f08a6 0x3bc41088806813b 0xeec06340bd8fea 0x15c02f8801172e)) (q (w 0x20147e7812f0252 0x27604e80bd065a 0x35e2048c0910fe9 0x2f67e680d706b6) (w 0x110c3fa8091100a 0x24600e809d003a 0x216c019c20b0065 0x228a04ec57908a2))) (q (q (w 0x15e4778809d0066 0x31e844801c8067 0x1f3c34b828b029d 0x12c59b916f0976) (w 0x226c4238877039a 0xf1401987f5018e 0xce1808091003a 0x2bec04e8a9f22cd)) (q (w 0xff2025c01d100a 0x17b406e84d70d72 0x27ac8b3409d8b3e 0x143c49f40c78032) (w 0xff421385650b26 0x2742a280dd0c52 0x210c063859f0bda 0x5541e28afb0032))))) (q (q (q (q (w 0x7402587f5100a 0x1fec048803302b2 0x114406d885a8067 0x12e00e8ddb2042) (w 0xca048c8d3109d 0xe446b2404b8096 0xd6c09589e301f2 0x19a04ec0691f9a)) (q (w 0x12a033ce0f01f6 0x372a019c0331c02 0xe45fb404b885e 0x31e17089308073) (w 0x25940638519174d 0xd7401c84571b96 0xe65fb830b22ce 0xce18780331009))) (q (q (w 0x115c22f8b6112e1 0x31e3d7906506a6 0x86c7a983cb0ba9 0xbe48dc830102ea) (w 0x4bc02b916f0c72 0x18e42bc80c704b6 0x36e31c825a81af 0x35e01980d70039)) (q (w 0x2c6c29d8fcf0159 0x21da056c4a9100a 0x115c10d40dd95f6 0xd8c0a882911066) (w 0x56405680dd22ce 0x31c31c85c720d6 0xec2e8414f8af2 0x36c0a7403b8b9e)))) (q (q (q (w 0x35c019801d0ff6 0x246048888281af 0x53e22880191091 0x35e18780d7100d) (w 0x6be1ce81b70ba9 0x2b432f803901b9 0x171c04885790616 0x117c73640399eaa)) (q (w 0xe41358e1515ea 0x1c143ce810d1f22 0x36c148873d0e7e 0x6bc7aa80690256) (w 0x201c2bc80c70c72 0xc3c06b8033003a 0x256c402401d83e2 0x763a9801c8067))) (q (q (w 0x211201cd06b0f79 0x3dd2056c4510032 0x7440140c78d1e 0x24c4794890c803b) (w 0x27bc46e830d1516 0x35e17d8399073e 0x6be20884510fd5 0xc5200ec01d0fa5)) (q (w 0x6de14d898d0636 0x7567e78c232135 0x1a4434a83530075 0xbac3fe403b8c72) (w 0x59423381948417 0x21bc010886c82cb 0x84610587f2832b 0x2012170c4851009))))))) (q (q (q (q (q (q (w 0x220a18ac01d1b02 0x84418a832d95be 0x12fc7058b1c865f 0xcc606e89c110a6) (w 0x6ac0fd828f0f6d 0x286c198898d22e2 0xb842f8829b078a 0x7ea199c90102f6)) (q (w 0x26343e781ab051e 0x5ec199885922e2 0xb842f8829b1202 0x84400e832f1002) (w 0xe45bf91de851f 0x27ac25f40398a76 0x20ec13f850f0c56 0xa3c42388430072))) (q (q (w 0x84600e83c50422 0x2122147c03d0ff5 0xa3a197c83d0026 0x1a8c17742118422) (w 0x1db40fd88e5084a 0xbbe0e685f1051a 0x237c3db43338fea 0x17c5cb8f9102f6)) (q (w 0x4bc094805100ae 0x1ff40b382c50092 0x84400e88010666 0x23a43ff40498ff6) (w 0x247c77c89290ff2 0x201400e85f1039a 0x8440248801062a 0x4c43f40498ff6)))) (q (q (q (w 0x4c4414167913a 0xcc02442119146 0x6ac1c88adc8093 0x5ec1ad81eb13c6) (w 0x1a430e8a1b078e 0x221c648883e862b 0x197a199c04923d2 0xb148f488870616)) (q (w 0x12400e83150666 0x19c19843339002 0xcd614d848513ce 0xa4c00c83010661) (w 0xf1404e8315066a 0x7440083330ff6 0x223a149c8050092 0x124149801323d2))) (q (q (w 0x27414b43318ff6 0xcb41e28013062a 0xa4c0b382110662 0xc3c0198049003a) (w 0x216c009884e8093 0x19603281648527 0x59643d8013111d 0x299c370862515fd)) (q (w 0xbe41a88a8b0626 0x56c9118bb50616 0x7414688050fe6 0x10cc52b42978092) (w 0x82c14b87f4865b 0x109c49f420b8ffa 0x37413f850f1df2 0x741e280190072))))) (q (q (q (q (w 0x82c00e82e1064a 0x3c629d80f08073 0xc3c14780390fe9 0x15bc42340398602) (w 0x9fe41588048417 0x332206bc06d01ae 0x1c9437b875b00ae 0xdc36440578e3e)) (q (w 0x1a5c77785d31586 0xe640c682b90d2a 0x35b410e908a806f 0xbec77281031202) (w 0x3bbc36485d2852f 0x5c15c830d0d2a 0xe64000805f07a6 0xc3401b405f85f6))) (q (q (w 0xa5c1a0805f00ae 0x3b94036839905f6 0x35c036866704fe 0xde024801d0072) (w 0xe60be82191fd5 0x11ca02bc6af0ab5 0x2d143c381ed0b9a 0x41ac17c91b91822)) (q (w 0x91401c839523d2 0x1b8202fcf5500d2 0x29542e6812500ae 0x42341a383490f0e) (w 0x9145fb839500be 0x5ca02bd1e900d2 0x3fac01785a5127a 0x46e40a88c110eb6)))) (q (q (q (w 0xe45fb906b05f2 0x197c4f18c0d0802 0x1a401c8f55048a 0x199c147830100ae) (w 0x7601b8049003a 0xc3c16c8d4101b9 0x2fdc2bf830100da 0x20343d184010d16)) (q (w 0xdc00e8399181a 0x32e43b4401d8092 0xbe9118bb5193e 0x240200ec01d0fa5) (w 0x5840174037843a 0x288c21f8eae8073 0x193c1da81ab0d12 0xabc5794049923e))) (q (q (w 0x2f7471b40578232 0x3bd479183ce80bf 0x2774172842c81af 0x4666ec85e908f2) (w 0x210c41e8e9f1081 0x13cc50941259072 0x2e145c18b450536 0x327c6f182710cee)) (q (w 0x1cfc3b8873d0c36 0x1ffa0f6c7350e86 0x7b213fc125057a 0x19da0f6c2f90242) (w 0x86a098c61b0262 0x129c34c86d92386 0x40ec4d4813107e2 0x454f8271097e)))))) (q (q (q (q (q (w 0x6340ab81510006 0x1df414d89010faa 0x1cd43a1873f0ee2 0x2252098c7390e46) (w 0x311a14bc8870032 0x9c422d89310d5e 0x1d0c30d86710ce6 0x1b92157c7350e96)) (q (w 0x222216cc3230ab6 0xa5c15e889b0032 0xfc416c4125824a 0x49431b82af07de) (w 0x1cd43c5874b0262 0x1daa098c1ed0e7e 0x1e1c34c855b093a 0x1cac398872f0ee6))) (q (q (w 0x2eb44d4896f0382 0x1d1418f8abb086a 0xa420e0c6b1053a 0x4c40e081250c6e) (w 0x11845d1413183da 0x7dc35785550ce6 0x190425580bf17c6 0x1fcc55087fe8383)) (q (w 0x704400827f1512 0x4c411786d50cce 0x41a420288e08383 0x19045f181f70ce6) (w 0x408688d483db 0x1c8438d818d0006 0xae42ad87850f16 0x7b40928663084e)))) (q (q (q (w 0x419434886af0dca 0x8bc32081c106a6 0x43636a86670262 0xa6c6cb8ed7200d) (w 0x26a44b78f46824b 0x1cf464f922a8263 0x56c09082f90e7e 0x3fc58b8a228383)) (q (w 0xa6c76b890105da 0x1a5400a875683db 0x476b818906da 0x32437e40038006) (w 0x55c029812902a6 0x100433b82711d66 0x156c04d84070816 0x1cfc3c589312002))) (q (q (w 0xbe439c87350e86 0x26e4178128802b 0x16c20c4c5a70571 0x19dc0c48695056e) (w 0x19da13fc46d04e2 0x2c4059829f0312 0x55c02981530dfa 0x13ec1b7827f1d66)) (q (w 0x1b8c6c584f709e2 0xc00a83f10d5e 0x1cfc3be875d0e72 0x1cd43a1873d0e0a) (w 0xe17c8b4505f2 0xa00ac0190ff9 0x24443d40b38c7e 0x4340f680b28123))))) (q (q (q (q (w 0x54a059c1c1003a 0x12ec37e85310192 0x16ac02980b10252 0x9c43388eb302ae) (w 0x41a42158ed70572 0x1b8437286910d1e 0x1d0c5a283f307de 0x1cfc39a87390f06)) (q (w 0x21ba001c00305f2 0x2cc001405381ba 0x7408681c103da 0x3b5c5c38ca08163) (w 0xa6c05f83210372 0x32623581368167 0x1a443878ed700dd 0x1be412909907ea))) (q (q (w 0x2e14387871b11d9 0x26c03782330cea 0x56c6cb8bb5025e 0x19044ed80b30192) (w 0x200460a87f680df 0x19c42d584bb00a6 0x2ce2a580910856 0x4de3058cb50ce1)) (q (w 0x43415c80b311c1 0x1a3c35786e5026e 0xd4c83286910d1a 0x434058864100de) (w 0x10d491540b1803a 0x56c17c873f0c96 0x1d0c23582708167 0x186c39a86710ce6)))) (q (q (q (w 0x225a086c12105f2 0x734442886b11f6 0x2cc08641218326 0x21ac74d81a88167) (w 0x4360c981cd110a 0x168c0868125065d 0x2ce10881670166 0x244009814f111d)) (q (w 0x3bc47a841378422 0x3ec0ad814f825e 0x43340648ca501fe 0x484064c32f0536) (w 0x4dc059821102ce 0x168c08680c88243 0x2cc10881670242 0x1fd400e80b1026e))) (q (q (w 0xc6c17389ba8163 0x3267378c8a8167 0x43644b801310f9 0x1fda058c3010161) (w 0x2ea445d412185aa 0x49417c809b1de2 0x496480829b02b6 0x50c292809702a5)) (q (w 0x1f540a7871d1942 0x6e43578bad02b6 0x82425580bf0642 0x20e204bc01d024a) (w 0x312c092c84b05de 0x213c055883c8287 0x53c1e08142829f 0x1b5400e8803012e)))))))) (q (q (q (q (q (q (w 0x20143fc80b11002 0x152c4c389a8812f 0x29ec00b8c048287 0x242404d89d70b0e) (w 0x53e0ad8be70a42 0x54e3f980ab0fe9 0x211a0c4cfc70daa 0x624441885905de)) (q (w 0x200c40080971f8e 0x1ff204bc0b1003a 0x121443041899b02 0x1fbc3e341939096) (w 0x55c8b3835b19da 0x50c05f41a9875e 0x4a439c80f920ca 0x62402981a90faa))) (q (q (w 0x64c1d785f105f2 0x210a05fc8051002 0x50e44d88550156 0x62642882ef107d) (w 0x1fd471c828d21b1 0xebc0c482d5090e 0x2fc0a185f1024a 0x200c36a80970122)) (q (w 0x25e14780b1003a 0x2282058c2d50ff9 0x25a05fc8810026 0x114412640978602) (w 0x2134055883a824b 0x3ed453d8b968287 0x365c09780310a42 0x14ac696418982b6)))) (q (q (q (w 0x33453d818d0976 0xc47da8b971f22 0x328a018c129025e 0x26ec4d281ab0a96) (w 0xcc04b418d8636 0x25e00e87f68067 0x1fd20c9c0370065 0x7343cd86a32262)) (q (w 0xebc2f982150fe6 0xcc04b83011002 0x23cc3fd40338326 0x20140198193847a) (w 0x4bc0ad88888067 0x41b442a81e3024a 0x59c480818100ce 0x279c033412589a6))) (q (q (w 0xf0405840678536 0x40346cb41819896 0x324414d89e705f2 0x41b20d4c90117de) (w 0x221a0dcc8fb0356 0x32440dc885308a2 0xcc09281a91202 0xa3c0198067012e)) (q (w 0x2e8a033c03709a6 0x2e5c22c829f1ec2 0x97432088e30cea 0x3a9c04d8bb51836) (w 0x4966cb815b0382 0x4c26981890286 0x5ec1ad81a48313 0x23244eb84bf1082))))) (q (q (q (q (w 0x62600e8188834b 0xa5412391191081 0x20fc0d2850f0b16 0x69400a87f4834b) (w 0xc040c0818900a6 0x19c40080970066 0x1747fc4015807a 0x9940f789a3218e)) (q (w 0x214a02ec17d040a 0x1e4c0c4c8410156 0x200c0a180d50442 0x3e44009818100ba) (w 0x200404b830102fa 0x540338033003a 0x564028193100a 0x365c0ad8c1b01f9))) (q (q (w 0x3ec778899c8067 0x56c17c803701fe 0xa3c14d907b1b2e 0x1bc8a888e280bb) (w 0x36c0e087af046a 0x540ad8ea7176a 0x1740098153003a 0x468202ec01d002a)) (q (w 0x365c0b680f91b82 0xa3a033c32f0952 0x17645687fb00ba 0x1be0028f55051d) (w 0x1bc04bc30b0249 0x356002801500ba 0x3ee42580ab1071 0x3d8411a829d1821)))) (q (q (q (w 0x10243ca8fd9222a 0x166c76c8f911862 0x2dc0c481831daa 0x12d406a880301f6) (w 0x5402e81e100de 0x19c43540d5803a 0x784037800501aa 0x1fec00e801500ba)) (q (w 0x53c43c4067800a 0x25a037c00d1eaa 0x174033806f09a6 0x50a06ac01d002a) (w 0x1bc00680d5029e 0x7400a805d00ce 0xcc037809681ab 0x134c06a828e8067))) (q (q (w 0x29a401980aa812f 0x1bc04b89930416 0x7402e8067001a 0x2172019c301002a) (w 0x29a202ec85f00da 0x2be44304067801a 0x33da037c0b11096 0x459c0a88a9f14f6)) (q (w 0xbe439c829b0faa 0x14c14d803720f6 0x12c372409780de 0x29f446c8f5320ca) (w 0x14ac10e8a8b0062 0x2e5c7c88a7b0a32 0x3ed404d812905f2 0x5444eb4031825e)))))) (q (q (q (w 0x100410d404b802e 0x2c631c80db055e 0x1abc67c84011745 0xd4c3d788e30d1a) (w 0x2c606d80b1046a 0xc2d5823111c5 0xec15c80b114fa 0x55c0a9863901b6)) (q (w 0x134c36a803122ce 0x1bc02982f9012e 0x1b400280dc8007 0xc018c6570122) (w 0x2cbc55485d48007 0x12ec28c852b1516 0x174201dc0cd14f6 0x1c0c349873d0c8a))) (q (q (w 0x306c23b803b1aae 0xc2c094812f0136 0xfbc1b8403b85f2 0x1cf45a2875b1026) (w 0x6c48248352812f 0x54c0258639012e 0x1b54269803b22ce 0x14c17c830b1eaa)) (w 0xee001803100de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,42039411539757891367455280971844485145),(2,16980287575),(3,12953264180),(6,2089172),(9,2089175),(10,684615319926775833),(12,139103321989303),(13,17114726612),(14,10201145397),(15,64987621806386135186079777),(16,7933054824773782511656),(17,968374536943902772),(18,8892371093253386739908),(19,190087290032197972584605931064415902693570480423698472),(20,127008962437172),(22,1013416031312281672),(23,1824027674583572512),(24,1139528361791193152),(25,9334737116616624349209),(26,26391030841349),(27,3691421741),(28,1824027674583572545),(29,42039411539757891515137324351362605081),(30,1761406),(31,70124560519167615516966952),(32,6751837129488111837209),(33,69218936232256553249595444),(34,13825794191),(35,1135007165279797272),(36,4888635188481680117185103712935989),(38,70126183936238790938525736),(39,968391031631585332),(41,954831297166606400),(42,824226905892225049),(43,968380035039068307),(44,968390481539768373),(46,117661972889672),(47,76473450461726245939503317),(50,7933045760948068098065),(51,14363033726),(53,391843406902665221),(54,712789),(55,9335020892321349173312),(56,100609676443681),(57,1144030862041161821),(58,76472417322445533625852039),(59,84121834545192),(61,110510113611816),(62,7379382232158222712856),(63,463910896545333255),(64,831933489058313194882934046736),(65,84121834528808),(67,72846082571934868997980200),(68,84122371432488),(69,72846340961481333920702609),(70,110510650499112),(71,110511187370024),(72,963838496421363776),(73,495228912380657396922425835560),(74,7379346223155702169641),(76,8412152194057900466201),(78,76472860093849487370690585),(80,118209782145048),(81,58336574326528726195109951),(82,539804728798110070748749037703),(83,38084963779533401053650969),(84,8892371098751414689945),(85,9372085506265330876488),(86,1139542662221144176),(87,648580475258576928),(89,2576118579078961000194774382510120),(91,132506520821961),(93,532378599941109787018038116406),(94,5132006767729173024900932979572761),(95,131949851967574),(97,9408875411621320851508),(98,1062976521021718568),(99,67626743799881),(100,70126220946840323301646472),(103,97926681120450758465617924),(104,27808467073957205939494936),(105,532377689667644336195435233305),(107,572025877454987332),(108,95043005402821493411954407837911363123871024156958726),(110,1013426472713093184),(111,574473094933189306742979231876),(112,84122639949876),(113,959350843269783592),(114,117107988783156),(115,84122639835188),(116,1031442526463271045),(117,314473646348316744244521140240),(118,117107988668468),(119,1035927981732978729),(120,9335137992517187461333),(121,1139534415212847257),(122,1013394038865403944),(123,7933059324530891366535),(128,9335133488910176878647),(130,15033565217),(131,869295340913229876),(132,1044926384022028328),(134,125352782102614),(135,563012082338471968),(137,968374535937269895),(140,631422266339602931684231151657),(141,968374534258720808),(142,9298113859840010592280),(144,123709488275528),(147,8523427204579470811176),(152,252558508393802167011382542340),(153,90170222338100),(154,110510717607976),(155,7121010734181099683904),(156,7933005263191407755399),(162,4685936913317500477465),(164,7933059328926723227780),(165,69827377766487),(166,572024230469443663),(174,563017030543646797),(178,123153758814294),(179,126452293746774),(180,4686035998007196393489),(185,11953940565911115702309),(186,14942191492716252307462),(187,124801348304932),(191,309518863434079988981044748329),(194,8449622218285445210325),(195,123157516820505),(198,574474001627490926632710365237),(200,95118829191208),(202,67707668218673696745103400),(203,90718635196456),(204,596759038729724023150413791284),(205,1040457422299242536),(206,7933059328929608966184),(207,125905692565556),(208,1026875694917255192),(209,125905155432500),(211,1026915284114505769),(214,1819510878669037617),(215,1013416029232005144),(217,4686022496002326732808),(219,172884047721936259633470124597180266618920),(223,70126220505415531740192793),(225,1031430429822074932),(226,100617059360808),(227,96218475716648),(228,127005338427432),(229,100616522227752),(230,127005875298344),(231,127004801294376),(232,33853944789815585354924076),(233,8523364146486898270248),(234,9335083949321189236919),(235,819750800901324841),(236,1035927981531652137),(237,14228103261),(238,80274080735272),(239,1416249785051858071799064684793700401908359192),(242,954846692275626008),(243,77077913371533560258298049),(248,2089046),(249,345768926515670411449171898812971581571112),(250,1049422835011190824),(251,4685981945464275509295),(252,792724804889280552),(253,1044931881714614312),(254,8560081975006121230376),(255,4827787959671241677736691741655065),(256,1044931881714384936),(257,1044931881580167208),(259,9335083938325132804136),(261,117659959001142),(264,138546921832534),(269,279807697290302658488111005712),(271,9335137994716412043477),(273,9372031484513433788581),(275,125908377215129),(276,7933059328928937877544),(277,123708011151415),(278,76473450466227646342176944),(284,5132024102819174781986969403130057),(286,126458199507046),(287,76775312950215533928046745),(288,8892299031260832145448),(289,8892371091604052189382),(290,572013780679335944),(293,8486470648441458442281),(296,8449622218285310992597),(297,9408924972660919164967),(298,7933045821426577326212),(299,807162900397206027469699883031),(301,7584202797),(307,62129789476909),(311,4685981937217938071569),(314,1480759518735630159382039777918980),(315,106114751782952),(316,97318524297256),(317,959356889577062452),(318,631422266376505425373113540633),(321,106114751766568),(322,1572989),(324,70126183859674299409661992),(325,106114751537192),(326,132504104607784),(327,1032278),(329,105561572687936),(330,139103322095820),(338,51131653275696),(339,12282388532),(340,12550823988),(341,314474552268048816757071593516),(344,76472749413385050012778568),(345,8560329705974397984808),(346,968391031363395636),(349,11946721332),(351,97867541938228),(352,117108995416116),(353,11007066164),(355,4058747614811174461495),(358,38388006963242141405863958),(361,1013428127752904905),(362,123709488275657),(367,41875550220003123967808216567165026344),(369,9372031474061093404744),(373,572010483889397785),(376,8523427202930135433256),(394,76473450461726236207292441),(395,2064576),(396,4169356017261548478489),(398,572025879065534511),(403,33854018585813373099032620),(404,4648867771589467684908),(405,4612194978517702336585),(406,1139543212245155880),(407,100064014549046),(416,2555893128923655251886275522117657),(425,4686031508153813434415),(428,968378385771470900),(432,10268180532),(444,70126147164337935236169813),(448,68727664771117),(449,139104395952315),(452,8560302678328783478967),(459,34155733477834273908514848),(463,572025879065714767),(464,463918594066161671),(466,69521167687169557197676697),(469,130300651741281),(470,4685936913316292403225),(476,959377231817392261),(480,10134233113),(481,117659958190103),(483,1085497268072390852),(484,47832917008403),(488,6612318096553315727870111797805062),(491,37480722248666069948809260),(493,72846304058984337911480360),(494,42208100630148424231462375054489813152),(495,9335137999664482885833),(497,8449577176790337634356),(499,70126220870269782511984775),(508,224858517020718),(513,4612235519709502054470),(521,95669055684660),(522,70126147101307334279995444),(523,62128917282833),(526,8892253991962265321512),(529,905329638242435217),(532,3726625152293264719880),(536,1017933926738911284),(537,132506789388328),(539,38388006891179600975142974),(540,557140117747445742427292835873),(541,4169401049958079438853),(544,76775645023141755612635282),(545,10201079841),(546,69521167628613413709619240),(552,139103321989175),(561,8523364146484884848772),(568,33853465129440271045066768),(573,1013416029835567129),(574,123155503390753),(575,626470505592093525036348375080),(576,8486470664937689759878),(577,76170628539850149023260697),(583,123709488177236),(587,132506520821832),(593,51682885181459),(597,572024226576769071),(608,8302003219252859297939),(610,8892375595753301155976),(618,3800421132488084480022),(621,2535568621801959056138523656634372),(622,572019281391788079),(623,2292164853695851285129792976248857),(626,7932924192898811830375),(638,27203930345656096844718084),(640,9408924972111030395086),(641,14832582811),(642,9371954913972309246102),(648,1031441424602669108),(670,38386088290167302222250009),(673,42208120912557121041162610792547754119),(675,9408970013605063614672),(676,33853944789819433645621292),(680,15053106176229332672544),(686,122060220833990),(696,1026937826451808308),(697,7933059324528877953064),(698,55531042119757),(699,84122438541352),(709,1013428127551528985),(712,1148541614333436064),(714,100616924201000),(715,38388006967750691788636218),(718,596757224566015142690160705576),(722,37936372719621),(729,6778552365),(730,139104395993301),(733,69521536631058227958800521),(741,14905261975772955222054),(750,35738289045529),(754,8781695141206379520040),(758,128108608659496),(760,132506789404712),(761,128108608430120),(763,128108474212392),(764,8560320698773867495464),(765,132506789158952),(768,117110270533684),(769,12952436760),(789,76473450461726246140805320),(791,4685968447310448222249),(792,125906362728488),(794,16980295893),(803,34155475169369098644021280),(805,38085258954455229361668140),(822,563012082607079492),(831,4685968437415044980791),(832,628946386445513125418786996417),(854,68726725271643),(857,10268860468),(859,1085473625349718056),(870,968382781804560516),(871,7932775561465785278526),(875,10133643272),(883,14294900801),(884,117661972496408),(892,53332622876704),(893,216055242866692),(894,218254266122244),(895,12953444519),(896,213858904293420),(897,222652312633348),(900,9335137994716479037604),(904,68726255394893),(906,1416249785051858071799064795492179242675150872),(908,16980476083),(909,3350807),(913,3252517),(915,3350821),(916,572013784303329327),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,1040453574142926980),(926,222105241501740),(931,139104395993293),(936,130300651741269),(940,3252549),(941,3318085),(946,3318087),(951,13429788191944442880044),(952,224307217989731),(954,76775645023141755612635289),(956,8560320664683168890965),(957,3318097),(959,2555863417153749640113457493278761),(964,1139543211574468808),(966,9335137994714801275044),(967,1085494518957334568),(972,100615582801972),(981,72846230253995293899169938),(982,2064437),(983,572019281995890735),(985,1148518522240204950),(988,1015895),(989,69277621674030),(993,8560194582591139160104),(1016,125906028175412),(1029,9408303396187145691161),(1032,954863183070994486),(1033,2576138397605417973879515526840364),(1035,9663881238),(1036,139103656788055),(1039,139652204838999),(1042,572019281593229374),(1048,314474552710833739215743172652),(1050,8449577176787116400692),(1109,69827377741886),(1110,2072663),(1112,140200686117036),(1113,69825297276990),(1115,8892362092100639424552),(1116,463922444504735766),(1119,47832447057945),(1120,572024230469492798),(1123,572017629976780822),(1124,454914145603985449),(1125,117108257235078),(1127,1144020420439441581),(1131,2662693),(1134,572025877320769606),(1136,3542202753600629358668),(1141,689133215487361088),(1143,64987179143083960426365063),(1148,495452590437032015),(1150,8523364151435908800644),(1151,69827377872990),(1152,3691421732),(1158,69827377872958),(1159,33551454891329966674599942),(1161,1031430430359216180),(1162,37783101264014815430705177),(1166,1044961021926613044),(1169,572019281995743270),(1176,3320765255823988736044),(1178,14295392308),(1179,968384434159108228),(1182,1824008432324231172),(1185,132503634845736),(1186,64984448741187540274831401),(1188,1044947826982305928),(1189,8892267502764704342056),(1192,571992890495336480),(1193,684615318920396824),(1194,140200551833772),(1201,4685765758937326682129),(1204,1031422181471461428),(1206,8449577165794013380660),(1207,34088551882759),(1209,2089338270595290063989420543066116),(1210,53332421566486),(1211,981901830849675412),(1213,116560447070262),(1214,563012082607030340),(1215,118207768879236),(1216,100615582834820),(1218,117661972742198),(1221,4612122914325856264217),(1222,571992890495352870),(1223,14905541204448282861600),(1224,2287643987311497232388),(1225,117661972824128),(1226,38387195238940657437827113),(1229,563005483926495240),(1231,76171182117838041390874820),(1237,50583239729157),(1239,486444291267928132),(1241,454892702644117542),(1242,869295345074798742),(1244,69827377856604),(1247,6510256210),(1248,8412616123095850721344),(1251,20771662165439751099645084773223088172),(1252,140202833617041),(1254,6752301054681798467624),(1257,12885696545),(1264,3579060193706555678737),(1270,68727664648261),(1272,12282265652),(1273,70126183859667699789512744),(1275,8892375573758436868136),(1276,569519521387268814209994252329),(1277,4169401049959085973529),(1279,508960089106333764),(1281,68726725247061),(1282,968391027806224436),(1286,959350843336859688),(1288,84121565429800),(1289,53332622934041),(1291,122602056810528),(1293,1139543212379906212),(1295,8781695141208057897161),(1297,30240126844950),(1299,69823399006939383589814312),(1300,391851654649405462),(1301,563017031214735452),(1302,572017630178107414),(1303,118211594076255),(1305,7859213776699468972072),(1306,1126024165952250003),(1307,69521167687169556727668870),(1308,122060220833942),(1312,125352715100269),(1314,131947905556553),(1317,118211795779732),(1321,83569393967159),(1322,328789163828887577),(1324,954846694020915332),(1326,139100100599860),(1327,508946894765105169),(1329,8389304402),(1330,139650863194285),(1332,139652339761278),(1334,495452588758982663),(1335,1040455223679312073),(1336,118210789040275),(1338,508966136890007593),(1340,495452588557656105),(1341,6174711827),(1343,2761029),(1345,109413689344135),(1346,1031424929914322984),(1350,8892371075659052679208),(1352,968384433085481113),(1353,91819959591047),(1354,626466878298031200566765748248),(1356,125905154768936),(1357,1085491219684565152),(1358,589329282504212405109125357576),(1359,37936842579973),(1361,8560113500202573299752),(1362,87971199107205),(1365,16845537332),(1366,132504104657056),(1368,4685972942113311342617),(1369,131400163344478),(1373,69826370822199),(1374,454916894383054889),(1375,139105000104165),(1376,8855473099851636269140),(1377,463918595878494230),(1378,1044962122310688903),(1381,122604070346814),(1382,572025879736934494),(1383,15235055668),(1384,124805576818740),(1385,968391031027605556),(1388,53330676531248),(1391,2072790),(1392,3320765255824458498092),(1393,508966136420106257),(1394,1139543212244238376),(1396,34155475169369098644045873),(1401,869295345343234198),(1402,572019282331623472),(1408,139104060407931),(1409,12282134580),(1410,120960574332980),(1411,1148524020133707828),(1413,76473450493252543580897332),(1415,8892393618947298459688),(1417,9664471073),(1420,8855337958878606925848),(1425,2064449),(1428,138553900974145),(1430,1148539959025000470),(1434,572025879736918108),(1436,9408924972110761697320),(1437,34155881069802362142638084),(1438,117660630098006),(1440,572025880340996204),(1442,2361467000100808409132),(1443,1085494519158644788),(1444,123708011634812),(1447,67625804152854),(1449,508929300297359377),(1454,11946467380),(1455,76171182117838041390915780),(1457,563009333827960868),(1461,572025879736737840),(1462,56631425687559),(1465,4612091385279905480750),(1467,5608247083309310836769),(1469,1787959290313760772),(1473,69825498669118),(1479,138003139313814),(1484,1148524020133584948),(1485,69827377897573),(1486,122604070322238),(1495,68726255427657),(1498,69825498669088),(1499,572010485097603104),(1510,13221855373),(1512,117107988676660),(1518,1085494519158989007),(1521,69822679752751),(1522,3726625152843020312601),(1525,572010483352526873),(1527,30239321432071),(1530,328785314934104086),(1531,40134926139417),(1532,981902929958609095),(1533,2576143337577404545406726624821264),(1536,33853243727977340482420752),(1537,22542136057873),(1541,62129655373895),(1546,1040453574143418569),(1547,572024229395554336),(1549,22542136057861),(1552,4685936903971114770473),(1553,118209782145156),(1556,68726255427661),(1558,3800358072196287201305),(1560,59380540940324),(1563,33853944789827131569438764),(1564,11953868506667541897220),(1567,59380540940356),(1574,9371846778641910595609),(1579,8191322758106854899847),(1581,106113677393944),(1582,70126110207819738898407560),(1583,118203875909655),(1585,1044945627757215825),(1586,1085495067505197165),(1587,563003286044188704),(1590,70126147164364874680680500),(1595,50583642480708),(1596,139104060407995),(1599,117111142899764),(1600,34088820334614),(1607,8412674679794329354372),(1609,139104396026043),(1611,1139548160852967598),(1612,8191322758107861549202),(1618,4648867767190884286486),(1627,968391031362986036),(1629,1040453574143320214),(1630,70126110207819738898301060),(1632,8892375589155761168519),(1633,594281344819589377503037358216),(1635,70126110207823587592184006),(1637,463901001410486308),(1644,1040453574142902404),(1645,77078319244940828349309135),(1648,584376917884796161216939851828),(1649,1144046262788169902),(1651,123709756727446),(1652,463924644064911433),(1653,563005485335814217),(1655,120960574447668),(1658,463924641380319239),(1659,2089231806845254059076751080964100),(1660,56631426162767),(1661,563003285440143392),(1668,123709890928846),(1670,53332622876737),(1677,1139548159779528865),(1678,8855446084306689687696),(1683,55531511914569),(1690,38387453493360987906490416),(1691,999917328870596761),(1692,508960090515644448),(1693,968382783818088601),(1696,14295203927),(1697,1040449725718257799),(1706,62871263855890825760309384),(1708,70126147164364328548991125),(1712,508960090515800137),(1713,1085497268072390820),(1714,118211795796118),(1721,1031445275377049801),(1732,70126147105815334437290036),(1733,6376087637),(1737,68725986951193),(1740,53330676228118),(1741,12483657775),(1742,1085491220154384585),(1743,1085494519158907076),(1744,4686036006805437079607),(1746,1148555360108077278),(1748,7933032307332046069895),(1750,1010196855121254340687550840876),(1756,574468863618817452035002777672),(1757,8707908163812835532964),(1758,1139548160047939789),(1760,118211594543254),(1765,3542202751401538994252),(1766,572025878461554743),(1768,122060220809351),(1769,999917328669024391),(1770,9335137996365948010660),(1774,40133852315665),(1775,4686035998007800373303),(1776,1139528917520589001),(1778,70126220505415531538866201),(1783,8449622213886123122823),(1784,572025879736934462),(1788,968358592548855860),(1789,1013428127551135879),(1791,4095609582160590848076),(1792,40136536825881),(1794,572024230267854903),(1798,571992890495352854),(1799,571992890495377430),(1801,122060489285767),(1803,1040449724912705683),(1806,508960090381426753),(1810,990910129816936500),(1813,120410952876127),(1818,968384431541919879),(1820,8892371100951109099721),(1827,139653010940109),(1834,70126220505428727356121113),(1840,38387564164811084083363872),(1841,38386715538020300621275180),(1843,508963389318815791),(1847,123709689569481),(1849,999917328065290393),(1850,4612235519709502054408),(1854,1572917),(1857,68725987065921),(1859,98531217821736868141146180),(1862,572010485164662857),(1864,38388006891177951707627582),(1865,9335065929424986906676),(1866,8523364153085175996551),(1869,118209782268051),(1871,1071983720276877513),(1874,4686022496006085025847),(1884,8449599694789079015572),(1886,4685981958109330333737),(1889,4685981958111276490793),(1892,8523364150336397279385),(1895,8191322725117210673190),(1897,1139534415213011092),(1900,463893304023654407),(1901,463901001746030614),(1906,463918595274121235),(1910,62129655373872),(1913,47832447000584),(1914,69827377619015),(1916,139103322218702),(1918,1753300),(1920,117108257234996),(1921,4649011904371877331020),(1922,116561118470228),(1926,100062068400153),(1927,563017029335531597),(1928,88255274414892394825711620),(1929,1031424930250530868),(1930,423386197419933721),(1931,117109934989364),(1933,100616455241780),(1936,1008887686834339892),(1942,37783101318056913930887174),(1945,307043285955912527111399260236),(1951,38386900045993434027507756),(1952,123709689569425),(1954,1080990362929848399),(1956,1144037465621504206),(1957,76775054691298201841582230),(1958,1031444175731146949),(1963,508967237542551600),(1965,495452587550908438),(1968,55528894382121),(1975,999917329071923353),(1977,572025879736991852),(1978,55531042127945),(1979,1031442526463230085),(1985,1031448024424554697),(1986,990909029500002437),(1987,8560320698774203703348),(1988,124807321968794),(1992,3557064723),(1994,896316941429547060),(1995,968384431541919796),(1997,1071984270166999175),(1998,391853303446970393),(2000,968374537145335961),(2002,463901001410486280),(2004,1139543209829204020),(2007,414377900197355526),(2009,28715419661567709145317420),(2016,1040449725516685447),(2018,968374535937269896),(2019,53332018651161),(2020,572008833883758630),(2021,391851654649405465),(2024,8302003220901925413017),(2025,563012082338439193),(2026,4685936913316963606569),(2028,6778798125),(2029,31131795439656287464644612),(2030,436884902143983641),(2032,309519165702405844644403707944),(2033,68726725238869),(2036,463904850170945558),(2038,572025877454987272),(2043,4686036006804967137335),(2050,8191322699277344890918),(2052,27204041026120537021349913),(2053,563005485268770889),(2055,572024229798355023),(2057,68725584339012),(2059,454917444138770437),(2060,2576175538829759720132764454305838),(2062,69826370871355),(2065,360328106927792153),(2073,62129789599789),(2074,68725987065881),(2081,572019281995808830),(2087,508963389520404559),(2090,532374972646880869498979876889),(2092,436884902143926289),(2093,21104030036376312445122396702735024172),(2096,9335137994716411928752),(2097,896316943107244164),(2099,30240126869509),(2103,38085775490320789081276492),(2109,572013781216280623),(2112,139104327958615),(2113,97314363261008),(2119,1040457422299799716),(2121,123708011577497),(2122,9298194932881452474438),(2123,37782363340203724858834988),(2124,572024230469156911),(2126,4095641094161963606038),(2130,76775645023141755612676297),(2132,68726725247027),(2134,27203967257159742351622150),(2141,140195182403647),(2143,72543998749481113613574161),(2144,17114562684),(2145,7674750865953166647431),(2147,216195324518277127),(2149,255041643134230372695291396100),(2151,1148518514588811287),(2157,1148518522239320087),(2158,53332152868889),(2186,53329065615377),(2193,1736791),(2202,2751668241),(2205,100061396803607),(2206,10804731926),(2207,5704925261),(2209,1139543212245393585),(2210,139104395952302),(2218,14942245545809868374022),(2234,16980386011),(2241,571992889958408224),(2247,70126220505421030774784055),(2256,139103053717710),(2267,27112513582),(2274,88512363937800),(2276,69825095983126),(2277,125348016988201),(2291,6715263401312416636937),(2292,53331213230105),(2303,3800421132487614603289),(2318,1035911484024823841),(2321,53331481927712),(2322,1819489987276906528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5447ed89731365 0x405c4648f611f22 0xbe401d81830b36 0xc403780530616) (w 0x4dc14940038006 0xc426980030077 0x1b9434688f88007 0x12e18d8e051026)) (q (w 0x7401983010005 0xb5443c4003802a 0x56009886b111e 0x201200ec06d051d) (w 0x4c43540038006 0xc3c001403390be 0x14e00688788007 0x20e2037c5f71b75))) (q (q (w 0x1fca04bc84b005a 0xa34344409b805a 0x20f416a883a8163 0x213c16a884c819b) (w 0x1fea066c0cd005a 0x336c68440d585aa 0x36e2fd80b71b3a 0x1fd207dc00d100d)) (q (w 0xc3e940fd805a 0x3fe03689528007 0x4961c482490cc9 0x429422084b105a5) (w 0x3b6c62f8a78826f 0x316c2c841439d86 0x54e1469092829f 0x151c6d2416d8006)))) (q (q (q (w 0x5b60b687f482fb 0x5b20c0c74707f9 0x17cc064416d8602 0x5b440140c9811e) (w 0x9c16e416d8ffa 0x3a6c07a8fa11a76 0xc00981cd022e 0x32653780c8804f)) (q (w 0x199c1a180270fe5 0x9e3fd880102da 0x32401381b70fed 0xc0b688010606) (w 0x3cc40240278ff6 0xc013830f0fea 0x9e3fd803d0ff6 0x1ff207ac68f06a5))) (q (q (w 0x15a40be4027804e 0x143d6416d88f2 0x1b43fc802702fb 0x5b42804189804e) (w 0x4ec071813e82db 0xdf423140e38006 0x17cc1d78e950f86 0x289c09e413b8ff6)) (q (w 0x232c3f98193822e 0x350c4658192834b 0x6a60be87fa8327 0x17c43c4804912ed) (w 0x15cc46584a9051a 0xc73e817d0ff6 0x161a024c30f100a 0x1fdc265850f148a))))) (q (q (q (q (w 0x15cc465801f0363 0x62402481a90952 0x4ec0018e7d0b8e 0x20da024c17d0006) (w 0x69209dc84f0326 0x12409d81a90ae6 0x126001830102fa 0x207c6ef806d1099)) (q (w 0x171c0c487fb001a 0x31c43e413b8092 0x5ec0598a1b0956 0x463c0ca890105e6) (w 0x264c534831b05fe 0x17c409d880500ba 0x171c0c48579001a 0x137409840c78092))) (q (q (w 0x42042a983c90876 0x24c2098c31b0312 0x209406c851d03ee 0x65444080d108ca) (w 0x26344b78b830262 0x29a418d82ff1c1e 0x264c09d880500ba 0x340018123018e)) (q (w 0x171c0c485790536 0x8ec69a405d8092 0xbcc0fe80b304b2 0x21b448080d102f6) (w 0xbfc4c6918f0356 0x17cc4c98a690636 0xc091805d011e 0x12400685c70312)))) (q (q (q (w 0x2ce01e805d8536 0x17cc1d7818d0fe9 0x624024805d0042 0x3bf202ec0b30b8e) (w 0x51c7c440b38092 0x330c1098a1f07f6 0xd34146828319c6 0x5ac08482030392)) (q (w 0x1f0c65e81410056 0xebc4a48c5d198e 0x49c04785f31c2e 0xc02e80b30042) (w 0x342e381890af2 0x74c3f9402b8092 0x12401580b30042 0xae00185c70312))) (q (q (w 0x3bf2017c15f005d 0x67400140498352 0x2a7c37e405d8092 0x1a4c25f873919ea) (w 0x26fc01b82f914f6 0x41ec02e87f90a42 0xde01588010536 0x2f343db80891aa9)) (q (w 0x161c467845308ce 0x7c0d8850f051a 0x232c3fb84cb1496 0xdc01084a90ae6) (w 0xc73e80490026 0x227a00fc049007a 0x1ff201bc88d02a6 0x176001880501e6)))))) (q (q (q (q (q (w 0x39f400f830f0092 0x38ac5fc401f8fe6 0x5e428286f9083a 0x45c00982410ff2) (w 0x23c7e281550452 0x15e4024801f0006 0x21cc27288748113 0x7c11481170056)) (q (w 0x26fa059c0030092 0x1be42a58d370932 0x3f140aa80890166 0xc024801f011e) (w 0x2ce18088ea8113 0x7c08b808f0112 0x2732044c0490006 0xe340bc82790b72))) (q (q (w 0xab472384c9067e 0x72c5418f491546 0x35945068dc1088a 0x38c51b83a51ede) (w 0xac2bc80210952 0xc00f81170026 0x16ec2bb40c78092 0xc00f81170056)) (q (w 0x31c3fe40d18092 0x34405940d98112 0xc00f811701b2 0x22604480c70092) (w 0x134c04483010525 0x88c4da40898092 0x17ec2ce8203038a 0x2ce08b808f051a)))) (q (q (q (w 0x2cc40180af0ff1 0x4c11484231626 0x7c00181170056 0x28da057c0890092) (w 0x8605780210ae6 0x7c024802b0006 0xc3c01b40af8112 0xac009888b03e6)) (q (w 0x22400f80490006 0x134c057802709ca 0x124001801f022e 0x3f1404780d0804f) (w 0x7c024800302de 0x8444740378112 0xac0018037004e 0x22400f80490026))) (q (q (w 0xf9421f8f48803f 0xebc60a837d1f0a 0x9e7a484ca8043 0x385c125402b9196) (w 0x7c0018085001e 0x1260428462806f 0x1fe483390cb137d 0x7c0018123036a)) (q (w 0x134c00182270fe6 0x2268e5801e810b 0x7a042c0850fe6 0x2002057c6390286) (w 0xe3a042c7fd010a 0x391c2258da91d3e 0x45474a8cd90a0a 0x5da059c3af0012))))) (q (q (q (q (w 0x6ac3ff85e30306 0xd6c1bf80f91446 0x17bc12183e90a0a 0x3c01083af003e) (w 0x4c05980491c2e 0x2af43fc40c78006 0xc00987750ffe 0x8406387fd003e)) (q (w 0x2cc0248e17001e 0x2143f980030026 0x200c05788008043 0x8407987ac8093) (w 0x2ea010ce7d0006 0x12a407b83b9006e 0xc08b8e7d058a 0x2ac2728800806f))) (q (q (w 0x45c73e83c50f5a 0x21600980210006 0x39f4001816f1521 0x105c0558210815f) (w 0x223c03987d1061e 0xf1400984d3010a 0xc08b8e7d0846 0x8fc01080af006e)) (q (w 0x4c0018021015e 0x3e42a184808043 0x4c00f8edb0112 0x39f43c4800301e6) (w 0x16201bc8010042 0x1ff401b80858042 0x39f4001880501e6 0x134c1478049061e)))) (q (q (q (w 0x9c51c40378fe6 0x3f0446580131b82 0x9e00180370952 0x44400780e92395) (w 0x12a47e0801f004e 0x9e2bc8003006e 0xc3c013805d1cf9 0xc3c73e805d010a)) (q (w 0x370401540278fe6 0x45c2548f6f01ee 0x4c001857900b2 0x1ff401380211cfa) (w 0xff404f80c08057 0x3a6c1da8287008a 0x3d04538824b00ae 0x4fc0898095001e))) (q (q (w 0xac0b78ce7154a 0x45c73e8021003e 0x1fea001c003004e 0x86001801f9a82) (w 0x1ffa001c0030ff5 0x82013c7f7044e 0x89c44b4021861e 0x448c001402b90d6)) (q (w 0x2b446ea40038042 0x860018a990866 0x46da01bc31b1289 0x1268c180458072) (w 0x201c013c161004e 0x168c01087f50026 0xc40280071e02 0x3c0451982548043))))))) (q (q (q (q (q (q (w 0xc41a84a9044e 0x223c01b888880af 0x17c0108851107e 0x15c00985371d26) (w 0x1c4028e252342 0xed436640218006 0x387445040599f82 0x389428780270056)) (q (w 0x161a013c0030026 0x212c42b846513a6 0x1c712850f004e 0x3af444440278006) (w 0x214441f888f1116 0x1c2d18021004e 0x16402b8e93044e 0x20d44028e252342))) (q (q (w 0x2c0c00180130952 0x1bea010c0031e02 0x1c543898263006a 0xe7415080cb0216) (w 0x3084322898d05a2 0xc6c3178643036a 0x86010801e804f 0x84c015c0030861)) (q (w 0x2f743c788b71e9a 0xd6001859f168e 0x16618d81590a79 0xdec2f58b5f1b11) (w 0x3a02ec0030b3e 0x106c16f8935158a 0x17b4062819b0bf2 0x17e0018a990b3e)))) (q (q (q (w 0xfa2021c0430385 0xf8c2fb83b100f6 0xd2a042c00306f6 0x11f4044c039035a) (w 0x11fc3ed40958636 0xd43f187e7012a 0x4c3f68a99043e 0x143f080850fba)) (q (w 0x3e436740958006 0x27e31c831b145a 0x2e0c23e92230c8d 0xc6c3f487e3104a) (w 0x1f8400987ed0fb6 0x6146e840ab800a 0x2be769853b17a2 0x143f084a90156))) (q (q (w 0xbc10d40ab8006 0x1ebc55d90330e7a 0xaca017c4650c72 0x2f4401787e70bda) (w 0x6bc3f182c3159e 0x2543f480ab0686 0x1f7400987ed1532 0x201400287e1010a)) (q (w 0x2a12017c0030042 0x1f6404ac11b17a2 0x1401087e1005e 0xafa017c003100a) (w 0x2143fb40ab898e 0xc05586d08177 0x10cc6ea869b0d46 0xc54c861d161e))))) (q (q (q (q (w 0x1402c828e8157 0x30601780bb100a 0x1ff4063c4510fe9 0x2ec40282eb0197) (w 0x7e2068c0c1005e 0x7742a580f918ae 0x3c69c81290516 0x194076815b0fa2)) (q (w 0x2fc01d82c10586 0x2ac06080d10526 0x2a6440280050176 0xc00984a9005e) (w 0x1960018094805f 0x1614730825f0089 0xc422846516ee 0x114057883e808b))) (q (q (w 0xc002832f0952 0xbc03287f2808b 0x1f4a017c8050c6a 0x44543db40658042) (w 0x37841bd83e300ea 0x300a04ac7f70006 0xf8c03a87c7020a 0xc16a8de106f6)) (q (w 0x3940c282b080eb 0x1d44308ed30a76 0xbc4028065012a 0x3b44b640758006) (w 0xbc8f48064812b 0x56c06940ab80ea 0x1b4c34d8ce0815f 0x30b40bd8abf0e32)))) (q (q (q (w 0x10205dc0030c3a 0x244c1a840c18006 0x20fc06088512286 0x87c18a88890176) (w 0xbc03a80650156 0x32a05dc003100a 0x1d4032880500b2 0x10402240cb8156)) (q (w 0x75442840418006 0x3c82020c041106e 0x116001883f012a 0x10402280bd0159) (w 0x19405580210196 0x2ec402802f00ea 0x8404e81648043 0x1403a80650156))) (q (q (w 0x7e00f802f100a 0x384a010c0ed1eed 0x4cc1fe800f09fe 0x2a6402b8e25106a) (w 0xbe001804f0006 0xa2410181710125 0xa3454d891d03f6 0x21454c80350866)) (q (w 0x16fa017c003005e 0x180a020c607159e 0x39bc6c440458006 0xc1bd85f71f06) (w 0x196184801e80af 0xc1b040758fea 0xc00380748127 0xbdc07540958fa6)))))) (q (q (q (q (q (w 0xc6c7ee830702d2 0x21443340ab8d56 0x4062056c4971102 0x1aac4308f73029a) (w 0x1bc3038f728177 0x2b3418f83210176 0x2a6400f8df10c72 0x17c425406f8006)) (q (w 0x214430886517d6 0x36e2042c01f0d82 0x1bc042885f0bee 0x2b43338a990b46) (w 0x1fd2037c28f0006 0x21604a801f0156 0x7ec14481c704f5 0x10cc042828d123a))) (q (q (w 0x2160018a99058a 0x7c355900f1006 0x305a055c7fd0b8e 0x48c01a8085243a) (w 0x2ac00f86ab012a 0x2fac02f8856810b 0x7c36080851132 0x222a02fc0ab012a)) (q (w 0x2ac02f8889006a 0x21fc1d580c4806b 0x2a64055803510f6 0xd61478003003e) (w 0x1bc3fe8fd3003d 0x200a01ac095006a 0x144779405f892e 0x2a64219828d0406)))) (q (q (q (w 0x437401a406f8006 0x8201ac7fd012a 0xbc40140218006 0xd416280750ff6) (w 0x125c02b8866805f 0xa841cd890e80eb 0x3834514830705a2 0x1aac0a2831b1c0a)) (q (w 0x5b440040858206 0x2140538433100e 0x2162bc801f00ea 0x181c4dc8151117d) (w 0x7c0a28855018a 0x2152053c0031532 0x29c42d816d1016 0x1d4219806f010a))) (q (q (w 0xd404a802f1006 0x1be02b87f6805f 0x1ab430380c51651 0xfe431f878b0ab6) (w 0x37347028df12132 0x2a6436086ab0636 0x15e41478003003e 0xa0c154821280eb)) (q (w 0x5541a782bb04ee 0x3dcc308873d02ea 0xc190831f0626 0x18e453687f5010b) (w 0x1bc00f8a991be2 0x2d0203ac00300ea 0x1d440080c50c0e 0xc54c801f0d56))))) (q (q (q (q (w 0x39546d04075851e 0x1bc0a288010bda 0x22fa037c01f00ea 0x212c4e487c102ae) (w 0x89401f40a790d6 0xb043198c6d041e 0x17b406285f90836 0x2a6400f86c10b3e)) (q (w 0x3c0a01fc0030cce 0x2d3c20184a10c76 0x22e426a8ac3058e 0x1f2a055c1030732) (w 0x2ac44e88551392 0x1bc053803f1bba 0x15c03a810300ca 0x7c01a8579005e))) (q (q (w 0xc160402f812a 0x223c32681fe806b 0x2fea01fc0030bd2 0x30b47d28245042e) (w 0xdca02bc069036a 0x5c4f68f1111ae 0x3e9402b80b52046 0x1aac03481b5185a)) (q (w 0x2fdc02f40578006 0x1fec54d87fc80df 0x1be037815502b6 0x200a02bc05717ed) (w 0x398c82d406f80de 0x2ed44dc838105fa 0x168c60b810f0a4e 0x1d6037801f0d56)))) (q (q (q (w 0x1d4055c1210ff9 0xb3c3b0825680eb 0x184477a86950e6a 0xc847b985d50ba2) (w 0x6d46f88639063e 0x56c05540ad90fe 0x1bc056807580ea 0x143c82a40ab803e)) (q (w 0x12d400a8d7307c6 0xa3a00ac00306f6 0x1d43fd40ab8156 0x3ae203ac095005e) (w 0xf9c63684ad01ca 0x2d4c009841f0f8a 0x201c4cf85bd16be 0xdec84785eb02f6))) (q (q (w 0x2ac2cf80750066 0x25403786670d82 0x1d6001802f003e 0x2ae51c8ce704a1) (w 0x2bc09580f90ffa 0x1fec03780690952 0x1be04a802f00ea 0x30dc20289ed2045)) (q (w 0x1d635589b90702 0x1fda02fcf9d00bd 0x1b0402ec80100ba 0x7c1d6805f0cce) (w 0x2b629789b880bf 0x3e7402f40af8c1e 0x17e04a806f005e 0x3fa47ad90bb1e29)))))))) (q (q (q (q (q (q (q (w 0x212c0f38865036a 0x168c40180b705c6 0x1ba05ac10309a6 0x201a05dc09521ba) (w 0x200c269803f0232 0x2d48ff8801078a 0x1bc032802f0176 0x1eea01fc05f012a)) (q (w 0x6d47ad82d10c7a 0x1b0402e80b58206 0x17c00f809500de 0x3e74017803f0cce) (w 0xbe017809500de 0xfe00186c1008d 0x11e3e980030c01 0x1d202ec02f0fe5))) (q (q (w 0x1a47f68a130a9e 0x1be0ad891480bf 0x3dcc30882fd1689 0x2dca03acdf10c72) (w 0x6cc057831905fa 0x18c2057c0690d56 0x25b442540bb8006 0x1fec00182d50042)) (q (w 0x27c205ec01f0612 0x2d1411b81e902f6 0x26e4334866f121a 0x7c293831105fa) (w 0x24d408f40c58006 0x1fc444287b31732 0x48c0628293002a 0x364c0ad80bb054e)))) (q (q (q (w 0x200c3fb8003003e 0xad200ac49700ca 0x2f443d40c58006 0x2f443040c5818a) (w 0xa4a00ac015018a 0x2fd402f80f90386 0xc2d1852702b6 0x2ac0108c2280bf)) (q (w 0x8402188508043 0x1fec010c003054e 0x10e00f866700be 0x1d202fcfd300bd) (w 0x1f144e48885048a 0x220485f887b109e 0x10c02f802110fe 0x7c00a80690182))) (q (q (w 0x25402e80bb0052 0x212a00ac003005e 0xc33380b7020e 0x7c03780ba8043) (w 0x1ff403280211006 0x8604a805d002a 0x244c28890c3001d 0xc1bd8c7f054e)) (q (w 0x1947c18e6f0fea 0x863fb802100ba 0x2ab4021c15517ed 0xaaa02fc8030fea) (w 0x17c05782fd0622 0x2ec00a80210182 0x7c04a805d005e 0x5540618806802b))))) (q (q (q (q (w 0x1fd4001802917ee 0x2ec01080c1002a 0x26e200ac09500ba 0xc572401f8ef2) (w 0x33040bc8a928043 0x23c026810913e6 0xc2198a99024e 0x1a8450b84ee805f)) (q (w 0x58415482bf1ab2 0x454101804d1286 0x2a641ed852700ee 0x15e41a1802f0866) (w 0x27ca02ec003002a 0x17402fc00f0106 0x54099802f07b6 0x15e41a184331532))) (q (q (w 0x1044dc402f8006 0x5401787ed023a 0x8440284331532 0x5400680030ff6) (w 0x13b405c8d1c805f 0x134101811507d6 0x23c7cb820700be 0x2a6409981270bee)) (q (w 0x71c20940418006 0x1dc101810914ba 0x2844007405d8006 0x176001813300ba) (w 0x153c29282f515d1 0x1b9441285871eae 0x2b04232831b02c2 0x19642e88751076)))) (q (q (q (w 0x219c03ac161072d 0x22640b080888107 0x2e0c04180750636 0x119479940758636) (w 0x18e40b08bb52446 0x210c41c88451d1a 0x168c03280751022 0x1cc70e4075802a)) (q (w 0x5403a80331142 0x2014020805d0bda 0x15e401787fb1532 0x5400d83090006) (w 0x3a00dc7d3005e 0x167c70b8f870166 0xa3a017c0030bea 0x21ca020c5f5003e))) (q (q (w 0x1d643c885d004e 0x1d9a044c0371001 0x2db41d1810b0e36 0xb4432185c90546) (w 0x18bc0138c21131a 0x4892013c31b036a 0x84a04ac1610072 0x58402440ab98f2)) (q (w 0x5ec66588008093 0x201428f817f0082 0xbc3fc86670b46 0x10600a800d0af2) (w 0x3c49b811509d5 0x1c243c686a106fe 0xfaa057c0030266 0x4f424580e1126e)))))) (q (q (q (q (q (w 0x25fc13480510fa2 0x6d401b8ccb03d6 0x5ec0d188010006 0xbc2fa8041015e) (w 0xc2bc8015001a 0x9c147402f8fe6 0x25443240418cce 0x18746b1804102ce)) (q (w 0x1fc030893c8083 0x172c01380730066 0x1d40da8ccb03d6 0x2aa039c801001a) (w 0x1cc3158b0b0ca2 0x1874020817b033e 0xbc00a86671646 0x1fec00d87f30006))) (q (q (w 0x1dd4044402f8fa6 0x1f4c1478015001a 0x1063fd802f0036 0x20a039c0150ff1) (w 0xc6c5c18073012a 0xa3c017801b0082 0x6e3e980930fe6 0x2c8a017c5531d05)) (q (w 0x463c40c40418042 0x20642f4831b1faa 0x26146ef8805132a 0x10403384d3002a) (w 0x10600d801509a6 0x1742f685f700c9 0x2a6400a880500da 0x3440f802f0006)))) (q (q (q (w 0x9ac56c402f802a 0xc6c402908100cb 0xbc4bd881f1bbe 0x54006801b0082) (w 0x1fb46ef80fe805f 0x54006802f0fb2 0x1c4c9402f8036 0x1f4c001801509a6)) (q (w 0x3ea00dc02f0036 0x3f1c039402f802a 0xb0a00dc7f30036 0x2fbc7d74041882a) (w 0xc00a804080cf 0x1d61ad90128083 0xb3c007829912d1 0x1fe00180f9022a))) (q (q (w 0x1c0108f051009 0x20e00180150fbe 0xc24402803715bd 0x1c42680530106) (w 0x20e00180150fbe 0x324c10986511615 0xc5a38015100a 0x20c4398f050113)) (q (w 0x543ef8875000e 0xc15d40838006 0x2ae00182be812b 0x382057c0030585) (w 0xc07340b78006 0x2f600180ec8173 0xa9a060c0030315 0xc15440c38006))))) (q (q (q (q (w 0x32e001818e818b 0x27c2068c0030345 0xc58340d38006 0x3860018ad281b3) (w 0x2b3a071c00314b9 0xc55540e58006 0x3a6001873681cf 0x15c2075c0031605)) (q (w 0xc04c40ed8006 0x3ce0018b5c8133 0x32da07bc0031bf1 0xc71240ff8006) (w 0x4260018f12820b 0x2a52085c003219d 0xc78b410f8006 0x4660018cee8227))) (q (q (w 0x2e6208ec0031269 0xc5e8411f8006 0xa600180288243 0x3c6a093c0030331) (w 0xc7ca41318006 0x4fe0018a048277 0x41a0a0c0031f51 0xc5a341078006)) (q (w 0x5160018e928287 0x2c120a3c0031e01 0xc7f0414d8006 0x54e00185f882a3) (w 0x1a0afc0031531 0xc02a40078006 0x59e00186b280ab 0x1c20b5c003032d)))) (q (q (q (w 0xc0c840718006 0x8e001802282df 0x7d2099c0030265 0xc58541758006) (w 0x5f6001896c82ef 0x1e620bfc0031421 0xc2ca41838006 0x62600189f6830b)) (q (w 0x46a0c5c0030d6d 0xc178411b8006 0x63e00181a0831b 0xd62027c003009d) (w 0x37bc02f40038006 0x6460af81330bee 0xa920c9c15f0081 0x2db485641958636))) (q (q (w 0x1a5434b82a319d2 0x6ac16882cb1f92 0x14640ca825903f2 0x455425f41978636) (w 0x6ec0de91b714f6 0x1a542a58ece8333 0x6641658fc900fe 0x57c099831b032e)) (q (w 0x219c0c981750202 0x8444587e90322 0x20142e3801b0ff6 0x1fea010c08300da) (w 0x84041806d006e 0x1f6a03fc0070fea 0x1f8c37481af006e 0x8400d801500fe))))))) (q (q (q (q (q (q (w 0x8400e80828043 0x250c0628094803b 0x4cc02f80770406 0x86219815f0b8e) (w 0xc1c00f82f7212d 0x1fb448686450c86 0x57c18d8015001a 0x54219800d0fda)) (q (w 0x17e041801d0042 0xa340fd86ff0511 0x57c2e3805f0fb6 0x1ff2010c0210866) (w 0xdc01e405f8036 0xc1c0ef40778126 0x18bc3228643131a 0x340368a691326))) (q (q (w 0x1dc00a8007036a 0x86041801d0042 0xc1c34b82a1138d 0x30844c6831d1dea) (w 0x1f4a03bc6ab036a 0xfe46d640218042 0x3c3c2e6900480ff 0x3d14183807f11ba)) (q (w 0x22ac486854b0c8a 0x219c05f86ab0636 0x171c2d184d30322 0x1c42b801b1116) (w 0x74041806d0ff6 0x228203fc0210fd2 0x542d1800d00ee 0x1fc3f4800710ae)))) (q (q (q (w 0x76041801d0042 0x18ac31b8b010dc1 0x8600a861d02ee 0x200203fc02b1b35) (w 0x1eac02040898112 0x2560af84330266 0x243417b8307064d 0x1b0459440c59156)) (q (w 0x31411781d68203 0x243431b85e11f36 0xc6c080859f0bd2 0x7402f8089012a) (w 0x1fd4041806d051e 0x20c03687fb000e 0x14a403f8930812b 0x26e47f182f707fa))) (q (q (w 0x3734303861f086a 0x243431b8127060e 0x50c2cf80150636 0xc842a4407f97ba) (w 0xe2c31b83ff121a 0x181c06883c7024e 0xbf44dc83790702 0x1f843558e3903ca)) (q (w 0x17a40b6806d0fda 0x22404a87e70b3e 0x7404180150b46 0x17b402e401d80be) (w 0x1aa46de405d82be 0x152c2b086e307fa 0x7440140839df2 0x22689f8dca803b))))) (q (q (q (q (w 0x2560af832d1009 0x34635784f10dc5 0x543fc8437003d 0x57c269831b0036) (w 0x7e01e80950866 0x263434b80890ff1 0x5431786431f92 0x6d418d84d30036)) (q (w 0x38c12482128113 0x25664983df20c2 0x21a2071ce391136 0x2004010810180b2) (w 0x8604480e30636 0x84404a8e010065 0x2002010c4d30042 0x168c3fc807f00ee))) (q (q (w 0x17c00f8021002a 0x3bf200fc03d003a 0x3c3c6e54021802a 0x7e00f80208067) (w 0x2c4144824f03f5 0x38e424387f5051a 0x7c020843302be 0xf602f843302be)) (q (w 0x2162020c0c71009 0x1a0203bc22b012a 0x14b44dc86070b16 0xe040e8407f890e) (w 0x1fc3fa4089897e 0x38e400a800d0ff2 0x17c03b828f0bea 0x1de00e84d3003e)))) (q (q (q (w 0x7c03fc04100bd 0x168c02b885c812b 0x1a5c0194057802a 0x243445582cb0c86) (w 0x26e2019c1b50d56 0xc7c190852d0112 0x6c2d180570066 0xf403b84d3003e)) (q (w 0x7e04a86ab003a 0xce00a8751024d 0xffc6cf807511c1 0x23fc109802b07fa) (w 0xae01986370ca2 0x1a47f6852d00cd 0x1dc3fb403390ca 0x134c00d802a80af))) (q (q (w 0x3fb45ee81430b3e 0x1cc019805700d2 0xf403b8095003e 0x84269828f003a) (w 0x238200ec7f31006 0x362c2178693227e 0x18e47618a790ba2 0x28bc459401f836a)) (q (w 0x2fbc796402b8932 0x33da019c52d1406 0xc4434b849f06ca 0xf62968a63097e) (w 0x5400e809f10e5 0x543ef80dd00ba 0x1f9a02bc80500be 0x740878191013e)))))) (q (q (q (q (q (w 0x212a033c05f08a2 0x1dbc25b4075813e 0x117c1ae87970ce2 0xe540dd89310e02) (w 0x410c491868f0d5e 0x2aec18d82671182 0x1d402080778c72 0x19c02f84510b46)) (q (w 0x200402b801d100a 0x263414c80aa80cf 0x19fc31b85e10356 0x356402e835b0fb6) (w 0x167c09b85ed02a6 0x74333801500ce 0x2014228815f0daa 0x16fa02bc05700be))) (q (q (w 0x176363860701ca 0x19e02f81910fa5 0x2c6203ac0070509 0x316c1a780a30516) (w 0x23fc3ed8df10626 0x1d43f386391fee 0x7402b86670036 0x4dc0c6405780ce)) (q (w 0x199c00a805700cf 0x15e02f86d5003a 0x10403ac09f1001 0x172044c01d00be) (w 0x224355801503b6 0x12a02ec15f0bee 0x99c3fc81bb00ee 0x168c18d8ff71246)))) (q (q (q (w 0x12e00e8639002a 0x21203bc4d300fe 0x57c426885d14da 0x7400a8df10c72) (w 0x2aec01e87f6810b 0x2146f883210c72 0x74269804b00ee 0x19c400805700ba)) (q (w 0x1b5400e8667002a 0x3d413a403d80be 0x12e4d58a7b0972 0x1b5402bc1370fed) (w 0x17600e866700be 0x65417a83050095 0x9ac00d80150ff2 0x22402e803d003a))) (q (q (w 0x9ac18d85dc8097 0x12e025807e80bb 0x19e132825d0e79 0x7433380571651) (w 0x1842d283d080ef 0xa8c03b82750002 0x29d42cb84f70d32 0xfe421c87670ee2)) (q (w 0x152c183834b05ee 0x24344558b6b0c82 0x17c26986d50b46 0x3a94135831b0d82) (w 0x7402586ab007a 0x1fe400f88008003 0xf4269801b002a 0x1b5402b801f803a))))) (q (q (q (q (w 0x15e00e866700be 0x1ab4334866b1539 0x24344558e910c6e 0x3a1a02fc6ab1cea) (w 0x1d6c3b2866f02e6 0xb2439e8a5503d6 0x146c09586c70622 0x3fb402f831f16e6)) (q (w 0x1f7c03481b31cea 0x542d1884d000e 0x435584d30036 0x167c2e3803d0096) (w 0x6e02b801d003e 0xca00fc0930fa5 0x6c00f80691fda 0x74025803d00ae))) (q (q (w 0x601780210002 0x1fca00dc00d0fd9 0x7605d80018002 0x8c8318b8f192d) (w 0x30c08489810306 0xf5a010cc930002 0x407433a8af504b6 0x9ac03885a32306)) (q (w 0xce31c801d0002 0x418c71a8cc102f1 0x30c0848183001e 0xd0c3e985f50002) (w 0x1243fb403d9006 0x15401e801d0ffa 0x49201ec02f0002 0xa41ef90610bea)))) (q (q (q (w 0x843e9404b8002 0x15e000880500aa 0x3c7398dfb0105 0xc0c190630626) (w 0x17e00080c30212 0x227c02f80550fd1 0x15e01e800100ae 0x840258c4d0035)) (q (w 0x5400680bf0422 0xf4269800100e2 0x200200ac057003a 0x5400080290066) (w 0x14a40674015805e 0x1c0c49e8bf7093e 0x4248318e728037 0xc4c56580010186))) (q (q (w 0x1f4c00080030306 0x742d1801a8043 0x431c1a280c48037 0x1d6439e801b1db2) (w 0x306c39c87230196 0x460c17b83070b46 0x403880730042 0x431c00d4029803a)) (q (w 0x1d64065802904d6 0x306c39c873d0e46 0x8418382f72306 0x403980710b46) (w 0x1fec00a802f003a 0x6e0368072802b 0x5f200ac7f5002a 0x30c3fd801501e6))))))))) (q (q (q (q (q (q (q (w 0x292000c01b0002 0x5e40ec80ef041a 0x5609c807911de 0x140c10781a70069) (w 0x6e000810501ee 0x4546e9844d0029 0x3fc23a801b001e 0x120200ac04f028e)) (q (w 0x468400a8c8f0012 0x51c25481050a6e 0x5fc64740098002 0x46840a384a90482) (w 0x4fa00ac001020a 0x51c00a8009022a 0x247e0813e8013 0x1f4c2548147062e))) (q (q (w 0x22a004c7fb1006 0x243fc40158bde 0x6e5f587f28013 0x263fe80090fea) (w 0xc6c0b08039131d 0x9cc02d812e803b 0x1ce43808b7b0e82 0x2f8c10c82f50252)) (q (w 0x3cc007402192a2 0xbe08d8029823a 0x406180470132 0x2aa01ac7f90067) (w 0x2201cc0bd02d6 0xba004c7fb006a 0x243fe402f8186 0x3c07f87f68013)))) (q (q (q (w 0x28e201ac1150222 0x1b5408284a91e96 0xd63e980350fa6 0x35841c8854b0ab9) (w 0x143c1ad803513fe 0x243e9810501c2 0x1ff43fd87f90036 0xcc3fe40098fea)) (q (w 0x263fd87f90012 0x23c0bf816701bd 0x1fda00dc5fb0002 0x12d400d801d803a) (w 0x5400e401b8fa6 0x416401387b71002 0x200c3f9831b0036 0x15d457040158fa6))) (q (q (w 0x5600a80088037 0x2dc05c893718b9 0x42fd808f027a 0x22cc6ff8e04804f) (w 0x14ac0688f750d1e 0x543fe40338636 0x1b540598074802b 0x5fc0b3800f003a)) (q (w 0x7418d8064803b 0x1ff43f987d3002a 0x563fa8009030e 0x2bc174816f0425) (w 0x5fc00780b701ee 0x1f4c00ec0030046 0x43ff40358236 0x32ec4fc8130807b))))) (q (q (q (q (w 0x6c2c340478046 0x11c3f28521060a 0x284686854b0aaa 0x40388bb72306) (w 0x34c53281a68037 0x400180eb0172 0xc02487dc8007 0x6e36a80350036)) (q (w 0xd60388c6700a9 0x5a459a900b1801 0x1ffc28f898b19f6 0x2edc01a855500aa) (w 0x2400d800100e2 0x1fec3fa87fd002a 0x3fc08e81488013 0x3c0b580ae802b))) (q (q (w 0x5200dc11d0242 0xbac3fb40158782 0x11401780150fe6 0x296457940158012) (w 0x30c075818501e6 0x543fc4035800e 0x11e0b5800e802b 0x11200ac0150ff9)) (q (w 0x5400480498132 0x80200ac7fd0002 0x17940e786372106 0x1c529404b8be6) (w 0x12e03d804a809f 0x13e00a804f0011 0x13c25a80350fe5 0x563fe8009002a)))) (q (q (q (w 0x26ba01ac0010091 0x1ff2024c3690c16 0x1fec00a8009006a 0x5608d801c8013) (w 0x2200ec14b0011 0x1442c40359a82 0x1b401a87f8809f 0x323a004c01d0012)) (q (w 0x4274166401d8d4a 0x40c18d8a2d1452 0x2600487fc806b 0x121c2fd82391b39) (w 0xe0a02bc00101e2 0x15c4a185651df2 0x3f4477c4057845a 0x8c07591450276))) (q (q (w 0x44402340238012 0x23c01383b1009a 0xb54243894b0bf6 0x860ac8020804f) (w 0x16d444081450fd1 0x349a023c0091646 0x9c3fc87f70066 0x9e00482c50af2)) (q (w 0x45d4026c0a90301 0x11c0048803004e 0x9e40287d3007a 0x1368ba804d1001) (w 0x405c39d868d1739 0x13440140118022 0x9c3e98009006e 0x1fca013c7fb100a)))))) (q (q (q (q (q (w 0x5442240238046 0x130403e40158046 0x34c079817b001e 0x2406187df0e8e) (w 0x543f487d90236 0xc4224015807a 0x1f4c1a186d50046 0x20143fd8027002a)) (q (w 0x2ebc3fb4003808e 0x24c1848002802b 0x12a40768c988007 0x185405640238002) (w 0xe00187d2804f 0x1d1c66340218042 0x121c16a85ef075e 0x201440080010012))) (q (q (w 0x1fda01bc021006e 0x11e0048101013a 0x31da026c16312c5 0x10a42ba847101a2) (w 0x1fdc0348be506c6 0xdc02387f9009a 0xc00485790042 0x86184831b007a)) (q (w 0x3a6c47e83912129 0x21c00584b114e2 0x17ec11688470236 0x8402a87f28017) (w 0x123c00440218006 0x861848020806f 0x26e2023c0090082 0x1fd4296828d18ca)))) (q (q (q (w 0x13600484870bf6 0xd6c41880251001 0x298c17e84bf093a 0x24243852d0702) (w 0x11c01b8c290d56 0x11ec54d4025807a 0xde00487f50ff2 0x16e3fc80431535)) (q (w 0x8401280370fed 0x5401e40378006 0x560128047006e 0x1fca012c3c50199) (w 0x25c02d87f9005e 0x840018009004a 0xa3442c4025802a 0x2e2fd800b00ae))) (q (q (w 0x5540b891e7025d 0x120a017c8470282 0x25c3fa802f0032 0x152c559400b8016) (w 0xa0436586870d52 0xff46ce91450c46 0x44d42c587bf1df2 0x66004848722ea)) (q (w 0x44d4693851908e1 0x2f942148575005f 0x25c4e0803780d2 0x2c2bc88590032) (w 0x660008009007a 0x211c3a3858b0529 0x6400483c5005a 0xc0108015004a))))) (q (q (q (q (w 0x25c1b180368033 0x242bc800b0032 0x9401e80150042 0x843fa400b8006) (w 0x2c010804c8033 0x2ebc04b4037804a 0x540108009006e 0xde012803d0016)) (q (w 0x11e00483c50135 0xd8c5f280d7005d 0x6401b8047012e 0x15e4012800b1852) (w 0x8401e80030012 0x2a32001c7fb002a 0x4b41a5805104b2 0xc4c16d80f900e2))) (q (q (w 0x2e06181cd05ae 0x2c8a001c0031005 0x7c00ac003115a 0xb342e68fca8033) (w 0x1fcc516831b1562 0x1fd43dc80032276 0x17c40df40218006 0xb447e585cd047a)) (q (w 0x82c081831b118e 0xd4001402589a6 0xc02a8024805f 0x128c0748698804b) (w 0x24c479f87390942 0x166c0ae831d073e 0x8400582f71002 0x1aac183802f0686)))) (q (q (q (w 0x2e012803d0006 0x15e4012c0311009 0x398c640402f89a6 0x1fcc01e87291262) (w 0x166c0ae839f1fb2 0xc01e91c90d56 0x379418983508063 0x1fcc14688010be2)) (q (w 0x84001913b0062 0xd40c587f4806b 0x24005802f0016 0xa005c0190006) (w 0x17bc1ee40358f72 0x1edc3fb848d02e2 0x2004779806300d2 0x2436084d30daa))) (q (q (w 0x44ec01887f30002 0xb2010c0030042 0x243fa8aad0086 0xd400c87f90042) (w 0x2c001806d002a 0xac25e40039006 0x3b244c8835b01f2 0x447378195060a)) (q (w 0x240648a6f04d6 0x22ca005c0030636 0x31dc25b863f11c2 0xd8c019867f0092) (w 0x27c400800b0fee 0x1f4c0a2831b0ff2 0x15e43ff87fb0fe6 0x440280030012))))))) (q (q (q (q (q (q (w 0x5fc39d8b288017 0x10e45208a748023 0x152c008826b0696 0x1b040018ff71156) (w 0x2cf400080090636 0x2a008c3430016 0xc1c7d94015807e 0x22ac320863f05ee)) (q (w 0x18244dc8f73004e 0x5418d80110fca 0x2e00080030016 0x39cc5c78d1b1525) (w 0x4c405c813b001e 0x2408b80eb0306 0x2c8c3e9800b0ff6 0xebc2f983ea8017))) (q (q (w 0x2403a8489011a 0xc13787b70006 0x4402c87f68023 0xa008c7f30016) (w 0x1fcc005801100ba 0x4402a800a8023 0x104005c7fb0612 0x1fd2008c7f30012)) (q (w 0x2c00480111692 0xf45cd80028013 0xc3dc80090007 0x1f8400987ec8007) (w 0x2e001828e8013 0x22008c805000a 0x5fc00e40098006 0x3ea00ac0010226)))) (q (q (q (w 0x201a00cc0030022 0x51c00a401d8006 0x661848018802b 0x48400780e71469) (w 0xb5c0c289548043 0xe401081cb004f 0x94c27040218186 0x17c413e854b1e2a)) (q (w 0x2cb4515402b8206 0xc600c87f4805b 0xd4403d81891161 0x1fdc14685fb0036) (w 0x14c00e80310037 0x302019c0031006 0xc445b18727002e 0x56c293855112fa))) (q (q (w 0x2014022803d0c12 0x14c018800b000a 0x7a019c0030066 0x202c40040358032) (w 0x1fcc401802b006f 0x6400987fb003e 0x149c860402b803a 0x240ad85870a1e)) (q (w 0x3c340224039800e 0x119400e80310072 0x1312015c0330056 0x16241fe8119026a) (w 0x17ec2c885690ac6 0x64428884b01b6 0x1401588030036 0x14c00e80130ff6))))) (q (q (q (q (w 0x202c448401b8006 0x210a019c0011082 0x7c01980370682 0x4c3fd87fd1672) (w 0xce001801d0032 0x40c4e48ddd0f99 0xcc422888b0fd2 0x6c0188007100a)) (q (w 0x7400987fb000a 0x6e001802b00a6 0x1ff2019c31102a1 0xbc04840378056) (w 0x33e431d8670805f 0xcc28d852f09fa 0x30fc6188e67002e 0x12a00bc6090b36))) (q (q (w 0x3c09a83b318c6 0x3e2f9814d0232 0x3c28785890059 0xf0c2c8801710fe) (w 0x434197800910be 0x400180070026 0x1c0a787dc8013 0x3e89e8590800f)) (q (w 0x29a00bc1570251 0x240038103001e 0xbc3f980030032 0x14c00c8031006e) (w 0x74009801b0056 0xd9c26d40078006 0x30fc1d0839919d6 0x18242cd904f1dca)))) (q (q (q (w 0x16cc34a8ca48013 0x137a016c0030cda 0xd7c837402f88ae 0xb41b38b3b005e) (w 0x543ed81030012 0x20dc429804f0c12 0xac0298019109e 0x1c1e2801d0026)) (q (w 0x2600080030036 0x40c4e48ddd0f91 0x40c78841110e 0x1ff44e487b6802b) (w 0x192a017c1031bba 0x86413083990726 0x11a45718a5f0ce2 0x20fc17e89c90f7a))) (q (q (w 0x543048035005e 0x1c004802503e2 0xac00e80190026 0x9a003c0030036) (w 0x82004c0c3039a 0x14c00380090b42 0x1e0018001003a 0x7400384b50019)) (q (w 0x260018052800f 0x4600482850021 0x40c6cc4015808a 0x6600080070132) (w 0x101485483111949 0x364c81a842b1802 0x25d400c88050a4e 0x264002810313c2)))))) (q (q (q (q (q (w 0x40038003002a 0x10ac2a690088033 0x56c6c990350e22 0x26400c88410416) (w 0x1c00e8013002a 0x52009c7fd0002 0x1fd4184801300aa 0x211a009c013020e)) (q (w 0x3540028309117e 0x7400a859102aa 0x5c43db40058026 0xf0c09680630fea) (w 0x1c16a859102aa 0x4c00e8015000a 0x541848054800b 0x1407e80050033))) (q (q (w 0xc02987f70026 0x7437381f0800b 0x1a00dc01f0027 0x6c3fe801fa3d2) (w 0x6e0018053000a 0x110a004c0130011 0x1a4081812d0246 0x4e00587f3000e)) (q (w 0x12010c5670045 0x4e00c80150026 0x8403483c30255 0x14c00383c50246) (w 0x5400d8005003a 0x42c8e240198006 0x1c03487f5155a 0x540098019003a)))) (q (q (q (w 0x592002c803000a 0x1c00080138132 0x20433840198006 0x9b4033864b0ef6) (w 0x1c001860904ba 0x646a080528037 0x52010c003002a 0x1c00080030026)) (q (w 0xca46058fca8027 0x24132825d0036 0x1c00180050c12 0x11b453f8c388037) (w 0x3bb433b806b0e22 0x6e00b802d0036 0x182486e80b505fa 0x840028009007a))) (q (q (w 0x1c00a80190206 0x52011c7f30006 0x96003800500de 0x223c428811f0051) (w 0x840298009004a 0xc00980230186 0x5486e88408027 0x266c3bf40018002)) (q (w 0x27ec1cc80010c12 0xc64034832b08ca 0xc0038005002a 0x4779883e8003) (w 0x4c00c80690042 0x4a000c007002a 0x36200cc015003e 0x6444788510dae))))) (q (q (q (w 0x5400980690012 0x600380030002 0xec26980410415 0xc00085790012) (w 0x40c05a801a8027 0x42bc80091092 0x1824005801505fa 0x1c0098005007a)) (q (w 0x44ec40b40058006 0x143fb859102e2 0x5400080530022 0x1a002c0030016) (w 0x2c00287f31f3a 0x5c3e04005802a 0x744e490db001e 0x5402980090022))) (q (w 0xc00280c30002 0x7486d812a8003 0x14061800100d2 0x12d400380150012) (w 0x4006801c8003 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h30 h44 h52 h58 h59 h60 h64 h79 h92 h108 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3974 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u37 Z1906 37),(R Z2697 u124 124)⟩,⟨⟨Z180,Z4129,Z180,Z180⟩,Z1218,Z2050,(R Z2906 u128 128)⟩,⟨Z521,(R u30 (R u14 Z1512 14) 30),(R u101 Z2310 101),Z3323⟩,⟨Z897,Z1755,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3706⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u30 (R u21 Z1085 21) 30),(R u101 Z1940 101),Z2792⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4164,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨(R Z564 u79 79),Z1571,(R u14 Z2342 14),Z3489⟩,⟨Z928,Z1785,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1154 u151 151),(R u101 Z1987 101),Z2815⟩,⟨Z403,(R (R Z1339 u94 94) u122 122),Z2148,Z3158⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1605 u79 79),(R Z2377 u78 78),Z3545⟩,⟨(R Z959 u17 17),(R Z1815 u97 97),(R Z2591 u122 122),Z3906⟩⟩,⟨⟨⟨Z157,Z4105,Z157,Z157⟩,Z1192,Z2025,(R Z2855 u117 117)⟩,⟨Z488,(R u30 (R u21 Z1449 21) 30),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z793 14),Z1725,Z2409,Z3644⟩,⟨Z990,Z1860,(R Z2642 u123 123),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u37 Z1911 37),Z2764⟩,⟨⟨Z184,Z4134,Z184,Z184⟩,Z1223,Z2055,(R Z2910 u128 128)⟩,⟨(R Z533 u15 15),(R u30 (R u14 Z1516 14) 30),(R u101 Z2317 101),Z3328⟩,⟨Z903,(R Z1759 u97 97),Z2465,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z2796⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1268 121),(R u121 Z2093 121),Z3105⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1577 u15 15),Z2346,Z3498⟩,⟨(R Z934 u81 81),Z1796,Z2551,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R Z2830 u53 53)⟩,⟨(R u1 Z417 1),Z1358,(R (R Z2164 u108 108) u122 122),Z3192⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u30 Z1620 30),(R Z2381 u78 78),Z3560⟩,⟨Z969,Z1822,Z2606,Z3910⟩⟩,⟨⟨⟨Z161,Z4112,Z161,Z161⟩,Z1199,Z2030,Z2862⟩,⟨Z500,(R u85 Z1487 85),(R (R Z2219 u108 108) u123 123),Z3252⟩,⟨Z797,Z1729,Z2416,Z3661⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1868 u108 108),Z2674,Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,Z4023,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2768⟩,⟨⟨Z188,Z4141,Z188,Z188⟩,Z1228,Z2060,(R u57 Z2925 57)⟩,⟨Z542,(R u30 (R u14 Z1520 14) 30),Z2330,Z3373⟩,⟨Z920,Z1765,(R (R Z2484 u108 108) u128 128),Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R Z2802 u117 117)⟩,⟨Z365,(R u121 Z1280 121),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨Z592,Z1583,Z2350,Z3505⟩,⟨Z943,Z1800,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3870⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u85 Z1169 85),Z2009,Z2839⟩,⟨(R u65 Z434 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2169 u108 108) u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u30 (R u14 Z687 14) 30),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2387,Z3612⟩,⟨Z980,(R (R Z1841 u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,Z1203,Z2035,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z507 u78 78),(R Z1496 u94 94),(R u37 Z2278 37),(R (R Z3260 u123 123) u128 128)⟩,⟨Z823,(R Z1735 u33 33),(R Z2431 u79 79),Z3668⟩,⟨Z1018,(R u37 Z1875 37),Z2680,(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u30 (R u21 Z1078 21) 30),(R u101 Z1936 101),(R Z2777 u53 53)⟩,⟨⟨(R Z270 u5 5),Z4150,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z554,Z1558,(R u14 Z2336 14),Z3428⟩,⟨Z924,Z1773,Z2488,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),(R u37 Z1974 37),Z2811⟩,⟨Z399,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R Z613 u108 108),Z1592,Z2366,Z3521⟩,⟨Z953,Z1810,Z2583,Z3900⟩⟩,⟨⟨⟨Z151,Z4077,Z151,Z151⟩,Z1182,Z2019,Z2849⟩,⟨(R u65 Z443 65),(R (R Z1390 u92 92) u123 123),Z2188,Z3226⟩,⟨(R u14 Z789 14),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2399,Z3635⟩,⟨(R Z984 u81 81),Z1845,Z2630,Z3924⟩⟩,⟨⟨⟨Z176,Z4123,Z176,Z176⟩,Z1214,Z2045,Z2886⟩,⟨Z512,(R u30 (R u14 Z1506 14) 30),(R u37 Z2290 37),Z3318⟩,⟨(R (R Z827 u78 78) u79 79),Z1751,Z2435,Z3691⟩,⟨(R Z1036 u92 92),(R u101 Z1891 101),Z2689,(R (R Z3970 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3977 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R u37 Z1907 37),(R Z2698 u124 124)⟩,⟨⟨Z181,Z4131,Z181,Z181⟩,Z1219,Z2051,(R Z2907 u128 128)⟩,⟨Z522,(R u30 Z1513 30),(R u101 Z2311 101),Z3325⟩,⟨Z898,Z1756,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u101 Z1941 101),Z2793⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z565,(R Z1574 u15 15),Z2343,Z3491⟩,⟨Z929,(R Z1787 u33 33),Z2541,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z2823⟩,⟨Z404,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2150,(R u30 Z3168 30)⟩,⟨(R (R Z644 u5 5) u15 15),Z1606,(R Z2378 u78 78),Z3546⟩,⟨(R Z962 u17 17),(R Z1817 u97 97),(R Z2592 u122 122),Z3907⟩⟩,⟨⟨⟨Z158,Z4106,Z158,Z158⟩,Z1193,Z2026,(R Z2856 u117 117)⟩,⟨Z489,(R u30 (R u21 Z1452 21) 30),Z2207,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z794,Z1726,Z2411,Z3645⟩,⟨Z992,(R Z1865 u108 108),(R Z2644 u123 123),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1912 37),Z2765⟩,⟨⟨Z185,Z4137,Z185,Z185⟩,Z1225,Z2056,(R Z2911 u128 128)⟩,⟨(R Z534 u15 15),(R u30 (R u14 Z1517 14) 30),(R u101 Z2322 101),Z3351⟩,⟨(R Z904 u17 17),(R Z1760 u97 97),Z2476,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u37 Z1960 37),Z2797⟩,⟨(R (R Z350 u69 69) u79 79),(R u121 Z1271 121),(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1578 u15 15),(R u14 Z2347 14),Z3500⟩,⟨Z936,Z1797,Z2560,Z3865⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R Z2832 u53 53)⟩,⟨(R u1 Z420 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2166 u108 108) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u30 (R u14 Z674 14) 30),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2382,Z3608⟩,⟨Z970,Z1825,Z2610,Z3911⟩⟩,⟨⟨⟨Z162,Z4113,Z162,Z162⟩,Z1200,Z2031,Z2863⟩,⟨Z501,(R u85 Z1488 85),(R (R Z2220 u108 108) u123 123),Z3257⟩,⟨Z820,Z1730,Z2420,Z3663⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1869 u108 108),Z2676,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1933 101),Z2769⟩,⟨⟨Z189,Z4144,Z189,Z189⟩,Z1230,Z2061,(R u57 Z2926 57)⟩,⟨Z546,Z1553,Z2332,Z3424⟩,⟨Z921,Z1770,(R Z2485 u128 128),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R Z2803 u117 117)⟩,⟨Z366,(R Z1282 u81 81),(R u121 Z2109 121),(R Z3129 u53 53)⟩,⟨Z596,Z1584,Z2356,Z3506⟩,⟨Z944,Z1801,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3871⟩⟩,⟨⟨⟨Z146,Z4071,Z146,Z146⟩,(R u85 Z1170 85),Z2011,Z2840⟩,⟨(R u65 Z437 65),Z1379,Z2170,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2388,Z3613⟩,⟨Z981,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,Z1205,Z2042,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z508 u78 78),(R u30 Z1501 30),(R u37 Z2281 37),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1737 u33 33),(R Z2432 u79 79),Z3670⟩,⟨Z1019,(R u37 Z1879 37),Z2683,(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R Z2778 u53 53)⟩,⟨⟨Z285,Z4152,Z285,Z285⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨Z558,Z1560,(R u14 Z2339 14),Z3430⟩,⟨Z925,Z1774,(R u57 Z2490 57),Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R Z1983 u167 167),Z2812⟩,⟨Z400,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R (R Z614 u92 92) u108 108),Z1597,Z2367,Z3522⟩,⟨Z954,Z1811,Z2586,Z3901⟩⟩,⟨⟨⟨Z152,Z4078,Z152,Z152⟩,Z1187,Z2021,Z2850⟩,⟨(R u65 Z446 65),(R (R Z1391 u92 92) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u14 Z790 14),Z1712,(R Z2404 u15 15),Z3639⟩,⟨(R Z985 u81 81),Z1848,Z2632,Z3925⟩⟩,⟨⟨⟨Z177,Z4124,Z177,Z177⟩,Z1215,Z2046,Z2888⟩,⟨Z515,(R u30 Z1507 30),(R u37 Z2291 37),Z3319⟩,⟨Z883,Z1752,Z2437,Z3694⟩,⟨(R Z1037 u92 92),(R u101 Z1895 101),Z2692,(R (R Z3971 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3979 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R Z2699 u124 124)⟩,⟨⟨Z182,Z4132,Z182,Z182⟩,Z1221,Z2052,Z2908⟩,⟨Z528,(R u30 (R u14 Z1514 14) 30),(R u101 Z2313 101),Z3326⟩,⟨Z899,Z1757,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z1957,Z2794⟩,⟨Z333,(R Z1256 u17 17),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨Z570,Z1575,(R u14 Z2344 14),Z3495⟩,⟨(R Z930 u81 81),(R Z1788 u33 33),Z2547,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2824⟩,⟨Z405,Z1341,Z2152,(R u30 Z3178 30)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u30 Z1608 30),(R Z2379 u78 78),Z3551⟩,⟨Z967,Z1818,(R Z2593 u122 122),Z3908⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,Z1195,Z2028,(R Z2858 u117 117)⟩,⟨Z495,(R u30 (R u21 Z1456 21) 30),Z2209,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z795,Z1727,Z2413,Z3649⟩,⟨Z995,(R Z1866 u108 108),(R Z2645 u123 123),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),Z2766⟩,⟨⟨Z186,Z4139,Z186,Z186⟩,Z1226,Z2057,(R u57 Z2923 57)⟩,⟨(R Z538 u15 15),(R u30 Z1518 30),Z2325,Z3352⟩,⟨(R Z906 u17 17),(R Z1761 u97 97),(R (R Z2482 u108 108) u128 128),Z3765⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,(R Z1128 u94 94),(R u37 Z1961 37),Z2798⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1274 121),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1579 u15 15),(R u14 Z2348 14),Z3501⟩,⟨Z941,Z1798,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u101 Z1999 101),Z2837⟩,⟨(R u1 Z421 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2167 u108 108) u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u30 (R u14 Z681 14) 30),Z1640,Z2383,Z3610⟩,⟨Z971,Z1831,Z2613,Z3914⟩⟩,⟨⟨⟨Z163,Z4114,Z163,Z163⟩,Z1201,Z2033,Z2869⟩,⟨Z505,(R u85 Z1490 85),(R (R Z2221 u108 108) u123 123),(R (R Z3258 u123 123) u128 128)⟩,⟨Z821,Z1732,Z2425,Z3665⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1870 u108 108),Z2677,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1934 101),Z2770⟩,⟨⟨Z190,Z4146,Z190,Z190⟩,Z1231,Z2062,(R u57 Z2927 57)⟩,⟨Z547,Z1554,(R u14 Z2333 14),Z3425⟩,⟨Z922,Z1771,(R (R Z2486 u108 108) u128 128),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R Z2804 u117 117)⟩,⟨Z373,Z1288,Z2117,(R u121 Z3132 121)⟩,⟨Z602,Z1586,Z2358,Z3517⟩,⟨Z945,Z1808,Z2579,Z3895⟩⟩,⟨⟨⟨Z149,Z4072,Z149,Z149⟩,(R u85 Z1171 85),Z2016,Z2841⟩,⟨(R u65 Z440 65),Z1384,Z2183,Z3211⟩,⟨Z777,(R (R Z1656 u94 94) u128 128),Z2390,Z3632⟩,⟨Z982,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3922⟩⟩,⟨⟨⟨Z174,Z4120,Z174,Z174⟩,Z1206,Z2043,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z510 u78 78),(R u30 (R u14 Z1503 14) 30),(R u37 Z2284 37),(R Z3263 u123 123)⟩,⟨(R (R Z825 u78 78) u79 79),Z1749,(R Z2433 u79 79),Z3689⟩,⟨Z1031,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2685,(R (R Z3966 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 (R u21 Z1081 21) 30),(R u101 Z1938 101),Z2790⟩,⟨⟨Z286,Z4153,Z286,Z286⟩,(R u57 Z1242 57),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨(R Z559 u79 79),Z1562,Z2340,Z3445⟩,⟨Z926,Z1775,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R u101 Z1985 101),Z2813⟩,⟨Z401,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1600 u79 79),Z2369,Z3524⟩,⟨Z956,(R Z1813 u97 97),(R Z2588 u122 122),Z3902⟩⟩,⟨⟨⟨Z155,Z4103,Z155,Z155⟩,Z1189,Z2022,Z2851⟩,⟨(R u65 Z449 65),(R (R Z1392 u92 92) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u14 Z791 14),Z1723,(R Z2406 u15 15),Z3641⟩,⟨(R Z988 u81 81),Z1854,Z2639,Z3928⟩⟩,⟨⟨⟨Z178,Z4125,Z178,Z178⟩,Z1216,Z2048,Z2889⟩,⟨Z516,(R u30 (R u14 Z1510 14) 30),(R Z2299 u173 173),Z3321⟩,⟨Z894,Z1753,Z2439,Z3696⟩,⟨Z1038,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2694 u124 124),(R (R Z3972 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3980 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1046 21),(R u37 Z1910 37),Z2753⟩,⟨⟨Z183,Z4133,Z183,Z183⟩,Z1222,Z2054,(R Z2909 u128 128)⟩,⟨Z532,(R u30 Z1515 30),(R u101 Z2316 101),Z3327⟩,⟨Z901,Z1758,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),Z1958,Z2795⟩,⟨Z336,(R u121 Z1265 121),(R Z2086 u33 33),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1576 u15 15),(R u14 Z2345 14),Z3496⟩,⟨(R Z932 u81 81),(R Z1791 u33 33),Z2548,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R Z2829 u53 53)⟩,⟨Z406,Z1355,Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u30 Z1609 30),(R Z2380 u78 78),Z3557⟩,⟨Z968,Z1819,Z2594,Z3909⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,Z1197,Z2029,Z2859⟩,⟨Z499,(R u21 Z1462 21),(R (R Z2217 u108 108) u123 123),Z3251⟩,⟨Z796,Z1728,Z2414,Z3651⟩,⟨Z1001,Z1867,(R Z2646 u123 123),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4022,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1062 85),(R Z1931 u166 166),Z2767⟩,⟨⟨Z187,Z4140,Z187,Z187⟩,Z1227,Z2059,(R u57 Z2924 57)⟩,⟨Z541,(R u30 (R u14 Z1519 14) 30),Z2329,Z3359⟩,⟨(R Z908 u17 17),(R Z1763 u97 97),(R Z2483 u108 108),Z3767⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z1129,(R u37 Z1969 37),Z2799⟩,⟨Z353,(R u121 Z1277 121),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1580,(R u14 Z2349 14),Z3503⟩,⟨Z942,Z1799,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2838⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2168 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u30 (R u14 Z685 14) 30),(R (R Z1653 u92 92) u94 94),Z2385,Z3611⟩,⟨Z972,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨Z164,Z4115,Z164,Z164⟩,Z1202,Z2034,Z2875⟩,⟨(R Z506 u78 78),(R u85 Z1493 85),(R Z2222 u123 123),(R (R Z3259 u123 123) u128 128)⟩,⟨Z822,(R Z1734 u33 33),(R Z2430 u79 79),Z3666⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2679,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u101 Z1935 101),(R Z2776 u53 53)⟩,⟨⟨(R u14 Z262 14),Z4147,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1232,Z2063,(R u57 Z2928 57)⟩,⟨Z548,Z1557,Z2335,Z3427⟩,⟨Z923,Z1772,(R (R Z2487 u108 108) u128 128),Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R u37 Z1973 37),Z2806⟩,⟨Z396,(R u30 Z1293 30),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R Z612 u92 92),Z1588,Z2361,Z3519⟩,⟨Z946,Z1809,Z2580,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z150,Z4075,Z150,Z150⟩,Z1180,Z2017,Z2842⟩,⟨(R u65 Z441 65),(R (R Z1389 u92 92) u123 123),Z2185,Z3225⟩,⟨(R u14 Z788 14),(R (R Z1657 u92 92) u128 128),Z2394,Z3633⟩,⟨(R Z983 u81 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2626,Z3923⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,Z1213,Z2044,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z511 u78 78),(R u30 Z1504 30),(R u37 Z2287 37),Z3317⟩,⟨(R (R Z826 u78 78) u79 79),Z1750,(R Z2434 u79 79),Z3690⟩,⟨Z1034,(R u101 Z1889 101),Z2686,(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1939 101),Z2791⟩,⟨⟨Z289,Z4163,Z289,Z289⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨(R Z560 u79 79),Z1566,Z2341,Z3488⟩,⟨Z927,Z1782,(R u121 Z2516 121),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z2814⟩,⟨Z402,(R (R Z1338 u92 92) u122 122),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1603 u79 79),Z2372,Z3525⟩,⟨(R Z957 u17 17),(R Z1814 u97 97),(R Z2589 u122 122),Z3903⟩⟩,⟨⟨⟨Z156,Z4104,Z156,Z156⟩,Z1191,Z2023,(R Z2853 u117 117)⟩,⟨Z455,(R Z1393 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z792 14),Z1724,(R Z2408 u15 15),Z3642⟩,⟨Z989,Z1856,(R Z2641 u123 123),Z3929⟩⟩,⟨⟨⟨Z179,Z4126,Z179,Z179⟩,Z1217,Z2049,Z2901⟩,⟨Z520,(R u30 Z1511 30),(R u101 Z2304 101),Z3322⟩,⟨Z896,Z1754,Z2444,Z3703⟩,⟨(R Z1039 u92 92),Z1905,(R Z2695 u124 124),(R (R Z3973 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
