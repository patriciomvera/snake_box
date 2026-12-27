import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (lf 1035923583082487942) (lf 55531042086981) (lf 53332488618016)) (node (node (lf 9887797121271134789636) (lf 125356405981236) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745419407) (lf 7969930299079227113608) (lf 68727060930661)) (node (lf 10182836931262867980292) (lf 103915996995733) (lf 62127843385361) (lf 1085498367919587536)) (node (lf 1318945) (lf 139100905971869) (lf 119311441649815) (lf 3227907))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 954875284611965060) (lf 59930162520101)) (node (node (lf 113259362508934) (lf 116561118134336) (lf 113259362508934) (lf 113259362508934)) (lf 35737416605713) (lf 7315529805) (lf 139104396091597)) (node (lf 47832446984211) (lf 34088551858198) (lf 123709085556881) (lf 1859795)) (node (lf 105563922071696) (lf 69823350956079) (lf 123159866671304) (lf 3178789))) (node (node (node (lf 4764917767) (lf 1966192) (lf 4764917767) (lf 4764917767)) (lf 12483674284) (lf 12027736550504854511622) (lf 61029808365639)) (node (node (lf 97317584773257) (lf 123159530176596) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833321) (lf 5436465223) (lf 69826438291535)) (node (lf 10404369013426366930962) (lf 101717040857256) (lf 6107586579) (lf 17114816699)) (node (lf 125905692598437) (lf 140200551833775) (lf 68725718605853) (lf 3244337))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 11289668611578937106450) (lf 16040714383) (lf 1080995317645164718)) (node (lf 103914654638229) (lf 16845856923) (lf 117112149942421) (lf 8523825262)) (node (lf 56628540203047) (lf 106115557171361) (lf 123710025162959) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 11953940561512800755716) (lf 123709958062288)) (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 8560262142083443753096) (lf 68727060930605)) (node (lf 117110136283283) (lf 103915996881045) (lf 101553901283135817486237712) (lf 1085498367650955440)) (node (lf 4362346513) (lf 9298023808194401697948) (lf 999917878962176198) (lf 3326211))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 47834058006599) (lf 55531914428452)) (node (node (lf 9346855575561) (lf 126456722931776) (lf 9346855575561) (lf 9346855575561)) (lf 62125695639569) (lf 5167947789) (lf 139104127590573)) (node (lf 47832446984199) (lf 105015777091735) (lf 132505178546321) (lf 2056315)) (node (lf 29140078370853) (lf 8523341883) (lf 8255135771) (lf 3162407))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 127008023060679) (lf 60480052543526)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 5302181903) (lf 13503584176538181550126)) (node (lf 120409073868947) (lf 4228341811) (lf 14698602707) (lf 68727732019293)) (node (lf 125906229502117) (lf 35738356162593) (lf 68725987057741) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 116559507521576) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 43985364631620) (lf 132506789404841)) (node (node (lf 14161207443) (lf 139654889193596) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 62127843434569) (lf 62129856946257)) (node (lf 846764701413228684) (lf 139101174472891) (lf 117112082825364) (lf 140204578824415)) (node (lf 10847144912193109417990) (lf 869299194305118384) (lf 140202699579599) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 22542538801160) (lf 112713432342661) (lf 1013431976446263456)) (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 181425459019852) (lf 68726792233005)) (node (lf 117110136283269) (lf 846776247694688404) (lf 114912858284177) (lf 1007667)) (node (lf 53328528777233) (lf 1564735) (lf 999917328870719638) (lf 3326217))) (node (node (node (lf 13221798021) (lf 1490998) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 47833655336967) (lf 128108474179749)) (node (node (lf 44532435656713) (lf 116561655005256) (lf 44532435656713) (lf 44532435656713)) (lf 91882494649641645491191824) (lf 14027432133) (lf 1135039063399170220)) (node (lf 117657878806662) (lf 855785096552530070) (lf 8855446076609906933904) (lf 8523833435)) (node (lf 55528088969221) (lf 8523341871) (lf 14698569883) (lf 3326247))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 118211393151111) (lf 131407277777063)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320616) (lf 14966989007) (lf 140203907735759)) (node (lf 119859250946194) (lf 549473243359494170) (lf 1744981) (lf 8389492828)) (node (lf 1026915284316102788) (lf 35738289045536) (lf 51132995575837) (lf 3293509))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 114912455614661) (lf 128108474212521)) (node (lf 1220629) (lf 1482805) (lf 53331750395977) (lf 62129789829200)) (node (lf 4228128795) (lf 106115557138605) (lf 5839142982) (lf 140204511707358)) (node (lf 100616656707719) (lf 869298094524989600) (lf 1144037465621446862) (lf 3342673)))) (node (node (node (node (lf 4630683653) (lf 3277179) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 125908377247941) (lf 194620404039779)) (node (node (lf 9961593105863934074886) (lf 131953610063926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695688721) (lf 14631420108) (lf 13429788191944442740780)) (node (lf 954862087519248516) (lf 34638307680279) (lf 123709085556937) (lf 67076786634802)) (node (lf 106113677893777) (lf 35738356211759) (lf 123709622493385) (lf 3227925))) (node (node (node (lf 2617319431) (lf 1753174) (lf 2617319431) (lf 2617319431)) (lf 163831125229612) (lf 56630151012359) (lf 1044961022799544484)) (node (node (lf 2951695242168969052172) (lf 131954818023496) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132504104607919) (lf 13758931085) (lf 62129856897103)) (node (lf 1946378259) (lf 106115288719541) (lf 6107603027) (lf 17114833147)) (node (lf 10773348923201055662084) (lf 106115691372719) (lf 68725987057755) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 1035941177416278150) (lf 1071984270166999206)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 16040714439) (lf 140203773452463)) (node (lf 51129505521685) (lf 16845873339) (lf 50583239802900) (lf 16980590780)) (node (lf 56628003282983) (lf 106115691421873) (lf 105181121531399715726917660) (lf 3227975))) (node (node (node (lf 900812294115631238) (lf 100067638165556) (lf 900812294115631238) (lf 900812294115631238)) (lf 12819243183) (lf 119311039013061) (lf 1049465172316979368)) (node (lf 29139004465157) (lf 29140413874196) (lf 53331750395921) (lf 62129655382064)) (node (lf 4228079639) (lf 139101174472877) (lf 47834259308566) (lf 1148555359906676926)) (node (lf 127005875364007) (lf 42336097181701) (lf 6510313552) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 1035927981531652230) (lf 46734412128261) (lf 123710025179297)) (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 8560226109437932765320) (lf 62129722662989)) (node (lf 10182981046450943836164) (lf 103916265447589) (lf 62128917192721) (lf 1085498367919587504)) (node (lf 2214830097) (lf 139100905906333) (lf 122609976631495) (lf 3252619))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (lf 128105521160357) (lf 1026932878649892996) (lf 59930162274341)) (node (node (lf 113261375783055) (lf 117660629778496) (lf 113261375783055) (lf 113261375783055)) (lf 62126769446957) (lf 5436448781) (lf 139104396091565)) (node (lf 3691175943) (lf 30239925518358) (lf 132505178579089) (lf 1859763)) (node (lf 123156108116112) (lf 8523358271) (lf 1794139) (lf 3227941))) (node (node (node (lf 4765048839) (lf 2064508) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 118211393167559) (lf 56631493189671)) (node (node (lf 6493974569610265067656) (lf 131955623329876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 7449747535) (lf 69826438291503)) (node (lf 102814874558611) (lf 105565532897448) (lf 14430150867) (lf 16846119099)) (node (lf 99517145063557) (lf 864796144299327662) (lf 53332555767885) (lf 3326257))) (node (node (node (lf 9740061023700435124228) (lf 100066832859176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 8781650092566125265038) (lf 1144046262788145326)) (node (lf 6936696433977169445004) (lf 9224227824150620029082) (lf 118761551708356) (lf 69827176546366)) (node (lf 56628540137479) (lf 106115557105825) (lf 140202833862871) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 11953940565911115702276) (lf 1013431976446263456)) (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 647245) (lf 62129722466349)) (node (lf 99516339626117) (lf 846777897163571364) (lf 101553901350691461298487312) (lf 1085497268139327664)) (node (lf 6509830161) (lf 9298023808194401632412) (lf 999917878962176150) (lf 3350935))) (node (node (node (lf 13221601413) (lf 1277980) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 56630151028807) (lf 59380406452260)) (node (node (lf 44531361898505) (lf 131954281152576) (lf 44531361898505) (lf 44531361898505)) (lf 62126769446929) (lf 7315628109) (lf 130307497500845)) (node (lf 118209782145171) (lf 101717107859607) (lf 132506252353681) (lf 8523849851)) (node (lf 55528357437477) (lf 4228309039) (lf 549489738181656602) (lf 3211559))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 486415151055273996) (lf 118210990497927) (lf 56631426072614)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 7449731087) (lf 140203907735783)) (node (lf 102265051635858) (lf 4228341787) (lf 14430134419) (lf 68727664902236)) (node (lf 125905692565637) (lf 35738289045536) (lf 53332555702301) (lf 3178821))) (node (node (node (lf 110512261111943) (lf 117659019165736) (lf 110512261111943) (lf 110512261111943)) (lf 4228243495) (lf 40136872591368) (lf 128108608430249)) (node (lf 12013756563) (lf 12282388627) (lf 62128917192783) (lf 62129856946225)) (node (lf 846763051944411276) (lf 103916399665309) (lf 118761551593620) (lf 140204578824383)) (node (lf 100617059377319) (lf 869299194305118368) (lf 1008928926708973774) (lf 3178833)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 26391030841352) (lf 125908377215173) (lf 123709555343520)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695688745) (lf 1695949) (lf 13429788193594314358860)) (node (lf 810733704834072708) (lf 846777897163456660) (lf 132506252353743) (lf 811091)) (node (lf 53330676293661) (lf 35738356244535) (lf 123709622509781) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 1572928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 56629748359175) (lf 130307497435301)) (node (node (lf 44533509398537) (lf 123158724870216) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783081) (lf 15906513101) (lf 1135037413527748780)) (node (lf 117659959222418) (lf 828762948696850582) (lf 8855446076609772716176) (lf 8523833403)) (node (lf 55528894341157) (lf 96114251527134608856891438) (lf 16846119067) (lf 3162411))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 127007486173319) (lf 128108608413863)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 16040730831) (lf 140203907735727)) (node (lf 1286173) (lf 12819341499) (lf 51132995624981) (lf 139105067180221)) (node (lf 1026919682631049348) (lf 35738289045536) (lf 68725718556701) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 131952670539816) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 119310502125765) (lf 132506789159081)) (node (lf 29139004465171) (lf 29140480991253) (lf 62127843418185) (lf 62129789829168)) (node (lf 2214780943) (lf 106115557138589) (lf 5839142934) (lf 140204511707326)) (node (lf 127005875314855) (lf 1613893) (lf 1144036915530088654) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3342715) (lf 4630814725) (lf 4630814725)) (lf 97318121824393) (lf 117111747289221) (lf 15504023779)) (node (node (lf 113809185431687) (lf 138550679928886) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605737) (lf 1679437) (lf 139104396091621)) (node (lf 1237015) (lf 30239992635415) (lf 132505178579145) (lf 2056419)) (node (lf 123705863938193) (lf 4362592311) (lf 123159866687700) (lf 3326229))) (node (node (node (lf 4764803079) (lf 1835104) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 56630687883271) (lf 1062975421309026468)) (node (node (lf 2951695242168969035784) (lf 138551887888456) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132503030849681) (lf 15906480269) (lf 62129856897071)) (node (lf 3959660571) (lf 101717107974313) (lf 5704933395) (lf 16980599003)) (node (lf 10773348927599370608644) (lf 140200686117047) (lf 53332555816989) (lf 3326251))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 1035945575462789254) (lf 1044962122311188646)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 13893165199) (lf 131407143362735)) (node (lf 51129237020685) (lf 12819325083) (lf 46734747664404) (lf 139105000063164)) (node (lf 30239321546759) (lf 106115691421857) (lf 105181121517887267174711324) (lf 3293511))) (node (node (node (lf 900812294115631236) (lf 105565196386356) (lf 900812294115631236) (lf 900812294115631236)) (lf 11879702671) (lf 128107668906181) (lf 1080992019110232232)) (node (lf 46731190509573) (lf 29140413874196) (lf 62127843418129) (lf 132507192107241)) (node (lf 4228046863) (lf 139101174472861) (lf 119311441748167) (lf 3162371)) (node (lf 127005338427527) (lf 55531042054213) (lf 53332488618016) (lf 3318163))))) (node (node (node (node (node (lf 141838207991812) (lf 3309933) (lf 141838207991812) (lf 141838207991812)) (lf 1384489) (lf 55531042021381) (lf 123710025113761)) (node (node (lf 95117487743109) (lf 131953475846196) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 8560262138234951729288) (lf 62129722662957)) (node (lf 99516339626131) (lf 103916265447573) (lf 101553901350691461298487368) (lf 8892402629997261095088)) (node (lf 4362346525) (lf 7084401006900703232156) (lf 118211661586583) (lf 3260675))) (node (node (node (lf 13221568645) (lf 125353990062096) (lf 13221568645) (lf 13221568645)) (lf 128105521160329) (lf 1026937276964839556) (lf 59380406698052)) (node (node (lf 113261375774854) (lf 123158187999296) (lf 113261375774854) (lf 113261375774854)) (lf 35737416572945) (lf 6241755205) (lf 132507057627309)) (node (lf 5838659591) (lf 34088551759894) (lf 132506252353737) (lf 1728691)) (node (lf 123158188531868) (lf 4228341815) (lf 8255152219) (lf 3309861))) (node (node (node (lf 9597689991) (lf 2080894) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 127007486189767) (lf 61029808136231)) (node (node (lf 7674566190327676371080) (lf 138552693194836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 5436465167) (lf 13503521126143398363182)) (node (lf 120407060603027) (lf 105565532881064) (lf 14698586323) (lf 1144052860663316666)) (node (lf 125906229469349) (lf 1144019871287689390) (lf 68725987057749) (lf 3309875))) (node (node (node (lf 9740205138888510980100) (lf 105564391079976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 44535120453641) (lf 128108608659625)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 1712209) (lf 1144045712428351662)) (node (lf 720662262378037388) (lf 106115557187765) (lf 118761551708308) (lf 8523825214)) (node (lf 10846928735012546469894) (lf 106115288670369) (lf 140202833862863) (lf 3260747)))) (node (node (node (node (lf 9798992004) (lf 3285391) (lf 9798992004) (lf 9798992004)) (lf 26940786647049) (lf 117111747322053) (lf 123709958062240)) (node (node (lf 112711552835717) (lf 109963377180726) (lf 112711552835717) (lf 112711552835717)) (lf 1450033) (lf 745549) (lf 68726792429645)) (node (lf 117108525670533) (lf 846777897163571348) (lf 123709085573321) (lf 1007715)) (node (lf 6510092321) (lf 9298010295745849426076) (lf 972895731106496662) (lf 3178761))) (node (node (node (lf 11074183301) (lf 1376296) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 43435608825863) (lf 130307766132933)) (node (node (lf 18143082815497) (lf 138551351017536) (lf 18143082815497) (lf 18143082815497)) (lf 91880723694654925561987088) (lf 6241755149) (lf 139104127393965)) (node (lf 118209782145159) (lf 105015642742935) (lf 8855446076609906966728) (lf 8389615707)) (node (lf 29139809902597) (lf 69823216672815) (lf 16846151899) (lf 3227943))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 127007083520135) (lf 60480052314150)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 495439944778039310) (lf 132507192058063)) (node (lf 119857237680274) (lf 8254906427) (lf 14698569875) (lf 8389607532)) (node (lf 125906229436549) (lf 4362584112) (lf 68725987057693) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 43985364631560) (lf 132506789388489)) (node (lf 14161240211) (lf 12550824083) (lf 53331750412305) (lf 62129856716849)) (node (lf 846764701413179532) (lf 139100906021045) (lf 1761367) (lf 140204578693311)) (node (lf 96218610196615) (lf 869299194305052832) (lf 1144037465621479638) (lf 3211601)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 26391030824968) (lf 117111478853765) (lf 1859683)) (node (node (lf 3154255887) (lf 125356540198966) (lf 3154255887) (lf 3154255887)) (lf 35737416622097) (lf 1794253) (lf 13429734148748914294828)) (node (lf 954848892909928580) (lf 1499191) (lf 123709085573265) (lf 811059)) (node (lf 53330676293649) (lf 4362592315) (lf 119311441764553) (lf 3244303))) (node (node (node (lf 1105927) (lf 1638472) (lf 1105927) (lf 1105927)) (lf 483373) (lf 56630687948871) (lf 1062977070778040516)) (node (node (lf 2951623176328392572936) (lf 125357748158536) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132503030849705) (lf 14027432077) (lf 1957999)) (node (lf 117659959222406) (lf 855785096552431766) (lf 1728595) (lf 8255135803)) (node (lf 55528894275589) (lf 106115691405495) (lf 1126021967331868826) (lf 3195179))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 127008023044231) (lf 131407143297191)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 14027448463) (lf 132507191861423)) (node (lf 18143888236565) (lf 12685107379) (lf 51132995510293) (lf 16980590828)) (node (lf 1368103) (lf 4362469408) (lf 68725718491165) (lf 3162439))) (node (node (node (lf 900799099506311300) (lf 138549740404776) (lf 900799099506311300) (lf 900799099506311300)) (lf 4058562945784431820814) (lf 119311039013063) (lf 1080992019110461640)) (node (lf 46731190509587) (lf 3557179428) (lf 44535388905489) (lf 508967238280806448)) (node (lf 4228128791) (lf 139101174472885) (lf 47834259308566) (lf 140204511576254)) (node (lf 127004935774343) (lf 46734412161093) (lf 1843297) (lf 3244381)))) (node (node (node (node (lf 2508919334607006007301) (lf 1179664) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168335497) (lf 125907840311429) (lf 15436906723)) (node (node (lf 113811198713999) (lf 139650191573046) (lf 113811198713999) (lf 113811198713999)) (lf 26941055115281) (lf 5436448837) (lf 132507057823949)) (node (lf 3691175955) (lf 34638307581975) (lf 114912724066449) (lf 2056403)) (node (lf 123708011454621) (lf 69823350956087) (lf 119311374647496) (lf 3244315))) (node (node (node (lf 4764852231) (lf 1867876) (lf 4764852231) (lf 4764852231)) (lf 1532077) (lf 12027664488512367419398) (lf 1062977070777794724)) (node (node (lf 88520417992841) (lf 139651399532616) (lf 88520417992841) (lf 88520417992841)) (lf 106114751766697) (lf 1062963875027648652) (lf 69826572574799)) (node (lf 6107144219) (lf 106115288719529) (lf 6107619411) (lf 16980598971)) (node (lf 99517413531813) (lf 140200686117039) (lf 68725718605909) (lf 3178801))) (node (node (node (lf 40134925950983) (lf 138548935098396) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 1035945575865442438) (lf 1071984270166769830)) (node (node (lf 3025491222364862709779) (lf 139653278580836) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959873587) (lf 16040845519) (lf 140203773255855)) (node (lf 88521223397525) (lf 16845889723) (lf 50583239688212) (lf 16980476092)) (node (lf 56628540153895) (lf 106115691389089) (lf 123710025195735) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 109963242962996) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 119310502109321) (lf 1080992018976014504)) (node (lf 46732801187861) (lf 3557064724) (lf 62128917192777) (lf 132507192107217)) (node (lf 17593931055118) (lf 103915996946589) (lf 122610110881991) (lf 3187075)) (node (lf 127005875298439) (lf 46734143692805) (lf 6510313504) (lf 3162467))))) (node (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 11953868503918762827780) (lf 123709622460577)) (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 8560262142083443769480) (lf 68727060930637)) (node (lf 117108525670547) (lf 101716973625493) (lf 101553310987325458780586000) (lf 1085498367919390896)) (node (lf 6509830173) (lf 9298023808194401697964) (lf 122609976533143) (lf 3293443))) (node (node (node (lf 10000375941) (lf 126453501706256) (lf 10000375941) (lf 10000375941)) (lf 6789194545579406164104) (lf 1630279) (lf 59380406698020)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 7315497029) (lf 139104127590605)) (node (lf 5838921751) (lf 105015777091751) (lf 123709085524113) (lf 137454121795762)) (node (lf 1351717) (lf 69823216705591) (lf 6241869851) (lf 3326245))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 113812943986823) (lf 60480052543558)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 7449731143) (lf 13503584177088541343790)) (node (lf 120409073885339) (lf 1531963) (lf 14295916691) (lf 2072701)) (node (lf 125905424130181) (lf 1581121) (lf 53332555767837) (lf 3244351))) (node (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 53331750412361) (lf 1974385)) (node (lf 846764701413228692) (lf 106115557187741) (lf 972894631594852500) (lf 8523726910)) (node (lf 10847144907794660253702) (lf 7121298999747529801888) (lf 140202699612375) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 26391030841380) (lf 125907840344261) (lf 123709957996704)) (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 745551) (lf 68726792429613)) (node (lf 117110136348821) (lf 828761849185206420) (lf 132505178595529) (lf 1007699)) (node (lf 35736342732817) (lf 9298023808193998979228) (lf 999917878962077846) (lf 3211529))) (node (node (node (lf 13221666949) (lf 1474612) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 26940249612297) (lf 139650862661696) (lf 26940249612297) (lf 26940249612297)) (lf 91882494582086001678942224) (lf 3984911095072614285324) (lf 1080994217999302828)) (node (lf 100065692762246) (lf 855785096552530086) (lf 8855378520966094717072) (lf 8389615675)) (node (lf 55528894308389) (lf 8523341879) (lf 14967070875) (lf 3309863))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 14027448519) (lf 132507192058031)) (node (lf 119859250954395) (lf 8254873627) (lf 981902380739747986) (lf 8389607516)) (node (lf 810742502202318980) (lf 4362584096) (lf 68725718556749) (lf 3260741))) (node (node (node (lf 110510650499205) (lf 125355600674856) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 43985364615176) (lf 132506789388457)) (node (lf 7748434236364146507923) (lf 837769598330101906) (lf 62127843434513) (lf 62129722499121)) (node (lf 2214813719) (lf 139100906021021) (lf 47834326425623) (lf 140203773386943)) (node (lf 127005338443943) (lf 869299194036617376) (lf 1144037465621479630) (lf 3293521)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 101716168335525) (lf 125907571875973) (lf 6913040483)) (node (node (lf 5301739535) (lf 126456051843126) (lf 5301739535) (lf 5301739535)) (lf 62126769446959) (lf 1794255) (lf 13429788193594314162220)) (node (lf 954862087519248530) (lf 34638307680295) (lf 132505178595473) (lf 679987)) (node (lf 10625756967207516209168) (lf 69823350956091) (lf 123709622509769) (lf 3178773))) (node (node (node (lf 1543577607) (lf 1736788) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 47834057990151) (lf 1062977070778040484)) (node (node (lf 2951695233922430500872) (lf 126457259802696) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751783057) (lf 15906480325) (lf 69826572574823)) (node (lf 1269787) (lf 855784546461073558) (lf 5839167571) (lf 13946306041455445753914)) (node (lf 10773132750418941878276) (lf 140200686117051) (lf 53332555817045) (lf 3244331))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 963883583378350214) (lf 1071984270166999238)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 3691421747) (lf 14966972615) (lf 140203773452495)) (node (lf 51129237069845) (lf 12685107355) (lf 50583239802948) (lf 139105000063164)) (node (lf 30239724216359) (lf 106115691421881) (lf 105180088500219139439820828) (lf 3211591))) (node (node (node (lf 900812293645844612) (lf 139649252048936) (lf 900812293645844612) (lf 900812293645844612)) (lf 11879702695) (lf 119310502125705) (lf 1080992019110461608)) (node (lf 46732801122323) (lf 3557179412) (lf 62128917192781) (lf 62129789599792)) (node (lf 1812127759) (lf 106115557073053) (lf 5839044630) (lf 140203706269886)) (node (lf 100617059360903) (lf 55530505183301) (lf 53332555735073) (lf 3277149)))) (node (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (lf 101716705222821) (lf 125908377182341) (lf 1876069)) (node (node (lf 95667176464518) (lf 109964048269376) (lf 95667176464518) (lf 95667176464518)) (lf 62125695672361) (lf 6241787981) (lf 132507057823917)) (node (lf 5838659603) (lf 34088551858214) (lf 132506252353741) (lf 2056371)) (node (lf 123708011454609) (lf 4362592303) (lf 123159866687688) (lf 3244321))) (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 12027736546106405347334) (lf 1892455)) (node (node (lf 114910844559501) (lf 117661971955796) (lf 114910844559501) (lf 114910844559501)) (lf 97318390276241) (lf 1695823) (lf 69826572574767)) (node (lf 6107389979) (lf 106115288703145) (lf 5839151123) (lf 17114816731)) (node (lf 95119098552453) (lf 140200551866551) (lf 51133398294557) (lf 3211569))) (node (node (node (lf 40134925950981) (lf 139648446742556) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488437388) (lf 1646665) (lf 1071983720075411622)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14966972559) (lf 1144046262788341966)) (node (lf 103914654638235) (lf 12550824091) (lf 119311307530389) (lf 2089087)) (node (lf 56627600613383) (lf 106115691323553) (lf 140202833862875) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 117659824472116) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 8560262142083443769540) (lf 1941613)) (node (lf 46732801122309) (lf 101716973740181) (lf 53331750363153) (lf 132507192074449)) (node (lf 34087008157710) (lf 139100905971885) (lf 122610110881943) (lf 3195139)) (node (lf 819750800968704134) (lf 55530236715013) (lf 6510215200) (lf 3309923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x614475c39b079d 0x23be217857091db 0xcc2478c4350ae1 0x70c18948f385c6) (w 0x1cac3b248f58216 0x15ca47cc3af11ef 0x9540b148fb8a6e 0x1c3c2ab48fd84a6)) (q (w 0xef412048ff8e96 0x1c3c3b24901876e 0x241625c80909207 0xc8a483c5e90b11) (w 0x15da484c64b0e2a 0x75c18f490b885e 0x1edc0dc8239075a 0x1e043be87830f42))) (q (q (w 0x1962486c0050ef6 0x1adc3b1490f8e46 0x7140de86ae9223 0x1c942b084b70622) (w 0x24c04d80c69227 0x1c743b849158932 0x1a6c0178422922f 0x1cec3aa85630aca)) (q (w 0x3840a549198a8a 0xd5c0a8415d82ba 0xc8248dc16502da 0x247e3b2891d8e22) (w 0x1592490c7170ae5 0xc82491c7550e3a 0x249e093892585ae 0x1562494c7390ea9)))) (q (q (q (w 0x1cac3a7492b8a6e 0x1784221858e925b 0x24c620a8566925f 0x24a442149338222) (w 0x1a6c41e4935908a 0x24e630b8646926f 0x24a249dc7390eb1 0x22ac453893d8d36)) (q (w 0x21ba49fc8ad115e 0x21cc43b8875127a 0x210449b89349283 0x205c3f049359086) (w 0x250e1ba893a926f 0x251e4218945908a 0xdfc3ac49499066 0x19c441e494b8e72))) (q (q (w 0x20b419e8832929b 0x7cc32d494f9062 0x196a4a9c44912a3 0x254c41649558892) (w 0x20c441f8839106a 0x20fc41a882d0cd6 0x255e224858c92a7 0xbe24acc72b0ec1)) (q (w 0x1c3c3b0495b85ae 0x20ca4afc57112bb 0x158a4b0c82d067e 0x1cac3b14963881a) (w 0x259e39c875692cb 0x1d924b4c44b0b1d 0x178c4b4496b873a 0x25b639e836292d3))))) (q (q (q (q (w 0x256a4b7c2bd0481 0xc7a009c0130022 0x15aa138c27104da 0xe441e94971881a) (w 0x25d634d875c92e7 0x1f9a4bbc7290ec9 0x8e424887b90ff6 0x25ee0f8833292f3)) (q (w 0x4244bec2e70619 0x1324265895e92ff 0x260616583e88997 0xc4a4c1c44b0019) (w 0xdd43ac4985837a 0x8e43c587ba930f 0x26262a185648f77 0x18a24c5c5370ab5))) (q (q (w 0xe043ac498d8e2a 0x264639e8240931f 0x264e24284b1090d 0x1d724cac24d0481) (w 0x41c2b549978d42 0xbac0064999881a 0x26760f9865c9337 0xcd24cfc3810619)) (q (w 0xefc12049a183d6 0x2696340883c9347 0x18a24d3c5c51085 0x1cc43b249a98c2e) (w 0x26b634d87009357 0x16d24d7c7250665 0x1c5c2ad49b18e76 0x1ee63dc82389367)))) (q (q (q (w 0x16d24dac6b70ecd 0x191a0a2c54d028a 0x1c2a4dbc6170d6e 0x15ca4dcc6a30582) (w 0xb8c4cf49bb9206 0x19cc165822e933f 0x26fe2e6874e937b 0x30a4e0c6810ea1)) (q (w 0x6041ea49c38106 0x271e38e8778938b 0x18e24e4c39d063d 0x1d0c39349cb8826) (w 0x273e38b82f6939b 0x1b1424889371011 0x27461f98468926f 0x6344e9c3a307a5))) (q (q (w 0x275e39c877093ab 0x1e024ecc0611039 0x143db89db9026 0x18e412b86b093bb) (w 0xdfc12049df8c6a 0x276c3f149e186da 0x17e24edc491000a 0xb5c17a49e38b92)) (q (w 0x279e40987e293cb 0x18d24f4c70d0c4d 0x1a9c31b49eb8d4e 0x27be16b831e93db) (w 0x9024f8c0890189 0x1e224f9c36f0706 0xb9c07747898f16 0x27d638986248f17)))))) (q (q (q (q (q (w 0xba439349f78aae 0x25f6082897c93f3 0x83a4fdc105133d 0xba412049fd835e) (w 0x2806085899e93ff 0x27ba501c72b0e95 0x1cec3934a05873a 0x171c07e8558940f)) (q (w 0x282e1d787649413 0xfaa506c1af0c51 0xfec44f4a0f876a 0x14dc2b84a11914e) (w 0x1c2412887009427 0x285e38086b3142b 0x1d3250cc7410481 0xa341ea4a1b8d12))) (q (q (w 0x287e28185fe943b 0x1d2a510c3fb0aad 0x1e040024a238cfe 0x9dc1f447818f06) (w 0x9dc1f6478384fe 0x12cc3594a2584fe 0x2732513c7030e12 0x1eec4084a298a92)) (q (w 0x22541fd888c9457 0x28be253874a945b 0x28c60fc89ff0661 0x902519c2e30615) (w 0x13f42364a3583de 0x27764ee8238946f 0xbda51cc1c91465 0x11a251dc74f0e22)))) (q (q (q (w 0x1edc11c4a3d89fa 0x28fe38a831e8f6f 0x29062ac870f0e95 0x1242521c70d0c49) (w 0xd9412047e38fc6 0xdf41b58240948b 0x2926387874e948f 0x1aac31b4a4b8aae)) (q (w 0x293e4d982f8949b 0xbba528c2530619 0x1aa431b4a5381d6 0x295e1f9855a94ab) (w 0x1252cc7110ec9 0x17f23bdc77d0ef6 0x46c2bb477d8b8e 0x2976174836294b7))) (q (q (w 0xe1252fc7390ee5 0xe5c5154a6184b6 0x1d843b282730d8a 0x299616b832294c7) (w 0x15d2533c41f0c71 0xd641c54a698e2e 0x1a043a54a6b84b6 0x29be04380c894db)) (q (w 0x15aa538c7110e9d 0x3c42b44a73883e 0xbac3934a7585ee 0x7cc4324a778a8e) (w 0x3f417b4a799116 0x29f61cd89ee94f7 0x162a53fc1870bf9 0xd7c3934a818a86))))) (q (q (q (q (w 0xd5c1c34a8386c2 0x2a1615283d4870f 0x2912543c70f0ae1 0x8f41c74a4586e2) (w 0x60430743898712 0x2a261f9856a871f 0x159a545c0230911 0xe8c3b24a8d8a86)) (q (w 0x2a462e9874e951f 0xbe4549c7150c4d 0x1c242598702952b 0x2a6614080a4952f) (w 0x291254dc7130c8d 0x2a761f783eb056e 0xfac1f882c31201 0x2a8635b8760953f))) (q (q (w 0x19da551c5d30ab1 0x165c24084850a4a 0x8ec11e83c4954b 0xed41dc8240954f) (w 0x2400381309553 0x2ab6043816c9557 0xb4a557c6d90481 0xfbc1f5827d049e)) (q (w 0x2ace1a9838a9563 0x1bda55ac5e10b11 0x17742c44ab78d6e 0x152c2c64ab98a92) (w 0x1dd255ec12b1577 0x90255fc3bb0bc6 0x18ea560c36706ee 0x28442ad4ac387e6)))) (q (q (q (w 0x2b1e30b8648958b 0xc2a564c72b1521 0x2b2e11e82e503a2 0xcca566c19d07e1) (w 0x1b8a567c05500ae 0x1b0c4bc4ad189b2 0x1c4c3254ad38d82 0x2b5e30d865895ab)) (q (w 0xfba56cc6b7158d 0xee45604adb8572 0x283a56ec3ef07e2 0xb1415c82411582) (w 0x1c343234a0f95ba 0x2b8628c861295bf 0x1d32571c5dd0c19 0x109c32f4ae58d02))) (q (q (w 0x2ba6340862a95cf 0x184575c50108dd 0x2bbe13b83ee95db 0xed41dc82c50481) (w 0xcba578c3eb07e2 0x10bc3254af383f2 0x1ad43234af58c2e 0x2be656a857495ef)) (q (w 0x90257dc6b50ec1 0xeec1974afd876a 0x2a062c98a8095ff 0xc4a580c3f30c51) (w 0x15c2581c0210046 0x24aa582c42f15aa 0x14c0ff4b078ba6 0x1d5a584c27f065a))))))) (q (q (q (q (q (q (w 0x10bc2ba4b0b8d36 0x265613c8994961b 0x2562587c04b0cb5 0x1c6c3b94b118d6e) (w 0x1c8c1854b138cbe 0x2c5e391830e962b 0x1c2258cc27d0ee5 0x1258dc66d0a4a)) (q (w 0x178c2c747898f12 0x186c330865a963b 0x2c86128863a963f 0x2912591c06108dd) (w 0x140437c4b258572 0xee4577832e964f 0x2ca60fe833295df 0xfbc595c3b91489))) (q (q (w 0x10bc3264b2d87e2 0x2cc61a983c4965f 0xc3a4d1c3c11345 0xa0c1974b33839a) (w 0x1ce41e08773166b 0x23cc13f8332966f 0x1cf41208b3985c6 0x23cc59c8b309677)) (q (w 0x2cf622684869663 0xc3a59fc39111ed 0x178c2c54a5194a2 0x7541c883349683) (w 0x2d1635b86f29687 0xcba5a3c6b50ef1 0xa40b64b498722 0x2d3630b864a9697)))) (q (q (q (w 0x2d3e33f87290eb5 0xc325a8c72b151d 0x2102598c2e31662 0x23ca5a9c81d0552) (w 0x2cdc4f04b558776 0x28643b94b5785c6 0x2d6e20981d096b3 0x2d762928667090d)) (q (w 0x2d7e024804f0185 0x4ce09a800b0265 0x4d600580070229 0x18d25b0c5011039) (w 0x9025b1c69d081e 0x2a8a5b2c37906d2 0x8fc1c64b6781fa 0x9f452f4b698476))) (q (q (w 0x1c7c3b94b6b96ca 0x2dbe30d865696db 0x2d725b8c2510c6d 0x1b4c50c4b5d889a) (w 0x1f325b9c7770eea 0x10244f3c49113ce 0x2dde340868716eb 0x2c965968b2515e1)) (q (w 0x2cb61b882c507e1 0x1d545bcc71b0c75 0xa412a81d096f7 0x2416015890496fb) (w 0x24ba54cc04f1531 0xd7c529492f8b2e 0x294e3a98a6a86bf 0x25a2535c33916a9))))) (q (q (q (q (w 0x173453f49698b2e 0x1e1e3c3800496ab 0x123bfc77f0009 0x1ecc11c40058f0a) (w 0x8e63da82388f0b 0x1242170c7c505c1 0x1f8424847b38fbe 0x1f163f284908f6b)) (q (w 0x12423efc7e70921 0x200430c44918fd2 0x1f963ff86188fc3 0x1cda30cc7fd0c31) (w 0x206c39b47e79032 0x1ea640a87a88e6f 0x1e123eac8150fa9 0x20543d94785902a))) (q (q (w 0x186640a86188f67 0x8e23bfc8170efd 0x205c3da4239902e 0x1e6640987988f6b) (w 0x1eb23d1c8130f45 0x204c3e647ad9026 0x1f6640987d88f9b 0x123e7c80d0f9d)) (q (w 0x20343e24005901a 0x1f463fd87d08f8b 0x1fba3edc7fb0fb5 0x1fec3c347e98ff6) (w 0x1f7e3fd87de8f0f 0x1ec23d3c7c90f4d 0x1f243c847b18f92 0x1e6e3e4879a8f23)))) (q (q (q (w 0xcd23e1c7c90f85 0x125448c47c99462 0x1fee1ec8b6a8fdf 0x2a523fec0071229) (w 0xe6c49347ff835e 0x20360d7862a9003 0x204e0d7898d05e9 0x3240ac5e50931)) (q (w 0x15ac2a38817882a 0xb644ee48198aca 0xbdc0d6881b85b6 0x49c190491585fa) (w 0x147c38049198736 0x177c40a4a318d3a 0x2a5612d8758902b 0x12dc38e8b6b8d5e))) (q (q (w 0x2dfe49185650ad6 0xc325c0c3af124d 0x1c7c3a08a510716 0x2e1616b82f69707) (w 0xf3a5c3c9a30661 0x10bc4414b898746 0xa1c1e14b8b90fa 0x2e3639c89d70eea)) (q (w 0x15dc29f84310f01 0x13d42574b8f8ae6 0x1a342ea83f700fe 0x221435b888289eb) (w 0x2e4e15583d29723 0x325cac1c3061d 0x1d525cbc9af03e2 0x144c3044b6b96d6)))))) (q (q (q (q (q (w 0x2daa5cdc5e51733 0xbd25cec563096e 0xef41f74b9f835e 0x2bf23fdcb650ff6) (w 0xfc41f582b70586 0x2e861dc83ee95fb 0x2e8e57e8b65056e 0xfaa5d2c3f30ad1)) (q (w 0x1c445cf47fb8ff6 0x1ad43b14ba795ca 0x2ea638d87290cbe 0xb945d5c02d0615) (w 0x1f2c2034acb9596 0x189c386874a975b 0x14ec29c89da975f 0x2ece27e846e9763))) (q (q (w 0xbda5dac4f70c01 0x9444c84bb79366 0x27724c8c75d0eb2 0x1dd25dcc1d903be) (w 0x1ad43794bbb8e72 0xb412b81d0977b 0x1d6438f830b061a 0x7541074bbf8eba)) (q (w 0x2b2c1864bc1834e 0xadc1204acb85ca 0x7743244bc38586 0x12425e2c6170d6e) (w 0x325e3c4eb09ee 0x1c742c64bc9820a 0x2f360ee8ac69797 0xf525e7c5bb0bf9)))) (q (q (q (w 0x201434c4bd1854e 0xb7c1904bd38fbe 0x2f5e2db85fc97ab 0x28ca5ecc5b70aad) (w 0x1cf43ac4bdb8672 0x2f7e2e18bb497bb 0xf4a049c4b90125 0xc42114be18736)) (q (w 0x2f960ee864a97c7 0x12025f3c3af0ecd 0x43c2b24be9888e 0x2fb6221890697d7) (w 0x189a5f7c1110ac9 0x2d3c3b04bf18356 0x2fce388831e969f 0x3325fac1db0645))) (q (q (w 0xcc25fbc08300de 0xea43b24bf98672 0x1adc3784bfb8e66 0x2ffe340862497fb) (w 0x108a600c72b15c9 0x5b42b484b90056 0x16542b24c03821e 0x301e16e8718980b)) (q (w 0x1922604c72f0e9d 0x1d8a605c6bb03b2 0x1d9a606c26504d2 0xd0a607c26504d2) (w 0x3046189831105c6 0x304e3d988030d2d 0x304a60ac2470942 0x2fcc6064c17848e))))) (q (q (q (q (w 0x1ef25f9c26504c6 0x306e1588c198f0a 0x1faa60ec0190c55 0x307e28487eb8f66) (w 0x1a5a610c4490b11 0x1e243e94c23848e 0xc32612c019080e 0x162a613c2e30672)) (q (w 0x2dca614c5430b2a 0xce41dd83e906e2 0x30b6095800c9857 0x99418f4c2f825a) (w 0x30ce30b87189863 0x30d6346840113ed 0x1a3424e8a430e95 0x30e6020864a986f))) (q (q (w 0x30ee1348263158d 0x189a61ec6cb11c1 0xdcc42e4c3f8c2e 0xdd46134c4186ea) (w 0x30e601f8c389887 0x308a622c49d080d 0xe4418f4c478942 0x312e36587089893)) (q (w 0x5fa626c6170c49 0x6c460e4c4f8282 0x314627387e2983b 0x314e19c83751465) (w 0x315625284ab0c55 0x1d62602c5431809 0x31661888c578e3e 0x12ac60b4c5b86ea)))) (q (q (q (w 0x31763dd8806982f 0x1ccc3b24c5f9846 0x12ac3124c61872e 0x3196365877698c7) (w 0x30e2633c4490cad 0x150c2b44c698c2e 0x31b633f875498d7 0x31be2ff84c30ec1)) (q (w 0x1c62638c68f0e99 0x1d32310c7490c42 0xb8c5fc47499486 0x31ce273846c97f3) (w 0xf3a63ac0310019 0x99c6274c77872a 0x1a3c4f48c70989f 0x31ee0fc833698f3))) (q (q (w 0x1d4263ec0170421 0x16544ab4c7f848e 0x4440064c818a86 0x150c08785689907) (w 0x321e1c88764990b 0x27da644c1a70c55 0x1b12645c49d0942 0x1ccc3b1480b9016)) (q (w 0x323e36889d6991b 0x32461bf86a312cd 0x324e08d81d5066d 0x325624e84a111fd) (w 0x1a5264bc5cd0bf9 0x1b1264cc7df100a 0x1f643f14c9b9022 0x1de45848590993b)))))))) (q (q (q (q (q (q (q (w 0x32862e285fc993f 0x1ee2651c72d0e9d 0x1962652c28f0536 0x2dca653c6cf03f2) (w 0x30ae1dd8c2b058a 0x195a654c0a5018d 0x112436585910e42 0x16842c54cab8cce)) (q (w 0x32be38d8778995b 0x32c6225812d0b19 0x25e2659c9a30ee9 0x14e42ab4cb598c2) (w 0x32e639e875a996f 0x32ee190871112d5 0x2d6265ec90116e5 0x2d6616282b91202))) (q (q (w 0x32fe1b9810f184d 0x1d2a660c80f0d89 0x131c3254cc38d1a 0x33160ee8617179a) (w 0x2d6433386cb152d 0x150c6104cc78d96 0x11242434c218b2a 0x307a665c6671993)) (q (w 0xfcc2354ccd8986 0x14e45ec4ccf8ace 0x334636486f297b3 0x1de2669c6810df1) (w 0x13e43004cd589b2 0xb1415c824099af 0x336e38f830e99b3 0x337608d84270b21)))) (q (q (q (w 0x27da66fc5c51135 0x1262670c5c50d02 0x2df40b14ce38886 0xaec0644ce58622) (w 0x33a6084800c99cf 0x1222675c5431265 0x1cb43a54ced8822 0x264c212848499df)) (q (w 0x320e0848c829327 0x11fa65dc39d1975 0x11fa678c487004a 0x4242b34cf3884a) (w 0x2eae5d5830c99eb 0x275c67bc2870dc1 0x11c2404cf99776 0x104428e848099f7))) (q (q (w 0x4b42c74cfd80de 0x152c0064cff8896 0x285e3688a169a03 0x1dca681c08902d9) (w 0x1a844944d058da6 0x43c523830c9a0f 0x2df439283109a13 0x343626986e29a17)) (q (w 0xf4a687c7290e9d 0x12dc2114d119876 0x345627385fe9a27 0x201268bc0430879) (w 0x346634a84090fa2 0x346e1cc81e1063d 0x191a68ec1e30645 0x17fc68fc4c30982))))) (q (q (q (q (w 0x348e1cf8d109a43 0x3496065801f0191 0xcba693c6cb0e09 0x179c2c44d2983d6) (w 0x1de435a86489a57 0x34b63a787290e1a 0x193c697c4d908b1 0x135c2c384569a63)) (q (w 0x39c0a84d3380aa 0x34de0c9877c9a6b 0xf3a69cc70f11dd 0x14343084d3b873a) (w 0x34fe26b845c9a7b 0x1fea6a0c69b0ea9 0x33645d047fb8776 0x350e578836916ca))) (q (q (w 0x1d226a2c3fb1495 0x35261fd8d478d02 0x11aa6a5c6cb16b1 0x1245874d4d87f6) (w 0x353e34e870a961f 0x17fa6a8c67f0c49 0x135c22c4d5389fa 0x10ac3234d558b16)) (q (w 0x24041f54d578d72 0x17f26adcb2d1ab3 0x49c47d4d5d8302 0x358621784689abf) (w 0x23ea5adc41516b5 0x1f2c2044d638236 0x21c0664d658ef6 0x35a60c385fe9acf)))) (q (q (q (w 0xf9a6b5c1871aa5 0x2b544774d6d86ee 0xe4408d833503aa 0x2b5621788f71216) (w 0x35be34f81c90c6d 0x17e26b8c5c51259 0x6342ff4d7389fa 0x35de30d86369aeb)) (q (w 0x2cd26bccc750ad1 0x150c2c64b35850e 0x35f65ad856a9af7 0x7e436c8b6d15fd) (w 0x360602982009aff 0x1d826c1c37b1275 0x9441f44d858d7a 0x132e26584cc9b0f))) (q (q (w 0x158a6c4c6bd0852 0x2cd450c4d8b8a86 0x36364d187770eea 0x158a6c7c3fb0c51) (w 0x364e2cc8d918826 0x26226bec5991af9 0x35f418749898b26 0x36561da89949afb)) (q (w 0x28ca6cbc2770401 0x14943854d959b2a 0x2e8e0cf8ba29b33 0x2cca51cc37d1471) (w 0x4b46bd4d9b8216 0x2f260858bc89b3b 0x18426cfc5b90bf9 0x1c9a6d0c5970a4a)))))) (q (q (q (q (q (w 0xbc2b24da38c36 0xb9c63a4da58ac6 0x369e2b48313061a 0x287a6d4c2d70e31) (w 0x39c0974dab8316 0x14942cb86089b5b 0x43420a856a9b5f 0x36ce295860e9b63)) (q (w 0x1b5c6dac4450cad 0x36e636587709b6f 0x274a045c08b1235 0x36f61528dbb8312) (w 0x1b446dfc5e50eed 0x370e16b8a7a9b83 0x1d726e2c257039d 0xdec3ac4dc786f6))) (q (q (w 0x372e31985689b93 0x33ca2b3c4130acd 0x14942cb86a119e2 0xde43ab4cf39b32) (w 0x263a6e6c6a90e72 0x104c31e4dcf8e72 0x162c26b858c9ba3 0x37560c685fc9ba7)) (q (w 0x1dd26ebc2a507a5 0x25aa1b0c36106b6 0x6743074dd98e56 0x162402a858a9bb7) (w 0x377e0c683d29bbb 0x1a6c31b4de18736 0x1a6c35084229bc7 0x1dc467b87749bcb)))) (q (q (q (w 0x379e078856a99ef 0x16544b14de985ee 0x143c2444deb8a86 0x186c0fa865a9bdb) (w 0x1c746ee4def889a 0x6241558be09be3 0x37d628c860a9be7 0x15aa6fbc2cb0e15)) (q (w 0x151c2b24df98826 0x37f634d8cb89bf7 0x1ac26ffc2790e0d 0x151c2b34e0184ba) (w 0x381630d86389c07 0xf324d8c5dd1361 0x1cfc2da4e07873a 0x37740064e098bbe))) (q (q (w 0x383608d83209c17 0x383e2b1871d0ea9 0x1972708c4b10966 0xe741904e138892) (w 0xaac28086f69c2b 0x386612d86b09c2f 0x1bda70dc5491bb9 0x2240664e1d854e)) (q (w 0x38861c089749c3f 0x388e39c83811615 0x1c0a712c50f0e11 0x18f2713c70b09a6) (w 0x1b543814e29834e 0x38b60c983d49c57 0x1202717c2050cf1 0x1b443844e3189a2))))) (q (q (q (q (w 0x38d622c85889c67 0xf3a71bc1f50459 0x104c6c54e39831a 0x38ee2a4858a9b17) (w 0x18d271ec739157d 0x371639086391b8a 0xf5271fc5250911 0x390e1538e41830a)) (q (w 0xcd2722c26f0d8d 0x7cc1994e47990e 0x392e0c28b889c93 0xc3a6c3cd8712cd) (w 0x17946474e4d85c6 0x393e3d681e8991f 0xc32728c255039d 0x7147264e538676))) (q (q (w 0x1bc2404e558676 0x33c425b84249caf 0x144c50b4e5988fe 0x24841914a178926) (w 0x162c22a8d009cb7 0x2240b24d018b1e 0xe4c06889dc9cbb 0x397e18f8d1b0646)) (q (w 0xc2a730c27d0dc5 0x25ba731c1c505ca 0x14dc2ba496f8566 0x1364025845c9ccb) (w 0x1972733c47f0912 0xeb44bc4e698d96 0xc40e74e6b874e 0x21361c0884c9cdb)))) (q (q (q (w 0x191c325826f03c9 0x39c630d89509cdf 0x32e612089f31971 0x39ce07b80ff0f11) (w 0x1e2a73ac5c51495 0x26c273bc5470212 0x146424c49b18a92 0x268c52f4e798a1a)) (q (w 0x39f649083209cf7 0x1d5412d83530481 0xbfc1774e7f8eb2 0x7c11342ef81c6) (w 0x206c17b42ff8052 0x34ae2a48d2a9037 0x3a0627f818b0bfd 0x39c2741c6ab0c75))) (q (q (w 0x2fd40dc4e718cca 0x1edc3c387a30252 0x9243a84e858f72 0xa2427086e09d0f) (w 0x3a1e74382f49d13 0x15d2745c71f15dd 0x3a3609483230086 0x26ea747c4c1087d)) (q (w 0x4445ca4e918746 0x25ee096897a9d27 0x33aa74ac185079d 0x64c64b4ceb8b2a) (w 0x70c010822c9d2f 0x7c407381309d33 0x2b5a74dc32f06c6 0x171c53f4ad783f2))))))) (q (q (q (q (q (q (w 0x25764ae85729d3b 0xc8a74fc725061d 0x72452a4ea1824e 0x247e1d7891e9d47) (w 0x3a962a185950acd 0x192753c6cb14bd 0x6541ea4ea98f22 0x186c6334eab8556)) (q (w 0x3abe25384689d5b 0x1642758c4b70841 0x3ad63bc8eb38e3a 0x17e275bc6cb144d) (w 0x240456d4eb988c2 0x2b6e6ad8b2d148a 0x38926adc4130ad1 0x6fc1184e258da2))) (q (q (w 0x3af625986349d77 0x1aba75fc2e9065d 0x15a2760c4bb04ba 0x3c45444ec38e3a) (w 0x3b1e3698b649d8b 0x1c62764c4d10c25 0x127c2ed4ecb8e62 0x14942cc86129d9b)) (q (w 0x2a1e2608a869d9f 0x13942ff4ed198de 0x3b561dd8a5e9da7 0x39ea76bc0310841) (w 0x3b6e3518ed98d96 0x3b76350851f0e15 0x1dd276fc37b132d 0x3c44ad4ee18e52)))) (q (q (q (w 0x380625d8e009dc7 0x362a623c6ef188d 0x66c72e4d8b8b2a 0x20662cc88189cbb) (w 0x30525c1c7391705 0x173c61a4c158dde 0x2c9619c8b24986b 0x31e2661c49f1985)) (q (w 0x29446be4c79848a 0x1e4003807a9afb 0x14cc249853080f3 0x45c004811880f7) (w 0x17b424b85f0822f 0x14c624f8c8a8233 0x30da299c3c11afd 0x173c64a45ed893e))) (q (q (w 0x30de2748d888be3 0x256a55dc0df1575 0x12e40b44c8b835e 0x35fe0de8c52992b) (w 0x36262db85c30921 0x372a506c6171419 0x1d643ae8c590e3a 0x3b9608783811b97)) (q (w 0x11e438486d50931 0x1abc2118223043e 0x90401884b703a2 0x95c2b28569061a) (w 0x1c7438f873d0e76 0xe044c78c590eba 0x276441a421f821e 0x11e6760816c8447))))) (q (q (q (q (w 0x6bc4f249d98eba 0x1e243f087189d83 0x10c421781210632 0x3b9e2b8857311ee) (w 0x1c2a774c1b505f1 0xc8a775c6a3058e 0x1cec4c74eed83ba 0x3bc630e87269ddf)) (q (w 0x184a779c4b70eb9 0x28fc3244ef58a4e 0x3bde1348265147f 0x185c77cc42f0c8d) (w 0x11a429a8ba49df7 0x1ce43934efd8ae2 0x1a8c1bf875c9dff 0x14942cc86089e03))) (q (q (w 0x3c160ce86129e07 0xd42783c5250b32 0x4fe39a813f02f6 0x15a4239c4730ac9) (w 0x15242c84f099906 0x12442de85569e17 0x3c3e3c48d651e1b 0x3c4609082df0645)) (q (w 0x3c4e2e78a2f0aad 0x3c563bd87970201 0x6ea509c4291425 0x6443004f17848a) (w 0x15a278cc5cd09fe 0x1c4c2b94f1b8846 0x1b6432e4f1d8c4e 0x3c863408c3e9e3f)))) (q (q (q (w 0x26ee09383af1375 0x207a4f4c9e915c9 0x197a40fc1870316 0x3b243064aaf955e) (w 0x3c8e2e285f89d93 0x183a792c5e30b21 0x9bc37b4f278a3e 0x1c3c6c24f2984c6)) (q (w 0x3cb62c985629e57 0x1434797c5e50c1d 0x394e1718e529e63 0x3cce02980570b1d) (w 0x3cd6023804b0b1d 0x189c253868512f1 0x112455c4f378c52 0x395e20a8e569573))) (q (q (w 0x1d8a79cc7310ec1 0x1f7421f4f3b923a 0x3cfe28a84989e7b 0x1aa43aa4f418a42) (w 0x1c842b44f4396d6 0x17fc24f85fc9e8b 0x3d2627389789e8f 0x3d2e3c387af03cd)) (q (w 0x3b347a6c7c50fed 0x3d3e1d18e389d9b 0x192a756c6631d59 0xa844bc4f518866) (w 0x2640bf4f53983e 0x3d5e09285729eab 0x186c0f986650cb1 0x3d6e73984909eb3)))))) (q (q (q (q (q (w 0x283431384a70d2d 0xcca7aec1af0c2e 0x1d6c65c871f03d6 0xccc0f582409ebf) (w 0x1c127b0c71f0e7a 0x1e327b1c257049a 0x1e1c3d24f658ef6 0x313a7b4c1b91ecf)) (q (w 0x1e1c3c087b90f3a 0x1edc3d681e4989f 0x3dae27e86f683cb 0x1f9e38c87670fcd) (w 0x276a7b6c6171b1d 0xb9c0064f6f8982 0x2b327b8c30b1606 0x6641f64acd9582))) (q (q (w 0xc8c38a86489ee7 0x20aa7bbc1dd1eeb 0x360c4154f7994fe 0xeec49388309ef7) (w 0x4ac2c54f7d8722 0x1a6c3854f7f8a96 0x17143ad88429f03 0x3b1e7638a5e9f07)) (q (w 0x3e1611780230451 0x20d27c3c71f0ea9 0x5b25b0c84116c2 0x175a7c4c25d04b6) (w 0x3da27c5c7b30fe6 0x3da617a82f7002e 0x133c22c86cb0a5d 0x96c12883ec9f1b)))) (q (q (q (w 0x3e4621485709f1f 0x10bc2188e730fc1 0x8ec11f83849f27 0x3e5e0d982f49f2b) (w 0x196a7ccc33b1465 0x3e760fa8f9b88aa 0x1b127cfc0d11e29 0x7ac4ff4fa184d2)) (q (w 0x28ea7d1c335170e 0x1de27d2c5d301fa 0xfd44ed4fa79346 0x3eae2e28dd49f53) (w 0x10542b580210901 0x3a4e19d8e929f5b 0x19627d7c1d515cd 0x17142ac4fb183aa))) (q (q (w 0x3ed602584569f67 0x195a7dbc6610cb1 0x10fa7dcc65900ae 0x2bd27ddc7e30fb2) (w 0x77418f4fbd83ba 0x3f060ee82129f7f 0x18027dfc2d71f7d 0x1a244bc4fc38316)) (q (w 0xcbc6c083309f8b 0x3f1e0cf86129b03 0x296a79ec7891e79 0x197c52dc337084e) (w 0x18dc73686349f93 0x3a8616b8ea09cdb 0x2e127e5c53f0e31 0x4842b94fcd81e2))))) (q (q (q (q (w 0x274e0c289d29f9f 0x15da7e8c3a30799 0x49c65d4fd3824e 0xbc070800c9fab) (w 0x3f6652c831e9faf 0x3692796c5431e59 0x6346a94fdb8a86 0x2c0658085689fbb)) (q (w 0x3f7e248811f0f11 0x2ee27f0c2e3065d 0x1f727f1c2d905b6 0x28327f2c43d0f12) (w 0x6b410a4fe787f6 0x3d967b280649fd3 0x2be621d812915f1 0x6dc7f5c7a30f6d))) (q (q (w 0x1cb42de874a9fdb 0x7741ce8fd89fdf 0x3fce0c483d49fe3 0x86e024821b0401) (w 0x25e27fac05708b1 0x6bc61f4ff78d76 0x1d327fdc6811ff3 0x1e1c3d74ffd8e56)) (q (w 0x40062dc8ad29fff 0x1922801c1a705f9 0x14422c5005840e 0x402601681cea00f) (w 0xbd2805c5c51a89 0x1b043b0500d85b2 0x40466348786a01f 0x84265bc5bd196d)))) (q (q (q (w 0x32941ea50138c8a 0x6ac14d8214a02b 0x142e3f5850aa02f 0x18a23f5c6450425) (w 0x2d3280cc1b1080a 0x323280dc1df0876 0x149c305501d872e 0x1edc0ed87808c17)) (q (w 0x408615383cca03f 0x1d32811c1dd1cb5 0x188c17a50258e5e 0x40a635f87b6a04f) (w 0x115a815c33b11e5 0xfec5ff502d80aa 0xa8c1e6502f8c2e 0x1bdc12386f0a063))) (q (q (w 0x40d616c8350a067 0x180281bc3f708d1 0x8e43d550398b86 0x1d2c24f86f0a077) (w 0x40ec0f3503d8d0e 0xe841cb87b8a077 0x410629b8f12a07f 0x29ca821c4c70921)) (q (w 0xe444934a73821a 0x411e2958706a08b 0x3d22824c189079d 0x412e14d828f1e8e) (w 0x204a826c4e51ae9 0x1c34324504f87f6 0x414e35b8aa120a3 0x25e282ac81f0bfd))))))))) (q (q (q (q (q (q (q (q (w 0x248448c50578b72 0x172466b5059824e 0x416e094878099af 0x2be282ec1271cb5) (w 0x9cc3244af983c6 0x77c7a8505f84d6 0x27bc10382f4a0c3 0x419616b83cd20c7)) (q (w 0x2822833c1951bad 0x1e02834ca7b0e2e 0x131c37b506b81fe 0xec0218212a0db) (w 0x1304836506f887e 0x20742938d66a0e3 0x359e0c0883b0312 0x15c4839c0411f3d))) (q (q (w 0x85283ac53711f6 0x41e600890778362 0x41bc3eb811f0efd 0x23ec2b890710082) (w 0xa9c29b855b080a 0x41ee00d8214a0e3 0x1f748378e8f20d9 0x23ec2b880410f12)) (q (w 0x318c2ab506d8a6e 0x131c3634c638802 0x30fc1038ac7169a 0x30ec40388111846) (w 0x1f4c2048f0ca0df 0x83c0d58ad29e1b 0x131c4ac507d958e 0x1762840c57120ff)))) (q (q (q (w 0x17623e2c7c50fee 0x3a3c2b85083891e 0x421e2de8ca2a10b 0x17f426085b70fc5) (w 0x14dc2ff85711e8e 0x21361ba884ca113 0x7a2170c34905c1 0xd26108821504c6)) (q (w 0x310c629802d0229 0x42360218210a117 0x1d82847c375177d 0x3e02848c75b0e52) (w 0x8cc0f44f818cda 0xd2478b81bb0426 0x12443d88348a127 0x425e14683eca12b))) (q (q (w 0x35041c0873910bd 0x1e94849509992ea 0x426e3bf87870f56 0x7747e08f170421) (w 0x42763c38f3d0f4a 0x3c5e1088f170425 0x427e00a84631ac9 0x4052850c2ab0df1)) (q (w 0x6bc17e50a398c2 0x429e3228766a14b 0x42a64ac84c712f1 0x410a855c1b305f9) (w 0x40fc3b287670b4a 0x289419b50438f0e 0x42a2856c3ed1322 0x42a64ac88f704e6))))) (q (q (q (q (w 0x42be2d28a8f1065 0x131c3b08729131d 0x20ac2ec87f30f66 0x42c64218571094a) (w 0x1941e69017207d 0x1e4465290a3031e 0x42ce63084910fbe 0x1d8485ac7290eb1)) (q (w 0x7e41718336a16f 0x42dc1ce89e11062 0x10d43b3883f0722 0x210c85890b3098e) (w 0x1042ac84a50236 0xfec20288fb0ae2 0x42a2858c5370ab6 0x3184858872b18e2))) (q (q (w 0x12942b8882f1066 0x42c629b85590ab6 0x1f6406d8c33087d 0x131c24887e30f12) (w 0x30ce02089590e56 0x14dc2ac90af2161 0x20ac6e78842a15f 0x42c64178dcf908a)) (q (w 0x20c2859c5bf0b7a 0x1b6473d90b79abe 0x1e242488435107e 0x252c49d89e1023e) (w 0x42e629b85710082 0x1dca7efc0411fbd 0x195c50a871b1346 0x210429286670d96)))) (q (q (q (w 0xfec41a883120e2 0x20fc41d85370ab6 0x21147ef84351abe 0x109c25288fb1066) (w 0x42bc85984050ae2 0x3f7e29b85590ab6 0x41c6333852508fd 0x1b0c857c2dd0f71)) (q (w 0x30fc5e687190356 0x1a8442050b38c2e 0x12fc26386f10932 0x1f5c8598f3d1d1e) (w 0x20c4090877f0f0e 0x1ca439d83390cfe 0x261c84788450eba 0x20bc421894306ea))) (q (q (w 0x15c447d861f0082 0x42ce1fd84050a6e 0x42ee4228a6b216d 0x42cc2de8c33105e) (w 0x15c447d811b1fbe 0xfec2028559094a 0x1c62619c5370ab6 0x169479c843f0c82)) (q (w 0x63c0324fdf891e 0x176421a90a32126 0x1e443fa8fdf16ea 0x1f343d487d50f4e) (w 0x36c3e587d30fa2 0x1042528d650812 0x169454747918ae2 0x1e843d690928fab)))))) (q (q (q (q (q (w 0x1f543fac7b30fc6 0x1e442148463085e 0x1e462b88041094a 0x35942d28a130fc5) (w 0x1e44090896b0f02 0x14dc2b88041094a 0x149c7c0479191f6 0xa94153881d1082)) (q (w 0x6c41a8215051a 0x210c3c883fd002a 0x7a23c8c83d1076 0x9243d8820f0c8a) (w 0xa6c263874d0922 0x25646ec872b0466 0x31843c885bd2152 0x14dc2b88041094a))) (q (q (w 0xa9c10a479191f6 0x350485c88410036 0x47c39c85bf213e 0x10425288432162) (w 0x20bc47d85370ae2 0x1f563c88845107a 0x104509c11f1ac9 0x1e2409090929fbf)) (q (w 0x10bc24887a70f62 0x1047ef842908c6 0x42a62ef84989fbf 0x1c2c7988db30d3a) (w 0x2104293819b0cda 0xa3415282a7103a 0x5400d8835042a 0x16f44158fdf07fa)))) (q (q (q (w 0x1e4442287d5160e 0x156c252857111f6 0x20f441d85370ab2 0xe445fc90b68f23) (w 0x1f564c387290eca 0x118c2178ee72125 0x1ec43d3872b16ea 0x404c7dd4b078922)) (q (w 0x2c1c1fe80150036 0x210c2de8959098e 0x104252811b0faa 0x20bc47d85370ae2) (w 0x20bc3c888332176 0x15642ad88fb0236 0xc6c78b47918a6e 0x1ec4849431b8e32))) (q (q (w 0x186630c87e10f42 0x186438c85a50fe9 0xc6a30cd09b01b6 0xc6e3f087a50b4a) (w 0x2224440893d1109 0x6c10847f5910e 0x427c21781dd1aca 0xff421489da910f)) (q (w 0x3b9e1548506960f 0x2c1c3c487870635 0x221c84f853707fa 0xc6e25280410242) (w 0x196a798c11f0ef5 0x404e3318fdf8c36 0x410a3c8cc330f21 0x263c4154c338f12))))) (q (q (q (q (w 0x410e2e288430b8e 0x3eec652864520f9 0x1ca43b084c70fbe 0x20cc2db8c612086) (w 0x410c49d8844a087 0x20bc421882b0702 0x23ec29b85710082 0x1d9a821c5c70b8a)) (q (w 0x130426385ff0792 0xf26630828f12f2 0x41f621a81d912f1 0xf22727ce4f0f6d) (w 0x13046ba43c98536 0x12941fd9042a127 0x118c18d8618a087 0x14dc47783fd0852))) (q (q (w 0x275218dc041094a 0x20cc2db84a50792 0x3eec02d87ea8793 0x1bcc27284c10902) (w 0x210433f82a70df2 0x211439c8e231f06 0x20cc1c088350792 0x20f42cd88431056)) (q (w 0xfcc2b68551105e 0x17d40208427094a 0xc6c2e385c50b6e 0xf2647d85370ae2) (w 0x131c108831d0ecd 0x427c6b28fbb0036 0x18660208121110e 0x237a3f5c01520f5)))) (q (q (q (w 0x221e46c88b92026 0x2efa1e4d0430791 0x1ee246fc61f0672 0xeb4386867f17e2) (w 0x1d9c3b09091074e 0x1e243c38d89098e 0x310446f88310242 0x1714020882f1086)) (q (w 0x23ec29b85710b8e 0x251e4a3882e91bf 0xf242e2840511be 0x754554833491bf) (w 0x69c50980150422 0x20c419c8c531472 0x20bc41e88431056 0x15c402086190236))) (q (q (w 0xf2446f831b128e 0x129429b857111f6 0x1e442e385c50b6e 0xc6e29b85590ab6) (w 0xf268298b431369 0x196a30cc9471065 0x321c198479183fa 0x2aa419848df8e52)) (q (w 0x316433f8c889427 0x17444ed4b438eba 0x31f22e8c0fb0b7e 0x5c10a4bf18022) (w 0x28ac7d04c598022 0x41d462c82a70536 0x3f64263826f0ba2 0x3447f8839d0ece))))))) (q (q (q (q (q (q (w 0x23ec29b85710082 0xe8c8534c7d98c2 0xa6c3db87ad0692 0x5c62c8211051e) (w 0x2e22644c0410022 0x31f46448f9f02b2 0x10418d883318c2 0x31f647d85370ae2)) (q (w 0x1dbc4d18f890e0d 0x14ac0cd8db3066e 0x20ac40e884105c6 0x75441d88451062) (w 0x84414682a5054e 0x41d4008801718b2 0x322647d811b01e2 0x329410980b900c9))) (q (q (w 0x5fc1cf839503d2 0x13042648429086a 0x1e1c3c787ab0ba2 0x5640ad81570efe) (w 0x1040688c8901f6 0x56e47d85370ae2 0x56a644c6671cd1 0xc6c63e88331abe)) (q (w 0x388e08d87d498fb 0x42527c1c7ab0691 0x23dc2638645063a 0x210c2e785bd12b2) (w 0x4400b82110082 0x15c4178831b20ea 0x23ec71188fb0a6e 0x1bc2711c2f118fa)))) (q (q (q (w 0x210a809c4c1098e 0x46c71185d30faa 0x1f5617888fb18fa 0x1e1c41981852145) (w 0x155c00c8f9f01a2 0x14dc2b880410faa 0x31f6178831b11f6 0x1eda621cc431061)) (q (w 0x357c6214e238522 0x31f4178831b01e2 0x410e564884298fb 0x3c5c583831d1355) (w 0x1e1c3d283fb07ea 0x23ec29b85710082 0x3e7c63e90428f4b 0x155c2b880190082))) (q (q (w 0xbc418d853711f6 0x6a417e47d58faa 0x30ce08f8c3298fb 0x31f4619801b05f9) (w 0x15c4020855b094a 0x30ce41788fb0a6e 0x3dc3c38ca51fa1 0x30cc2ac4f1781fe)) (q (w 0x14dc2b880411e2e 0x20cc630882f11f6 0x1cc42484c338faa 0x3c5e3b38765098e) (w 0x3c5c1d88c7d0f6d 0x91c10a504397f6 0x156c2529042a0f7 0x1043c487810ab2))))) (q (q (q (q (w 0x410e47d85370ae2 0x1d9c39884c70f89 0x3e4c76550958eca 0x14dc1fd83f5160e) (w 0x311c10a4ecb81ee 0x641fd909a988f 0x15c423187a4a137 0x1f5441747a58a6e)) (q (w 0x428e62b90ac8fab 0x47c82181ad05f9 0x321c856504391f6 0x20c43ac871f0e52) (w 0x3f4415837b033a 0x23ec08d90431abe 0x118c2178348a14f 0x42ce05c8f64a15b))) (q (q (w 0x243616b81a91219 0x30ce3ea90a71865 0x20ea486c1af1219 0xb6c17b4c339866) (w 0x1f8c2de85aaa14f 0x25647898179098e 0x1e04421872b11ee 0x10482180ff01ee)) (q (w 0x1f5447d85370ae2 0x310c41747d59866 0xb8426387de9867 0xb863888a590ec2) (w 0x1edc83e87ad0691 0x5d42ff4c438422 0x191460f876720fb 0x41f285cc8f111de)))) (q (q (q (w 0x1ed483ecf170982 0x42e41a487ab0f62 0x2fec621829f053a 0x155c5ec8c0f0b86) (w 0x6400b8c590422 0x10474e90750022 0x42e647d85370ae2 0x35947478bc50a11)) (q (w 0x6443d284c1093a 0x1f743f885570bf2 0x3e7c3c485c70efa 0x34429b85710082) (w 0x3e823d2d0b911f6 0x1eec3ef829f101e 0x1d9478b84c70e66 0xc740ee85c30ece))) (q (q (w 0x8442ab8bd9181e 0x4400c801718b2 0x23ec18d90b90f4a 0x1e963ea85370ae2) (w 0x2f162e1907d1b11 0x17e40ba849d1e2d 0x39cc5e285570bfa 0x14dc2b880412086)) (q (w 0x1e963ea87a511f6 0x2274516893d1131 0x226676d89288fab 0x3b6e46e88d711b2) (w 0x216c7d0c9f31275 0x3b6c5bd869b11ce 0x1bd23eac3f30faa 0x1bd6149821304de)))))) (q (q (q (q (q (w 0x3b6e33086cb16dd 0x98437a87d51085 0x1c6434c82d90f6e 0x1f942d285bf0b7a) (w 0x117c2178b0708c2 0x1e1c84f8d65100e 0x6bc0d487890f02 0x129429b81a7035a)) (q (w 0x1042ac855b05fa 0x1bd647d85370ae2 0x1ecc3e784290811 0x12942ec87f30fee) (w 0x1f563ef87e48f9f 0x1bcc03285050171 0x47c37a47f38426 0x1bd63d2831b11f6))) (q (q (w 0xe7c7b281890795 0x1e0465287b70426 0xe541a843cb8f0e 0x3e4c3f286430796) (w 0x14dc2d285a70e32 0x6bc07f80f70f0e 0xf2a3fbc2f30352 0x24f442243cb9772)) (q (w 0x212c1bd888aa087 0xa7c14987b6a0fb 0x42ee2558698a173 0x42f62e785bd0fc5) (w 0x388a85fc9a3066d 0x19b431e429d853a 0x92c1e54e238d36 0x43063c382d9194a)))) (q (q (q (w 0xd12861c1971ea9 0xcdc19990c58776 0x46c17882f505aa 0x431e10781d511f6) (w 0xa741318f650421 0xd22864c7810f6e 0xe7c3db50cb9eca 0x13240bf50cd872a)) (q (w 0x55e0ac81570ba2 0x426a867ca6b105d 0x20c284dc42f08c6 0x4346419882f14d6) (w 0xf3424f820d08dd 0x6a43fb90cd0bb2 0x155473987f901fa 0xf341cf81e8a1a7))) (q (q (w 0xbd416c8ca5041e 0x434e21790d321ab 0x435e363905106a1 0xa3c652816f1e7a) (w 0xf341e7848b040e 0xbcc3fb90cd0bb2 0x3fc3c387810352 0x39cc3fc881101a2)) (q (w 0x420a3fbc0fd0082 0x3fcc7b250838916 0x433481a50d9842a 0x169c86c829b194a) (w 0x40d63c387810b4a 0x12ac860d0c105e9 0x3cf481a85d9095a 0x43348105035a106))))) (q (q (q (q (w 0x434c81a81a90fee 0x1fe43c3878101fa 0x3fc3bf87ab1ce6 0x32923fbc0d10082) (w 0x433434a83cd204a 0x40d40d490d4a06b 0x130426384351c3a 0x1fdc84385cf0922)) (q (w 0x39cc40387870f02 0x10407f877f0f56 0x1fde2aa881301a2 0x433439a8ca50799) (w 0x6a41798719160e 0x14dc7c983f5215a 0x1dfc3d587870f02 0x5bc86b503581fe))) (q (q (w 0xf3c11b8207054e 0xbcc86683cb079a 0x430406887810352 0x122c25384a91e7a) (w 0x34407f90351aca 0xf2e0208e731022 0xbd416c8ca521b1 0x155c1e581af1442)) (q (w 0x3fc3c385370fee 0x430a1e5c0d10082 0xd3424f846f00c2 0x1cdc1a785d9046e) (w 0x5fa3fbc7f90b4a 0x5fa136c26b04da 0x9b4107826704ca 0x40d41d98f54a06b)))) (q (q (q (w 0x3d542d381409eab 0xbcc1a48061032e 0x42f43fb871905b2 0x15c4214842f1f26) (w 0x1e543e38e730a6e 0x1eac3c0879f0f3a 0x155407e80ff0efe 0x1fcc0ba82748fef)) (q (w 0x1e3c1098f65012a 0x65c0bf50c18efe 0x99e14e826704ca 0x2043cf87b72182) (w 0xac2860c7810f26 0x1bc2282c505016a 0x1fcc10685051dce 0x8dc09f835102ea))) (q (q (w 0x1c6432186412182 0x1a6404085a50b4e 0x1e043e087930bb2 0x420c79e877f0f1e) (w 0x5d405c413f8082 0x84c7b2809504ea 0x1c643208267012b 0x1cdc5dc87b70282)) (q (w 0x1043c0879f0f3a 0x5bc85982128a0b 0x1c641a8864302ee 0x5cc05b47f38082) (w 0x2ec04c40b7832e 0x192410480b702fe 0x1e543f9870d069e 0x10479e87810f3e)))))))) (q (q (q (q (q (q (q (w 0x190c1094099846e 0xd3405c87191eca 0x1b1c04c817502f6 0x8dc0208f3d0df2) (w 0x1b1c15490c28133 0x1c64324834f069a 0x5bc1a840b9846e 0x5dc1a840bb82ea)) (q (w 0xac405d80b502f6 0x2e438686410de2 0x8dc04c8207041a 0x12ac24f80998a0a) (w 0xbcc09f848d095a 0x204440387f10352 0x1e043e0879f0f2a 0x1043fc90831e7a))) (q (q (w 0x432410740b581a2 0x1a4c12540b99772 0x2c4056813f8dee 0x2a4055813e815b) (w 0x3d9432280ad02fe 0x3d52054c215041e 0x2a4055c29d032e 0xb6405c82330766)) (q (w 0x1e043cf87950f8e 0x17642d382f51e7a 0x2ac12540a9a106 0x1f1c16c81410172) (w 0x1e043cf879d0f2a 0x12b425580ab85ea 0x3cf405a80a9091a 0x34440387f92106)))) (q (q (q (w 0x2dc13640a98082 0x1e7c04a8209015b 0x65c62740958f02 0x1edc04a829d04ca) (w 0x20438c872f0282 0x1e743c981a905e6 0x25606887810f3e 0x20d43368e69107d)) (q (w 0x83c83681d5110e 0x20f43c08427053a 0x1eac1a48f65108a 0x14dc2b880410efe) (w 0x1f9404a900d11f6 0x42f426084c7086a 0x1fdc05485cf0b7a 0x3fc3c387811ce6))) (q (q (w 0x15c41e5804101a2 0x25607e88fb0a6e 0x1edc13380ad0425 0x20438c85a90e6a) (w 0x42b458381a905e6 0x118c2308f9307ea 0x1e7c3c980fd0a6e 0x3fc3bf87ab0f02)) (q (w 0x262040c0d10082 0x20440d482f30ea2 0x1e043e0879f0f2a 0x2ac06880411e7a) (w 0x127425384a91e7a 0x2046b2848b091a 0x3fc73980950aae 0x15c41e580d10082))))) (q (q (q (q (w 0x20607e88fb0a6e 0x431a04ac5551025 0xd247b28831053a 0x1eac8278845035e) (w 0x20407f87810efe 0x3442b880410f4a 0x26629b86f511f6 0x2e412390c71061)) (q (w 0x413c42281af187e 0x1043d2808101fe 0x1bd447d80d10ae2 0x6bc80680990a6e) (w 0x20637a87a50102 0x6143c090cd079d 0x2a614d83d48133 0x34483a81850132))) (q (q (w 0x23ec29b85710082 0x155c0ad882e8133 0x1bd43d280990032 0xac204cc0810a6e) (w 0x434442240ab8de2 0x2043d288fb0236 0x82423740818132 0x2b613882748133)) (q (w 0x15642ad84a51ac9 0x3fc0d6895a8163 0xc7c1a68718816b 0x4fe388874a816f) (w 0x155a040cd5f0101 0x429c583415b9d72 0x170c6c48e730ab6 0x56c21485370b6e)))) (q (q (q (w 0x14dc47d85710082 0x359484f8fe882b7 0xb641318c4282ef 0x2d463e82f90422) (w 0x359484f8177035a 0x15c40208555214e 0x16dc0ad88fb0a6e 0x63484441778b86)) (q (w 0x10406880ff0f02 0x156c47d85370ae2 0x7a20bdc53702ee 0xbcc0a0820f206a) (w 0xd340bf414185b2 0x50438c8737069e 0xbcc11b87e68283 0x3d94109821503d2))) (q (q (w 0x140a081750316 0x1dfc3d587810f3a 0x13243f2812701a2 0x3443c388f1098e) (w 0x432a002c5710082 0x1e0416c82f3053a 0x2aa0a0c77f0f56 0x8dc0bf90bb0316)) (q (w 0x1cdc1a7834d046a 0x1f0440381410e32 0x3443c387e50f02 0x1cdc1a690628157) (w 0x1f9405582d70e32 0x130426384c9000a 0x1e1c0bd8d8911e2 0x156c06880ff1ce6)))))) (q (q (q (q (q (w 0x10450485b702ee 0x56c47d85370ae2 0x359424e85f8800b 0x15642ab80d101fe) (w 0x14dc2b88041000a 0x1e94040815b11f6 0x130424e8f0c800b 0x155c2fc80ff1ce6)) (q (w 0x56c00285c50ab2 0x14dc47d85710082 0x373c3fa40058102 0x4400b8215054e) (w 0x171c2e287a520ea 0x2ae002831b0102 0x251444490cf10f1 0x46c09388331086))) (q (q (w 0x1714055800511f6 0x17ea055c7a50102 0x426c6b28187093a 0x506020801901a2) (w 0x42742fd81911ec9 0x3ae46b2848b093a 0x6402090750282 0x23ec06885570ae2)) (q (w 0x1418d80810a6e 0x6483940058156 0x14dc47d85570ae2 0x42920a0ce9d0157) (w 0x41bc1a44095812a 0x42fc418415b842a 0x75417a82d5108a 0x2cc7ae89fd0486)))) (q (q (q (w 0x3d940c585fb1d1e 0x1f740d7811b02b6 0x1043bf87ab100e 0x56e644883e8167) (w 0x39cc3d281270165 0x10485280ff01ee 0x1004510857111f6 0x14dc04080950aae)) (q (w 0x311c61f40b3800a 0x17e42818e8f1eca 0x6bc04a8a210166 0x201c3ee80f701fe) (w 0x20400290a51ce6 0x23ec29b85710082 0x13048438490812b 0x2542e28c350bf2))) (q (q (w 0x15c402090a51ce6 0x14040853711f6 0x1ea409381e8812b 0x98c0208c231006) (w 0x2cc15386188167 0x406460e82110c2e 0x41d4008801720f2 0x2043d285c30b8e)) (q (w 0x23ec04a831b000a 0x41d2059c5370ae2 0x2cc2ab84051d3a 0x25418d80050102) (w 0x421c7b740b38a6e 0x30d42ab85f9080a 0x15c402080b30b8a 0x20429b88fb01a2))))) (q (q (q (q (w 0x1604a831b000a 0x20634d900316f5 0x2561fa8431160d 0x4942ba803b2119) (w 0x5de34d8dc68167 0x2eea0bdc0291ca1 0x2254453817f8776 0x99e0928574832f)) (q (w 0x15d214ec05b0425 0x1b2c3b942b18242 0x186c3658fb68637 0xd3e1dd8774869b) (w 0xece218805d08d5 0x3721e5c1dd0c99 0x99a06ec139023e 0xe441e641398862))) (q (q (w 0x118e38d863484cf 0x275a246c0f50ba1 0x198431a44a98db2 0x13260908bd4895b) (w 0x73a282c01108dd 0xa9c37c45a98d52 0x17ee0ac83ce8ba3 0x2da256c61b0959)) (q (w 0x9240dd40b785ba 0x1bd619c88308d27 0x1bc436482930df1 0x1e4e1a6883e8e6f) (w 0x36023cac72f180d 0x1e7617183bb15de 0x1ee23cfc5c51255 0x9ac4b247a58732)))) (q (q (q (w 0x40944bc47a984de 0x20bc61588308f8f 0x25e23f3c8330fcb 0x174c3a847f3874a) (w 0x1236246855a8feb 0x32923fbc6b71c39 0x8140024887872a 0x11fa4a2c82d000b)) (q (w 0x1ad43844a098cd6 0x2c1e39f849895df 0x3a325eac6691cd1 0xdc44804c0785ae) (w 0x308e1f783f1183b 0xacc15e8a451ab1 0xaf44804c239846 0x18da621c3eb07e2))) (q (q (w 0x311e33781c10d3e 0x2dca627c03708d9 0x1d1c4a34d659346 0x1fe03f84ae9b9f) (w 0x12be480896f07dd 0xfc41f583b512dd 0x2d944b78ba09ca3 0x394a5d0ce5106d2)) (q (w 0xb945c64b5796ae 0x9041748e9a971b 0x30e47374e9b9f46 0x3ae631181b89cdf) (w 0x2512773c71105e9 0x1d3c4214f0d8676 0x38163328e049eab 0xbd47b482450799))))))) (q (q (q (q (q (q (w 0x1c4481387509ebb 0x1d3a7b7cf55105e 0x1b6473f4f939dce 0x3ede39c89d71776) (w 0x15d27f4c6a70931 0x3f441750038862 0x249c41750279056 0x22435750358736)) (q (w 0x418e0b6875b010e 0x400a836c6b50eed 0x140c40e506f8252 0x2e4c40e50738c02) (w 0x3e8283ac1810336 0x24ac8138bbb0782 0x420e3398d98a0f3 0x268c00681f1065d))) (q (q (w 0x27ec5008f99037a 0x8ba4fdc2e30702 0x3812500c2cd0ce6 0x268c694508d838a) (w 0x268c52389849a53 0x62440e49858782 0xd9c1bb84aea137 0x12be19e83679886)) (q (w 0x902621c39512f1 0x1e0284ec2b50582 0x429e2ad8405214e 0x6e2856cc3b12f1) (w 0x67425747a18f42 0x12be41588311066 0x20c4421817f1065 0x42ee73888a8a167)))) (q (q (q (w 0x3e6285fce090931 0xdec72850c1838a 0x222a861c33d033a 0x1e7a863cf0d067e) (w 0x375430c81418282 0x21e419e887aa193 0x27ec41550c7a18e 0x20c44218f0d1062)) (q (w 0x17142e38945105e 0xaf46b649fba192 0x46c4a783bb1f46 0x23ec81388310302) (w 0x2514002879f1942 0xaf474d4d6d85e2 0x3a6e1dd83e90566 0x3a6c1bc8d631f45))) (q (q (w 0x20c442183bb0e72 0x20cc6b6894f0ada 0x358e4fd8945000a 0x20d423f90a71299) (w 0x39cc4c583f308c2 0x422427284c11b12 0x15442b6859b0bfe 0x14dc2b884270bea)) (q (w 0x1044a28dd5031a 0x358c47d85370ae2 0x12424a6cd5f13f6 0xf421b817d027a) (w 0x297c26e85ea807b 0x268c7d1417d9776 0x27ee3518928886f 0x20ea6b1c2530eb9))))) (q (q (q (q (w 0x28544d144af895e 0x46c53588329adb 0x357c47d8831105e 0x154335845c9f47) (w 0x179430284810912 0x42264f087588c0b 0x210a055c0ab1255 0x3c44a2883116ae)) (q (w 0x6146884b579256 0xe443db883d107e 0x23cc72482430156 0x20c417184371caa) (w 0x3c44a28fa31812 0x3442b880410f02 0x24ac29b85570032 0x2ae5ab88fb0236))) (q (q (w 0x26145abcbc91055 0x23cc19981f11056 0x25142e9883105c6 0x210a688c8fb0236) (w 0x344441884371296 0x2ac4a288fb0236 0x1cb42d540ab905e 0x20bc78688309297)) (q (w 0x25ca055cd5f0156 0x19cc3844973851a 0x2542464d118a4a 0x12362df85370852) (w 0x2c27d1c94d1075 0x6c04a874d0c46 0xbf42ad871105b6 0x2c6843853705ee)))) (q (q (q (w 0x14dc4a68b67095d 0x3a6a257c0ab128a 0x20cc421873906f2 0x46c2b68831086e) (w 0x23ec00284af129e 0x3da2257cd5f128a 0x155c7b78f550e22 0x359a7aac74705e2)) (q (w 0x42f4214883500e6 0x624146881d1eaa 0x90c86683cf079a 0x2d9c4158945000a) (w 0x2c407f87810a6e 0x254253840896cf 0x14dc2ab8f6f0ea2 0x359e843874705e2))) (q (q (w 0x19ac4a88723066d 0x10d441a883f03e6 0x268c6b390bd0852 0x39cc3c087d316ce) (w 0x2c441880d101fe 0x104213811b128a 0x1bc415585068163 0x1ad43798a212026)) (q (w 0x1a9c73d8841107a 0x126424d86ad0d42 0x14dc83c85e50bbe 0x41d44204b678cfe) (w 0x90c4fd8f89219a 0xd443dc4d679252 0xa8c14b82f3219a 0x16942d386f30c56)))))) (q (q (q (q (q (w 0x1a9c2ec8841107a 0x177c24c849b0d42 0x39ec5dd86b50bca 0x2d9c2aa8d671346) (w 0x1fc43fc89290cfe 0x409c42187870f02 0x3f407f8e731062 0x3e8c17880f101a2)) (q (w 0x14dc2b880b10082 0x253405584af11f6 0x7cc324883e8bb3 0x39ec19b86b503aa) (w 0x2d9e38a82d51346 0x43346b3c2970799 0x10143c387810f72 0x27ec3548841107a))) (q (q (w 0x24a416c8b670486 0x20c4421811f05ee 0x2c4020811b128a 0x156c4a688fb0ae2) (w 0x2ac25785370bb2 0xa8486640ab9abe 0x2c60c483d5079e 0x19a436582c10e05)) (q (w 0x2ae05588448543 0x1bda257c40513b5 0xb8c72445d98d76 0x27ee14b83d2929b) (w 0x2546724872312a1 0x11aa0a0c5c50281 0x30cc4214b6787fa 0x357c0a08f559066)))) (q (q (q (w 0x19fc313414181e2 0x3d7c30b81a71edf 0x20fc41e8c531afe 0x43044a688431056) (w 0x23ec08d88311882 0x15642e3879f1066 0x251486385370282 0xcba0a0cd5f105e)) (q (w 0x40ac418479f8e46 0x23ec08d88f70722 0x3d52620cd5f0156 0x25146208d5f01e2) (w 0x1c643208fba9883 0x47c1708095812a 0x15c43b084c70082 0xc6404a4f5f8a6e))) (q (q (w 0x1042638f5f0242 0x16f42ad85710ec2 0x23dc49588fb0b9e 0x25605585370e56) (w 0x1d5c18cc6171edd 0x20f44a68f61107e 0x422c86081a701be 0xdd48618c531afe)) (q (w 0x154441d88431062 0x5044a28f55067e 0x20f204acc41012a 0x357c04a4141895e) (w 0x74a04ac82f1066 0x12be113822f0cde 0x3ea2620c9e11465 0x13cc2824f5f87fa))))) (q (q (q (q (w 0x100c21f86c50ab6 0x1ed43bf87db1022 0x79c3d587af0f62 0x1cc4263864504de) (w 0x25ac09087671fb2 0x15c40208005073a 0x79e05588fb0a6e 0x20fa201c24507a9)) (q (w 0x186c21fc84117fa 0x71433886391c46 0x100424e84a7107a 0x3d7c3c488350922) (w 0x20f2282c3f30032 0x1d8a3edc83f1ce2 0x1c344884f618d7e 0x3ea65a880aa9f47))) (q (q (w 0x20c441f8f0d1299 0x23ec08d842f2057 0x41d64a285370ae2 0x20f484a861718c5) (w 0x25341d18157107e 0x25144188f0d1caa 0x155c2b880410236 0x14dc2ad80d101e2)) (q (w 0x2547d480ab11f6 0x210c786899e82af 0x55c69b88311056 0x14dc2ad80f11f52) (w 0x15543a74157812a 0x1c6406d82e09a6f 0x24ac2de8fbb0c82 0x256482084c71a6e)))) (q (q (q (w 0x14dc2b880410e56 0x1412170c0ab11f6 0x210c8158731086a 0x251406880ab151e) (w 0x14dc2b880410236 0x55c170809511f6 0x350441e4505a0ea 0x26d43c48841080a)) (q (w 0x210c81587291e2e 0x46c4a28a8f0746 0x23ec29b85710082 0x24ac252907505c2) (w 0x55c05580950a0a 0x2540f388fb023e 0x92417a4095905e 0x79e289860e82af))) (q (q (w 0x3ae2170cc0d0799 0x1d3417e82490036 0x34de35f86f28a0b 0x3dc07f87812179) (w 0x141275cc55b0aae 0x1cac2aa90bd0f46 0x1044ac84c71d72 0x23ec49685370ae2)) (q (w 0x141604a80ab000a 0x216445490c311c1 0x19a44a84eb983e6 0x3c5c6318f5c92a3) (w 0x2a3c1d187110e1a 0x210c3c490c31066 0x3dc07f90270082 0x14dc47d855b0ae2)))))))))) (q (q (q (q (q (w 0x25417880ab000a 0x430c4194f0d8a0a 0x3ea617890271086 0x3fc02087891789) (w 0x23ec2ad857101ee 0x2f1604a80ab0a6e 0x2f1441d8f0d1061 0x392c1d19094978b)) (q (w 0x391a786c5f5094a 0x17d43e78eb90e62 0x1f3c08f848c8f9f 0x19bc34d8462891b) (w 0x3c3405544639a82 0x2b123e7c5370ae2 0xcf42464ac5a176 0xff41fd842f158a))) (q (q (w 0x109c08d855508be 0x123629b85710082 0x2b1642190c31055 0x10d40a04e479066) (w 0x366441f811f0d36 0x20d416589510ce6 0x109c08d88431082 0x15c4419833d0082)) (q (w 0x7cc41f41418a6e 0x131c3b38391066a 0x20cc19e83c91f76 0x123472385bf0282) (w 0x46c2b880410f9e 0x1414055853711f6 0x20fa0a0cbc5094a 0x12360ea81f3158e)))) (q (q (q (w 0x16fe7c281d30451 0x1f3e2528f4f0f89 0x1f3a723c731151d 0x10bc3ed47cf886a) (w 0xfec29b8571084e 0x1f3c8498fba8fb7 0x1294725883b0b6e 0x23ec29b85710082)) (q (w 0x39640c08ed28f9f 0x371c3398d430d36 0x20cc421882b1082 0x109c41d85c7106a) (w 0x14143e785370ae2 0x15b42cd80ab0fb6 0xcf45e281410aa2 0x2f143ed87cf1066))) (q (q (w 0x166e05585050282 0x6041c8828d07dd 0x131c2ff87670dee 0xcf41e48fbb0982) (w 0x20ec2db859b1066 0x46c25285050f9e 0x23ec29b85710082 0x2ac5e281410fb6)) (q (w 0x5e42d541419062 0x3b2c7af8f170e22 0x3dc2ab83f51f22 0x15642b880411ce6) (w 0x19c424141798a6e 0x10042938073107a 0xe8c0588f17103a 0x2c621383f31f52))))) (q (q (q (w 0x127474783c90a11 0x17e44a7818b0982 0x2c441d8dd50bfa 0x1f743f88179106a) (w 0x15c40208e730f02 0x46c07b80ff0aae 0x2ac00288fb1256 0x14dc04a81410a0a)) (q (w 0x11a2002c9451062 0x357c0024095893e 0x2b741598ac0800b 0x2b4432c40ab9ca2) (w 0x5061e08e7e8163 0x5e631e8e010065 0x127e28c84110901 0x8ba282c4a50f89))) (q (q (w 0x70452a45379f6a 0x1f3e0398a008b37 0x8ba3edc6cf0cb1 0x1c1a3f8c2b503da) (w 0x128423448fb8daa 0x251635b8ade9257 0x902500c6a90481 0x19ac71b4bc594aa)) (w 0x398c58a8bc49abf 0x8b4118827713c2 0x38de0cc83e6978b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(9,30240126607365),(30,1010185368997671794873762758663),(60,109962438246537),(61,1080987069898621072),(63,32644391690834856225513489),(64,9335137994714464559124),(69,65894021054729772913016965),(73,887303695062114436),(74,418877101442646084),(76,2951807851952473432101),(84,35737148137504),(85,7121271975399979745437),(86,33247747683392912806502438),(88,628946084066479763372562038950),(89,391858250309730311),(90,382836208453361669),(91,441397847418920998),(92,2089266470072827030984138969628676),(93,549471593487933463),(110,3210102791484643377171),(139,116560313417877),(140,139653010940118),(153,14362787991),(154,116558702747783),(156,47834259333127),(159,68726725247027),(160,1148557009979170999),(162,1126021967331434643),(171,59926940893229),(173,9408924955616275120230),(174,102265387180181),(187,1139543212245393565),(188,5111761501465224958596606862622853),(189,98967322140813),(190,9408979011457529856190),(191,1148557008100139191),(203,77078356079876674463203382),(242,17531416839961858464342022),(243,1085491220154278048),(269,1035925232752582793),(271,1139536064345972893),(273,109960826789897),(284,216057927548972),(307,12818325552),(310,25841140760602),(312,30239925592079),(334,75319768064038),(336,9408924974859943256233),(344,391858252256043027),(368,572024227247931439),(375,837771247731761301),(383,6789194545579405975685),(396,130299040931876),(397,1148555360108077246),(420,88859811120683203371794438),(422,1148550411634647206),(423,1148555358832697527),(431,100067639189659),(432,140202632241307),(435,9408708773486366294173),(451,9298023808193998979227),(452,1135012671898681500),(455,123709957996577),(473,391853304319385607),(484,6789226060328819630183),(485,495452588557656105),(513,35737148104736),(539,9408668240540165546134),(543,1080990362929823824),(561,1139543212245418153),(569,7859258841836291661972),(572,72544293960492768682025108),(582,824251651749429349),(584,224306412503116),(591,68010047270111171421732997),(596,1148557008704356527),(598,1085497268072390852),(599,4888516330822665503396764843049092),(612,47832917008403),(613,4685968438515362029638),(634,4612140924325849178129),(642,37480242601799905253564444),(645,33853465129440271045066768),(664,55531042119757),(665,9408879915221015519407),(667,4706048928651060985213798170566822),(691,8449581680390569533588),(717,9335097462319832473769),(724,76473302878739515617616004),(735,574473093789347045242760929446),(744,508966136890007593),(748,508963388110798895),(758,68726255394893),(760,68725181653069),(765,418870503634346005),(770,347125403320250879887809131271706008281224),(773,8302034751047320469649),(780,69277554573364),(784,37782953708079925550268453),(841,10773389486384832880644),(890,106115288703030),(923,906210194089666827543739220009),(932,68726725320772),(957,213856219611140),(958,53332018462749),(959,216055242866692),(960,218254266122244),(961,869298094524981415),(962,213858904293420),(963,222652312633348),(964,224851335888900),(965,7748447747163028619411),(968,8560329705973257527431),(969,1148550411499913318),(970,563003834994483255),(972,3252501),(973,3350805),(974,631418940391443756776884076704),(975,1022421581367271590),(976,14315123785353289572356),(977,3252517),(978,14905261980171605827628),(979,3350821),(980,69827377356839),(982,3252519),(984,3350823),(985,213861052039244),(986,216060075294796),(987,217707194990636),(988,222105241501740),(989,224854020571180),(993,3350833),(994,37480242601799905253621788),(995,37782916765043935490195500),(996,8523251547150365327510),(998,3252549),(999,8892235968219517862033),(1000,3318085),(1002,3763586205431351590988),(1004,3252551),(1005,8892375605650314879142),(1007,222657145061452),(1008,224307217989731),(1009,217709342736460),(1010,9408924967160810750004),(1011,9408924967152153706548),(1012,3318097),(1013,37936372719621),(1015,9335137989218249908424),(1016,72846340749790159054110855),(1017,27203708975712865108738092),(1018,68726725189661),(1019,4685981958110337048617),(1021,9408978994412817670304),(1022,4422080338314117699579800034803847),(1023,486444288650321940),(1024,47833118335029),(1029,14610325770565971460142),(1030,486444289657053225),(1033,55529901039657),(1034,140202833862860),(1035,959377234770149510),(1036,1013427027636813958),(1037,1955562061586669551620),(1039,85771571437601),(1062,1139514621720789020),(1091,1819489987813842985),(1100,1148557009375518903),(1135,9261094287950891630719),(1141,4362526752),(1142,4362526749),(1143,56630687973449),(1144,56630687973455),(1145,855785096552554646),(1146,6936804533563372576901),(1147,8523849790),(1148,8523849783),(1149,8892393607403165581487),(1150,6383316631413488566420),(1151,563009333223923780),(1152,140200686117036),(1153,8523505726),(1154,108313439240333),(1155,9408812373322977894598),(1156,463909248217432086),(1157,56630687899670),(1158,2576009637333004807194080471728132),(1159,1071984270166614182),(1160,572024230469492798),(1161,594282855571058041966338416809),(1162,1955562061588078952454),(1163,140203706269907),(1164,47833118335026),(1165,8043501078399339872396),(1166,67624126308374),(1167,8523276310),(1168,5838888982),(1169,1139540462594072724),(1170,34088551882774),(1171,47832917008437),(1172,17114833132),(1173,490934695480574020),(1174,8523849820),(1175,1013428127551529110),(1176,7969952822025367224453),(1177,7969952822025367494789),(1178,69277554966628),(1179,33854018585810625662386222),(1180,60480052568134),(1181,17114833084),(1182,140204713058533),(1183,7084117246034754437184),(1184,6198673530496695959592),(1185,140204712665269),(1186,572024780225306694),(1187,106111328813108),(1188,99514259046464),(1189,563000537063768090),(1190,8523224525002711048342),(1191,101709120978984),(1192,72846303919357355160314006),(1193,8338387735762541396008),(1194,8560329705974398525606),(1195,8523368657784919367830),(1196,8523849838),(1197,30240126828564),(1198,69826371051542),(1199,69826371051590),(1200,101716972797992),(1201,972894631594926281),(1202,69827377872958),(1203,140204713017532),(1204,9408852905719019782279),(1205,69827176177719),(1206,9334908288592877338778),(1207,106115355779241),(1208,972894631259349140),(1209,105015239254048),(1210,139104396026044),(1211,16845365310),(1212,3320765255823988736044),(1213,7932928714643804070023),(1214,846777897163399315),(1215,959370087072440467),(1216,8892199942722308997289),(1217,968384434159108228),(1218,631407153032656616115714367636),(1219,139104999710901),(1220,123709488275604),(1221,47834460618772),(1222,55529901023268),(1223,139104999612573),(1224,139100838830254),(1225,574473094970082794893887996036),(1226,105015844151461),(1227,139104395829436),(1228,7969952819276588228755),(1229,100617327526020),(1230,8781695141206178586793),(1231,9334881264245931221140),(1232,7010591510958125162646),(1233,140200551833772),(1234,125352715100269),(1235,138544975421525),(1236,56631627382820),(1237,8523571262),(1238,9335137999664684245200),(1239,950360688727212182),(1240,1139534415481462938),(1241,46733808001044),(1242,69826572509246),(1243,572019281996062790),(1244,9335137996364538290345),(1245,8523538487),(1246,72845197092194933510815880),(1247,68727664812061),(1248,68727060865116),(1249,53198639728292136364343429),(1250,10805059632),(1251,1148548761763078334),(1252,571992890495352870),(1253,8560320698775009566884),(1254,1017933926403367090),(1255,5570469908),(1256,108307264643142),(1257,69823350833181),(1258,69825498456112),(1259,140204713033950),(1260,76473413554704755757129876),(1261,3320765255821304053764),(1262,2140029502323630850052),(1263,76171182117838041390874820),(1264,139100905971886),(1265,68725986951245),(1266,3691421732),(1267,178676679950412),(1268,563012083076866084),(1269,9335097462319832735940),(1270,9335097462319832735908),(1271,34088551882790),(1272,62871706505693199774892168),(1273,139100905914525),(1274,59380406575172),(1275,486444291267928132),(1276,1126024165750956215),(1277,508942496181903392),(1278,454892702644117542),(1279,100617327853740),(1280,1139541013222080686),(1281,69827377856604),(1282,571992890495377446),(1283,1139534965237235890),(1284,69823436013043914066395305),(1285,8523825207),(1286,463926291520200745),(1287,8892199939423438373021),(1288,8412616123095850721344),(1289,7121271975400583823510),(1290,1085498367650955437),(1291,77078319244940828349309135),(1292,140204578291884),(1293,68727664943149),(1294,11878801440),(1295,62128916791313),(1296,454914145604223049),(1297,130300517498972),(1298,869298093920936096),(1299,76171219038349435975631020),(1300,1017933926738911410),(1301,201764276387884),(1302,8412616117598292582454),(1303,563017029805252677),(1304,8892402627798036652237),(1305,846777897297813668),(1306,1040433780048076967),(1307,508960089106333704),(1308,8449437548707872874653),(1309,68725651185684),(1310,508960089106333764),(1311,495452588020785190),(1312,563009333223923732),(1313,67627213692996),(1314,106115557138606),(1315,103915996954781),(1316,8389361747),(1317,68725651447876),(1318,8560320698774472466596),(1319,382843355278901268),(1320,828761849185280148),(1321,1130533811484336284),(1322,9335097462319832473764),(1323,108307600261140),(1324,8523333683),(1325,7342659925882862616663),(1326,9224227824150620070042),(1327,140204713033918),(1328,8744621485983115149468),(1329,38387896282777700021051436),(1330,30240126844950),(1331,8560320698775009263749),(1332,47833453846550),(1333,1148524020133961878),(1334,563017031214735452),(1335,62870636653085369849487502),(1336,8389361715),(1337,1031443076219117701),(1338,959382182504603698),(1339,1126024165952250003),(1340,8523260544995784310824),(1341,46732801359901),(1342,35737819324454),(1343,6510313501),(1344,1013431976379195542),(1345,124258908332187),(1346,35736879628305),(1347,67625804243023),(1348,118761551200325),(1349,70125667467947571225600133),(1350,972895731307806868),(1351,8523825217),(1352,68727664713757),(1353,59380406312996),(1354,139105000071341),(1355,1085498367650930864),(1356,13825794191),(1357,60480052420678),(1358,7121298997548305088657),(1359,9408708775686396182673),(1360,69827176570983),(1361,562996688168656916),(1362,4665518777507808689520197888180360),(1363,139650863194285),(1364,106115691372716),(1365,14362534021),(1366,6936754982421794029713),(1367,77077544414117043620905126),(1368,594283459296003503592200994960),(1369,9298023809294114586780),(1370,8302007728900404797638),(1371,572019281995890736),(1372,8523409192380991725769),(1373,972895730300788883),(1374,972895730301067411),(1375,9408965501208202059959),(1376,106115557081245),(1377,1062975421308764229),(1378,8301904128514037088284),(1379,60480052568102),(1380,69827377668125),(1381,8412562077158187901096),(1382,8301904129064263073949),(1383,896317493198864519),(1384,1144046262788087982),(1385,38387490413869084560539692),(1386,55617339782629798798090313),(1387,8781695141208258961583),(1388,572019281996062758),(1389,9408924951217289207968),(1390,7121271975400449507485),(1391,67627347927110),(1392,1013428677173125280),(1393,1013430327178879136),(1394,68727664943205),(1395,1071983720075149383),(1396,563012082606833700),(1397,508946894630821896),(1398,508946894631018513),(1399,1085495067505197167),(1400,8892199941622528925856),(1401,8523251547150365376687),(1402,463926292795432998),(1403,131398552535110),(1404,56630687752199),(1405,16040059002),(1406,7121289990349184565393),(1407,9408708773487305965734),(1408,7859258812692656046116),(1409,846777897163235461),(1410,56630687899686),(1411,140204578554060),(1412,105014636109975),(1413,1139548160853319868),(1414,463918595878494230),(1415,1044962122310688903),(1416,69827377897575),(1417,9408911461310067622054),(1418,1022420481855627428),(1419,1022418282630906004),(1420,1148555356685082799),(1421,8892402626148500578480),(1422,9408852906269715513494),(1423,1085494519158849702),(1424,8449626707038779580580),(1425,360328106927792145),(1426,1085473625350774944),(1427,508966136420106257),(1428,8523224525002509566087),(1429,869299744128032949),(1430,8892199939423304261792),(1431,495452589698654246),(1432,76773873924016205959708820),(1433,8449437547608159715461),(1434,1076461478293684399),(1435,9408978989464948195503),(1436,828762948898250902),(1437,76473819184913246393303190),(1438,70126220906302428157116551),(1439,12818833533),(1440,9408852906269715611798),(1441,9334899277542714024004),(1442,572019282331623472),(1443,1148555358832672879),(1444,828762948696850495),(1445,6936718953624775065733),(1446,56631627399206),(1447,1139514068341473389),(1448,8523849793),(1449,131951059410985),(1450,8389402653),(1451,99515802632220),(1452,1148550412104114353),(1453,7859218307238809895077),(1454,72846304040972138493051015),(1455,6494006103054195196039),(1456,131954818285649),(1457,8892375604550803497161),(1458,139101174472878),(1459,382846105198592005),(1460,1135011022027219100),(1461,1139548160786202828),(1462,140203706007731),(1463,1071984270167023814),(1464,8560320698772593418404),(1465,1148550411030347948),(1466,30226466255621554296102916),(1467,309519165997544756919897989124),(1468,1130533264211607716),(1469,1139540463466348708),(1470,125355601207437),(1471,9335133490566424862868),(1472,69824827285557),(1473,77078282130749907755303060),(1474,3691421716),(1475,9408668240540568223894),(1476,8523358240),(1477,8486403092793753395252),(1478,77078356052838589528449203),(1479,1787976885721022468),(1480,8855473082259450224692),(1481,508942496181780497),(1482,6789217068525546537093),(1483,63777626210742464689619076),(1484,1085491220154351823),(1485,1148550411231887567),(1486,626473226597632967273470402770),(1487,55528894382121),(1488,9334921797192467685536),(1489,9335065917328413089937),(1490,117112082432069),(1491,563012082606710825),(1492,9261305965378909757502),(1493,846777897163571333),(1494,14315051745353585434628),(1495,563009333827960868),(1496,3136320334185749331972),(1497,508960089106317320),(1498,508960090381459488),(1499,46733808017428),(1500,31131979875570177766735876),(1501,140204712902846),(1502,131399223705648),(1503,9335079425378516115624),(1504,91820294275113),(1505,106115355779217),(1506,626467786025377615198645682312),(1507,1837530776884428881),(1508,99516339626118),(1509,1130522268155822230),(1510,495452590638030889),(1511,53332421115933),(1512,62126769381408),(1513,37480722248671019093557292),(1514,9408924972108949561510),(1515,53332421550112),(1516,53332421550148),(1517,869298094457921700),(1518,16980082875),(1519,508960089911697440),(1520,35737819283488),(1521,1026932878649893029),(1522,463924642386993193),(1523,8523726903),(1524,65289669037080275546341511),(1525,972894631594729629),(1526,9408812373322977894601),(1527,972894631594729605),(1528,22542538678277),(1529,69822679752751),(1530,247725470047715335),(1531,62871559003799854209179781),(1532,869299193969549462),(1533,1040443),(1534,572019282331623504),(1535,563012082607079492),(1536,69827377897573),(1537,564565040962561218607280554141),(1538,118211795820692),(1539,391858251249393671),(1540,8389361723),(1541,508963389318750249),(1542,69827176046639),(1543,8523227183),(1544,7084396500551491420308),(1545,37480832969667857997201452),(1546,4575283472122811891761),(1547,37480832969669508069965873),(1548,167679415926828),(1549,33852284393686771224117264),(1550,1148524020670898357),(1551,33853243727977340482420752),(1552,1040453574143418569),(1553,9408708773487171674272),(1554,25390246441303524251942918),(1555,869298094457921684),(1556,999917329072070806),(1557,9408924967160811806901),(1558,968374535333134468),(1559,118209782145156),(1560,247725470584791078),(1561,1139516818529370164),(1562,68726255427661),(1563,572019280922140745),(1564,56631425687559),(1565,56631627227183),(1566,9408974517205159870566),(1567,59380540940324),(1568,9334881264245931360420),(1569,27203708975713965157236780),(1570,11953868506667541897220),(1571,1085493419445690537),(1572,105007051849766),(1573,9408924972660920287408),(1574,59380540940356),(1575,360328107061862407),(1576,14610258205025279508553),(1577,1139516820879220900),(1578,55531578957860),(1579,16980082867),(1580,26391030702085),(1581,1139516820744863892),(1582,200664764760108),(1583,307042983687456031321362907180),(1584,8523358267),(1585,454917444139106381),(1586,1148550411634589886),(1587,8781695141208057897161),(1588,56631627014151),(1589,118211795779732),(1590,16980590701),(1591,572024229395554336),(1592,68727664844845),(1593,436892599463755784),(1594,108312969494662),(1595,4362559520),(1596,68726255132717),(1597,8523251546600273993878),(1598,29140078370836),(1599,68725651152941),(1600,1040449725718405270),(1601,117110136283270),(1602,968391031027835037),(1603,12818833530),(1604,9408924972109151125670),(1605,454893802491289620),(1606,69826370846779),(1607,1148557009375469775),(1608,1148557009375109293),(1609,855784546460033047),(1610,7564052382712339865754),(1611,68725986557981),(1612,33853944789827131569438764),(1613,15053047628335000698926),(1614,179776191578188),(1615,5172633490890096238072543470485671),(1616,68725986992160),(1617,8389361755),(1618,1819489987478298665),(1619,8892375605650314944687),(1620,515045322516465967765447049350),(1621,77077913371529712034717846),(1622,67708037221178443036164246),(1623,1148548762098712766),(1624,7969961829224622252167),(1625,1148555358832615596),(1626,38386715538020300755419180),(1627,68725584339012),(1628,1139540459775164573),(1629,69823350890518),(1630,1148550411030372524),(1631,959372835784401053),(1632,14905473675745324285998),(1633,563017030409265229),(1634,463926292258414633),(1635,9408924972109419585729),(1636,70126220906306276918108296),(1637,72846304000439192561197192),(1638,33854018531762482197364752),(1639,65289853518002666210902024),(1640,906210194089666827543604756526),(1641,563012082606932016),(1642,9408965499558397796542),(1643,563003284902903825),(1644,132504104681649),(1645,1130504673687797908),(1646,999917328869679127),(1647,9297978721614351212598),(1648,4612194980717128228932),(1649,981902929958609095),(1650,4624854909797813294788254985568404),(1651,72845455265533976401526924),(1652,959366236432547972),(1653,968391031363379333),(1654,70125667467949770584162437),(1655,68726725247067),(1656,8560262142083443769477),(1657,42041724001885539835292774635983650992),(1658,7969952822025031950483),(1659,9408965509455546138830),(1660,9408979020254428250318),(1661,65289669010057028514799751),(1662,7969916788280344584325),(1663,8191327264457543311495),(1664,8523395679932774531204),(1665,7564011834922329342097),(1666,1148555360107741359),(1667,140204713058509),(1668,7859141737249454276765),(1669,68916557090809215412502669),(1670,1144046262788169902),(1671,16845348956),(1672,8892402623947866505385),(1673,1067478469435760772),(1674,53331616145440),(1675,12027664488512367419431),(1676,277331515718200808123054522372),(1677,463906499438460975),(1678,463901001544548359),(1679,56631426162767),(1680,463924644199129120),(1681,463926291318824992),(1682,7674638256168252850309),(1683,77077913394053208803508400),(1684,77075810226508335091646633),(1685,1148538315999994054),(1686,77077212210553992518533158),(1687,1076486768202145926),(1688,1076488417469587590),(1689,122608969900183),(1690,119859250946199),(1691,572019282331172911),(1692,67626878033993),(1693,69823350890528),(1694,8302034751047723458720),(1695,1035950524204638342),(1696,139105000104165),(1697,9335137974922451017888),(1698,563005484933226569),(1699,68727060865092),(1700,563012082606973001),(1701,1148550411634352305),(1702,454910296508121096),(1703,8892375604549595537584),(1704,130298906689604),(1705,62128917127200),(1706,569517707998579934010404946054),(1707,508963389319012425),(1708,9408708775686396280992),(1709,1031441426750709908),(1710,10805321820),(1711,69822882502617717254717575),(1712,463918595744276548),(1713,139104060022949),(1714,1148550411030290604),(1715,62126769553455),(1716,6510215197),(1717,62128917127197),(1718,77077913403060406514606263),(1719,8892375604550803300525),(1720,69827377766485),(1721,62128917282889),(1722,6510215233),(1723,1062977070912282788),(1724,7859258822041659392134),(1725,972895731307823254),(1726,557137400394735482188583993492),(1727,9334921796642577686697),(1728,69520245219352135872135336),(1729,140204712665245),(1730,69827176570959),(1731,77078355922233101225754797),(1732,1837521980522930254),(1733,125908511531209),(1734,9408839377876499710124),(1735,454917444139032612),(1736,1031443076219551945),(1737,1031448024021876937),(1738,58337718299419912026103985),(1739,1035925232349929606),(1740,8892393620598513279152),(1741,8449437547608159789189),(1742,7969961830873688367239),(1743,68725987041312),(1744,8892344075504382976160),(1745,1126026915805282482),(1746,118761551708293),(1747,64383048373767858728108166),(1748,549493036112338997),(1749,7584096273),(1750,100065961238662),(1751,1085491220154343625),(1752,972894630990553221),(1753,1085491220153893009),(1754,8781695141208057831625),(1755,9408884439714182586569),(1756,1148555360108077278),(1757,69823350833169),(1758,69823350775825),(1759,1148548761964372158),(1760,1148550411231813822),(1761,46732935602205),(1762,70126147096801536703266948),(1763,139104060186781),(1764,139104999710877),(1765,9335083942722307268756),(1766,1148557008569901229),(1767,139101173956660),(1768,8707908163812835532964),(1769,972895731106570390),(1770,6510313537),(1771,292768063391268881),(1772,69827377504311),(1773,1013431975909269661),(1774,999917878962176135),(1775,53330676531248),(1776,53330676473904),(1777,9335137996365948010660),(1778,9335137999112780685444),(1779,118761551593493),(1780,972894630654156850),(1781,118211795853513),(1782,72846340893922941463986312),(1783,8560329707622726180999),(1784,1130525566757953671),(1785,62126769496081),(1786,8302034751047589240992),(1787,8892393620597372362921),(1788,1031443076219478164),(1789,118761551200403),(1790,1139543212245352635),(1791,8892402629995650343087),(1792,138554573168781),(1793,8449581680389965119635),(1794,1040457421158686884),(1795,69823350890544),(1796,1148541614736162970),(1797,8191327264458146988164),(1798,83017289097266),(1799,1139540462594072772),(1800,1139529467276435661),(1801,8781695141207319584934),(1802,571992890495352854),(1803,508967235931873297),(1804,1135039063399170237),(1805,999919528296767623),(1806,508967236401635369),(1807,62871706577752443885592712),(1808,1139543212245295261),(1809,9335137994714801275044),(1810,9408924972659309617328),(1811,1085497268139319472),(1812,1062977070777794597),(1813,8892393620597305114799),(1814,53330676416541),(1815,1049465172316979241),(1816,67405584369311056089612424),(1817,9408924972659376775344),(1818,569519521424225367597751271558),(1819,58337681405931764137042065),(1820,6510092350),(1821,999919528296767638),(1822,9408979012007084171447),(1823,72846340934460285912645768),(1824,4362469405),(1825,62126769381405),(1826,13503584177088541343783),(1827,8523571265),(1828,8523224525002509721750),(1829,8523358237),(1830,828762948898160788),(1831,30829748465705265861550086),(1833,846777347407683732),(1834,1031424932129874068),(1835,65289853509024612403519621),(1836,586853704731496090487578239174),(1837,47832447107094),(1838,8301958157414907936913),(1839,2089249138005804045390101610545156),(1840,1144046262788145329),(1842,47834460635158),(1843,591805464962424588981524570308),(1844,9408924972660920205478),(1845,38386715538020300621275180),(1846,71335183677961894102401192),(1847,88859848212345678522023959),(1848,1040457421293019305),(1849,1842018980395655174),(1850,68725986992196),(1851,959366236768223379),(1852,123709689569481),(1853,1148557009173799084),(1854,47832917008406),(1855,139104999694510),(1856,6510157841),(1857,8449626711987856973988),(1858,16617114660564635238629881849370001412),(1859,563000534513369133),(1860,131957436235919),(1861,9261134820897629528224),(1862,391858251249369095),(1864,69824827367446),(1865,7859137233649826865285),(1866,4362584093),(1867,68725986828317),(1868,70124486754712069675851909),(1869,631424985795345616164185628841),(1870,6510256157),(1871,950360688592978068),(1872,47832447229990),(1873,9335097462319832539309),(1874,1031442526463664276),(1875,1148557009375518910),(1876,15089760920264280948740),(1877,62128917061649),(1878,1071983720276877513),(1879,490936345016475718),(1880,1067469673342738564),(1881,1130525566690705558),(1882,77077802650529023699435670),(1883,631425591254555267487008948396),(1885,70124486732196270763475077),(1886,8560320698774741164228),(1887,855786745887121574),(1888,55529028624425),(1889,138003005079700),(1890,118761550553109),(1891,9408979020801700774077),(1892,123709555335328),(1894,307037240588872628475169177628),(1895,1085491219550249120),(1896,4685909891720273322016),(1898,1148557009173881015),(1899,954875284611965093),(1900,9408979020804250853548),(1901,1148550411634647238),(1902,9335137996365679403184),(1903,1139543210634780829),(1904,140202632265851),(1905,81917307691044),(1906,1139536614101786781),(1907,8254824484),(1908,454892702778163205),(1909,9335137996364538290321),(1910,463901001544704022),(1911,139102919237789),(1912,1126026365982359730),(1913,139101979844796),(1914,1013428676904353937),(1915,463901001477644326),(1916,495452590436966473),(1917,495452590638293065),(1918,7858979555979244937286),(1919,1148557008368713906),(1920,139104395632813),(1921,1085491220154327241),(1922,1013428677374386333),(1923,8892344070555641061533),(1924,7859258841836291530886),(1925,999919528229519510),(1927,20771215885574268217015515326938398724),(1928,47832447107091),(1929,563017029335531597),(1930,1918587496001439842308),(1931,1837538472056381502),(1932,563003284634443793),(1933,68916630976877348584063108),(1934,486444290931982358),(1935,9408884439712303276198),(1936,563012082741321764),(1937,68725986992208),(1938,9408852905719624155286),(1939,1085491220154261664),(1940,62127776063527),(1941,69826572345423),(1942,123709488275652),(1943,1148541613997940896),(1944,1751948085346484228),(1945,999917878961823879),(1946,999917878961578119),(1947,279804977871408416812245041188),(1948,8523726939),(1949,572017629976780822),(1950,30830486416546749686530052),(1951,1013429776953213073),(1952,123709689569425),(1953,1139548160786006189),(1954,124808865546388),(1955,6510190624),(1956,240187571441019956135555612716),(1957,30829305680793252013326340),(1958,191870819483724),(1959,8523620417),(1960,463924642588180487),(1961,18611017558423014092934938014148599854),(1962,666600918867165236),(1963,5839142919),(1964,1071983720276615337),(1965,27203967239144242988359686),(1966,247607655189279776114624053254),(1967,27203967239142594794635270),(1968,572024230469156911),(1969,8892402627796626940069),(1970,2656412220204165152772),(1971,161079661477892),(1972,30225101070441715888963590),(1973,508967237542551600),(1974,463926292661215268),(1975,130298906689572),(1976,6936804533563036868742),(1977,7121298999746992775313),(1978,495452587550883862),(1979,495452587550908438),(1980,10469777500),(1981,140204712665116),(1982,1148524020670062645),(1983,999917878961954963),(1984,9335137994715271078064),(1985,118478493701241618152095750),(1986,8560118009301034123397),(1987,16980476083),(1988,1067448230181314708),(1989,29017651170518961356374044),(1990,631421661064923781390836826246),(1991,1067459227310989472),(1992,47834259382345),(1993,68725651185700),(1994,864795044384989340),(1995,55528894382125),(1996,846777347407683748),(1997,8560329705974398238855),(1998,8560329705974398263431),(1999,1918587497101152796676),(2000,140204712509597),(2001,572019281996046398),(2002,68725181423645),(2003,9408965508355497320620),(2005,68725986992193),(2006,7969952820925856006277),(2007,1071983720074371111),(2008,1071984270166999079),(2009,563003285440184340),(2010,963883583378350217),(2011,140204712976606),(2012,1071984270166999175),(2013,30830929165428868883472390),(2014,3800484190580187258921),(2015,463904850171043881),(2016,463901001410486280),(2017,53332488618001),(2018,309519165997544756920166334510),(2019,1013428677374386321),(2020,589329282504707861550000816215),(2021,549493036447842323),(2022,9999671349),(2023,47834259185683),(2024,8523358256),(2025,5839044663),(2026,69824827367479),(2027,108312298430598),(2028,69823149563942),(2029,118761685950597),(2030,62128917127233),(2031,1044962122512515238),(2032,855785096552554662),(2033,31131795439656287464644612),(2034,25994783138088232987705348),(2035,3800484189480675614761),(2036,1139541013222342862),(2037,161082346160172),(2038,17531343052985563626119172),(2039,68726725238869),(2040,572013781887410217),(2041,4362469393),(2042,1035941177416278183),(2043,279808000370424894123485380652),(2044,486445391383273513),(2045,4612194981816908029993),(2046,8523849836),(2047,162179173105668),(2048,2576175538225075449395465706487852),(2049,391858252457099271),(2050,4058747620857078947877),(2051,1035941177416278159),(2052,810742502202318997),(2053,563005485268770889),(2054,3959857188),(2055,69827176489039),(2056,14942326625993236824068),(2057,62129655373895),(2058,1819489987478233120),(2059,454899299512557576),(2060,454917444138770437),(2061,463926292795170823),(2062,69826370871355),(2063,143617668984422448746939432964),(2064,62126769553449),(2065,463918594066292758),(2066,8389492795),(2067,98966516178965),(2068,14610393325660497461292),(2070,963883583378350231),(2071,4612194981816908292169),(2072,62126769553453),(2073,62129789599789),(2074,98961885503543),(2075,454907547997511750),(2076,436895898468458528),(2077,30829748429675369062522886),(2078,563017031214809165),(2079,1819524072808636460),(2081,139104396025982),(2082,105009199374389),(2083,8892402629996791070865),(2084,4362584081),(2085,1967616585244724764169232504397856),(2086,14026547265),(2087,454910296507981865),(2088,67627347927078),(2089,69826572509222),(2090,85771571437648),(2091,309514329703916443748513726508),(2092,5839003703),(2093,14647106637931078631428),(2094,5838921766),(2095,56631426015279),(2096,463924642588205063),(2097,5132068672287477046336167588561041),(2098,292768064330965033),(2099,436884902143926289),(2100,53332018634781),(2101,14647097629632178044934),(2102,140202632265839),(2103,391858252457369607),(2104,72846304040972138493558980),(2105,648580475258634272),(2107,454889953395015685),(2109,490917101146767368),(2110,9334903781686459678748),(2111,69827377619015),(2112,572025877991931983),(2113,8892393616748611764393),(2114,98531217826241567481462790),(2115,8389353557),(2116,139104999612590),(2117,76472380379407893694480530),(2118,1040457421158785193),(2119,9335079428127295185064),(2120,1139540460714319982),(2123,869299194304921649),(2124,9335137994713458524188),(2125,9664208929),(2126,132503634845865),(2127,30225949715258441121996806),(2128,508966136890007569),(2129,76471679389625042762727574),(2130,55528894308372),(2132,1148541615004565708),(2133,55528894341140),(2134,255046176790498861839869681708),(2135,1819484489450373164),(2136,69277554475036),(2137,1148539959092183094),(2138,16980082811),(2139,12214526037),(2140,1783487578738401321),(2142,1783494178157273166),(2143,9408852902970576699546),(2144,1031427681043259561),(2146,9408699766837807055016),(2150,217707664891948),(2151,1148524020133707828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18da521ca4314d9 0x2f12728c6391d62 0x303469b4bc5838a 0x18dc0178eb09cc7) (w 0x1ac6af4e8f8c72 0xb940de82409abf 0x1922758c30d0626 0x3b2e35d8eb983c2)) (q (w 0x3cda769c6871f89 0xdec43d4f0d8e1a 0x3ca47a54fa99092 0x1be426186f29f8b) (w 0x41061be8310a057 0x2aa83ac28713e5 0x1b5c4eb40ab833a 0xddc3698a26a0f3))) (q (q (w 0x427429b50939582 0x2544174890f09b2 0xb8229bc1f31c92 0xa5c69b42e18742) (w 0x34de35a865c92a3 0x115a724c42f136d 0x2dc411550958dae 0x6c5db4b718382)) (q (w 0x14260ca8508a14f 0x192a85dcacf0019 0x25e2861c46b0072 0x17e2863c5cf0b7a) (w 0x317434a50c9978e 0x432e26c8fb498bb 0x184a842d0850bf1 0x146c38550d18a3e)))) (q (q (q (w 0x2ae19e80aaa1a7 0x435602d84270905 0x20aa1b3c19d06cd 0x6cc4bc50d78ba6) (w 0x10ec21a89daa1b3 0x43760f189dca1b7 0x1d9269bc4271a6d 0x140c37b50df8e1a)) (q (w 0x37be3388deea1c3 0x14162ad85050ab1 0x1e92871c4e508d1 0xe8c4da47a58726) (w 0x439e36b8f58a1cb 0xdbc4f9909d1c55 0x37f484e8e2686df 0xdbe337869b06de))) (q (q (w 0x144c713c51f0931 0x1a8c55483e8a1d3 0x3a6a875c33d0596 0x20f274dc33d0e72) (w 0x1f12876c3fb1c0a 0x27cc3ac47c589e6 0x24360d6890ca1df 0xf22878c2791321)) (q (w 0x2c8a1e4c5730236 0x1c5432350f389fe 0x37366e68900a1eb 0x13745dd50f78eea) (w 0x15ca87cc7390ee6 0x1eb485c50fb824e 0x360287ec349042a 0x245287fc32f0f06))))) (q (q (q (q (w 0xa0c370510198fa 0x44162128482a207 0x2962883c6a31201 0x73a884c2d51692) (w 0x1b34384510b84a6 0x1afc35e8f0ca21b 0x3c365fd87670eca 0x16a631a85a90c71)) (q (w 0x1b2c75391070e05 0x73431c51079a96 0x143c385510f882e 0x1cec66c840f0932) (w 0x2c2c6fe871b0c6a 0x1b6452f51118d36 0x445636c8658a227 0x2f9a88bc375105d))) (q (q (w 0x446e32e91198d6a 0x20aa88ec27d0dc1 0x297288fc2d714f6 0x2c432d51218e7a) (w 0x448e222865c8163 0x35fc892caa9065d 0x449e19f82e303e6 0x2d941bc89012225)) (q (w 0x44463369110a227 0x2aa2894c05b0901 0x14947c0512b9afe 0x44b602380749f03) (w 0x16fe19e81eb0b7d 0x1c0c897c6cf16c9 0x44ce6fe8cd8a263 0x4452150c6a30541)))) (q (q (q (w 0x27aa88ac241146a 0x143c88649eb881e 0x44d63518240a21b 0x1c6c39e8ca70eba) (w 0x1b346da51378eb2 0x44e613b87029b6b 0xe0c89dc6d31cf5 0xa0c89c513d93e6)) (q (w 0x34de0ea8d36a273 0x35da89fc73b0931 0x1b6473d4d778cc2 0x450e3708a5ea283) (w 0x334062827b05a1 0x25e04b84cca28b 0x1d52500c73d1401 0x1c6c73651478d4e))) (q (q (w 0x243417a51498eaa 0x3ffe7ff81e8921b 0x32a8a5c4b316d5 0x28043ae514d8336) (w 0x450a500c9f30eb2 0xd4c1c25143a1f2 0x454687c90a8a29f 0x1d728a5d14b0ea9)) (q (w 0x1ab64f982410d5a 0x29563548d6314a9 0x18ea692cf411a49 0x17451b4d6384a6) (w 0x454e36c8ad6946f 0xbd27fbc6b91fed 0x16c42a751558352 0xba44fc836301da)))))) (q (q (q (q (q (w 0x16c602e821281db 0x86a049c02b0125 0x165c55c421b84ee 0x3c2e2f38f0a9573) (w 0x3f6a749c2e31d25 0xcec4a64fdb8b26 0x36d63338db4929b 0x365262fc24718bd)) (q (w 0x14fc06e4d9587b2 0x308e19f8c2281bb 0x2e82507c19d141d 0xb8c5c64ba1867a) (w 0x1e7619c879c971b 0x33ca4c2c33b1309 0x78477b4cf39f02 0x237e38f88de9def))) (q (q (w 0x3c3a29bc6690a6d 0xe044be4f0f9762 0x11ec3f886aea2af 0x159425b842308fa) (w 0x95c0e882e50482 0x15a43198da7000e 0xc3438f875b0e4a 0x11ee1c0810f0626)) (q (w 0x365210fcee5043d 0xec84f46338672 0x36561bd90928fe3 0x276a6d3c3fb0ab5) (w 0x6da772c4f300be 0x1cf489a41b79ece 0x27cc7b3c7590eba 0x143c36a8708a127)))) (q (q (q (w 0x44d67338700a13f 0x1d6a8acc71f066d 0x1364816515b8e36 0x14de7ac8e710a6e) (w 0x3b962348ee508d5 0x2b2a364ca2b0d91 0xd4c1e14a2b86da 0x1eea565cf952286)) (q (w 0x3ac2816c2a3052e 0x324476c4eb193c2 0x45763948a8e9db3 0x10828afcdb50931) (w 0x1d9a238c4710962 0x3bac41251618746 0x3bae3918330904b 0x186c6bb82531cd9))) (q (q (w 0x3a9c15089a284a7 0xcdc1c887668543 0x196c32e87230d6a 0x15c42b984270236) (w 0x20ac5ab899ea2c7 0x27845ee8240a2cb 0x459e38d875897bb 0x2cde39c8b371cfd)) (q (w 0x206a8b4c4270ae1 0x42ae85582fd036a 0x15aa8b5c03903d1 0x16642d4916d805a) (w 0x186c33184131396 0x1a6c1298974a2df 0x41c6fd51718cc2 0x45ce1dd90f89bf7))))) (q (q (q (q (w 0x20ac40e837b15f9 0x45d60c081870316 0x1c228bbd1131275 0xb45a551798d9e) (w 0x198c20989cb0b52 0x45b453345a98c36 0xf8c8bc517b883e 0x3b3c333913716ca)) (q (w 0xadc4c851798a4a 0x199c89b517d87da 0x1ce454a8928a2ff 0x14f43c48bc6952b) (w 0x17fc2758f3d0ae2 0x424c15c83ec9e7b 0x14f45e3518186f6 0xcda842c5f9210a))) (q (q (w 0x6bc41e518385aa 0x461e5c48844a30b 0x2a544d151899066 0x46365e88840a317) (w 0x20cc8c4882d1132 0x460a8c4c833031a 0x2d9417b8aa903f2 0x7e4120518386f2)) (q (w 0x20f419b86a9231f 0x19fc3b287ff0722 0x1d7438f87290e7a 0x45dc422882d0eb2) (w 0x462641791892306 0x46228c8c1871055 0xbda8c4c8310236 0x20bc8c491939242)))) (q (q (q (w 0x237e46f8758a313 0x3bd28cac1ad0691 0x4340b64ef58b32 0x198c4e551978106) (w 0x106431d51998c36 0x43c41f8519b8d4e 0x237c42250f187d6 0xf1246fc3451276)) (q (w 0xccc59b835303f2 0x237c17b82d50662 0x46c1a28831105e 0xf148c9882e878b) (w 0x7e436d8fc8878b 0x1a9c55482410932 0x1cec3ff883d0d52 0x1d6433f871f0e7a))) (q (q (w 0x20b4417875d22ce 0x45bc80188348fff 0x1c5c0d79101107a 0xbdc17e811b04c2) (w 0xf143ff918316ca 0x20b441888371076 0xf160029189105e 0x1bc213cc2790481)) (q (w 0x16fc5b247ff89e6 0x44dc165853706f2 0x40fa29bc33d22f2 0x317c31348df8546) (w 0x186c0e38a66966f 0x19744878a5aa007 0x240c3b083910d6a 0x450252dd1630e1e))))))) (q (q (q (q (q (q (w 0xf52880cfa1152a 0x1ffa46fc3cf11be 0x1a0e79c84910d06 0x6d477483ff1319) (w 0x206c35f86828fff 0xbf416d81b30f12 0x12c4211468385ee 0x44de8898e9a931b)) (q (w 0x20aa8a0c0150c51 0x21148809163830a 0x45e6748916f9062 0xbdc855803d14d1) (w 0xf5415182970f76 0xd1c24d86a7107a 0x177c41583850932 0x440454a88410bca))) (q (q (w 0xa847db89291276 0xf148bc8e91108a 0xf6419882f1062 0x1c5c8bcc0410ae1) (w 0x1ffc61b82f70d06 0x1ffe1c883ce8d07 0x20bc17b8711151d 0x46261748336a307)) (q (w 0x2a541c2919d9346 0x460c422893b2202 0x20c40f9803d0236 0xbda01ec833078a) (w 0x3f7441d518385b2 0x37bc53b800ca33f 0x37be335861b2006 0x210441a86831079)))) (q (q (q (w 0x296c334866b0cca 0x467c420468383e6 0x27ea8cfc8450542 0x20f409290ab073e) (w 0x467c41a818d1bde 0x211439c82a11082 0xf441d91930d06 0x20dc41883c51066)) (q (w 0x197a01ec82f000a 0x109c35a83910f3e 0x15cc2bb895d1206 0x211419e81f30543) (w 0x15c2341c56d226e 0x1d9c48186b515ce 0xcd419983910e46 0x44dc42286830236))) (q (q (w 0x7cc2b6803d067a 0x26ec01ec3c51062 0x1a0e69b895c878b 0xbf24fdc1070019) (w 0x200441944038806 0xf6417803d15cf 0x211269bcae10931 0xf601e83c522ee)) (q (w 0x1b3424c909d1db9 0x1c6c39e873b0cb2 0x16646fc43c58cd2 0x1ca457d8fc89bf3) (w 0x1ca4643871b0e3e 0x109c35a895e95f7 0x36ca4afce711eb2 0x46c1504c878336))))) (q (q (q (q (w 0x42ae20c84988543 0x19a48c9c1f314b5 0x2e3c263880aa33f 0x3c5a405c57712ba) (w 0x6748784f178722 0x3e0e3bf8f82a343 0x3e244828aa922f9 0x102a482c37b02da)) (q (w 0x19ac8c951a38f96 0x1d644828ec2a327 0x24161bd819d1b8e 0x418c65c81f915f5) (w 0x5b42d4808708f2 0x9cc48145a98332 0x202e405895d0ae6 0x32e60d781a91d09))) (q (q (w 0xf12831c37b2341 0xdec849875903de 0x32e616b8cb8878b 0x2dfa8d0c34120c5) (w 0x12625bfc5991bf2 0xf148d051a5828a 0x44f44cb43c5920a 0x469e0ea832ea343)) (q (w 0x17aa8d4c6d72155 0x3122f5c493092a 0x15ca8d5c02b004a 0x1c8458751ad8a7a) (w 0x2064333856516ba 0x40a40cc8350b32 0x20b28d7c77b0f2e 0x43f441e91b19ce2)))) (q (q (q (w 0x46bc00b80111e1a 0x3440928571084e 0xe8c748870f0e62 0x2fec31f8a8f1c96) (w 0x43f64178b811062 0x1be437b868b2051 0x1a2e3f190b909e6 0x40a63c08125171d)) (q (w 0x7cc4af8afb16d5 0x1f8c345849b105a 0x83a4afc841186e 0x1f244a790b90352) (w 0x1edc3d5824303d2 0x1afc3bf811b0722 0x3ce409c85730eca 0x40a44af853d0e62))) (q (q (w 0x241441580f901e6 0x2fec41890fd1066 0xf4078863f1702 0x21040028837105e) (w 0x24145bf8834920b 0x1441b803d01e2 0x46bc00b82f4920b 0x2964068812512bf)) (q (w 0x1472583a31d22 0x19a429b4a59905e 0x15a435180928a6f 0x17cc39d85450eaa) (w 0x183c06680cb09be 0x88c295819f059e 0x4947c1409380b6 0x20f40d780931016)))))) (q (q (q (q (q (w 0xc5429b882d22e2 0x20dc078863f0ada 0x296441986e7000a 0x3cc07c8845120a) (w 0x117c417803d1056 0x20c4093880a8127 0x2414373863f0126 0xf441580f9108a)) (q (w 0x20cc1e28819105e 0x3c441d890514b2 0x21140028837007a 0x34400891ae8127) (w 0x14d41f985731766 0x3bf42b2856b0862 0x354c2cf8d7302b2 0x3c42b6845f09fa))) (q (q (w 0x8421e2c5f5106e 0x10c01d8d5b230a 0x137e2b985770a6a 0x69c0d791991079) (w 0x202e29f8fce8a6f 0xf4078837b0b51 0x137a2d4c005106e 0x3cc0c38f3d024a)) (q (w 0x20cc2d4882b01f2 0x20b46d590fd103a 0xf4078863f2326 0x21044178005106e) (w 0x24c42083c5106a 0xf16002803d108a 0xf1426fcb811061 0xcda1e2c82f108a)))) (q (q (q (w 0x75427887b11e2e 0x445f8846f0692 0x46c06891af002e 0xfcc2b881390ae6) (w 0x15942b587250a6a 0xc54002883701e2 0x17fc5e78c508273 0x61c81483499e8e)) (q (w 0x167c09c80f901e6 0x17d431f856d08be 0x16a638b82f48273 0x333240ccb6522fd) (w 0x3d1c83387671356 0x20cc0c683a31aea 0x199c52d81f91032 0x467c4168139106a))) (q (q (w 0x137c373882f007a 0x20bc4228093078a 0xeb40eb89ee8127 0x20b40f983368273) (w 0x45bc5e8811b1346 0x14d481a85731062 0x12dc42085690e4a 0x177c41984990d42)) (q (w 0x3edc8bb8a950bca 0x20dc01e80f11252 0xf16049875f000a 0x44dc26fcd751065) (w 0x137a40cc4fd0ada 0xf1441d84fd1b06 0xa9c71644df8126 0x29668bb8832920b))))) (q (q (q (q (w 0x20b426f882b120a 0xf1441d80931032 0x129c3e8840689bf 0xb6431486270f72) (w 0x8ac0d382f50e2a 0xf3c14682650546 0x20ac07c819307aa 0x3aac40e80732202)) (q (w 0x44dc0f9883d1066 0x20dc2b6866b1bde 0x20d44208739000a 0x14fc06885729033) (w 0x83c10a80391eca 0x14dc75582a718b2 0x137c41a8819105a 0x20ec417803d1082))) (q (q (w 0x24c8bb8833078a 0x24c44c8005106e 0xf162e58978807b 0xb5c8bb89191065) (w 0x24c417803d1062 0x19fc27285d0807b 0x3a4226fc7550c26 0xba453048198236)) (q (w 0x456419b87590eaa 0x197c2708058920b 0x134c24c4a6188a6 0x4a45fa4afb8962) (w 0x2a4e5498b9e97eb 0x233c33f8c51835e 0x2e92666cd410eaa 0x42944098def81e2)))) (q (q (q (w 0x204c76282fc9c5b 0x1eec64d4e91835e 0x108e21185629937 0x2b0a762c2a71fa1) (w 0x1f41254ac38cfe 0x5fc2f58b6a80fb 0xb6c612424b8e72 0x15142b14f1785fa)) (q (w 0xde44808ec69e7b 0x3bb616b8eec9d8f 0x31327c1cec71275 0x20ca7e7c67f07e6) (w 0x198412950359f06 0x1c9419742538d36 0x408e0939022a0cf 0x1c1a87ec0f12149))) (q (q (w 0x1262414c8290a2e 0x77458251019c4a 0x37be6f7880ca26f 0x2c0281bc4f1206d) (w 0x1862580c5350e26 0x5341b1516f8e8e 0xb2c19f83e8a2ff 0xcfc0de830aa30b)) (q (w 0x1ff602587fca327 0x23ba8d9c5450e4d 0x344c2b451b58e2e 0xe141aa8726a36f) (w 0x151449e8a950c3a 0x46e639c8ea702fa 0x46ee351824f0e0d 0x1b4c3ac90ef2371)))))))) (q (q (q (q (q (q (q (w 0x46ea877c73914be 0x8f41e144d189a2 0x344c2b151b98476 0x46f638b8570a377) (w 0x42aa4eec1b313b9 0x118e6a084630e76 0x3336716871d1999 0x1c7438a8f6f0ea9)) (q (w 0x46fe0d78e2d173e 0x184c76487ef1c4d 0x158a764c3e11d9e 0x3c404051c18e3a) (w 0x40242b451c38ad2 0x1b545b250098c76 0xda466c85130e0e 0x2d9466c88faa38b))) (q (q (w 0x471485548fb86d2 0x268c87751c5a012 0x39ec26889d6a38f 0x177c6dc44d18da2) (w 0xce45d581d0a393 0x472e1ba82e318a6 0x423c8e6c9bb0de9 0xdd45d28b42a39f)) (q (w 0x46da5a1c9870e3a 0x3c0c0a580090212 0x12642a285df1c12 0x28ac6838929191e) (w 0xc5410f8343108a 0x44ee89d8bdc9457 0x46de78088451062 0xc3a89dcf012275)))) (q (q (q (w 0x1c943508d7d17c6 0x248e2b289230ad6 0x18a60d883ff0c51 0x9025f1cb651ecd) (w 0x1cf42cd909d1c56 0x35f6337869b0e36 0x1c1a715c3bd1b7d 0x3bec41a4f678a3e)) (q (w 0x44b4257509d907e 0x7ac4d086731556 0xcf45d18aa90b7e 0x20c2896c23b0596) (w 0x2f8c89691d19376 0x2b9c41751d38ada 0x12642ef8bba95cf 0x20c46838a951346))) (q (q (w 0x42a2573cae7108a 0x42478d51d59a0e 0x1514704814b0012 0x8fc10f8d070932) (w 0x3c6e4228f0117ba 0x3c6c68886d31089 0x3c6e7808bdd056a 0x17943bb90451061)) (q (w 0x211449d86d109a2 0x1ff422d5045905e 0x79c0d0828509c6 0x125c24985e50eee) (w 0x3c045ee86d50a26 0x1b543848669108a 0x144c2b68bdd056a 0xa16822821f1e02))))) (q (q (q (q (w 0xb344c889f30341 0x3c0c26e8d11056a 0x108a142c2851d9e 0x35f423144239b4a) (w 0x1ae45d28ee48ffb 0x2e141e58f1101e2 0x10bc16b81dd17ea 0x23bc3898ef89323)) (q (w 0x20f2688c6b5174b 0x20fa6bec82d1ff2 0x19fc6be8ff9a2ee 0x1d7c3a389471252) (w 0x1d7c3a38934a3af 0x26447fc49358c3e 0x1d1c41690b3106a 0x1d1c49a8619078e))) (q (q (w 0x177c2d183c70ebe 0x24a47f485451b26 0x264636e8e2a926b 0x197a715c93b16ca) (w 0x114e36d81fb08a6 0x309477d86b514bd 0x145c28af901e6 0x181402381309ff3)) (q (w 0x10dc53b86030cea 0x42cc4a78ba10b7e 0xf1c10287471062 0x2dac25b8943152a) (w 0x25bc5b289290e72 0x45dc30e893b06d2 0x185c7fc86248c0b 0x45dc480883f0c0a)))) (q (q (q (w 0x1d1c41e89471056 0x360c54a875f0ada 0x1ce45b5849b0cfe 0x1c7c18546059252) (w 0xdd419f8987038a 0x42ce28686089ff3 0x37c08951d98b32 0x2b840b08b7ea3b7)) (q (w 0x1abc3ae4b7f8b32 0x2dac38f83752326 0x166428c8608a327 0x477e19c908ea3bb) (w 0x108a14ec28d0539 0x1d743ac86a10e3a 0xf843094ec99d92 0x478e3ac914b23c3))) (q (q (w 0x158c70891e11de5 0x3b248f1871d0846 0x3b2637287069c23 0x383e8558fe91c1d) (w 0x41e28f0d1470931 0x1c5c58650798bca 0x2f7248cc1271232 0x200481a51e39e02)) (q (w 0x139450a8e7aa3cb 0x218c77d8d750d6a 0x30928f3c86d10ce 0xbf438b80d511de) (w 0x283461f84a7173e 0x479c00281af2036 0x268c272882481ab 0x15b48778d751d02)))))) (q (q (q (q (q (w 0x35445a8895119e 0x3e0c31f91e50cf2 0x21c206ad03505e2 0x13444b34825973e) (w 0x189c2a2867f0932 0x6bc16a87151dfe 0x18744388825112e 0x226443144d19a0e)) (q (w 0x32940598786904b 0x1c5c16c82db0032 0x6bc5cf881305fa 0xe441e688252037) (w 0x35440084d11d4e 0x226444a44d1a06a 0x35440084d111ae 0x2bbc56340d5a06a))) (q (q (w 0x30fc1ea8207051a 0x35d427289290cfe 0x18fc33c91e7031a 0x134681a883b20b2) (w 0x220c38486d317b9 0xe441468ea70cf2 0x139454a83cf07aa 0x20ec268818d1aea)) (q (w 0x1262268d03501aa 0x167c4d187ef21f2 0x134444a88811922 0x341c06a903520b2) (w 0x1c5c5cf40d58ada 0x316420344d191de 0x1ecc60b87cb214a 0x61c5e785fd1a42)))) (q (q (q (w 0x134444f8dc7109e 0x19fc30b80050e8e 0x28340d78c3f094e 0x238a203c6e7105a) (w 0x24c41f48258126 0x21b2203c40705e2 0x101e06a8407199a 0x20f2441c09311ad)) (q (w 0x41343804407880e 0x3bec61f86b50cfe 0x226643b88bd035e 0x2bbe477870f151d) (w 0x348460a4c1790ce 0x6346ba89d51356 0x305c0d78c3f0746 0x18fc33c88990c2e))) (q (q (w 0xbc441248998e8e 0x1f7c65248259132 0x27544d5904a9133 0x30561d1818d1aea) (w 0x101c06a8f4f1049 0xf426888d0904b 0xbc4412886d1166 0x20966308c1489a3)) (q (w 0x233c45a886f11ba 0x101e06a840709a2 0x1d7438e81112375 0x20cc1ba89871686) (w 0x101c2b6882f0b3e 0x21b62e5860089a3 0x1f7c80a48d189e2 0x20944444b43979e))))) (q (q (q (q (w 0x1c4c2b84c1590c2 0x18ac3138461182f 0x25e41ea8c5f048a 0x139c7808bdd04c2) (w 0x64c5e788d10bfe 0x1d1c43b884718c2 0x221c1ea44618dce 0x16ec315c7df079e)) (q (w 0x23442ff85fd09ce 0x87c230885f0326 0x305410f8461104a 0x118606a840709a2) (w 0x3d1c2ff8ed11685 0x87c630884f0326 0x1184433887d117a 0x356268840701aa))) (q (q (w 0x1dfc11c805f202d 0x3e4413786c51012 0x4a448187671fb2 0x3ef465d839d1016) (w 0x35441d440798c2 0xf441f40d5907a 0x24a433f8a9288c3 0x309440944d1835e)) (q (w 0x2c042b980b301a2 0x147a390a501e2 0x40d44224825835e 0x2a4e178916e910f) (w 0xee40c391811055 0x20940c08be31062 0x2c06760883308be 0x20bc1ba86f5177d)))) (q (q (q (w 0x20cc4dd882d1602 0x20ec41e80d5110e 0x15b40a090ee910f 0x21dc4318739078e) (w 0x5040c688248283 0x35422f82f120b2 0x46cc0be4825910e 0x3b644d1861d1603)) (q (w 0x50439c8c9105c6 0x5062b6887710c6 0x348243cd1c710f1 0x225c60f8c158c2e) (w 0x1ce41718b00984b 0x212c2dd8c249603 0xa94753861d1602 0xf542fe8f470722))) (q (q (w 0x15b40c68d75079e 0x2a5443c821f0dce 0x117c42283c70ada 0x209406a90590282) (w 0x391c76640d5910e 0x17f47a38ed11686 0x318400287470bfe 0x221c06a818d105a)) (q (w 0x443206ac83b107a 0x61442a41418cce 0x21e62068498904b 0x221e47d842f21c5) (w 0xfcc20990ab10ce 0xdd4129900910e2 0x1c6c38e873b06f2 0x219434d8d4112ea))))))) (q (q (q (q (q (q (w 0x221c45e4b0181aa 0x238c1f984132156 0xde41ba82532012 0x25d438d871d0e76) (w 0x1d1c49f893d1a82 0x221e34d861f0dce 0x243249fc18710bd 0xb5c5fa880b074e)) (q (w 0x139428b9054921b 0x242a28bcdc711f6 0x22a444f8b051926 0x42ac48685171116) (w 0xbc48e182530826 0x1cec38e869b1f0e 0x1ca43b2839112ea 0x438a28bc8871a82))) (q (q (w 0xfcc383887d1716 0x45248048cd90cda 0x1a6c1ba837904a6 0x1cf438e871b12ea) (w 0x1ad428b88331a82 0x221c6a087290ec2 0xde41ba8e6c8a2f 0x1a6c6a089750e36)) (q (w 0x35428b8b0090fb 0x46c0ea91588a2f 0x242c582839110c6 0x21c4433876512d6) (w 0x16a2431c7291282 0x11ac58288ef0412 0x3d3c47188bd085e 0x470c1f9841310c6)))) (q (q (q (w 0x1b9c3a382f104a6 0x350438e893d0c3e 0xc242b4425392ea 0xa9441445a996f6) (w 0x42ac36a83d5051a 0x478c84c81930b52 0x1b9c3a389411112 0x1c7449e869b0c3e)) (q (w 0x16a64ba8d410e76 0x16a4414d15d1a81 0x20ec06a851704a6 0x94e15d824081ab) (w 0x17fc62285bb13cd 0x18940da8d530bfa 0x21c430b8c3f1a42 0x21841bd9177108e))) (q (q (w 0x21bc439886510ee 0x1abc24d867f000a 0x314441e42bb84b6 0x45bc2d4c67f0a2f) (w 0x61c42342bb8576 0x2122431c86506f6 0x21be43d837b030e 0xaee15d88630b52)) (q (w 0x16a610a916b041d 0x1eec0d5829f187e 0x1ebc443c9bb17f6 0x9845e787df0922) (w 0x21ec1bd8b651092 0x20b428b88851102 0x126c33f85ff1da2 0xaee15d825b0d5e))))) (q (q (q (q (w 0x229c1bd818710ad 0xaec431886f18a2 0x38b444442bb8cfe 0x21c228bc8dd10ee) (w 0x1abe4398aa10126 0x20f2424c0931721 0x1d8435788491c5a 0x1d5438e87290a2e)) (q (w 0x221a15dc2bb1252 0x2f3c2ff8bc70f62 0x19fc0c3851784c2 0x2a4c4538bdd1156) (w 0xdd4426837f10ca 0x17fc37485168d5f 0x1d543948761030e 0x22ac5ee8a930d5e))) (q (q (w 0x21341bf88a710ca 0xaee06a82bb06ea 0x186428bcdef2149 0x1d6446e867f0e3a) (w 0x20b43a3893b0eba 0x236455088828d5f 0x1ec63ac87290ebe 0x1d7c3d885171091)) (q (w 0x1d8438e875d0cfe 0x167a28bc7590e52 0x15942b4825716b6 0x47345df47b198b6) (w 0xaec357882d0a2e 0x221215dc83301aa 0x20b415388d92036 0x16ec621451787aa)))) (q (q (q (w 0x21cc42382a309d6 0x2102357c21f04ca 0x17fc7a386af054e 0x145c1ea83cf0bfa) (w 0xaec0c680d50576 0x145e79c87de8577 0x1abe2b480f105f9 0x12641568545048a)) (q (w 0x297c35a86dd0de6 0x219c5e384130f86 0x17fc6a985bb0a06 0x9844328dcd0bfa) (w 0x218449486a70cfe 0x2d941bd8375108e 0x1f0e439886510ee 0x1e22424c0d51081))) (q (q (w 0xb5c5c28bf501f2 0x2f1c41888619016 0x17fc37986b51cf6 0x16ec494867f152a) (w 0x21845e348658bfa 0xe141a3897890c3 0xe160788d5a868f 0x25e416c883505ee)) (q (w 0x20c48b98fe90a8a 0x54c4948a95068e 0x21944308293053e 0x17fc2758d531e8e) (w 0x21ea1a3c5fd0b76 0x46ba1a3c3471b9e 0x2e1417a8bf5035a 0x43e2432c80b05ae)))))) (q (q (q (q (q (w 0x14432486f9346 0x1264437907d1f52 0x1d1c1a38ecd0b46 0x13ac7a385fd000a) (w 0x24a43538a950bfe 0xd1e42287471292 0x2122426c84d1f51 0x35415d87c3068e)) (q (w 0x1ee23e1c863068f 0x1c3439a8fbf20be 0x218429e85ab210a 0x5540ac85f909fa) (w 0x1e243c381a9170a 0x6b4405877f0fae 0x55616b8bf505ea 0x6b40aa880b235d))) (q (q (w 0xb5c5c282f517ea 0x45e448a4155800a 0x31f413487171242 0x56437886f905ee) (w 0x24a433f8f790bee 0x1bc42fb8f788e6b 0x1cd483e8e7b0d6a 0xdec494867f152a)) (q (w 0x21320aac1551066 0x24fa0aac155030e 0xd1c0aa88af06f6 0x43e20aac7c31092) (w 0x55449d43479b9a 0x3d5c3c04155908a 0xbd407c80f30e2e 0x1f8c4bc81a918fa)))) (q (q (q (w 0x216c5b28bcf04c2 0x3d9239acf4706f6 0x83c07c80f30072 0x6a414f8c7d042a) (w 0x3b447a38bcf12f2 0x287c6a98bfb0bfe 0xdec5b282611056 0x17fc7688bfb0e6a)) (q (w 0x1cd61ba882d105e 0x31b23e1c37b2321 0x1f0c39a48618e52 0xf2239ac0d502aa) (w 0x20ca3e1caa10e1e 0x34e455047358e6a 0x140c15486f890c7 0x21be0fe832e90cb))) (q (q (w 0x212a438d1c10eb1 0x2a8441f4873830e 0x24c440c7590e52 0x114c24c48838ebe) (w 0x114e0848111001a 0x1c7439d8bdd0f62 0x459c44086a90d4e 0x220c2b6875d0eb2)) (q (w 0x55439a80d51082 0x77482941558576 0x5560aa88328577 0x21240aa8bd11059) (w 0x114a0aac155031a 0x1d646e58bdd0e76 0x55441d44538c36 0x2a844308b4482ab))))) (q (q (q (q (w 0xf242b7895c8e6b 0x1e921e4c6b7136e 0x15be1ea83cf0546 0x40a23d8c4f710d9) (w 0x5b2424cb8f023e 0x176a430cc031a16 0x17d40aa45db9e9a 0x220629a90fa90db)) (q (w 0x6bc5cf8f171025 0x22160fc8f1e9107 0x221e35c84351271 0x1b12444ced10bfd) (w 0x2102362c76104e6 0x19ea46cc5ff09fa 0x243631d863d0c36 0x8541f9867f034e))) (q (q (w 0xaa40308b230df2 0x39bc2bb494188be 0x2576477842f0e26 0x1d9a50fc5450931) (w 0x5c8d74a938762 0x257e4af8b849603 0x14f43d6900f0fc5 0x2c8e477895d0e1e)) (q (w 0x27544d58c0f1ea5 0x15ba4eacbfb0746 0x3e45c2456f8fbe 0x1c0c26984629687) (w 0x1a6c33782cb1bee 0x2d6e08d857288c7 0x40ea090c12120b5 0x249419183990726)))) (q (q (q (w 0x11a400a840a9717 0x14fc1584b8f88da 0x54031878f0efe 0x10bc57c846908da) (w 0x1dfe0798b848563 0x21023c7c71b0cbd 0x2d0c86d4b91a06a 0x3de4405883f0b76)) (q (w 0xf43d881531fa6 0x176a5a1cb9105e2 0x3d1c2b984c10a7a 0x49c7e985ff0bfa) (w 0x2f767bd88329723 0x143a38b431721 0x2e460c38bdc9687 0x1d7c3a386191686))) (q (q (w 0x26ec4224b43a0b2 0x44c6ad4b439686 0x354c1758aab106a 0x92c2a28b35086e) (w 0x297c1bc8b651082 0x3a6c0c08f8302fa 0x1fec6c189430776 0x20cc43685f50ada)) (q (w 0x2f8c4dc85be82fb 0x92e23182cb0ce6 0x92c21bc7c31081 0x3d1c2728b23106a) (w 0xbc4049883f0bfe 0x253c0be88451066 0x2d0c418886d040a 0x20d44de88408497))))))))) (q (q (q (q (q (q (q (q (w 0x46c023890b0792 0x3441e81f1066a 0x3a4c084883f2182 0x30cc89383752256) (w 0x5f44228833105e 0x20c44368205129e 0x350c21b44639686 0x92c0498181107e)) (q (w 0x5f4422846305e2 0x21b4102894f1066 0x43ba049cb431062 0x24ec54a913d229e) (w 0xf3c1ca87b882fb 0xf543ef82a3052e 0xa8e2758bcf0497 0x10de33884130905))) (q (q (w 0x792231c6ed07a9 0xcdc4d1826d0486 0xb64231848d0c92 0x20f430b871905aa) (w 0x46c0208427086e 0x169c2d285730ae2 0x1cc1518ecd0a7a 0x354c275881d106a)) (q (w 0x1d1c0be88411d56 0x8142fa80050ada 0xf1c5a1883110da 0x3d1c178803d107e) (w 0x24c2fe85ff09ca 0x3d1c4ea85fe82fb 0x1adc28b426d9112 0x2224591826d11be)))) (q (q (q (w 0x20fc7a3817d108a 0x21b410282f1007a 0x2f120bec0931686 0x2d6c5cb426d8ce2) (w 0x187453b8eff0a6a 0x2d0c418873910da 0xdfc69489e08547 0xcba231c2e30676)) (q (w 0xa8c0de81f31346 0xcec23190c11f32 0x20c4171886d1d26 0x172c2fe42a39686) (w 0x33a4758448d9646 0xcec19a89a103e2 0xf4228bc8191d26 0x1b0c2ff8f471ea6))) (q (q (w 0x26ac481876711e2 0x318424685170722 0x11ec4158093040a 0x2d0c418886d0676) (w 0x5f441782a3108a 0xf448cf883e87a3 0x2d0c418886d1082 0x5f441782a3108a)) (q (w 0x9b41e4883c87a3 0x20d4755881d00e6 0xa82136c33b10c6 0x20fc1e4c94d03e6) (w 0xa8c42283d104da 0x21b40be882f0676 0x6340498b431062 0x44ac8c240938126))))) (q (q (q (q (w 0x19c44e5417d86ea 0x12cc258863484db 0xb9448987268547 0xf4639c911506da) (w 0x1c8c7758217066d 0x3860708112891b 0x20b441e91bf105d 0x20fc7de883c8a2f)) (q (w 0x169e41a882d1062 0xae439d909f0be5 0x20cc2dfc9871286 0x354781851723c6) (w 0x1c9a06ac5a70ada 0x1c243a98e670ac2 0x287429285991b32 0xd0c5df89230602))) (q (q (w 0x5542cc8ecf0302 0x169c06a83c70a2e 0x186206ac61d0ada 0xbc43a38833239e) (w 0x34ec51543018a2e 0x3b3c0c08831078e 0x35433c83010a2e 0x26ec82140d582aa)) (q (w 0xde48e245a781aa 0x1c6c3ae85a71116 0x1a6c3aa871d0e76 0x20ca0aac15501aa) (w 0x1d740aa85a786ea 0x25aa0aac0d50d36 0x20c434d87550e52 0x3560aa80d52086)))) (q (q (q (w 0x4712049c0931075 0xde438d871d0e76 0x20cc34d89751a82 0x25d20aac0930a2e) (w 0x5560aa83010b4e 0x410a2d3cd632011 0x55428b8d4122ba 0x20fc57791b68b97)) (q (w 0x172c0aa8315106a 0x19b489a415581aa 0x20ca2e5c69b0826 0x35428b8f012396) (w 0x5542cc85250b96 0x46da40cc56d0126 0x206428b886d9712 0x149476781810b96))) (q (q (w 0xc5404981550b32 0x242a06ac56d01aa 0xa9c1ea83cd02ea 0x2104724883c82ab) (w 0x22ba28bd1d7108a 0x229c43d8e4909a2 0x118441a85171156 0x24d2268c82d01aa)) (q (w 0x218c42245179c56 0x20d428b88410b97 0x35426884611066 0x67c1f644d18126) (w 0x1d8c1468b530722 0x20b44a486b7168a 0x19fc39487471082 0x13444c383750eba)))))) (q (q (q (q (q (w 0x20cc41f80d50126 0x1ce44e284de89a3 0x55442044df854e 0x134406a8835105a) (w 0x87c720882a82ab 0x13464168841054e 0x20fa40cc029039d 0xfcc5bd415582aa)) (q (w 0x21ee39a884490c7 0x67c77a4889a3ae 0x2104419888916a6 0xa9c26f887a9113) (w 0x24c44485991082 0x137e06a8155105a 0x21ee244804b08fd 0x1cd228bc5171065))) (q (q (w 0xbf417b8715200a 0x127400e48898d6e 0x347c4bc80b90946 0x1c44386873301ba) (w 0x2a840ef82070416 0x1adc79c86f120a6 0x213439a8293053e 0x19fc28b88451112)) (q (w 0x104c22f88710eaa 0x3c46c9871d0b32 0x476200ec8411bf2 0x104c79e84990bca) (w 0x1c743aa86a70b32 0xa9c39a88451b26 0x354416801d1082 0x20fc26f809302aa)))) (q (q (q (w 0x7940d98f36803b 0x26d45fd843b04d6 0x2e044db8ac71e72 0x1dda05cc6170d6e) (w 0x21146838f7d2152 0x20c44dd882f208a 0x3565f1856d225a 0x3540be91d11291)) (q (w 0x1d1c41a8efb0d6a 0x211206ac83d1066 0x16fc84f91d523a6 0xb2c06a86731e06) (w 0x742b6883317c6 0x221c05c40d58126 0x2114420883d040a 0x103443840b98c0a))) (q (q (w 0x2e4417919306ea 0x211435b909d0b32 0x20f442088330c0a 0x2e600e809301aa) (w 0x1edc3c381211a39 0x2b9a06ac3930f4a 0xa1478d40dd850a 0x20044178fd50243)) (q (w 0x6c0db4155878e 0x30fc62683cd048a 0x21120dbc9290cfe 0xe6c26481b7136a) (w 0x20f40aa88411002 0x24c00e820515f2 0x48406e41558172 0x109c7e7847e81bb))))) (q (q (q (q (w 0x166433985250eaa 0x240c41a87290ae2 0x20f41d18aef151e 0x2e41e3801d01ba) (w 0x2dfc84e40dd8126 0x450c23186b51f2a 0x2a5473d89a316d6 0x20c442287391276)) (q (w 0x2e41e3801d107a 0x48606e81550126 0x4840aad0e51081 0x126205cc0b901ba) (w 0x182a06ec50f0a36 0x1ff46a041218336 0x1a9c8a88774836f 0x2114142c7391252))) (q (q (w 0x10ee04980b90722 0x249c14289a31061 0x10ec42289290d52 0x3be2142c0b90126) (w 0xebc142443b8e1a 0x21043e18830893b 0xa14102849d129e 0x127600e80b9036e)) (q (w 0x6dc24e89b51081 0x127614280b9003a 0x7424e81b702a9 0x3be20aac2850172) (w 0xa1635b839d1f46 0x12766c9872104d9 0x128e3a388ed2161 0x172a142c841050a)))) (q (q (q (w 0xa1441890c108c6 0x3fe4419849d106a 0x6dc420882f038a 0x2e400e81550126) (w 0xed452e401d907e 0x55601e801c8173 0x20d2142c2a71c0d 0x1b9c416883d080e)) (q (w 0x137e725882a880f 0x101c28bca2b0125 0x101e18083c702aa 0xc0420384df236d) (w 0x552203c155043e 0xc0420385bf89a2 0x21b47ea8516880f 0x60418083c702aa))) (q (q (w 0x134420380931d9e 0x4742049c30102aa 0x1d1c4a48833224e 0xc060498155003a) (w 0x128c49d84631061 0x24c0aa82f1108a 0x3f5418044078602 0xcec1e44301880e)) (q (w 0x24c0aa801d1062 0x3f82049c301080e 0x46ba180c1f30676 0x6145f043c981a2) (w 0x1a9c3548452880f 0x55441983750eba 0x18ea229c01d0126 0x44e43ed4463883e))))))) (q (q (q (q (q (q (w 0x16fc30d86610d36 0x2784229801d0126 0x73423144a382aa 0x24c4ba84d088c7) (w 0x128e22984a302aa 0x2c3c487827d0455 0x2112268ca350482 0x3228bc8311faa)) (q (w 0x134617382e509a2 0xf442298e550a2d 0x71484681b70c6e 0x128c332859b02aa) (w 0x145e00e80930c36 0x134431b87530e4d 0x186c332859b038a 0x2074033822a89a3))) (q (q (w 0xf3c1e6818f051a 0x714422882b073a 0x430441881f50cca 0x43c2b0800d09a2) (w 0x6dc1e885170212 0x18dc846859b2006 0x554332861b038a 0x114c00e80930946)) (q (w 0x24e4d58f0c803b 0x4a47a581b505e9 0xb5c4f784c90642 0x195426c86e082ab) (w 0x1c748ac85910506 0x33820dbc7750eee 0x165c2c443d187f6 0x128e38e84538bc6)))) (q (q (q (w 0x44459944d1957e 0x166e2e2874e8a2f 0x16fe2a185930b11 0x2dba0cac1951509) (w 0x273c2ac45cb8d9a 0x182e0eb901e8c0b 0x46ba39ac67f0e99 0x1e043f190bd0b82)) (q (w 0x4ee09d83508f87 0x1a523fec6150c6d 0x305c68f484d894e 0x21c634086f290db) (w 0x196432b805703fd 0xd5c0af814a9113 0x14ba0afc75901ce 0x1fbe24a84970fde))) (q (q (w 0x1fbc2928d932295 0x20e23f7c5450e76 0x57c2c548ab800a 0x22ac2a489b10c1a) (w 0x3f45db48df8e76 0x1cec0af8e3a91e3 0x20da0afc9b10c1a 0xdb40ae47ef8fde)) (q (w 0x15142b2887f0b6a 0x1d6441b873b003a 0x237c0af860d0e76 0x369407085b482bb) (w 0xbc441b85450aca 0x1cec3f7819b02ba 0x38646f860d0c12 0x20e40aec01d106d))))) (q (q (q (q (w 0x10fe21f884482bf 0x1d623f7c057066d 0x1cec43fc14b06ae 0x2aa463d824091bf) (w 0x244c1bc87589227 0x524075859108b2 0x67446f800b01ce 0x152439d89b1092e)) (q (w 0x248e2ee80e10b2e 0x24d635183790eb9 0x3ac2c884591226 0x237c00580e70292) (w 0x152424a84970a5e 0x3ac48984588a5f 0x3ae24b800b0292 0x3ac0a583572145))) (q (q (w 0x12542c08f431552 0x183c2978db30e76 0x17744d880e10b2e 0x1644095887e81d7) (w 0x15244d8873b01d6 0x248c39d8dc90bba 0x140ae40eb9072 0x20e2075c0eb0293)) (q (w 0x177c1a741498292 0xb4c3c1832e8297 0x72455483e92266 0x2e8c62982e306ea) (w 0xce484783578672 0x1d746408d128a5f 0xde410088371e5a 0x4ac50983330476)))) (q (q (q (w 0x20e4175800b0012 0x110c2c4487f82ba 0x3f6c089856491bf 0x20e4489c5430b26) (w 0x57443f883720c6 0x2af4006487f8a5e 0x38446f58cb119c6 0x3ac2a185931fb6)) (q (w 0x17840f349239072 0x21fc49188369293 0xde440c487f82ba 0x1a9c25e875d16f6) (w 0x42ca40cc519081e 0x3dfc70549238bc2 0x164c7ed8e0f0bc2 0x26e607588390a86))) (q (q (w 0x21fe0ae887f106e 0x464a4dcc15d1371 0x26f61ba817d1de6 0x17841ed8ef30931) (w 0xbac0958f7f0662 0x26f40558ba11226 0x26e40af85931e5a 0x2ae43f833d01d6)) (q (w 0x35fc845812b1425 0x2ac41b415f85c6 0x57e19e815e8157 0xcc407783b5029d) (w 0x21fe175854b0256 0xcf41ed89a116c9 0x26e61fd8aea9227 0x44824dec3fb1899)))))) (q (q (q (q (q (w 0x25be1ef896f07c6 0x1aa441a89b91079 0x89c12f805b00e2 0x1d8a17fc1bf05fe) (w 0x20fc35b89b9a0a2 0x2aa417f81d503e6 0x210419e83e90722 0x25ec4898c5685ff)) (q (w 0x244e5d0833d025a 0x1d7217fc2ff1089 0x207471e82ff21d6 0x2e840a6896f1746) (w 0x45c43f8913001a 0x54c055855102be 0x3ac19e8747158a 0x2bac876843e85ff))) (q (q (w 0x1c4012883516c2 0xbec0d3822700b6 0x20fa4bdc81d1082 0x19a441a883d137a) (w 0x19fc4bd86730cde 0xcbc7c28f8705aa 0xbfc1ed8b6503d6 0x20bc5d190271c7a)) (q (w 0x345d0814d12de 0x57c08b887f1226 0x2b140a980ab0aa2 0x20e4075833d0e8e) (w 0x2aa08bc0ab000a 0x165c46f415f9156 0x33c400642ff8bc2 0x110c67f8f7f07b7)))) (q (q (q (w 0x21fe2f085970a1a 0x237e41e90a5105d 0x2ac8138913905a 0x244a4b7c11723be) (w 0x1262489c11723be 0x5b44ec84bb1292 0x371c0ce891301e2 0x57c075896f06f6)) (q (w 0x1a9c07584989227 0x9c048496f9b8e 0x164469a816902ce 0x17843078515099e) (w 0x1aa438e873d12de 0x371c0ce87590d4e 0x2460af80eb06f6 0x10fc32f832b21e1))) (q (q (w 0x1d6433f871d0b22 0x197a4b7c75d22ce 0x10fa4bdc61b231e 0x25ec33d91490cfe) (w 0x133c4b7836906f2 0x252430784e509a6 0x45c48983571c7a 0x10fa4a4c15f0bc2)) (q (w 0x133c2c4871d18da 0x178427286070a26 0x2d4c5b08ab6887f 0x25d24b7c8451082) (w 0x20fc4b7869b11f6 0x10fe0cf843f105a 0x20744208b611281 0x45c447dc82d106a))))) (q (q (q (q (w 0x38f44a4819f087e 0x45c489835702be 0x2edc0d38862887f 0x409c24c86a705fa) (w 0xd5c04880eb087e 0x20bc05581171226 0x24608b891306ae 0xd5e2cb85e11a79)) (q (w 0x20b4813881911bd 0x45c570819d0a5e 0x57c04885970156 0x45e49184988157) (w 0x57c04885970156 0x1c8432f409181d6 0x177407040ab8b12 0x57e1d7892481d7))) (q (q (w 0x45e2cb80eb022d 0x20b44178c8b1079 0x67404890271062 0xf8c0e98227106e) (w 0x103c1bc83e106ea 0x11c02984811de6 0x165c57085191bd6 0x2e14417443f8896)) (q (w 0x24441b90271062 0x2f2c4c38ae1033a 0x10fc22585971bd6 0x4ba08bc117001a) (w 0x1d9a08bc117000e 0x160422d443f8d7a 0x1b5c227865688b7 0x1a243408f688a5f)))) (q (q (q (w 0x218e3b786e29033 0xd3246fc5e31775 0x1592489cedb00ae 0x2c5c53349498e4a) (w 0x16e4248496f839a 0xa5414b8c1e938b 0x273e0878988852b 0x152c175812b01dd)) (q (w 0x27561cd8e3881df 0x25024ecc0051145 0x201c34c49418a02 0xba466c46998f76) (w 0x28ae6c083ef143b 0x1d3c51ac72d1da5 0x28d252ec5cd1812 0x2b041f54a358e5e))) (q (q (w 0x37c0984a85833a 0x2ade29e88ee951f 0x69c38887350c79 0x2302562c2fd05ee) (w 0x369a460c005003a 0x179c24c4ae78e26 0x8e2577c5e915d7 0x10f45d887d7016e)) (q (w 0x30fc123820e816f 0xb7411c4b178356 0x1b1c61c88090646 0x3f9205bc005016e) (w 0xc9418f803b01b6 0x77477b905f1f82 0x2d0e34d8d769647 0x2525adc53d0ae1)))))))) (q (q (q (q (q (q (q (w 0x1bbc5c74095894a 0x12ac7c54b6f8d02 0x2dfe2f189d696f7 0x21c25cbc39d1e75) (w 0x10ac2344ba3854e 0x64c69d4bc59a3e 0x2f76353863a8327 0xaba585c7391615)) (q (w 0x3dc83547c18f82 0x78c219864c97c3 0x309629d8558982f 0x1642619c4590b7d) (w 0x133c22c4c4388b2 0x31465248558988b 0xab262dc4290aed 0x4bc2c84c199832))) (q (q (w 0x31ee1d38c8c98db 0x32461fa868711fd 0x10f2649c6b717cd 0x345c323443d993a) (w 0x16e46774c9d8c92 0x32ee2e28a40994b 0x3efa666c5e31501 0x17746194ce1875e)) (q (w 0x29245514c33892e 0x173c6484ce98ba6 0x1f8c3ec8c9c9923 0x286c0d98ee6993b) (w 0x345e17187269a17 0x19f2590c24d1641 0x347e32f865703e6 0x3772694c5e11bb9)))) (q (q (q (w 0x1c3c2ba4d3b8bba 0x1c9c2d984989a7b 0x38626b1c61b089e 0xce460886390cc2) (w 0x2ccc20f81cd08c6 0x35fe30d8e5505c6 0x294e1818a530c75 0x36ce73b85471505)) (q (w 0x89a6e5c73f2365 0x120a6e6c33b03e2 0x3af44ef4dcf8a3a 0x37be7e8883293bf) (w 0x3f1a6fbced30e99 0x1c3c5104df98a56 0x29ac0298afe9c0f 0x3512705c2e30672))) (q (q (w 0x29c45cf4e118ba6 0x38ae1528ff294e3 0x38b627885c90c01 0x45b22e5c44f0b95) (w 0x13540614e3d8062 0x1a7431a44d5819a 0xade15b8ac09c8f 0x284a724c71115c9)) (q (w 0x13742c749ff93fe 0x113c55a4e6789b2 0x39b60c38600956b 0x33d2737c24707a9) (w 0x1a42414cf58a8e 0x1a243a84e7b889a 0x5941c3816c9d37 0x1f1627487c4870f))))) (q (q (q (q (w 0x2062ad83f30101 0x41c2755c5dd1c75 0x4242b24eb18892 0xdd470c4ebd8a8e) (w 0x3b3e12282fc9d9b 0x3b4601680e30019 0x434a76cc1891bad 0x12540454ef58d4a)) (q (w 0x3c062528f8a8117 0x1dca144c2890149 0x1af48634ab19562 0x2b660ea8ad89e1b) (w 0x32765ef8d211939 0x1592690c0070225 0x66c3094f17a3b6 0x184c2ee90e89e37))) (q (q (w 0x109c49c4f378c1a 0x3cde2c98f369e73 0x3cee38082b90dc9 0x30fa7a1cd510e05) (w 0x1a163428b45048a 0xfa27a6c4551b39 0xfb27abc773223a 0xb743054f799582)) (q (w 0x287650e83e89f07 0x1c2a703ce070e95 0xa7c37c4f3b9e76 0x2b7415b8afc9f0b) (w 0x2b7659180b6856f 0x44ca57ec51b1a9d 0x1c9a591c2b916ca 0x37c071858b0b5a)))) (q (q (q (w 0x353e34e84ac81c7 0x386e6958e1b08b1 0x115a144c4e10511 0x25927c3cedb1226) (w 0x245c4834f8b875e 0x3e465e180c2920f 0x241e26984cf120d 0x2e3a7cac39d0ec5)) (q (w 0x185c5ff4fa38f9a 0x30e661c8d1c97ff 0x186c33182830cb5 0x1b7e36f86e30892) (w 0xd4268ec5e319f1 0x2f5c64e435185ba 0x3ea676e8ce2993b 0x275a7b9c2cf1ee5))) (q (q (w 0x156a7e3c6d10bd2 0x6ee0dd83fd002e 0x1d922e5c6610b95 0x131c23446c58d8a) (w 0x3f5627387611f9f 0x11a4237803b0881 0x3f9627385f89fc3 0x3e7630d86651f39)) (q (w 0xcca7f4c4550b19 0x10da7f9c2eb0256 0x15a27fcc06b088e 0x40162098547020e) (w 0x34824fdc10d13f5 0x3f5c2da4d218016 0x178424c4fd78ac6 0x303c1e950098bba)))))) (q (q (q (q (q (w 0x1cfc67b5017a07e 0x407e20f8c6aa037 0x1dd473f828713ad 0xa1c3714e7f8e72) (w 0x10546178c80a053 0xac25c8420a06b 0x1a044fa8da68057 0x1c7c19744b987f6)) (q (w 0x30e440c49f58ef2 0x3cc3a787510e1a 0x21b2821c2d7170a 0x93c13c486d8982) (w 0x4116113827986a6 0x162458e854b025d 0x14fc772504b8bc6 0x1c448aa4ee58a7a))) (q (q (w 0x2504420504d9436 0xa343845055905a 0x754267905b8426 0x244c1a686cb08ae) (w 0x3ff2835c6611db6 0xfcc256907d8cfe 0x7547ef508588d6 0x35da845c427107a)) (q (w 0x422c10881a720fa 0x20c2845c83d0cc2 0x422c842508d91f2 0x4154111906b108a) (w 0x210c416881d107a 0x20d42c98839003a 0x135c66a50558b32 0xe543c244d788ae)))) (q (q (q (w 0x11343c84cd5873e 0x151c0848568a0d7 0x41ac887800d0826 0x2ef463350858c36) (w 0x21d4153898b1196 0x430447288ad01e2 0x96c34f8bdb0622 0x18e431b83f30cfe)) (q (w 0x2314171861b0392 0x2732472c663210a 0x40a432c498b8a9a 0x3b418683271346) (w 0xcac3c549cd85c6 0x39425dec2e3061a 0x239630d81c911ca 0x2b5c728c287066d))) (q (q (w 0x2d8c4e64ad783f2 0x13641a9849908ae 0xb8c30d865b066e 0x151c38e823d0016) (w 0x153407480e50a96 0xd4c193830c939b 0x457c358508585c6 0x18dc25b84212117)) (q (w 0x23cc1b683030c72 0x8f4004861b01da 0x3a42a585470e3a 0x273432c40ed8a9a) (w 0x186c07280ed210a 0x12645b1845681db 0xcdc26c8ad10256 0x1d0c005865b0cb2))))) (q (q (q (q (w 0x3b43938a1906ba 0x8f411f861b05c6 0x18dc25b908a8a9b 0x23cc1838e8f0c72) (w 0x15345de810901be 0x1cf41ac874306ba 0x8f407687271506 0x1d32076c2e30c36)) (q (w 0x39447287270e52 0x19fc12d83110212 0x9040e48ea30c6e 0x24171861b03f2) (w 0x1a7c814454d81da 0x904183876b0c6e 0x2b5c19b83330e4e 0x3b417180df01ca))) (q (q (w 0x153432c865b09b2 0x96c18848e58c36 0x44fa4e6c1c90c6e 0x15dc46649eb93d6) (w 0x399446548cd92b2 0x27ac78488cd118a 0x4ac07484570e4e 0x9048a98ad70236)) (q (w 0x136435a88e5139a 0x153432d8659084e 0xb8c30d800b01da 0x1536002883681db) (w 0x2d4441948cd9072 0x3a3c835800c91cb 0x7244e68639005e 0x27ae07682e30c36)))) (q (q (q (w 0x15148558e470931 0x15419b835d0e4e 0x904171865508ae 0x233430d8ca71ade) (w 0x7340064b638d9a 0x32723c1fd177b 0x7f47238e6594ce 0x3b45b1865b1c8f)) (q (w 0x39925b1c8cd0c36 0x1962732c00d039a 0x2334076861b1c8e 0x27342b086389c8f) (w 0x1dac4d187270392 0x15456b833715a2 0x186c73281fd0cb6 0x391c46680ed05c6))) (q (q (w 0x41ac887800c8ac3 0x186c723856116c6 0x3b4732456181da 0x11543c849cd8c36) (w 0xdb436686b08f23 0x107418886370932 0x186c006802f18ea 0x1b345de86388d9b)) (q (w 0x7e44f582411452 0x3b4171865b0cae 0x186c2b08791139a 0x1f6c3a986b08d9b) (w 0x1524120872703f2 0x107418884991452 0x73431c86371d1e 0x3b417189eb001a))))))) (q (q (q (q (q (w 0x112430d8791139a 0x3b62b086cd089e 0x1aac35389a30e89 0x3ba2b0c49506ba) (w 0x198442046cd860e 0x1524503475381da 0x126420e8bdc939b 0xa9c6f749eb839a)) (q (w 0x20b4503c833108a 0x2b5e290914c95a3 0x152c19c8eff15a1 0x27344f5800d1fe6) (w 0x194c33282e30c36 0x1d4c227845501da 0x1404111846c95a3 0x42ea5b1c835105a))) (q (q (w 0x2f761718ff31b36 0x2072019c10b0065 0x19943318b6396c6 0x410263ac0ed084e) (w 0x50c3a289a30392 0x4143c583370e4e 0xb8c30d812b0a96 0x22946b888ae820b)) (q (w 0x39740c083cf115a 0xe444d181511236 0xa2a0a1c089092a 0x50c48d80bd0182) (w 0xc441be8a4706d6 0x73420e810b0066 0x31d40448105001a 0x193c1718bdd0672)))) (q (q (q (w 0x125422a80ed0ca6 0x19fc3a688428067 0x1074394863b017b 0x16140068727039a) (w 0xb8c30d83370256 0x2b4422a80ed0ca6 0x848a288fa8183 0x4145598310820b)) (q (w 0x342c18609034a 0x1584393854b0af6 0x18bc70086ab0966 0x199433182e30c36) (w 0xcc22a80ed0cc2 0x416060875315a2 0x50e0e6841d0c75 0xa340c083d31065))) (q (q (w 0x1684182825f0c1e 0xca40a78d0101de 0x11c47f989a30722 0x1db40e4863b0056) (w 0x1c9c1ae87451346 0x4140a1800d0a96 0x194c33182e30c36 0xcc24a845501da)) (q (w 0xce060875315a2 0x724355808d04bd 0x18cc7f990bb148a 0xb8c19c83b91552) (w 0x3b432980c10066 0xbc70c863a8067 0x42ec0e68b331756 0x1984171861b1fe6))))) (w 0x46c0ed0ca6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(9,30240126607365),(14,16980287575),(21,116561655931021),(25,4685803659969113719218627136626773),(30,139103724535895),(60,109962438246537),(61,1080987069898621072),(62,3984712917444804714513),(63,32644391690834856225513489),(64,76473450452639872719429652),(69,7563885732482891530373),(70,5111739217637306984254663818666165),(72,139103321989303),(73,572019281861525540),(74,51132458672198),(75,495439944778039313),(76,2951807851952473432101),(84,35737148137504),(85,71939609662750368669941926),(86,33247747683392912806502438),(88,76775645027646455489609894),(89,391858250309730311),(90,382836208453361669),(91,772461571086615318675224158595885870416136884858881622020),(92,9224241334949502181530),(93,549471593487933463),(94,16913375354),(106,17115575176317557277088818839498670084),(110,132505782591689),(112,1139534415682822360),(113,68312389455026564260602003),(117,1139534415481471191),(118,1044962122512392373),(119,968374535534575763),(139,626465669888761023325329875090),(140,139653010940118),(144,8302034751047320445073),(153,14362787991),(154,116558702747783),(156,571987392802971689),(157,549473243359494173),(159,68726725247027),(160,1085494517682479280),(162,1126021967331434643),(164,2072790),(165,9408965501208470495415),(170,252570296601175567708568535080),(171,59926940893229),(173,9408924955616275120230),(174,16979255380),(175,69822679785494),(187,1139543212245393565),(188,5111761501465224958596606862622853),(189,98967322140813),(190,9335137974922383892649),(191,1148557008100139191),(201,572010483352526877),(202,53330676359185),(203,77078356079876674463203382),(219,77077876437505318000713878),(221,722987209224468274106188791845),(242,17531416839961858464342022),(243,1085491220154278048),(269,126455716831369),(271,139102516584605),(273,109960826789897),(284,216057927548972),(293,4169369527510876299296),(297,1085469776657350801),(307,12818325552),(310,8449626716386238996644),(312,30239925592079),(316,12819341489),(322,572019279445549097),(324,16040190086),(330,222853690697250034379781447727),(334,97315973308454),(336,69822255308813961362661463),(337,1044961022799651021),(344,31133049948873632766033936),(347,7121271975399375741073),(349,572019281995685929),(368,69827176177711),(375,837771247731761301),(383,1013428127752904905),(384,1040435979809628329),(396,130299040931876),(397,1148555360108077246),(419,1148557008570015937),(420,1783478783651872797),(422,1148550411634647206),(423,1148555358832697527),(424,549473243359535130),(427,1013428127551529120),(431,100067639189659),(432,140202632241307),(435,9408852893623251181725),(439,9335137994715203707037),(450,1031441426750709781),(451,623979814880775734392358338700),(452,1135012671898681500),(455,123709957996577),(473,391853304319385607),(482,240188478467435059386320781341),(484,3099179117818564100100),(485,495452588557656105),(488,4612194980717128228937),(493,70125667467947571359662214),(513,292763115857379348),(515,35737819283485),(529,8412688192243150454984),(539,69218862422772157221511304),(541,554003234219024457),(542,27204004132632391682940934),(543,69826572312638),(553,9408852905719624179910),(557,8486479664990051819654),(560,139100301344855),(561,8707894651364685815941),(568,954878033323925636),(569,7859258841836291661972),(572,72544293960492768682025108),(573,1139527816062607517),(582,8375677594009993519254),(584,224306412503116),(590,8449622212786611626148),(591,68010047270111171421732997),(593,9408970004807829496006),(596,1148557008704356527),(598,1085497268072390852),(599,4888516330822665503396764843049092),(604,4612194980716322824212),(612,47832917008403),(613,4685968438515362029638),(616,77077323003650213278130359),(618,7637744768020833730696),(619,77078245336349749439611014),(623,10470023233),(634,4612140924325849178129),(642,307038147283241843596432998420),(644,6815166954715201037145109479039009),(645,33853465129440271045066768),(651,8449568153646822473861),(663,9408884439714182652111),(664,55531042119757),(665,9408879915221015519407),(667,8523355139278918459429),(678,1736791),(691,8449581680390569533588),(695,34155475169369098644021280),(717,68727664812117),(723,4787215711311954991283090314657960),(724,88859811120687052333850660),(728,328789163828887559),(735,1013431976379195590),(741,1085494519158989007),(744,508966136890007593),(748,508963388110798895),(749,37480131907821365579317276),(757,123160269340877),(758,68726255394893),(760,68725181653069),(765,418870503634346005),(770,50583239565332),(773,17531453724441157293981700),(780,69277554573364),(784,37782953708079925550268453),(788,454917443333464069),(789,3320765255824458457120),(833,70126220505415532142714902),(834,572019281996062765),(837,980486898678163469707078221865),(841,10773389486384832880644),(844,37480722248663321169739820),(854,1139523418150256797),(855,959382182504603684),(866,13503588686185794158670),(868,38085258954455229361668140),(870,64986588923851839359893651),(879,76775645059170552631640265),(890,106115288703030),(922,15905824890),(923,906210194089666827543739220009),(932,68726725320772),(937,1040457420286369904),(957,213856219611140),(958,53332018462749),(959,30240126771219),(960,218254266122244),(961,869298094524981415),(962,213858904293420),(963,222652312633348),(964,224851335888900),(967,1130534363857469606),(968,8560329705974398378119),(969,1148550411499913318),(970,563003834994483255),(972,3252501),(973,3350805),(974,77077507372001861825790112),(975,1022421581367271590),(976,14315123785353289572356),(977,3252517),(978,1819489987813892140),(979,3350821),(980,69827377356839),(982,3252519),(984,508960089374457885),(985,213861052039244),(986,216060075294796),(987,217707194990636),(988,222105241501740),(989,224854020571180),(992,119687788433222472697184272),(993,309513120224685469469543284740),(994,307043285439372167850207289372),(995,37782916765043935490195500),(996,8523251547150365327510),(998,3252549),(999,8892235968219517862033),(1000,3318085),(1002,3763586205431351590988),(1004,3252551),(1005,8892375605650314879142),(1007,222657145061452),(1008,224307217989731),(1009,217709342736460),(1010,9408924967160810750004),(1011,9408924967152153706548),(1012,3318097),(1013,37936372719621),(1015,7342659925882862485639),(1016,3689691127350883926025),(1017,27203708975712865108738092),(1018,68726725189661),(1019,4685981958110337048617),(1021,9408978994412817670304),(1022,1062977070777532515),(1023,12818325536),(1024,47833118335029),(1029,5838921747),(1030,486444289657053225),(1033,55529901039657),(1034,140202833862860),(1035,959377234770149510),(1036,309519165997378108338374590470),(1037,1955562061586669551620),(1039,85771571437601),(1042,1008892084880941089),(1044,1139543212244852801),(1060,218258897182724),(1062,13429734148748914237484),(1072,4624916812542544200404156116344980),(1073,8855513638300898812078),(1074,508966138030661649),(1078,56630687965263),(1079,8523251547150365376647),(1080,563012083211083824),(1081,819740900598399009),(1084,981901830581199045),(1085,8560262142083443753095),(1086,9335137996365947740328),(1087,8560302678328783478967),(1088,14160683063),(1089,30528476340586927521865734),(1090,9408884439712303341743),(1091,508963389520404559),(1092,71939646596776408078729384),(1100,27203708975713964821717033),(1109,1753173),(1120,139103254085719),(1126,1753300),(1128,436891499951816733),(1132,131947905490976),(1135,1148557008301646014),(1138,12885942397),(1141,4362526752),(1142,4362526749),(1143,56630687973449),(1144,46733808017437),(1145,855785096552554646),(1146,6936804533563372576901),(1147,8523849790),(1148,8523849783),(1149,1080989818073448592),(1150,6383316631413488566420),(1151,563009333223923780),(1152,140200686117036),(1153,8523505726),(1154,626455695328330927007969018006),(1155,9408839395470833492175),(1156,463909248217432086),(1157,56630687899670),(1158,72544257071514820376068260),(1159,1071984270166614182),(1160,572024230469492798),(1161,1148550411634647175),(1162,1955562061588078952454),(1163,140203706269907),(1164,463918595274448951),(1165,8043501078399339872396),(1166,67624126308374),(1167,8523276310),(1168,5838888982),(1169,1013428677844263113),(1170,34088551882774),(1171,47832917008437),(1172,17114833132),(1173,490934695480574020),(1174,8523849820),(1175,1013428127551529110),(1176,7969952822025367224453),(1177,7969952822025367494789),(1178,139104395731117),(1179,33854018585810625662386222),(1180,60480052568134),(1181,17114833084),(1182,140204713058533),(1183,1144000075715584033),(1184,72543998542330374161506321),(1185,140204712665269),(1186,572024780225306694),(1187,106111328813108),(1188,118761551454356),(1189,563000537063768090),(1190,1040432131384615062),(1191,101709120978984),(1192,572019282331312175),(1193,8338387735762541396008),(1194,8560329705974398525606),(1195,8523368657784919367830),(1196,8523849838),(1197,30240126828564),(1198,10847149433936490709032),(1199,25389471592473590640033798),(1200,101716972797992),(1201,972894631594926281),(1202,69827377872958),(1203,140204713017532),(1204,9408852905719019782279),(1205,69827176177719),(1206,9334908288592877338778),(1207,70126147105802138955186309),(1208,972894631259349140),(1209,105015239254048),(1210,139104396026044),(1211,16845365310),(1212,3320765255823988736044),(1213,71939609694265668510605484),(1214,846777897163399315),(1215,959370087072440467),(1216,8892199942722308997289),(1217,968384434159108228),(1218,77076068480927015890034836),(1219,139104999710901),(1220,123709488275604),(1221,1017933924859789459),(1222,1026935627428962436),(1223,139104999612573),(1224,1148541613930717359),(1225,574473094970082794893887996036),(1226,105015844151461),(1227,139104395829436),(1228,7969952819276588228755),(1229,100617327526020),(1230,8781695141206178586793),(1231,9334881264245931221140),(1232,7010591510958125162646),(1233,140200551833772),(1234,125352715100269),(1235,138544975421525),(1236,56631627382820),(1237,8523571262),(1238,9335137999664684245200),(1239,950360688727212182),(1240,1139534415481462938),(1241,46733808001044),(1242,69826572509246),(1243,572019281996062790),(1244,572017632728301606),(1245,8523538487),(1246,486445391383535689),(1247,68727664812061),(1248,68727060865116),(1249,53198639728292136364343429),(1250,15053106167432971141196),(1251,1148548761763078334),(1252,571992890495352870),(1253,8560320698775009566884),(1254,1139534965237276850),(1255,1013428127954018461),(1256,108307264643142),(1257,69823350833181),(1258,6510092343),(1259,140204713033950),(1260,117660629770304),(1261,3320765255821304053764),(1262,250081419315593285390900969476),(1263,76171182117838041390915780),(1264,139100905971886),(1265,68725986951245),(1266,3691421732),(1267,178676679950412),(1268,563012083076866084),(1269,76473007717344430653874309),(1270,9335097462319832735908),(1271,34088551882790),(1272,62871706505693199774892168),(1273,139100905914525),(1274,77077802650515278864507046),(1275,486444291267928132),(1276,1126024165750956215),(1277,117108525670534),(1278,454892702644117542),(1279,7121271975400315388054),(1280,139103590269085),(1281,69827377856604),(1282,571992890495377446),(1283,139650862555177),(1284,69823436013043914066395305),(1285,8523825207),(1286,463926291520200745),(1287,8892344059559383851165),(1288,8412616123095850721344),(1289,7121271975400583823510),(1290,1085498367650955437),(1291,77078319244940828349309135),(1292,140204578291884),(1293,68727664943149),(1294,72844901930781155305906355),(1295,117112150016204),(1296,454914145604223049),(1297,130300517498972),(1298,869298093920936096),(1299,76171219038349435975631020),(1300,1017933926738911410),(1301,4888630225235805235014556894691488),(1302,8412616117598292582454),(1303,563017029805252677),(1304,8892402627798036652237),(1305,846777897297813668),(1306,4612240023311276949550),(1307,4169401049959085973511),(1308,8449437548707872874653),(1309,68725651185684),(1310,508960089106333764),(1311,495452588020785190),(1312,563009333223923732),(1313,4612194984565687418948),(1314,106115557138606),(1315,103915996954781),(1316,8389361747),(1317,68725651447876),(1318,8560320698774472466596),(1319,382843355278901268),(1320,828761849185280148),(1321,5091451855366102777275151107399836),(1322,1139538264443338925),(1323,108307600261140),(1324,140204712976448),(1325,8560329682331609587799),(1326,37783101318063511000432669),(1327,140204713033918),(1328,69823804943402543954854023),(1329,38387896282777700021051436),(1330,30240126844950),(1331,8560320698775009263749),(1332,47833453846550),(1333,1148524020133961878),(1334,563017031214735452),(1335,62870636653085369849487502),(1336,563005484932964393),(1337,1031443076219117701),(1338,959382182504603698),(1339,1126024165952250003),(1340,8523260544995784310824),(1341,46732801359901),(1342,35737819324454),(1343,6510313501),(1344,1013431976379195542),(1345,124258908332187),(1346,8301904132363334828189),(1347,67625804243023),(1348,118761551200325),(1349,70125667467947571225600133),(1350,972895731307806868),(1351,117657878831238),(1352,68727664713757),(1353,8523726895),(1354,17114833069),(1355,1085498367650930864),(1356,13825794191),(1357,60480052420678),(1358,7121298997548305088657),(1359,9408708775686396182673),(1360,69827176570983),(1361,562996688168656916),(1362,4665518777507808689520197888180360),(1363,139650863194285),(1364,106115691372716),(1365,14362534021),(1366,6936754982421794029713),(1367,77077544414117043620905126),(1368,5172633491493489124119296555090064),(1370,8523409190731657134287),(1371,56630956449865),(1372,1040455223679312073),(1373,972895730300788883),(1374,972895730301067411),(1375,9408965501208202059959),(1376,106115557081245),(1377,1031448570488528965),(1378,8560320682276428357652),(1379,60480052568102),(1380,69827377668125),(1381,5172640919135089904472349430153372),(1382,8301904129064263073949),(1383,896317493198864519),(1384,76473081517829874637004981),(1385,38387490413869084560539692),(1386,55617339782629798798090313),(1387,68009641311112967805321352),(1388,752170964343382117),(1389,9408924951217289207968),(1390,6328005190341552690588798599800251839134675065161369608568836),(1391,67627347927110),(1392,1013428677173125280),(1393,1013430327178879136),(1394,68727664943205),(1395,454917993894846484),(1396,563012082606833700),(1397,1148540514956067020),(1398,508946894631018513),(1399,140202699579596),(1400,8892199941622528925856),(1401,8523251547150365376687),(1402,463926292795432998),(1403,131398552535110),(1404,56630687752199),(1405,131406270963909),(1406,8892375604549394178224),(1407,9408708773487305965734),(1408,3099219652963989602310),(1409,846777897163235461),(1410,56630687899686),(1411,140204578554060),(1412,105014636109975),(1413,1148557009375502524),(1414,463918595878494230),(1415,1044962122310688903),(1416,69827377897575),(1417,9408911461310067622054),(1418,1022420481855627428),(1419,463926289976598566),(1420,1148555356685082799),(1421,8892402626148500578480),(1422,9408852906269715513494),(1423,1085494519158849702),(1424,1031448572636569773),(1425,1139543212245393585),(1426,1085473625350774944),(1427,508966136420106257),(1428,8523224525002509566087),(1429,869299744128032949),(1430,8892199939423304261792),(1431,495452589698654246),(1432,76773873924016205959708820),(1433,8449437547608159715461),(1434,1076461478293684399),(1435,2515296119950599907164331102814244),(1436,828762948898250902),(1437,76473819184913246393303190),(1438,70126220906302428157116551),(1439,12818833533),(1440,9408852906269715611798),(1441,1139543212379906212),(1442,572019282331623472),(1443,1148555358832672879),(1444,828762948696850495),(1445,6936718953624775065733),(1446,56631627399206),(1447,1139514068341473389),(1448,8523849793),(1449,131951059410985),(1450,8389402653),(1451,99515802632220),(1452,1148550412104114353),(1453,6107619398),(1454,72846304040972138493051015),(1455,6494006103054195196039),(1456,131954818285649),(1457,900812294115434566),(1458,139101174472878),(1459,382846105198592005),(1460,1135011022027219100),(1461,1139548160786202828),(1462,140203706007731),(1463,6571810230749138735093132105924657),(1464,70126147164342885991891080),(1465,1148550411030347948),(1466,30226466255621554296102916),(1467,309519165997544756919897989124),(1468,1130533264211607716),(1469,32946770778245046251143196),(1470,125355601207437),(1471,1148557009174143191),(1472,69824827285557),(1473,77078282130749907755303060),(1474,3691421716),(1475,9408668240540568223894),(1476,8523358240),(1477,2068966728402263082455494190874630),(1478,9408979010356273127603),(1479,97926681115946059326627910),(1480,1148556999710474273),(1481,508942496181780497),(1482,6789217068525546537093),(1483,572017630178107414),(1484,1085491220154351823),(1485,1148550411231887567),(1486,626473226597632967273470402770),(1487,55528894382121),(1488,1139516820879122592),(1489,4612194985665198825513),(1490,60480052453449),(1491,563012082606710825),(1492,9261305965378909757502),(1493,846777897163571333),(1494,14315051745353585434628),(1495,563009333827960868),(1496,3136320334185749331972),(1497,508960089106317320),(1498,508960090381459488),(1499,46733808017428),(1500,31131979875570177766735876),(1501,140204712902846),(1502,1031423831544316038),(1503,9335079425378516115624),(1504,91820294275113),(1505,106115355779217),(1506,463924642991120452),(1507,1837530776884428881),(1508,99516339626118),(1509,1130522268155822230),(1510,495452590638030889),(1511,53332421115933),(1512,62126769381408),(1513,37480722248671019093557292),(1514,9408924972108949561510),(1515,53332421550112),(1516,53332421550148),(1517,869298094457921700),(1519,508960089911697440),(1520,1787975784867209222),(1521,139104395731118),(1522,463924642386993193),(1523,8523726903),(1524,65289669037080275546341511),(1525,972894631594729629),(1526,9408812373322977894601),(1527,972894631594729605),(1528,22542538678277),(1529,69822679752751),(1530,391843407506776071),(1531,62871559003799854209179781),(1532,869299193969549462),(1533,1040443),(1534,572019282331623504),(1535,563012082741321796),(1536,69827377897573),(1537,564565040962561218607280554141),(1538,118211795820692),(1539,391858251249393671),(1540,8389361723),(1541,508963389318750249),(1542,69827176046639),(1543,8523227183),(1544,7084396500551491420308),(1545,37480832969667857997201452),(1546,463926293466570784),(1547,495452588758982663),(1548,19344953156848290564997136),(1549,33852284393686771224117264),(1550,1148524020670898357),(1551,33853243727977340482420752),(1552,1040453574143418569),(1553,1148524019999645856),(1554,50583239294995),(1555,869298094457921684),(1556,999917329072070806),(1557,9408924967160811806901),(1558,968374535333134468),(1559,118209782145156),(1560,247725470584791078),(1561,69521536649080877033783430),(1562,68726255427661),(1563,572019280922140745),(1564,463924641380319239),(1565,56631627227183),(1566,9408974517205159870566),(1567,59380540940324),(1568,9334881264245931360420),(1569,569519521387309359252768997510),(1570,1035942826683719814),(1571,1085493419445690537),(1572,105007051849766),(1573,9408924972660920287408),(1574,59380540940356),(1575,360328107061862407),(1576,68725651447828),(1577,1139516820879220900),(1578,55531578957860),(1579,16980082867),(1580,26391030702085),(1581,47834058006550),(1582,33853944789819433645621292),(1583,37480832969660160073408558),(1584,8523358267),(1585,454917444139106381),(1586,1148550411634589886),(1587,8781695141208057897161),(1588,56631627014151),(1589,118211795779732),(1590,67103316034428399917351046),(1591,572024229395554336),(1592,68727664844845),(1593,436892599463755784),(1595,4362559520),(1596,68726255132717),(1597,69826370822199),(1598,29140078370836),(1599,68725651152941),(1600,1040449725718405270),(1601,117110136283270),(1602,968391031027835037),(1603,1085491220153868433),(1604,9408924972109151125670),(1605,454893802491289620),(1606,69826370846779),(1607,1148557009375469775),(1608,563012081533165641),(1609,69826572509239),(1610,7564052382712339865754),(1611,68725986557981),(1612,33853944789827131569438764),(1613,33854018585804027250196524),(1614,2292184663154737395378114083225632),(1615,5172633490890096238072543470485671),(1616,68725986992160),(1617,8389361755),(1618,68726725288027),(1619,8892375605650314944687),(1620,515045322516465967765447049350),(1621,77077913371529712034717846),(1622,67708037221178443036164246),(1623,1148548762098712766),(1624,7969961829224622252167),(1625,1148555358832615596),(1626,38386715538020300755419180),(1627,68725584339012),(1628,1764713253186938012756388855562244),(1629,563009333559468052),(1630,1148550411030372524),(1631,959372835784401053),(1632,14905473675745324285998),(1633,563017030409265229),(1634,463926292258414633),(1635,9408924972109419585729),(1636,70126220906306276918108296),(1637,72846304000439192561197192),(1638,1148541614467752086),(1639,65289853518002666210902024),(1640,906210194089666827543604756526),(1641,563012082606932016),(1642,213859374194732),(1643,563003284902903825),(1644,132504104681649),(1645,1130504673687797908),(1646,999917328869679127),(1647,9297978721614351212598),(1648,572013781216305193),(1649,981902929958609095),(1650,4624854909797813294788254985568404),(1651,72845455265533976401526924),(1652,68725181227028),(1653,968391031363379333),(1654,70125667467949770584162437),(1655,68726725247067),(1656,8560262142083443769477),(1657,5132046386948807711423298992128176),(1658,972894630655205523),(1659,9408965509455546138830),(1660,9408979020254428250318),(1661,65289669010057028514799751),(1662,7969916788280344584325),(1663,8191327264457543311495),(1665,7564011834922329342097),(1666,1148555360107741359),(1667,140204713058509),(1668,7859141737249454276765),(1669,563012082606710829),(1670,1144046262788169902),(1671,16845348956),(1672,131398552445001),(1673,1067478469435760772),(1674,53331616145440),(1675,1126024165750923445),(1676,277331515718200808123054522372),(1677,463906499438460975),(1678,77078356133924276428005582),(1679,594283158466672309414565298359),(1680,98966516703367),(1681,463926291318824992),(1682,68010120926460533521105029),(1683,77077913394053208803508400),(1684,8302007728900404797575),(1685,1148538315999994054),(1686,77077212210553992518533158),(1687,1076486768202145926),(1688,1076488417469587590),(1689,122608969900183),(1690,119859250946199),(1691,8302016736649146867872),(1692,67626878033993),(1693,8302021240249378291847),(1694,67625804152854),(1695,1035950524204638342),(1696,139105000104165),(1697,9335137974922451017888),(1698,563005484933226569),(1699,68727060865092),(1700,563012082606973001),(1701,1148550411634352305),(1702,454910296508121096),(1703,1085494519158907076),(1704,130298906689604),(1705,62128917127200),(1706,569517707998579934010404946054),(1707,508963389319012425),(1708,9408708775686396280992),(1709,1031441426750709908),(1710,10805321820),(1711,8523301086745326813319),(1712,463918595744276548),(1713,571997517086064444304044474523),(1714,1148550411030290604),(1715,62126769553455),(1716,6510215197),(1717,62128917127197),(1718,77077913403060406514606263),(1719,8892375604550803300525),(1720,69827377766485),(1721,62128917282889),(1722,6510215233),(1723,1085497268072390820),(1724,7859258822041659392134),(1725,972895731307823254),(1726,1026913081265807413),(1727,5111739217637233197269572685824133),(1728,69520245219352135872135336),(1729,140204712665245),(1730,69827176570959),(1731,77078355922233101225754797),(1732,1837521980522930254),(1733,125908511531209),(1734,9408839377876499710124),(1735,454917444139032612),(1736,1031443076219551945),(1737,1031448024021876937),(1738,631422266376491898638158921885),(1739,1035925232349929606),(1740,8892393620598513279152),(1741,8449437547608159789189),(1742,7969961830873688367239),(1743,68725987041312),(1744,8892344075504382976160),(1745,1126026915805282482),(1746,118761551708293),(1747,454910297112125460),(1748,549493036112338997),(1749,7584096273),(1750,100065961238662),(1751,1085491220154343625),(1752,972894630990553221),(1753,8338887690853832376467),(1754,1085494518957596873),(1755,9408884439714182586569),(1756,1148555360108077278),(1757,69823350833169),(1758,69823350775825),(1759,1148548761964372158),(1760,1148550411231813822),(1761,46732935602205),(1762,70126147096801536703266948),(1763,139104060186781),(1764,139104999710877),(1765,1148542164492001458),(1766,55315034761450421757214855),(1767,70125261608051102956265608),(1768,8707908163812835532964),(1769,972895731106570390),(1770,6510313537),(1771,292768063391268881),(1772,69827377504311),(1773,1013431975909269661),(1774,999917878962176135),(1775,53330676531248),(1776,53330676473904),(1777,9335137996365948010660),(1778,9335137999112780685444),(1779,118761551593493),(1780,972894630654156850),(1781,118211795853513),(1782,72846340893922941463986312),(1783,12885942320),(1784,1130525566757953671),(1785,62126769496081),(1786,8302034751047589240992),(1787,37783433377467387991244846),(1788,1085491219751510161),(1789,118761551274131),(1790,1139543212245352635),(1791,8892402629995650343087),(1792,138554573168781),(1793,8449581680389965119635),(1794,1040457421158686884),(1795,4612172462718655832137),(1796,1148541614736162970),(1797,1148524020133961863),(1798,83017289097266),(1799,9335083945472965648590),(1800,563005484463366173),(1801,8781695141207319584934),(1802,571992890495352854),(1803,508967235931873297),(1804,1135039063399170237),(1805,631418941461512557183219908808),(1806,508967236401635369),(1807,62871706577752443885592712),(1808,1139543212245295261),(1809,9335137994714801275044),(1810,9408924972659309617328),(1811,1085491219885859022),(1812,1062977070777794597),(1813,4362412049),(1814,563003284903239712),(1815,1049465172316979241),(1816,67405584369311056089612424),(1817,9408924972659376775344),(1818,569519521424225367597751271558),(1819,58337681405931764137042065),(1820,6510092350),(1821,999919528296767638),(1822,118761551339653),(1823,72846340934460285912645768),(1824,4362469405),(1825,62126769381405),(1826,13503584177088541343783),(1828,68727060865075),(1829,8523358237),(1830,828762948898160788),(1831,30829748465705265861550086),(1832,8818367923833254756502),(1833,846777347407683732),(1834,1031424932129874068),(1835,65289853509024612403519621),(1836,586853704731496090487578239174),(1837,47832447107094),(1838,8301958157414907936913),(1839,2089249138005804045390101610545156),(1840,1144046262788145329),(1841,572024230469533743),(1842,70126147164364877029589126),(1843,1076479072627450006),(1844,9408924972660920205478),(1845,38386715538020300621275180),(1846,53332488618013),(1847,59927746158624),(1848,1040457421293019305),(1849,1842018980395655174),(1850,68725986992196),(1851,959366236768223379),(1852,123709689569481),(1853,70126220870269782511984775),(1854,47832917008406),(1855,17114833118),(1856,6510157841),(1857,8449626711987856973988),(1858,16617114660564635238629881849370001412),(1859,563000534513369133),(1860,131957436235919),(1861,9261134820897629528224),(1862,391858251249369095),(1863,70126147164364328548991125),(1864,972894624278814761),(1865,959367338091946117),(1866,4362584093),(1867,68725986828317),(1868,70124486754712069675851909),(1869,68727060791341),(1870,6510256157),(1871,950360688592978068),(1872,47832447229990),(1874,1031442526463664276),(1875,1148557009375518910),(1876,15089760920264280948740),(1877,1013430327178879126),(1878,1071983720276877513),(1879,490936345016475718),(1880,72846304040972139433107652),(1881,1130525566690705558),(1882,77077802650529023699435670),(1883,631425591254555267487008948396),(1884,495452590436704303),(1885,70124486732196270763475077),(1886,118761551470739),(1887,855786745887121574),(1888,55529028624425),(1889,138003005079700),(1890,69826572197929),(1891,1148557009375207613),(1892,628946386445504106124769886382),(1893,508963389318815791),(1894,8855504620655411175605),(1895,29140346839060),(1896,98417364869254),(1897,37783101318059662709833774),(1898,1148557009173881015),(1899,954875284611965093),(1900,35738288988177),(1901,1148550411634647238),(1902,9335137996365679403184),(1903,1139543210634780829),(1904,140202632265851),(1905,81917307691044),(1906,2292127711867563191954186176897030),(1907,8254824484),(1908,454892702778163205),(1909,1022421581367271574),(1910,463901001746030614),(1911,139102919237789),(1912,1126026365982359730),(1913,139101979844796),(1914,8892375591354986004653),(1915,56628540219439),(1916,495452590436966473),(1917,495452590638293065),(1918,7858979555979244937286),(1920,29017651170518961356316700),(1921,1085491220154327241),(1922,1013428677374386333),(1923,8892344070555641061533),(1924,7859258841836291530886),(1925,1148538315932745878),(1926,2576175538829833489089161882615852),(1927,2535548814156867580247910194921476),(1928,47832447107091),(1929,563017029335531597),(1930,1918587496001439842308),(1931,65289853518020263967645828),(1932,563003284634443793),(1933,1013428677374091409),(1934,486444290931982358),(1935,9408884439712303276198),(1936,563012082741321764),(1937,68725986992208),(1938,9408852905719624155286),(1939,1085491220154261664),(1940,62127776063527),(1941,69826572345423),(1942,123709488275652),(1943,1148541613997940896),(1944,1751948085346484228),(1945,999917878961823879),(1946,999917878961578119),(1947,1085491219684565152),(1948,109408789782629),(1949,628946386445513125418786996417),(1950,120411020501188),(1951,1013429776953213073),(1952,123709689569425),(1953,72846562326892370874613828),(1954,124808865546388),(1955,6510190624),(1956,240187571441019956135555612716),(1957,30829305680793252013326340),(1958,8523368657785120546951),(1959,8523620417),(1960,463924642588180487),(1961,18611017558423014092934938014148599854),(1962,666600918867165236),(1963,5172633491494854255243294378787000),(1964,1071983720276615337),(1965,27203967239144242988359686),(1966,247607655189279776114624053254),(1967,27203967239142594794635270),(1968,572024230469156911),(1969,8892402627796626940069),(1970,2656412220204165152772),(1971,8892402629996791308464),(1972,30225101070441715888963590),(1973,508967237542551600),(1974,463926292661215268),(1975,130298906689572),(1976,6936804533563036868742),(1977,8892199942722308776081),(1978,495452587550883862),(1979,495452587550908438),(1980,7121298993149788815517),(1981,140204712665116),(1982,1148524020670062645),(1983,999917878961954963),(1984,9335137994716411928752),(1985,16624611785777595736539140),(1986,508966136889843753),(1987,77077913371533560258347208),(1988,1067448230181314708),(1989,69827377872951),(1990,631421661064923781390836826246),(1991,1067459227310989472),(1992,58337533705856942135672968),(1993,68725651185700),(1994,572024230267854903),(1995,55528894382125),(1996,846777347407683748),(1997,8560329705974398238855),(1998,1040457422433755271),(1999,1918587497101152796676),(2000,140204712509597),(2001,119989577323913041765015622),(2002,68725181423645),(2003,9408965508355497320620),(2004,5132046386948807724935747141689520),(2005,68725986992193),(2006,7969952820925856006277),(2007,1071983720074371111),(2008,1071984270166999079),(2009,563003285440184340),(2010,963883583378350217),(2011,140204712976606),(2012,1071984270166999175),(2013,30830929165428868883472390),(2014,3800484190580187258921),(2015,463904850171043881),(2016,463901001410486280),(2017,53332488618001),(2018,279805279438555332391464910852),(2019,1148557009375387855),(2020,589329282504707861550000816215),(2021,549493036447842323),(2022,9999671349),(2023,499943544405434436),(2024,8523358256),(2025,5839044663),(2026,4686022487208381456452),(2027,619037123106325548285136380038),(2028,69823149563942),(2029,123709488275589),(2030,62128917127233),(2031,1044962122512515238),(2032,98531217821736868141146180),(2033,31131795439656287464644612),(2034,53332488609865),(2035,3800484189480675614761),(2036,8523368657784918950023),(2037,161082346160172),(2038,17531343052985563626119172),(2039,68726725238869),(2040,572013781887410217),(2041,968375087236694163),(2042,1035941177416278183),(2043,34156250045217882449068076),(2044,69218862422775455957721223),(2045,4612194981816908029993),(2046,8523849836),(2047,30829600855720029130375172),(2048,2576175538225075449395465706487852),(2049,8560329707623531487365),(2050,1031441426146369683),(2051,1035941177416278159),(2052,123710025162956),(2053,563005485268770889),(2054,3959857188),(2055,69827176489039),(2056,14942326625993236824068),(2057,62129655373895),(2058,1819489987478233120),(2059,14905541204447276138528),(2060,454917444138770437),(2061,9408920467961177399502),(2062,69826370871355),(2063,1031442526463230085),(2064,62126769553449),(2065,56630687752233),(2066,8389492795),(2067,98966516178965),(2068,1144046262788145343),(2069,62129655373872),(2070,1842034374364053553),(2071,4612194981816908292169),(2072,62126769553453),(2073,62129789599789),(2074,8523364153085176357047),(2075,454916893846347846),(2076,436895898468458528),(2077,30829748429675369062522886),(2078,563017031214809165),(2079,1819524072808636460),(2081,309519165776192822588979085341),(2082,57733181584613656612864136),(2083,8892402629996791070865),(2084,4362584081),(2085,77077323008161509486805126),(2086,563012079385419817),(2087,454910296507981865),(2088,67627347927078),(2089,69826572509222),(2090,69823768094976232540733540),(2091,309514329703916443748513726508),(2092,5839003703),(2093,72846562326909959033634824),(2094,5838921766),(2095,56631426015279),(2096,463924642588205063),(2097,1139534413736378525),(2098,292768064330965033),(2099,950363987329343654),(2100,53332018634781),(2102,140202632265839),(2103,391858252457369607),(2104,72846304040972138493558980),(2105,648580475258634272),(2106,1139542110183596189),(2107,454889953395015685),(2108,1148557008704381135),(2109,490917101146767368),(2110,15905841277),(2111,69827377619015),(2112,572025877991931983),(2113,8892393616748611764393),(2115,8389353557),(2116,139104999612590),(2118,12214853757),(2120,1139540460714319982),(2121,139104395575453),(2122,77077839584549018143350918),(2123,869299194304921649),(2125,9664208929),(2127,8892375592454497632431),(2128,508966136890007569),(2130,55528894308372),(2131,382835107867820037),(2133,1031444175731146949),(2134,255046176790498861839869681708),(2135,1819484489450373164),(2136,69277554475036),(2138,16980082811),(2139,12214526037),(2140,1783487578738401321),(2141,7342632904285098229892),(2143,9408852902970576699546),(2144,1031427681043259561),(2145,3800470672084522532871),(2146,9408699766837807055016),(2147,37782363340203724858834988),(2148,1837530776884445274),(2149,1076477972109123721),(2150,217707664891948),(2151,1148524020133707828),(2152,1085491219751608480),(2154,8560226109437797523465),(2155,85770296336469),(2156,250091091644622525645818544165),(2158,255033179546521786635035754500),(2159,8523636798),(2160,508967237542346769),(2162,69826572509249),(2163,9408879935013768323241),(2164,132506252427473),(2169,436889300593090577),(2170,60480052314163),(2171,9408979025751919280321),(2173,5839142967),(2174,81920394698793),(2175,569510755752680858218204119208),(2176,77077913376031111900635312),(2177,1080995317645164711),(2178,4706083592785844875715963922743428),(2179,9408979020804318355649),(2180,828762947891224627),(2181,851279296895164548),(2183,8560320698774204096645),(2184,9335137994714801250492),(2185,1148557008704118973),(2186,77077581330138582339649705),(2187,139101174472756),(2188,16040058935),(2189,8560329690577946796087),(2191,85767611670581),(2193,8781695141206782714022),(2194,7121271975400583823526),(2196,7969930299079227113481),(2199,9335138000214372655293),(2200,626470506366942365417737789616),(2203,463918595274367017),(2205,1148557009375125685),(2206,9408979020801432281245),(2208,454917440850173957),(2209,9408979020254427988142),(2211,139105000005837),(2215,7084410015749225414812),(2217,9408884439714383716527),(2218,29140413947945),(2219,1139511872942481555),(2220,1130507972356915350),(2221,139104060465340),(2224,8523726913),(2225,10469515297),(2226,9334881264245931032604),(2227,16980402364),(2228,13355376722),(2229,10847144912193109417993),(2233,1148557007093506231),(2234,9334921797192467095585),(2235,140204712976577),(2237,8560320698775210991749),(2238,9334921800491338039441),(2239,619035913110468662295442718866),(2241,3959857172),(2242,8892199942722308972713),(2243,17046183968),(2244,855786745819873430),(2245,140204712648887),(2246,131945757745184),(2248,10469777441),(2250,727939572700690847966047551493),(2251,7859159740101682143365),(2252,1040457422299799716),(2253,9335083949870810767524),(2254,9408681751339047633046),(2256,9408979020802506023069),(2257,14315123807345938309124),(2258,9224371949235441213587),(2259,855785096552529959),(2260,77077839584557265688633541),(2261,7674732831760427630725),(2262,6107619350),(2263,3099179116718851145732),(2264,1040457421293019176),(2266,56630687899699),(2268,105565935550637),(2270,5839044659),(2276,9408965510005369086171),(2285,810733704968315012),(2286,1013431976244912329),(2288,1139548160047923406),(2289,139104395632814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d8a060c4691069 0x2a9c1c581650336 0xce4194858b0b42 0x219c5e8889e820b) (w 0x13f4304883a8287 0x6040a1846909ca 0x31c47d414382ca 0x93c05280c109ca)) (q (w 0x16040a1838b0476 0x16cc2d68105066e 0xbc39383110e7e 0x15241f9802b004a) (w 0x73424c863b1452 0x198433182e30c36 0x3b432984270cca 0xce43a9844f08aa))) (q (q (w 0x3065688033011a 0x152c6b186cd0c75 0x186c060800d0842 0x1154076866305c6) (w 0x2365688033011a 0x210c5ab85d30e95 0x12642a487270e52 0x19fc3178e190622)) (q (w 0xb8c30d8033011a 0x113c22a80ed0cc2 0xcca019c83715a2 0xb8c19c8acf0262) (w 0x20dc01988aa811b 0x25fc595832e8067 0x2361718339011a 0x194c327861b1f91)))) (q (q (q (w 0x20b2060c2e301da 0xe44082c3cd054e 0x1d4c07686650182 0xc4431885688183) (w 0x99e13383368287 0x23441980c11071 0x23601980ed0ca6 0x358c060c4190ad1)) (q (w 0x407c006812b1cee 0x23422a85431906 0x302019c2e30066 0x1aa43ae408d8a86) (w 0x25ec3a2814f0706 0x23424c84dd0bd2 0x39dc6d985910b66 0x150c39380330256))) (q (q (w 0x40a2046c61b05c6 0x197c19b84dd0ed2 0x30609681fd0b22 0x2321aec111203d) (w 0x3041ae800d0212 0xb8c30d85430e4e 0x23601980ed0cc2 0x3060e4837f0621)) (q (w 0x9044bd81f91ca1 0x53a1aec03305c6 0xd740e4831106fa 0xb8c73b8db30b66) (w 0x53e30d8a770212 0x20b44198e2b1039 0x158659a897a8707 0x309c5288365148a))))) (q (q (q (q (w 0x15ee01982e30672 0x160e1ac85610481 0xcc171897f14a2 0x18c630d8a770212) (w 0x18ce4168a071081 0x15ec019832b155e 0x1984332814f0212 0x186c53b835901da)) (q (w 0x42fc0d246538c62 0x30c20c8d0d09a6 0x93c12c8a53018e 0x151c329823b06fa) (w 0x2403b80e714ee 0x18c4195865f0512 0xe0c00580330c36 0x19940a781090af6))) (q (q (w 0x50c07686630cc2 0x424076854705c6 0x53e3a08aae8287 0x6963a284970dc5) (w 0x197c0d2873f2351 0x294c231800d03fa 0x724188837d04b6 0xb8c30d823b047a)) (q (w 0x50c01980ed0cc2 0x19843328632834b 0x1c9c019814f01da 0xc4212cc61b05c6) (w 0x7f44bd8359177a 0x3b40d282590ca2 0xb8c39381430066 0x42ac2b441a58c36)))) (q (q (q (w 0x3044bd82410db6 0xcc0d2873b0e7a 0x69630d82e30e4e 0x69452885830619) (w 0xcc171861b0e4e 0x34d472e8382834b 0xe2c70c856b0b3e 0x9648cd849884b3)) (q (w 0x151485583030c76 0xc0e4b2884284b3 0x1d6c1c1c8330746 0x964188862f108a) (w 0x1ad436c8b350db6 0x186c4bd835d0482 0x1984332866305c6 0x1c74046803301da))) (q (q (w 0x390c4154259834a 0xc441b5882d1082 0x11942ba436b834e 0x1ad419b8e1d0236) (w 0x754422865f1346 0x210c10a820f16a2 0x20d4420801d054e 0x186c1b58839105a)) (q (w 0x1984332866305c6 0x14d4046803301da 0x6964198259034a 0x6941b5c1c91d05) (w 0x6962bd861b0832 0x45fa1c5c2a70de5 0x1d044d1832f060a 0x7f4171823f0dc6)))))) (q (q (q (q (q (w 0x466c1c188448b07 0x90459a8339060e 0x197c35a8583155e 0x444087800d03fa) (w 0x3b433082e3034a 0x125424981430066 0x69630d841906d6 0x2f6a183c9a32051)) (q (w 0xe0e5548a450392 0x160e36b8dcb0931 0x211400e89591085 0x160c35a808d1072) (w 0x69401981fd0cbe 0x962046c61b05c6 0x15ec18886a906da 0x4440e684631afe))) (q (q (w 0x186c0d2808d001a 0xe0a046c14305c6 0xb8c19c886f166a 0xcc30d81fd0cbe) (w 0x23cc59c83828287 0xdc42b041a58672 0x345d58365148a 0x15ec0a181a501be)) (q (w 0x50e01982e30672 0x1d120d2c12d1651 0x168454185b31e4a 0x152c55e80ef0e4e) (w 0x3be00282e31072 0x14077812b1071 0xcc07686630c36 0x4b445540ef811a)))) (q (q (q (w 0x9661718b33001a 0x23ea231c12d1071 0x2f440c082892356 0x118c00681cd0c76) (w 0x387437984e50cfe 0x964195865f0d6a 0x1401986630c36 0x19943a98661054e)) (q (w 0x1d4212cc0ef01da 0x20ac2e98a4b1586 0xcdc0fc8a471086 0x186c18883cd0722) (w 0xcda231c2a705c6 0x754530865f060e 0x854107800d00b6 0x186c0d381cd0392))) (q (q (w 0xcc076866105c6 0xa9c077825908c6 0x2e1c59840ef8ea6 0x1dca12cc2e314a2) (w 0x268c3a083370ca2 0xc1e07682e306ba 0x3b433280ef1059 0x99a077c08d106e)) (q (w 0x210c6748b5703fa 0x20dc15380f105c6 0xdac29a8a5684cf 0x1b5c3b584990e4e) (w 0x259443b8f0b060e 0x197c19b86b50722 0x33a44238bc903fa 0x21a443a800510d6))))) (q (q (q (q (w 0xcc171861b04ce 0x3b43328753011a 0x2d5a133c0ef01e2 0x20e4421812d19d2) (w 0x99c41b80f1000a 0x50c419808d01de 0x7e41958c4081df 0x1aa44b6824084cf)) (q (w 0xbc194814d0c76 0x2784188830b1792 0x27ac133865f0db6 0x2734096800d039a) (w 0x3bc01982e30c36 0x2332017c08d119a 0xbe046802f0256 0x12641bf8ef306d5))) (q (q (w 0x168439e85e106ba 0x152c55e87270b22 0x23401788cd139a 0x3bc07686630066) (w 0xcda133c61b05c6 0x340fe865f2052 0xbc46689cd13d6 0x3b43308033011a)) (q (w 0x99c30d82e301de 0x22bc1c588e6860f 0x230c1c588a086d7 0xdac3b187310a0a) (w 0x23ec01380c686d7 0xdac0a981150042 0xc4416880f1105a 0x1d5c33f862f0d52)))) (q (q (q (w 0x134c19b89e10722 0x1ad432886db09c2 0x12fc133874705c6 0x164429a871d0bea) (w 0xbc46683070bc2 0x1984046814301de 0x3b433280330cc6 0xd745e4917e804f)) (q (w 0x2eac3548311064e 0x27840068757039a 0x9c32f81f903fa 0x27342f085910e3a) (w 0xcc046802f119a 0x99c30d82e301de 0x7e48444027860e 0x16845e58e670cbe))) (q (q (w 0xbc4668307004e 0x3b43318033011a 0xcda013c61b01de 0x340fe865f0ede) (w 0x23344e685e913d6 0x3bc019808d005e 0x9c133861b05c6 0x27ac08a80c08287)) (q (w 0x237c83c898f1346 0x1ce40a1858f0b42 0x23344e68267004e 0xcc04680ef005e) (w 0x186c17180ed0cc6 0x12643538928804f 0x12f42909054805f 0x167c855863b02f6))))))) (q (q (q (q (q (q (w 0x9c30f812d0b3a 0x196c3318e710932 0x162019c1fd0c36 0x12f429080790146) (w 0x34840cc807a80f3 0xd141f68c6b097a 0x150c2c8876f066a 0x196c33180790b3e)) (q (w 0x5ec0fe865f0db2 0x39c4013861b0c76 0x1c9c3b5833680f3 0x3060c48822811b) (w 0x442c0e78b2100f1 0x126401390ab0c76 0x34019861b1ce2 0x167479285a080f3))) (q (q (w 0x3b61dd83370e4a 0x16841a289af1e49 0xcc03c80ed0b3a 0x196c3318e71004e) (w 0xce00681fd0c36 0x32cc30180c520a9 0x11c026859f0a9e 0xba44fc8337025a)) (q (w 0x12cc12089a3029e 0x1b640198e010d56 0x196c738865f0cc6 0x12640fe861b0c3e) (w 0x18d2019c00d005e 0x16743558079a156 0xba432786d90482 0xeec8ac83370ee6)))) (q (q (q (w 0x467412040ed8c36 0x199470291530382 0x5a430384bc81df 0x1aac69085a7011e) (w 0xba44d1856902a2 0xd145678335135e 0x186c2ce90ab01de 0x113402a80ed004e)) (q (w 0xcc0fe849908aa 0x113422a859f001a 0x2332019c00d0066 0x158a076c00d08aa) (w 0x431485d41158e4a 0x3b48558115066e 0x15401981fd004e 0x42ac0774033801a))) (q (q (w 0x18dc0e0911481db 0x3bc04684b705d2 0x153c7ac86650c36 0x115402a803301da) (w 0xce006849903fa 0x252a046c3fb13ed 0x2652076c5390b7a 0x146c24440ef85d2)) (q (w 0x1c444e44115881a 0x54638b906e8287 0x5ee5a68e451271 0x17f42ff85b91e91) (w 0x2bdc3bc42679e8e 0x24aa183c7290e1a 0x2543c38a0307f2 0xc9e3618ad30f72))))) (q (q (q (q (w 0xd761e682470e99 0x202c477853d064d 0x10bc57c88f7074e 0x1a541ff8468864f) (w 0xdae3ef8c370986 0x25450184a11d5d 0x130c62787808717 0x14f429f897906d6)) (q (w 0x201c4ac85770ae2 0xdae3dc87bb0f6e 0xfe647b827312b1 0x218a231c6652005) (w 0x15422d44b3850e 0x3862ef80e088b7 0x258a270c11112dd 0x1cfc0a545058b32))) (q (q (w 0x153e2cb89228297 0x2bf22b0c5491a75 0x165c758457b8cda 0x169e2f489068b07) (w 0x22a1c1c3b90705 0x1c6c0a7408b8012 0x181e0878860829f 0x3d4a1c4cacb0711)) (q (w 0x8144a04295852a 0x31413d80a48c5f 0x1494625427b819a 0x3e4c33f8e288c63) (w 0x18ce1f985550ea2 0x193e7008f89070d 0x2e2329c8011061 0x1b363a18ac1028e)))) (q (q (q (w 0x2222371c40f1a9d 0x1cf6382865904ee 0x210a3a1c73f2391 0x105c241475391f2) (w 0x1dae4d18ebe8ed3 0x312a3b6d1011089 0x9dc32c478b9a96 0x1c62400c71b1432)) (q (w 0x9244f247d58faa 0x1cac6fb48479ffa 0x2ae4207849890c3 0x1262431c5830b96) (w 0x13c481c48678a26 0x21ae35284bc90d3 0x8f411f86e11f4d 0x2c0958c4290df))) (q (q (w 0x21de19c912490eb 0x83a461c9d91141 0x105c31c48fb9862 0x198c4aa49078cc6) (w 0x178c6ee49238c36 0x714238873c9253 0x35dc30d8657039a 0x375a238c661095a)) (q (w 0x14ac673473d831e 0x5660ac892c9257 0x18e24a0c4c312b1 0x311c12049559e8a) (w 0xcc41748eeb1342 0x9ac139864c92db 0x25ee36c8a1892df 0x2656171833b1729)))))) (q (q (q (q (q (w 0x364a4d0c1dd1211 0x1c475d49af8a8a 0x27ae0e3823093b3 0x3523c1cb690f05) (w 0x103c6e740d59a36 0x2ac474582d293ef 0xeec1f783eb049e 0xb4e0d68788849f)) (q (w 0x3d7a1f5ce7919e1 0x15742ac85390a76 0x281e17183328ab3 0x361a514c447090d) (w 0x12ac5d8437986f2 0x294e1fd855d1b4e 0x16f62de85cf0a15 0x97612e84bb0d65))) (q (q (w 0x3f0a25dc68f1ff9 0x2f0432c4a578a06 0x2986331861b2332 0x15c2541c7b31759) (w 0xfcc5744ab1a026 0x1a046528bc69567 0x2b2e2148c729587 0x94a567cb351b01)) (q (w 0x1c46764253858e 0x1b8450c877895a3 0x124434a8fee95ef 0x14ec0804afd900e) (w 0x2c8629a85708203 0x27e61208a1913f1 0x19562c886550ef1 0x1932594c86d0921)))) (q (q (q (w 0x25bc1e9826304d2 0x17e4250874a8c9b 0x151c6ad4b2b8b92 0x14a403984369663) (w 0x2ce604480c8886f 0x1c44f54b638a3a 0xd9c15b824e93d7 0xc8c66e864a849f)) (q (w 0xd9e38b85350e26 0xd425cac3990f09 0x3e121a8c733074e 0x2bc15643a78d12) (w 0x2eb634e8704855b 0x406a5dec4eb0bf1 0x91c60c4bc1892e 0x401a5e5c6f10dee))) (q (q (w 0x3a7442944db89b6 0x25d45df4bdd9192 0x23ee0eb88fa977f 0x79a60ccb231f01) (w 0x19844444c278bca 0x20ba444c6cb0c36 0x199c3c54c31948a 0x1294517478b8a4a)) (q (w 0x7740a18762945f 0x744214143873a 0x158469484989883 0x311e00c8a829887) (w 0x313e30d86611add 0xfb2571c59315c5 0x1dd2639c3710586 0x5445fa4c758e7e))))) (q (q (q (q (w 0x2fd62e388c482a3 0x3262659c3590481 0x3c8a66ec979052e 0x3fa40064ce789fa) (w 0x25164a28aa099db 0x3e0a550cb83105d 0x179c5e04b8385be 0x24c608689309a03)) (q (w 0x3b8a686c27f0405 0x2cac7354d29834e 0x34ee395884711ee 0x260a5f9cbf304e9) (w 0x51639f85e7028a 0x34626a7c19d0c19 0x1d443118d19894e 0x3fc2ab8e871f26))) (q (q (w 0x17142cd8a3b0e1e 0x1e3c3bc4d6385ae 0xc8c13590dc8f1f 0x57a6b7c2d7124a) (w 0x179c71d4d778236 0x361e223847e9aff 0x9044808a1906c5 0x36ce19c882e9b27)) (q (w 0x12026e5c2db1f95 0x120202bc0570092 0x27643594dcf80aa 0x19cc6cc89eb15a2) (w 0x1494048833d0596 0x27ae2f18d6493b3 0x2fe419a878313fd 0xd546c047839552)))) (q (q (q (w 0x43fa1aacb69071a 0x3ff4422438d943a 0x2b4633f8843143b 0x104424f801f097a) (w 0x17842ee85870932 0x1e0c4f585970a4a 0xd5224fc091141e 0x1c1c3338acf05c6)) (q (w 0x149404883e31b32 0x199c2248cf086ab 0x36062a786e48f07 0x375e22185e109c5) (w 0x375c24c85dd0c11 0x27c6c087070d4a 0xf7c55483bb0772 0x1c578838d033e))) (q (q (w 0x165c4ec85250f06 0x96c6c08706813f 0x149455483b907b2 0xae41f18a2a87b3) (w 0xd5411d8d8087bf 0xd561f785250e0e 0x127e12d849f1b5d 0x283c1ec83df06a9)) (q (w 0x1ddc38f8ace86ab 0xf7e1dd85e3157e 0xf7c1c6849f06a9 0x165c4ec85250f06) (w 0xd541ec809e86ab 0x165c3c189d907be 0x3e9441b409f8a4a 0x23721aac8431056)))))))) (q (q (q (q (q (q (q (w 0x256455288e31e72 0x1c1c25e86b5003e 0x165c3c1857b0822 0x19fc50e401f8a4a) (w 0x177424c8843003e 0x2442cb89d91b5e 0x7c1f28612803f 0x14942cb854f013e)) (q (w 0x7c2f18608803f 0x3bd200fc5250b2e 0x370424c409f858a 0x38fa1c6c3bb0296) (w 0x15ac22e80210cce 0x166400385251f5a 0x111483843d9882a 0x1c69f8f0287bf))) (q (q (w 0x166420a83d907be 0x233429285991f5a 0x214200fc841003e 0x20ba1ecc853000a) (w 0x11c19a43df964a 0x19b441e44118092 0x1ad44bc87010d1e 0x1d3c4ac85d50b82)) (q (w 0x23dc33f83b10752 0x210c415872b1ffa 0x12fc78385250122 0x23341c68499108a) (w 0x127e0488ad0888b 0x36641f180b919b1 0x1664309838d093e 0x3c0c2d785ad0a4a)))) (q (q (q (w 0x1a34661807e8173 0x256456985d5145e 0x1cac47b83a90976 0x20ac41e881d107e) (w 0x2e43338843108a 0x11142d189af1bf2 0x3c1c2cc8091071a 0x338a03fc841119a)) (q (w 0x165c0958abd1d56 0x158449784988173 0x321c6c597025a 0x7c03f838d0172) (w 0x184c1f2870680ff 0x7dc02b86e5096e 0x124c29283370662 0x32c4392812d12d2))) (q (q (w 0x1a94764438d8b2e 0xed455483b919b2 0x4b44b4838d07cb 0xf921c6c4930a4a) (w 0x1d1477843e58926 0x8046cb823f0af6 0xf9419b84950122 0x14942a585971682)) (q (w 0xe3400682eb0256 0xf94198833d0c7e 0xbac095854b1682 0x149431f838d001a) (w 0x199c41f423f8b2e 0x238c83e8f3a871b 0x124c292809111c2 0xf961c6809f13d6))))) (q (q (q (q (w 0x1c940068049066d 0x11244ab8ccb157a 0xe3404f8aa907ca 0x8fc61785970a4a) (w 0xe362cc8970847f 0x476c2f98e0b0261 0x3c1c8ee838d01be 0x20ba1f2c4950926)) (q (w 0xf9446644459856 0x44c2a3850487cb 0x47741c685f314d6 0x8fc1f288cd1e0e) (w 0x7c03f8493092a 0x20ba00fc8351082 0xdd45df407f997e 0x26020bec33902fa))) (q (q (w 0x92417e423f867a 0x35c441b43759ffa 0x20bc4158cbf071b 0x173442843e596aa) (w 0xf94421449f8b8a 0x365a1f2c01f1076 0x15ee1f491851a96 0x31c2f5806f1859)) (q (w 0x1c1c336825d0d66 0x31e0d185290e12 0x29141f186d30502 0x2bfc2bd837306e2) (w 0x2b6c6158a6b1c16 0xb8c19c88d50776 0x30ac0638a6a8b5b 0xdc41b9833915b6)))) (q (q (q (w 0xa040fb836519b2 0x8e2063ca450506 0x1b1c40487b50d22 0x1cb4324864b098e) (w 0x1d443a78c090e1a 0x23a442f88e30b9a 0x2aa41308af3018e 0xb8c19c81d5148a)) (q (w 0x21dc1b883730b5a 0x2bfa063c2e306e2 0x21141dd8e0b0af6 0x7c42083e5018e) (w 0x20bc1718339106a 0x31e420882f02fa 0x21120bec5290345 0x37438386b50ec6))) (q (q (w 0xe443ab87290e76 0x2aa435183b519b2 0xee45b28841106a 0xce646088c881bb) (w 0x21021b2c6a30eb9 0x14a405043b597c6 0xa2c3848337009a 0x1b3c0fc81410e46)) (q (w 0x20fa050c667194e 0x1d7433f81419afa 0x44441da82b90142 0x21040638835047e) (w 0xae4050423f81ba 0x5065b281410143 0x220c62f81df041d 0xbf425382d901fa)))))) (q (q (q (q (q (w 0x20fc0d78813173e 0x504416883d1056 0x3743a388350142 0x8fc5b2826106f6) (w 0x21f2050c0c71082 0x210441a80a10cda 0x7ac3e781a28143 0x2d94050833d1742)) (q (w 0x20d400f823f06f6 0x172480040a19082 0x5064c5849881bb 0x27e211fc4d30a59) (w 0x1c443a643b5a2a6 0x131e2ef8c7487cb 0x212a296c6811c0d 0x12d411f457b959a))) (q (q (w 0x12d66fd800c847f 0xf9417b45ad9b62 0x93e0ce824e87cb 0x33b22d7c3c115e5) (w 0xeec1bc45eb985e 0x17ce0c085fe86f3 0x5b23a2c68113d1 0x10a41b54783948e)) (q (w 0x17c44bc47cf94c6 0xb9c08483108be3 0x21f63408a4290a7 0x10c609484310aed) (w 0x121432e8afb090d 0x5561318154890f 0x1e9409480170f0d 0x3c4417a82f71f2e)))) (q (q (q (w 0x4a616b89ef0646 0xc923e3ca1b0f8d 0x36fa460c3211706 0x307454e48d58dae) (w 0x15142b24969953e 0x1a04544874892e3 0x262e1ce90649303 0x121a4eccb0f1679)) (q (w 0x3a7a243c04700a6 0x27a65f781111c7a 0x126250ec5b90e9d 0xbb40a04a2b9a56) (w 0xbb63d991a28283 0x1d32517c5210c1d 0x15543a8415782ae 0x1a04724874905ee))) (q (q (w 0x126473c8a289487 0x29161c98b949453 0x298e39d8fd70ac9 0x158a1b9c373105d) (w 0x1a1c5c74a6ba156 0x1a343f14a898d02 0x3e474687811ed2 0x1d44387872d01e6)) (q (w 0xb5c743874f170a 0x2a74543874e953b 0x1c1c3948a22950f 0x10ac2664a238ee2) (w 0x6641678e1e899b 0x2a7e5d5882e953b 0x384a552c53d1b51 0x25844174acd8cce))))) (q (q (q (q (w 0x1afc60786f692c3 0x30c0258c44959f 0x136e26d808714de 0x1262318c6670c61) (w 0x150c2ca8bed12c6 0x20ba568c5951a56 0x39e430449cf939e 0x20ba2b0c56115e3)) (q (w 0x147c3044af3821e 0x1b4c6ff877295f7 0x125c2f38e1a964b 0xb9e173882e967b) (w 0x1e0a5c1c71702ad 0x303437b410f821e 0x60484b47838d7e 0x21460c38850972b))) (q (q (w 0x3b9a5d0c2491689 0x39bc1ea874d048a 0x1f5406d85749757 0x119c3c0896f1dca) (w 0x1a2c81e887108ca 0x1afc6068f610f06 0x17c02e8c370e56 0x1eda06dcc3710c2)) (q (w 0xfe423283a71092 0x17c06d853d0ae2 0x39406f8b4081b7 0xdf61be882e8aeb) (w 0x20ba0dec1bd105d 0xc3c417430b8616 0x1f56479882e861f 0x20ba186c30d105d)))) (q (q (q (w 0xc44417437186e2 0xc4e189882e8623 0x44a430c8f5105d 0x42c417411385e2) (w 0x426084882e8217 0x20ba182c305105d 0xcfc41741118222 0x70e0e1882e867f)) (q (w 0x20ba19dc33b105d 0xb9441742e385c6 0xdb61b6882e85cb 0x20ba0e2c1c5105d) (w 0x73441741c98392 0xd161788344839b 0x73a1a0c2f10681 0xbc40e941cf85e2))) (q (q (w 0xc26184882e83a7 0x20ba1c0c381105d 0x267c417437f86fe 0x23d64c7882e91e7) (w 0x20ba4c7ca33105d 0xbc41af499f948e 0x28ce596882e86bf 0x20ba523cb03105d)) (q (w 0x27844174a5194a2 0x2c0e599882e93c3 0x2da258acb15105d 0x2fe44174b2d85e2) (w 0x2d06629882e9667 0x20ba5b4cc85105d 0x30444174bbf97b6 0x2fbe601882e97b7))))))) (q (q (q (q (q (q (w 0x20ba499c933105d 0x342441749439286 0x300e641882e97f3 0x20ba607cce5105d) (w 0x28e44174adb95b6 0x261e4c3882e9473 0x20ba608cd9b105d 0xbc46e24c1d9d32)) (q (w 0x30b6675882e9857 0x20ba61bce55105d 0x3c244174c459c9a 0x317e729882e98a7) (w 0x20ba641ce21105d 0x87c4174c859dde 0x32fe749882e843f 0x20ba661cf71105d))) (q (q (w 0x2cec4174ccb9f32 0x1bd637a882e9677 0x20ba5c6cb8d105d 0xbc4813479d8f3a) (w 0x2d5e5ab882e99cb 0x12ba4a6c94d105d 0x430441744af85e2 0x308e611882e99d7)) (q (w 0x20ba4c2c985105d 0x11ec417497d92fa 0x33b68ab882e88f7 0xe22684d10f105d) (w 0x44ec417438985e2 0x241617889049afb 0x453a6c0d165105d 0xbc401e4d9b85e2)))) (q (q (q (w 0xc06180882e807b 0x20ba230c2f108c1 0x478c41746078c0e 0x1386270882e9b53) (w 0x20ba6dfc2f123b5 0xbc41c34dc59d7a 0x345e68b882e870f 0x20ba6fbcecd105d)) (q (w 0x33d44174dcd9b9a 0x25fe4bf882e99eb 0x20ba6ffc2f11e2d 0xe0c4174e019c16) (w 0x96612c882e8707 0x20ba702ce65105d 0xbc46904bc99792 0x145e28b882e9a43))) (q (q (w 0x193a013c027105d 0x21dc41742f185e2 0x11c6238882e8c9f 0x20ba43bca07105d) (w 0x26544174a0799b6 0x31ce639882e932b 0x20ba429c853105d 0x25a44174c4f989e)) (q (w 0x27a64f4882e92d3 0x20ba5f5cbeb105d 0x26cc774410f821e 0x186c4834405880a) (w 0x24c63190d8905f 0x1af43b2870d1206 0x1f1a481c7670d7e 0x1a046c28fef1cc6))))) (q (q (q (q (w 0x1fac5bb47c78e56 0xe941d587b8920f 0x429c17e4b778f0e 0x1b9c3174c6381fe) (w 0x84c7d7846c8c5f 0x381e389864899b7 0x1a7438584b10c79 0x1c8464f865c9c17)) (q (w 0x14bc36b899d0e36 0x17e24cec44f0bd2 0x2102543c5cd150e 0x20f264fc83d1a8e) (w 0xe244f04e139802 0x1094316834712ce 0x1c79a8a290902 0x124c07585e32096))) (q (q (w 0x3e8468e84d90a1a 0x237c5bf82870b2e 0x1d0417287268713 0x25e4200887c884b) (w 0x14363408fef218e 0x1b82316c9850601 0x165c6644967966a 0x9dc14080ca9453)) (q (w 0x2f020cdc99f0336 0x18446d08e791572 0x150c53546118bc6 0x1c842b34a6b8b26) (w 0x12240258c031c0a 0x1de22b3ccf508fe 0x1b5c33580ab1612 0x1c8438e858f1b6e)))) (q (q (q (w 0x33c2055c4490b12 0x2c2400687790ca2 0x152c38e858f1e66 0x1e1a328c4490b12) (w 0x1a4a584c60b0b62 0x1a4e34086891fd6 0x321a59ac1b31e41 0x16545f64cc98bbe)) (q (w 0x150c2824cf18a86 0x386e6d2800c9b43 0x387e2cb85431962 0x2e670f8da10171) (w 0x4bc7558ce30b19 0x150c2c6c5971886 0x1262621cda10172 0x165c06f892f1d56))) (q (q (w 0x2112621cc431b42 0x57e08d883102be 0x150c2cb8c430ac9 0x368616590829887) (w 0x15da70fc92d1085 0x22fa341ce5b0d06 0x1c545f248bf9376 0x152c08b4e21863e)) (q (w 0x45e2cb8ab5125e 0x21f4604801b1fd9 0x259243ec681175e 0x179c3b84ab59cd6) (w 0x91c7fe4e298e7e 0x25d2123c1a9041e 0xb9c2c64e3ba22e 0x3794796458d8e4a)))))) (q (q (q (q (q (w 0x3796621875d1fb6 0x3cb46e98eab2155 0x3ab271ec5430b26 0x30e45bb4e438dbe) (w 0x14ee38b853b063e 0xf2a710c1dd1c41 0x3916710839120da 0x391e27280a514dd)) (q (w 0x39260b781710641 0x39360ed81230645 0x41da728c1a920f5 0x19b431a4e5380be) (w 0x1a5272ac40f0d3a 0xae41f44e638956 0x1e8652287a08573 0x399607f8e3913ca))) (q (q (w 0x171451d86331ce9 0x9bc13989ee8c67 0x399e2058bb284e7 0x403481281af1cc5) (w 0x1ca44df4e63846a 0x39be0ee8ea09cd7 0x6b438a8c0b1035 0x39de17e82f70352)) (q (w 0x28ea2ecc2930bb1 0x16ec1e24e838b9a 0x16ee2888be8878b 0x44a5f4c0f11589) (w 0x15ac390854722f6 0x3a2e33684130ac6 0x39540358ded0931 0x1c842a28c2b001a)))) (q (q (q (w 0x104c2b18a731bf6 0x3fe2539ce8b0cda 0x1264615800d0a1e 0x30ae33684130a8e) (w 0x143e24c850f1b0d 0x104c5398cf50019 0x143c28d887a9b0f 0x342439089328a1f)) (q (w 0x104c2878d869267 0x143e3368a731266 0x143e28785451b21 0x14a4499c18b1039) (w 0x2b12539c4e50bfe 0x356a1c2c413070a 0x29cc41d4d87820e 0xcda539c50f0b32))) (q (q (w 0x36462418049008e 0x1c9a3f7c0550fdd 0x72431e4ded85ce 0x166441d4e8b8d3e) (w 0x165441c4e8d8a1e 0x11342414e938a1e 0x3a7e4dd8e929d33 0x77410890d50c95)) (q (w 0x19b4209882d107e 0x2f431a4ea194e6 0x104c750870d0c2a 0x416a05ec01d0cda) (w 0x109c35a848300b6 0x20fc0ee8be50c92 0x69c4e58615105a 0x29cc3368413017a))))) (q (q (q (q (w 0xd3413b8c4a817b 0x19b405e88451112 0x20e418a8e9f14e6 0x71205ec50f0b2a) (w 0x3213bc1a713ca 0x109c086848300d6 0x20ac6c385771e8a 0x19b4209884316aa)) (q (w 0x1c8400e80bd14e6 0x3a4c0938e8d1d26 0x30ae2a28c2a9113 0x2f444482771395) (w 0x211205ec8310cda 0x1b4465742779e9e 0x93438548899a7e 0x19b4209869f0c7a))) (q (q (w 0x1fbc6c8424d94e6 0xa2c02884829b0f 0x1b4c15a81eb00d6 0xba44e58241039e) (w 0x19b42098d870e46 0x2f412689a314e6 0x85c768833680a3 0x9344d181cf12da)) (q (w 0x16540288a8f017a 0x222422e42178a1e 0x87468282008517 0x3bac19b828b0906) (w 0x85c4e5871b0e46 0x19b42098051151e 0x268c539850f0b2a 0x120a028c0bd049a)))) (q (q (q (w 0xb401089cb0516 0x19b42098051000e 0x268c539850f0b2a 0xed2028c0bd049a) (w 0x19b412680510c36 0x146287855f017a 0x210c10bcc971055 0x9368de82f8843b)) (q (w 0x872145c839084e 0x41c1458437103e 0x69c287859501e2 0x1a7c0e78e8d0d36) (w 0x272c01684130c6a 0x272c016800d0cda 0xe14465421d8cda 0x1ac2418427049a))) (q (q (w 0x1a6c34f81cf043a 0x272c31a81a7005a 0x3c4539866d0826 0x87628785950abe) (w 0x46c7b1848d039d 0x1d9449086b50722 0xbe43888e930ec2 0x3c405e8a730cda)) (q (w 0x211401681a7043a 0xe446c3402d80a2 0x20ac0838765001a 0x1cac39180f11d06) (w 0x87405e8a730cda 0x104c0168e231086 0x14602888451d1a 0x1440868e831055))))))))) (q (q (q (q (q (q (q (q (w 0x388c0788e8d1086 0x232a016c413005a 0x3e9c42285711ffa 0x120c2138d3f09b2) (w 0x1a7c6da80070046 0x287c615867f0d36 0x18d472a871d0a6a 0xb47a28d5b1396)) (q (w 0x143c2ca866d0826 0xc0a016c0bd14e6 0x46402284e30d6a 0xe444d18483108a) (w 0x1a6c0068d87088e 0x39546848547143e 0x16647a28d5b0c6a 0x104c3368e8b14e6))) (q (q (w 0x165405e802d05c6 0xc248ad40518a1e 0x104c34d8e230c6a 0x41e028802d0cda) (w 0xe444d188f71089 0x4646c38c028233 0x104c3368e8b14e6 0x2f4016805105c6)) (q (w 0x16ea016c1071086 0x36cc19a405180d2 0x30bc59940bd8706 0x30b4084800c820f) (w 0x2a6c2b841199d4a 0x1e2210ec6b9086a 0x13ac157424d8076 0x9943de897909da)))) (q (q (q (w 0x3d1c6cf8c7719aa 0x35d45d583d5079e 0x9cc3b1428b831a 0x338c2f38a62855f) (w 0xbe64b18ad10896 0x328a181c04303c9 0x5b2184c979218e 0x24921c2c0830216)) (q (w 0x39e432843b58722 0x10de55c85e30b2e 0x1bc2223c4fd0de1 0x3ca4828448d89d2) (w 0x202287c6b70f06 0x20607e8a7b0e2e 0x414207ec3a306b9 0x6da1aecc0d04c6))) (q (q (w 0x7244f589a3185e 0x4ac2c8455f839a 0xfc49245bb8a96 0x3a1c732465193de) (w 0x15623b1ca3b05ae 0x188c7c9478397c2 0x1ef62e287511cea 0x1a844cb8b2513e5)) (q (w 0x1adc64e451b8a36 0x25446c2850c9113 0x1a043958a1b204a 0x1f1627e87c48a1b) (w 0x2dfc46f90750eb9 0x101607f84049243 0x1ca43868d510eb5 0x154c5248c1292a3))))) (q (q (q (q (w 0x169460949638a72 0x258c2ab86210e32 0x16961248bb705e6 0x1d72220c4411a99) (w 0x178c73f49638702 0x178c0708af092db 0x25dc4c340e18b2e 0x24441883af1b86)) (q (w 0x21140708148943f 0x29ce00e88cc94c7 0x165c07583571a6d 0x298c649884086af) (w 0xb2c7d48e5894f7 0x3ac62186731b42 0x2a3e60c85250b2e 0x165c075899719c5))) (q (q (w 0x37c0e883109537 0x375c026812f0012 0x12642c686fb125e 0x1d7435186a11cb2) (w 0x20b47df91171536 0x29ec2928c19151e 0x165c0758c43062a 0x265318149075e)) (q (w 0x1a846cc83e31de5 0x445a2c1c6670b06 0x261a2c6c75d1b86 0x3f640d781d51752) (w 0x20b402d8b53042a 0x12dc41e8a090902 0x14642c1858d0d4e 0x20fc22481170932)))) (q (q (q (w 0x67c41583af0012 0x20dc0758357033a 0xc540a48c430b2e 0x36fc2c7400994c6) (w 0x353c3048565099e 0x17847ed85430b26 0x20aa08bc01d1072 0x45c41b9063143e)) (q (w 0x20f21abc3150682 0x21141a385199d82 0x33921abc82d06ae 0x160e33f8a531b8e) (w 0xfec62684050ca2 0x2eec41f883d0722 0x20d425f9079068e 0x23342f088370012))) (q (q (w 0x30e42c1458d822e 0xb5c30b8405137a 0x21042728bfc8b07 0x371c1b7860f0cfe) (w 0x160c41e911f033a 0xd5c46685e1097e 0x45c41b858d108a 0x447a1b7c009106a)) (q (w 0x199432b86db1402 0x2b9a2c1c83d0c36 0x19fc23c862501e2 0x6746e3837b03ce) (w 0x160c30f83fb223e 0xd5c1b7883f089e 0x178441b8009106a 0x19e208bc117119a)))))) (q (q (q (q (q (w 0xf8c76e8707225e 0x1a843ae851f0c26 0xd5e672883683cf 0x447a1b7cedf170a) (w 0x45c24c873b1b92 0x12621b7c36f106e 0x160e2c98ae321a2 0x1d43838283095d)) (q (w 0x79c4c68d130482 0xf841f18d210846 0x383c6fc836906f6 0x37942c1856501d6) (w 0x3cb47ed85430b26 0xdbc00e89351072 0x15920f3c1170012 0x150c2c983699f9a))) (q (q (w 0xf8600e883906df 0x369a1f1c37b223d 0x1c4c0ce847901e2 0x20f41fd911f0c4a) (w 0x79c3ae867f0d4e 0xf8441b83e3106a 0x1cec3ac40098012 0x20dc1f180090932)) (q (w 0x1262004c3e1022e 0xfec41e41178d42 0xf8635a84e283cf 0x21121f1cb090f71) (w 0x261c39489431416 0x10c6a640098012 0x3445c540398072 0x2c32211c2d70006)))) (q (q (q (w 0x35606a831d0a7e 0x249a18ec2d71eb9 0xeb41574479874a 0x12be8c68832855f) (w 0x2a842a3861d1a2d 0x7c4601800d186e 0x32fc1718301065e 0xb8c4c2832e8a8f)) (q (w 0x332c822832e8b07 0xccc4d18047037a 0x151e0f882e30a8e 0x3e8a2c6c8e51085) (w 0x132a285c7e30a16 0x2112265c9410d82 0x16362b68a730b1a 0x2f3c4688d150921))) (q (q (w 0x3b1441946798f76 0xe444bb87568d43 0xeec42283b916ca 0x2a32353caa90d52) (w 0x2b6441f492f8042 0x369400690351fe6 0x150c2ca8cb10ac6 0x176c1fb8950931b)) (q (w 0x26ac21f87650bf2 0x263441a84fd1ad6 0x1d1c2a8801d1072 0x69c5a045db9082) (w 0x2fec4d580931206 0x211449a883d1082 0x24d42ed498d906e 0x211441e80911076))))) (q (q (q (q (w 0x1c347b787568bb7 0x253c0d787650e52 0xf1c18a85db1b66 0x1a9c4c6883d108a) (w 0xee41dd839116ca 0x2cfc42243b99552 0xee61dc88430776 0x176e41b8ce71069)) (q (w 0x1f1a353c8f71085 0x1d5e3408a030b9e 0xa9c1e98181021d 0x317c5ed882d16fa) (w 0x1f1e4198af3133e 0x175e3dd87f90bad 0x409414b872d094a 0x6341e6874d0ea2))) (q (q (w 0x268c1218c9f079e 0x20f43408e950dce 0xee44198b3f108a 0x4b45e447f98722) (w 0x141a4c6c985129a 0x6343da87ed1a92 0x17441e9902b0bda 0x263441682a71db2)) (q (w 0x3a544158fef1486 0x2cfc422883d0d02 0x20e41c883b91066 0x20aa283c7f9000a) (w 0x11b42728fa514de 0x8ac144842700b6 0x3d6473881c11f3a 0x20b44a981f30cca)))) (q (q (q (w 0x20741e69021051a 0x20e41e781810312 0x186c31f8315000a 0x30bc54045d1804e) (w 0x118c41d84b30bdb 0x20b40c68f5921ce 0x21141c89021079e 0xee441986e7167e)) (q (w 0x21144d185d1106e 0xe441dc8833167e 0x3ed45b844638a0e 0x39c40e0826d21ce) (w 0x408441681f30cca 0x186c2e8883708c6 0xee441983910a0e 0x9b659f88451346))) (q (q (w 0x16c0338e4708d9 0x118e5e0849880b7 0x16c0668521102a 0x20fc21780870dce) (w 0x16c28a8f2e80b7 0x70441d849d106a 0x20b41458181103a 0xf3c415828d0556)) (q (w 0xe4474a83cd2042 0x2cfc42289a30782 0x20dc1dc883304da 0x151c601405b800a) (w 0x33ac61b833b06fa 0x268c1c8805b020a 0xee44198b3f108a 0x3c0202dc005106e))))))) (q (q (q (q (q (q (w 0x1d343a8828b0e5a 0x3a5441587c7174e 0x20f43408bff110e 0xe44002883700b6) (w 0x20fc59f88450782 0x16e1dc883304da 0x1cb4252818d0bad 0x1d343a883cf052e)) (q (w 0x40940a98551079a 0xa2e419883d0d02 0x192432382970605 0x10047fb8ba30de6) (w 0x409414588371fde 0x20f430b868117fe 0x482145c833062a 0x20d42f181218b2e))) (q (q (w 0x25e45e384e91076 0xaac14b881d0f76 0xc0e7fb86f30de2 0x1d4224ecceb1059) (w 0x40947f783030b9e 0x1c540dc82f4894b 0xdf441a8d5707fa 0x1e8c31e825f0ce2)) (q (w 0x20743db81c1010e 0xaac14b8cdd105a 0x187c37b8e1d051a 0x90c7fb867f07e6) (w 0xee41e688328967 0x15548c145078722 0x123c18445479812 0x97c1be85470966)))) (q (q (q (w 0x20b440e81c1010e 0xa9c15582970dde 0x19fc3438507051a 0x16c41c8833094a) (w 0x90c136883f0516 0xee459f88451346 0x10c323448f8722 0x1edc386905117c2)) (q (w 0x12ce604874f1476 0x6e421c90f505e9 0x10e63d180ff17c2 0x11a4219842b0f85) (w 0x2edc07b8121106a 0x20ec2f184b318c6 0xa5c375818d103a 0x20dc1e683cf0556))) (q (q (w 0xcec08244b38d0e 0x41612184b31472 0x20cc08286ef0799 0x20fc145805b1072) (w 0x21144d1824304da 0x123c1c883b9167e 0x20cc41b84a5106e 0x9b441f805b1072)) (q (w 0x2cfc42289a30486 0x367400641058772 0x164c26d8dfb1b4a 0x63440e883b0172) (w 0xf3c14682ab0302 0xe440828543079a 0x9b459f88451346 0x16c41c83b91066))))) (q (q (q (q (w 0x2e674a882a80b7 0xee4419839100b6 0x11461380a480b7 0x14ac0438a6f019a) (w 0x624146883b103a 0xf3c1e68181031a 0xe44082ce951056 0x268c1e083b91066)) (q (w 0x16c4208b3f108a 0x39dc5dc8f5084db 0x1c5416c82db035a 0x932145c2f705fa) (w 0x4623784690022 0x210440e8b5321c1 0xaae2e3882a849b 0x123e0c081990c02))) (q (q (w 0x20ca252c8f91089 0xddc63189e50f42 0x178c41d45078486 0x175e23087528ba3) (w 0x3e7a2c2c585066d 0x156c2ab803f0bf6 0x3e54388870f1392 0x223a3e3c39d172e)) (q (w 0x2fd442e47ed99be 0x40943dc449f893e 0x196484a865a8ff3 0x2636224845290bb) (w 0x280600480911121 0x20b2280c5012141 0xdcc18942318462 0xe0e1c181069413)))) (q (q (q (w 0x1ee20a6c14d1b25 0x3d43c38c091d36 0x7160e2882c9417 0x213a50fc2e7061d) (w 0xd8a458c8b10b8e 0x1c7c186436385ca 0x90458c83e89473 0x2acc2b44a539202)) (q (w 0x21540c1882294c7 0x2ef452e4183903e 0x3bf2411c5cd0ea2 0x308c3ce48559282) (w 0x1d565ce87548f3b 0x20b24a0c5cd0ea1 0x133c384422d845a 0x3b6c3658f871a96))) (q (q (w 0x1c6c6dc4a5d8cc2 0x29be24c85e90a5e 0x27ba539c5530c41 0x25cc54b415582aa) (w 0xb1412f49738ee6 0x27f48b5821494f7 0x5c1e44a81835e 0x2a3e49286510793)) (q (w 0x3c44218ce916ad 0xcbc0f5899e9537 0x36c2568c33b05c6 0x148459c4ad98b32) (w 0x1ddc2ef85e50932 0x365c10082830502 0x20ac13682e3066e 0x5a42d987788507)))))) (q (q (q (q (q (w 0x14843708499102a 0x2d7c06282c70a2a 0xb1e0278049010e 0x370429589f10931) (w 0x2b5c79f80ca8dc3 0xd8c0a386e105a2 0x267c1638a190482 0xcdc024804f03ee)) (q (w 0xf1c171828304da 0x14ac231404f9056 0x2b5c06588150a2a 0x9f42d98fa6828f) (w 0x59448d88150476 0x2c05f8521021e 0x2c1c7d340bf95e6 0x321c168827d09c6))) (q (q (w 0x3140438089102a 0x20e42a68147017e 0x4b40268055008e 0x2074027882b078e) (w 0x6143af90b10312 0x2fe0c0818d1076 0x3e9a0a3c37d1559 0x148424c873f0bbe)) (q (w 0x30c062827d0a2a 0x59429582d082cb 0x138a0b2c0c3018a 0x116c28a85e50dba) (w 0x38242cc899f0932 0x1441b8dfb02ce 0x4ac41c80e701d2 0x5940448083001a)))) (q (q (q (w 0x7de2cc8dfa81d3 0x3403b812b119a 0x243441e42839076 0x24ac42086b1205e) (w 0x20d43a38311133e 0x8c01289cf106e 0x2aac041808b00de 0x20fc17180e90506)) (q (w 0x1262074c1471076 0x27639f8a19013a 0x22c2f182839f4e 0x20547d342c79556) (w 0x39c72e809d05a3 0x3a414482c7001a 0x13c05f8b57028e 0x42c441d83c70302))) (q (q (w 0x614415818d0ebe 0xd8a027c189103a 0x28e4120800d01ce 0x2b440f5814710c2) (w 0x2d5c4c285830faa 0x373205fc33b1056 0xcbc4d182bf037a 0xcec05f81f100ce)) (q (w 0x6140c4881d009e 0xb42027c18105c6 0x51c0a781650112 0x11c02a804d00a6) (w 0x2bcc5d186b52136 0x21048588005106e 0xf1c098883d1072 0x13c013875f0302))))) (q (q (q (q (w 0x21aa05fc82d02a6 0x205464a808f0a3e 0xefc3b8837d1a6a 0x197c589871b1346) (w 0x1d0c098805300aa 0x13c0c080bf0d96 0x42ec60e8994817f 0xcec1718bd50cd2)) (q (w 0x1dbc30640e983e6 0x357c58a8d1f0b3a 0x42c5e481bd2176 0x26144d1899f17f2) (w 0xcec18085af01d2 0x9c0c082e3017e 0x23f418940bf809e 0xca41e089a3133e))) (q (q (w 0x126472e909a81d3 0x1b643bb85df0bca 0x18b40748c0f133e 0xb8c05f80df01ce) (w 0x458c02780270302 0x37e1718d8c817f 0x1cfc0a7844f0931 0xe144cf86d90ef2)) (q (w 0x9b40a380df0656 0x42c45ab881d0116 0x1d7c0c08189001a 0x4b409585e3009e) (w 0x22e05f9163030a 0x22c05fc18d1075 0x37e0c688248117 0x32073c3850019)))) (q (q (q (w 0x3a6303919703ee 0x33c72985b11e29 0x210407382a70972 0x10dc41a81d5107a) (w 0x3a441b80051072 0xcdc0fe81f9133e 0x20b401382e304da 0x25340a9875f2162)) (q (w 0x1441c85e318ca 0x7e44cf80e9106e 0x9b440e833703fa 0x60417190b10312) (w 0x22c4a680270ebe 0x2fc8b18153009e 0x22e0c680c0809f 0x3524140892b1081))) (q (q (w 0x291c037899f106a 0x14ac0cd40c18106 0x3042868841070a 0x34581883d106e) (w 0x1f54197812b025a 0xb8c479884304da 0x62440e88450302 0x13c2c68839139e)) (q (w 0x23d2060c0bf078e 0x9b455388431676 0x3045ab812d0faa 0x13c1e3858d1072) (w 0x163441c40c182a6 0x306060916281cf 0xf1c19d86a11059 0x306060804f108a)))))))) (q (q (q (q (q (q (q (w 0xe0464389972011 0x30442086a701d3 0x39c1d18189103a 0x2fc02783c7108a) (w 0x504006404fa2c6 0x31bc6cf8cb48183 0x506339882c81cf 0x2a720a7c59915c1)) (q (w 0x17a405541658a46 0x66e2cb86108157 0x34120fbc3bd0571 0x310c6194281877a) (w 0xade0cc82b68573 0x193a163c73921ed 0x152c43a42d185c6 0xca66218cf28603))) (q (q (w 0xd72071c0e501c5 0x17142de40e584d2 0xb8639582e08657 0x132a1aec5970ac1) (w 0x6b465c4363886a 0x118e3438b6e886f 0x1c7c5288cb31471 0xaf615e882c8997)) (q (w 0x20b215fc2bf1059 0x6fc41642c18582 0x6f60de882c837f 0x20b2159c2b31059) (w 0xb2c41642c98592 0x138e337882c8597 0x20b2286c6651059 0x19a441645158ce2)))) (q (q (q (w 0x1586335882c8a43 0x20b219ec33d1059 0xb34416433f867e 0xad615a882c859b) (w 0x20b210cc2191059 0x1b4416407380e6 0x19e033882c80db 0x20b2035c06b1059)) (q (w 0xcec41641c38386 0x896112882c8677 0x20b20f5c1eb1059 0x7bc41641ed83da) (w 0x7d60fa882c83df 0x20b20f9c1f31059 0x71c41641c18382 0x1c6038882c838f))) (q (q (w 0x20b2110c2211059 0x8a441641f183e2 0x89e113882c8453 0x20b2117c22f1059) (w 0x8140ff422b8456 0x806102820083ff 0x73a0e8c20503a1 0x8141a141cf840a)) (q (w 0x160e102867c8687 0x19da2c6c2050cf5 0x81403b459d840a 0xd16102834480ef) (w 0x99a102c2050681 0xd060ba83a50756 0x18e22d7ce511ff9 0x95c0e745b1838a))))) (q (q (q (q (w 0x8ba2d9c6390c6a 0x7cc32d45bd8596 0x184669486388c0f 0x46ba316cb6d065d) (w 0x35e06b8a490b9a 0x29d2327c2731d71 0x18ec33f874d0e22 0x7fa332c6af034e)) (q (w 0x41f431e466984fe 0x7cc19e83348cd7 0x19c60f58ac08cdf 0xb2c339c33d07dd) (w 0x220c38b80b28cef 0x70411540b385ea 0x3233ec2c10cf7 0x88601182211fe6))) (q (q (w 0x2aa22dec33d0b79 0xcf4116832f037e 0x197c0ff85208d4f 0x36e4365871b0cae) (w 0x1abe39d8dc88caf 0x90236ec33f07d1 0x1d42370c2c1056a 0x105c0bc48258b8a)) (q (w 0xcf457f4179838e 0x1543e4482d83e6 0x181c554833d08ae 0xb2c271870a88af) (w 0x8c01089548f93 0x123635c848c8047 0x11606680450191 0x21863bb897b0ee9)))) (q (q (q (w 0x12f412a8029039d 0x2bcc50440298c76 0x21d6010807690d7 0x4652441cf450c75) (w 0xcd206dc00101b6 0x36c19e81f30542 0x20c441a883f1092 0xe443db87ad1066)) (q (w 0x23dc58883f91436 0x2fec5c0872b16a2 0x5760ae884281b7 0x465206dc00501b6) (w 0x1eb4424800100be 0x23ce0e382288543 0xcd247ece911079 0x3d2a486c1f1025a))) (q (q (w 0x244418492b81fe 0x134c4ec83da929b 0x3ab4331861b0dbe 0xeec33943db8892) (w 0x36c40a28d2a8ce7 0x1b7e0c088ea828b 0x1de2475c4190ad5 0x2f9435a87151892)) (q (w 0x19724aac1dd0796 0x26024bdc44d03ea 0x35ea4c2cb8501e2 0x71c53349959aaa) (w 0x41a4cfc50d0c36 0xc1c53641078776 0x27c66c588ce93b3 0x2a32504cda51b7d)))))) (q (q (q (q (q (w 0xba43534a39883e 0xaf415981d30482 0x15840f9822f045a 0x22e166808a83a7) (w 0x24ba353c5431329 0x3bc117492f804a 0x902077c3350666 0x268c174833503d6)) (q (w 0xb041184995970e 0x2a3624687e294eb 0x3d7254ec1c51889 0xf342648d1b02aa) (w 0xe6416b90650ca2 0x7cc290822e82ab 0x21c413789fc95a3 0x644ad426f8526))) (q (q (w 0xb4c24848718036 0xb4e7698687201a 0x2b5e1d386c90de1 0x41d987cd0815) (w 0x1a0434382d30fc6 0x1a1c04a874a85a7 0x35618b80d48767 0x8a2077c0ef0459)) (q (w 0x259218bc32f04f2 0x25621d0c3a10d86 0x6cc3134ae195a6 0x2fc44ad4ae38d1e) (w 0x3efc8aa8b77035a 0x47409182d703ba 0x27fc029820095cf 0xb2c66c82c50ed6)))) (q (q (q (w 0x8061dd83e903ee 0xdc461881eb05a1 0x1dae2f38e7e85a3 0x278424c86d31c51) (w 0x8024ffcfc71a0e 0x11d47854201867a 0x3efc0cb44759afe 0x171c302419791ae)) (q (w 0x235e0de89008b8f 0x32f4023869f2209 0x260c24c85e71e16 0x1bf437d800b000e) (w 0xeec19e890c8df7 0x504365897a8dfb 0x2c0e714849892f7 0x169e36885a70e11))) (q (q (w 0x1c7c1b881bd0615 0x1b442f48771197a 0x7ac3164b09867e 0x235c189462d8da6) (w 0x25d2586c33f0dba 0x217a589c69b2262 0x2c4a42fc37b1b86 0xc2a589cb230cc2)) (q (w 0x2c6688b833f18ae 0x1f6e29081ef0fb5 0xd1c16385e7005d 0x26542bf8754805f) (w 0x150c39c817f06f2 0x28fa017c33d005e 0x43a425e42c783ba 0x3b5a25ec3f30932))))) (q (q (q (q (w 0x1b8431a8de31dba 0x25d46a083590e36 0x2e621acc4e30d36 0x18547a147558bc2) (w 0x148436787db056a 0x24048888e856b 0xc40e7488f9142 0xb0438541cf94aa)) (q (w 0x18f2160c4e30d3e 0x38d251fc4e3038a 0x36ba52ac5e31252 0x1a7451f4b258bc6) (w 0x1984518469da156 0x285650a8800947f 0x1d259cc6cb1896 0x67c4b440758042))) (q (q (w 0x9040e08a4c92d3 0x1ddc3a084990db2 0x293630d877518ea 0x2de259dc19f18e5) (w 0x107635581cb083a 0x300c4c884cb0ee1 0x16fc52a892909b2 0x132e2f185430b26)) (q (w 0x16fc3bb84d914a9 0x16fe2f185430b26 0x1262355cc030ac9 0x2522263c8d5098e) (w 0x4c41f78d210c06 0x9043ba8abf057a 0xcd438f82eb05d2 0x7cc4168533049e)))) (q (q (q (w 0x3c9a299c3bb067a 0x19f441e4991833a 0x1ad4213804b1272 0x38a47858f8d0dfe) (w 0x19f62f18cc91bb6 0x1bfe41e867f1379 0x178c6e08b070ee9 0x2c1e48b8f249273)) (q (w 0xc9421386b50236 0x178c0ee8e45058e 0x2d060ce8f78967f 0xb2c6258a9710cd) (w 0x219e36587430a42 0x195c32f80531e49 0x36e438d86cb122e 0x1a9438346578bc6))) (q (q (w 0x12645b6c51f16bf 0xc1232bc657089e 0x180c1f783ed040a 0x1c1c25b85690ac6) (w 0x1d0424c8cd90a3e 0x319418d88d50e3a 0xc1643386cb0e86 0x180e4158ce519d1)) (q (w 0x3409687ef1e49 0x1a943858e2f083a 0xc0438e871f13d6 0x126428f85e3157e) (w 0x2dbe0a583bb1b82 0x2dc617581131291 0x1b745df81bd1551 0x12625bec2cb05a2))))))) (q (q (q (q (q (w 0x16643064b819c16 0x259a0a7c14f102a 0x2afc3bb84490e3e 0x178c1dd84d1067a) (w 0x80c1ee82288c1b 0x27c12b86fb1272 0x36643c585e3197a 0xb2c38486d31c4a)) (q (w 0xd7204fc1410a4a 0x1c743b9435d8bc6 0x1ddc2ef84990a0a 0x8fc06143dd9b82) (w 0x3a2437b828d0196 0x70431b40c38d6a 0x95c118423f8d52 0x6f44c7425784a2))) (q (q (w 0x1aa60e1830e8a0b 0x20d437dcfdd1081 0x21da5c5c83312cf 0x2e5e19d81f1025a) (w 0xdfe19d837f0a09 0x355c21c871505ed 0x10e67fb89790f6e 0x210a282cb8b1075)) (q (w 0x40b42484b8b9942 0x3dc2aa80109733 0x36245cecb850023 0x2e8e27e86011a2a) (w 0x4481986b90921 0x17e46b785b70b86 0x318c27e8175074a 0x13325d4cb8501ee)))) (q (q (q (w 0x39cc2fc8d890d72 0x2ea4492865102e6 0x5ce5d184fd170a 0x13363de85c50ec5) (w 0x89c11781c50ce9 0x37c469785888ec7 0x1ef63ba87770e3a 0x2cf45d4cd070931)) (q (w 0x141441c8bbd9f8e 0x2e2a5dfc0050b42 0x13344214b8b817e 0x2e2e5df8b8a9783) (w 0x99a5dfc04f1061 0x346c1e78bab0726 0x2e2c41b4bd585ae 0x40446b74b8b9066))) (q (q (w 0xf3c1c987a50f42 0xc723d0c9e51756 0xc7653e839b03c6 0x20523d2cb8b1075) (w 0x205639c8e7f228e 0x2e2e5c280f70639 0x183a5edc8151085 0x178c68e8b7f09a6)) (q (w 0x210c37f89208c1f 0x2e237fc7a517b6 0x1bfc42188df0722 0x1441c883f0f4a) (w 0x1c5482f84388dff 0x460c1f282f70d12 0x10cc3e14bdba10e 0x1a241838751091a))))) (q (q (w 0xe5421c448d9436 0x1c54219881897cb 0x8dc82f896f0606 0x2f6c07b848d17ca) (w 0x12ca11bcc91210e 0x10e481285470dde 0x8dc1e69031052e 0x21044188c9100b6)) (q (w 0x327a11bd08718c6 0x8de11b861f07f6 0x3dc420902f0639 0x10e211bc237170a) (w 0x32441248bdb1ace 0x460c1f284b905fa 0x421c7d28ce510b6 0x52f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(4,139103321989175),(8,123616096532843496781291541),(9,30240126607365),(14,16980287575),(15,1013416031312281672),(17,8560320691627042611333),(19,127008962437172),(20,584376917884737610024944574505),(21,116561655931021),(22,132506520821961),(23,631425893449040111905264820264),(25,42374010715946587046437488984683856004),(28,454910296507867143),(30,139103723774005),(34,7674638256168252833927),(39,100609676443681),(40,7969925795479465107591),(43,7969930299079092658311),(45,105015642398833),(51,79723788034088),(53,110510113611816),(54,79723788017704),(56,110510113595432),(57,110510650499112),(58,900801848755167366),(59,900795251014271017),(60,71335183677961896652873934),(61,1080987069898621072),(62,3984712917444804714513),(63,959372835784204340),(64,9335137994707015475229),(69,8892339547155676332065),(70,486444291267928137),(72,139103321989303),(73,572019281861525540),(74,51132458672198),(75,495439944778039313),(76,2951807851952473432101),(78,9408969993260071264399),(79,42374030983496678764931248249780838440),(80,9372085506265330876488),(84,35737148137504),(85,9408879927867479810249),(86,33247747683392912806502438),(88,76775645027646455489609894),(89,250090185171618751255033487396),(90,382836208453361669),(91,772461571086615318675224158595885870416136884858881622020),(92,10469515326),(93,549471593487933463),(94,8449478081103512387636),(95,15032918049),(96,8338856175002692141188),(97,39881687938962874232937166036769054800),(99,869295340913229876),(106,2089303612808252278287980057387012),(107,37782510909655461203591172),(109,900789752046477365),(110,314474553005990655443782287404),(111,123155771826209),(112,1148557008301646025),(113,8338914728396796895379),(114,69825900978223),(115,2576175541549399997815824071360544),(116,76473450434696947499671604),(117,1139534415481471191),(118,68725584338970),(119,70124486763717618589302824),(126,572025880340602925),(128,83419017873729301931794436),(130,9408924940771189596222),(131,9408807857626910064692),(132,117107988783156),(133,86321663090740),(135,7859096689706898915380),(136,117107988668468),(137,702643465285042229),(138,72846340893926240267346056),(139,1139543212782469326),(140,8449577176790337634356),(144,8302034750497564631185),(148,3726634151794729984038),(153,14362787991),(154,116558702747783),(156,571987392802971689),(157,549473243359494173),(159,68726725247027),(160,132506789158952),(161,4685968447310448222249),(162,77077101647232625978974365),(163,6383294111765480218676),(164,2072790),(165,1148541614736023735),(166,5172554249125911957820380294643858),(167,1148541614333436064),(168,391853303446970375),(170,391848905400557615),(171,563017027187785773),(172,572025874367619093),(173,9408924955616275120230),(174,8322211924),(175,139650191777845),(178,8892253987565024190600),(185,34155954870288356351598645),(187,1139543212245393565),(188,5111761501465224981105808101122088),(189,110621361578704934185582662),(190,8892339564756990173340),(191,1148557008100139191),(193,123155772473377),(201,572010483352526877),(202,53330676359185),(203,42374274384795252355223832895877980201),(205,1148541614467653792),(210,8523364137141049639047),(219,77077876437505318000713878),(221,722987209224468274106188791845),(222,95118829191208),(223,95118829854760),(224,125905692565544),(225,90718635196456),(226,125905154768936),(227,125905155432488),(228,125905692565556),(230,125905155432500),(231,626467786025566775178818920489),(232,1026915284114505769),(233,4685801179857093708947682840977448),(242,17531416839961858464342022),(243,125350030417989),(245,100617059360808),(246,96218475716648),(247,127005338427432),(248,100616522227752),(249,127005875298344),(250,127004801294376),(251,9408924951217557668015),(255,819750800901324841),(256,77077913367010167676657704),(258,101717039816745),(267,85770296369184),(268,101716705206312),(269,126455716831369),(270,62129319895119),(271,139102516387892),(272,64986515060305552884154408),(273,109960826789897),(274,128105520898088),(275,6789194543930004275240),(276,8560118009300832780328),(277,8560081975006121230376),(278,8560118003803140194344),(279,8560118009300832550952),(280,8560118009300698333224),(283,23295358736591558062087873406391434008888686845992),(284,216057927548972),(287,9335097462319832473640),(291,4686035973815725793318),(293,4169369527510876299296),(294,1080943082788888617),(295,77077876451004021852266653),(297,132503634845841),(299,8744801627218558124072),(300,7084378487251285475380),(302,138554371768461),(307,37782510860102123085201440),(310,12819292285),(311,4612194980714175127593),(312,30239925592079),(313,61026586763311),(315,17046446145),(316,12819341489),(317,62871743399174749788635270),(320,1148555360107765935),(321,631421359313084214302330724495),(322,572019279445549097),(324,16040190086),(325,34155954762184371162390548),(330,2271852729299684337516471925555249),(331,4868164579951390215475559576018984),(334,97315973308454),(336,119989651124396285718077481),(337,1044961022799651021),(341,85768417288277),(342,752686888506613150203798364169),(343,572024226576769071),(344,31133049948873632766033936),(345,106114751782952),(346,8892371071255972446248),(347,869295895434469521),(348,8486515704233505497222),(349,572019281995685929),(350,106114751766568),(351,97318390079528),(352,1085493418237730856),(355,495452588020785193),(356,106114751537192),(357,132504104607784),(358,132503030603816),(360,869298644212678696),(361,1393950400650569285392232411904550659040813074),(368,69827377504303),(369,12282388532),(370,12550823988),(371,12013690932),(374,30226466282644251840389124),(375,837771247731761301),(376,623994324093630006337891106869),(380,77078356025829638228558025),(383,1013428127752904905),(384,69521425950597087592112275),(386,631422266339584910687242535094),(387,9408839381171007447110),(388,37782068160772248602787884),(389,846777896962129972),(390,846777896961998900),(391,828760198978109492),(392,846774597487591476),(393,846777896022474804),(395,574461306762619314506298589224),(396,130299040931876),(397,1148555360108077246),(403,314474553005990649944881946668),(404,626470506219336878835113705648),(405,37783064352511172675223568),(412,139103255052384),(413,101717106917416),(414,106115288719400),(415,106115287646248),(416,37782510860104872468250647),(417,105565532897321),(418,105565531840553),(419,1148557008570015937),(420,1783478783651872797),(422,1148550411634647206),(423,1148555358832697527),(424,69822948237338),(426,138552693456949),(427,116558701961237),(428,76473450452716847258730536),(430,1148541614467653767),(431,100067571884085),(432,140202632241307),(433,572025879065714767),(434,139104395690157),(435,8191322699277344890918),(436,972894631593697333),(437,21104030004183221446174349064369717292),(438,139100906020916),(439,1013428127952986165),(440,106115557072948),(441,106115556941876),(442,572025875709927444),(444,9408978994412817670317),(446,103915459944500),(447,1139511322648936488),(448,139100905775156),(449,8449577165794013380660),(450,6936696433976565342260),(451,623979814585573784367605579829),(452,5172640919135090053105432797978806),(453,572025877320769606),(454,116556756394081),(455,123709957996577),(464,572025879065534511),(467,563012081197359145),(473,4612235519709502054470),(474,105007051874326),(476,12953575607),(482,29319882571365127322697757),(484,3099219652964123844614),(485,495452588557656105),(488,4612194980717128228937),(492,117661972529180),(493,628946084029577262529404018834),(494,77077913403056558559535294),(495,1085473625350602804),(496,8191291231262276173935),(497,1480759518735630159382039777918980),(498,68726724927508),(501,70125999554385140944257157),(508,8523849775),(513,292763115857379348),(514,55531041890309),(515,35737819283485),(520,855785096552194183),(526,1130529414310109317),(529,252559415088166876883751968787),(530,1148542163887808564),(536,47833655205895),(539,215419098289421144135301373970),(541,554003234219024457),(542,27204004132632391682940934),(543,69826572312638),(544,6612318101087008943881802223779846),(546,9408924967160811806772),(547,508967238280945737),(553,9408852905719624179910),(555,38552297673994586739378987887391768616),(557,1035947224730230935),(560,139095066730549),(561,802222928558244474498472001585),(568,596759038729724023150413791284),(569,7859258841836291661972),(570,9408825884121792848022),(572,47832715681845),(573,1139527816062410804),(579,574474001738252496559116836999),(583,7121168371712996843600),(584,224306412503116),(590,1031427681042202664),(591,1135023664799686749),(593,9408970004807829496006),(594,17046675511),(596,1148557008704356527),(598,1085497268072390852),(599,131954280570912),(602,972894628037574788),(605,69827377799213),(606,72846488508413975435771973),(611,1148544913673650366),(612,47832917008403),(613,5172583969359257645684273605705780),(614,37782510914149167508398120),(616,77077323003650213278130359),(618,7637744768020833730696),(619,77078245336349749439611014),(621,569512871704852527901645709457),(623,10470023233),(624,8560320691626237272116),(625,132506789388328),(634,4612140924325849178129),(640,508966136420245521),(642,131956429357248),(643,3833803789797786603230689241767976),(644,6815166954715201037145109479039009),(645,18611220419660878860834362446597111824),(646,128108608659496),(647,572019281995890735),(650,128108474212392),(651,8449568153646620778548),(652,125348016988201),(653,77078356178966318673371293),(656,132506789404712),(662,4612194980716792684617),(663,9408884439714182652111),(664,55531042119757),(665,5172608729973801017589340578422824),(667,8523355139278918459429),(669,255045269911689216583218282500),(675,562996687296487477),(678,1736791),(679,123709488226505),(684,3394583758416736583686),(687,631418639340751628215162019892),(688,128108608430120),(691,574473397201542205999301558324),(695,34155475169369098644021280),(698,9408852906269715112083),(701,557131355138439100588282527772),(705,1080992018976014377),(706,64987548226606215304986790),(710,1080992019110232105),(717,68727664812117),(718,1080992019110461481),(722,18611402973729130007254698126282760229),(723,77077913376030013127254192),(724,88859811120687052333850660),(726,972894630990553222),(727,4686035973815725793288),(728,8560320698773867495464),(729,70126147164355527891656745),(733,999917328065290387),(734,72846340790326953545629736),(735,77077507516134644235436222),(739,436895896656125972),(741,1085494519158989007),(744,140202699579488),(747,572013233607991349),(748,508963388110790697),(749,954873080554856545),(757,69823436044574058253271172),(758,8302034750498370150532),(760,309512213788597724866498904108),(761,10805321808),(765,418870503634346005),(769,85770296270901),(770,50583239565332),(771,8560329705973257527336),(773,17531453724441157293981700),(774,5172608728160043321765123952402472),(775,77078356133924276428005536),(776,70126147164355529032523829),(780,69277554573364),(784,37782953708079925550268453),(788,454917443333464069),(789,3320765255824458457120),(790,77077913186861234443903016),(791,1031386441974095889),(792,9408924972110761762992),(793,8560320643241886785589),(806,463909248888594464),(807,463924641380343855),(808,34088551882759),(809,100061397131317),(810,5172633488774476053746941877870742),(811,347128062080515735300681835467559419625645),(818,69219342060641019474452533),(820,860287595594170409),(821,8560320682279046209661),(823,8523265061247782141992),(824,7121294493397982355496),(825,9408708772937080242216),(827,8892199942721973256232),(828,29319144611523589189140509),(829,70126146939162904421793832),(830,190835670147466939641136873792104715214262183675093032),(833,8560329651539981819926),(834,572019281996062765),(837,980486898678163469707078221865),(841,309519165997400627436425879556),(844,37480722248663321169739820),(846,596756317982466026143079628840),(848,105561640017961),(851,69521204589672051367919750),(852,6789203541231573303336),(853,972894631594344500),(854,1139523418150256797),(855,139102919336093),(866,13503588686185794158670),(868,38085258954455229361668140),(870,8080543201829485658269),(878,7121298999746991915048),(879,10805059639),(880,132503634845736),(881,1085494519158907081),(890,106115287662644),(893,131947905491009),(894,9408807857626910089256),(895,5172583965429695234997136636059713),(922,15905824890),(923,906210194089666827543739220009),(926,292768063391244305),(929,1148550411634614491),(930,68727060865060),(932,68726725320772),(937,16912474167),(938,1085491219751690447),(939,572025879736918101),(945,4868347817747552351949180765634600),(948,70126147083293487807922309),(949,140204712878295),(950,72846340902928491451121790),(957,213856219611140),(958,53332018462749),(959,30240126771219),(960,218254266122244),(961,119989282180510362326441990),(962,213858904293420),(963,222652312633348),(964,224851335888900),(965,9408924972110761763009),(967,77077802691065268636467366),(968,8560329705974398378119),(969,1148550411499913318),(970,563003834994483255),(972,3252501),(973,3350805),(974,9408875411621320851508),(975,1022421581367271590),(976,2535556235751625540628640400818180),(977,3252517),(978,9408875428665697566912),(979,3350821),(980,69827377356839),(982,3252519),(984,508960089374457885),(985,213861052039244),(986,216060075294796),(987,217707194990636),(988,222105241501740),(989,224854020571180),(990,77077507502624395243356350),(992,119687788433222472697184272),(993,309513120224685469469543284740),(994,37480869791098411579678748),(995,314470018574778765169786257412),(996,8892393618948104921128),(998,3252549),(999,11602063208965356537582266197412103018888932212780),(1000,3318085),(1002,855785096552300596),(1004,3252551),(1005,1085494518957334568),(1007,222657145061452),(1008,224307217989731),(1009,217709342736460),(1010,9408924967160810750004),(1011,9408924967152153706548),(1012,3318097),(1013,37936372719621),(1014,9298113876332685008950),(1015,896320791733747847),(1016,3689691127350883926025),(1017,27203708975712865108738092),(1018,68726725189661),(1019,4685981958110337048617),(1020,1819522976182550572),(1021,9408978994412817670304),(1022,1062977070777532515),(1023,12818325536),(1024,77078282337941882249027756),(1029,5838921747),(1030,486444289657053225),(1033,55529901039657),(1034,140204712960225),(1035,959377234770149510),(1036,309519165997378108338374590470),(1037,1955562061586669551620),(1039,85771571437601),(1041,563012082338218013),(1042,68726725288021),(1044,1139543212244852801),(1046,9408879915220948369448),(1047,1040457421494190213),(1059,572025875844210733),(1060,218258897182724),(1062,13429734148748914237484),(1064,954848889419759649),(1065,959370085729984564),(1066,527407191676933730896196476998),(1070,631419546256495281921452195974),(1071,628950011636358267000452472885),(1072,1148544913472209068),(1073,8892371100951109099721),(1074,508966138030661649),(1075,9408924972110761697320),(1076,436895898267099168),(1077,7859182271294428389428),(1078,56630687965263),(1079,631424986754742959876469121207),(1080,37936842579973),(1081,819740900598399009),(1082,900801848285380649),(1083,828762947891413044),(1084,981901830581199045),(1085,8560262142083443753095),(1086,309519165702405844644403707944),(1087,8560302678328783478967),(1088,14160683063),(1089,8707894644216719245460),(1090,9408884439712303341743),(1091,508963389520404559),(1092,2576145825246096493595024995975200),(1095,1139534415010627648),(1100,27203708975713964821717033),(1109,1753173),(1112,7822320292946741272648),(1119,963886877013344311),(1120,2287643987311497232388),(1121,117661972824128),(1126,1753300),(1128,436891499951816733),(1130,1148544913673674942),(1131,9408708777334387671080),(1132,131947905490976),(1135,1148557008301646014),(1138,12885942397),(1141,1031443076219510932),(1142,4362526749),(1143,56630687973449),(1144,46733808017437),(1145,70126146975193350708174888),(1146,139104999415860),(1147,8523849790),(1148,8523849783),(1149,247725470450524196),(1150,1026939476590895145),(1151,563009333223923780),(1152,140200686117036),(1153,314470925859538376687761178677),(1154,626455695328330919310716485685),(1155,2535581007851886648687804327264297),(1156,463909248217432086),(1157,56630687899670),(1158,7932955736791659372584),(1159,1071984270166614182),(1160,572024230469492798),(1161,1148550411634647175),(1162,1955562061588078952454),(1163,140203706269907),(1164,463918595274448951),(1165,8043501078399339872396),(1166,67624126308374),(1167,8523276310),(1168,9408979018055069393053),(1169,1040457422434017446),(1170,34088551882774),(1171,47832917008437),(1172,9408852906269715611783),(1173,2069016245399113288403397306892294),(1174,8523849820),(1175,972895731307323525),(1176,7969952822025367298181),(1177,9664471073),(1178,139104395731117),(1179,33854018585810625662386222),(1180,9408924968811555815614),(1181,17114833084),(1182,140204713058533),(1183,1144000075715584033),(1184,68726725287965),(1185,140204712665140),(1186,69826572509254),(1187,106111328813108),(1188,118761551454356),(1189,563000537063768090),(1190,139103321989174),(1191,101709120978984),(1192,1139514068072964164),(1193,8338387735762541396008),(1194,77078245372325211486478377),(1195,8523368657784919367830),(1196,8523849838),(1197,30240126828564),(1198,10847149433936490709032),(1199,25389471592473590640033798),(1200,101709120962600),(1201,139104059891764),(1202,69827377872958),(1203,131954817900609),(1204,9408852893623250985012),(1205,69827176177719),(1206,140204712927447),(1207,56629546967087),(1208,120411020501140),(1209,631424986791672482318397218848),(1210,139104396026044),(1211,16845365310),(1212,3320765255823988736044),(1213,9408924972109150609448),(1214,846777895552704564),(1215,959370087072161844),(1216,7969952787935406202981),(1217,968384434159108228),(1218,65289853135177458309849141),(1219,139104999710772),(1220,123709488275604),(1221,571992890495377449),(1222,9408879932815282159817),(1223,846777897297674292),(1224,8892344075503711821981),(1225,574473094970082794893887996036),(1226,9408668240540165390376),(1227,139104395829436),(1228,7969952819276588228755),(1229,100617327526020),(1230,9408884439713444389047),(1231,1040457422299242536),(1232,463909248217456662),(1233,140200551833772),(1234,125352715100269),(1235,138544975421525),(1236,56631627382820),(1237,8523571262),(1238,9335137999664684245200),(1239,1031448024424554697),(1240,1139534415481462938),(1241,46733808001044),(1242,69826572509246),(1243,572019281996062790),(1244,572017632728301606),(1245,8523538487),(1246,486445391383535689),(1247,68727664812061),(1248,68727060865116),(1249,53198639728292136364343429),(1250,15053106167432971141196),(1251,1148548761763078334),(1252,571992890495352870),(1253,8560320698775009566884),(1254,1139534965237276850),(1255,1013428127953821748),(1256,108307264643142),(1257,69823350833181),(1258,6510092343),(1259,140204713033950),(1260,5172564151737207293625306995982406),(1261,3320765255821304053764),(1262,250081419315593285390900969476),(1263,76171182117838041390915780),(1264,139100905914420),(1265,68725986951245),(1266,3691421732),(1267,178676679950412),(1268,972894629849505844),(1269,9408924968811555643564),(1270,9335097462319832735908),(1271,34088551882790),(1272,8265109736053241839712),(1273,139100905914525),(1274,77077802650515278864507046),(1275,70126147069782688925884552),(1276,9408857406568660320428),(1277,117108525670534),(1278,454892702644117542),(1279,9408979020803177160756),(1280,1139534415145738326),(1281,69827377856604),(1282,571992890495377446),(1283,1130504672546816052),(1284,65289853518007069492551733),(1285,2535581002713767303746062441824260),(1286,463926291520200745),(1287,8892344059559383851165),(1288,8412616123095850721344),(1289,7121271975400583823510),(1290,631425289023127385977436897457),(1291,77078319244940828349309135),(1292,140204578291884),(1293,68727664943149),(1294,68727664812123),(1295,828752501322965044),(1296,454914145604223049),(1297,631422266597825814170373693532),(1298,869298093920936096),(1299,76171219038349435975631020),(1300,70126220946838673564442760),(1301,9408812373322709434566),(1302,8412616117598292582454),(1303,1013431975707672721),(1304,8892402627798036652237),(1305,8892199939422767284276),(1306,4612240023311276949550),(1307,4169401049959085973511),(1308,8449581681490282053765),(1309,68725651185684),(1310,508960089106333764),(1311,8892402627248280838349),(1312,563009333223923732),(1313,563012082606972981),(1314,1751935993403334700),(1315,846777894210412596),(1316,8389361747),(1317,68725651447876),(1318,631419546256508797118783668264),(1319,382843355278901268),(1320,828760199582089268),(1321,77078245241767559322599596),(1322,631418941572179510276503748808),(1323,62128917282833),(1324,140204712976448),(1325,8560329682331609587799),(1326,77077913371533560258298049),(1327,140204713033918),(1328,71939609694273915853340713),(1329,64383048193591433476481060),(1330,30240126844950),(1331,8560320698775009263749),(1332,47833453846550),(1333,8449622215536330580174),(1334,563017031214735452),(1335,77077913376038259665854668),(1336,563005484932964393),(1337,309517956776590751757066608661),(1338,72846340749789059206938664),(1339,1126024165952250003),(1340,8523260544995784310824),(1341,72846488364282292471103628),(1342,35737819324454),(1343,6510313501),(1344,727939574434689301094127222825),(1345,27203930345656096844718084),(1346,8301904132363334828189),(1347,37782510923150869070675997),(1348,802222928558244474498941788230),(1349,70125667467947571225600133),(1350,119687825592454337299841097),(1351,25389729855899471700000789),(1352,68727664713757),(1353,8523726895),(1354,17114833069),(1355,1085498367650930864),(1356,13825794191),(1357,1134989028706918452),(1358,8449437548705657290792),(1359,846777896961876020),(1360,77078282130749906077515828),(1361,562996688168656916),(1362,4501446956782230888501),(1363,139650863194285),(1364,106115691372716),(1365,14362534021),(1366,6936754982421794029713),(1367,77077544414117043620905126),(1368,508966137359908943),(1369,887277853652852772),(1370,314474552969038610054706028588),(1371,56630956449865),(1372,1040455223679312073),(1373,972895730300788883),(1374,972895730301067411),(1375,9408965501208202059959),(1376,106115557081245),(1377,15053106176229601189969),(1378,8560320682276428357652),(1379,60480052568102),(1380,69827377668125),(1381,436896997912944648),(1382,8892402627247341117606),(1383,69826572320815),(1384,72846303856306410151280680),(1385,38387490413869084560539692),(1386,55617339782629798798090313),(1387,20937876514619975096159613612529664041),(1388,1013427027636887685),(1389,9408924951217289035828),(1390,6328005190341552690588798599800251839134675065161369608568836),(1391,67627347927110),(1392,38388006922703148427984940),(1393,563005485335617581),(1394,68727664943205),(1395,463901001746030615),(1396,563012082606833700),(1397,1148540514956067020),(1398,508946894631018513),(1399,140202699579596),(1400,1013431976580546761),(1401,117108525670452),(1402,463926292795432998),(1403,631421964071223004235155488940),(1404,56630687752199),(1405,1085491220154351821),(1406,1010196855121254340687550840876),(1407,9408708773487305965734),(1408,3099219652963989602310),(1409,1148548761293275340),(1410,56630687899686),(1411,77077802664043672013160598),(1412,77077913299463870181965864),(1413,1148557009375502524),(1414,77076142290418558675877928),(1415,1044962122310688903),(1416,69827377897575),(1417,1139543212379906241),(1418,1022420481855488052),(1419,463926289976598566),(1420,1139516819603095592),(1421,8892402626148500578480),(1422,9408852906269715513494),(1423,1085494519158849702),(1424,14160683078),(1425,1139543212245393585),(1426,1148550411231879369),(1427,508966136420106257),(1428,15053007084392475664460),(1429,68727664812109),(1430,1135011021691519029),(1431,495452589698654246),(1432,1031441426146295955),(1433,869299193969295412),(1434,4612194981816908029997),(1435,2515296119950599907164331102814244),(1436,9408970013605063614672),(1437,8301904132362596393012),(1438,9408875425917187055816),(1439,77077323003596328080433193),(1440,8301904132362797957277),(1441,1139543212379906212),(1442,572019282331623472),(1443,1148555358832672879),(1444,828762948696850495),(1445,6936718953624775065733),(1446,56631627399206),(1447,1139514068341473389),(1448,8523849793),(1449,131951059410985),(1450,8389402653),(1451,81922609283100),(1452,1148550412104114353),(1453,6107619398),(1454,72846304040972138493051015),(1455,8892402614602286104749),(1456,131954818285649),(1457,61964864639088882328150158),(1458,139101174472878),(1459,382846105198592005),(1460,968391031027638324),(1461,1139548160786202828),(1462,8892402623948134940845),(1463,42374030995879101583010048414406017065),(1464,65289853396422524272672821),(1465,1148550411030347948),(1466,30226466255621554296102916),(1467,2324537475457372700676),(1468,1130533264211607716),(1469,32946770778245046251143196),(1470,1085473625349718056),(1471,1148557009174143191),(1472,72846340952475784269136036),(1473,563017029201076269),(1474,3691421716),(1475,9408668240540568223894),(1476,8523358240),(1477,31133529586733149304823848),(1478,9408979010356273111092),(1479,97926681115946059326627910),(1480,1148556999710474273),(1481,508942496181780497),(1482,869299194304012321),(1483,968374534258720808),(1484,34155475169369098644045873),(1485,1148550411231887567),(1486,123616096532843496781307957),(1487,55528894382121),(1488,4685981958108189401125),(1489,34155733455309678030790688),(1490,60480052453449),(1491,563012082606710825),(1492,1148557009375412430),(1493,562985691106353184),(1494,72846562326921515114274992),(1495,563009333827960868),(1496,3136320334185749331972),(1497,508960089106317320),(1498,508960090381459488),(1499,46733808017428),(1500,31131979875570177766735876),(1501,140204712902846),(1502,77078356138427875451396296),(1503,35737752207393),(1504,76165905686913643805319208),(1505,106115355779217),(1506,463924642991120452),(1507,1837530776884428881),(1508,86321663098932),(1509,279807697290302658488111005712),(1510,495452590638030889),(1511,53332421115933),(1512,62126769381408),(1513,37480722248671019093557292),(1514,309516143240197294236300124192),(1515,53332421550112),(1516,53332421550148),(1518,1008923974744850517),(1519,508960089911697440),(1520,1787975784867209222),(1521,139104395731118),(1523,8523726903),(1524,8560320682278039560245),(1525,972894631594532916),(1526,9408812373322977894601),(1527,564565040962561218605871243316),(1528,22542538678277),(1529,38387453335714109019439118),(1531,62871559003799854209179781),(1532,7859141735599918260276),(1533,1040443),(1535,563012082741321796),(1536,69827377897573),(1537,117107988676660),(1538,118211795820692),(1539,391858251249393671),(1540,8389361723),(1541,508963389318750249),(1542,69827176046639),(1544,8449437545957482864692),(1546,463926293466570784),(1547,495452588758982663),(1549,33852284393686771224117264),(1551,33853243727977340482420752),(1552,1040453574143418569),(1554,50583239294995),(1555,1148550411231813792),(1556,999917329072070806),(1558,968391031362986036),(1559,118209782145156),(1560,106115557081140),(1562,68726255427661),(1564,463924641380319239),(1565,56631627227183),(1566,9408974517205159870566),(1567,59380540940324),(1568,14295203927),(1569,123709488275657),(1571,27203930345656096844718101),(1573,9408924972660920287408),(1575,1085494519158644788),(1576,68725651447828),(1577,7859258841836291145780),(1578,55531578957860),(1580,26391030702085),(1581,47834058006550),(1582,33853944789819433645621292),(1584,8523358267),(1585,5704687621),(1586,1148550411634589886),(1587,8781695141208057897161),(1588,56631627014151),(1589,118211795779732),(1590,67103316034428399917351046),(1592,68727664844845),(1595,4362559520),(1596,68726255132717),(1597,69826370822199),(1598,29140078370836),(1599,68725651152941),(1600,1040449725718405270),(1601,1139543212245098548),(1602,139102919041076),(1603,1085491220153868433),(1604,9408924972109151125670),(1605,454893802491289620),(1606,69826370846779),(1607,1148557009375469775),(1608,563012081533165641),(1609,69826572509239),(1611,68725986557981),(1612,33853944789827131569438764),(1613,33854018585804027250196524),(1615,131956697178180),(1616,68725986992160),(1618,68726725288027),(1619,8892375605650314944687),(1620,515045322516465967765447049350),(1621,77077913371529712034717846),(1622,67708037221178443036164246),(1623,1148548762098712766),(1624,7969961829224622252167),(1626,38386715538020300755419180),(1627,68725584339012),(1629,563009333559468052),(1630,1148550411030372524),(1632,14905473675745324285998),(1633,6936804524215376068660),(1634,463926292258414633),(1635,9408924972109419585729),(1638,1148541614467752086),(1639,65289853518002666210902024),(1640,906210194089666827543604756526),(1641,563012082606932016),(1642,213859374194732),(1643,563003284902903825),(1644,132504104681649),(1645,589329282504212405109125357576),(1648,572013781216305193),(1649,981902929958609095),(1650,85767611654165),(1651,563012082338537545),(1652,68725181227028),(1654,1139511871331786804),(1655,68726725247067),(1656,1148536116775346377),(1658,972894630654926900),(1659,9408965509455546138830),(1660,9408979020254428250318),(1661,65289669010057028514799751),(1662,7969916788280344584325),(1663,8191327264457543311495),(1664,1148549861811642583),(1665,7564011834922329342097),(1667,140204713058509),(1668,8560320698774203703348),(1669,563012082606710829),(1670,1035932929870848134),(1671,16845348956),(1672,131398552445001),(1674,53331616145440),(1676,33853944789817235360546820),(1677,463906499438460975),(1679,594283158466672309414565298359),(1680,85771907293237),(1681,463926291318824992),(1682,68010120926460533521105029),(1683,77077913394053208803508400),(1684,90719708962869),(1686,77077212210553992518533158),(1688,1076488417469587590),(1689,122608969900183),(1690,119859250946199),(1692,67626878033993),(1693,38388006895681550797955125),(1694,67625804152854),(1696,139105000104165),(1697,9335137974922451017888),(1698,563005484933226569),(1699,68727060865092),(1700,563012082606973001),(1701,1148550411634352305),(1705,62128917127200),(1707,508963389319012425),(1708,9408708775686396280992),(1710,10805321820),(1712,463918595744276548),(1713,37783064370525570580537397),(1714,1148550411030290604),(1716,6510215197),(1717,62128917127197),(1718,77077913403060406514606263),(1720,69827377766485),(1721,62128917282889),(1722,6510215233),(1723,83021651173429),(1724,7859258822041659392134),(1726,1148557009375125556),(1727,1148538315999994006),(1728,9334881264242776244252),(1729,140204712665245),(1730,69827176570959),(1731,574467049787510335894369747079),(1732,1837521980522930254),(1733,125908511531209),(1734,9408839377876499710124),(1735,454917444139032612),(1738,631422266376491898638158921885),(1741,7084410015748688412725),(1743,68725987041312),(1745,1126026915805282482),(1746,118761551708293),(1748,139104395575348),(1749,7584096273),(1750,100065961238662),(1751,1085491220154343625),(1752,972894630990553221),(1753,106115288719412),(1755,9408884439714182586569),(1756,1148555360108077278),(1757,69823350833169),(1758,69823350775825),(1759,702644564997996597),(1760,1148550411231813822),(1761,46732935602205),(1762,118761551192116),(1763,139104060186781),(1765,549493036447866899),(1767,65289669010055925983150215),(1768,8707908163812835532964),(1769,972895731106570390),(1770,6510313537),(1772,69827377504311),(1774,999917878962176135),(1775,53330676531248),(1776,53330676473904),(1777,9335137996365948010660),(1778,9335137992516717682876),(1779,118761551593493),(1780,972894630654156850),(1781,118211795853513),(1782,1126024165750628404),(1783,12885942320),(1785,62126769496081),(1786,8302034751047589240992),(1787,8855504620655411175476),(1789,118761551274131),(1790,1139543212245352635),(1791,65289853518007069492412469),(1792,1148524020133584948),(1793,8449581680389965119635),(1794,70126147164364874680680500),(1795,60480052420646),(1796,1148541614736162970),(1797,8892375604549393973412),(1798,83017289097266),(1800,563005484463366173),(1801,125352849416305),(1802,571992890495352854),(1803,508967235931873297),(1804,1135039063399170237),(1805,972894631594442886),(1806,508967236401635369),(1807,16912474204),(1808,463909248687333417),(1810,9408924972659309617328),(1811,1085491219885859022),(1812,140203706245335),(1813,4362412049),(1814,563003284903239712),(1816,67405584369311056089612424),(1817,9408924972659376775344),(1819,58337681405931764137042065),(1820,6510092350),(1821,1139543212245393460),(1822,1031448024156119190),(1823,72846340934460285912645768),(1824,4362469405),(1825,76775645023141755612676297),(1826,9408839333338694475817),(1828,30239925477403),(1829,8523358237),(1830,30239925542919),(1831,30829748465705265861550086),(1835,65289853509024612403519621),(1837,47832447107094),(1839,2089249138005804045390101610545156),(1840,1144046262788145329),(1841,110016861775403971802210345),(1843,6571780516258744250361220679401476),(1844,9408924972660920205478),(1845,137997098688541),(1846,53332488618013),(1847,463918594066391081),(1849,1842018980395655174),(1850,68725986992196),(1852,123709689569481),(1853,70126220870269782511984775),(1854,47832917008406),(1855,17114833118),(1856,6510157841),(1858,16617114660564635238629881849370001412),(1859,563000534513369133),(1860,131957436235919),(1863,70126147164364328548991125),(1864,972894624278814761),(1867,68725986828317),(1868,70126220870269782511911047),(1869,68727060791341),(1870,6510256157),(1874,1031442526463664276),(1875,1148557009375518910),(1876,15089760920264280948740),(1878,1071983720276877513),(1881,1130525566690705558),(1882,77077802650529023699435670),(1883,631425591254555267487008948396),(1888,55529028624425),(1889,138003005079700),(1891,1148557009375207613),(1893,508963389318815791),(1895,29140346839060),(1897,37783101318059662709833774),(1898,1148557009173881015),(1900,35738288988177),(1901,1148550411634647238),(1902,9335137996365679403184),(1903,1139543210634780829),(1904,140202632265851),(1910,463901001746030614),(1914,8892375591354986004653),(1915,56628540219439),(1916,495452590436966473),(1917,495452590638293065),(1921,1085491220154327241),(1922,1013428677374386333),(1923,8892344070555641061533),(1925,1148538315932745878),(1926,2576175538829833489089161882615852),(1927,2535548814156867580247910194921476),(1929,563017029335531597),(1932,563003284634443793),(1933,1013428677374091409),(1934,486444290931982358),(1935,9408884439712303276198),(1937,68725986992208),(1938,9408852905719624155286),(1939,1085491220154261664),(1940,62127776063527),(1941,69826572345423),(1944,1751948085346484228),(1947,1085491219684565152),(1950,120411020501188),(1952,123709689569425),(1954,124808865546388),(1955,6510190624),(1957,30829305680793252013326340),(1958,8523368657785120546951),(1959,8523620417),(1962,666600918867165236),(1963,5172633491494854255243294378787000),(1965,27203967239144242988359686),(1970,2656412220204165152772),(1971,8892402629996791308464),(1972,30225101070441715888963590),(1973,508967237542551600),(1974,463926292661215268),(1977,8892199942722308776081),(1978,495452587550883862),(1979,495452587550908438),(1981,140204712665116),(1982,1148524020670062645),(1983,999917878961954963),(1984,9335137994716411928752),(1987,77077913371533560258347208),(1989,69827377872951),(1991,1067459227310989472),(1992,58337533705856942135672968),(1993,68725651185700),(1995,55528894382125),(1997,8560329705974398238855),(1999,1918587497101152796676),(2002,68725181423645),(2005,68725986992193),(2008,1071984270166999079),(2009,563003285440184340),(2010,963883583378350217),(2011,140204712976606),(2012,1071984270166999175),(2013,30830929165428868883472390),(2014,3800484190580187258921),(2015,463904850171043881),(2016,463901001410486280),(2018,279805279438555332391464910852),(2019,1148557009375387855),(2020,589329282504707861550000816215),(2022,9999671349),(2023,499943544405434436),(2024,8523358256),(2025,5839044663),(2026,4686022487208381456452),(2028,69823149563942),(2029,123709488275589),(2031,1044962122512515238),(2032,98531217821736868141146180),(2033,31131795439656287464644612),(2034,53332488609865),(2035,3800484189480675614761),(2039,68726725238869),(2040,572013781887410217),(2041,968375087236694163),(2042,1035941177416278183),(2043,34156250045217882449068076),(2045,4612194981816908029993),(2046,8523849836),(2047,30829600855720029130375172),(2050,1031441426146369683),(2053,563005485268770889),(2054,3959857188),(2055,69827176489039),(2057,62129655373895),(2058,1819489987478233120),(2059,14905541204447276138528),(2060,454917444138770437),(2062,69826370871355),(2063,1031442526463230085),(2064,62126769553449),(2065,56630687752233),(2066,8389492795),(2069,62129655373872),(2071,4612194981816908292169),(2072,62126769553453),(2073,62129789599789),(2074,8523364153085176357047),(2075,454916893846347846),(2077,30829748429675369062522886),(2079,1819524072808636460),(2081,309519165776192822588979085341),(2083,8892402629996791070865),(2084,4362584081),(2085,77077323008161509486805126),(2086,563012079385419817),(2087,454910296507981865),(2088,67627347927078),(2089,69826572509222),(2091,309514329703916443748513726508),(2092,5839003703),(2094,5838921766),(2096,463924642588205063),(2098,292768064330965033),(2099,950363987329343654),(2100,53332018634781),(2105,648580475258634272),(2108,1148557008704381135),(2111,69827377619015),(2112,572025877991931983),(2115,8389353557),(2118,12214853757),(2120,1139540460714319982),(2121,139104395575453),(2127,8892375592454497632431),(2130,55528894308372),(2133,1031444175731146949),(2134,255046176790498861839869681708),(2135,1819484489450373164),(2136,69277554475036),(2138,16980082811),(2139,12214526037),(2140,1783487578738401321),(2145,3800470672084522532871),(2147,37782363340203724858834988),(2148,1837530776884445274),(2149,1076477972109123721),(2150,217707664891948),(2151,1148524020133707828),(2155,85770296336469),(2159,8523636798),(2162,69826572509249),(2169,436889300593090577),(2173,5839142967),(2174,81920394698793),(2177,1080995317645164711),(2179,9408979020804318355649),(2180,828762947891224627),(2184,9335137994714801250492),(2185,1148557008704118973),(2187,139101174472756),(2188,16040058935),(2189,8560329690577946796087),(2191,85767611670581),(2193,8781695141206782714022),(2196,7969930299079227113481),(2203,463918595274367017),(2206,9408979020801432281245),(2208,454917440850173957),(2209,9408979020254427988142),(2217,9408884439714383716527),(2218,29140413947945),(2220,1130507972356915350),(2224,8523726913),(2225,10469515297),(2227,16980402364),(2228,13355376722),(2233,1148557007093506231),(2234,9334921797192467095585),(2235,140204712976577),(2238,9334921800491338039441),(2241,3959857172),(2243,17046183968),(2244,855786745819873430),(2245,140204712648887),(2248,10469777441),(2251,7859159740101682143365),(2252,1040457422299799716),(2256,9408979020802506023069),(2258,9224371949235441213587),(2259,855785096552529959),(2262,6107619350),(2263,3099179116718851145732),(2264,1040457421293019176),(2266,56630687899699),(2268,105565935550637),(2288,1139548160047923406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e414b85e3046d 0x1e9400286ff107e 0x1d6211bc8351066 0x237c5bf828713c2) (w 0x1441c88430e72 0x2a72143c2370f4a 0xa5e5cb833b1536 0x32c044809b0931)) (q (w 0x19c6808f41008a 0x11648d28c6c8137 0x125c24a873f0a92 0xc7651784988607) (w 0x1cbc16e80bb0641 0xc0c18e84bf218e 0x6041468ef70136 0x40c41e783cd103a))) (q (q (w 0x21042f1839b1be6 0x355a04dc831107e 0x1d3c6048b990e1a 0x20fc1cd809b079a) (w 0x421c41888411922 0x1d1c817883d052e 0x282a04dc841107e 0x1c443868d1b1872)) (q (w 0x174c6748a9101f6 0x20c404d882b0177 0x20fc817883d052e 0x8dc3d287471082) (w 0x20cc0028839050e 0x3b4a04dc837106a 0x1c4c29e874d1aae 0x25bc47783950e1e)))) (q (q (q (w 0x1bac77c4237885e 0x1c3c38983cd0e9a 0x2e211bc8ef046e 0x237c35183911242) (w 0x45a05cc9eb1086 0x20ac64789210ed6 0x2e44188dc31086 0x2e646687a50136)) (q (w 0x1264120835b1361 0x3f1c4cb83650da6 0x210a08bc8df16fe 0xbcc31041498292) (w 0x20f44d48bb70aa6 0xb0425e874f0e9a 0x147c352808f0e52 0x370449c8775092a))) (q (q (w 0x3e942f1826d1056 0x2e404d883f13d6 0x41243e042878f4a 0xf34328824517c2) (w 0x60479389390722 0x3dc41f8d1b0f42 0x20c416b8b8513ca 0x26c3738c63050e)) (q (w 0x20e405c87a50bc6 0x25b442140b9800a 0xd841e142878f4a 0x15247148e090da6) (w 0x144c71942f38bc6 0x138c0e28e0b0932 0x38445ab8a068607 0xa5c136883d0eea))))) (q (q (q (q (w 0x178c19d8b970e8e 0x1e9441889eb037a 0x20d414380b90136 0x1acc3688706863b) (w 0x207418184990a56 0x62414682f31e4e 0xe441e783cd0302 0xbce18a85e316e6)) (q (w 0xbcc11d839b0209 0x2e43d2809b0e8e 0x126204dc287063a 0x26c41c40b9984e) (w 0x26e4198837000a 0x295a082c2bd1ab1 0x78c48442878b8a 0x2a32179c4330246))) (q (q (w 0x2e1407b8be11032 0x3d5a18ec2d7210e 0xeec39c917306f6 0xd8424781a286c3) (w 0x210427e88430ff6 0x3a744274365867a 0x20ec1b288bb06c2 0xd8604d8831067a)) (q (w 0x251c41d81731081 0xd8441f88350ebe 0x176c42043618136 0xaf40a643659076) (w 0x19d418982311792 0x4ac0e18a4703d6 0x433c0838aff093a 0x1bf419e82e305a2)))) (q (q (q (w 0xd861b28360829b 0x210c4188ec70401 0xf0e5de884286cb 0xeec100862d1581) (w 0xf1c4a788311056 0x20f2246cfa50873 0x402c14bc831052e 0x2bf2247c48d0e8e)) (q (w 0x169c73984990936 0x3f9417984e30ab2 0xb5c74386e7107a 0xb2c41f900b0b8a) (w 0x16841e1848f167a 0x2e02247c09b06c2 0x20f458484e3038a 0x123c8058b3d0596))) (q (q (w 0x26c1b085a10786 0x210a1b0c83b106a 0x93c41543c3929a 0x3e941e3894f1062) (w 0xaf4480448f8786 0xdcc08283f0892b 0x532082c33f033a 0x53624788311a02)) (q (w 0xc72247c0091085 0x2104648883f05e6 0x4bc6988f2485e7 0xb9c09a8e8f0ee2) (w 0x2c54189871f0e4a 0x3b8218ec5e30616 0x125e1b8874f1202 0x174c41e81c5063a)))))) (q (q (q (q (q (w 0x210441f882b205e 0xbcc082833f062a 0xd842f1814d091e 0xd920a6c8350136) (w 0x3b1c08b42f3891a 0x26c179814c822f 0x75433e80b8863b 0xe4449289ef0236)) (q (w 0x20ac0ce89911682 0x8ec165883f1b86 0x53418e85e3197a 0x89a05cc09b06c2) (w 0x2c3409a8d0d00ea 0xdc40de896907d2 0xb2c19f8445020a 0x53465e80b90136))) (q (q (w 0x1d604d83610bc6 0xacc7b58a19168d 0x26e1f3828d057a 0x4e43880131765) (w 0x20dc4558075106d 0x1dac28d849880eb 0x17fa05cc7391f8e 0x2f7c125810589d6)) (q (w 0x536420813597ae 0x92e41d8833017e 0x1d742f386a31ac9 0x468489e8fc70932) (w 0xd864188843063b 0x41a405f882b1942 0xd96125883b1066 0x2f020a6c18d0299)))) (q (q (q (w 0x5346e1882b0172 0xd9441d80751066 0x5e420b8be886cb 0x20f4006851500e2) (w 0x210c5218cff1efe 0x165c2f188411062 0x290c5c543e781c2 0x38441f88411086)) (q (w 0x1d41b28b2507ce 0x4d2070c8371066 0x3844554135831a 0x14540bc40e1906e) (w 0x2a7c0f589e082f3 0x2e1c4d18c2f065e 0xd96171833b06fe 0xdfe42180e11062))) (q (q (w 0x20c441d804f1941 0x27321bfc0e106fe 0x6f453a43e7971a 0x27541bf8832882f) (w 0x1d7c30c437f9076 0x22ac1bf8832891b 0x1d41b2838886ff 0x1ad44e384528967)) (q (w 0x7545a68ac7084e 0xb8c19d826d065e 0x178c14b8831107e 0x37cc40e42979086) (w 0x20fc05d882b0242 0x1d442185e3052e 0x3841bf86e70966 0x40ac2f886f881c3))))) (q (q (q (q (w 0x38441942979fde 0x178c6d7884081c3 0x3861bf80e100ea 0x1ac21bfc7f507b1) (w 0x18dc207847d04ae 0x95e0e285150b62 0x20dc00280e11071 0xcb413c822681c3)) (q (w 0x210c143881c84f3 0xd1c68091e0850f 0x2bac3bc432d8e72 0x32c0668e890112) (w 0xf642f4877887b3 0x27448080cb1d12 0x32c06680870112 0xa1c16485f909ca))) (q (q (w 0x126403984d4813b 0xedc1de80870d5a 0xb240cc83ed1202 0x36ac40e43b786f6) (w 0x210468083b707b3 0x1cc0cc809c876f 0x210442182870b8a 0x114e521883c813b)) (q (w 0xedc04e447d9086 0x41a4415409d9076 0x38404e883b076f 0x12ce455809d80ea) (w 0x67425cc6031085 0x20e41c484bd8336 0x38403a84b3000a 0x12ce1648e368713)))) (q (q (q (w 0x1cc2598671045d 0x183228dc33d0592 0x1d404e84d10886 0x276455838901c2) (w 0x103c4c18bed1455 0x16c468482570e4a 0xdcc58a897d0616 0x95e0e28515067e)) (q (w 0xe2616480730461 0x127c207c81f20e5 0x250c12b83891076 0x1d44208515038a) (w 0x95e070809d067e 0x20f4221c5c51381 0x21043af8947093f 0x95c41d80e1013a))) (q (q (w 0x165c6808af0813b 0x22ac03a809d0bc6 0xacc542409d906e 0x1e0212bc19d07de) (w 0x1ec45e787e30efe 0x2ed2268c187020a 0x179c65e452b8b92 0x152676f8499126a)) (q (w 0xedc2a48d631085 0x1b9c22f88311076 0x1d40a082cb1c4a 0x20e22a4c0e1013a) (w 0x80a2a4c549216e 0x7dc118822900d6 0xbca0fbc2cb0282 0x3842a4809d062a))))))) (q (q (q (q (q (q (w 0x7c04f819a8407 0x1d422f82031156 0x20dc070809d0dce 0x1b7446b81f6813f) (w 0x1b9c063833f0596 0x2c6c0be41f788be 0x30c43698a270e12 0xdc41b9911715b6)) (q (w 0xb2c19f81f702fb 0x38404e809f0282 0x13a4220407580ea 0x1f743c68f2900c6) (w 0x4743c4877b1e96 0xe6c6f98039124a 0x20ea01cc40514fa 0x1c942c24063829a))) (q (q (w 0x186c11f89a313f2 0x7cc2868fdf22a6 0x141c3288f68813b 0xac1c3816d0486) (w 0x3dc0d382f10c7a 0x1b7c5c289e501e2 0xb5c6e1882b102a 0x143430f824b1062)) (q (w 0xe441e402b80ea 0x1431f88351062 0x1d245398a4a8073 0xac01c8840813f) (w 0x2932015c83300ea 0x2742f1884304da 0xac03a850d133a 0x1f1437840398496)))) (q (q (q (w 0x126433f85a3011a 0x1ad441586ad1242 0x41e425488f1077e 0x210c1fd88df16fe) (w 0x210422985e3107a 0xac03a8039106a 0xae00288390496 0xfac2a584870019)) (q (w 0x2ae4224898d163a 0x158441c80398b2e 0x92c00280750056 0x23653e889a8057) (w 0x23453e86331125 0xd340f981d50a42 0x23603a802b127a 0x126454b808b12e5))) (q (q (w 0x22e39c8fc71c52 0x1d429086cb1086 0x28b43f68a4a813b 0x27a070c7471126) (w 0x133445988cf07f6 0x27e16b89e5170a 0x243c6578587066d 0x7cc1368e690cb2)) (q (w 0x23404e809f01c2 0x1d401585210d96 0x29941a0831e811b 0x22b416b85c51d0e) (w 0xd3449e81d514f2 0x27644f80750056 0x27e7e38d071605 0x229c80586cb115a))))) (q (q (q (q (w 0x23444f88a5013a 0x226a046c0750056 0x7542908a7d0116 0x1b2c0468acd03e6) (w 0x20ea045c0750056 0x1b9c04588311ac6 0x1b2c56681f308be 0x20cc03a802b011a)) (q (w 0x14bc713408b9156 0x178c6dc871b1672 0x22c455808d8e86 0xae03a802b0a42) (w 0x210c889837914a5 0xcf4416871f05d2 0x22e01580751062 0x20d442083d11079))) (q (q (w 0x6fc114409d8a1a 0x243c36c89f9057a 0x419c391800d013a 0x7cc41686fd1fe6) (w 0x1d441883bb067a 0x22e41d808b0056 0x27600984fd1f89 0xc8c4f781751745)) (q (w 0x47404e40e185ae 0xe444f78651124a 0x3dac5ca8d52829b 0x444c0a68a5f0d6a) (w 0x210c01580750c7e 0x22e41a88410116 0x20d40458ce71081 0x1c8c303408b9076)))) (q (q (q (w 0x15842248831105a 0x1d4015808b029b 0xfb40cc881c83ef 0xc7c281828d0722) (w 0x1ad40ea86f10de6 0x459c33f8c670cb6 0xb5c42084491b8e 0x7dc4219113223e)) (q (w 0x1d4045802b0ac2 0x1d40a6802a83ef 0x80e0ba85fc829b 0x248c0ea8323063e) (w 0x53423e82d70b8a 0x22c42081f70e8e 0x22e455883b00ea 0x5363658e2914dd))) (q (q (w 0x441c2728f231085 0xb2c290883b1896 0x22e01580750116 0x20c4416871f157d) (w 0x1d4015808b1156 0xe62b0803883ef 0x210441a8d491079 0x24421850d05e3)) (q (w 0x22ac01c886703ee 0xbce03a802b0116 0x2494121811d1ed1 0x29341c889010ca2) (w 0xbc46a4861b0a5e 0x210c16b8841106a 0x7dc43385e30012 0xac04588ab0072)))))) (q (q (q (q (q (w 0x210a015c2f300ea 0x22e015883106ca 0x7cc0fbc26d065d 0x20c4171833b05e7) (w 0x22e045802b00ea 0x18e433f83f311fd 0xd0630d81c50c6e 0x3a3c12082e5061d)) (q (w 0x186c62781c50fb6 0x275430c43658a42 0xac045883b0ebe 0x1ac038800c86f3) (w 0xd062868340870f 0x21021dfc9c11079 0xac03a8341093e 0xd0641d83790b8a))) (q (q (w 0x1b2c1bcc09f1085 0xd044198fab07a3 0xfae455883b00ea 0x1f6c6db80c10481) (w 0x313c0e286e3105e 0x3064bd85210c36 0x3a3c25b8df70625 0x14340e286370c72)) (q (w 0x532220c33f0c36 0xb2c3658521152e 0x1d41f5834108a7 0x178c7db43419156) (w 0x1d41a0884307d7 0xe4408d8654890f 0x1c940ea831f0646 0xc4411582d50e3e)))) (q (q (q (w 0x94412d8421004a 0x18e474784b70d62 0x186c28681c50c6e 0xe4178425b80ea) (w 0xfac243808b04b6 0xac03a85e30072 0x2ea2045c8ab0682 0x8641b2425b991e)) (q (w 0x1d0c1a683030182 0x6040b4837e8183 0x1c0433f88c312e6 0x9741ad83530a3e) (w 0x2ce438086e10636 0x285c24c851f152e 0x23412d88430182 0x22c36585210e86))) (q (q (w 0x22e1a0802b00ea 0xe422082f1128d 0xd0404588ab10ce 0x20dc03a875f0056) (w 0x2a3c52287968057 0x108c01cc0170206 0x10c44058f4a80eb 0x4c493905d0756)) (q (w 0x12c02a80ee8117 0x186c2868fdf10ba 0x301c81d405583e6 0x2b9409490250e1e) (w 0x3862060c6811a16 0x345431540ef896e 0x63445c8bd710d2 0x3acc3ba4129826a))))) (q (q (q (q (w 0x39141c8811b084e 0x28da0b4cfbf1dda 0xcb441e42198866 0x18c41988351fce) (w 0x5fc418425b8056 0x20740cc8b6284bb 0x450c744827d1056 0x126441883bb1daa)) (q (w 0x9742f48e9d1b56 0x18c12d88331a02 0x2f5c21e4063907e 0x1040b98175020a) (w 0x126435a849b0796 0x5a41c885e914be 0x20e46808fbf1dda 0x20e4031883f000a))) (q (q (w 0x18e420802b000a 0x18c41a8ce71085 0x3c2c23b80ca82e7 0x270a065cd7f08ea) (w 0x3a240658c2f00de 0x1cfc43787791786 0x3dfa065c1990776 0x1a400685bb08ee)) (q (w 0x4b40db425b80de 0x1264044851d04f6 0x32e0cc83bb0196 0xa0a12ec3bb036d) (w 0x2fdc06282c31d12 0x144412e8c2f0106 0x66412d80cb0926 0x2a648c48bc28197)))) (q (q (q (w 0x322062c0c5019a 0xbac19b8a990436 0x3140378069001a 0x15fc67e40c58776) (w 0x2240628c2f0b0e 0x179c2fc849909ca 0x20740cc80cb0bd2 0x210c2e28a5706aa)) (q (w 0x92c03181731062 0x6a44ad40639156 0x17f46c489791ce6 0x5d40828bdf17ae) (w 0x3efc77683a50756 0xac41f82d71c9a 0x109c4aa406380c6 0x3162c5858f0e3a))) (q (q (w 0x2102065c0f71849 0x458a031c83b00c6 0x1bcc1e9867f1242 0x275c46f86b50722) (w 0x33615388430bc6 0x5ce03188330056 0x387427481211069 0x20743438ed31fee)) (q (w 0xe541cf9163052e 0x421c5e882a71c56 0x20cc2f1904d2042 0x5ce031802b02e6) (w 0x207210dc3c300c5 0x92e41e88350c5e 0x9760cf8bc31a49 0x3a2412e84bd0495)))))))) (q (q (q (q (q (q (q (w 0x1d040db8777185e 0x34042f18abf0776 0x86c7fd874700c6 0x5ce418802b02e6) (w 0x5ca10dcae71dd9 0xac03185e302d2 0x18e455883f1082 0x11b20b9cbe11035)) (q (w 0x92e274805d085a 0x2e1417a85550131 0x1154006409985ae 0x1cfc24c91a51e16) (w 0x2b0c787425d8932 0x17e43c484eb09ee 0x2d416b8e4d19ce 0x166a13dc5c50196))) (q (q (w 0x1f843ca42838e5e 0x5cc73985530f6e 0xeac05642c3970a 0xb5c0eb82730526) (w 0x1e0460487b6815b 0x155457443038196 0xc0c1618c8b035e 0x455405a8e4d015a)) (q (w 0x2642fc42c385ae 0x210a04cc4fd01c2 0x18c070c13514b2 0x20c3668f908607) (w 0x16ec4fb800d0932 0x27da196c19904b6 0x179c24c83ed053a 0x7f454c8ac1065a)))) (q (q (q (w 0x198c36b86d903aa 0x6642248ead1246 0x20ac41a826d08fa 0x20c467382871066) (w 0x3e943a38063026a 0x4d641d83030056 0x4d4031827b01c1 0x4192070c83b0056)) (q (w 0x38442041358736 0x2afc004883081c3 0x237c1c890211066 0x210c01580e10e72) (w 0x484125883484f7 0x207414b81731da6 0xe7c1ca90cd22c6 0xf345e88e2b210e))) (q (q (w 0x178c153904d18c6 0x48613d802b01c2 0x1b6450c841d05e1 0x1ddc263898d185e) (w 0x2afc1dd871d036e 0x178c03188311066 0xb0c090827b01c2 0xac031863f04f6)) (q (w 0x2d1a031c8ab1082 0x7741928f770722 0xac05f8bd081c3 0x484031848c8243) (w 0x6de7cf8fb28243 0x3fda13dcfab0241 0x29b45638b170e5e 0x1047b2429796ea))))) (q (q (q (q (w 0x3ddc1e58fc101a2 0xa5c7f786e90dde 0xd9c7d9855717e2 0x13dc27e85c503ba) (w 0x304441540418a06 0x41c221883d030e 0xa7641886f505c6 0x48413d88331942)) (q (w 0x13ac020430380c6 0xc0c2e2883f0bf2 0x381a020c1210056 0xcb665d8fb30dd2) (w 0xa5c3cd81010aad 0x58c09b80ed178e 0x22419680f117e2 0x61c0ee882b06e6))) (q (q (w 0x126c3a38287053a 0x17e427585c50302 0x20cc41f85c519ce 0x9ec0208aef0bfa) (w 0x4842e2802b00c6 0x157437789068083 0x14e427e85c51976 0x155a076c4eb1f66)) (q (w 0xd473d8bb107e6 0x75436c8bf103fe 0xc544918ead0cc6 0x13dc0768835077e) (w 0x17e427284fd09d6 0x4842e28747050e 0x10602083030056 0x3b60858b4b0621)))) (q (q (q (w 0x1eda020c0411075 0x40646083a50756 0x384085c4270945 0x31408d85e31342) (w 0x13c1ea40c58bc6 0x20cc070c2a71062 0x4de031802b0243 0x18c09b879d1061)) (q (w 0x20c437a824e826f 0x1b5c2278b0682c7 0x2404430424f8bc6 0x3840b1883284f7) (w 0x38603180410056 0x37d455c80ab0931 0x33430c40ab8b2e 0x20f2066c02b0ebe))) (q (q (w 0x20ac01385d30a5a 0x3844188843106a 0x18c020813707d6 0x4082070c0410336) (w 0x2f0c40e41378736 0x1dd41f6862f0e82 0x2cfc8178391107a 0x178c41f8843106a)) (q (w 0x20cc1b981638056 0xac0708063026e 0x1040cd80410c1e 0x33405d8832850f) (w 0x125a05dc83f1056 0x20ac06681630ba6 0x18c05d80090bc6 0x66c143804101c2)))))) (q (q (q (q (q (w 0x28bc12e40bb8082 0x382066c5e3049e 0x58e419802b026e 0xaa4593862f1349) (w 0x3c41fe89b2849f 0x46c0a388c10642 0xe441218385019a 0x42c4127881d1676)) (q (w 0xdcc0a9875f106a 0x3842f1816304f6 0x18c02080bb0056 0x2ec02085e30156) (w 0x3d407d83e28157 0xa9c8108ce90732 0x3362e98e9b1812 0x19fc1f98b790e4d))) (q (q (w 0x2a8c520855d0a6a 0x3ee2e980f105de 0x182c213805f16cd 0xc8418f8591023a) (w 0xc420b1c2d50e4a 0x8f430d81c901f6 0xb54706816281f7 0xe44296883d01f6)) (q (w 0x9ec24b89691676 0x3a6c40e80cd1066 0x210c2e9824f1812 0xc542f188351056) (w 0x2ec07083eb0056 0x66c05580630082 0x2f4441940ab8082 0x2ee01580ab0302)))) (q (q (q (w 0x1be4794801b0d25 0x3024109821515da 0x2d4c40e8b610ba6 0x88c41a89471056) (w 0x1d7c05d819d033e 0x2ac015804100c6 0x36341b88a9e8157 0x20c437a82e3020e)) (q (w 0x42c72240cd8bc6 0x3862f1883f19ee 0x384224835d2095 0x18c2a780cd062a) (w 0x2ec05585970056 0x312020c8410082 0x10441c40638b2e 0x8245324041800a))) (q (q (w 0x336c5c289e50792 0x2ae27e8f6b0d6a 0x40410587cd1ccd 0x2e148d7811d14ca) (w 0x134430f861b0156 0xb5c8aa8e4d0026 0x2ae27e85f90b92 0x2792020c041106d)) (q (w 0x2b423c880b086e 0x299410389e48177 0x49c73e40c5824e 0x372c51a86f2819b) (w 0x15e432184350c8a 0xe001853f03d2 0x1e0417b804314d1 0x316448a40438206))))) (q (q (q (q (w 0xc02140018002 0x1fac52740038f5a 0x20aa021c1ad01fe 0xd8441d80e19d3a) (w 0x3ee00280411072 0x12644198edf1055 0x2eec7e385e71d3a 0x210c00280411072)) (q (w 0x6341ea41019076 0x343c18d410b9076 0x34647f28c9882c7 0x1d447c984a70352) (w 0x17146318e75210e 0xac2e28a710337 0xf7a0e4c0410dce 0x20c441980411aba))) (q (q (w 0x42c0e482078b8a 0x2baa085c83b01f6 0x7265dd8fc71a0e 0x1d42104c4a718b9) (w 0x9762e28e75109a 0x2d3458b9019016d 0x7745e68cc50c2e 0x9ee0d489e4816f)) (q (w 0x20e4143c1c91085 0xa5e1c88041000a 0x32c05a803716ed 0x299410982d722aa) (w 0xa0c06591550c16 0xa762e280b505ae 0x1e143d381bb11f5 0x1cbc40188071a32)))) (q (q (q (w 0x1d445248c590e22 0x31443a78e7504ba 0x31642ae41bb8b8a 0x13b403242a98fd6) (w 0xc240ed85f90f1a 0x23ec10782150f0a 0x1c4439783fb0c46 0xaa43a78e750ea2)) (q (w 0xc8a177cc350b8a 0x6ea16fc2df01a2 0x3aa20ddc29d05de 0x10245ba87d309da) (w 0x76c2e285f908ce 0x129c124820f042a 0xaa473a90870ea2 0x1a3c5d742498b8a))) (q (q (w 0x17140dd82490356 0x42c01580410dce 0x173c62e41bb852e 0x20ea124c74f0e9a) (w 0xe3c1ea41bb8376 0x20fc4de8834852f 0x126428f8296853b 0x37042f187750e7e)) (q (w 0x22ac1c880410376 0x18c43338a14852f 0xbbe29286cb0636 0x7c162845f16dd) (w 0x1b9c015889b115a 0x264441543038082 0xc263a785d31066 0x20cc3f2899106a9))))))) (q (q (q (q (q (q (w 0x1dd439f84990082 0xc8e46f85e31b82 0x1402088390722 0xc2214bc1bb052e) (w 0x1dd439f84990e52 0x1441c85e31b82 0x237c42183098082 0x1414b839b1072)) (q (w 0x2dca0ddc3910376 0x377c41d42978bc6 0x66a1a0c1bb065b 0x10c1418bb913fa) (w 0x1b9c41f85c50196 0x1040b1802b0082 0x40441d82070b8a 0xd9c0db40438682))) (q (q (w 0xaa47e081dd006e 0x46c75a41b78b8a 0x388419286b5084e 0x1dda1a9c1dd058e) (w 0xd565dd8353187a 0x1021adcea71085 0x32c305435d850e 0xd862e289ef0506)) (q (w 0x1041a98c65107d 0xdfe0dd80430056 0xe1605a83611075 0x130c320846515b9) (w 0x3f040ee82c71c42 0x58c41f438f800a 0x171415485f9071e 0x6ec02086e70ebe)))) (q (q (q (w 0x17a424c849b0056 0xd741bf883b0bce 0x24d465e40438086 0x22b20b1c0411066) (w 0x212a1bfc89b0776 0x20cc1dd8edf1d3a 0x3f1c0b185e70932 0x58e41d804106fe)) (q (w 0x222a1c7c0430682 0xeec418439984da 0x6ec1c783cd0732 0x244c334438f8086) (w 0x3b040cb434d869a 0x3efc02088e1127a 0x275c42141978056 0x65e02081970d96))) (q (q (w 0x22a44eb86b5058d 0xac3af89471086 0x65e020819707a2 0x1040cb876f06f1) (w 0x155c31187f0832f 0x3d4388813f1e26 0xc7c10783671546 0x3f040ee8e21036e)) (q (w 0x30d44ed40f58b8a 0x4740918cb71fca 0x1714508889f114e 0x32ac48b8cac836f) (w 0x10407a883f0d96 0x46c01581bb032e 0x2d642728b5e81eb 0x20cc2fc84991202))))) (q (q (q (q (w 0x3d42f485e70ede 0x17141c282a91182 0x10c0dd8041032e 0x20ec1a0838f0056) (w 0xd72021c0051072 0x65e0028839032e 0xd76020831b107d 0x1dbc1a68acd036d)) (q (w 0xd7407a883f1202 0x247418f81d503ba 0x9ec3a787110e52 0x6ec0cb85c50552) (w 0xd0441c80430486 0xac18a80050082 0xf32021c83b0216 0x1b2c18140f58376))) (q (q (w 0x1045dd82970eee 0x45c419410b8bc6 0x45c1bf810a822f 0xc8c020410b8082) (w 0x141918838822f 0x6de02180f50082 0xef416282050af5 0x10441983bb1202)) (q (w 0x42e0858fa50056 0x1f94102c0f51065 0x20e40db810b0bc6 0x10c07a80050082) (w 0xa5e2f187e6836f 0x20e42f1830906a9 0xaa6020802b000a 0x24046a583bd0cad)))) (q (q (q (w 0x20fc3658743040a 0x6dc18a8b3f0552 0x1402180f51072 0x10e0dd80410056) (w 0x3d609f8f1318b9 0x4fe020893d1085 0x209473a8c090411 0x10ac23541b78b8a)) (q (w 0x40342558c99041a 0xa6c8128c090a8e 0x1c3483041bba10e 0x6ec3db824902e6) (w 0x5ce631829b051e 0x187c37381b71075 0x10409f829b051e 0x97209fc02b0086))) (q (q (w 0x4020dbc7851006 0x1b9c0db410182c6 0x30240218c7f0082 0x414441f41638b8a) (w 0x98c13485c50e9e 0x66a0b1c04302c6 0x187c0b1419b8dce 0x4fe41d813f0202)) (q (w 0x212c7f380b91119 0x2e644b88951136 0x6de46d831d10ad 0x1c5416c8401166d) (w 0x1b9c0d78b9f1026 0x10c015828f0082 0x10483480b9036e 0x1dbc1f340b98056)))))) (q (q (q (q (q (w 0x724683809f0932 0x2e404fc8431f8e 0x4fc30e80411076 0x3eac41d40b9878e) (w 0x29c40b140b98172 0x20ec10385c50056 0x1441c80b90202 0x40609a802a8173)) (q (w 0x40442189ff1615 0x40404f413f8082 0xf1c020813f0c3a 0xa1a04fc0b91156) (w 0x20e405c81970722 0x27e0028041013e 0xd84305820314c9 0x31fc05a82830196))) (q (q (w 0x13b457e41018b8a 0x17e460d87bb09f2 0x4fe2e28c7f074a 0x1c4438b82dd01e9) (w 0x3d409f831e81eb 0x171463f81dd1dee 0x406429d8a2081eb 0x3d461a8617016e)) (q (w 0x3eac41f81dd1dee 0x1b9c3af85c518fe 0x20ec01580430082 0xf4404fc0b9013e) (w 0x23d45ee40b78082 0x2dc4218739026a 0x2de01580fb000a 0x2dc0cb839106b5)))) (q (q (q (w 0x2de07d8041013e 0x17e424c84e51759 0x199c41a40b98bce 0x6bc5d7867f0e06) (w 0x1b2c146819b2016 0x10c05b85c5013e 0x3eac10380410056 0x1ca43a540f5816e)) (q (w 0x11c405c867f0eea 0xa3433085cb069a 0xc542e2809f0d96 0x2dc07a81011072) (w 0x14020802b0086 0x331c333814c8173 0x20f48058833106a 0x1047d588390172))) (q (q (w 0x20ec05b8005013e 0x524421896d013f 0x1b2c3a18656816f 0x321c42740b98476) (w 0x27c2f180411042 0x209c643885881eb 0x10437380f502e6 0x27c2f18043054a)) (q (w 0x2c9405b8fa50056 0x207207ac09f0082 0x3ee1be825f010e 0x174c60487290491) (w 0x3ec136882b0eea 0x157c14d828f0dce 0x20c44f5869f0bc6 0xa3405b82a501ea))))) (q (q (q (q (w 0xac04f80410086 0x321c41540f5907a 0x1046a285d3103a 0x27c05b8043054a) (w 0x1bc65440fb8056 0x20747bf800d010a 0x14942cb8cff0a9e 0x27ac11d80fb106a)) (q (w 0xa94020828d1062 0x27c2f180430056 0x9b4418408581ea 0x178c3658777016e) (w 0x2160428041013e 0xe4c21590c71a59 0x77459f8e450722 0x178c14d828f107e))) (q (q (w 0x10c0158085016e 0x18c41a40f5813e 0x27c04280f5107e 0x1cd438340638056) (w 0x197c22784990a3e 0x1c6c3948a1904fe 0x1d0c6dc80b90eee 0x10414680630d96)) (q (w 0x27c2f18043016e 0x18e4558085062a 0x20e414b810b022d 0x27c002804100c6) (w 0x2cfc1c88308810b 0xac04280b7107e 0x27c00280631072 0xeec05c8cbc8057)))) (q (q (q (w 0x20cc2f186cb0eee 0x18c41c8043051a 0xac04f80050082 0x2eac13282668057) (w 0x10e71c839507aa 0xac41b4063831a 0x21614782668057 0x21204fc1af0165)) (q (w 0x6346f08c770152 0x1d0c51f8498810b 0x46c1da40b38d96 0xac2a187bd0b16) (w 0x20cc4ea883a816f 0x1f445c740b99062 0x16542a182f881eb 0x4066f5849881f7))) (q (q (w 0x402085c8d91069 0xac2828cf11a02 0x3fd40298590822f 0x348c63c8266827f) (w 0xda4418414998ee 0x53601585930a86 0x150c0a68da5185d 0x5360158593199a)) (q (w 0x164c2a189290d55 0x1aa20b9c02b02c7 0x65e61782e30676 0x53608b814d02e5) (w 0x2daa0b9ccf91085 0x210c2498739068e 0x31aa0b9c14d02e6 0xfcc5c2819b81e2))))))))) (q (q (q (q (q (q (q (q (w 0x1eea0dbc02b147a 0x78432283a52066 0x124408d8a65124a 0x6dc213842b0b22) (w 0x150c2fc85c90b72 0x20ec41f84fd0056 0x5cc41888351082 0x164c05b8830836f)) (q (w 0x42b205bc02b036e 0x334c5718d57204a 0x407c41e86170d02 0x16e42e6882b021a) (w 0x27d20dbc4fd0b92 0x1b40618ac103d6 0x61c40e809b1056 0x6dc3008a570302))) (q (q (w 0xcf41dd8301001a 0x5340bf88430dfa 0x210441d84fd107e 0x26e01580b7106a) (w 0x1c7c198845b0ac5 0x136451e877907e6 0x1352061c543084e 0x20ac164806d0106)) (q (w 0x295c0c08187103a 0x16ec00681b70c02 0x20ec27e809b0186 0x20d437e833d0776) (w 0x5340bf88431082 0x16fc01580b7107e 0x53401580b70776 0xacc4808af68107)))) (q (q (q (w 0x12c3b1409b857a 0x1d8a025c4591fea 0x12c2c8813f008e 0x7143a2883c816f) (w 0x30e173830f034e 0x164405b8c03025e 0xac2a1809b0096 0x210419f875f128e)) (q (w 0x3dac03d83e08097 0x11c3b1828d0592 0x11442c88053009a 0x13619f802b0a86) (w 0x20ac80f85cd077d 0x30c00681c310d6 0x20ec025804d1806 0x210441a833f0056))) (q (q (w 0x1d7c0a68083128e 0xb4454f81068097 0xcfc265804b05c6 0x12e015814d0106) (w 0x1262026c0fb1085 0x16540a2812f1332 0x410a03dc02b19e2 0x20c441f882b0b9a)) (q (w 0x37740b9807b1082 0xac61485430b2a 0x26144f8407b8096 0x3ec03d889311a6) (w 0xac62188410b2a 0x1454117407b8096 0x34b44ec81d5107a 0x210c41f882b0b9a))))) (q (q (q (q (w 0x1624213809b01f6 0x20ec19e83bb0a86 0x310c08b884100e2 0x30a403d8c2f1b62) (w 0xac025859519e2 0x1cfc30e8dec80f7 0x30b408081191306 0x33c46ee858900f6)) (q (w 0xac2a1804b0b2a 0x1ee4ea88328097 0x368c03c835f0b69 0x1a0441e850d0c36) (w 0x90c81d40798cfe 0xe4448089ef0ca2 0x1bc435a82730ef2 0x18fc2a18079204a))) (q (q (w 0xac610883509fa 0x42ac3088c6a80f3 0xab423640838a1a 0x8e480987bf1aa6) (w 0x409437882730d92 0x26e27e868119a6 0x286c04d80831079 0x1e438d87290e7e)) (q (w 0x210c1e3863f0ebe 0x12c610883522ee 0x1e3a03cc8410056 0x2494532839103aa) (w 0x1b5c22785910236 0x3b0a041c02b0a86 0x20c03c409b8836 0x20ec02580b91062)))) (q (q (q (w 0x158c258860880f3 0x20c44928391098e 0x46c02585430b26 0x1e60158079199a) (w 0xac0258c2112cd 0xcdc22a899a816f 0x30e0f98c2f0b22 0x2de41980b71075)) (q (w 0x3ee41d86fb1065 0x89c010802518d5 0x1b644fc82bd037e 0x20b406189f50e46) (w 0x150c05b83bb067a 0xac03c804b03e6 0x2de07883e48043 0x1a0464f83f30ad6))) (q (q (w 0x267c4208843107a 0x3334617896d0056 0x12c03c80210b26 0x2acc41e40218056) (w 0x2bcc0d381c518d6 0x1e6420833f10d6 0x13f441585cd1cd9 0x1d7c4a380c39082)) (q (w 0x12c6108021106a 0x251c41d80790056 0x84015875f0172 0x3408881968203) (w 0xcec5cb8ff310ee 0x7d47cd410783e6 0x41c0b18100829b 0x86015804b0042)))))) (q (q (q (q (q (w 0x5144c1899919c5 0xb02025c5951b62 0x5ec41e8b8f09ca 0x1f7c3f1880f0f9a) (w 0x1d7c7168d151b3e 0x406373802b0aa2 0x6040c584db1039 0xb2c213883f0202)) (q (w 0x29ec694816a820f 0x126469a86a5011e 0x1dd43bb873f0da2 0x164408d89250722) (w 0x210c4188835020e 0xac73f854306ee 0x41e0108cbd047a 0x40641581870201))) (q (q (w 0x20ac0c383a504cd 0x46c4928a6504d6 0x20fc08084270b22 0x41c4218831106a) (w 0x90c0158e7f0a86 0x20c2080c021197a 0x1cfc3ba8391124a 0x3bd42c4811b19c6)) (q (w 0x4040a085951852 0x2e41658cbd1076 0x40601580210a86 0x41e44d89d51159) (w 0x18e44680631115 0x114c73f810700f6 0x20ec0158c210042 0x1d45c241018202)))) (q (q (q (w 0x1d641989e51d2e 0x1622083ce7f1085 0x150c2ca8ddd18a6 0x1b4409f8226828b) (w 0x1c7c006877100ce 0x21ac18581a30222 0x6f4519897f161a 0xb2c65e833f06e2)) (q (w 0x840a285430172 0x286209fc02b0202 0x1b2c3ba8caf0fb6 0x1c7c3ba41638ffe) (w 0x6f48dc837d0622 0x3a5c4258af302c6 0x114c421888b177e 0x4fc01081011cfe))) (q (q (w 0x114c03d41018056 0x20ec09f81010042 0xf54122807480f7 0x407a080c83113ca) (w 0x10c41a410d821a 0xd3a09fc107017e 0xc5441984391cd6 0x8d464c902482c7)) (q (w 0x41c09f816282d7 0x4fe41d807b0042 0x139430085cd1055 0x14a40c188431076) (w 0x12c20a80710912 0x37742c48f7f001a 0x150c09f81410b2a 0x1ec01580211cfe))))) (q (q (q (q (w 0x32bc1368842827f 0x1b2c29081f30cb2 0x1ec0108e7f027e 0xc3c0e18c2e827f) (w 0xcec1718c0304b2 0x1ec09f8445172e 0x23203dc0210056 0x2e6c52a408d8a42)) (q (w 0x1ec6218593011a 0x8601585430042 0x84418821b107d 0x8409a883280f7) (w 0x45dc421408d9062 0x20f2046c07b011a 0x1544055813f974e 0x23441a80210056))) (q (q (w 0x1ec0158c211062 0xcb203dc83b1082 0x387435a87790722 0x20cc39c84fd054e) (w 0x2360108843106a 0x1ec046817f1085 0x134015408d9082 0x134046883a809b)) (q (w 0x19fc3fe8718809b 0x40940d381ad01ae 0x40348c1872f05b2 0x2e3c18383b2811b) (w 0x20aa055c02b0aa2 0x30bc1338187021a 0x1f4c05584270b22 0x176441e808d0f76)))) (q (q (q (w 0x163441f8ffb0432 0x13f41d385430aa2 0x236010802b106a 0x20f4055c61b0cc9) (w 0x3f8439b83f30d02 0x1f8c3da87d91012 0x13f42958d9f020a 0x27ec63540d78c7e)) (q (w 0x109c22a8a3d07e6 0x23f2082c5430b22 0x107c33241639472 0x465a0b9c5430c36) (w 0x5cc2c188851582 0x30bc4fd81630b02 0x20ac40e8105025a 0x35c0c081870316))) (q (q (w 0x842b685430ebe 0xeec046802b106a 0x210403d804d0a0a 0x28ec0788162811b) (w 0x30bc025882b0b9a 0x2342ca8c290b12 0x1ec01580210a86 0x1e4a025c83b009a)) (q (w 0x20f416f81d503ba 0x2e1474b8ec10072 0x9ec015855113ca 0x3c42588c6a8073) (w 0x20f43528c8b0e0e 0x20c714834d0932 0xb1441f86cb18ca 0xe44198cbd02d2))))))) (q (q (q (q (q (q (w 0x12c010802b1062 0x38b444c4039820e 0x34546cf8c7707aa 0x20cc03dc0bf009b) (w 0x20d4041c021020e 0x40341488978811b 0x69c68a8d9f042a 0x29ec0c08223103a)) (q (w 0xddc04783ed1ee6 0xb1412189bf1056 0x126441a86a50936 0x1ddc394873f0da2) (w 0x23465e83bb069e 0xe40258021020e 0x23674b882a8073 0xb447e408f9066))) (q (q (w 0x12c01080390b2a 0xd4a01cc83b0056 0x24042158979074a 0x5b41f98087147a) (w 0x17e42dc85c916d2 0x8427e85d9074e 0xac57983730302 0x354c010824f103a)) (q (w 0x36b2025cd532322 0x9042c88aaf03f6 0x21c51e8425084e 0x2fbc0b683f30c36) (w 0x6042a1816716d2 0x20741b9802b15e6 0x12c6a9883f049e 0x354c8c880211062)))) (q (q (q (w 0xe405c81071082 0x214419404b906a 0x21601081071062 0x43cc40e8199028d) (w 0x2bcc0108b6907e6 0x20fa05cccbd0056 0x288c35a86cb058e 0x180413384e50756)) (q (w 0x2e441585cd1812 0x1f9465e82c50486 0x21c08740218042 0x62c0c3881d1056) (w 0x8ec01580210302 0x41c01c8085197a 0x30a010c8350096 0xc5404187e500fe))) (q (q (w 0xe408381450042 0xac0a288350056 0x4ba010c83b0072 0x150c49485650aea) (w 0xac0108ccd0b26 0x33340958e1a8073 0x842c985431252 0x3dea010c02b0072)) (q (w 0x27545c84039830e 0x210c68388411aa6 0x12642f1883b1062 0x12e01085e90bce) (w 0x1c8c1748a95155d 0x462c2be857f066e 0x30bc5b883368107 0x15946d28f4d13f6))))) (q (q (q (q (w 0x462c08b81f30106 0xac2a18d07005e 0x17a42f384990bc6 0x42ac635402f8042) (w 0x12c01788428107 0x341c4a180fa805f 0x17a42f384990bc6 0xbe01788430042)) (q (w 0x402025c0631125 0x20cc41d80bf17aa 0x117c017804b0aa2 0x12e01580210bc6) (w 0x40c81287990f6d 0x1a046858b8504c2 0x246c41e8ac1019e 0xac2a880831a06))) (q (q (w 0x17a42f384990112 0x4c7e6882b0042 0x6040c58187103a 0x20c441d88411aa6) (w 0x12c01780210bc6 0xef411283ee80c7 0x32414480a50e12 0x2240b28199008a)) (q (w 0xb2c740881d0a46 0x21e8c88216810b 0x17a42f38499010a 0x12c031802f0042) (w 0x18e2e880208097 0x178c282404b8096 0x7ac7f940b98042 0x224259891b1582)))) (q (q (q (w 0xcf40c0818b103a 0x179c24c89fb1aa6 0x210437e80210bd2 0xac02580b90776) (w 0x20ec017808708be 0x10a05cc0210bc6 0x842f18833017e 0x10e2021c063005e)) (q (w 0x19cc0318181192e 0x2e402182cb08a6 0x10e017804b062a 0x12e01085e301f5) (w 0xf52031c5211a4d 0x12dc031883f0292 0x20742728c6b059a 0x20ac74085ff15e6))) (q (q (w 0x20cc41e818d1d2e 0x10c025869d005e 0x842f485e70932 0x842f1883b0056) (w 0x61c03c882a80c7 0x10c01788411aa6 0x20aa03cc0630056 0x6042fe85cd010a)) (q (w 0x1264017807915b6 0xcfc01085e90bce 0x178c41d804300c6 0xe4421402f8042) (w 0xa2a01cc04b11b2 0x20fa021c4fd074e 0x20c07880430156 0xe42f385432156)))))) (q (q (q (q (q (w 0xbc42085e90056 0xe4420813f0042 0xdcc6814039805e 0x10e40e882b15e6) (w 0x354c1278181030e 0xbc3af89471082 0x179c24c80390096 0xe601580210bd2)) (q (w 0x126401c8d071085 0x12e01085e90bce 0x200c73190151065 0x1b9c24d87b30fbe) (w 0x17a42f384990072 0x17f42dc85ff09ce 0x18e0258021005e 0x1dc43a809b0501))) (q (q (w 0x2240648045014a 0xb3c0b28199008b 0x13fc031882b103a 0xac2ff8c9709ca) (w 0x842f485e70932 0x12c017803908be 0x18e05f88328097 0x148c167804502c9)) (q (w 0x3a040c3881d1056 0x178c025818100c6 0x126401c802f08be 0xac01085e90bce) (w 0x12e0268832808b 0x20c40e819917dd 0x20ac57983731d02 0x150c02585fd0b9a)))) (q (q (q (w 0x114421802f08be 0x179c24c80391a0e 0xbe01580210bd2 0x62c0c380431065) (w 0x1140178181017e 0x179c24c85e30056 0x178c41d80210bd2 0x37ac41a402f8042)) (q (w 0x17a42f384990056 0x20c2010c02f0042 0x634419402f970a 0x10e0f98e688073) (w 0x11642788b114fd 0x32d2025c0211089 0x430a026c7df202e 0x1c4438a86c50866))) (q (q (w 0x39cc2aa824505ea 0x17f4026840307aa 0x139c3ef880f0922 0x1364348bd70bfe) (w 0xe441fd90df0c49 0x25d47b9867f107a 0x2074421837b1b8e 0x139c195804d1066)) (q (w 0x1b9c2ff85fd09fe 0xbda026c04b0216 0x20da031c78101a2 0xdec7b9404d809a) (w 0x136026883480ef 0x20dc026877d1055 0x1d9a03cc18d009b 0x2e12041c3ad04e6))))) (q (q (q (q (w 0x3f64328811d1256 0xebc48f82730d82 0x2165ce8d8917ce 0x2e144d586511eb5) (w 0x26e2788089875e 0x12cc49940a58bf2 0x20cc4a788310772 0x210c1bd80850157)) (q (w 0x2e641985f70b8a 0x2aa061c37b1c3d 0x2e47f280c3014a 0x13402580791066) (w 0x40c481d4079906a 0x244406c809c8173 0xfc1ce873306a2 0x27616b8e15140a))) (q (q (w 0x2d9203cc079106d 0x8449f40c983d6 0x12e46a18840819f 0x17e427e81810072) (w 0x6344a788730556 0xe641a804d00f2 0x33c45885f70109 0x21602680790072)) (q (w 0x17e442784e70135 0xe406780851b86 0x1e4428804d00f2 0x3d3c0254039809a) (w 0x1ad47d88fd8809b 0x1e630d8be7075e 0x12442ab80110ab5 0x126c215805f1762)))) (q (q (q (w 0x10845ec846908de 0x13f43fb401187e6 0x18d40188010810b 0x16dc2d540118c6e) (w 0x2ec43998c8d0696 0xfd41fe869917a6 0x355c324820b08de 0x40cc33f80110c2a)) (q (w 0x1adc2ec8f6b088e 0x20fc27e861f0432 0xe42c688410072 0x12c6b888350096) (w 0x238c7f388dc8023 0x3f9c41e4031917a 0x3f8c17a409b907e 0x6bc3428405158e))) (q (q (w 0x22e445b88b50d6e 0xe400880310136 0x2d3c22340118042 0xa7c0d485a88063) (w 0x1af434589790f5a 0x2b3c2db85c30062 0xdec27e8bfb0bf2 0xe409488328137)) (q (w 0x12c008863f0136 0x35c442140118072 0x210402580110137 0x852008c3b7106a) (w 0x10ac56f40cf8352 0x25e206bd00f0d82 0x84206ccad31526 0x20ca07dc05d03be)))))))) (q (q (q (q (q (w 0x406421883d02ee 0x4162e2904f1e9e 0x20cc40e83b900ed 0x35c42fc84ff1086) (w 0x12c41881051e9e 0x4641a80110072 0x339430240778556 0x4d4008c01100ee)) (q (w 0x26400840778072 0x26601088e70072 0x2242aa84e71f9d 0x4162e18be7170a) (w 0x237204cc0110132 0x22bc827885f12ea 0x1dc04c810511d2 0x4401c80210b8a))) (q (q (w 0x12c7f280a480ef 0x22203bc01100ee 0x22e4044cbe70d7a 0x26601088bd0b86) (w 0x19fc34d880d1169 0x2e142aa80991b8e 0x171445d8135113e 0x17e427b80888133)) (q (w 0x8445e80991172 0x3efc2618cc08113 0x2f9c1d785f90f0e 0x1b9c09c82d71c9a) (w 0x22f404c80cb0112 0x4405a802100ee 0x1dc02240118072 0xa4c7b540118022)))) (q (q (q (w 0x102c7ea40458d7e 0x20140d68c990fa2 0x4094731900d173e 0x1724395823505b2) (w 0xa8c24c40778b72 0x1c2c381871b0daa 0x126430e80e28113 0x1a9c6e98deb1b16)) (q (w 0x150c6df8d210226 0x29628686368133 0x3cda05ac39d1369 0x32e4c48de502c2) (w 0x1262071caa71b35 0x41657d80eb0eaa 0x222083ca090ac9 0x20da044cd410d36))) (q (q (w 0x440c3b9410b934e 0x43e19883350e3e 0x158c6d290350131 0x44e2a18595180a) (w 0x29aa044c73b0111 0x23ca08bc5dd0bc2 0x1964227800d1cc2 0x7cc30387911fe6)) (q (w 0x3c32094c50d0c36 0xcf4507412f8d7e 0x4e686b8836826b 0xeb41388f2917e5) (w 0xcd406483e8828b 0x1c40bc40c9867a 0x164c08b810480e3 0x51e0658358820b))))) (q (q (q (w 0x3ac76e8ce30651 0x4743c040eb8b2e 0x394109411d8246 0xd5c85240e583b2) (w 0x8ec36d84568247 0x14340f980b10cb2 0x6c54140b18c36 0x15619e80548037)) (q (w 0xbac19e838703a5 0x46b48644149905a 0x29630d80a482c3 0x143432c41638cfe) (w 0x181a0b2c61b03e6 0xcf40f985210f3e 0x2fec6388ad282cf 0x135a0b4c72b12b2))) (q (q (w 0x196448787ef0e36 0x5de89e893a82e7 0x1cac4968b7b0e99 0x1c842398f4482f3) (w 0x1b2c0f98c890cb2 0x1ae44f3417b8282 0x5fe37c86f71512 0x60e48083d71559)) (q (w 0x448a09ec13d1295 0x109c8d841978dae 0x18dc15e86b08333 0x14424c41ad8462) (w 0x519e7a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1955571069887046819845),(1,297095881107623005836163328213285884122609267266207748),(2,712789),(4,139103321989175),(8,7933054824773782773813),(9,4169401049958079438853),(13,27203930345656096844718117),(14,16980287575),(15,1013416031312281672),(16,2089175),(17,8560320691627042611333),(19,127008962437172),(20,584376917884737610024944574505),(21,2089172),(22,132506520821961),(23,12214247444),(24,76471494638416292557365321),(25,42374010715946587046437488984683856004),(28,7933054824773782511656),(30,139103723774005),(32,17114726612),(33,77077913376038258323415080),(34,4685981954811332255785),(37,1761406),(38,14429200449),(39,100609676443681),(40,65289853491010213759819911),(42,631419243951199351076740849704),(43,7969930299079092658311),(45,105015642398833),(49,14646953512794968866820),(51,79723788034088),(53,110510113611816),(54,79723788017704),(56,76171182104311844110901288),(57,110510650499112),(58,3894532159742129513322549462007848),(59,21104030011613884623674507038061666345),(60,1044962122511933495),(61,8264704348306513862697),(62,3984712917444804714513),(63,959372835784204340),(64,9335137994707015475229),(65,69822679785519),(66,38387564200849227488174121),(67,10470006881),(68,76473819441645366409560239),(69,279805280065956318774257164328),(70,85770296369217),(71,105563586273377),(72,139103321989303),(73,572019281861525540),(74,51132458672198),(75,495439944778039313),(76,569517707998593420616675655733),(77,138546988720213),(78,2576145823431785282839362260082728),(79,30528587057082367096561705),(80,9372085506265330876488),(82,1062976521021718568),(84,35737148137504),(85,56825306236411067861631009),(86,508936998019784745),(88,5152326320370296925625431593771048),(89,9408924972111030395086),(90,572019281995767863),(91,81922005762101),(92,2292164844627985201719052729638918),(93,508954590340096041),(94,8449478081103512387636),(95,15032918049),(96,20771479598994819754068969863726350376),(97,869298642468462684),(98,391843407708168233),(99,869295340913229876),(100,76471679389622293513814056),(101,9335137992516717682845),(102,5838979127),(103,238717171549937672),(106,2089303612808252278287980057387012),(107,69825901224009),(108,38387195207410512982130732),(109,900789752046477365),(110,314474553005990655443782287404),(111,123155771826209),(112,10469777493),(113,9371810785588952662069),(114,572013780679335944),(115,2576175541549399997815824071360544),(116,76473450434696947499671604),(117,76473450466227646342176944),(118,6936777500419930759220),(119,1135039063399112893),(122,122407428963142300114427974),(125,463910896545333255),(126,572025880340602925),(128,1085453830181388352),(130,9335137994716412043477),(131,7969952822022347350069),(132,117107988783156),(133,138552692973661),(134,1031442526463303813),(135,631421964071150937844621959318),(136,117107988668468),(137,7933059328928937902133),(138,72846340893926240267346056),(139,1031448024693006549),(140,8449577176790337634356),(142,218256749289476),(144,864753254486409257),(145,954848889687941161),(148,628946084029577261977567682600),(151,314474553079813658336079331372),(153,14362787991),(154,8892344059559316529192),(155,62126769496105),(156,116558702551133),(157,549473243359494173),(158,563000537063768093),(159,1026889442100944937),(160,132506789158952),(161,4685968447310448222249),(162,38387564232365077822849071),(163,626470506108656414392788951080),(164,631419243914247312285203079208),(165,1148541614736023735),(166,8560329705974397984808),(167,1148541614333436064),(168,391853303446970375),(170,391848905400557615),(171,563017027187785773),(172,572025874367619093),(173,9408924955616275120230),(174,8322211924),(175,139650191777845),(176,15053052124237375660054),(177,1040457419010711592),(178,1071983720276615208),(179,72846303919362303432515624),(180,4686036001307274985548),(181,37783064384039118644543547),(185,42373970153603864136976234767596314790),(187,1148557009375125661),(188,38388006891177951573426204),(189,631422266339530860893972889640),(190,5172611206155225509463818109321268),(191,20771479601467375176022891281661870128),(193,631407757753829836115812712593),(201,572010483352526877),(202,53330676359185),(203,9408884439712907468966),(204,1040457420285468712),(205,118211795779605),(210,8523364137141049639047),(214,343044507402265591544284910129212891922472),(222,95118829191208),(224,125905692565544),(225,90718635196456),(226,125905154768936),(227,125905155432488),(230,125905155432500),(231,626467786025566775178818920489),(232,1026915284114505769),(242,17531416839961858464342022),(243,125350030417989),(245,100617059360808),(246,96218475716648),(247,127005338427432),(248,100616522227752),(249,127005875298344),(250,127004801294376),(251,828762948696850557),(255,819750800901324841),(256,77077913367010167676657704),(270,62129319895119),(271,139102516387892),(272,64986515060305552884154408),(273,109960826789897),(275,6789194543930004275240),(276,8560118009300832780328),(277,8560081975006121230376),(278,8560118003803140194344),(280,8560118009300698333224),(283,4612194981815968669761),(284,216057927548972),(287,9335097462319832473640),(291,4686035973815725793318),(292,309521886191364394121423077420),(293,508950193501446151),(294,1080943082788888617),(295,563012080727564305),(297,132503634845841),(299,8301904132363334688808),(301,8191322753160126275721),(307,37782510860102123085201440),(310,12819292285),(311,4612194980714175127593),(313,61026586763311),(315,17046446145),(316,472950223541218124266982146088),(317,30240126902313),(322,572019279445549097),(330,2271852729299684337516471925555249),(334,1035937872706576469),(336,119989651124396285718077481),(343,572024226576769071),(344,31133049948873632766033936),(346,8892371071255972446248),(347,869295895434469521),(348,8486515704233505497222),(349,572019281995685929),(351,97318390079528),(352,1085493418237730856),(353,37783101286531714995626025),(357,132504104607784),(358,132503030603816),(360,869298644212678696),(361,1393950400650569285392232411904550659040813074),(367,30239120072723),(368,69827377504303),(369,12282388532),(370,12550823988),(371,12013690932),(374,30226466282644251840389124),(375,9408924972110761763006),(376,1080989268317282389),(377,8523224525002509361192),(383,1013428127752904905),(386,631422266339584910687242535094),(389,846777896962129972),(390,846777896961998900),(391,828760198978109492),(392,846774597487591476),(393,846777896022474804),(395,574461306762619314506298589224),(396,130299040931876),(397,1148555360108077246),(403,314474553005990649944881946668),(412,139103255052384),(413,101717106917416),(414,106115288719400),(415,106115287646248),(417,105565532897321),(418,105565531840553),(420,1783478783651872797),(422,77077913371533558714646569),(423,1148555358832697527),(424,69822948237338),(427,116558701961237),(428,76473450452716847258730536),(433,572025879065714767),(434,596756922851199696179705577512),(437,21104030004183221446174349064369717292),(438,139100906020916),(439,1013428127952986165),(441,106115556941876),(442,572025875709927444),(448,139100905775156),(449,8449577165794013380660),(451,110510717607976),(452,70125113998062017532010536),(453,572025877320769606),(454,116556756394081),(464,572025879065534511),(467,563012081197359145),(473,4612235519709502054470),(476,12953575607),(481,123708011151414),(482,29319882571365127322697757),(492,9664602209),(493,628946084029577262529404018834),(494,77077913403056558559535294),(498,68726724927508),(508,8523849775),(514,55531041890309),(515,35737819283485),(519,702640714291093596),(520,855785096552194183),(523,72846340749789057327202344),(529,252559415088166876883751968787),(541,554003234219024457),(543,69826572312638),(544,594281042772628935630511308840),(560,139095066730549),(561,802222928558244474498472001585),(568,596759038729724023150413791284),(572,47832715681845),(573,1139527816062410804),(583,123708011151415),(584,224306412503116),(586,1148524020670799912),(590,1031427681042202664),(594,17046675511),(598,1085497268072390852),(599,131954280570912),(602,972894628037574788),(604,138548934778933),(605,69827377799213),(611,1148544913673650366),(612,47832917008403),(619,77078245336349749439611014),(623,10470023233),(624,8560320691626237272116),(625,132506789388328),(634,4612140924325849178129),(640,508966136420245521),(644,6815166954715201037145109479039009),(645,18611220419660878860834362446597111824),(646,128108608659496),(647,572019281995890735),(650,128108474212392),(651,8449568153646620778548),(652,125348016988201),(653,574464933872151079666161164328),(656,132506789404712),(661,563012082338471968),(664,55531042119757),(665,5172608729973801017589340578422824),(667,8523355139278918459429),(678,1736791),(679,123709488226505),(688,128108608430120),(691,574473397201542205999301558324),(695,34155475169369098644021280),(718,1080992019110461481),(722,18611402973729130007254698126282760229),(726,972894630990553222),(727,4686035973815725793288),(728,8560320698773867495464),(729,70126147164355527891656745),(733,999917328065290387),(734,72846340790326953545629736),(739,436895896656125972),(741,1085494519158989007),(747,572013233607991349),(757,69823436044574058253271172),(758,8302034750498370150532),(761,10805321808),(765,418870503634346005),(788,454917443333464069),(791,1031386441974095889),(792,9408924972110761762992),(806,463909248888594464),(807,463924641380343855),(808,34088551882759),(809,100061397131317),(821,8560320682279046209661),(823,8523265061247782141992),(827,8892199942721973256232),(828,29319144611523589189140509),(829,70126146939162904421793832),(833,8560329651539981819926),(834,572019281996062765),(837,980486898678163469707078221865),(844,37480722248663321169739820),(848,105561640017961),(855,139102919336093),(870,8080543201829485658269),(878,7121298999746991915048),(890,106115287662644),(922,15905824890),(926,292768063391244305),(929,1148550411634614491),(937,16912474167),(938,1085491219751690447),(939,572025879736918101),(948,70126147083293487807922309),(950,72846340902928491451121790),(957,213856219611140),(960,218254266122244),(961,119989282180510362326441990),(962,213858904293420),(963,222652312633348),(965,9408924972110761763009),(968,8560329705974398378119),(977,3252517),(980,69827377356839),(985,213861052039244),(986,216060075294796),(987,217707194990636),(988,222105241501740),(989,224854020571180),(992,119687788433222472697184272),(993,309513120224685469469543284740),(995,314470018574778765169786257412),(996,8892393618948104921128),(998,3252549),(999,11602063208965356537582266197412103018888932212780),(1002,855785096552300596),(1005,1085494518957334568),(1007,222657145061452),(1009,217709342736460),(1012,3318097),(1017,27203708975712865108738092),(1020,1819522976182550572),(1024,77078282337941882249027756),(1029,5838921747),(1033,55529901039657),(1035,959377234770149510),(1041,563012082338218013),(1044,1139543212244852801),(1046,9408879915220948369448),(1059,572025875844210733),(1060,218258897182724),(1065,959370085729984564),(1066,527407191676933730896196476998),(1070,631419546256495281921452195974),(1073,8892371100951109099721),(1074,508966138030661649),(1075,9408924972110761697320),(1077,7859182271294428389428),(1078,56630687965263),(1084,981901830581199045),(1085,8560262142083443753095),(1086,309519165702405844644403707944),(1087,8560302678328783478967),(1088,14160683063),(1089,8707894644216719245460),(1091,508963389520404559),(1092,2576145825246096493595024995975200),(1095,1139534415010627648),(1109,1753173),(1119,963886877013344311),(1126,1753300),(1128,436891499951816733),(1130,1148544913673674942),(1132,131947905490976),(1138,12885942397),(1141,1031443076219510932),(1142,4362526749),(1143,56630687973449),(1144,46733808017437),(1147,8523849790),(1148,8523849783),(1152,140200686117036),(1153,314470925859538376687761178677),(1154,626455695328330919310716485685),(1156,463909248217432086),(1157,56630687899670),(1158,7932955736791659372584),(1159,1071984270166614182),(1161,1148550411634647175),(1162,1955562061588078952454),(1164,463918595274448951),(1167,8523276310),(1169,1040457422434017446),(1174,8523849820),(1175,972895731307323525),(1176,7969952822025367298181),(1179,33854018585810625662386222),(1184,68726725287965),(1186,69826572509254),(1188,118761551454356),(1191,101709120978984),(1192,1139514068072964164),(1193,8338387735762541396008),(1195,8523368657784919367830),(1196,8523849838),(1198,10847149433936490709032),(1199,25389471592473590640033798),(1200,101709120962600),(1201,139104059891764),(1202,69827377872958),(1204,9408852893623250985012),(1205,69827176177719),(1206,140204712927447),(1207,56629546967087),(1208,120411020501140),(1211,16845365310),(1212,3320765255823988736044),(1213,9408924972109150609448),(1215,959370087072161844),(1216,7969952787935406202981),(1219,139104999710772),(1220,123709488275604),(1221,571992890495377449),(1223,846777897297674292),(1224,8892344075503711821981),(1225,574473094970082794893887996036),(1226,9408668240540165390376),(1227,139104395829436),(1228,7969952819276588228755),(1231,1040457422299242536),(1233,140200551833772),(1237,8523571262),(1238,9335137999664684245200),(1239,1031448024424554697),(1242,69826572509246),(1243,572019281996062790),(1244,572017632728301606),(1245,8523538487),(1246,486445391383535689),(1250,15053106167432971141196),(1252,571992890495352870),(1253,8560320698775009566884),(1255,1013428127953821748),(1256,108307264643142),(1257,69823350833181),(1258,6510092343),(1262,250081419315593285390900969476),(1263,76171182117838041390915780),(1264,139100905914420),(1265,68725986951245),(1266,3691421732),(1268,972894629849505844),(1270,9335097462319832735908),(1271,34088551882790),(1273,139100905914525),(1274,77077802650515278864507046),(1276,9408857406568660320428),(1277,117108525670534),(1278,454892702644117542),(1280,1139534415145738326),(1281,69827377856604),(1282,571992890495377446),(1286,463926291520200745),(1287,8892344059559383851165),(1289,7121271975400583823510),(1291,77078319244940828349309135),(1292,140204578291884),(1293,68727664943149),(1294,68727664812123),(1295,828752501322965044),(1298,869298093920936096),(1300,70126220946838673564442760),(1304,8892402627798036652237),(1306,4612240023311276949550),(1308,8449581681490282053765),(1310,508960089106333764),(1320,828760199582089268),(1325,8560329682331609587799),(1326,77077913371533560258298049),(1328,71939609694273915853340713),(1329,64383048193591433476481060),(1331,8560320698775009263749),(1334,563017031214735452),(1336,563005484932964393),(1339,1126024165952250003),(1343,6510313501),(1344,727939574434689301094127222825),(1345,27203930345656096844718084),(1347,37782510923150869070675997),(1349,70125667467947571225600133),(1353,8523726895),(1358,8449437548705657290792),(1360,77078282130749906077515828),(1362,4501446956782230888501),(1364,106115691372716),(1365,14362534021),(1368,508966137359908943),(1370,314474552969038610054706028588),(1371,56630956449865),(1372,1040455223679312073),(1373,972895730300788883),(1374,972895730301067411),(1378,8560320682276428357652),(1379,60480052568102),(1380,69827377668125),(1381,436896997912944648),(1384,72846303856306410151280680),(1385,38387490413869084560539692),(1386,55617339782629798798090313),(1387,20937876514619975096159613612529664041),(1388,1013427027636887685),(1392,38388006922703148427984940),(1393,563005485335617581),(1394,68727664943205),(1401,117108525670452),(1402,463926292795432998),(1404,56630687752199),(1408,3099219652963989602310),(1410,56630687899686),(1415,1044962122310688903),(1416,69827377897575),(1417,1139543212379906241),(1418,1022420481855488052),(1420,1139516819603095592),(1423,1085494519158849702),(1424,14160683078),(1425,1139543212245393585),(1427,508966136420106257),(1428,15053007084392475664460),(1429,68727664812109),(1430,1135011021691519029),(1431,495452589698654246),(1432,1031441426146295955),(1433,869299193969295412),(1434,4612194981816908029997),(1436,9408970013605063614672),(1440,8301904132362797957277),(1441,1139543212379906212),(1442,572019282331623472),(1444,828762948696850495),(1448,8523849793),(1449,131951059410985),(1450,8389402653),(1453,6107619398),(1454,72846304040972138493051015),(1458,139101174472878),(1460,968391031027638324),(1462,8892402623948134940845),(1470,1085473625349718056),(1473,563017029201076269),(1474,3691421716),(1476,8523358240),(1479,97926681115946059326627910),(1481,508942496181780497),(1483,968374534258720808),(1484,34155475169369098644045873),(1487,55528894382121),(1488,4685981958108189401125),(1490,60480052453449),(1491,563012082606710825),(1493,562985691106353184),(1497,508960089106317320),(1499,46733808017428),(1500,31131979875570177766735876),(1503,35737752207393),(1506,463924642991120452),(1508,86321663098932),(1509,279807697290302658488111005712),(1511,53332421115933),(1512,62126769381408),(1520,1787975784867209222),(1521,139104395731118),(1523,8523726903),(1525,972894631594532916),(1527,564565040962561218605871243316),(1532,7859141735599918260276),(1533,1040443),(1535,563012082741321796),(1536,69827377897573),(1537,117107988676660),(1540,8389361723),(1541,508963389318750249),(1542,69827176046639),(1546,463926293466570784),(1547,495452588758982663),(1549,33852284393686771224117264),(1551,33853243727977340482420752),(1552,1040453574143418569),(1559,118209782145156),(1565,56631627227183),(1567,59380540940324),(1568,14295203927),(1569,123709488275657),(1571,27203930345656096844718101),(1573,9408924972660920287408),(1575,1085494519158644788),(1578,55531578957860),(1580,26391030702085),(1581,47834058006550),(1582,33853944789819433645621292),(1584,8523358267),(1588,56631627014151),(1592,68727664844845),(1595,4362559520),(1596,68726255132717),(1597,69826370822199),(1598,29140078370836),(1599,68725651152941),(1600,1040449725718405270),(1601,1139543212245098548),(1602,139102919041076),(1609,69826572509239),(1611,68725986557981),(1612,33853944789827131569438764),(1613,33854018585804027250196524),(1615,131956697178180),(1618,68726725288027),(1619,8892375605650314944687),(1624,7969961829224622252167),(1626,38386715538020300755419180),(1633,6936804524215376068660),(1635,9408924972109419585729),(1639,65289853518002666210902024),(1640,906210194089666827543604756526),(1641,563012082606932016),(1642,213859374194732),(1643,563003284902903825),(1644,132504104681649),(1648,572013781216305193),(1649,981902929958609095),(1654,1139511871331786804),(1655,68726725247067),(1658,972894630654926900),(1661,65289669010057028514799751),(1665,7564011834922329342097),(1668,8560320698774203703348),(1672,131398552445001),(1674,53331616145440),(1677,463906499438460975),(1679,594283158466672309414565298359),(1689,122608969900183),(1692,67626878033993),(1693,38388006895681550797955125),(1694,67625804152854),(1696,139105000104165),(1699,68727060865092),(1701,1148550411634352305),(1705,62128917127200),(1712,463918595744276548),(1714,1148550411030290604),(1716,6510215197),(1717,62128917127197),(1718,77077913403060406514606263),(1720,69827377766485),(1721,62128917282889),(1722,6510215233),(1723,83021651173429),(1724,7859258822041659392134),(1726,1148557009375125556),(1728,9334881264242776244252),(1729,140204712665245),(1730,69827176570959),(1731,574467049787510335894369747079),(1735,454917444139032612),(1738,631422266376491898638158921885),(1743,68725987041312),(1746,118761551708293),(1748,139104395575348),(1749,7584096273),(1753,106115288719412),(1756,1148555360108077278),(1757,69823350833169),(1758,69823350775825),(1760,1148550411231813822),(1762,118761551192116),(1763,139104060186781),(1767,65289669010055925983150215),(1768,8707908163812835532964),(1770,6510313537),(1772,69827377504311),(1774,999917878962176135),(1777,9335137996365948010660),(1778,9335137992516717682876),(1779,118761551593493),(1780,972894630654156850),(1781,118211795853513),(1783,12885942320),(1785,62126769496081),(1787,8855504620655411175476),(1789,118761551274131),(1790,1139543212245352635),(1791,65289853518007069492412469),(1792,1148524020133584948),(1793,8449581680389965119635),(1794,70126147164364874680680500),(1800,563005484463366173),(1801,125352849416305),(1802,571992890495352854),(1803,508967235931873297),(1806,508967236401635369),(1814,563003284903239712),(1816,67405584369311056089612424),(1821,1139543212245393460),(1822,1031448024156119190),(1823,72846340934460285912645768),(1824,4362469405),(1825,76775645023141755612676297),(1828,30239925477403),(1829,8523358237),(1831,30829748465705265861550086),(1835,65289853509024612403519621),(1837,47832447107094),(1839,2089249138005804045390101610545156),(1841,110016861775403971802210345),(1847,463918594066391081),(1852,123709689569481),(1853,70126220870269782511984775),(1854,47832917008406),(1856,6510157841),(1858,16617114660564635238629881849370001412),(1863,70126147164364328548991125),(1864,972894624278814761),(1867,68725986828317),(1868,70126220870269782511911047),(1869,68727060791341),(1870,6510256157),(1874,1031442526463664276),(1878,1071983720276877513),(1883,631425591254555267487008948396),(1888,55529028624425),(1889,138003005079700),(1893,508963389318815791),(1895,29140346839060),(1897,37783101318059662709833774),(1900,35738288988177),(1901,1148550411634647238),(1903,1139543210634780829),(1915,56628540219439),(1917,495452590638293065),(1921,1085491220154327241),(1922,1013428677374386333),(1923,8892344070555641061533),(1932,563003284634443793),(1933,1013428677374091409),(1934,486444290931982358),(1935,9408884439712303276198),(1941,69826572345423),(1944,1751948085346484228),(1947,1085491219684565152),(1950,120411020501188),(1952,123709689569425),(1954,124808865546388),(1955,6510190624),(1959,8523620417),(1962,666600918867165236),(1970,2656412220204165152772),(1971,8892402629996791308464),(1972,30225101070441715888963590),(1973,508967237542551600),(1974,463926292661215268),(1977,8892199942722308776081),(1978,495452587550883862),(1982,1148524020670062645),(1984,9335137994716411928752),(1987,77077913371533560258347208),(1989,69827377872951),(1991,1067459227310989472),(1993,68725651185700),(1995,55528894382125),(2010,963883583378350217),(2012,1071984270166999175),(2013,30830929165428868883472390),(2014,3800484190580187258921),(2016,463901001410486280),(2020,589329282504707861550000816215),(2024,8523358256),(2025,5839044663),(2026,4686022487208381456452),(2028,69823149563942),(2029,123709488275589),(2032,98531217821736868141146180),(2033,31131795439656287464644612),(2035,3800484189480675614761),(2040,572013781887410217),(2043,34156250045217882449068076),(2045,4612194981816908029993),(2046,8523849836),(2047,30829600855720029130375172),(2050,1031441426146369683),(2054,3959857188),(2055,69827176489039),(2057,62129655373895),(2062,69826370871355),(2064,62126769553449),(2065,56630687752233),(2066,8389492795),(2069,62129655373872),(2072,62126769553453),(2073,62129789599789),(2074,8523364153085176357047),(2075,454916893846347846),(2077,30829748429675369062522886),(2079,1819524072808636460),(2083,8892402629996791070865),(2086,563012079385419817),(2087,454910296507981865),(2089,69826572509222),(2091,309514329703916443748513726508),(2092,5839003703),(2094,5838921766),(2099,950363987329343654),(2111,69827377619015),(2112,572025877991931983),(2118,12214853757),(2120,1139540460714319982),(2121,139104395575453),(2127,8892375592454497632431),(2135,1819484489450373164),(2138,16980082811),(2140,1783487578738401321),(2149,1076477972109123721),(2150,217707664891948),(2151,1148524020133707828),(2162,69826572509249),(2173,5839142967),(2174,81920394698793),(2180,828762947891224627),(2184,9335137994714801250492),(2187,139101174472756),(2188,16040058935),(2189,8560329690577946796087),(2196,7969930299079227113481),(2203,463918595274367017),(2208,454917440850173957),(2217,9408884439714383716527),(2218,29140413947945),(2220,1130507972356915350),(2224,8523726913),(2225,10469515297),(2227,16980402364),(2228,13355376722),(2234,9334921797192467095585),(2238,9334921800491338039441),(2241,3959857172),(2243,17046183968),(2252,1040457422299799716),(2259,855785096552529959),(2262,6107619350),(2263,3099179116718851145732),(2264,1040457421293019176),(2266,56630687899699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x378a0dbc5110931 0x35020ddcd410e36 0x3f8c5cf40898112 0x37043688d6c837f) (w 0x74e16b895e8393 0x18f20fdc6291771 0x70434f84e513a2 0x20f20e0c42f0582)) (q (w 0x17e2101c835005a 0x21ec22e42058a12 0x143403c420788fe 0x1e641f8845107a) (w 0x40ea0b1c1631ff9 0x46bc16f80d306a2 0x28f44a8803b055e 0xdec2b483f31766))) (q (q (w 0x20e42a18d6b1056 0x6cc600815d1086 0x20ec422883300f2 0xbdc00b80f11082) (w 0xee2a882d713ca 0x1e616b82730289 0x20dc00280111071 0xee22f803b1076)) (q (w 0x2e2069c6512075 0x27450280790ca2 0x20ec42284fd073a 0x3daa01dc03b1082) (w 0x424203cc2731dee 0x3004415884306f6 0x279417b81b901e6 0x4c419867f05ae)))) (q (q (q (w 0x40cc3db87a30de2 0x385204ecc7b09fa 0x1edc3c0809d00c6 0x1e48198c1718f6) (w 0x211427e80130d6e 0xb5c01d88411076 0x2c419e81288077 0x207415b882a80c7)) (q (w 0x253c4198dab1ad6 0xec418883b1082 0xee422883b1e9e 0x1a2a008c011106d) (w 0x247c4d5843f023a 0x4c03cc3af17f6 0xdec8be40139062 0x35ac1dc881d1056))) (q (q (w 0x4c0c688331b56 0x21144218d530302 0x4e420803b1076 0x2fec6b989e320ad) (w 0x4c3958a1b1b0a 0x20ec422804509fa 0x460a009c8410076 0x236441d403b9bce)) (q (w 0x347c69989f4808b 0x1c8c34086f10d6a 0x154416866f107a 0x22c418894f03e6) (w 0x20ec42084fd1efa 0x20e4020855102ba 0x20fc22f80130042 0x11602280bf1066))))) (q (q (q (q (w 0x1f2a02ac5b91ae5 0x2e3c2bb805f1e62 0x1f8c214824b1596 0x2ec6b982a10b92) (w 0x13f40ae80551d22 0x1142a880211072 0x10441d88410b3e 0x11622f80130042)) (q (w 0x30ec2318c790ff1 0x1f7c0bf82ed0f9a 0x5623680150fc6 0xfc10582b103c9) (w 0x1aec63f80af0c96 0x1bc437c870d1a7a 0x1a1c29583b31812 0x358423680150b92))) (q (q (w 0x154022821d085e 0x20ec41c84fd02ba 0x10401085511082 0x280445140138026) (w 0x3b3c5d082fc802b 0x11644788c4807f 0x232a045c1eb065d 0xafc33d4015802a)) (q (w 0x2c019854513f2 0x21748a986d71f6a 0x267c28681652362 0x17aa005c1f30c36) (w 0x164c2a18fdb1bf6 0x25e44b789648067 0x2adc1c5837515a6 0x2768c1842f06c6)))) (q (q (q (w 0x3692057c48f0785 0xbc461788370b26 0x7cc031866f20ce 0xf1c418894f04da) (w 0x2e14031c75f015e 0x4c41f845f1072 0x2c6420845f01b6 0x21140208533005d)) (q (w 0x106009883f0162 0x8442288f900c5 0x2bc41f845f1072 0x36c42040638026) (w 0x15a2058c45f00c6 0x2e626384191102 0x1a043a6870f21f5 0x20c47be80b9107a))) (q (q (w 0x20dc05888450a66 0x1040788063000a 0x20fc4208013015e 0xd4472483ce8083) (w 0x40c432880832076 0x18e16b89c9073a 0x84422803309bd 0x59435a91608067)) (q (w 0x1044198021108a 0x1cc44814083907e 0x20f41d18bfb0eca 0x20c401988370106) (w 0x20cc41f801300c6 0x8442288410082 0x6641b540339072 0x286c418883d0d0e)))))) (q (q (q (q (q (w 0x30047fe82e1072e 0x20fc47b872b1bb2 0xcc23088431082 0x3a12031c0411066) (w 0x409435882430846 0x29431c867f096e 0x30441e861b0a1a 0x27940aa81a7002e)) (q (w 0x20fc42082d7170a 0x20f2041c4611086 0x19fc34081a7014a 0x2072058c3e505fa) (w 0x59400586b51c2e 0x2e62005c84108be 0x2e637886f309d2 0x2e405fc6b50ee5))) (q (q (w 0xfdc81287290e5a 0x20f464f868115ca 0x20c418826d0016 0x210c41b8063108a) (w 0xcc2b68461000a 0x210441f80411066 0xce6178e3c8017 0x439441940419fb6)) (q (w 0x21140098063815e 0x210400588390042 0x20e401088451622 0x572041c00b1082) (w 0x2c42080051622 0x49c48540b98106 0x476041800b0183 0x43c38f85e5069d)))) (q (q (q (w 0x253c485811b0662 0x9b431f80131066 0x20c005800502ba 0x8dc05c88451062) (w 0x2104002815d023a 0x1a82005c0830016 0x2c4208013015e 0x20da041c021108a)) (q (w 0x20c009836f0586 0x2e6420800b1072 0x20f408b8da50bd9 0x43e2c985431d22) (w 0x23dc1d4812f12b1 0x20dc3958a1b125a 0x20c05c8831021e 0x4c41c8021108a))) (q (q (w 0x2122041c00b1082 0x1edc5c280c518b2 0x20c413d8479015a 0x2b604188410016) (w 0x3e3c3798a19017d 0x186c20c80290cfe 0x1edc130826f107a 0x2e663e91832172)) (q (w 0x409435a90b90de5 0xa4761867f0ee6 0x3c409f861b0832 0x131c7a082a10172) (w 0x1441b819f0296 0x2114127881d0026 0x2c41f845f01b6 0x2b413683151082))))) (q (q (q (q (w 0xa604184611086 0x413481082a12199 0x2b418a80291066 0x210404184611086) (w 0x439442240298016 0xa442088390042 0x4e00980af1066 0x4c041c00502b9)) (q (w 0x8458888448027 0x4c01488411072 0x1ae4169874c815b 0x23bc5d2870f0a7a) (w 0x76459740b9800a 0x242c08f80b90d76 0x21040148013015a 0x8444e400b8016))) (q (q (w 0x1c8c0d240139122 0x16f411482210f22 0x7cc29082cb067a 0x37fc07189048053) (w 0x2c0658de51fb6 0x296a056c5430b26 0x1ea410940b983e6 0x10a05fc72b181a)) (q (w 0x224372404382e6 0x1a6c381870b09a6 0x2aa4064408989c6 0x1b0c1d88964818b) (w 0x36e0ce8f368193 0x23445e78d150fbd 0x43e1308be281c7 0x20e44198029005d)))) (q (q (q (w 0x2eda017c00b107e 0x20dc1ac883d07f6 0x7cc010845f015a 0x13441d40ad8016) (w 0x2b61e380ad023b 0x4a60108b511089 0x20c409480ad1085 0x20e4017883f170a)) (q (w 0xebc069831e805f 0x210c0878bfb05ae 0xa401088451062 0x211447c800b107e) (w 0x20cc01488310042 0x2b6005883f1072 0x2c4c41e81b313c9 0x8442288471086))) (q (q (w 0x2b400580291062 0x2b641c883f1066 0x2624069cf4f1075 0x3c441c8021108a) (w 0x424a087c0ad005e 0xd6441e83fb056a 0x20dc01c83571076 0x20fc005845f021e)) (q (w 0x210a017c839005e 0x2114017810f96a2 0xbe05688390042 0xcbc0b390cb121d) (w 0x253c0f983b915a2 0x20cc16585211062 0x2c41f856d0bae 0x20ea056c02f08be))))))) (q (q (q (q (q (q (w 0x219c2728f8f0be6 0x312c7be87031d6e 0x118429086cb14ba 0x20fc2b688330596) (w 0x4be017845f0016 0x2b609780ad1089 0x43a097c72b0f9d 0x43e01780ad08c2)) (q (w 0x14840f9826d0085 0x43c42286530d96 0x15b42308843015a 0x2c22f883f005e) (w 0x2c044883c805f 0x362021c02f0c7e 0x26ac3608645206e 0x2fec1d78be713de))) (q (q (w 0x2c42182cb0086 0x20cc057802f1076 0x10e41c8021108a 0x2fec41582610cf1) (w 0x45d41f4837b16ca 0x10c418894f0772 0x211442180af1076 0x20cc16588390042)) (q (w 0x8425240438016 0x2aa044c0431072 0x256413380dd0186 0x20ac5fd88f70762) (w 0x20cc010884516aa 0x1b947b340ad805e 0xae433f87550932 0x20dc5968ffd0b26)))) (q (q (q (w 0x20ec09a84b907d2 0x2114017863f015a 0x1d1c00582cb0042 0x20c41dc894f121a) (w 0x20e402180891066 0x3f6c2c980988087 0x474044c9890196 0x210c017863f0016)) (q (w 0x23c404081e68133 0x31843db40818016 0x98423484330f06 0x16944f985310956) (w 0x363c33f8bc50eba 0x20f430b89bd07f6 0x20ec040882b028e 0x210c04c88370072))) (q (q (w 0x211400586e708be 0xbc02188390042 0x403c2dc8cb48133 0x4a404c40ad8e56) (w 0x6ea021c8390086 0x6cc41e809989c6 0x35e2061c00b034e 0x1b417d822701e2)) (q (w 0x2d940d181eb2212 0xfa4095800d06f6 0xee40628677121a 0x30c4f28831129e) (w 0x2bc41d80110a86 0x84422845f1086 0xb2c02182431072 0x284a036c00b1066))))) (q (q (q (q (w 0x2b8a061c12b05d6 0x9433540c58c2e 0x20f427181c70462 0x2434061800d018a) (w 0x211c418894f0772 0x2c41982cb00da 0x20e40108845005e 0x34a012c0430486)) (q (w 0xbc31f800b0112 0x20e40108845004a 0x20f40d98f6c80db 0x20ec040882b028e) (w 0x117c03688370072 0xbc02188390016 0x210c39580fc8073 0x211402180250072))) (q (q (w 0x2ad2012c8390042 0x10bc1c58363064e 0x1ed43d5895d156e 0x10bc1b1838b156e) (w 0xbc012800502ba 0xbc06080248073 0x1dcc35a8b2e8087 0xcc419a871f03aa)) (q (w 0x253c1dc890b0236 0xe442280431062 0xe6419802f004a 0x1f2c5c784e50f91) (w 0x3ff43d9883d0cfe 0xd8c25d838b156e 0xe4419842f0016 0x94017800502ba)))) (q (q (q (w 0xb5c69c81568087 0x20c44a7899480db 0x2114485811b00da 0x57401c82430086) (w 0xe6012802f000a 0x74c3c0818f0f81 0x35426483cf079a 0x2e144f280171cbe)) (q (w 0x1416b8af91a36 0x40fc2fd8178802f 0xe8404e87df015a 0xd8c1c58ab7125a) (w 0xbda021c005085e 0x46d47b44081a36a 0x30e485808101a2 0x30c5908037199d))) (q (q (w 0x242c217808101e2 0x117c2fa859f106e 0xbc01280050ada 0xbd458082f6806f) (w 0x242c38b853f18d2 0xe474b803711de 0xbc012800502ba 0x126435a8a30806f)) (q (w 0x7046b285df174a 0x45643b9408189c6 0x3bec57a86b503aa 0x242c08d8081107a) (w 0x211401b883b1b82 0x5c418826d0086 0x140ae800b0dce 0x5e01c802f004a)))))) (q (q (q (q (q (w 0xde3958b830ae1 0x57400b818d1755 0x10e01c8025000a 0x2adc04e815902f1) (w 0x31c204ec00506c6 0x204477883d0e1e 0x1b4418826d1b82 0x10c41d809d108a)) (q (w 0x57401c80171756 0x2c0178025000a 0x69c5a1883c802f 0x5c00589e51d82) (w 0x19846538be2804b 0xfcc0cd402f8c36 0x20f40d7881305fa 0x94418802f0073))) (q (q (w 0x117c00b80110016 0x20cc057883b004b 0x73c256402f9086 0x186c3308b430d36) (w 0x1b687e89888087 0x20f4040d04f106e 0x27600b800b0086 0xbe421802f023a)) (q (w 0x25641f98fd51935 0x2fec47b85b30762 0x1b9c30d8661021a 0x117c008872b0016) (w 0x20fc0178b551056 0x30e0108845002e 0x1743cb80bf0f09 0xb6c00c91af0206)))) (q (q (q (w 0x403417a82fd1026 0x1ea44fe4019835e 0x306a05fc72b181a 0x8e43d58a811d02) (w 0x6bc80688f9017e 0x2c37380c3107a 0xbc00b8021108a 0x172462e40bf907e)) (q (w 0x24b41708019072e 0x154405f88f70e9a 0x1b9c22f801116aa 0xbc39580170016) (w 0x460108845107e 0x164c06d81071c79 0x184a00cc00b0a86 0x147c4c88b1f0afa))) (q (q (w 0x1b34109849903aa 0xa341678cd90446 0x20c41dc8ca71682 0x20dc25c819d11f2) (w 0x172c30d86610032 0x211400b845f107a 0x20fc01787470042 0x66008883b0016)) (q (w 0x62036c06d002d 0x4441d80170102 0x211441f802f11ca 0xf1453f40118042) (w 0x20ac5f1826117f6 0x35c005869b1b8e 0x20e401088450022 0x1dec16d82f48033))))) (q (q (q (q (w 0xfdc1ff86971006 0x6bc50680fb187e 0x2bc41d8019107a 0x4400b800b0dce) (w 0x20f200cc8431072 0x22441b8fe71052 0x18fc005804d1076 0x5c01088450022)) (q (w 0x20e442180191066 0xbe03b8c088033 0x1c4c2a081fb13f9 0x37450185ab18ba) (w 0x2cac0b88c1b0fbe 0x99c74087b912b2 0x35c01780c911ee 0x4400b800b0dce))) (q (q (w 0x8442280190e56 0xea409d40779072 0x24b42558c5d05b2 0x1b44158ffd0192) (w 0x154403b883b01b6 0x1cac008800b0dce 0x20e401088450032 0x1b9c124406d9066)) (q (w 0x447f3872b0016 0x2fec0108845002e 0x211403688370192 0x6441c80110042) (w 0x4641c80190252 0x20ec02680251065 0x664218839013a 0x3cc3c081870691)))) (q (q (q (w 0x6a407d8c7d01f2 0x402012c0170022 0x944158dc70632 0x2c41980af1076) (w 0x210c00b80110352 0x3f4200cc019107e 0x20e401088450536 0x6600c80170022)) (q (w 0x1f0c0f486c112b1 0x1d343c386910f5e 0x17402f82db0e9e 0x9ec8aa82470e56) (w 0x8cc00c8c7d0b5e 0x20e401088450022 0xa843db4011802e 0x23dc47c83b10752))) (q (q (w 0x5c008800502ba 0x17d42cf8e908033 0x1441b856d08be 0x27e2012c0170022) (w 0x3f2424c81f916da 0x9441d83051b82 0x1c6c38e871f0e7e 0x3df46a58773107a)) (q (w 0x2c22f86cb14ba 0x4400288370ada 0x17402f8ffe804b 0x16bc13d824705b6) (w 0x1cac00c81570466 0x5744198025108a 0x20fc00b8011000a 0xe5c255812e8033)))))))) (q (q (q (q (q (q (q (w 0x23dc7fe892d05c2 0x1362fa807a804b 0x5c002815d0032 0x7241a6405d8022) (w 0x3e1c330851311aa 0x9b4761831a80db 0xbf441883f301e2 0x20f40d78ec11026)) (q (w 0x117c02e883b00da 0x20fc41b856d0016 0x4400b800502ba 0x91c16a91a680bb) (w 0x940ab83911062 0x211439588f71316 0x641e3834500ba 0x140ae800b0dce))) (q (q (w 0x1ee200cc0170022 0x9600283f9005e 0x5ac03080e512f1 0x2b82017c38b0a16) (w 0x9401781af201a 0x2adc1b1838b0fbe 0x2ca2012c42f000a 0x10bc0028b8f16b6)) (q (w 0x3d2017c7bb0fa6 0x398c64c880510da 0x3024812809516b6 0x1dca02ec42f000a) (w 0x77441891591a22 0x242c08d8b0503aa 0x6400b80111efa 0x10bc01b802480c3)))) (q (q (q (w 0xa3c4b783cc804b 0x1d3c363843a806f 0x1eec24580951022 0x94217805d005e) (w 0x2e7c1ff8fe2805f 0xbe0178a0d15ea 0xdc01791b522a9 0x9442280611066)) (q (w 0x140ae8019085e 0x2c37380170022 0x4600a88c88017 0x564cf90050019) (w 0x158403985271451 0x6655e83da802f 0x964bd89fb02f5 0x12d2017c51d036d))) (q (q (w 0x150c2ca89311962 0x1400e8044806f 0x26e2022c3390022 0x17636181d90762) (w 0x18ea01fc03f1229 0xac4634061834e 0x1de28a8dd080e7 0x1da03dc5c91389)) (q (w 0x21b42ff4077834e 0x344ef8d868103 0x15a48028f450e4a 0x177c43c40898826) (w 0x112400c4095840e 0x69c33f88828033 0x16ca04ed00d204a 0x466430d86631516))))) (q (q (q (q (w 0x30e7959080817f 0x6bc5388c55013d 0x32609c892c813f 0x3240948f051065) (w 0x165c6218021108a 0x2c41a88410a4a 0x4232068c11d0197 0xa601088450052)) (q (w 0x1a341d48a1d15c1 0x20fc0628ffd11ee 0x211441d872b0052 0x210400582030042) (w 0xe3406888330196 0x32c41d8021108a 0x37bc42240299072 0x2bc075828d0042))) (q (q (w 0x210c00588350282 0x20dc1ab85c6818b 0xa4062811c8197 0x3202068c8391082) (w 0x2c41a8595020e 0x2fec4ee40d38a86 0x3cc0f081e313ca 0x20fc5c28fd901f2)) (q (w 0x3a7441b820301a6 0x21141d7800b1056 0x427c24c40d38042 0x34c76f86af17c6) (w 0x20cc16580a11062 0x20d40a0802101a2 0x31441d88430016 0xa641c88410052)))) (q (q (q (w 0x2112062c0cb1055 0x20dc41580211592 0x2c41a88391886 0x2bc72588328197) (w 0x20ac01088450196 0x44c41a40cb9072 0x32c41d8e9d106e 0x34600588391056)) (q (w 0x57a069cd771061 0x324c41f40d58042 0x20c406a8c8101af 0x20d474e883701a2) (w 0x20ec41580290016 0x20e401088450196 0x2af406989568197 0x39e451483870a96))) (q (q (w 0x21142b08ab90892 0x2c41a85970042 0x2c4403140d19072 0x8442280d1107e) (w 0x2d22031c0291072 0x1ad48b08767129e 0x254c0f987230cba 0x18fc01088451062)) (q (w 0x20d441c84490ac2 0x446475640d18016 0x3f640ea911a81a7 0x158422480d1075e) (w 0x84422800b106a 0x190c44440d19072 0xdc4a280ab106e 0x20cc418905306f6)))))) (q (q (q (q (q (w 0x26d442183a3075e 0x20ec068883f1622 0x2114005883500c6 0x32c01488390042) (w 0x38fc5ae88168053 0xde2cc8141070e 0x2e441881270d05 0xa400588350282)) (q (w 0xb344cc81a080c7 0xdc50b8499029e 0x1d0c3c586310b32 0x23a01bc02d0282) (w 0xb44218149004a 0xf401580371076 0x96014800b106a 0x1d616b8f9700e9))) (q (q (w 0x331c18d873f0ed9 0x20c403a82cb1efa 0x80c01b883b004a 0x18c422802b0aa2) (w 0xa431f803d1086 0x9600588350282 0x574005801f11c9 0x574373908d000a)) (q (w 0x25201bc83b000a 0xdc4228f03142e 0x14942cc801d005a 0xa42b6883b119a) (w 0x9400588350282 0xf6056892c806f 0x20740c58d9f02d1 0x20ac01e88330a36)))) (q (q (q (w 0x2d541fc826d1656 0x80c0ae872b0976 0x2c41a81410aa2 0xdc0148025107e) (w 0x20c45528d3a807b 0xf439583630c2e 0x1441b815d0406 0xdc012883f0016)) (q (w 0x172414a403d8052 0x2046cf83d518ee 0x20cc0c68dd51aea 0x20fc01b86e70016) (w 0xac2a8815d004a 0x18e014803d108a 0x20ac385867f1281 0x8042f98d9509ca))) (q (q (w 0x18c165833d07de 0xdc012814104da 0x5740058835005a 0xf4422802b0aa2) (w 0x2044bc40758052 0x60423c8d9f19ae 0x36547b983ed103a 0x20ac03182cb1efa)) (q (w 0x1d44188a870c9e 0xb40ae861715c6 0x211401585510406 0x9441f8037007a) (w 0xa400588350282 0x1a0405b8980804b 0x12247018386806f 0x26bc5628e7901e2))))) (q (q (q (q (w 0x210401b883d0826 0x15b44668599004a 0x140ae800b106a 0xdc41e403d8052) (w 0x94420803d0a2a 0x20d42b688cd0b32 0xa4002815d0016 0x1ac74c40379076)) (q (w 0x19fc4a0882b002a 0x186c209863513be 0x15843a38037004a 0x311a00ac00b106a) (w 0x351c38785c91562 0x2c058874d0ea2 0x21043408ca50aa2 0x5441e8029004a))) (q (q (w 0x35c44224015806e 0xdc00a802b106e 0x172427b85f8802b 0x32940da8a83007b) (w 0x185c3408bff0c4e 0x19fc03b40638016 0x1c404440759f26 0x1d1c0478ac501e2)) (q (w 0x20f4209851500b6 0x20dc01b821d00c6 0xa400a883f000a 0x2c41a80251082) (w 0x173403a894080e3 0x20ac28d83d880eb 0x20f428a807100ea 0x2c41a805b00c6)))) (q (q (q (w 0x20fc0028837043a 0x944208037002a 0xf44bc405b8052 0x3b2c812803d994a) (w 0x87430b8b350d02 0x3d144e540639082 0x2e144f280f1034e 0x2c41a84130a2a)) (q (w 0x16c4188063107a 0x20fc0028837006e 0x20c0128029002a 0x36f440e40158052) (w 0x310c00a81231e36 0x211400588350b2e 0x9f437240258042 0x3e0433689ad10fe))) (q (q (w 0x210c012883d0086 0x7c29288330252 0x5400588351082 0x2c4441f40258042) (w 0x20d43ab883d0032 0x8442286e70016 0x6bc1d180928053 0x20cc0108845002a)) (q (w 0x20dc0128029015e 0x2c41a85971886 0xe8c8188698806f 0x2d1470e901d0942) (w 0x6441f86b700ba 0x20cc1538037107a 0x943738029015e 0x310c41b8597002a))))))) (q (q (q (q (q (q (w 0x211400588351076 0x146400a40198042 0xa6670883e804b 0x2c41a802510c6) (w 0x960108845002a 0x1d5c057898b1065 0x152c17f4037802a 0x10e2cb8e4307b6)) (q (w 0x20f402182bb107d 0x20c40128841006e 0x310c42288370032 0x5400588350042) (w 0x3a4410140199076 0x644668599002a 0x9641d800b106a 0x26bc73c8413017d))) (q (q (w 0x542cc8e91107a 0x2c41a8019119a 0x2c4442040379076 0x6441c8083004a) (w 0x19202dc037107e 0xc10985ad006a 0x458c000878d0f2e 0x6241cf8cd5219a)) (q (w 0xa9c8108e4102ea 0x16640028833095e 0x2c41a883b119a 0x20c0128841209a) (w 0x600a80191072 0x3fdc2778435012d 0x1d3425585c11da6 0x207401b883f0e9e)))) (q (q (q (w 0x53c0ce882b033e 0xec000805b108a 0x1664748883d0826 0x20ec0058835119a) (w 0x20c0128841209a 0x302c00a80191072 0x104c6f487110e2a 0x944208e91107a)) (q (w 0x6446680150b32 0x20fc00588351076 0xdc41f8e6f006e 0x600a80191072) (w 0x41c680390029 0xe41c8021108a 0x28400ccf4f1065 0x844228001004b))) (q (q (w 0x2c01240358016 0x44218021108a 0x944f28830804b 0x5441e81af0006) (w 0xb41c640039072 0x210400588350006 0x20e401088450002 0x210c01a8838804b)) (q (w 0x262c00a4035804a 0x31201bc021108a 0xdc419911106f6 0x9442180351062) (w 0x20d441c8003005a 0xe42080010016 0x20c0058005013d 0x1532012c0150006))))) (q (q (q (q (w 0x210400180250406 0x1da400640038016 0x137412685bb04b6 0x390c35a84d303fa) (w 0x11243318ead1246 0x1b9c000800b106a 0x9600a80030042 0x3cf42f7892f1c61)) (q (w 0x40d46108abd0bd6 0xb622485950a86 0x1d8431386e90bf1 0xbf438887150aaa) (w 0x6bc0008813173e 0xb441b80150006 0x42fa800b106a 0x11fa016c021108a))) (q (q (w 0xd62ca8f3d005e 0xd441b8405037d 0x19241f98427049a 0x1a1450689b70d6e) (w 0xb441f859d0c2e 0x40058835107a 0xc01088450dce 0x395c006402d802a)) (q (w 0x1446718abb005e 0x37ac75284131e7a 0x42e4067402f8b2a 0x3fc5f08f651772) (w 0x414c0ef803f01ee 0xbc41b8bfb1526 0x20fc35b824d014e 0x2c41a802d004a)))) (q (q (q (w 0x8442286e70002 0x9641c80150006 0x21140d783af0125 0x5400188390042) (w 0x20f2016c0251062 0x2c41a802d01a6 0x20c441c8021108a 0x944188029004a)) (q (w 0x5441c8021108a 0x298437685f8804b 0x20f43dd86b500f6 0x2e9c06183f912b2) (w 0x14dc806904d0002 0x1441b800b106a 0x9404180150006 0x945d380828053))) (q (q (w 0x45a2016c0150006 0x8c4fc84830a6a 0x454c2d989df0396 0x198c30d84132332) (w 0xa4422802d107a 0x1d1c373800b106a 0x540018005106e 0x272011c0250106)) (q (w 0x104c041918301e2 0x20d40128005106e 0x5bc2d540298016 0x1eec4bc81610a7a) (w 0x1ec677402d8bfa 0xa4c27b87bb12f2 0x87482686f30de2 0x3fec41e80290002)))))) (q (q (q (q (q (w 0x5401280830006 0xbc35d803c805f 0x20f4014821d209a 0xc011883f1ff6) (w 0x401280150106 0x28d403d802c805f 0x83a016c6870f76 0x302c0ec861500c2)) (q (w 0xbc33f802d0526 0x87441e84130052 0x20d4011883f1ff6 0x1441b80010016) (w 0x940418003209a 0x2ec4184001802a 0x5400180250002 0x179459c8db88003))) (q (q (w 0x38a001c0b30a26 0x2adc569400b8322 0xe043ad40159df6 0x277c2b340238002) (w 0x186c20985990cc6 0x287c00640258002 0x340c0c184c68053 0x112c0358484805b)) (q (w 0x104c08c85950a2a 0x2c64419402f8002 0x1c6c011882b0326 0x1a6c2718de31076) (w 0x8442281c5020a 0x8e000801d1072 0x20ac06f88d10add 0x20ec21f89ab043e)))) (q (q (q (w 0x2114419839d1082 0x400e88390042 0x300c08b8ddc806b 0x150c01a89890b26) (w 0xd6000801d1072 0x40cc3dc800b1795 0x13f435b850f18f6 0x20fc286814c8017)) (q (w 0x2c54601882b0016 0xcfc41d831308f6 0xd41e380af222e 0x21140e280231082) (w 0x20e401788350042 0x2e0008843003a 0xcec5cb8c031539 0x20e400588310047))) (q (q (w 0x2e0008843003a 0xc5a011c0010045 0xcec17181c50a2a 0x35a017c001093a) (w 0x1654420810907b6 0x211441a82031d4a 0xde00080210c3e 0x20c408c85951961)) (q (w 0xe60008543106a 0xe201dc1110705 0x38ec4194037806e 0x844228f4f0073) (w 0x17c03c403d8002 0x20aa01fc3f31766 0x13f401f8b691ad2 0x84422803d1082))))) (q (q (q (q (w 0x1bd41f4403d8002 0x20c41dc8b23222e 0x211400c803f8002 0x3d52028c03d0042) (w 0x210404288330076 0x20c4013883f00a2 0x2c01b8843007a 0x2e0008021108a)) (q (w 0x10408280351061 0x210c005883b015e 0x210c00e8839006e 0xd60888a388017) (w 0xde00081c50131 0xee000836d1bf9 0x26bc2cc8e790acd 0xf600084130a2a))) (q (q (w 0x37dc0d68b0f1985 0x143405285b1096e 0x41fc42a40418c36 0x16e47c800a80a3) (w 0x2bcc2dc8051126d 0x2564595882b125a 0x43958b5507f2 0x294077863880a3)) (q (w 0x71400587470a1a 0x300c014405d8002 0x138411482310092 0x40e284e30596) (w 0x2c3a380408053 0x1060008029038a 0x1ca440087350e09 0xd3436584cf09ae)))) (q (q (q (w 0x313c7c38edb1226 0x1fca024c0010cc2 0x39f40eb85c90852 0x49c72d8d730aee) (w 0x15627e83a700aa 0x17e37c829315ad 0x18600081cd14cd 0xe2441585cd081d)) (q (w 0x4164419896110d6 0x20d410185151082 0x40e2800b0c3e 0x8482c883880c7) (w 0x1c602d8065908a 0x20ac27e8f190561 0x1044358841107e 0x1c441989610052))) (q (q (w 0x20e4005883b00c6 0x71402d88450042 0xf441a40298002 0xc48c883e807b) (w 0x8441c803d09c6 0x8448c883880c7 0x19c1154071908a 0x944702881d03ea)) (q (w 0x12dc35888530a02 0x29402e85b10cfe 0x1c441f861b0a1a 0x7143a380631082) (w 0x40058845007a 0x18e060883e80bb 0x17441989610082 0x8441c8029007a))))))))) (q (q (q (q (q (q (q (q (w 0xa6000805b108a 0x211401090231071 0x76c8098fba807b 0x49c82e91ad0aee) (w 0x300c598800c8083 0x19fc432881d1cf6 0x198c03089df0c6a 0x210401e883f0c36)) (q (w 0x187c41a82030826 0x16c41d80290e8e 0x20fa01ec0010016 0x20e418a91370092) (w 0x12622f88450042 0xf402480551081 0x8441c800b1076 0xf6014805b108a))) (q (q (w 0x2d4c21391291f81 0x53c093819f1212 0x39e40ee81371066 0x26bc2cc8841107e) (w 0x20d41018413004a 0x20e400587470c3e 0x20fa012c8450042 0x117c41c806d226e)) (q (w 0x8489b88388093 0x2bcc1b9802c80ab 0xb60008969033e 0x1a1c2ea8c0900bd) (w 0xc840eb90ae80bb 0xeac3dd405f864a 0x12443ef805f074a 0x14f42e0813c80bf)))) (q (q (q (w 0x10a402e805e80c3 0x17609383a71fa6 0x8cc14f868919a1 0x13a43da805f1012) (w 0x49c030805d09e6 0x20cc016882b00bb 0x207402a883f00ca 0x9402488410c5e)) (q (w 0x8441c8029007a 0x9602d800b108a 0xa61738109061d 0xb6000833f10d5) (w 0xa201ac0010069 0x175450140298002 0x1260008968807b 0xba011c0231061))) (q (q (w 0x2a7441a8c0303e2 0xbe00088310676 0x9b419a81f11805 0x2c418833b153a) (w 0x242c41f40558002 0x20c402a80270236 0x40118839005e 0x6600c883a8047)) (q (w 0x20e401086f5108a 0x30bc3ea402f8002 0xb8c017851704da 0x441c800b1062) (w 0xd40198830805f 0x9441c802f0b26 0xce0128830805f 0x15c2088dcf0179))))) (q (q (q (q (w 0x48437a8517001a 0x8c03f8120806b 0x80c42080870002 0x1a5202ac00b0c3e) (w 0x25e4402902517a2 0x2a43268d9f0fbe 0x12645df84bf1c5a 0x2bcc47589711066)) (q (w 0x10bc005861f00fe 0x1540138023107e 0x117c2cf80870002 0xcc2b6883b00aa) (w 0x156005802f004a 0x210467a8e790069 0x9b420989af0b32 0x2c30f88350406))) (q (q (w 0x8e00082e30046 0xb8c19b81d51609 0x20fc01ac00104da 0x242a02bc001004e) (w 0x8c41f80570236 0x2c019802700aa 0x2e000802f004a 0x9da011c00117d5)) (q (w 0x24b2012c00b0056 0xbe00588430216 0xac42280010072 0x7b411640338016) (w 0x34241c3800d0482 0x2c5417382e5047e 0x14543a991170616 0x35a01cc001038a)))) (q (q (q (w 0x20c44b080390882 0xcc420802b108a 0x400580251066 0xaec069883e8073) (w 0x20e40198841108a 0x156005802b1062 0x1f5c7f083fd00f1 0x170c2db84fd0f6a)) (q (w 0x15c35e803080af 0x20dc01588450576 0x441991170016 0x15441a802f1ae6) (w 0x211401988410072 0x94418800b0056 0x94005854c804b 0x1a4037800c804b))) (q (q (w 0xc60058836805f 0xc3a019c0010615 0x418640398002 0x15e0008db280ab) (w 0xc4a02dc0010621 0x457940658002 0x1a6000811080cf 0x445a036c00105c5)) (q (w 0x41c0406f8002 0x1d6000896080e3 0x433a03bc001131d 0x452840798002) (w 0x20600089e080f7 0x2cca042c0011541 0x45f740898002 0x24e0008bf8811f)))))) (q (q (q (q (q (w 0x320a04ac001130d 0x464240978002 0x276000821e8133 0x3d5204fc0010de9) (w 0x467640a18002 0x29e0008d7c814b 0x36a2055c0011b01 0x44e740ad8002)) (q (w 0x2ce0008dc48163 0x380205bc00112fd 0x460140b98002 0x9e00080268177) (w 0x31a05ec00108e1 0x462740bf8002 0x1fe000807e8183 0x27a2061c00108f5))) (q (q (w 0x41b940c58002 0x32e0008bc8818f 0x16c2067c00110f9 0x40e240d18002) (w 0x356000833e81a7 0x3a206bc00112c5 0x43e340d98002 0x37e00081c281b7)) (q (w 0xcea027c001009d 0x40de40e38002 0x3a600086dc81cb 0x105a075c00102f9) (w 0x45be40ef8002 0x3ce0008b9681e3 0x2efa07ac00105a1 0x409040f78002)))) (q (q (q (w 0x3ee000836481f3 0x2102000c00101d9 0x210a01bc843006e 0xa348234097812e) (w 0x1ad439e89d3103a 0x2bc419839d0286 0x1a6c04b883b1056 0x210401b8843004a)) (q (w 0x23344b68844806f 0x210c012800b1076 0xac2524037806e 0x20ea01bc0370016) (w 0x1b3c1204025804a 0x20fc00580c1017a 0xee421869b0076 0x1d6005807501f5))) (q (q (w 0x19647dc8a2503fd 0x25c35a8958812f 0x1d3a04bc19d018e 0x20cc03a80970272) (w 0x20e439588631bb2 0x19840018005108a 0x2c01d883f0c36 0x210401280370062)) (q (w 0x31c02a40039062 0xee03890b4806f 0xc41980b5107d 0x15642180250012) (w 0x272404082d500b5 0x1ad432c81d503de 0x1084419800f01b6 0x34474789ed07e6))))) (q (q (q (q (w 0x15430d80430a1a 0x1d7c00186e70016 0x94421800901a6 0x1adc7c5800f8062) (w 0x3c0b18003107e 0xa14001400f81a6 0x244194003801e 0xc01288430013)) (q (w 0x2c45f400391f2 0x2112001c0031156 0x96005800f8056 0x12541f840038006) (w 0x10e063819d04ae 0x461a001c0031061 0xc027800b0056 0x1d60278b8880ab))) (q (q (w 0x210441d803f0135 0x15400183151066 0x283c06440318062 0x20cc4208057015e) (w 0xc02a800b0062 0xcbc0ea90528017 0x20cc41f83b900ae 0xc013806d0016)) (q (w 0xe2001c02500aa 0x20c2005c06901be 0x35403f80c30ea6 0xebc4bb8094804b) (w 0x37c03240279062 0x2dc05d8031801a 0xfc0798026807f 0x2d5406a884300de)))) (q (q (q (w 0x9641b80251056 0x62013c0cb0061 0x19c01b4025804a 0x96012883a8063) (w 0xde415809d0ea5 0x3d1c6b58d15126d 0x75c41f8c81106a 0x26ac7ec811b03ba)) (q (w 0x61c1d78be7123e 0x325c0504037806e 0x20ac0c3812d0176 0x1b41dc807f0662) (w 0x20dc01b8831013e 0x20ec0128019078e 0xebc01d8764804b 0x2aa01bc0e10136))) (q (q (w 0x35c409688431d3a 0x20c403683b90662 0x9441d8037013e 0x26ec00cc8390032) (w 0xde0418018804b 0x543f482050bf9 0x12ec595903f01ba 0x23dc4ac83970d82)) (q (w 0x56001883d0e56 0x7cc03680e303ed 0x20cc00a883f1062 0x560128019006e) (w 0x228201dcc410031 0x64002803b1e9e 0x1966ec883080ab 0x2cac1fc80a901cd))))))) (q (q (q (q (q (q (w 0x13c03240698e56 0x15400a883300d2 0x15603d81d0802b 0x20c405f8ad500a1) (w 0x19c4a4803080a3 0x27c028406581aa 0x6400a803b004a 0x20f200ac0190a9a)) (q (w 0x9660080198006 0x5641d8037002a 0x1f8c0d58c550e9d 0x2c426f40378f6e) (w 0xa7201dc839002a 0x19fc24c87db0a9e 0x2644cb80ad22ce 0x20aa028c07101ae))) (q (q (w 0x2104028806991da 0x20dc00a80191086 0x364034403b8076 0x541ce8ed9103a) (w 0x20e4421803b1082 0xec03a88308077 0x23e4057403b96a2 0x14601d8833002a)) (q (w 0x150c2c980bb0ac9 0x2240298e11106e 0x283c136832f1056 0x20c404f806d003e) (w 0x210441980af00a2 0xec41c8019002a 0xee02b8a0e803f 0x14600f8b510105)))) (q (q (q (w 0x20cc47c80f11061 0x14e00f80510106 0x17d4022c0451085 0x1a3401e40698ada) (w 0x1be041801e807b 0xec419407ba11a 0x20625d8ae08077 0x393c0d891410421)) (q (w 0x12ec044c7b90f0e 0x15dc389853f024a 0x20449b907f0ae2 0xfe45fd895900c2) (w 0x6400f803d062a 0x5403d803b1056 0x7e037805100a6 0x402d825503a1))) (q (q (w 0x6001806702da 0xe600180550071 0x20e200fc01f1081 0x20fa01dc0151886) (w 0x5e05a881d002e 0x5441c88311be6 0xf61e38343003e 0x264c05a8561107d)) (q (w 0x20c4003844b0b2e 0x5401383871072 0x210c0528071003e 0xfcc4a840078006) (w 0x2074017848112d6 0x112455c8dbb1cf2 0x20fc41c883d0b2e 0x1c15388311fe2))))) (q (q (q (q (w 0x54038803d014a 0xc421803b003e 0x2e4c00b40079056 0x7c00a88391062) (w 0xa9c2038830802f 0x6141d1801f002e 0x25444b54007800e 0x2c4038883707f6)) (q (w 0x20f4418882b106a 0x1c42180151072 0x7c7098e4b0006 0x52003c0750006) (w 0x20ca004c8430012 0x210c00488310122 0x7a003c007002a 0x1e0038009804a))) (q (q (w 0x1c940118599011d 0x20c00340018002 0x20cc03f882a800f 0x1e0048006802b) (w 0x2004c015106d 0x600180c7033a 0x20e200ac0f5007d 0x7400bc0070096)) (q (w 0x1c422401f9086 0x1c00f800e804b 0x20c482c8016801f 0x340428a76803f) (w 0x7c404980278176 0x9b4422832f03d6 0x1c03680e30016 0xbc0028072805f)))) (q (q (q (w 0x18741e3800f002e 0x1c001801f0c7e 0x1b41e0808a800b 0x9e403b403b81c6) (w 0xcbc02389a301ca 0x24c01381f10666 0xec071806d0016 0x238c017802a804f)) (q (w 0xbcc00180070c3a 0x14071806d001e 0x9e2002c01f078e 0xa4019800d008e) (w 0x30fa007c0e300da 0x1a045ff88870036 0xa600288328037 0x3a403580ef1201))) (q (q (w 0x20d40a080eb007e 0xa4017c2cb01aa 0x1c4208073004a 0x49c0d38f1c8067) (w 0x20c43408087005a 0xc00e8843107a 0x1c940d38a628077 0x354018802d00ce)) (q (w 0xa401d8016805b 0xc6003803300e6 0x210c2cf8065010d 0x8441c801d0052) (w 0xc422f85f5004a 0x452018c00700e6 0x177c24c80b3070e 0x166478181410bca)))))) (q (q (q (q (q (w 0xbc00288a5113e 0x1cc01280311082 0x18c418402f800e 0x8441c883b10ce) (w 0xbc0148841004a 0x3a6c067402f8062 0x210c01688ce8067 0x3540128d830086)) (q (w 0xc441d402d8006 0x4603480108077 0x6c76585d50065 0x28a01ec0610c2e) (w 0x11340cb80591e3e 0x2cc1c3800d03ea 0xf441f8561018a 0x29b2006c8350b32))) (q (q (w 0x4cc006403d8e5a 0x5c00c80211056 0x4441880d50092 0x14014802d0076) (w 0x84017803100e6 0x25e2006c007004a 0x1704093902518b6 0x13d463c82990066)) (q (w 0x20ac024881d164e 0x6434088311076 0xb402280d5002e 0x14010800d0052) (w 0xbc0188073004a 0x170401e4005800e 0x268c072800e801b 0x2c0f9832f0666)))) (q (q (q (w 0x52005c0e300da 0x2c30e80270172 0x94039800501c6 0xaa002c0070006) (w 0x1601280050aa2 0x56a005c00700e5 0x15dc81181d5084e 0x1400b812720ba)) (q (w 0x3e0128841106a 0x307a008c1950009 0x566ba8d9f1e8e 0x52007c00f1061) (w 0xe7c13a40118022 0xcdc04481d5051e 0x46c092811f0e26 0x130c26085770ae2))) (q (q (w 0x35d40088c15098a 0x14036831518ee 0x9b441980f70152 0x5c41e8083017e) (w 0x1400783151076 0x1c9401c400f8006 0x19c0118ad90686 0x4600285991e0e)) (q (w 0xc9435a839107b9 0x20fc09381dd1eea 0x20ac47688330f16 0x310c41c88310022) (w 0x33ec0984011800a 0x109c24c8337081a 0x2b1c32385df03aa 0x1ad405986090c2e))))) (q (q (q (q (w 0x370417783dd107e 0x20c008806d04da 0x310c2cc85251072 0x9441a883d1082) (w 0x2e0058003001e 0x3e00389d50025 0x74008c04d1085 0x2c002883b001e)) (q (w 0x20ec0bb8010801f 0x2340ae4011800a 0x3c41d8011002e 0x1e02007c0250016) (w 0x1c3c38980370c52 0x15cc40583a50852 0x75c8d68e7d0aee 0x140a8905d024e))) (q (q (w 0x20e4008c01d1086 0xc41e88310042 0x22009c0250016 0x74421808702a6) (w 0x94010883b1072 0xe2007c00f0026 0x1e405c8aab0176 0x1c00780728027)) (q (w 0x14fc2b9400f9082 0xd43148bb90236 0x13c054861715ea 0xc0028017107a) (w 0x94c1118212802b 0x7e41208b6d051a 0x1c6c3a08fc903aa 0x1b2c3a1831b0932)))) (q (q (q (w 0x660028dc100da 0x6441f8c770029 0x29c421826d002e 0x117c00f804f004a) (w 0x33200ac00f0016 0x3ef441f83050722 0x20c44198017000a 0x5e0018025107a)) (q (w 0x20cc01080570025 0x20dc012801700da 0x14007800b002a 0x4dc418400b9082) (w 0xc5407c400f800a 0x141e3800b001e 0x329400d8040801f 0x7442186811076))) (q (q (w 0x1cc01280211072 0x14418883d0016 0x1d4200ac0070006 0x210c34080150b92) (w 0x2c41d8073003a 0x940108839107a 0x2200ac0070006 0x544a08009801e)) (q (w 0x1cc00e88430d02 0x20e441e800b1076 0x1c00180250042 0x20f40088072802b) (w 0x5401280211072 0x22008c003000e 0xa4c00888311046 0x20ec00a84fd19a6)))))))) (q (q (q (w 0x8441c801d1086 0x20f40058073004a 0x260018007000a 0x14000c0011065) (w 0x17c0d5807c8023 0x207481586f909f6 0x67c093800d16a6 0x444158833029e)) (q (w 0x210c34086e7106a 0x20e40048073003a 0x20f400580250042 0x1c0018005001e) (w 0x3c000882a801b 0x347de805d000a 0x24039801d1086 0x2c01280211072))) (q (q (w 0xc0038005107a 0x20cc04f80128003 0x3c418806d004a 0x940108001000a) (w 0x62a8800700e6 0x802b0049 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  intro h12 h15 h28 h30 h44 h47 h52 h58 h59 h60 h64 h76 h110 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z985 u81 81),Z1729,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z272 u5 5),Z4042,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1167 85),Z1866,Z2764⟩,⟨(R Z480 u12 12),Z1320,Z2030,(R Z2906 u128 128)⟩,⟨Z777,Z1545,Z2205,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,(R Z1760 u97 97),Z2548⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4068,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1196,(R u37 Z1908 37),Z2793⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2052,(R u121 Z2942 121)⟩,⟨(R (R Z824 u76 76) u79 79),Z1562,(R (R Z2275 u76 76) u124 124),Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3936 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1791 u33 33),Z2606⟩,⟨⟨Z396,Z4115,Z396,Z396⟩,Z1221,(R u37 Z1959 37),Z2823⟩,⟨(R Z643 u5 5),(R (R Z1444 u76 76) u124 124),(R u57 Z2083 57),(R u121 Z3144 121)⟩,⟨Z922,Z1597,Z2339,Z3547⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,Z1129,Z1819,Z2674⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1256 u17 17),(R u101 Z2000 101),(R Z2855 u117 117)⟩,⟨Z709,(R u85 Z1493 85),Z2152,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z954,Z1644,Z2413,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R Z1735 u33 33),(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z288,Z4049,Z288,Z288⟩,(R u85 Z1171 85),Z1870,Z2768⟩,⟨Z495,Z1331,Z2034,(R Z2910 u128 128)⟩,⟨(R u15 Z785 15),Z1549,(R Z2217 u123 123),Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1037,Z1770,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z354,Z4072,Z354,Z354⟩,Z1201,(R u37 Z1912 37),Z2797⟩,⟨Z532,Z1373,Z2056,Z3105⟩,⟨Z894,(R u15 Z1569 15),(R u37 Z2296 37),Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z1799,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1225,(R u37 Z1971 37),(R Z2832 u53 53)⟩,⟨Z663,(R u21 Z1458 21),(R u121 Z2102 121),Z3166⟩,⟨Z927,Z1614,Z2343,Z3613⟩⟩,⟨⟨⟨Z174,Z4023,Z174,Z174⟩,(R u21 Z1133 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2680⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),Z2017,Z2862⟩,⟨(R Z721 u110 110),Z1530,(R (R Z2168 u110 110) u122 122),Z3251⟩,⟨(R Z962 u17 17),(R Z1654 u128 128),Z2425,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1751,(R Z2486 u128 128)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2773⟩,⟨Z505,(R Z1339 u122 122),Z2044,(R u57 Z2925 57)⟩,⟨Z792,Z1553,(R Z2222 u123 123),Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3924 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1041,Z1774,Z2583⟩,⟨⟨Z371,Z4103,Z371,Z371⟩,Z1206,(R u101 Z1932 101),(R Z2803 u117 117)⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1390 u123 123),Z2062,(R u57 Z3117 57)⟩,⟨Z899,(R u15 Z1573 15),(R u101 Z2320 101),Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),Z1809,Z2627⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1230,(R u101 Z1986 101),Z2840⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1470 u30 30) u157 157),Z2117,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z932 u81 81),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2347,Z3639⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,(R u21 Z1143 21),Z1845,Z2689⟩,⟨Z459,Z1288,Z2022,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z727 15),Z1537,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R Z3258 u123 123) u128 128)⟩,⟨Z970,(R Z1658 u128 128),(R Z2433 u79 79),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3870,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z1755,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z323 u5 5),Z4061,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1192,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2778 u53 53)⟩,⟨(R Z511 u76 76),Z1353,Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z817,Z1558,Z2260,Z3415⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3930 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1784,(R Z2591 u122 122)⟩,⟨⟨(R Z377 u136 136),Z4110,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1217,(R u101 Z1938 101),Z2812⟩,⟨(R u15 Z619 15),Z1421,(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨(R Z906 u17 17),Z1584,Z2332,Z3524⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,(R u85 Z1110 85),(R Z1814 u97 97),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1242 57),(R u101 Z1996 101),Z2850⟩,⟨Z684,(R u85 Z1482 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z943,Z1634,Z2353,Z3645⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4034,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u85 Z1157 85),Z1855,(R Z2697 u124 124)⟩,⟨Z476,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2026,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z736 15),Z1541,(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z980,Z1725,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z988 u81 81),Z1730,Z2468⟩,⟨⟨Z284,Z4043,Z284,Z284⟩,(R u85 Z1168 85),Z1867,Z2765⟩,⟨(R Z481 u12 12),Z1325,Z2031,(R Z2907 u128 128)⟩,⟨(R u15 Z779 15),Z1546,Z2207,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1030,(R Z1761 u97 97),Z2560⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4069,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1197,(R u37 Z1909 37),Z2794⟩,⟨(R u15 Z529 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2053,(R u121 Z2943 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R u15 Z1563 15),Z2276,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3938 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z1796,Z2610⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,Z1222,(R u37 Z1961 37),Z2824⟩,⟨Z650,(R (R Z1445 u76 76) u124 124),(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨Z923,(R Z1600 u79 79),Z2340,Z3551⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4018,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1130 21),Z1822,Z2676⟩,⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),Z2009,(R Z2856 u117 117)⟩,⟨Z718,Z1496,(R (R Z2164 u110 110) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z956,Z1646,Z2414,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R Z1737 u33 33),(R Z2483 u110 110)⟩,⟨⟨Z291,Z4050,Z291,Z291⟩,Z1180,(R u37 Z1873 37),Z2769⟩,⟨Z502,(R Z1336 u122 122),Z2035,(R Z2911 u128 128)⟩,⟨(R u15 Z786 15),Z1550,(R Z2219 u123 123),Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3918 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,Z1771,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z360,Z4075,Z360,Z360⟩,Z1202,(R u37 Z1913 37),Z2798⟩,⟨Z554,Z1375,Z2057,(R u57 Z3106 57)⟩,⟨Z896,(R u15 Z1570 15),(R (R Z2299 u47 47) u173 173),Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1102 u30 30) u150 150),Z1800,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,Z1226,(R u37 Z1974 37),Z2837⟩,⟨(R (R Z665 u69 69) u79 79),(R u21 Z1461 21),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z928,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2344,Z3632⟩⟩,⟨⟨⟨Z177,Z4024,Z177,Z177⟩,(R u21 Z1140 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2683⟩,⟨(R u65 Z449 65),(R u121 Z1277 121),Z2019,Z2863⟩,⟨(R Z722 u110 110),Z1532,(R (R Z2169 u110 110) u122 122),Z3252⟩,⟨Z967,(R Z1655 u128 128),(R Z2430 u79 79),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1752,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1189,(R u101 Z1889 101),(R Z2774 u53 53)⟩,⟨(R Z506 u76 76),(R Z1340 u122 122),Z2045,(R u57 Z2926 57)⟩,⟨Z793,Z1554,Z2250,Z3375⟩⟩,⟨⟨⟨Z87,(R (R Z3925 u12 12) u76 76),Z87,Z87⟩,(R u21 Z1044 21),Z1775,Z2586⟩,⟨⟨Z372,Z4105,Z372,Z372⟩,Z1213,(R u101 Z1934 101),(R Z2804 u117 117)⟩,⟨(R (R Z561 u76 76) u79 79),(R Z1391 u123 123),Z2063,(R u57 Z3118 57)⟩,⟨Z901,Z1575,(R u101 Z2322 101),Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z1810,Z2630⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1231,(R u101 Z1987 101),Z2841⟩,⟨Z671,(R u85 Z1475 85),Z2124,Z3193⟩,⟨(R Z934 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2348,Z3641⟩⟩,⟨⟨⟨Z186,Z4030,Z186,Z186⟩,(R u21 Z1144 21),Z1846,Z2692⟩,⟨Z465,Z1296,Z2023,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z729 15),Z1538,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R Z3259 u123 123) u128 128)⟩,⟨Z971,Z1712,(R Z2434 u79 79),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3872,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,Z1756,(R u121 Z2516 121)⟩,⟨⟨Z333,Z4063,Z333,Z333⟩,Z1193,Z1905,Z2790⟩,⟨Z512,Z1355,Z2049,(R u121 Z2939 121)⟩,⟨Z818,(R u15 Z1559 15),(R (R Z2272 u76 76) u124 124),Z3420⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3931 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z1785,(R Z2592 u122 122)⟩,⟨⟨(R Z379 u136 136),Z4112,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1218,(R u101 Z1941 101),Z2813⟩,⟨(R u15 Z621 15),Z1422,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨(R Z908 u17 17),Z1586,Z2333,Z3525⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,(R u85 Z1111 85),(R Z1815 u97 97),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1245 57),(R u101 Z1997 101),Z2851⟩,⟨Z689,(R u85 Z1487 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3209 u110 110) u122 122)⟩,⟨Z944,Z1635,Z2354,Z3649⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4035,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u85 Z1158 85),Z1858,(R Z2698 u124 124)⟩,⟨Z477,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2027,Z2886⟩,⟨(R u15 Z741 15),Z1542,Z2198,Z3317⟩,⟨Z981,Z1726,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3816,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z989,Z1732,Z2470⟩,⟨⟨Z285,Z4046,Z285,Z285⟩,(R u85 Z1169 85),Z1868,Z2766⟩,⟨Z491,Z1326,Z2032,Z2908⟩,⟨(R u15 Z780 15),Z1547,Z2211,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1035,(R Z1763 u97 97),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4070,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1199,(R u37 Z1910 37),Z2795⟩,⟨(R u15 Z530 15),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2054,(R u121 Z2944 121)⟩,⟨(R (R Z826 u76 76) u79 79),(R u15 Z1565 15),(R u37 Z2284 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3939 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),Z1797,Z2613⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,Z1223,(R u37 Z1962 37),(R Z2829 u53 53)⟩,⟨Z651,(R (R Z1446 u76 76) u124 124),(R u121 Z2096 121),(R Z3155 u117 117)⟩,⟨Z924,(R Z1603 u79 79),Z2341,Z3560⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4019,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1131 21),Z1825,Z2677⟩,⟨⟨(R u65 Z441 65),Z4163,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),Z2011,(R Z2858 u117 117)⟩,⟨(R Z719 u110 110),Z1527,(R (R Z2166 u110 110) u122 122),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R Z957 u17 17),Z1649,Z2416,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3823,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1001,Z1749,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z292,Z4053,Z292,Z292⟩,Z1182,(R u37 Z1875 37),Z2770⟩,⟨Z503,(R Z1337 u122 122),Z2042,(R u57 Z2923 57)⟩,⟨(R u15 Z787 15),Z1551,(R Z2220 u123 123),Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3922 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1039,Z1772,Z2579⟩,⟨⟨Z364,Z4077,Z364,Z364⟩,Z1203,(R u37 Z1914 37),Z2799⟩,⟨Z558,Z1384,Z2058,(R u57 Z3111 57)⟩,⟨Z897,Z1571,(R u101 Z2316 101),Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),Z1801,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,Z1227,(R (R Z1983 u47 47) u167 167),Z2838⟩,⟨(R (R Z666 u69 69) u79 79),(R u21 Z1462 21),(R u121 Z2109 121),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z929,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2345,Z3635⟩⟩,⟨⟨⟨Z179,Z4025,Z179,Z179⟩,(R u21 Z1141 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2685⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),Z2020,Z2869⟩,⟨(R Z723 u110 110),Z1533,Z2170,Z3253⟩,⟨Z968,(R Z1656 u128 128),(R Z2431 u79 79),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1753,Z2488⟩,⟨⟨(R u15 Z308 15),Z4057,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1190,(R u101 Z1891 101),(R Z2776 u53 53)⟩,⟨(R Z507 u76 76),Z1341,Z2046,(R u57 Z2927 57)⟩,⟨Z797,(R u15 Z1556 15),Z2251,Z3385⟩⟩,⟨⟨⟨Z88,(R (R Z3928 u12 12) u76 76),Z88,Z88⟩,(R u21 Z1046 21),Z1782,(R Z2588 u122 122)⟩,⟨⟨(R Z375 u136 136),Z4106,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1215,(R u101 Z1935 101),Z2806⟩,⟨(R (R Z563 u76 76) u79 79),(R Z1392 u123 123),Z2064,(R u57 Z3124 57)⟩,⟨Z903,Z1580,(R Z2325 u110 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z1811,Z2639⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R u101 Z1988 101),Z2842⟩,⟨Z672,(R u85 Z1478 85),Z2135,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z936,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2349,Z3642⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4032,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1154 u151 151),Z1849,(R Z2694 u124 124)⟩,⟨Z466,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2024,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u15 Z730 15),Z1539,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3260 u123 123) u128 128)⟩,⟨Z972,Z1723,Z2435,Z3745⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R (R Z3895 u12 12) u76 76),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1023,Z1757,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,Z1194,(R u37 Z1906 37),Z2791⟩,⟨(R u15 Z524 15),Z1358,Z2050,(R u121 Z2940 121)⟩,⟨Z819,Z1560,(R (R Z2273 u76 76) u124 124),Z3445⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3932 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1062 85),(R Z1787 u33 33),(R Z2593 u122 122)⟩,⟨⟨Z384,Z4113,Z384,Z384⟩,Z1219,(R Z1957 u110 110),Z2814⟩,⟨(R u15 Z622 15),Z1425,(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨Z920,Z1588,Z2335,Z3545⟩⟩,⟨⟨⟨Z151,Z3959,Z151,Z151⟩,(R u85 Z1112 85),(R Z1817 u97 97),(R Z2645 u123 123)⟩,⟨⟨(R Z429 u137 137),Z4147,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1248 57),(R u101 Z1998 101),Z2852⟩,⟨Z698,(R u85 Z1488 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z945,Z1638,Z2409,Z3651⟩⟩,⟨⟨⟨Z261,Z4038,Z261,Z261⟩,(R u85 Z1159 85),Z1859,(R Z2699 u124 124)⟩,⟨Z478,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2028,Z2888⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),Z1543,Z2201,Z3318⟩,⟨Z982,Z1727,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R Z1734 u33 33),Z2479⟩,⟨⟨Z287,Z4048,Z287,Z287⟩,(R u85 Z1170 85),Z1869,Z2767⟩,⟨Z492,Z1328,Z2033,(R Z2909 u128 128)⟩,⟨(R u15 Z781 15),Z1548,Z2214,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3911,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1036,Z1765,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1200,(R u37 Z1911 37),Z2796⟩,⟨(R u15 Z531 15),Z1372,Z2055,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z883,Z1566,(R u37 Z2285 37),Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),Z1798,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,Z1224,(R u37 Z1970 37),(R Z2830 u53 53)⟩,⟨Z654,Z1447,(R u121 Z2100 121),Z3158⟩,⟨Z925,Z1606,Z2342,Z3609⟩⟩,⟨⟨⟨Z173,Z4022,Z173,Z173⟩,(R u21 Z1132 21),Z1831,Z2679⟩,⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),Z2016,Z2859⟩,⟨(R Z720 u110 110),Z1529,(R Z2167 u122 122),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R Z959 u17 17),Z1653,Z2420,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1750,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z293,Z4054,Z293,Z293⟩,Z1187,(R u37 Z1879 37),Z2771⟩,⟨Z504,(R Z1338 u122 122),Z2043,(R u57 Z2924 57)⟩,⟨Z791,Z1552,(R Z2221 u123 123),Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3923 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1040,Z1773,Z2580⟩,⟨⟨Z370,Z4078,Z370,Z370⟩,Z1205,(R Z1931 u166 166),(R Z2802 u117 117)⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1389 u123 123),Z2060,(R u57 Z3112 57)⟩,⟨Z898,(R u15 Z1572 15),(R u101 Z2317 101),Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),Z1808,Z2626⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,Z1228,(R u101 Z1985 101),Z2839⟩,⟨(R (R Z668 u69 69) u79 79),(R u21 Z1467 21),(R Z2112 u97 97),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z930 u81 81),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2346,Z3637⟩⟩,⟨⟨⟨Z180,Z4026,Z180,Z180⟩,(R u21 Z1142 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2686⟩,⟨Z455,(R Z1282 u81 81),Z2021,Z2875⟩,⟨(R u15 Z725 15),Z1536,Z2185,Z3257⟩,⟨Z969,(R Z1657 u128 128),(R Z2432 u79 79),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,Z1754,(R u57 Z2490 57)⟩,⟨⟨(R u15 Z309 15),Z4058,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1191,(R u101 Z1895 101),(R Z2777 u53 53)⟩,⟨(R Z508 u76 76),Z1352,Z2047,(R u57 Z2928 57)⟩,⟨(R Z803 u12 12),Z1557,Z2254,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3929 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),Z1783,(R Z2589 u122 122)⟩,⟨⟨(R Z376 u136 136),Z4107,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1216,(R u101 Z1937 101),Z2811⟩,⟨Z618,(R Z1393 u123 123),(R u57 Z2067 57),(R Z3129 u53 53)⟩,⟨(R Z904 u17 17),Z1583,Z2330,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R Z1813 u97 97),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1239 57),(R u101 Z1995 101),Z2849⟩,⟨Z678,(R u85 Z1481 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u128 128)⟩,⟨Z941,Z1633,Z2351,Z3644⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4033,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1156 85),Z1853,(R Z2695 u124 124)⟩,⟨Z469,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z735 15),Z1540,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R Z3262 u123 123) u128 128)⟩,⟨Z979,Z1724,Z2450,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1026,Z1758,Z2541⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4067,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1195,(R u37 Z1907 37),Z2792⟩,⟨(R u15 Z525 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2051,(R u121 Z2941 121)⟩,⟨Z823,(R u15 Z1561 15),(R (R Z2274 u76 76) u124 124),Z3471⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3933 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R Z1788 u33 33),Z2594⟩,⟨⟨Z395,Z4114,Z395,Z395⟩,Z1220,Z1958,Z2815⟩,⟨(R u15 Z634 15),Z1431,(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z921,Z1592,Z2336,Z3546⟩⟩,⟨⟨⟨Z157,Z3960,Z157,Z157⟩,Z1128,Z1818,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R u101 Z1999 101),(R Z2853 u117 117)⟩,⟨Z700,(R u85 Z1490 85),Z2147,Z3211⟩,⟨Z946,Z1640,Z2411,Z3661⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,(R u85 Z1166 85),Z1865,Z2753⟩,⟨Z479,Z1317,Z2029,Z2891⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),Z1544,Z2203,Z3319⟩,⟨(R Z983 u81 81),Z1728,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
