import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 15906513101) (lf 1859795)) (node (node (lf 92919001325701) (lf 16107864148) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607917) (lf 972894631594852500) (lf 9482770506747171700928)) (node (lf 810731505810817156) (lf 33538661785629) (lf 68725718491165) (lf 3506487)) (node (lf 14966595735) (lf 581699) (lf 1613989) (lf 3187075))) (node (node (node (lf 2483134469) (lf 138549740404776) (lf 2483134469) (lf 2483134469)) (lf 1532079) (lf 14027448463) (lf 17114816699)) (node (node (lf 112161729937549) (lf 2031723) (lf 112161729937549) (lf 112161729937549)) (lf 12148170899) (lf 123709622509781) (lf 3514795)) (node (lf 10268893331) (lf 1135012671898681516) (lf 53332690001999) (lf 3408201)) (node (lf 53328528777233) (lf 117111747289221) (lf 893035) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 16107618358) (lf 1543577607) (lf 1543577607)) (lf 8707709976289488437388) (lf 132505178595473) (lf 1720444884832075870)) (node (lf 1204243) (lf 1499191) (lf 136904298930377) (lf 3293467)) (node (lf 1253401) (lf 140200686117047) (lf 14967070935) (lf 3490133)) (node (lf 1008911880453030032) (lf 927851487757353094) (lf 16980484301) (lf 109961363914776))) (node (node (node (lf 40134925950983) (lf 15033983072) (lf 40134925950983) (lf 40134925950983)) (lf 1450033) (lf 5839151123) (lf 141304358969569)) (node (lf 46731190542357) (lf 12685107355) (lf 1810525) (lf 3260715)) (node (lf 972865490711134344) (lf 1441187619047702560) (lf 123710025212113) (lf 3539297)) (node (lf 12148121765) (lf 1794253) (lf 141303419363537) (lf 13422362652)))) (node (node (node (node (lf 1597573) (lf 2031651) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 14832738445) (lf 17249018073)) (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 52232641372183) (lf 3187075)) (node (lf 954862087250813060) (lf 95509714816837451367415836) (lf 123709890928845) (lf 3350935)) (node (lf 14966841495) (lf 1630403) (lf 196819964149798) (lf 3416479))) (node (node (node (lf 9463472261) (lf 109963242962996) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 16040845519) (lf 1711436586065690684)) (node (node (lf 11745239183) (lf 17047617662) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 123709622509769) (lf 3178765)) (node (lf 12282175639) (lf 35738356211759) (lf 69825364418639) (lf 3539273)) (node (lf 53330676293657) (lf 1630279) (lf 1941739) (lf 109960827043856))) (node (node (node (lf 10134560903) (lf 116561118134336) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 132505178579089) (lf 14093884496544365527102)) (node (lf 10134659219) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3178789)) (node (lf 10330320810210796666888) (lf 12819325111) (lf 17114587351) (lf 3424599)) (node (lf 1466531) (lf 40136939708425) (lf 9298240007368015970476) (lf 15771828248))) (node (node (node (lf 22541666230281) (lf 2031811) (lf 22541666230281) (lf 22541666230281)) (lf 26941055115281) (lf 14698602707) (lf 141304358772929)) (node (lf 29139004465157) (lf 35738222026805) (lf 68725718605909) (lf 3211569)) (node (lf 12550627475) (lf 141300197744817) (lf 123709890961569) (lf 3457383)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 17248952497) (lf 1966108)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 5436465223) (lf 8389615707)) (node (node (lf 7379454317793767399556) (lf 15033262176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1466419) (lf 1540282755446259734) (lf 3260675)) (node (lf 30238247673863) (lf 106115557138605) (lf 1008927827197329612) (lf 3506497)) (node (lf 999903581619568782) (lf 42336097181701) (lf 1974473) (lf 3359103))) (node (node (node (lf 10000375941) (lf 16644472884) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 53331750412361) (lf 139105067049149)) (node (lf 13892968591) (lf 1387137825643986964) (lf 119311441666201) (lf 3293463)) (node (lf 118209782161559) (lf 69823216672815) (lf 15101321435) (lf 3293515)) (node (lf 15100813465) (lf 47833655336967) (lf 1639378441399517228) (lf 16644177936))) (node (node (node (lf 13355835527) (lf 16644571200) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 8855378520966094717072) (lf 1153061709118423230)) (node (lf 1220629) (lf 104465887019174) (lf 6376104027) (lf 3375401)) (node (lf 1261025489527668744) (lf 140200551833775) (lf 53332689952801) (lf 3391835)) (node (lf 24741763391493) (lf 1477224663142154248) (lf 13503584176538449985582) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 123158724870216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11215908654132681342992) (lf 1531274456545771540) (lf 141304224686305)) (node (lf 83418980732527781374738436) (lf 68723570860085) (lf 68725987057749) (lf 3424565)) (node (lf 33537319477269) (lf 141300197728417) (lf 9445746397716005126304) (lf 3309933)) (node (lf 3691323431) (lf 7315529805) (lf 1007667) (lf 11275624488)))) (node (node (node (node (lf 872488965) (lf 117659019165736) (lf 872488965) (lf 872488965)) (lf 10994736881380318609442) (lf 7449862223) (lf 17114833147)) (node (node (lf 112709673787525) (lf 138553498501216) (lf 112709673787525) (lf 112709673787525)) (lf 3959873587) (lf 999917878962176150) (lf 3350935)) (node (lf 47832446984199) (lf 864795044787683500) (lf 1135030266232471756) (lf 3227973)) (node (lf 18143888220177) (lf 14295834821) (lf 1646761) (lf 3506559))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 12396644407632502292496) (lf 1153060609606779068)) (node (lf 7674638247921714299016) (lf 103366241173652) (lf 123709622493337) (lf 3473689)) (node (lf 12282159239) (lf 12953575611) (lf 140202833862863) (lf 3375445)) (node (lf 106113677861009) (lf 118211393167559) (lf 16175177901) (lf 98966247473176))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226767) (lf 5839167571) (lf 141304359002353)) (node (lf 29139004465171) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 3506473)) (node (lf 720660063086346376) (lf 1581121) (lf 12986944728738600452128) (lf 3408225)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 1080995317913600174) (lf 12214255644))) (node (node (node (lf 92919001325703) (lf 139651399532616) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849681) (lf 121510599237781) (lf 141303956250817)) (node (lf 99516071190661) (lf 68723839311925) (lf 68725987057693) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 9445602264933595480224) (lf 1941731) (lf 3482023)) (node (lf 100617059377319) (lf 7315628109) (lf 1666398938913718322) (lf 1597603))))) (node (node (node (node (node (lf 1106053) (lf 1925283) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 14832738501) (lf 1859763)) (node (node (lf 110511187370117) (lf 16644735060) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833297) (lf 990909030104334484) (lf 9482770506747171569856)) (node (lf 954846693886673028) (lf 68723570810925) (lf 123709890978005) (lf 3522871)) (node (lf 12819062935) (lf 680003) (lf 129757540286628) (lf 3219847))) (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 14966972615) (lf 9372081034554964132026)) (node (node (lf 112161729912964) (lf 2031851) (lf 112161729912964) (lf 112161729912964)) (lf 12550856883) (lf 119311441764553) (lf 3547567)) (node (lf 100615582834835) (lf 1564735) (lf 69825498701911) (lf 3424585)) (node (lf 53330676293661) (lf 13758931077) (lf 909419) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 16644489270) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 123709085556937) (lf 1720444884832075838)) (node (lf 1543675923) (lf 34638307581975) (lf 123709622395033) (lf 3391773)) (node (lf 18143619768341) (lf 12953575599) (lf 17114587355) (lf 3539285)) (node (lf 303139) (lf 963880284776317062) (lf 16980484269) (lf 116558433779736))) (node (node (node (lf 22541666164741) (lf 1966147) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 14430150867) (lf 141304358969537)) (node (lf 29138736029701) (lf 12819325083) (lf 53332555817045) (lf 3309867)) (node (lf 972865490711117960) (lf 1441187619047604256) (lf 141302345490649) (lf 3359079)) (node (lf 12148056197) (lf 1695939) (lf 141303419363505) (lf 14227767324)))) (node (node (node (node (lf 1204359) (lf 2031779) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 15906480269) (lf 17181909208)) (node (node (lf 7379454313395251101828) (lf 15772336214) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607889) (lf 1540282755446358086) (lf 3195139)) (node (lf 1237015) (lf 106115557187765) (lf 139103322218709) (lf 3375425)) (node (lf 855771900466610318) (lf 1728707) (lf 196819158614054) (lf 3441021))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 3288702989) (lf 16040714383) (lf 1711436586065559612)) (node (node (lf 13892722831) (lf 16913465468) (lf 13892722831) (lf 13892722831)) (lf 11363464594523139899412) (lf 136904298930391) (lf 3178773)) (node (lf 14429659287) (lf 69823350956087) (lf 12913288357932669026382) (lf 3162443)) (node (lf 53330676293649) (lf 47834058006599) (lf 1958123) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 132506252353737) (lf 141304358756543)) (node (lf 12013756563) (lf 1396149973036613654) (lf 8265118743802991411352) (lf 3227941)) (node (lf 1261025489527685140) (lf 140200551866551) (lf 17114587343) (lf 3473751)) (node (lf 1859747) (lf 44535120437257) (lf 1957999) (lf 16107372568))) (node (node (node (lf 40133852274697) (lf 17047249022) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 14430134419) (lf 141304224751857)) (node (lf 46731190509573) (lf 35738222026781) (lf 51133398294557) (lf 3309873)) (node (lf 14698111123) (lf 141300197744801) (lf 9445746397716005191888) (lf 3506535)) (node (lf 25841275035655) (lf 1679437) (lf 9445818464107209818288) (lf 2031644)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 6376005711) (lf 8389615675)) (node (node (lf 1155085) (lf 15772418144) (lf 1155085) (lf 1155085)) (lf 3691421747) (lf 122610110881943) (lf 3293443)) (node (lf 47830433718279) (lf 139101174472885) (lf 1135030266232520916) (lf 3522881)) (node (lf 999903581619536014) (lf 46734143692805) (lf 1974441) (lf 3383707))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 53331750412305) (lf 141304224522429)) (node (lf 927837190414786694) (lf 1387141674136010772) (lf 136903762043033) (lf 3375385)) (node (lf 12282159251) (lf 11732696719620923932718) (lf 123710025162959) (lf 3342667)) (node (lf 12953329809) (lf 4899528711) (lf 1639370194860736556) (lf 10200776728))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 8855446076609906933904) (lf 1153061708313116862)) (node (lf 15944596496403) (lf 104465887019158) (lf 6241869851) (lf 3408169)) (node (lf 88520954929301) (lf 17114325175) (lf 1585320401457348688) (lf 3211615)) (node (lf 29139809902597) (lf 1477224663142137864) (lf 140203907735759) (lf 1335324))) (node (node (node (lf 84122371432583) (lf 16107765832) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 1531270608053633044) (lf 141304224686273)) (node (lf 99516071190675) (lf 68723570860061) (lf 53332555767837) (lf 3473717)) (node (lf 51129505521685) (lf 869299194305052832) (lf 9445746397715736690848) (lf 3342701)) (node (lf 2751782919) (lf 6241755205) (lf 811091) (lf 12080930868)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 14027448519) (lf 16980599003)) (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (lf 3691405331) (lf 972895731106496662) (lf 3416479)) (node (lf 10256632912558071889926) (lf 1135012671898730676) (lf 1826911) (lf 3293509)) (node (lf 35736342732825) (lf 117111478853765) (lf 16712081609) (lf 3539327))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 123709085573321) (lf 1139548160517701820)) (node (lf 7674638256168252850316) (lf 99517749035156) (lf 136903762026697) (lf 3490073)) (node (lf 14429642887) (lf 140200686117051) (lf 15101321423) (lf 3391829)) (node (lf 123705863905425) (lf 118210990497927) (lf 139104396091597) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 6107603027) (lf 141304359002337)) (node (lf 46731190509587) (lf 4228358203) (lf 14967087323) (lf 3522857)) (node (lf 7969714099905612644488) (lf 35738356260897) (lf 1585320401457250336) (lf 3440993)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 12885426204))) (node (node (node (lf 110511187370119) (lf 117661971955796) (lf 110511187370119) (lf 110511187370119)) (lf 106114751766697) (lf 121510330671253) (lf 141303956119745)) (node (lf 117108257235077) (lf 35738221912093) (lf 68725718556749) (lf 3408183)) (node (lf 85837127663781805736280076) (lf 1153027620231053472) (lf 1859749) (lf 3359091)) (node (lf 100616656707719) (lf 100344827939109294114897932) (lf 2056419) (lf 13423108168))))) (node (node (node (node (node (lf 1204357) (lf 1966115) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 13758931085) (lf 1728691)) (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 990910679573102740) (lf 9482770506746634698944)) (node (lf 954862087250813074) (lf 68723570810909) (lf 139103322218715) (lf 3277117)) (node (lf 12819030159) (lf 811075) (lf 7449665575) (lf 3375485))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 16040714439) (lf 2072701)) (node (node (lf 9731956871) (lf 2031856) (lf 9731956871) (lf 9731956871)) (lf 12282388627) (lf 136903762043093) (lf 3383707)) (node (lf 118207768879251) (lf 35738356244535) (lf 69825498701903) (lf 3457353)) (node (lf 35736342700049) (lf 14295801989) (lf 876643) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 139650191573046) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 132506252353741) (lf 1720444884831944766)) (node (lf 1812111379) (lf 1396149973036711974) (lf 136904298930329) (lf 3440925)) (node (lf 13745439023113) (lf 140200686117039) (lf 140202699579599) (lf 3359063)) (node (lf 1351843) (lf 1646665) (lf 15906480301) (lf 117657945423896))) (node (node (node (lf 40133852209157) (lf 1966275) (lf 40133852209157) (lf 40133852209157)) (lf 26941189333009) (lf 14698586323) (lf 141304358904033)) (node (lf 46730922074117) (lf 12550824091) (lf 68725987057755) (lf 3326251)) (node (lf 1269787) (lf 1441187618913386528) (lf 123710025179297) (lf 3408231)) (node (lf 6641602578041397330052) (lf 1794255) (lf 16175177937) (lf 14362001436)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 8707854109071898083468) (lf 2056315)) (node (node (lf 7379454317793297612932) (lf 16107880534) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7084346957107568115856) (lf 1540282755446358038) (lf 3227907)) (node (lf 30238247673875) (lf 139101174472891) (lf 139103322218701) (lf 3408193)) (node (lf 999887088542466190) (lf 1613893) (lf 196819963920422) (lf 3506557))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 8781650092566125265038) (lf 14020088513050138345532)) (node (node (lf 11745222791) (lf 17047683198) (lf 11745222791) (lf 11745222791)) (lf 1387141674136125476) (lf 123709622509721) (lf 3211543)) (node (lf 100615582834823) (lf 69823350956079) (lf 123710025195735) (lf 3195211)) (node (lf 10805780625) (lf 5302198343) (lf 2056427) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 132505178546321) (lf 1153061709118554334)) (node (lf 14161240211) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 3309861)) (node (lf 1261021641035644936) (lf 17114325179) (lf 9371954918371161194702) (lf 3490135)) (node (lf 1351717) (lf 1477224663142154308) (lf 8523735119) (lf 16644243480))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 1744981) (lf 141304224751841)) (node (lf 46732801187861) (lf 68723839311931) (lf 68725718605853) (lf 3375413)) (node (lf 14698373275) (lf 106115557105825) (lf 8302034753247350751392) (lf 3539303)) (node (lf 3154452519) (lf 5436448837) (lf 1007715) (lf 16912449564)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 7449747535) (lf 8523833435)) (node (node (lf 9887797121270329483268) (lf 16107962464) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 119311441649815) (lf 3318163)) (node (lf 47832447000599) (lf 139101174472877) (lf 1135030266232520908) (lf 3547567)) (node (lf 999903581216882830) (lf 11953832472922519257092) (lf 2040009) (lf 3408255))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 53331750395977) (lf 1153060609606910172)) (node (lf 1187857) (lf 103915996881045) (lf 123709622493385) (lf 3408153)) (node (lf 14429642899) (lf 11732696719070832541742) (lf 140202833862871) (lf 3391821)) (node (lf 15100813457) (lf 5839118407) (lf 16980517101) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 139650862661696) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 8855446076609772716176) (lf 1148555359906676926)) (node (lf 29138736029715) (lf 100617260679318) (lf 6376087635) (lf 3424553)) (node (lf 119307817394327) (lf 17114325167) (lf 12986944728738600452128) (lf 3318163)) (node (lf 10773096719422698307588) (lf 13490512009) (lf 140203907735727) (lf 11274616860))) (node (node (node (lf 92918464454791) (lf 16644636744) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783057) (lf 12544200348022960848916) (lf 141304224555201)) (node (lf 117108257235091) (lf 35738221977645) (lf 68725987057741) (lf 3506485)) (node (lf 33537050976269) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3211631)) (node (lf 3691372583) (lf 7315497029) (lf 811059) (lf 12215148598)))) (node (node (node (node (lf 2483101701) (lf 16107503656) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 14966989007) (lf 16980598971)) (node (node (lf 112711552835717) (lf 1966187) (lf 112711552835717) (lf 112711552835717)) (lf 12282405043) (lf 999917878962077846) (lf 3449251)) (node (lf 10256777027746147745798) (lf 1135012671898730668) (lf 53332690034775) (lf 3342661)) (node (lf 53328528777241) (lf 13490495621) (lf 16174882985) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 132506252353743) (lf 1153060608667254972)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 119311307448473) (lf 3522841)) (node (lf 14429905047) (lf 106115691372719) (lf 17114603743) (lf 3424597)) (node (lf 123708011454617) (lf 118211393151111) (lf 139104396091565) (lf 105563317338136))) (node (node (node (lf 22541666164743) (lf 14362894422) (lf 22541666164743) (lf 22541666164743)) (lf 16040452239) (lf 5704933395) (lf 141304359002305)) (node (lf 15944596496389) (lf 4094124083) (lf 14698569883) (lf 3162411)) (node (lf 972865490711134356) (lf 11806208975238779502624) (lf 1585320401323032608) (lf 3490145)) (node (lf 99517145063557) (lf 1695949) (lf 16175194349) (lf 548892))) (node (node (node (lf 84122371432581) (lf 123159530176596) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 990910679573217476) (lf 141303419248833)) (node (lf 117110136316053) (lf 68723839311917) (lf 51132995575837) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 1153027620096835744) (lf 1941701) (lf 3252619)) (node (lf 100617059360903) (lf 14027432133) (lf 2056403) (lf 14228414548))))) (node (node (node (node (node (lf 1335429) (lf 1966243) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 15906611405) (lf 137454121795762)) (node (node (lf 110511187435657) (lf 139652204838996) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 1761367) (lf 3162371)) (node (lf 954862087049461892) (lf 68723570745373) (lf 139103053766869) (lf 3277119)) (node (lf 14966513807) (lf 1614019) (lf 196819964149830) (lf 3391869))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 13893165199) (lf 1711436586065690716)) (node (node (lf 96216999387271) (lf 16913399932) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 119311441764505) (lf 3178761)) (node (lf 10268893319) (lf 69823350956091) (lf 69825364451415) (lf 3490121)) (node (lf 53328528744465) (lf 7822338331541218279556) (lf 1007723) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 123709085556881) (lf 1720444884026638398)) (node (lf 1812127763) (lf 1396149973036711958) (lf 136903761928345) (lf 3522845)) (node (lf 10330320810210796666888) (lf 17114341567) (lf 14967038159) (lf 3408215)) (node (lf 1368227) (lf 44535120453701) (lf 139104127393965) (lf 123155503644696))) (node (node (node (lf 40134925950981) (lf 2031683) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605737) (lf 14295916691) (lf 141304358904001)) (node (lf 46732801155093) (lf 1548349) (lf 53332555816989) (lf 3178801)) (node (lf 1270064576834265106) (lf 106115691421873) (lf 141302345490593) (lf 3424615)) (node (lf 1368103) (lf 1794243) (lf 17248952529) (lf 15033171996)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 1695823) (lf 8523849851)) (node (node (lf 7379454317793767399558) (lf 16644751446) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 3252619)) (node (lf 47830433718291) (lf 139100906021045) (lf 139103053717709) (lf 3440961)) (node (lf 999903581619568790) (lf 46734412161093) (lf 2040049) (lf 3539325))) (node (node (node (lf 13221568645) (lf 16107601972) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 13892706439) (lf 139654889193596) (lf 13892706439) (lf 13892706439)) (lf 1387141674136125460) (lf 136903762043081) (lf 3277079)) (node (lf 118207768879239) (lf 69823216705591) (lf 140202833862875) (lf 3244363)) (node (lf 12953329817) (lf 5839069255) (lf 1941613) (lf 16107307024))) (node (node (node (lf 11208351879) (lf 16107700288) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 132506252353681) (lf 1153061709118554302)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 9150593986187843141784) (lf 3326245)) (node (lf 1261025489527685128) (lf 12819292335) (lf 1843297) (lf 3539287)) (node (lf 29140078370853) (lf 1477220814650114056) (lf 8523735087) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 11215841098488869093392) (lf 1531274456545771588) (lf 141304224751809)) (node (lf 83417800140907063963435012) (lf 33539064504349) (lf 53332555767885) (lf 3391797)) (node (lf 119859250946194) (lf 141300197728433) (lf 9445746397716005191840) (lf 3178861)) (node (lf 30239321546759) (lf 6241787981) (lf 1007699) (lf 17046683676)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 483373) (lf 6375989319) (lf 8523833403)) (node (node (lf 95117487743109) (lf 16644833376) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 999917878962176198) (lf 3326211)) (node (lf 47832446984211) (lf 139100905971885) (lf 1135028616763703500) (lf 3178821)) (node (lf 1318945) (lf 11953868503918561476612) (lf 2039977) (lf 3441023))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 53331750363153) (lf 1153060609606910140)) (node (lf 6493974569610265067656) (lf 103366241173668) (lf 136904298930389) (lf 3424537)) (node (lf 118209782145171) (lf 106115691405495) (lf 15101321431) (lf 3178833)) (node (lf 15101075617) (lf 5839052807) (lf 16175177933) (lf 92369177608216))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 1728595) (lf 141304359002361)) (node (lf 46730922074131) (lf 104465886920854) (lf 6376087579) (lf 3457321)) (node (lf 119307817394325) (lf 9371810785588751548590) (lf 1585320401457348640) (lf 3375457)) (node (lf 10773132750418740527108) (lf 13490495625) (lf 132507191861423) (lf 12080021532))) (node (node (node (lf 110510650499207) (lf 138551887888456) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607919) (lf 1531274456545656852) (lf 141303956250849)) (node (lf 117110136283283) (lf 35738221977629) (lf 53332555702301) (lf 3522869)) (node (lf 85835946946058649289785356) (lf 1153027620231151776) (lf 1859683) (lf 3285391)) (node (lf 3691307015) (lf 5167947789) (lf 679987) (lf 12886237248)))) (node (node (node (node (lf 4630585349) (lf 16644374568) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 16040730831) (lf 17114816731)) (node (node (lf 94567664820356) (lf 1966315) (lf 94567664820356) (lf 94567664820356)) (lf 12550840499) (lf 999917328870719638) (lf 3482023)) (node (lf 10256777044238822162438) (lf 1135011022429913260) (lf 69825498701915) (lf 3375433)) (node (lf 35736342732817) (lf 14295867589) (lf 136355549610152) (lf 9663905808))) (node (node (node (lf 1105927) (lf 12214689846) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 123709085573265) (lf 2089087)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 136903762026649) (lf 3277083)) (node (lf 118209782145159) (lf 12953575607) (lf 140202699612375) (lf 3473749)) (node (lf 123708011454609) (lf 963883583378350274) (lf 132507057627309) (lf 13087473688))) (node (node (node (lf 40133852209159) (lf 15033172035) (lf 40133852209159) (lf 40133852209159)) (lf 8781505959783715618958) (lf 6107619411) (lf 141304358969585)) (node (lf 29139004497941) (lf 12819341499) (lf 9224371956933029675162) (lf 3244331)) (node (lf 972861642219094152) (lf 1441187619047702576) (lf 123710025212121) (lf 3514795)) (node (lf 12148088997) (lf 1679555) (lf 17248952559) (lf 1597468))) (node (node (node (lf 92918464454789) (lf 15772319828) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 990910679573217428) (lf 9482770506747171700960)) (node (lf 117110136283269) (lf 68723839311901) (lf 68725718556701) (lf 3473719)) (node (lf 10805797015) (lf 565315) (lf 1941669) (lf 3449251)) (node (lf 819750800968704162) (lf 14832771277) (lf 2056371) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a458c3af0915 0x1d6a459c3b50a42 0x22de35b88b58efe 0xa7416948b98aae) (w 0x22f630786449177 0x88a45fc4590919 0x191219dc33b068a 0x1d1424848c18bde)) (q (w 0x53c461c6b30d4a 0xa4c07382ae918b 0x23262a28496918f 0x1c7c465c7930e89) (w 0x162c2fa82c8919b 0x1a7c35087690e02 0x7c4248874b0e9a 0x1e4c37c469f875e))) (q (q (w 0xb1c468c6b3119f 0x1e1a469c2930296 0x235e3ac88d58f12 0x86419881e90589) (w 0x1a3c36486df03aa 0x4343868d0d12 0x236e08a814a91b3 0x18d246ec5fd0c99)) (q (w 0x238630d88df8b6a 0x1234471c8cb0d65 0x19142f882c691cb 0x1a7435087970e02) (w 0x207a473c7490e9a 0x1cc03c87b104da 0x23ae2fb848c91d3 0x11c2476c6190c69)))) (q (q (q (w 0x4ac24c48ef88b2 0x23ce3c9879091e3 0xee424e48f58f0a 0x37c15748f78a66) (w 0x23ee2fb82f711f3 0x23f615282a302dd 0x88a47fc65711d9 0x58219cc3390686)) (q (w 0x131c4364901835e 0x12f44414903897e 0x1f0a25ec90310ea 0x12f43e687c10976) (w 0x131c26288708977 0x225c26188749207 0x13043e349039206 0x241648187cd0f82))) (q (q (w 0x18e2483c7890d85 0x11fa484c6190cba 0x1e4c39c490b81fa 0x6dc428490d8e8a) (w 0x1dfc362490f912e 0xaac0be89118de2 0x244e3c4870c8557 0x195c42946c38d86)) (q (w 0x19bc42a48538cc6 0x18e2429c853115e 0xc4c48449158c32 0x24663c98756922f) (w 0x24762ad891b8f22 0x17e6352877b0bf1 0x21323bdc77f0de1 0x247e0b081b11202))))) (q (q (q (q (w 0x24862a483470ca1 0x22ac456865d10a1 0x1de43a5485390a6 0x233c37649238ed2) (w 0x249e1a982d6924b 0x1cea494c35305a5 0x24b63ac892b8f12 0x24be3e085950f99)) (q (w 0x122c48cc9190e89 0x24ce3af875c9263 0x24de2ad89358e22 0x20d249cc9130ddd) (w 0x1cf249dc8551252 0x11d4362893d8efe 0x14dc24c447582fa 0x25064968554927f))) (q (q (w 0x12724a1c6190c6d 0xcac32249458776 0x25263c9870a928f 0x46a4a5c65b1229) (w 0x233c38546ad8d5a 0x135c2698554929b 0x1f5c07e87e289a7 0x253e13d822289af)) (q (w 0x254641484c71061 0x15d24a9c6f90589 0xa4c15849558896 0x20c407e888292af) (w 0x256e2da863c92b3 0x18da34ac6950d61 0x3f444046b18bfe 0x1d54398495d905e)))) (q (q (q (w 0x257e10c83db0dc6 0x25862d585d50445 0xdea4b1c3130c71 0x1b924b2c1af068e) (w 0x11fa372c2190d32 0x2304245496788c6 0x25ae15282d292d3 0x23c24b6c61d0445)) (q (w 0xa7415c48f18a92 0x25c6118822292df 0x524b9c7890ddd 0x18f2434c80b10d2) (w 0x1d7c37a49758b76 0x223a4bcc74112ef 0x21ba4bdc4b1098e 0x25ee4bd88750966))) (q (q (w 0x1e421a5c34b0445 0x24e41b249499292 0x25fe3af874092fb 0x1d8a4c0c5370939) (w 0x185432247638f26 0x261630282d49307 0x56226fc61b09bd 0x14342b54987835e)) (q (w 0x262e2fb84729313 0x15ca371c6e30431 0x12324c6c1b10a7a 0xb543fa498f9182) (w 0x524c8c1c70392 0x21ac422812d0246 0x25364a6836090d7 0x18ac4c9c77b0f15)))))) (q (q (q (q (q (w 0x265e27c862a932b 0x1e124ccc3990901 0xcac31582c5119e 0xe7c23e499b8c1e) (w 0x267e19582c4933b 0x2686195894d0589 0xd84489c9130f0d 0x1b543bf870e9347)) (q (w 0x269e2fb82ae934b 0x64a4cec50f1339 0x25a24d4c10b032e 0x1a7435087970e9a) (w 0x148c16286fd0e02 0x1dfc3a449698656 0x122c4d5c7970e93 0x17c42fb8947135b))) (q (q (w 0x1c8a4b4c52312d2 0xf443ad87238efe 0x19324d7c55b0eb7 0x1dfc37e49b18c32) (w 0x191416286fd8f2e 0x26d6036879c9367 0x1b7c4dbc77d0d19 0xc5c11149b98002)) (q (w 0x26f63bf86d49377 0x1cba4ddc30f1375 0x26de1ed8001136e 0x18aa4dfc5ff0ca9) (w 0x18aa4e0c69b0f0e 0x27162ae89c391ae 0xb224e3c16f0329 0xab24e4c6a50df2)))) (q (q (q (w 0xa7415d49cb8526 0x273e291848a939b 0x274639d87890e41 0xb124a9c6a512a5) (w 0x78415b49d38526 0x634171835693ab 0x1a6434b43578326 0xd2411b82228d2f)) (q (w 0xa7445d82bb0572 0x275e19f82d28d33 0x1d324ecc8cb0f09 0x277638089db8ebe) (w 0x277e34487170729 0x181a4f0c3db0e56 0x3b423849e38c36 0x183c31549e589e6))) (q (q (w 0x27a646b855c93cf 0x27ae2ab893506c1 0xde2498c9310aad 0x116424549ed85ce) (w 0x27c64d1862a93df 0xabc4f9c93906c1 0x270e4e1855693eb 0x1f8a4fbc9190aad)) (q (w 0x188411149f989f2 0x27f6489862893f7 0xb224ffc2f906ca 0x1d7c3934a0193ba) (w 0x83c1e887278db2 0x1af635186bc9407 0x1f5a502c2931341 0x24f43c54a0781c2))))) (q (q (q (q (w 0x18ac2f784709413 0x1a843c587411417 0x1a8637886f50d3a 0x1a36347868d0001) (w 0x17dc34e873d08e1 0x1a8431582af0f16 0x1a7635a81508d1f 0x1164238890d139d)) (q (w 0x94c12683748de3 0x1d0645c81508e7b 0x22e607382f90d1d 0x16ca506c3f50c4d) (w 0xf6c39586890ede 0x284614e82b6941f 0x1b6a36ac8b50da9 0x22d610786db8d46))) (q (q (w 0x255a381c6a30e05 0x1a8c37b495781ce 0x1bde4dc82188d47 0xaba4dcc1e11421) (w 0x284e2f886a18d42 0x22e645c82f901ce 0xb1236fc6df0431 0xc8c32a4a158bea)) (q (w 0x1bc1e74a17858a 0x1cbe39783da9433 0x18aa50dc30b0445 0x1e1c2378a1d8bde) (w 0x229a50fc69b0e76 0x22a232fc6570cbe 0x197e32f88af0cd6 0x22be37787890d69)))) (q (q (q (w 0xae2510c0370571 0x3843f44a23846e 0x6a40ce87da944b 0x1c963bc8724944f) (w 0x39c5034a298d72 0x32e06582a6940f 0x251a153c9d108e5 0x1be43c8899f0be2)) (q (w 0x1cec23b46a58d4a 0x22dc2ae46f98d36 0x17c4322473b82a2 0xb2c468814e8f23) (w 0x28b649586b49457 0x1a2634486870001 0x1b5a3f6c4f30fd9 0x28be35c86d78ef2))) (q (q (w 0x1a1e00089df0d0d 0x236c4efc8e3091d 0x155a518c459022a 0x6742ab4a3389e6) (w 0x2806500848e946b 0x52a4fdc5ad13f5 0x11c251bc471145a 0x150c32a4a39945a)) (q (w 0x4440a74a3b8c3e 0x28fe27987da947b 0x1c3c35bc77f0d6d 0x148c4fb89ce9483) (w 0x291630c864e9487 0x1fa2165c3230595 0x22bc1584a4781be 0x292e03281509493))))))) (q (q (q (q (q (q (w 0x11fa526c2930591 0x1262527c0d109c2 0x14542414a5188c6 0x183c19589f094a7) (w 0x295e1a9865494ab 0x18aa4a6c94d13a5 0x1bbc3c382af0be2 0xbe44a6469b8d36)) (q (w 0x1aec4bb82ae8ddf 0x2536514814e8f0f 0x120a4bbc0b90381 0xe942424a59874a) (w 0x29761cc847c94b7 0x1bc252fc9350ab9 0x1b42530c0ed09e6 0x3b435047938f26))) (q (q (w 0x27cc15646a1860a 0x2ce12a80b293e7 0x298e0d581a30f3d 0x1d743af871106c9) (w 0x9b41b2475d8aba 0xb344ee848e94cb 0x27761888a1a859b 0xaea50dc2370639)) (q (w 0x88418e4a6783c6 0x8741904a698436 0x2494157431b8636 0x29ae20d856c8643) (w 0x1202536c19b0fcd 0x66c1b24a6f88c6 0x13fc3504a7185fe 0x29ce09482d28d43)))) (q (q (q (w 0x23bc53aca090c55 0x29de18280ed09fe 0x83a53cca2f02a1 0x17b43244a7b80de) (w 0x17cc2c346498b0e 0x277253fc48f14fb 0x2a061bd837704ea 0x384541c4ff11dd)) (q (w 0x18dc2bf82b6950b 0x2a260648102950f 0x18dc1bb85c30675 0xcea545c6190626) (w 0x2a361bb837d04fe 0xada547c4ab0c15 0x8d431b85ff0462 0x13fc53a84709523))) (q (q (w 0x2f2549c60f14eb 0x13fc2384a958152 0x2a6625b860a952f 0xddc1288233051d) (w 0x27441e94a9b86f6 0x2a7e33d8a8e953b 0x2842105c6db0415 0x125a510c29d1442)) (q (w 0x21a2550c4690a5a 0x8c415f4aa3826e 0x1e4c3a2423186fa 0x22fc48684708e8b) (w 0x1bc03487a88f27 0x2a9629e86508f53 0x52249dc10b1275 0x20e2553c3d11452))))) (q (q (q (q (w 0x15c16a4aa98b2a 0xdc4344aab80aa 0xa7415c8a110192 0x17342e7895e955b) (w 0x2ac62f9858a955f 0x261416982530401 0x12c0b04ab38c0a 0x23bc486848e956b)) (q (w 0x213a55bc459075e 0x9dc1bd4ab98b1e 0x1d7c3b5858a9577 0x18aa3a6c74d0bea) (w 0x1d34166476b89fe 0x110c2ba42cd891e 0x165443c474d8a1a 0xdf41408338957b))) (q (q (w 0x1de43b44abf86ee 0x1de62c788a68ed3 0x15ca560c43d0ae5 0x4c44c84ac38a6e) (w 0x10f42998572958b 0x2b262c08480958f 0x2b2e0b0802b02b9 0xaec15c82df1435)) (q (w 0x2b36126837a9437 0x2b3e18889dd0672 0xddc1be827f0671 0x9d4054825e95a3) (w 0xc444ee8acf0672 0x17fc15c425f95a2 0xcf41408222959f 0x2b4e1bb837d066e)))) (q (q (q (w 0xb4256ac3370445 0x12845284ad78682 0x2b6e2da863695b3 0x2b7644683af10e5) (w 0x1faa4b8c24f12e1 0x25c256fc0d1152e 0xdf415c82bf053e 0x2b8e07e848095c3)) (q (w 0xaea572c603056d 0x118c5714ae78c06 0x2bae200857495d3 0x277234bc6970001) (w 0x2b341684aed84ee 0xcf44ee4aef867a 0x2f2578c37d06f6 0xd441a54af3814a))) (q (q (w 0x2bd612b82d08697 0x2bde30c83510c9e 0xa7445d825305a9 0x2bee30e822315f3) (w 0x1262511ca230575 0xa9c1e74afd8a6a 0x79c19182d695ff 0x2c0e13687ae9603)) (q (w 0x1c4a582c0f914cd 0x9540c947138e2a 0xb5a583c34f05ae 0xd2c45d4b09849a) (w 0x1a6657c86989617 0x26ea586c3411175 0x182a587c29d15ee 0x13c05b4b118cf6)))))) (q (q (q (q (q (w 0x11645494b138096 0x6dc19c837a9527 0x2c5e2c78840962b 0x2c6600580030205) (w 0x1d9a58dc05305a1 0xb0456247678efe 0x2b16285847e8eff 0x88a58ec25113f5)) (q (w 0x2a5a58fc315061a 0x88418f4b2181da 0x9445224b238436 0x2c241bd4b25963e) (w 0x11643c94b09867a 0xbe01784808f27 0x190a593c60f14ed 0x17544fd4b298c1e))) (q (q (w 0x1f82595c6530ca2 0x24a243bc87705fe 0x2cbe14e8b2d8252 0x2bb65788aed15a5) (w 0x2bc6188828106f9 0x18d4598c5fb0b05 0x88c1a686509667 0x16a431b4b3593f6)) (q (w 0xddc15c8ae10bfe 0x13c0594ae18626 0x7fe0e381fe8167 0x176a2d6c5ad0c45) (w 0x16ac2ec45db8b56 0xefe1c483be8b57 0xe9a1e0c3890781 0x12a447b43a7870e)))) (q (q (q (w 0x8060e382008bb3 0x17221e1c3890785 0x7140f245a98b52 0x32e17280ca83cb) (w 0x25c2172c4a715d1 0x16842d945c9838a 0x16c62d085b08b67 0xe521cbc37f072d)) (q (w 0x168c2e8439586fe 0x7560e181d48ba3 0x21aa0ebc1c303ad 0xc5c5484623901e) (w 0x23de08a893a90d7 0x2c9249dc1b315a1 0x168c557497186de 0x97e0d9825e9523))) (q (q (w 0x20e1c1c311b1 0x1a2c00046938d26 0x634880008d17 0x862348c6dd0431) (w 0x1cac1ed42198dc2 0x1b8639683da8dbb 0xf6a395c73107b5 0x1cd41fd43db8e66)) (q (w 0x13663a884d887f7 0x13621fdc78907f5 0x1d7c35d44d98f12 0x1b1e38a86c68d77) (w 0x1b72348c7810d21 0x1e0c34546dd8f02 0x1b863c186e08d17 0x1c62365c77d0d95))))) (q (q (q (q (w 0x1ddc00047158efa 0x8663bb82188003 0x1c6a360c7550d81 0x1d5434947198eaa) (w 0x1c6e3aa872a8d27 0x52367c7090d9d 0xe2c00a43e387c6 0xe1e1c380148717)) (q (w 0x521c4c3890029 0xf9c00a43df87be 0x1c2640a801487cf 0x52395c8570029) (w 0x211c00a472d90b2 0x1cce43280148e63 0x5239ac85d0029 0x1efc00a4751906e))) (q (q (w 0x1d7e43080148eab 0x523bbc8270029 0x1f7c00a477d8f4e 0x4e00983e8802b) (w 0xfa23c0c7f907d1 0x3c1f440098012 0xfa64018780801f 0x1c22065c1c90195)) (q (w 0x1fec39547098fe2 0x1cb63fe872c8e57 0x1cca398c7f70e61 0x1ffc39a4733900e) (w 0x1d463fa87508e6b 0x1d7a3aac7b50ea9 0x1fcc3bb475f9002 0x1df63d0877c8eef)))) (q (q (q (w 0x25c200ac7d30029 0x1974545436786ce 0xa5c14a86f68f03 0xacc15781d30f07) (w 0x3c00988688f13 0xe1a3d0c8a30012 0x21a23d3c12d0246 0xb1a3dfc12d0246)) (q (w 0x1fe63cd87df8e06 0x1884511831d0571 0xd2c16948038bfe 0x11841d8868c902b) (w 0xaea413c48d0922 0x10f42b5483783ba 0xe1a42bc539108f 0x2166242890b08ce))) (q (q (w 0x2c7242ec8e7117d 0x194432988618466 0x15241a3837b06ee 0xd9c1a2837a90cb) (w 0x25f41564345963e 0x9d413f8ad486cf 0xdea46cc37d06ee 0x2c7c13a8971867a)) (q (w 0xd141bb497d91b2 0x93c12c80b6868b 0x2abe01b82b69517 0x26de22e845b136d) (w 0x2b460a88a2d08ed 0xaba56ac4f301c2 0x262e4b9892b1316 0x18f431c823512d9)))))))) (q (q (q (q (q (q (q (w 0x1a3e509868e92db 0x1bda509c4a50c15 0x194237bc1ed03e6 0x9d41114ae98c32) (w 0x434346427f84fe 0x260e28f8982963b 0x542592c5fd0935 0x43574b3781ba)) (q (w 0x246c2ab411f823e 0x246e271851f1306 0xa7459cc13d13ad 0x147c2ab4b3b9086) (w 0x211259fc4e3167b 0x1e825a0c33f068e 0x187431c4b438a7e 0xc2410c8704968b))) (q (q (w 0x1c161a38ae88613 0x2cf25a3c65d0a92 0x10140514b3d89ce 0x2d2e0f8858a9693) (w 0x1e82203c4070c71 0x1a4a5a6c5470a82 0x17c41624b4f81a6 0x2d4e0f782c896a3)) (q (w 0x2bca5aac65d15d1 0xd1c1bc407780ee 0x2c760888b1c95e7 0x1c125abc06f029d) (w 0x4ec4a247058cba 0xccc10c8706928b 0x169c313433385b6 0x2d6e309862a96b3)))) (q (q (q (w 0x2d7609a813b10d1 0x190a551c13f1545 0x2d445afc2470492 0x2bca5a8c247048a) (w 0x1a443734af38cce 0x1b7439b46e784e2 0xa6419782c48e6f 0x2d8e32c89b096c3)) (q (w 0x162a5b2c35315d1 0x16845ac4b678bea 0x8a6114862e96b3 0x21525b4c2ed16b5) (w 0x1142c548558a92 0x105c20c858696d7 0x25be189896e96db 0x19425b5c04316d5))) (q (q (w 0x2dbe30c83530a92 0x28425b8c4310e5d 0x17fc31c4b738626 0x169c2d1864096eb) (w 0x2de630b864496ef 0x118c2414b7b864e 0x2dfe03783d096fb 0x14942ad84150c81)) (q (w 0x2e0e19383609703 0xe1a5c2c43107a1 0x1bc0a8403b8076 0x28f602e8a3c970f) (w 0x8a25c4c0230419 0x28bc1084229845a 0x17b45c04a2f82a2 0xee0e2803a9717))))) (q (q (q (q (w 0x190a5c6c13d05b1 0x100c28a4b8f8c2e 0x16f44a14b918902 0xe225cac3171727) (w 0xbb45c14b978026 0x98c13386e29707 0x2e6e32c8b949733 0x4c004800f0e69)) (q (w 0x1c1c19a488b9116 0xd8c4d2820e866b 0x2e7617f87ea8e0f 0x127a5cfcaa30931) (w 0x1d6c2ae4ba188c6 0x2e8e0f9858a8eb7 0x5425bdcb7b12bd 0x2d3424e4ba59482))) (q (q (w 0xcec5954ba796ba 0x23cc3224ba98cce 0x2eb60f8820c9757 0x2ebe14581b306f1) (w 0x14525d8c3310dc5 0x268c4f3451587ca 0x2ece30e86369347 0x2ba44d8825b1669)) (q (w 0x16f431b4b95972a 0x83a5dac2231376 0x183c4e141eb83d6 0x2ee61aa8b2a976f) (w 0x27c627c82ff13e1 0x1c6a4fec9fd06c1 0x1cba5ddc5250a3e 0xd725dec5250a3e)))) (q (q (q (w 0x11fa1aec20f134a 0x155a5dfc463094a 0x4f44944935926a 0x2f0e32b89429783) (w 0x27725e2c65715d1 0x24ec12f8a8104b6 0x13c42ab425f8366 0x2f1e27c85569277)) (q (w 0x2f2614082770445 0x2f2e0e481c5056d 0x156a5e6c5ff0575 0x97c3d748b7916e) (w 0xeec5cb425f913e 0x233c16343bb8772 0x3dc1c44b978e16 0x1b5636a820e979f))) (q (q (w 0x11c25e8c1f10e0d 0x2f562ab8bd3925a 0x16aa557caaf0571 0x101c5e14bd784b6) (w 0x2f6635e876c880f 0x23b25edc29d1781 0x193a476c5bb0a1e 0x2da5eec5d506aa)) (q (w 0x11ec15e4bdf814a 0x2f860708a9688f7 0x156a5f1c3a9092d 0x1c643b84b6d96da) (w 0xb225f2c5b3072a 0x10442c34be783ee 0x2db65b68be9882a 0x2fae05e80290175)))))) (q (q (q (q (q (w 0x125a5f6c26b06c9 0xbe43144bef8a7e 0x2fce21283c097e3 0x144a5fac4b30c15) (w 0x16ca289c51907c2 0xa405145198ede 0x28ca014c0bb017a 0x10ec2b94a338346)) (q (w 0x182a5fcc53b17ef 0x19843054bfb8cda 0x20c07c816297fb 0xcec188823097ff) (w 0x19c431a42318cd2 0x232c28d848a9803 0x30162628bfa9807 0x22a603c50b0909))) (q (q (w 0x30260b081070016 0xd1211ac235051d 0x8d431e43458682 0x2f244b8423586fa) (w 0x2b4e569830d163e 0xf02605c2e102dd 0x126c2998c0d809a 0x13145fe4c0f8932)) (q (w 0x304e331860a9823 0x57a2acc8d70ab1 0x123246bc2d50096 0x24642464c158bde) (w 0xebc49849198aae 0x30660988498982f 0x22f430789c10f29 0xd1260dc4f9060a)))) (q (q (q (w 0x197452243458cba 0x2b4e3398ad2983b 0x182a60fc07d02c5 0x261424d4c218cde) (w 0x108c1e049858262 0x11ac24d8c238932 0x309e0938160984b 0xdda614c073035a)) (q (w 0x582615caf10676 0x58a616c073025e 0x2462617c15d0092 0x2592618c9c30bde) (w 0x27a43174c338cce 0x30d649589e493d3 0xafa558cab11161 0x10bc05e4c3783c2))) (q (q (w 0x15fc31b4c398152 0x30f61a78a729877 0x1da431585ed0b15 0x22c43a3874b11aa) (w 0x30fe1d784f108b2 0x299a57ac25b15e9 0x118c24d4c4181fe 0x31161cc84849887)) (q (w 0x2c6e14e8b1b1175 0x1242623c2570b55 0x14c1004c49875e 0x31360f382d69897) (w 0xb4406480530e11 0x19bc509470985a6 0x43c08986969427 0x209e39783db104e))))) (q (q (q (q (w 0x11f2627c9230b15 0x2bd44fd4c5188c6 0x314e1a586530ca2 0xdca4eac31113a9) (w 0x194262ac1b304fe 0x80456b4c578cc6 0x297625a8a5c98b3 0x29fa622c4b51889)) (q (w 0xf4253fc8cb0ec6 0x6fc4be4c5b8e3e 0x317609f8c4292fb 0xbf4114c22906c9) (w 0x134426a847098bf 0x318608a848e89ab 0x11fa631c293055d 0x162a632c47d0072))) (q (q (w 0x2b52633c6ff0ed2 0xd1c62b4ad5833a 0xae4150803a98d3 0x13cc23b403b857e) (w 0xcac4734c6b81c2 0x148c5194c6d8a46 0x31be4bc82ae9467 0x64a638c5d50ca5)) (q (w 0x1f72639c65304ba 0x12e448547dd81da 0x112c254856a9217 0x31de0da856c98eb) (w 0x19c463cc44f0ae1 0x31f6354809498f7 0x23c263fc1df057d 0x29aa478c463094e)))) (q (q (q (w 0x14e43294a6b8a66 0x19944c64c818ba6 0x15cc21081929907 0x321607682ae8843) (w 0x11ca643c1af02b9 0x1f761bf83830fba 0x194a644c53d0ca5 0x18da645c5d30a96)) (q (w 0x32362e18619062a 0x218a3efc7df0e9d 0x18645ee4c8f8b1e 0x18641aa8aa49923) (w 0x6bc1bb4c938cda 0x1264211849a992b 0x32662528498992f 0x120249fc4ab127d))) (q (q (w 0x11fa64dc47f0806 0x151464c4b919722 0x2e5e5cb8360993b 0xc724a3c60f128d) (w 0x14242424c9f85c2 0x125c02a84989943 0x4ec1de849c9947 0x118c2528ca2994b)) (q (w 0x32a6029849a994f 0x1942655c00b02dd 0x25a25ebc64d17ae 0x148c4a3496983e2) (w 0xef61de849e995b 0x328a657c33906e5 0x2bac31e4cb18bfa 0x251629b894495d7))))))) (q (q (q (q (q (q (w 0x15c2659c12702b1 0x11ac0674cb58a7a 0x33e09280f30542 0x2eca65bc5350ad5) (w 0x8fc2d44bb38b6a 0x137e29684de8b53 0x18d265ccc6f08e5 0x100423e8cbb8bfa)) (q (w 0x6f42b94cbd87fa 0x330619582c6997f 0x11a46514cc38526 0x331e48e8646998b) (w 0x2e52648c6591921 0x68c1b04b958cb2 0x332e1e084969993 0x259a647cc8f10cd))) (q (q (w 0x31424b3c0fd094e 0x150424c4c518732 0x11a424c4ccd88d2 0x334603d8160999f) (w 0x4b446b4cd3825a 0x33561a982d891af 0x18d266bc67112b5 0x336630c85b50cb2)) (q (w 0x182a66dc6570c15 0xd0416b4cdd897e 0x3386285847c99bf 0x572671c0fd0575) (w 0x1344c24ce58362 0x3cc15d49858096 0x26fc66a4ce783be 0x162c2c381e70b96)))) (q (q (q (w 0x33a617c8360937f 0x1cb2675c0e711b5 0x21fc00780090026 0x3cc07c872c90ff) (w 0x77c14f82b699db 0x253e139894e99df 0x33c6197833112bd 0x287a579c1b715e5)) (q (w 0x4c3aa4a1f89e2 0x1f263e48009001e 0x137e282846909bd 0x3a679c2e302dd) (w 0x291267ac43b0886 0xb7c1114cf78696 0x8f631c8635047a 0xde01b802b0429))) (q (q (w 0x2fba3c1c783055d 0x33cc0c64bef88d2 0x2b863378ae099e7 0x265e3078305132d) (w 0x127267cc3030c55 0x160a67dc131095a 0x2d4c0ea45c58b8a 0x1b7c34986cb0232)) (q (w 0x10ac2d546cb8dc6 0x17fc577425d84ba 0x20162c7880496a7 0x270a67ec8cb1161) (w 0x126a67fc4f905fe 0x20144044d018262 0x202607f8836900b 0x127a681c1df16e5))))) (q (q (q (q (w 0x6ec05e4d05827a 0x1a40a84d07889e 0x342e30282ba9a13 0x343623184a31331) (w 0x127a687c6fd0c85 0x2ff2688c6550bfa 0x148c3204d138956 0x13c44774d158c1e)) (q (w 0x346621b855c9a2f 0x33ba657c1af195d 0x6640a84cef8616 0x277419d8aba9a37) (w 0x255255dcc2b15e2 0x19c446f49558986 0x347632c8ada9857 0xdea68fc5fd0905))) (q (q (w 0x175458f4d218372 0x348e20e85748bab 0x2e0420885ef139d 0x34964bc84709703) (w 0x349e307878f0c55 0x832694c08102c5 0x14345754d2b80b6 0x6ec227857295d7)) (q (w 0x118c2508ac49a5b 0x16a620585a89a5f 0x251264cc4631931 0x197464649458952) (w 0x33b607e8cec991b 0x215a251c4a318a1 0x118c64e48578cca 0x32761ff8cbc98a3)))) (q (q (q (w 0x200a470c50711c1 0x2c61248038c32 0x101e30c8406984b 0x27c242cc0fd10b1) (w 0x201c12f49f18346 0x2aee3338aba84bf 0x14524bec67512f9 0xc048451587ba)) (q (w 0xf74229408f811e 0x14084409188aa 0xa846734105820a 0x101e32b84068213) (w 0x114e27184ef07b5 0x115640280dd169d 0x138e3d489b50f81 0x190411782db1521))) (q (q (w 0x13643cc8627117a 0x22fc3a389db11aa 0x11646478117018a 0xb6c5d840c5900a) (w 0x2d6431388bd045e 0x1d1c4ed88d50f32 0x46434988b1100a 0x146226cc805191e)) (q (w 0x8bc16d83310d22 0x1e645ac8627117a 0x22fc3a389db11aa 0xe4c22c80c509b2) (w 0x18ac2388805071e 0x116467e87850e72 0x11bc67e8738818b 0x11ba062c459018a)))))) (q (q (q (q (q (w 0x17410644d9953a 0x201434349b583e6 0x2d3e3328c788d0f 0xb9c23889790565) (w 0x2ec631a863709c2 0xebc0a688e318c1 0x123a63cc11500de 0x32f61d78461021e)) (q (w 0x15bc2b8844b0999 0x52c47188be99cf 0x33f608a8ab691c7 0x17dc3158a09152d) (w 0xb741624a098be2 0x28542c442db85b6 0x2856124824705bb 0x532698c3af0b0d))) (q (q (w 0xc5c31e4d33822a 0x12b46964d358b7a 0x43c2464d378a6a 0x1b843a9852a9a73) (w 0x1d4e1d7848e8a57 0xb225e7c0ff179d 0x11ba69dc1170536 0x235449584fb141a)) (q (w 0x1a2435580ee9a7b 0x89c0eb40ef900a 0x350636481d69a7f 0x57260fc0f9183d) (w 0x58a6a1c12501e6 0x16a26a2c4b9037a 0xe942c1803d0b26 0x77415f8ae70626)))) (q (q (q (w 0x294a0eec0fd0102 0x16a61ef83e7070e 0xaec0e48605024e 0x77407e810903be) (w 0x1e44c34a538626 0xaec0e486050b52 0x77407e810903be 0x3f463f8a530626)) (q (w 0x16a621b887283bb 0x26c24c3cd230add 0x4640774a538cae 0x3382077c115022e) (w 0xd1c5524c7f8942 0x2fb60d28bec9a47 0xb1c16280430239 0x14c02b849c823b))) (q (q (w 0x124026849c9a8f 0x352e32d8b649a93 0x120a6a6c5c30c69 0xfbc2ab46018c02) (w 0x201454843ef8ab6 0x1e2640287889523 0x1a2237bc8050ded 0x20140004689900a)) (q (w 0x1a2e402868a8003 0x1a5a4dbc805136d 0x20143464697900a 0x1a4e40286928d1b) (w 0x1b92371c8050dc5 0x201436f46e5900a 0x1a4640286908dbf 0x47a10cc8050431))))) (q (q (q (q (w 0x20145bd411f900a 0x257e402895e96f7 0x1b9a5ccc8051731 0x201418446e7900a) (w 0xcce40283328613 0x209a58ec8051639 0x20146784827900a 0x1e0e402878299e3)) (q (w 0x257a365c8050d95 0x129c44748058862 0x12fc3e24d4f8f9a 0x1f0a6a7cd4f094a) (w 0x22026a8c87b0966 0x35563e58d53897e 0x8526a8cd4f1aa1 0x164c4524d57810a))) (q (q (w 0x1a9e34486a69ab3 0x356e0ea86930d99 0x238a6aec4ab17f5 0x3c3af48e3822a) (w 0x224e44980130012 0x2e626afc69707b5 0x35861b08365064a 0x274a5e3c1a3178d)) (q (w 0x7d42e783311a1e 0x11ac09b84989a1f 0x18f430d85109ac7 0x175460e4d658c6e) (w 0x30762ff86348bab 0x359e0de84ad0ae9 0x35a653b85f10d41 0x33606684dd02dd)))) (q (q (q (w 0x1376302813105a5 0x12726b5c13114a1 0x8c6ad4d6d8782 0x1ab26adc2ad055e) (w 0x88418c46ad8d16 0x86419a4d6f8436 0x148428e872e8433 0x35c61a58654866b)) (q (w 0x321211fc23f0141 0xe3c6af4d7385ee 0x121401583d89aeb 0x454163439b8736) (w 0x148c06244858526 0x3240b140c58c1e 0x7c44e94d7782c2 0x228c2c7889e9af3))) (q (q (w 0x228e073814c913f 0x332a6bdc6bd0299 0xb4a6becca708c6 0x22c2625c2d11896) (w 0x3ec6a24d7f9246 0x36060df85749a8b 0x15ba01cc039074d 0x14c55a45178a2e)) (q (w 0x11bc01280ee956b 0x148c63684909b07 0x31fe2318c7e9b0b 0x361e285846318c9) (w 0x1b926c4c12b02b1 0x22c26c5c2e905ea 0x230646588f31182 0x24e41af4d8d8e16))))))))) (q (q (q (q (q (q (q (q (w 0xa5414b86f69273 0x364627888b89b1f 0x257a6c9c68d1779 0x2ac26cac2ed05fa) (w 0x1a9c0384ab1875e 0x1a9e1a98aa480e3 0x1d8c552cb670589 0x4c416b4d978e06)) (q (w 0x366e095849c9b33 0x32a26cec06f0421 0x1d8c5584ca980ae 0x15c1e04ab19196) (w 0x23ac3fc86469b3f 0x148c08a832b18da 0x368646587528c8f 0x361447585851365))) (q (q (w 0xcac323852318da 0x7341594585822a 0x22c42f98d308c8f 0x34543cb87490ece) (w 0x24d41b24d158a46 0x36165d28364926b 0x1fe647388eb0ff1 0x582473c7671a61)) (q (w 0xcac5e848eb80e6 0xd944d2821097a3 0x369602883c09b47 0x52a6d3cb1d0dbd) (w 0xa641624da9821a 0x14942e686409b57 0x36be348876e9b5b 0x10e26d8c6f70b15)))) (q (q (q (w 0xfcc2ae44398e6e 0x1ba239bc43507a6 0x9bc032805f0d16 0x1a2e1938b8e84df) (w 0x1ba636f81ef0d19 0x2e3e08781130d2d 0x28d26d9c1a919d1 0xcfc1bd4a3589f2)) (q (w 0x36de277855c9b6b 0x2b626dcc32306c1 0xc9c3714dbb827a 0x116469e4dbd865a) (w 0x36fe2f685889a7b 0x2ac26e0c06d07a1 0xfc43174dc383e2 0x371e08c868c9b8b))) (q (q (w 0xd7c4e982050559 0x81638987030d46 0x47608e80010d5d 0x1abe02e81130299) (w 0xd7a6a5c53d1a95 0xedc247417182e2 0x2d3a6e4cb8f0d2e 0x1740a64dcb8a7a)) (q (w 0x83469f820e9b9b 0x7c1e489e09a7f 0xf26247814d082e 0x11cc1f988bf09aa) (w 0x357a26ac45908e2 0xdf26e7c3930756 0xb4a6e8c3130cea 0x227c57d4dd38682))))) (q (q (q (q (w 0xcf40e3822295f7 0x227c16982d5066e 0x13ac27e8d5e9bab 0x6c5c44dd781d6) (w 0x2e2614e82d48037 0x169e2d385a50bf1 0xf6a2fcc6cd1a7d 0x99436f4dd9871e)) (q (w 0x73c17a82b29bb7 0x377e11682109bbb 0x114356cc8f0d59 0x378607687b2808b) (w 0x2de26f1c33f06ed 0x73c0e14b79865e 0x29402c41c38526 0x33dc1a087f680b3))) (q (q (w 0x1cba3fbc89f148a 0x376a67bc4fb09d2 0xbcc316426984d2 0xfcc34342f38c26) (w 0x11ba316c47108e6 0xfd43174dd99bb2 0xb9c3238b329bb7 0x16d466b86710c8f)) (q (w 0x16d4323895a9bcb 0xe3c1d88dce8c8f 0x2d561a08b549b9f 0x4a469185ff1ba5) (w 0x7240e382d09bcf 0x37ae02d820e9bd3 0x37b60e783010565 0x19426f7c1f10591)))) (q (q (q (w 0x1841e74df18682 0x7c42c640618762 0x375e06d8dd69be7 0x227c0de823106ed) (w 0xcee44f833a8463 0xce2111c89f0445 0x227c34c4339913e 0x277644f89dc8d33)) (q (w 0x2afa3c0c89f0f01 0x227c5764abf913e 0x172644f85c895db 0x2c521a5c89f0695) (w 0x227c58f4b15913e 0x26ee44f89ba963f 0x2c3a59ac89f1669 0x227c5854b0f913e))) (q (q (w 0x2a0644f8a809617 0x2240ac89f1029 0x227c46c4009913e 0x2a3644f8a8c91b3) (w 0x9fa4b6c89f12d9 0x227c007427f913e 0x4e44f8012801f 0x2ed25cac89f1729)) (q (w 0x227c5d44bb5913e 0x2f2644f8bc89753 0x2b4a55dc89f1575 0x227c1a24ad3913e) (w 0xeee44f83ba868b 0x3152629c89f18a5 0x227c4be4c55913e 0x8f644f823c92fb)))))) (q (q (q (q (q (w 0x33d24a7c89f129d 0x227c6574cf5913e 0x35c644f8d70995f 0x1b9a2eac89f0ba9) (w 0x2d84134489f844e 0x323c3468071040e 0x81e11785b280e3 0x8be0d781b70f8d)) (q (w 0x832134c67d15d9 0x4a44eb4aed989a 0xca43714b61853a 0x37d656b8750989b) (w 0xcea295ccf10a55 0xdec1be8cf18622 0x277419d83769bef 0x37de6fb827304f6))) (q (q (w 0x1f9a6fcc1b70fcd 0x1ee26fdc7c701c2 0x1fa26feca071bc2 0x71c6fa4dff81da) (w 0x440e48007001a 0x24a42ff86509beb 0xdda700c12906a6 0xdea701cb41036e)) (q (w 0x33bc4a74e05929e 0x253a704cdd11c0f 0x382e1be8377066e 0xc3458f894f12e1) (w 0x2f7459a49719c16 0x31c61aa8c7097bb 0x18645cdcb9b17b9 0x382e1aa822297bb)))) (q (q (q (w 0x49c0578cf30325 0x38362e18942815f 0x17fc14f89610ca9 0x383e2f882ac92c3) (w 0x384617482f50dc5 0x384e3e380e71059 0x1e7a707ce0f0c55 0x71415d479f834a)) (q (w 0xd546394e158392 0x1f2c073882e98e7 0x38660d887e69c2f 0xd1270dc4ff0fcd) (w 0xf944e34df59bea 0x7524e3c25d0b56 0x352c40941d58d92 0xd2411148219042))) (q (q (w 0x13cc3f7434f869e 0x387e08587929c3b 0x2f72316c0270c59 0x2f7670a865b0a7a) (w 0x18b6239862d0561 0xb4a6f0c0e71bc1 0x23de08588f71682 0x20f2710c3370445)) (q (w 0x2dcc4064e23836e 0x2b3c4b1480d838a 0x6dc4b84acf8626 0x1a5c6ec4e258cea) (w 0x1e46594dd79bae 0x3ac06d8dd69967 0x376613d83389baf 0x2c52713cc9506fa))))) (q (q (q (q (w 0x38a618a830d129e 0x3822710c33d1c41 0x130c6694e099796 0x35d61c98d7499a7) (w 0x38ae09981390ebd 0x38b606b80e50d2d 0xd7a4f0c37f13c1 0x2c7c1bb4e2f96be)) (q (w 0x8d658f82349c63 0x3392719c10b19a9 0x27343f94ce58252 0x4cc4344e35838a) (w 0x3843e64e378272 0x248c3a94e398fd6 0x38ee09980149247 0x2f4a585c7bf1615))) (q (q (w 0x2f4e22c8a3309e6 0x29d630782ff14e9 0x38f615c89bb1435 0x21a248ac6571229) (w 0x39060908e3f824e 0x390e21f84470f41 0x318268cc1ab1a31 0x113c2ba4c4f989e)) (q (w 0x391e29d87a09c8b 0x21a2724c5d70bd5 0x150c3d04e4b80f2 0x148c63688be9c9b) (w 0x39464ed84d49c9f 0x1bec380892b0d76 0x395627f87ea9ca7 0x1faa6ebc5271bad)))) (q (q (q (w 0x13c40624e5789e6 0x35662cb8d58818b 0x1d3a72cc6fb058d 0x7dc1664d7b9af6) (w 0x7c2394e5b876e 0x397e0cd87ea9cbb 0x2cd2730c72507a1 0x1e643244bb99772)) (q (w 0x122c3a589db0ed2 0x19261da85290b9a 0x1e82731c4c51621 0x3932297c52f0a72) (w 0x304445445398a96 0x132c6094e4d912a 0xce2732c89b109a 0x399e31b83770b86))) (q (q (w 0xeac4a389ab13dd 0xcb471749ab8a52 0x38be090873293df 0x39a608a8e530909) (w 0x29de3078a770fd5 0x35d2735ca750fd5 0x25fc26a4e6d8a52 0x1bb437a88cb0d76)) (q (w 0x1e5a737c8c709ab 0x45473748e791ce 0x2aac1c44e6f81ce 0x39c60768bd29557) (w 0xa4c4f289791ae5 0x22ac18287ea92f3 0x92e12583329ce7 0x38026d7cdaf0b65))))))) (q (q (q (q (q (q (w 0x10f43d04e758a7a 0x39e62dc85ea9cef 0x39ee42189790fd5 0x23d64f388f51959) (w 0x250273ec3531085 0x1fac3d889e5086e 0x154a4a0c1970372 0x15d2496c471125a)) (q (w 0x2e941b04e7f888a 0x3a0645788c6974b 0x2f5a741c115146d 0x39c43f54e85883e) (w 0x1d1c61a87ea9d0f 0x3a2633888a4986b 0x2144745c6731149 0x25cc495862c9d1b))) (q (q (w 0x1f7e3ef88be8c5b 0x214c33a8523112d 0x1e82747c62510a2 0x1e82748c5050a1a) (w 0x1d342b78bf90a0a 0x2802749c875120a 0x1d3274ac1f7076e 0x3a5e44b8875120a)) (q (w 0x3a665fc85310f41 0x3812626c3251899 0x389c18a830d0672 0x6c47494e05835e) (w 0x3a62749c8970f9a 0x21d44828e931d2e 0x241644b87cd0362 0x1fac0768d251ae5)))) (q (q (q (w 0x2d944564d2589c2 0x231a749c51b0a46 0x1f7c1ad874f0d46 0xa4c07388e3117e) (w 0x22bc675435b822a 0x1f7e149819b1ae6 0x28da4f6c32313d9 0x1fa2675c4f3033a)) (q (w 0x37641bb4e719ce2 0x37660db8e2906fa 0x70a714c595102d 0x46474a41c383a6) (w 0x200426287b49d2b 0xddc127896d1842 0x11c417384e106fa 0x93c4b64e97855e))) (q (q (w 0x3a6e4bf89e49d33 0x1bd4038897f1cb9 0x70c1588209041a 0x1bec3698d79065e) (w 0x7c41498c8f0c5a 0x18b62c787ca80e3 0x1fa272ecb091c61 0x163c4394e9d8b1e)) (q (w 0x3a866108e9f898e 0x3a841d78a611d39 0x17d42c34a618c5a 0x1a8c49587691d2e) (w 0x3a5e3a787470e96 0x3014750c58f1129 0x298655c862d14c2 0x1f02751cc8d0675))))) (q (q (q (q (w 0x3a5c2454ea58b2a 0x2ba42e5851b0aca 0xebc646833b0c9e 0xf1460984cb0a9e) (w 0x1f4430c8de1125e 0x1164243846d0f6a 0x17745eb456594c2 0x14441f284db0c9a)) (q (w 0x18644a184071212 0x193c12889648bbb 0x177418a8b1f0676 0x131c3fd88790c32) (w 0x24262368c21180a 0x1772646c58f1151 0x37cc41e45dd980a 0xb5c495876913ca))) (q (q (w 0x122c0aa87470e96 0x95c128851b06f6 0xcec3278ae90b96 0xc5430c8459163e) (w 0x308474e858f100e 0x11b42ee83af180a 0x2ba4601873882ab 0x206c3ea833b13ca)) (q (w 0x177418a81550fe2 0x11b46028c8d075e 0x15942cb890908b2 0x10a4574415594c2) (w 0x2ae22b2c6190c9e 0x17fc61d415582aa 0xc4c2eec2bf0572 0xce2484cc2112a2)))) (q (q (q (w 0xddc1be8a6190d6 0x55c3fd83131807 0x308448484c712a2 0x20ba484c155125e) (w 0x20ba4a8c58f0bba 0x37861898c3b8b1e 0x29841bb495192a2 0x1ed41178a619ba2)) (q (w 0x182c265854f0626 0x1ee61e284870f72 0x88c30e829f150d 0x20bc435cbcb10d6) (w 0xddc1be824f0b1e 0x1ee461081571bc2 0x554236890912a2 0xf9426d8bd682ab))) (q (q (w 0x186420386390a22 0x146c6bf8df28f73 0x18643278ae90b96 0x55455c4909875e) (w 0x19bc335884e82ab 0x9fc1bc415582aa 0x2a1e0d38d0892a3 0x342630585950995)) (q (w 0x5540a0848708da 0x39a26bfc54f0cde 0x35ec45f4de181ce 0xa4c7298dee9cd3) (w 0x25f26f7c0e7022a 0x3a5e03787a90ff6 0x2c5a753cd7b0ea5 0x2542754cc8f1bde)))))) (q (q (q (q (q (w 0x12143d1861d0646 0x394c0358639032e 0x3a9c2708a3105ce 0x205c67e83af1cde) (w 0x1fc440981150b2a 0x19bc22c8c8f1d52 0xc3413f481381ce 0xcfc0d988d906f6)) (q (w 0xcfc0db8e5c91b3 0x37a471847fb8ff6 0x65c584833f12a3 0x122c3a786bd02a2) (w 0x39a408587fb075e 0x5c3954a3188b2 0x1fec1ca81330272 0xfcc36e87171d4e))) (q (q (w 0x24ac3ee847308e2 0x3a5c22c814d0d6a 0xe56293852901ce 0x2bfc395c37f1ae9) (w 0x44c08784890ff6 0x14a429383950216 0x16542658e971462 0x50422c848708da)) (q (w 0x19bc409860b01ce 0x6dc5848950872b 0x1226753810b067e 0x13043d1881700d6) (w 0xe543f8881b12fa 0x116407388130c16 0x132c61043958cde 0x2b3c2b4860a8f47)))) (q (q (q (w 0x281c1898bcb15c2 0x20a23eec66f01a2 0x21aa3fdc82518f2 0xc4c0df8dd104ea) (w 0xddc1a1886a9027 0x205e18981b71ba2 0x16543d187dd0ff6 0x50422c848708da)) (q (w 0x206a3d1c3950cde 0x19bc3d18811102e 0x19bc68447a3872a 0x3844b787d68fbb) (w 0x122441447d781a2 0x7845448dd48913 0xa744b78b731442 0x11b474b84890626))) (q (q (w 0x182c260814108b2 0x3882244c7d70cde 0x2dcc510870903c2 0x1fc4189829d12de) (w 0x1e8c3ee84891022 0x121c2368d7f072a 0xe560aa81410b2e 0x1226168873d1895)) (q (w 0xcca384c25705ad 0x39bc4ab81e9039e 0x394c26a82c9058e 0xcce08a8293191e) (w 0x1a8c26acded0f11 0xae23d1c1130e86 0x17fc30c88330626 0x1fc61898a068faf))))) (q (q (q (q (w 0x18dc503857f057d 0x1fc406887d70cde 0x39c1ca83328faf 0x93458a433382aa) (w 0x380c16b8315163e 0x3a5c753810b1682 0x226c422859510f2 0x39923f8c66f101e)) (q (w 0x1fc430c85951a46 0x121c23680e70666 0x19bc0aa814108b2 0x21ca199cd7f072a) (w 0x204c2ca87a91d4e 0x19bc44d88330b1e 0x19bc691882c8f53 0x15a43c047fb8c32))) (q (q (w 0x2f2c48b860b0fba 0x1f5c3d487fb0626 0x1164243846d022a 0xe5433781550282) (w 0x348a3c0c3331afe 0x1f5c3f887a98c32 0x121c23687810fba 0x19bc0aa814108b2)) (q (w 0x5561998d7f072a 0x208c33787a91035 0x165c1ca8d7f02aa 0x383459a41559572) (w 0xcce57483551376 0x5541cac58f1139 0x1e060db856e82ab 0x378a3d4c8af0299)))) (q (q (q (w 0x13cc70f47d7835e 0x1fc672b89408fbb 0x6bc189880b1805 0x20460948b088ff7) (w 0xde2409c80b0671 0xc5419c4817963e 0x20a65d98bc8904b 0x26ca416c59110e9)) (q (w 0x399c29183230c1a 0x1f340d7890506ee 0x3252419c2931016 0x7c441988ad1d46) (w 0x356440f880b0f9a 0x210c3eb87cc9067 0x1fec3e647d79066 0x3a2c0aa87d71062))) (q (q (w 0x279448247d782aa 0xa4c15786f512fe 0x1bb44678d3a9067 0xa4c74a82af00e2) (w 0x2042038c45903e2 0x1c44218811835e 0x356440f80ed0f9a 0x116441940719142)) (q (w 0x1f7416b483381da 0x146c0de8257112e 0x210c5aa83450fee 0x1c4456833b1066) (w 0x2c7c3e6831505ce 0x20c43f580ed1016 0x1c60aa87d70626 0x1ec42a980871871)))))))) (q (q (q (q (q (q (q (w 0x2f5449581a10eb2 0xdc444b84f313ca 0x1c433a8e8f06de 0x1fac4188b1f01da) (w 0x11643e6880b10ea 0x1c63eb831302aa 0x1fc2043c80b157d 0x11640de88970a46)) (q (w 0xd14043859e868b 0xdda043c203078a 0x202c04388ad1d46 0x356440f4087835e) (w 0x1f340388087068b 0x1fec418407182aa 0x1c60aa87cd00e2 0x204c1bd82771149))) (q (q (w 0x1c418a8b1f035e 0x3a2c0aa880b0f9a 0x1af4543407182aa 0x6cc4f287b10e86) (w 0x39c22c87eb121e 0x378419f8842810f 0x228404383770646 0x1384673436f90ce)) (q (w 0x6743f547d78a36 0x1c41b788308fbb 0x17044a1436f82aa 0x22923f8cb550a72) (w 0x21d40aa87f78b22 0x1e8c4f247fb82aa 0x388a3d1c45919d6 0x22bc1594813822a)))) (q (q (q (w 0x211627086469067 0x21ae351824309a9 0xf22210c53b0841 0xe3c35e88cb0216) (w 0x13643a187390842 0x143421788ef0f42 0x15bc2b984e10a0a 0x146c2918527112e)) (q (w 0x11b41e284cd08b2 0x219c4508141090e 0x1d3c43587ea8793 0xdbc24582e7163e) (w 0xf247348113075e 0x21c6f78843067e 0x22843fd845900de 0x20c4073880b10ce))) (q (q (w 0x5541a2807102aa 0x19cc0aa88a4810f 0x38e47344087810e 0xdbe08a806f0282) (w 0x15bc0a684e11471 0x148c44b890f1c72 0x133422c836f0a36 0x504243846d078a)) (q (w 0x4543fd806f02aa 0x65c517436f80e2 0x38841ba837704c2 0x1bc405831303c2) (w 0x210c71c8b73039a 0x1fec038814106de 0x5541a28155010e 0x225a043c1551d16))))) (q (q (q (q (w 0x352c3f582430f46 0x210c3f882e7163e 0x202c43388a11bde 0xdbe1a2883101ce) (w 0x116408a8e391d4d 0x2ab21e4c06f0282 0xc4c4b78b0d1632 0x210c1e483448843)) (q (w 0x214c456836f0842 0x5040aa862508da 0x214404387fb00e2 0xd34111407182aa) (w 0x55613c8a94810f 0x1e421b7cd2b02b1 0xcac4d083611292 0x108629c8b648793))) (q (q (w 0x20b2266ce871159 0xa546d844d98b1e 0x1e8e2fa8791852e 0xc9c54847f1855e) (w 0x382a322c6450c82 0xebc4b4434d869a 0x122c0898e6c8ff7 0x123e6e78459091e)) (q (w 0x25cc46582af052e 0x13ac0a886b50d66 0x30d4458482d8336 0x20c444b84591d26) (w 0x116473d84d90b1e 0x163c44b883100e2 0x214c32c84cc90a7 0x163c4188071112e)))) (q (q (q (w 0x1e242e78d30899b 0x7342c1838d00c2 0x1d8c3928ded0566 0x1d0c39c873f0d46) (w 0x1fac07682f708e2 0x138469288ad0bea 0x2b6c4ad89430bf6 0x1c443388a108b2)) (q (w 0x36c2030c6710b6a 0x73c0e98763075e 0xa5c14a8bb10e72 0x349431884710bea) (w 0x219c450845909c2 0x18433885b500e2 0x2bfc03386f68c63 0x17d414b82950b16))) (q (q (w 0x262c65c83af0eca 0x89411b8b33071a 0x18c446f861d0632 0x219c450835908b2) (w 0xb9c33885b500e2 0x20c43f580ed00c2 0x13642c7881f099a 0x8de2d58a4480c3)) (q (w 0x58214bc51b16c9 0x165443944cd8252 0x152c6238a4489b3 0x4a45b28353124e) (w 0x1e2603084d88c63 0x1fa2429c05d029d 0x1fc2435c84112f2 0x13841c9863905ce)))))) (q (q (q (q (q (w 0x1da46ee88ef08e6 0x1d1c3a586a31256 0x18641d788b10e9e 0x1c444e88631152) (w 0xc8c6bc47f188b2 0x18c442049179212 0x22c43a78703122e 0x1fc422c88a91c2e)) (q (w 0x22a414b886a8c63 0x2074318807108b2 0xd6c6a587f4852f 0x1e8a1adc0710f6a) (w 0x1da46ee8d730726 0x1d1c3a586a31316 0x8f2318c2f70e9e 0x96c1ee83e50a22))) (q (q (w 0x146c5298bc517ae 0x1f9c1d786310916 0x11b442f88011122 0x18c630c807108b2) (w 0x23ba11bc565046d 0xebc270848b121a 0x186422c835b047a 0x324c3188237180a)) (q (w 0x43c37b435b8c62 0xac43d982e903a6 0x16941c28d73055e 0x3774698858d0bea) (w 0x1d0c39c86a30ec6 0xba61d788ef156e 0x353418cc2df0631 0xba21c2c6191296)))) (q (q (q (w 0x172c1c284e1180a 0xd6c28d8a53178a 0xba603883590c62 0x14f44c68e8514a5) (w 0x37f43f3835b898a 0x22a430c82e901da 0x1f7c41042e9852e 0xe1640d80710c4a)) (q (w 0x1f541c2835b0f6d 0x208c30c82971036 0x39c4038429785d2 0xd6e14b82e9912a) (w 0xe16037819b1b09 0x24ac4c5882d11dd 0x1bc0cd81510d6a 0x218c3f487cb05ee))) (q (q (w 0x35ca318c071113a 0x301431846f78526 0x20746ff829706b6 0xd6e312865e852f) (w 0xa5c1ad866d05d1 0x88c1518a72852f 0xa5c41742e9869e 0xab214bc0610f12)) (q (w 0x24e4157435b839e 0x2292318c2930656 0x21a232fc061052e 0xd45a447a380e6) (w 0x8fe205823e8fab 0x35aa205c29d1011 0xa7458247df894e 0x1fd62508d868fe3))))) (q (q (q (q (w 0x372a404c6651a6d 0xe0c4db481b836a 0x20b62a48b949043 0x35f2343c37f0d0d) (w 0xb046fa482f894a 0x243670a869890d7 0x8c248bc4ff1411 0x2c05742318cd2)) (q (w 0x24e60d78e26815f 0x28524a0c1191cb5 0xb0447b41f583ea 0x250e70a8e3c91ef) (w 0x38224a4c66d1531 0x7244b0494b8626 0x2be1f280ae92c3 0x23da4b4c6751bb1))) (q (q (w 0x1bc69948f78c7e 0x13062608bfa92df 0x40c1a780c905a5 0x284451082b903c2) (w 0xd4c6254103853a 0x25e614e865715ee 0x42c57c89bb0205 0x1f4403781039d4e)) (q (w 0x78417449b3901e 0x188c57c89bb1422 0x208c55e89b30fe2 0x11b41608979101e) (w 0xb2a174c29708b2 0x146c3598ae9119e 0x1f840cd88db11c6 0x1c408a81f10b2a)))) (q (q (q (w 0x2f52165caa90cae 0xb2c752462388b2 0xb2e1748c8d1c52 0x32341658e9f19b5) (w 0x203e29e83328597 0x208e58b845918f1 0x1ee440383551375 0x11b42a789090b1e)) (q (w 0x1f1a46dc65708b2 0x37ca3dac7b5101e 0x29143a585cb0ed2 0x26ec28d83551162) (w 0x163c40087b90666 0xebc46d87b51822 0x11642368b171046 0x20723dacc8d0cae))) (q (q (w 0xb2c3da87b98b1e 0x1362165c29705d2 0x6c45fc42e98b1e 0x50440381028f6b) (w 0x163c037845908da 0x116463c858f1082 0x68c2798c168207 0x116444a87e90a46)) (q (w 0x18b2400c0710b1e 0x40e4008103180a 0x1ee2400c7fb00e1 0xa5c16582e90206) (w 0x24946bc41038b2e 0x203e6ac865e8597 0x1faa411c5311c8d 0x1c408188ad17a6))))))) (q (q (q (q (q (q (w 0x1f3246dc103112e 0x2e1c40f48e39cbe 0x22c2492c7cd11c6 0x123c1e7497988b2) (w 0x149c03783af197a 0x1ae4465872512f2 0x228440f89250d66 0x21d4456807110ce)) (q (w 0x123e08187cd0b22 0x2b6c15b81e115f5 0x2be44dd4925853a 0x123c3f887bf124a) (w 0x203c40586710b26 0x229446d81031086 0x40c3fb448f8206 0x1d0c6cb873891b7))) (q (q (w 0x11c4275872a924b 0xb34492811708e6 0xebc0f889410c92 0x11642c9881f0fd6) (w 0x1c4247832b1142 0x229446d8875115a 0x1fdc43a42cd8206 0x138466c448f8206)) (q (w 0x22c43a3892b08e2 0x2e6a46dc2cd08b2 0x202c24788db0a36 0xb3445286590c32) (w 0x52a081c103101e 0x272435942cd8336 0xac60e982b0891f 0xf5c1ce87a702c1)))) (q (q (q (w 0x170c31b85fb0b06 0xddc19b8e210b92 0x13cc48c433786fa 0x28943e887b30a46) (w 0x6a43d943d788b2 0x37ec1eb87a78346 0x1a642cd83d78216 0x1c408180d11c6a)) (q (w 0x1a661e287890552 0x1f643f780ef1c9d 0x1c407080e5191e 0x17d450040ef8552) (w 0x1f2a407c115189e 0x1a646fd859b01de 0x1a661e281030f12 0x182c33583d71219))) (q (q (w 0x1eea1ebc07101a2 0x1f043db87d10ff6 0x132c1eb807101de 0xa5c6fd848708da) (w 0x2432077c1030d32 0x40c14b80d10252 0x200443940ef81de 0x32342c7881d1082)) (q (w 0x5c60b88362852f 0x165407782971d41 0xa5e71c810281df 0x13cc52180451231) (w 0x1fac07580db0346 0x148c08184590582 0x5c2022c14100e2 0x27ac38982eb1732))))) (q (q (q (q (w 0x68c27986930ec2 0x1fac29180eb1466 0xcac42e80c30232 0x1c414b80451086) (w 0x207c44b88ad0a46 0x40c07788a110ce 0x30e51287ca808b 0xcca06dc1030b1e)) (q (w 0x116448440ef8cae 0x210443983550cae 0x163c2ee89bb161e 0x36c66d8e15098e) (w 0x195c32f810301a2 0x26ea0b8c7b9008a 0x186432c8adb1922 0x288c58543339016))) (q (q (w 0xd56405829d0fe2 0x197c0b883331149 0x10fc2b84045808a 0x11460280da82e3) (w 0x3a444118ac081b7 0x111441143338a1a 0x6c419985750ade 0xa5e06d82968667)) (q (w 0x26ec615855f160d 0x1efc51182b915f6 0x6c4405829d0fe2 0x1c0c3b48aa487af) (w 0x22c2265c74f0e96 0x250449284cb1bae 0x210c19581f10c92 0xebc5ee88ad07ae)))) (q (q (q (w 0x116403083330fd6 0x219c450810301a2 0x153c4828071103e 0xa5c0a080db008a) (w 0x11474480db114a 0x15ba022cd5901b6 0x642030c5050a62 0x2d14111407185c2)) (q (w 0xd3c16c40db9376 0xa5e27987e88207 0x118408788e50295 0xf5e461814a8667) (w 0x22022afc3410ac9 0x192644a85dd9292 0x197e0e481c705a9 0x273a34ccb810ab5))) (q (q (w 0x64a1c0c3810706 0x1d2e29d83838156 0x1da6282850d10fd 0xdf23c4c8fd0315) (w 0x1e823dbc3771d32 0x88a400c5070a1e 0x398435c424f849e 0xbac17d86e2903b)) (q (w 0x217614a82ae8dc7 0xbd4159822706c9 0x1f263a687c885eb 0x842461c1b518f5) (w 0x179460e48db84da 0x3c00983868bcb 0x23961d2839f07d2 0x231247ec0df0fd5)))))) (q (q (q (q (q (w 0x214a1d8c05f0762 0x44c1d848538226 0x1b2e0e786ca8763 0x330c63686fd131d) (w 0x2e6237ec5230656 0x24161b28361064e 0x1b2a484c46511c9 0x53a365cc8f0526)) (q (w 0x1aac07848b7916e 0x2dc2078cc8f0d12 0x1aae1f7855b167a 0x246619881e913a5) (w 0x2da4bcc0811c95 0x3ec71f40a7814e 0xe1c670498f81ea 0x2400983e90716))) (q (q (w 0x261c4708445001e 0x19c425c850b0aea 0x2b4a4dbc1b11367 0x158c0c949c9835e) (w 0xdf41298b1e939f 0x119423e4a0986f6 0x3d43994a158a0e 0x28c64578c62945f)) (q (w 0xa1c1ba4a338296 0x37c3c3814a9473 0x290e1498115033a 0x160a522c5f30915) (w 0x1ac43a447b88f6 0x12fc6104a538f62 0xc5419d85d494e7 0x16f411985ea8bab)))) (q (q (q (w 0xe2c08084828b7b 0xfa40098009001e 0x542544c5c111ca 0x2a561d7881d903a) (w 0x37c419c83302a1 0x25341e84aa585ee 0xb242f98c66929b 0x203c2fb8a019402)) (q (w 0x2aa60de89b2901f 0x17aa55cc5fd08f9 0x2f247244abd8852 0xae2560c30d163e) (w 0x152c6384acf81fa 0x2ba61a38c8a95c3 0x7c41d78115101d 0x1ce03980a6901f))) (q (q (w 0x6f44c340a787ce 0x10ec2b54af78972 0x3240804afb896a 0xc86190848495ff) (w 0x3d413a8073070d 0x11fc6328b1f0faa 0x119450a86391a9a 0x327422887a10c36)) (q (w 0x12e40de8af70aea 0x25ba039c80b0a16 0x9846f54a159492 0x2a2465d8ce09493) (w 0xe2a582c50b11ca 0x6f45694b0987d2 0x2cd62fb87529617 0x2c7a06dcd3501b5))))) (q (q (q (q (w 0x2b840434b4184ee 0x10d437040879916 0x86c13c80288dc3 0x2d263718d60968b) (w 0x2d5621a84f70ab9 0xca45b2c26306c5 0x1b446d4b499692 0x2dc6055802891b7)) (q (w 0xa25b2c32d16c9 0x120a014c0bb0476 0x88a05dcb33056a 0x6743f44b8184f2) (w 0xe6455c8638972b 0x2e6e5e587f29573 0x2cda5d8c063171d 0x232c34c4b3780c6))) (q (q (w 0x2a45a2469991e6 0xbec1338364968b 0x2f2e1e2859e978b 0x2c7a38bc6890e2d) (w 0x2f41be837b04b2 0x96614280850372 0x1df2517c0fb145d 0x340e281c71aae)) (q (w 0x371a003c011000e 0x7c1cb400d822e 0xe2a008c3d1079a 0xebc50c41c78012) (w 0x28660da85708efb 0x1d525e9c4550dc5 0x118469c4bd581fe 0x29fc161858c97bb)))) (q (q (q (w 0x292c34942c38ec6 0xe942c1445588aa 0x19cc428458d83c6 0xedc4624a4b8cd6) (w 0x305202ec11300ba 0x148c08a858518da 0x2fe6193895e8b0b 0x2e646de829513e5)) (q (w 0x1f47174c0384ce 0x30a4517816302ba 0x10942d54a2f835a 0x305e6cf82d6982b) (w 0x2c3c508857f1785 0xe561ca88a0961f 0x2f0e23184a1092d 0x11f261ac4b319b5))) (q (q (w 0x4f41694c3991ca 0x269c2384c4f8646 0x31b6073814a98cf 0x31e627c83051385) (w 0x7a43744c7b833a 0x33dc27680f083d3 0x3c6647868d0e5e 0x1c0c35186cb0559)) (q (w 0x104c52242ad8526 0xa0c11146cb97d2 0x2ac0c68d0705c6 0x6ec21e81550e96) (w 0x1ba60d5855a85c7 0x291624d85470781 0x2c545f4c30b1791 0x3942648caf1157e)))))))))) (q (q (q (q (q (q (q (w 0x2c82649c6bb12fe 0x2b32590c0ed18de 0x23842284acd84a6 0x141452e83e107ca) (w 0x137c0bf8cce98df 0x31ba0bfc5050ade 0x1142637c88308ca 0x5fc4474c959856)) (q (w 0x6d42b58c6f008a 0x32520bfc5050ade 0x186c28283e107ca 0x6d42b5817f0b2a) (w 0x181a0bfc5050ade 0xb620e5c1c90396 0x9fc40b4c6f80ae 0x179416c48178152))) (q (q (w 0x64c40b84510166 0xf940b6833f027a 0x5fc25484df07c2 0x14b428286750ae2) (w 0x6dc234861b0396 0x54414887868167 0x2c7c6fe819915de 0x21ec27187c505ce)) (q (w 0x25242608c050c72 0x20644be87ab111e 0x1ffc41587e512e2 0x19d430d850512c6) (w 0x1922059c1b70166 0x153c3fe888315a6 0x2b4c45241cb808a 0x6dc0e589491016)))) (q (q (q (w 0x1ca059c0b30397 0x19d43e688831552 0x784710837680e7 0xe6a2f2cb730626) (w 0x1cf4168439b8846 0xdd4414828f0847 0xc4c33a81e11c42 0x20344be8b73053a)) (q (w 0xee424b46498c4a 0x21ec54788828f0f 0x2c12406c1cb0cea 0x12843fa8b9f0a66) (w 0x252440bc88f08c6 0x192440686750166 0x340c40b49638396 0x258c0e580b30cea))) (q (q (w 0x357444148179292 0x72e0e5881710f6 0xb04712813d1321 0x258e21285ea902f) (w 0x72c02287ff1c49 0xecc5b34817902e 0xabc15980271b1e 0x262c3b18ded09aa)) (q (w 0x54435a86b312e6 0x20ac50382430332 0xb9c1898b1f0fca 0x90e022885b0ffe) (w 0xddc168856916e9 0x1cf633a833d0e7a 0xdd44a8856912d9 0x90c19f873d0cea))))) (q (q (q (q (w 0x21bc74b897d0f56 0x205c3e288190982 0x1ffc33a860b072a 0x11444781cb008a) (w 0x12a43c342438396 0x19d454744c18a66 0x257c13281ea8ad3 0xbbc43a838f0e56)) (q (w 0x117422d82af0982 0x37b423885f708ae 0x1ae44b9892b0dae 0x6640a88ad10d6a) (w 0x138474887eb081e 0x7ae073806910ce 0xdd42ff842312d9 0x379445242658c72))) (q (q (w 0x15a40e5898b071a 0x54435a89730486 0x20c2034c0690332 0x99417380690626) (w 0x72c33a87eb1c72 0x1a619f82430ad2 0x1a40f586491061 0x1ec440b81cb072a)) (q (w 0x202c4be82430ad2 0x205c40f82430ad2 0x15a43e682430ad2 0x14cc5fb40698486) (w 0x14dc24b41cb8952 0xcdc4088b1e83d7 0x1a426181bd0cea 0x90c3bf87fe8487)))) (q (q (q (w 0x2032121c069008a 0x41a121c2430a16 0x1143fe42658026 0x340444543378ffe) (w 0xe2c670887f008a 0x4c00483870712 0x1d34121898707d2 0x2cc33a84c319a6)) (q (w 0x8d2059c069037a 0x2c2c4b8897d1022 0x8d603481bd0cea 0x8d4121c77f066d) (w 0x11b4039423580d2 0x1a46028141046a 0x11444740738166 0x1a41c3cc05046b))) (q (q (w 0x142c12185e4881f 0x1a40de867500e6 0x15a602288808983 0x2c2c2b4840f10f5) (w 0x1a4039850b0486 0x5745658c08881f 0x130420784ad0262 0x142c121897112fa)) (q (w 0x1a40de80b300e6 0x3c1e040698cea 0x15cc6cd80738836 0x143428281bd0cea) (w 0x22c0b040b3895a 0x14cc00780090256 0x143425681bd0166 0x14dc2b740b38a0a)))))) (q (q (q (q (q (w 0x12b40de80b30487 0x6f412140b38cea 0x35b2121c675095a 0x10fc2b0800f0256) (w 0x103e282850d095a 0x19d425681bd1585 0x90c20780b28983 0xdc05140b38982)) (q (w 0x9645048a8b088e 0x1c0b18315163e 0xa14042837d06f6 0x1e0de8675016a) (w 0x992121c5930165 0x11446b3850b0a0a 0x1c0de894b0486 0x1e33a80b3095a))) (q (q (w 0x4946bb846b181d 0x14346b38c9d020e 0x19d4256894b000e 0x318a003c1bd0166) (w 0x1cb437d80ed12e6 0x1ddc5628293058e 0x4943a8838b002a 0x1c0ae8c2f0216)) (q (w 0x87c4a584ad00d2 0xdec191837d05ce 0x6f4059867504e6 0x1c01b8d28800f) (w 0x6f433a8273159a 0x5fa003c0b3095a 0x71459940378a5a 0x359c58f840107fa)))) (q (q (q (w 0x19d4256850d15d6 0xfa47024107837a 0x19d401b8007020e 0x366a003c4ad0166) (w 0x1c29985730836 0x1e33a84ad037a 0xdc3a68bf50f41 0x6f400381cb095a)) (q (w 0xeec0f540078cea 0x2ce33a84a9006e 0x41e1f481b70395 0x41c05989450715) (w 0x2ce33a84a9006e 0x19d405981b70e99 0x2ce00980090952 0xf0a083c3051485))) (q (q (w 0xbf46d1417f892a 0xa3a0f5c1a904ce 0xd6a10fc21d0442 0x19dc30542438606) (w 0x1c2a132c4c504b3 0xa8c5e442859756 0x2ac458088c0858f 0xd6e342860a862b)) (q (w 0x29921f4c58f1101 0x149c45843fd834a 0x344486440f88be 0x12560a781510216) (w 0x1d4a190c2930641 0x1acc4b988cb11f6 0xb3606f82cd0d6a 0xcda260ce070429))))) (q (q (q (q (w 0x202a19bc9491aba 0x1f7a2b0c8070b1e 0x129c2318131148a 0x179630c8d1c8ad3) (w 0x64c213842b1a21 0x192622e84708857 0xf02396c51b17c5 0xc4c5cd473d8836)) (q (w 0x146c382474d8fe6 0x1d462ca880a8e0b 0x2b623a9cbbb1b79 0x19ec54c47778a6a) (w 0x1e1e0db8ac28eff 0x15ba3d5c4970e7a 0x12dc5fe47f387fe 0x2036281856e8fff))) (q (q (w 0x7260e281c919c5 0x32d2408c13d19a9 0x1eaa40bc669036e 0x26023d5c6690a6a) (w 0x127a40cc4ad0256 0x394349482b8a92 0x2a7c434485b81ae 0x222e03788a290ff)) (q (w 0x17261bb85c906f9 0xb4a451c4a108f9 0x25161a08df10bfe 0x194c1bd886106ed) (w 0x14ec0d880ae90c3 0x252e2998ca2815f 0x36024a8c52d1945 0x2b5a4b6c67d089e)))) (q (q (q (w 0x25c614e8b0d00a6 0x1cd6091812d0e69 0x383a4bec1ab14c9 0x18aa4c0c97311aa) (w 0xc14590498b8bda 0x281e280895e9323 0x282621a84f50ab9 0x22b245bc06f116d)) (q (w 0x66c5524a43991a 0x29360f88a4c948b 0x1d6250ac2931429 0x19e44544a659302) (w 0x27ce17c89f29517 0x25f621b8a5f12f9 0x297e0f883af1401 0x2a966ea82a30445))) (q (q (w 0x15cc281850900e5 0x10a424e4aa98ade 0x1bc5d64429884a 0x2bae2848e7e95a7) (w 0x2c061bb8bc90cfd 0xd921cbc3ed072d 0x2112585c2ff033e 0x11ce2398471071a)) (q (w 0x15aa422c52d199d 0x2392590c43d0cee 0x37c4fa4b338a82 0x190a5b3c2930336) (w 0x23cc07889470832 0x1c2c01180d90086 0x27cc4fa8b970a02 0xa4c4d08a5506c2))))))) (w 0xbfc1958b670c1e 0x47 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,1139534415212847257),(4,119860593524869),(6,14647106643980540108804),(7,119860593524871),(8,99143871076905710380458054),(9,119860593524883),(10,80273342496796),(13,1333088032240345093),(17,314474552821352054828417941533),(20,62871669742819887916654734),(23,7969952822021810364549),(27,9445872500154771898583),(28,954875284611965077),(29,887312492832915590),(34,16979255381),(44,7305658333200229924999),(46,3468379721567112994823),(48,9445872500154771898528),(52,139103321989303),(56,8191210156572640805006),(57,981899631423717575),(59,7674750854956036792455),(67,9445881516149313994914),(71,900812294652559497),(72,1080987069898621072),(83,36391186522030295863961056291794813060),(87,123708950913159),(89,626465669999504545310672756929),(93,5192923327529446914987331302170805),(97,131951596576789),(98,38388006895679902000422967),(101,100067639189659),(102,14161494171),(103,968373436022988947),(109,77380587593326032837787810),(119,9408979025201693368482),(129,6752310066280509227158),(130,116560313385109),(131,37782510923150869070585881),(132,99517144965267),(142,51509329287318229683920247373133037572),(143,25994340335139282386731012),(170,8892267488468502978696),(184,77379554490089513927573649),(191,977391083658076294),(225,421971238626495623837783361260723659489286),(227,65894242622850079749456006),(228,117110136397977),(229,9445746393866841956512),(234,1747420847360221188),(235,1315079681447600132),(238,8265100717857529208985),(242,810742502202318980),(244,2150098843603716459575852614696964),(245,309514328670750137590145556488),(250,1612459094592331823),(255,100067236446375),(256,95668787273862),(258,1072075721353374567144484126761),(259,200118431744061),(261,15975096563157124284424),(268,38085074311363111413989420),(271,1080966726785761424),(273,102266259734690),(276,940931148534558564588571697184),(279,106113677393944),(280,631417429234187251788138356884),(282,139104865665109),(283,9445881522748598501550),(286,77380587633858430155210914),(287,15905980557),(289,11363757328498919055401),(293,38085074315869460290175015),(295,860289795288826018),(300,136905372737752),(302,16108085391),(303,1153053458955673616),(306,136905372737689),(308,72846082535909922618753184),(311,12130544221903226470881691335905116169),(319,869296994543485073),(322,1445725307562344510),(331,131947905654869),(339,1481731012152557588),(341,1866130252360779871084523250941964),(342,589386673542727774707744133008072867201028),(344,11363433067675876753413),(353,15237506048676554334263),(355,8892199938873414262946),(357,1391646373409366057),(358,26296830094016060927975446),(365,1396149423549374502),(366,13209264933137824538662),(369,4888617854600751663620689457455240),(370,968391031027835033),(372,2039880),(377,14020088505352482938909),(378,96725429056282854917668884),(388,307041168527758110209454997532),(394,124828343059151209387188297),(396,864796144500637868),(397,138551351550132),(400,26296424243129542303227924),(409,3468379716618840866835),(410,119687567288493311217205314),(411,139104932864163),(412,106115691282594),(413,1148524020670759074),(418,2031656),(421,1148522920622260386),(422,140200551743650),(423,105015642783906),(426,9408956470916921106580),(427,628940642424331266672850813070),(429,76776087826070365852598464),(430,160950945671128946658892840968),(435,19647258416744840498020384),(439,732908865935109015773110386724),(448,1540300898059345987),(449,8191286718314249896081),(450,180758892994059742028555821076),(451,1139534415145410645),(452,896305396087570564),(453,950348591616016516),(458,107),(459,1459212464192790532),(461,552187756411311228135876927621),(467,954875284611965060),(472,3468379739159299039239),(477,65894390187793823386845316),(478,8191322758109539254407),(479,117661570236615),(480,113263121064070),(481,117661167575174),(484,38386863053417298511839264),(491,28412966809682178847457300),(493,15053020595190753755202),(495,923326993851793540),(497,932334193106534532),(499,986377388634980484),(500,16711843924),(503,1585320401457225760),(509,126034501605920164077404172),(510,11806208974137992618001),(515,1148557009912176828),(517,959367338091946117),(519,1540300897656692809),(528,9445881522749135487159),(529,77378373754336014643904687),(532,1076479072627450006),(533,77077212323189069018562710),(540,262472305868950137102397882384),(553,123314344747336099095494722),(554,8215069157966257656968425051930630),(569,6896781913686355331643212455911444),(570,1866192158128120523177374324523020),(573,584376011005927966967250436260),(578,11437373172956055117849),(580,77378373754336014643904680),(583,1265541735216627734),(586,10331000939517107707912),(593,120960709206217),(605,119302649348120),(606,119307279958088),(608,58337349278960148035158152),(613,1544773159256252454),(614,972878135564640392),(617,12986944727088527310875),(618,51177427936563469212387985891740778502),(619,689132662241525788),(620,16712073288),(622,968389931113570457),(623,1139534415481462938),(625,900803498021822473),(649,138553499295956),(650,138553499295951),(651,5192920848324896149784143857287328),(652,213312571277356),(661,17614218290707897049534109230584750124),(663,1148554259522642124),(668,140204377366732),(684,14056855885013754445856),(687,9445881522746383933623),(688,163),(690,1153061709319626942),(692,7933059328379182063750),(706,4685909891719199383577),(710,1062973771169046661),(723,227056332455986),(724,1080973868241920017),(725,131957436039342),(726,1144052860663316666),(728,200119438647340),(729,200118431744044),(734,77380587593335930254500013),(738,1017926228882333860),(740,9445602263833949544608),(744,1648386740299874350),(746,9408979020801700765858),(748,1013428127551529110),(749,139654017433774),(750,1139547611030364244),(754,140204713058492),(764,122112428487778905861718020),(768,1022438075987951764),(785,29319919527919615060738068),(790,16711352344),(792,38385793119740276307787796),(802,7748194942240622480035473927970860),(803,762648444787387575371703951380),(804,1531274456545263635),(815,12282257558),(835,2804229396311381688324),(836,1751936540138848260),(837,1720444884026400827),(838,1787965337157812228),(839,4612100396326377136148),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(844,1022644862607760090003017424928),(845,15385147558008749203476),(846,1873515038850056200),(847,3468379739160842674198),(848,562996686222671901),(849,3547445),(850,15237582613718174720038),(851,1153061709118447799),(853,65803925514002631188525785215066701853),(854,1992356458997280194564),(855,10330568516986596392967),(856,1153060608666992819),(859,3449113),(861,3514649),(862,3547417),(864,3318043),(865,2629917),(867,3547421),(869,13209409035682791940166),(871,3350821),(874,1589797059492626440),(875,3481897),(877,3547433),(878,14352044320389790793794),(879,1783483730447679532),(880,973052910991602402545413726274),(881,14905446628856040898589),(882,1842030525603495980),(883,32038895664264827462058000),(884,12986944728737795022865),(887,37781330218940160975093792),(888,38386973855493776128655380),(891,11363577191111229612061),(892,1878051627853185044),(894,38386973832963681350492182),(897,3547447),(898,140204712665183),(899,19647332181198188725927944),(900,1076464776828543126),(905,3547457),(906,3252549),(907,1463706163987136516),(908,3318085),(909,14942340130748496445506),(913,3449161),(914,3481929),(915,2695465),(917,262470492295739760873408970758),(918,972895731105652807),(919,14610298737421724516418),(920,864771401797632064),(921,131951194325124),(922,7896030706402270937174),(923,106397573627091220791820296),(925,29319845686869884097691656),(926,114912388505734),(928,29319919527889374464344072),(930,2810153),(932,3449175),(933,8301967182756507205777),(934,139101174259764),(936,1646755),(937,2576128492272046993798201755557932),(938,684627416702812184),(941,29319845686892427106058248),(942,29319845686888028388589600),(943,1008886589873487968),(945,3383655),(947,3449191),(948,9335065932723455115348),(949,14020088513048594579485),(955,1148541614467752086),(956,16913473660),(957,3449141),(958,12101455965657785245721),(959,136904298897601),(960,9445746397716005191873),(961,51177427936563469212387987540404125700),(963,9445746394417134698689),(964,65893467756002448489234574),(968,59485102989450378726497030797378527236),(969,3468402264857574031380),(975,648554082684076057),(976,136354073264332),(977,9150274191577006022788),(979,83569393803297),(980,1391626030229389320),(981,631417430082859092314185801862),(986,9445746394416597770393),(987,77380587498735597725696160),(988,16711483432),(991,1116993323170717828),(996,42540427871885943911050497455595651096),(1002,13221855373),(1003,42540326499454122456254894879567241309),(1006,136345951674393),(1007,999917329071923353),(1014,1134975282328608853),(1016,100617461899397),(1017,77379554490087315038904480),(1018,1139534415213011077),(1019,2031817),(1020,115759333124481663594061846),(1021,38386973832968080068108329),(1023,140204444491989),(1024,1139547059999383758),(1025,1148555906575147156),(1026,17614238560735380151456110419145769004),(1028,9408924968811555397777),(1030,77379554490088964776173728),(1031,391853303446970393),(1032,1148536114761842854),(1033,58337386136381010359820311),(1034,9408663734191759048854),(1035,1148541614803255489),(1036,123709488152729),(1037,1148550411231920273),(1038,24181209932196912868524040),(1040,32039670540121858879045636),(1041,136354543165644),(1042,1139516821416157346),(1043,465523892125557326400555437718122614956036),(1044,77380587593311189900599458),(1045,1148536116573946006),(1046,9408979020803177095330),(1047,9187478466036428816584),(1049,18135842811238431282331656),(1051,815249400431542405),(1058,1013430327178879126),(1059,77380144799411771899838671),(1065,10330568516987066195975),(1066,1004420927289540672),(1067,9408924968811891458255),(1068,544758907138954726934582444164),(1069,14942245541958624911366),(1070,1387141674538803220),(1072,633902378396380563593334374560),(1074,9445881501854723227808),(1076,136349240836228),(1077,1148557006153900192),(1083,1135017062092513341),(1087,8302003213201853956228),(1093,84627943648308485461057558),(1097,1008926177124515936),(1103,32038895664264827462000656),(1105,8302025743299115630788),(1111,2531609),(1112,1540282755446358089),(1113,1540284404713799759),(1114,1950085029682266120),(1115,240188780329932554224498057238),(1116,4612100396326712680473),(1117,104465887043734),(1118,1720444885033271358),(1119,1540282755446382614),(1120,15237582613719651262526),(1121,9335137992517187502225),(1122,28412966809682178847457288),(1123,11363577188362450542617),(1124,9408812373322977894598),(1125,3383639),(1126,2810185),(1127,3383607),(1128,2547993),(1129,18740379584583234373206036),(1130,3416445),(1131,7969817696441138839687),(1132,9445872482560169492625),(1133,10920801290145732263953),(1134,1153061708313116883),(1135,1153060609606951132),(1136,1153060609002791125),(1137,136349642924065),(1138,119861063303365),(1139,1724939136999809097),(1140,9150274186628532019249),(1141,7969714099905612619911),(1142,9445881522748665798861),(1143,1531274456680013844),(1144,140202162692249),(1145,3383679),(1146,314474552489432276284576596023),(1147,77075773310452154306338839),(1148,11363464594523139842073),(1149,11363568183911840456729),(1150,136342998818837),(1151,1148557009912430812),(1152,972883632652992648),(1153,119307280056392),(1154,1000352270494106844473351020576),(1155,3416349),(1156,117112150016197),(1157,8302025742199402438809),(1158,100617461874836),(1159,136350247157824),(1160,2531613),(1161,3121473),(1162,1148557009912299708),(1163,4612068857384486019092),(1164,11437553313092724973609),(1165,4685909893919564873760),(1166,1724931989905735712),(1167,7969682573058013659200),(1168,1153061709118365889),(1169,1616840100485341206),(1170,1535765960001511462),(1171,140200014823574),(1172,140200014921878),(1173,3416405),(1174,29319919527918515348176916),(1175,10201137176),(1176,29319919527919614859722784),(1177,3514721),(1178,29319919527907518755242016),(1179,1445708813008764960),(1180,9445602263832808669337),(1181,12987070831177568526368),(1182,3449173),(1183,1121520016703504534),(1184,391858251719172103),(1185,7084410011351044702356),(1186,9445881505703014097046),(1188,139104932864213),(1189,8302007728900404797575),(1190,24181209932196912868540424),(1191,869296994543542434),(1192,8302021240249378291847),(1193,1860020734655873062),(1194,77380144799410671112683673),(1195,11363577185613537116185),(1196,1116976830227316788),(1197,1153060609002799292),(1198,1080948033208352820),(1199,262470492037476332793191841836),(1200,77077913330979720920457388),(1201,77380144848943670346965168),(1202,1153061705292841113),(1203,990910129817165977),(1204,1139534413736255650),(1205,104465886789779),(1206,8892344074404938391697),(1207,84628017435285879810891796),(1208,1148524020133961863),(1209,3416373),(1210,9445872508950931939516),(1211,4543774792309250213737800892776584),(1212,1116985626589282441),(1213,119307279974472),(1214,240188175608732311526922518545),(1215,3514709),(1216,15385147558008749203492),(1217,1720444883154198590),(1218,7969961814377993674887),(1219,9445746396616225054880),(1220,77380587521269540660576461),(1221,1711436584522055740),(1222,9445881507353825247385),(1223,1117009815845134485),(1224,4612068869479248314397),(1225,3121461),(1226,1391681012522254396),(1227,14020097521897922011165),(1228,972894631594893460),(1229,314474552304843223513463930918),(1230,1139529467276443853),(1231,11437553318590417354790),(1232,38385793119740276106379296),(1233,38388006873149807692054560),(1234,2629929),(1235,1387154318989631508),(1236,999903580410617879),(1237,314474552120465865215484370999),(1238,1724930340168548422),(1239,29319919473868721944264712),(1240,1153061709319880926),(1241,9335137992516583030937),(1242,1333088032106160135),(1243,1139543211977121945),(1244,103366375415981),(1245,1139514621721690274),(1246,3449129),(1247,886442145340542862709282848838),(1248,1878069772278267964),(1249,37783433305411993916112928),(1250,37783433305410893599178784),(1251,594283460365914660967269187730),(1252,9335137974922383736985),(1253,1387141674270367780),(1254,100617461989524),(1255,77681785922458677255782542),(1256,2793801),(1257,1396149973036736550),(1258,106115020243117),(1259,106115154460822),(1260,3121495),(1261,3514711),(1262,869298644079460514),(1263,1265559329550417942),(1264,32039854985043498058162180),(1265,1139534965237235890),(1266,12544222866021097578525),(1267,1711437685778513980),(1268,37782916796576829731733536),(1269,29319919527907518889558048),(1270,9445602257235134111805),(1271,115464222261428487545389103),(1272,4612235510912603635741),(1273,37781330218939061262123040),(1274,19647332235247982129446932),(1275,1544788004811014176),(1276,954831846989602900),(1277,1148555905367113890),(1278,37783433354935644885319712),(1279,37783433354935644281241632),(1280,3210048751039303434262),(1281,24181209932205710035435528),(1282,38385793119740276307705888),(1283,20771337599841348607198328976205774877),(1284,12987070831176427577376),(1285,114860497212360430753120276),(1286,14020088513049064480837),(1287,32947139699609123953328172),(1288,103366375415972),(1289,1139547609352544449),(1290,215423631761244696245591810068),(1291,767599902602380218662916603942),(1292,9445746397716005126289),(1293,9298023809293577765012),(1294,1711436584052219964),(1295,15385147560759206117436),(1296,103366375415941),(1297,99517749108884),(1298,131947099791381),(1299,105559626096665),(1300,2695449),(1301,18740379517029239962648584),(1302,2793753),(1303,1080982672120160401),(1304,1265544484331364372),(1305,18135916674775919785852948),(1306,12987070831177568067609),(1307,27808430166941764950343700),(1308,9445818439365111021737),(1309,140203706245310),(1310,10330424401798990340103),(1311,864744461010903104),(1312,2629913),(1313,2080894),(1314,2398315440155648008200),(1315,131944952307733),(1316,1333162805674975270),(1317,141304224686144),(1318,1396146124611723286),(1319,972894631594008597),(1320,999917878962200726),(1321,1117002668414541833),(1322,38388006873149807557795872),(1323,1148555359906676919),(1324,990909030103941253),(1325,990910679572709509),(1326,1013430876733325513),(1327,3210062261838185570326),(1328,633901772974109457307273543840),(1329,79171347292193),(1330,13023964316573926596644),(1331,99517748904069),(1332,138551351550127),(1333,68010194893611054185111712),(1334,1008859097451470873),(1335,972895731307806868),(1336,11806479192864883712025),(1337,1139547609218162841),(1338,38388006841633956350369812),(1339,9150157086437929558069),(1340,1337586683192967176),(1341,10920801280799883444249),(1342,196819964026950),(1343,1860047125082587158),(1344,77378373754332164943773841),(1345,12544348967910376710164),(1346,12544348967910376710169),(1347,10330613552982870097937),(1348,626469296850763880140341936280),(1349,1157564758922633342),(1350,77380661164111952100982929),(1351,140754200305879),(1352,38387490355314592152240172),(1353,38388006850642804537008148),(1354,26297088384450344740093960),(1355,12544348966810663755796),(1356,140754200305877),(1357,633897844481704544924962390160),(1358,1535771458297954312),(1359,136904298913985),(1360,1013430327178879174),(1361,1117010917370028164),(1362,7121267466852751392918),(1363,198092471764557110219083251720),(1364,633893310382795286997393531040),(1365,7342628397935618048132),(1366,9150431837907345137798),(1367,103366241173637),(1368,1860038328989589542),(1369,7785350250207089180806),(1370,972869339471618183),(1371,3394592769464282038292),(1372,77380587498748243787456700),(1373,9408924951217087725728),(1374,77380144848951916751347888),(1375,9445818439364976591008),(1376,5192923329041194462796328870584482),(1377,9445746394417134698656),(1378,9335065929974743187604),(1379,77380144799408473029337248),(1380,972894631594598548),(1381,972865490711134341),(1382,1153027619224346784),(1383,959370086871089305),(1384,27808430103891370167140360),(1385,10920801284648174125081),(1386,3579051193653321211912),(1387,1148524020133937318),(1388,1013431976379195542),(1389,1153060609606951100),(1390,131955758268487),(1391,12544902944752088555602),(1392,1153061708514320559),(1393,7969952822025031950489),(1394,124807187701924),(1395,124806717800596),(1396,1153061708514320577),(1397,77380144799408472895103136),(1398,89467521238471766490513416),(1399,9445602261084633686176),(1400,9445818439364506919072),(1401,9408924968810079289520),(1402,131403921899695),(1403,77379554481078466382405785),(1404,100617462079638),(1405,77379554490089514330611913),(1406,9408852906269715611798),(1407,810731505945059460),(1408,345768760504132940909680592508012176097440),(1409,1080943079768596521),(1410,5192923324204827137583255054090392),(1411,999899734335553686),(1412,65894242622850078675615876),(1413,11806479192864883712017),(1414,1148524020133961878),(1415,77380661434361466257318050),(1416,136904298922177),(1417,6494006103054195196039),(1418,9445746381770133438626),(1419,16711598134),(1420,116558434312327),(1421,104465887043719),(1422,14647012062339038109700),(1423,1139516821281816738),(1424,75264524615086170844102863),(1425,138551150149807),(1426,1130522268155822230),(1427,4686035992510107918365),(1428,1720444885033402430),(1429,77380661380303427791585442),(1430,140200014921881),(1431,140200014946457),(1432,138004548583588),(1433,1004420928699482309),(1434,1540278906215882774),(1435,10330361346456203501573),(1436,118210453495986),(1437,1117010918041362486),(1438,12987079838376621506589),(1439,12987079838376621940768),(1440,9335137974922786513058),(1441,9408956492909435797708),(1442,8892267504412428337297),(1443,140204712845505),(1444,1000352269719158940293994381341),(1445,1612342547366469673),(1446,136354408882380),(1447,77077913344508114605703313),(1448,14094708658021262041135),(1449,9445863475360914858144),(1450,12986944719391476154397),(1451,10330505466592283009046),(1452,208915598762076),(1453,1711436584052031547),(1454,136353871487108),(1455,1720444884831576111),(1456,106115154485401),(1457,1148557009375576286),(1458,11806488200064071442464),(1460,1711436584052072507),(1461,196819158228999),(1462,13209454077727453339680),(1463,1153061709319692471),(1464,62871780490838325389951121),(1467,210015244607582),(1468,1720444882952609847),(1469,519972560299795235629690440237428496515116),(1470,990910129817288852),(1471,12101424440460527869977),(1472,8892168410377017901201),(1473,11806488233050628382752),(1474,12101501004952929615880),(1475,10330505466592283009044),(1476,100617462005910),(1477,115465402853036562720612384),(1478,968378385771675814),(1479,15089828501747556081668),(1480,76170591758970140204089492),(1481,9445881522748665594029),(1482,131947905163289),(1483,19647332235249081641074710),(1484,14905446628855839596585),(1486,136347830984765),(1488,999917329072046230),(1489,1612342547366354951),(1490,19647332235236435579535368),(1491,9150557956290641444996),(1492,9408924967160811716770),(1495,9445818439365111021713),(1496,123615875086324775648419849),(1497,1153060609002537147),(1498,633901773896662832675353378978),(1499,38388006895683750760775712),(1500,9445881516150320627874),(1501,122408425186410819356295234),(1502,119688342092277903713206338),(1503,1121517267924459668),(1504,140202162446514),(1505,1013431976379195590),(1506,11806208965891655467037),(1507,12987070831177568362525),(1508,1085473625552068770),(1509,136355549347913),(1510,138000857333908),(1511,7859209291242790887558),(1512,38385793097218429074800648),(1513,2150098845719558013830939430526982),(1514,64381978300462753186365464),(1515,9445881521099331322062),(1516,2941209),(1517,140202162446517),(1518,1540282755445891091),(1519,6493974569610130817159),(1520,12544348966810663755801),(1522,4021732521227411881988),(1523,1396146124410241031),(1524,8892199942172083364002),(1525,7674638256168252850309),(1526,11806208974138261053457),(1527,1148538315999994054),(1528,14020088513050138124341),(1529,131405062922374),(1530,140754200223897),(1532,21103644591356310488466182758950354988),(1533,139104932864216),(1535,7969898762884168753285),(1536,9335178533710866424028),(1537,67128589915620850930703460413957505056),(1538,139104932864153),(1539,9335065929974743072916),(1541,119859452272786),(1542,113263121064073),(1544,140204444491929),(1545,140204444418241),(1546,131957435981998),(1547,7600959387707968512150),(1548,8191327264458147291289),(1549,38388006895683748747452445),(1550,1153060608667254963),(1551,7969808679346279424133),(1552,139104932790465),(1553,65289927305007556807803014),(1554,972895730435014803),(1555,972865490711019655),(1556,118757524643975),(1557,1139548160853287132),(1558,7969961801733610020999),(1559,972865490711117959),(1560,309514329740872988338164072470),(1561,1148550409084076185),(1562,1148557009912258713),(1563,103366241132692),(1564,8117549295912521187534),(1565,16711581748),(1566,100617260753049),(1567,309514329740850469241388236838),(1568,117110136520837),(1569,972895731307823254),(1570,1013430876733251732),(1571,131957436039335),(1572,1540282755446284310),(1573,855784546461139112),(1574,14905446628856175190060),(1575,118209782366271),(1576,9408960992110882447510),(1577,77380661294713593589498018),(1578,7121298999747663904913),(1579,9408965514402811355326),(1580,77076142267901661796434054),(1581,1855527031841275912),(1582,7969961830873688367239),(1583,114859759342597481028755488),(1584,12617964804669589348377),(1585,1387141674270367764),(1586,990910679573217413),(1587,102770058275970783923052564),(1588,1148555360644874433),(1589,12544222866020157857817),(1590,10330559516384881221654),(1591,7342659925882862485639),(1592,1153061708514443439),(1593,9445881505701805949078),(1594,77380144799411771899830473),(1595,8302034753247350751377),(1596,37783433305411991298637853),(1597,37783433305411991298613273),(1598,14315015698960621871108),(1599,1139534415213011140),(1600,9445881516150522241214),(1601,9408924968811622957209),(1602,11363577188362316300317),(1603,972883632652992660),(1604,1153061708313141438),(1605,1153061708514320574),(1606,17047691390),(1607,67),(1608,77380144799395826363547808),(1609,1062184593451192374615928389652),(1611,972895731106570390),(1612,1121518367436087446),(1613,972894631594926228),(1614,9445872495206566863053),(1615,1135012671898615963),(1616,8302007727800557535380),(1617,999917878962176135),(1618,999917878962151559),(1619,1121518367436087431),(1620,972895731106242695),(1621,119859250946183),(1622,115457101809195093984813111),(1623,7121289985950399873177),(1624,1130525566757953671),(1625,761196308224704647),(1627,77380661308244735987212496),(1630,1540278906215669779),(1631,77379554490087314971697305),(1632,11437553318590417354774),(1634,999919528296767623),(1635,38387453493361538668937248),(1636,11806353092076257116189),(1637,67103352950441144154128518),(1638,120411020517526),(1640,7969898751338826875015),(1641,8301940157310452310151),(1643,1139543211977179324),(1644,140204713058524),(1645,140204713124056),(1646,140754200207513),(1647,1148524020133838998),(1649,959366238378950809),(1650,1013428675696337044),(1652,11806479192865823432736),(1654,815235655193903188),(1655,106115422920873),(1656,9408708777335999340706),(1657,67103426629303556386209934),(1658,1013429776953188487),(1659,119688268305299409180672066),(1660,14020088513049064284205),(1661,8302034750497363517593),(1663,37783433305411992103944221),(1666,999917328870719671),(1667,72846082459332233862955144),(1669,116010624778388),(1670,118211795820692),(1671,572024226576769071),(1673,140204444491991),(1674,4686036005155297222729),(1675,12544348973408069525524),(1676,12986944727637813633041),(1677,10330307299411780313096),(1679,1130524467044843668),(1680,9445602264932789985425),(1683,1945624866401779772),(1684,7969754636150751002757),(1686,77380144799411771630887057),(1687,1139534415213011092),(1688,1612349146315546697),(1694,15385147574503235821645),(1695,89471283784231328468238340),(1696,1747425245675167748),(1697,7969961813278951940243),(1698,8301994206003068993669),(1699,999917878961823879),(1700,999917878961578119),(1701,140204712927415),(1703,119311306506264),(1704,1121515609998917656),(1705,1121528263174463572),(1706,1121528263173898264),(1708,169),(1709,6247145584145743035067464222392326),(1710,139104932864215),(1711,262470492037476332790507159556),(1713,999917878961954963),(1714,77380587570810235804811452),(1716,562997787881807901),(1718,67103352950438944727810182),(1719,105565801316527),(1720,77078245444448234050519202),(1721,11363577191111095369757),(1725,1544748417559986184),(1729,462799306899207946952516221462738133770261),(1732,968361891083747464),(1733,15089914069593136472110),(1734,11843381704157093765182),(1736,4612122914324849532953),(1737,2576128492272046993798198600974340),(1738,2535563670948496279326200072478766),(1740,968378385771577497),(1742,10920801280799883427865),(1743,113263121064103),(1744,1860034480363347990),(1746,113263121064079),(1747,2150098843603716468584700197396484),(1748,10330424396850718212115),(1749,1396149973305188390),(1750,1720444884831969359),(1751,4021867631414518071340),(1752,59485102989450378726519544947023167492),(1753,96718677692073663508422681),(1754,1153027619761291424),(1755,12986944723789992796192),(1756,1441256888481579040),(1757,1013431976379195575),(1758,14905541226988472623148),(1759,196820836663334),(1760,12101424440460527869969),(1761,15237433991082717667369),(1762,14020088496555651866684),(1764,1012738318503120915942388940804),(1766,10330361342607443001351),(1769,1148524020133937302),(1770,869295345343234198),(1773,14020088496555383365692),(1775,10920963408737201324040),(1779,9445881507352281538713),(1782,11363433064927097757716),(1784,9445881521098123124919),(1785,1612349144436236329),(1787,77380661164108104280064160),(1788,106113677393948),(1792,1153061707239055513),(1800,14905446628856040955950),(1801,8264952076524132671509),(1803,1080962876816662549),(1804,88520954478620),(1805,1008875042450939989),(1806,1143983581094977621),(1808,869299743725289634),(1813,1008906931979452512),(1814,15089819494548301324294),(1815,1080948033342980228),(1817,1148518522240155671),(1819,136351724003460),(1820,136349643087893),(1821,824241753930367004),(1824,136349710737540),(1825,1117016417277452433),(1826,77380144799410672119316625),(1830,1121528258879275104),(1831,38386973832974677137874966),(1834,136347831214165),(1835,136345952165973),(1836,1873531533537984534),(1841,136904298733721),(1845,74958086852098419226845204),(1849,138555108597813),(1850,1153061707440382105),(1851,9150670551779823460556),(1852,9445818464105330507949),(1854,140204377104438),(1856,10367453008382134755353),(1857,227807264501402406704774324244),(1862,141304224743488),(1864,1139547060267884750),(1869,15827743311141397766173),(1870,2039836),(1872,16711942240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eda021c5371ad9 0xee400440f18a46 0x32468643b98776 0x13e426b847e8777) (w 0x32824a3c46d09c2 0x67c3834b67873e 0x172c6444b7380da 0x2a6e54d864e96eb)) (q (w 0x2b525cdc1bb1c89 0xc0804b9f80de 0x1c0c3b382dc9757 0x1d9e291879285bb) (w 0xdd2311c4f10c45 0x7bc24742c7858e 0x7be2fb8a3d0222 0x1e5a51ec5471665))) (q (q (w 0xb76321879b05ba 0x23ba321c7f91179 0x20a23cbc96f145a 0xf023fcc277163e) (w 0x1a32414cbef198a 0x1caa477c06500be 0x23224b7c3b3075a 0x107e20f841b11ba)) (q (w 0x23762528463092d 0x42459c8b312bd 0x2dac5f340118e2a 0x1fe633987f88e2b) (w 0x9d40d980a90051 0x1814167849e84eb 0x174c2a28b62859f 0x14942188552945b)))) (q (q (q (w 0x2d8e11d80a29667 0xb525b5c72b08dd 0xba5d6c2a5026e 0x146c4d7402f81f6) (w 0x2ede24d84990752 0x329c64c80c90711 0x19f457540c991ba 0x2eae0058baa8713)) (q (w 0xf3a5f1cbbd0d55 0x23b21cbc3d1072e 0x96c4d848ed8cb2 0x8f630c8651047a) (w 0x129463280c9177d 0x196411e4be788c6 0xef609d83bc97df 0x27925fbc60f18f1))) (q (q (w 0x1a8c07689a7934e 0x2ff63ac892b0ec2 0xd8a604cd4f08fd 0x10141d343638656) (w 0x4ac4804035806a 0x101620886ca874f 0x93a208c5230d31 0x3032127c2df0466)) (q (w 0xb7e64b849b07aa 0x16c21eac1a319fd 0x10322d8c6910ede 0x278a34cc3a10132) (w 0x26946ce46cb88d2 0x78c1d185828edf 0x78418b82bc8747 0x17160f085c493c7))))) (q (q (q (q (w 0x26e671089dd1371 0x1f12607c0350b05 0x213a3e1c7c3008a 0x3b448b4c799606) (w 0x11644c846a18d42 0x229c3f4888d122f 0x8d44414c959102 0x2f5607b8bd4846b)) (q (w 0x21a2585c26d1615 0x257a650c0f501f6 0xd84317824707e2 0xfc662f8b6906ca) (w 0x6dc189867514c1 0x2da606f8d1a94c3 0xf861ee83e10a99 0x153659b88530d19))) (q (q (w 0x155c2ad84e51009 0x196c11e480587de 0x6c426284cc8cb7 0x140c28487a098bf) (w 0xd7c48989e6996b 0x157a1afc32b05fe 0x199c574455f8cba 0x1da628587688cbb)) (q (w 0x5fa489c66f17e9 0x4c439a417f80aa 0x2ba629b8dba8e6b 0x1ed25eac0fd17a9) (w 0x6d43a547b58986 0x32ce0d78cb28e97 0x25425c9c6591725 0x198c4a2495188d2)))) (q (q (q (w 0x107e2a2841e928b 0x2c3a4dcc33d1371 0x152c2154b0f8cae 0x16c62d085b08857) (w 0x2b02350c3050d41 0x19f46484ac18ce6 0x2ee05d863c9923 0x25f2171c53b05c5)) (q (w 0x1eac1e1497d8356 0xfc65ac83f08f57 0x2fb25acc34b1655 0x10f42164bed85fa) (w 0x32ee00487329973 0x330e30884d10c55 0x38b232dc5350cb5 0x333e0a8814f0222))) (q (q (w 0x36a266ac4351b6d 0x19402f86971c5a 0x3e4694405f999e 0x23e618288f8999f) (w 0x19cc2da8b3115b5 0x182c33b887299c3 0x14d46514ce7898a 0x123420b852a9947)) (q (w 0x233c4658c61090a 0x1fcc5614417822a 0x134021448d8a6e 0x206425681b102c2) (w 0x14c440640438256 0x14c629b8be68a57 0xf3a20fc41f0ae5 0x2bbc62c47f38e56)))))) (q (q (q (q (q (w 0xa9c3be480d825a 0x1c5c1cb42a788b2 0x20de14e88368e2f 0x2bbe232850314b9) (w 0x1acc35e87610821 0x31863bc88aa98b3 0x2afa4f0c3ed13c1 0x9b43834ceb8cf2)) (q (w 0x2a6c5a9828e99fb 0xd041bd83770466 0xa8c4068dd2851f 0x6bc1bd828f04fe) (w 0x187c2a18650851f 0x1194281890a901b 0xbc0168d0a9217 0x1174395402f81fa))) (q (q (w 0x2d4e23b847108b6 0x12b40b085371a91 0x4bc2588cd099ff 0x1fb63f6888499a3) (w 0x12b4092846b15f9 0xd042cb828e910b 0x1bc3a0428f8cc6 0x52c5d881508e83)) (q (w 0x2ec62258c8295fb 0x312a5c2c3ab1709 0xe343be4d0195ea 0x2e061418b809a07) (w 0x10421afc4ff06bd 0x104638587111266 0x1d720e8c1d103d5 0x7ae0d182ff09f2)))) (q (q (q (w 0x17d42fb89231695 0x1164237475d94be 0xcac664492389e2 0x2dae4958b6a9a13) (w 0xeae21883ab135d 0x343628e845f1261 0x1572688c4310ab5 0x346e27c82ff07e2)) (q (w 0x1da4dfc353137d 0x1a4203bc28b089a 0x68c68d444d8652 0xf4e03283d29a37) (w 0x20c268ec4a90f0d 0x109c6d248319876 0xa8407982b8884f 0xddc5f4837a9877))) (q (q (w 0x2aec4184be98cf2 0x348e4ee88309577 0x20c2677ccef1061 0xfcc5064d258626) (w 0xce44ee8c3687e7 0x252c00743438686 0x19c44c4494b92a2 0x27762a28b429313)) (q (w 0x338a401c8031061 0x1ec6134a0d853a 0xdf2613ce2f1687 0x11c2189c3130ff2) (w 0x169c125437d89e2 0x121418187670592 0x13c41498c63022a 0x1d0c351870308b2))))) (q (q (q (q (w 0x92e0738d170e72 0x169e47c88af16d1 0x1d9e121899319f1 0x2f92311c5230c45) (w 0xba445243f587ea 0x350c6688732915f 0x29ba5f2c4b117fe 0x1a84440403b8076)) (q (w 0x338e2a38d04986f 0x33e609f81370e65 0x3472163c2c70911 0xb5a244c67d0896) (w 0x31d2024c04b0092 0x2ed44184c758a5a 0x27e627889f8976b 0x64a68ec02b07c5))) (q (q (w 0x274423b4d2980aa 0x2d94708890493a3 0x34ae35087b2920b 0x2202532ca650aad) (w 0x34ce3e588a71b22 0xda69ac0e71a2d 0x222269bc66d0956 0x6645534d39808a)) (q (w 0x12464fb8490954f 0x1b924fbcbdd0a99 0x1143f24bdd85fa 0x28bc3d747e38fc6) (w 0x3840cd8ad09a77 0x1cb44a64d4d89fe 0x1bc5db810b116e 0x22de0d08bf68e5b)))) (q (q (q (w 0x2eea4e0c9c10e8d 0x92a39bc8050e6e 0x13a420b424b9b22 0x1e5c35981cf09f6) (w 0x1164647888b142a 0x39c08a804518c2 0x11468b8c60882f 0x118c252847c89f7)) (q (w 0x201617c8c628f2f 0x1aec46a87110451 0x572114c2fd0d6a 0x163c44642fd9c5e) (w 0x393c6c18d16942b 0x23d43ca82f91256 0x13c422c8c8f195a 0x22546aa8b108f2b))) (q (q (w 0x2ede69c887c9623 0x1cca102c2930409 0xec4184c2d985a 0x1ccc023818a8077) (w 0x2b2c1d38d431816 0x2a02605c1af0256 0x1f3a546ca8d19e2 0x178c05f47cf9a56)) (q (w 0x30a460f82fc8bc7 0x195c11e42fd835a 0x10ec67a81c6847b 0x2458441c78886) (w 0x4c0078cba9613 0x2134255884a9977 0x33d62d487ae99e3 0x36e2584c00f1611))))))) (q (q (q (q (q (q (w 0x24ac5a94d178e26 0x1c0435d814c9a57 0x141c2878cba9a73 0x35860db848c9aaf) (w 0x318a221c4431975 0x23e24c9c6291326 0x264a3d4c0df0f52 0xaba47cc0df060a)) (q (w 0xa4c01189e702e6 0x114437417385fe 0x21be4a48d5d10da 0x1f824c9c60f13fd) (w 0x28c40a349ff8d42 0x11ac09a8498828f 0x1e7e0cd879e9463 0x359e149832b13e9))) (q (q (w 0x4d609a813b0e61 0x318209dc3250899 0x2faa226c0451506 0x2aa446e47319702) (w 0x115c49648dd8956 0x28f45f3492d8a36 0x355c47287969507 0x232421289b09553)) (q (w 0xe9453744258a8a 0x2f9e0958c8694df 0xe0a557caaf1061 0x1ee440f4beb8a96) (w 0xdec5a083768f73 0xfc666183f0903f 0x2622590c5331641 0x15245dc4989888a)))) (q (q (q (w 0x2ee63428bf49683 0x3442661c4e51a19 0x91c4594d0d8a42 0x36cc1b285f7052a) (w 0x1c4415782f509ca 0x1aec4b9869b1196 0x6a417c86b50d66 0x22ce45d8830852b)) (q (w 0x1ad414a84f50d35 0xf9429f8828852b 0xa8615088309053 0x184630884e51385) (w 0x2de0c8824f016d 0x203245dca211061 0x1ed43b44a2186a6 0x66c06f82f48f6b))) (q (q (w 0x1d0c3c78a0a9ad7 0x282c363817c9417 0x7644184a0b89fe 0xade15b883083b3) (w 0x20c215dc2bb1061 0xc2c41842b98572 0xc4618888308617 0x20c207ec0fd1061)) (q (w 0xafc41842bd857a 0x4061548100857f 0x20c2079c0f31061 0x3e441840f781ee) (w 0x3fe07f883081f3 0xc7a14ec29d1061 0xa7c418431f8552 0xc3e1878830853f))))) (q (q (q (q (w 0x20c20efc1df1061 0x78c41841e183c2 0x79615481e483c7 0x20c218dc2a90635) (w 0xc5c41842b5856a 0x28465088830862f 0x20c2486c90d1061 0xaa406549cd939a)) (q (w 0x2bc657888308197 0x20c2586cb0d1061 0x2b8c4184b2f965e 0xb96172883095c7) (w 0x20c2511ca231061 0x26ec4184a1b9436 0x2ab655688309377 0x20c257ccaf91061))) (q (q (w 0x2a044184a6794ce 0x2b9657288309503 0x2c8a573cae71061 0x2cec4184b238552) (w 0x216642c88309677 0x20c2416c82d1061 0x97c4184b1b9636 0x2ffe5ff883084bf)) (q (w 0x20c25edcbdb1061 0x33b441840cf819e 0x259e4b3883099db 0x20c2084c1091061) (w 0x350c41841dd83ba 0x307e60f88309a87 0x4125e7cbcf1061 0x102c41841058552)))) (q (q (q (w 0x1fc63f888308817 0x20c26b7c2a91add 0x2e2441842318462 0x35d61548e129713) (w 0x20c24b0c9611061 0x250c4184b6196c2 0x35de1548e169287 0x20c26bccdf71061)) (q (w 0x3bc418426984d2 0xd561aa883081df 0x20c2567cacf1061 0xaa418c447b88f6) (w 0x2a261548a888633 0x2c1205dc0bb1061 0x16344184b058552 0x36e06d88308b1b))) (q (q (w 0x20c224ac4951061 0x324441844c18982 0x2c3e58788309923 0x2bfa0e4c1c91061) (w 0x25c44184aff8552 0x26e64dc883092e3 0x20c2530ca611061 0x171441843a38746)) (q (w 0x278e4f188308b8b 0x2eaa5eacbd51061 0x310441842a98552 0x242e48588309757) (w 0x20c2620cccf1061 0x342c4184bcd979a 0x20de41b8830999f 0x20c2017c02f1061)))))) (q (q (q (q (q (w 0x2f944184a0d941a 0xc4e189883097cb 0x20c25f4cbe91061 0x30ec41843438686) (w 0x302e60588309877 0x20c2546ca8d1061 0x275441842fd85fa 0x275622480be9063)) (q (w 0x3732642c2931909 0x33bc4a74d0b8222 0xdec5248158929f 0x33be0e782b29493) (w 0x369a6bec06b16d1 0x246614982c91232 0xac2164cd390591 0xcbc48c42b181c6))) (q (q (w 0x24660e981cf13a6 0x1bcc46786d715a6 0x84c10046f38dda 0x84e0b082d5156a) (w 0x30e2221c43b0885 0x348a4e9c4a108c6 0x2e1c43a427584ea 0xbb61768bdc956b)) (q (w 0x2e1e26d83ff0f41 0x156627c8559132d 0x296a5eec1bd17fd 0x1adc4fb4a5b81f6) (w 0x27de385870f1196 0x1d8459e83ef16f5 0x1acc35e8c5911e6 0xcca1f7cb65178a)))) (q (q (q (w 0x3364452433381a6 0x2f1c455855709c2 0x1af41f78761115a 0x219c45089f70a9a) (w 0x17bc1ea43ef8666 0x125e5f984968bdf 0x140c00983bb0bb1 0x34721ddc4a30a12)) (q (w 0xe644cc83d91a92 0x110c1dc853308c6 0x140c25488071976 0x16441dd84a30a12) (w 0xee62c788828733 0x1d8c16285f51695 0x309c676815c8777 0xf660d78bff1686))) (q (q (w 0xc4411f83a30141 0xafc01e8ae70372 0x78c5ff8083073a 0x13d42728a0e8107) (w 0x183c31586291b5a 0x17fc01c82bc8143 0x2b6c2c88ce10806 0xe76692867312b6)) (q (w 0x2fd21d1c04518c1 0x4c448644038cee 0x17660dd8c1e89cb 0x107a314c3050ed5) (w 0x24ac633441f8a6a 0x73c6ef476b92e6 0x26d439383969333 0x1bc38c86930766))))) (q (q (q (q (w 0x2414601876e8e33 0x20cc07180d50e32 0x235405040d580de 0x286385870d11e6) (w 0x18ac5f883f90b65 0x24cc39b43f985f2 0xfe43c5878d0e46 0x24145c186e50ee6)) (q (w 0x3540e780a116ca 0xbe430781a900de 0x207c4128abe8143 0xcac16e40d58ce6) (w 0x4ec0ea42dd83e2 0x22342c7888e83ab 0x2d945e28bf887f3 0x2a6a38cc1a31992))) (q (q (w 0x28e41634727979a 0x1cde0db8c90858f 0x16443b7c3c5115d 0x20960f88a04903f) (w 0x241618284f90d35 0x119623384651611 0x31ba4dac1151465 0x2c2c3f5405580aa)) (q (w 0x281627c87ea93ef 0x28ce2918c7b0fd5 0xb5a51cc5990f71 0x34c57e4ae79372) (w 0x7b426a454d8a9a 0x2bf650288aa89ab 0x25cc0bb80210565 0x19946404021920e)))) (q (q (q (w 0xace232847e82ef 0x2aa2374c4370dd1 0x7845084425884a 0x2aa657c89bb0446) (w 0x2fa50cc44f1431 0x25441e04035806a 0x11ca4a8c4ab1542 0x11ce0768d730bee)) (q (w 0x283c6d784190d15 0x2d7c1228dbe8d17 0x2a866b483a2848b 0x359a4a8c3e512a1) (w 0x2c046574b0985ee 0x2c0614f81e10672 0xfc23cac7950745 0x3a0a1f8c41305f2))) (q (q (w 0x13fc22c80e10336 0x14344ba40e18746 0x15d4030844292eb 0x6f4261867512aa) (w 0x24bc1c386750f6a 0x72c3e44061878a 0x1c11784a9006e 0x18633a854f00c2)) (q (w 0x19d425480370165 0x19d421d87868167 0x358405941cb8952 0x2ce33a84a90396) (w 0x2ce05985950469 0x142c33a8d251571 0x2c120e5c0b3096a 0x402117c4b515de)))))))) (q (q (q (q (q (q (q (w 0x119c0e38afb0736 0x29745778c45045e 0x142c25a81cb0ea2 0x19d403081410166) (w 0x142c0db898680c3 0x294c55340b38cea 0x15c42178e430f62 0x1fac08a83af1046)) (q (w 0xf740308875111e 0x128433a850b07ca 0x4060db80b3096e 0x223a0b8c53b02e1) (w 0x4020e3c8751892 0x2ce05984b711fa 0x2cc080c9490f99 0x2ce33a850b15ee))) (q (q (w 0x2cc3e18d5d0f99 0x8be1dc88808397 0x72c1cdc007070e 0x25a43dc41cb8166) (w 0xcdc50a83b9901e 0x8d40e5806110de 0x35445240b38166 0x3574405890f0397)) (q (w 0x2ce1ac854f0166 0x32e26f80cb0d95 0xcde25080371609 0x1e8221dc80b12d1) (w 0x3a046be44438a5a 0x35226fc2e70fd6 0x202c1ac854f121e 0x252444746cb8b1e)))) (q (q (q (w 0x203c21d87b88ea3 0x1d4403088750f9a 0x2cc33a83371292 0x153c6ae890e866f) (w 0x358465d443b86b2 0x1d4633a84ab1a6e 0xb0431a85790195 0x19d43a88e910c36)) (q (w 0x32e36580b31976 0x10043d884df0c79 0x220c2b880cb088e 0x14dc3a888751d22) (w 0x2cc03086750876 0x1f32065c3370d96 0x1b2c05980cb0ea2 0x21ec1dc886c8197))) (q (q (w 0x1f0c365880700c2 0xfe219bc3370196 0x32e19b80cb008a 0x6f440386750f6d) (w 0x1c1c387690d96 0x32a19bc0b30196 0x3d4053439b8736 0x32ec232827f158a)) (q (w 0x296c64e845116c6 0x2c7c1cd84b90aea 0xe1c3b48337061a 0x201c0658007037a) (w 0x18433a80b30d96 0x1843a68a6080c3 0x29e08087c280c3 0x17aa059c11507ad))))) (q (q (q (q (w 0x35bc31c40cb8b76 0xe8a080c619046e 0x1d443440c5818a 0x191211bc7b900fe) (w 0x10e4008430d8d16 0x293c31540118e5e 0xe1e0368cfc866f 0xe6e08681110d11)) (q (w 0x22021dcc9f90fd9 0x34cc4274401852e 0x11462fb8a368877 0x18e07180631065) (w 0x38e0378a7915a5 0x2d540328b1d17c5 0x1aec49981510296 0x15c60ef87b889bf))) (q (q (w 0x14422bcc5930f71 0x1cca1eec3dd07ca 0xf9658d88b30266 0x310a1c1c1ad0705) (w 0x3f4097815f009a 0x198c5fa404d894e 0x18d607c8be68a23 0x191607c81e3057d)) (q (w 0x18d433ac4b3112d 0x12b45f3468b87f2 0x1a2e1fc80f90d16 0x12b40de8d4310fd) (w 0x30ec1b88d428d97 0x1d7c44b84b317ea 0x1a2e1fc868b0d96 0x1b2e5fa86791129)))) (q (q (q (w 0x225a3a6c1cd056d 0x33fa365c3f90d96 0x1a2c09786cb037a 0xa8415d468b87f2) (w 0x26e445946cb81e6 0x36223b4c1310ea3 0x6bc1894787835e 0x13401d43138ce6)) (q (w 0x13607e84a70077 0x19ce5728c0f0481 0x201c65781d90b86 0x348a0ecc94f1a4a) (w 0x13040d78939159a 0x77c2cb867f12f2 0x201c2a786250212 0x201c0ec41098d16))) (q (q (w 0x424630854f03ba 0x4262c9868b0b32 0x766452880b0625 0x7760d78be50b3d) (w 0x77e40581af157d 0x12c46688d4310d1 0x7842dc86728627 0xdac1b483130672)) (q (w 0x1914026880b03be 0x7c4105876083bf 0x68415b855d039a 0x1ec414f806d086e) (w 0x21d4130828b1792 0x1da4421831306e6 0x1fac0d786451016 0x77c026888309e2)))))) (q (q (q (q (q (w 0xfe40ec8c6103ba 0x13608487b90d16 0xaec2d6857b0c0d 0xa8423580cf02d6) (w 0x3494185886901e6 0x62c2a0816e819f 0x33c00580ad0326 0xc2c188812b0672)) (q (w 0x33e40581af1a46 0x1ec40d084371389 0x183c27c878700fa 0x25ec04141d981f2) (w 0x33c07c81d910ea 0xb9c6928c610fd6 0x22b434583f9009a 0x20e0988af8809b))) (q (q (w 0x33e092812f10d1 0x6e46a18c1f1859 0x7665fa86790966 0x62c657821f0199) (w 0x11a441883391816 0x58402382df0c0a 0x15846a18733025e 0x2fd433c84b3035e)) (q (w 0x134259863503b2 0x23aa023c3f90212 0x1444452404d8372 0x2aea066c3f9008e) (w 0x202c0668109835e 0x11e1fc80470a22 0x64a066c9230745 0x9d439883e11c82)))) (q (q (q (w 0x2a41858047090e 0x202c540867f1a46 0x19fc2f38d25035e 0x6bc2a787b11502) (w 0x62e692880b0672 0x68427c82e701e1 0x349445580470fd6 0x3c6188818b115a)) (q (w 0x62e0d7880b0395 0x6bc4058b01159d 0x72e0c5854f057e 0x5640ae807b0991) (w 0x225c72088690396 0x30ec0238487035e 0x2aec452407b8c8a 0xafc0e281af00f6))) (q (q (w 0x71411885c90cc6 0x6bc15c829f057e 0x7662cb87b88397 0x49c05689cf185d) (w 0x7841a187330446 0x172415081c50c8a 0x6bc15f82b9053e 0x58c0168732815b)) (q (w 0x31442041dd985e 0x1ec30481dc83bf 0xa7c15085c9015a 0x72c15f81af0572) (w 0x714675807a815b 0x6bc05681cb057e 0x172414f82b880f7 0x2b403d81bd0cfa))))) (q (q (q (q (w 0x166c720407b857e 0x57461384c317ba 0x2b626181bd17ba 0x202c43a87371795) (w 0x2b66ac8e63015a 0x7160d7880b1af1 0x58c393802d0115 0xdb413b827f185e)) (q (w 0x202c691833b12ca 0x132403d830b0622 0x11b40238487015a 0x152c65d402d838a) (w 0x187c2bf809f081a 0x24432981e30b02 0x9fc12887271536 0x144c185836d04ee))) (q (q (w 0xcec6918d2508da 0x158405689650622 0xb6016859700f6 0x1584048cbc912c9) (w 0x1ec185802d0ede 0x7160e487fc805b 0x71403d830b0121 0x33744524091805a)) (q (w 0xb404888810122 0x2460788896805b 0x2fa445481df1129 0x3c617485610672) (w 0x1ec18880470122 0x7260d7802d015a 0x9dc4408cdd0121 0x714691833906f6)))) (q (q (q (w 0x1ec18881af0392 0x22a016c02d015a 0xbf46178163005e 0xdc423684bf07b2) (w 0xbe016867900f6 0xdc418880f11101 0xbc0168679008e 0x1ec056863f0122)) (q (w 0x321c6208e2e805f 0x32cc03d802d06e2 0x24433c802f0c12 0x1ec01680ad0c7e) (w 0x24433388a4805f 0x1ee03d802d015a 0xbc03d86631515 0x1d0a016cb61005a))) (q (q (w 0xbe226806d116a 0x158473187371149 0x22b40d0862280f7 0x6bc03b8abb0f62) (w 0x34444b87eb10d2 0x158401680f301f2 0x1ec1e288af05d2 0xba44ac80470746)) (q (w 0xb203bc3c5005a 0xb44ae858f12b2 0x2b64fc86f08123 0x2bc419c40f18746) (w 0x22540d781c597d2 0xb407e80d101e2 0xebc03d80910ac2 0x304a0e4c04705d2))))))) (q (q (q (q (q (q (w 0x393444d8abb02ae 0x55e03d8561005a 0x1ee43d78cf51b81 0x15846bc8a8d1576) (w 0x6bc39f8725075e 0xba401680d109f6 0x55c02380770122 0x71445441578392)) (q (w 0x15840e481af02ae 0x225405688a882af 0xebc0ab86790cc6 0xb407e80d105d2) (w 0x11c04883a300f6 0x3c41d78874815b 0x22b408488a482af 0xb407e80d102ae))) (q (q (w 0x11c03b80910ac2 0x1ec0568897015a 0x11e03c87b8805b 0x1de2ca89ff0059) (w 0x1e6331886118ad 0x1ee0168293122d 0x7c4524810b14bd 0x13ec06885970f72)) (q (w 0x1d3c3a386db1256 0x6bc03c851b1162 0x198c22c8561068e 0x1e6016829300ee) (w 0x15842c7828f1081 0x304441e407980f2 0x22c428d894500f6 0x2adc39c810b1196)))) (q (q (q (w 0xb407684ff152e 0x1ee03c807708b2 0x1e403d8c110fcd 0x1ee1828a9280f3) (w 0x2460168b271d39 0x1e40488e631135 0x1e344cb8c8c8123 0x3a744f2807912fe)) (q (w 0x1e60488459005a 0x1cca048c1f11405 0x12cc6128acb009a 0x198c44d404d8372) (w 0x49461240ad8cf6 0x24b46a441098966 0x22c16f80d119ea 0xe9c5f3804d1596))) (q (q (w 0x225427881af0256 0xfe42598597153e 0x163c03b83c500f2 0xfe44898778809b) (w 0xe9a026c04d0746 0x118c259812b05be 0xfa45398c6080ef 0x1341f44079809a)) (q (w 0x318a03bc0770117 0x4964b988d5066e 0x28bc3d788b70fd1 0x22c25f8079005a) (w 0x163c03b83f90a46 0x5040268b1080ef 0x304c646858f00ee 0x2382026c08b097e))))) (q (q (q (q (w 0x141c00740779496 0x150444940798a1e 0x99c372408b8a8e 0x362c1b08365064e) (w 0x2cbc3d3415796ca 0x32246ac8d008373 0xd4c14e87cd0cc2 0x2abc5348c4a838b)) (q (w 0x7143e341c9853a 0x22ca0dccb2f0372 0x35640e441c586a6 0x4e4099801506b2) (w 0x7143f383531a96 0x6e60dc81a90336 0x563af81a30029 0x7163d38a6d0f8d))) (q (q (w 0xb520e5c19f0f61 0x776094829d0096 0x22ac0efc45914e9 0x25644568235111e) (w 0x317c06880fd0fd6 0x334c02181dd02b2 0x4a40dc8197015e 0xf9c13287a08087)) (q (w 0x3cc1ef873307c6 0x2bb20eec56101f2 0x273451181cd069e 0x774486420b853a) (w 0x1f9a021c1290086 0x1f453187ad033e 0x10c0cb80f902b2 0x4a448641dd8252)))) (q (q (q (w 0x22240ef8c60843f 0x30a433a887d176e 0x34407e80f3002a 0x1f9c0cf87ad043e) (w 0x77402181b91136 0x1f841d780f083bf 0x1fac25984c70fca 0x298c3f780151852)) (q (w 0x34407e80f309ae 0x68c0ee80430372 0x5609481df121a 0x19dc3e5819b0fd1) (w 0x238c4868b191532 0x10e00a8139038a 0x4f449f85971565 0x165c10040f18ac2))) (q (q (w 0x4e614e82d515f2 0x1de41f480d11525 0x1f14053840b106e 0x29e14e8aaf05ce) (w 0x2f544a48a1b0391 0xac05b41dd853a 0x6240c18185012e 0x724534834f1286)) (q (w 0x2abc05381dd0f86 0x3c409c81330eaa 0x1f443d9819f0f3a 0x65c1ac829d0ac2) (w 0x238c02181c50372 0x113c3f440a7802a 0x93c04b802b017e 0x724534834f1286)))))) (q (q (q (q (q (w 0x1f4c1ac829d155e 0xb5457c82008057 0x25243f140b7853a 0x2dc0158e3a81e3) (w 0x4e2015c0f10b2e 0x66c3cf802b027a 0x71402188e3014e 0x25d200ac015032e)) (q (w 0x151465d402b8ce2 0x199465b40438a7e 0x2de390877c814f 0x3c6399858f10d1) (w 0x20aa09cc59d0f71 0x151c65241838256 0x62654283a2830b 0x22a0dcc41d170d))) (q (q (w 0x130c5d8408b8a6e 0x77669a83a28393 0x5c20efc6230745 0x34f41d14171836a) (w 0x8c632f8aa4843f 0x283a127c39911b9 0x14841d542518b42 0x9d64d583a284cb)) (q (w 0x82122c2490489 0x2b7c4ac402181d2 0x9de61f83a28493 0x283a13fc60f13dd) (w 0x116474d422d845a 0xe8c30786290f1a 0x9ee13d87b8851f 0x1ee213ec27d0f71)))) (q (q (q (w 0x9cc3dc41db83b6 0xa1e14387b884e7 0x1ee2144c2890f71 0x2243dc4085810a) (w 0x20604087b88113 0x1ee203fc07f0f71 0x7e43dc407580ea 0x7ee0fd87b883f3)) (q (w 0x7fa10ac2150f71 0x80c10041ff8406 0x79610181e48403 0xa32047c203011d) (w 0x80c2cf428d8406 0x236101808c856f 0xa52101c1a907dd 0x15245d0429585f2))) (q (q (w 0xb1e1a082c685bf 0x23d2185c29d159d 0x2952189c79505fe 0x1eac5e1433785f2) (w 0x12841cc84630a6a 0xd0e143837a8677 0x25c13e807f017d 0x9f60fd80f080ff)) (q (w 0x1a4a1b4c28913a9 0x1a1a1b5c85b0c92 0x1afc0b384d30796 0x606380410002) (w 0x85c2aa84330129 0xfdc4108001177a 0x1bd44bf8c6b13ca 0x1a2434688c70d52))))) (q (q (q (q (w 0x1ad40a88041023e 0x31c0738bfd0ed6 0x5f448888c68003 0x5440208001023e) (w 0x31c073876b0d6a 0xaac2fb84748003 0x6600e801f0032 0x1b1449e877b134d)) (q (w 0x54400c800102f2 0x6073876b0d6a 0x110a00cca4b12b5 0x12ac590401d8a66) (w 0x10623188a2803f 0x80204ac4b70689 0x2c1c0c98ae7014a 0x2a045d585631c6e))) (q (q (w 0x203c421880b053a 0x12d443a84b90f9a 0xada063c1bf096e 0x12dc25a80950b6e) (w 0xce019809e82f3 0x160c3008031013d 0x2f642c340318066 0x28442e585771afa)) (q (w 0x8ec2f587eb0b06 0x103401882810472 0x1ec445284450cfa 0x2544078843075e) (w 0x12d443a84b90f9a 0x14241cf8041111e 0x802018c179096e 0xde415482d91646)))) (q (q (q (w 0x19f4145826915fe 0x160c15b86030c02 0x1a425b84b50972 0x7940634033837e) (w 0x103404d8e210066 0x5e401884470d32 0x202c04a880f1086 0x14241cf8041111e)) (q (w 0x12d443a84b90f9a 0x10140084031896e 0xbfc0be83d109da 0x241c46587630e4a) (w 0x1ad435986b91156 0x34415a81510056 0x219c450854f07d6 0x42019c06f075e))) (q (q (w 0x22c41e884ed0826 0x241c465872502fa 0x54435a86b30d72 0x79c0814095875e) (w 0x1b6c0a7820d0216 0x1c741cb87290d7a 0x25406e80d30d2e 0xe2c455803f05fe)) (q (w 0x120c600845708ce 0xa7415b80331a3e 0x153c1f581cd03ca 0x219c40588a108da) (w 0x1bc0188851075e 0x12e43e6880f1086 0x10444784b510ea 0xce25b8509073e))))))))) (q (q (q (q (q (q (q (q (w 0x34c41e884150021 0x2543b1872508be 0x54417f86b30d72 0x180460080d11156) (w 0x160c59882b70aee 0x26c47187eb0066 0xfac34c840d0126 0x219c450846d0a9e)) (q (w 0xe7c020888f075e 0x1bc01888510a12 0x12e43e684b510ea 0xce22380b5096e) (w 0x8440f980270e2d 0x1d244de8cbd14f6 0x1c8c3be806f075e 0xcc2db88a4812b))) (q (q (w 0x27dc4554033896e 0x22941fe82e70056 0x1ec413680950e1e 0x1f34433846d0066) (w 0xe7c020888f0972 0x214425a88750a12 0x22942bc84b70062 0x2046a24031896e)) (q (w 0x7ec09f82d68067 0x310c64b8c168083 0x484078409f88c6 0x192c30540b5824e) (w 0x306424d8d9f05ae 0x802063cc970262 0x7641a8864b1a8e 0x4c430582d505a6)))) (q (q (q (w 0x2f5c214864c8207 0x3c2090c5490256 0x49e302846711ae 0xb420bcc4630849) (w 0x2d2a0f2ca690402 0x1a8c3b1878f1316 0x17d450b42118dda 0x1d8c6f98b4b0b96)) (q (w 0xb9210bc1f1119e 0x308c6214239874a 0xaae6328afe84d3 0xe9a15ac047123d) (w 0x3e453342e5930a 0x28340938ac886db 0x15c415d412781fa 0x2aac62e80f08717))) (q (q (w 0x9a62318268874f 0x8021c5c2a10715 0x4dc5d682d304a6 0x1fc40934137854a) (w 0xb5c0fc8222824f 0x94e40a834b0546 0x24a449382a504f9 0x4b409180f084fb)) (q (w 0xd2e2b889cc825b 0x5621d5cea1112d 0xbc442e43cb810a 0xf66143896487a3) (w 0x99c5cc8c4d1b55 0x1d603a8bde87bf 0xcb619685cf1651 0x44c1db89df0d5d))))) (q (q (q (q (w 0xf8620d8962876f 0x11ca1f3cabd093d 0xf841f343ef9256 0xfde692863687cf) (w 0x24007801301e1 0x3e28685050013 0x17aa009c533108d 0xa362ed85bd051a)) (q (w 0x212403080691075 0x14d46518cca87fb 0x54c53780f08817 0x1ddc2318ca3110a) (w 0x17aa0a9c4a1083e 0x32fa206c4450b7e 0x2c8c2ed44158972 0x221bcc3790bd6))) (q (q (w 0x2bac2b7843d0a06 0x105625c81bd082a 0x12342958ac70011 0x107625081b70837) (w 0x106a20fc3ad1695 0xac4413441b8942 0x109645885f708be 0x10a6295853b0011)) (q (w 0x10ce023808101e1 0x48e09180f31219 0x125a1e5c0d10795 0x194432985fd1962) (w 0x6a400a87ba8887 0x117e2dd800888af 0x19940bb880d0011 0xc8c5ba82c288cf)))) (q (q (q (w 0x11ce5a3889888d3 0x11d61a385490885 0x24ac46a8a1d06f9 0x1c246b8437d89e2) (w 0xb3a1a8c21b06a2 0xb5c1698655182a 0x85a167c5ff06a2 0x126424e85fd0752)) (q (w 0x80224bca4d0216 0x1b2469f449b84aa 0x6e00d839b028a 0x3482027c04f0935) (w 0x19645b741458682 0x126e09d8d408737 0x287c317802507e9 0x9627888d506fa))) (q (q (w 0x22121c2930485 0x19940bb86510c3e 0xbc45ad41778a6a 0x81617c820487eb) (w 0x10960378b850849 0x259c07e86330075 0x1ac137403b894e 0x9be283800880d7)) (q (w 0x12c64768a2d17de 0x12d62138d290781 0xb3e2b082cf05a5 0x5fc1e08cab0329) (w 0x3ec537417f884e 0x8740bf8d048983 0x110c6f8861f1752 0x199c1a086530ba6)))))) (q (q (q (q (q (w 0xd44100417f8ac2 0x2f0449385ff00ae 0x3c202bc13d1a0a 0x25ac07844c381f6) (w 0x3f464d44c799f2 0x221a264c463094e 0xcfc02044d39c3a 0xdcc0fc8b1e8083)) (q (w 0x135e2b0833f1b32 0x10d42a8815707b5 0x152411e45038a3e 0x1a8c17a45058ac2) (w 0x173466342f58e26 0x18ea283c5250862 0x2e2c5b6450d8bfe 0x14463b0876d0f36))) (q (q (w 0x15845f788ed13b9 0x8f42e080428a27 0x137c388454191fe 0x1c322a3c1a31a12) (w 0x14fc22f45518042 0x158451688ff047a 0x4042e3831888bf 0x8f448a86570086)) (q (w 0xd1211ec56111fe 0x117c11e431983b2 0xaa42518268847b 0x2a0c3cb426995fe) (w 0x1384251c56108bf 0xee22b1c3b90a7f 0xa8c16945778946 0x15ee2b0834f0446)))) (q (q (q (w 0x15e2b0854900ad 0x189427c85770fd5 0x144438c457789c2 0x1af42898711115a) (w 0x1bc0a888a50d76 0x6a443388a110ea 0x139c17b80df0fee 0xc6427087eb09ee)) (q (w 0x220a273c5771156 0x139e27384f79cae 0x28f460c88251085 0x118c4528513115a) (w 0x22ac3f582f70346 0x220c2318d4f08fa 0x15dc18c84e1090e 0x139e72b84e70f9a))) (q (q (w 0x15de273853f1101 0x4c40818605018d 0x15da063c4b30b2a 0x31941344103852e) (w 0x9a623184a5177e 0x40e081858f09cd 0xa5e33b8c7512a1 0xd82005c00b026d)) (q (w 0x111c0044137850a 0x9a41f44285887e 0x176c5c0840c887f 0x35bc146861d0446) (w 0x16ec222802b1802 0x19b411e801f0012 0x1de211ec5611a6e 0x1036750828d9aba))))) (q (q (q (q (w 0x10fc20684ff1d39 0x21f2206c10309c2 0x15aa21fc56108be 0xa5c00484450a6e) (w 0x111e259801f0cee 0x111c2b085311101 0x38642ba443f887e 0x243bc844509fe)) (q (w 0x7c33b8297047a 0x3a84259835909c2 0x1bdc19582ca803f 0x1de427f87e8847b) (w 0x76400f8ea1180a 0x40c270840d087e 0xa5e5748842803f 0x220a165c8570815))) (q (q (w 0x225c27f8023052e 0x7c3f588a10206 0x19c44b983ee881b 0x13fc55a88ab0d6a) (w 0x225c25084a91106 0x1f3406f88e30206 0x221f7c01f0fd6 0x19c44c480370026)) (q (w 0x7c471840c8027 0x103416588ac881b 0x13fc44184630732 0x1fac1f780131156) (w 0x7c08188970a6e 0x11fa165c57909c2 0xb2c45242ab8556 0x14dc00942cb803e)))) (q (q (q (w 0x103645283ef895a 0x7c44b82cb09c2 0x14dc44b443f8206 0x1ec2223c01f0206) (w 0x65c0cf856d089e 0x111c3ef88430046 0xb2c25688a109c2 0x13fc4418103112e)) (q (w 0x7c3f5843f1156 0x210c0cb8022888f 0x1a0429b87df0ade 0x22ac27f8883088e) (w 0xd64270863f087e 0xb2c25687eb1142 0x10fe081801f112e 0x112c22288290011))) (q (q (w 0x196a053c0a710ae 0x296c06744478ac2 0x22ac27f88830eee 0x12b421f88ad088e) (w 0x7c44b87eb0596 0x212200fc4e10206 0x1bca081c84d147e 0xee443e42cb83e2)) (q (w 0xee470d8778887f 0xcf421143b9887e 0x163c29f84008847 0x170c2118222887f) (w 0x18e431e85ff0c3a 0x131a211c5610cde 0x15f42bf81fd007a 0x307416b808f047e))))))) (q (q (q (q (q (q (w 0x12bc59c813d11b2 0x2c7c19e866f1842 0x23e08285610846 0x222c0a880b11351) (w 0x2404582230672 0x18742e085c30d76 0x18e431e87010c36 0x231c4ab82e71232)) (q (w 0x1654438806f0596 0x19bc047883d03e2 0x21f46ba885f1122 0x10fc0ec85610f8e) (w 0x7c270853f0206 0x13c4440408b8b1e 0xc0c677408f914e 0x22c29f83b88163))) (q (q (w 0x134c2b085408117 0x13842c7826909c2 0x2bd41008ad68207 0x37c4329813f0bfe) (w 0x4161a08663059e 0xb5c2ff8c470c9d 0x124c305413f85a6 0xd040828545027e)) (q (w 0x40c2b141058cc6 0x386c43e41038116 0x226c282877904d2 0x22e270808b0206) (w 0x28f45ae83e1093d 0x191c30d83a511ca 0x118c2da87f911be 0x1ad44b988a50ac2)))) (q (q (q (w 0x1fdc43a806f02a2 0x13843f580df033a 0x1f3400f8851112e 0x22c00f8e8d0116) (w 0x225c27b808b068a 0x24746d641038116 0x40c57e41fd8862 0x210a045c08b112e)) (q (w 0x29aa034c06100d2 0xaa424e8d6d121e 0x153c270847f0556 0x220c250839908c6) (w 0x1a445587eb09fe 0x40e045801f10a2 0x8fe296853313a5 0x22ac27f888309c2))) (q (q (w 0x40c00f885100d2 0xf4a081c08b0fd6 0x12ac3c042a98726 0x22c08184e10cf6) (w 0x2122155c08b0a6e 0x138413487db09fe 0xce62b08530859f 0x7c15582cf0519)) (q (w 0x325a045c08b0206 0x11f44728103819e 0x13cc4418d4f18ca 0x237c2fe861b0fd6) (w 0x292c0a084e1090e 0x7c04588ab114a 0xaae44b8a05112e 0x8fc2b7867d1149))))) (q (q (q (q (w 0x220c0de84ad09c2 0x22c00388ab09fe 0x1fac155801f10a2 0x13cc25188488557) (w 0x7c42684e10fb6 0xb3e04582ab009a 0x138427f83391091 0x1343ed804d051a)) (q (w 0x7c04582ab059e 0x9ec139857a803f 0x117422d896e8117 0xe4c0328ad4851b) (w 0x1b7463e817c80cb 0x14943638435086e 0x2fdc3c789c50a3e 0x5f618289970c1e))) (q (q (w 0x5f4456854902fd 0x219c450801f10ea 0x88c00b82250272 0xa9415181f901e2) (w 0xcfc59c82d70c0a 0x5e2b0813d0082 0x1cea09cc99518c5 0x21d43d88a53086e)) (q (w 0xbc418186de82fb 0x2004289417f963a 0x2d543a942ab945a 0x1d846b58cc90aae) (w 0x1aec35e89730e22 0xb3e17b81a90d6a 0x22ac2ab851b0961 0x1ad435e89050ec2)))) (q (q (q (w 0x1572178c561003e 0x1c443b0855707e2 0x1ad435d86bd11aa 0x435a8c6c8607) (w 0x60ce80e70ed6 0xb3c42881b301a9 0xbc448288ad1156 0x5f403781510d6a)) (q (w 0x219c450801f10ea 0x225c0ce88a5068a 0x1fdc2b087cd01be 0x2824128417d8fd6) (w 0x23543b080b10c4e 0x149435a86bd12e6 0x1bc3a081510a3e 0x1b9c10740b18c1e))) (q (q (w 0x1bfc46a86d707ea 0x7c45268d0f0df6 0xb3e30782930ece 0x17cc22e83c71b61) (w 0x37b423882ef0aba 0x24ac3b587630ec2 0x1ad435986bd12e6 0x21d455a8b9f00ca)) (q (w 0x67407388671142 0x1f3444b801f0b22 0x22940be8883068a 0xfb4292825082fb) (w 0x189c49d855d167e 0x24ac46a876108ee 0xbc630786b50d7a 0xa5a0bec17d0fd5)))))) (q (q (q (q (q (w 0x7c456860f0272 0x22ac18287cd01be 0xcea19cc17d00d2 0x118c3f583391946) (w 0x51a19cc17d0942 0x1faa0a3c30501be 0x5f403488ab0d42 0xaa219cc3391106)) (q (w 0x2142154c39313a2 0x13c16c43398672 0x13e2138d050c0a 0x27ea111c5610445) (w 0x158455f42d98ac2 0xcf62b08b148677 0x26ea1ccc561163d 0x158459543b98ac2))) (q (q (w 0xfc62b0886487a7 0x2ed21f1c56107c5 0x15845d443f58ac2 0x10fe2b08bc88847) (w 0x3152223c56118a5 0x15845e7444b8ac2 0xd3e2b0834e88b7 0x3ba22fc56111b1)) (q (w 0x15842ea40ef8ac2 0x124e2b08ac088ff 0x36a254c5611391 0x158458740db8ac2) (w 0xb8e2b082e2895f 0x26e2064c5610191 0x15841a644b18ac2 0x131e2b08bee869b)))) (q (q (q (w 0x2d62269c5610ff1 0x158455544e78ac2 0x14162b08b8089ef 0x2162289c5611681) (w 0x158439b452d8ac2 0x3562b080d48a63 0x1d4229fc5611551 0x158404345418ac2)) (q (w 0x82e2b0820a810f 0xe9a163c561058d 0x158412943a78ac2 0xd462b0835084a7) (w 0x36d22a2c5611059 0x10720dfc67d037e 0x8c14b441d8cfa 0x1fac471817d1142))) (q (q (w 0x1dac35a42978672 0x22922b0c883156a 0x128428585370026 0x39f40bb401382fa) (w 0x29c0858509028e 0xa5c45288ad0eee 0x158425080131156 0x1fac47180df05ee)) (q (w 0x1bc19c817d003e 0x1fdc3e68875068a 0x6bc04584d68027 0x30e2045c0130262) (w 0x118c64b8ccd1aae 0x5de51e847c814f 0x10ca0bec04f0325 0x23c4009429781ea))))) (q (q (q (q (w 0x2ff42ae4339915a 0x6c4679817c8867 0x12b46b18131108a 0x11f629b8cfb084e) (w 0x121c0a08d4f14a1 0x26745a680130256 0x5044418d4f08c6 0x303226bc4870026)) (q (w 0x30240ad8ba70a2a 0x318c06884c11936 0x1e3c351812b035e 0x135c4558305132e) (w 0x121c44184631a9e 0x21443f580130282 0x2082260c843112e 0x17cc38a858b075a))) (q (q (w 0x11dc4f28393071e 0x1bec3b286f512fe 0x3b4149876b190a 0x176c12d837489af) (w 0x35941ee83ff0bd6 0x292c26985b50032 0x96c18288aa84b7 0xd140f884d705ce)) (q (w 0x7c31f84c108da 0x21d445287eb1142 0x96e421889710a2 0xf6400943398672) (w 0xdd642888a50cce 0xb9c18285e51155 0x220c1ba81f109ae 0x7c12d88ad0672)))) (q (q (q (w 0x21d445287eb1142 0x15a212dc843112e 0x5042438d4f05ca 0x1ec42f3807e85cb) (w 0xdec0d080f1063e 0x22ac020801706e6 0x3b445282870116 0xa9419f81af0fd6)) (q (w 0x5e0098b390546 0x1ec4100823b1625 0xdcc45b8b23063e 0x10fc455851b115a) (w 0x5c254817d00ae 0x2ce426e8d990546 0xb9444181af067e 0x4c09888a50fd6))) (q (q (w 0x5e428889704b6 0x4ac6b08ccd0a2d 0x6f400384ad0a6e 0x5c0de867d0836) (w 0x1e452801310a2 0x47200bc1a31611 0x10614980d901d2 0x1c2c0fb88cf002e)) (q (w 0x22b41958d091342 0x50443384870556 0xa4c17b88a50026 0x22b200bc7eb0346) (w 0x2284011805791e2 0x22aa045c1a30026 0x5e3f5808b002e 0x220c1a281f109ad)))))))) (q (q (q (q (q (q (q (w 0x21d4450801f002e 0x5e00387eb05ee 0x22e009850b0819 0x1c0c35180411009) (w 0x279c4cd878f03ee 0x10614982f70656 0xfbc74881b1158d 0x36625688a50ce2)) (q (w 0x22b433281530815 0x118c04588ab0082 0x504433801f090e 0x12b400388a50fd6) (w 0x1060098017112e 0x22b44678535092d 0x220c37b823d0dda 0x225c25683450082))) (q (q (w 0x1c3f58013002e 0x118c03c8176802f 0x121c00981411a9e 0x2e340d687888083) (w 0x10dc66683230f62 0x68c43a85591836 0x14465480070fd6 0x104455851b1886)) (q (w 0x121c0a08d4f192e 0x15a43ef813108c6 0x15c00b88430026 0x140a020c8970026) (w 0x10cc2ab8b330e1a 0x68c17b8bfd0ed6 0x22b42bc805181da 0x21d444188671142)))) (q (q (q (w 0x229400b88430736 0x1040038897003e 0x1a8445540078fd6 0x104441800700af) (w 0x4c06c80078fd6 0x1e57480068027 0x1c441801300ad 0x1fdc3f580171086)) (q (w 0x112a009c1d9000f 0x5e19f8b390546 0x83a020c13d02f9 0x1b5c02bc1ed048a) (w 0x1ae44af876311e6 0xc04292851f0d66 0x1d040a8838f05de 0x1bc0ce8b9f0002))) (q (q (w 0x218c44e88730fd2 0x29042814001890e 0x1e63a081510862 0x155422e83b31b25) (w 0x1c943b0847116fe 0x1ad435c86bd1256 0x1bc5688151071e 0x17cc5d1408b8552)) (q (w 0x24ac3b1847116a6 0xf1c35a86b30862 0x1bc56881510116 0x1f2c6bb80008117) (w 0x11da000c4a51102 0x29f423840d9953a 0x1ad4359892b0ec6 0x4765688151078e))))) (q (q (q (q (w 0x1c94238828d16fd 0x36435a86b91256 0x444a40d980de 0x7c00988a90956) (w 0x47406c4001800e 0x10c4d885cb072a 0x1ad43b582e7080e 0x39c037865702a2)) (q (w 0x54e4408a27023b 0x5de2528b470f96 0x2d2a0bec4a51101 0x227442080d9078e) (w 0x24ac3b184710be6 0x54456886b50d66 0x198c1f841f780de 0x194c21585aa847b))) (q (q (w 0x9162a4834718e6 0x39c0fb81970479 0x35420bec10502fa 0x5dc243817d0f9e) (w 0x21cc25281770876 0x37e42d387ac82ef 0x42c23982450366 0x20f414981f10592)) (q (w 0x2b631f80ad020a 0x226208ec1c50239 0x2b4678811d1172 0x21c443e806f1aea) (w 0x400981770f8e 0x7c24384a50956 0x4f404f4001800e 0x195c0bc409f867e)))) (q (q (q (w 0x54e5a3815282ef 0x213c0d480790e59 0x2274431806f1842 0x1e652388a908c6) (w 0x1e40bcc82902ed 0x218c5ca808a80f3 0x22a20bec0e7113a 0x1e4440817d02a6)) (q (w 0x54e331847480f3 0x343c16782b102fd 0x1bc14982cb18c6 0x27c420417d8c1e) (w 0x218c05881a702fa 0x284523884f113a 0x27e236889d10c6 0x213c08284971081))) (q (q (w 0x1acc181851b119e 0x218c03781510e82 0x6a40a9884e8143 0x2c405088a68163) (w 0xf3c5148b568143 0x232462883a90216 0x344240838d11ca 0x22a441480b10142)) (q (w 0x118c453806f013e 0xb9c00b8840813f 0x69c34787af02fa 0x39c05088a90116) (w 0x27c21d8d331102 0x1e4431889d114e 0x1c00f80130f96 0x396200bc8730002)))))) (q (q (q (q (q (w 0xcac09c81250286 0xbe4149860f066e 0x14542a4882e80f3 0x213a045c00704d2) (w 0x8fc064409f9172 0x2b14050c7f50a16 0x37e2058c463112a 0x93c0858197028e)) (q (w 0x22082c67b1932 0x496299823f0a12 0x213a082c007020a 0x7c08288a900f2) (w 0x210203cc06f08c6 0x22544a8807915d2 0x5c00080b10ef2 0x1e63e58013000e))) (q (q (w 0x400b8bfb1129 0x2a7c04f40b1800e 0x225405887791102 0x1e40038017003e) (w 0x213203cc8730f96 0x21f46ba811d015a 0x1f1c037882902ee 0x4c03c808b013f)) (q (w 0x1c00b801f0002 0x2b445c884c8117 0x1de4045887d1aea 0x7c3e3806f013e) (w 0x4c00b8001000e 0x1e4689887100f2 0x325a000c007002e 0x12d200bc3e3025e)))) (q (q (q (w 0x1e60d6849d0706 0x22e66e80a70d09 0x2064561848d00e5 0xbe41028d26813f) (w 0x6c404f40a78656 0x2544259866d013f 0x2c617b8d08815b 0x267c467870b0fd2)) (q (w 0x134427829303e2 0x323c02887e8820b 0x146026884f113a 0x4c4028808b07d1) (w 0x12cc44a81051082 0x1de2028c04d1152 0x13442780ad014e 0x44548013003e))) (q (q (w 0x11f4420408b800e 0x400f80510116 0x482028c013000e 0x22e25986190cae) (w 0x23c444084d70fd1 0x229c17c889d03e2 0x13442788950116 0x27a045c0c71082)) (q (w 0x144414808b0cc2 0x1c00084b3003e 0x1a000c8730026 0x1c2c780010b2a) (w 0x1e1c98ad08003 0x1ec452981990291 0x7e4118c768027 0x1faa028c03116cd))))) (q (q (q (q (w 0x3682045c4591322 0x223a053c6b30bee 0x1e82056c00107ae 0x148c456865d11da) (w 0x1dc06f819d015a 0x223c03488970fd6 0x214445287cd0002 0x183c51987cc80ef)) (q (w 0x223c1d780771156 0xde2056c8750002 0xc8c270844f02e2 0xc8409c85af14a6) (w 0x37c18288f90f52 0x22ac456860f0fd6 0x203c14382930cfa 0x444788750f9a))) (q (q (w 0x29c3d44105914a 0x21d44478a530026 0x6fa009c0df0002 0x1f3445280130516) (w 0x243c08288430fd6 0x22ac42880ad112e 0x444783af00ee 0x206a053c8ad10ea)) (q (w 0x26d40ce8897196a 0x223c06f83050026 0x1fac3e68001114a 0x1e12009c8a50cba) (w 0x172c306862b14fe 0x124428d86530ca2 0x67427c83050cce 0x21d4000888f075e)))) (q (q (q (w 0x2b63e688a5068e 0x197465a8445102d 0x225c05687ea820b 0x210c51087a1020a) (w 0x29c333865d0026 0x223c1d780771156 0x443a8851114a 0x19f414389ec8027)) (q (w 0x243c20b8485118e 0x92c38086f5112e 0x228443388431926 0x1f340738851114a) (w 0x1de000888f0746 0x1f3407384f1156d 0x29e000888f0746 0x232c23887d7117d))) (q (q (w 0x222c35a86b31256 0x225c487867d0686 0x116403b833f014e 0x223c009888301ce) (w 0x443a8851114a 0x200432340138f9a 0x1df45d7838d0926 0x25cc39285b50f62)) (q (w 0x1ad435c842f086e 0x37c0ce8151103a 0xcfc4528a4b0fd6 0x214400981151086) (w 0x1bc000888f075e 0x1de43a83450f9a 0x232c39283350849 0x1acc35c868d12e6))))))) (q (q (q (q (q (w 0x5440e984350d6a 0xc140ce8833103a 0x219c3f5806f075e 0x1f34000888f1142) (w 0x22ac3e688fd10ea 0x43c089834500ee 0x444787cd0026 0x73c3b1879080ef)) (q (w 0x20cc35985f503a6 0x1bc0cc8d7d0b4e 0x208a053c30501be 0x32d450c896d0062) (w 0x1fac05387b10e96 0x19f43e688a110ce 0xebc03488ab114a 0xd0c43a8001111e))) (q (q (w 0x1dc44b890f0cfa 0x210c19f810b114a 0x223c3e68013022a 0x23da018c8510002) (w 0x22c428d86510bfe 0x1ce445688cb0cce 0x229427881dd0de2 0x39c08a884310a2)) (q (w 0xebc1d184590f9a 0x162a03bc001111e 0x17d43b286a309aa 0x6244c8876b0e86) (w 0x1164073830509fe 0xd0c3f580ad8746 0x1dc44b890f0cfa 0x22944508867075e)))) (q (q (q (w 0x210c19f811310ea 0x223c3e68013022a 0x4018888310a2 0x23ec45840138fee) (w 0x1ad435989731196 0xbd46de88c08063 0x23bc35587610eae 0x148c018815108aa)) (q (w 0x43c08980df0352 0x23b42104077859a 0x1dc45680e78cb2 0x22944508867046a) (w 0x4c16681151086 0x444787cd10ea 0x28d45048334820b 0x24140a8875911de))) (q (q (w 0x43c08288ab052a 0x228443380df059a 0x6a40008875111e 0x225c3f587cd0026) (w 0x1a4c0b38020820b 0x36f429383270d82 0x1c446a58d6b115a 0x1ad435d884312e6)) (q (w 0x2e9408a8113021e 0xbdc06f82cd1afa 0x223c43a88a110ce 0x230c3d881a514a6) (w 0x411a850b0a36 0x4c3e688a5020a 0x122a010c8ab0fd6 0x1acc4b988cb11f6))))) (q (q (q (q (w 0x32c411411d8d6a 0xa2446181550bb6 0x16c0da844f02e2 0x4746be81510f62) (w 0xb3408a88431a96 0x4c3f588e301be 0x19c411a850b0f9a 0x22ac1d788a5020a)) (q (w 0x8443a8001111e 0x37c08e81508197 0x444787eb11c6 0x32c03787cd0026) (w 0x21d444783af0042 0x281a010c7cd0002 0x14a44f3827f1ad6 0x23cc46a82f90a4e))) (q (q (w 0xf4435d87110d66 0x32e35a897301be 0x25cc4658b35055d 0x4760a686b50d66) (w 0x238c06f80cb02a1 0x223c45088670fd6 0x1bc01080010026 0x32e3e68875068a)) (q (w 0x1c942dc8d031661 0x210c35c84e70d4e 0x29144da8151039a 0x223c3f588e301be) (w 0x4c01082f90002 0x21d41a2806f0a36 0x32c45686650f9a 0x542010c105114a)))) (w 0x1fac47180df0062 0x1f340008875111e 0x9c0210026 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(3,227806659595545545146309345285),(4,14631420108),(5,118209782112297),(6,14647106643980540108804),(7,139103322218702),(8,446468079618549590747215435838866485428240),(9,1117002668951642120),(10,100609676443681),(11,65289927305011402011459716),(12,1139543211641372736),(13,6003756667390728781437967131664405),(14,1117016417613045964),(15,74961702841850857367634065),(17,314474552821352054828417941533),(18,126035128817739416782471212),(20,62871669742819887916654734),(21,1139543211977056444),(22,12953264180),(23,1764780107389041121596679657783313),(25,8301994206003068969000),(26,524949448179206132652487876744),(27,9445872500154771898583),(28,954875284611965077),(29,9482765982804229693492),(32,67103315989388005664358441),(33,1148549861341847756),(34,16979255381),(35,84121834545192),(36,104465886683271),(38,16711688345),(39,549710364585066542401754095657),(40,123709353992340),(42,896320791733747847),(43,115465624975089174067879944),(44,7305658333200229924999),(46,3468379721567112994823),(47,1012719580079089380500709834777),(48,139103321989175),(49,18135842833758628912242693),(50,3579051196402100281349),(52,139104865755329),(53,1480779323962796200058800211902473),(56,8191210156572640805006),(57,981899631423717575),(58,6493974569610130808872),(59,21103644608690191010875175080252645401),(60,549710667369968808115100106897),(61,38388006850642804067246100),(63,7674624745369370665000),(64,84121834528808),(65,968374536943902772),(66,84122371432488),(67,1153061708514320556),(68,110511187370024),(69,9150148058347819409458),(70,7379382251952721133609),(71,1135039061720571997),(72,24181209932209558795919368),(74,1042371810314248613092720451609),(79,77379554472072916932034713),(80,9335174021313736646805),(83,20771337550317701963904630923192377361),(86,17614035724256618326869160754831106054),(87,123708950913159),(88,96718751479049957876867101),(89,28412966809694823700963348),(90,10268893316),(91,15348082922630666330137),(93,633901773380059437864664465460),(97,131951596576789),(98,4685909891720541708343),(99,1148554808607039641),(100,9187478466036428349572),(102,1531277205459083332),(103,1117010915356762244),(106,139104395731104),(108,5699619569722878047704562983444500),(109,9445872508950931685428),(112,3210116310531607601177),(113,22064925534482468568244244),(115,9408979024653212885175),(119,1148557009912315956),(120,9798992004),(121,84122639949876),(123,117107988783156),(124,84122639835188),(126,117108257234996),(127,117107988668468),(128,633902378470248619525006671925),(129,74961370777936233856442500),(131,37782510923150869070585881),(132,1121514518138265747),(142,215423631945712128185654738952),(143,25994340335139282386731012),(145,100615582801972),(146,1013432526336352469),(147,972894629782560820),(150,100615582834820),(154,968379483135443008),(155,38387896201692564689485856),(157,14352044306644888641580),(159,77380661375791032071282838),(162,77380661164109204261380241),(171,1012731670886960647221872500768),(185,7708078258839841491549495354630173),(188,631425893781194096873465094344),(193,1148536116573946009),(194,118761685901447),(196,1531271707766267929),(197,139104865493145),(220,136354408931537),(225,421971238626495623837783361260723659489286),(227,12618689956786087903254),(228,1148550411231764633),(229,1116971876787429405),(232,309514328670750137589407219717),(234,262462935697606831461552660484),(235,1315079681447600132),(236,2039848),(237,95118829854760),(239,4685909891720541372436),(240,11611185204),(241,11074052148),(242,623979815249787189706007560233),(244,2150098843603716459575852614696964),(245,4612122911576070422557),(247,3062407236757427003399),(250,1612459094592331823),(251,4868228942859130906581720165982228),(252,100617059360808),(253,100616522227752),(254,38387896215219307631157280),(255,100067236438057),(256,95668719894569),(257,8052730660229118212312928069328921),(259,200118431744061),(261,89467262835434848080175112),(264,93394131665618183785996329),(265,65288746569257355052261526),(266,792724804889280552),(267,124830999840710011491115049),(268,38085074311363111413989420),(271,1878068120661958733),(273,12483674284),(276,10367633169960086642720),(278,32947139699609123953328177),(279,1736788),(280,869295345074798742),(282,139104865665236),(283,1116972981668618280),(284,968391028141760564),(289,11363757329598632009769),(292,102767844941436704780861492),(296,4021795574921199894572),(297,1148518521837371432),(300,136905372737752),(302,16108085391),(303,1153053458954616848),(306,3579060206902842753032),(311,1139532216055480524),(313,106114751782952),(314,38386604889082705694171191),(315,29319919505400516607180838),(317,106114751766568),(318,1148518520360828968),(322,123709689569425),(323,132504104607784),(324,132503030603816),(327,4685909891720541544477),(331,959350843269783592),(334,12282388532),(335,12550823988),(336,12013690932),(339,26297272851910874118692884),(340,27808430157957105683955717),(342,589386673542727774707744133008072867201028),(345,8117540287063529193620),(346,65287639638490698140352552),(347,136355549610025),(348,103366039601204),(349,97867541938228),(350,846774597487591476),(351,103365100077108),(353,15237506048676554334263),(355,9445881516148374601911),(358,26296830094016060927975446),(364,140204578291884),(365,1396149423549374502),(366,4686022494354267365417),(367,1148536116775272598),(369,72846082598943822647009416),(372,2039880),(374,15089999660526313381934),(376,46691709527479163464944539593248866324),(377,14020088505352482938909),(382,8855410017022669627444),(388,307041168527758110209454997532),(389,959370087005102132),(390,519972560624350932325441728745117218881580),(391,139100906020916),(392,106115557072948),(393,314474552489432276285918814263),(394,124828343059151209387188297),(395,139100905906228),(396,40),(397,138551351550005),(399,1135011022429847605),(406,1720444885033033775),(409,3468379716619109343251),(410,119687567288493311217205314),(413,1153054008711544992),(414,1153045212618424492),(418,2031656),(421,100615246479400),(422,17114325164),(423,12819292332),(424,9408965499556786987158),(426,9408956470915042017332),(427,628940642424331266672850813070),(429,76776087826070365852598464),(430,160950945671128946658892840968),(431,38388006841624609830600733),(433,11806488200064608370720),(435,19647258416744840498020384),(436,72845344517507293060857896),(437,1002834193910409017964586123268),(438,97866803617844),(439,732908865935109015773110386724),(446,15385147560759206051860),(448,1540300898059345987),(449,8191286718313780134033),(450,180758892994059742028555821076),(451,22065294563942284115836945),(452,72846082639509208333557920),(453,81373725884456),(458,107),(459,99143871076901861686575108),(460,139101174472878),(462,9335137985368415305780),(465,8322211925),(467,65289927318509008431759492),(469,1835104),(472,3468379739159299039239),(475,3210102786536572616711),(476,139100905914420),(477,124833028171822224678133798),(478,999917328870793351),(479,117661570236615),(480,113263121064070),(481,117661167575174),(484,38386863053417298511839264),(485,5903647236803147399189),(489,9445881516150320775340),(490,4612235510914549817373),(493,15053020595190753755202),(495,1000349247404609903721594560550),(496,9445818463005751959728),(498,1080968376455561268),(499,5192893616968319584908098972024982),(500,16711843924),(505,1711436586065436741),(506,77380587633869974691758132),(507,9445872513899807907892),(508,1753174),(509,126034501605920164077404172),(510,1139534415010627648),(512,131955623207005),(513,1121528813467656345),(514,1612476688926122063),(519,1540300897656692809),(520,11843381705806361255968),(522,77380144799411771429888153),(526,1085491219684565185),(527,13208310152975129960489),(529,1148550411030372524),(531,13423403151),(532,77379554494590914934702240),(540,262472305868950137102397882384),(543,132504104681649),(545,77380661294731738014613694),(547,9445881505702342967468),(550,1531271707766267924),(552,27808430027330176501858324),(553,123314344747336099095494722),(554,8215069157966257656968425051930630),(555,5608247083309310836769),(557,959376132037197876),(559,1153060605781270673),(562,117112150016204),(563,1148550411231789246),(564,1022615853111032278675341434935),(573,584376011005927966967048994868),(575,1148557009375207613),(580,1085491219684466881),(583,1265541735216627734),(586,10331000868598607716360),(589,262462935697606835859867607044),(593,136903963369685),(596,1139543209829392537),(599,1148557009911996468),(600,106115691372596),(602,8191282220214798237856),(605,119302649348120),(606,119307279958088),(609,959350843269857414),(611,1148557009375445212),(612,968391031631585332),(613,1544773159256252454),(614,972878135564640392),(617,139104395731121),(620,16712073288),(623,583945645280939089262663028902021004730388),(625,900803498021822473),(626,968374535467466804),(627,9445881516150320717996),(635,896316943107244164),(637,1531277205459083284),(642,132503634845841),(643,4685909887321689800736),(646,1139540462862303411),(648,1945624864522625056),(649,1153061708514386092),(650,138553499295951),(652,213312571277356),(661,9445746396066469290144),(662,66498890031595289398247476),(663,1148554259522642124),(664,132506252222516),(668,140204377366732),(671,1139512972588269620),(672,106115154231348),(674,1148557009375387700),(675,172881056634355380324332343279085395582996),(678,8296488536912743199085680914571289),(680,97018510872071210799415301),(687,1148557007093506231),(690,1153061709319626942),(696,11073388584),(700,1974312),(701,100616992293014),(706,4685909891719199383577),(710,1062973771168653364),(724,1080973868241920017),(728,558506281070346284),(729,200118431744044),(738,1017926228882333748),(744,1648386740299874350),(748,8302007694811181654068),(749,139654017433774),(750,1139547611030364244),(753,636374026791797746632246788232),(754,140204713058492),(759,4612122919273859915805),(764,122112428487778905861718020),(776,4612122919274396745760),(790,16711352344),(792,38385793119740276307787796),(801,38388006882169101574660118),(814,140203907473601),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(845,15385147558008749203476),(846,1873515038850056200),(847,3468379739160842674198),(849,3547445),(850,15237582613718174720038),(851,1153061709118447799),(853,65803925514002631188525785215066701853),(854,1992356458997280194564),(856,1153060608666992819),(859,3449113),(861,3514649),(862,3547417),(865,2629917),(869,90170222338100),(871,3350821),(874,1589797059492626440),(875,3481897),(877,3547433),(879,1783483730447679532),(880,973052910991602402545413726274),(881,14905446628856040898589),(883,32038895664264827462058000),(884,12986944728737325260817),(887,37781330218940160975093792),(892,1878051627853185044),(894,38386973832963681350492182),(897,3547447),(898,140204712665183),(899,19647332181198188725927944),(905,3547457),(908,3568292112821534100119627774984186879459794973),(909,14942340130748496445506),(913,3449161),(914,3481929),(917,262470492295739760873408970758),(919,14610298737421724516418),(922,824242854582845526),(925,29319845686869884097691656),(926,114912388505734),(928,240188780772654411993527296020),(930,2810153),(933,1013423728363749521),(934,103366038814757),(941,29319845686892427106058248),(942,3210062270084858322966),(945,3383655),(949,15384998935372755279892),(951,1966281),(955,1148541614467752086),(956,16913473660),(958,12101455965657785245721),(959,136904298897601),(961,51177427936563469212387987540404125700),(969,3468402264857574031380),(976,136354073264332),(977,9150274191577006022788),(991,1116993323170717828),(993,1139528367697231896),(1002,13221855373),(1006,136345951674393),(1016,100615582687284),(1017,54500497985454437489177164987538407430),(1018,1139534415213011077),(1019,2031817),(1021,38386973832968080068108329),(1023,140204444491989),(1024,1139547059999383758),(1025,1148555906574876724),(1028,9408924968811555397777),(1030,140754602909886),(1031,391853303446970393),(1032,1148536114761842854),(1033,58337386136381010359820311),(1036,123709488152729),(1038,24181209932196912868524040),(1039,201),(1041,136354543165644),(1044,1148538315999994056),(1047,9187478466036428816584),(1048,106114818875444),(1065,10330568516987066195975),(1066,1004420927289540672),(1067,9408924968811891458255),(1076,136349240836228),(1077,1148557006153900192),(1083,1135017062092513341),(1103,32038895664264827462000656),(1111,1966152),(1112,1540282755446358089),(1113,104465886789684),(1115,38388006895683748143276049),(1117,103366375022644),(1118,1720444885033271358),(1119,1540282755446382614),(1122,28412966809682178847457288),(1125,3383639),(1126,2810185),(1127,3383607),(1128,2547993),(1129,18740379584583234373206036),(1130,3416445),(1133,10920801290145732263953),(1137,136349642924065),(1138,119861063303365),(1139,1724939136999809097),(1140,9150274186628532019249),(1142,1148557009375371469),(1145,3383679),(1147,77075773310452154306338839),(1151,1148557009912430812),(1152,972883632652992648),(1153,119307280056392),(1154,15385147560757058314260),(1156,117112150016197),(1157,1013430326977044532),(1158,100615381483572),(1163,4612077878327770497053),(1165,4685909893919564873760),(1168,1153061709118365889),(1170,1535765960001511462),(1171,140200014823574),(1172,140200014921878),(1173,3416405),(1176,29319919527919614859722784),(1177,3514721),(1178,29319919527907518755242016),(1179,1445708813008764960),(1184,391858251719172103),(1187,534854480019500388186961190964),(1188,139104932864213),(1189,8302007728900404772999),(1190,24181209932196912868540424),(1192,1121520016971981000),(1193,1860020734655873062),(1199,262470492037476332793191841836),(1200,77077913330979720786182196),(1202,1153061705292841113),(1203,990910129816936500),(1208,1148524020133584948),(1209,3416373),(1211,4543774792309250213737800892776584),(1214,29319845655362830996938769),(1215,3514709),(1216,15385147558008749203492),(1217,1720444883154198590),(1219,9445746396616225054880),(1222,9445881507353825247385),(1223,1117009815845134485),(1225,38388006945207401125904416),(1227,14020097521897922011165),(1228,10920963413135516311560),(1229,314474552304843223513463930918),(1231,11437553318590417354790),(1232,38385793119740276106379296),(1233,38388006873149807692054560),(1234,2629929),(1238,1724930340168548422),(1239,29319919473868721944264712),(1241,9335137992516583030937),(1243,1139543211977121945),(1246,3449129),(1247,108208269694886635664851014),(1248,1544803399852851260),(1249,37783433305411993916112928),(1250,37783433305410893599178784),(1251,594283460365914660967269187730),(1253,1387141674270367780),(1259,106115154460822),(1260,3121495),(1261,3514711),(1262,1148554259388358860),(1264,32039854998555396451901444),(1265,1139508573870653492),(1267,1711437685778513980),(1268,37782916796576829731733536),(1269,29319919527907518889558048),(1272,4612235510912603635741),(1273,37781330218939061262123040),(1274,19647332235247982129446932),(1278,37783433354935644885319712),(1280,3210048751039303434262),(1282,136347831246941),(1284,12987070831176427577376),(1285,37782068079683264107937804),(1288,103366375276596),(1289,1139547609352544449),(1290,16711860310),(1296,140754602909879),(1297,97868145918004),(1298,131947099791381),(1299,105559626096665),(1301,18740379517029239962648584),(1303,1080982672120160401),(1304,122060287959187),(1306,12987070831177568067609),(1308,1646632),(1309,140203706245310),(1310,122609976647877),(1313,2080894),(1317,141304224686144),(1318,1396146124611723286),(1322,38388006873149807557795872),(1323,1148555359906676919),(1324,990909030103941253),(1325,990910679572750469),(1327,3210062261838185570326),(1330,309514329740872973494287368224),(1332,138551351550127),(1335,972895731307413637),(1336,11806479192864883712025),(1339,9150157086437929558069),(1341,10920801280799883444249),(1347,10330613552982870097937),(1348,626469296850763880140341706805),(1351,140754200305879),(1352,38387490355314592152240172),(1354,26297088384450344740093960),(1355,12544348966810663755796),(1359,136904298913985),(1360,47834460495901),(1361,1117010917370028164),(1366,9150431837905331732532),(1368,1860038328989589542),(1370,84633957858827069777190932),(1371,3394592769464282038292),(1378,9335065929974743187604),(1380,972894631594598548),(1385,10920801284648174125081),(1387,1148524020133937318),(1388,1013431976379195542),(1389,1153060609606951100),(1390,131955758268487),(1392,1153061708514320559),(1393,7969952822025031721012),(1396,123709488275639),(1397,77380144799408472895103136),(1401,9408924968810079289520),(1404,100617059221556),(1406,138555108892765),(1409,1080943079768596521),(1411,999899734335553686),(1412,38385793097221177249865748),(1413,11806479192864413949969),(1414,1148524020133707828),(1419,16711598134),(1420,116558434312327),(1421,104465886666804),(1422,14647012062339038109700),(1426,1130522268155822230),(1428,1720444885033402430),(1430,140200014921881),(1431,140200014716980),(1432,138004548583588),(1433,12987079838376689000521),(1435,10330361346456203501573),(1436,118210453495986),(1437,1117010918040322100),(1438,12987079838376621506589),(1439,12987079838376621940768),(1441,972888031169290375),(1442,8892267504412428337297),(1444,1000352269719158940293994381341),(1445,1612342547366469673),(1446,136354408882380),(1447,77077913344508114605703313),(1448,14094708658021262041135),(1449,841831266642862133021270769670),(1450,12986944719391476154397),(1451,10330505466592283009046),(1454,136353871487108),(1458,11806488200064071442464),(1459,1013428677710028948),(1460,10330415388002196004872),(1461,69288159443514898147943011749539758086),(1464,62871780490838325389951121),(1465,180758893067846718323998040081),(1467,210015244607582),(1468,1720444882952609847),(1470,990910129817288852),(1471,12101424440460527869977),(1473,11806488233050628382752),(1476,100616455241780),(1478,968378385771675814),(1479,15089828501747556081668),(1480,76170591758970140204089492),(1481,1148557009375166637),(1482,131947905163289),(1483,19647332235249081641074710),(1484,14905446628855839596585),(1485,77380144799410672119259281),(1486,136347830984765),(1490,19647332235236435579535368),(1493,117109934825524),(1497,1153060609002537147),(1500,628949711471168437064419508377),(1501,122408425186410819356295234),(1502,119688342092277903713206338),(1503,1121517267924459668),(1506,11806208965891655467037),(1507,12987070831177568362525),(1512,38385793097218429074800648),(1513,2150098845719558013830939430526982),(1517,140202162446388),(1520,12544348966810663755801),(1525,9408771827179080302737),(1526,11806479192864682352657),(1530,140754200223897),(1531,38388006895683748143300637),(1535,7969898751338826735668),(1539,9335065929974743072916),(1545,140204444418241),(1556,118757524643975),(1557,1139548160853287132),(1560,309514329740872988338164072470),(1561,1148550409084076185),(1562,1148557009912258713),(1563,1080980467190505501),(1566,100617260753049),(1574,14905446628856175190060),(1575,118209782366271),(1579,9408965514402811355326),(1581,1855527031841275912),(1583,1121520014555553928),(1584,2064508),(1585,1387141674270367764),(1588,1148555360644874433),(1592,1153061708514443439),(1596,1080969473349263401),(1599,1139534415213011140),(1601,9408924968811622957209),(1605,1153061708514320574),(1607,67),(1610,9298239994722154618930),(1611,972895731106570390),(1615,1135012671898615963),(1616,1117009815845118086),(1619,1121518367436087431),(1622,115457101809195093984813111),(1626,1117016417478811854),(1628,72846562295392469364818062),(1630,1540278906215669779),(1632,11437553318590417354774),(1633,4612122917624860950560),(1634,999919528296767623),(1636,11806353092076257116189),(1638,120411020517526),(1639,116009483796532),(1642,12986944723789791436832),(1643,1139543211977179324),(1644,140204713058524),(1645,140204713124056),(1646,140754200207513),(1647,1148524020133838998),(1649,968389382498730167),(1650,1013428675696337044),(1651,1121520015696404552),(1652,11806479192865823432736),(1658,1080973871396167761),(1659,119688268305299409180672066),(1661,8302034750497363517593),(1666,999917328870719671),(1667,72846082459332233862955144),(1668,96718751479049958212427805),(1669,10330424401798520537095),(1670,12986944724889437282336),(1672,12986944728737727979552),(1674,4686036005155297222729),(1675,1950163646374445088),(1676,12986944727637813633041),(1677,63145470000283397004500115044417675293),(1682,139101174472756),(1685,1032474032692810695355735900166),(1686,77380144799411771630887057),(1687,1139534415213011092),(1693,1080982672120160272),(1695,89471283784231328468238340),(1702,37782068115730203068801032),(1703,119311306506264),(1704,1121515609998917656),(1705,1121528263174463572),(1706,1121528263173898264),(1707,1139542661952872654),(1709,6247145584145743035067464222392326),(1710,139104932864215),(1711,262470492037476332790507159556),(1725,1544748417559986184),(1734,11843381704157093765182),(1738,2535563670948496279326200072478766),(1742,10920801280799883427865),(1758,14905541226988472623148),(1761,15237433991082717667369),(1762,14020088496555651866684),(1764,1012738318503120915942388940804),(1769,1148524020133937302),(1770,869295345343234198),(1773,14020088496555383365692),(1779,9445881507352281538713),(1784,9445881521098123124919),(1792,1153061707239055513),(1813,1008906931979452512),(1817,1148518522240155671),(1819,136351724003460),(1820,136349643087893),(1824,136349710737540),(1825,1117016417277452433),(1830,1121528258879275104),(1834,136347831214165),(1845,74958086852098419226845204),(1849,138555108597813),(1850,1153061707440382105),(1851,9150670551779823460556),(1852,9445818464105330507949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d4009806f0689 0x297a009c7f70f9a 0x444788750526 0x24044c781628043) (w 0x1a7c4474031835e 0x210a065c8750002 0x148c00980cb0952 0x32e2c88001111e)) (q (w 0x41614981f11401 0x71a090c47f058d 0x1c044ed85910e0a 0x22b40908843149a) (w 0x229452585790196 0x32e42880011156 0x97413d8071063d 0x6bc329896506ee))) (q (q (w 0x232c0e34071868e 0x22b429189970f0a 0x4863f58001111e 0x4be14380131866) (w 0xc644184bd0061 0xc427889c1117d 0x30cc45685230c1e 0xa1c09783c50112)) (q (w 0x4c000888f114a 0x210a018c0cb10a2 0x199c1d78e01020a 0x223c28d8523115a) (w 0x30c2044c0130002 0x1fac3d884f90342 0x4c0908c330516 0x21d4000888f0112)))) (q (q (q (w 0x41614581448113 0x4861d78ab118b5 0xc445287f70111 0xe62018c8510196) (w 0x2261bb837b04e6 0x22aa065cca102b1 0x4be00988510316 0x10dc15783cb0f61)) (q (w 0x1e3435189330aa6 0x148c307862b0f1e 0x22941438c33115a 0x444788750526) (w 0x4c0978a05035e 0x4c642880310216 0x220c3d880850195 0x1fac291828f116e))) (q (q (w 0x22941438c33115a 0x210c19f82d703f6 0x42c42881af0262 0x444780130062) (w 0xadc065ca39025e 0xebc6e18c5a825f 0x70a098c43700da 0x1a8c47989cb16f2)) (q (w 0x18ac3c787850e06 0x50e4d686408273 0x4c0d780d515f9 0x22b4291860f0272) (w 0x46408b88a110ce 0x4c0d780d51156 0x4c209cc001111e 0x1ec4170818f0a36))))) (q (q (q (q (w 0xd1c19d828b087e 0x6bc09c86671866 0x223c43a810b0026 0xebc4d741318002) (w 0x214425488aa8273 0x48621b8120828b 0x4c44218a050289 0xc4065812f10a2)) (q (w 0x79c55841478026 0x23cc45e832305ae 0x183c0a3862b0f0a 0x4c4568523028a) (w 0x444788750216 0x32c09781311086 0x4820a2c8510062 0x19443d8851b00da))) (q (q (w 0xd0408285ff03ce 0x5143338dd319be 0x21d409781311086 0x21440098001111e) (w 0x1fdc06580310216 0x229406a8e728063 0xc44288013035e 0x68c49b80b08063)) (q (w 0x3a430a8d5e8197 0x2c2409b8411086a 0x68c17b80b10196 0x46408b832b0a46) (w 0x21d43f580b18dfa 0xc444788a110ce 0x32e3fb8001115a 0x3562918d8d1991)))) (q (q (q (w 0x294082c0f50985 0x1b421b81388243 0x74c5cc8366825f 0x118408d86ad0d2a) (w 0x71c45881f30bee 0x50445088cb1562 0x68c06585230026 0xd1417b80d5064e)) (q (w 0xc4000888f10ea 0x34341ed40cb915a 0x1d5c0ab8b55167a 0x219c06581a30e16) (w 0x223c43a88ad1142 0x32e01883450002 0x4ba08dc07d0f45 0x32c3f541318356))) (q (q (w 0x345c3b040cb8fee 0x13844008d191916 0x22940a2c659098e 0xc417b81a30196) (w 0x7520a3c8750a36 0x1a6c4c08ce901d2 0x9ac3b087590e26 0x22ac27c81eb1a32)) (q (w 0xbdc0d188a1028e 0x21d421b80311086 0x5260148b92828f 0x200404384410156) (w 0xa2432c88ed098e 0x6b428d80cb114a 0x2a8444181470f62 0x5360098001111e)))))) (q (q (q (q (q (w 0x27a20a9c09906d1 0x76c21782410b5e 0x88a03fc07f012e 0x63c3d080a902da) (w 0x5560d683830326 0x19520abc44116e1 0x1e8430f83d30bbe 0x54c03f834d02ae)) (q (w 0x22ac27c8085035a 0x1b0c1b0407f8512 0x24c191816502f6 0x29403a8193031a) (w 0x1e8404d836880eb 0x2a40b4816b0446 0x6b41c18193031e 0x25cc6ad4093810a))) (q (q (w 0xd8411281190e1a 0x24c191834d172e 0x390403a80f10182 0x13e4452828900fe) (w 0x6b40a688ab0636 0x219c28d81470f62 0x68c06583590026 0x2a84441829305ee)) (q (w 0x444780311086 0x27ac1918c8a80eb 0x14e426384e11002 0x356a03fc65911da) (w 0x45c08c82270d46 0x30c449a8a650ec2 0x1fc45584f9178e 0x32c4338075114a)))) (q (q (q (w 0x220c14982f70346 0x223c01888431542 0xa0c0a440758002 0x6b404384410156) (w 0x51426387b11002 0x21e441865911da 0x1c6c00685511691 0x5ac3d083eb066a)) (q (w 0x59408281590236 0xe0c0c9818f014a 0xbdc0d188a110ce 0x148428e851b0062) (w 0x4c0d68001111e 0x74c0f440938216 0x27cc37782250c26 0x24c191834d13e2))) (q (q (w 0x25f43d88021022e 0x229404388ab09f2 0x4c45088670a36 0xa4c17b81a30196) (w 0x21d44218aa11106 0xc403a8001111e 0xca40e982ac8043 0x29943098761022e)) (q (w 0xf545e38c3113d6 0x229403f88ab09f2 0x2a8444180750042 0x223c06588a11086) (w 0xc417b81a30002 0x295c2ef89c68043 0xa9415185ff1c02 0x249c0fc835305a6))))) (q (q (q (q (w 0xe8401e40758252 0x9dc04e888301f6 0x76c03a851b0a72 0x9f412981e70102) (w 0x295a03ac129124e 0xb6404c84490bc6 0x64c05484e702aa 0x1f41a98129035a)) (q (w 0x28842f08a3a8103 0xa0c04b816f017e 0x1403e8081043a 0xd4c09481ad031e) (w 0x3c41528928800b 0x6b40c980a5000a 0x22ac27c897d0f62 0xd4c0d188a5010e))) (q (q (w 0x8403a8aa10252 0xc400980cb05ee 0x16000888f10ea 0x184c12382670431) (w 0x13e41ea89eb126a 0x146c452807f1156 0x1d45508883000a 0x4c45080210582)) (q (w 0x223c43a80cb0c7e 0xc417b81a30002 0x13e42f78930800b 0x143f540218346) (w 0x3436f40058fee 0x56c09080bc8063 0x57203ac129035a 0x6f472082b5020a)))) (q (q (q (w 0x214444b80330972 0x223a019c013000a 0x22ac076800100f6 0x1444b885100d2) (w 0x19a429e807080f7 0xcc441807b115a 0x214403480130fd6 0xce2bc8005112e)) (q (w 0x214683812102b9 0x1c60d884b90512 0x320c575852b1ced 0x1ee0d884b90cca) (w 0x61c0558cb50ad9 0xa240428d0700e2 0x8c0cf87b1089e 0x26dc455807b115a))) (q (q (w 0xcc42188a10362 0x1444b84b9114a 0xe8a019c7eb0026 0xcc038c8830116) (w 0x210c1498001111e 0x339414b84cc8067 0x1444b84b90362 0xe8a03ec0130066)) (q (w 0x223c03e888314ee 0x199473a407d8002 0x1444b807d115a 0xce45280130066) (w 0x242006c00d19ed 0x208c20a407d875e 0x6f403fc67d0712 0x4c00288970972))))))) (q (q (q (q (q (q (w 0x225c0d880128103 0x23a43184085800a 0x5840ae80d1020a 0x20442882f7010a) (w 0x225c25c88430fd6 0x5ca043c013000a 0x1bec455897311aa 0x21440428cc11366)) (q (w 0x4c45087eb0102 0x42c1498005112e 0x2064528843010e 0x4c002807b112d) (w 0x2064528081115a 0x132c237840f0e55 0x21e1d78459124a 0x210c149808100e1))) (q (q (w 0xca038c001111e 0x2a844414081856e 0x4c000888f0972 0x1fc045c005112e) (w 0x44478aa11106 0x225c3f580850102 0xc3203fc013000a 0x279c4cc84ed0a02)) (q (w 0x23cc46a89bd065a 0x264c385870d0e1e 0x2144136819f1616 0x22ac182860f00fe) (w 0x219c55088831366 0x1444b80131142 0x214000888f0102 0xcc03687eb115a)))) (q (q (q (w 0x1d203fc7b110ea 0x1c407a811b0bd2 0x4c040844f1736 0x7c0288005112e) (w 0x20403f844f0116 0x7e3f58005112e 0x23cc21685cb1651 0x2ac3c283c30646)) (q (w 0x279c057853b0e96 0x4a400f84e1196a 0x220c4d988ab060a 0x214000888f1542) (w 0x1fc22787eb115a 0x1444b80710102 0x379c009401f8026 0x225c040866500e2))) (q (q (w 0x1441594075800a 0x7cc0f6878301a2 0x236c10781cf03a6 0x12e44b989bd10ae) (w 0xd94441870d0e1e 0x223c45088671542 0x1444b80130002 0x21d403682f70102)) (q (w 0x21440cf803304da 0x1fe3f5801f00ea 0x2adc14881e71c65 0x8d2017c917005e) (w 0x1ec00940858a16 0x1444b801f0102 0x220c076802e8117 0x138404288ab0116))))) (q (q (q (q (w 0x4447826d00fe 0x1fac0388005112e 0xcc00f807510a2 0x39c11a402f90ea) (w 0x2bac2978d2c8067 0x1fe0dd86650972 0x1d94085853d137d 0x245c3b58ab70bea)) (q (w 0x1fc44180ed09fe 0x223c1d7802f0f62 0x21d400288970026 0x1fac03a885105ee) (w 0x20400f80331156 0x8a002c00100e2 0x1fdc0024013833e 0x2da409c87c0800b))) (q (q (w 0x7e2ad87610d7a 0x1f4443c80df1529 0x764271801f0a46 0x65c0008a150fd2) (w 0x1ebc1d58cf5000a 0x218c44e8076803f 0x22a442787cb10e6 0x285400f87e90366)) (q (w 0x7e1d580050002 0x8e3f48bf71151 0x8c45485231119 0x1d5a011c001114e) (w 0x1ebc09486e9062a 0x227405881ad1082 0x1344278523191e 0x7c1fc83ab0fd2)))) (q (q (q (w 0x22a443980050002 0x22409787ae803f 0x2cc420833f08be 0x37c03b884f0cde) (w 0x218c44e87cb15ba 0x140008a150a46 0xce0ce87ca805f 0x21cc3f4801f005e)) (q (w 0xcc01183ab1152 0x26ba017c3ab0fd2 0x1334517805b19ea 0x2b7444080b11082) (w 0x148c6a9884f113a 0x1146478005009a 0x1fa4454800107f2 0x13442781a310e6))) (q (q (w 0x68c01180050fd2 0x1341d587e9109e 0x7e002801f005e 0xc8c28d8c57109d) (w 0x45446980b3059a 0x1f2c56e884101be 0x430c8005142a 0x4042b28d568047)) (q (w 0x60409f402f86a6 0x37c41a0855f10d6 0x220401786190cae 0x11400f86570046) (w 0x8e0008005142a 0x152c6ab8a8911fd 0x1f0c3de8c690a86 0x4011819d0346)))))) (q (q (q (q (q (w 0x1fa400f8619000a 0x355466d402390e6 0x8c0a08045003e 0xeac0028001142a) (w 0xbe000888c8047 0xca419280e90061 0x8443778c630486 0x68c0ec81f114be)) (q (w 0x41c3e5804d109e 0x229c56e830509f2 0x323c0008293113a 0x21040028023005e) (w 0x1bc482869c8063 0x140ec819d01be 0xce01188a70f96 0xa9432a8351138d))) (q (q (w 0xd4c09485ff0546 0x213c010851b165a 0xcc02688a715ba 0x7c0008031005e) (w 0x76200fc023000a 0x7c3f44023901e 0x1200fc3ab10e6 0x7e00f80318b2a)) (q (w 0xff2019c1d300c5 0xbc1d180639292 0x1c6002801f0ef2 0x318c37688cf1499) (w 0x14242144075822a 0x14ac14285730aea 0x1e94056883b096e 0x47405388130226)))) (q (q (q (w 0x20d403783af0cf6 0x153c03a883f1072 0x140178c8f01be 0x1403881d9060a) (w 0x18c3bc4071803e 0x8cc11840638746 0xcfc583837706f6 0x42c458851b036e)) (q (w 0x13fc39c8ab71196 0x1dfc44084590312 0x18c457884f0cf6 0x1406f802f00e2) (w 0x1343e5402f803e 0x14017804d909e 0x1c743928396805f 0x2b40a88b8f0d72))) (q (q (w 0x44c0ec806f0066 0x22344398add059a 0x37c0cd8863113a 0xbc17b80050002) (w 0x18e14889f48067 0x143bc83a30bb9 0x39340098d3a80e3 0x153c1498c95113a)) (q (w 0x1c43128005098a 0x401983f90f96 0xb52009c01f005e 0x124025832300c6) (w 0x1ebc0688105033e 0x317c0948a2f19ca 0x210461b84c505ee 0xfe43e580710026))))) (q (q (q (q (w 0x14000802f0066 0x63f48031003e 0x4e27a84350eb5 0x7f200fc0950e1d) (w 0x163c002402f8a4a 0x23343be40018002 0x2dda002c37f0702 0xc62d185a511ce)) (q (w 0x14a42e683b50285 0x12e28e86108067 0x102031c53715b1 0x344438d40718a6e) (w 0x1d65aa8b3d1776 0x376c1e640778346 0x338a03fc43509ea 0x143c137408187c2))) (q (q (w 0x2261a78b8c810b 0x27a045cc970109 0x24245624037806e 0x1b8c38c4091980e) (w 0x2d141ab409380ee 0x3f41c58016812b 0x411c8463094e 0x401d8bf4802f)) (q (w 0x259c11c80850206 0x463084a708c6 0xee457080848077 0x26632c85e519b2) (w 0x296c29680af0121 0x26e0ec88a48123 0x12f443a866b0c15 0x207c3fd809d88da)))) (q (q (q (w 0x19ac66e409f8632 0x1b4402d820a814f 0x79c0d68ab102b2 0x1efc06a832305ae) (w 0x148c09887b10fe2 0x1fac173805b8002 0x29c04f88430616 0xc6440f80fd013a)) (q (w 0x27e452809d8002 0x49a054c7fb10e5 0x2104056c001097e 0x207c04e809f0152) (w 0x264456409d8632 0x2294000809d014e 0x336c521409987f2 0xfe404e8099097e))) (q (q (w 0x12e428580908133 0x407e80990756 0x2662c7804c8123 0x318401d809110a2) (w 0xee0008141005a 0x80412687d512ed 0x13c02a873d011a 0xe9451e8d050082)) (q (w 0x2241a7813d08c6 0x612048c001053a 0x3fc078808508f2 0xe9a04ec00101ee) (w 0x3fc537409f8016 0x21a41cf894a814f 0x1fd42508c7f01ee 0x5e2054c8971a5e)))))))) (q (q (q (q (q (q (q (w 0x34ba058c58f0b2a 0x18b43e640a18142 0x2f4c4d040b38076 0xae40e6829101c6) (w 0x4445e88263057e 0xcac0d481f11456 0x1d3205ec00100de 0x34404e80e30a1a)) (q (w 0x27600081a9017a 0x151c68489a50035 0x28ac3f5809d05ce 0x219c45081f10656) (w 0x2cc42881a900de 0x31842a288ad0b6a 0x418c87f710ea 0x70413c80b8813b))) (q (q (w 0x13c39e808d0402 0x28c67183bd0082 0x120c2878085169a 0x2a8c0488089069e) (w 0xec15e89e303c6 0x153c3fb831908c6 0x274421829d18c2 0x2d5404940418002)) (q (w 0x1d842888057167a 0x1d8c47986d70e22 0x1acc35c86bb0d7a 0x2143198080809f) (w 0x2440448483049a 0x3444f180410772 0xa743f5804f02a2 0x1514456809d1086)))) (q (q (q (w 0x3184231803b0b6a 0xc6403788671142 0x2cc42881a90a9e 0x229400087f710ea) (w 0x463084630152 0x42c0458bbe8083 0x13c0a88b5701a2 0x1fa4454889d109e)) (q (w 0x289c174806f10c6 0x12942c780b108c6 0x20405088948103 0x318405980410b1e) (w 0x2d7424f40418632 0x88c2eb85eb0372 0xf842c6847b03c2 0xfdc35880850bf6))) (q (q (w 0x292c26980191766 0x34941ac84630b6a 0x1043fb82b70002 0x1045098c610632) (w 0x185c09b404198c2 0x115436f8bd31b7a 0x1af45e28b6502a2 0xccc35587610e26)) (q (w 0x228429183b10406 0x2060d4806f10ce 0x22b4073880f1085 0x1fdc43a87eb0102) (w 0x223c01d87cd114a 0xd1442888ab0082 0x98400f83648103 0x239421e85d70bd6))))) (q (q (q (q (w 0xb9c2fe861b0176 0x335c61580db11c6 0x219c23685b50ce2 0xec3e687f710ea) (w 0xd144288041111e 0x22ac04088970a16 0x2b22040c8a50002 0x67423d874101a2)) (q (w 0x1fac2fd85fd0a46 0xfdc35884e1115a 0x16d452580190bca 0x34941ac87f710ea) (w 0x22940008069112e 0x20403484cf068a 0x1f3445587f7111e 0x76400cc0410076))) (q (q (w 0x1a63bc80188077 0x20643885851071 0x216000830f1765 0x42c02789d7109d) (w 0x1fa40ce88c5092a 0x140188841053a 0x148c03783af101e 0xd2429f408b8002)) (q (w 0xa745d58e2b1166 0x1364045880f107a 0x2854059803b0b1e 0x1a400c89490082) (w 0x12bc420403b8002 0xba42c780231152 0x285403480b30076 0x6600080190082)))) (q (q (q (w 0x163c25888bb07c9 0x331201dc0011a4a 0x1b2c00480f109b6 0x5c25389670472) (w 0x426480010ae2 0x1ec200bc3f90f9a 0x65c0d58159046e 0xcac32181370216)) (q (w 0xb9c42885230c1e 0x6407e82bf0d96 0x5c3e680010ae2 0x854029815e802f) (w 0xe9411980f1008e 0x1b2c571829f063a 0x12e415f8ccf0576 0x15c400c862501fa))) (q (q (w 0x5c1d587cd0002 0x1060008530802f 0x5c023c02d0f99 0x68c52a40178002) (w 0x251c3f5805385fe 0x400c8463094e 0x1a44f887e480d3 0x214400c860f0656)) (q (w 0x67c04a87b080d3 0x229417f8a55032e 0x12743f58073084e 0x225c00e80cf1216) (w 0x259c264823909c2 0x207c31f82c1094e 0x1a41fc80010032 0x2f1c3f5401d90a2)))))) (q (q (q (q (q (w 0x148c65687991266 0x72a034c8510032 0x138465c8a550156 0x208c057856d0786) (w 0x172c3f582ff0362 0x12e4243860f05ba 0x44858009087a 0x3f45b3881f0032)) (q (w 0x403483ab0972 0xbfc0cf8a5480e7 0x138472187b10032 0x6c441189870ae6) (w 0x189403986810fd6 0x242c00480190c7e 0xeac25c80fd16ce 0x74428800100d2))) (q (q (w 0x402387cd002e 0x27740678498802f 0x353c23184c90472 0x1f200ec00107f2) (w 0x10dc023c06d04da 0x1ce46783ba80d3 0x1f60f88cc90e16 0x17b43ba86e11389)) (q (w 0x1d8c1618b4b0ba2 0x22e1d78cc3191e 0x1c7c5e2807f12bd 0xc94045870b0f0a) (w 0x330c290807d0652 0xbfc0d184f90042 0x228464783af0fd6 0x64000802d10a2)))) (q (q (q (w 0x8640f83ab10ea 0x8403d881f056d 0x5c1a288ad003a 0x37434b40178f9a) (w 0x4053401d87b6 0xd845048d948043 0x1c443b0832d1306 0x1acc35d86bd11e6)) (q (w 0x1faa03dc60f005e 0x1fe307832b13e2 0x24e4568b5d0eed 0x24cc1ef8a091775) (w 0x1b4436c88cf0d4a 0x1ec51581510036 0x1bc64781f117a2 0x1ee000832b0352))) (q (q (w 0x1c2c35984551691 0x256088810d191e 0x187c40180f702dd 0x65404a82170c42) (w 0xea4213807d0646 0xd640ce810b05be 0x146204ac0010a92 0x1d8409d862f1412)) (q (w 0x1ad435e822911aa 0x22b404a814f1456 0x1bc45082ff00a6 0x7c427c819d10ea) (w 0x28245de8a34812b 0x6c58e86d91266 0x1bc6478151166e 0x6e00081f1033a))))) (q (q (q (q (w 0x89c21b86eb04e1 0x2b4c107855d00ea 0x23cc36b876100ae 0x1acc35c86bd0ec6) (w 0x7c40ce806f191e 0x15c00d814e80af 0x6e27c819d00de 0x2447285fb0b89)) (q (w 0x19744908513101a 0x22b40008667068e 0x229404a88510036 0x5c3f588a10032) (w 0x223c1a287f710ea 0x134411689fc8013 0xf2438384190a02 0x66c19582dd14aa))) (q (q (w 0x183c0f88c8f05fe 0x214420e88a480af 0x21d403788a100ae 0xd1400b80190126) (w 0x128401087eb0fee 0x203c4478009112e 0x5c1a287f710ea 0x407e84e48013)) (q (w 0x21d402d87ea802f 0xb9c456834b0fee 0xd5400b888f0616 0x210c016885101fa) (w 0x339200bc0010012 0x3f400b83ab0972 0x43e680091086 0x39e41f385da802f)))) (q (q (q (w 0x80404485b90506 0x17aa02dc001053a 0x22415e82570afe 0x16c10d8a6904f2) (w 0xfc1d9875b085e 0x344069811f0216 0x54459b8b570f62 0xbfc27c804f12fa)) (q (w 0x189431f86830fd6 0x1bc14e88671142 0x5c2318875068a 0x225c00a83590fee) (w 0x24421888f15d2 0x2df202dc0010032 0x80428a821b0122 0xb7c02a83c108b6))) (q (q (w 0x189409e83531022 0x50414e87f70032 0x244218ae9002e 0x229402d88ad0002) (w 0x1561ac888f068a 0x20c46ea8bab1545 0xa74447805510a2 0x15600080091086)) (q (w 0x8a446a82510c5d 0xbfc27c854d0d6a 0x330c1ed872f0fd6 0x228443383af0026) (w 0xd14037801904ca 0x1fdc43a8055002e 0x40048843002a 0x1d60b687a080b7))))))) (q (q (q (q (q (q (w 0x7e136801f1615 0x6d40c7874b00e9 0x14046e240759046 0x14a4293843911aa) (w 0x53c462894d0d6a 0xd3c03a82228123 0x119452c808c80eb 0x29405580bf196a)) (q (w 0xa0c15e80290476 0x1445a2807503c2 0x24421829d0fee 0x6d422780170282) (w 0xe443be40298002 0x1a4c20784050022 0x2e6446587630e4a 0x207435986b9064e))) (q (q (w 0x3440a88ba5070a 0x42c08781130052 0xbfc00f87b10122 0x228400c846d0fd6) (w 0x5c1a2806f10ce 0x1fdc43a8055075e 0x225c0048843002a 0x119a008c00100b6)) (q (w 0x1a9c1a98b31073e 0x199427381e10b72 0x210c00888ad0a7a 0x402d88970012) (w 0x743a04011914a 0x330c009805d0666 0x67427c8523005e 0x7630783af00de)))) (q (q (q (w 0x7444b80411149 0xd1443388a10032 0x1fdc43a8055002e 0x5e00888510fd6) (w 0x5c4568e371619 0xa7400888511756 0x2600080091086 0x329a008c3a91695)) (q (w 0x42426480f10086 0x26400440178002 0x7e2c78008803b 0x18941ad80170f95) (w 0xd642ca80210032 0x5e004858f003a 0x4946538a3101e1 0x165400b802992a2))) (q (q (w 0x11b46a883f90042 0x13e452a40178012 0x21c40d488770fc2 0x168c16e40438c4a) (w 0x1f9a028c60f00f6 0x1bc028889100ae 0x33345c840438086 0x2d5c0a8810b01a2)) (q (w 0x115c03787d9009e 0x10c41f8839107a 0x118c0a08c8f0c4a 0x2425281d90b2a) (w 0x165401480010032 0x10e00484a50042 0x20a42a480c91721 0x189425284631152))))) (q (q (q (q (w 0x84021801f0052 0x2400c84a50b2a 0x10e0ec80088053 0x2232028c5950011) (w 0xa600b8029003e 0x22bc44e801b0fd1 0x18a00dc8950032 0x6c02aca9f026a)) (q (w 0x6e00484a50042 0x20bc42a8c131151 0x18942a784a30a2a 0x640048595094a) (w 0x304c42640578036 0x8402a405b9136 0x16a010c009094a 0x5c00d802100ae))) (q (q (w 0x12940148043003e 0x223400f88410012 0x13e40294017803e 0xeaa00dc7fb0fc2) (w 0x10c00b801b04b2 0x8600485910032 0xa625d87fb0755 0x12dc014880f0101)) (q (w 0x2423685910042 0x6a010c043002e 0x2dca00dc019103e 0x1fa451787af18f2) (w 0xeac02887cb19ce 0x5c00481f10036 0x84195804306b2 0x6c25b80288037)))) (q (q (q (w 0x10c00b800908da 0xa602888728037 0x5c010801b101e 0xbf43d7401b8086) (w 0xebc3ae40218002 0x1a407e802080a7 0x14443987cb0002 0x8600f8043002e)) (q (w 0x843e58e4d0011 0x355200dc01b003e 0x24236801b003e 0x8600f80288037) (w 0x5c021801b101e 0xa600f88408037 0x7446de401b8036 0xf6c5c782ed026e))) (q (q (w 0x4c46285cf0e36 0x148c68a802f1986 0x183c1d7806f0352 0x83401383ce8027) (w 0x9e38f86d100ce 0x22ba00dc01b0039 0x7c00b801b101e 0x4a00bc0290086)) (q (w 0x1629180050062 0x27a009cb1b01e1 0x7c4468001053a 0x5c14e8bab0086) (w 0x1294446401b8002 0x6e004801f0036 0x24a4009c1330025 0x76000829d06a6)))))) (q (q (q (q (q (w 0x24056801f0f95 0x744544029802e 0x640108029000a 0x6c021829d1756) (w 0x160008017003e 0x213c25880130a81 0xa745d5801f000a 0x27a002c001002e)) (q (w 0x4e000829d094a 0xfb421c8bed12bd 0x2dfc1e78b83080a 0x1c94388840f065a) (w 0x1aec465876311e6 0x22a424a86b30d72 0x225456e806f0ffe 0x1f2c44e886310e6))) (q (q (w 0x4c00d8001002a 0x7c028829d1756 0x6400480ad000a 0x4e00080170086) (w 0x7c44a877f109d 0x1600480050026 0x260d180771691 0x46c28285e70069)) (q (w 0xa8414f86b10b06 0x42da80050c06 0x1d641c786f88027 0x13cc5a480090e36) (w 0x5e19581a31236 0xfc00b8d2b0e19 0x34407c80f301e2 0xaf200cc00109e6)))) (q (q (q (w 0x2daa009c0010026 0x1c342fb829b0766 0xb9c68489a100fa 0x1ec40d680190026) (w 0x68c48d8507070e 0xcac45087eb09e6 0x21d40f880051106 0x6e0d583868027)) (q (w 0x5d41c7843507f5 0xbac38d85b10eb2 0x2f140048b65002e 0x246c2798d091692) (w 0x3462004c32b0346 0x5e036826d0daa 0xd8438585f112a5 0x7e0d182ff13e2))) (q (q (w 0x1814235836d01e1 0x12d40c98183014a 0x152409581ad17d6 0x1ec43f5801f0646) (w 0x1fc45681f1002e 0x164443a8c6109e2 0x141a288831086 0x26f41b740218002)) (q (w 0x1ec4067870f035a 0x7340f180090032 0x7c40098507002e 0xcac31288751142) (w 0x220c2798545115a 0x43f581a3000a 0x323c42185910042 0x22943e6888f068a))))) (q (q (q (q (w 0x1f3401688508027 0x4e00080130043 0xa61d184f10625 0x24d43ac82670049) (w 0xbfc0d184f1178e 0x11bc07589e0805f 0xe8c278845909f6 0x1c4c3c68d1a8063)) (q (w 0x1574018874312fe 0xe8c17f804b09e2 0x2f1401240318346 0xc43b087590e26) (w 0x68c17f802f0a42 0x22841e287eb0746 0x332012c0051106 0x1484395808b0e72))) (q (q (w 0x14c13b8119022e 0xca41d1804b09e2 0xbe0d182ff003e 0x7c401288750fd6) (w 0xa41d18c8f0af2 0x1444188a11086 0x401088a50026 0xd8c0f883de8027)) (q (w 0xf6a010c1a9072a 0x82012cb3f00be 0x1acc35d88cf0e22 0x2ccc66a80251776) (w 0x18aa010c1a90aae 0x3302014c627040e 0x2d4436f8b1d08a2 0x1e6417d82eb06c6)))) (q (q (q (w 0x137c2a387110e02 0x22843fb887500ca 0x674002888309e6 0x22ac2a2888e8063) (w 0x400288830746 0x43455a806a806b 0x52c0a883290456 0x1c3435a8cc914e2)) (q (w 0xd417f837d1416 0xc4456859110ea 0x67445280051106 0xbc4183837c8063) (w 0xfe0ce84f30d6a 0xe740e680e30ae1 0x15e2021c001000a 0x10c455803f156a))) (q (q (w 0x67445287f710ea 0x220c71c803110a2 0x210c3f58141000a 0x2d4a018cc8f0026) (w 0x104c4958a9703de 0x1bc3a0873b0d6a 0x1fdc43a8579156a 0x228401888ad006a)) (q (w 0x38e40ce84f3114a 0x1fac0a080051106 0x123a009c0131086 0xfa2018c14b08a2) (w 0x6417e403f800a 0x1ebc3f481a30a0e 0x7c4454832b0036 0x22744398c350966))))))))) (q (q (q (q (q (q (q (w 0x323c2c7804d0f96 0xfe42ca81d918c2 0x4009803f0746 0x4a00cc013162e) (w 0x163c009401b8b2a 0x12e0ec80128087 0x2274062802f0fd1 0x152403c402f83e2)) (q (w 0x1fa400f83230256 0xfe45fa84b30d0a 0x7c400b87af005e 0x21cc04783590096) (w 0x1343e588411102 0x64312801b0086 0x5e009854f000a 0x1c6c02f88d107bd))) (q (q (w 0x660d484ef08a6 0x9200dc0050801 0x1c4435b893319aa 0xb6a00fc1a90e1e) (w 0xd843b083090e06 0x6400f80210012 0x246c283826304ce 0x1bc0d4832b0e0e)) (q (w 0x3ba004c00103e2 0x76400488a90a92 0x229c2ca8873113a 0x1444083a3142a) (w 0x1b5c2fc40098002 0x1ae408681110d26 0x289454380310552 0x1bc12f85a90036)))) (q (q (q (w 0x7640f8859510e6 0x229c004884f0cde 0x6600080051102 0x19bc00c81a704bd) (w 0x44538009109e 0x12c51281f68013 0x24278859510e6 0x220464780171082)) (q (w 0x2e540098043000a 0x2852004c0170086 0x1411740138746 0x6600082b8802f) (w 0xaf200dc0010621 0x4079401f8002 0x9600082a08043 0x75a017c0010539))) (q (q (w 0x40f040318002 0x12e00081e28087 0x2842026c001062d 0x445940518002) (w 0x15e000890c80ab 0x2cba02dc0011175 0x4511405d8002 0x18e00083b880bf)) (q (w 0x2ab2032c0010491 0x457c40678002 0x1ae0008b3a80d3 0x2c6a03ac00107e9) (w 0x45ff40778002 0x1ee0008bda80f3 0x34fa03ec0010fe1 0x45c4407f8002))))) (q (q (q (q (w 0x22e00089608103 0x12c2046c00112e1 0x44f140918002 0x25600088308127) (w 0x14fa04cc0010bb1 0x4016409d8002 0x27e0008540805b 0x20a00ac0010029)) (q (w 0x409140838002 0x28e00085448143 0xda000c0010935 0x164444b8671095a) (w 0x5c1d183f90b1e 0x1f3201bcc610012 0xde01b80a58b1e 0x22544468d5d1149))) (q (q (w 0xe8c6308009006e 0x163c44b4037802e 0x4440c40a78012 0x279c2fa87850ec6) (w 0x1fac27f82ff1336 0x100c016885103e2 0x1b417f835c8023 0x1fac191826d033e)) (q (w 0x202429a84430f62 0x21d400888ad0cca 0x100c256859110a2 0x21a008c02d03e2) (w 0x13fc0298941022e 0x228443a87eb04ea 0x7c419585910b1e 0x22b2054c3f908b2)))) (q (q (q (w 0x1ec2055c58f0392 0x2634696842f008e 0x21d445686650a7a 0xd340aa40478b1e) (w 0x12c01e8409012e 0xb8c1df805901e2 0x6c429e8b4f0236 0x12e0f88072807b)) (q (w 0x99c5cc85b305e5 0xd340c740598ee2 0xc400f8225193e 0x9402c8209039a) (w 0x1fc03687b1007a 0x1b3402587850da2 0x3ac1c6838f0d26 0x2494226846f00ca))) (q (q (w 0x116401681f10c4a 0x42c27f83af1142 0x14f40d881170232 0xb8400f402580a6) (w 0x824111808b039a 0x1a4c6268b99044a 0x1b4439c802700ca 0xc8c1928469031e)) (q (w 0x14f463881ff004a 0x42c08c81170362 0x1fac1d7866500a6 0x131448188a1115a) (w 0x2405480ab008e 0x323c1fc845903e2 0xdc2bc80a70022 0x163c4284011802e)))))) (q (q (q (q (q (w 0x46052802d0022 0x12c04380270019 0x7c430780330656 0x45c08c83af08b2) (w 0x4404d400d80a6 0x26461480f0803f 0x4243f4835f1606 0x393444a84c50b2a)) (q (w 0x96016884f0012 0x2d4078802102b9 0x21ca010cb4300f2 0x22340d88021001a) (w 0x22942628e4d004a 0x1f2c016884f003e 0xdc0088895113a 0x3600b8009191e))) (q (q (w 0x2a42004c0090755 0x99c2c484eb09fa 0x83c2fa829916a6 0x1b5c088899f075a) (w 0x24ac46787630096 0x1ad435986b91456 0x164443a8ab500de 0x22843f58e3911c6)) (q (w 0x323c00281f11106 0x4619581410b1e 0x163c00880351159 0x340088578803f) (w 0x3641e3804a8023 0x1acc1c980e30002 0x238c27f8d4d156a 0x144c11287eb1c72)))) (q (q (q (w 0x19942c8887500de 0x4444188a1115a 0x142c78579003e 0x600680090282) (w 0x220c44780e10fd5 0x21d2008c00503b2 0x16442c7888f101e 0x600680010022)) (q (w 0x83c0cc81f5113d 0x1b6c3b18ab515a6 0x2f843a187390d7a 0x228416285f70532) (w 0x4643a81f100de 0xe4c1b586cd00fd 0x1b5c35d84771a16 0x1bec37f87011256))) (q (q (w 0x1c03f401f80de 0x1a4437386c90332 0x1bc569820f044e 0x107c5a9400783e2) (w 0x1aec5f08d0b0be6 0x1b4436c892b0ec6 0xcbc19880070da6 0x38e427f801f0022)) (q (w 0x228464781f10fd6 0x122443a80611156 0x5042bc800110a2 0x163c0028883001a) (w 0x6c57940078012 0x22b429a84230502 0x242c78851000e 0x203c17440078002))))) (q (q (q (q (w 0x104428884b03b2 0x340048001000e 0x26a003c76f0003 0xea402540118002) (w 0x54408586b3093a 0x1fa4061819b1456 0x12ac00dc1f10282 0x440378537114a)) (q (w 0x2204004800710e6 0xcac00680050002 0x213c54f88a4800f 0x1e0008009000e) (w 0x213c03783230035 0x2a7c0ec844310e6 0x198429a85950956 0x3400388a9114a))) (q (q (w 0x1400088810012 0x229401188ae800f 0x340008007111a 0x1a5c0f9807e8003) (w 0x13a401440078d9e 0x1a004c77307b6 0x210a003c0e501ae 0x600088410b1e)) (q (w 0x1a5c5c78d7b1979 0x244ec840e801b 0xe4c1c7800d07b6 0x183c01983b7054e) (w 0x2da006c06f08b2 0x3722008c21f07e6 0x39422c80070e8a 0x44004400781ae)))) (q (q (q (w 0x318400982348013 0x4e00288828023 0x18c02880430af5 0x121c03e87350106) (w 0x2c9403a401b8002 0x284256808309ee 0x121c017807d0e6a 0x7e33880850002)) (q (w 0x38e43f5804f1569 0x1f3443a806f10ce 0xe5400a83190b22 0x22ac00d88970002) (w 0x22b200dc8a5002e 0x6c45288ab0146 0x861a780708037 0x3c2fe843d07cd))) (q (q (w 0x16d43388cd715b6 0x8e01c8b30801f 0x1ec402681b50041 0xc64130826d001e) (w 0x8a007c001027a 0x13404980750056 0x79c0e680890436 0x1b5c0078a7b1b3a)) (q (w 0x1f3443a8ab50d72 0x7c2c88e39010a 0x229445586710b6a 0x400a802f000a) (w 0x3e18c801b002e 0xbc03e84f719f5 0x395400b401b8002 0x2e744d1401f801e))))))) (q (q (q (q (q (w 0x3c0008015003e 0x3e000802f189e 0x3c456807b0001 0x7e0638bb8801f) (w 0x402a83490139 0x8e0028b188043 0x84011858f003d 0x15c04080690402)) (q (w 0x3c1ac8319027a 0x2c64100401f8002 0x4f402b808100d2 0x860008319000a) (w 0x20c00d85670425 0x4017807d025a 0x7c2558a8f0042 0xc64000800f0016))) (q (q (w 0x34417380188017 0x2854005888e801f 0x3c4e1400b8016 0xbc29181df09e2) (w 0x3e1d1860f0002 0x80200dc0d11cd5 0xd3c02482d714d2 0x6c00c805f02b2)) (q (w 0x3c1d587bf0362 0x541ac8319005e 0x1f422c80450746 0x17445640198002) (w 0x400b87cd0032 0x103c3f940178016 0x1af4465872310a6 0x243c787850f16)))) (q (q (q (w 0xebc00680d7000e 0x1164019831900de 0x2ad2003c3a30c1e 0x6242c887430d7a) (w 0x4c4528e390fd6 0x5418c80170282 0xfc004c00b0002 0x4e2c78008801b)) (q (w 0x4b461e81b10425 0x1c3e5807d098a 0x3c44a859510e6 0xbc009889d10c6) (w 0x340008009002a 0x79402d40078016 0x22a400e83530006 0x3402280070026))) (q (q (w 0xc64000802f0016 0xb4428400386b2 0x223a003c0030f9a 0x4160885100d6) (w 0xc42840098006 0x225c3ee800e8017 0x2c00480070082 0x3645280051106)) (q (w 0x146c22383710321 0x1fac0b784ff0f26 0x88412a8a3b1c72 0x4cc100806704ae) (w 0x24a40468ad711ee 0x220c008800d115a 0x121c0058091012a 0x1400381410012))))) (q (q (w 0xc18c8001005e 0xc427858f000f 0x163c59c888c8007 0x401780070006) (w 0x2e33d833c8013 0x2254061808f156d 0x42c2c78881115e 0x4016803b013e)) (w 0x140048003000e 0xb44100824d0016 0xc048809500ee 0x40178319000e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h51 h56 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z985 u115 115),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z181,(R Z4120 u56 56),Z181,Z181⟩,Z1223,(R Z2167 u122 122),Z3312⟩,⟨(R Z506 u78 78),Z1517,Z2349,Z3578⟩,⟨(R u79 Z757 79),(R u37 (R u1 Z1672 1) 37),(R u116 (R u114 Z2583 114) 116),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4032,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R u121 Z3144 121)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4156 u60 60),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u121 Z1271 121),Z2250,Z3337⟩,⟨(R u79 Z539 79),(R Z1552 u78 78),Z2387,Z3653⟩,⟨Z792,Z1756,(R u37 (R u21 Z2710 21) 37),Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4061 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1128,Z2047,(R (R Z3232 u59 59) u64 64)⟩,⟨Z406,Z1341,Z2266,Z3447⟩,⟨Z565,Z1586,(R u79 Z2421 79),Z3713⟩,⟨(R Z829 u78 78),(R Z1814 u115 115),(R u114 Z2796 114),Z3928⟩⟩,⟨⟨⟨Z151,Z4086,Z151,Z151⟩,Z1182,(R u57 Z2080 57),Z3296⟩,⟨Z472,(R u85 Z1481 85),Z2329,Z3522⟩,⟨(R Z616 u92 92),(R (R Z1629 u28 28) u64 64),Z2463,Z3764⟩,⟨(R u114 Z927 114),(R u101 Z1891 101),Z2893,(R Z3949 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1940 101),(R u116 Z3095 116)⟩,⟨⟨Z187,Z4124,Z187,Z187⟩,Z1227,Z2188,Z3318⟩,⟨(R Z511 u78 78),Z1525,Z2366,Z3613⟩,⟨(R u79 Z769 79),(R u101 (R u65 Z1698 65) 101),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z334 79),(R Z4164 u56 56),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2254,Z3372⟩,⟨(R u79 Z544 79),Z1558,Z2399,Z3660⟩,⟨Z796,Z1765,(R u101 (R u85 Z2736 85) 101),Z3906⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2053,(R Z3237 u59 59)⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),Z2270,Z3488⟩,⟨(R Z587 u44 44),(R u79 Z1591 79),(R u79 Z2427 79),Z3719⟩,⟨(R u85 (R u65 Z873 65) 85),Z1822,Z2803,Z3935⟩⟩,⟨⟨⟨Z158,(R Z4098 u60 60),Z158,Z158⟩,Z1194,(R u121 Z2102 121),Z3300⟩,⟨Z476,Z1501,Z2335,Z3546⟩,⟨(R u79 Z656 79),Z1641,Z2474,Z3789⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),(R u116 Z2903 116),(R (R Z3957 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),(R u57 Z3111 57)⟩,⟨⟨Z193,Z4135,Z193,Z193⟩,Z1235,(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨Z520,Z1537,(R Z2377 u78 78),Z3618⟩,⟨(R u79 Z774 79),Z1725,(R u116 (R u114 Z2685 114) 116),Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z2016,Z3194⟩,⟨(R u79 Z346 79),(R (R Z1312 u28 28) u58 58),Z2258,Z3428⟩,⟨Z548,Z1571,(R u79 Z2412 79),Z3668⟩,⟨(R u79 Z810 79),Z1774,(R (R Z2775 u50 50) u56 56),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4076 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),Z2060,(R Z3260 u123 123)⟩,⟨Z459,(R (R Z1389 u92 92) u123 123),(R u37 Z2278 37),Z3508⟩,⟨(R (R Z591 u28 28) u44 44),Z1597,Z2444,Z3735⟩,⟨Z895,(R (R Z1843 u44 44) u52 52),(R Z2830 u56 56),Z3939⟩⟩,⟨⟨⟨Z163,Z4105,Z163,Z163⟩,(R Z1206 u56 56),(R (R Z2140 u44 44) u58 58),Z3304⟩,⟨Z481,Z1507,Z2341,Z3566⟩,⟨Z683,Z1648,Z2485,Z3816⟩,⟨(R u51 Z945 51),(R u37 Z1908 37),(R u57 Z2925 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨⟨Z286,Z4139,Z286,Z286⟩,(R u57 Z1248 57),(R Z2219 u123 123),Z3328⟩,⟨Z532,(R Z1547 u78 78),(R Z2381 u78 78),Z3635⟩,⟨Z788,(R u114 Z1752 114),(R u116 (R u114 Z2689 114) 116),Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4053,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R Z2035 u56 56),(R Z3207 u122 122)⟩,⟨Z402,(R (R Z1337 u92 92) u122 122),Z2262,Z3436⟩,⟨(R u79 Z555 79),(R u79 Z1582 79),Z2416,Z3707⟩,⟨Z820,Z1796,(R u114 Z2792 114),Z3923⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u85 Z1169 85),(R u57 Z2067 57),Z3292⟩,⟨Z465,(R Z1393 u123 123),Z2299,Z3514⟩,⟨(R Z612 u92 92),Z1606,(R Z2459 u64 64),Z3759⟩,⟨Z920,Z1866,(R Z2855 u115 115),(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z175,Z4113,Z175,Z175⟩,Z1218,Z2156,Z3308⟩,⟨Z499,Z1513,Z2345,Z3572⟩,⟨Z694,Z1656,(R u116 (R u114 Z2568 114) 116),Z3830⟩,⟨Z967,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z182,(R Z4121 u60 60),Z182,Z182⟩,Z1224,(R Z2168 u122 122),Z3313⟩,⟨(R Z507 u78 78),Z1518,Z2356,Z3579⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2592 114) u122 122),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3155⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4157 u60 60),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1274 121),Z2251,Z3339⟩,⟨Z541,Z1553,Z2388,Z3654⟩,⟨Z793,(R u114 Z1757 114),(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4062 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2048,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u1 Z408 1),Z1358,Z2267,Z3452⟩,⟨Z566,(R u79 Z1587 79),(R u79 Z2424 79),Z3715⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1815 u115 115),(R u114 Z2797 114),Z3929⟩⟩,⟨⟨⟨Z155,(R Z4095 u56 56),Z155,Z155⟩,Z1187,(R u121 Z2093 121),Z3297⟩,⟨Z473,(R u85 Z1487 85),Z2330,Z3524⟩,⟨(R Z617 u92 92),(R (R Z1631 u28 28) u64 64),Z2467,Z3784⟩,⟨(R u114 Z929 114),(R u101 Z1894 101),Z2894,(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1012 u52 52),(R u101 Z1941 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z190,Z4128,Z190,Z190⟩,Z1228,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨Z512,Z1527,Z2367,Z3614⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1703 65) 101),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1079 21),(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z335 79),(R Z4165 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1309 u28 28),Z2255,Z3412⟩,⟨(R u79 Z545 79),Z1560,(R Z2406 u15 15),Z3661⟩,⟨Z797,Z1770,(R u101 (R u85 Z2742 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2054,Z3247⟩,⟨(R u65 Z449 65),(R (R Z1366 u28 28) u59 59),Z2271,Z3491⟩,⟨(R (R Z588 u28 28) u44 44),Z1592,(R u79 Z2428 79),Z3721⟩,⟨(R u85 (R u65 Z875 65) 85),Z1831,Z2806,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z159,Z4102,Z159,Z159⟩,Z1196,(R u121 Z2106 121),Z3301⟩,⟨Z477,Z1503,Z2336,Z3550⟩,⟨(R u79 Z657 79),Z1642,Z2482,Z3791⟩,⟨Z942,Z1905,Z2909,(R (R Z3958 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u116 Z1025 116),(R u37 Z1960 37),(R u57 Z3112 57)⟩,⟨⟨Z247,Z4136,Z247,Z247⟩,(R u57 Z1239 57),Z2203,Z3325⟩,⟨Z521,Z1539,(R Z2378 u78 78),Z3619⟩,⟨(R u79 Z775 79),Z1727,(R u116 (R u114 Z2686 114) 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4049,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),Z2020,Z3200⟩,⟨(R Z349 u69 69),(R (R Z1314 u28 28) u58 58),Z2259,Z3432⟩,⟨(R u79 Z550 79),(R Z1577 u15 15),Z2413,Z3670⟩,⟨(R u79 Z811 79),(R u51 Z1775 51),(R (R Z2776 u50 50) u56 56),(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),Z2062,(R Z3262 u123 123)⟩,⟨Z460,(R (R Z1390 u92 92) u123 123),(R u37 Z2285 37),Z3509⟩,⟨Z592,(R u79 Z1598 79),(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z897,(R (R Z1844 u44 44) u52 52),Z2840,(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4110 u56 56),Z172,Z172⟩,Z1213,(R (R Z2141 u44 44) u58 58),Z3305⟩,⟨Z488,Z1510,Z2342,Z3568⟩,⟨Z684,(R Z1653 u92 92),Z2486,Z3817⟩,⟨(R u51 Z946 51),(R u37 Z1910 37),(R u57 Z2926 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z289,Z4140,Z289,Z289⟩,(R u57 Z1251 57),(R Z2220 u123 123),Z3331⟩,⟨(R Z533 u15 15),(R Z1549 u78 78),Z2382,Z3639⟩,⟨Z789,Z1753,(R u116 Z2690 116),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),Z2042,(R Z3209 u122 122)⟩,⟨Z403,(R (R Z1338 u92 92) u122 122),Z2263,Z3437⟩,⟨(R u79 Z556 79),Z1583,(R u79 Z2417 79),Z3708⟩,⟨Z821,Z1800,Z2793,Z3924⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u85 Z1170 85),(R u57 Z2070 57),Z3293⟩,⟨Z466,(R u21 Z1449 21),(R u101 Z2304 101),Z3515⟩,⟨Z613,Z1609,(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R Z2858 u115 115),(R Z3946 u78 78)⟩⟩,⟨⟨⟨Z176,Z4114,Z176,Z176⟩,Z1219,Z2161,Z3309⟩,⟨Z500,Z1514,Z2346,Z3574⟩,⟨Z695,(R Z1657 u92 92),(R u116 (R u114 Z2571 114) 116),Z3833⟩,⟨Z970,Z1931,(R u121 Z2939 121),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4009 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨Z184,Z4122,Z184,Z184⟩,Z1225,(R Z2169 u122 122),Z3314⟩,⟨(R Z508 u78 78),Z1519,Z2358,Z3602⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1678 1) 37),(R u51 Z2613 51),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u101 Z1996 101),Z3158⟩,⟨⟨(R u79 Z331 79),(R (R Z4162 u56 56) u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1277 121),Z2252,Z3341⟩,⟨Z542,Z1554,Z2390,Z3656⟩,⟨Z794,(R u114 Z1758 114),(R u37 (R u21 Z2719 21) 37),Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z2051,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R (R Z1363 u28 28) u59 59),Z2268,Z3454⟩,⟨Z567,Z1588,Z2425,Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,(R u114 Z2798 114),Z3930⟩⟩,⟨⟨⟨Z156,(R Z4096 u56 56),Z156,Z156⟩,Z1188,(R u121 Z2096 121),Z3298⟩,⟨Z474,(R u85 Z1490 85),Z2332,Z3525⟩,⟨Z618,(R (R Z1632 u28 28) u64 64),Z2468,Z3786⟩,⟨Z930,(R u101 Z1895 101),(R u116 Z2897 116),(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1013 u28 28) u52 52),Z1957,Z3105⟩,⟨⟨Z191,(R Z4129 u56 56),Z191,Z191⟩,Z1229,(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨Z515,Z1530,Z2369,Z3615⟩,⟨(R u79 Z772 79),Z1712,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),Z2009,(R Z3183 u58 58)⟩,⟨⟨(R u79 Z343 79),(R Z4166 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1310 u28 28) u58 58),Z2256,Z3424⟩,⟨Z546,Z1562,Z2409,Z3663⟩,⟨(R u79 Z808 79),(R u51 Z1771 51),(R u101 (R u85 Z2746 85) 101),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),Z2056,(R Z3258 u123 123)⟩,⟨(R u65 Z450 65),(R Z1367 u59 59),Z2273,Z3495⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1595 79),Z2429,Z3722⟩,⟨Z883,(R (R Z1839 u44 44) u52 52),(R u51 Z2823 51),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,Z1199,Z2117,Z3302⟩,⟨Z478,Z1504,Z2339,Z3563⟩,⟨(R u79 Z660 79),Z1646,Z2483,Z3792⟩,⟨(R u51 Z943 51),(R u37 Z1906 37),(R u57 Z2923 57),(R Z3959 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1036 u92 92),(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨(R Z270 u5 5),(R Z4137 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),Z2205,Z3326⟩,⟨Z522,Z1541,(R Z2379 u78 78),Z3620⟩,⟨(R u79 Z776 79),(R Z1735 u50 50),(R u116 (R u114 Z2687 114) 116),Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z2022,(R Z3205 u122 122)⟩,⟨Z353,Z1331,Z2260,Z3433⟩,⟨(R u79 Z551 79),(R Z1579 u15 15),Z2414,Z3672⟩,⟨(R u79 Z812 79),(R u51 Z1782 51),(R u114 Z2790 114),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),Z2063,(R Z3263 u123 123)⟩,⟨Z462,(R (R Z1391 u92 92) u123 123),(R u37 Z2287 37),Z3510⟩,⟨Z598,(R u79 Z1599 79),(R Z2457 u44 44),Z3756⟩,⟨(R Z906 u50 50),(R u116 Z1854 116),Z2841,(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z173,(R Z4111 u60 60),Z173,Z173⟩,Z1216,(R Z2142 u58 58),Z3306⟩,⟨Z489,Z1511,Z2343,Z3569⟩,⟨Z688,(R Z1654 u92 92),Z2487,Z3820⟩,⟨(R u51 Z954 51),(R u37 Z1911 37),(R u57 Z2927 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4030 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨⟨Z292,(R Z4154 u56 56),Z292,Z292⟩,(R u121 Z1265 121),(R Z2221 u123 123),Z3333⟩,⟨(R Z534 u15 15),(R Z1550 u78 78),Z2383,Z3641⟩,⟨Z790,(R u114 Z1754 114),(R u116 Z2692 116),Z3895⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,(R u85 Z1111 85),Z2045,(R Z3210 u122 122)⟩,⟨Z404,(R Z1339 u122 122),Z2264,Z3439⟩,⟨(R u79 Z557 79),Z1584,(R u79 Z2418 79),Z3710⟩,⟨Z822,Z1809,Z2794,Z3925⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,(R u85 Z1171 85),(R u57 Z2074 57),Z3294⟩,⟨Z470,(R u21 Z1452 21),(R u101 Z2320 101),Z3517⟩,⟨(R Z614 u92 92),(R Z1627 u28 28),(R (R Z2461 u44 44) u64 64),Z3762⟩,⟨Z923,(R u101 Z1889 101),(R u116 Z2886 116),(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z178,Z4115,Z178,Z178⟩,Z1220,(R Z2164 u122 122),Z3310⟩,⟨Z501,Z1515,Z2347,Z3575⟩,⟨Z697,(R Z1658 u92 92),(R u116 (R u114 Z2579 114) 116),Z3854⟩,⟨Z979,(R u101 Z1932 101),(R u121 Z2940 121),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z185,Z4123,Z185,Z185⟩,Z1226,Z2170,Z3317⟩,⟨(R Z510 u78 78),Z1520,Z2361,Z3610⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1692 65) 101),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z332,(R Z4163 u56 56),Z332,Z332⟩,Z1282,Z2253,Z3351⟩,⟨(R u79 Z543 79),Z1557,Z2394,Z3658⟩,⟨Z795,Z1760,(R u37 (R u21 Z2720 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),Z2052,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z417 1),(R (R Z1364 u28 28) u59 59),Z2269,Z3458⟩,⟨(R Z586 u28 28),(R u79 Z1589 79),(R u79 Z2426 79),Z3718⟩,⟨(R u85 (R u65 Z868 65) 85),Z1819,Z2799,Z3931⟩⟩,⟨⟨⟨Z157,(R Z4097 u60 60),Z157,Z157⟩,Z1193,(R u121 Z2100 121),Z3299⟩,⟨Z475,Z1500,Z2333,Z3545⟩,⟨(R (R Z644 u5 5) u15 15),Z1634,Z2471,Z3787⟩,⟨Z936,(R u101 Z1898 101),(R u116 Z2902 116),(R Z3952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u52 52),Z1958,(R u57 Z3106 57)⟩,⟨⟨Z192,(R Z4130 u60 60),Z192,Z192⟩,Z1231,(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨Z516,Z1533,Z2372,Z3616⟩,⟨(R u79 Z773 79),Z1723,(R u116 (R u114 Z2684 114) 116),Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),Z2011,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4167,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1311 u28 28) u58 58),Z2257,Z3427⟩,⟨Z547,Z1566,Z2411,Z3665⟩,⟨(R u79 Z809 79),(R u51 Z1773 51),Z2753,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4075 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2057,(R Z3259 u123 123)⟩,⟨Z455,Z1381,Z2274,Z3496⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1596 79),Z2435,Z3724⟩,⟨Z894,(R (R Z1842 u44 44) u52 52),(R u51 Z2824 51),Z3938⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,(R Z1205 u56 56),(R (R Z2138 u44 44) u58 58),Z3303⟩,⟨Z480,Z1506,Z2340,Z3564⟩,⟨(R (R Z669 u69 69) u78 78),Z1647,Z2484,Z3810⟩,⟨Z944,(R u37 Z1907 37),(R u57 Z2924 57),(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨⟨Z285,(R Z4138 u60 60),Z285,Z285⟩,(R u57 Z1245 57),(R Z2217 u123 123),Z3327⟩,⟨Z528,Z1544,(R Z2380 u78 78),Z3632⟩,⟨Z777,(R Z1737 u50 50),(R u116 (R u114 Z2688 114) 116),Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),Z2029,(R Z3206 u122 122)⟩,⟨Z400,(R (R Z1336 u92 92) u122 122),Z2261,Z3434⟩,⟨Z554,Z1580,(R u79 Z2415 79),Z3689⟩,⟨(R u79 Z813 79),(R u51 Z1785 51),(R u114 Z2791 114),Z3922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),Z2064,Z3291⟩,⟨Z463,(R (R Z1392 u92 92) u123 123),(R u37 Z2291 37),Z3512⟩,⟨Z604,Z1601,(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨(R Z908 u50 50),(R u116 Z1860 116),Z2842,(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z174,Z4112,Z174,Z174⟩,Z1217,(R (R Z2143 u44 44) u58 58),Z3307⟩,⟨Z495,Z1512,Z2344,Z3570⟩,⟨Z692,(R Z1655 u92 92),Z2488,Z3823⟩,⟨(R u51 Z956 51),(R u37 Z1912 37),(R u57 Z2928 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4031 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4155 u56 56),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u121 Z1268 121),(R Z2222 u123 123),Z3335⟩,⟨(R Z538 u15 15),(R Z1551 u78 78),Z2385,Z3652⟩,⟨Z791,(R u114 Z1755 114),(R u116 (R Z2698 u115 115) 116),(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u85 Z1112 85),Z2046,Z3211⟩,⟨Z405,(R (R Z1340 u92 92) u122 122),Z2265,Z3446⟩,⟨Z558,(R u79 Z1585 79),Z2420,Z3712⟩,⟨Z823,(R Z1812 u115 115),Z2795,Z3927⟩⟩,⟨⟨⟨Z150,Z4085,Z150,Z150⟩,Z1180,(R u57 Z2076 57),Z3295⟩,⟨Z471,(R u85 Z1475 85),Z2325,Z3521⟩,⟨(R Z615 u92 92),(R (R Z1628 u28 28) u64 64),Z2462,Z3763⟩,⟨(R u114 Z924 114),(R u101 Z1890 101),(R u116 Z2890 116),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z179,Z4119,Z179,Z179⟩,Z1222,(R Z2166 u122 122),Z3311⟩,⟨Z505,Z1516,Z2348,Z3577⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1666 1) 37),(R u116 (R u114 Z2580 114) 116),Z3861⟩,⟨(R Z984 u115 115),(R u101 Z1933 101),(R u121 Z2941 121),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
