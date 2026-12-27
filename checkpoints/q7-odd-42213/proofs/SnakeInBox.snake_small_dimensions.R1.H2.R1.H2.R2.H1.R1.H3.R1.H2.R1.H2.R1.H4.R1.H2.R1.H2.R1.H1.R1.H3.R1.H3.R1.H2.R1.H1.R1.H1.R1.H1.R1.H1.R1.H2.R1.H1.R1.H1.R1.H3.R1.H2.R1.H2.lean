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
private def s2614025 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 139101174472877) (lf 811059) (lf 141838207991812)) (node (lf 10182836929063844724740) (lf 4765294601) (lf 3383707) (lf 10182836929063844724740)) (node (lf 53330676293657) (lf 1531270608053633044) (lf 3473749) (lf 53330676293657)) (node (lf 4362477615) (lf 123710025195735) (lf 105563317338136) (lf 4362477615))) (node (node (lf 7231862348606289805445) (lf 12953575611) (lf 17114816731) (lf 7231862348606289805445)) (node (lf 30238247673863) (lf 14832771277) (lf 3424553) (lf 30238247673863)) (node (lf 3557072901) (lf 999917878962077846) (lf 3490145) (lf 3557072901)) (node (lf 3691405331) (lf 1585320401457348640) (lf 116560312827956) (lf 3691405331))) (node (node (lf 1140924423) (lf 35738356260897) (lf 1720444884831944766) (lf 1140924423)) (node (lf 12282159251) (lf 16040845519) (lf 3359031) (lf 12282159251)) (node (lf 162730271342600) (lf 9224371956933029675162) (lf 3482023) (lf 162730271342600)) (node (lf 1499191) (lf 7449665575) (lf 138552693194836) (lf 1499191))) (node (node (lf 9731956871) (lf 5704818693) (lf 141304224555201) (lf 9731956871)) (node (lf 7969714099905612644488) (lf 123159329734800) (lf 3227973) (lf 7969714099905612644488)) (node (lf 15906250925) (lf 139103322218709) (lf 3408255) (lf 15906250925)) (node (lf 16845873339) (lf 909359) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 9798992004) (lf 1135011022429913260) (lf 2056403) (lf 9798992004)) (node (lf 117110136283283) (lf 180325276237832) (lf 3375385) (lf 117110136283283)) (node (lf 10805780625) (lf 972894631594852500) (lf 3408215) (lf 10805780625)) (node (lf 4362477585) (lf 15101321431) (lf 138548666662936) (lf 4362477585))) (node (node (lf 4764917767) (lf 140200686117047) (lf 1711436586065690684) (lf 4764917767)) (node (lf 47832446984199) (lf 8707854109071898083468) (lf 3162411) (lf 47832446984199)) (node (lf 12148056197) (lf 119311441764505) (lf 3408231) (lf 12148056197)) (node (lf 12550856883) (lf 141302345490593) (lf 105565330604086) (lf 12550856883))) (node (node (lf 1677795333) (lf 1441187618913386528) (lf 1153061709118554334) (lf 1677795333)) (node (lf 14429642887) (lf 6510223439) (lf 3506487) (lf 14429642887)) (node (lf 163831125229612) (lf 68725718605909) (lf 3252619) (lf 163831125229612)) (node (lf 1396146124410372118) (lf 196819963920422) (lf 138553498501216) (lf 1396146124410372118))) (node (node (lf 927837190414786694) (lf 14295801989) (lf 3187075) (lf 927837190414786694)) (node (lf 972865490711117960) (lf 5704933395) (lf 3457353) (lf 972865490711117960)) (node (lf 7449468967) (lf 1135030266232520916) (lf 3539327) (lf 7449468967)) (node (lf 68723839311931) (lf 7449976913) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 2483200005) (lf 35738356211759) (lf 2097368) (lf 2483200005)) (node (lf 117110136283269) (lf 1794253) (lf 3490073) (lf 117110136283269)) (node (lf 15100813457) (lf 1540282755446358086) (lf 3539287) (lf 15100813457)) (node (lf 106114751783057) (lf 14967070935) (lf 1572928) (lf 106114751783057))) (node (node (lf 11208302727) (lf 12819325111) (lf 1153060609606910172) (lf 11208302727)) (node (lf 100615582834835) (lf 7449731087) (lf 3309867) (lf 100615582834835)) (node (lf 3691307015) (lf 15101272277) (lf 3539303) (lf 3691307015)) (node (lf 1387141674136125476) (lf 9445746397716005191840) (lf 139650191573046) (lf 1387141674136125476))) (node (node (lf 204809) (lf 869299194305052832) (lf 1148555359906676926) (lf 204809)) (node (lf 18143619768341) (lf 794705) (lf 3375425) (lf 18143619768341)) (node (lf 12483674284) (lf 68725718556749) (lf 3375485) (lf 12483674284)) (node (lf 104465887019174) (lf 1639378441399271468) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 14161240211) (lf 712775) (lf 3260675) (lf 14161240211)) (node (lf 14966841505) (lf 14698586323) (lf 3244363) (lf 14966841505)) (node (lf 12819226791) (lf 1826911) (lf 105562780467216) (lf 12819226791)) (node (lf 68723839311917) (lf 202317522370608) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 11074084997) (lf 69823216672815) (lf 8523833435) (lf 11074084997)) (node (lf 954862087250813060) (lf 6241787981) (lf 3178789) (lf 954862087250813060)) (node (lf 123708011454617) (lf 122610110881943) (lf 3375457) (lf 123708011454617)) (node (lf 3691421747) (lf 17114587343) (lf 2064508) (lf 3691421747))) (node (node (lf 11208417415) (lf 140200551833775) (lf 2089087) (lf 11208417415)) (node (lf 14429659287) (lf 16040730831) (lf 3424565) (lf 14429659287)) (node (lf 3691307015) (lf 1008925627905638552) (lf 3375473) (lf 3691307015)) (node (lf 103366241173668) (lf 1941701) (lf 138551351017536) (lf 103366241173668))) (node (node (lf 83572548509830) (lf 1153027620231053472) (lf 17249067233) (lf 83572548509830)) (node (lf 1261025489527685128) (lf 123709085573265) (lf 3506497) (lf 1261025489527685128)) (node (lf 7315234853) (lf 123709890978005) (lf 3473789) (lf 7315234853)) (node (lf 855784546461073558) (lf 139104127393965) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 29138736029701) (lf 5839052807) (lf 3416479) (lf 29138736029701)) (node (lf 999903581216882830) (lf 1744981) (lf 3359055) (lf 999903581216882830)) (node (lf 16040452239) (lf 69825498701911) (lf 139647641436176) (lf 16040452239)) (node (lf 139101174472891) (lf 1007715) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1106053) (lf 139100905971885) (lf 679987) (lf 1106053)) (node (lf 10182981059645083369476) (lf 5436383241) (lf 3178773) (lf 10182981059645083369476)) (node (lf 53330676293649) (lf 1531274456545656852) (lf 3490133) (lf 53330676293649)) (node (lf 4362477613) (lf 140202833862875) (lf 116558433779736) (lf 4362477613))) (node (node (lf 1543577607) (lf 140200686117051) (lf 17114816699) (lf 1543577607)) (node (lf 47830433718279) (lf 14832738501) (lf 3457321) (lf 47830433718279)) (node (lf 1315079681447600132) (lf 999917328870719638) (lf 3514795) (lf 1315079681447600132)) (node (lf 12282405043) (lf 1585320401457250336) (lf 123157382692916) (lf 12282405043))) (node (node (lf 1677795335) (lf 1441187619047702576) (lf 1720444884026638398) (lf 1677795335)) (node (lf 14429642899) (lf 16040714383) (lf 3408183) (lf 14429642899)) (node (lf 162730942447624) (lf 1810525) (lf 3506545) (lf 162730942447624)) (node (lf 34638307581975) (lf 196819964149830) (lf 139652204838996) (lf 34638307581975))) (node (node (lf 11745239183) (lf 1459212463857246212) (lf 17248821441) (lf 11745239183)) (node (lf 972865490711134356) (lf 1728595) (lf 3375433) (lf 972865490711134356)) (node (lf 12684992677) (lf 139103322218701) (lf 3441023) (lf 12684992677)) (node (lf 12819325083) (lf 8523735119) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 1089541) (lf 1564735) (lf 2056371) (lf 1089541)) (node (lf 99516071190661) (lf 180325276221448) (lf 3408153) (lf 99516071190661)) (node (lf 12953329817) (lf 990910679573102740) (lf 3424599) (lf 12953329817)) (node (lf 532529) (lf 15101321423) (lf 139648178307096) (lf 532529))) (node (node (lf 4765048839) (lf 12953575599) (lf 1711436586065559612) (lf 4765048839)) (node (lf 10256632912558071889926) (lf 6376005711) (lf 3195179) (lf 10256632912558071889926)) (node (lf 1368103) (lf 15101272279) (lf 3424615) (lf 1368103)) (node (lf 12282388627) (lf 123709890961569) (lf 116560447045686) (lf 12282388627))) (node (node (lf 73733) (lf 106115691421873) (lf 1153061709118554302) (lf 73733)) (node (lf 14429905047) (lf 6510223437) (lf 3522871) (lf 14429905047)) (node (lf 1433773) (lf 53332555767885) (lf 3449251) (lf 1433773)) (node (lf 1396149973036613654) (lf 1941613) (lf 139653010145376) (lf 1396149973036613654))) (node (node (lf 1543675923) (lf 1630279) (lf 3195139) (lf 1543675923)) (node (lf 14698373275) (lf 6107619411) (lf 3490121) (lf 14698373275)) (node (lf 11879702695) (lf 1135030266232520908) (lf 83572547584016) (lf 11879702695)) (node (lf 68723570860085) (lf 7449976881) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 4630683653) (lf 69823350956087) (lf 8523849851) (lf 4630683653)) (node (lf 810731505810817156) (lf 1794255) (lf 3522841) (lf 810731505810817156)) (node (lf 15101075617) (lf 1540282755446358038) (lf 3178845) (lf 15101075617)) (node (lf 106114751766673) (lf 140202699579599) (lf 1736788) (lf 106114751766673))) (node (node (lf 13355786375) (lf 140200551866551) (lf 1153060609606910140) (lf 13355786375)) (node (lf 118207768879251) (lf 100949364644900102929432590) (lf 3326251) (lf 118207768879251)) (node (lf 450599) (lf 123709622493337) (lf 3309933) (lf 450599)) (node (lf 1387141674136125460) (lf 9445746397716005126304) (lf 116561118134336) (lf 1387141674136125460))) (node (node (lf 84122371432583) (lf 1153027620231151792) (lf 17249067261) (lf 84122371432583)) (node (lf 13745439023113) (lf 6510223377) (lf 3408193) (lf 13745439023113)) (node (lf 3288703013) (lf 12839366271999406669900) (lf 3391869) (lf 3288703013)) (node (lf 104465887019158) (lf 16980484301) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 1220629) (lf 5839052807) (lf 3293443) (lf 1220629)) (node (lf 855771900466610318) (lf 14295916691) (lf 3260747) (lf 855771900466610318)) (node (lf 11745419407) (lf 53332690034775) (lf 116557896908816) (lf 11745419407)) (node (lf 68723570810925) (lf 1657385143260282928) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 11074183301) (lf 11732696719620923932718) (lf 17114833147) (lf 11074183301)) (node (lf 1237015) (lf 7315529805) (lf 3227941) (lf 1237015)) (node (lf 123708011454609) (lf 999917878962176198) (lf 3408225) (lf 123708011454609)) (node (lf 3959857203) (lf 1843297) (lf 2080894) (lf 3959857203))) (node (node (lf 13355901063) (lf 17114325175) (lf 69826438225983) (lf 13355901063)) (node (lf 100615582834823) (lf 14966972615) (lf 3473717) (lf 100615582834823)) (node (lf 100617059360903) (lf 6376104027) (lf 3408241) (lf 100617059360903)) (node (lf 103366241173652) (lf 1941669) (lf 139650862661696) (lf 103366241173652))) (node (node (lf 83572548509828) (lf 1153027620096835744) (lf 17249067201) (lf 83572548509828)) (node (lf 1261025489527668744) (lf 123709085556881) (lf 3522881) (lf 1261025489527668744)) (node (lf 7315365933) (lf 139103322218715) (lf 3539325) (lf 7315365933)) (node (lf 4228358203) (lf 1957999) (lf 4228358203) (lf 4228358203))) (node (node (lf 46730922074117) (lf 118211393151111) (lf 3449251) (lf 46730922074117)) (node (lf 1318945) (lf 51132995510293) (lf 3375445) (lf 1318945)) (node (lf 1450033) (lf 69825498701903) (lf 1245208) (lf 1450033)) (node (lf 139100906021045) (lf 1007699) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1204357) (lf 864795044787683500) (lf 1666398938913718322) (lf 1204357)) (node (lf 99516071190675) (lf 180325276237892) (lf 3277077) (lf 99516071190675)) (node (lf 1297089471455625232) (lf 990910679573217476) (lf 3539285) (lf 1297089471455625232)) (node (lf 401453) (lf 123710025162959) (lf 117657945423896) (lf 401453))) (node (node (lf 4764803079) (lf 106115691372719) (lf 2072701) (lf 4764803079)) (node (lf 47832447000599) (lf 15906611405) (lf 3506473) (lf 47832447000599)) (node (lf 12148121765) (lf 123709622509781) (lf 3539297) (lf 12148121765)) (node (lf 12550840499) (lf 1585320401323032608) (lf 138550545711156) (lf 12550840499))) (node (node (lf 1677795335) (lf 1441187619047702560) (lf 14093884496544365527102) (lf 1677795335)) (node (lf 118209782145171) (lf 6510223439) (lf 3424567) (lf 118209782145171)) (node (lf 162730942431240) (lf 53332555817045) (lf 3539313) (lf 162730942431240)) (node (lf 1396149973036711974) (lf 196819964149798) (lf 123159664394326) (lf 1396149973036711974))) (node (node (lf 13892706439) (lf 14295867589) (lf 1157564759124213952) (lf 13892706439)) (node (lf 972861642219094152) (lf 5839167571) (lf 3408201) (lf 972861642219094152)) (node (lf 15906349229) (lf 139103053717709) (lf 3473791) (lf 15906349229)) (node (lf 1548349) (lf 8523735087) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 35738356244535) (lf 1728691) (lf 1409359877)) (node (lf 117108257235077) (lf 181425459019852) (lf 3424537) (lf 117108257235077)) (node (lf 15100813465) (lf 1761367) (lf 3473751) (lf 15100813465)) (node (lf 401425) (lf 17114603743) (lf 1474612) (lf 401425))) (node (node (lf 9597689991) (lf 140200686117039) (lf 1711436585126035516) (lf 9597689991)) (node (lf 10256777027746147745798) (lf 5302181903) (lf 3244331) (lf 10256777027746147745798)) (node (lf 3691372583) (lf 123709622509721) (lf 3457383) (lf 3691372583)) (node (lf 1482805) (lf 9445746397716005191888) (lf 123157516910646) (lf 1482805))) (node (node (lf 1677860873) (lf 106115557105825) (lf 1153061709118423230) (lf 1677860873)) (node (lf 118209782145159) (lf 663629) (lf 3277117) (lf 118209782145159)) (node (lf 1532077) (lf 68725987057749) (lf 3187075) (lf 1532077)) (node (lf 11437260579116744491030) (lf 8389501005) (lf 139654889193596) (lf 11437260579116744491030))) (node (node (lf 5570224147) (lf 5839118407) (lf 3227907) (lf 5570224147)) (node (lf 119859250946194) (lf 5839151123) (lf 3539273) (lf 119859250946194)) (node (lf 12819243183) (lf 1135028616763703500) (lf 1179664) (lf 12819243183)) (node (lf 35738221977645) (lf 7315529777) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 8389615707) (lf 4630814725)) (node (lf 954846693886673028) (lf 14631420108) (lf 3211553) (lf 954846693886673028)) (node (lf 106113677861009) (lf 1540278906820018198) (lf 3277149) (lf 106113677861009)) (node (lf 97318457409680) (lf 14967038159) (lf 1753174) (lf 97318457409680))) (node (node (lf 11208351879) (lf 17114325179) (lf 1153060609606779068) (lf 11208351879)) (node (lf 10268893319) (lf 14027448519) (lf 3375413) (lf 10268893319)) (node (lf 319495) (lf 14564368537) (lf 3342701) (lf 319495)) (node (lf 1387137825643986964) (lf 9445746397715736690848) (lf 117660629778496) (lf 1387137825643986964))) (node (node (lf 84122371432581) (lf 1153027620231151776) (lf 141304359002337) (lf 84122371432581)) (node (lf 1261025489527685140) (lf 663569) (lf 3440961) (lf 1261025489527685140)) (node (lf 7315267629) (lf 12839492374438441861196) (lf 3416479) (lf 7315267629)) (node (lf 100617260679318) (lf 16980484269) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 46730922074131) (lf 581639) (lf 3326211) (lf 46730922074131)) (node (lf 999887088542466190) (lf 14698602707) (lf 3293515) (lf 999887088542466190)) (node (lf 16040452263) (lf 69825498701915) (lf 123154966773776) (lf 16040452263)) (node (lf 11658900736126696767532) (lf 202317522141232) (lf 11658900736126696767532) (lf 11658900736126696767532)))) (node (node (node (lf 13221666949) (lf 11732696719070832541742) (lf 16980599003) (lf 13221666949)) (node (lf 30238247673875) (lf 6241755205) (lf 3375401) (lf 30238247673875)) (node (lf 1351717) (lf 999917878962176150) (lf 3440993) (lf 1351717)) (node (lf 3557187603) (lf 53332690051105) (lf 100067638165556) (lf 3557187603))) (node (node (lf 13356032135) (lf 17114325167) (lf 1720444884832075870) (lf 13356032135)) (node (lf 118207768879239) (lf 16040714439) (lf 3506485) (lf 118207768879239)) (node (lf 11678310534) (lf 14967087323) (lf 3441009) (lf 11678310534)) (node (lf 99517749035156) (lf 1613989) (lf 117661971955796) (lf 99517749035156))) (node (node (lf 94567664820356) (lf 1613893) (lf 17249050849) (lf 94567664820356)) (node (lf 119307817394325) (lf 114912791199888) (lf 3547567) (lf 119307817394325)) (node (lf 11879686309) (lf 139103053766869) (lf 3359103) (lf 11879686309)) (node (lf 12819341499) (lf 1040495) (lf 12819341499) (lf 12819341499))) (node (node (lf 46732801155093) (lf 13826056326) (lf 3514795) (lf 46732801155093)) (node (lf 35736342700049) (lf 1531274456545771588) (lf 3391829) (lf 35736342700049)) (node (lf 4362477615) (lf 69825364451415) (lf 98966247473176) (lf 4362477615)) (node (lf 106115557138605) (lf 1007667) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1204359) (lf 1135012671898730668) (lf 2056419) (lf 1204359)) (node (lf 117108257235091) (lf 180324605132808) (lf 3211543) (lf 117108257235091)) (node (lf 1297089473536073744) (lf 990910679573217428) (lf 3359063) (lf 1297089473536073744)) (node (lf 4362477613) (lf 140202833862871) (lf 123155503644696) (lf 4362477613))) (node (node (lf 2617434119) (lf 12953575607) (lf 1711436586065690716) (lf 2617434119)) (node (lf 47832446984211) (lf 15906480269) (lf 3522857) (lf 47832446984211)) (node (lf 11611185285) (lf 14564384981) (lf 3359079) (lf 11611185285)) (node (lf 12148170899) (lf 123710025179297) (lf 139650057355316) (lf 12148170899))) (node (node (lf 73735) (lf 1441187619047604256) (lf 141304358756543) (lf 73735)) (node (lf 12282159239) (lf 663631) (lf 3473719) (lf 12282159239)) (node (lf 385069) (lf 68725987057755) (lf 3359091) (lf 385069)) (node (lf 1396149973036711958) (lf 196819158614054) (lf 139652339056726) (lf 1396149973036711958))) (node (node (lf 13892968591) (lf 13758931077) (lf 3162371) (lf 13892968591)) (node (lf 972865490711134344) (lf 6107603027) (lf 3424585) (lf 972865490711134344)) (node (lf 15906218125) (lf 1008927827197329612) (lf 3506559) (lf 15906218125)) (node (lf 35738222026805) (lf 16040706222) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 4630585349) (lf 69823350956091) (lf 2105561) (lf 4630585349)) (node (lf 117110136316053) (lf 1695949) (lf 3473689) (lf 117110136316053)) (node (lf 12953329809) (lf 52232641372183) (lf 3490135) (lf 12953329809)) (node (lf 4362477585) (lf 140202699612375) (lf 1490998) (lf 4362477585))) (node (node (lf 10134560903) (lf 17114341567) (lf 141304224522429) (lf 10134560903)) (node (lf 10268893331) (lf 7449862223) (lf 3260715) (lf 10268893331)) (node (lf 385063) (lf 14564384921) (lf 3506535) (lf 385063)) (node (lf 33538661720085) (lf 8302034753247350751392) (lf 138550679928886) (lf 33538661720085))) (node (node (lf 139273) (lf 141300197728433) (lf 1153061708313116862) (lf 139273)) (node (lf 1253401) (lf 6510223437) (lf 3277119) (lf 1253401)) (node (lf 1532079) (lf 68725987057741) (lf 3219847) (lf 1532079)) (node (lf 100617327796375) (lf 8389500973) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 10134659219) (lf 647239) (lf 3252619) (lf 10134659219)) (node (lf 14966595735) (lf 14430150867) (lf 3162443) (lf 14966595735)) (node (lf 16040468655) (lf 1135030266232471756) (lf 100065222246416) (lf 16040468655)) (node (lf 68723839311925) (lf 202317522370640) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 10000343173) (lf 69823216705591) (lf 8389615675) (lf 10000343173)) (node (lf 954862087250813074) (lf 5436448837) (lf 3293473) (lf 954862087250813074)) (node (lf 123705863905425) (lf 1540282755446259734) (lf 3318163) (lf 123705863905425)) (node (lf 1466419) (lf 17114587351) (lf 1835104) (lf 1466419))) (node (node (lf 13355835527) (lf 12819292335) (lf 1153060608667254972) (lf 13355835527)) (node (lf 12282175639) (lf 14966989007) (lf 3391797) (lf 12282175639)) (node (lf 3691372583) (lf 15101272217) (lf 3285391) (lf 3691372583)) (node (lf 1387141674136010772) (lf 9445746396616225063072) (lf 123158187999296) (lf 1387141674136010772))) (node (node (lf 79174032212100) (lf 9445602264933595480224) (lf 141304359002305) (lf 79174032212100)) (node (lf 1261021641035644936) (lf 6510223377) (lf 3473729) (lf 1261021641035644936)) (node (lf 4094009381) (lf 12839492372788973043788) (lf 3441021) (lf 4094009381)) (node (lf 104465886920854) (lf 15906480301) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 46732801122323) (lf 5839118407) (lf 3350935) (lf 46732801122323)) (node (lf 999903581619536014) (lf 14430134419) (lf 3342667) (lf 999903581619536014)) (node (lf 16040583343) (lf 53332690001999) (lf 138548129792016) (lf 16040583343)) (node (lf 106115557187765) (lf 202317387923504) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13221798021) (lf 106115691405495) (lf 16980598971) (lf 13221798021)) (node (lf 47830433718291) (lf 7315628109) (lf 3408169) (lf 47830433718291)) (node (lf 3557138469) (lf 972895731106496662) (lf 3473761) (lf 3557138469)) (node (lf 3959873587) (lf 1585320401457348688) (lf 105565196386356) (lf 3959873587))) (node (node (lf 1122313) (lf 1581121) (lf 1720444884832075838) (lf 1122313)) (node (lf 118209782161559) (lf 13893165199) (lf 3522869) (lf 118209782161559)) (node (lf 162730942447652) (lf 14698569883) (lf 3457393) (lf 162730942447652)) (node (lf 103366241058964) (lf 129757540286628) (lf 123159530176596) (lf 103366241058964))) (node (node (lf 112161729937549) (lf 5704884293) (lf 17249050817) (lf 112161729937549)) (node (lf 720660063086346376) (lf 123159329751184) (lf 3178821) (lf 720660063086346376)) (node (lf 12685025453) (lf 123709890928845) (lf 3383707) (lf 12685025453)) (node (lf 12685107355) (lf 909391) (lf 12685107355) (lf 12685107355))) (node (node (lf 46732801122309) (lf 5436399685) (lf 3547567) (lf 46732801122309)) (node (lf 53328528744465) (lf 1531274456545771540) (lf 3424597) (lf 53328528744465)) (node (lf 401455) (lf 69825364418639) (lf 100065759117336) (lf 401455)) (node (lf 139101174472885) (lf 811091) (lf 139101174472885) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14722e7c2710621 0x174e24685d18a96 0xc4a2eac1a303a5 0xfec17e45d785ca) (w 0x8b40a845d9884e 0xfec22042238446 0x177603e81b28bb7 0xe4c18d45df8332)) (q (w 0x178e2af85068bc3 0x157c26045e589c6 0x154a2f4c4890bcf 0x17b628d85eb8aaa) (w 0x8642f7c12d0389 0x11b423784ad0292 0xf7421f45f18002 0x17d620484488be7))) (q (q (w 0x71a2fbc5e30911 0x158c264844107fa 0x142c287847b08fa 0x17ee20d84308bf3) (w 0xc722fec2e505fd 0x157c2ae45ff8172 0x2bc05a80088c03 0x109c2f5853a8c07)) (q (w 0x114c2fd460587de 0x181e2d285a70bf7 0x182622f845d0b6d 0x542305c10d01cd) (w 0x39a110c2210456 0x115c21a460d8216 0x23c183460f8836 0x184e2af84fa8c23)))) (q (q (q (w 0x155426946158a0e 0x116c22985b88c2f 0x173422f85ba8c33 0x106c21a46198c32) (w 0x18760ff860e8c37 0x157430fc55f0a31 0x1012311c3a30c43 0x12e2202c4810a8e)) (q (w 0x8bc22645478a96 0x15042864625872e 0x8ec0eb46278a5a 0x18ae11d81d28c53) (w 0x146c316c55509f9 0x18c6315858a8c5f 0xc44283c61f0a0d 0x148629185208c3f))) (q (q (w 0x18d61d1863389b2 0x16a2318c6310afd 0xc7231bc5bb0c56 0xfec21e46398712) (w 0x106c219463b8622 0x18fe10984408c7b 0x186a320c55f09a1 0x121c055464388aa)) (q (w 0x19162f384d08157 0x191e2c6808f0b25 0x14e2324c1990369 0x1936293864b8abe) (w 0xa34258851709e9 0xac431d464f8292 0x7fc21a42ad855a 0x42c11782588563))))) (q (q (q (q (w 0x52423b84b28c77 0x194617783068967 0x3da2edc5db0621 0x6ac0e94653845e) (w 0x195e20f81508cab 0x17fa32cc20b048d 0x68c0dd45ff872e 0x19760ae81508cb7)) (q (w 0xe9232fc555096d 0x8cc0a846618c5e 0x1906320855c8467 0x140a330c6610605) (w 0x4642d946638a46 0xe2419046658b7e 0x19a62af85268ccf 0x752220c4190881))) (q (q (w 0x10741a0466b881a 0x12c625881488683 0x19b6086838d0769 0x194a325c64b0ab9) (w 0x17ca329c113071a 0x2c4004466f8c82 0x19c62d880bb8176 0x155a322c6450489)) (q (w 0x19ce21585478a8e 0x84c0e24675836e 0x16cc22d85c28cef 0x185e30b85528cf3) (w 0x152c26a467b848a 0x100c0d9467d8942 0x26c07d80f68cff 0x158c28785da8d03)))) (q (q (q (w 0x1314264847b08fa 0x176e1098379038a 0x158c285c54b0a15 0x18fc342c3110d07) (w 0xde42ed83fd0806 0x1a1e2a584e68bb7 0x1a2e14486898a3a 0x106c224468d8746)) (q (w 0x158c2a584c48d1f 0x1a46027856a898b 0x12b4349c54908d9 0x137c13146958002) (w 0x1a5e14684ef08d2 0x128234cc20302a1 0x1a7629e869b8a96 0x13c20fdc1fb0d31))) (q (q (w 0x1a4e14680010d26 0x1a6623c85530855 0x3e22f6c5ed0855 0x152427840f981da) (w 0x1a860d181bc8d3f 0x1392351c3790621 0x71227ec4fd0aaa 0x4940dc45558332)) (q (w 0x11d623b84748d4b 0x6ec118816302a1 0x58e0d185d5037a 0x11de2b38521073d) (w 0x143a353c22703a5 0x1aae26486a98a46 0x10aa356c2130aa9 0x187c1d046af8826)))))) (q (q (q (q (q (w 0x11ec2ab84268c3f 0x10aa358c2ff09fe 0xb441d2467b8cf6 0x17b62f683a08d67) (w 0x10a2211c42302a1 0x1ad60f782490c2e 0x13aa35bc6ab0391 0x1aee25286b98a46)) (q (w 0xb4435ec1430512 0x11fc24946bf8316 0xbfa360c0db0927 0x155c281842b07f6) (w 0x12e425e847b08fa 0x11bc236800088fb 0x11ec27f82fe88db 0x10ac0d985570806))) (q (q (w 0x1854351446f88fa 0x94a23dc2e505fe 0x11ba129c17102d6 0x6e225cc07d03de) (w 0x174425044ff8346 0x129e23f84a68943 0x714265c47f0995 0x174616882888a07)) (q (w 0x1f432446c380a2 0x12fe23f84be8c93 0x13fa34ac6950291 0x11f40d946c5824a) (w 0x7bc03e847d87fa 0x12b40a444b98972 0x1b1e20081c4895b 0x1b260e2820b08a1)))) (q (q (q (w 0xa32365c051050d 0x7dc0a844f189e2 0x185e30b842c8d9b 0x147c29fc5410a7d) (w 0x1b461d283f70d9f 0x136c1fb847f0a89 0x1b4e00d81ba88ff 0x164236ac07d0369)) (q (w 0x150427446d78202 0x163236cc48f09d3 0x1b6406d46db80fa 0x1b7e27e83008dbb) (w 0x157433b83fd0c7d 0x1742240c4810982 0xe9231fc0510dba 0x36236ec0db0ba6))) (q (q (w 0x122a0e5c1cb0bd2 0xd2c17e46e18c5a 0x11a423380008dc7 0x11a62a084a288cf) (w 0x1adc18a44a3891e 0x13542a5848c8d6f 0x112a06ac0d5091b 0x6640e446e58836)) (q (w 0x1cc1a183068dcf 0x1bae177831c8dd3 0x19ee20982130cf5 0x10aa322c6450aa9) (w 0x12dc2a981b307fa 0x7bc322447988f2 0xc5c28383a2896f 0x191636c80d88aa7))))) (q (q (q (q (w 0xc2a36cc5070d45 0x1b0429246ed84d2 0x1bbe1fe81b28d83 0x154a319c6330749) (w 0x157c24e455385a2 0x10a2260c4c10de3 0xe7a379c3cf03e6 0x5cc03446f58a0e)) (q (w 0x1bde081856c80d3 0xc5237cc1890491 0x1b320e6c1cd0d56 0x4a40de46ab83fa) (w 0x52c0a782068d9b 0xebe15a83ae840f 0x92234ec69d0285 0xbbc18440d581aa))) (q (q (w 0x1bf605b81d28df7 0x1440a184a301b5 0x1c0602881428dff 0x11161e183f90889) (w 0xc54381c3ff0785 0x9540c886aa8e0b 0xeec0dc470784b2 0xcac20847098866)) (q (w 0x102c0ae81b88e17 0x10f20aec1610866 0x192c1fa470d87ba 0x158a387c43d0c97) (w 0xcc420847118a96 0x5bc0af81948e27 0xa2a38ac25904aa 0x118c385471789fa)))) (q (q (q (w 0x68c36984fe8e33 0xbd41c0831a8da7 0x1c76291852e8e37 0xc5238fc38d0899) (w 0x13aa390c3c90c4e 0xf40ea44eb8e3a 0xdb41d6471d8076 0x1c961ff83c68e47)) (q (w 0x4f2393c54b0a79 0x19ac394c1d302e2 0xdf4327472b881a 0xa6c1e782170432) (w 0xfc421f843d0556 0x152c29c856307ea 0xf24293852b0abe 0x1cb61ee84130266))) (q (q (w 0x39a397c53907e9 0x185418a47318062 0x1cce17282710bfa 0x1004291852f078d) (w 0xfe41e1450f8a1e 0xc5428781cc8a5f 0x143e388852a839b 0x1c3a2aec6130ab9)) (q (w 0x150429646138826 0x15061c483b48a5b 0x38a293c6f10a4d 0x139a378c0e7002e) (w 0x5ac12c44e78e4e 0x96c0c982208e1f 0x102c0dd471184aa 0x1cd610f81508e4f))))))) (q (q (q (q (q (q (w 0x1baa39bc22903a1 0x5b432e46eb864a 0x6ec0df81a50cbb 0x11d4000473984b6) (w 0x89438781d088eb 0x1cee13881cc8e1f 0x8ca39ec2710791 0x5d40e842338472)) (q (w 0x106c11c844b0e7f 0x17540b881d48e83 0x139c14441718346 0x139e16a83dd07ea) (w 0x75a36fc6df050d 0xfc23a1c12b0416 0x22c366474587ba 0x136e26e84da8e8f))) (q (q (w 0x75a26ec20b03a1 0x5c40b1474982d6 0x1d2e0c6856a82c7 0x1d361ee82710e41) (w 0x1d3e0d1874103f5 0x15ca3a8c4630821 0x88412c4753831a 0xc04a47558226)) (q (w 0xe40e84757800e 0x1d6e28784428eb3 0x15aa295c54b0a55 0xd84183454b85aa) (w 0x1d7e0b784228ebb 0x1d8610081f902a1 0x8260a5814f0411 0x1d8e3b0816f0dc9)))) (q (q (q (w 0x1d26112874904b1 0x1d960c682d50c25 0x38a3b3c18d0ae1 0x104c21f4769816e) (w 0xa3434f84e08ed7 0x1a7e05b862a89c3 0x101c1df476d8346 0x54411a844c877f)) (q (w 0x1ce412a44078846 0xd4034442383fe 0x576101815c80d3 0xab2388c10f0e21) (w 0x93c3b142ad86fe 0x11ce2398000849f 0x2235c46b0001 0x12a40a4400188e2))) (q (q (w 0x12a6255814888e3 0xa320a4c4af0291 0x13cc14644ab89de 0x13be27a828c895f) (w 0xaca146c4f70519 0x1242159c55f09f2 0x153423844918a46 0x12ae2a684aa88e3)) (q (w 0x12a2235c54f08d5 0x152424d44a98a9e 0x629b80008937 0x12ba0a4c5370291) (w 0x145c24b44af8a6e 0x11ce28b8472892f 0x93a277c51709dd 0x7bc2cc424b8496))))) (q (q (q (q (w 0x6740cd8694849f 0x6dc0d9812109e7 0x1844179800889eb 0x113c0af875e89ef) (w 0x13e612c8255089a 0x96228bc397045e 0x8b63b0824b045a 0x9540c881930e69)) (q (w 0x89412c424b84b6 0x148e12587610322 0x1aca116c22d04a9 0x6c0dc45378202) (w 0xba417386928373 0x1536168828a8a93 0x153e06d86e10605 0x195a2afc3710645))) (q (q (w 0x58621b843502c2 0x1042237c47d08dd 0x4d434a447d864e 0x106c2264611825e) (w 0x64c0c881508caf 0x1b8604e846c8323 0x50a220c3750881 0x112239ac0d90386)) (q (w 0x92239cc3db06e2 0x124c2a2475f8316 0x1dbe1a2828c8ec7 0x1cd625384930e69) (w 0x14ce277853307a1 0xe823b8c0cb0d4d 0x16c23b9c34506ea 0x3da3bac227045e)))) (q (q (q (w 0x8bc32b477780c2 0x12123bcc457072e 0x4cc1e340018002 0x1dee1528434890b) (w 0x1dda3bec1310391 0xb3c1d247778192 0x1b8605086e08eff 0x133a3c0c34d0749)) (q (w 0x86e0ed821b0292 0x18f23c1c4170855 0x8ec32b478588ae 0x1e260f487828f0f) (w 0x16ea000c0010105 0xa41e34083872e 0x1e2e0ff85988053 0xa232dc1ff0cb5))) (q (q (w 0x1d41ab4029804e 0x13c4257846d0a2a 0x1e36028828886af 0x22000c06b0001) (w 0x440a0406b803e 0x1d403682fe8f1f 0x1e4606581d880db 0x1e4e13583710641)) (q (w 0xa8c1b547958136 0x60c25847978612 0x1a24145479982fa 0x876267821c8f37) (w 0x133e123867d0285 0x50a33ec68b0749 0x4cc0a045278a4e 0x1e7613583208d17)))))) (q (q (q (q (q (w 0xa4c1b5479f8136 0xdec1ba84ee86d7 0xdec1ba84f08f43 0xbbc19383068f47) (w 0x1e9e065862a8f4b 0x3623d4c4530c79 0x1eae0a184a38946 0x91a3d6c4530cad)) (q (w 0xe8c29284db0e6a 0x102c0de47af8316 0x1ece2e983a28f63 0x71a3cdc79b073d) (w 0x9223dac4d10bce 0x185e0f883cf0c2e 0xc223dbc4d1048d 0x4cc26740898112))) (q (q (w 0xe8431782fe899f 0x6e60dc81ba8f73 0x1ea23ddc17707cd 0x19bc123477b8ef6) (w 0x14ac26a466f8826 0x1efe135831a8f7b 0xc6a2f7c2110bdd 0x7bc21447c1871e)) (q (w 0x1f1615e827c8f87 0xda23e3c32f0821 0x75a1b4c36f0522 0x104c302436f8136) (w 0x117420847c987ba 0x1f3622c84108f97 0xc2a3e7c3370f95 0x8a411647d186c2)))) (q (q (q (w 0x1f4e2b38442845b 0x3b2273c27109cd 0xcc13e41df83be 0x1f5e19b87cc8fab) (w 0xc4a3ecc45b0821 0xc72189c3a10a0e 0x115c11643a1817e 0x141e22b86e4845b)) (q (w 0x10423edc05501d1 0xaec13e47dd88be 0x1f8618f87df863a 0x2d407347e385ee) (w 0xf0a3f2c0530212 0x110a3f3c3df04de 0x1b3c1d247e987ba 0x2f407347eb87ea))) (q (q (w 0xbc07447ed80a6 0x19341e447ef81c6 0x1c9639285ce8c9b 0x10ca3f8c125037d) (w 0x1aa43e947f38776 0x1bf23e9c5cf07ba 0x5dc39f47f5846e 0x1fde04886cc8e7f)) (q (w 0x17523fcc2ef063d 0xf9a3acc1a30eb2 0xe409e47fb82ea 0x1ffe22f847c8ffb) (w 0xaca400c3e30879 0x178c1f1826d055a 0x189c1e142ad8c02 0x200e31383c68567))))) (q (q (q (q (w 0x942352c1fd0d49 0x1132402c10f0322 0x4f439b480788b6 0x178c33487048e6f) (w 0x202627182888e0b 0x148a405c361086d 0xb943a6411b8236 0x203606687f88a47)) (q (w 0x203e09580c703a9 0x6ca408c0a50629 0x7418348138332 0x14b41e3401d860a) (w 0x69c0354815898e 0x17e2035c1bf0376 0x3da2fcc3790426 0x17fa40bc44f02f2))) (q (q (w 0xeba40cc2ef0652 0x2e437843af870a 0x207608580e29037 0x10ca40fc38d089d) (w 0x20861ea841b0402 0x117420d823d0e3d 0xc7415d831e9047 0xcdc08c80e28577)) (q (w 0x2096193831c8233 0xc2231cc32b0c71 0xc1a413c3070546 0xcdc20847978f2e) (w 0x5ec10582589053 0x20b602885269057 0xc72417c1110769 0xc8201dc31b0076)))) (q (q (q (w 0xea13dc0c904f6 0x1132418c2ef064e 0x19da3ddc4490f76 0x176a419c5310996) (w 0x88412845db8266 0x20d6204803a84a3 0x38241bc38d0765 0xe041a040e180e6)) (q (w 0x20be1c6882e8683 0x63e0c782d507e9 0xfd241cc2f50075 0x9f418d483b8316) (w 0x23c1948650907b 0xbd41c8831c8ca3 0x21062298410907f 0xc12421c3350821))) (q (q (w 0x434071484586c2 0x2140458008908f 0x85c10c864e9093 0x1dc03f84749097) (w 0xd6c17a8340909b 0x78e0f180ec8683 0x10c40b281dd02a1 0x13cc0d94165886a)) (q (w 0x1f0617a87c089e7 0x108a07ac1e301e9 0xcb419041e388be 0x2a43be484f817e) (w 0x10b23bec4b108e6 0xb0c1f3415982b2 0x5640d8417982f2 0x5662f5865f03e6)))))))) (q (q (q (q (q (q (q (w 0xc8a428c5e30b9d 0x13406d48538196 0x6f620681bc90ab 0x10fa3adc75b0789) (w 0x102419144c5898a 0xcac3e6485788a2 0x216e232841090b3 0x157e04d826b0abd)) (q (w 0x1c3242ec3710e19 0x10f242fc41306f2 0x17f2430c41306f2 0xb4c1d24863869a) (w 0x946085825090cb 0xeda3bfc34b0efd 0xd3423742b7856e 0xbbc192875c876f))) (q (q (w 0x2096177882490cf 0x1f8a410c4571041 0x106c3bd47e3800e 0x46e230811a8ef7) (w 0x185a1b5c28f06d5 0xdfc1564617830e 0x164001805a855b 0xb8414782de80b3)) (q (w 0x25c002809880b7 0x25e229877a800b 0x1eba04cc2c70559 0x1dbc17e42ad8202) (w 0xb140238549109a 0x1fc14282870596 0xd141a5828c85bf 0x1526028869085c3)))) (q (q (q (w 0x2042348c0cb0b51 0x14413880d70bee 0x27c18a45f7814a 0xf12176c27105da) (w 0x9c41e146c78d8e 0x1dee13883148edf 0x68605381a10391 0x20623384830101)) (q (w 0x48a0a9c1530245 0x22c3ed44838932 0x2cc04280e28f5f 0xade15b83b08fb7) (w 0x202434c4530d1d 0x20605280a70152 0x14ca38fc22f0e3d 0x21ae1f783f502aa))) (q (q (w 0xc823dac7b50485 0xc82436c039007a 0x110a437c02f0066 0xdf421e464b8c96) (w 0xdfc32748718832 0x66c2ee487386fa 0x21d622a87868bbb 0x161243bc3d50861)) (q (w 0x160a43cc327066a 0xf1a43dc5bd065e 0x21e443d43c784ea 0x21f6426828c90f7) (w 0x192a43fc32b0f95 0xb441fa464b85a2 0xb1413682849103 0xcf416082949107))))) (q (q (q (q (w 0xa9422b85070cae 0xa960ff87850c3a 0x7243c2c4010789 0x208411148858cd2) (w 0x1552152c2a5110f 0x4dc1f28219098a 0x13162058430826f 0x3b2444c07d0b25)) (q (w 0xd4a038c071067e 0x2aa076c4ab0a26 0x53c10240ab88d6 0x52410e433f8296) (w 0xd4e1198450843b 0x1a4a02fc16700bd 0x4cc2aa416784be 0x144e20985f28957))) (q (q (w 0x35a445c07d01ad 0xbbc41e488d8926 0x1e741e4488f9062 0x22461e7864e8f3b) (w 0x742449c45b0895 0x1ff40e94895827a 0x189c2e747fd83a2 0x22661388284912f)) (q (w 0x1cc2026c04d0285 0xbbc00e40398072 0x19ac18e473186c2 0x226e1ee88808cd7) (w 0x22760f381ed0965 0x193a44fc34d0971 0x1c920f4c1e903e2 0x2e419041f184e2)))) (q (q (q (w 0x2ae03b80aa8e4b 0x7c21b7c20b06dd 0x9f20f8c5e30cd2 0xf8432748a1807a) (w 0x22960d782489147 0x144c2b484cb0955 0x228433548a78426 0xc8401e872a9153)) (q (w 0xe7a01ec66b063a 0x1cb2395c2d106f2 0x1a1438648ab84e2 0xffc295876e8d0b) (w 0xf7438686850ac6 0x14c073468584e2 0x22be10984ce915b 0x90a458c6c10d65))) (q (q (w 0x9f2320c5130c82 0x1b842564037806e 0x22d60cd81b09167 0x20020cfc19f0389) (w 0x4ac0e8480186f6 0x22e6028828a916f 0x11b22eec1db0bb9 0x90a098c4ad0262)) (q (w 0x28c23a48bb8316 0x7ac21448bd813e 0x1c3220bc64f082e 0xf3c42548bf8826) (w 0xfd40aa83ee9097 0x230614c83f682ab 0xa66213829907dd 0x12c2213c0cb0dd5)))))) (q (q (q (q (q (w 0x17ca375c215041e 0x4ac1e448c38a5e 0x231e1fc83c4918b 0x7c2464c3dd0e1a) (w 0x2a423648cb8266 0x233e1308302919b 0xb7c17d8283073d 0xb7e03f846c8507)) (q (w 0xaae15782ab07e9 0xd52157c38d10e9 0x5021aac4af0a2a 0x54c0a1402b8056) (w 0xa0406b41538282 0xa061728301062a 0x16942d182af0b4d 0x7d40a484cc895f))) (q (q (w 0x98413686928293 0x7fc230825a83eb 0x1624152858a899b 0x8a40e942a58afa) (w 0x23243a187e88a2b 0x87c11281508b4b 0x1e3a349c1d3043f 0x440a24743801a)) (q (w 0x68c0ea4011801a 0x47c0f681b68f1f 0x2ae03f80aa90eb 0x17c60cc811f0be1) (w 0x23460c2817f0959 0x234e1a8834909e1 0x7d245ac1eb1169 0xaa0fac25f04e6)))) (q (q (q (w 0x8c0a0402b804a 0x8e0158315004e 0xcec1aa829f1181 0xfc0a1402b8556) (w 0x12ac21d83c8862b 0x8a4226433b8266 0x9cc02382868877 0x230609983c884e7)) (q (w 0x2246ac18b07ed 0x44c2c340af815e 0x2dc35348d78216 0x84425848d98346) (w 0x1644087856c91b7 0x237e089859691bb 0x952470c6db0af5 0xfc2471c7750226))) (q (q (w 0x8f40a848e58a7e 0x19407a80f691cf 0xf5431e4065816a 0x79c0f684b0816b) (w 0x161c03e85a281eb 0x18f611e881683db 0x4342cb4817880e 0x23ae084856c91d3)) (q (w 0x5e41f3829301f1 0x8dc118815081f3 0xa961528580846f 0x15ea476c3990529) (w 0xf841fa48ef80fa 0x7fc39382b091e3 0x59e13081668563 0x1c9e06080c70011))))) (q (q (q (q (w 0x23ce03988e901bd 0x1bac21f83eb0485 0x104c0f784290de6 0x23de3b0825491eb) (w 0x1a5603b807f0d29 0x58a423c0b7108d 0x189c3bd48f9816e 0x1b3e36783f48c4f)) (q (w 0xd5247dc0c10011 0x114c30d429d853a 0x23f608188648c37 0x175a401c8031021) (w 0xa022fcc3790bf2 0x132431684910d52 0x9b440448118986 0xf74297426d8132))) (q (q (w 0x202605381668a5f 0x1caa47fc4db0a89 0x130c0e346d98db2 0x1dec34185f28e57) (w 0x223644685108d07 0x73613c81390399 0x91a448c3cd1121 0x5a421f48ff91fe)) (q (w 0x240619b875082d3 0x172c2db83390fb1 0x11602280d69207 0x114245ec8bd0519) (w 0xa02482c0f702f2 0x12f42f184910cc6 0x2942ef8281896a 0xfe4341490780fa)))) (q (q (q (w 0x14b40eb876f0416 0x1dec291850d0256 0x22291c3dd05ca 0x179414246838e3a) (w 0xb4437a85ce8bcb 0x21841f486b08deb 0xe7c1a682e50826 0x13ec31686010a36)) (q (w 0xfa61a682e505fe 0x9c42e783f90565 0xf741bc82b38d0a 0xfa61bc83e88d63) (w 0xe7a38ec0ff10c9 0x1eea317c2ff0c5e 0xa7417f48618572 0x12445e429d8602))) (q (q (w 0x13a41428287059a 0xb940b383010a02 0x9e435b4865813e 0x83446d41398272) (w 0x22f620d887684f3 0x5260ed81570291 0xa1417e82cd06a9 0xaca0abc4fb09c6)) (q (w 0x4842f841db87ba 0x4e605481388567 0xacc0da82830281 0x12ac0d08139042e) (w 0x18b427485190266 0x178c26584a7097e 0x1a8c28885090a1a 0x9c40cc82e506f2))))))) (q (q (q (q (q (q (w 0x19a419d83108507 0x58219dc5e70bc6 0xd0c12d825502da 0x5860d982ff03ca) (w 0x15ec03981190b2d 0xcec25a84fb02c2 0x4cc35b809b11ae 0x66417282710506)) (q (w 0xb9435841198b22 0xbe41cd83388507 0x14ca1aac30d0fba 0x47c12f837f06fa) (w 0x514180831107e6 0x129c31685e30a86 0x13b427284e30d72 0x1d2c2a583dd0512))) (q (q (w 0x161c08d82710a92 0xb942bf88ef06aa 0x1f3c2cb4301884a 0x46608c83010506) (w 0x14b40b084010785 0x142428684bf0c5a 0xa0c2db41618a22 0x4642c083018f9e)) (q (w 0xe9c0b083108233 0x112c32b83db06e2 0xce413888210446 0x162c20d88ef0fb2) (w 0x464172830d05f2 0x13c27485d082c3 0x88c19e865686ab 0x25c307882106ce)))) (q (q (q (w 0x13c2e843a78f9e 0x14341aa856c87e7 0xdc412c8311022a 0x88c225865702de) (w 0xe9c10085970ec2 0x1f3c2cd841b04e2 0x1eea1aac2e505f2 0xd9e1b38293067a)) (q (w 0x582284c16f0c75 0x195a08cc11906aa 0x58620d844b0582 0x1fca08cc1190b21) (w 0xd560df81bb0816 0xce22a5c15d0441 0x108c15887dd0756 0x1ac42d144238afa))) (q (q (w 0x1f3c17283550be3 0x183c1aa85a68c1f 0x17c62f885a68c1f 0x1f3c30786a383fe) (w 0xc3417c842305ca 0x13342a582548847 0xe6c0ff88d7099b 0xc342be84110672)) (q (w 0x107c0d287088a97 0x5b42f8815d02a2 0x1a8c172825504b6 0xb943ee87cf01ba) (w 0x46417c84230a96 0x57617c83a681bb 0x5740b6c1ff0b19 0x109406e8439054a))))) (q (q (q (q (w 0xd9c21a40dd8232 0x23020aec41b012e 0x195c1ed8371112e 0xd9e138841b0896) (w 0x7ec3a785a9047a 0x1f3c18085bb02ba 0x16042cf82e505f2 0x220206ec11901ba)) (q (w 0xa0c30441198a7e 0x37621280dd0c32 0x1042180c0ff10a9 0xc3417c83a78672) (w 0xe6c22f80dd019e 0x1b540cd88d08847 0x152e25384bf028a 0x18422cfc88d0ef5))) (q (q (w 0x47c1e484450bba 0x152c296856707ba 0x144428686a9097e 0x1b7c130846d0622) (w 0x167c04f80a304e2 0x1116172807d00a2 0x11141bf837d02cd 0x167c051809f0dbe)) (q (w 0x1f4172827100a2 0x9640fc8190888b 0x7e6113810f0496 0x1f402882e50b3d) (w 0x44c3a488f688db 0x152e2cf809b044e 0x104219cc3390fb9 0x1b6c0f182b10756)))) (q (q (q (w 0x167a0f1c45f00e6 0x17dc2ce42b180a2 0x7fc08984cc8757 0xbe419c81e30756) (w 0x117c06782e5061a 0x196c2c641e3888a 0x1442a544cd80e6 0xce4266845f05ca)) (q (w 0xc3417c844503c6 0x1ff20f1c0dd019e 0x75a222c1d104a6 0x47c10d44cd82ea) (w 0x71c4838649025a 0x66440882810392 0x7fc0dd41c7814a 0x86e205841b0b4e))) (q (q (w 0x6fa140c1ff0db5 0x117c21986db0776 0x86e14080730436 0x37403e81e3038d) (w 0x1d840b58754838f 0x1dd447181d70402 0x16c4028859f0136 0x240a100c45f0b96)) (q (w 0x71c100841b0e3e 0xb9418682f900fa 0x78c22f80dd019e 0x86c15841c78846) (w 0x78c06e82e5014a 0x106c38f4281838e 0xa0419c821b0402 0x33c172830d05f2)))))) (q (q (q (q (q (w 0x108c0f1845f01ba 0x1b1206ec591038e 0x101a0e3c23703f6 0x195c11e81fb016a) (w 0x10c1648356816b 0xc4c1d1877f0ee6 0x124c03d82e501b2 0x175c2f185190a22)) (q (w 0x44c1d8404386f2 0x8063b0825683c7 0x86e33486011191 0x176a11ac23511cd) (w 0x178c011425784e2 0x1b92011c84d094e 0x2dc073428187ce 0xb261ee88e48563))) (q (q (w 0xfc414dc29b0a65 0x214429c43139076 0x12fc43a433985ca 0xd2c1a285110a66) (w 0x109437a85cf07be 0xfdc1fa80dd05ca 0x374168818b0672 0x173c17d85e48673)) (q (w 0xb4417286f504e2 0xe742fe43398672 0x14ec26d862d048e 0xf6c105883b0a8a) (w 0x59a1abc8690f5a 0xbf40a28407808e 0x91c121839d035e 0x14ec26d84a70c5a)))) (q (q (q (w 0x18fa211c83b0a8a 0xd5c2cd44338202 0x3740c582d106e2 0xf6c105842286af) (w 0x1dc2cd88690f5a 0xdcc168818b06ae 0xb9419c837106ee 0x584140433981ba)) (q (w 0xc4430a85fc8503 0xb940b282710686 0x165c41182810836 0x48404f861086af) (w 0x6cc0da857b03ce 0x21d43b783c90802 0x141427d84bf0cd2 0x27e13885fd0e66))) (q (q (w 0x21dc0eec1dd0409 0x27a0f3c41b0c86 0xf6c0f383430f9e 0xd5c1b888690f5a) (w 0x27e06e823f0b2e 0x21a20abc16702ad 0xcdc1c6866d10c2 0x27c470859703cf)) (q (w 0x27e19c859b0836 0xc4a102c3cb11a9 0x140425f853f10ea 0xdf414e818b0a0a) (w 0xa0c1ee81db06fe 0x37404f8425053b 0x28c432431385ca 0x1b6219cc37d0147))))) (q (q (q (q (w 0x7b21abc2e504e2 0xf22211c2e50d62 0x2ac013803f0a4e 0x70405b852311e6) (w 0xf74138818b00fa 0xcec09c8156804f 0xdf401385ad0332 0xa0c13881db06fe)) (q (w 0x37421282e50846 0x9e1898077013e 0xc4c01387cf11c1 0x9cc441887c804f) (w 0x27e17d834b068a 0x7d4055c0470ba1 0xe7c1bb837302ce 0x1a1c290809f05fa))) (q (q (w 0x14ec29e85430c5a 0x55e03b82d105ca 0x1bf20fac4530b35 0x9ce11b81510352) (w 0x7d421282e50539 0x47c011429d81ba 0x14cc14684ed09c6 0xd2c1a2809f07c6)) (q (w 0x55c1ab883b07ee 0xb440c5842505ca 0xf8c397402381ba 0x165a04cc2c70132) (w 0x11740fa829d0046 0x60407a4023804e 0x14fc1028606804f 0xc4437a850d0686)))) (q (q (q (w 0x230204fc27105a2 0x20ec2ce85390cd2 0x21a43d683db0476 0x1094138809f06e2) (w 0x37417282d10b4e 0x55e25783aa813f 0x10940ab81e70af9 0x168c2d384530836)) (q (w 0x55e01182e5013e 0x27c2d181e711c1 0x169c20d845302ae 0x1aec2a6409f8046) (w 0x167a0abc00d0022 0x9c417280510146 0xdf43e7857d11c2 0x26414185a303b6))) (q (q (w 0xb94011818b013e 0xf7c451402381ba 0x28e31a8248813f 0x17a0c0c11f0361) (w 0x68c3a3405f854e 0x79e19287308363 0x1920fac327111d 0x2a40e64065800e)) (q (w 0x816163826c839b 0x192136c45d0e25 0x1bc0e940658526 0x6ec0928095046e) (w 0x2560d184ff0da6 0x114c3a0823b0ff9 0x7ec04a42838346 0x1442cf809b02e2))))))))) (q (q (q (q (q (q (q (q (w 0x494139429d8b16 0x19c40b881fb09fe 0x704141829d0362 0x9ce01182e505f2) (w 0x2d214ec2e50f71 0xb942fb42a7871a 0x8f40fd43138b1e 0xbe41cd836702ba)) (q (w 0x161a19dc45305ca 0x14b44604357854e 0x173c372850d07b6 0x2d40fd8371047a) (w 0xcec1ab87d702ba 0xbe42c7831304e2 0x9cc2cd845305ca 0x100428140b58046))) (q (q (w 0xf743f4875b0ad2 0x76c19c859e82bb 0x144172820504e2 0xc4e358858684e7) (w 0xc4c37e87f5038d 0x163c13982e50346 0x26c095874c838f 0x7ec11b817103a2)) (q (w 0x68c3e780950406 0x2560e382e505f2 0x71c04a87cf0afd 0x95c06e409584e6) (w 0x14e40158302838f 0x14a433481670c5a 0x1d341e4837d014e 0x9c40e687d307ba)))) (q (q (q (w 0x62c04c81c70266 0x25410982e5084a 0xae01180b501ba 0x76204ac0fd10a9) (w 0x14ac1e440b58816 0x73609081b4838f 0x15ec21280430b35 0x80e080857a8087)) (q (w 0x10e04d85970086 0x163c2cd80810bf1 0x2060d680dd00f6 0x29440184010d6d) (w 0x1cc021816284e7 0x95c2bf404381ba 0x10c06e80810b16 0x10e01580230b2e))) (q (q (w 0xac011807311f1 0x4cc0ae40438086 0xde42c780818426 0x10c2cb859b01ba) (w 0x114c17283668087 0x7ec3a7858f047a 0x8c015807306aa 0x512021c04308a6)) (q (w 0xf740c58705093a 0x26c2bd805104e2 0x163c3508163023a 0x57606e80730b36) (w 0xb9405281330e75 0x166c2bd80dd0426 0x1f3c011802b02ba 0x1174153402b8086))))) (q (q (q (q (w 0x8e02180230056 0x1bba015c8c70be5 0x1b3c1d140438482 0x5761a186b281bb) (w 0x1b020b0c22902c1 0x9c123423d80a2 0xa52013c6eb048a 0x1baa12bc35b06c6)) (q (w 0xc4e1228249030e 0x9c189814701e9 0x3d60cd81b2804f 0x1df20a3c2650529) (w 0x22940a24265823e 0x124423484d90627 0xce60c580d9091e 0x992178c2f1028d))) (q (q (w 0x14419c42658332 0x136c25383128673 0x1b0c18783a28627 0xce418984ed0a4a) (w 0x14416881010316 0xce63d980d8861f 0x1552009c01302ad 0x28a0abc219025a)) (q (w 0x22051c2d10316 0x204a043c087011a 0xcd43ee433b80e6 0xd5e1e9829486ab) (w 0x1eb411680ef0c51 0x19141444363845e 0x7241ff881486cf 0x9cc20183ab8d6e)))) (q (q (q (w 0xd961b2829484e7 0x4cc13880a504e5 0xf8e037809284e7 0x211218ac17b0629) (w 0x202c21a83b90812 0x91a211c33106c2 0x1e1c2c7417d82fa 0x8540be44af8b36)) (q (w 0x1a141fd81da82fb 0x140e099821a83b7 0x137a286c08f11f1 0xf7443844df88ce) (w 0x148e05388cc8a23 0xa24142800f04c5 0x149e13886ca801f 0x19a438281c30791))) (q (q (w 0xc3e18784328387 0x21022a5c2bd07cd 0xdc4221454d865e 0x159e0eb866b0416) (w 0xc122bec09b01ad 0x19fc17f459d828e 0x4b609681308b3f 0x2092098c3eb0f85)) (q (w 0x64410043eb8712 0x32c07b82dd00c6 0xa4414980eb044e 0xd6c23083b30682) (w 0x10ea075c1130702 0x9b42c142018706 0x3ae07585948523 0x15cc3a9854909cd)))))) (q (q (q (q (q (w 0x46e01185c30236 0x80416ec0cf04da 0x8060758461083a 0x8c10087cf0521) (w 0x58408d40eb81d6 0xb72100c46104ae 0x10c41e9829502c2 0x11842c180eb0402)) (q (w 0xd5c19882b68403 0x3ac10083610862 0x1c3c3b040eb88c2 0x118421184610816) (w 0x80420d811a8403 0x742075c11301d6 0x21fc2de411384a6 0x1652075c0eb04da))) (q (q (w 0x3ae075811b8046 0x1f3c07584610e15 0x80615a829481d7 0x652129c2790f69) (w 0x6020a6c14d029e 0x14d41e8414f83e6 0xe442441818966 0x180c086884703aa)) (q (w 0x65619b81a30362 0x212443680f10071 0x68c05f81d50baa 0x16f443d80bf02c6) (w 0xde40ed40f1819e 0x6542df85c304af 0x16f2078c76d01e2 0x7bc121403d807a)))) (q (q (q (w 0x47c1678180832b 0x14e409f883b07e2 0x75c095821b093a 0x192c105820f042a) (w 0xde401e41818316 0x16cc1ee818106e2 0x21043ee85bf0b86 0x3c42d085c10f9e)) (q (w 0x109411f885a807b 0x75c01880088303 0x89c30681ab0de2 0x2210dc6a70216) (w 0x74c0eb81ab0072 0x182c086820b002e 0x10e40c08641108e 0x86c2d981ef0316))) (q (q (w 0x5e07885a1007a 0x15ca01ec64d1101 0xfc02780e70212 0x17fc2de82710d7e) (w 0x1f5c206812b0b7e 0x5c2e1869f0c52 0x6ca00bc21b0b66 0x7c42e084b503de)) (q (w 0x112c1b8807308a6 0x15cc084845101be 0xf401f804f07b6 0x170c138818b0d7e) (w 0x8ec0cb840b04ae 0x3c42d0812b0d3e 0x33c43d82570b86 0x18a400b83370b7e))))) (q (q (q (q (w 0x33c43d82570b86 0x3c600b83370b7e 0x201c44982c10ff5 0x8a428a81d70816) (w 0x95c2e180f10b66 0x5c19b887b0b7e 0x154a00bc0b7019e 0x62c32040f184e2)) (q (w 0x1c1439c83168303 0x3f437c41978bc6 0x26c039816281fb 0xaa06cc0d901b6) (w 0x131c265852d0ad2 0xa020f8c1330956 0xa7c076421b88a6 0xafc161885681db))) (q (q (w 0x1dc16f429181ee 0xade17482fe853f 0x1c12160c3710f7d 0x18041ee851306de) (w 0xb3e47f88808587 0xb7612f83cd0bb1 0xec216fc4630e25 0x10843dd42a18542)) (q (w 0xd0619887cc862f 0xcb619680b90ccd 0xb721a4c3490855 0x1ec23942dd86a2) (w 0xc9c184407580ea 0xd46028888a80f7 0x96e12a865d04b5 0x8a421d840b03a5)))) (q (q (q (w 0xe2c086806486af 0xee1c0803a80cb 0xb9417e84fd1131 0xd6e3de875e85fb) (w 0xc2a1b7c3f90855 0x128c0a2430b877a 0xb2c1a783a48717 0xce602883388597)) (q (w 0x4fa1e8c1330dcd 0x62c167413f8316 0x4cc13883aa859f 0x6560c581948757) (w 0xbbc00f801b00f5 0x1a4c0d481508037 0xd641af8200803f 0x1a2a03dc3b1076a))) (q (q (w 0xbcc044435980a2 0xbce0f5812c8113 0x51a131c29704c5 0xa4c18b43b18722) (w 0x4cc3c28676862f 0x132c29583b587ba 0x84c28985690ac6 0x108e38a844a87f3)) (q (w 0x1b1a218c0030125 0xf22230c4cb0a56 0xa72251c6c309d6 0x8f4359429d869a) (w 0x102c3fd844a847b 0x1360c6804c8957 0x158a1d8c3950761 0x118621f856908c2))))))) (q (q (q (q (q (q (w 0x139e3e0883904f9 0x145613a826f02cd 0xae415a85f50bc1 0xc9c177831a856b) (w 0x19a430088c28a6b 0x73c191455387ba 0x9ac1e141cf881a 0xc8e17183ff0636)) (q (w 0xe7a1e1c25f0dc5 0x7522b4c37b058a 0x1a322b9c1ab018a 0xc7c18e826b06e2) (w 0x209403780088b43 0x1c218406f9062 0xa2413182868863 0x5940bb868e84c7))) (q (q (w 0x1e920b2c41b089a 0xbbc193801d00de 0x168e05c860c82ef 0x169e15d87d5063d) (w 0x103413588c50f21 0x16f6065831d0642 0x173e10f86ab0d89 0x16162c180230b09)) (q (w 0x50c2e8c18b0ecd 0xcdc15845498a92 0x115c0b045d7821a 0x115e22f87c682c3) (w 0xea213c389084d 0x116c1ab403b85ea 0xad61c982b486af 0xa422e7c2250b9d)))) (q (q (q (w 0xa842a042918732 0x20d441e42a18712 0xed22ecc409051e 0x13441dac5e70cd2) (w 0xf7423045db848e 0x137c13145dd8266 0x137e29188d084c7 0x16322f2c0550011)) (q (w 0x48423a45f191b2 0x15402980088be7 0xb9c17481668beb 0x220b3c30305fe) (w 0x4043c040198032 0xf8409783c48bef 0x17f639f87fc8bf3 0x100420186270909))) (q (q (w 0xfec34c46038756 0xbac30f46078a36 0x84423842eb86e6 0x126024828a88e3) (w 0xda022c0a10089 0x117c12a4037857e 0x1aac2c641ff83fe 0x88435587f0857f)) (q (w 0x4c4121422b8456 0x1804269855b087e 0x4c625a865f097e 0xbfa21fc52f0e19) (w 0x1f41db452f869a 0xa761bc829c876f 0x22035c06b0df5 0x75a304c0cd018a))))) (q (q (q (q (w 0x1632017c031005e 0xd342c9450d8a1a 0x183644f857e8c17 0x9a27ec4fd0605) (w 0x46c2c940278f42 0xce416083668237 0xb4402885a10136 0x1fbc05885e48583)) (q (w 0x1662058c0e301d2 0xc1a19cc02310c6 0xc120dec335037a 0x38a182c2ef064e) (w 0x180442f40af815e 0x1bcc20b43078aa2 0x38601f80e0882f 0x16322d0c7ed0011))) (q (q (w 0x7cc179406b80d6 0x2401680f285e7 0x1bc42d187db03be 0x2ba0efc10b0172) (w 0x2be08487e50f5e 0x14d20b2c45302c9 0xcac2da45e586e2 0x18b40b3460f8b6e)) (q (w 0x132424880d68c2b 0xd761ae83648c33 0x1b840e485e906a1 0x4b60cc84ad025a) (w 0xd9618085d30e39 0x104c0f781310bbd 0xae439141318426 0xc5c3dd8449051e)))) (q (q (q (w 0xbdc061831c8573 0x30c064800885ef 0x4fe099813e8893 0x14d2238c20d08e1) (w 0xc5a03dc32b00f6 0x11dc45f43178706 0x3e1e6800e8707 0x2223bc2e30c5d)) (q (w 0x168c05c80550fc6 0xec40bb45358fca 0xd740a3830482ef 0xffc3f38166828f) (w 0x178415e868e8ba7 0x9a437d42bd8726 0x178605c881c84d3 0x1f1a0dcc1b90b19))) (q (q (w 0xd1c17545e988ca 0xd1e0f7846e85d7 0x139a2eac5d50b19 0x1632273c293071e) (w 0xc2c0de41a7834e 0x16320dec58d066a 0x6ec2c6430b8da6 0x7de0fb858c8377)) (q (w 0x16320fec1fd0b19 0x6fc2c6408f811e 0x24e0d68092837f 0x1632042c0850b19) (w 0x2442c6408b8116 0x68e0d1858c8123 0x16320d2c1a50b19 0x4a42c64125824a)))))) (q (q (q (q (q (w 0x13fe27f858c8253 0x16320b1c1630b19 0x1db42c6461f8d42 0x7ee0fd858c8c4f) (w 0x16320b8c1710b19 0x1c1c2c646298d9a 0x8260d682088c5f 0x163227bc4f70b19)) (q (w 0x1e2c2c6461d8c3a 0x18fe3ac858c8c6b 0x1632321c6510b19 0x1ebc2c646458fb6) (w 0x160d680048c97 0xcfa0d8c1b10b19 0x1e3c2c6433f835a 0x7b60d681ec8c9b))) (q (q (w 0x772153c2a70b19 0x3642c641dd835a 0xa0e141858c81b3 0x16321f1c1ad07c5) (w 0x173c2c640898112 0x6b60d684308b9f 0x1632218c7f70b19 0x8ac2c646518f62)) (q (w 0x7fe0ff858c8457 0x16320efc1df0b19 0x1a942c640af815e 0x96418a80de8b1b) (w 0x7240ab88b2862b 0xffc1e241578332 0x18640e443c585fe 0x1e603c81cc8393)))) (q (q (q (w 0x47c2aa821702ad 0x11a41ac81578242 0x73625a84bb0bce 0x4f2013c4db004d) (w 0x167201cc1d50072 0x1c92192c32505de 0x140c28c4619872e 0x195e04686ec8a07)) (q (w 0x166232dc7c50635 0x45c325465d8046 0x197c316859e8ccf 0x19ae0c5889a8b3f) (w 0xff61fe8833118d 0x131c230852d118d 0x131e10986ad07ba 0x14b6099821308c1))) (q (q (w 0x108a336c1e50f51 0x17e427946518ca2 0x6cc08f81210802 0x5fc47844f3836e) (w 0x8ce119844a8bf3 0xb5c1fb87630601 0x14cc1fb42d7831a 0x19a438183108603)) (q (w 0xddc1ef82770bc6 0x96012847484ef 0x13fa0a3c2bd028d 0x7ec0a882bd824a) (w 0x56c12141fb82e2 0x2520adc18707e2 0xec13e409580fa 0x80201dc32b0e36))))) (q (q (q (q (w 0x102418d83ad0bb2 0xee149803a830f 0xc8a121c29f02cd 0x9f61ee83fb10ba) (w 0x1612149c79f0791 0xc463e7826d10fe 0xc4418dc2730b29 0xc8e0ab86488623)) (q (w 0x160a188c87f0621 0x10d223ac88911de 0xcfe20d8281067e 0x179c30081690aa9) (w 0x7bc3af41698432 0xaa27fc5810b12 0xae1ee86690c02 0xd222aac6e90855))) (q (q (w 0x18441e34349882a 0x66c0ce812109e6 0x66e0d981b70802 0xa2c142800d0049) (w 0x2740508466801b 0x6763058598804b 0x5b42e7845f0889 0x43c12c41b78346)) (q (w 0x9c2a2410f8322 0x9e0c5883b01ba 0x36c1e08119091d 0x62c02884330dfe) (w 0x9b408d40dd8202 0x18fc47d85d48233 0x39401987f88517 0xce194808f017a)))) (q (q (q (w 0x1d921e0c08b0bc1 0x14c437857506e2 0x1752029c0bd01ce 0x87c2ea43c78b9e) (w 0xce019806a843f 0x1682035c0bf02e1 0xcbc08a86450c96 0x9440a68070882b)) (q (w 0x163411081df01e6 0xb42d3840d05ea 0x191400480bd01ce 0xf0420a832f0216) (w 0x22b2016c595065e 0xac29c4071822a 0x1fbc00c80e88057 0x6940d3825b081e))) (q (q (w 0x660df810b0376 0xeec02e82a911d9 0x113c09483bd0842 0x5bc328842300b6) (w 0xda40fb824d0322 0x88c15f816d05f2 0x64480863b03fa 0x176421859280b7)) (q (w 0x5ec455405b80b6 0x16b446b822104b2 0x7f401680cf0b96 0x5b42cc890100b6) (w 0xc1c21540e98032 0x166c1a6841301e7 0x794016805d01d2 0x6402d816d0b32)))))))) (q (q (q (q (q (q (q (w 0xd0c0de860a80b7 0x104c0f280f280bb 0x5b42cc805d005a 0x116c2cd40198032) (w 0x165c02d801900bb 0x191c00cc5f11202 0x18fc317856e80b7 0x13c4291877507e6)) (q (w 0x13a41b9825f04c2 0x1bd417e873304ee 0x182c16884fb0a02 0x9c432e82e50672) (w 0x16c04780730b2e 0x2140048901005a 0x165a074c0190116 0x1cc07480f387d2))) (q (q (w 0xb402d865d0032 0x3cc32e40e99202 0x3a2094c45b0b36 0x6403981290216) (w 0x66016805b1202 0xb632e860b08f5 0x8bc02dc45b09f1 0xb9437a83710216)) (q (w 0x6641d540e9869a 0x3a43eb85968253 0x536414859681d3 0x3a40b6c2570b35) (w 0x5b42cb414d829a 0x3a40a6846302df 0x53609986bc81d3 0x23020bdc3710c25)))) (q (q (q (w 0x6461ee88bf0a1e 0x1f8c37880710011 0x166a038c115065e 0x3a42ca832f0fb2) (w 0x118c22d85ca822b 0xcbc05987e2834b 0x169c03984768167 0xcbc05c85a30bc2)) (q (w 0xb441a680e90b2a 0x15e4378056834f 0x6f608585a30de2 0xdc429a80b9065e) (w 0x3a42ca832f034e 0x14c40d8008834f 0xf74085841108c6 0xcbc08a80b3034e))) (q (q (w 0x1662029c0e90b2a 0x19742ca80e988ae 0x169c2d1405380a6 0x456177832f0172) (w 0x16520d3c3550b31 0x16fc07481bf84ae 0x166400b85ab0622 0xa02074c053034e)) (q (w 0x170c44385070a12 0x14c2cc845f01d2 0x5ec0de40e9834e 0x2e403882d10ea6) (w 0xf7412b859510f6 0x8fc23186790b7e 0x1c602980e9019e 0x127425a833b0629))))) (q (q (q (q (w 0x16c0f283711196 0x26c085822f04aa 0x6412b85c30252 0x14c00b85ab0266) (w 0x42e03887c70b2a 0xf74396882b08c1 0x16fc3eb85c30826 0x1654138810b0cca)) (q (w 0x8fc09980710f8e 0x14c00b85ab01d2 0xac4017808680a7 0x89c19a85ad0ed2) (w 0x33c46b89010b5a 0x454029407180a6 0x17ac29c82988217 0x19a40c288910c9e))) (q (q (w 0x1cb41bf837d0a52 0x104c13881910792 0x204a08ac13307ba 0x4a632f85eb0aaa) (w 0x85c08581150b29 0x64038813703e2 0x1c61ee80e90826 0x166c038810b037d)) (q (w 0x14e02983350fb2 0xa52038c02f0011 0x12ca074c3950722 0x914124820f0306) (w 0x1f22085c17d113a 0x80a08ac3cd069e 0x17f440f41378c4e 0x5f611d81a308b2)))) (q (q (q (w 0x68c0dc82070ff9 0x4dc0be8586834f 0x8ec2ea41378c4e 0x2411f81a682fb) (w 0x8ec15780c70182 0x4dc080817d0b2e 0x5f61018596826f 0x2dc0d1803103a9)) (q (w 0x21400440318bae 0x2dc01881630116 0x15437b85968063 0xc407d808b01be) (w 0xc42cb4055816e 0x1654138802c8063 0x166c00487e5065e 0x23c04286470dee))) (q (q (w 0x58c02a813700e6 0xaf2016c0b70062 0x16642cd818103ca 0x8dc0b1875704da) (w 0x31c0be81370416 0xc606385d5005a 0x68c0ea81710279 0x794105818080ab)) (q (w 0x8fc0d181b9034e 0x46402a88fb0b32 0x22c06580548117 0x4dc0be80310b36) (w 0xe4c14a402d805a 0x24c1844031871e 0x22e22c831680ab 0x1972049c39504f5)))))) (q (q (q (q (q (w 0x21fc08c40df853a 0x4de22a82a68233 0x94a090c12104c9 0x7bc33d41a78332) (w 0x1d415b84728373 0x186030813c80eb 0x51409a801504c5 0x142c34d82ed0e02)) (q (w 0x1a1c293805104e2 0x1c603882b0828b 0x6f61b8826b087d 0x22840eb84470821) (w 0xaec05f83a1063e 0x111c436813c83bf 0x10440ea81d30472 0x62c26741f7817e))) (q (q (w 0x10408241fd80a2 0x12a42568495053e 0x53c4098211041a 0x12d43af88bb0286) (w 0x7bc0cc84d1093a 0x83409040418316 0x7140d085ef027e 0x12d425d85e708d2)) (q (w 0x51a090c1330332 0x81c44a414785de 0x156c1b784848343 0x71625a84bf0cd2) (w 0x12141ed84010d91 0x4cc2f386691182 0x8363ef87f8840f 0xdc418f826b0321)))) (q (q (q (w 0x32617788310192 0x19a4300827d0809 0x88e13585e48323 0x159c1b8812b0f39) (w 0xf7433486010b4a 0xc8401b80f6846f 0x1fa43c98552849b 0x203400442518c02)) (q (w 0x6c30f42538d06 0x82c3db401b8122 0xb406585d5046e 0x836177820c84b7) (w 0x6ac06287290ae5 0x99609984c684c7 0xa3207ac1eb01e9 0x22441e688b50be6))) (q (q (w 0x1e6413c819e84ef 0xf943b541838306 0x3ac2d5419f842a 0xefa075c5b30622) (w 0x49e1eb812704ce 0x2412030c06300c1 0x196a031c3970476 0x11342278409106a)) (q (w 0x404016857e84cf 0x9ee095873c84f3 0xa06117839704cd 0xd2427883cd0859) (w 0x18342d6428d91a6 0x8e426683528533 0x152c0e7414b8296 0x52c0eb81d308a2))))) (q (q (q (q (w 0x2ae13a80aa839f 0x1a20e7c40b039d 0xa4407b80b500c2 0x81a030c0cb00c6) (w 0xc74190840904d6 0x18611d806080c7 0xbca034c1730279 0x2d61a88701013a)) (q (w 0xd4405a86e111a1 0x3ec1058904816b 0x18a0b9c75f1176 0xbec45c42078172) (w 0x8e6168853701ba 0x54a008c011119d 0x1d0c01280d30932 0x1c63788070804b))) (q (q (w 0x91a01ac03500d1 0x15fa034c195005a 0x120a00cc5a90032 0x6640a740d388e2) (w 0x54e0f58782829f 0x190c047842f0065 0x30c00440338652 0x6560e781d28187)) (q (w 0x22046c08d04d1 0x209a0e7c6090caa 0xa761778329011e 0x110a153c1ef0b21) (w 0xb82021c43d0086 0x42e1bd839d0216 0xa1614284070511 0x5260d981490369)))) (q (q (q (w 0x7720d9c39702c9 0x114c018833f07b2 0x7762fd81650c36 0x6b61f181ad0419) (w 0xd0c0bbc1770609 0x672154c19d0513 0xabe1a1842502ee 0xc0215bc3130a49)) (q (w 0x135c32f853f10ea 0x20ea15ec18b09a6 0x135c15e853f07be 0xafe1448592857b) (w 0x10fc006826f05c1 0xe7433486010d0e 0x19ac01385390a7a 0xbec03b834b05a2))) (q (q (w 0x6740ee859b07ba 0x3617c823f0686 0x2fc0fb840d03bd 0x180402141df865e) (w 0x14e4013810b097e 0xb4433582bd0a8a 0x166c1a2834b07ba 0xbe4006819d03ba)) (q (w 0xabc11f8343057e 0x1e9400e81ac801b 0x1eea00ec2ef064e 0xe1c1d682b5030e) (w 0x3f2013c4590116 0x98a021c095091a 0xe5c0304007800e 0xc841d788a8812b))))))) (q (q (q (q (q (q (w 0x42e1c4832b0196 0x61e16c82db0529 0x164a013c32b004d 0x21fc2cc41ad803a) (w 0xd6a0fbc59703bb 0x42c1c485bd01f6 0x163c0c083dd0416 0x7bc19583430262)) (q (w 0x9c0fb857b0b36 0xd0c0d683430b2e 0x9942c7410b801a 0x1c47480708263) (w 0x4c40c080bf0416 0xcbc3e78599049e 0x165c013859b0b2e 0x36006810b0686))) (q (q (w 0x165a038c1330399 0x8640a4410b833a 0x6b60cc807103e2 0x13142b683cb05ad) (w 0x73622f877103f2 0xf740e681ad0b1d 0x44a0d6c4250686 0x1f40d64113844a)) (q (w 0x3414485910b26 0x44c0a841ad8af6 0x10dc205841f07aa 0x73a089c45f086a) (w 0xee41dd813b0042 0x13140eb805900be 0x117c3b880cb03f2 0x140898761044a)))) (q (q (q (w 0x36c0338680800b 0x3a40a8822106a2 0xf4c1ea8491052a 0x10dc264841d083e) (w 0x19240f28157086a 0x4cc02880710bbe 0x7b422f80050b5a 0x16440d685870b7e)) (q (w 0x1600683430512 0x1600282890215 0x861a181b30b35 0x334205873f0e6d) (w 0x116c0ca843b089e 0x12ac0eb40598452 0xc64208405f83a6 0x8a402c839300be))) (q (q (w 0x5e4227405988b6 0x1401082a880cf 0x188c40040058b2e 0xe141924021858a) (w 0x98402440e98702 0x105c2a380f48093 0x5fc0c283ed0c9e 0xcac0f1410b8826)) (q (w 0xe24002834308c6 0x160068591000a 0x14029800d0b21 0x360298590800b) (w 0x44e17482e70a29 0x12b209dc6731025 0xe7a0a8c1eb03e6 0x146c1a886c30f2a))))) (q (q (q (q (w 0x55e168848b09ca 0x12613084fd0091 0x12c4181826100e9 0x12d425e81690cc6) (w 0xba4096407580fa 0x18b40b4807905fe 0x1f424584890cbe 0x130405a412d8332)) (q (w 0x1d432480790566 0x4b41a88045013a 0x11bc0f981eb0332 0x762022c41300fa) (w 0xdc429840d006a 0x14ac2e982fe806b 0x22fc2b085630c5a 0x4cc34e8880806f))) (q (q (w 0xd742ce407587ba 0x1e617782bb107e 0x3da04ec503073d 0x63403a4035806a) (w 0x18842b44075809e 0xc4c30a40b59002 0x149428d827504de 0x62408188fd0cfa)) (q (w 0x193a07bc04f05a6 0x18b42f5815305ba 0x4b60f588908207 0xb9c1ee87e710d5) (w 0x19a429f82ff07fe 0x146c28c851f0c5a 0xb4433083a504be 0x5a625c807d0202)))) (q (q (q (w 0x17e40bf812f0d39 0x1c40a481f0825f 0x7e42c740718332 0x117c1ee812f00e2) (w 0x14416886d70ada 0xdd42994149884a 0xe7c0aa83ef04be 0x146c29d88b90ad2)) (q (w 0x5220aac2d109ca 0x144458836502d2 0x526193859300fa 0x89c3b881a91009) (w 0x1c42cf85af03ca 0xf742dc857702aa 0xb4403e8365025e 0xdd4096407180a2))) (q (q (w 0xe0c3e4846f016a 0x52409780710826 0x164c03e805102d2 0x4b62bd82d1064e) (w 0x165a0a4c7170605 0x1c0c17f41698656 0x122c244862d0cd2 0x5e62a780db04fe)) (q (w 0x1e32096c12d02d1 0x18b427482ff0226 0x1440a4848b091e 0xa427582848227) (w 0x59c1ff82e704ea 0xc8a014c2ff00da 0x1b625f84cb0266 0x9fc09a882d0791)))))) (q (q (q (q (q (w 0x5a6163830302ce 0x89c0c6817b0069 0x125c04d80fb020e 0x44c258835101b6) (w 0x16dc1ee8051025e 0x7ac02285ad0972 0xd603e846f03e6 0xbfc0b482e70215)) (q (w 0xb1c16683dd00fa 0x14096859a820f 0x40431285b28217 0x3740c582b6825b) (w 0x4b42d9853702f7 0x5e4089412d80a2 0xc434783db02f3 0x122c2cf81e5012e))) (q (q (w 0x1f4028845301b6 0x106c09686d7012f 0x19b42cf412d88a6 0xe94368851b0796) (w 0x5fe0c582d102fa 0xf6c26d86590dc9 0x6261d287eb0a4a 0x21ec2c0847502fd)) (q (w 0xc9c1868779025a 0xc9c2c9417f8656 0x65622d8516831b 0x18f4227829107cd) (w 0xd420d6c397045e 0x3ec0ca41cd8136 0x15ec0c6807d047a 0x14dc080817a831b)))) (q (q (q (w 0x16a20bdc0510b66 0xd440a880610dc2 0x16e407d8113076e 0x12436e812f0106) (w 0x1440bd807d01ba 0x13fa0a8c2d10872 0x17ac146417b8c66 0x9d4137849f053e)) (q (w 0x62c0f786bf0286 0xf440ac84c2832b 0x11cc24380ad034e 0x4cc0ca804708d6) (w 0xe5c03082990332 0x1dc03f817b01f6 0x16240f7818b068e 0xb440a8887b0b02))) (q (q (w 0xc9c186817f031a 0x237c0d640618656 0x66409981c90136 0x10e40d280590b5a) (w 0x1de0be809680b3 0x183c03b84b90b91 0x16fc02881ed00b2 0xcac08580610b0e)) (q (w 0x186002830d064e 0xe7a03fc8310185 0x13a429286c30446 0x25e168848f0926) (w 0xec417b80930011 0x9a418487a506ba 0x1e404d80d700e6 0x2b61778051012e))))) (q (q (q (q (w 0xbfc01483fb0169 0x55c089862d01ae 0x4043ee85bb0b66 0x1f416880510dba) (w 0x51a014c0ad0b26 0x1de409640ad88a6 0xa601484e7015a 0xe7a085c4e70159)) (q (w 0x9ac1b886c30d12 0x44e16887f9104a 0x9743cd837100fd 0x35c03982690612) (w 0x14404b81130136 0x44a03fc2ef05a2 0x25e02880970afa 0x184404f826f0945))) (q (q (w 0xba417380f50206 0xbfc20181b5023e 0x27e03e865f0c5a 0x4bc04f80710b99) (w 0x52436e825f0202 0x164c0ab807d0092 0x126168802900a2 0x1240a8845b0501)) (q (w 0x142bd807f0052 0x1cc09d402980c2 0x18e42248269054e 0x12617785bb0826) (w 0x4ec09480d10e55 0x66420981b90426 0xbbc024859b03de 0xdac1cb81f48093)))) (q (q (q (w 0x12e42dd401d803a 0x12e42d440718b86 0xec402a407f8b56 0x20943f1820d0006) (w 0x16dc13285ad0196 0xe17785cb0fba 0x79c1b080e900dd 0xbbc001875d00ab)) (q (w 0x118c46f807a8007 0x3a41af829480df 0x124037807b870a 0x12fc0cd4049800a) (w 0x19d4294855b023e 0x1be20984790856 0xec02484270b1d 0x18400185990b2e))) (q (q (w 0xf12001c57b0052 0x1b409985050a62 0x90409a84f48093 0x36c3808875042a) (w 0x124c25384bf04a2 0x62c028850509f6 0x20ec0c8853880db 0x5a420183fb07fe)) (q (w 0x62c065806d05fe 0x172c1ee80490b5a 0x124c0e6823680db 0xd4083850509f6) (w 0x1b42db87dd0b32 0xf740f680490b5a 0x1f2c01ac5cb0b7e 0x1403080290006)))))))))) (q (q (q (q (q (w 0x1440bc80da8093 0x229c02285b280db 0x2224037404580fe 0x144a037c5b303de) (w 0xb8c10582ff0aba 0x3ec0658639049a 0x1b61ee807d00da 0x158c13a8135038d)) (q (w 0x1b41b888bf006e 0xf74022806f00fa 0x1242cc875100e2 0xa40308005006a) (w 0x16da001c57b0006 0x16fc0f6807700b2 0x161c02884e7015a 0x184001801d006b))) (q (q (w 0x16da00ec029000a 0x16fc0f680590972 0x14401a8599003a 0xa403080050b0e) (w 0xe00188590006 0x27200bc0170b55 0x2e4084824d06e2 0x7c403a820b0ae2)) (q (w 0x2405e82ba803b 0x11940bb808d06ba 0x14c19782ef08fa 0xb4400e40298166) (w 0x1cc3b4401d87ba 0x15a41d2816701f6 0x138c27d85190156 0x742d480bf046e)))) (q (q (q (w 0xcbc2dd80290b66 0x204a00ec2d100a6 0x9942cd4029838a 0x1fe40de8824806b) (w 0x14e405c86690c02 0xde19785b10cd6 0x2fc421807908c9 0x14c1978035006e)) (q (w 0xd400e4037803a 0xf0c12187a2806b 0x9f4055839f0ad2 0x19a430086870a42) (w 0x14e429e85430c5a 0x166c168866b0a76 0x7401b8035002e 0x93200ec597065e))) (q (q (w 0xd605c8389021a 0x10aa01bc1f10416 0x16642a88413054e 0x16a405f87cf046e) (w 0x14c1ee832f006e 0x15041508200806f 0xdc2dd4045865a 0x434022403780a6)) (q (w 0x11601d832f08ba 0xf3c08284970dd5 0x14fc3af8745031e 0x1abc2ad855909b6) (w 0x1142cc81ef0c82 0x62c1cd80cf07ba 0xc00e80370b36 0xa9c014401d800a))))) (q (q (q (w 0x1fe4413826b00e6 0x2441880bd0062 0x14c19782ef011a 0x2ac2fc86948053) (w 0x14e42978153029e 0x154425a84e309f6 0x20c2ff820705c6 0x15342dc80290b66)) (q (w 0xb4421c80b3065e 0x16a2014c0530b6e 0xa6029802903be 0x6bc02381670b81) (w 0x5cc09f814303de 0x134424e84fb07be 0x9ac2048063007a 0x2e430c85ff072e))) (q (q (w 0x10201bc1330316 0x172405c839700c6 0x4cc06780370b7e 0xa4197854d1032) (w 0x23ac04a858e806f 0xdc40c801701ee 0x77c2d640178052 0x1f1a00bc037002e)) (q (w 0x1400e801708b2 0x9ec16140038006 0x1613883dd0cd2 0xe2a00bc47f0491) (w 0x3b4214401d8136 0x14c4130d5e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099287204209620992004),(1,1761333),(2,1860087259941806167),(3,14429905043),(6,1253440),(7,99143871261569238558179398),(8,12545119086195436290053),(9,53329535344645),(11,3984857043629607616544),(12,819690320177823768),(13,968391030155026484),(14,5571132902835755360264),(15,869295345074798742),(16,4686022487209388138528),(17,16979255381),(18,89462540027538740001038357),(19,140202833838295),(20,940872817863780186874907836476),(21,202868418658342),(22,100609676443681),(23,104465886683271),(24,140202699579596),(25,9482765982804229693492),(26,1013428677844123801),(28,65288746569257355052261526),(29,15101288663),(30,495449290022715430),(33,3136239259495308664849),(38,162730271252497),(41,1581209),(42,1139534415213011093),(43,8191327264453717729412),(45,1148539963723727008),(46,17248559230),(47,9445881496906719748246),(50,123708950913159),(51,1153061707239112847),(52,11806740434629761155120),(53,968374536943902772),(58,69825498374161),(61,1013432526336352469),(64,69825297129527),(66,84122639949876),(67,117108257235078),(68,972894630654926900),(69,17114603739),(71,117108257234996),(72,117107988668468),(73,118761685901447),(75,65289927318461723659411476),(76,69824827482160),(81,436900845264011296),(87,972861642084851764),(88,7969817686545534189713),(89,14429659283),(90,572024229395660879),(93,100615582834820),(97,118207634522244),(100,65289927318482616729968695),(105,19647369106217581253271556),(106,19647258394216945212899348),(108,10331000868598607716360),(110,53330676228116),(111,4685909891720541372436),(112,7969714099905611603977),(117,1139534415010627648),(120,436900846740176918),(121,8264713370899871080468),(124,72241508932129015689560210),(126,1441187618913198097),(133,1148557007697666261),(135,1153027620231135377),(138,572025878663004237),(140,2072801),(141,16980295892),(144,1391660117975818293),(146,11611185204),(147,138002468020357),(152,100064081485877),(155,140204712927284),(156,391858251249369095),(159,162732083437604),(162,1896063277516324889),(165,9408965499556786987158),(166,360326456787992584),(170,1030004500655497132763836489753),(173,13578244850608490659885),(174,193528878342176),(176,1148557007093506231),(177,100615381483572),(178,140204712902876),(179,12544200348022692020230),(182,17046446167),(183,17047486551),(184,100617059221556),(187,14765711573),(190,123155503390753),(192,572025876515373116),(193,14906365363179621851174),(195,123709689569425),(196,5192928284423000345821440381419552),(203,124831036756731551350833174),(206,138552692973661),(207,1720444885033033775),(208,76169411041233787805909126),(209,12282388532),(216,100615582687284),(217,140204712886487),(219,139101174423604),(221,103366039601204),(223,14362337377),(225,15237506048676554334263),(229,18740379517029239962648584),(237,8523595863),(238,15101255804),(239,140202162446489),(244,37782252628212986168188974),(250,122060220833998),(253,1139512972588269620),(254,292768064330792985),(255,1139516821348810804),(257,83569393803297),(258,69824827482120),(260,138551150108725),(269,140204712640686),(270,4648863265240792809516),(271,869295344940400692),(277,106115691085876),(278,1148557006153900192),(281,9445881521099196784812),(282,17114325164),(284,12987985061901320593433),(293,9445602263833748177041),(297,65289927318509008431759492),(299,8523620439),(301,65289927183370225700995120),(307,9445881505704557863102),(308,972895731307413637),(310,16980386005),(313,5838921753),(315,6247291675881085185386301987373062),(316,5608247083309310836769),(321,140204712583220),(325,104465886642228),(329,108207052182773762571419671),(333,4575283472122811891756),(334,968391031631585332),(338,5608377720134768689176),(339,105561505374261),(341,202316515500080),(342,29319919473864322891063304),(344,972878135564640392),(348,633902378433400170124653822164),(352,7969961829217641693209),(356,233654744612912),(357,1585335794821341216),(359,495449289687285792),(366,1711554783766814797),(367,15101239489),(373,4612122917624860950560),(376,117112150016197),(379,122060287959187),(382,414379000178802756),(389,103366375022644),(391,3579060201954503729177),(397,14361747481),(415,77380661434345523942768693),(416,17114603733),(419,4612100396326712680468),(420,1711436583985127484),(427,1148539963723669654),(428,162731412193305),(430,139103053717710),(433,1148557006153900198),(435,2951794321361308139528),(437,138553499295951),(449,4686035998008270356560),(467,1153044664272191640),(469,47832447205398),(474,227057674494007),(479,138004548583588),(483,106115154231348),(501,123709488275606),(508,69827377504311),(510,4686026997953894735910),(536,117109934825524),(541,9445881521098123124919),(543,1720571878760497222),(544,1720444883154198590),(548,14429642884),(560,4686022494354066038822),(564,3481897),(566,391859900382388246),(576,15237582613718174720038),(584,3514649),(585,3547417),(589,3252517),(592,2892073),(593,495449290022633497),(595,3547433),(599,1153060607726960694),(603,37781330218940160975093792),(604,4612100396326712680473),(621,3547457),(622,100617260679231),(623,3209994707843707756548),(624,178676679950412),(627,140202431152343),(631,222657145061452),(635,66498890031595289398247476),(646,117110270533684),(648,210015244476503),(649,210015244755006),(651,1153061706769375392),(656,3514721),(659,180325745983513),(662,572024230267854903),(671,3481969),(676,1333171053019660326),(678,140204712845465),(687,968389374981496855),(706,1139528367697231896),(710,106114818875444),(743,106115691372596),(744,12886081585),(746,104465886789684),(749,4685765762786557034528),(750,69827176153143),(755,3383607),(756,9372081019710281875609),(757,3416445),(758,37783433305411993916112928),(762,84122438606985),(763,106390084249001693230407705),(768,3383679),(769,47833453879318),(770,4612235518062315143248),(771,1589839394113216572),(773,116556621946973),(779,563000535318634528),(782,1148557007965921332),(783,100616321007668),(787,140200014716980),(788,97866468073524),(789,140200014921878),(790,3416405),(792,6567725519855788933144),(794,106115556671540),(795,7084351447509968093238),(799,104465886666804),(806,100616455241780),(809,1148541612990840974),(811,990910679572750469),(814,8322211925),(819,8302007694811181654068),(820,3383655),(821,202318663131201),(823,4686035980413936468000),(833,896316943107244164),(835,3449161),(838,3579091732649788833800),(840,968379483134885942),(841,869295345343234198),(843,3320792278522472734724),(847,140200014921881),(858,37783433354935644281241632),(863,436887651124297736),(875,105559626096665),(888,972865490711134341),(890,436900847076171858),(891,79171347292193),(895,216193674982400020),(896,162730942447641),(901,17181712599),(904,140750441906321),(908,15101255873),(910,1585320401322582033),(912,4058675554468357259286),(915,12282159236),(918,4686035992509101301808),(922,130868544510761265497579528),(932,9445602261084432236694),(936,15101264065),(938,1153045212618424492),(939,116558434312327),(942,9335065929974743187604),(943,175926223011872),(952,118210453495986),(955,8191322747111268819079),(964,1711436584052072507),(966,180325276237849),(971,76170591758970140204089492),(976,1824027674583752780),(979,140202162446514),(981,1771058585455820980232),(989,1153061709118423246),(995,17181630617),(998,17114603736),(1000,9335065929974743072916),(1003,17114603673),(1004,17114529985),(1008,972895731106103430),(1010,118757524643975),(1013,4058720595962860273696),(1018,100617260753049),(1023,139102651064513),(1028,222855504344242878904793227270),(1031,100617260425255),(1033,1387141674270367764),(1035,9445881505701604622486),(1044,17181712537),(1047,9445881507353825247377),(1048,122060220833927),(1050,1130525566757953671),(1051,9445881507354093682848),(1053,202317522141249),(1056,17114833112),(1057,17181614233),(1059,1013428675696337044),(1061,314474552932145121907286990903),(1063,8302034750497363517593),(1069,1144052858851360960),(1075,1139534415213011092),(1081,38386900045993434027507756),(1084,119311306506264),(1085,119302783664152),(1086,27203967239144242988359686),(1090,15238406781245405315094),(1096,4612176960270029504558),(1097,1148555359906439358),(1111,4685765758937796444168),(1115,104465887019047),(1118,1153061709319733421),(1128,26575585329),(1134,10805051408),(1135,12953329760),(1146,1000371018179327176932072103989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xfd400783df09c1 0x181c37a400f87ee 0x53201bc2d1073e 0xd24277404184e2) (w 0x14042b288f505ba 0x1160f784d70ab2 0x126001816f0b29 0x58411680ef00bd)) (q (w 0x106c229843b0452 0xe641ae833e80b3 0x14640ae816480bf 0x114c078819706e2) (w 0x17a030c2710836 0x163c02c84af0476 0x114c21c8061014a 0xc2ca857b0236))) (q (q (w 0x5d41b1858e80b3 0x8bc10d889304e6 0x16542bd80590dae 0x16600180490836) (w 0x114c02c88430235 0x1662cb80030092 0x6ac228814b01f1 0x8ec05b840b0352)) (q (w 0xd5a02fc3710d3e 0x1a341b383710136 0x163c13882d100a2 0xc3c2c8406184e6) (w 0xc2ca827100c2 0x7841f3823280c3 0x43c10483990326 0x15b4125805b04b2)))) (q (q (q (w 0x1b5c07f845b0452 0x9cc2c7806101f6 0x9da02dc0030b2a 0x29c05483770422) (w 0x28c0908017096e 0xbac0c581330756 0x1664153827105a2 0x15ec02985910332)) (q (w 0x4e412f887c802f 0xbf41a3837306ee 0x182c2c9803705ca 0x204a030c19905a2) (w 0x484020809b01c2 0x18419a818b0756 0xb440cc801701f6 0x15ec02982a70b22))) (q (q (w 0x62c00740178b32 0x147428f86870a7e 0x9c416882eb0746 0x2c43f28086801f) (w 0xcd400780fb0dee 0xdc0ce834f069a 0xa9c00b858f00be 0x16c2bd80530b22)) (q (w 0x12400185950b32 0x162a007c59700b2 0x20ba00bc5bb00a6 0xde22c808b030e) (w 0x95412c815f003d 0xe341178066803f 0x144a024c09b0ca6 0x1661ee86010386))))) (q (q (q (q (w 0x19a43008873087d 0x1ad426883cf079a 0x83c209818b0ebe 0x7a02dc181042a) (w 0x26c46f82270e92 0x15ec139846d0b1e 0x118c16f859300a6 0x7e00185950736)) (q (w 0x17e00781190b31 0x164409887cd0b35 0x1860078331003e 0xa604c85110051) (w 0x15b401480370b35 0x13542ab856301fa 0x16440c5839b028a 0x211a014c33105f2))) (q (q (w 0x82c158802f010e 0x166c02d818101f6 0x9c4014857b0fae 0x184198859103de) (w 0x3c00f80030b2a 0xb24022402980be 0x83c04c837d1122 0x7bc0ed8181042a)) (q (w 0x61c41b402f8316 0x10c1a1856d0222 0x22c414857b0972 0x7bc017859b08b2) (w 0x164402f80290b26 0xc0078595003e 0x79403980d48007 0x7e16f85b4801f)))) (q (q (q (w 0x1702010c37b0041 0x6ac349402981d6 0xbc43ae402f818a 0x4cc01540378fa2) (w 0xae2c7866b0426 0x166400180330f8d 0x13dc03280368067 0xc28640378cae)) (q (w 0x116069813e8087 0x95c19a88410b35 0xd8401b405b8b2a 0x23c02d85970666) (w 0xce2cc80330006 0x6c01bc00704a5 0x244134401b8346 0x84c1ee82ce80b7))) (q (q (w 0x17c12d857e80bf 0x17e001818b0406 0x161c02ac05510cd 0x1604085858b00be) (w 0x1664186803310f2 0x1afc2af87aa80bf 0x4040288133055a 0xb02030c2d10316)) (q (w 0x18e19382ef0dae 0x62c457801b0b59 0x172c2db817d00a2 0xc9c085806300aa) (w 0xc2cc803300be 0x165a00dc5990ffe 0x6c2cc826d037e 0x112c45e823480ab)))))) (q (q (q (q (q (w 0xf40c483db0686 0x4cc0c5827105a2 0x106c141857f0406 0x1542c582a508a6) (w 0x6c2ca80330b2e 0xce001859904da 0x9cc2cd82830b1d 0x16542cc803300aa)) (q (w 0x16da00dc0030036 0xc0db403384ae 0x1561ee852c807b 0x7a202dc00300b5) (w 0x67c22082450596 0x124c30084d90a4a 0x104c01084890922 0x60c16587a08043))) (q (q (w 0x12942f384810a42 0x72c06d8025093a 0x14409988af0042 0x8600182130202) (w 0xbc21880cd0011 0x16542c8858d043e 0x22012c0030346 0x2cc14e80311062)) (q (w 0x30c3f0402f8006 0x1602018c2ef0192 0x5a02fc7d9005e 0x6c00c805f0062) (w 0x15ea00cc00300b6 0x6c212885b005e 0x6600c823f00b6 0x1ec41882f70011)))) (q (q (q (w 0x16c00c802f8076 0x6617c887b0b2a 0x6c2c780210b2d 0x86193805b005e) (w 0x1bfa01dc2ef00c1 0x139c0be879700e6 0x4cc01d85cb0316 0xc9c17780cf084a)) (q (w 0x16b413c82c08077 0xc9c17780cf0076 0x16c010802f0006 0x642ca801b064e) (w 0xc9c02d80308043 0x11241f5402f8036 0x1e5c03980968063 0xd0c1b581f5067a))) (q (q (w 0xbbc212839b02ee 0x16da01dc01b064e 0xc202fc5cb0fb2 0x17a018c32700b6) (w 0x6401780310076 0x16542c783270042 0x861fc801a8033 0x1afa017c2710c05)) (q (w 0x4cc04780e5007e 0x26c2bd800304e2 0x166a018c019005e 0xc42cb857b0fae) (w 0xcd42bd40218042 0x2212010c0210063 0x9cc010403b8bce 0xa1a010c58f0032))))) (q (q (q (q (w 0x12740258141002a 0xfc020401589c6 0x23c05780e50ba2 0xc400187d90b02) (w 0x95c00b802f0136 0x9cc010801905a2 0x2bc2e840318032 0x23c3eb80170e5a)) (q (w 0xcc4138801b0b02 0x165c19887510006 0x84018801904e6 0xdc2ca40198b1e) (w 0x68c21882f910f6 0x18fc00440218006 0x58c08e801c8063 0x62c06e80730c3e))) (q (q (w 0x640108051005a 0x1c9c1e3401d8006 0x6400e80248043 0x18ac0608030803b) (w 0x9600181a30476 0x740d1843102da 0xa2a00ec0030032 0x171c018c66f0416)) (q (w 0xda01fc003005a 0xde00181a3064e 0xd0400f818b007d 0xdc00e801b0b8a) (w 0xc00c81a30862 0xb4018858a803f 0x4ac26e40318006 0x11a426c870100d2)))) (q (q (q (w 0x14406c848f0922 0x10c40c5802d0062 0x6400d80430346 0x68c21880250006) (w 0x1602018c0030032 0x5201bc59705be 0x22434b8009101e 0x149c3c6825d052e)) (q (w 0x814002837d09c6 0x9c4028833103b6 0x6c17c85b70b76 0x10c40188037003e) (w 0x64021801d0346 0x68c21880210006 0x10c401280030032 0x6600180190346))) (q (q (w 0xf7402a813307f9 0xdcc02388088037 0x10401782fd06ee 0x19741a682e50dea) (w 0x642c9401d85a2 0x84c0c585da803f 0x6cc1a181888043 0x162c168803188a6)) (q (w 0xdc2a6859a806f 0x19742ca80210316 0x112010c01f0b32 0x129c31682470022) (w 0xe94292851b09b6 0xd3430b818b05a2 0x4600f80210006 0x80c2a6802b0b35))))))) (q (q (q (q (q (q (w 0x7c2cc865d0b2a 0x17d402b40218022 0x2e41cb80e70de2 0x1f1c19780b308ca) (w 0xde07d823f0736 0x62c01b801d0b29 0x7c01084250022 0x24c41a87ba803b)) (q (w 0x741014021872e 0x163c2bd800d0022 0x1c74250804c801b 0x7632e85948023) (w 0x4c3d580a10001 0x4cc0c580dd00a2 0x8e2000c0030202 0x14439a84ed0a4a))) (q (q (w 0x40c5810103fa 0x1e2410e4001801a 0xf8426d85eb048e 0x17dc3f585250a36) (w 0x4041a686170316 0x16bc018801c8027 0xb4400c85ab0202 0xac2d8818b001a)) (q (w 0xb4401580130002 0x3400c80010b56 0x18141ba884a8003 0xb4405a8383022a) (w 0x15b2009c41307ba 0x18d403a845f0e22 0x76001834d033a 0x8ac2cc88dd03fd)))) (q (q (q (w 0x9d4316816700e6 0x44251815504de 0x642c883dd003a 0xae0018133003e) (w 0xac209801308c1 0x6409983dd003a 0x672009c01f0b22 0xc1a1859b0c3a)) (q (w 0x116c46e8516803b 0x9cc00885950b36 0x640998591003a 0x163c000800d0026) (w 0x3600181ba8003 0x68a008c0030109 0xc09140138006 0xae0018124803b))) (q (q (w 0x58a018c0030ba9 0xc18540378006 0x10e0018626807f 0x18a2022c00302e1) (w 0xc31f40478006 0x13600181b08097 0x4da02bc0030c99 0xc2e7405b8006)) (q (w 0x186001858c80bf 0x7ea031c0030ccd 0xc1e340658006 0xb6001802c80cf) (w 0x22001c00300d5 0xaac14d40698fca 0x20ec1f8841902b6 0x20402a84d10a72))))) (q (q (q (q (w 0x62c10983b507ba 0x1ae000859680ab 0xa4c01d406d83ba 0x2c00e403b8cd2) (w 0x4443bb849b0012 0x1c042a4818511a2 0x160401d849d06b2 0x1c641c482f7006a)) (q (w 0x177410582170656 0x104c035813307ba 0xa2005c01b00da 0x2c2ca865d00aa) (w 0x137a00dc01900d6 0x1cb402c8015042e 0x4cc138802f0bba 0x6c209800b0b2a))) (q (q (w 0x13c16a80408017 0x6e005859a802b 0xae41b681270011 0x16c01082f7046a) (w 0x22c013838704ce 0xcac00c801b08b2 0x44034401b80d6 0x26c08b806301c6)) (q (w 0xcdc00a802f0af2 0x2c00b858b0316 0x400d85970b2a 0xa8c1df87ba8017) (w 0xac1b6828f07ae 0x4440c388170766 0xe340c580150ad6 0xbc04d80490b02)))) (q (q (q (w 0x116404587d70b0a 0x642cb85950016 0x6c18d801b0002 0x1a0c42740018b1e) (w 0x2e0008013009a 0x192008c1df0bd1 0x5600080310462 0x5400880190ead)) (q (w 0xdc02b8045027a 0x46000823f0196 0x5602287570279 0x64065803700ae) (w 0xea401c40178002 0x13405d80030016 0x1c2c00b80010026 0x400380110656))) (q (q (w 0x1cc0f2800c8007 0x75400a8036800f 0x2e00080130032 0x37c1a680070bd9) (w 0x104c000801306f2 0x43401c40078cba 0x13419b80bb0fea 0x460d0803e801b)) (q (w 0x1c9c01f800f008d 0x1652007c00b0136 0x4c00640038006 0x22dc390400d8002) (w 0x19bc138809b0416 0x165c006800b07ba 0x1c172818b0026 0xb4001801f0cba)))))) (q (q (q (q (w 0x33c00740078002 0x4021859a801f 0x31c0084015800e 0x18c4008c0250476) (w 0x8fc00981c10b16 0xc00f80230002 0x62c0078015000e 0xe0008013005a)) (q (w 0x35c0048073008d 0x8c40328464800f 0x5c01887c7001a 0x40e084390d22) (w 0x16ea007c0030b6a 0x4c2da800f0f4e 0xcc007c0010006 0x122400340158006))) (q (q (w 0x14404d80c70182 0x342c0800b000a 0x16cc32e8013002a 0x4001800f0032) (w 0x16ec0088636800b 0x16cc0078023000a 0xc00981c10032 0x1dc42ca40038002)) (q (w 0x1600080130006 0xf42cc80f3003d 0x240238073000a 0x17c02580670182) (w 0x1e00080130006 0x1c004c4630ea9 0x74409e816b00c2 0xc02f804b0026)))) (q (w 0x641d340078002 0x14186800300a6 0x24003800300ba 0x12c0e8813d02d6) (w 0x4c001805f00c2 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h51 h56 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u20 := (R (R (R Z3943 u14 14) u78 78) u84 84)
  have u36 := (R (R (R Z3949 u14 14) u78 78) u100 100)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1541,(R u57 Z2927 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z480 u14 14),(R u36 Z1822 36),Z3341,(R Z480 u14 14)⟩,⟨Z796,(R (R Z2141 u44 44) u58 58),Z3712,Z796⟩,⟨(R u56 Z1191 56),Z2409,Z3925,(R u56 Z1191 56)⟩⟩,⟨⟨Z87,(R u79 Z1582 79),(R u121 Z3143 121),Z87⟩,⟨Z520,(R u101 Z1933 101),Z3510,Z520⟩,⟨(R u20 Z897 20),(R Z2221 u123 123),Z3762,(R u20 Z897 20)⟩,⟨(R u57 Z1251 57),(R (R Z2458 u44 44) u64 64),Z4039,(R u57 Z1251 57)⟩⟩,⟨⟨(R u20 Z147 20),Z1609,(R (R Z3234 u59 59) u64 64),(R u20 Z147 20)⟩,⟨(R u79 Z550 79),(R u101 Z1998 101),Z3572,(R u79 Z550 79)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2325,Z3830,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨Z1341,(R u51 Z2613 51),Z4122,Z1341⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1727 36),Z3306,(R u79 Z331 79)⟩,⟨Z613,(R (R Z2063 u100 100) u120 120),Z3635,Z613⟩,⟨(R u85 Z1106 85),Z2367,Z3882,(R u85 Z1106 85)⟩,⟨(R u85 Z1482 85),(R u56 (R u51 Z2813 51) 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1551 u78 78),(R u121 Z2940 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z495,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3432,Z495⟩,⟨(R u79 Z808 79),(R Z2167 u122 122),Z3718,(R u79 Z808 79)⟩,⟨(R u20 Z1199 20),(R u79 Z2415 79),Z3938,(R u20 Z1199 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1586,(R (R Z3180 u58 58) u64 64),(R u1 Z103 1)⟩,⟨Z532,Z1957,Z3517,Z532⟩,⟨(R u114 Z929 114),Z2253,Z3786,(R u114 Z929 114)⟩,⟨(R u121 Z1274 121),Z2471,Z4050,(R u121 Z1274 121)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1632 u28 28) u64 64),(R Z3258 u123 123),(R u36 Z156 36)⟩,⟨(R u79 Z556 79),(R u56 Z2019 56),Z3578,(R u79 Z556 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2335,Z3854,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R (R u51 Z2619 51) u52 52) u59 59),Z4139,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R Z349 u69 69),(R u114 Z1758 114),Z3318,(R Z349 u69 69)⟩,⟨(R Z617 u92 92),(R u57 Z2074 57),Z3656,(R Z617 u92 92)⟩,⟨(R u21 Z1142 21),(R Z2378 u78 78),Z3886,(R u21 Z1142 21)⟩,⟨Z1504,(R u56 Z2862 56),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1558,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u1 Z43 1)⟩,⟨Z505,(R u101 Z1891 101),Z3437,Z505⟩,⟨(R u79 Z812 79),(R (R Z2191 u44 44) u59 59),Z3724,(R u79 Z812 79)⟩,⟨Z1216,(R u79 Z2421 79),(R (R Z3946 u14 14) u78 78),Z1216⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1591 79),(R Z3205 u122 122),(R u65 Z117 65)⟩,⟨Z541,(R u37 Z1974 37),Z3524,Z541⟩,⟨(R u20 Z944 20),(R u124 Z2261 124),Z3792,(R u20 Z944 20)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2484,Z4064,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R Z1653 u92 92),(R Z3263 u123 123),(R u36 (R u20 Z161 20) 36)⟩,⟨Z566,(R u56 (R u36 Z2028 36) 56),Z3614,Z566⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2346,Z3873,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z2778 u50 50) u53 53),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u51 (R u36 Z1773 36) 51),Z3323,(R u65 Z450 65)⟩,⟨(R u79 Z760 79),(R u121 Z2096 121),Z3665,(R u79 Z760 79)⟩,⟨(R u85 Z1166 85),Z2382,Z3903,(R u85 Z1166 85)⟩,⟨Z1515,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1571,(R u57 Z3117 57),(R u65 Z64 65)⟩,⟨(R Z511 u78 78),(R u37 Z1907 37),Z3488,(R Z511 u78 78)⟩,⟨Z822,Z2203,Z3758,Z822⟩,⟨(R u57 Z1239 57),(R u79 Z2428 79),(R (R Z3959 u14 14) u78 78),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1597,Z3211,(R u65 Z128 65)⟩,⟨(R u79 Z545 79),(R u101 Z1987 101),Z3566,(R u79 Z545 79)⟩,⟨(R u51 Z956 51),(R Z2271 u100 100),Z3826,(R u51 Z956 51)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u116 (R u114 Z2579 114) 116),Z4077,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z1657 u92 92),(R u124 Z3296 124),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z590 u28 28) u44 44),Z2046,Z3618,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1083 21),Z2356,Z3877,(R u21 Z1083 21)⟩,⟨(R Z1393 u123 123),Z2799,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z473,(R u51 Z1785 51),Z3331,Z473⟩,⟨(R u79 Z776 79),Z2117,Z3680,(R u79 Z776 79)⟩,⟨(R u85 Z1171 85),Z2388,Z3917,(R u85 Z1171 85)⟩,⟨Z1530,(R u57 Z2923 57),Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1544,(R u57 Z2928 57),(R u65 Z19 65)⟩,⟨(R Z484 u14 14),(R u36 Z1831 36),Z3412,(R Z484 u14 14)⟩,⟨Z797,(R (R Z2143 u44 44) u58 58),Z3713,Z797⟩,⟨(R u20 Z1193 20),Z2411,Z3929,(R u20 Z1193 20)⟩⟩,⟨⟨(R u1 Z90 1),Z1583,(R u121 Z3144 121),(R u1 Z90 1)⟩,⟨Z521,(R u101 Z1936 101),Z3512,Z521⟩,⟨(R (R Z908 u17 17) u50 50),(R Z2222 u123 123),Z3763,(R (R Z908 u17 17) u50 50)⟩,⟨(R u121 Z1265 121),(R (R Z2460 u44 44) u64 64),Z4041,(R u121 Z1265 121)⟩⟩,⟨⟨(R u20 Z149 20),(R (R Z1628 u28 28) u64 64),(R (R Z3236 u59 59) u64 64),(R u20 Z149 20)⟩,⟨(R u79 Z551 79),(R u101 Z2000 101),Z3574,(R u79 Z551 79)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2329,Z3831,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨Z1358,(R (R (R u51 Z2615 51) u52 52) u59 59),Z4123,Z1358⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1737 u33 33) u50 50),(R u124 Z3309 124),(R u79 Z334 79)⟩,⟨(R Z614 u92 92),Z2064,Z3652,(R Z614 u92 92)⟩,⟨(R u85 Z1107 85),Z2369,Z3883,(R u85 Z1107 85)⟩,⟨(R u85 Z1487 85),(R u56 Z2814 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨Z35,Z1553,(R u121 Z2941 121),Z35⟩,⟨Z499,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3433,Z499⟩,⟨(R u79 Z809 79),(R Z2169 u122 122),Z3719,(R u79 Z809 79)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u79 Z2417 79),Z3939,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1587 79),(R (R Z3181 u58 58) u64 64),(R u1 Z104 1)⟩,⟨(R Z533 u15 15),(R u37 Z1960 37),Z3519,(R Z533 u15 15)⟩,⟨Z936,(R u124 Z2255 124),Z3787,Z936⟩,⟨(R u121 Z1277 121),Z2474,Z4054,(R u121 Z1277 121)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1634,(R Z3259 u123 123),(R u36 (R u20 Z157 20) 36)⟩,⟨(R u79 Z557 79),(R u36 Z2022 36),Z3579,(R u79 Z557 79)⟩,⟨(R u85 Z1060 85),Z2340,Z3861,(R u85 Z1060 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2753,Z4140,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1765,Z3319,(R u1 Z408 1)⟩,⟨(R u79 Z660 79),(R u57 Z2076 57),Z3658,(R u79 Z660 79)⟩,⟨(R u85 Z1156 85),(R Z2379 u78 78),Z3895,(R u85 Z1156 85)⟩,⟨Z1507,(R u56 Z2863 56),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1560,(R u57 Z3106 57),(R u1 Z44 1)⟩,⟨(R Z506 u78 78),(R u101 Z1895 101),Z3439,(R Z506 u78 78)⟩,⟨(R u79 Z813 79),(R (R Z2193 u44 44) u59 59),Z3742,(R u79 Z813 79)⟩,⟨Z1222,Z2425,(R (R Z3950 u14 14) u78 78),Z1222⟩⟩,⟨⟨(R u65 Z118 65),Z1592,(R Z3206 u122 122),(R u65 Z118 65)⟩,⟨Z542,Z1983,Z3525,Z542⟩,⟨(R u51 (R u20 Z945 20) 51),Z2262,Z3816,(R u51 (R u20 Z945 20) 51)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2485,Z4068,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z172,(R Z1654 u92 92),(R u124 Z3291 124),Z172⟩,⟨Z567,(R u36 Z2029 36),Z3615,Z567⟩,⟨(R u21 Z1077 21),(R Z2351 u14 14),Z3874,(R u21 Z1077 21)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u114 Z2796 114),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z459,(R u36 Z1774 36),Z3325,Z459⟩,⟨(R u79 Z771 79),(R u121 Z2100 121),Z3666,(R u79 Z771 79)⟩,⟨(R u85 Z1167 85),Z2383,Z3907,(R u85 Z1167 85)⟩,⟨Z1518,(R u56 (R Z2882 u52 52) 56),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1577 u15 15),(R u121 Z3132 121),(R u65 Z69 65)⟩,⟨Z512,(R u37 Z1908 37),Z3491,Z512⟩,⟨Z823,(R Z2217 u123 123),Z3759,Z823⟩,⟨(R u57 Z1242 57),Z2435,(R (R Z3960 u14 14) u78 78),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1598 79),Z3231,(R u65 Z129 65)⟩,⟨Z546,(R u101 Z1995 101),Z3568,Z546⟩,⟨Z979,(R u37 Z2278 37),Z3827,Z979⟩,⟨(R (R Z1337 u92 92) u122 122),(R u116 (R u114 Z2580 114) 116),Z4078,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z1658 u92 92),(R u124 Z3297 124),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z591 u28 28) u44 44),Z2052,Z3619,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1085 21),Z2358,Z3879,(R u21 Z1085 21)⟩,⟨(R u21 Z1449 21),Z2806,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z474,Z1809,Z3333,Z474⟩,⟨Z777,Z2135,Z3707,Z777⟩,⟨Z1182,Z2390,(R (R Z3918 u14 14) u78 78),Z1182⟩,⟨Z1533,(R u57 Z2924 57),Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1547 u78 78),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z21 65)⟩,⟨Z488,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3417,Z488⟩,⟨(R (R Z799 u14 14) u15 15),(R Z2164 u122 122),Z3715,(R (R Z799 u14 14) u15 15)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z2413,Z3930,(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨(R u1 Z92 1),Z1584,Z3158,(R u1 Z92 1)⟩,⟨Z522,(R u101 Z1939 101),Z3514,Z522⟩,⟨(R u114 Z927 114),Z2250,Z3764,(R u114 Z927 114)⟩,⟨(R u121 Z1268 121),(R (R Z2461 u44 44) u64 64),Z4048,(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1629 u28 28) u64 64),(R Z3237 u59 59),(R u36 Z150 36)⟩,⟨Z554,(R u36 Z2016 36),Z3575,Z554⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2330,Z3832,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R (R u51 Z2616 51) u52 52) u59 59),Z4124,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z344 79),(R u114 Z1755 114),(R Z3314 u120 120),(R u79 Z344 79)⟩,⟨(R Z615 u92 92),(R u57 Z2067 57),Z3653,(R Z615 u92 92)⟩,⟨(R u85 Z1111 85),Z2372,Z3884,(R u85 Z1111 85)⟩,⟨Z1500,(R u51 Z2824 51),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1554,(R u121 Z2944 121),(R u1 Z37 1)⟩,⟨Z500,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3434,Z500⟩,⟨(R u79 Z810 79),Z2170,Z3721,(R u79 Z810 79)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R u79 Z2418 79),(R (R Z3944 u14 14) u78 78),(R u56 (R u20 Z1201 20) 56)⟩⟩,⟨⟨(R u65 Z115 65),Z1588,(R (R Z3184 u58 58) u64 64),(R u65 Z115 65)⟩,⟨(R Z534 u15 15),(R u37 Z1971 37),Z3521,(R Z534 u15 15)⟩,⟨(R u20 Z941 20),Z2256,Z3789,(R u20 Z941 20)⟩,⟨Z1288,Z2482,Z4056,Z1288⟩⟩,⟨⟨(R u20 Z158 20),Z1646,(R Z3260 u123 123),(R u20 Z158 20)⟩,⟨Z558,(R u56 (R u36 Z2023 36) 56),Z3602,Z558⟩,⟨(R u85 Z1062 85),Z2341,Z3866,(R u85 Z1062 85)⟩,⟨(R Z1367 u59 59),(R u56 Z2767 56),Z4167,(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u36 Z1770 36),Z3321,(R u1 Z421 1)⟩,⟨(R (R Z669 u69 69) u78 78),(R u57 Z2080 57),Z3660,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1157 85),(R Z2380 u78 78),(R (R Z3896 u14 14) u78 78),(R u85 Z1157 85)⟩,⟨Z1511,(R u56 Z2875 56),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,(R u57 Z3111 57),(R u1 Z45 1)⟩,⟨(R Z507 u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3470,(R Z507 u78 78)⟩,⟨Z820,(R (R Z2194 u44 44) u59 59),Z3746,Z820⟩,⟨(R (R Z1231 u84 84) u120 120),(R u79 Z2426 79),(R (R Z3951 u14 14) u78 78),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1595 79),(R Z3207 u122 122),(R u65 Z126 65)⟩,⟨(R u79 Z543 79),(R u101 Z1985 101),Z3563,(R u79 Z543 79)⟩,⟨(R u51 (R u20 Z946 20) 51),(R u124 Z2265 124),Z3817,(R u51 (R u20 Z946 20) 51)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2486,Z4069,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z178,(R Z1655 u92 92),Z3293,Z178⟩,⟨(R (R Z588 u28 28) u44 44),(R u56 (R u36 Z2030 36) 56),Z3616,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1080 21),(R Z2353 u14 14),Z3875,(R u21 Z1080 21)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u114 Z2797 114),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z463,(R u51 (R u36 Z1775 36) 51),Z3327,Z463⟩,⟨(R u79 Z772 79),(R u121 Z2102 121),Z3668,(R u79 Z772 79)⟩,⟨(R u85 Z1168 85),Z2385,Z3909,(R u85 Z1168 85)⟩,⟨(R Z1524 u14 14),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1579 u15 15),(R u121 Z3137 121),(R u65 Z70 65)⟩,⟨Z515,(R u37 Z1910 37),Z3508,Z515⟩,⟨Z883,(R Z2219 u123 123),Z3760,Z883⟩,⟨(R u57 Z1245 57),Z2439,Z4034,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1599 79),(R (R Z3232 u59 59) u64 64),(R u65 Z130 65)⟩,⟨Z547,(R u101 Z1996 101),Z3569,Z547⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R u101 Z2304 101),Z3828,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u116 (R u114 Z2583 114) 116),Z4114,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1712,(R u124 Z3302 124),(R (R Z294 u69 69) u78 78)⟩,⟨Z604,(R (R Z2060 u100 100) u120 120),Z3620,Z604⟩,⟨(R u85 Z1103 85),Z2361,Z3880,(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),(R u56 (R u51 Z2811 51) 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z475,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3337,Z475⟩,⟨Z794,(R (R Z2138 u44 44) u58 58),Z3708,Z794⟩,⟨(R u20 Z1187 20),Z2394,Z3923,(R u20 Z1187 20)⟩,⟨Z1537,(R u57 Z2925 57),Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1550 u78 78),(R u121 Z2939 121),(R u65 Z25 65)⟩,⟨Z489,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3424,Z489⟩,⟨(R (R Z801 u14 14) u15 15),(R Z2166 u122 122),Z3716,(R (R Z801 u14 14) u15 15)⟩,⟨(R u56 Z1197 56),Z2414,Z3931,(R u56 Z1197 56)⟩⟩,⟨⟨(R u1 Z102 1),(R u79 Z1585 79),(R (R Z3179 u58 58) u64 64),(R u1 Z102 1)⟩,⟨Z528,(R u101 Z1941 101),Z3515,Z528⟩,⟨(R u114 Z928 114),(R u124 Z2252 124),Z3784,(R u114 Z928 114)⟩,⟨(R u121 Z1271 121),Z2468,Z4049,(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R (R Z1631 u28 28) u64 64),Z3247,(R u36 (R u20 Z151 20) 36)⟩,⟨(R u79 Z555 79),(R u56 (R u36 Z2017 36) 56),Z3577,(R u79 Z555 79)⟩,⟨(R u21 Z1044 21),Z2332,Z3833,(R u21 Z1044 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R (R u51 Z2618 51) u52 52) u59 59),Z4132,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z346 79),(R u114 Z1757 114),Z3317,(R u79 Z346 79)⟩,⟨(R Z616 u92 92),(R u57 Z2070 57),Z3654,(R Z616 u92 92)⟩,⟨(R u85 Z1112 85),(R Z2377 u78 78),Z3885,(R u85 Z1112 85)⟩,⟨Z1501,(R (R (R Z2855 u115 115) u117 117) u120 120),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1557,(R u124 (R u116 Z3095 116) 124),(R u1 Z39 1)⟩,⟨Z501,(R u101 Z1889 101),Z3436,Z501⟩,⟨(R u79 Z811 79),Z2188,Z3722,(R u79 Z811 79)⟩,⟨(R u56 Z1202 56),Z2420,(R (R Z3945 u14 14) u78 78),(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z116 65),(R u79 Z1589 79),Z3200,(R u65 Z116 65)⟩,⟨(R u79 Z539 79),(R u37 Z1972 37),Z3522,(R u79 Z539 79)⟩,⟨(R u51 (R u20 Z943 20) 51),(R u124 Z2259 124),Z3791,(R u51 (R u20 Z943 20) 51)⟩,⟨Z1305,Z2483,Z4063,Z1305⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1647,(R Z3262 u123 123),(R u36 (R u20 Z160 20) 36)⟩,⟨Z565,(R u56 Z2025 56),Z3610,Z565⟩,⟨(R u85 Z1066 85),Z2343,Z3868,(R u85 Z1066 85)⟩,⟨Z1381,(R u56 Z2768 56),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z434 65),(R u51 (R u36 Z1771 36) 51),Z3322,(R u65 Z434 65)⟩,⟨(R u79 Z757 79),(R u121 Z2093 121),Z3661,(R u79 Z757 79)⟩,⟨(R u85 Z1159 85),(R Z2381 u78 78),Z3902,(R u85 Z1159 85)⟩,⟨Z1513,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1566,(R u57 Z3112 57),(R u65 Z63 65)⟩,⟨(R Z508 u78 78),(R u37 Z1906 37),Z3473,(R Z508 u78 78)⟩,⟨Z821,(R (R Z2195 u44 44) u59 59),Z3756,Z821⟩,⟨Z1235,(R u79 Z2427 79),(R (R Z3952 u14 14) u78 78),Z1235⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1596 79),(R Z3210 u122 122),(R u65 Z127 65)⟩,⟨(R u79 Z544 79),(R u101 Z1986 101),Z3564,(R u79 Z544 79)⟩,⟨(R u51 Z954 51),(R u124 Z2268 124),Z3823,(R u51 Z954 51)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2487,Z4070,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1656,Z3294,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u56 Z2031 56),Z3617,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1081 21),(R Z2354 u14 14),Z3876,(R u21 Z1081 21)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u114 Z2798 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z469,(R u51 Z1782 51),Z3328,Z469⟩,⟨(R u79 Z775 79),(R u121 Z2106 121),Z3670,(R u79 Z775 79)⟩,⟨(R u85 Z1170 85),Z2387,Z3916,(R u85 Z1170 85)⟩,⟨Z1527,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1580,(R u121 Z3138 121),(R u65 Z71 65)⟩,⟨Z516,(R u37 Z1913 37),Z3509,Z516⟩,⟨(R u20 Z894 20),(R Z2220 u123 123),Z3761,(R u20 Z894 20)⟩,⟨(R u57 Z1248 57),(R (R Z2456 u44 44) u64 64),Z4035,(R u57 Z1248 57)⟩⟩,⟨⟨Z141,Z1606,(R (R Z3233 u59 59) u64 64),Z141⟩,⟨Z548,(R u101 Z1997 101),Z3570,Z548⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z2320 101),Z3829,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R u114 Z2592 114) u122 122),Z4115,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u36 Z1723 36),(R u124 Z3303 124),(R (R Z297 u69 69) u78 78)⟩,⟨(R Z612 u92 92),(R (R Z2062 u100 100) u120 120),Z3632,(R Z612 u92 92)⟩,⟨(R u85 Z1104 85),Z2366,Z3881,(R u85 Z1104 85)⟩,⟨(R u85 Z1481 85),(R u56 (R u51 Z2812 51) 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z479,(R u36 Z1819 36),Z3339,Z479⟩,⟨Z795,(R (R Z2140 u44 44) u58 58),Z3710,Z795⟩,⟨(R u56 (R u20 Z1189 20) 56),Z2399,Z3924,(R u56 (R u20 Z1189 20) 56)⟩,⟨Z1539,(R u57 Z2926 57),Z1539,Z1539⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
