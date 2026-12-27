import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416572945) (lf 16980353243) (lf 3473751)) (node (lf 1204243) (lf 68723839311925) (lf 1639378441399271468) (lf 123155503644696)) (node (lf 119307817394325) (lf 1477237857080344584) (lf 68726792364093) (lf 119307817394325)) (node (lf 30239321546759) (lf 5704933395) (lf 3227943) (lf 30239321546759))) (node (node (lf 13221798021) (lf 106114751733905) (lf 6376087639) (lf 3162467)) (node (lf 10268876947) (lf 12685058221) (lf 16108085454) (lf 138550679928886)) (node (lf 990879889287708812) (lf 15906513101) (lf 210014103650366) (lf 990879889287708812)) (node (lf 10920940888539839889416) (lf 990910679573217428) (lf 3424565) (lf 10920940888539839889416))) (node (node (lf 22541666164743) (lf 33538661720085) (lf 1585320401457348640) (lf 3539313)) (node (lf 30238247673875) (lf 12953575607) (lf 1007667) (lf 30238247673875)) (node (lf 1319057) (lf 14027448519) (lf 3252619) (lf 1319057)) (node (lf 7315267629) (lf 9076798002144061472918) (lf 3375425) (lf 7315267629))) (node (node (lf 92919001391241) (lf 855784546461073558) (lf 15906414757) (lf 3359103)) (node (lf 100615582834823) (lf 5704884293) (lf 16577650871) (lf 100615582834823)) (node (lf 123708011454617) (lf 7584096337) (lf 3227927) (lf 123708011454617)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3162443) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 91882494582086001678942224) (lf 15101305037) (lf 3178845)) (node (lf 10134659219) (lf 106115557187765) (lf 139104396091597) (lf 98967321215016)) (node (lf 972865490711134356) (lf 1695949) (lf 1711436585126035516) (lf 972865490711134356)) (node (lf 96218610196615) (lf 14698586323) (lf 3408169) (lf 96218610196615))) (node (node (lf 4764803079) (lf 3691421747) (lf 15101321435) (lf 3309933)) (node (lf 117110136283283) (lf 1564735) (lf 62129856946257) (lf 1572928)) (node (lf 855771900466610318) (lf 15906480269) (lf 141304224686305) (lf 855771900466610318)) (node (lf 1044928033423917192) (lf 1761367) (lf 3359031) (lf 1044928033423917192))) (node (node (lf 1677795333) (lf 1387141674136010772) (lf 123709890961569) (lf 3539315)) (node (lf 47832447000599) (lf 1581121) (lf 2023651) (lf 47832447000599)) (node (lf 12953329817) (lf 14966972615) (lf 3350935) (lf 12953329817)) (node (lf 11879686309) (lf 123709622509721) (lf 3506497) (lf 11879686309))) (node (node (lf 13758505101) (lf 1107989974220062870) (lf 129757540286628) (lf 3473791)) (node (lf 14429642899) (lf 14295801989) (lf 17181884632) (lf 14429642899)) (node (lf 1315075283132653572) (lf 132506252353743) (lf 3424537) (lf 1315075283132653572)) (node (lf 16040468655) (lf 68725718605909) (lf 3293515) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 106114751783057) (lf 16980353237) (lf 3318163)) (node (lf 46730922074131) (lf 139100906021045) (lf 15906480301) (lf 100067638165556)) (node (lf 155037179535378) (lf 1679437) (lf 1153060609606779068) (lf 155037179535378)) (node (lf 100067236438150) (lf 1744981) (lf 3162411) (lf 100067236438150))) (node (node (lf 9597689991) (lf 3691405331) (lf 14967070935) (lf 3285391)) (node (lf 99516071190661) (lf 4362592311) (lf 13577312605488510992432) (lf 1736788)) (node (lf 999903581619536014) (lf 6376005711) (lf 17248952513) (lf 999903581619536014)) (node (lf 483373) (lf 1540282755446358038) (lf 3506487) (lf 483373))) (node (node (lf 2751668233) (lf 103366241058964) (lf 8302034753247350751392) (lf 3219847)) (node (lf 10256777027746147745798) (lf 1441187619047604256) (lf 2056403) (lf 10256777027746147745798)) (node (lf 15101075617) (lf 1712209) (lf 3547567) (lf 15101075617)) (node (lf 15906349229) (lf 14564368537) (lf 3227973) (lf 15906349229))) (node (node (lf 13892722831) (lf 94905178124558541550665754) (lf 1974505) (lf 100065222246416)) (node (lf 1253401) (lf 5839052807) (lf 1024123) (lf 1253401)) (node (lf 12148088997) (lf 123709085556881) (lf 3195163) (lf 12148088997)) (node (lf 8781505959783715618958) (lf 68725718556749) (lf 3391829) (lf 8781505959783715618958)))) (node (node (node (lf 11074084997) (lf 97318390276241) (lf 6510338139) (lf 3473761)) (node (lf 46732801155093) (lf 139101174472885) (lf 7584211023) (lf 116560447045686)) (node (lf 1794203) (lf 7315497029) (lf 8255168575) (lf 1794203)) (node (lf 57727649128487) (lf 1531270608053633044) (lf 3326251) (lf 57727649128487))) (node (node (lf 13355835527) (lf 12550856883) (lf 53332690051153) (lf 3441009)) (node (lf 14295408773) (lf 11732417495893935570990) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 53330676293657) (lf 5302181903) (lf 3162371) (lf 53330676293657)) (node (lf 12483674284) (lf 9076798002144061571270) (lf 3178813) (lf 12483674284))) (node (node (lf 92919001325703) (lf 1396149973036711974) (lf 2900067) (lf 3441021)) (node (lf 118207768879251) (lf 9445602264933595480224) (lf 1728691) (lf 118207768879251)) (node (lf 12953329809) (lf 6510223437) (lf 3358995) (lf 12953329809)) (node (lf 4228259887) (lf 6376087635) (lf 3424585) (lf 4228259887))) (node (node (lf 7674566190327676371080) (lf 35738222026805) (lf 1941613) (lf 98966247473176)) (node (lf 1261025489527685140) (lf 5436399685) (lf 1007675) (lf 1261025489527685140)) (node (lf 810742502202318980) (lf 1080987069898653840) (lf 3178789) (lf 810742502202318980)) (node (lf 62126769446959) (lf 123709890978005) (lf 3539285) (lf 62126769446959))))) (node (node (node (node (lf 141838207991812) (lf 62126769446953) (lf 123709890928845) (lf 3490135)) (node (lf 1543675923) (lf 68723839311917) (lf 16980517101) (lf 1245208)) (node (lf 119307280490633) (lf 1477237857751449608) (lf 1711436586065690716) (lf 119307280490633)) (node (lf 1324083581899038726) (lf 6107619411) (lf 3309863) (lf 1324083581899038726))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 6376054863) (lf 3228003)) (node (lf 99516071190675) (lf 139100905971885) (lf 16040706222) (lf 116561118134336)) (node (lf 990895282853200012) (lf 14832738501) (lf 17249050865) (lf 990895282853200012)) (node (lf 10920940892388331929608) (lf 972894631594852500) (lf 3473717) (lf 10920940892388331929608))) (node (node (lf 1677795335) (lf 1387141674136125476) (lf 1585320401457250336) (lf 3359091)) (node (lf 47830433718291) (lf 12953575599) (lf 679987) (lf 47830433718291)) (node (lf 1581217) (lf 14966989007) (lf 3260675) (lf 1581217)) (node (lf 4094009381) (lf 14564384981) (lf 3408193) (lf 4094009381))) (node (node (lf 756683911430455428) (lf 1107989974220161190) (lf 129757943185604) (lf 3383707)) (node (lf 118207768879239) (lf 5704818693) (lf 17248887001) (lf 118207768879239)) (node (lf 1351717) (lf 6510223377) (lf 3277079) (lf 1351717)) (node (lf 11879702695) (lf 1810525) (lf 3195211) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 16980386013) (lf 3277149)) (node (lf 7748434236364146507923) (lf 12953559227) (lf 139104396091565) (lf 100066832859176)) (node (lf 972865490711134344) (lf 1794253) (lf 141304224653501) (lf 972865490711134344)) (node (lf 100616656707719) (lf 14295916691) (lf 3457321) (lf 100616656707719))) (node (node (lf 2617434119) (lf 3959857203) (lf 123710025162959) (lf 3342701)) (node (lf 10268876933) (lf 35738356244535) (lf 62129856946225) (lf 131954281152576)) (node (lf 999887088542466190) (lf 8707854109071898083468) (lf 141304224686273) (lf 999887088542466190)) (node (lf 1044931881915957384) (lf 47834326425623) (lf 3408183) (lf 1044931881915957384))) (node (node (lf 22541666230281) (lf 103366241173668) (lf 141302345441489) (lf 3252619)) (node (lf 47832446984211) (lf 35738356260897) (lf 2023635) (lf 47832446984211)) (node (lf 15100813465) (lf 13893165199) (lf 3416479) (lf 15100813465)) (node (lf 15906250925) (lf 14564384921) (lf 3522881) (lf 15906250925))) (node (node (lf 13758734477) (lf 9076653868811560468630) (lf 129757942939812) (lf 3506559)) (node (lf 12282159239) (lf 116561924366468) (lf 16510681304) (lf 12282159239)) (node (lf 99517413531813) (lf 123709085573265) (lf 3473689) (lf 99517413531813)) (node (lf 12819226791) (lf 53332555767885) (lf 3342667) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 132504104607919) (lf 16980353229) (lf 3375457)) (node (lf 46732801122323) (lf 16980091067) (lf 139104127393965) (lf 123157382692916)) (node (lf 155037179789339) (lf 6241787981) (lf 1139548160517701820) (lf 155037179789339)) (node (lf 1384489) (lf 51132995510293) (lf 3195179) (lf 1384489))) (node (node (lf 10134560903) (lf 12282405043) (lf 14967038159) (lf 3342703)) (node (lf 117108257235077) (lf 4362592303) (lf 13577312605488242360368) (lf 138552693194836)) (node (lf 1318945) (lf 7449747535) (lf 17248821441) (lf 1318945)) (node (lf 483375) (lf 1540278906820018198) (lf 3522871) (lf 483375))) (node (node (lf 79790579942186610048679940) (lf 1499191) (lf 9445746397716005191840) (lf 3375485)) (node (lf 10256777044238822162438) (lf 1441187618913386528) (lf 2056371) (lf 10256777044238822162438)) (node (lf 10805780625) (lf 6510223439) (lf 3383707) (lf 10805780625)) (node (lf 15906218125) (lf 15101272217) (lf 3342663) (lf 15906218125))) (node (node (lf 11745222791) (lf 16845873339) (lf 16175145129) (lf 123154966773776)) (node (lf 18143619768341) (lf 1468220762757849094) (lf 8389615707) (lf 18143619768341)) (node (lf 11342749829) (lf 132505178579089) (lf 3293467) (lf 11342749829)) (node (lf 1450033) (lf 12839366271999406669900) (lf 3424597) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 132503030833321) (lf 53332690001999) (lf 3490145)) (node (lf 46732801122309) (lf 12953559213) (lf 7584210991) (lf 123157516910646)) (node (lf 12684845197) (lf 7315628109) (lf 210014909087838) (lf 12684845197)) (node (lf 26940786647049) (lf 1531274456545656852) (lf 3211569) (lf 26940786647049))) (node (node (lf 13355901063) (lf 12282388627) (lf 53332690051105) (lf 3457393)) (node (lf 14295670933) (lf 106115691405495) (lf 8892402629997261095088) (lf 1966192)) (node (lf 53330676293649) (lf 7449862223) (lf 3187075) (lf 53330676293649)) (node (lf 1417261) (lf 8191327264458147414166) (lf 3211583) (lf 1417261))) (node (node (lf 84122371432581) (lf 1396149973036711958) (lf 15906709701) (lf 3473789)) (node (lf 10268893319) (lf 1153027620231053472) (lf 1126035161941164210) (lf 10268893319)) (node (lf 15100813457) (lf 7583965261) (lf 3178773) (lf 15100813457)) (node (lf 7449485359) (lf 6376087579) (lf 3457353) (lf 7449485359))) (node (node (lf 7674638256168252850316) (lf 68723839311931) (lf 68727060930637) (lf 100065759117336)) (node (lf 1261021641035644936) (lf 4765294601) (lf 16980599003) (lf 1261021641035644936)) (node (lf 1368103) (lf 1728595) (lf 3227941) (lf 1368103)) (node (lf 35737416605737) (lf 15101305051) (lf 3359063) (lf 35737416605737))))) (node (node (node (node (lf 1204359) (lf 62125695639569) (lf 139103322218709) (lf 3539287)) (node (lf 1812127763) (lf 68723570810925) (lf 16175177933) (lf 131951596797976)) (node (lf 720660063086346376) (lf 1477237857751433224) (lf 1711436586065690684) (lf 720660063086346376)) (node (lf 1324087980348203014) (lf 5839151123) (lf 3326247) (lf 1324087980348203014))) (node (node (lf 1105927) (lf 132504104607889) (lf 12913153249393756520526) (lf 3342691)) (node (lf 12147925139) (lf 16980091061) (lf 1974385) (lf 117660629778496)) (node (lf 990895282853150860) (lf 15906480325) (lf 17249050849) (lf 990895282853150860)) (node (lf 10920940892388331913224) (lf 990909030104334484) (lf 3506485) (lf 10920940892388331913224))) (node (node (lf 2751537159) (lf 1387141674136125460) (lf 1585320401323032608) (lf 3391859)) (node (lf 30238247673863) (lf 12819325111) (lf 1666398938913718322) (lf 30238247673863)) (node (lf 1843361) (lf 16040730831) (lf 3293443) (lf 1843361)) (node (lf 7315234853) (lf 119311441764505) (lf 3440961) (lf 7315234853))) (node (node (lf 9731940485) (lf 1107989974220161174) (lf 129757943185572) (lf 3408255)) (node (lf 118209782161559) (lf 1459212463857246212) (lf 140753999036632) (lf 118209782161559)) (node (lf 29140078370853) (lf 7583965201) (lf 3375385) (lf 29140078370853)) (node (lf 12819243183) (lf 53332555817045) (lf 3244363) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 97318524493969) (lf 139103053717709) (lf 3342685)) (node (lf 1220629) (lf 139101174472891) (lf 16980484301) (lf 105564391079976)) (node (lf 972865490711117960) (lf 1794255) (lf 1153060609606910172) (lf 972865490711117960)) (node (lf 100617059360903) (lf 14698602707) (lf 3506473) (lf 100617059360903))) (node (node (lf 4764917767) (lf 3557187603) (lf 15101321431) (lf 3211631)) (node (lf 12147957909) (lf 4362592315) (lf 62129856716849) (lf 138551351017536)) (node (lf 999903581619568790) (lf 1695823) (lf 141304224555201) (lf 999903581619568790)) (node (lf 1044931881915941000) (lf 52232641372183) (lf 3424567) (lf 1044931881915941000))) (node (node (lf 1677860873) (lf 103366241173652) (lf 141302345441441) (lf 3449251)) (node (lf 47832446984199) (lf 1441187619047702576) (lf 2023603) (lf 47832446984199)) (node (lf 12953329809) (lf 16040845519) (lf 3449251) (lf 12953329809)) (node (lf 12684992677) (lf 15101272277) (lf 3547567) (lf 12684992677))) (node (node (lf 9731956871) (lf 4228358203) (lf 1908841) (lf 3539327)) (node (lf 14429642887) (lf 1630279) (lf 17181769944) (lf 14429642887)) (node (lf 95119098552453) (lf 132505178595473) (lf 3490073) (lf 95119098552453)) (node (lf 11745419407) (lf 68725987057749) (lf 3359055) (lf 11745419407)))) (node (node (node (lf 4630814725) (lf 132503030849681) (lf 1826911) (lf 3408225)) (node (lf 29138736029701) (lf 106115557138605) (lf 1135039063399170220) (lf 1474612)) (node (lf 1269907) (lf 7315529805) (lf 1153060608667254972) (lf 1269907)) (node (lf 26940786663461) (lf 1531274456545771588) (lf 3244331) (lf 26940786663461))) (node (node (lf 11208302727) (lf 12550840499) (lf 1008928926708973774) (lf 3375473)) (node (lf 117110136316053) (lf 4228341815) (lf 13577312604388730732592) (lf 1753174)) (node (lf 35736342700049) (lf 6375989319) (lf 141303419248833) (lf 35736342700049)) (node (lf 163831125229612) (lf 1540282755446259734) (lf 3359035) (lf 163831125229612))) (node (node (lf 84122371432583) (lf 34638307680295) (lf 9445746397716005126304) (lf 3391869)) (node (lf 10268893331) (lf 869299194305052832) (lf 1859795) (lf 10268893331)) (node (lf 12953329817) (lf 7583965263) (lf 3178761) (lf 12953329817)) (node (lf 1433647) (lf 1008925627905638552) (lf 3375433) (lf 1433647))) (node (node (lf 26940249612297) (lf 9224227824150620029082) (lf 1908905) (lf 1179664)) (node (lf 13745439023113) (lf 118211393151111) (lf 8389615675) (lf 13745439023113)) (node (lf 12148121765) (lf 132506252353681) (lf 3326235) (lf 12148121765)) (node (lf 35737416622121) (lf 12839492374438441861196) (lf 3473749) (lf 35737416622121)))) (node (node (node (lf 13221601413) (lf 106114751766673) (lf 6510338135) (lf 3514795)) (node (lf 10182836929063844724740) (lf 139101174472877) (lf 1648379043718479918) (lf 1490998)) (node (lf 12684894357) (lf 14027432133) (lf 210014909087806) (lf 12684894357)) (node (lf 10920688686960707141640) (lf 119311307415701) (lf 3375413) (lf 10920688686960707141640))) (node (node (lf 13356032135) (lf 1482805) (lf 53332689952801) (lf 3482023)) (node (lf 117110136283269) (lf 12953575611) (lf 9445818463007429755056) (lf 2064508)) (node (lf 1297089471455625232) (lf 7449731087) (lf 3195139) (lf 1297089471455625232)) (node (lf 3288703013) (lf 9076798002144061571222) (lf 3277119) (lf 3288703013))) (node (node (lf 92918464454789) (lf 1396146124410372118) (lf 15906709669) (lf 3506557)) (node (lf 12282175639) (lf 1153027620096835744) (lf 2023639) (lf 12282175639)) (node (lf 15101075617) (lf 5436448785) (lf 3227925) (lf 15101075617)) (node (lf 4228243495) (lf 104576584825608357357961242) (lf 3490121) (lf 4228243495))) (node (node (lf 7674638256168252850312) (lf 68723570860085) (lf 68727060930605) (lf 105563317338136)) (node (lf 1261025489527685128) (lf 1477237857751449668) (lf 16980598971) (lf 1261025489527685128)) (node (lf 30239724216359) (lf 5839167571) (lf 3309861) (lf 30239724216359)) (node (lf 62125695672361) (lf 139103053766869) (lf 3408215) (lf 62125695672361))))) (node (node (node (node (lf 9798992004) (lf 62126769446929) (lf 15101305045) (lf 3440987)) (node (lf 82814444134824463330082835) (lf 11658900736126696767532) (lf 16175177901) (lf 138548666662936)) (node (lf 7969714099905612644488) (lf 181425459019852) (lf 1711436586065559612) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 14430150867) (lf 3375401) (lf 100617059377319))) (node (node (lf 1543577607) (lf 1466419) (lf 123710025195735) (lf 3178861)) (node (lf 14295408787) (lf 16980091053) (lf 62129856946281) (lf 123158187999296)) (node (lf 10403111055) (lf 13758931085) (lf 17249050817) (lf 10403111055)) (node (lf 1044931881915957412) (lf 990910679573102740) (lf 3522869) (lf 1044931881915957412))) (node (node (lf 22541666164741) (lf 1387137825643986964) (lf 141302345490649) (lf 3506547)) (node (lf 47830433718279) (lf 12819292335) (lf 2056439) (lf 47830433718279)) (node (lf 10805780625) (lf 14027448463) (lf 3326211) (lf 10805780625)) (node (lf 7315365933) (lf 15101272279) (lf 3473729) (lf 7315365933))) (node (node (lf 11611021453) (lf 1107986125593821334) (lf 127558517031076) (lf 3441023)) (node (lf 12282159251) (lf 14295867589) (lf 17181884648) (lf 12282159251)) (node (lf 29139809902597) (lf 62128917192721) (lf 3408153) (lf 29139809902597)) (node (lf 11879702671) (lf 68725987057755) (lf 3260747) (lf 11879702671)))) (node (node (node (lf 4630585349) (lf 132503030849705) (lf 14832804045) (lf 3211615)) (node (lf 29138736029715) (lf 12685107381) (lf 16980484269) (lf 1376296)) (node (lf 155035032051730) (lf 14631420108) (lf 1153060609606910140) (lf 155035032051730)) (node (lf 95668787273862) (lf 14430134419) (lf 3522857) (lf 95668787273862))) (node (node (lf 4765048839) (lf 3959873587) (lf 15101321423) (lf 3244399)) (node (lf 14295441557) (lf 35738356211759) (lf 13577312605488510992464) (lf 123159530176596)) (node (lf 999903581619568782) (lf 5436465223) (lf 17248952545) (lf 999903581619568782)) (node (lf 385069) (lf 1540282755446358086) (lf 3473719) (lf 385069))) (node (node (lf 2751602697) (lf 99517749035156) (lf 9445746397716005191888) (lf 3187075)) (node (lf 10256632912558071889926) (lf 1441187619047702560) (lf 2056419) (lf 10256632912558071889926)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 3514795) (lf 15100813457)) (node (lf 15906218149) (lf 123709622493337) (lf 3178821) (lf 15906218149))) (node (node (lf 11745239183) (lf 8254890043) (lf 7584161833) (lf 83572547584016)) (node (lf 14429905047) (lf 5839118407) (lf 2056315) (lf 14429905047)) (node (lf 11611218085) (lf 132506252353741) (lf 3522841) (lf 11611218085)) (node (lf 16040583343) (lf 68725987057741) (lf 3375445) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 106114751766697) (lf 53332690034775) (lf 3440993)) (node (lf 46730922074117) (lf 12953559221) (lf 1957999) (lf 105565330604086)) (node (lf 1532059) (lf 6241755205) (lf 8255299679) (lf 1532059)) (node (lf 22542605918217) (lf 1531274456545771540) (lf 3309867) (lf 22542605918217))) (node (node (lf 13355786375) (lf 12148170899) (lf 1843297) (lf 3408241)) (node (lf 12147925125) (lf 4228309039) (lf 9445818464107210014928) (lf 1835104)) (node (lf 53328528744465) (lf 7449731143) (lf 1157563658807279808) (lf 53328528744465)) (node (lf 1433773) (lf 119311441649815) (lf 3391803) (lf 1433773))) (node (node (lf 92918464454791) (lf 34638307680279) (lf 9445746396616225063072) (lf 3416479)) (node (lf 100615582834835) (lf 1153027620231151776) (lf 1859763) (lf 100615582834835)) (node (lf 15100813465) (lf 62128917192783) (lf 3211529) (lf 15100813465)) (node (lf 3288719399) (lf 6376104027) (lf 3408201) (lf 3288719399))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 16175145129) (lf 131951059927056)) (node (lf 18143619768329) (lf 13826056326) (lf 1007707) (lf 18143619768329)) (node (lf 12148056197) (lf 1080987069898670224) (lf 3244321) (lf 12148056197)) (node (lf 62125695688745) (lf 12839492372788973043788) (lf 3490133) (lf 62125695688745)))) (node (node (node (lf 13221666949) (lf 132504104607917) (lf 6510338127) (lf 3539297)) (node (lf 10182981044251920580612) (lf 16980123837) (lf 132507191861423) (lf 131953610063926)) (node (lf 12684796045) (lf 14832771277) (lf 210014908956734) (lf 12684796045)) (node (lf 10920940892388331929636) (lf 990910679573217476) (lf 3391797) (lf 10920940892388331929636))) (node (node (lf 1122313) (lf 33538661834773) (lf 1585320401457348688) (lf 3506545)) (node (lf 1237015) (lf 106115691372719) (lf 1007699) (lf 138554572243056)) (node (lf 1319065) (lf 100949364644900102929432590) (lf 3227907) (lf 1319065)) (node (lf 4094042157) (lf 9076770979996205891734) (lf 3350935) (lf 4094042157))) (node (node (lf 92919001325701) (lf 1396149973036613654) (lf 15637979301) (lf 3539325)) (node (lf 14429659287) (lf 1613893) (lf 2023607) (lf 14429659287)) (node (lf 106113677861009) (lf 62128917192781) (lf 3211543) (lf 106113677861009)) (node (lf 7449468967) (lf 14967070875) (lf 3539273) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 35738221977645) (lf 1639371844329504812) (lf 116558433779736)) (node (lf 1261025489527668744) (lf 1477224662940811272) (lf 2072701) (lf 1261025489527668744)) (node (lf 25841275035655) (lf 6107603027) (lf 3211559) (lf 25841275035655)) (node (lf 62126769446957) (lf 14832853205) (lf 3424599) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x98613084cd04d1 0x9a62b4864d0c2d 0x8cc13246c18882 0x1b16278851e8d87) (w 0xe52363c37d0761 0x147a364c503097e 0x17ec1da46cb897e 0x1b3607e85650aa6)) (q (w 0x1b3e11480990489 0x1754368c6630bf5 0x1b5633185a88da7 0x1b6612d86d78aca) (w 0x185436dc6570ca9 0x110436fc5030dbb 0xadc0be82588dc3 0x15e42ca8169036a))) (q (q (w 0x14e429f853b0a82 0x32407c46e38006 0x1b9e241850c8dcb 0x96a374c6d10ac9) (w 0x199c2d8851f0982 0x17fc301854d0a9e 0x1bb6214830e8dd7 0xe82377c4c30761)) (q (w 0x96a378c50d09a2 0xdf41cb46f38452 0x1bde33186608deb 0x36c00346f98ca6) (w 0x132c1e046fb81aa 0x1b6c31b43bb8776 0x1bf6263850c8783 0x6e237fc14b0215)))) (q (q (q (w 0x42a380c2bd0586 0x198c2f747038292 0x195c2e147058bf6 0x178e32885e28e0f) (w 0x1984384c6630c25 0x1312386c4430e17 0x1682321c5530c86 0x1b542ce470f8c9a)) (q (w 0x1c4e32b85f08e23 0x11d434647158c2a 0x1c2638485fa8d1b 0x172430dc61d0c35) (w 0x167a38cc4430e2f 0x19342f9471b8e0e 0x1c7e25f851a8e3b 0xac428f4721875e))) (q (q (w 0x1c9633185c08e47 0x33a2b8c6510ae1 0x1b542e040cf8abe 0x1c9e266824c8abf) (w 0x91a394c2170371 0x198c31a472b8452 0x1cbe24185148e5b 0xc1c2cb86110bd1)) (q (w 0x13742744731836a 0x1cd626f84e88e67 0x1c8239bc2370499 0x144219cc339067a) (w 0x15242cc433d8532 0xa942884599836a 0x1ce627e81b88e43 0xe822b0c64b0ac1))))) (q (q (q (q (w 0x7240dc473b8822 0x1cfe32b859e8e7b 0x1d062fb861d0b49 0x1d0e1148399048e) (w 0x9323a2c7150889 0x61c1304747854a 0x1c9639286608e93 0x17da3a2c7450735)) (q (w 0x10b41dd474b8c3a 0x1d3e27b851e8e9b 0x1d4626584d904cd 0x6d23a9c4c30731) (w 0x1cb433045978b2e 0x1c8620587208cc3 0x432396c6cb0761 0x1d1a3aac155015a))) (q (q (w 0xa7c16e47478466 0x157c167475782aa 0x1c3e38786588eb3 0x1c6c122475b8a0e) (w 0x1d7e36a86528ebb 0x13c4158850704b2 0xc7419084628ec3 0x1d9615882588ec7)) (q (w 0x1d66158875904b1 0xb3c383c7070ca9 0x167c32b85888ecf 0xf7e1ef84348ed3) (w 0x18b23b5c4c30489 0x18b624e83070bc6 0x199c3b6c64d0bfd 0x1dc632685d88edf)))) (q (q (q (w 0x1dd618187738c2e 0x19342d647778886 0x147c12c85ad8cce 0x1dee325853e8ef3) (w 0x12523bec0030b2a 0x1dfe2318467039e 0x12540e581cf0359 0xa4415181b8839f)) (q (w 0xc3bd85e48523 0x1b7c21f477b860e 0x1e0623d83ef0dbf 0x11143c1c6dd0a0d) (w 0x1e1e11482428f0b 0x175a3c4c41d075d 0x13aa3c5c5f10cae 0x10041f0478d87aa))) (q (q (w 0x8a412c478f8232 0xa4c15381b88f23 0xa9e2a485468527 0x93416281cd0371) (w 0x151e11986c3049e 0x194a2a4c2c104c9 0x187430147938da2 0xebc3cac5b10c07)) (q (w 0x1cde05287368f2f 0x1d1a3ccc2390371 0xb2c362479b816e 0x194c33384410a0e) (w 0x17fc2a9854d0c26 0x13c41be83af0bf6 0xac43c8455387da 0x1e7e27885068f3b)))))) (q (q (q (q (q (w 0x140a3d0c2bb05ad 0xe5c2f9854d0cb2 0x1e9613b82d88f47 0x141a3d3c37d075d) (w 0x1c6c16747a98ece 0xd8422247ab848a 0x1ebe3c184408f5b 0x14123cac79504b9)) (q (w 0x18742ee47b188fa 0x12ac28245dd8b1a 0x15be2a8856e8f67 0xb6c3dac29b0e01) (w 0x1ee60a187b785ba 0x19623ddc3670885 0x140c1cd871d8e3a 0x1194233847905be))) (q (q (w 0x141c25f83968f7b 0x15342a786590bee 0xb5a2a7c5a10b4a 0x14fc00145a18286) (w 0x17cc1cb453f8a82 0x196426185418a9a 0x15362a78507048a 0x17ce23c816308d5)) (q (w 0x11122fbc6c101fd 0x45c09646c1826e 0x1f0602580fc8f7f 0x1f0e04c82810a99) (w 0x140a319c5990c65 0x189c23f47c58632 0x1f1e18385e10a76 0x163a3e4c2330495)))) (q (q (q (w 0x15442d9458f8aa2 0xd8423783028b67 0x48a3e6c0510f97 0x26439547cf822e) (w 0x169e2a885a68e57 0x1f223bec77d0369 0xd8436047d182ea 0x13042a782448d83)) (q (w 0x1f0c14080990a9f 0x16562ca81b48f87 0x6e22f2c5e5060d 0xa3c0dc42898512) (w 0x1c1c28447d38542 0xe5425f85068e0f 0x1f562a585f10caa 0x186431dc63d0c75))) (q (q (w 0x167c32b85668faf 0x12d42a886408fb3 0x26412345518b96 0x1f7629184e68fb7) (w 0x176a3efc52709cd 0x3fc2b585db8c7a 0x1f8e3c583988fc3 0xb423f2c4c10e45)) (q (w 0x1f843e547e78b8a 0x9a422247e180a2 0x123c23247e981fe 0x1fb6260851e8fd7) (w 0xe643f7c7130acd 0x14ec29c80028fe3 0x152c2f883968a73 0x162e31e858a8a77))))) (q (q (q (q (w 0x1e541d945f18ad6 0x154e20e85528c7b 0x1fce1cb87ef01f1 0xb523fac0c501f9) (w 0x16ec15c47f7829a 0x15a632685688b77 0x1fee07c87f98b8a 0xdf43c447fd85a2)) (q (w 0x20063ec82468fff 0x200e04a804901fd 0x201604683e30741 0xeca403c2e908cd) (w 0x14407e48098986 0x20363fc80fc9017 0x1ea627882b10f51 0x1ea407c3c309d5))) (q (q (w 0x1304283481180ce 0x152c2cf8655048a 0xed438484428a97 0x195638487888b3f) (w 0x136a409c2e9074d 0x22a26dc38b0476 0x205e0538815822a 0x111240cc3d109d5)) (q (w 0xf2c275481b8e2e 0x16a43318586903b 0x207e09f81088b53 0x784319c6330939) (w 0x71c254827d0666 0x141c21f851b0d8a 0x194c30986670a06 0x17ec2ff86630c9a)))) (q (q (q (w 0x10741f684f10ffe 0x11f414285048bf7 0xc1c2f1860e8bff 0x183e10082d28bc7) (w 0x93a144c2950511 0x1984258482182ee 0x208e24d81f70a36 0x13aa388c7110489)) (q (w 0xd04228482587a6 0x20a61c383a2904f 0x3fa415c0dd04c9 0x14423781a30be2) (w 0x11bc02881a2905b 0xb5c1088288905f 0x1174125483185b6 0x131c26688338a1e))) (q (q (w 0x1cca41ac4ed09d2 0x7241254733878e 0x7260e5850f09a6 0x13a2330c6610965) (w 0x14bc2734837879a 0x20ee3c583049073 0xee2399c5330e65 0xe5a41ec38d084e)) (q (w 0x6e2382c6c70e0a 0x18e214dc28b0536 0x18d4259464d8c9a 0x210626f84ea907f) (w 0xb6c16e82bf0535 0x6e414d87a09087 0x1e86421821f0426 0xb5c16e821f0e01))))))) (q (q (q (q (q (q (w 0x211e2048456908b 0x42222fc45f0745 0x942424c10b002e 0x19342ec484b815a) (w 0xd9418284b50bb3 0x78c16d464d809e 0x213614a82890e02 0xb5c16e821d0e01)) (q (w 0x84403781f0909f 0xa54144884d0e02 0x134c1264295909e 0xafc10f81b8909b) (w 0x214616b82dd0576 0x6e2429c40b0a21 0x45c13a48558576 0x5c00c825084eb))) (q (q (w 0x216623c846890af 0x1ad242dc4830a1d 0x1cf242ec6b106fa 0x135c125473d83ca) (w 0x218616f830490bf 0x93a431c3650609 0xa9c001486589ae 0x219e0278304854f)) (q (w 0x4c2434c47109d9 0x7ac133486b80de 0x1482436c2330d86 0x1f8c180486f8e4a) (w 0x80c100867690e3 0x172e2e685ca90e7 0x151a2e6c1e304c1 0x14cc39a454790da)))) (q (q (q (w 0x1aec102867490db 0x54438082da90eb 0x21e623884e690ef 0x6e243dc4050741) (w 0xb6a43ec29d051a 0x1c122e6c2bf0b9a 0x1b4c181470586fa 0x220600d83a290ff)) (q (w 0x1b0a441c4f10a39 0x137c27346c389be 0x203e26e880e910b 0x722415c4df1055) (w 0x53442741c98546 0xce621183388547 0xa52326c2050c99 0x15140014295829a))) (q (q (w 0x14f629e80028a8b 0x21a001c5430005 0x16440da40878ab2 0x6d62c981b48a87) (w 0x9c22acc5b504e1 0x178418342718b6e 0x164e2f383068b23 0xc1a2dac5e9060d)) (q (w 0x17b419f43078bd6 0xf7630383dc867f 0x11622dbc62308b1 0x188422c45e18c4a) (w 0x179e32284c488b3 0x13122f4c6490989 0x198c04344c58c8e 0x15663318558810f))))) (q (q (q (q (w 0x9c219fc663067d 0x195c2f342718cae 0x15b630e856c8bcf 0x16422a1c64f0a85) (w 0x193c22c45918c9e 0x14f6328853c88b3 0x15720dac6510369 0x192c2bd455d8c96)) (q (w 0x160632585808af7 0x16da2e8c64b0ba1 0x18c400145b78c96 0x164e31885928007) (w 0x15122b9c6110ae5 0x18442da45458c22 0x15d62df85748b6b 0x19322c2c5bf0b09))) (q (q (w 0x8ac3be45bf88de 0x9140b385eb845a 0x16cc12d45ed8492 0x14fa308c66d0c0f) (w 0xec41da838505e2 0x18861c580068c3b 0x2152311c6eb0d8d 0xb7416b8211043a)) (q (w 0x18c615f82da8c4b 0x19161c0837f0ef5 0x912323c3610609 0x192639f87130ea6) (w 0x145428881cb0e71 0x15362a7854c8397 0x6e20cfc17b033d 0x14fa10ec21d0422)))) (q (q (q (w 0x10643a7454f8182 0xd5c1af83068c97 0x21604281108c9b 0x1e3a327c20305a5) (w 0x194627d8431071a 0x22a32bc56f0c81 0x45411b838f01d2 0xf941834663814a)) (q (w 0x16d431484808e73 0x192c38584408c53 0x96a385c3e50832 0x1d4e060874f8462) (w 0xe523c7c0ef0a91 0x1064220484f87ca 0x2ec1d0485587ca 0x22260c0825c910f))) (q (q (w 0x153a1afc35f0889 0xfb4222454f818a 0x223627a85069117 0x7660ec81db0a39) (w 0x22320dfc1bf0a11 0x25c07f488f84f6 0x2441fb4891808e 0x17942c9853f0c16)) (q (w 0x224e27c851e87ef 0x107c22183330a35 0x225615682ce8667 0x6fa3fac0410fe9) (w 0x17c40d241bf8382 0xbb420a83ba8be3 0x18bc24e4897817e 0x18be13d8894893b)))))) (q (q (q (q (q (w 0x22560fa81fb0b2d 0x110c44cc7730609 0x1dd63ba84449137 0x22762b485c5059d) (w 0xb4244fc7f901fd 0x1f9412d486f90de 0x165a3f2c6d50dee 0x19403d48a1856e)) (q (w 0x1d9e3b3879e9147 0x16d2452c4f10f5d 0x1792453c41f0832 0x213a454c41f0832) (w 0xf0c1d0484f86fe 0x10cc18748ab870e 0x7bc14448ad8862 0x53415182951062))) (q (q (w 0x87c10981b883df 0xa561348442843f 0x226421f483181fe 0x170436a825a9133) (w 0x11f438382d2915f 0xac43f247078506 0x1f9e2b487e68fcb 0xac43f285c105a1)) (q (w 0x110438a83968fcb 0x22ce278851a9163 0x85403dc06f00f5 0x22de2e982f2916b) (w 0x13a245cc2810a09 0x10fa45dc4dd0796 0xd8c22148bd86c2 0x149427448bf826e)))) (q (q (q (w 0x230e1e984df1183 0x18c2462c405074d 0x2144146887d043e 0x18c631d84b2843f) (w 0xbda428c0e50211 0x11e423548c7806e 0x232e25f83b09193 0x233622087090761)) (q (w 0x13a210fc52b043d 0x1d441df48cf8a4e 0xb7c42c48d181ca 0xef41a482f691a7) (w 0x235626e838f077e 0x1540a380db0215 0x12cc3eb844491af 0x424019810c91b3))) (q (q (w 0x23760ba825091b7 0x136428984610749 0x143a230c24d09a6 0xb1c41548df88ba) (w 0x2ac02d810491c3 0x2396075800691c7 0x2f441048e781ce 0x23ae1c383be91d3)) (q (w 0x21e2476c0a5000d 0x8743dc48ef8a46 0x126428d428b8516 0x30c06382a691e3) (w 0x1794183861d11e7 0xbbc19c833e91eb 0xce637b86d10932 0xcfe24186fd11dd))))) (q (q (q (q (w 0x2082145c28b0545 0x87416a4821816e 0x175418148f7829a 0x23ee202851491f3) (w 0x23b2150c2a10fa1 0x1b7428447d1816e 0x1b761f7847b0f5a 0x6fe14181bf05a5)) (q (w 0xf661eb83d9072d 0x912476c0c90765 0x14cc22948fd8452 0xe7c00f83a091ff) (w 0x240e09c80f89203 0x1baa482c4750351 0x1472483c41d0562 0x9123d9c2cd0f66))) (q (q (w 0x53c22847418e82 0x209e21588269213 0x1812485c1490211 0x169c12246078c0e) (w 0x1c862928720921b 0x13b2487c46d09cd 0x52416b491188ea 0xef41a483be9227)) (q (w 0x13741e183bc8693 0x214e2928852922b 0x245e321859d0489 0x24660a380610209) (w 0xb3a43dc3cd10f5 0x2476140891b915e 0x1c8a48fc20105a1 0x14cc276492189e2)))) (q (q (q (w 0x8a42f3492387a6 0x249e20183a6924b 0xee1dc803b0779 0xbd607682f50775) (w 0x13741c383c30075 0x24ae26e881c9253 0x1392496c4dd09d5 0x24be26e83c70a5e)) (q (w 0x1392498c48308c9 0x1bc446284cb08b6 0x13407e46f190f6 0x231620e892090f7) (w 0xf1439dc0af0e75 0x36c08243c5870e 0x24d60a584569267 0x125249bc38b0741))) (q (q (w 0x1d041cc41d383a6 0xe7c268850c8e83 0x1ec2190c31d0642 0xac412d47b18506) (w 0x32449dc2291273 0x81c1b284b2927b 0x25060e88494927f 0x12ca1f0c3fb07c1)) (q (w 0x1c3429049438406 0x25161ea84ec8e1b 0x251e1b9806900fd 0xef24a4c7ef01f5) (w 0xef24a5c38d0862 0x10141cf494d871a 0xd401b88d0929f 0x2bc08448d189c2)))))))) (q (q (q (q (q (q (q (w 0x994113824492a3 0x5c4051824e92a7 0x16062c0818492ab 0xb3a1cec39d08cd) (w 0x11c440e49578502 0x10ec3bc481d89c2 0xac427887590ec2 0x5c411a824a8eb3)) (q (w 0x1ca610587288ec3 0x256618d83d7060d 0x256e15a82b70e61 0x5e24aec3cd09c9) (w 0x119423181cd0042 0x24c04d82a692bf 0x258e1f687d492c3 0x1b5406486ef04b5))) (q (q (w 0x17ac12249658da2 0x259e14285068bd7 0x25a6267829f0a1d 0x15ec066888902d1) (w 0x25ae2cb85950a8a 0xa1412181c50a11 0x1cb24b6c6db0e7e 0x3e24b7c2b1083a)) (q (w 0xd843ba489d913a 0x1c7e38f83b08eeb 0x42a4b8c04b01fd 0x11d427348d191a2) (w 0x1e563ca83b092e7 0x25d615885ad0a39 0x13aa4bbc3610965 0x13741e5897988ea)))) (q (q (q (w 0x25f619282ea92f7 0x146a3dec08d0f79 0x4124bfc4f1083a 0xfb437a4981827e) (w 0x38402c81049307 0x261e23a8922930b 0xd7a4c4c53109cd 0x137c4b9435f87d6)) (q (w 0x26361ea88409317 0x1cba4c7c2770485 0xd0c22b49918822 0x265627b85e69327) (w 0xccc19784bf0f11 0x9d611c8274932f 0x141a4ccc47109c9 0xbaa4cdc4f10cbe))) (q (q (w 0x118c209899d8042 0x216c267851508ca 0x12241b784bc933f 0x74e19481d28913) (w 0xc82194c3871229 0x148c19f431f863e 0x1600288d48643 0xce219fc1ff0e0d)) (q (w 0xc241bb43398846 0x8dc4aa437786f2 0xce61aa833886f3 0x19144b087390729) (w 0xc041ac8353008a 0xc1a383c09b05fa 0x165239cc3e507d6 0x78413688d58b6e))))) (q (q (q (q (w 0x140c362851b038e 0x180c36d85e70cd6 0x8c406586c70bfa 0x9b42ca491586fa) (w 0x1b1428d81c703c2 0x180c36d866b0a06 0xbc406683b30bfa 0x15762ad855d0a72)) (q (w 0x1b140e3826d1141 0x180c36d866b0a06 0x71c2ca48a18bfa 0xadc32186530a06) (w 0x2724aac25704da 0x147c33285e7047e 0x14fc15385e112aa 0x8fe2ae80cd0192))) (q (q (w 0x12642da810f07b9 0xadc2a1862708fe 0x1b1428d81c704da 0x1b6c33585730a06) (w 0x17f4301876d1142 0xdf448a823f0d8e 0x190a087c2e105c6 0x95c153823f8bc2)) (q (w 0xec436282f10196 0xf7636886f7075e 0x17bc283810f072d 0xdf417183dd0ca6) (w 0x71c46a84c4821f 0x141c12b826d056e 0x19741d886c50a06 0x17bc3a586d10dee)))) (q (q (q (w 0x43e1be810f072a 0x1c120e3c83b0729 0x11dc3ee42578192 0x148c241899e87bb) (w 0x1194191899c8a37 0xc8e241832108c6 0x1b1a2aec4771109 0x3ea374c0f90dd2)) (q (w 0x30c1d847dd8192 0x1640c581a89143 0xfc43e2839491ab 0x27248ac6db0e26) (w 0xc0a04ec5390ab6 0x255617787a70662 0x28e06c80a30211 0x1d6611482810eb1))) (q (q (w 0x1b1a4c9c99308a5 0x1c261f6843f0e12 0x32406580cd0139 0xdbc2048454813b) (w 0x75c0ef84b28813 0x23c625f88f0933f 0x8a4457c8af0599 0xac06849a18562)) (q (w 0xeea068c25b04b2 0x14824d1c033006e 0x53c09546618cc2 0x108421187308257) (w 0x197c2e582cc934b 0xdc41b5830e934f 0xe9626a83a486e3 0x26a622183130881)))))) (q (q (q (q (q (w 0x26ae26e852309c9 0x26b602c818b0355 0x19d24d7c8410d39 0x15724d8c68300c2) (w 0x160c0c149b38a46 0x11dc35d49b58a8a 0x26e604c87aa936f 0x12ea4ddc961060d)) (q (w 0x15142be44bb8946 0x157435f457d82d2 0x26f621185208d7f 0x19824dfc3c71181) (w 0xf9445849c186c2 0x32437448b1882e 0x104c200830e9387 0xb4c1558894938b))) (q (q (w 0xbbc17e49c7859e 0x18241f949c986a6 0xbdc1dd43f38b22 0x914008857c9397) (w 0x25842f0457d8486 0x14f406749cd85e2 0x106c20b85e4819f 0x9940c38798939f)) (q (w 0x1dea4e8c4df04c2 0x32412d49d385c2 0x16dc2f249d58452 0x13c420e810e93af) (w 0x276604c80fa821f 0x1cc24edc56f01f5 0x14443049dd88fa 0x277e1c285e690c3)))) (q (q (q (w 0xec24f0c0ab0209 0x4c04e49e38196 0x3243f2409d872a 0xef23f2c41d0272) (w 0x9fc2cc49e58ea2 0x1c6c16649e784f2 0x27a61f687c28e37 0x6924f5c13905a1)) (q (w 0x231c08349ed80a2 0x24c06749ef877e 0xf601e82f693e3 0x1e724f9c24105a5) (w 0x58c12449f582f6 0x27e620e843e93ef 0x26432449fb86c2 0x227e44f82d293fb))) (q (q (w 0x184637586ef0c21 0x1bae15880c91242 0xbda4ffc0550215 0x150c31340398072) (w 0x8ec07388169403 0x24407d438b8716 0x12ce24c84b2902f 0x280e2ca81810a7d)) (q (w 0xb32502c2030599 0x255a503c28303fe 0x182c1fa49578272 0xcd417e460b8b26) (w 0xab42cb43318662 0xdf448a4a098566 0x283600d83a69417 0xa1a409c0b91025))))) (q (q (q (q (w 0x2782507c5430b72 0x33429f49e180be 0x1e440ca82429423 0x172c2d985a7059a) (w 0x3440018562832b 0x34600d82ea8007 0xe6a2b1c23b1029 0x5544a84a1385c6)) (q (w 0x247e09d891e92a3 0x61250ac09b0a7d 0x285e0d081a503ae 0x68250cc04101f5) (w 0x13d42824a1b805e 0xecc17d80fa943b 0x45e08b812885f7 0xbee1be82fb0731))) (q (q (w 0x1dea50fc0ad0e8d 0xb72510c2e305de 0x1652296c2990a5a 0x9bc32145818b02) (w 0xaec15f81b884df 0x692511c265057f 0x285a512c00b0022 0x9fc1244a178afe)) (q (w 0x26c4f84a2782ca 0xcdc27b830693e3 0x33a514c5210a3e 0x13dc3214a2b805a) (w 0xdf41708a21139a 0x126c2904a2d8126 0x224e15a8892945f 0x28c611481650dc5)))) (q (q (q (w 0x1642519c2a70bc1 0xc5c1fa860905de 0x28d617789d68c13 0x28de0fe81f70b29) (w 0x179251cc31b0901 0x61251dc3f107d2 0xbbc18385858b0a 0x28fe2608502947b)) (q (w 0x288617082f11441 0x68250dc0291435 0x286c1d9802b004e 0xb5c2e6887c9437) (w 0x96c28c823e8b9b 0xfd61eb83f4847f 0x146617880450601 0x12d23a7c0cb0e9d))) (q (q (w 0x8bc137487d8406 0x5240a8868084df 0x290e07582609483 0x1aaa522c2af0b2d) (w 0x2fc0844a478286 0x292e39482da9493 0xb7416b82bb0e51 0x293e04c867a949b)) (q (w 0xa0428446918d22 0x294e01483b294a3 0xb3252ac4c10485 0x6f6121857d037a) (w 0x15f613c827f0b2d 0x1a4e34080990d25 0xeca52aca550a0d 0x81c0294a5785e2))))))) (q (q (q (q (q (q (w 0x295e0668a5694b3 0x1da52dc1710f91 0x4940938293041a 0x1da093c0650242) (w 0xb140dc4a5d80de 0x5ac3e442c5858e 0x298609d87ba94bf 0xc1a49fc93f0279)) (q (w 0x21544d488f3065e 0x107407980970886 0xcbe02c893281e7 0xb74499c2170e01) (w 0x1ca443b49139226 0x60a394c29d051a 0xb8c4e9418383be 0x24404b82a690ef))) (q (q (w 0x274e24d851c9353 0x87a4cac5e11329 0x2344c0421f8292 0x298e0e282429303) (w 0x282428e84ab0599 0x13c414085050bfe 0xb143df81b894cb 0x7660ec82cc8f7f)) (q (w 0x24c04d853f1475 0x16ea533c399072a 0x28400345bb836a 0x29ae0e1816894d3) (w 0x60e3c881830a41 0xb8c43b82a71329 0x210c105829a932b 0x151a526c155149a)))) (q (q (q (w 0x25e2536c4df01ba 0x8a537c3a907aa 0x29ba011c46b03a6 0xeba0e9c4df0722) (w 0x180c30d86c701e6 0xf5446740f386fa 0xb143e98a5e94df 0x1f4c0c38263058e)) (q (w 0x98e52d84df0466 0x1a5252dc8770731 0x14941ea426384c6 0x261609f898494bf) (w 0x1b92538c16f0fd5 0x1b961be83990fde 0x29ce20e89070d8d 0x15b453ac60305f5))) (q (q (w 0x29de2d585b10e26 0x23e619c82ef11f1 0x11ce241847308c9 0x6e2425c2a51095) (w 0x1fac0dc4a79891e 0x78c148876110be 0x13b2148c1a9035a 0x43a3b0c4770a5e)) (q (w 0x164003410f87da 0x8dc00347eb80be 0x2b43e9825094f7 0x1fac0d681a903c6) (w 0xde623a817106f2 0x19023f5c3d31181 0x1c544fd48c18b96 0x195632a89fa94fb))))) (q (q (q (q (w 0x944432850b08c9 0xa460b882908a17 0x26d241cc4771071 0x295c28e80490936) (w 0x15bc36886f701f6 0x29fe06485f90bde 0x29fa4edc9db0c09 0x1d4c12d825f0982)) (q (w 0x17e42d980c90562 0xc9441c849494ff 0x119c23284cd03a2 0x11d4432824f04a2) (w 0x7c4be449582e2 0x1a00fc46708ca 0x108c2108877004a 0x1d4c1cc8821014a))) (q (q (w 0xac453f86eb14ee 0x1af435d86a90192 0x1a0c046837d0d3a 0x20e427385330326) (w 0x125400f84c909ae 0x2961c8817108ea 0x1324266801f049d 0xf5429280a4892b)) (q (w 0x5c424a84eb09ce 0x98c1d4839108ea 0x11ec4ee40a586f2 0x296052869484c7) (w 0x24421bcc8c105a1 0x2306292883987a6 0x244619c85d51391 0x25261cc800d1291)))) (q (q (q (w 0x3f24bec1df0a39 0x13410389dd8fce 0x2a060fc82d094ff 0x182a3bfc2eb0efd) (w 0x4d453f460b85c2 0x1ae41e984e894ff 0x1d82541c55d09be 0x2a1634f876187a6)) (q (w 0x11d40b8849509cd 0xb5c2478700950f 0x544394850f8a1e 0x180c52b8a668e53) (w 0x16ac2d884230e26 0x8a4158825b0c46 0x24843b787a69513 0x2a223b7c42305de))) (q (q (w 0xacc0ec47a786fa 0x2a2602180fa83b3 0x2752545c8f3060d 0xac4546c0c914ee) (w 0x22e416f88c8951f 0x232614086db13fa 0x18142fe85a713ee 0x9124fbc0990502)) (q (w 0x275c2f346ef8dde 0x16ac17084230842 0xdf412d87a70c46 0x1e9e15884f10452) (w 0x27f62e585a70379 0x299c3cf83e910ed 0x1dbc4fe85f90cbe 0xac43d380cd0196)))))) (q (q (q (q (q (w 0x299e114828106fa 0x1b442b6874b05f5 0x1b3c17dc59d0b4a 0x245a549c0991523) (w 0x1c00482a7045a 0x28d407380eb060e 0x27dc1d982ef05e2 0xdf405f84f10502)) (q (w 0x1f0c1f483f10132 0xf4c34180a508ea 0x1a7254ac4751082 0x2fc0528a950f4e) (w 0xe6438e88b8952b 0x119c23282df08f2 0x19242b380fa8e3b 0x8b43bd8015001a))) (q (q (w 0x91412482ef05e2 0xbec1f883e90766 0x1a0c04c87c313ee 0x294140847506fa) (w 0x26434149f789e2 0xc1254cc0a5152f 0x108c25680f710ee 0x1b1428e82cd059e)) (q (w 0x199426b82650552 0x232438e85c30bae 0x15341f484f106fa 0x3de06380c30502) (w 0x5bc256c2c513a1 0x137c23a86bb01ee 0x27dc54c8683014a 0x11d4297884107a6)))) (q (q (q (w 0x64c533869c81ef 0x17a2464c0a50e3b 0x3344fe89610bc2 0x24c34882290562) (w 0x13c4140823d06fa 0x19b42e187b293ef 0x9144fe873f0cbe 0x8a415880cd0196)) (q (w 0x2a423d9c4f10502 0x2a6604c8a918192 0x3de54a80f71191 0x1af2547ca8f0d41) (w 0x1e4c36340f781ee 0x1e4e1f6841d0f3e 0xb432c89f10a81 0xa041be85530f3e))) (q (q (w 0x1506140879307da 0x273c4e486d30d8d 0x26c4b0853f0e72 0x1ada32cc3eb0126) (w 0x4fc4f046d381ee 0xc9402f81ce8f27 0x8ec2338465000e 0x15020e7c8d509ae)) (q (w 0x29436989e904a6 0x2940c98a668da7 0x3de36980f70d36 0x231401589fd0cd9) (w 0x8a43ac8a730562 0xfb4140854d0126 0x27a40c985418a82 0x3de35e80f7014a))))) (q (q (q (q (w 0xb52369c0c914e5 0x1d2410b89fd8536 0xb040a48749895a 0x2a6e24c8730952b) (w 0x14cc54ec0f70d51 0xfc41f48730953f 0x2a7e54f86b69543 0x15e40b480151291)) (q (w 0x275439582b70a86 0x9f41428a7705f6 0x252634b80c91526 0x11fa3a4c2c10e91) (w 0x43c34b4a019402 0x1c261b087089527 0x14c434280dd1529 0x2fc20e8708952b))) (q (q (w 0x73423a81ce8e13 0x2744132821705aa 0x137c29882c10292 0x25fc25487a2839b) (w 0x73e1f6837d09e2 0x1c2434181cd1539 0x73654f8a9d152a 0x10fa384c10f0d39)) (q (w 0x1c4c37b8615039e 0xfb41be83970bde 0x7343848a9e839f 0x1d2434f41cd8d7a) (w 0x1c1452380bf0192 0x1c2604c83ed083a 0x26320e7c41d039d 0x73c384474988ea)))) (q (q (q (w 0x14c40e686bd0132 0x2a7c07b80a5153a 0x1e7c37c88c481ef 0x134103889e839b) (w 0x1c5421f46f9826a 0xdbc22b4709872e 0x227e13b86ce8e2b 0x1aa22aec0f70ab9)) (q (w 0x15762ae80a50e3a 0x2a4238ec0c90f4d 0x129435f498d8502 0x1a1c04c80f7151e) (w 0x157435680a50ec2 0x1afe07b898a8abb 0x1e9a3b0c0f71071 0x2940c9867b13ee))) (q (q (w 0x27443d987a693a3 0x64c3b086850cf6 0x20e433e4761814a 0x157407b86bf0ec2) (w 0x157441c86868abb 0x464090455d81ee 0x1afc46489488243 0x157404c819306fa)) (q (w 0xc5c1fa467d814a 0x1fcc37289c30c1a 0x275415782cb0b32 0x2a6413f827914ee) (w 0x1ab44c586a10192 0x10dc2ae80990cfa 0xfd607b80a506fa 0x15040c98a670d35))))))))) (q (q (q (q (q (q (q (q (w 0x1a6a2a0c193014a 0x2942a089e90e3a 0x2a4a2a0c6bf07ea 0xfd42a086a70d7e) (w 0x248c35b43f58d7a 0x15061fa84750d06 0x43c2aec98b0d39 0x16822a0c54101ee)) (q (w 0x2a6412d82770552 0x1a7411480c914ee 0x2641fa80f71316 0x3de35e80a50a82) (w 0x191a1fac93f05a1 0x3418045418fc6 0x9e42d985db0dc6 0x1d042fc85f504fe))) (q (q (w 0x168611487430732 0x1b5437b857f0305 0x91c171859d0a7a 0x183615882290e86) (w 0x19f609d820705a1 0xc1a2a8c5510599 0xfd235fc96106b6 0x172c31d81f90936)) (q (w 0x1de43368669136a 0x14fc2bb82b10e46 0x16ac332818287eb 0xc4c28b84ae8dcb) (w 0xe5413f85e71472 0x6f44e6862b060e 0x295c1d989611442 0x1b5431d86030b82)))) (q (q (q (w 0xdf412d85af0b62 0x8a407b84ff0326 0x1cfc21084230562 0x6f605280930e26) (w 0x145c17e85d9095d 0xe542f3831b0626 0x258443b85e1060e 0xdf40de80cd075a)) (q (w 0x1c4c21084230452 0xe5a0dec0a50126 0x6f428bc3990c16 0x3dc27f837d0e26) (w 0x16820dec4210846 0xeb443b82fd0d7e 0x17f412d874f14ae 0x10840de85ab0bae))) (q (q (w 0x294114837d0846 0x18ec4cf41bd8562 0x1e740c189b50cd2 0x176629e857f0562) (w 0x18ec1828a590969 0xc4c2ec85af0bb6 0x265418383950636 0x15544b087130452)) (q (w 0x1762189c09b0a72 0xc4c1aa82ef0f2e 0x32c066819306fa 0x29404d82b10c46) (w 0xfd42bf84f70dca 0x8a40c9809b0a7a 0x188c06580cd014a 0xb2c22143138562))))) (q (q (q (q (w 0x169c309825b048a 0x1b1c30286d10b66 0x9fc0b443f58452 0x28820b4c245048e) (w 0x18241d9457f87ca 0x1c4c3018399072e 0xdf412d85ab0b62 0xfac51443b38452)) (q (w 0x180c33683950ffe 0x16ac2d885b30e26 0x181c36345e786fa 0x4ec38c867c8c0f) (w 0x1bdc0c1460986ce 0x60e30f86130b66 0x159c2fe8a5301f5 0x124545460b818e))) (q (q (w 0x176c17e830106b6 0xdf443b83990bea 0x1df235fc3ad0186 0xbf2372c2ab055e) (w 0x196632c83050052 0x12644de85ad0bb1 0x64c1f287390c9a 0x193615382b1014a)) (q (w 0x292a3b0c2ab1489 0x244c14e828d0e02 0xac41d9428d8292 0x169c367429d8842) (w 0x1b1c30382cb0c0a 0x32411480991386 0xece15487a48597 0x9b43bcc1c3141d)))) (q (q (q (w 0x3dc29286b684db 0x1e76064829c8f2f 0x19d23d2c41d0f2d 0x1ece06e87a79232) (w 0x14941d483910e92 0x49a3a4c08d01ee 0x49e37d89fb07c6 0x1bee07b85230d75)) (q (w 0x1b443098a610e91 0x1e5c3d286c70df6 0x18409389188fc7 0x3dc3f18671027e) (w 0x1b443098a61011a 0x1e5c3d286c70df6 0x49c3a48690824f 0x29411e86fb14c2))) (q (q (w 0x1b1c36886130f2e 0xe4c32c41278f4a 0x49c355836113f6 0x180436885db0c26) (w 0x3dc29185270d8e 0x49e05287a50f2e 0x1b443d9861314c1 0xdf44f8802d075e)) (q (w 0x24643384659811a 0x298405f808d0cb2 0xb41d786d10c26 0x1aec341837d13e2) (w 0x1e943cb80f70a46 0x149c3548127014a 0x5bc46a402d81ee 0x1c23a89ac824f)))))) (q (q (q (q (q (w 0x19d43c980a10432 0x1a0c06e87b3095a 0x1e5c37d8a610d3a 0x1e9436386d10c26) (w 0x196607b85270d52 0x226c4588a210eed 0x1c01f813b0102 0x24644c281050cea)) (q (w 0x4fc3d2879706fa 0x138c09340818f26 0x28400380590216 0x4fc3c983610102) (w 0x1a743418797095a 0xb407b85230d76 0x149c3548659017e 0x24ec354402d81ee))) (q (q (w 0x149c36386050b66 0x29401687a501ee 0x16ac4ca85e68103 0xdf41b088f90bb2) (w 0x155402989610452 0x20406680cb0a72 0xac43cb87a50c12 0x29404d8193005a)) (q (w 0x16cc37141278df6 0x17e413f8279001a 0x8a41cc87410a82 0x32c37d87970c1a) (w 0x20406681270f4a 0xdf40c980a5005a 0x193429d85aa8aab 0x155429dc2e30bb2)))) (q (q (q (w 0x1e5c0c9837d06c2 0x20406580cd0f4a 0x49c37d80a5005a 0x16cc4fa81a8805b) (w 0xe643a185f902c6 0x149c01686a88103 0x1ce421f402d81ee 0x176c30a82a71392)) (q (w 0x15042fa8713001a 0x3341be83990e86 0x49e1b083f50196 0x1a7c078852503a5) (w 0x2943d2802d0596 0x296a0d4c0f70a46 0x185430987130672 0xdf445883610886))) (q (q (w 0x1ba406180c70352 0x1e9401680990272 0x1aa2016c0a50f2e 0xb407b81a98a4e) (w 0x1a6c542867a805b 0x26cc541868483a7 0x13b41e986b687eb 0x26dc2aac6830a83)) (q (w 0x29420e802d0132 0x1a7446186b68bb3 0x196620e80f70c9b 0x1964348c98b0d21) (w 0x6f4052802d047a 0x22a0dec5d9083a 0x4541ee84cb099a 0x1641e980070d72))))) (q (q (q (q (w 0x4fc4c0810900be 0x181c05f8683011a 0x74c11481bd0562 0x26407b802d07ea) (w 0x1934348408b814a 0xb407b823d0626 0x22c0de80a50132 0xc4e442869c8117)) (q (w 0xbac23145d9936e 0x120c3c984c90826 0x11d435d89730642 0xe442ec8a73017e) (w 0x1a0c045802d01ee 0x157232cc0a50132 0x2fc3d34691805a 0x1a441588a730c12))) (q (q (w 0x196404581bd011a 0x22e05280990d06 0x32c1d688770b41 0x108c210829d019a) (w 0x3dc27f80a506fa 0x26dc2a041bd8116 0x6f40e94541805a 0x6f601680f707ea)) (q (w 0x1e740e9c02d0bb1 0x22c27f80a5037a 0xb8c51941bd81ee 0x1a0a1fac741122e) (w 0xb2c2ec45418a82 0xb405281bd0a82 0x15063ce82ca837b 0x1aec4b984c908e5)))) (q (q (q (w 0x334065860d02c6 0x64c1be81d314e6 0x3dc045802d014a 0x15520dec1bd083a) (w 0x2942a0802d08ea 0x1a4404580f709fe 0x334065853a81ef 0x10741b08a73024e)) (q (w 0x22c0c9837d01ee 0x22e34880a5037a 0x3de25787d70885 0x1a0c016828d0d51) (w 0x25cc2638728837b 0xfc0b1890483a7 0x97407d872b02f6 0x18142d9856f0b4e))) (q (q (w 0x8a404c837d0762 0x24cc16b44738192 0x1074239453b8f72 0x15061ea873488e7) (w 0x10dc2a084730d39 0x11ce1c883a901e2 0x181428885a7113d 0xdf438283b107c6)) (q (w 0x54429d45a18132 0x1aa435b8a9904ee 0xb405281bd08e6 0x74c2a0869a8a77) (w 0x3c405284730a76 0xe441d4802d037a 0x1a5c3468884837b 0xb429d8193037a))))))) (q (q (q (q (q (q (w 0x6f60b38a30805b 0x1ee416b81e50395 0x131c14f885283a7 0x1adc34184738fd6) (w 0x1b4451087888a77 0x1d041fa859d09ee 0xe621fac37d048a 0x1d2c3c483970afe)) (q (w 0xdf42ce85a50da2 0x16cc13781bc8a83 0xeba137c5f90bde 0x13e451084c50c06) (w 0xe5c1cc828707ca 0x14e42f085b904de 0x91c0e18167054e 0x32c06683f50a82))) (q (q (w 0xa1e1be8229083a 0x169c1228779048d 0x1b1c15a82b70c0a 0x107411482870c0e) (w 0xc1c1ac8304850f 0x1e244aa84f7145a 0x17d436886430bb6 0x2584114837d0bde)) (q (w 0x21dc332864a898b 0x13de39c8395132a 0xbbc1a9887f075d 0x131416b82a909ee) (w 0xdf40a48105007e 0x24c046841d0452 0x1a0c0668961017e 0x3344b085e1053e)))) (q (q (q (w 0xb5c0de898e898b 0x6040a485b30b4e 0x1e5415482b50c0a 0x1a0c26286070d8e) (w 0x107434782870126 0xb427f837d0a76 0x28cc13742878452 0x169c122824702ce)) (q (w 0x18f2137c2290bf2 0x1aa2262c18105e2 0x137c34e4287850e 0x11a416f81c689ef) (w 0x123c1f1804f12d2 0xafc0e583610cea 0xaec39e86bb0c4a 0xb5c0f2869d043e))) (q (q (w 0x1a0c14f875702aa 0xb4347837d050e 0x71e34184730d6e 0xe5a10fc36310cd) (w 0x1aa2143c37d14fa 0x134c46f41c7838e 0x1c0215dc251049a 0x40428744698392)) (q (w 0xaec34a4473906a 0xa6434a42bb89ce 0x1a5215dc2bb0a77 0x14ec15d857f8e4e) (w 0x14b423482d68577 0xf5421b82991482 0xea433c8299106a 0x13f411a883288d3))))) (q (q (q (q (w 0x1a542dcc1c90372 0x139c16b82dd03ca 0x40646781010a76 0x40426384730d29) (w 0xe4415d8469053e 0x2052080c6a9038e 0x71e00384d709aa 0x1f02080c1a90201)) (q (w 0x87416c41a9826e 0x13f41548675053e 0x16843118133026e 0x26420e80c91386) (w 0xaee09b897083cb 0x11a609b87bb04d2 0xea41c883d509d1 0x10dc293810101e2))) (q (q (w 0x168604c8a8c88e7 0x1cac2b7819701f5 0x1b1c17d87950c0a 0x2641be80c90452) (w 0x18364ed86c68bb3 0x166407d823f0ac9 0x9743958165032e 0x29dc17d82b5056e)) (q (w 0xdf406482290b42 0x1a740cbc5d90132 0x3ea17dc68f047f 0x5442e645d98be2) (w 0x173630680bf0582 0x3ec2b387130a2d 0x26402884ff06fa 0x21c22f8c4210846)))) (q (q (q (w 0x31c06183ad10ee 0x173421184210be2 0xea41c883d500a2 0x13a404c80f106fa) (w 0xbee347852705f6 0x14b416b82c30b71 0x1a54273829902a2 0x3c41d4839114de)) (q (w 0xb423982fb0a4e 0x79434e42fb8202 0xbec26f85270202 0x14b6099850e88e7) (w 0x19c22dcc69d1386 0x95c34f846903de 0x9341f1808d10b6 0x149c34a8299067a))) (q (q (w 0x107426f84cd098e 0x95e23982fb0202 0x324046852d0dd1 0x1a243458299049a) (w 0xb420e847304ae 0x133426385270202 0x8fa12bc2fb09be 0x1a3c08082fb09be)) (q (w 0x1124287402d805a 0x1a5414c833d106a 0xbec26385270d6e 0xb6354802d04ae) (w 0x2154020835707ed 0x3f4466844306be 0x18142b7809706fa 0x107436386d10c26)))))) (q (q (q (q (q (w 0x5460a884528203 0x1f7a11fc1bd048d 0x95e354802d08da 0x1a3a17dc7d901f5) (w 0xc8c35d846f051a 0x132423683910d06 0xa3612b802d0a4e 0xa64126808d0b71)) (q (w 0x131c20e81e50d2a 0x137c34e8527099a 0x11bc394868e83cb 0x79435b83230d76) (w 0x1324263846d0722 0x95c016828d0a4e 0x6043ca402d8d52 0x126c39841e5819a))) (q (q (w 0xa3630a843e84af 0xcf63958a6b0d9d 0x1f6412443f78af2 0x11a620085108893) (w 0x6e2239c48b0371 0x214c35b427584ea 0x143e39287ec8917 0x131c264895f10b5)) (q (w 0x23bc23885230906 0xb340cc87068a5b 0x18042e587130bb6 0x1d943c486050bfa) (w 0xe4c39c85e705de 0x32c1fa89610562 0x107411481e514e6 0x1934341419986fa)))) (q (q (q (w 0x146e238851a87eb 0x17f438987070c91 0x17b22dcc6010bb6 0x1b4450d45cd944e) (w 0x113a2f3c9610b1e 0x37408545f1885e 0x18f624d8a9a8c03 0x9d2325c4fd14f1)) (q (w 0x9d6289848f058a 0x10606380410c19 0x123e1fa822903c9 0x28240e181850339) (w 0xb4c2a282b30b06 0x163406380f505a2 0x24404b81010b92 0x13fc09c80f30fca))) (q (q (w 0x3ce20e802d0406 0x3d609c80511061 0x24d2080c1390fc1 0x192c28a418587a6) (w 0x3d20cec2930a22 0x3d434141c386c2 0x107435d858d86c2 0xce451387308c97)) (q (w 0x18d415686598b4e 0x9dc43e85510c82 0x11bc286851108f2 0xb8c2a246798406) (w 0x49c0f2857d0196 0x1a74114819914e6 0x75433c84d311c2 0xf8c1f583e5033a))))) (q (q (q (q (w 0x1aec143846f06c2 0xdf4016841d0c96 0xbe41cc41278d6e 0x18ec3a583af10fa) (w 0x16742d185a50da2 0x143413b84790b9a 0x11bc016837d0916 0x1c1b888a283cb)) (q (w 0x4a409a81150cea 0x7b40f1818d105a 0x134c27d826b02f6 0x2fc0a282c503ca) (w 0x102c21b80410c1a 0x6dc01680510406 0xb2c34e84df03aa 0x1afc07d4041805a))) (q (q (w 0x17e4389856f0c16 0x108c210837d0a2e 0x13fc028819d0082 0x1a0c237840b086e) (w 0x265433240418d76 0x9bc27783990e46 0x198406581e50932 0x8a4158862303aa)) (q (w 0x80c247864d033a 0xd4420a86bb08de 0xf4c0ab818508a6 0xb4205804101e2) (w 0x106093843706fa 0x1b1c516822913e1 0xbc438986d1072a 0x27ec32a86150c26)))) (q (q (q (w 0x49e20e809906fa 0x15f417885b90f11 0xc1c2da81d512c2 0xfac1f2819d1222) (w 0xdf409383e30726 0x1aec35b846f005a 0x13bc286418d8082 0x15442e084790c86)) (q (w 0x17840ea857d059a 0x15140ce82290562 0x105424783f512c2 0x55c0c2845306a2) (w 0x24c04d837d0816 0x80c1e984370132 0x2a5c35d846f005a 0x44a020c041031a))) (q (q (w 0x104347411387b6 0x14644e489ba8083 0x6161c983eb07ca 0x21dc51080450f95) (w 0xe5421f841b082e 0x1c4c3b8861b030a 0xdf431b86390c7e 0x636049836108de)) (q (w 0x18d415682b30cb1 0x7564bb86610c82 0x7520f1c41d0b19 0xd8420e820308de) (w 0x18a4504855083ab 0x162c0cf41e58b6a 0x289c16285a304c2 0x3740f281bb02ca)))))))) (q (q (q (q (q (q (q (w 0x16d42be81990d3a 0x78c0ea849b0932 0xd8414383eb07ca 0xb4101846f09fe) (w 0x179a0ccc5250d6e 0xc1c2ef85d502ca 0xf940c284990c52 0x49c4a184b507d6)) (q (w 0x11bc27f837d031a 0x49e01683610406 0xd5419c8499107d 0x66409386b6830b) (w 0x10602085250d76 0x1a3a093c1f90af9 0x177432340418082 0x1a520c6c00b144a))) (q (q (w 0xb4a020c52d0082 0x59412141998e32 0x75628787aa833f 0x1bdc39f87ed0489) (w 0x78e16685c10b86 0x68a0f2c2df0c91 0x1c6c1224045808a 0x13120f6c2290562)) (q (w 0x13744df426b819a 0xbe6294848884df 0xc8a19cc4e113c9 0xd5447c432388e2) (w 0x12261788a3c875f 0x1182245c2a50e6d 0xa9405d82510822 0x9d6149827488c3)))) (q (q (q (w 0xc8a247c0510fb9 0x1b0a191c8ef0992 0x1e6c15088e7058a 0x1f2422e8514898b) (w 0x149444282a50816 0x13be1c8832288bb 0x143629184710625 0x1a6c34f841d0385)) (q (w 0x143422e802d098a 0x28841cc41c38d3a 0x1b54368874f11da 0x159c2b284210e26) (w 0xac4064848f0c1a 0xb41be80510386 0x70c50f86828387 0x154003445d8d3a))) (q (q (w 0x122c0828177098b 0x19d40a380ad1096 0x10745398609017e 0x122e01686bb0562) (w 0x70c27786830d6e 0x26541cc450d88ba 0x32c37b87130fda 0x188c2e085c3019a)) (q (w 0xdf435d8185059a 0x295c52d450f8562 0x1b5436887130e9e 0xdf416685c10b86) (w 0xac428784210846 0x143c10186ba8a1f 0x13b441a846d04ee 0x1494277868307a6))))) (q (q (q (q (w 0x70c016845d0a1a 0x117623786ba8387 0x70e02081c30d1d 0x144428a84fd08e5) (w 0x29c40dc44738526 0x9d613a84cf09fa 0x324539829d0595 0x4d402680fe853b)) (q (w 0xf5429283128597 0x3c41d48391135e 0x13f414e80a489fb 0xa76016847509fe) (w 0x37425681b704e9 0xc8c35d427587c6 0x9d414344fd8722 0xf5427e83f508ea))) (q (q (w 0xa741d48475135e 0x19ea13ac69d0722 0x9d429283d3110a 0x9d614e8475135e) (w 0xb8c29c857902d1 0x32c4d885410102 0x8a43038609019a 0x1074158819306fa)) (q (w 0x13f435b84750d2a 0x70c0168275053a 0x149421b85548103 0x70c23a829d0102) (w 0x13ac0818a5e8103 0x5c454384950a16 0x70c23a80810522 0x1efa040c3a90722)))) (q (q (q (w 0x91a081c2c510d6 0x754167416982ce 0x75604687468387 0x3ce34580f30d3d) (w 0x12e025813513b9 0x9d615283910a35 0xb413a86d301e5 0x10435b81d50d06)) (q (w 0x23453640f38102 0x75607980810082 0x1adc277848b0d39 0x3ce079804103aa) (w 0x4ec1b3881b0cf9 0x9d602d810683ab 0x23439082a51099 0xa460a28454850f))) (q (q (w 0x20214ec36b08a9 0x10602080f3050e 0x292079c63b0b5d 0x1a0c04080410132) (w 0xfd62ae8040850f 0x27841978815000d 0x1adc539813f017e 0xcbe26684cb011a)) (q (w 0xfd4197890f0115 0xb402082870102 0x1e4c0e38a70865f 0x1a7406e8985095a) (w 0x1041438081011a 0xb4020808b08da 0xd8c0c184428117 0x151433b85830276)))))) (q (q (q (q (q (w 0x29cc05f80cd1232 0xac40c986b9083a 0x4fc4d881048307 0x10745398609017e) (w 0x60c35b82b101e2 0xb4049809b0a46 0x22c040808d0082 0x1040528287065e)) (q (w 0xb602082871182 0x1060ff81f90b31 0x20626484d704c9 0x2572045ca2b0761) (w 0xdac22840a58a4a 0x71e13480f88307 0x72e16c82110395 0xb42143c9970885))) (q (q (w 0x2824093c2cf024e 0x19405c8124865f 0x4c41a1807c824b 0x7fc504434380e2) (w 0xfd6116824486d7 0xdae167836b05a5 0xcbc1b581af0af9 0xdae1158244865f)) (q (w 0x147a245c0a7000d 0x123a256c5b30cda 0xe1411f44eb8ada 0x60420e82b50762) (w 0x7b211fc22904ba 0xc3a277c27f03fe 0xcdc24e44fd85ce 0x12761da871f0c3a)))) (q (q (q (w 0x142e02182f10d99 0x2642286c53d142d 0x31c285450f853e 0xec40f086ca8a17) (w 0x25ba24ec49d0e3e 0x5944b545178192 0x14a64f981a48a33 0x15ac2b6858b0b92)) (q (w 0x1cb2296c20301fa 0xac449d89070b5a 0x1bdc24e4541883a 0xab444a449d8da2) (w 0x14622a8c2d3059e 0x11bc29645198452 0x163c294452d80a2 0xeb422145298b96))) (q (q (w 0x14a42ef861f0f9a 0xd8409c82030a5a 0xec2296c46f00a2 0x156c04f43838706) (w 0xe144f1409f8a72 0x11bc009818c8763 0x20e041809e8027 0x27e15b817d0f21)) (q (w 0x6361b082030331 0x222203cc06d00f1 0x1da41244199819a 0x111c0984555834a) (w 0x1cfc36886ee8ab7 0x157607c85670aca 0xd0c09483df0261 0xf44467412980de))))) (q (q (q (q (w 0xf7e26187888687 0x1b54368823f12c9 0x8fe2b385650e7e 0x123a224c44901fd) (w 0x8fe064841d047e 0x19ca05ac0b50499 0x1c444ea457986da 0x16361e887348b07)) (q (w 0x13b22d1c801091d 0x13444a744ed87a2 0x16b61b485f089a3 0x1bc2052c4c70149) (w 0x13422dcc3cd080a 0x101447d851108b6 0xf342028511014a 0x116e22e868e814b))) (q (q (w 0x7d615981f505a1 0x1d82268c3630ced 0x144616982cf03fe 0xa1a02ac0550209) (w 0x4a2143c6f70da2 0x32c5084129842a 0xbf400782e48197 0x23c15342158606)) (q (w 0x53c22a4303812a 0x17361c288a088ab 0x33a296c52d0201 0xf2c42040cf85e2) (w 0x179e23889aa8bbb 0xce22f8c15d11fd 0x13f41cf403d807a 0x181e3b583968673)))) (q (q (q (w 0x280a304c09901f1 0x12ac45c460b82fa 0x169c37b865f0a3a 0x8a412281ed0b3a) (w 0x10bc0c144ab89e2 0x188e23789768307 0x110a18cc31908fd 0x153c12e447f8276)) (q (w 0x8a404780950c16 0x15b43a58a748c53 0x18fe01380fe8c73 0x1482321c0df0215) (w 0xe6a290c41f0932 0x15bc04b80ff001e 0x192630a87130c3e 0x192e141827b1349))) (q (q (w 0x6fe0df888f0b29 0xe7a326c761115d 0x67a32ac4fd0806 0x2194403419f850a) (w 0x3c322465982ee 0x3fc1cd8397004e 0x18ac240402781f2 0x37440f40f98b32)) (q (w 0x55429887a08903 0x191614082cc8c57 0x19860ae829b05ad 0x12ea33cc1350c1d) (w 0x160a18ec309063a 0xc6c1f944bb8452 0x10962f1842487e7 0x8a4049809b0005))))))) (q (q (q (q (q (q (w 0x160e0498a148007 0xbda2f1c381072d 0x14c443c43418682 0xde61bc89768cfb) (w 0x1b22344c2ef0769 0xe9a345c2e108f6 0x101c229468d880e 0xfe61fc84528d23)) (q (w 0x81e103813505a5 0x1d3234bc13512e1 0x141a34dc3c901be 0xa0c3b046ab87d2) (w 0x8a448e46bf8a22 0x1a2e1f8868a8d93 0x1b3604880970a89 0xa6a369c05113b1))) (q (q (w 0x1cf416e46e380de 0xfb421f46e985ae 0xf3e1e7868c8ddf 0x94201dc4270075) (w 0x4ec307442788be 0x1cfc36d8a5488bf 0x1a3629889988c1f 0x1da2d1c2290b45)) (q (w 0xd1e0ac807f068e 0xa6a378c4df0cf9 0x206c22f46fb8422 0x80c322470586c6) (w 0x106c1a9859e8c8b 0x1c1e21984fc8b3f 0xc3a388c7991445 0xd1e20783ff068e)))) (q (q (q (w 0x182a201c4030e29 0x14bc434471584fa 0xda4297844e8e33 0x1c6e21884fc889f) (w 0xf3a390c3ff0741 0xf4408443cf815e 0x1ca621689ca8e4f 0x4341d0801b0c41)) (q (w 0x55c20383cf11b6 0x22921d0c3d3015e 0xb9c49343cf883a 0x1cb61e987188c43) (w 0x146a3a0c4991541 0xd2c01c474384ee 0xd2e23884ec8073 0xfb4276c783087d))) (q (q (w 0x6a41b382948e8f 0x8bc30541a9826e 0x1c6e219871a852b 0x19f23a4c4df0f1d) (w 0x1844362474d89ba 0x2114109829a8c23 0x1d3e3dc81430427 0x7f623781fd0969)) (q (w 0x1d5e20e80c90c21 0x189642186fb0c49 0x1bee24787ef0de9 0x14fa32ac655061d) (w 0x4ba29fc0490086 0x2532097c2d50dc6 0x1b8e26e83cb01be 0x13741e183870771))))) (q (q (q (q (w 0xbce17983008773 0x2832180c0b31101 0x2e424540b38166 0xca404480068917) (w 0x3a400340899252 0x4861ff81208ed3 0x1f3a1ffc13710f5 0x846108821d0536)) (q (w 0xf0c48080891155 0xac448f4089870e 0xb4615882d08ed7 0x7600e832705d5) (w 0xa1a175c0df0e05 0x231c1df4287883a 0xaf408b43278692 0x193a08bc141043a))) (q (q (w 0x10a409542bd901a 0x8e439e412b8232 0xc2418584348c9f 0x15606d80548613) (w 0x9440bb8a7b0499 0x10d61ba84548617 0xa0c16681c10a09 0x1b140f088b28383)) (q (w 0x115626f88ce83c3 0x1b8a381c5271175 0x14942dc44318862 0x29629280a48b73) (w 0x152205ec0bd0cb1 0xe3401d454989be 0x38607088d08077 0xc72081c1410205)))) (q (q (q (w 0xbbc2cf431d864a 0x8460ac8210864b 0x27ba025c2010095 0x4ec382438d8692) (w 0x29442f9860e8b3f 0xa0436d82df0726 0xfec21482908be7 0xda61b4834e8523)) (q (w 0x3fc07e80c51351 0x29e053893687f7 0xb5a32cc471125d 0x3ea371c2970a66) (w 0x182a382c047012e 0x8bc26082550382 0xdc39442558462 0x1a6c1e4814b0216))) (q (q (w 0x3e4257414b81be 0xf661ec8424895f 0x102c4c986ed08a5 0xb43588525079a) (w 0x47405244258d6a 0xc7c21285b9014b 0xb435883cd0a4a 0x29422b411d8d6a)) (q (w 0xf342058525023a 0x16e435a802d0d62 0x9bc35a802d0d62 0x96c12a825e814b) (w 0xe94233411d8562 0xc7e21483f884ab 0xe9641785a904bd 0xfe6210842310ed)))))) (q (q (q (q (q (w 0x20aa08cc11907c1 0x14c4422423b8476 0xc26184813087c3 0x21da02ac14700a9) (w 0xe6c1cb837f0702 0x10964d488b6828f 0x234a229c0510bed 0x2872292c4b502c6)) (q (w 0x16e613d82ad134e 0x1b54368880904b5 0x1bb60a288468bef 0x15140df86bf1501) (w 0x3f404880430a7e 0x172c2b786db1206 0x3f63d6861f0c2a 0x6fe33685cb0ed5))) (q (q (w 0x17042e4861b050d 0xfb41be8394850f 0x6fe0df88c4872b 0x16540fc82af13d5) (w 0xcfc32480fd0a9e 0x1b6c447861f0b96 0x3f609c87ad0c2a 0xcfe1a982ef0eed)) (q (w 0x140a13ac0ab04e9 0x1afe1f7843f062a 0x98a0fec47d03f9 0x1241824263855e) (w 0x1cf60628a888e53 0xb5a3b5c4071211 0x1f1214cc2990a4e 0xa2446e4317862e)))) (q (q (q (w 0x9c2144c2c30e02 0x13e627c822f056a 0xe7642f839d04a1 0x84614d821114b9) (w 0xa323bbc0c90a81 0xe5c3d187130952 0x8c414a428d87da 0x84c29887b68463)) (q (w 0x1c3c4b342138a62 0x7ac0c84295833e 0x46621481188323 0x1a0f5c15d0d21) (w 0x8b44ef44a991b6 0xd401982608d23 0x1db41ef82428067 0x25fc33686670b4e))) (q (q (w 0xf7e3c5839a8487 0x15460fa857d0aa1 0x260a2f9c5f30fa9 0x1bdc4bf46678132) (w 0x1db626088b88e1f 0xcba3bcc7fb13d5 0x208c3984783914e 0x87c29485de8f13)) (q (w 0x166210fc04f0276 0x1db412245298506 0x1e2e1e6886c8edb 0x1a15ec3ad0579) (w 0x43446d80d700b6 0x2bc1e881530e4e 0x1e3e1608a4281af 0x2642f7828d0e1d))))) (q (q (q (q (w 0x13c420e837d0cce 0x7960f28664851b 0x199e4ab87250d89 0x41e08382750989) (w 0x246a1c1c4170705 0xf0c1cf44c58ec2 0x1a2447a439f870e 0x1c3e14088fc8d13)) (q (w 0x33606682f10769 0x13b61f384f309d9 0x15323c9c2b10955 0x17ce1f682810be6) (w 0x18f2001c02b0005 0x2744c1402b84fe 0x1994140871314e6 0xfb41be88c5039a))) (q (q (w 0x16cc001893a813b 0xac43ac879f0cbe 0xc12c41cd8502 0x51a001c22904b6) (w 0x17842db89611476 0x1f1a12cc713124a 0x97a31ec62d035e 0x16fa118c25b0462)) (q (w 0x8a40ca425f8a02 0xc6c19d863c832b 0x22e4490851d07ae 0x65432f866d0f3e) (w 0x1c5218dc28109e2 0x215c254433b850a 0x1d5405682970146 0xe2439040a382aa)))) (q (q (q (w 0xc6e158831a8713 0x1b92126c24d0d29 0x8a42d981950332 0x12a629b88ba87af) (w 0x47228ec63710f9 0x194c2b285b30e0a 0x23b42fb86050b82 0x4761be82b10192)) (q (w 0x123a1dcc4150771 0xfb407e448f8fe2 0x16fe24c870c81fb 0x1dea2fbc8a90bca) (w 0xd7e44887f506be 0x1d4c3fa88910ef9 0x16cc2b7862f03ea 0x1a52317c2b10b96))) (q (q (w 0x11f451f446188c2 0xde2118c25b0462 0x1eaa0ebc1d703be 0x103418741df84f2) (w 0x1b5c36943fd87fa 0x1654305854f04ba 0x25d449d440d8452 0x50c109447d89e2)) (q (w 0x71e0e3888a8427 0x18f615d82690d81 0x21a360c2810f25 0x146430e83850226) (w 0x18a42b985a302ce 0x5f436885950b2e 0x8a406486d504ba 0xa145318504810f)))))))))) (q (q (q (q (q (w 0x8a40cf80868227 0x29e20380a6810f 0x3a61c780e90779 0x1eaa1c2c2b10d91) (w 0x20f21dec2290562 0x374471451989ba 0xa5c34a45738282 0x168e238895c852f)) (q (w 0x132c32a84071325 0xdec384461d863e 0x1a364c4150c53 0xbac06f805b000a) (w 0x103c1cf405b91ae 0x1b96038830e8daf 0x20a2382c71b0111 0x106c21f471585d2))) (q (q (w 0x37c485472186ae 0x1dc01b83408eab 0xde01c80671022 0x1a5201cc4f50d21) (w 0x10ac22740778176 0x103c17383a68177 0x2b605686948683 0x1a52207c2810a99)) (q (w 0x8dc34a442b8d86 0x13cc1f387ae846f 0x5ae0b58694889f 0x1a52125c24b0d29) (w 0x94434a424f849e 0x2de05b869484a3 0x1a52054c0a90d29 0x8cc34a40b18162)))) (q (q (q (w 0x8d611a86948467 0x1a52147c28f0d29 0x5d434a417182e2 0x5de0bb869482eb) (w 0x1a520bcc23d02f1 0x151c34a42a5854a 0x1b0e3e986948a8f 0x1a520e4c1c90d29)) (q (w 0x219434a475990be 0x198e33186948ef7 0x1a520f7c1ef0d29 0xa8434a477d8fa2) (w 0x1e4e41086948543 0x1a5211ec23d0d25 0x125434a46938e6e 0x1cde4258694892b))) (q (q (w 0x1a5205ac0b50d29 0x109c34a40bd817a 0xc2e1858694884f 0x1a523cac8e90d29) (w 0xa2434a46e38dc6 0xa6614c86948513 0x1a521cec39d0d29 0x221c34a40a38146)) (q (w 0xe6426187da8d2b 0x2862007c00f001a 0x59412444c3818a 0x5a604a81688f2f) (w 0x1e66358802d0d69 0x14a2233c77b08cd 0x1142a2452984f6 0x1b6c3b640458c16))))) (q (q (q (q (w 0x514204476d8e7e 0x1e6e01686bc8813 0x181a266c4cd049d 0x103a303c73f0e26) (w 0xd2a0e6c3ed039a 0x195c15d434b8a62 0xaee1028367096a 0x1bdc368841d0e3d)) (q (w 0x56e0ad818286cf 0x11fa0c1c029054d 0xd84386436386c6 0x12d6203869488ff) (w 0xb2a23fc13908fd 0xacc51742cb8132 0x1a561b086ee8caf 0xbda001c0990005))) (q (q (w 0x13741e385190076 0xa9428d403b861a 0x27604e879a85ef 0x155c198836300a5) (w 0x24c2c1853d0bca 0x191c1f582fd0052 0xa72014c361109e 0x1142cb4053885e)) (q (w 0x1bdc4be8790808b 0x1e6a14ec2b70daa 0x2014283430d821e 0x146627986aa8663) (w 0xc1417e800b0305 0x30406285388017 0x3142d383f6818b 0x26422281c70c3e)))) (q (q (w 0x249428c89d6818b 0xa0427886db1416 0x1d417f418386fa 0x179443b813d06ba) (w 0x32c21083ad0aee 0xb3449d8a570e46 0x175c2fe8665059e 0x24c0c185c30b56)) (q (w 0x13c41be82810136 0xc6203ac76f021e 0x189c1cc88b90382 0x16443a585c30cbe) (w 0xfc42d2873f0b4e 0x103c47e84ab07d2 0xa04278876f00ea 0x7586fa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93694924242954495960981525),(2,118761685434515),(5,123624766588126532854784018),(7,841892317138354110433968857093),(9,4169401036213244305413),(14,14228693133),(15,1044959372592316565),(17,623994323909180582197724250245),(19,6896712539471997906047565113270292),(20,2158008169706241775109363730100206825993361241242299703300),(21,279807999890746490664421638197),(22,16979255381),(25,104465886683271),(27,896313094481117329),(28,126035128822244115048996883),(29,15101288663),(30,67103352950438944660971670),(32,1842034374364053553),(34,49183545358258336129383385634940534788),(37,2398355975300804952081),(41,9445746396615620690065),(42,84122572824711),(45,972895729965277329),(58,309511307094160947504285655064),(59,14295408692),(60,7674566190327542120583),(61,7674638264415596716172),(64,124807321936022),(65,3099161103420054618116),(66,155037179535383),(67,8377397775154481537004558327554073),(68,122060556394709),(69,6936816843473419098913175859511300),(78,436896998315532343),(79,1396146124611772457),(81,972895729965277236),(82,2072801),(83,123709555384467),(84,117107988783156),(86,10268876852),(88,84122639835188),(89,8117540287059971874949),(90,959370086669557812),(91,10000310324),(93,8892344074404938571983),(94,127557644099636),(98,170157302216110281359824228879834150019076),(101,1787976884513071108),(102,1540282755446136839),(103,26296756257484226867380228),(104,116561924366473),(107,117110270533777),(112,7969961814378463568007),(116,1108007568621101203),(121,3023159),(122,29319919473864321951539220),(123,279807698323500492044639010848),(124,4575283464424686731308),(126,37783101264013717529878553),(128,34155733387751284633968660),(129,999899734134145169),(131,65287897906426778783727761),(135,563003285574426679),(137,114859316620756203868667949),(139,869292044929081486),(140,137454054760658),(142,309511307094183467151689850905),(144,986405427121127564),(146,8117526762517664243845),(147,122113314206227216940310560),(148,4888615376302194322883018631553160),(149,1013430322749120654),(151,67102504287605068045435025),(163,12544200348022692020230),(165,123709488218265),(168,9445746397716005191873),(173,1013430876934627473),(180,11363433067675876794373),(181,95119098552372),(184,11342749748),(186,11611185204),(187,11074052148),(188,774711505958502453),(194,508963938336628784),(198,34155733495837676966060064),(200,105015575634054),(202,130868618329269356340879401),(203,3210116305033915342873),(204,11437373169107428777991),(206,140754468700334),(207,11363757328498919055401),(212,34155733495824480477560849),(218,216057927548972),(222,767540355810700743991263117318),(223,37782510923156366763040785),(225,28412155116929533650141204),(228,1153060604707446836),(229,633901772789642017670159401105),(230,309514329445693545866456375320),(231,4612194978517433884692),(233,9445872497404247769248),(234,4169401060404111065105),(235,279805884528767040849191428128),(236,14094753691269427855407),(239,19647332230744382502076436),(240,210015110283311),(241,28412155116929533650272276),(242,14131093216321379672084),(245,9445746397715736731841),(246,2398346975800010866708),(247,140750441553972),(250,1441187618040913952),(254,13577366650331427348521),(259,11806425149670160539665),(264,66498041373285356730941576),(265,1974465),(266,99143871166979902219583558),(270,106115355779217),(271,2109610779701532336759294056898577),(280,63144617656279801350991603988957413380),(281,12282388532),(282,12550823988),(283,12013690932),(285,104465886814355),(286,8264825944947502260245),(287,29319661106850702263787540),(289,309518258860444672981253660708),(293,103366039732276),(294,103366039601204),(295,97867541938228),(296,103365100077108),(298,8560280159230396498068),(299,34156249986664490223484972),(300,8458074326607941725931503108923398),(303,37783101245989972903010321),(304,104465886920854),(305,2535581007851886648683955633995831),(308,2892057),(309,3210102794234831904775),(310,4575080795294830805029),(311,16980386007),(312,126035017979635242799349786),(314,7969714099905612619909),(323,1445708812538994720),(324,106115691085876),(325,17181450385),(326,37783101264014818383667225),(327,12685107252),(328,140752589643984),(329,16980091054),(330,37783433282871452972195881),(331,12953559092),(332,1139516821348810804),(333,12953559214),(334,1860053720004730927),(336,12282339380),(337,140750441906321),(338,16980090932),(339,224851335888900),(349,279807093712985176152027070481),(350,18777272484797311280757845317650685960),(351,106115691372716),(354,12819292332),(357,10330559522983360274449),(360,1441187618577842208),(373,972895729965277320),(377,812187197062818172396621594630),(378,999917878962151559),(379,139104395886644),(380,9335137996365679403184),(381,1391626030229389320),(384,7969952822022145908869),(385,1842001386330562566),(387,224306412503116),(388,67707742028225169425875086),(389,103364026220596),(390,53332153114679),(393,17181769782),(395,1711436586065436741),(397,4612190457323472724009),(398,8892375591354717569198),(399,9445746396066469290144),(400,16980517084),(401,16980517076),(402,436896997912608790),(403,9076770979996205498505),(404,122060220833942),(407,14906410425564845744160),(408,940899719710406998948449845269),(409,14094897806459651350560),(412,8117549295912521187534),(413,309503447969474753250602401796),(414,762659318920820336917485920260),(415,31435650401716857225871368),(416,118761551667348),(417,1139545959950721177),(419,66801010715975157009186952),(420,9076770979996205965462),(421,132505446916249),(431,3925312289969654181037755935318889187420348434),(433,1585320401457127441),(435,1860047125753815062),(436,72846562295392469364818062),(437,1387141674538803220),(440,123709689569425),(443,131956429430928),(444,279807698175894996663237214240),(449,1540284404982276118),(450,4611978782643293782038),(452,120411020501140),(453,14295687315),(454,609131789255712080813857357972),(458,12544348973408069525572),(462,8560266648430977515572),(463,120960709206212),(464,15101239449),(466,279793189258058012312113192982),(471,508963938336628744),(472,1540282755446136851),(473,9445602257235134111805),(476,118211795796063),(477,999917878962077846),(478,2398346975800010735636),(480,3121521),(482,139102651064473),(487,4612122918174616682528),(491,71946230002444430340019658803351011332),(492,841828244438998068338845384724),(494,139104731668649),(495,1481734860644581396),(496,132504104698016),(505,4021822604766240997454),(506,1387141674135879699),(508,3505273233906270879750),(509,123622995615113317506555912),(510,139103053717710),(511,1261061223655587857),(513,77380144799408472895103136),(516,1153054010859307213),(518,14124223971161167232287898738071060484),(519,4612100396326712680468),(530,25995041419526863155535878),(531,70427898945374173921443892),(533,104465886789684),(536,14698602649),(538,9445818456959444811921),(548,18135842811238431282331656),(551,4612122919274396745760),(553,29319919527894322736472084),(554,139102718009527),(556,3186787),(557,16107503721),(558,16106987561),(559,11806353092076122742801),(560,16980287540),(563,1044942876696543284),(564,1153060609606770876),(569,1153060609002799278),(574,4612181450124217982998),(575,34156213124710335550832665),(576,118759537975444),(580,27204041017110589860069415),(581,14295408774),(583,215427259534895281804759212052),(586,1112516665537757236),(590,15237515059725240287236),(596,9298240000219915223193),(598,170982246170686),(599,61147003104704681136526135748672733228),(601,13577312602188096856112),(602,1013428677710069812),(605,26296424243129542303227924),(609,10330424401798520537095),(610,1000275199001013014157976666134),(614,135800693096500),(616,1080943082923106385),(621,9224480046622218576019),(629,15827698258649697951764),(630,4612122919274396909628),(631,4169256924874264649748),(635,2023478),(636,1878034033922203674),(638,119861063303365),(645,423386195876323335),(646,6003850750531077164536586167173124),(647,1153060609002741953),(648,122113314206227216806109216),(651,115465033783040500491018265),(652,1711436583985127484),(653,139104395886780),(654,125732454690528032258007081),(656,1720437186572705854),(658,911192177392280687878827540517),(660,1842040971433844782),(662,279803768539670353421751623705),(668,213856219611140),(669,139101174472756),(671,218254735982601),(672,3579060199205053571094),(673,213858904293420),(674,222652312633348),(675,1107986123714625588),(676,106115154460822),(677,15385147558008749203476),(678,4612100396326377136148),(679,1787959290313760772),(680,14906410399175761272864),(681,4612122915425703477313),(682,257509664014224383754369138696),(684,124826092160020613624643610),(685,77681785922458677255782542),(686,232759023736076107084845989908),(687,2629943),(688,3252503),(689,945856537129287827),(692,3449113),(694,3514649),(695,3547417),(696,3219739),(697,100615582785669),(698,3350811),(700,8892339564757392293904),(701,3252517),(702,1819489987679658030),(703,135802303709236),(704,2140065532221906542598),(705,1787975784867209222),(706,1842001937495810054),(709,3481897),(710,140751784042649),(711,3547433),(713,220458121805900),(714,217707194990636),(715,222105241501740),(716,224854020571180),(719,3579082717203525869585),(720,3210116308882340356121),(721,1153056760712143061),(723,3547445),(724,2548009),(726,9445818456959310561487),(729,3547447),(730,222657145061452),(731,3252323),(732,563009331411771440),(733,2361467000100808409132),(735,34155733495845924578508832),(741,3547457),(742,1540282755445891091),(744,3252549),(748,257506036793989630105254789128),(749,3481929),(750,127557778727065),(752,3342435),(753,1531274456545263635),(754,217709342736460),(755,139104395919575),(756,1945622115810689074),(757,762589200042650530362150666244),(758,762589200042650530363560067078),(760,1013431976714764481),(761,126039076547078578135113781),(763,980482666847499009245974085664),(765,4612122915425703477301),(767,14020088513050473570349),(768,972878135564640392),(769,3514711),(771,15384998935372755279892),(772,10330559516384881221654),(773,17531453724441157293981700),(774,28412966877232324765974536),(775,15385147558008749203492),(776,4612109404625277739030),(781,3514721),(782,9445845478556806324384),(784,1013428677710028948),(785,13577312605487772336169),(786,1153027619761160337),(788,63774416076410936831377428),(789,132504104657049),(790,4132570621552836050990),(791,8782592869083066629900508305031193),(792,15680241429891131244592),(793,4132570614954423861292),(796,15827698275141298602004),(797,3481969),(798,34155733486817281222803473),(799,10330320810210863775751),(801,972895727750684808),(802,96718677764131257546350633),(804,13023815693936053395461),(805,37782437136186119910039598),(806,1000275199001013014158245199894),(807,860288146155643045),(808,16980336855),(810,8302016736649616703694),(811,1720437186371264559),(812,16175079639),(816,1153045212618539182),(817,14429610036),(819,37782510954681564624494617),(828,11806208974137992618001),(830,16510755009),(836,846779399948766840035026845700),(837,14021056788619625930829),(838,135256105222337),(840,15385134050510213914643),(841,12617670708),(842,12987070839973862948949),(843,10330469437794794242065),(845,123709488152729),(863,114860939934234693262360653),(864,4612194960923100094484),(865,12685000756),(866,210015110283326),(867,1540282755446382614),(868,67405399406414429015375892),(869,210013029818430),(870,1824004580007124998),(871,11363577188362450542617),(872,3383639),(873,10330559516385485201430),(874,3383607),(875,118211795853508),(876,1265545583842967574),(877,3416445),(878,4612194978516762591264),(879,37783433354953239219109968),(880,37783433354953239219109920),(881,1013416031782436916),(882,119860458823823),(883,1153060609606951132),(884,9445602263833949544608),(885,4612109404625479065625),(886,1153045214162190541),(888,16174817463),(889,1396149973036736534),(890,1531274456680013844),(891,3383679),(892,4169256927621164466193),(893,27808503967441504128147476),(894,1153060609405583580),(895,1013428673683046536),(896,12953575596),(897,139102650900633),(898,120960709206213),(899,1004422578101199045),(900,29319919527918515348176916),(901,436899197338763296),(902,4058720597062372016160),(903,11363757335096324431892),(904,9076667379610174193814),(905,3416405),(906,972895731307413637),(907,2892097),(908,16175079640),(909,122609976647877),(910,37782141979267693317365785),(912,12987016787981905879119),(914,3137857),(915,959354691829022868),(916,12101532530699741110277),(917,11363577185613537116185),(918,16175079577),(919,1153060609002799292),(920,3320765255823988736044),(921,15101255873),(922,17181638839),(923,139099228020788),(924,1837521980522930254),(925,1139529467276443801),(926,1261038133911388167),(927,3416373),(928,309519166071345247860969291820),(929,139104395886653),(930,29319845709414273399390228),(931,37783433305411993446514748),(932,118210453495986),(933,3514709),(934,16174997697),(935,17181843649),(936,116010759012502),(937,1396149973036507155),(938,972895729965277332),(939,4612122915424159850521),(940,124807187562548),(941,1391681012522254396),(942,1445688469291941908),(943,3121463),(944,1819489987813892140),(945,127558517137613),(946,1396151622304153638),(947,4612100385331395133472),(948,118207634522244),(949,8302034751048126169233),(950,126035128867268016761905172),(951,4612077878329515450423),(952,3449161),(953,2892105),(954,34155991763780351859884040),(955,3579060199205053571097),(956,240180014953544966570481205268),(957,124805576818740),(958,10000318516),(959,76171182117836391183908996),(960,37783433377471237355864141),(961,792315780876143723259682529312),(962,37783433305410893599178784),(963,1387141674270367780),(964,166076572593616189242460865784521098100777),(965,123709353894071),(966,9076843042538314694808),(967,106115154362503),(969,11946467380),(970,117109934825524),(971,11363464594522804396052),(972,16980295892),(973,8322211925),(975,208915598639164),(977,37783433354950489835978772),(980,4612100385331260874784),(981,19647332235247982129446932),(983,37783433305411993916112928),(984,14020088513050473668653),(986,12953575613),(988,17181450416),(989,12987016787982039646225),(990,574472488588427835350440443989),(993,4612100396326712680473),(995,4132561614353581309996),(998,12101573072442370629657),(1011,1265547233580154912),(1012,29319845686869884097691656),(1019,869299194305052817),(1020,2629913),(1022,19647332181193240051105812),(1025,1261037034869563397),(1029,1261030437799796758),(1031,15571017941),(1033,120960776315013),(1035,10330559500991047294984),(1036,135255501217945),(1038,132505581052057),(1042,135255501316249),(1043,68010194893611054185111712),(1046,34153925476212827893211156),(1047,10920981424784978264089),(1051,140753998979285),(1053,1535784652907249672),(1056,15571026103),(1057,1153027619761291424),(1060,972865490711134341),(1064,7969961814378463568020),(1068,124257968619629),(1070,14363033683),(1072,12101951378660031537177),(1073,12101573076290526912520),(1079,4058707070319363227680),(1081,1080943079768596521),(1082,131951059410985),(1083,3320796782121629925382),(1086,111225344855152482161532969),(1089,210015110414398),(1093,12987070831176964505632),(1094,1711436584052031547),(1097,210013029621815),(1099,972895723387936791),(1100,31435650401719606072344584),(1101,31435650401713008196976648),(1102,19647332235236435579551764),(1107,222657614962764),(1108,217709812637772),(1109,120960709206164),(1110,14967038156),(1113,210015110414430),(1114,8892267488468502978700),(1118,1585329197751713884),(1119,1585320401456799761),(1125,1540298698834763798),(1132,279807698175895011507852148768),(1133,972865490711117959),(1138,100615448576132),(1139,12282159236),(1141,9076770979996407218326),(1144,1720437186371412047),(1145,1842020078028251140),(1146,846779399948766841137961050116),(1147,869299194305134737),(1150,1387141674270367764),(1158,1950091627557437460),(1162,15385147574503101579341),(1163,36875853429412795251048468),(1168,1720443783441031223),(1169,127558449897625),(1172,122060220833927),(1173,15571017881),(1174,15571026135),(1176,1139543212446990500),(1180,1396151622304153622),(1182,11437373174605322559513),(1184,1135039063399170237),(1186,9445777924012505727128),(1187,8892253978219376681096),(1189,1108005919353659542),(1192,972894630453649558),(1193,762645420148287538240942415892),(1196,1837528577726980174),(1197,3320765255824324354092),(1198,1153056760108163285),(1201,15385147560759206117436),(1206,15385147558008279416877),(1212,16510550185),(1213,14429790361),(1219,123708011520153),(1220,135256105353409),(1222,309511307094160943655860510740),(1225,9445746396616225054880),(1229,237502900961340),(1230,116561924366501),(1231,13577312602188096593959),(1232,2398346975800010866710),(1233,999917878961578119),(1236,1842018978516606982),(1237,1139543212446908631),(1244,210469454010749894714980565017),(1248,34156213156237184156024880),(1250,16980353230),(1251,122113313990051685577596960),(1255,1783478785128718412),(1257,1720442135448633391),(1267,1842007985816510510),(1268,4612122914324849532953),(1270,10920940892388331913241),(1276,1585320401323090000),(1277,1585329197751697495),(1278,869299193499730080),(1279,7969714099905612619911),(1280,4132561606655657492524),(1282,11806425149670295044137),(1283,11806479219254303899693),(1284,222105711403052),(1285,15385147574503235821645),(1289,1531274456545263621),(1298,10920940892388331790341),(1299,11363487112520941248532),(1306,445905846972022855),(1307,1783487578738401321),(1309,1783494178157273166),(1316,972865490711117847),(1318,1153027619761234073),(1319,6715299436706505596949),(1330,1000371018179327175831755169845),(1332,84122639843460),(1333,1315084628981489668),(1339,11474266673745844420628),(1343,4169256928720676110353),(1349,27204041026120535947534340),(1355,83568588398613),(1360,37782363340203724858834988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f619084050645 0x60e04a80470891 0x1a3a0b8c1710d1d 0x5dc12841ad835a) (w 0x135c12640b18162 0x71e1b084d08383 0x28e35a83cb0145 0x1e6a17ec15f13fd)) (q (w 0xf4421342ff872a 0x2d426c857f1032 0xc164bc868e816b 0x36c039855b11b5) (w 0x5d414480070372 0x8d437482370162 0x1ce0a48251049a 0x236c0868019000d))) (q (q (w 0xa24184877e8633 0x1c06d81050062 0x2d418c84e30162 0x8dc37480730a4e) (w 0xea40a4824d046a 0xf8412881c10146 0x1a3a018c2970292 0x2b4018405980b2)) (q (w 0xf4c39a869c8063 0x90428640738d6e 0xbc4049809b0b1e 0x73c027861f0e8e) (w 0x13c44fd841d0bf6 0x1894347845b0cea 0x12941f68031149a 0x1a7a051c69d06c2)))) (q (q (q (w 0x18ac35d40b18e9e 0x55403980a30162 0x184c368808a80e7 0x26c2fd836113f2) (w 0x3c420e81cf0126 0x1aec01883ed06fa 0x1ada045c0730a62 0x1ce039808b0a66)) (q (w 0x261c35b408b821e 0x22c35b40a38116 0x69429288628117 0x9642c485d70c6e) (w 0x19d41b2804f030a 0x7cc27484c90d76 0x13c43dc828b0e9e 0x248c236853307a6))) (q (q (w 0x8a41be826b0116 0x28c347803100e6 0x212417e80068063 0x13e0af83cb000a) (w 0x1ad426e83cb0d19 0x36400240738062 0x1b244d140058796 0x18c193808d038e)) (q (w 0xbac3aa804f1092 0x1ae41f6814901be 0x13741e5897b0e66 0x13e03980310d6a) (w 0x1d54193808d0c51 0x13741e580df05d6 0xd841f680310d6a 0x268c031404f809e))))) (q (q (q (q (w 0xf2c0a482eb1092 0x10544bd805b01be 0xc435a83cb009e 0x13c39986b6809f) (w 0x1af2018c0310d6a 0xc43cd86b50e06 0x132c1e8873a8063 0xc435886bd0686)) (q (w 0xc601886b0809f 0x1cfc36d833111f9 0x135442c86de80b7 0x2cc00d830107c6) (w 0x1ad40038319083a 0x13c27880df01aa 0x236c086895106c2 0xc41e88155015e))) (q (q (w 0x14cc30e8836809f 0xf4402786b702c2 0xd2c35d404f8062 0x1a3a018c04f0062) (w 0x7ec2cc404f88ea 0x279c16782d3055a 0x44041406383ea 0x1ce25686f28023)) (q (w 0x20e33781390ce5 0x22e09a813b0d01 0x143a051c1f9095d 0xf7434740b18a56) (w 0x2d621982f48167 0x1e6a041c08b0105 0x574371408b8aa6 0x36e0a9827481b3)))) (q (q (q (w 0x14a082c0e70ac5 0x282c3cd4053829e 0x5260ac8624821f 0xd1a0a7c28d0f35) (w 0x106c19f415580ca 0x57e3b7879a82b3 0x7620b0c2810ed9 0x53410841c189e2)) (q (w 0x73e0a98106838f 0x4ba0ebc1dd03ad 0x4e43bc412f829a 0x3e04b800e829b) (w 0x87a0ecc2290c99 0x11dc34741dd8402 0x7e610b868e83eb 0x1a3a0fdc2190d1d))) (q (q (w 0x5b434742018436 0x5ae0b5868e82db 0x1a3a105c20b0d1d 0x88c34742118442) (w 0x83e107868e842f 0x1a3a106c20d0d1d 0x17c347406180c2 0x17602e868e80bf)) (q (w 0x1a3a02bc0570d1d 0x6243474187830e 0x5be0b7868e8313 0x1a3a0b9c1730d1d) (w 0x69c347418b8316 0x6ae0d5868e834f 0x5e20c7c193031d 0xa043d441798326)))))) (q (q (q (q (q (w 0xb540c3829a8327 0x86607782c104c2 0x25407d800d048d 0x86e0c58006801b) (w 0x137c040826109b6 0x1b342f185448103 0xabc3f383fa843f 0x13ec14f84688443)) (q (w 0x96601886a88447 0x83c0dc42758d06 0x1d74288428d8402 0x2ee1e380ba8537) (w 0x5e00c801704a9 0x29a200cc20d00f5 0x1ee428884901c2 0x386047822d048d))) (q (q (w 0x762106c04f1255 0x11ec2f285b50196 0xa04283850909e6 0xb4e17683b884ab) (w 0xbae45682e70dad 0x6aa17ac04f1081 0x6ae13082670c9e 0x139a17ec1870371)) (q (w 0xc2629b8301809e 0x1d615880750f35 0xc8638780110f0d 0x922191c27d06d5) (w 0x59c2aa424985f6 0x5ac0d64047808e 0xd60c480350372 0x118c49882f91339)))) (q (q (q (w 0x1b9c13984cf051a 0x5ae0fa84830e5e 0x69a010c02102f1 0x100c1874035806a) (w 0xc7c217830e82f3 0x16402f80068313 0x6ac0b6821a80b3 0x106020830680bf)) (q (w 0x2a014c3930051 0x1802005c0930726 0x29435e416d80c2 0x13d411782708357) (w 0x166c2b881b50222 0x11ec28441118412 0x6d651d85190bca 0x1982104c2110fed))) (q (q (w 0x86e0ae82db0416 0x42408680d500b1 0x9c611a824a81ab 0x50403381fb00fd) (w 0x20bc060833a80ff 0x153c51b41fb8da6 0x7a0fdc6d303f6 0x1df4185401f8eb2)) (q (w 0x284a16dc29704e7 0x105c27642f9944a 0x267c2c0848904fa 0x14e217dc2f106c2) (w 0x173c2a184590072 0x6840fb816705ca 0x7f402882fb105e 0x17b201cc2f106c2))))) (q (q (q (q (w 0x67a000c001144a 0x9f444641a18452 0x656140819485cb 0xbee02b805d000d) (w 0x382185c32d061d 0x22a42bd853f14d6 0x1b9403e40e1801e 0xc3a03ec141128e)) (q (w 0x85c4a3807d06da 0x82c077871080fb 0xb144a9420b83f2 0xc1a18fc1bb04fe) (w 0x10641ac843d00c6 0x67e0cf8a0080c7 0xc9e24d81f70c45 0x916122826d048d))) (q (q (w 0xbf20efc22b03bd 0x99413081bb0472 0x107c24c847e848f 0x1cfc18f873084db) (w 0xcbc1bc85c30936 0x1ff217ec5b50082 0x9b402082fd017e 0x3da18fc13903be)) (q (w 0x282439888a70932 0x6e428981bb08f2 0x134c11c81870526 0xab4154826504c2) (w 0x1e0c22140f78566 0x15b42b785c90c3e 0xc7c07b80bf0c12 0x138409c809906c2)))) (q (q (q (w 0xcc620f85be863f 0x1dc400581df05f9 0x1ce42da832f0b8a 0xd841f583e50662) (w 0x18ec0ff80a28017 0x148424c86691382 0x126c4f340a386c2 0x1ce402089c103c6)) (q (w 0x10ec1f583e50146 0x19d41e5816c83c7 0x4cc09d816d8d06 0x3bc270800b03ff) (w 0x2c0ff80f68017 0x13841f583e507c6 0xf8c18f80ef06c2 0xc2a005c3eb07ca))) (q (q (w 0x6ec28987310926 0x8e40c381b90526 0xacc132826109a6 0x1aea07bc2a9055a) (w 0xd5c020400b8016 0x171a0ffc70d10de 0x10e43c180410c62 0xac0ff42ad883e)) (q (w 0x3da015c1df0386 0x190a07bc0ef0ca2 0x18609f80610796 0x1dc4014c61b0051) (w 0x170c2e285c90e26 0x126c1bc41c38136 0x1a720ffc0410e62 0x9b40ef81ff09de))))))) (q (q (q (q (q (q (w 0xac434e426d8272 0x19ea136c09904da 0x13bc0ff42b3841a 0x16d419781c303be) (w 0xd841f583e50662 0x9e4486866c8387 0x10ec11481e31126 0x1c4c2ed802883c7)) (q (w 0x26c2d585af0b62 0xacc0e181e30006 0xea41f283eb04da 0xa415882b28053) (w 0xfac1f284ff04da 0x3a005c6bb0016 0x170c2a7873f0e26 0x1cc4093814d0442))) (q (q (w 0x1ce42da85e50082 0x2640ef83eb07ca 0x8a409c89b904fe 0x16d44f3829a801f) (w 0x77c156802a8053 0xaa093c3eb07ca 0xfac1f2800f083e 0x53615881390132)) (q (w 0xac093841f04ad 0xfac1f284ef03be 0x50403e41278562 0xb3c2af800280fb) (w 0x137405940038562 0x34c2b4863e8387 0xb3c44e822d0b8a 0x70c00540d38f56)))) (q (q (q (w 0xe00183bc8017 0xfac1f280290e71 0x1d8c18740298452 0x12f425c84cf093e) (w 0x120c373865103bf 0x11b42918473041e 0x534106868283ff 0x88634e86bb029b)) (q (w 0x1c4c2b480e101fd 0x34c2e185c50e7e 0x17dc01585610f06 0x2641b083eb07ca) (w 0xf941f1868301ee 0x1aec1d4825307d6 0x137423682210bba 0xae1f1800b03fe))) (q (q (w 0x18634280610ced 0x1840a6816d0d39 0xac099813b0272 0x1ac41f1800b03fe) (w 0x22432887068017 0x2e1f1800b073e 0xe7a015c705073d 0xf8c01540618e36)) (q (w 0x386164830881a7 0x3de15482471411 0x4ee1f1802b0d61 0x8e4132414d87da) (w 0x1af20b6c2c50372 0x1a0a005c00b029a 0x6bc3b040af815e 0x4e42da8029001e))))) (q (q (q (q (w 0x3e04c83eb07ca 0x19d40a980df020d 0x1a0c0ee83cb000a 0x117404680990726) (w 0x1ce400785848053 0x3d419a81d7005e 0x80c09c8101105a 0xf2c03d400f86c2)) (q (w 0x49c15881e2805f 0x4fc06f802f0d3a 0x1ac4014800f0d06 0x2c1f1845d0056) (w 0x118a007c6bb029a 0x1b9c26789310042 0x11cc0db84710906 0x3c014c5230043))) (q (q (w 0x53400583e30d7a 0x3e072802e8017 0x29435b402b827e 0x13c496402f8016) (w 0x1a5c3fc867880f7 0x22d425184b6814b 0x5041b98069090a 0x2e00586b681eb)) (q (w 0x3bc1dd88270079 0x19c201ec42d078e 0x40633d8a4f014a 0x21cc0808a9703d9) (w 0xa0401e803b06e2 0x51421683c708a2 0xbc35e83e30cb2 0x52a080c00b0276)))) (q (q (q (w 0x55c1e3869b104e 0x40600583e30202 0xec187836f0dd9 0xee1e380bb0a5e) (w 0x1aec34e80990d81 0xec0a2803d0d06 0x38c05580068077 0x1402c810b021a)) (q (w 0xf1c080803b02ae 0x4ec01786bd0016 0x9bc35e400b87c6 0xee1f18060805f) (w 0x2c01d868d0d45 0xfb4356403b89ba 0xec346803d8d4e 0xee26e800b0bce))) (q (q (w 0x13741f180290165 0xf601e86a280c3 0x1af2055c3c30d61 0x18435b80ab07da) (w 0x120c0ef403b8076 0x19f401e40bb8dce 0xf8c01d808900c2 0x98201dc4dd0016)) (q (w 0x19d201ec16d030e 0xb0c23c81cb0576 0xa7c0ce81430a2a 0x149c272846d07c6) (w 0x18604c86bb09ba 0x10cc09883b7069d 0xc3c0f381e906ee 0xb0c24682d90396)))))) (q (q (q (q (q (w 0x88c0ce81430a2a 0x18429383e3053e 0xec06986a90d62 0x149c26e83010016) (w 0x1adc341800b0d52 0x1af41f686b08077 0x6b402b819080c3 0x9dc0b18209034e)) (q (w 0x15e10886cf0e56 0x1ada044c2850f2d 0xee01d80d300c2 0x494032805d038d) (w 0x50c10c40d38286 0x4062bd833c81c7 0x1cc2083c2e30e51 0x159c0b2873f0646))) (q (q (w 0x14404c86d30bb2 0x49624d8740821b 0x59c28083f5054d 0x6942588aa102fe) (w 0x18ec0448323105e 0x159c2b5873f0b16 0xc1c23780510132 0x1d3a044c3f107d2)) (q (w 0x7e415f41278a6a 0xf1c03d41319086 0x14cc1e381508277 0xec216803b07c6) (w 0x2c12c800b0d52 0x1bdc12286ca8017 0x187c309829d0b4e 0x8a4384843f097e)))) (q (q (q (w 0x138410580e28077 0x222c32480c481c7 0x5063ad88fc818b 0x52e13e82850b29) (w 0x1b4c3e68897087d 0xd842b385d70c2a 0xd4c2e58062829b 0x1e7c3c287af0cbe)) (q (w 0x4020a8c28109e2 0xa741cd814b05c6 0x159c2b2873f0e26 0x40627880990282) (w 0x41e17183df020d 0x165c1cd82e3043d 0x16742d2829d0e96 0xe04206414b8132))) (q (q (w 0x1c4c14e8169072e 0x2642b385650e7e 0x16a40fd41638452 0x52c3958169037a) (w 0x58c369873d0182 0x1534142827d0452 0xce20b1c4f10132 0xe1c1a4894b07fa)) (q (w 0x27c079832682cb 0x3ce38082d6813f 0x42c08480a100b1 0xe341c781ce80b3) (w 0x1cc445380a28143 0x9e42be837f05c2 0x289c30383970736 0x28e389873f08de))))) (q (q (q (q (w 0x42e26e85270601 0x1ee40a181f901e5 0x42e08586a881e7 0xe5c013878311e1) (w 0x15bc38986f70d06 0x187c30a86130b96 0xd843a2844505c2 0x1a0c013c0990272)) (q (w 0x2ae00580ab0d76 0x42c05583c70d6d 0x314071869c8157 0xa140a540c586c2) (w 0x50439e805704fa 0x19d4071869d0202 0x13c402780c5026e 0x1a0c04c86a90d7a))) (q (q (w 0x2c35d83c30d62 0x2ac1e384dd01c2 0xa2a02bc3c70d6e 0x9c35486750a4e) (w 0xf0c35880990c7a 0x1d2411c88f68157 0x153434e82770582 0x1aa435e867502c6)) (q (w 0x18f405580c58132 0xf0c3588099004e 0x1fe403140278d06 0x9e01386ba80c7) (w 0x1ada055c83b0735 0x2c02b83c7004e 0x10fa02bc07b004f 0x176c30f87cd05a6)))) (q (q (q (w 0x1ee1b0856b0ade 0x1a070c4dd02c9 0xff438d80e9016a 0x23438a83a31156) (w 0x1ec07080bf01f6 0x3861c3805109ba 0x51c2a786d90985 0x1c4c17085e5048a)) (q (w 0x2ac20f84190e7e 0x8a401d814d020e 0x4e434e86b1013e 0xee1b080510fd2) (w 0x4e401d84550d51 0xd8427f80510fd2 0x117407086b10132 0x1dcc21f403b8d76))) (q (q (w 0xca417684150f9a 0x2ae1b084dd11d6 0x226420a89290ed1 0x23438a83a305be) (w 0x1ec05580bf01f6 0x11741c3836100a2 0x1fa409c80c480f7 0x14435880990c7a)) (q (w 0x1aec03d83610076 0x9c00580570d06 0x574098821a8077 0x1aa43e186b080f7) (w 0x1c24587148157 0x1374175892901d2 0x1ada070c027018b 0x1a72071c03b04de)))))))) (q (q (q (q (q (q (q (w 0x14cc39a86b102c6 0x38c35e86bb0156 0xec013800b0d6e 0x9e34180e100ae) (w 0x16c2e1403b841a 0x1af4322828109e2 0xe1c1e582b1078a 0x16340b2853680af)) (q (w 0x137402b869d01ca 0xc612c80310796 0xc4413c80f90a39 0xc3c0f684ef0146) (w 0x284003808d016a 0x19d406f843101b6 0xac40e681d5027e 0x13741d486b1013e))) (q (q (w 0xd8407880050796 0xc412c845d0406 0xc4015869c8063 0x55c007402b8d6e) (w 0xa040ca899a801f 0xec12c81ab0562 0x1a72018c00b004e 0xec0158031001e)) (q (w 0x3e35d800b004e 0x6b4235831d01a1 0x6dc100848702de 0xae3a6800e804f) (w 0x1aa2018c471101d 0x1d0c35e402b8056 0x4e435881930006 0xb14077803c8077)))) (q (q (q (w 0x13743508027804e 0x229c07b403d88e2 0x1e143d780ef06b2 0xa043b3869909e2) (w 0xec0e1803d13d2 0x4e401884dd0752 0xf63e186bc8077 0xc401d86af0166)) (q (w 0x271201dc65909ba 0x2ec04184bd06da 0x9dc1498003041e 0x1944291851b0906) (w 0x11c41d481cd0d0e 0xe33f86590d02 0xc400180270cf5 0xe23884dd0076))) (q (q (w 0x3fa013c1510d79 0x14409c845300c6 0x1ac404c87e906a6 0xc400180510272) (w 0xb2c2bc84b68077 0x181c1878567093e 0x9dc14984130802 0x148c28d84830052)) (q (w 0xf432c86af08e2 0xc401d86af047a 0x2c34180030cb2 0x1af2001c02b001e) (w 0x1af2005c6b113d2 0x26ac014c69d0636 0x8341e584a508e2 0x3c001881d04b2))))) (q (q (q (q (w 0x3cc3da821a8007 0xae08d812e801f 0x1b4c086849b0111 0xc61f483f108de) (w 0x23cc43b825f008d 0x81401880c70186 0xebc1f483070132 0xee1f8805108de)) (q (w 0x10741f383ef0f11 0xc8c15c403d89e2 0x1b1447a809511fa 0x15e2c985bd03c2) (w 0x32415b817d0749 0x7842dd405b83ee 0x18e21086f70d8a 0x15b4301800d0d11))) (q (q (w 0x362d585b10e7e 0x163c07d824113d9 0xcaa044c0510ade 0x1572035c06b0922) (w 0x142c19283070606 0xffc13488be813f 0x28e0a189fc8143 0x1b6c04781130221)) (q (w 0x16ac25d81db0e7e 0x24f415889a108fa 0x13c414082290192 0x7140e08598811f) (w 0x1bdc2e4832312b2 0x15b439f854b02c2 0x3ec12485670aca 0xfcc28240b38502)))) (q (q (q (w 0x141a05ac4f10f3e 0x184c36d86d11196 0x7f205dc8bd0c2a 0x90a063c5ff0782) (w 0xbbc1d781850336 0xfbc063895b0932 0x13c430880bb09da 0x3462378361083a)) (q (w 0x184c28286bf033d 0xa5206dc6530b3a 0xcdc316863307de 0x1b441b38383076a) (w 0x184415b82b501b6 0x6d206dc22909e2 0x1d2c30a865d0e42 0x3861f682ff12c6))) (q (q (w 0x8540b3860f0bad 0xeb44e785d10196 0xf6280803c8197 0x38e1b1871708bd) (w 0x952072c2c70251 0x1b6c4b682af0002 0x18dc2c785a7032a 0x8a414082030c82)) (q (w 0x16d406581d88003 0x443e81fd08f6 0xd8420b841b0876 0x6140846f0406) (w 0x1d841d880130a89 0x1b440cc81a10e1e 0x18d42d985a7032a 0x4e11482030c82)))))) (q (q (q (q (q (w 0x1b5439f832104b5 0x18142e085c3019a 0x8a414081950c8a 0x1e1c00884c48197) (w 0x1cfc0cc81a10e1e 0x271c2e085c30daa 0x45a008c2810452 0x16dc48b40cd80da)) (q (w 0x14642da40e9844e 0x17d43348a650d16 0x3be14085c70cb6 0x3ce16687251105) (w 0x3e613a80c90d39 0x60a07fc4df0601 0x13ac2d2410182ce 0x50c0e9410b91fa))) (q (q (w 0x1af414f84110a4e 0x1e64359410d8d52 0x1ad43cd810d0223 0x200c2a2410d8006) (w 0x15bc368832f0b9a 0x110c30f86130b96 0xd8409c841d0a16 0xf4409f80d48227)) (q (w 0xc08986b481ab 0x45e35b810d0227 0x46e2a084810d39 0x46c05f813f0e4d) (w 0x1adc34180af07a2 0x43400181170d6a 0x1ad43cd8110821b 0xbd208bc0030223)))) (q (q (q (w 0x43408b411b87aa 0x1ad2086c1ab0d76 0x5c01141178006 0x5e05c817305d2) (w 0xd141a6802b0031 0x9740bd81f10942 0x13b405d83ef001a 0x824051827700de)) (q (w 0xaa433a81430422 0x8a406487570142 0x1e3a006c361083a 0x8e1c580070316) (w 0x16ec47a83e705c9 0x17fc18b81e10d8a 0x184c36d86d10dee 0x1eec0ac889b0c2a))) (q (q (w 0x10742788137009a 0xbec0aa402b86c2 0x1b82026c21101a6 0x5c45983e3094e) (w 0xac309846d0dee 0x13433a81370f76 0x1a741c580230012 0x1adc354841d001a)) (q (w 0x434278811709fe 0x3635d86b70226 0x5e07c80d10d39 0x59c2b38691054d) (w 0x8e181824901f6 0xeac2a48227122d 0x28d41818023017e 0x8e1788051060e))))) (q (q (q (q (w 0x169c36886f700ad 0x8c3e685df0baa 0x1e0435484ed002e 0x1f3200bc36109e2) (w 0x1dc431d80870072 0x185c30c858f0b4e 0x226430f86150c26 0x5c13e803d13f6)) (q (w 0x13c41d780c70f02 0x117420e805106c2 0xaf40c64017821a 0x5c14081390a5a) (w 0x45c1c8810d00a2 0x3635d86b7001a 0x5e34180af01a9 0x34011c3d10d05))) (q (q (w 0xe600680168057 0xf612c800d0d05 0x436e85b50021 0xa0420b84810d3a) (w 0xaac13140018d06 0x1a7400980cb10fa 0x38c276867501ae 0xd04187832d0002)) (q (w 0x1a0c057838906c2 0x117401582810722 0xe401e810d0d6a 0x1aec00680030d6e) (w 0xf342f886a88003 0x3a006c001080e 0xc352800f8a66 0x3e00786a88023)))) (q (q (q (w 0x2015c5330435 0x1d7c05a400f801e 0x1bac2108423127a 0x45c1c88281086e) (w 0x3e086800f0002 0x3c1e682f50d39 0xe84341400f8002 0x3e000800f0073)) (q (w 0x2342f480890215 0x18842f0837b10ea 0x6242cc865506e2 0x1cc06382b50852) (w 0x8a422e84f100b6 0x45c064800d082a 0xd444c9800f021a 0x1aa4299815d08ae))) (q (q (w 0x3600083cd080e 0x80c08b80c91341 0x3c086800d0502 0x1aa43c5869c801b) (w 0xe9a01ec00d0002 0x1714046877110c2 0x1361b282070df2 0x1ac03c82c50065)) (q (w 0xdc418784fd00d2 0x19d40ad806d0256 0x1c0a280eb009a 0x29c203869d1026) (w 0x3422e8001079a 0x3c086803d0502 0x23a000c0010072 0x1bac1c28421026a))))))) (q (q (q (q (q (q (w 0x435d400d8192 0x1adc0a786b08003 0x9d4007c001022e 0x2e00586b68067) (w 0xb2404e85370625 0x427f86b1009e 0x1ad435b810d0066 0x7f41eb403d8006)) (q (w 0x273c34a80130c3e 0x9ac2c180e105c2 0x24c1b082810452 0x63c3a840138136) (w 0x1c11d8105058e 0x1a742b980dd00aa 0x167c04686750026 0x1ac442e8683081e))) (q (q (w 0xa0400084ff00c2 0xf408680030d6a 0x1aec019800f0d6e 0x4e00086b0801f) (w 0x1a72008c011001d 0xac03d82a90b42 0x4413a86a90a66 0xc1a008c00f0026)) (q (w 0x22423d88f300c6 0x41c2fc85ef04fa 0x31c37a854d0f46 0x13c41d783650076) (w 0x210c0a481f30cea 0x1440ae85330d3a 0x26422e86a9032e 0x3c086811706fa)))) (q (q (q (w 0x4613a80110026 0xae04c898d0d39 0x3dc0dd812501e5 0x14fc05980bf0206) (w 0x245c115822d0082 0x108c51d85b50b6e 0xfc404c837d0502 0xce27887c307d2)) (q (w 0x1242ff86570bd5 0x197433585a50086 0x26414086390c1a 0x794235403b89e2) (w 0x48c15481d10a3e 0x1fc17d8115025a 0x2fc081816f00ce 0x112c27880330076))) (q (q (w 0x137c17a8313088e 0x514027802b04a6 0x26414086f90cea 0x3c00987c307c6) (w 0xae08b810d0022 0x1a0c03a80dd0d39 0xf4c0ab80590067 0x45c01580130d06)) (q (w 0xc2009c00f0022 0xfc41f480471516 0x1ac40558099030a 0xa041648001022e) (w 0x1174008810d0406 0x3a4133402b8026 0x68c207817b1476 0x18042c5808d007e))))) (q (q (q (q (w 0x1a7427b80ef0902 0x55c0198075030a 0x1ac442e868307a6 0x80c00782810002) (w 0x13c4009845d0022 0xc01586b5021a 0x48403e40018d76 0x2007c05d00ca)) (q (w 0x3d418740118e32 0x4e21a80530852 0xae35482130001 0x6b4072805f02d9) (w 0x1ada018c2fb042e 0x180c2d9866d0a2e 0xac08b893d0b62 0x101437e40338d3a))) (q (q (w 0x102c0b5403b92ba 0x40fa84830076 0xec00686bc8077 0xcc0158001094a) (w 0x16b40bc403b822e 0x132c20381450232 0x1a641e6895d098e 0x40fa80330076)) (q (w 0x1c743cd403381fe 0xcc01581170d3a 0x3434e403381fe 0xcc29186bd094a) (w 0x3608b802b0002 0x401985230d79 0x134c00480808077 0x30c07b82650a8a)))) (q (q (q (w 0xfbc154809f017e 0xf3c333844f0a16 0xa0426f86b7083a 0x45c00080330a5e) (w 0x1e3401d802b001a 0x14bc0fa80f10006 0x3426f80010066 0x239c05c800e8013)) (q (w 0x20c08d838b0062 0x3426f813301e2 0x14bc004800303ea 0x2601580010066) (w 0x202c04a849d0ac9 0x129434e80f9047e 0x45c20e80090002 0x1e6405886a8801b))) (q (q (w 0x36c11283b2801f 0x3e433a85310eae 0x107425286a90d3a 0x3c35e81370266) (w 0x45c0018001001a 0x6240f5400d8012 0x1ac40a183cd0806 0x1aa434e852f032e)) (q (w 0x45c00680010d6e 0x1ddc34e400d8012 0x1adc09e8028801f 0x340078001094a) (w 0x1aa2006c1170012 0x3e00680010de2 0x429184110041 0x1542018c0090043)))))) (q (q (q (q (q (w 0x30c1838545050e 0xf9c080809f11e6 0x1af4013828107de 0x4e420e850b0062) (w 0x9e00781170012 0x9c35b852f0b45 0x3600684df0002 0x14bc00940278d62)) (q (w 0x400584710cea 0xf8c052802d001a 0x26400782810a9a 0x2408b80270f36) (w 0x2400b86b08013 0x3600486828017 0x1202007c0210015 0x12940078029015e))) (q (q (w 0x24015800b0002 0x2e358800d07a2 0xc007c30d0d69 0x33c36340138016) (w 0x17cc2fe841d0116 0x24c009800108e2 0x1e6c1f6840f0136 0xac00180090d6a)) (q (w 0xf4c00840018016 0x600086b7001a 0x42442489a314d1 0x37c1e4842d0dfe) (w 0x2633288828007 0x2e00084610d79 0x93a006c3710ed5 0x4600082370152)))) (q (q (q (w 0x312009c3150f8d 0x1dc26640178786 0x860008171060a 0x1dec173894108c9) (w 0x400584ff08ce 0x5c35a402780ee 0xa3c1078034802f 0x841ce80010d86)) (q (w 0x2f40b88011000e 0xe740138001009e 0x4027802102e2 0x54c52486108023) (w 0xac403b86830cea 0xa6000841d037e 0xae26580010969 0x1ada014c0290015))) (q (q (w 0x4400b80290072 0xe2400640238046 0x12c20a867500ee 0x1d5c06486b70dd6) (w 0x3600082b10016 0x1d5c00683cd0d6d 0x5c00582b10046 0x9d4006c69d0022)) (q (w 0x2840f786748023 0x343548531083a 0x400b80110192 0x84013839c8047) (w 0x40118171009e 0x93411a88f68043 0xaa433a8077052e 0x32420e87570352))))) (q (q (q (q (w 0x8435d86a90002 0x5c00580110046 0xac274400b801a 0x1aa435b83cd0a66) (w 0x2e34e800d0016 0x1dc1c588e50a8d 0x2c26f82330f2a 0x1064009400b8002)) (q (w 0x361998441088a 0x4612887590f79 0x197c336800d0a05 0x1ea4141862f0c3e) (w 0x42006c13909e2 0x1e6c35a40118002 0x5e00586b08027 0x11c449586b5061a))) (q (q (w 0x8635d86830d3a 0x8e000828f04e1 0x1c05b801b08cd 0x8c1468035035a) (w 0x6e00081710cc6 0x1af200fc01f04a1 0x9e000800b05ee 0xf52006c3ed0019)) (q (w 0x5c424a83050036 0x2c23880f1086e 0x3600b800d0002 0x262429884dd1289) (w 0x9c00686a88037 0x8407884710036 0x1aec34e800b086e 0x1c0401b83be801b)))) (q (q (q (w 0x23dc10e84d901da 0x944011824b0efa 0x33200dc001052e 0x1c0400382d501da) (w 0xa5c349817502ee 0x138c00d40218002 0x7a008c0210022 0xc6200dc0010016)) (q (w 0x439b80ad027e 0x6a002c0050796 0x6e0008171009e 0x1e6c35a80050d05) (w 0x12a2002c0170d7a 0x3c16484a5086e 0x5c00284ff001a 0x1c02002c2750d06))) (q (q (w 0x14ec14c82dd0392 0x1434e400f8a4e 0x1d4c290835e800b 0x1b5437b85690c36) (w 0x1c2c2e085c50b92 0x80c09c82b105a2 0x861528536803f 0x416484a5086e)) (q (w 0x4c26e801b0602 0x7c00586b101fa 0x34002800b0d62 0xa5c01040138d3a) (w 0x6c25284370002 0x13c0b884950602 0x7e00680010016 0x3e0008143001d))))))))) (q (q (q (q (q (w 0x19d4144808d0c79 0x8600082a305ae 0x4dc31e84250ee9 0xa5c008402380a2) (w 0x46000814309ba 0x4dc011849911b1 0x84008867510ea 0x3c35e806109e2)) (q (w 0xc3401286b50286 0x1aa414b82db06c2 0x129422e80170016 0x14006801f0002) (w 0x8ca002c69d0026 0x4215400d8002 0x4600086c2801f 0x1e4a009c0010541))) (q (q (w 0x424a40178002 0x8600080d8803f 0x2b2011c0010511 0x423340278002) (w 0xae00081708053 0xb6a016c00104e5 0x7c18040018002 0x55c00140318a5e)) (q (w 0xce00286b68007 0xd635d86830e5a 0x1af201bc6590065 0x2c0184039827a) (w 0xc601981f50056 0xc1c24b810f0011 0x1bec03889a906d2 0x102414883e3061e)))) (q (q (q (w 0x10542108375086a 0xbc402586eb0cea 0x474064815f05da 0xc429786b50d62) (w 0xe400582b109e2 0x2601a8033006e 0xcc00481270d51 0xca004c69d0d76)) (q (w 0x21449c40318276 0x8bc13d84f90aea 0xca01ac731060e 0x13043b2402f805e) (w 0x1b54158817d13a6 0xd5425940378dee 0xee06088168073 0xf6404b854f0461))) (q (q (w 0x1ec43458aa10b2a 0xbca01ec7130db6 0x14a400a81810ba6 0x281c0d2882f008a) (w 0x170c2c485d7140a 0x220c4908499007a 0x1b5437b80370ea6 0x11bc27882030562)) (q (w 0x2a8417c401580a2 0x20bc01c817d0c16 0x17bc31a8a070076 0x542e085650b0e) (w 0x14423782030562 0xd41ed8920802b 0x126436a86f70ab2 0x3cc23d85c10b86))))) (q (q (q (q (w 0x8bc13d85b9140a 0x1a0c00a81b10366 0xac41d480050006 0xbc278800b0d62) (w 0xcc01880090406 0xcc39986a88007 0x29dc3a940038006 0xa2002c0c90122)) (q (w 0x4400c801d023e 0x2c1588a7f0cea 0x1ad435480c90056 0x14cc226844b0d06) (w 0x7c1808305104a 0x2c015804f0036 0x4600180330012 0x24543d885190069))) (q (q (w 0x170c24d86d50db6 0x13c450280f30b82 0x44200ac2030562 0xb200cc00b0006) (w 0x4fc13b802711b6 0x57c34183d3002a 0xcc00186b506fa 0x2c00480110d62)) (q (w 0x41a00dc2750032 0x182c1f8835b012e 0xe94325827b0506 0x80c3758015000a) (w 0xebc064805b0562 0x123a00ac46f00a2 0x14308808d07f2 0x41548023004a)))) (q (q (w 0x217400a86a90042 0x6400d80c90d62 0x2400580110d6a 0x634e80030066) (w 0x3c00080130589 0x5c00340038002 0x3400180eb01ce 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h36 h44 h51 h58 h59 h64 h78 h79 h92 h100 h114 h115 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have u124 := (R (R (R Z4151 u51 51) u60 60) u115 115)
  have u63 := (R (R (R Z4153 u51 51) u115 115) u127 127)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1199,(R u78 Z2365 78),Z3721⟩,⟨Z406,Z1513,(R (R Z2778 u50 50) u53 53),Z3931⟩,⟨Z604,(R (R u36 Z1842 36) u44 44),Z3178,Z604⟩,⟨Z944,(R u57 Z2074 57),Z3501,Z944⟩⟩,⟨⟨(R u65 Z71 65),Z1225,(R u63 Z2394 63),Z3765⟩,⟨(R u78 Z486 78),(R u78 Z1543 78),(R (R (R Z2853 u115 115) u117 117) u127 127),Z4063⟩,⟨(R u78 Z719 78),(R u101 Z1934 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u78 Z719 78)⟩,⟨(R Z1013 u28 28),(R Z2166 u122 122),Z3566,(R Z1013 u28 28)⟩⟩,⟨⟨Z149,Z1305,(R (R Z2458 u44 44) u64 64),Z3832⟩,⟨Z515,(R u79 Z1585 79),(R u57 Z2925 57),Z515⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1985 101),Z3322,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1080 21),Z2221,Z3614,(R u21 Z1080 21)⟩⟩,⟨⟨Z184,(R Z1388 u92 92),(R u114 Z2586 114),Z3880⟩,⟨Z546,(R u36 Z1723 36),(R u121 Z3041 121),Z546⟩,⟨Z822,(R u36 Z2028 36),Z3425,Z822⟩,⟨(R u21 Z1144 21),Z2325,Z3661,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,Z1205,(R u78 Z2370 78),Z3742⟩,⟨(R u65 Z434 65),Z1527,Z2793,Z4017⟩,⟨(R Z614 u92 92),(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64),(R Z614 u92 92)⟩,⟨Z968,(R u121 Z2096 121),Z3509,Z968⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),(R u79 Z2412 79),Z3816⟩,⟨Z495,Z1553,Z2862,(R (R Z4072 u51 51) u115 115)⟩,⟨(R u79 Z771 79),(R u101 Z1941 101),Z3304,(R u79 Z771 79)⟩,⟨(R Z1039 u92 92),Z2170,Z3572,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1314 u28 28) u58 58),Z2474,Z3841⟩,⟨Z522,Z1606,(R u121 Z2936 121),Z522⟩,⟨(R u79 Z809 79),(R u101 Z1995 101),Z3328,(R u79 Z809 79)⟩,⟨(R u85 Z1103 85),Z2256,Z3618,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1392 u92 92),(R (R u114 Z2592 114) u122 122),Z3884⟩,⟨(R u79 Z551 79),(R u114 Z1758 114),(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u79 Z551 79)⟩,⟨(R (R Z906 u17 17) u50 50),Z2045,Z3434,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1159 85),Z2335,Z3668,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1216,(R u78 Z2374 78),Z3756⟩,⟨Z463,Z1533,(R u114 Z2798 114),Z4034⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1905,(R Z3207 u122 122),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R Z988 u81 81) u115 115),Z2117,Z3517,(R (R Z988 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1251 57),(R u79 Z2421 79),Z3823⟩,⟨Z499,(R u63 Z1560 63),(R Z2881 u64 64),(R (R Z4117 u51 51) u115 115)⟩,⟨(R u79 Z775 79),(R u37 Z1960 37),(R u124 Z3308 124),(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),(R (R Z2193 u44 44) u59 59),Z3578,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1340 u92 92) u122 122),Z2483,Z3868⟩,⟨(R Z534 u15 15),(R (R Z1631 u28 28) u64 64),(R u121 Z2940 121),(R Z534 u15 15)⟩,⟨(R u79 Z813 79),Z2011,Z3339,(R u79 Z813 79)⟩,⟨(R u85 Z1111 85),(R u124 Z2265 124),Z3635,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1470,(R u124 (R u114 Z2684 114) 124),Z3902⟩,⟨Z565,(R u36 Z1774 36),(R u63 (R u57 Z3106 57) 63),Z565⟩,⟨(R u114 Z924 114),Z2052,Z3443,(R u114 Z924 114)⟩,⟨Z1180,Z2346,Z3708,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1220,(R u63 Z2385 63),Z3761⟩,⟨Z475,Z1539,(R u63 Z2814 63),Z4054⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1911 37),(R u63 Z3227 63),(R u79 (R u78 Z648 78) 79)⟩,⟨Z996,(R (R Z2141 u44 44) u58 58),Z3525,Z996⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1274 121),Z2437,Z3828⟩,⟨(R u78 Z503 78),(R Z1574 u15 15),Z2907,Z4137⟩,⟨Z796,(R u37 Z1971 37),Z3317,Z796⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2217,Z3598,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z175,(R (R Z1363 u28 28) u59 59),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z3876⟩,⟨Z542,Z1656,(R u121 Z2944 121),Z542⟩,⟨(R u78 Z817 78),(R u36 Z2022 36),Z3401,(R u78 Z817 78)⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z3654,(R u21 Z1131 21)⟩⟩,⟨⟨Z401,Z1501,Z2753,Z3923⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1819 36),(R u63 (R u57 Z3118 57) 63),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z930 u81 81),(R Z2063 u100 100),Z3488,(R Z930 u81 81)⟩,⟨Z1191,Z2356,Z3715,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1200,Z2366,Z3722⟩,⟨(R u1 Z408 1),Z1515,(R u114 Z2790 114),(R (R Z3933 u51 51) u115 115)⟩,⟨Z606,(R (R u36 Z1843 36) u44 44),(R (R Z3179 u58 58) u64 64),Z606⟩,⟨(R (R Z959 u17 17) u51 51),(R u57 Z2076 57),Z3505,(R (R Z959 u17 17) u51 51)⟩⟩,⟨⟨Z87,Z1227,(R u63 Z2399 63),Z3769⟩,⟨Z488,Z1544,(R (R (R Z2858 u115 115) u117 117) u127 127),Z4068⟩,⟨(R u78 Z721 78),(R u101 Z1936 101),(R u124 Z3301 124),(R u78 Z721 78)⟩,⟨(R Z1014 u28 28),(R Z2167 u122 122),Z3568,(R Z1014 u28 28)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1310 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨Z516,(R u79 Z1587 79),(R u57 Z2928 57),Z516⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1986 101),Z3323,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1081 21),(R u124 Z2252 124),Z3615,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1389 u92 92),(R (R u114 Z2588 114) u122 122),Z3881⟩,⟨Z547,(R u36 Z1727 36),(R u124 Z3095 124),Z547⟩,⟨Z883,(R u36 Z2029 36),Z3427,Z883⟩,⟨(R u85 Z1156 85),Z2329,Z3663,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,(R u78 Z2371 78),Z3746⟩,⟨Z455,(R u78 Z1529 78),Z2794,Z4018⟩,⟨(R Z616 u92 92),(R u101 Z1891 101),Z3199,(R Z616 u92 92)⟩,⟨Z970,(R u121 Z2100 121),Z3512,Z970⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),Z2413,Z3817⟩,⟨(R u78 Z496 78),Z1554,Z2863,Z4075⟩,⟨(R u79 Z772 79),Z1957,Z3305,(R u79 Z772 79)⟩,⟨(R Z1040 u92 92),Z2185,Z3574,(R Z1040 u92 92)⟩⟩,⟨⟨Z158,(R (R Z1336 u92 92) u122 122),Z2478,Z3854⟩,⟨Z528,Z1609,(R u121 Z2937 121),Z528⟩,⟨(R u79 Z810 79),(R u101 Z1997 101),Z3331,(R u79 Z810 79)⟩,⟨(R u85 Z1106 85),(R u124 Z2259 124),Z3619,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1393,(R (R u114 Z2593 114) u122 122),Z3885⟩,⟨(R u79 Z555 79),(R (R Z1760 u97 97) u100 100),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u79 Z555 79)⟩,⟨Z920,Z2046,Z3436,Z920⟩,⟨(R u85 Z1166 85),Z2340,Z3670,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1217,(R u78 Z2375 78),Z3758⟩,⟨Z469,(R u78 Z1536 78),Z2799,Z4041⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1907 37),(R Z3209 u122 122),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z989,Z2135,Z3519,Z989⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1265 121),(R u79 Z2426 79),Z3825⟩,⟨Z500,(R u63 Z1562 63),(R Z2884 u64 64),Z4122⟩,⟨Z777,(R u37 Z1961 37),(R u124 Z3309 124),Z777⟩,⟨(R u21 Z1050 21),(R (R Z2194 u44 44) u59 59),Z3579,(R u21 Z1050 21)⟩⟩,⟨⟨Z162,Z1341,Z2484,Z3873⟩,⟨(R Z538 u15 15),(R (R Z1632 u28 28) u64 64),(R u121 Z2941 121),(R Z538 u15 15)⟩,⟨(R u78 Z814 78),(R u36 Z2016 36),Z3341,(R u78 Z814 78)⟩,⟨(R u85 Z1112 85),(R u124 Z2268 124),Z3651,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1482 85),(R u114 Z2686 114),Z3909⟩,⟨Z566,(R (R Z1791 u33 33) u51 51),(R u57 Z3111 57),Z566⟩,⟨(R u114 Z925 114),Z2053,Z3447,(R u114 Z925 114)⟩,⟨Z1182,(R Z2351 u14 14),Z3710,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1221,Z2387,Z3762⟩,⟨Z479,(R u78 Z1540 78),(R u63 Z2815 63),Z4056⟩,⟨(R u78 Z705 78),(R u37 Z1913 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u78 Z705 78)⟩,⟨Z1001,(R (R Z2143 u44 44) u58 58),Z3546,Z1001⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),Z2439,Z3829⟩,⟨(R u78 Z504 78),Z1580,Z2908,(R (R Z4150 u51 51) u115 115)⟩,⟨Z797,(R u37 Z1972 37),Z3318,Z797⟩,⟨Z1076,Z2218,Z3608,Z1076⟩⟩,⟨⟨Z178,(R (R Z1364 u28 28) u59 59),(R u114 Z2579 114),Z3877⟩,⟨(R u79 Z543 79),(R Z1657 u92 92),(R (R u121 Z2945 121) u122 122),(R u79 Z543 79)⟩,⟨(R u78 Z818 78),(R u36 Z2023 36),Z3412,(R u78 Z818 78)⟩,⟨(R u21 Z1133 21),(R u37 Z2291 37),Z3656,(R u21 Z1133 21)⟩⟩,⟨⟨Z403,Z1504,Z2767,Z3924⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1822 36),(R u121 Z3137 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z936,Z2064,Z3491,Z936⟩,⟨Z1193,(R u78 Z2359 78),Z3716,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1201,Z2367,Z3724⟩,⟨(R u1 Z417 1),Z1518,(R u114 Z2791 114),Z3936⟩,⟨(R Z612 u92 92),(R (R u36 Z1844 36) u44 44),(R (R Z3180 u58 58) u64 64),(R Z612 u92 92)⟩,⟨(R (R Z962 u17 17) u51 51),(R u57 Z2080 57),Z3506,(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨Z88,Z1228,(R Z2404 u15 15),Z3774⟩,⟨(R u78 Z491 78),(R u78 Z1545 78),Z2859,Z4069⟩,⟨(R u78 Z723 78),(R u101 Z1937 101),(R u124 Z3302 124),(R u78 Z723 78)⟩,⟨(R Z1015 u28 28),(R Z2168 u122 122),Z3569,(R Z1015 u28 28)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1311 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3835⟩,⟨Z520,(R u79 Z1591 79),(R (R (R u57 Z2929 57) u58 58) u59 59),Z520⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1987 101),Z3325,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1083 21),Z2253,Z3616,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1390 u92 92),(R (R u114 Z2589 114) u122 122),Z3882⟩,⟨Z548,(R (R Z1737 u33 33) u50 50),(R u124 (R Z3099 u122 122) 124),Z548⟩,⟨Z894,(R u36 Z2030 36),Z3432,Z894⟩,⟨(R u85 Z1157 85),Z2330,Z3665,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1214,Z2372,Z3749⟩,⟨Z459,Z1530,(R u114 Z2796 114),Z4019⟩,⟨(R Z617 u92 92),(R u101 Z1895 101),(R Z3205 u122 122),(R Z617 u92 92)⟩,⟨Z979,(R u121 Z2102 121),Z3514,Z979⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),(R u79 Z2415 79),Z3820⟩,⟨(R u78 Z497 78),(R u63 Z1557 63),Z2869,Z4077⟩,⟨(R u79 Z773 79),Z1958,Z3306,(R u79 Z773 79)⟩,⟨(R Z1041 u92 92),Z2188,Z3575,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1337 u92 92) u122 122),Z2480,Z3861⟩,⟨Z532,(R (R Z1628 u28 28) u64 64),(R u121 Z2938 121),Z532⟩,⟨(R u79 Z811 79),(R u101 Z1998 101),Z3333,(R u79 Z811 79)⟩,⟨(R u85 Z1107 85),(R u124 Z2261 124),Z3620,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1449 21),Z2647,Z3886⟩,⟨(R u79 Z556 79),Z1765,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u79 Z556 79)⟩,⟨Z921,Z2047,Z3437,Z921⟩,⟨(R u85 Z1167 85),Z2341,Z3680,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1218,Z2382,Z3759⟩,⟨Z473,Z1537,(R Z2803 u117 117),(R (R Z4043 u51 51) u115 115)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1908 37),(R Z3210 u122 122),(R u79 (R u78 Z645 78) 79)⟩,⟨Z990,(R (R Z2138 u44 44) u58 58),Z3521,Z990⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),(R Z2429 u127 127),Z3826⟩,⟨Z501,(R u63 Z1566 63),(R Z2885 u64 64),(R (R Z4126 u51 51) u115 115)⟩,⟨Z794,(R u37 Z1969 37),Z3310,Z794⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2195 u44 44) u59 59),Z3589,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z172,Z1352,Z2485,Z3874⟩,⟨(R u79 Z539 79),(R Z1653 u92 92),(R u121 Z2942 121),(R u79 Z539 79)⟩,⟨(R u78 Z815 78),(R u36 Z2017 36),Z3351,(R u78 Z815 78)⟩,⟨Z1129,(R Z2271 u100 100),Z3652,Z1129⟩⟩,⟨⟨Z370,Z1496,(R u124 (R u114 Z2688 114) 124),(R (R Z3911 u51 51) u115 115)⟩,⟨Z567,Z1809,(R u57 Z3112 57),Z567⟩,⟨(R u114 Z927 114),Z2057,Z3449,(R u114 Z927 114)⟩,⟨Z1187,(R Z2353 u14 14),Z3712,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1222,(R u63 Z2388 63),Z3763⟩,⟨(R Z480 u14 14),Z1541,(R (R Z2829 u51 51) u53 53),(R (R Z4058 u51 51) u115 115)⟩,⟨(R u78 Z709 78),(R u101 Z1932 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u78 Z709 78)⟩,⟨(R Z1010 u28 28),Z2158,Z3563,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2444,Z3830⟩,⟨Z505,(R u79 Z1582 79),Z2911,(R (R Z4152 u51 51) u115 115)⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1974 37),Z3319,(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1077 21),Z2219,Z3610,(R u21 Z1077 21)⟩⟩,⟨⟨Z179,(R (R Z1365 u28 28) u59 59),(R u114 Z2580 114),Z3878⟩,⟨(R u79 Z544 79),(R Z1658 u92 92),(R u124 (R u121 Z3028 121) 124),(R u79 Z544 79)⟩,⟨(R u78 Z819 78),(R u36 Z2024 36),Z3415,(R u78 Z819 78)⟩,⟨(R u21 Z1140 21),Z2299,Z3658,(R u21 Z1140 21)⟩⟩,⟨⟨Z404,Z1507,Z2768,Z3925⟩,⟨(R (R Z590 u28 28) u44 44),(R (R u36 Z1839 36) u44 44),(R u121 Z3138 121),(R (R Z590 u28 28) u44 44)⟩,⟨Z941,(R u57 Z2067 57),Z3495,Z941⟩,⟨Z1195,Z2361,Z3718,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1202,(R u78 Z2368 78),Z3737⟩,⟨Z429,(R Z1524 u14 14),(R u114 Z2792 114),Z3938⟩,⟨Z613,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3181 u58 58) u64 64),Z613⟩,⟨Z967,(R u121 Z2093 121),Z3508,Z967⟩⟩,⟨⟨(R u1 Z90 1),Z1235,Z2409,Z3810⟩,⟨(R u78 Z492 78),(R u78 Z1546 78),Z2860,Z4070⟩,⟨(R u79 Z761 79),(R u101 Z1938 101),(R u124 Z3303 124),(R u79 Z761 79)⟩,⟨(R Z1037 u92 92),(R Z2169 u122 122),Z3570,(R Z1037 u92 92)⟩⟩,⟨⟨Z155,(R (R Z1312 u28 28) u58 58),Z2467,Z3840⟩,⟨Z521,(R u79 Z1596 79),(R u121 Z2935 121),Z521⟩,⟨(R u79 Z808 79),(R u101 Z1988 101),Z3327,(R u79 Z808 79)⟩,⟨(R u21 Z1085 21),(R u124 Z2255 124),Z3617,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1391 u92 92),(R (R u114 Z2591 114) u122 122),Z3883⟩,⟨(R u79 Z550 79),(R u114 Z1755 114),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u79 Z550 79)⟩,⟨Z897,Z2031,Z3433,Z897⟩,⟨(R u85 Z1158 85),Z2332,Z3666,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1215,(R u78 Z2373 78),Z3752⟩,⟨Z462,(R u78 Z1532 78),(R u114 Z2797 114),(R (R Z4027 u51 51) u115 115)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3206 u122 122),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R Z985 u81 81) u115 115),(R u121 Z2106 121),Z3515,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),(R u79 Z2417 79),Z3821⟩,⟨(R u78 Z498 78),Z1558,(R Z2880 u64 64),Z4115⟩,⟨(R u79 Z774 79),(R u37 Z1959 37),(R u124 Z3307 124),(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),(R (R Z2191 u44 44) u59 59),Z3577,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1338 u92 92) u122 122),Z2482,Z3866⟩,⟨(R Z533 u15 15),(R (R Z1629 u28 28) u64 64),(R u121 Z2939 121),(R Z533 u15 15)⟩,⟨(R u79 Z812 79),Z2009,Z3337,(R u79 Z812 79)⟩,⟨(R u85 Z1109 85),Z2262,Z3632,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1456 21),(R u36 Z2666 36),Z3895⟩,⟨(R u79 Z557 79),(R u36 Z1770 36),Z3105,(R u79 Z557 79)⟩,⟨(R u114 Z922 114),Z2051,Z3439,(R u114 Z922 114)⟩,⟨(R u85 Z1170 85),Z2343,Z3707,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1219,Z2383,Z3760⟩,⟨Z474,(R u78 Z1538 78),Z2806,Z4050⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1910 37),(R u63 Z3225 63),(R u79 (R u78 Z647 78) 79)⟩,⟨Z992,(R (R Z2140 u44 44) u58 58),Z3524,Z992⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),Z2435,Z3827⟩,⟨(R u78 Z502 78),(R u63 Z1571 63),Z2906,(R (R Z4134 u51 51) u115 115)⟩,⟨Z795,(R u37 Z1970 37),(R Z3314 u127 127),Z795⟩,⟨(R u85 Z1060 85),Z2205,Z3591,(R u85 Z1060 85)⟩⟩,⟨⟨Z173,Z1353,Z2487,Z3875⟩,⟨Z541,(R Z1655 u92 92),(R u121 Z2943 121),Z541⟩,⟨(R u78 Z816 78),Z2019,Z3352,(R u78 Z816 78)⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3653,(R u21 Z1130 21)⟩⟩,⟨⟨Z400,Z1500,(R u124 Z2691 124),Z3914⟩,⟨Z570,(R (R (R Z1814 u97 97) u100 100) u115 115),(R u63 (R u57 Z3117 57) 63),Z570⟩,⟨(R u114 Z929 114),(R Z2062 u100 100),Z3471,(R u114 Z929 114)⟩,⟨Z1189,(R Z2354 u14 14),Z3713,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1223,(R u63 Z2390 63),Z3764⟩,⟨(R Z481 u14 14),(R u78 Z1542 78),Z2842,Z4061⟩,⟨(R u78 Z714 78),(R u101 Z1933 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u78 Z714 78)⟩,⟨(R Z1011 u28 28),(R Z2164 u122 122),Z3564,(R Z1011 u28 28)⟩⟩,⟨⟨Z141,Z1294,(R (R Z2456 u44 44) u64 64),Z3831⟩,⟨Z512,Z1584,(R u57 Z2924 57),Z4163⟩,⟨(R u79 (R u78 Z804 78) 79),Z1983,Z3321,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1078 21),Z2220,Z3613,(R u21 Z1078 21)⟩⟩,⟨⟨Z181,(R (R Z1366 u28 28) u59 59),(R u114 Z2583 114),Z3879⟩,⟨(R u79 Z545 79),Z1712,(R u124 (R u121 Z3029 121) 124),(R u79 Z545 79)⟩,⟨Z820,Z2025,Z3424,Z820⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3660,(R u21 Z1142 21)⟩⟩,⟨⟨Z405,Z1511,(R (R Z2776 u50 50) u53 53),Z3929⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u36 Z1840 36) u44 44),Z3158,(R (R Z591 u28 28) u44 44)⟩,⟨Z942,(R u57 Z2070 57),Z3500,Z942⟩,⟨Z1197,(R u78 Z2362 78),Z3719,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
