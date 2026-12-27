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
private def s2613087 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819226767) (lf 8255168603) (lf 3490133)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 15906414757) (lf 123157382692916)) (node (lf 1261021641035644936) (lf 1613893) (lf 2056419) (lf 1261021641035644936)) (node (lf 30239724216359) (lf 7584096337) (lf 3375385) (lf 30239724216359))) (node (node (lf 13221666949) (lf 132503030849705) (lf 14832853205) (lf 3490145)) (node (lf 10182836929063844724740) (lf 68723570810925) (lf 860201) (lf 1753174)) (node (lf 990879889287708812) (lf 118211393151111) (lf 8389615707) (lf 990879889287708812)) (node (lf 10920940892388331929636) (lf 6107603027) (lf 3506473) (lf 10920940892388331929636))) (node (node (lf 13355901063) (lf 3557187603) (lf 123710025195735) (lf 3457393)) (node (lf 14295408773) (lf 16980091053) (lf 139104396091597) (lf 14295408773)) (node (lf 1581217) (lf 6241787981) (lf 1139548160517701820) (lf 1581217)) (node (lf 1532079) (lf 121510599237781) (lf 3473719) (lf 1532079))) (node (node (lf 92918464454791) (lf 103915996881045) (lf 141302345490649) (lf 100065222246416)) (node (lf 10268893319) (lf 35738356260913) (lf 13577312605488242360368) (lf 10268893319)) (node (lf 123708011454617) (lf 7449862223) (lf 3252619) (lf 123708011454617)) (node (lf 15906349229) (lf 9076798002144061571222) (lf 3342661) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 35737416622121) (lf 9224371956933029675162) (lf 3424599)) (node (lf 1543675923) (lf 12819341499) (lf 129757540286628) (lf 123157516910646)) (node (lf 720660063086346376) (lf 1459212463857246212) (lf 1728691) (lf 720660063086346376)) (node (lf 2751782919) (lf 132506252353743) (lf 3490073) (lf 2751782919))) (node (node (lf 1543577607) (lf 106114751766697) (lf 15101305045) (lf 3408231)) (node (lf 99516071190675) (lf 139101174472891) (lf 1908905) (lf 1966192)) (node (lf 855771900466610318) (lf 5436383241) (lf 138555311210682) (lf 855771900466610318)) (node (lf 97318121824421) (lf 14430150867) (lf 3244331) (lf 97318121824421))) (node (node (lf 22541666164743) (lf 12550840499) (lf 15101321423) (lf 3252619)) (node (lf 1237015) (lf 35738356211759) (lf 139104127393965) (lf 1237015)) (node (lf 15100813465) (lf 14027432133) (lf 17249050817) (lf 15100813465)) (node (lf 4094042157) (lf 972894631594852500) (lf 3211583) (lf 4094042157))) (node (node (lf 92919001325701) (lf 846776247694688404) (lf 141302345441441) (lf 98966247473176)) (node (lf 118207768879239) (lf 1441187619047604256) (lf 8892402629997261095088) (lf 118207768879239)) (node (lf 1315075283132653572) (lf 14027448463) (lf 3350935) (lf 1315075283132653572)) (node (lf 3288719399) (lf 14564384981) (lf 3457353) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 62125695672361) (lf 68725718605909) (lf 3342685)) (node (lf 1220629) (lf 9224227824150620029082) (lf 1612349146718289990) (lf 117660629778496)) (node (lf 972865490711134344) (lf 1630279) (lf 16577650871) (lf 972865490711134344)) (node (lf 100617059377319) (lf 123709085556881) (lf 3227941) (lf 100617059377319))) (node (node (lf 4764917767) (lf 132504104607917) (lf 14832804045) (lf 3178861)) (node (lf 117110136283283) (lf 12953559221) (lf 68727060930605) (lf 117110136283283)) (node (lf 999903581619536014) (lf 1477237857751449608) (lf 1711436586065690716) (lf 999903581619536014)) (node (lf 792726454291169416) (lf 14430134419) (lf 3375413) (lf 792726454291169416))) (node (node (lf 1677795333) (lf 1482805) (lf 1843297) (lf 3375485)) (node (lf 47830433718279) (lf 12953575611) (lf 132507191861423) (lf 47830433718279)) (node (lf 10805780625) (lf 15906480325) (lf 17248952545) (lf 10805780625)) (node (lf 7315365933) (lf 52232641372183) (lf 3408193) (lf 7315365933))) (node (node (lf 11611021453) (lf 1396149973036711974) (lf 9445746397716005126304) (lf 123155503644696)) (node (lf 12282159239) (lf 141300197728433) (lf 1007667) (lf 12282159239)) (node (lf 11611218085) (lf 8781650092566125265038) (lf 3514795) (lf 11611218085)) (node (lf 7449468967) (lf 15101272277) (lf 3195211) (lf 7449468967)))) (node (node (node (lf 13221568645) (lf 62125695639569) (lf 68725718556749) (lf 3375457)) (node (lf 29138736029701) (lf 68723570860085) (lf 1612349146315407398) (lf 123159530176596)) (node (lf 1794203) (lf 5839052807) (lf 17181884648) (lf 1794203)) (node (lf 95668787273862) (lf 1080987069898670224) (lf 3375401) (lf 95668787273862))) (node (node (lf 13355786375) (lf 132503030800529) (lf 53332690034775) (lf 3285391)) (node (lf 99516071190661) (lf 16980123837) (lf 1639378441399271468) (lf 99516071190661)) (node (lf 53330676293657) (lf 1794253) (lf 141304224522429) (lf 53330676293657)) (node (lf 1044931881915941000) (lf 1531274456545771540) (lf 3506485) (lf 1044931881915941000))) (node (node (lf 2751602697) (lf 1387137825643986964) (lf 1585320401457348688) (lf 3473789)) (node (lf 10256632912558071889926) (lf 12819325111) (lf 62129856946257) (lf 10256632912558071889926)) (node (lf 15100813457) (lf 5436465223) (lf 3162371) (lf 15100813457)) (node (lf 12684992677) (lf 1540282755446259734) (lf 3522881) (lf 12684992677))) (node (node (lf 13892722831) (lf 11437260579116744491030) (lf 15638225061) (lf 98967321215016)) (node (lf 18143619768341) (lf 1153027620231151776) (lf 2056439) (lf 18143619768341)) (node (lf 11611185285) (lf 62128917192783) (lf 3326217) (lf 11611185285)) (node (lf 11879702671) (lf 1008925627905638552) (lf 3375445) (lf 11879702671))))) (node (node (node (node (lf 1204359) (lf 16040583343) (lf 14967087323) (lf 3539285)) (node (lf 7674638256168252850316) (lf 1107989974220062870) (lf 129757943185604) (lf 1474612)) (node (lf 1261025489527685128) (lf 5704884293) (lf 2056371) (lf 1261025489527685128)) (node (lf 3154452519) (lf 6510223377) (lf 3408153) (lf 3154452519))) (node (node (lf 13221798021) (lf 106114751783057) (lf 16980353243) (lf 3514795)) (node (lf 10182981044251920580612) (lf 11658900736126696767532) (lf 7584161833) (lf 131956428636256)) (node (lf 990895282853200020) (lf 13826056326) (lf 8389615675) (lf 990895282853200020)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 3522857) (lf 10920940888539839889416))) (node (node (lf 13356032135) (lf 3959873587) (lf 15101321435) (lf 3482023)) (node (lf 14295670933) (lf 9298023808194401697964) (lf 139104396091565) (lf 14295670933)) (node (lf 1843361) (lf 7315529805) (lf 1153060608667254972) (lf 1843361)) (node (lf 12483674284) (lf 119311307415701) (lf 3506487) (lf 12483674284))) (node (node (lf 92919001325703) (lf 103366241173668) (lf 141302345474265) (lf 123154966773776)) (node (lf 12282175639) (lf 35738356260897) (lf 13577312604388730732592) (lf 12282175639)) (node (lf 1351717) (lf 14027448519) (lf 3260675) (lf 1351717)) (node (lf 15906218125) (lf 9076770979996205891734) (lf 3375433) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 62125695688745) (lf 1810525) (lf 3473751)) (node (lf 5570224147) (lf 12685107355) (lf 129757942939812) (lf 131953610063926)) (node (lf 7969714099905612644488) (lf 14295867589) (lf 1126035161941164210) (lf 7969714099905612644488)) (node (lf 3691372583) (lf 123709085573265) (lf 3522841) (lf 3691372583))) (node (node (lf 2617319431) (lf 97318390276241) (lf 15101305037) (lf 3457383)) (node (lf 117108257235091) (lf 12685107381) (lf 16175145129) (lf 2064508)) (node (lf 999887088542466190) (lf 1477237857751449668) (lf 2072701) (lf 999887088542466190)) (node (lf 97318121824393) (lf 14698586323) (lf 3260715) (lf 97318121824393))) (node (node (lf 1677795335) (lf 12148170899) (lf 14967070935) (lf 3449251)) (node (lf 30238247673875) (lf 1432179870104240174) (lf 1135039063399170220) (lf 30238247673875)) (node (lf 12953329809) (lf 14832771277) (lf 141304224686305) (lf 12953329809)) (node (lf 7315267629) (lf 990909030104334484) (lf 3277119) (lf 7315267629))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 9445746397716005191888) (lf 100065759117336)) (node (lf 118209782161559) (lf 1441187618913386528) (lf 9445818463007429755056) (lf 118209782161559)) (node (lf 1315079681447600132) (lf 14966972615) (lf 3416479) (lf 1315079681447600132)) (node (lf 4228259887) (lf 15101272279) (lf 3490121) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 62126769446957) (lf 53332555767885) (lf 3211615)) (node (lf 29138736029715) (lf 1548349) (lf 1612349146718289958) (lf 131954281152576)) (node (lf 972865490711117960) (lf 5839118407) (lf 17249001689) (lf 972865490711117960)) (node (lf 96218610196615) (lf 132505178579089) (lf 3309861) (lf 96218610196615))) (node (node (lf 9597689991) (lf 132503030833297) (lf 16980353237) (lf 3244397)) (node (lf 10268876933) (lf 139101174472885) (lf 62129722466349) (lf 10268876933)) (node (lf 1318945) (lf 1477237857751433224) (lf 1711436586065690684) (lf 1318945)) (node (lf 1044931881915957412) (lf 1744981) (lf 3391797) (lf 1044931881915957412))) (node (node (lf 2751537157) (lf 33538661720085) (lf 53332690051153) (lf 3391869)) (node (lf 47832447000599) (lf 106115691372719) (lf 16108085454) (lf 47832447000599)) (node (lf 12953329817) (lf 13758931085) (lf 17248952513) (lf 12953329817)) (node (lf 11879686309) (lf 1540282755446358086) (lf 3440961) (lf 11879686309))) (node (node (lf 13758505101) (lf 1396149973036711958) (lf 9445746397715736690848) (lf 131951596797976)) (node (lf 14429642887) (lf 141300197728417) (lf 811091) (lf 14429642887)) (node (lf 12148088997) (lf 1712209) (lf 3547567) (lf 12148088997)) (node (lf 7449600047) (lf 123709622493337) (lf 3244363) (lf 7449600047)))) (node (node (node (lf 11074117765) (lf 62126769446929) (lf 12839492374438441861196) (lf 3408225)) (node (lf 46730922074117) (lf 35738221977645) (lf 1908841) (lf 131955623329876)) (node (lf 14832328853) (lf 581639) (lf 17181884632) (lf 14832328853)) (node (lf 100067236438150) (lf 1080987069898653840) (lf 3408169) (lf 100067236438150))) (node (node (lf 11208351879) (lf 1466419) (lf 53332690001999) (lf 3375473)) (node (lf 117108257235077) (lf 12685058221) (lf 16980517101) (lf 117108257235077)) (node (lf 53330676293649) (lf 1794255) (lf 1153060609606910172) (lf 53330676293649)) (node (lf 163831125229612) (lf 1531270608053633044) (lf 3522869) (lf 163831125229612))) (node (node (lf 2751668233) (lf 11363464594523139899412) (lf 1585320401457348640) (lf 3506557)) (node (lf 10268893331) (lf 12819292335) (lf 62129856716849) (lf 10268893331)) (node (lf 15101075617) (lf 6376005711) (lf 3187075) (lf 15101075617)) (node (lf 11611185293) (lf 119311441649815) (lf 3547567) (lf 11611185293))) (node (node (lf 11745222791) (lf 855784546461073558) (lf 15906709701) (lf 105564391079976)) (node (lf 13745439023113) (lf 9445602264933595480224) (lf 2023651) (lf 13745439023113)) (node (lf 12148056197) (lf 6510223437) (lf 3178773) (lf 12148056197)) (node (lf 16040468655) (lf 1794139) (lf 3391829) (lf 16040468655))))) (node (node (node (node (lf 9798992004) (lf 8781505959783715618958) (lf 16846135515) (lf 3359063)) (node (lf 7674638256168252850312) (lf 9076653868811560468630) (lf 129757943185572) (lf 105565330604086)) (node (lf 1261025489527668744) (lf 5167947781) (lf 1859795) (lf 1261025489527668744)) (node (lf 30239321546759) (lf 7583965201) (lf 3424537) (lf 30239321546759))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 123709890928845) (lf 3539297)) (node (lf 10182981059645083369476) (lf 106115557187765) (lf 1974505) (lf 1835104)) (node (lf 990895282853200012) (lf 4765294601) (lf 16980599003) (lf 990895282853200012)) (node (lf 10920940892388331929608) (lf 6107619411) (lf 3162411) (lf 10920940892388331929608))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 123710025162959) (lf 3506545)) (node (lf 117110136283269) (lf 1564735) (lf 16980484301) (lf 117110136283269)) (node (lf 10805780625) (lf 6241755205) (lf 17249050865) (lf 10805780625)) (node (lf 1417261) (lf 990910679573217476) (lf 3522871) (lf 1417261))) (node (node (lf 84122371432581) (lf 103366241173652) (lf 141302345474209) (lf 131951059927056)) (node (lf 14429659287) (lf 1441187619047702576) (lf 9445818464107210014928) (lf 14429659287)) (node (lf 29140078370853) (lf 14966989007) (lf 3293443) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 9076798002144061472918) (lf 3408201) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 62126769446959) (lf 53332555817045) (lf 3490135)) (node (lf 10403094675) (lf 16845873339) (lf 7047012391) (lf 138550679928886)) (node (lf 972865490711134356) (lf 14295801989) (lf 2023639) (lf 972865490711134356)) (node (lf 3691307015) (lf 132505178595473) (lf 3178789) (lf 3691307015))) (node (node (lf 4764803079) (lf 132503030833321) (lf 16980386013) (lf 3506535)) (node (lf 12147925139) (lf 16980091067) (lf 1941613) (lf 12147925139)) (node (lf 999903581619568790) (lf 1477224662940811272) (lf 68727732019293) (lf 999903581619568790)) (node (lf 128104984289445) (lf 14295916691) (lf 3309867) (lf 128104984289445))) (node (node (lf 2751537159) (lf 12550856883) (lf 14967038159) (lf 3187075)) (node (lf 47830433718291) (lf 1432179320012849198) (lf 7584211023) (lf 47830433718291)) (node (lf 15100813457) (lf 15906513101) (lf 141304224686273) (lf 15100813457)) (node (lf 4094009381) (lf 990910679573102740) (lf 3350935) (lf 4094009381))) (node (node (lf 756688309476966532) (lf 1499191) (lf 8302034753247350751392) (lf 105563317338136)) (node (lf 12282159251) (lf 141300197744829) (lf 1007715) (lf 12282159251)) (node (lf 99517413531813) (lf 13893165199) (lf 3449251) (lf 99517413531813)) (node (lf 7449485359) (lf 123709622509721) (lf 3539273) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 35737416572945) (lf 68725987057749) (lf 3244383)) (node (lf 46730922074131) (lf 35738222026805) (lf 1612345847780524070) (lf 138551351017536)) (node (lf 1269907) (lf 647239) (lf 17248887001) (lf 1269907)) (node (lf 100616656707719) (lf 132506252353681) (lf 3211559) (lf 100616656707719))) (node (node (lf 10134560903) (lf 106114751733905) (lf 16980353229) (lf 3309933)) (node (lf 12147957909) (lf 12953559213) (lf 68726792233005) (lf 12147957909)) (node (lf 35736342700049) (lf 181425459019852) (lf 1711436586065559612) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 51132995510293) (lf 3424565) (lf 1044928033423917192))) (node (node (lf 22541666230281) (lf 1387141674136125476) (lf 53332690051105) (lf 3416479)) (node (lf 47832446984211) (lf 12953575607) (lf 16040706222) (lf 47832446984211)) (node (lf 15100813465) (lf 15906480269) (lf 17248821441) (lf 15100813465)) (node (lf 12685025453) (lf 1540282755446358038) (lf 3473729) (lf 12685025453))) (node (node (lf 9731956871) (lf 1396146124410372118) (lf 9445746396616225063072) (lf 138548666662936)) (node (lf 14429905047) (lf 869299194305052832) (lf 811059) (lf 14429905047)) (node (lf 11342749829) (lf 6510223439) (lf 3383707) (lf 11342749829)) (node (lf 11879702695) (lf 14564368537) (lf 3293515) (lf 11879702695)))) (node (node (node (lf 13221601413) (lf 106114751783081) (lf 15101305051) (lf 3440993)) (node (lf 46732801155093) (lf 68723839311925) (lf 925801) (lf 138552693194836)) (node (lf 12684796045) (lf 5839118407) (lf 16510681304) (lf 12684796045)) (node (lf 1384489) (lf 1728595) (lf 3424553) (lf 1384489))) (node (node (lf 13355835527) (lf 3691421747) (lf 1576312652513886286) (lf 3408241)) (node (lf 117110136316053) (lf 139100905971885) (lf 16175177933) (lf 117110136316053)) (node (lf 1319065) (lf 14631420108) (lf 1153060609606910140) (lf 1319065)) (node (lf 1433773) (lf 1531274456545656852) (lf 3359031) (lf 1433773))) (node (node (lf 79790579942186610048679940) (lf 1387141674136010772) (lf 1585320401457250336) (lf 3539325)) (node (lf 100615582834835) (lf 864796144299327662) (lf 13577312605488510992464) (lf 100615582834835)) (node (lf 106113677861009) (lf 6375989319) (lf 3195139) (lf 106113677861009)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 3178821) (lf 15906218149))) (node (node (lf 13892706439) (lf 1107989974220161190) (lf 15906709669) (lf 131952670539816)) (node (lf 18143619751945) (lf 1153027620231053472) (lf 2023635) (lf 18143619751945)) (node (lf 810742502202318980) (lf 7583965261) (lf 3277077) (lf 810742502202318980)) (node (lf 12819226791) (lf 6376104027) (lf 3424597) (lf 12819226791))))) (node (node (node (node (lf 1089541) (lf 1450033) (lf 14967070875) (lf 3408215)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 127558517031076) (lf 116560447045686)) (node (lf 119307817394325) (lf 5704818693) (lf 1859763) (lf 119307817394325)) (node (lf 3691323431) (lf 62128917192721) (lf 3473689) (lf 3691323431))) (node (node (lf 1105927) (lf 132503030849681) (lf 139103322218709) (lf 3359079)) (node (lf 10268876947) (lf 12953559227) (lf 16175145129) (lf 138554572243056)) (node (lf 990895282853150860) (lf 7047094341) (lf 16980598971) (lf 990895282853150860)) (node (lf 10920940892388331913224) (lf 5839151123) (lf 3195179) (lf 10920940892388331913224))) (node (node (lf 1122313) (lf 12282405043) (lf 15101321431) (lf 3539313)) (node (lf 7822230218758660702340) (lf 35738356244535) (lf 16980484269) (lf 7822230218758660702340)) (node (lf 12953329817) (lf 7315497029) (lf 17249050849) (lf 12953329817)) (node (lf 3288703013) (lf 990910679573217428) (lf 3178813) (lf 3288703013))) (node (node (lf 92918464454789) (lf 99517749035156) (lf 141302345441489) (lf 1179664)) (node (lf 100615582834823) (lf 1441187619047702560) (lf 9445818464107210014896) (lf 100615582834823)) (node (lf 29139809902597) (lf 16040730831) (lf 3326211) (lf 29139809902597)) (node (lf 1433647) (lf 9076798001593970114710) (lf 3424585) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 68725987057755) (lf 3539287)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 7449665575) (lf 1490998)) (node (lf 972861642219094152) (lf 116561924366468) (lf 2023607) (lf 972861642219094152)) (node (lf 10846928735012546469894) (lf 132506252353741) (lf 3195173) (lf 10846928735012546469894))) (node (node (lf 2617434119) (lf 106114751766673) (lf 139103053717709) (lf 3539303)) (node (lf 14295408787) (lf 106115557138605) (lf 68727060930637) (lf 14295408787)) (node (lf 999903581619568782) (lf 1477237857080344584) (lf 68726792364093) (lf 999903581619568782)) (node (lf 128104447385737) (lf 14698602707) (lf 3326251) (lf 128104447385737))) (node (node (lf 22541666164741) (lf 12282388627) (lf 1008928926708973774) (lf 3219847)) (node (lf 30238247673863) (lf 106115691405495) (lf 7584210991) (lf 30238247673863)) (node (lf 15101075617) (lf 14832738501) (lf 141304224555201) (lf 15101075617)) (node (lf 7315234853) (lf 1761367) (lf 3375425) (lf 7315234853))) (node (node (lf 9731940485) (lf 34638307581975) (lf 9445746397716005191840) (lf 116558433779736)) (node (lf 14429642899) (lf 141300197744817) (lf 1007699) (lf 14429642899)) (node (lf 95119098552453) (lf 16040845519) (lf 3482023) (lf 95119098552453)) (node (lf 4228243495) (lf 14564384921) (lf 3162443) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 62126769446953) (lf 68725987057741) (lf 3318163)) (node (lf 46732801122323) (lf 68723839311931) (lf 1612349146718060582) (lf 1572928)) (node (lf 1532059) (lf 712775) (lf 140753999036632) (lf 1532059)) (node (lf 100067236446375) (lf 1080987069898670284) (lf 3227943) (lf 100067236446375))) (node (node (lf 11208302727) (lf 132504104607913) (lf 1826911) (lf 3342701)) (node (lf 14295441557) (lf 139101174472877) (lf 1639371844329504812) (lf 14295441557)) (node (lf 53328528744465) (lf 1695949) (lf 1711436585126035516) (lf 53328528744465)) (node (lf 1044931881915957384) (lf 1531274456545771588) (lf 3473717) (lf 1044931881915957384))) (node (node (lf 1677860873) (lf 1387141674136125460) (lf 53332689952801) (lf 3441021)) (node (lf 47832446984199) (lf 12953575599) (lf 1974385) (lf 47832446984199)) (node (lf 12953329809) (lf 1695823) (lf 1157563658807279808) (lf 12953329809)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3506497) (lf 15906250925))) (node (node (lf 11745239183) (lf 1396149973036613654) (lf 1859683) (lf 1245208)) (node (lf 1253401) (lf 1153027620231151792) (lf 679987) (lf 1253401)) (node (lf 12148121765) (lf 7583965263) (lf 3211529) (lf 12148121765)) (node (lf 12819243183) (lf 15101272217) (lf 3342667) (lf 12819243183)))) (node (node (node (lf 11074183301) (lf 97318524493969) (lf 139103053766869) (lf 3473761)) (node (lf 46732801122309) (lf 68723839311917) (lf 7584161833) (lf 1736788)) (node (lf 846764701211852940) (lf 5839052807) (lf 17181769944) (lf 846764701211852940)) (node (lf 26940786663461) (lf 5839167571) (lf 3457321) (lf 26940786663461))) (node (node (lf 11208417415) (lf 3959857203) (lf 1576312102422495310) (lf 3441009)) (node (lf 12147925125) (lf 16980091061) (lf 16175177901) (lf 12147925125)) (node (lf 1319057) (lf 5436448837) (lf 1153060609606779068) (lf 1319057)) (node (lf 1532077) (lf 121510599237829) (lf 3408183) (lf 1532077))) (node (node (lf 84122371432583) (lf 103915996995749) (lf 1585320401323032608) (lf 3383707)) (node (lf 118207768879251) (lf 1581121) (lf 13577312605488510992432) (lf 118207768879251)) (node (lf 123705863905425) (lf 7449731143) (lf 3227907) (lf 123705863905425)) (node (lf 12684992653) (lf 8191327264458147414166) (lf 3227973) (lf 12684992653))) (node (node (lf 6493974569610265067656) (lf 1107989974220161174) (lf 15637979301) (lf 1376296)) (node (lf 1261025489527685140) (lf 1153027620096835744) (lf 2023603) (lf 1261025489527685140)) (node (lf 1368103) (lf 62128917192781) (lf 3211543) (lf 1368103)) (node (lf 11745419407) (lf 6376087635) (lf 3473749) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a356c31707a5 0xa0a357c31d0876 0x187213dc27b09fe 0x1ac62c282838c96) (w 0xf52359c24704fd 0x76c08f46b5873e 0x13bc1db411f83b2 0x18141ec46b78a62)) (q (w 0x40c35cc5810aea 0x8f404e82568d77 0x1afe32f86048d7b 0x13d413a46c18bc6) (w 0x15c431585c3092a 0xf64305860d0ade 0x15be18b84a1030e 0x1604361c65f0b79))) (q (q (w 0x1b1611e80ff04e6 0x186c363c6550ca5 0x1b2e06980fe8d93 0x1602366c4bb0a75) (w 0x110c19e46cf8d7e 0x1b4e27b83d48da3 0xee236ac23d04e5 0x13f41f246d7873e)) (q (w 0x13e429d43df87be 0x1b660a4811087cb 0xb4616882d70385 0x17e236dc1470221) (w 0x1aaa36ec6050cbe 0x1b7e28d84f90a7a 0x1a5a370c6550ba1 0x1b9635586e38a92)))) (q (q (q (w 0x1862373c64f0be1 0x1b741dd46e98cbe 0x1bb632585b48dd7 0x1bbe31586430c15) (w 0x186c378c6550bf5 0x19ee254867a8de7 0xf4c302c6e90c09 0x188631186208dd3)) (q (w 0x1bde22e86f58bae 0x96237cc6e10b65 0x17f237dc56b0b66 0x15fc06c46fd8c96) (w 0x15fe36185ce81b3 0x70a37fc4ff04c9 0x4f409547018452 0x1c1611e82588e07))) (q (q (w 0x18ea383c50d0d41 0x150a384c6270cbe 0x2f434f470b8976 0x185c2fa470d8d06) (w 0x1c3e0dd83350b5a 0x146a388c50d0a35 0x92c13247138a1e 0x14fa38bc0b10e2b)) (q (w 0x15a42d747198566 0xafc29f45af8376 0x1c7629381c28e37 0x70a38fc433078d) (w 0x19542d9472183a6 0x1c9631185b88e47 0xeec12c87278c02 0x117a395c23d0e53))))) (q (q (q (q (w 0xafc132472d8de6 0x1cc60c8827a8e5f 0x1802396c72d0779 0x111c1ef47338c46) (w 0x189e32f86268e6b 0x1cde27e85090501 0x6ea39cc4f70775 0x10b438d45ad8b5a)) (q (w 0x1cee27c853e8e37 0x1cf60a980b50225 0x12397c2470e5d 0x1a3c06ec0e701ba) (w 0x54c15c82fe8e7f 0x1d0e2bf82e68e83 0x1bb629a86ed0cad 0x1d160b184ad0909))) (q (q (w 0xd361a4834d0905 0x7d417a4747872e 0x1b84329474983fa 0x16cc32a859a8dc3) (w 0x174a3a6c1a10e97 0x113a3a7c59d0c96 0x13dc12b4407880e 0x182632586088ea3)) (q (w 0x18743a9c64b0bcd 0x11743abc3310eab 0x1d6e324855e8eb3 0x132a3aec0010b52) (w 0x1d7e241848703ba 0x132c0eb81dd0371 0x1d8e325859c8ec3 0x1d6c2f947658c7e)))) (q (q (q (w 0x14d23adc3350002 0x14d23b3c56b0ca6 0x16f413a47698d92 0xc343af45758aea) (w 0x1db611e82548ed7 0x1dbe2fd86550bc9 0x108c20447718656 0x131424247738232)) (q (w 0x1dde11e82708eeb 0x1de615682c10385 0xb720f2c01f03c9 0xa3e098812b051e) (w 0x70a16ec5690acd 0x99c13282d903b2 0x9fa2b3c2470d66 0x188c306456985aa))) (q (q (w 0x1c523bdc5c30c1b 0x9340e14715815a 0x1dfe05f872e8efb 0x117a3c0c301090d) (w 0x1ba422d47838d92 0x1e161cf83d28dd3 0x95c37cc6f905cd 0x1e261c0845e8f0f)) (q (w 0x116a3b4c76908b5 0xfa428b478b8c0a 0x1e3e37085328f1b 0x14ca3c8c77b04e9) (w 0x188c2f547938962 0xcc43cbc5a10f2b 0x128c1c08799834a 0x15cc2c5479b842e)))))) (q (q (q (q (q (w 0x1e7615a82d08b17 0x5043cfc2ff05fa 0x1bf637e86568f43 0x180429a84ef0771) (w 0x16e42b685710cae 0x50417c45718b6a 0x15842af80008b6b 0x15b42fe83b88abf)) (q (w 0x14d412b865709ee 0x7d417b45618ae2 0x4dc22f456d83fa 0x180608b812c8bfb) (w 0x1e8e1d9845107f1 0x1e9604e829d0ac1 0x17bc2ad8631096d 0x91c13145ef866a))) (q (q (w 0xa0e141859c8c63 0x17122cec5730b45 0x1d5419645a38ae6 0x128c19845c588be) (w 0x1ea602d87a78702 0x1c123d5c1170249 0x15cc2dd4705813a 0x16ee11a82f48ae7)) (q (w 0x18c23aec75d0375 0x1d5422f47ad82ee 0x17f61c085fc8f5f 0x95a3c0c1630f01) (w 0x2743d8c4f10ae2 0x1a5c3d2c7a5053a 0x1ed61c0832a8f67 0xcba2d4c5a90375)))) (q (q (q (w 0x17cc19a47b780b6 0xa9615281c28be7 0x1ee615d82ab0385 0x14d2370c6e10a6d) (w 0x194c1db87bb89de 0x19022fdc56b0bf6 0x1ef630f86418c86 0x1aa23dfc45f09c6)) (q (w 0x160a3e0c6ab0a8a 0x99232ac5b30caa 0x76413247c3803e 0x1f1e2a285188f8b) (w 0x17a23e4c5490a31 0x1f2e2c385e98c86 0x1dbc1dd47cd820a 0x16c3e687a68f9f))) (q (q (w 0x414358845e8f9b 0x1f4e26384848fa3 0xeda3eac6f10b05 0x156400047d78826) (w 0x155c28c45598ab6 0x1f6635f85b08ab7 0x161c2cfc6430b3d 0x1f7636783d68fb7)) (q (w 0x1f7e1cf80d30d96 0x3fa3f0c79107ad 0x1d223f1c3b90faa 0x33c08147498282) (w 0x1f9e0a582f48fcb 0x174c2c2c64b0b09 0x9623f5c0ff0fd3 0x8f413a47ed8caa))))) (q (q (q (q (w 0x1fc618684868fdf 0x49a3f9c05b0205 0x26408247f58282 0x1fe61f4851c8fef) (w 0x194c12b84f10a69 0x186c2b5c56b0b66 0x162439282568b67 0xf64302845c8ca7)) (q (w 0x1f2e3e581028e4b 0x142a3fdc30d0799 0x23a3fec3ad049e 0x200605787ff822a) (w 0xe5a401c3f50a39 0xe5e03f808500e6 0x1bd422f480582a2 0x201e1c087248deb))) (q (q (w 0x422404c3ef0a39 0x197c2cc480b81c6 0x4f408645bd8b7a 0x203602383308cbf) (w 0x1f8237cc6f904a9 0x181422c480f8192 0xcd437386129023 0xa2c161443f887e)) (q (w 0x1b9e10a82ea8587 0x9e613c877b07ad 0x99a152c2af0549 0xfdc28e477b82f6) (w 0x20563cb832e9027 0x11b240bc3010799 0x1d940d2481986c6 0x1fae3f582ea9037)))) (q (q (q (w 0x9fa40ec3a90791 0x1bf429a481f81c6 0x6943ed81049043 0x692411c05b0946) (w 0x209e251882580b6 0xf5c414c4f30921 0xbe411182a49057 0x11f4131482d85fa)) (q (w 0x13e427f882f8a7a 0x1c42418c51f0a36 0x74c131471187d6 0x20ce0eb853d0a06) (w 0xee241ac3850661 0x1dc04248219042 0x20e61f8851a906f 0xcca41dc5510a31))) (q (q (w 0x1554388483d8ede 0x91c3e186308e23 0xebc22083dc8f87 0x18b6311862c907f) (w 0xad615382b50385 0x210624b86ef07ad 0x12522f5c62d0bd5 0x192c31f462d89e6)) (q (w 0x9fc0fe81988c97 0xf5a421c5090e6e 0xe7c18b86d70dba 0x2116287851c8dbb) (w 0xbf417f82d30569 0xbfc11882d0908f 0x190c315423185f2 0x11ce22384728c57))))))) (q (q (q (q (q (q (w 0xf22215c42b08e9 0x54086464388fe 0x2d413548498222 0x179e32585e69097) (w 0xb44325c1f505f9 0xb42426c2af054a 0x213e17c82ff045e 0xb4411180770409)) (q (w 0x213c15782a5109a 0x21362818264855f 0x14fa428c62d07ad 0xb3c0e14853885a) (w 0x215e08b829090ab 0x216600a801704d5 0x1c8242dc4bb0a79 0x10dc098472183ee))) (q (q (w 0x217e05e83c890bb 0xcca430c50704c5 0x141c13348638602 0xb7616e800090cb) (w 0x9f2433c0590665 0x199a325c2d30c96 0x147a434c6a90432 0xc5c24b486b894a)) (q (w 0x21be03b813090db 0x91c35981fd0501 0x1f163e2826690e3 0x1762439c4650225) (w 0x7fc09845d98bb6 0x9ea0ffc2db04f6 0x21c42b345db83ea 0x21c62aa87128acf)))) (q (q (q (w 0x21d601b803b00fd 0x21de0a782d105f9 0x9f243cc4a50a31 0xaa40e1487b807e) (w 0x176c17e487d856e 0x641e445db85a6 0x21fe27e80bb0226 0x1aca244c5010911)) (q (w 0x14343c646b38a1e 0x220628785188f1b 0x207a3fcc50d0ff1 0xaf4419481f8a1e) (w 0x20ce0a5884e857b 0xaba421c4fd1085 0x159400042af8296 0x15762ae80008acb))) (q (q (w 0x6ea000c5630001 0x169c0dd45638b4a 0x6ee2d581ba8b4b 0xcd22d3c5f10669) (w 0x17dc19a45ab8bea 0x16263118588866b 0x163a2b1c64d0ac5 0x193c2ae458f8c9e)) (q (w 0x169632785a48abb 0x16422d3c64f0b4d 0x19242cb45918c92 0x177e32485de8b2f) (w 0x6ea000c6390001 0x185c2b241bb8c72 0x16ae30b85aa8acb 0x1d722bcc5cd0af1))))) (q (q (q (q (w 0x59c2e6c241047e 0x9ca2f8c25d04ae 0xc642af45f58b46 0x17de1ea83d9074e) (w 0x138a30bc3ad0009 0x1541c381a70eca 0x10cc2a146238432 0x88c11788548c73)) (q (w 0x1e22324c2ff05f2 0xe843ad464d8272 0xe04199464f8746 0x1ebe3d783328ecb) (w 0x1c8c378873904ad 0x14fc0eb871c8e73 0x1ec42b0471d8a86 0x14341f4851a8ac3))) (q (q (w 0x60c0c4875c8f63 0x8bc11181c2909f 0x2156065855e845f 0xcd2441c2c505e9) (w 0x692442c37906fe 0xbaa443c10304de 0xebc3b94889842e 0x23a3b9c5250896)) (q (w 0x45412583b101de 0x162c443408f815a 0x18d425c48878b3a 0x3d42b444b98b56) (w 0x222e16a868e8c6b 0x1252000c0010af9 0x61413a457d830e 0x1d4038807e911b)))) (q (q (q (w 0xdfe1bf845e911f 0x117a42ac0cf10a9 0x6ec2e54891882a 0xf1a0ddc2870596) (w 0x148c29a42cb8122 0x224e16882fa8b97 0x172a44ac1c90a6d 0x40524897852e)) (q (w 0xc601884948003 0x2961ae83610921 0x224a018c02f0061 0xcc2449c6670296) (w 0x224000489980b6 0x1f9602487e48003 0x22e04a808b0771 0x69a44ac1cb1129))) (q (q (w 0xf7a44dc1050fb6 0x22760648311086e 0x227e03c838d0105 0x826104820f0b59) (w 0x1174450c7550665 0xba43a781a49147 0x1d5e3ab845e914b 0x229e2c285d305cd)) (q (w 0x1502454c7e90209 0x17a419948ab8a4e 0x61c0d148ad8b0e 0x22c63148494915f) (w 0x22ce064831107bd 0x20245ac06f0105 0x22de03c838d027e 0x18ba45cc5270a79)))))) (q (q (q (q (q (w 0x1e3c173462f8b46 0xea41f483c68f1f 0x6943ed81029177 0x20b410182a4917b) (w 0x80e0a58833055e 0xf9a157c41508b5 0x1172416c0c90622 0x116245fc1050d62)) (q (w 0x1b0c13948a19142 0x1b8417548c18b9e 0x692370c29f0962 0x61c45242838506) (w 0x10162028528914b 0x89c294c0770105 0xb240c582709187 0x231e0c68274918b))) (q (q (w 0x146a299c29d0a65 0x1162464c50d07de 0x151c28d48cb8702 0x36c0708004919b) (w 0xfdc28788cc919f 0x234e01c832291a3 0x1d6246ac4ad0915 0xdc08748d7862e)) (q (w 0x18141ea48d98502 0x13bc3b4460588b6 0x236e03281128ed3 0x152428d48dd8166) (w 0x2386252851c91bf 0xf8a471c6bf0d59 0x1efa472c0eb0e6e 0xc8a3dfc21b070e)))) (q (q (q (w 0xec41f183e106d6 0x38408848e78a1a 0x1242474c05f028a 0x44a475c4cd062a) (w 0x14da476c10d006a 0x13ec24347838f06 0x1c26384849691df 0x1ab2478c627092d)) (q (w 0x5dc135462d8c5a 0x12fc0bb848491e7 0x150424083ca91eb 0x23de13285030a12) (w 0x125247cc47d0a79 0x14d422c84ed064e 0x1b1c2fd862b0c32 0x1ab4303860b0d7e))) (q (q (w 0xc9e18b8415073e 0x23ee05980650211 0x3b447ec0f10009 0x2406062877a91ff) (w 0x12481c3a907c5 0x21ec35940ad815a 0x21e243dc2470a1e 0xfc0cc49058a8a)) (q (w 0xa9c11787a0920f 0x33406882dc9213 0x17cc19a85f71217 0x12ec1f289048bef) (w 0x243e3778494921b 0x1dea419c9091065 0x8bc17a4909817e 0x6c03f49118296))))) (q (q (q (q (w 0x189c4154913802e 0x15c41a482b8d7e 0xaee15d87ac906b 0x1812056c0bf0159) (w 0x18162078439074a 0x12bc3c486c90a6d 0x225417546c9882e 0xffc1dc47ad853e)) (q (w 0x34c1eb43ff87fa 0x245611e8256912b 0xf1a48bc55508dd 0x14fa48cc3c50042) (w 0x4e407f491b8572 0x247e25481b4923b 0x24861fb814908dd 0x95a38cc5490e31))) (q (q (w 0x111440c47278e4e 0x248e0ee817c9033 0x432492c2b90a85 0x51c0894927828e) (w 0x17d62fa860e9253 0x146238dc5470e35 0x12a428f492b8936 0x24be0a382f8925b)) (q (w 0x24c61f0836b07c5 0x24ce28683e907c1 0x214a49ac133024d 0x1ac08448538a8e) (w 0xd3c1e44937828a 0x4f40894939878e 0x230646082e69277 0x24f61fb85550a3d)))) (q (q (q (w 0xf8249fc57304b1 0xf7a020c3dd0082 0x1024a0c0f30642 0x250e28683a907d2) (w 0x1472404c50d1011 0x154428b49458a1a 0x12124a3c50d07d6 0x50c23749498976)) (q (w 0x253602b81029297 0xf34284853904c9 0xc841f3494f90be 0xf9e05b871e8643) (w 0xf1a38fc0e10211 0x12ec45c4951875a 0x254e0f184ca9173 0xeea4aac429078d))) (q (q (w 0xa7c3c947278e4e 0x255e0f084ca8f27 0x1382204c41d0811 0x189c24a4959842e) (w 0x25761fc851e92b7 0x139a4afc7d50201 0x139a4b0c4eb06ce 0x112c1f0496389a2)) (q (w 0xebc1f04965875e 0x121c491848292cf 0x39c46c49238a0a 0x25a60aa810c91b3) (w 0x99a4b5c3f50a35 0xe4472496d817a 0x200a472c511006e 0x2dc086496f8a1e)))))))) (q (q (q (q (q (q (q (w 0x25ce02386d892e3 0x25d613f823b04ad 0x25de0b980a904cd 0xb9a4bcc3c3090d) (w 0x2243ae497b853a 0x9c44628275058e 0x1c0610e870092fb 0x5f24bfc3f10a2d)) (q (w 0x120c0ec89818046 0x14ec2808983890a 0x26162a284bb0e16 0x124424a81f1031d) (w 0x23ae24e88ea930f 0x22ae0e187791155 0x262604b809f05b9 0x70a4c5c4150bf5))) (q (q (w 0x38c13d498d8512 0x17362e68256931f 0x13f41fa80ab0791 0x35c44681689323) (w 0x16b42d485650b22 0x9540e785369327 0x265636387230542 0x3fa4b4c3f712d1)) (q (w 0xe043ab48a7914e 0x2666162881e932f 0x217a4cdc3f510bd 0x41242fc96d08fe) (w 0x2394088499d80aa 0x267e254851891cb 0xbfa3c8c79107a9 0x167c41349a1828e)))) (q (q (q (w 0x26961c084e09347 0xfbc4d3c4a90a39 0xd4418749a98a1a 0x26b625285569357) (w 0x25b640184ff12d9 0x117a4d7c4150dad 0x15d42cc49b18706 0x26d6126827c9367)) (q (w 0xdfa4dbc5530a31 0x143c4cf437f8826 0x26ee1fc88449373 0x11d237dc6fb0b35) (w 0x93442b49bd86ca 0x27062528516937f 0x13524e1c4150ac1 0xd9e27384eb06ce))) (q (q (w 0x10d44e2c023061d 0x14042a184850906 0xe3c27549c790b6 0xd544a944c18982) (w 0x24ce1d4893286ab 0x239a486c5451219 0x84c37040038006 0xe6c19b83988dc3)) (q (w 0xe6e12589768733 0xcd2473c4a51309 0x9d24a9c40d0826 0x12ac3e34977830e) (w 0x151425d89c68f8f 0x13f427f885e930b 0x225242fc3f50a36 0x16c18b81010d9e))))) (q (q (q (q (w 0xd3c4e249c781a6 0x12ec4868483090a 0xe9c06683d6869f 0x1b3c35a49c9862e) (w 0x12a40d946cf81fe 0x273606986dc9397 0x402248c3170921 0xac0c749cf81a6)) (q (w 0x18c0ca81b4831f 0x3a406f800493a3 0x169c309843c93a7 0x275e18b83d693ab) (w 0x91606a824504e9 0x2862ac857b0141 0x5aa4ecc1c702d5 0x2e446d416b8b1a))) (q (q (w 0x37c054810c91b7 0x277606d800493b7 0x13824dec9bd08dd 0x26320f4c1e903e2) (w 0x484091820103be 0xf7a096c12d0e06 0x4aa0efc0350072 0xe2c19e412b829a)) (q (w 0x14141e541f18722 0x14342a285168403 0x238628688e08723 0xcd24c6c31b0929) (w 0x135427449df9312 0x140c0c8828089d3 0x22ae2a088ab09f2 0x27860b485650b25)))) (q (q (q (w 0x23324f1c8810d1d 0x34c36749e587d6 0xdd4189832a8d9f 0x9d427a849293cf) (w 0x27ae2d189e98c4e 0x78e0f181e1024d 0x27824f6c32307bd 0x278612a8257001e)) (q (w 0x28206cc55d01b1 0x10e42f940a18112 0x6443be49ef8876 0x27c6287827b04fe) (w 0xa424f9c3030eb5 0x9ca148c5010a0e 0x1dda4fac23d01a6 0x27408049f7830e))) (q (q (w 0x27ee2c5810093f3 0x9fa4fec4b10e1d 0xcaa483c27d120e 0x1d2c12a49ff862e) (w 0x16c4314a01834e 0x9d427b889490c7 0x281605981089407 0xf82503c0d507a9)) (q (w 0xa6c2d747378e6e 0x10543d24a09852a 0x18b618b862c9417 0x283618f80d710a1) (w 0x14c2507c13905d1 0x98a508c5210822 0x16c0d34a1389fe 0xf8c469810a942b)))))) (q (q (q (q (q (w 0x36604b80d8942f 0x6ae01b81ab0331 0x18b635f86270c59 0x1c3a021c0430645) (w 0x94c1754a19899e 0x1d0e3a189f484a7 0x97250dc6bf13ad 0x27439c4a1d82c6)) (q (w 0x22a645482ea8e73 0x4422f3c5e71131 0x1d3c0d34a1f80be 0xc8a510c2eb0e9f) (w 0x24c3ad403d807a 0x289611f82549447 0xeb412780ed1001 0x289e04a81009003))) (q (q (w 0x5fc13e4a29819a 0x28b602d83329457 0x6162d481850abd 0x2212517c21705c9) (w 0x28c622d845d081e 0x28ce14f821305c9 0x117a4bdc13912f5 0xd8421f4a358826)) (q (w 0xb40158a02946f 0x3043fd402d81a6 0x255627e89548ff7 0xa8a501c2c91325) (w 0x18b2151c5630b8e 0x1a450245c7830e 0x28e606b855e940b 0x1c3a506c18d1419)))) (q (q (q (w 0xdfe16482e306fe 0xb943bb819f04a9 0x67e2ec85a30ae6 0x1ffa51dc019061d) (w 0xc1c1de47ff849e 0x7460e884e2947b 0x1dda4b8c15312e1 0x27c2af4a3f82fe)) (q (w 0x12406881009483 0xd841ad84e09487 0x291e18f83d6948b 0x69202ac055034d) (w 0x4024ecc1a313b2 0xe7c1dd83d7064a 0xc1c189875a864b 0xacc2a782fe8eb7))) (q (q (w 0xb3c16981c28a9f 0x69a524c27f059f 0x1372525c009001e 0x9721acc35906be) (w 0x3621afc1650536 0x1d402240d9813e 0x106420885f2808b 0x289614c8a24949b)) (q (w 0x662527c4f10a61 0xc643ad4a518076 0x11c0d2475b8606 0x295606a83d694a7) (w 0xcba20dc3fd0835 0x1a3a52bc319009a 0x19c2405c6771016 0x241a52cc147029e))))) (q (q (q (q (w 0x3c413d4a5b8c96 0x297e16485ac94bb 0x66a530c99513c1 0x12fc2454a6380c6) (w 0x2752532c4a702e2 0x13b420080a5814a 0xb4438082f48803 0x222c0a782f894cf)) (q (w 0x29ae38082fc94d3 0x14da4c3c031130d 0x13c412a4a6d853a 0x27840e382e494df) (w 0xa6c2d64a7184aa 0x27434045ad852a 0x29bc29a46718ce2 0x291e06b8a468d03))) (q (q (w 0x2752537c1730c61 0x29ce1fe84150832 0x1253ac07700fd 0x29e60538a778166) (w 0x29ee110822d0385 0x48c03881170385 0x5a253ec779024e 0xb640e14a7f8b1a)) (q (w 0x1dc41dd42d985b6 0x18c60b686309503 0x1382096c1150259 0x45c5334a83899e) (w 0x18c38f41238246 0x4b606d812c8e3f 0xbfc533c22905a1 0x1c0443b492f925e)))) (q (q (q (w 0x27ca542c2b70552 0x26c16e49f3860e 0xb644c74a87812a 0xb6430081c2931f) (w 0x27c2af8a4c8c03 0x2a261dd83b7012e 0xcaa545c1cd02d1 0x87415a4a8d8682)) (q (w 0x1bbe37789d6951f 0x2a461e783f9134d 0x9624583550049 0x2a4628783b31521) (w 0x235a3dec7bd09c1 0x1a5a46bc0470276 0x1ee43184a938562 0x64413e82db05b2))) (q (q (w 0x29bc28782470f72 0x5c43e946318d06 0xeec3ea86ca8fa7 0x4ec4d846cb873e) (w 0x29be11081b89363 0x11d2487c90f1129 0x18341924a95872a 0x170c3788589152f)) (q (w 0x286c3284a998b7e 0x2a7630389d69537 0x212a447c061111d 0x131c0e1484b857e) (w 0x2a860fb8130953f 0x29ba551c0d513e5 0x18c0024a6f8956 0x9aa553c069154b))))))) (q (q (q (q (q (q (w 0x7d4554c0b50f72 0xe6c55381b9036a 0x23321cdc4a902e6 0x10e455148cd87ee) (w 0x1ab435789d70656 0x2a9e1cf8a47062e 0x20ea555c5d90c8d 0x27ec307483b8956)) (q (w 0xd4441d84ca93f7 0x121c24284ff03c2 0x12a4432826704d6 0x844d541e182e6) (w 0x402010c487090a 0x12540bf81b5008e 0x183c305858b0c56 0xc5c34780d3112a))) (q (q (w 0x2440b9839f0cee 0x12a40f0802108ee 0x99a0f0c3b302e6 0x20ee27d84ff0042) (w 0x14641fc854703c1 0x12a40b9883b0a3a 0xe6c31883cf0766 0xe6e115888e83c3)) (q (w 0x10ec1bc831d0e49 0x18c625789fc86f3 0x1a0a447c1d905fd 0x2aac17441e183c2) (w 0x24b61fb892c9357 0x257e1dd800b12bd 0x1d7a456c8ad0205 0x17a419849fd861e)))) (q (q (q (w 0x151c216894a9557 0xbe426382d09297 0x53c5428aad8a7a 0x1ad41ac8a72950b) (w 0x16dc35f864107ae 0x2752557c2570b62 0x19041eb86b506b2 0xe7c32886590d7e)) (q (w 0x14cc2788aae86b3 0x27414e839f06b2 0x7843d284110832 0x2abe485833486b3) (w 0x1ce4299830111a9 0x287446ac29d0d8e 0xa7430786070ae6 0xac4204a1d813a))) (q (q (w 0xcbc1bb84d91512 0x14cc29a83b50656 0x1b1c3788317053a 0x275c30585e90c0e) (w 0x23ac4f944d9873e 0x2ac636982569083 0x1bc431588eb1511 0x181c30584ed031a)) (q (w 0xc5c4eb84d90fc2 0x2102559c23d073e 0x13b4290818d0c56 0x136455987e10c16) (w 0x8f41cf831713ae 0x1c8c53044d9812e 0x1ad418989d49083 0x10442d886bf07ae))))) (q (q (q (q (w 0xe7c2b082570832 0x95444b8a0294c3 0x15cc363899504e6 0xa7430786070b46) (w 0x15cc5384a03847a 0x84c5224a718bb2 0x1afc32289e10f0a 0x17b42f187950ae6)) (q (w 0xcd41bb83130656 0x8f40ce8989076a 0x1ccc1924ab383c2 0x16c42dc86bf0b12) (w 0x275a55ac6bd064b 0x78c2654ab7943a 0x84243848506a2 0xd642968ab69573))) (q (q (w 0x1e942548451073e 0x21141fb867703c2 0x29821acc0c90952 0xd64347823d09b2) (w 0x78414e84510d52 0x1bf429943598192 0x121418084ad0776 0xb644f844d9890e)) (q (w 0x18a423b80a48a5b 0x287446a84d907a6 0x104420c809d073e 0xf4a052c3170f4a) (w 0x16c435f86270802 0x5c405284f104ae 0x106418b81ff0c02 0xfdc33b809d0f4a)))) (q (q (q (w 0xe7c422846908c2 0x78414e84a908a2 0x100642e83d2814b 0x2cc0538aa50221) (w 0x13661fb896902aa 0x27437ec0d31569 0x1a3c26c867710bb 0x78414e8359014a)) (q (w 0x1efa052c6ab0aa2 0x195407f43598276 0x1efe1ae8a7289b3 0x27bc4f386c10d69) (w 0x27c4c4855f12a6 0xfe246ac413012e 0x21141e783b301c6 0x1b0419549698952))) (q (q (w 0x287605286a48d83 0x262c23b817f1161 0x5c418084851396 0x12a41168a65097e) (w 0xb7c2ab83170a5a 0x22c609e8a0488ef 0x141a880690ec1 0x141c1278487090a)) (q (w 0xa7423b476193a2 0x78450e80a512d2 0x6d4537819a88ef 0x36c002806902ea) (w 0x12a416f855701c2 0x272e0fa819a92d3 0x25a24e8c1b9036a 0x282c33b8477014a)))))) (q (q (q (q (q (w 0x2102052c1e1143a 0x117c3ab861b0632 0x199c023813b0706 0x25c09e89370212) (w 0x1a3c11e85610122 0x210620a829d033a 0x2442f4880d0211 0xe7c4eb86dd0c16)) (q (w 0x21040f0480d862e 0x287450580a50cee 0x29635581e108ee 0x11de4f98953076d) (w 0xa6c17183790e1d 0x15cc1398257058e 0x1f84307818b0b46 0xde618b823d13ae))) (q (q (w 0x25a635f85e9154d 0x17fa50ec5b10b6e 0x1f7a2fcc5f912d2 0x25a604e8139062e) (w 0xbd2530c0a70009 0x14b43988229056a 0x299605286968e63 0x257a537c6a50aaa)) (q (w 0x158c2c681690026 0x1cc616a873092bf 0x6ea441c2931105 0x2742539c27503de) (w 0x20443564aa782ea 0x1dc454448118702 0x10ec21c83d113e6 0x38c33b4771873e)))) (q (q (q (w 0x76425487609513 0x27c413f822905ea 0x143c2a982d5028e 0x1d86544867714ca) (w 0x1403484a9154d 0x19dc4f8c0e101b6 0xe044064a898ec2 0x35c3b84aa7882a)) (q (w 0xe0455380d50ee3 0x20440f0868f028e 0x29bc20a8a65073e 0x1d843548a890cee) (w 0x2943728a650aa6 0x26ee25489ba8ec3 0x1a3c4fa88830d79 0x199c11a814b1376))) (q (q (w 0x15cc30d86a90bfa 0xee430186f10b46 0xe7c1e783b3082a 0x1b9404e80f708a2) (w 0x78453285530ec2 0x1cc2052ca6f014a 0xbbc4da45fd8282 0x86c45447318e02)) (q (w 0x11623b0c13500ae 0x11d2379c3b90de6 0xa7437e4883871e 0x22a634786fd813a) (w 0x225435a87bf0771 0x16c42dc86bf0e66 0x26d605289b88f7f 0x26ee33b80a51259))))) (q (q (q (q (w 0x1efa454c8a903c1 0x257a3dfc0d3073e 0x1c144fa827503de 0xc9454c82990542) (w 0x1a1411e80d310ba 0x6741cf89b51152 0x22a60f089bb013a 0x1b3c30883450835)) (q (w 0xb8c2d787e30d96 0xa5454c89f50592 0x1a34069885d0536 0x27445486951372) (w 0x7841cf84511376 0x5bc16c441b814a 0x32450189d68c23 0x27c04b839f1082))) (q (q (w 0x78414e84150ac2 0x1a56352868f0cee 0x282c34487bf0d79 0x78414e8695013a) (w 0x1aac34b89b50836 0x8de11b87a08837 0x1a5633b893d0d49 0x8de05282370835)) (q (w 0x1a5620d84a90d29 0x51c04b87711019 0x27c440885f90772 0x26e44f186a90702) (w 0x7841cf86770952 0x105411b841b014a 0xb142da42378d2a 0x2a6442e82730526)))) (q (q (q (w 0x12a44f1823d01a6 0x106c05281e1013a 0x43a052c6ab046e 0x1f3c3b24237808e) (w 0x5c411581b08837 0xcc22dac06b131e 0x14043e9402b8056 0xba234ac5411156)) (q (w 0xeda3b8c13b0436 0x10ec1cf89f311aa 0xaa3dfc0970872 0xc6430587e10bd2) (w 0x17e43df402b948e 0xe0411e839f0056 0x27cc54047bf83c2 0x1f4e06b80d507a2))) (q (q (w 0xb8c209840d1565 0x1864139845d08b2 0xac30786bf0b46 0xe0411e839f0d6a) (w 0x1172015c1e1012e 0x1864139825705c6 0x183c35f85a30ae6 0x5a23f1c23d0d6a)) (q (w 0x203612b82590536 0x1e141dc840d0eb5 0x16c42dc86bf0e66 0xc1c2ac858d101a) (w 0x17fc32084e28f0b 0x16a41db84b30426 0x157c4a98885066a 0x12ce04f80971312))))))))) (q (q (q (q (q (q (q (q (w 0x168c30d837f04e5 0x180c378829b052a 0xdfe11e83bb0e4e 0x29c40f482950965) (w 0x168c442823d04e2 0xedc2ff86410c06 0x12ca0f4c98912a6 0x7a60f482c70592)) (q (w 0x1dc2259c5f50d69 0x17d61c3813b0dee 0xcbc1be8051155d 0xeec2ff85e90656) (w 0xf44066839f13e6 0xc7c3f0472781a2 0xb243ae480d831a 0xb1c52f475d858e))) (q (q (w 0xaa41688a6a9083 0x22a60a3892f056e 0xab43bc8a7b12c5 0x22e453d8960855b) (w 0xab625384bb055a 0xb8c30785730d79 0x27436786b50966 0xa8a253c0d3047a)) (q (w 0x1a920e6c287039a 0xc3a143c0a50a8e 0xb042458695086a 0x12a40b884c71162) (w 0xecc33b80e30a5a 0x286c2c042a38d1e 0x4e404e839f01fe 0x14ac37281e10546)))) (q (q (q (w 0x10ec3938287014a 0x27429587c10872 0x78405282870546 0x35c4f981e88547) (w 0x10ec0ce80970f7e 0x1b9415187c10872 0xa1c1cf81e10a56 0xc0c1bc41e9814a)) (q (w 0x1b9421c87c106fe 0xa1c151843b0a56 0x7a41cf81e1014a 0x10ec0f483810fa6) (w 0x14ac15187c10872 0x7a60528287073e 0x24dc08488d70ccd 0x7a404880e3027a))) (q (q (w 0x14ac37287c10702 0x1a52151c0a5050e 0xb0420584a9098e 0xa8c071852d0dba) (w 0xa8e05286770d1e 0x8ac2da88750009 0x199c29680a700e2 0x4cc09d8109140a)) (q (w 0x1864198845d008e 0x1ab430586bf0bd2 0xe0415180c9062e 0x1b943e086770d1e) (w 0xa1c052852b073e 0x7a401542a383d2 0xa1c29586e50f82 0x228a015c0a50546))))) (q (q (q (q (w 0x42433380470276 0x7a401580c9126e 0x1b9433b8381027a 0xa1c052852b0f82) (w 0xed4408402b8122 0x14ac1cf87c103d2 0xae01580a5050e 0xb744f3895308b1)) (q (w 0x1bc400585e90c36 0xeec395841b0bfe 0x1f8c06a80d7073e 0x35c06a87850702) (w 0x1f041c0802b0fc6 0xe7c151823d0dca 0x29429581e1033a 0x1a3a005c1e9050e))) (q (q (w 0x2942a384a71522 0x7840f4800b01ee 0x2c37180a48017 0x2c4dc868e8017) (w 0x1a9449686768057 0x199c064893683d3 0x1aa440883590f7e 0x14f442d840b095a)) (q (w 0x2444cf84f90a7e 0xac33b81e9073e 0xcf2143c0a50016 0xab4151c423086a) (w 0x1a418742ad8d9a 0x58c477877513a2 0x1aa41c08a1d04aa 0x12a41438293055a)))) (q (q (q (w 0x9b41d980910e3e 0x13ec27c823d027a 0xac0f48677133e 0xa1e0f080a50016) (w 0x28741dd878104b1 0xab435483810bf2 0x13e427d82870952 0x2c0f4823d133e)) (q (w 0xe7c0f0802b014a 0x121c18086ca83d3 0x14fc0b182e30a02 0xa4c254870513ea) (w 0x10b442e83251532 0x25a435280d3013a 0x2940f0802b03d2 0x22a434b402b8016))) (q (q (w 0xbe2052c6770016 0x13e454241e985a2 0x58c48f4287933e 0x404382817f008e) (w 0x168c2c5857304ea 0x2741cf83d50c1e 0xbe2156c0d3047a 0xb8e0a087a114ce)) (q (w 0xc5c4e684550fbd 0x1a3a156c09d055a 0xecc15683f90e26 0xab622880f7079e) (w 0xb8a1acc3f90e25 0x1cec4cf43798572 0x273442e840b0526 0x78400580a5013a)))))) (q (q (q (q (q (w 0xa1c1ac868886ff 0x3dc0f082ad06fe 0xecc1e7800b014a 0x1a1433d8880814b) (w 0x2c1bf819d014a 0x78606b880c814b 0xf4a143c2b910a5 0xf3c3d142ad8c1a)) (q (w 0xdfe1c1886686b3 0x170c18189ef0559 0x7843bb83b70abe 0xe7c11e81870bf2) (w 0x1aa41c0888b062e 0x7dc38e840b120a 0x1d040a982f9058a 0x27c33f86a50572))) (q (q (w 0x1e9a156c8cd012e 0x294156441b80b2 0x14f40eb81e8855b 0x13e415c874102a6) (w 0x17e444542ad855a 0x7dc38e840b0772 0xe7c3a0815305f2 0x241435482b90702)) (q (w 0x129e15688cd0d4a 0xbf435f81f90801 0x21f412b82d10b62 0x51c5568293056e) (w 0x8f40c387e10192 0x143c33f868f062e 0x19dc15684a709f2 0xab634b80a5073e)))) (q (q (q (w 0x9ac132850311f1 0x129e15e82d08803 0x12ce41881071559 0x100628c84010d05) (w 0x10042dac2b30d05 0x183637f86828803 0xbe2200c5b50802 0xacc52c854f094e)) (q (w 0xacc41883f908a2 0x20ba253c3cf0cd2 0xaf40e185270492 0xbe417f81f70d06) (w 0x237c08385b50a32 0x13e42598682820f 0x100425382b9020e 0x41e34b82ad0766))) (q (q (w 0x41a156c6411349 0x2672083c52b0dca 0xfe428d4401826e 0x41c07b83cf0766) (w 0x1ad2253c4510a92 0x2a644bb44b393f6 0x153e04e80d3047a 0x8ba334c9fb13ad)) (q (w 0x52c32482fd0552 0x16c33442a985aa 0x6040b281ba8c93 0x9d4139885d0e0a) (w 0x34c11e8a99064a 0xacc132467b813a 0x9aa344c5030d06 0x14f4341851908fa))))) (q (q (q (q (w 0xae404886890a92 0x10043ed81a08d13 0x244101866710d2 0x284c132885b02c6) (w 0x61c33d86830566 0x13fc287867f0d1e 0x41c05284a709f2 0x19ec08342038a92)) (q (w 0x21f40fa8876894f 0x222c534827b056e 0x1a3c02d86690192 0x129c33dc5490d4a) (w 0x80c083839f013a 0x34c3448648894f 0x19262538107073e 0xe7c32486890cf5))) (q (q (w 0x41e2538203020e 0x41c27c82870d49 0x296052867f0406 0x1de2083c115023d) (w 0xe7c334411f83ce 0x1a5a101c05b013a 0x53c23740a5814a 0x29424d87c8850f)) (q (w 0x192649580a4894f 0x151433dc49d0d25 0x129e25380a50c92 0x126c24e834f0cf9) (w 0x15241ac851e8c93 0xecc25086491152 0x129c27d80a50936 0xfdc35143598a92)))) (q (q (q (w 0x147c24e834f0ce6 0x29424d83b306b2 0xd662a484a709f6 0x123417c81330fbd) (w 0x27d413a8293058a 0x8f454c832504ae 0x1a2a192c09d01a6 0xecc192834f093a)) (q (w 0x126c2a4850f09f6 0xc9605284a706b2 0xacc42d849d0cf9 0xd662a484f90cf2) (w 0x2941ac854906f1 0x129c05284a1064a 0x126c1a7867a864b 0xecc25384fb064a))) (q (q (w 0x1c040db40a5814a 0x1c1454586bc864b 0x195412e43598b1a 0x123610a874e86f3) (w 0x70a253c4230a7d 0x89c41b46498986 0x19ee4df81c28cf3 0x13e427d898310b5)) (q (w 0x241425285450976 0x149421185408cfb 0x1a5625289848d13 0x442351c44908d5) (w 0x15942d646b581c6 0x1b3e2938a9e8d97 0x150426382d90cf5 0x34402484b28cf7))))))) (q (q (q (q (q (q (w 0x12602481028967 0x18ee1cf88e30c75 0x183c25c857306bd 0x1ab42668413081a) (w 0x2941cf852b1022 0x138631d84e309c2 0x1aa42518381042e 0xed4360463b814a)) (q (w 0xe7c40883170d5a 0x1aa425186c18702 0x4e43e6463b8c76 0x202c08d87028dc7) (w 0xcf40cc803700fa 0x1a2428184350502 0x1804263853d0a86 0x9b428780e303fe))) (q (q (w 0x1f633b813d086e 0x7843f08aa30775 0xe7c11e81870bf2 0x7fc3bc411b862e) (w 0x1f634780e300fa 0x1b8c33b813d0236 0x10e421d8437062e 0x66605283810946)) (q (w 0x17e40f0898908ed 0x11de04b839f047a 0x10dc33b813d00fa 0x66404e84390876) (w 0x18ec35484a30702 0x66611f870e80fb 0x150a03ec07d0cfd 0x14f63bc853f0d9e)))) (q (q (q (w 0x28a42f88295109d 0x85c02d84b3104e 0x15cc1af859d0b16 0x1bc41dd83070c1e) (w 0xe7c18b83d30c0e 0x95c06a86ca8967 0x1a3c11e856f01ae 0xc1c259867711a2)) (q (w 0x181c2b986f10776 0x2941cf83d30c1e 0x50c0ff44b3862e 0x153c334868f0192) (w 0x12cc21b839f00b6 0x1a94216853d03ce 0x19da2a7c6a900fa 0x12cc21b854f1242))) (q (q (w 0x1a94216853d03ce 0x294a0f3c6a900fa 0x324307810b0b3a 0x61c21b879107a6) (w 0x10b4347846f047a 0x19dc1fb88d102aa 0xc5c0f38091013a 0x1aa435284a3042e)) (q (w 0x19fc03e80a5073e 0x79e18b86e280fb 0x29410b84a309c1 0xc0c25c44b38702) (w 0x17a4320832b09c6 0xba4281899889c3 0x1b5c20584550cf6 0x71427085d50bfe))))) (q (q (q (q (w 0x38c0ff87790c02 0x10e408d813d0d1e 0xc5c25984370876 0x85c25181e70cee) (w 0x29429587c10702 0x277a08dc5470d4a 0x104c2068a5713ce 0x1343d341e7876a)) (q (w 0x10ec21c89f30eb6 0x18840f383b708b2 0x18fc32286f10ea6 0xe04251839f0c7a) (w 0x36450d41e7812e 0x1e6c3d381890bc6 0x11dc09e880b008e 0xc5c36084cd0872))) (q (q (w 0x27433b81e7134a 0x85c1c0811b0122 0xe7c3e086a50946 0x1f42a380a50a56) (w 0x36610685ac80fb 0x19f4341807d0cfd 0x46e3cb876480fb 0x25620f3c0091496)) (q (w 0x133450c44778bce 0x4ec37b82ea8967 0x153e0b2825489c3 0x27920d5c1f50355) (w 0x152c260456f8a1a 0x152e28887368983 0x48a1a7c4a5069d 0xafc38a41238282)))) (q (q (q (w 0x9ac21988f68bcf 0x147a2f8c2bf0186 0xfc427e83c508f6 0x20e427c84270a76) (w 0x4fc1cd45f98a8e 0x4b6053812c8737 0x273a31dc7790cf5 0xb6443d463d80b6)) (q (w 0x1dfc15d85e7000a 0x13ec1a745e780fa 0x8ec407434f920a 0x2d40a882650212) (w 0x11c02c8667057e 0xc5c0c386a50f36 0x271c33b834f0d52 0x18fe1d9839f014a))) (q (q (w 0x3242ce89730349 0x61c36b86dd0c06 0xe7c4e386770942 0x11bc26286d08cd3) (w 0x19a229dc53b137a 0x13e40a4853b0816 0x18fc2a388cd07ee 0x19dc1a786a9042e)) (q (w 0xecc33f868f138e 0x1f42f380a5073e 0x179e0bb82d88a77 0x192231fc3b3069d) (w 0x1de429f85430a4e 0x192624e86a88a4f 0x2941d9802b069e 0x41229dc53b0057)))))) (q (q (q (q (q (w 0x1802334c13500ae 0x1252300c2d910de 0x127c0d0462f8c5e 0x15d62ba85808cf7) (w 0x1cba33ec16704b1 0x13d43f046898122 0x682360c0d3121e 0x1a520d0c2750b7a)) (q (w 0x19322dec2bf0766 0x22b42c583b50c4a 0x128c02d83810206 0x1a3c069867f0d52) (w 0x19dc05281390b7a 0x14ec03e86a50d12 0x58c11d81a08b7b 0x68615f884b04ca))) (q (q (w 0x24428780e30acd 0x1a262de853b00fa 0x14c18b81870f35 0x35c12880f70142) (w 0x286052867f0d1e 0x28434781870341 0x18fc35484a3042e 0x1a9405280910cfe)) (q (w 0x14ec2de807d0d12 0xe1c37a87708143 0x19408540a58276 0x1c6c15f884c80cb) (w 0x50c23841a18122 0x2840d0853a88e3 0x2a84147407d80fa 0xae015807c8143)))) (q (q (q (w 0x1f6109820d0b5d 0x68627d850704fd 0x3fa147c4d904b1 0xe2c23644d98d72) (w 0x10be217833c8717 0x1ef422e441f883e 0x16be35880fe8a77 0xf322dec4331249)) (q (w 0x88c38e463f803e 0x364174468985f6 0x30409340d985ce 0x1e409846b180de) (w 0xd9404246b98892 0x70a042c0790262 0x2aac2c341f783ee 0x19a402b838506cb))) (q (q (w 0x1b4611f82568d9f 0xa6c12e81c705d5 0x1b5e185833c838f 0xdcc23388170665) (w 0x12c18c86ba8def 0x12606880488633 0x264a18cc0d10631 0x94c0d3471b82ca)) (q (w 0x16242cf85d704a7 0x1c7610b81030b0e 0x1c7238dc23d0e35 0x70a38ec05b0946) (w 0x1674129471f8992 0xf4422e42538bb2 0x94c2f686250f52 0xe0409c82170e3a))))) (q (q (q (q (w 0x28a1e8c4a300b6 0x952051c5590af6 0x281a12ac0a3001e 0x4fc53e457b874e) (w 0x128c00881e68e3b 0x22604480a28023 0x2232040c0750101 0x3c05141e781ae)) (q (w 0x95612a89148e4f 0x1cae0d3874b04b9 0x44408680470122 0x1cde23081308e5f) (w 0xb1439dc5a313ed 0x1d2e42f851e8e83 0x1d3e07f86551229 0x2ac2329c65301fd))) (q (q (w 0x160c2c087230d7e 0xe74165475b81fe 0xb2e36983d504ae 0x21409484070261) (w 0xfd446f408580ee 0xd961b2810487ab 0x246a1bcc3790209 0x1f2c19844078866)) (q (w 0x9d4279862e8da7 0xfd43a5462f8fc2 0x1b0427b862e8e97 0x1dc605e82648d83) (w 0x1b021c6c38d0cc5 0x1b060c3866381a6 0x1dd60c383170cc5 0x18f23bbc3f50e25)))) (q (q (q (w 0xfd428f463d8fda 0x1a8e1c486a28eff 0x27ba3c0c4a10ee9 0x4a23c2c45b06f6) (w 0x89c0e141298516 0xb9c1098840844f 0x17c084428b85d6 0x1e5e027890a8f23)) (q (w 0xa122eec5590bb9 0xdec19a41ab8356 0x1e8e06a8a38850b 0xcc4195800d0611) (w 0x1ef42ef89ee8f7b 0x15741d38a548f7f 0xcc4006805d0aee 0x1f2618b8a0d0656))) (q (q (w 0xb723e5c00f02d1 0x1216ec0990126 0x222c2dd47cd80ea 0xc5c3db45bb8cce) (w 0x15943d188c68f6f 0x1f4e16388410b52 0xf623edc0ab1549 0x14419747df863e)) (q (w 0x2754309855d060a 0xf641d28361087a 0x34c50688951056 0x1afc4e483170c4e) (w 0x15610c80548fc7 0x1b8a3f6c2350fcd 0x14e41e3480b87a2 0xfd428e84fd0dfe)))))))) (q (q (q (q (q (q (q (w 0x11c49d40bd817a 0x203e0ad8916901b 0xf12021c0430a95 0x1d441dc454b8dae) (w 0x6060c081848ea3 0xe2a0c2c4ad0a65 0x128c4d2438b8892 0xd1e1a384b68893)) (q (w 0xbf240bc13b08b9 0x215a0dbc1b70a2a 0x2a5a417c4f909fe 0x1ca2418c5890e66) (w 0x150a394c167060e 0x208a15bc4c3056e 0xd8c19e42198432 0x41400683bc86c7))) (q (q (w 0x1bc4312858b0136 0x12744ff44c38c36 0x213625889e0906f 0x26081800901fd) (w 0x214e0c6831f0cc5 0x4e4107829f1441 0xa7e150854e841f 0x153e0bd88650fe1)) (q (w 0xee4014800d0c9d 0x193e07f8105077a 0x18c232fc0e30cbd 0xb92291c5230a42) (w 0x1c2422442e5853a 0xc5c4034449893e 0x201e15a82f88e13 0x154c389485782b6)))) (q (q (q (w 0x217609a86e690b7 0x58c27881850915 0x61614e825d04ae 0x13a619b834909d1) (w 0x29021a2c3451519 0xe8c1dc485f812e 0x116421b83dc90cf 0x154c43c486f8622)) (q (w 0x21de4d589a490eb 0x21f618184af0d6d 0x220609c82171135 0x9ce139857f141d) (w 0xf323ecc7d91129 0x53c239488d8852 0xd2e1a5846e912b 0x226e10d813505d5))) (q (q (w 0x1cd61f680e50e69 0x21f2451c4110a69 0x26c2b2487d8832 0x14543af48a9812a) (w 0x22c602d89f89157 0x1c8617c872105fd 0x223245cc41508b1 0x110402043f387e6)) (q (w 0x110627783d68083 0xe7c1db876f106d 0x231e0578004876f 0x250c45d83e91232) (w 0x105434f88cd8752 0x17c00248d58816 0x238e049855c91af 0x1f661cf87d90d79))))) (q (q (q (q (w 0x143c38387750d1d 0x23de321826a8eeb 0x96c27884f71041 0x4ec373425b8ae2) (w 0x1c8c36386808ae3 0x1b9e27685348d03 0x1d2c05e847f129d 0x23dc28e40bd87ea)) (q (w 0x1dc437f88218a12 0x11942ab48f987ea 0x1425288ed05e6 0xfd427e83ad0a3a) (w 0x11c40a81a285e7 0xc5c0c388cf021e 0x25bc25087070d1e 0x266c180847f0a3a))) (q (q (w 0xfd40b1817b05e6 0x23e43a5867f017a 0x13f423f851c817b 0xfd405e83c7079a) (w 0x1a0c34f870d02e6 0xbce47f852c817b 0x22320b9c1730d05 0xfc428e846588fe)) (q (w 0x1c3609c8a928a5b 0x14b61f889550a59 0x146c28f84fd0c85 0x1c3429686a48a37) (w 0x1d8c50a452d84c2 0x127c44482170ba6 0x15542a886970d52 0x19dc0b183f10a36)))) (q (q (q (w 0xac44d6451b8cfe 0xf3427e85390a3a 0x12843ba45398792 0x19fc29c847f0a3a) (w 0x98433b852d0a36 0x153c47f451b8526 0xc5c360868f0ace 0x145428986a10942)) (q (w 0x19dc33f851b07d2 0x1dec47f451384c2 0xc5c360868f0ace 0x1a8425087750942) (w 0x98412f85130f62 0x21ea12fc67f0cee 0x1f0c38b80050bce 0x128418b86c10d1e))) (q (q (w 0x98633f83e90d42 0x117a140c8ff0501 0x146e1bd8513882e 0xd9a130c2610ced) (w 0xd9e0de81d303ba 0x30c37f882104c9 0x97c130869f0d06 0x1a7c34180bd02e6)) (q (w 0x97e3c0868e817b 0x1fe428e86a10a1e 0x14b63c0870684c3 0xea429cc7810d41) (w 0x14b41f8897f0c86 0xa7450045e78cfe 0x1aa435582170946 0x15542a885470d2e)))))) (q (q (q (q (q (w 0x61c37d81a28d83 0x25fc2f3849b0122 0x58c11e852d0d82 0x1c4a2f3c67f00b6) (w 0xa7439546fb87e2 0x1aa435582170946 0x15542a885470d2e 0x19fc0b180910df6)) (q (w 0x11b421b82ca8df7 0x22ec37b81330d42 0x974205888901f2 0x1a0435f87950baa) (w 0x16642d0859f0e46 0x128c14e81a70b36 0x1a5c35486ab042e 0xfc42aa85510a8e))) (q (q (w 0x11944bf42cb80b6 0x1a3c28786fb0596 0x19fc0b1805b0bce 0x1aaa165c67707e2) (w 0x61c3f744658866 0x143c383868f01a6 0x24cc1b5833c8bcf 0x324210843107c6)) (q (w 0x1bde1d481390206 0xe0437dc86f0f4d 0x1bdc34b885b0d52 0x102c2c185e50c36) (w 0x1bfe1d4850f00b6 0x11e40df84050a15 0x7c12c817d0476 0x237c28e86430122)))) (q (q (q (w 0x143c12881630d2e 0x1aac14e8680837f 0x1c8c0df84058866 0x102c0b183a90dfe) (w 0xb2c35286770cfe 0x1016205840488f3 0x5f40de888b120d 0x9f2285c50f04da)) (q (w 0x5e416789070e92 0x1a04149850b0a1e 0x6fc38985090dca 0x58c39184050d2e) (w 0x1e9a0bcc40b04a2 0x6fe42d86a9062e 0x3442af878508bd 0x41408187f70126))) (q (q (w 0x186c0df86970272 0x1a840bc85830bca 0x19fc02d840b08f2 0x5e616586a50cee) (w 0x1bdc08180d30d41 0x6fe09c84050b06 0x11e633f87810ced 0x604180811b0345)) (q (w 0x24404980990792 0x1a044ca82590532 0x128c11e805b0e46 0x179430d86fa8237) (w 0xea402d83810236 0x6062a989c08237 0x1aa4205811b08c9 0x1a5c23c86a10302))))) (q (q (q (q (w 0x5e4347852d037e 0x19dc33f816300b6 0x17b208dc2cb0d4a 0x2441808765127e) (w 0x58c1d488bb078a 0x18f20bcc4a300b6 0x76c49a41bf847a 0xc044c088ad03b2)) (q (w 0x34c0df8091079a 0x58c11e81790d42 0xe0402d811b04a2 0x19fc16586a50946) (w 0x142c34b41798cee 0x24400f85091102 0x58c23f83cd078a 0x6fe33f84a300b6))) (q (q (w 0x982232c3d11101 0xb2c3528251037e 0x5e434786770cfe 0x8c31f411b8236) (w 0x4e414e837882f3 0x1aa42528260837f 0x46e33b867f0236 0xbdc0d085150905)) (q (w 0x1f0429e42619116 0x1a5c37181bf0d56 0xc5c34788ff04c2 0x74c0ee81d90f02) (w 0xf041e1817d037a 0x9440b18091003e 0xfa435082cb0d4a 0x98633f867700b6)))) (q (q (q (w 0x1aa417bc4a506cd 0x18e435581bf07a2 0x7640ee805b02c6 0xb142e8897a86cf) (w 0x1f0410081a1080a 0xd9c28a880b0906 0x1e0418b868f11fe 0x19dc1f486a102c6)) (q (w 0x176442e43c183ba 0x1edc09f85ed0cce 0x1a5c14e86770942 0x119625184648787) (w 0x1a5c35283c30f82 0x49c1b3867700b6 0x76c1e08301077e 0x1a94128817d03b2))) (q (q (w 0x9841f486a10596 0x19fc33b81630d2e 0xf06246885c86cf 0xf041e1c8b70ccd) (w 0x120c25e833d0942 0x16c1e582010756 0xeae252830d0cee 0x174419e85710785)) (q (w 0xeac20284210862 0x6fc14e83d10d52 0x6fe33b805b0d4a 0x239c02d84650d51) (w 0x6c0df86ab0866 0x1a941288367002e 0x9841f486a10596 0x19fc33b81630d2e))))))) (q (q (q (q (q (q (w 0x21c1b4807e837f 0x21d4354436782ae 0x1b0c31285e70f12 0xbe21b4c5810b16) (w 0x5040d088751156 0x34c347888b0a1e 0xa4c1b481030192 0x1a0430d436980b6)) (q (w 0x195408143ab8f12 0x21d21e0c0d30eda 0xf0434783c38a1e 0x16c1b483ab0d52) (w 0x28ac0d143698d56 0x1a043af859b0a0e 0x20cc35485150946 0x1aac28782d510ea))) (q (q (w 0x1d7c08b82908757 0x20cc14985151222 0x222c3ba83ab10ea 0x199c3c084a10d1e) (w 0x10cc2188369026e 0x1a940b1840b077e 0x16c1f486a10596 0x45e0df867f0cee)) (q (w 0x21d432585150ed5 0x5042b4890711fe 0x14243c0868f1116 0x19fc1e5820109fa) (w 0xa461f486a10cee 0x26040ec81db0fe9 0x12f424142918522 0x88c15a4369894a)))) (q (q (q (w 0x199c0ab86b1010e 0x5c00d84ad0c46 0x58c49184830e8e 0x19fc35484a30d4a) (w 0x222c0a08a5a8757 0xeac28a87810d1e 0x80427e850906d2 0xa4419b830b0796)) (q (w 0xfa435086770cfe 0x6fc13082cb04a2 0x1543334261822e 0x1e9c2f682a90b3a) (w 0x1aa43c083170d1e 0x9842a4890d0942 0x1a8402d81bf022e 0xb2c352811b07d2))) (q (q (w 0x15633f81630cee 0x5f40e981d91341 0x1dfc27e86430176 0x45e1fa825112d6) (w 0x46e1d486430ff1 0x233c2ce82370345 0xcac34785ed030e 0xc0418b838112de)) (q (w 0x127c0b183c90c86 0x46e1fa811b0d42 0xeb4002814711d9 0x46e1fa867f0236) (w 0x2dc08d80171251 0xfd408b85530d52 0x5f40e9888e822f 0x15540b0896b10fe))))) (q (q (q (q (w 0x45c352411b87ea 0x155a08bc2510236 0x46e22884d70866 0x1f0414e86811539) (w 0x3244b586a10236 0x102c27e839d0752 0x8c0bc83c9021e 0xfd40b180bb002e)) (q (w 0x1c8c3b6411b8d2e 0x68c3e0859b053a 0x210a0b0c1870f36 0x25bc321850911b2) (w 0x11c0b0868f0a1e 0x58c18b88cf021e 0x19fc08b86970236 0x2dc25086a107ea))) (q (q (w 0x100c21741618cfe 0x12941b583c50aae 0x1fe41f1893308fe 0xfd44e983a90a1a) (w 0x45c08d845102c2 0x1db410b874c82c3 0x129414e81870d52 0x147c36f868f0936)) (q (w 0x7740ec81610eee 0x9440b1811b02fa 0x45c34b83f50cfe 0xa7431c86aa8237) (w 0x5840b1876c82c3 0x9440be81dd03b2 0x19ea0b0c1170d2e 0xbdc35481bf842e)))) (q (q (q (w 0x61c0b085b70b3e 0x45c34b867f02c6 0x1f320b0c25102fa 0x514085807f0156) (w 0x98614e86f8846f 0xa461c186f50ae1 0xaa60c383170c5d 0x11c02c82370ccd)) (q (w 0x233c0e981db0d82 0x58c0bc817d02c2 0x1a941fa867f04a2 0x1a94214823d0236) (w 0x21cc0bc41618236 0x1cba0e9c0bb002e 0x85c0e9873f0292 0x154424d829d0d52))) (q (q (w 0x23443bb896f0d56 0xfd433f81630d1e 0x46c35281170d2e 0x46e10b82e4822f) (w 0x15602a8161022d 0x233c08887db0219 0x2ec00b8112822f 0x5861fa8149022e)) (q (w 0xc0418b840b0b89 0x4cc3838383078e 0x199c1d680ab1322 0x1ac00281171006) (w 0x11c0318017035e 0x8c467411787ea 0x13f405b810f0792 0x1a9408b83f51006)))))) (q (q (q (q (q (w 0x43e02a84a902c2 0xa4c14e81230d2d 0x14d420b89ee822f 0x19742af844107b2) (w 0x16c42b9804b0d7e 0x1aac08b876d0782 0x58c1e5848107ca 0x45e0b880d309fa)) (q (w 0x1afc32e84410a61 0x1a5a091c5b10ae6 0x1db4149829d05c6 0x120c35584ad0246) (w 0x45c20583bf0866 0x26406984fb02c6 0x1a9414780910126 0xc5c254851f07e2))) (q (q (w 0x1a3c069823d02c6 0x45e33b87070a1e 0x48e140861104f9 0x58621d83750e49) (w 0x12c0c685750205 0x18ac0f68498831b 0x9e42e0827309e6 0x34c0c588c50592)) (q (w 0x45e08b899e835f 0x4dc34b88330ccd 0x13f441c41d38272 0x110c19e8349078a) (w 0x4cc2378475137a 0x10a40e986a507e2 0xb8a0e9c1d30d4a 0x45a0edc7a1151e)))) (q (q (q (w 0x1b5208bc67703a6 0xa842c086c314e6 0x8f406983c10206 0x1a84398868f00ae) (w 0xbbc3fc8667105e 0x8d40d482f10e02 0x1a5c33b8163035a 0x5c416841a9822e)) (q (w 0x288a0d6c14105ea 0x10ec07f8009005a 0x235435080d30782 0x1b2422e840f086e) (w 0x1afc36183810f12 0x16e431085890b62 0x14241e441d38eda 0x8c00f8123036e))) (q (q (w 0x143c1798191002e 0xbb415a81d30d1e 0x6a40d6829303b2 0x1a9433b81630282) (w 0x1a5c2a986a90aaa 0x1dc489401f822e 0x16ec2fe82b511fe 0x48e33382350d1e)) (q (w 0xb4403b82b50fd9 0x5c00d816f00fe 0x2bc083401b846a 0x134a03fc39b000a) (w 0x1408a812f06de 0x5fc192820500c2 0x16c406986c304ea 0x1fe43b680770d42))))) (q (q (q (q (w 0x12a414982a7056a 0x6c03f82d10fda 0x199c11a8123047a 0x1a9400f8133026e) (w 0x1a5c37285550aa6 0x43c08b867702c6 0x12743f1401b80aa 0x12a43fc86a1003f)) (q (w 0x1db42d885b70bd2 0x1fc14e82f30d1e 0x151c0bc86a90d56 0x199c1f884290aa2) (w 0x4cc09c81350d4a 0x17a400f407f82c6 0x1a843b685b10b6e 0x12a442287f90d1e))) (q (q (w 0x1aac14e86a507e2 0x1a942a885470d52 0x7e33b811702c6 0x41e07780f30009) (w 0x1f0429984ef13ad 0x15943e9828b0396 0xbac016c093005a 0x197407f81030012)) (q (w 0x1b0c35f85890ba2 0x16c42dc87230ae6 0x1a843a182c90eda 0x8f433b80c9020e) (w 0x40c004802c8247 0x1b0c11e80d301fe 0x16e42c485b10d7e 0xbac0f585730cba)))) (q (q (w 0x1db439185d105ce 0x10c41e240098cee 0x112c19e86d7005b 0xfa41d48933089a) (w 0x58c09180090d42 0x6c33b811700fe 0x5c4179868f021e 0x1a7c05e805502ea)) (w 0x48e22686d68013 0x41c4998773078a 0x41e21983e90752 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099287204209620992004),(1,118761685434515),(4,11073650748),(5,1157518019946799189),(8,4169401036213244305413),(13,117109061845045),(15,64381535637153425224376373),(16,1044959372592316565),(18,623994323909180582197724250245),(21,16979255381),(22,972894631594926276),(24,1612345847780139015),(30,13826056335),(32,74357239927539943622721671),(33,67103352950438944660971670),(34,7305658333200229924999),(36,10330568516987066195975),(42,117109263999029),(50,65287897906426778783719557),(62,1842034374364053553),(63,636365561728322566891732475929),(64,7674566190327542120583),(66,4543789646985258791548578461524104),(68,3099161103420054618116),(69,12544200348019135275027),(71,14429888659),(80,67102467358088673363148942),(81,3099161102320341663748),(82,4169401060404111065105),(86,12147925126),(94,11073650740),(108,122113314206227216940310560),(110,100615582834820),(131,139102651064452),(135,117109062574133),(139,9445692325379727097909),(141,96718677764131257546350633),(143,16980090927),(145,1004422578101199045),(148,7010614031154278482062),(149,8302034716959037333646),(150,999920074293977235),(176,3579060206902641426454),(181,1747425245675167748),(185,11342749748),(192,135256105222337),(194,940927525705171359821822599188),(198,2029367045683283148807),(199,10846928735012546469897),(204,27203708975707367282163756),(207,1072075721353374567144484126761),(208,124807321936022),(213,74355948493304304097214601),(215,240186664340777326050021859353),(221,288265014862004268),(223,10920981434130827100196),(227,96725429056282854917668884),(230,4575080795294830805029),(232,111225344837124888237309997),(237,17181450409),(239,999917878961578119),(240,391858251249369095),(241,1067474069577007252),(242,71333560125763488272449669),(243,11437373169107428777991),(244,1153027620096802976),(248,123709689569425),(251,105015844151468),(255,999899734335553686),(256,1022438075987951764),(257,3210116303933598277654),(260,1819489987478298665),(263,2535558721303479567159450793091080),(268,34153667208281698072690705),(275,1085469776657350801),(279,106115355779217),(280,1153054008711544992),(290,1396163716931960851),(297,8782540869556344792471200375939080),(298,6247190149987231109247751772323846),(301,37782326446705681499455508),(303,100061396934681),(304,37781330218939061262123040),(317,104465886920854),(321,13023869716791220813832),(322,1837521980321570894),(323,9445746397716005191873),(325,122113314206227216806109216),(327,16020111946448387969302548),(328,29319845619331283923763217),(335,11363757328498919055401),(337,16980353230),(338,106115557138606),(340,3837314610739093512214),(342,15680241429891131383856),(343,12987070831177568526368),(346,12953559214),(347,9445872508950931841197),(349,12282405037),(350,1153060604975915181),(353,9298023808193998979227),(359,106115691372716),(360,12953575596),(364,12819292332),(366,1842001386330562566),(377,100616858050692),(396,423386195876323335),(400,74357129229057803783684231),(403,37782510954693660795961382),(410,224306412503116),(418,1477237858623922246),(419,1639371844329447468),(421,77379554490087315038904480),(422,127558517137613),(423,16980517076),(426,138554573168781),(428,960734560909759639418044620804),(431,11363487112520941248532),(433,119860794851527),(434,31435023104301719850483720),(435,7637821338010592051336),(444,18135842811238431282331656),(447,12101532540045590077457),(453,8302025743848468381841),(454,8892339564757392293904),(456,1139543212446908631),(459,594278926303732231058777817224),(460,131956429430928),(475,4169378539658537467972),(481,16174817463),(490,1139545959950721177),(495,999917878962077846),(498,1153060609405583580),(499,1139529467276443801),(505,1013427027301310612),(511,1531276106215890964),(512,10330613552982870097937),(515,1153060609606721729),(516,9224385468831423414426),(525,12101573072442370629649),(527,139103053717710),(533,9445746394416664912032),(543,427891448395448396),(544,1540298698364862486),(548,34156213124697140270276646),(568,1153045214564942032),(569,9445746394417134698656),(571,279807698175818438218552254489),(580,138004548583588),(584,1612349146718290007),(595,1153060609606770876),(601,4169464109700120789036),(604,4575283472122610548780),(608,9335137996365679403184),(609,13023815693936053395461),(620,28412966809682178847457300),(624,29319919473864323226796049),(628,72846488539932025398100142),(649,12987070831176628936736),(653,1585335794821341216),(657,4612240023311276949550),(659,1153060609002799278),(660,7674638264415596716172),(662,135793377353753),(665,14020088513050138124341),(668,117651435495449),(669,279807698175895012607363776544),(670,140754468700334),(677,8117549295912521187534),(679,1044952223686230149),(684,213856219611140),(685,9298267030614913581248),(686,216055242866692),(687,218254266122244),(688,4612100396326377136148),(689,213858904293420),(690,222652312633348),(691,1107986125795016852),(693,15385147558008749203476),(694,1153027620096827559),(695,16980386007),(697,3547445),(700,3350793),(701,1540282755446136851),(702,13208337185018053320745),(703,2629943),(706,3449113),(708,3514649),(709,3547417),(711,3219749),(712,3252517),(715,3252519),(718,3547433),(719,3481897),(721,3547447),(722,216057927548972),(723,216060075294796),(724,217707194990636),(725,222657145061452),(726,1819489987679658030),(727,1589788262325731348),(729,13023964316573926596628),(730,139101174472756),(734,1153060608667197633),(739,15237479030928221593641),(741,1711436584052031547),(742,762589200042650530362150666244),(748,3547457),(749,9445602261084432236694),(750,178671847522308),(751,3252549),(756,3481929),(757,2941257),(759,4132561614353581309996),(760,16980287669),(761,217709342736460),(762,4169401061503622692881),(763,846779399948766841137961050116),(764,16980386005),(765,15385147558010427047996),(768,8191178622027588354193),(770,4612122917624860639254),(772,3449175),(774,135802303709236),(779,117112149426308),(784,3514721),(787,3383655),(789,3481959),(790,1860043827017605158),(791,31435281358731397845794838),(792,37783101318059662709833774),(794,1108003718786638002),(796,1153060608667197628),(797,1139548159443656878),(800,3481969),(804,1966185),(806,12987016787981905698841),(807,6896712539471997906047565113270292),(809,18135842874288826065534996),(815,118759537975444),(817,3837314618985766240281),(820,1261043631469527057),(824,8264952076524132671509),(828,8892267488468502978696),(830,11363433067675876753413),(832,15385147558008749203492),(836,633901772789642017670159401105),(842,139104395886780),(849,9445818456959310561487),(854,188022797295698),(855,1540284404713799759),(856,8117526762517664243845),(857,104465887043734),(858,972878135564640392),(859,114860497212369227316109380),(860,8301967182756507205777),(861,28412966809682178847457288),(862,11363577188362450542617),(863,3383639),(865,3383607),(866,18740379584583234373206036),(867,3416445),(868,4612194978516762591264),(869,19647295310230786880356356),(870,1153060609606951132),(871,34155991642168315493908497),(872,1387141674538803220),(873,31435023104301719850500104),(875,119861063303365),(876,1013428673683046536),(877,972883632652992648),(878,414379000178327572),(880,4612194975767178092576),(881,34155733387751284633968660),(882,17247993920),(883,1711436584522055740),(884,29319919527919614859722784),(885,1544781406935744532),(886,1391681012522254396),(887,197368176328726),(888,3416405),(889,29319919527918515348176916),(894,37782141979267693317365785),(897,999883789940473998),(898,11363577185613537116185),(899,2023510),(900,4169401061505098842134),(901,1153060609002799292),(903,3320765255823988736044),(904,15101255873),(905,17181638839),(906,12617949331),(908,1139548159443738805),(909,51509349549918677013035279974718914564),(910,1139531663681945745),(911,1139541011611467950),(912,9445602263833949544608),(913,3416373),(914,29319919505397767626555414),(915,3099219650764966346758),(916,25692699171557229121929221),(918,29319845709414273399390228),(921,3514709),(922,123709488152729),(923,77681785922458677255782542),(924,15384967400829514850329),(925,1950092727203307561),(926,972883634532065416),(928,1950163645703299113),(930,127558516318245),(935,18135916674775919785852948),(936,102770058275970783923052564),(937,3449161),(938,2892105),(939,31435650392705809076453384),(940,31435650401713008331194376),(941,232759023736076107084845989908),(942,19647369106213181461676036),(944,4169256927621164466193),(945,3449129),(947,1878069772278267964),(948,37782510954696409440813088),(950,1387141674270367780),(951,2793801),(952,959370086871089305),(953,16980336855),(955,140751784042649),(956,16980091054),(958,100617327853740),(959,140753059356825),(960,47832447131673),(961,37782916796576829731733536),(963,19647332235247982129446932),(964,1585329197751697440),(965,1544788004811014176),(966,140753059373269),(967,37783433354935644885319712),(968,5903647236803349586055),(969,14020088513050473668653),(970,3514697),(971,15089828488003660734473),(972,31435023104310517017395208),(973,34155733387751284634075144),(974,12953575613),(975,140750441808032),(976,17181450416),(977,1787976884513071108),(978,4612100396326712680473),(979,12101573072442370629640),(980,12101573072442370629657),(981,990895284665188492),(982,114859759342597481028755488),(983,31435650392705808942235656),(985,7084112724841128697881),(986,12101573076292473503812),(987,12101532534548031938585),(988,12685058222),(989,1711436584052219964),(990,99143871166979902219583558),(991,6652887870845875657039992180015174),(992,17247993968),(994,99517749108884),(995,139104731668649),(996,59489890207579535236343583634759024656),(997,1315075283132653589),(999,1481731012152557588),(1000,29319845686869884097691656),(1002,2793753),(1003,12544222866021097775172),(1004,26297272838395678129823769),(1006,1265559329550417942),(1007,1540282755445866503),(1008,26297162157928486757777430),(1010,10330424401798990340103),(1011,869299194305052817),(1012,2629913),(1013,19647258394216945212899348),(1016,1044959372659425413),(1017,1261030437799796758),(1020,15571017941),(1021,120960776315013),(1022,9224480046622218576019),(1023,945856537129287827),(1024,14295687315),(1025,135255501217945),(1026,594278926303732227210487120008),(1027,1153027620231037088),(1028,15571017881),(1029,279803768539670353421751623705),(1030,118757524668425),(1031,1013431976714764481),(1032,4169401061505434837074),(1033,135255501316249),(1035,12986944728737795022865),(1036,68010194893611054185111712),(1037,13614165527149926465544),(1038,972895731307806868),(1039,104465887019161),(1041,34153925476212827893211156),(1042,10920940892388331929625),(1043,10920981424784978264089),(1044,1612349146718167110),(1045,15237506058023544078358),(1046,9076798001593969074199),(1048,15827698275141298602004),(1049,17181450385),(1050,12101573076290661195793),(1051,1477242806023618628),(1053,1112516665537896612),(1054,1535784652907249672),(1055,9076811514592278274246),(1056,1819489987813892140),(1058,15571026103),(1059,1153027619761291424),(1060,972865490711134341),(1061,139100368961689),(1062,51177813418727111886528013115288862726),(1063,2140020493476518051844),(1064,108211478896877923169779734),(1065,468422193693532167),(1066,1787959290313760772),(1067,1153045212618539182),(1068,103366240837765),(1070,11806208974137992618001),(1071,1787975784867209222),(1072,124807187701924),(1073,12101951378660031537177),(1074,124806717800596),(1075,1531274456545263635),(1076,131951059410985),(1077,17181843672),(1078,1612349146718199846),(1080,123709555220663),(1082,16510755009),(1083,279807698175894996663237214240),(1084,17181884657),(1086,14021056788619625930829),(1089,77380144799410672119685280),(1090,1837530776884428881),(1091,8782540868951955669640180626825224),(1092,11806425149670160670752),(1093,12953575478),(1096,12987070831176964505632),(1097,9445602263833278513168),(1098,9445746394417134698689),(1099,1711436584052072507),(1100,12101532530699875459097),(1101,11806425149670160539665),(1102,972895723387936791),(1103,8892262985418631422092),(1104,31435650401719606072344584),(1105,14020088513048997437500),(1106,257511175503571824413627383816),(1107,19647332235236435579551764),(1108,1824004580007124998),(1111,10920940896236622610440),(1112,10330559516385485201430),(1113,999917878961037335),(1114,7674638256168252850309),(1116,12987070831177568526416),(1117,120960709206164),(1118,257506036793998641153001570312),(1119,29319919473846178935898120),(1120,19647332235249081641074710),(1121,8892267488468502978700),(1122,1396151622304153647),(1123,117107988676740),(1124,17181630617),(1125,1585329197751713884),(1126,122060556394709),(1127,10268893316),(1129,13826056329),(1131,689131017068421252),(1132,74356907723996135383269511),(1133,7969808679346279424133),(1134,972865490711093381),(1135,139104731463873),(1136,16175005911),(1137,14499379546461262888964),(1138,65289927183388373549236359),(1140,118757524643975),(1141,196820165476431),(1142,972865490711117959),(1143,135805256892580),(1144,1860047126223437862),(1145,103366241132692),(1146,1085495068713197741),(1147,70427898945374173921714324),(1149,720660063086321797),(1150,100615448576132),(1151,12282159236),(1152,117110136520837),(1153,9076770979996407218326),(1156,12148162693),(1157,1842020078028251140),(1158,16980517084),(1160,869299194305134737),(1162,1387141674270367764),(1166,10330613566177009647636),(1171,972883632652992660),(1176,9076770979996205965462),(1177,122060220833942),(1180,972894631594926228),(1181,118757524668552),(1182,127558449897625),(1184,999917878962151559),(1185,122060220833927),(1186,15571026135),(1187,132506722246871),(1188,1139543212446990500),(1189,139103322226904),(1190,1261025489527685137),(1192,990910679572709523),(1193,1837521980522930254),(1195,1135039063399170237),(1196,111225344864159681416273961),(1197,1860043827285901350),(1198,9445777924012505727128),(1202,1108005919353659542),(1203,9076798003793396162710),(1206,1044952223686361241),(1207,127557644509337),(1208,972894630453649558),(1210,762645420148287538240942415892),(1212,8560307183028324827285),(1213,96718677692073663508422681),(1214,6287707925961699823147182626750468),(1215,1153056760108163285),(1219,886453928013438110653714071575),(1220,1842018980395655174),(1221,15385147560759206117436),(1222,1612345847780261895),(1226,15385147558008279416877),(1227,34155991763780351859884040),(1233,15680241395802042581017),(1234,13577312605488242499632),(1235,16510550185),(1236,14429790361),(1239,12544348973408069525524),(1240,1585320401322909713),(1241,1337599329254555670),(1243,135256105353409),(1249,4612122914324513988628),(1250,116561924366501),(1252,188022327025683),(1253,100067437764742),(1254,3394592769463074103316),(1257,118207768879236),(1258,432397797070323788),(1259,188022327492630),(1260,732948758678933967724783665156),(1261,7969961813278951940243),(1262,84122774061188),(1268,124833028351989299517112342),(1269,130881457479341629558276118),(1270,8191327264457878585478),(1271,1783478785128718412),(1273,3320796782121629925382),(1274,11437373172956055117849),(1275,1396149973036736553),(1278,76171182117836391183908996),(1284,1842007985816510510),(1285,4612122914324849532953),(1287,11806353092076257017881),(1288,1711436585126027349),(1291,4990007617582793573196550827589780),(1295,7969714099905612619911),(1298,1387177408666705956),(1299,10330559500991047294984),(1302,12101532530699741241369),(1303,11806425149670295044137),(1304,123323420671532149682978848),(1305,11806479219254303899693),(1306,12986944723789992796192),(1307,499951791480946764),(1309,116561924366473),(1310,1531274456545263621),(1311,1396207697866973237),(1313,10330568516986596392967),(1314,13577312602189103489072),(1316,9076667379610442629270),(1317,10920940892388331790341),(1318,1783494178157273166),(1319,1711436585126035507),(1320,95668787273871),(1326,104465886920839),(1328,84122639843460),(1329,6715398562085380235401),(1334,14020088505352482988085),(1337,767542169494614107608850989078),(1338,6494042131851214160008),(1339,84122639941766),(1340,10268876934),(1343,1747420847360221188),(1345,13577312602188096602159),(1347,1842018978516606982),(1354,77380144799410672119316625),(1357,209462804234262),(1361,222855504344242878904793227270),(1364,99517480599705),(1372,623994323909315720977166139552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc04980990d95 0x8f418b818d051e 0x1aac08386a101a6 0xbcc3478009053a) (w 0x1fc00f817502e2 0x1540b181170036 0x1a7c05e810f0cee 0x6e3be8a488013)) (q (w 0xcf200fc05b115d 0x156218842106ce 0x4b203fc4251105 0xb0c09340bd827a) (w 0xcfc18441078242 0x45e2a8886a821f 0x4861c4855108d5 0x1aaa096c44b0dad))) (q (q (w 0xfca097c29d07ce 0xfd4086416f816e 0x6a622389ec82f3 0x44c1e380190c2d) (w 0x554214816f11da 0x45a0b7c3f7016e 0x227c26a41ad87ee 0x1e3423d85bc836f)) (q (w 0xf61b6803c8397 0x12843d485eb092d 0x766252877e83a7 0x7b632e89eb0ca1) (w 0x18d2096c44d0259 0x143443a42058a1e 0x8c411282b4846f 0x9ce3d08141044b)))) (q (q (q (w 0x846251821109c5 0xf7a13cc30713b1 0x12c2af428186c6 0x3944b342a780a2) (w 0xc6c18a89f28587 0x14341f782c28597 0xfa41d483dc8587 0x1abc38742e38a1a)) (q (w 0xbb618187d685cb 0xcba177c1371299 0x20a087c331021e 0xad43d5408380ea) (w 0x1b4a111c223045e 0x3cc19042f180ae 0x741a9830e81e7 0xbce04c88e2803b))) (q (q (w 0x1b6a13ec50304f9 0x7540fb42f781ca 0x234c1f141f78512 0x13cc4c342899262) (w 0x189c35f83d907a6 0x464221812a861f 0xb6284802c8257 0x14dc0f583430e1d)) (q (w 0x1eb444b82eb05ce 0xcdc19c844e8643 0xcde0708790864b 0x5ec132824b0009) (w 0x143c46f433984d6 0xd0e2a488c8867f 0x1ae2161c44b0585 0x3142a7414d829a))))) (q (q (q (q (w 0x1061d78040818b 0x23921a9c4a10f6d 0x4fc30040e781ce 0xd461a884e886cf) (w 0x7a0b0c31302c1 0x55c111401f8942 0x88e25082a882af 0x1ca2154c931142d)) (q (w 0x33c0c64369813e 0xa4609d8290831b 0x41e1aa81e3020d 0x78e20e844308e1) (w 0xd5629083fd0a69 0x28d21b5c5511529 0x2bc4a8436d86f6 0xdbe2528946815f))) (q (q (w 0xd2e223834b08e5 0x52408880390351 0xe6072873507da 0xc340d4c201090d) (w 0x7bc0f984968403 0xe7c37589d683df 0xd2c1b1847283e7 0xe26282848486c7)) (q (w 0xa0644a834b0501 0xd2e1cf87cf06a5 0x1022087c5dd021d 0x93c40f41198232) (w 0xe6e1ba845c849f 0x8c21d5c9ef0d59 0xc9409842318aa6 0xcde0a28336864b)))) (q (q (q (w 0xee41d083a313e5 0x1e5c08243af877a 0x221428943bf81fe 0x28c421d8439066a) (w 0xf2e25984908783 0x124a1e8c1391121 0x23021eec4cf0306 0x89a121c2970486)) (q (w 0x50c21542278466 0x3241ce83e087e7 0x13dc377857c87fb 0x1d9a201c22309ea) (w 0x1d62202c61b09de 0x1ba2189c3750626 0x2842204c439074a 0x107631b8335096e))) (q (q (w 0x1efa032c0b300c9 0x20b424a40b388a6 0x13dc1ce84f304ea 0x109616485628843) (w 0xcb2108c4b10421 0x144199442b8612 0xacc2a482f88667 0xb4415288f28567)) (q (w 0x16744ec42a585ae 0x21844bc826a85f3 0xad40ab8a74885f 0x113e20a83b882af) (w 0x1e7a232c0c1118d 0x2744e1446b8aa6 0x154c112846a88df 0x27d41508a72844b)))))) (q (q (q (q (q (w 0x168c11e891501a6 0x2744d786030ae6 0x66e0fe819a88d7 0x1208cc4430231) (w 0x176c40341fd91da 0xdc01a827a8887 0x11c63b783bc806b 0xf62239c4f10a65)) (q (w 0x94c2f644758f16 0xdfe02c813b06fe 0x21c2239c47304ad 0xb5452e447987e2) (w 0x11fe02b88be88f7 0xac3558a0b08d5 0xac4d786aa88d7 0x12361b786a48903))) (q (q (w 0x235a248c0b70ced 0xf12249c10b00ca 0x283a1e2c3a907d2 0xa7448a42098412) (w 0x90e1638242892b 0x138224cc9dd0219 0x35c3ef44b78436 0x67e11e819e89a7)) (q (w 0xac44ed885903f9 0x7f60a9873d016a 0x1d72132c2650d05 0x8f42d1819f03ce) (w 0x23a446d8498833f 0x155c46441e7828a 0xb8e21b82e28933 0xeba270c5f10d05)))) (q (q (q (w 0x162408044e98de2 0xa543c344ef8b86 0xef4194845e89e3 0x5041124329820a) (w 0x142e2d78890844b 0x40e0818093054d 0xa743c7874504c1 0x138c1a084b284c3)) (q (w 0xc040c2434189be 0x137e21480ae830b 0xf861d880ef07c1 0x10920dfc187037d) (w 0x143441f4425858e 0x4fc07188fa8a27 0xac615886828a67 0xf122a7c4a512fd))) (q (q (w 0x4b446644318862 0x15a6186881c8ac7 0x15c602880990201 0xc822bac09d0c9d) (w 0xd5421e432186aa 0xc3e18b830e8b5f 0x482061c0c30d05 0x2dc49c4121888a)) (q (w 0x10262078408888b 0xb921cdc43b0735 0xbac27b823f03d6 0x95c0e3840f12f6) (w 0x1c8c2b586bf0bae 0xa742c185810b12 0x78442f42e58272 0x2d605a8682881f))))) (q (q (q (q (w 0x1a0a2c0c29d0ac1 0x105c2b545bb8d66 0x1a0a2dec58305ca 0x1da4374424b8496) (w 0x4e417281048b87 0x18743a9842a85cb 0xe6e19a83750736 0x7ac0e3819904ad)) (q (w 0xada0ccc2e705d6 0x5b434141eb8a9a 0x98e131868282db 0x1a0a133c2670d05) (w 0x9ac341426984d2 0x31e12880c684d7 0x1a0a05fc0bf0d05 0x2c434140a98152))) (q (q (w 0x2e605c86828163 0x1a0a123c2470d05 0xaac34142498492 0x5de0bb86828557) (w 0x5f20bdc17b0d05 0xafc341417d84a2 0xafe2b38682856f 0x1a0a215c7b90d05)) (q (w 0x1f1434142bd857a 0x159e43086828a9b 0x1a0a2e2c8650d05 0x2b4341408f811e) (w 0xaee15d8682815b 0x1a0a2edc7190d05 0x25b434145dd9212 0x17c646d86828bcf)))) (q (q (q (w 0x1a0a2fec2510ce1 0x2aa434146018e2a 0x185e41d86828c23 0x1a0a311c84b0d05) (w 0x31434146358ee2 0x18f647b8682818b 0x1a0a31fc8f50d05 0x240434143398672)) (q (w 0x41e12881068c87 0x1a0a128c2a50d05 0x10bc34142a58566 0x7f60fe86828567) (w 0x10720f3c1e70d05 0x59412e441d950e 0x13be2778274885f 0x9a2325c0990cf9))) (q (q (w 0x121a134c2490556 0x1b1c239464f8b8a 0x13d42be44738e46 0x19c601586aa8cab) (w 0x99a33dc15f0be1 0x1bc43a844ff89fe 0x298c0d9467d8e46 0x23bc28e46838372)) (q (w 0x109453f451d8952 0x86c09d88768d67 0x7662a981d88437 0x9ec0ff8a510261) (w 0xf742e641ff81c6 0x95c0b2816709ea 0x82c54143dd84ba 0x1b06069874e8d73))))))) (q (q (q (q (q (q (w 0xb7225cc4b909c5 0x1261e083bf0092 0x1afc313882907a5 0xc7621d84cd063a) (w 0x205a0acc1590715 0x38c221438b8706 0xf0620f854a877f 0x22e21e9c09d0cd1)) (q (w 0xddc26e454b8702 0x144c020832289bb 0xcaa020c50d07d6 0x102191c30306f6) (w 0xadc34a40418676 0xd6c14e83208677 0xae01586a08643 0x1a7a1adc8b3092d))) (q (q (w 0x34c26c402b8056 0x136629088a2892f 0x59c1ee884f1319 0x97427a823f0482) (w 0x1562120c4a104ae 0xd6212ec0cb019e 0x142c312825d0ae6 0x1ada1acc09d08be)) (q (w 0x9fa1eec6f10d8e 0x13c1bc450b85b2 0x10cc1a7404f8132 0x5cc33f4379921a) (w 0x123c156858682e7 0x16c3718823020a 0xab609c8217093e 0x9aa0dcc1b90cfd)))) (q (q (q (w 0x99205cc0b902f6 0x92c133448f8a0e 0xfbc0fe45138152 0x57450f41fd8d42) (w 0x10342098a368ab3 0x29610d80a50bea 0x183440183f50c79 0x19fa10dc6350a12)) (q (w 0x1cdc476460d934e 0x140e180e100f6 0x92c05c817704a2 0x9ac13282490e42) (w 0x5c002407b828e 0x27f20bbc8ed0226 0x4240198251064a 0x145405c800501c2))) (q (q (w 0x1ec2a4821b02ee 0x994124824b0e42 0x123c0fe83cf028e 0xac40a3823104d6) (w 0x1ee031867e8067 0x19fa019c0b50065 0xefa05cc23d0446 0x7f60a9868f1116)) (q (w 0x10dc005888b03fd 0xe7c3478811093a 0x1aa420a81fd02a6 0x155435281fd0aa6) (w 0x2c0ed41fd83fa 0xc1c2f987a30172 0x10e421d83b70606 0xcc408849d0702))))) (q (q (q (q (w 0x2e20a81fd073e 0x2e00582250d51 0x1640ffc1870f31 0x81c333867f070a) (w 0x1e8441981db0d52 0x155424d831704e6 0x2c0fe86a5127a 0xc42480048017)) (q (w 0x10fa073c0eb01ce 0x1ae40dd831506aa 0x21f44fb841b0a96 0x1b0c3ca86210c8e) (w 0x167437886c7132a 0x6942cd85990b42 0x1054347823d030e 0x76e02c849d0702))) (q (q (w 0x76a073c3ef01cd 0x135c4d4867f10d2 0x54c07386670d42 0x2c350803305be) (w 0xfbc0c086a882a7 0x54c00586a10a1a 0x21242ac800482a7 0x6060ae83ef0006)) (q (w 0xfbc0c088dd13a5 0x54c0ae800b0d42 0x23242aa86a482a7 0x2e00586a102a6) (w 0xe1f780df0005 0x19c435083430d55 0xa2417b400b8016 0xea428683ef01ca)))) (q (q (q (w 0x13f41fa83e681bf 0x1a7a0a9c6ab07aa 0x54e0a9815d8016 0x5720c0c0c912e1) (w 0x12a433f40df81be 0x5740ec86a883b7 0x61c0c0827483b3 0x5741fa8033047a)) (q (w 0x120c0c67f0b82 0x93c4248035806a 0x222c0a380e30d6a 0x7f60ae83f50d1e) (w 0x132c0de82290d05 0x147427d830b090a 0x9b40c084a9134e 0x240a9852b03fa))) (q (q (w 0x135c005815d07ea 0x1564434400b83b2 0x11c05581a5000a 0x135c36d8849021a) (w 0x76424f800b0b3e 0x5741fa81fd030e 0x2e2005c1470cfe 0x7f4019800b0192)) (q (w 0x1b6c05d88ce8017 0x51c0ae83f50226 0x233c05589268067 0xcc0318069000a) (w 0x2e0ae83f50016 0x2e00580df0d41 0xcf2019c1b50cfd 0x222031c44d0896)))))) (q (q (q (q (q (w 0x12242a0400f801e 0x2e60a888fa8113 0x250206fc7c70cfd 0x5440324147889a) (w 0x54e07687fe80cb 0x1ae20aec50f11b1 0x12842e34181893e 0x1560378054836b)) (q (w 0x11ca0ecc43b0625 0xc9c33841fd853a 0x52e0a581568437 0x12da0abc1510925) (w 0x59c38d4231870e 0x9ce10a837e84a3 0x19fa144c4ab0cfd 0x8ac33f42298452))) (q (q (w 0x8b6116867e8457 0x19fa0b6c16d0cfd 0x8d433f421d843a 0x8e611c867e846b) (w 0x19fa110c2210cfd 0x1ac33f421f843e 0x1a6034867e80d7 0x19fa033c0670cfd)) (q (w 0x64433f406180c2 0x64e0c9867e8323 0x19fa0b8c1710cfd 0x65433f417582ea) (w 0x6ce0d9867e832b 0x65a0d8c1b10cfd 0x6740be4197833a 0x1b60ce806c82fb)))) (q (q (q (w 0xad20cec29d0b79 0xb5413d82f50322 0x12d43c142f581ea 0xbd217bc37b082e) (w 0x6540024313846a 0x143c0d0827b0ffa 0x22a44338564864b 0x149415c84a6864f)) (q (w 0x8b411081c28687 0xe1e20a8a6c86ff 0x6a2090c3eb0241 0x43a00ac017002a) (w 0x20940d381890026 0xc5c30487631392 0x4e3a9835300b6 0x14a200bc4cd09b9))) (q (q (w 0xd435a410f843e 0x28943e58256806b 0x163c2d28299047e 0x27dc2bf811a8313) (w 0x76c40441a7858a 0x16c10b88a48353 0xb1c1284353893a 0xf1c083838884a3)) (q (w 0xeb40ae8004820f 0x9440df415d8a12 0x167c1388245118a 0x8f42d885b70d86) (w 0x1b9c2be4245830e 0x16c42b986270cba 0x9c611c81b884a3 0x10c2171c31105c5))))) (q (q (q (q (w 0x4c2031c0630616 0x147a01ec3df007a 0x76c422438983b6 0x44403d8a78875b) (w 0x1a408943bf821a 0xefc07088cf14f2 0x6e44e5803281c3 0x106e0ed851887ab)) (q (w 0x24520aec7fb02b9 0xa64368400f801e 0x112e03382708863 0x34418f87dd1485) (w 0x70c0b681b8863f 0x252201bc193006e 0x13044e2416d8a02 0x14041bf84831292))) (q (q (w 0x12ec38586cd051a 0x8c0be41938512 0xde01b81b28047 0x17da03fc07f0679) (w 0x1ab427b83a50c96 0x131c0b8848482fb 0x11ce0348004851b 0x7740dc448980f6)) (q (w 0xb1406c41d783ae 0x1f603e833481b3 0x6e20e4c1c903a1 0x9a4110803708e6) (w 0x144c14480b50c22 0x13cc47541d182e6 0x11ce426801683bb 0xd06208852f0681)))) (q (q (q (w 0x13642f984af0a6d 0x1eec227448f949a 0x113e20a86f10d8e 0x256a253c2350fcd) (w 0x87442b44a989e6 0x122217ec15b05fa 0x36e086811301b6 0x21a124c24904c5)) (q (w 0x21e09f80710456 0xf76256830107b9 0x6ea255c2c50235 0x1c7c2a041c98392) (w 0x862b38020896f 0x28b2056c0ad0671 0xe0432682ad076a 0x2b615880ac8673))) (q (q (w 0xd2260ca4b1479 0x29142d740359092 0x5ae212816a898f 0x1b1c4c583470a6d) (w 0x1344f94347882a 0x132e11e829e884b 0x247226ec2990b95 0x14262b288a90196)) (q (w 0x145603080670009 0x1228ec5ad0b99 0x3d400d40bb8176 0x1a3a00dc229043a) (w 0xc4e34b86670626 0x71414d82d912e9 0xcac2128330838b 0x22408f870e8657)))))))) (q (q (q (q (q (q (q (w 0x962044c16302ca 0x19da08fc257039a 0x8fc27841cd8352 0x2340f280c6847f) (w 0x1de438e84c9024a 0x1cc09f82db05b2 0x6443bc84b6811b 0x9fc13d8503049a)) (q (w 0x1f41ab833d011a 0x1c8c0e2408d840e 0x21dc50784b30ba2 0x3d43b98667011a) (w 0xecc1e7823f014a 0x1444209840d0816 0x4e404e80f70d52 0x140c0c8863a811b))) (q (q (w 0x102c07a827f04f6 0x73404682c50a22 0x23620a86ab0d1e 0x16a418a82a706c9) (w 0x1b14106807d0196 0x8fc14d84b310ee 0x4e411e83810f0e 0x14240e3884080fb)) (q (w 0x1442ec858b0ae6 0x117445f86250096 0x23c2052c139013a 0x1af432985b104de) (w 0x14220e2c09d047a 0x191c063858b000e 0x49c09289a5022a 0x71414982e10b5a)))) (q (q (q (w 0x1dcc09f833d00e6 0xd843678667031a 0x29421f835d06ae 0x8f41c083b3079e) (w 0x1f4164813901ee 0x1034209808d013a 0x12cc29d40078816 0x176412b81c705c2)) (q (w 0x1f622e86250ae6 0x1e35480070399 0x1c046c50d01bd 0x13441a6833c800f) (w 0x1dcc27584e70a02 0x149c11084bb0d9a 0x1c324849b0a8a 0x48a003c69f0816))) (q (q (w 0x1c1e288cd0ee6 0x3bc00240078816 0x31e08188a6814b 0x102c077c5630789) (w 0x40c20a869e8207 0x70c126827e8207 0x40c355412385b2 0x1a7a003c007024b)) (q (w 0x2e400240ef81de 0xd7c25c40b9866e 0x17442ea87230c82 0x13344ac4127842e) (w 0x127c2ea81270c82 0x5440728492824f 0x25240118482838b 0x129425d86cd0a02))))) (q (q (q (q (w 0x151429381bd0047 0x24445d869e838f 0xab424841cd8816 0x102c34f88bb0d52) (w 0x199a0e6c007039a 0x2440018273038a 0x27433b83ef093e 0x39a0e2c6a9076a)) (q (w 0xab433b41e5827a 0x1c3c1ae8448847f 0xa5416484b300fa 0x85c44482e90536) (w 0xe040c3823d093e 0x65e0fa819680fb 0x16dc044859f037d 0x28245178257058e))) (q (q (w 0x112426784cd12a6 0xd240cb80450622 0xe5c26280730102 0x17c0a38075067a) (w 0x4ec3338065000a 0xe04001812700fa 0x8f41f7821708a2 0x39409e8773030e)) (q (w 0x1aac11f81e50d1e 0x102c2068413038a 0x40c00381cd0d52 0x23841f4834e800f) (w 0x8e2a2802280cb 0x135c28687c110f1 0x3ba003c103000e 0x76c4a2407d8816)))) (q (q (q (w 0x1e00386a48113 0x1fa442e40ef8ade 0x1354272410387a6 0xe4c03984bd1186) (w 0x268c2db4127827e 0x10a0e2c495030e 0xfac07a83df1032 0x7143474043888e)) (q (w 0x1aa4021809d042e 0x102c1b781430cee 0x1c03e80ef0d56 0x1cd440c8038838b) (w 0x102c0e2815507d6 0xe3c1f94039800e 0x4842a88041067a 0x1040f8412187d6))) (q (q (w 0x1c8c2e8889b0cce 0x10c236868f0d7a 0x111c0a186a90cee 0x10e09083eb053a) (w 0x44408980e914ed 0x10c0aa80030912 0x1aac00383eb0072 0x1e205807d01de)) (q (w 0x9ec14681910245 0x4dc23f40398342 0x7ac01140438706 0x48c0c8827a80fb) (w 0x4c41ed837081d3 0x7e40fd8399089a 0x131417d8689067a 0x14f40a0854305ae)))))) (q (q (q (q (q (w 0x9f2077c2b90686 0x14f4169853f0ada 0x4862a482b90223 0x1a6a088c5490221) (w 0x110a0e2c6a7082a 0x73616a80f50282 0x6cc0dc80610335 0x1c141498163094e)) (q (w 0x10ba030c2350d7a 0x1f434b419b8542 0x72e0e583c480fb 0xae4333822f1125) (w 0x79409b821883cb 0x6f40e0868f030e 0x1434205853d0242 0x1aa40e5869f013a))) (q (q (w 0x1b94205807d0d2e 0x143420d80070a56 0x19dc003852b0dca 0x52a03ec6a5024a) (w 0x504358806f00ce 0x1be0a082f480cf 0xb3a090c3070665 0x222092c8470452)) (q (w 0xfac143414b87d6 0x111c03e840b0aaa 0x1f6003869700fa 0x1f40e0c00b0d2d) (w 0x6c0374007800e 0x130c1ac401b8a22 0xb2a037c3810f12 0x245203ec3a30742)))) (q (q (q (w 0xa842d441cb8dda 0xc8422f41e58532 0x1b1c2eb862508b6 0x7ae2c185890b16) (w 0x22c43d4889d08b1 0xe042c185e50c36 0xc1c238812083f3 0x24c44b283c083f7)) (q (w 0x141407942198752 0xaa41d8815681e7 0xc5412984e882af 0x1d5c312861b0636) (w 0xe0c10a813b1362 0xd1a117c4a100b2 0x1c3a11fc68102ca 0x1bc436384dd10fa))) (q (q (w 0x50411481e884a7 0x1b9420d41e98f42 0x15d2114c52b0a1a 0x189c18183b903ba) (w 0x1864396858b0de2 0x4e41c086250c36 0x1aa434f864d013a 0x1c11486770d4a)) (q (w 0x19da0eec3eb07d2 0x6c347422988de 0x1be505869700de 0x5c43618a3f0365) (w 0x18416282d10b62 0xc4c00d8235094e 0x1bc09981370cce 0x1a5c0ed82290526))))) (q (q (q (q (w 0x1aa434f86ab1416 0x1c0ee86770d4a 0x206a00dc3eb07d2 0x1860c0820b0306) (w 0x7342a488330cc1 0x934488406f8a92 0x20f41de4181840a 0xee403e88988307)) (q (w 0x160c2c386f10bd2 0xcaa03ec05b0306 0xe8418d80310bd6 0xee404583af09e6) (w 0x4c43a086028117 0xd5c22680790116 0x152403780ef0546 0x4cc45880c907d6))) (q (q (w 0x16c250807d020a 0x222c0c0406f813a 0xa4c0f288550d1e 0x1bc355806108de) (w 0x1a5c45884010cce 0xe0415681fb00fa 0x1aa434f809d00b6 0x6c25086770d4a)) (q (w 0x6e1f583e9000e 0x217c037c6c7091d 0x69418d83150b36 0x1e610b829d0f36) (w 0x1162044c01b0111 0x17a431287a905c6 0x3be1c085870b16 0x12098c50d0431)))) (q (q (q (w 0x107c09683e1028e 0x2442b483c91176 0x3bc09880c90202 0x4b61d4805b0a1a) (w 0x133437883af0d3d 0xc443d481d30bca 0x13bc06480cf07be 0x4c602d823d030e)) (q (w 0x1bc445883fd0771 0x4c434381f900fa 0x47c4fb41318702 0x1bcc343411f847a) (w 0xc441f1839d023e 0x1d4c08087a90192 0x18742d1858b0ae6 0x4c421b84590c4a))) (q (q (w 0x16c3e8813900c2 0xcfc34b411f8702 0x14343e88139023e 0x2741c0852b00b6) (w 0x1aa4250812d0d3e 0x1ea43aa8458823f 0x240c4998311086e 0x292096c3810a1a)) (q (w 0xc0445084371286 0x40404885690792 0x16c077812d0192 0x29625083a90702) (w 0x213c259831503a5 0xe8c1d0843104a6 0xee427b825902ca 0x1aac04e87230de2))))))) (q (q (q (q (q (q (w 0x7ec0c1830300c2 0x128434f81f9013a 0x2941c0811f00b6 0x1c04486770d52) (w 0x148c53640a58036 0x18a432e88c511d6 0x15ac2b984ed0b7e 0xa7411e84950396)) (q (w 0x56c09282fc81df 0x4963d9869e823f 0xf8400284650ad1 0x18e28680631286) (w 0x15bc352412d8036 0x53c1404131814a 0x61c27780c9088e 0x1a7c347809d047a))) (q (q (w 0x10402d85550e26 0x1a9409886ab024a 0x224052801b000e 0x6a400dc677025a) (w 0x24412889148113 0xcf418886ab1272 0xb0c48182191262 0xfbc286812f01ca)) (q (w 0x155a052c3a90942 0x1a3c07587770432 0x2c1f7850d014a 0x12a430c40a58382) (w 0x11422c86f30622 0x20140508197086e 0x17c03a81450942 0x55c53c8091028e)))) (q (q (q (w 0x3941178667028a 0x143413681870d3e 0x7041c0800b07de 0x5440734045814a) (w 0x1a7c117868f0cce 0x1a940e080a5008a 0x17e0aa80e6808b 0x151c0a483630e69)) (q (w 0x106020801b07de 0x111c0a481a70079 0xfbc02086ab01ca 0x10600d80890382) (w 0x114020805f0d1d 0x1aa4003801b0112 0x1aac505869e8037 0x11637883268083))) (q (q (w 0x6e424583511475 0x6f411684bf02e2 0x22611b801a80bf 0x1a5a050c4a50ff1) (w 0x1ccc19440898112 0x19f42dc85830c36 0x29609c869f0d7a 0x296052809d0d3d)) (q (w 0xa4c34a829d0d55 0x3d407440a5814a 0x1434346805f05b2 0x2940468125094a) (w 0x1aaa046c0a105be 0x1a6406f80a58f4a 0xdbc28680a1011a 0x194020408d8cee))))) (q (q (q (q (w 0xe3427240418142 0xcf42c184d107a6 0x1de421a84230cfa 0x1a5425d81c70526) (w 0xdbc34c84a50a8a 0x10434c85fd014a 0x19dc046836f0142 0x106044801b000e)) (q (w 0xea449884450679 0xb0c07283ef0a1a 0x199c09e815680cb 0xa742b0822f0122) (w 0x12941c886ab0d3e 0x7040d483ef0a1a 0x104246806501ca 0xbf2003c0070036))) (q (q (w 0x1d6a00dc1e90f3a 0xc640b0833505ba 0x1960ce80fe8083 0x1b4c19a804b05ba) (w 0xc5c09c840902c2 0xa9c16e82e48097 0x102421d89ef066a 0xa2a044c3170272)) (q (w 0x2362b2860f0bb2 0x2861d28a9b06a9 0x3bc0fe85e50689 0x275430984af05e6) (w 0xa7406980a1087a 0x1a02050c31710a6 0x146c4f740a582d2 0x19609c806481bf)))) (q (q (q (w 0x7aa020c4170081 0x4e43f986d308a6 0x181c35640e780b6 0x8f40c3862e81d3) (w 0x7a410e82b481d7 0x1ac04240ef8f42 0x3d64f983b6810b 0xe0422c84051021)) (q (w 0x15cc00781a281ff 0x61c19885ed0b3a 0x2ea007c0d7062e 0x134c39340ab8156) (w 0x2ac08940bb8af6 0x1bc30340ab91d2 0x8f40f089d710be 0x7fa037c671073e))) (q (q (w 0x106a089c4a1062e 0x1d4c3e441258a1e 0x2aa096c6bf0c4e 0x1ae0a2806b07ea) (w 0x199a027c167009d 0x1ae34f867700d6 0x2ae34b800b0ced 0x4be1f885550711)) (q (w 0x4c628783f10c19 0x51e349800b0ce5 0x173c313819b0481 0x1c3a0a4c5d10e46) (w 0xa840c58645002e 0x1064208852f0532 0x27343ec87e11062 0xc5c1cf823d01a6)))))) (q (q (q (q (q (w 0x1b940774017893a 0x44412f40ef8d2e 0x10cc2a4840709f2 0x1c35086ab0572) (w 0x3be34b80ab01de 0x3bc088c02b0d39 0x3be00386a10ce2 0x1aca0a7c4891275)) (q (w 0x1b1414787eb0536 0x81c10f871d0122 0x34c11e81390866 0x14402b86670362) (w 0x1b4c0bf8009008e 0x4e433880d30cc6 0x1a84077849d062e 0x1463478381000e))) (q (q (w 0x6440ca84650e39 0x11c02b80330cce 0x176406c41578866 0x3442f685650072) (w 0xcc404c80930192 0x76c0ab83650da6 0x143c09c86710012 0x3bc24e831700a2)) (q (w 0x1a941c080070d42 0x2f40a740398d56 0x10cc33b849107ea 0x1c2405ec43700a3) (w 0x55e09d806a81b3 0x2dc0a740d981b2 0x9bc2fa87c8829f 0x1afc313862d0ea6)))) (q (q (q (w 0xe0424e86190c3a 0x56c1c5806a82b7 0x14606c8051086e 0x20dc1d3800d0ab9) (w 0xc3c3a986ad0b2a 0xa430c861d0d7e 0x127418b875908ba 0x2f40ab806b8702)) (q (w 0x1a8433880d900a2 0x3bc00380390d4a 0x2f609e80da80a3 0x14433a80b707ea) (w 0xc5c40540398072 0x3bc01c80070d42 0x4f40bc40518d4a 0x5741f340d98192))) (q (q (w 0x19dc248868f07ea 0xc5c07580db8866 0xd7c28e4157893e 0x14c26780a30aca) (w 0x44c06a82450892 0xc5c10b818701ae 0x55c06d80538702 0x1a9401c86a10ce2)) (q (w 0x28e077800700a2 0x127c075865f0d19 0x36418b83f5016e 0x1440518675016e) (w 0xe600386a10072 0x14635086710221 0xfe41d640a3800e 0x1aa401c80a281b3))))) (q (q (q (q (w 0xe42fc86aa8073 0x1a8201cc00700a2 0x540124051800e 0x560608175061a) (w 0x2004002819508f5 0x19c28a8054804b 0x1564008025046a 0x6ca033c13705e1)) (q (w 0x24333823503b6 0x1274317817f00ce 0xe0406983b3062e 0x19e028823d0d2e) (w 0x1d5c20581db0029 0x94333813700ae 0xe4295868f00aa 0x19c0288317093a))) (q (q (w 0x1c2200ac3810d2e 0x54352402580d6 0x3340688088802b 0x12741c086c90096) (w 0x14409c8039053a 0x34c012404b802a 0x4e4028804b0e12 0xcc200ac6a5002a)) (q (w 0x16c42f1849501fa 0x2841bb84cd1056 0x9624e831701a6 0xf6404c80930119) (w 0xdf4184404b8d82 0xb74198832f0bc2 0x17a42b8849501fa 0x183c305858b0ae6)))) (q (q (q (w 0xc5c069885307b2 0xb741424055893a 0x125c0c681610e4a 0x16a202bc23d01a6) (w 0x24c2af808905ee 0x6340d782430132 0xa7411e80d30d82 0x5435440678272)) (q (w 0x192c068855e802b 0x18c42988a4f0882 0x12422a84dd0b52 0x105c0be40498872) (w 0x272410880491196 0x1afc18e86450c3e 0x17a42c585730d8e 0x17b42f285e30f2a))) (q (q (w 0xe0402d87a900c2 0xe4024c4a1062e 0x56352801500a2 0x1ae20b837b0ead) (w 0x1c3a00ac0150d51 0x1b1c4ca88c509ba 0x1ef42f685e50b46 0x10ec21c89ef0bbe)) (q (w 0x195a046c23d062e 0x12bc5368651025a 0x2892046c381011a 0x7bc16682130f96) (w 0xb9c175828b0332 0x178c2ec85730c4e 0xa7418b87bd0bda 0x177c2d385c90b56))))))))) (q (q (q (q (q (q (q (q (w 0x10e436489ef0b22 0x24e1c0829d0876 0x1a0453681cf0f95 0x1ef42f286c70ad6) (w 0xa744f785910bbe 0x63c01488508143 0x6242bb859500ba 0x138c182820d0426)) (q (w 0x1d4c32087b50662 0x19642b986bf0c4e 0x29b432e86510cae 0x115404680a1095e) (w 0xc5c1c080930276 0x2f2046c49d0766 0x2aa049c6770922 0x1c35086a5011a))) (q (q (w 0x95a046c039002a 0x15cc35f876d0176 0x28611e85ed0bc6 0x54051c3f50ced) (w 0x342bc805c8177 0x1ed43de83310bc2 0x19ac00280a1004e 0xe041d983ad0ff6)) (q (w 0x2bc118814f015e 0xc5c24e840b082e 0x1a84055829d01fe 0x1c00a86a50072) (w 0x88a006c0bb011a 0x19da029c23d00a6 0x1cec2f6408d802a 0x1e9c03082a10376)))) (q (q (q (w 0x3240858047001e 0x197c342823d0446 0xc5c1c0800b027a 0x1a841d9808d016e) (w 0x1c00a86a50072 0x2e00684a10176 0x2dc029865f0d1d 0x2c35080bb0cee)) (q (w 0x5400386a5001a 0x1a5a005c6a90766 0x2c21483f1101e 0x3e2aa801a801b) (w 0x2c00ac0070d22 0x1a5c2aa82fc8037 0x183c2d189f5058a 0x6c069831707b2))) (q (q (w 0x1a1400684370016 0x36005812f0262 0x4bc006816f0cd9 0x244083400d8016) (w 0x2401281db0ca6 0x8f4228852b0286 0xfc4214829d01a6 0x154025401b8766)) (q (w 0xc5c24e88530036 0x4bc1d9829d01a6 0xe4006800b00a2 0x6e1d6868e801b) (w 0x3600583f1001a 0x34012c16f0ced 0x1e04028400d8016 0x11e4347404b801a))))) (q (q (q (q (w 0x14e025800b0d2e 0x2443a988630799 0xe1444d87610ba6 0x20c0d5808080ab) (w 0xcf436b8073005a 0x46c09582c503e2 0x23fc00285d300ea 0x199c3fd801302b2)) (q (w 0xa7402a8143042e 0x1a3c28783b30852 0x14425083f109be 0x2c01c804b00a6) (w 0x1aa40058025001a 0xfe4383860c8017 0x36005800701ee 0x6c34f846b0d49))) (q (q (w 0x2c00380f707f2 0x103c36e400d801a 0x4e1cf823d0f46 0x1a92006c00d0155) (w 0x3401c80510092 0x364335400d8156 0x196c2588386805b 0x120412d873302d2)) (q (w 0xf2a024c415053a 0x14d426e84b109da 0x182c363862b070e 0xc0c24e829d0c0e) (w 0x204421c8381076e 0x261a025c415073e 0x1b1c313853509da 0xa419885e50bc6)))) (q (q (q (w 0x1244c4804b13ae 0xcd42c885970026 0xc1c21c843b13de 0x10541db88110606) (w 0xc5c1c0869f073e 0x34005829d093a 0x1c35086a50072 0x14e005869e8093)) (q (w 0x3d4014802f00f1 0x1abc4eb80970872 0x105402585811022 0x1a841c08053073e) (w 0x12401c84a1000e 0x36354800d0d4a 0x27cc02e837b0659 0x1abc4d8843913de))) (q (q (w 0x1794303861b0d5a 0xa62ae8577073e 0x18dc0148995068d 0x8f40f0898910be) (w 0x25c505829d073e 0x8fc2df4029813e 0x4c14f897d0c66 0x8f40f0818704a2)) (q (w 0x160404f829d073e 0x213c21d821a8027 0x137426c81650bde 0x1b1c34082ed070e) (w 0x25c14e839f0de2 0x32017c581013e 0x27400b4015802a 0x5c0078684802f)))))) (q (q (q (q (q (w 0xe40298015001a 0x1a5c2aa811e802b 0x38200ac00d002a 0x50c007866d07ee) (w 0x97c007c015001a 0xb54221401580a2 0x3240a186970aaa 0x3402880150406)) (q (w 0x3e055800f00a6 0x61200ac0170d1d 0x20c40f9865b0b72 0x17ac4364017813a) (w 0x12741bb84cd0662 0x1ce40744049862e 0x5fc02489f313aa 0x8ac04381b3008e))) (q (q (w 0x334068836702e2 0x118423380170192 0x6c33381db0836 0x1e942088419073e) (w 0x1d84228850f04da 0x14c00a809d053a 0x14401c800f001a 0x25c239806e802b)) (q (w 0x182c2b98641092a 0xefc06483d70c1e 0x78433b83f702aa 0x12741cf829d047a) (w 0xfdc00d4017862e 0x5402980170cee 0xe4006800f00a2 0xddc2668476802b)))) (q (q (q (w 0x80c1a580cd13e6 0x104418f809d062e 0x1a7c3d2839f013a 0x3c01c800b00a2) (w 0x1ab200bc0150942 0x183c323865d098e 0x1e8c265819f0c2a 0x3ac1b4824501aa)) (q (w 0x8f41cf8217062e 0x1a7c2508451053a 0x3c00a80070d42 0x2e01c800b001a) (w 0x29c0a484ab0069 0x55432f80e30122 0xa7433b868f07ee 0x5400680170016))) (q (q (w 0x2e354800f0072 0x3e1f8800d822e 0x2a00ac1270679 0x1b3200bc697044a) (w 0x1aac004843302da 0x6e34f800b0512 0x19c09c860500ad 0xd606986a5062e)) (q (w 0x6e00d801700a2 0x22420b85b30a35 0x4e403280cd01a2 0x31c06f4039853a) (w 0x174c2eb85850c42 0x12614e813912f6 0xb7407d85e10735 0x6c347404b8132))))) (q (q (q (q (w 0x25fc21383e48037 0x14c216819280a7 0x14e00582890976 0x4cc09a836b0ccd) (w 0x10a41e380910d82 0xa241f8897f09fa 0x5c14e80510016 0x6c02986ab0d3e)) (q (w 0x464351807e80a7 0x13e427e84290286 0x14c34383f112fe 0x49400582890036) (w 0x1a3c37e86708037 0x49400d801700a2 0x1f0401a868e8037 0x6c2a8801709ae))) (q (q (w 0xc9201ac0510016 0x9fc0d085030fe2 0xb14004850f0512 0xd4505869f0092) (w 0x154435284d70f82 0x14400b800b0036 0x7ac20582008093 0x4e4225866705de)) (q (w 0x24450580090d3e 0x23fc024405380ca 0x135c3e086a500a6 0x5c00d8551006a) (w 0xd600580510512 0xa7401a804108e9 0x135c3e083170812 0x5c2a886a50272)))) (q (q (q (w 0xd6028800b0036 0x186c2c984b50149 0xdec28d85650f06 0xe40448099082e) (w 0x199a01cc139053a 0xb94021804704e2 0x170c20b8a0b0012 0x12c14e83170272)) (q (w 0x34401c85c3082e 0xc5c2048035019a 0x1a9414e8a0b0272 0x5c00d85510f82) (w 0x14400584d70512 0x6c12f80508037 0xe62a8854e806b 0x10600583c30069))) (q (q (w 0x10cc31c82c10045 0x8e00584bb0a8a 0x12fc03881b709cd 0x1a5a021c1bd0466) (w 0x39c35d40418082 0xcd2024c13900b6 0x13c024890b00d6 0x8c355829d0812)) (q (w 0x10409c805b03b2 0x14418b801b0942 0xe435240238d3e 0x2c01a850f0d3e) (w 0x53400a40238046 0xe5402181e305b2 0x12942a881430cce 0xd400586a50206))))))) (q (q (q (q (q (q (w 0x1043388a0b053a 0x6c02882030192 0x8f412a40158046 0x19dc1fa80928037) (w 0x1a3a011c69f002a 0x145a01ac67712de 0x129425d848509f6 0x2c26b87c10d56)) (q (w 0x5433b83f50012 0x2cc0da40398d3e 0x16dc12885e9082e 0x35406b801b0b62) (w 0xc5c250823d0446 0xa7400380150d42 0x6e00b80230072 0x1a7c00d84a50069))) (q (q (w 0x1a9200dc0150016 0x19ba007c01b001e 0x6c352800f035a 0x1602007c0150016) (w 0x135c05583170052 0x1a8433884150016 0x6e0078007002a 0x2ac18b84a10025)) (q (w 0x19c420a800b09ae 0x6c00380150d42 0xc8c1d54013801e 0xc5c1cf85e50c0e) (w 0x141c06e850a8037 0x12b4245848302ea 0x1b1c2fd8a6d0602 0x17c338829d082a)))) (q (q (q (w 0x143c00582890766 0x5c00386a10d1e 0x212011c013001e 0x48c16c8239028a) (w 0x275c4d880c90cce 0x143c01186070c36 0x10541cf868f00be 0x1a84338800b0512)) (q (w 0x54009802d002e 0x1c00783b308a2 0x13b422b82608047 0xcc4162850509ea) (w 0x11c12781530062 0x1435689d710be 0x181c314801b0212 0x38c29983370bca))) (q (q (w 0x199c09e802f094a 0x2c26b86770d1e 0x24414e82910026 0xc5c01184a10b02) (w 0xe7c3388415002e 0x1c00a86a1001e 0x2e00a8676800f 0x1a9400583f70019)) (q (w 0x77c5304007800e 0x111c36c810d1092 0x1aaa005c0e507da 0x742006c00709c2) (w 0x159c242400f800e 0x16410a81128027 0x14843c940158706 0x99a00bc5f30b52))))) (q (q (q (q (w 0x6e003824b0162 0x13fa011c3e900c5 0x1c0b9860d0186 0x8e01186a08053) (w 0x171418589570909 0x1c006852b0c9e 0x88401b400d8186 0xacc003842b0556)) (q (w 0x5cc00d80050052 0x6e00381db018a 0xa40b982b3001a 0x179a016c00703b6) (w 0xecc25286770012 0x79c3324009800e 0x20343cd402f800e 0x5418b8187005e))) (q (q (w 0xc618b8402805f 0x24061802f0ced 0x260038023005a 0x28c00480250d49) (w 0x9636189e88013 0xb401187810011 0x6a004c0ab0d1e 0x6e01180090f02)) (q (w 0x76c014800d0565 0x36003801b02e6 0x3401187810011 0x23f415f40098d1e) (w 0x91c32180c31002 0x2600380090a1e 0x36002806907a9 0x16410a82831361)))) (q (q (q (w 0x18fc283854c8037 0x75c0094023800e 0x1c0b981b903aa 0x10e40268aa28027) (w 0x44c01883b70876 0x19c420a839f1022 0x822014c3810946 0x142444b87ad1082)) (q (w 0x17642c586c70fca 0x4e4312861b0986 0x121c1ee8484805b 0x1aac1bc86a8805f) (w 0xe6004869e806b 0x86c03b84370e05 0x180408a82930856 0x10600380b50172))) (q (q (w 0xc400a80c90cce 0x2ac00781870942 0x129440486a10072 0x156a007c6770d1e) (w 0x11440b981db0c2e 0xd40a382df0a56 0x560038009001e 0x199401880c90081)) (q (w 0x1060c384a10036 0x54447685f10009 0xc1f78007016a 0x6c33280410d42) (w 0x71400a81870942 0x51c339868b0d36 0x2401a852b001e 0x1c1558248801f)))))) (q (q (q (q (q (w 0x2fc00c864e802b 0xdfc01b81b9000a 0x1c0b9808f002a 0x66010826a802b) (w 0x1c004833b0d55 0x183400a83f88037 0x3dc22881730c2e 0x560038009094a)) (q (w 0x8608287d507fd 0x1b424380f30679 0x19e445a801d00e6 0x70c11380771186) (w 0x8c09f800904d2 0x1b1c20e401d800e 0x83c002859b004e 0x740b1817b003e))) (q (q (w 0x128402d80f7011e 0xf441ba837306da 0x105401682af086e 0x8400380910272) (w 0xdd4333843f07f6 0xf4415789b106da 0x4e43c086a1005a 0x54296805b082a)) (q (w 0x257200ac4a50072 0x764db85530a1a 0x7400d80150d2d 0x114400780f7094a) (w 0x3e354868f0012 0x5600380090031 0x188c05a813d02ed 0x19dc00183ef000e)))) (q (q (q (w 0xe435586710d42 0x113c04885c48007 0xe0422f861b005e 0x5cc0ed80150526) (w 0x660038415001e 0xba4260816b037d 0x186c2ec859d0de2 0x85c1c0845f0c4a)) (q (w 0x128400384150dc2 0xe400780030032 0x5cc0ed80148033 0x4a40e14015800e) (w 0x7dc0fa803b007e 0x1ec0dc80130066 0x76c00a8513001a 0x36003813302e6))) (q (q (w 0xb7c26b84510931 0x4c01486a08027 0x64007800d042e 0x19dc01c80030a56) (w 0x167413c87ae8007 0x36003845f0c4a 0xa9417f82bd05a1 0x2aa009c5490b6a)) (q (w 0x155a001c68f0006 0x135c2288019856e 0x185c28c800f05be 0x540ed800902e6) (w 0x33c000401b800e 0xab402d8011117a 0x4e40c382170942 0x189419c4001800e))))) (q (q (q (q (w 0xd4c02d88870bda 0x128400082170272 0x1a3c001800f0036 0x1c15880188003) (w 0x106c00a84d708a2 0x240ed81730c2e 0x4a008c00f000e 0xbe2009c0070282)) (q (w 0x22c12e86030b1a 0x61c0fd807d0202 0x164a00cc00700b6 0x3430d831b008a) (w 0x16c1c08789132e 0x123c0e48276801b 0x16740f686c30c8e 0x157c4ec80f90b32))) (q (q (w 0x26c04a8593001a 0xc5418d80191152 0x16c030818703a6 0x98a00dc0070702) (w 0x176c2a1850308fa 0x1b9438385190d56 0xac420584150ce2 0x4c355401d800e)) (q (w 0x3e44d989d88027 0x99400685930476 0x61c048809b1152 0x62006c00700b6) (w 0x341c0801b099a 0x2b4013801d0026 0x128401c86970562 0xc0078011000e)))) (q (q (q (w 0x2a2000c68f0002 0x1c1234003800e 0x3e00385ba801b 0x1712008c0070855) (w 0x1c15d4013800e 0x6e00385dc8033 0x19ea00ec0070c2d 0x1c0b9401f800e)) (q (w 0x154400e841a800f 0x8e00086a48043 0x204a013c677035a 0x1c00481db003a) (w 0x2e0aa800a8053 0x1aa2016c8e90009 0xdbc0114027804e 0x1c0048020805f))) (q (q (w 0x9c01785390512 0x8634786a90046 0x92013c0cb144d 0x482012c62706b6) (w 0x16742f4882709b6 0xc1c1dd86030bfe 0x2ae2017c09b0946 0xa433b40338012)) (q (w 0x4a014c0010d4a 0x44019810f023a 0x119c2f488350cce 0x1834305846908c6) (w 0x127418b89d70836 0x34c1cf8015003a 0x52c350802b0d3e 0x1c0ed80290046)))))))) (q (q (q (q (w 0x1e01084d70012 0x4602c83850225 0x3e414b83410771 0xd4c51782771466) (w 0x1664361859b0de2 0x1674323859f0baa 0x61c2518217104a 0x8c00586768027)) (q (w 0x9d418d86548017 0xf400b80c90abe 0x9c00982c5058e 0x108426784cd005e) (w 0x189c012858910fa 0x168437886c70d86 0x16c412859b0b32 0x1a7c4a581430d56))) (q (q (w 0x85c24f81870012 0x2c3888697088e 0x84003850d07d6 0xc01640098046) (w 0x3240af801f021a 0x127c00880310cce 0x2ac33b821707ee 0x2435286a10042)) (q (w 0x14e2000c0070002 0x1a3c00380010012 0x400c82d88003 0x12001c001001e) (w 0xc07880ed0036 0x1001a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h51 h58 h59 h63 h64 h78 h79 h92 h100 h114 h115 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1169 85),(R u37 Z2290 37),Z3713⟩,⟨Z401,(R Z1391 u92 92),(R u114 Z2586 114),Z4041⟩,⟨(R (R Z589 u28 28) u44 44),Z1712,(R u121 Z2939 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z941,(R u36 Z2028 36),Z3432,Z941⟩⟩,⟨⟨(R u65 Z70 65),Z1215,(R u78 Z2362 78),Z3762⟩,⟨(R Z480 u14 14),Z1518,(R u51 (R u36 Z2657 36) 51),(R (R Z4132 u63 63) u127 127)⟩,⟨(R u78 Z719 78),Z1809,(R u57 Z3111 57),(R u78 Z719 78)⟩,⟨(R Z1011 u28 28),(R u57 Z2070 57),Z3514,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2409,Z3829⟩,⟨(R u78 Z503 78),(R u78 Z1546 78),Z2793,(R u78 Z503 78)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1907 37),(R Z3209 u122 122),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1066 85),Z2156,Z3577,(R u85 Z1066 85)⟩⟩,⟨⟨Z173,Z1331,Z2467,Z3902⟩,⟨(R u79 Z543 79),Z1608,(R Z2884 u64 64),(R u79 Z543 79)⟩,⟨Z822,(R u37 Z1972 37),Z3322,Z822⟩,⟨(R u85 Z1111 85),Z2219,Z3641,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1187,Z2325,Z3719⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R (R u114 Z2592 114) u122 122),Z4056⟩,⟨(R Z612 u92 92),(R (R Z1737 u33 33) u50 50),(R u121 Z2944 121),(R Z612 u92 92)⟩,⟨(R u51 Z946 51),Z2045,Z3437,(R u51 Z946 51)⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R u78 Z2368 78),Z3786⟩,⟨Z488,Z1530,(R u124 (R u114 Z2688 114) 124),(R (R Z4164 u63 63) u127 127)⟩,⟨(R u79 Z771 79),(R u36 Z1831 36),(R (R Z3155 u117 117) u127 127),(R u79 Z771 79)⟩,⟨Z1016,(R u121 Z2093 121),Z3521,Z1016⟩⟩,⟨⟨Z149,(R u121 Z1268 121),(R u79 Z2417 79),Z3854⟩,⟨Z512,Z1558,Z2799,Z512⟩,⟨(R u79 Z810 79),(R u101 Z1932 101),(R u124 Z3303 124),(R u79 Z810 79)⟩,⟨(R u21 Z1078 21),(R Z2167 u122 122),Z3608,(R u21 Z1078 21)⟩⟩,⟨⟨Z181,(R Z1339 u122 122),Z2480,Z3923⟩,⟨Z547,(R (R Z1631 u28 28) u64 64),Z2908,Z547⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1988 101),Z3328,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1130 21),(R u124 Z2252 124),Z3656,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1195,Z2335,Z3749⟩,⟨Z459,Z1496,(R (R u51 Z2615 51) u59 59),Z4069⟩,⟨(R Z616 u92 92),Z1765,(R u121 Z3041 121),(R Z616 u92 92)⟩,⟨Z967,Z2052,Z3491,Z967⟩⟩,⟨⟨(R u1 Z103 1),Z1223,(R u78 Z2373 78),Z3810⟩,⟨Z495,(R u78 Z1538 78),Z2768,Z495⟩,⟨(R u79 Z775 79),(R (R u36 Z1843 36) u44 44),(R (R Z3179 u58 58) u64 64),(R u79 Z775 79)⟩,⟨(R Z1036 u92 92),(R u121 Z2106 121),Z3563,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),Z1288,Z2435,Z3873⟩,⟨Z521,(R u79 Z1582 79),Z2842,Z521⟩,⟨(R u78 Z814 78),(R u101 Z1937 101),(R u124 Z3307 124),(R u78 Z814 78)⟩,⟨(R u21 Z1085 21),Z2188,Z3615,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1363 u28 28) u59 59),Z2485,Z3931⟩,⟨(R u79 Z555 79),Z1647,(R u57 Z2925 57),(R u79 Z555 79)⟩,⟨(R u114 Z922 114),Z2009,Z3337,(R u114 Z922 114)⟩,⟨(R u21 Z1142 21),(R u124 Z2261 124),Z3663,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1201,Z2346,Z3758⟩,⟨Z473,Z1507,(R (R u51 Z2620 51) u59 59),Z4115⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1774 36),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z985 u81 81) u115 115),(R Z2062 u100 100),Z3508,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z118 65),Z1227,Z2383,Z3823⟩,⟨Z499,(R u78 Z1542 78),(R (R Z2778 u50 50) u53 53),Z499⟩,⟨Z796,(R u101 Z1891 101),Z3200,Z796⟩,⟨(R Z1041 u92 92),(R (R Z2140 u44 44) u58 58),Z3569,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1312 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3877⟩,⟨(R Z533 u15 15),(R u79 Z1591 79),Z2862,(R Z533 u15 15)⟩,⟨(R u78 Z818 78),(R u37 Z1959 37),Z3317,(R u78 Z818 78)⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3619,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1367 u59 59),(R u114 Z2571 114),Z4017⟩,⟨Z566,(R Z1655 u92 92),(R u121 Z2935 121),Z566⟩,⟨(R u114 Z928 114),Z2019,Z3359,(R u114 Z928 114)⟩,⟨(R u85 Z1158 85),(R Z2271 u100 100),Z3707,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),(R u101 Z2304 101),Z3715⟩,⟨Z403,(R Z1392 u92 92),(R (R u114 Z2588 114) u122 122),(R (R Z4049 u63 63) u127 127)⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1723 36),(R u121 Z2941 121),(R (R Z590 u28 28) u44 44)⟩,⟨(R u51 Z943 51),(R u36 Z2029 36),Z3433,(R u51 Z943 51)⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R u78 Z2365 78),Z3763⟩,⟨(R Z481 u14 14),(R Z1524 u14 14),(R u36 Z2666 36),Z4137⟩,⟨(R u78 Z720 78),(R (R (R Z1814 u97 97) u100 100) u115 115),(R u57 Z3112 57),(R u78 Z720 78)⟩,⟨(R Z1013 u28 28),(R u57 Z2074 57),Z3515,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),(R u79 Z2412 79),Z3830⟩,⟨(R u78 Z504 78),Z1548,Z2794,(R u78 Z504 78)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1908 37),(R Z3210 u122 122),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2158,Z3578,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z175,(R (R Z1336 u92 92) u122 122),Z2473,Z3909⟩,⟨(R u79 Z544 79),Z1609,(R Z2885 u64 64),(R u79 Z544 79)⟩,⟨Z883,(R u101 Z1985 101),Z3323,Z883⟩,⟨(R u85 Z1112 85),Z2220,Z3652,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1189,Z2329,Z3721⟩,⟨(R u1 Z421 1),(R u85 Z1481 85),(R (R u114 Z2593 114) u122 122),Z4061⟩,⟨Z613,(R u114 Z1755 114),(R (R u121 Z2945 121) u122 122),Z613⟩,⟨(R u51 Z954 51),Z2046,Z3439,(R u51 Z954 51)⟩⟩,⟨⟨(R u1 Z91 1),Z1220,(R u78 Z2370 78),Z3789⟩,⟨Z489,(R u78 Z1532 78),(R u124 Z2691 124),(R (R Z4167 u63 63) u127 127)⟩,⟨(R u79 Z772 79),(R (R u36 Z1839 36) u44 44),Z3158,(R u79 Z772 79)⟩,⟨Z1021,(R u121 Z2096 121),Z3522,Z1021⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1271 121),(R u79 Z2421 79),Z3861⟩,⟨Z515,(R (R Z1577 u15 15) u63 63),(R Z2803 u117 117),Z515⟩,⟨(R u79 Z811 79),(R u101 Z1933 101),Z3304,(R u79 Z811 79)⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),Z3610,(R u21 Z1080 21)⟩⟩,⟨⟨Z184,(R (R Z1340 u92 92) u122 122),Z2482,Z3924⟩,⟨Z548,(R (R Z1632 u28 28) u64 64),Z2911,Z548⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1995 101),Z3331,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1131 21),(R u124 Z2255 124),Z3658,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1197,Z2340,Z3752⟩,⟨Z462,Z1500,(R (R u51 Z2616 51) u59 59),Z4075⟩,⟨(R Z617 u92 92),(R u36 Z1770 36),(R u124 Z3084 124),(R Z617 u92 92)⟩,⟨Z968,Z2053,Z3495,Z968⟩⟩,⟨⟨(R u65 Z115 65),Z1224,(R u78 Z2374 78),Z3813⟩,⟨(R u78 Z496 78),Z1539,Z2769,(R u78 Z496 78)⟩,⟨Z777,(R (R u36 Z1844 36) u44 44),(R (R Z3180 u58 58) u64 64),Z777⟩,⟨(R Z1037 u92 92),Z2117,Z3564,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z157 36),Z1305,Z2437,Z3874⟩,⟨Z522,Z1584,(R (R (R Z2853 u115 115) u117 117) u127 127),Z522⟩,⟨(R u78 Z815 78),(R u101 Z1938 101),(R u124 Z3308 124),(R u78 Z815 78)⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3616,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1364 u28 28) u59 59),Z2486,Z3936⟩,⟨(R u79 Z556 79),Z1648,(R u57 Z2926 57),(R u79 Z556 79)⟩,⟨(R u114 Z924 114),Z2011,Z3339,(R u114 Z924 114)⟩,⟨(R u21 Z1144 21),Z2262,Z3665,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1202,(R Z2353 u14 14),Z3759⟩,⟨Z474,Z1511,Z2647,Z4120⟩,⟨(R u78 Z704 78),(R u51 (R u36 Z1775 36) 51),(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u78 Z704 78)⟩,⟨(R (R Z988 u81 81) u115 115),(R Z2063 u100 100),Z3509,(R (R Z988 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2387,Z3826⟩,⟨Z500,(R u78 Z1543 78),(R u114 Z2790 114),Z500⟩,⟨Z797,(R u101 Z1895 101),(R Z3205 u122 122),Z797⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),Z3570,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1313 u58 58),(R (R Z2458 u44 44) u64 64),Z3878⟩,⟨(R u79 Z539 79),(R u79 Z1596 79),Z2869,(R u79 Z539 79)⟩,⟨(R u78 Z819 78),(R u37 Z1960 37),Z3318,(R u78 Z819 78)⟩,⟨(R u85 Z1108 85),Z2205,Z3620,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1388 u92 92),(R u114 Z2579 114),Z4019⟩,⟨Z567,Z1656,(R u121 Z2936 121),Z567⟩,⟨(R u114 Z929 114),(R u36 Z2022 36),Z3412,(R u114 Z929 114)⟩,⟨(R u85 Z1159 85),Z2276,Z3708,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1180,(R u101 Z2310 101),Z3716⟩,⟨Z404,Z1393,(R (R u114 Z2589 114) u122 122),Z4050⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1725 36),(R u121 Z2942 121),(R (R Z591 u28 28) u44 44)⟩,⟨Z944,(R u36 Z2030 36),Z3434,Z944⟩⟩,⟨⟨Z87,Z1217,Z2366,Z3764⟩,⟨(R Z484 u14 14),Z1527,(R u124 (R u114 Z2684 114) 124),(R (R Z4140 u63 63) u127 127)⟩,⟨(R u78 Z721 78),(R u36 Z1822 36),(R u121 Z3137 121),(R u78 Z721 78)⟩,⟨(R Z1014 u28 28),(R u57 Z2076 57),Z3517,(R Z1014 u28 28)⟩⟩,⟨⟨Z139,(R u57 Z1251 57),Z2413,Z3831⟩,⟨Z505,Z1553,(R u114 Z2796 114),Z505⟩,⟨(R u79 Z808 79),(R u37 Z1910 37),(R u124 Z3301 124),(R u79 Z808 79)⟩,⟨Z1076,(R Z2164 u122 122),Z3579,Z1076⟩⟩,⟨⟨Z178,(R (R Z1337 u92 92) u122 122),Z2477,Z3914⟩,⟨(R u79 Z545 79),(R (R Z1628 u28 28) u64 64),Z2906,(R u79 Z545 79)⟩,⟨Z894,(R u101 Z1986 101),Z3325,Z894⟩,⟨Z1128,Z2221,Z3653,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1191,Z2330,Z3722⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),(R u51 Z2604 51),Z4063⟩,⟨(R Z614 u92 92),(R u114 Z1758 114),(R u124 (R u121 Z3028 121) 124),(R Z614 u92 92)⟩,⟨(R u51 Z956 51),Z2047,Z3488,(R u51 Z956 51)⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R u78 Z2371 78),Z3791⟩,⟨(R u78 Z491 78),(R u78 Z1536 78),Z2753,(R u78 Z491 78)⟩,⟨(R u79 Z773 79),(R (R u36 Z1840 36) u44 44),Z3166,(R u79 Z773 79)⟩,⟨Z1028,(R u121 Z2100 121),Z3524,Z1028⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1274 121),(R u79 Z2426 79),Z3866⟩,⟨Z516,(R (R Z1579 u15 15) u63 63),(R u51 Z2812 51),Z516⟩,⟨(R u79 Z812 79),(R u101 Z1934 101),Z3305,(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),(R Z2169 u122 122),Z3613,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z191 u100 100),Z1341,Z2483,Z3925⟩,⟨(R u79 Z550 79),Z1636,(R u57 Z2923 57),(R u79 Z550 79)⟩,⟨Z920,(R u101 Z1997 101),Z3333,Z920⟩,⟨(R u21 Z1133 21),Z2256,Z3660,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1199,Z2341,Z3753⟩,⟨Z463,Z1501,(R (R u51 Z2618 51) u59 59),Z4077⟩,⟨(R u79 (R u78 Z645 78) 79),(R u51 (R u36 Z1771 36) 51),(R u124 Z3095 124),(R u79 (R u78 Z645 78) 79)⟩,⟨Z970,Z2057,Z3500,Z970⟩⟩,⟨⟨(R u65 Z116 65),Z1225,(R u78 Z2375 78),Z3816⟩,⟨(R u78 Z497 78),(R u78 Z1540 78),Z2773,(R u78 Z497 78)⟩,⟨Z794,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3181 u58 58) u64 64),Z794⟩,⟨(R Z1039 u92 92),Z2135,Z3566,(R Z1039 u92 92)⟩⟩,⟨⟨Z158,(R (R Z1310 u28 28) u58 58),Z2439,Z3875⟩,⟨Z528,(R u79 Z1585 79),(R (R (R Z2858 u115 115) u117 117) u127 127),Z528⟩,⟨(R u78 Z816 78),(R u101 Z1941 101),(R u124 Z3309 124),(R u78 Z816 78)⟩,⟨(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),Z3617,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1365 u28 28) u59 59),Z2487,Z3938⟩,⟨(R u79 Z557 79),(R Z1653 u92 92),(R u57 Z2927 57),(R u79 Z557 79)⟩,⟨(R u114 Z925 114),(R u36 Z2016 36),Z3341,(R u114 Z925 114)⟩,⟨(R u85 Z1156 85),(R u124 Z2265 124),Z3668,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1213,(R u78 Z2359 78),Z3760⟩,⟨Z475,Z1513,(R u51 (R u36 Z2653 36) 51),Z4122⟩,⟨(R u78 Z714 78),(R u51 Z1782 51),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u78 Z714 78)⟩,⟨Z989,Z2064,Z3510,Z989⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),(R (R Z2406 u15 15) u63 63),Z3827⟩,⟨Z501,Z1544,(R u114 Z2791 114),Z501⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3206 u122 122),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),Z3572,(R u85 Z1060 85)⟩⟩,⟨⟨Z162,(R (R Z1314 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3879⟩,⟨Z541,(R Z1601 u127 127),(R Z2880 u64 64),Z541⟩,⟨Z820,(R u37 Z1969 37),Z3319,Z820⟩,⟨(R u85 Z1109 85),Z2217,Z3632,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1389 u92 92),(R u114 Z2580 114),Z4030⟩,⟨Z576,(R Z1657 u92 92),(R u121 Z2937 121),Z576⟩,⟨(R Z930 u81 81),(R u36 Z2023 36),Z3417,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3710,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1182,(R u101 Z2317 101),Z3718⟩,⟨Z405,(R u21 Z1449 21),(R (R u114 Z2591 114) u122 122),Z4054⟩,⟨Z604,(R u36 Z1727 36),(R u121 Z2943 121),Z604⟩,⟨(R u51 Z945 51),Z2031,Z3436,(R u51 Z945 51)⟩⟩,⟨⟨Z88,Z1218,Z2367,Z3784⟩,⟨(R u78 Z486 78),(R u78 Z1529 78),(R u114 Z2686 114),Z4163⟩,⟨(R u78 Z723 78),(R u36 Z1830 36),(R u121 Z3138 121),(R u78 Z723 78)⟩,⟨(R Z1015 u28 28),(R u57 Z2080 57),Z3519,(R Z1015 u28 28)⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u79 Z2415 79),Z3832⟩,⟨Z509,Z1554,(R u114 Z2797 114),Z509⟩,⟨(R u79 Z809 79),(R u37 Z1911 37),(R u124 Z3302 124),(R u79 Z809 79)⟩,⟨(R u21 Z1077 21),(R Z2166 u122 122),Z3598,(R u21 Z1077 21)⟩⟩,⟨⟨Z179,(R (R Z1338 u92 92) u122 122),Z2478,(R (R Z3917 u63 63) u127 127)⟩,⟨Z546,(R (R Z1629 u28 28) u64 64),Z2907,Z546⟩,⟨Z897,(R u101 Z1987 101),Z3327,Z897⟩,⟨Z1129,Z2222,Z3654,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,Z2332,Z3724⟩,⟨Z455,(R u85 Z1487 85),(R u51 Z2613 51),(R (R Z4064 u63 63) u127 127)⟩,⟨(R Z615 u92 92),(R (R Z1760 u97 97) u100 100),(R u124 (R u121 Z3029 121) 124),(R Z615 u92 92)⟩,⟨(R Z957 u17 17),Z2051,Z3489,(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),Z1222,Z2372,Z3792⟩,⟨(R u78 Z492 78),Z1537,Z2767,(R u78 Z492 78)⟩,⟨(R u79 Z774 79),(R (R u36 Z1842 36) u44 44),Z3178,(R u79 Z774 79)⟩,⟨Z1031,(R u121 Z2102 121),Z3525,Z1031⟩⟩,⟨⟨Z155,(R u121 Z1277 121),(R Z2429 u127 127),Z3868⟩,⟨Z520,Z1580,(R u51 Z2813 51),Z520⟩,⟨(R u79 Z813 79),(R u101 Z1936 101),Z3306,(R u79 Z813 79)⟩,⟨(R u21 Z1083 21),Z2170,Z3614,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1358,Z2484,Z3929⟩,⟨(R u79 Z551 79),Z1641,(R u57 Z2924 57),(R u79 Z551 79)⟩,⟨Z921,(R u101 Z1998 101),Z3335,Z921⟩,⟨(R u21 Z1140 21),(R u124 Z2259 124),Z3661,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1200,Z2343,Z3756⟩,⟨Z469,Z1504,(R (R u51 Z2619 51) u59 59),(R (R Z4078 u63 63) u127 127)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u51 (R u36 Z1773 36) 51),(R u124 (R Z3099 u122 122) 124),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z984 u81 81) u115 115),(R Z2058 u100 100),Z3501,(R (R Z984 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z117 65),Z1226,Z2382,Z3817⟩,⟨(R u78 Z498 78),Z1541,(R (R Z2776 u50 50) u53 53),(R u78 Z498 78)⟩,⟨Z795,(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64),Z795⟩,⟨(R Z1040 u92 92),(R (R Z2138 u44 44) u58 58),Z3568,(R Z1040 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1311 u28 28) u58 58),Z2444,Z3876⟩,⟨Z532,(R u79 Z1587 79),Z2859,Z532⟩,⟨(R u78 Z817 78),Z1958,(R Z3314 u127 127),(R u78 Z817 78)⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3618,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1366 u28 28) u59 59),Z2488,(R (R Z3939 u63 63) u127 127)⟩,⟨Z565,(R Z1654 u92 92),(R u57 Z2928 57),Z565⟩,⟨(R u114 Z927 114),(R u36 Z2017 36),Z3352,(R u114 Z927 114)⟩,⟨(R u85 Z1157 85),(R u124 Z2268 124),Z3670,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1214,Z2361,Z3761⟩,⟨Z479,Z1515,(R u51 Z2654 51),(R (R Z4123 u63 63) u127 127)⟩,⟨(R u78 Z718 78),(R u51 Z1785 51),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u78 Z718 78)⟩,⟨Z990,(R u57 Z2067 57),Z3512,Z990⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),(R (R Z2408 u15 15) u63 63),Z3828⟩,⟨(R u78 Z502 78),(R u78 Z1545 78),(R u114 Z2792 114),(R u78 Z502 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1906 37),(R Z3207 u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1062 85),Z2154,Z3574,(R u85 Z1062 85)⟩⟩,⟨⟨Z172,Z1319,(R (R Z2461 u44 44) u64 64),Z3881⟩,⟨Z542,Z1606,(R Z2881 u64 64),Z542⟩,⟨Z821,(R u37 Z1970 37),Z3321,Z821⟩,⟨(R u85 Z1110 85),Z2218,Z3635,(R u85 Z1110 85)⟩⟩,⟨⟨Z400,(R Z1390 u92 92),(R u114 Z2583 114),(R (R Z4033 u63 63) u127 127)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1658 u92 92),(R u121 Z2938 121),(R (R Z588 u28 28) u44 44)⟩,⟨Z936,Z2025,Z3424,Z936⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),Z3712,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
