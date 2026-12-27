import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2599016 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617327796375) (lf 69826572574767) (lf 16912449560)) (node (lf 46730922074131) (lf 14295801989) (lf 141304224653533) (lf 12214599734)) (node (lf 99517145063557) (lf 7584096337) (lf 3178801) (lf 138554572243056)) (node (lf 15906349229) (lf 68725987057749) (lf 3342691) (lf 15906349229))) (node (node (lf 4630585349) (lf 16845856923) (lf 141303419363565) (lf 14362001443)) (node (lf 1237015) (lf 1477237857751449668) (lf 3162371) (lf 16912449600)) (node (lf 11342766215) (lf 1744981) (lf 3277117) (lf 11342766215)) (node (lf 1450033) (lf 69825498701911) (lf 3506547) (lf 1450033))) (node (node (lf 4765048839) (lf 139100905971885) (lf 1728691) (lf 98967321215016)) (node (lf 14429905047) (lf 1679437) (lf 3383707) (lf 1032259)) (node (lf 97318121824421) (lf 1540282755446358086) (lf 3539273) (lf 97318121824421)) (node (lf 1466419) (lf 15839297700) (lf 3473791) (lf 1466419))) (node (node (lf 2751668233) (lf 175926223028272) (lf 8523833435) (lf 12080144436)) (node (lf 1564827) (lf 7449862223) (lf 3211559) (lf 14362329174)) (node (lf 1925295) (lf 14564376788) (lf 3424599) (lf 1925295)) (node (lf 1387141674136125460) (lf 1941613) (lf 1032208) (lf 1387141674136125460)))) (node (node (node (lf 9518817198302440767492) (lf 1107986125593821334) (lf 16175194287) (lf 12080021539)) (node (lf 46732801155093) (lf 5839052807) (lf 1153060609606779068) (lf 16644489270)) (node (lf 11611185285) (lf 1728595) (lf 3391797) (lf 16912466044)) (node (lf 4228259887) (lf 12839492372788973043788) (lf 3285391) (lf 4228259887))) (node (node (lf 11074084997) (lf 68723839311931) (lf 1153054011731837104) (lf 876579)) (node (lf 47830433718279) (lf 1477237857751433224) (lf 3227907) (lf 14362001475)) (node (lf 6715398561535624495238) (lf 1531270608053633044) (lf 3440961) (lf 6715398561535624495238)) (node (lf 62126769446959) (lf 14967070935) (lf 3219847) (lf 62126769446959))) (node (node (lf 13355901063) (lf 35738356244535) (lf 16712130743) (lf 13087604776)) (node (lf 1261021641035644936) (lf 7315497029) (lf 3211543) (lf 14227955796)) (node (lf 792726454291169416) (lf 119311441748167) (lf 3260747) (lf 792726454291169416)) (node (lf 3691405331) (lf 15973531814) (lf 11274616848) (lf 3691405331))) (node (node (lf 1543675923) (lf 581699) (lf 16980598971) (lf 12080382004)) (node (lf 319523) (lf 14966972615) (lf 3375401) (lf 2031712)) (node (lf 3288703013) (lf 6376104027) (lf 3277149) (lf 3288703013)) (node (lf 103366241173668) (lf 13429788191944845393964) (lf 12080021528) (lf 103366241173668)))) (node (node (node (lf 1597573) (lf 4094124083) (lf 1974385) (lf 524323)) (node (lf 10182981059645083369476) (lf 14430036103) (lf 1720444884832075870) (lf 1597504)) (node (lf 30239724216359) (lf 5839151123) (lf 3522869) (lf 30239724216359)) (node (lf 7449600047) (lf 139103053717709) (lf 3408241) (lf 7449600047))) (node (node (lf 13221666949) (lf 68723839311917) (lf 1007667) (lf 16107044899)) (node (lf 10256632912558071889926) (lf 1679555) (lf 3318163) (lf 1925187)) (node (lf 26940786663433) (lf 119311307415701) (lf 3547567) (lf 26940786663433)) (node (lf 62126769446957) (lf 193520556818524) (lf 3416479) (lf 62126769446957))) (node (node (lf 1677795335) (lf 69823350956079) (lf 140754200477912) (lf 11275165736)) (node (lf 1269907) (lf 15906480325) (lf 3408153) (lf 138552693194836)) (node (lf 385069) (lf 118211661586583) (lf 3375445) (lf 385069)) (node (lf 12550856883) (lf 7584161833) (lf 548880) (lf 12550856883))) (node (node (lf 14161191059) (lf 1630403) (lf 1711436586065690716) (lf 16644472884)) (node (lf 1368227) (lf 16040714383) (lf 3506473) (lf 16108052592)) (node (lf 7315234853) (lf 14698569883) (lf 3375457) (lf 7315234853)) (node (lf 103366241058964) (lf 139104396091597) (lf 1597464) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 16845873339) (lf 13577312605488510992432) (lf 1335363)) (node (lf 12147925125) (lf 5436399625) (lf 141304224751857) (lf 876608)) (node (lf 100617059377319) (lf 14698602707) (lf 3473719) (lf 100617059377319)) (node (lf 11745419407) (lf 1826911) (lf 3506545) (lf 11745419407))) (node (node (lf 2617319431) (lf 12685107381) (lf 2023635) (lf 16912449571)) (node (lf 14429642899) (lf 1794255) (lf 3449251) (lf 2031683)) (node (lf 10920940892388331929636) (lf 990909030104334484) (lf 3408201) (lf 10920940892388331929636)) (node (lf 62126769446929) (lf 15906414757) (lf 3359103) (lf 62126769446929))) (node (node (lf 2751537157) (lf 12819292335) (lf 2056315) (lf 138549740404776)) (node (lf 14698111123) (lf 5436465223) (lf 3522841) (lf 15772336214)) (node (lf 1433773) (lf 9076770979996205891734) (lf 3490133) (lf 1433773)) (node (lf 1482805) (lf 1007723) (lf 1925136) (lf 1482805))) (node (node (lf 14161240211) (lf 5704818693) (lf 141304224768237) (lf 12214362166)) (node (lf 29139809902597) (lf 62128917192783) (lf 3244331) (lf 16913358972)) (node (lf 15906250925) (lf 53332555817045) (lf 3490145) (lf 15906250925)) (node (lf 1396149973036711958) (lf 139104127393965) (lf 876568) (lf 1396149973036711958))))) (node (node (node (node (lf 286727) (lf 855784546461073558) (lf 69826438094895) (lf 1032216)) (node (lf 46732801122323) (lf 954875284410613892) (lf 141304224653501) (lf 12214689846)) (node (lf 12148088997) (lf 6510223377) (lf 3211569) (lf 16107159664)) (node (lf 8707709976289488437388) (lf 68725987057741) (lf 3178861) (lf 8707709976289488437388))) (node (node (lf 2483200005) (lf 9224227824150620029082) (lf 132507192107185) (lf 14362632278)) (node (lf 30238247673875) (lf 1477224662940811272) (lf 3187075) (lf 1032256)) (node (lf 12282355879) (lf 51132995510293) (lf 3350935) (lf 12282355879)) (node (lf 35737416622121) (lf 69825498701903) (lf 3252619) (lf 35737416622121))) (node (node (lf 11208302727) (lf 16980091061) (lf 137455463973042) (lf 100066832859176)) (node (lf 118209782145159) (lf 6241787981) (lf 3178773) (lf 1597566)) (node (lf 92919941079177) (lf 1540282755446358038) (lf 3162443) (lf 92919941079177)) (node (lf 3691421747) (lf 16040648871) (lf 3506559) (lf 3691421747))) (node (node (lf 9195012228) (lf 175926223011888) (lf 8523833403) (lf 13087703092)) (node (lf 999903581216882830) (lf 7449731087) (lf 3227943) (lf 876640)) (node (lf 1925307) (lf 16644776150) (lf 3490135) (lf 1925307)) (node (lf 1387137825643986964) (lf 68727060930637) (lf 286744) (lf 1387137825643986964)))) (node (node (node (lf 1106053) (lf 1107989974220062870) (lf 132507191861423) (lf 12080930868)) (node (lf 46732801122309) (lf 12027664488512300269574) (lf 1139548160517701820) (lf 138550679928886)) (node (lf 12148056197) (lf 5839167571) (lf 3424565) (lf 12148056197)) (node (lf 7449485359) (lf 139103053766869) (lf 3309935) (lf 7449485359))) (node (node (lf 13221568645) (lf 68723570860085) (lf 1085498367919390896) (lf 1925155)) (node (lf 47832447000599) (lf 647245) (lf 3252619) (lf 786499)) (node (lf 1384489) (lf 1531274456545656852) (lf 3473729) (lf 1384489)) (node (lf 35737416605737) (lf 14967038159) (lf 3309947) (lf 35737416605737))) (node (node (lf 13356032135) (lf 69823350956091) (lf 2023639) (lf 116559507521576)) (node (lf 153933305790472) (lf 7315628109) (lf 3227927) (lf 15772319828)) (node (lf 92919873962120) (lf 119311441748119) (lf 3293515) (lf 92919873962120)) (node (lf 12282405043) (lf 16510402726) (lf 12080021520) (lf 12282405043))) (node (node (lf 5570224147) (lf 680003) (lf 16846119099) (lf 12080472116)) (node (lf 417827) (lf 16040714439) (lf 3408169) (lf 16912449632)) (node (lf 4094042157) (lf 6376087635) (lf 3293533) (lf 4094042157)) (node (lf 103366241173652) (lf 16980517101) (lf 12214255640) (lf 103366241173652)))) (node (node (node (lf 1335431) (lf 8254890043) (lf 62129856946225) (lf 1335360)) (node (lf 12147925139) (lf 963883583311200390) (lf 1720444884832075838) (lf 14227767360)) (node (lf 30239321546759) (lf 14430150867) (lf 3359031) (lf 30239321546759)) (node (lf 11879702695) (lf 14832804045) (lf 3441009) (lf 11879702695))) (node (node (lf 13221798021) (lf 68723570810925) (lf 679987) (lf 16107462768)) (node (lf 10256777027746147745798) (lf 1794253) (lf 3326211) (lf 1597547)) (node (lf 57727649128487) (lf 990910679573217476) (lf 3227975) (lf 57727649128487)) (node (lf 35737416572945) (lf 193520556818512) (lf 3441021) (lf 35737416572945))) (node (node (lf 2751537159) (lf 69823216705591) (lf 17181909238) (lf 15771959336)) (node (lf 1532059) (lf 13758931085) (lf 3424537) (lf 14228111444)) (node (lf 368675) (lf 9076798002144061571270) (lf 3391829) (lf 368675)) (node (lf 12282388627) (lf 893035) (lf 14227767312) (lf 12282388627))) (node (node (lf 12013723795) (lf 1728707) (lf 1711436586065690684) (lf 138550545711156)) (node (lf 1466531) (lf 1712209) (lf 3522857) (lf 2031723)) (node (lf 7315365933) (lf 16846119067) (lf 3408225) (lf 7315365933)) (node (lf 1499191) (lf 139104396091565) (lf 14227767320) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 12819325083) (lf 13577312605488510795824) (lf 1597603)) (node (lf 14295408773) (lf 7047094341) (lf 17249042680) (lf 1925184)) (node (lf 11745435815) (lf 14430134419) (lf 3506487) (lf 11745435815)) (node (lf 16040452263) (lf 53332690034775) (lf 3539313) (lf 16040452263))) (node (node (lf 4764803079) (lf 139100906021045) (lf 2023603) (lf 16912769148)) (node (lf 118209782145171) (lf 1925327) (lf 3482023) (lf 2031811)) (node (lf 10920940888539839889416) (lf 990910679573102740) (lf 3424585) (lf 10920940888539839889416)) (node (lf 91882494582086001678942224) (lf 1933508) (lf 3383707) (lf 91882494582086001678942224))) (node (node (lf 22541666230281) (lf 105015844192430) (lf 8523849851) (lf 11275321384)) (node (lf 1269909) (lf 6376005711) (lf 3293467) (lf 131955757547606)) (node (lf 1532077) (lf 9076798002144061472918) (lf 3539285) (lf 1532077)) (node (lf 33538661834773) (lf 1941739) (lf 16107044880) (lf 33538661834773))) (node (node (lf 7748434236364146507923) (lf 14295867589) (lf 141304224768221) (lf 13087719478)) (node (lf 10773096719422698307588) (lf 6510223437) (lf 3260715) (lf 1032299)) (node (lf 12684992677) (lf 68725987057755) (lf 3514795) (lf 12684992677)) (node (lf 1396146124410372118) (lf 9298240007368015970476) (lf 1925144) (lf 1396146124410372118))))) (node (node (node (node (lf 548871) (lf 1107989974220161190) (lf 13503521126143666798638) (lf 11274616867)) (node (lf 29138736029701) (lf 1630279) (lf 1153060609606910172) (lf 15772074038)) (node (lf 11342749829) (lf 62128917192721) (lf 3244337) (lf 16913465468)) (node (lf 1433647) (lf 68725718556749) (lf 3309933) (lf 1433647))) (node (node (lf 4630683653) (lf 1548349) (lf 141303419363505) (lf 786467)) (node (lf 47830433718291) (lf 1477237857080344584) (lf 3195139) (lf 14227767363)) (node (lf 11745419399) (lf 1531274456545771588) (lf 3375425) (lf 11745419399)) (node (lf 62125695688745) (lf 69825364451415) (lf 3449251) (lf 62125695688745))) (node (node (lf 13355786375) (lf 16980091053) (lf 2040055) (lf 11274813480)) (node (lf 13745439023113) (lf 7315529805) (lf 3227925) (lf 117661971955796)) (node (lf 792726454291169416) (lf 1540278906820018198) (lf 3195211) (lf 792726454291169416)) (node (lf 3959857203) (lf 16510730438) (lf 3539327) (lf 3959857203))) (node (node (lf 13758734477) (lf 1597507) (lf 114248139091603012690067514) (lf 116560312827956)) (node (lf 1335331) (lf 100949364644900102929432590) (lf 3309863) (lf 1925216)) (node (lf 1053944579064430754) (lf 16644776148) (lf 3539287) (lf 1053944579064430754)) (node (lf 1387141674136010772) (lf 68727060930605) (lf 1335320) (lf 1387141674136010772)))) (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 16040714415) (lf 12214255651)) (node (lf 10182836929063844724740) (lf 14430101703) (lf 1153060608667254972) (lf 12214845494)) (node (lf 6641602578041397330052) (lf 6107603027) (lf 3473717) (lf 6641602578041397330052)) (node (lf 4228243495) (lf 14832853205) (lf 3342703) (lf 4228243495))) (node (node (lf 13221601413) (lf 35738221977645) (lf 1153054011731607728) (lf 1335403)) (node (lf 47832446984211) (lf 12175328519692063703106) (lf 3260675) (lf 1597536)) (node (lf 26940786663461) (lf 119311307530437) (lf 3506497) (lf 26940786663461)) (node (lf 62125695672361) (lf 53332690051153) (lf 3375485) (lf 62125695672361))) (node (node (lf 1122313) (lf 35738356211759) (lf 2023607) (lf 117659019165736)) (node (lf 153933305774088) (lf 14027432133) (lf 3277079) (lf 131955623329876)) (node (lf 96768366002312) (lf 122610110881991) (lf 3342667) (lf 96768366002312)) (node (lf 12550840499) (lf 135255903748262) (lf 12214255632) (lf 12550840499))) (node (node (lf 10134659219) (lf 811075) (lf 1135045110511911098) (lf 15772057652)) (node (lf 811043) (lf 13893165199) (lf 3424553) (lf 1032288)) (node (lf 7315267629) (lf 104576584825608357357961242) (lf 3342685) (lf 7315267629)) (node (lf 99517749035156) (lf 16175177933) (lf 524312) (lf 99517749035156)))) (node (node (node (lf 1597575) (lf 12819341499) (lf 62129856913457) (lf 548899)) (node (lf 14295408787) (lf 5436399685) (lf 1720444884831944766) (lf 14362001472)) (node (lf 10846892702916925472774) (lf 14698586323) (lf 3408183) (lf 10846892702916925472774)) (node (lf 16040468655) (lf 16980353237) (lf 3457393) (lf 16040468655))) (node (node (lf 1105927) (lf 11658630518499585720364) (lf 1666398938913718322) (lf 2031651)) (node (lf 10256777044238822162438) (lf 1925325) (lf 3350935) (lf 16107044931)) (node (lf 57727112224777) (lf 990910679573217428) (lf 3342663) (lf 57727112224777)) (node (lf 62126769446953) (lf 193520556802128) (lf 3506557) (lf 62126769446953))) (node (node (lf 22541666164741) (lf 69823216672815) (lf 16712122584) (lf 131952670539816)) (node (lf 1794203) (lf 8707854109071898083468) (lf 3473689) (lf 14362083414)) (node (lf 876591) (lf 8191327264458147414166) (lf 3424597) (lf 876591)) (node (lf 12550824083) (lf 909419) (lf 14362001424) (lf 12550824083))) (node (node (lf 14161207443) (lf 1613893) (lf 1711436586065559612) (lf 12080627764)) (node (lf 1351717) (lf 6510223439) (lf 3162411) (lf 2031851)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3440993) (lf 11879686309)) (node (lf 34638307680279) (lf 16980484301) (lf 14362001432) (lf 34638307680279)))) (node (node (node (lf 1089541) (lf 16845889723) (lf 13577312605488242360368) (lf 14227767331)) (node (lf 14295670933) (lf 5436383241) (lf 17249042672) (lf 16107044928)) (node (lf 100616656707719) (lf 14698569875) (lf 3522871) (lf 100616656707719)) (node (lf 16040583343) (lf 69825498701915) (lf 3359091) (lf 16040583343))) (node (node (lf 2617434119) (lf 16980091067) (lf 2056403) (lf 1032227)) (node (lf 12282159239) (lf 1794243) (lf 3514795) (lf 16912449603)) (node (lf 10920940892388331929608) (lf 1761367) (lf 3457353) (lf 10920940892388331929608)) (node (lf 132503030849705) (lf 1933476) (lf 3408255) (lf 132503030849705))) (node (node (lf 1677860873) (lf 1441187619047702576) (lf 8389615707) (lf 100067638165556)) (node (lf 1810587) (lf 7449747535) (lf 3178789) (lf 16644751446)) (node (lf 1433763) (lf 9076798001593970114710) (lf 3359063) (lf 1433763)) (node (lf 33538661720085) (lf 1958123) (lf 2031632) (lf 33538661720085))) (node (node (lf 1220629) (lf 117111747289221) (lf 141304224768189) (lf 116560447045686)) (node (lf 99517413531813) (lf 7583965261) (lf 3309867) (lf 1925246)) (node (lf 11611185293) (lf 68725718605909) (lf 3539297) (lf 11611185293)) (node (lf 1396149973036613654) (lf 1957999) (lf 16107044888) (lf 1396149973036613654))))) (node (node (node (node (lf 286739) (lf 1107989974220161174) (lf 16175194319) (lf 11275624488)) (node (lf 46730922074117) (lf 5839118407) (lf 1153060609606910140) (lf 131953610063926)) (node (lf 12148121765) (lf 16107839694) (lf 3375413) (lf 2031742)) (node (lf 3288719399) (lf 12839492374438441861196) (lf 3211631) (lf 3288719399))) (node (node (lf 4630814725) (lf 35738222026805) (lf 141303419347121) (lf 1335392)) (node (lf 30238247673863) (lf 1477237857751449608) (lf 3219847) (lf 14228676692)) (node (lf 12282290311) (lf 1531274456545771540) (lf 3408193) (lf 12282290311)) (node (lf 35737416622097) (lf 69825364418639) (lf 3187075) (lf 35737416622097))) (node (node (lf 11208417415) (lf 1564735) (lf 16712130775) (lf 11274838056)) (node (lf 153933305790484) (lf 6241755205) (lf 3277077) (lf 14227865684)) (node (lf 96768366002340) (lf 1540282755446259734) (lf 3244363) (lf 96768366002340)) (node (lf 3959873587) (lf 16510730406) (lf 196624) (lf 3959873587))) (node (node (lf 44533509398537) (lf 565315) (lf 16980599003) (lf 117659824472116)) (node (lf 303139) (lf 14027448519) (lf 3326247) (lf 16107044960)) (node (lf 1417261) (lf 1794139) (lf 3440987) (lf 1417261)) (node (lf 103915996995749) (lf 13429734148749316948012) (lf 11274616856) (lf 103915996995749)))) (node (node (node (lf 1335429) (lf 4228358203) (lf 1080995317913600174) (lf 12215148598)) (node (lf 10182981044251920580612) (lf 13893165191) (lf 69826438225983) (lf 548928)) (node (lf 1368103) (lf 6107619411) (lf 3506485) (lf 1368103)) (node (lf 7449468967) (lf 16980353243) (lf 3375473) (lf 7449468967))) (node (node (lf 11074183301) (lf 68723839311925) (lf 1007699) (lf 1925283)) (node (lf 47832446984199) (lf 1695949) (lf 3293443) (lf 876611)) (node (lf 22542605918217) (lf 121510599237829) (lf 3522881) (lf 22542605918217)) (node (lf 35737416605713) (lf 1585320401457348688) (lf 3391869) (lf 35737416605713))) (node (node (lf 22541666164743) (lf 69823350956087) (lf 16577650871) (lf 11275075624)) (node (lf 155035032051730) (lf 14832738501) (lf 3375385) (lf 16644735060)) (node (lf 96768365985928) (lf 119311441649815) (lf 3359055) (lf 96768365985928)) (node (lf 12148170899) (lf 135255903748262) (lf 524304) (lf 12148170899))) (node (node (lf 10403094675) (lf 1614019) (lf 2072701) (lf 131953475846196)) (node (lf 1351843) (lf 16040845519) (lf 3457321) (lf 16107044971)) (node (lf 4094009381) (lf 16846151899) (lf 3318163) (lf 4094009381)) (node (lf 846776247694688404) (lf 16175177901) (lf 548888) (lf 846776247694688404)))) (node (node (node (lf 1335443) (lf 12685107379) (lf 13577312605488510992464) (lf 1597475)) (node (lf 117110136283283) (lf 4765294601) (lf 1720444884026638398) (lf 786496)) (node (lf 10846928735012479320070) (lf 14295916691) (lf 3424567) (lf 10846928735012479320070)) (node (lf 12819226791) (lf 16980353229) (lf 3482023) (lf 12819226791))) (node (node (lf 1543577607) (lf 11658900734477227950124) (lf 2056439) (lf 2031779)) (node (lf 12282159251) (lf 1695939) (lf 3416479) (lf 16107724912)) (node (lf 10920688686960707141640) (lf 972894631594852500) (lf 3375433) (lf 10920688686960707141640)) (node (lf 62125695639569) (lf 1594332548849745954) (lf 3539325) (lf 62125695639569))) (node (node (lf 1677795333) (lf 12819325111) (lf 17181909208) (lf 16644374568)) (node (lf 14698111123) (lf 1695823) (lf 3490073) (lf 14362173526)) (node (lf 10994736881380318609442) (lf 9076798002144061571222) (lf 3473749) (lf 10994736881380318609442)) (node (lf 6863008549520194945170) (lf 876643) (lf 786448) (lf 6863008549520194945170))) (node (node (lf 12013756563) (lf 5704884293) (lf 1711436585126035516) (lf 12214337590)) (node (lf 29140078370853) (lf 7583965263) (lf 3195179) (lf 16912449643)) (node (lf 12685025453) (lf 1810525) (lf 3473761) (lf 12685025453)) (node (lf 1396149973036711974) (lf 16980484269) (lf 786456) (lf 1396149973036711974)))) (node (node (node (lf 1409359877) (lf 12550824091) (lf 13577312604388730732592) (lf 14228414548)) (node (lf 117110136283269) (lf 7046995977) (lf 17249009904) (lf 2031680)) (node (lf 12282306727) (lf 8043744303020015894674) (lf 3178813) (lf 12282306727)) (node (lf 16040452239) (lf 53332690001999) (lf 3391859) (lf 16040452239))) (node (node (lf 4764917767) (lf 12685058221) (lf 2056371) (lf 1335422)) (node (lf 14429642887) (lf 1053962173398220994) (lf 3547567) (lf 16913031292)) (node (lf 10920940892388331913224) (lf 52232641372183) (lf 3490121) (lf 10920940892388331913224)) (node (lf 132503030833321) (lf 1605796) (lf 3441023) (lf 132503030833321))) (node (node (lf 2751602697) (lf 175926223028284) (lf 8389615675) (lf 12080119860)) (node (lf 990895282450497676) (lf 5302181903) (lf 3309861) (lf 138552827412566)) (node (lf 1532079) (lf 136903762043093) (lf 3408215) (lf 1532079)) (node (lf 1387141674136125476) (lf 2056427) (lf 16912449552) (lf 1387141674136125476))) (node (node (lf 29138736029715) (lf 13758931077) (lf 139105067180221) (lf 117659958689846)) (node (lf 11611218085) (lf 62128917192781) (lf 3326251) (lf 16644964464)) (node (lf 15906218149) (lf 53332555767885) (lf 3228003) (lf 15906218149)) (node (lf 105015642841255) (lf 69826572574799) (lf 2031640) (lf 105015642841255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82a232c3d908c9 0x15d2101c2030876 0xec4105c4d30b4a 0x1c360e582068e17) (w 0x1c3e04c810103e1 0xd0a388c45b0929 0x10bc19247138616 0x10bc24a471588e2)) (q (w 0x13042ae83468e2f 0x78238cc0cb099e 0x1c760e1871b8112 0x14dc38fc5bb0ab9) (w 0x1c8e2dd85128e43 0x31c0fc8725899e 0x16ba393c0890386 0x1cae2b987298b62))) (q (q (w 0x37a396c3b108e2 0x7da397c2d3059e 0x3ec0ab82550222 0x128c25584dd09f2) (w 0x137600484a10952 0x31a398c43b078d 0xfac24247338156 0x133a39bc4670e6b)) (q (w 0x1cee1a187398e3e 0x146c24a843103f1 0x158c25c84bd0b7e 0x10cc1a1473d8ac2) (w 0xc404a801a8e7f 0xcd23a0c333066a 0x7e23a1c485087a 0xc2c19347458386)))) (q (q (q (w 0x1d2622583568e8f 0x16b43a5c5bb0b71 0xd5421c835a8e9b 0x11c4394859086ab) (w 0x10dc242435b882e 0x15742dd85508873 0x1d462d885268e9f 0x15c23a9c5a90a89)) (q (w 0x1d5e2dc87558b76 0x167421a47598766 0x16c42a9459d8982 0x15723aec5730eb7) (w 0x15ec2bc47558eaa 0xecc3b0c52d0ebf 0x1d963a885088ec7 0x12423b3c5a50aa9))) (q (q (w 0x1dae1a08769885e 0x12523b6c103077d 0x16ec292476f849e 0x2c626480b08ee3) (w 0x7dc264c7230a49 0x10ec0f5477384c2 0x1dde0e181e28eeb 0x12323bcc5bb0b1d)) (q (w 0x15c41d9477b87d6 0x13f42b7854a8efb 0x7aa3bfc157055a 0x25c00d4781839e) (w 0xb7c171876a8f07 0x55c25a84fe85bf 0x13fe38b834085c7 0x9823b5c2430911))))) (q (q (q (q (w 0x168c2654785848e 0x1e1e1ca83348997 0x1e261c68393057d 0x6a3c5c5b10a11) (w 0x143a35dc6370d76 0xca40f185590af6 0x1d741da478d8386 0x1e46068801a8f1f)) (q (w 0x80a3c9c24303d5 0x1dc42dc47958232 0x1e3e3c7832a8ee3 0x52a3cbc57b0ab1) (w 0x12523ccc0ef01e2 0x119c1ba479b88c2 0x1e7e1c782be8f3b 0x55a3d0c4330651))) (q (q (w 0x1de42dc47a389fa 0x1e9638b83428ef3 0x75a3c9c1cb0f25 0x132412f47a782be) (w 0x1eae140801a8f53 0x1e0a3c4c7890e81 0xf841de409f813e 0x57c1b7846c8f07)) (q (w 0x1c8c2d6436f82c2 0x116c127847503ee 0x1d241cc876e8f5b 0x7f40fb80a10862) (w 0x149426085130b72 0x7da3a4c24f04c2 0x1ea40fb47af849e 0x1d442d747b1849e)))) (q (q (q (w 0x1eb23dac25f0f67 0x169429447b7845e 0xb441fd47b989da 0x110c23d83348f77) (w 0x1efe23584428f7b 0x101415687530b0d 0x1e223e0c2510ea7 0x9c414987898626)) (q (w 0x13fa3e1c04b01e2 0x12e425e85bf0ac6 0xe840fb85170a36 0x3d41de44ff849e) (w 0x1f1e2d285608f8b 0x1dbc1a087c98b7e 0xe8427f84310866 0x1f2e222845489ff))) (q (q (w 0x15d43e6c5a50a75 0x1f461d982a70f9f 0x169428b405f80be 0x7dc3eac5bf0fa7) (w 0x168c25447d7892a 0x1f6e13a83ba8fb3 0x5fc1fd47dd87c2 0x53a3efc3bb077e)) (q (w 0x1f861fd817902fe 0x17aa3f1c24102c9 0xa143f2c11f09fe 0x169427647e7821e) (w 0x107c09c85930fd3 0xeec1df83e101ea 0x1f8e11d87e28fd7 0x43c3f547ed83d6)))))) (q (q (q (q (q (w 0xeca3f5c5e7036a 0xa8429d84b90aea 0x179c1e887eb04ea 0xa1418085ed0fce) (w 0x1f2c1af85f50742 0xab41bd83b08fcf 0x10142c384a70a8a 0x16fc388849104a2)) (q (w 0xe842f785f90aea 0x1f642a3454588b6 0x11ca3ecc2ad0012 0xc0c2e347eb87c2) (w 0x1fbc02f85c68fdf 0x17e2fa83a1050a 0x15d425c84ed026d 0x3d42e381b30766))) (q (q (w 0x43c13a829f077e 0xeba14fc5e70742 0xe842ba85450706 0x129425380b08a8b) (w 0x1ac1a047f18012 0x14c02c84ff0fe2 0x14ec2b082a3068e 0xa1414f85450972)) (q (w 0xe842f785e3021e 0x11b202cc5e70c02 0x74c2218207043a 0x17c3f78058853f) (w 0x9c414982d70bce 0x11b202cc5f50096 0x73c221807b0442 0x17b43f2805880bf)))) (q (q (q (w 0x43c3f385fd0932 0x1f2c1af85f508a6 0x38a02cc445050a 0x1cac23a454581a2) (w 0x7ea395c3b50ac3 0x6a3f2c4c10a26 0x70c0ef47e7816e 0x1fce0e581ec8fe3)) (q (w 0xd0202cc0590c05 0xf841dd47f58742 0x154c2d885388fef 0x1fee1b084548ff3) (w 0x1ffe22287fd867a 0x93c3b9480180b2 0x200e06a83748ee7 0x201606a838f06e9))) (q (q (w 0x9c415f831908ce 0x20042fa828d0bf6 0x9d41fa83ba900f 0x202e1fa83bc9013) (w 0x2036222834908a9 0x754407c4690885 0x3fc00d81651023 0xfd41dd83bd04fe)) (q (w 0x205611281ea9027 0x204a40bc1c303ed 0x3c422282710236 0x98240cc5fb0096) (w 0x123c1d9481b849e 0x15d42c9841d04c2 0xa8429d84b90a52 0x20642f383d1036a))))) (q (q (q (q (w 0xa144038809101a 0x180c2f688010bea 0x123e24c85fd0602 0x8f611e824502c9) (w 0x12ca3cfc3970f3d 0x9d43b644b3896a 0x201e11281f0896b 0xefc0bc84270f75)) (q (w 0x5e608183bd029e 0x70c2f687b70c05 0x5e43ddc5e90f6f 0x18041c085fb021e) (w 0x11c2404c5eb0be6 0xc94217880d8f06 0x14e425b85530b5e 0x202402681430546))) (q (q (w 0x17cc3008381050a 0x50c25a87ba8287 0x17cc3008381021e 0x16408f87ef0bd6) (w 0x95c0bd81648287 0x72c38681ed03d6 0x9440d58156896b 0x8bc12f82630496)) (q (w 0x13f406084b50bd2 0x1f4156854b0962 0x1114192832b061a 0x17bc2fc85e30bf6) (w 0x149c30185ed0702 0x13f6049801a8963 0x17a40e581eb0132 0x110a3ddc225045e)))) (q (q (q (w 0xc6423587ef83a2 0xfb41f782bf02ca 0x20262fd82750776 0x12dc17d82f50961) (w 0x16cc25c85550b5e 0x116c2f687bb08ea 0x12d2258c3810c06 0x4d40ef85e90182)) (q (w 0x1f425882a30542 0x2024192832b0866 0x12e429c850b0aaa 0x11d42d785b3096e) (w 0xa1413881290f76 0x17ec02580f1088a 0x17cc1c085f5051a 0x20040a185e700b2))) (q (q (w 0x1804301845b0bda 0x15cc1da4135891e 0x16fc20284928287 0x7dc1d185170972) (w 0x9e404644b18fae 0x10cc0e48325064e 0x129c26185870962 0x55c27a84f70946)) (q (w 0x11c423a81730452 0x116c1c085530b5e 0xe743a944a7849e 0x1c4424982fb05ea) (w 0x129c25b85bd0286 0x48c2f587b7049e 0x180c22d8135030a 0x178c08784110bda))))))) (q (q (q (q (q (q (w 0x18041c085ef0bf2 0x127424780590be6 0x4241df4059891e 0x50e2bd8562826b) (w 0x24c3c0448f8a36 0x1c3c258c01b094f 0x158e04987928a2f 0x1e4a3c0c1d102c9)) (q (w 0x15c41d847b78132 0x205a3ddc55d0982 0xd3422a4801849e 0x111413882931013) (w 0x16602c82e90096 0x77c40cc0f5077d 0x207e2338442903b 0x11a415f83f902c9))) (q (q (w 0x8f4246848908ce 0x9d41df43f98f3e 0x208e22d84749043 0xeca412c0f503c5) (w 0x111422948278602 0x97a02cc0591053 0x20b61d8882b8ec2 0xa4a417c4330649)) (q (w 0xc2c1a0483184e2 0x1ed63da84749067 0x78441ac76504bd 0x20e618083b4906f) (w 0x11422b0c5610761 0x1fdc239483b86be 0x1fde29384b70b5e 0x1ec241ec7b308e5)))) (q (q (q (w 0x1f4241fc1c3045e 0xc0403087d187a2 0x123c0fd4841850a 0x2ac0e183471087) (w 0x21061d08840908b 0x1a72423c3a11089 0x14fa424c68709fe 0x2136278884b8af6)) (q (w 0xf44180813d054e 0x211432f484f836a 0x12fc26c48518cee 0xeca429c0cd09b3) (w 0x1d9c2d94855860a 0xf8413a84710656 0xc9a3b3c3bd077e 0x16cc2ac8475085e))) (q (q (w 0x142c28784b9097a 0x12ac25480088ab3 0x10c407a876690af 0x21662ac81e103ca) (w 0xc9a42dc381045e 0x16cc21984b90aaa 0x21762ac847503c2 0x217e1f080f50781)) (q (w 0x3323a7c74f0fe9 0x9d438a470b8e16 0x218e02d80ca90c3 0x144c2aa882f03ed) (w 0x16b42d984c10972 0xcc1668282905f 0x1efa432c3bd0856 0x59415f88678632))))) (q (q (q (q (w 0x21a61ed83ef07da 0x2172435c8650775 0x163242ec089045e 0xf84215486d85c6) (w 0x11c4438c2f310df 0x15cc2d98873876a 0x154c2aa84b70972 0x16b443948758702)) (q (w 0x129243bc3810ae2 0x101400485870b52 0x3ac05383a307aa 0x7dc0fe876f0926) (w 0x21e616484708b0f 0x151c25b82ad0b5e 0xe7413084ab0a4e 0x5540c584030952))) (q (q (w 0x161c0048493092a 0xc9c26080870b72 0xe0422d887510ee 0x28c05382670822) (w 0x7dc21980eb03fa 0x12ae03e881482ab 0x109c09481410781 0x43c07881550326)) (q (w 0x7cc13a846f093a 0x21dc0d0826082ab 0x160c1f348158a4a 0x150e15685430946) (w 0xf4c164839d0746 0x11d423883b10462 0x12dc25e85af0af2 0x116c13085270a5a)))) (q (q (q (w 0x10aa164c2670702 0x15e443942f385e6 0x14b425b84bd0b5e 0x13f2439c3810a4e) (w 0x42c25844fd805e 0xa7409d86408963 0x12c432e811f0536 0x15cc1da83bf01ea)) (q (w 0x11c42d784b709d6 0x97c11287db07c2 0x55416481a110e6 0x3c440a84c10a26) (w 0x11bc24e8411021e 0x116c1c0885d04ea 0x48c3c0820682ab 0x4ec32142c981e2))) (q (q (w 0x1974081829b053a 0x13ac2b983b50592 0x3d423885af096e 0xefc1ed83e1069e) (w 0x11141dd83ef08aa 0x93c13a8381021e 0x9c442e8155048e 0xe0422d83c30096)) (q (w 0x21a20aac46f093a 0x3c409182c903fe 0x197214dc3db07de 0x59419581cd0112) (w 0x109c1f7886910ea 0x2192213c6850702 0x109c1dd83bd0282 0xc8407884450236)))))) (q (q (q (q (q (w 0xa8c18185cc884f 0x11c42d784b70a72 0x64c030886b07c2 0x9c421381290c86) (w 0xf0c02580f1050a 0xe04190828d08b6 0x64c0a08128884f 0x11c41f083bd10d6)) (q (w 0x9c4213824f105e 0xf0c025810f01e2 0x12741c0832108b6 0xad414f414188de) (w 0xcc00d82830566 0xa6c14fc3bb077a 0xd3c1a48141084f 0x3c4222827108aa))) (q (q (w 0x1274190828d0096 0x7a20a0c15508de 0x87422141558396 0x3c40b282c903a2) (w 0x12fc27944b18246 0x147625f851c89e7 0x20561da87cf0545 0x1c3c417c1cf0035)) (q (w 0x46c0b2486583d6 0x20a40a0805890d3 0x1841e882a48283 0x22429c86410cde) (w 0x5fc2d78767096e 0xf8414d84b108e2 0x11541a7829f07b6 0x111414282710612)))) (q (q (q (w 0x116c237804b01e2 0x21ce08f8321051a 0x11541a78349053d 0x11c41f0829f84e2) (w 0xc942aa84b90b66 0x12c078844510e6 0x1556190845b08de 0x21ce18083d1054d)) (q (w 0xd24258487580c2 0x11541ed817f069e 0x155413a83bb077e 0x1dda2aac381088a) (w 0x19dc32f87778112 0x11c42d984b90a16 0xeec1df83e101ea 0x144243bc38108b6))) (q (q (w 0x156c3bb84bf897e 0x2243b3832b01ea 0x9d41c0845b0cbe 0x1642aa867710ee) (w 0x42c41745558282 0x552417c1f103d6 0xb441414877820e 0x5e41de83bf0056)) (q (w 0xa7c094487b8206 0xacc221846d02be 0x6c141831b039e 0x9c41dd83bd0066) (w 0x173a14fc04b01e2 0x9d4151887d8606 0x12dc29c8061050a 0xe041f084710b5e))))) (q (q (q (q (w 0x2e4071487f88b6 0x65c1b7846d06e6 0x3c4094815f0332 0x2ec258436f88de) (w 0xc6c0e7844306de 0xefc083810b0036 0x19121b7c0f1088a 0xf6c43d836f10fe)) (q (w 0xc8402c804b04e2 0x15540a0882908de 0xa0c15a829e8283 0xeec1de80330206) (w 0x9c42aa8141053f 0x5062378321088a 0x1ea14fc271053d 0x334065807d0142))) (q (q (w 0x1c0c1f682bf06e6 0x14e432d806110e6 0x11c42d784b709a2 0xc6c0e7844308b2) (w 0xa14138810b0036 0xf841ed804b01e2 0x1784181881486df 0xefc13a865b00c2)) (q (w 0xa7c1ed887b06de 0xa7e237828504e2 0x19d4044885b0d45 0x197c427866e86df) (w 0x15640f0437380c2 0x217411780890862 0x50414f836e8aab 0xa341908059088a)))) (q (q (q (w 0x55a0a0c8290702 0x10bc238429f89f2 0xdbe2a885ad064e 0x59227cc5470559) (w 0x21942acc23f0472 0x1ece3d98476902b 0x16bc192842f08e9 0x165242dc4b70aa6)) (q (w 0x15de2bb85958b2e 0x217638484990e05 0x21fe3b5843f03dd 0x2042440c061109d) (w 0x3fc00d81650636 0x87c06f4811820a 0xc64018802d0886 0xfd40b282bf0506))) (q (q (w 0x120c240847907ee 0x46c40883bd077e 0x217437e88810cb6 0x111414282710d46) (w 0xa34025810f01e2 0x1342441c3210e12 0x114a442c5090b62 0x4ea441c4451106)) (q (w 0xf44439854109e6 0x221e322869d00c2 0x14242a987a103c5 0x33426884b70aa7) (w 0x222603083730112 0x38c1dd80330f21 0x17223c8c44308f2 0x1494130888b8372)))))))) (q (q (q (q (q (q (q (w 0x7040fb85130982 0x6640cb824f0f22 0x43c07881290c86 0x9843a885528f23) (w 0x190416a81b904ea 0x1f42b183070b92 0x91c07082bf00f6 0x110c103847b08ce)) (q (w 0x3d4138801b03a6 0x4240bf817d0ca6 0x220432987910962 0x43c0788285110e) (w 0xd241a6849901ea 0x20a42228455069e 0x16414681411106 0x7aa16ac2710096))) (q (q (w 0x1e9c221430782f6 0x42c25884790252 0x3401981090776 0x1f6a2a9c0f1088a) (w 0x3d4086888902fe 0x11f404981ea8ea3 0x6c3a881cf0886 0xb5432a86f10aa6)) (q (w 0x43c078828504e2 0x20a424c80590096 0x111422a8349069e 0x73c407816485ab) (w 0xa0c1dd455381fa 0x9c440882b507b6 0xc8402580f1088a 0xad616a81050236)))) (q (q (q (w 0x114a16ac08903c5 0x1e4634e87518932 0x98402681a1029d 0x13042678525019a) (w 0x93c0e187af0a26 0x1d4434347a78112 0xad408787910f4e 0x1640a08883023e)) (q (w 0x1d443374791888a 0x7a23c8c4450f22 0x1ebc12f81c1044a 0x130425c85130a52) (w 0x1e9e12784cf09a6 0x203e03e824310c9 0x203c066805d0bb5 0x126434e86870f4e))) (q (q (w 0x3c4138879108a6 0x504441804b021e 0x111408f82b500b2 0x7a423e84428f23) (w 0x1ec43428164901f 0x43c07882250482 0x219401883be9023 0x3c413888111113)) (q (w 0x1742e7488d8096 0xa8a446c88d111f 0x12ec29e83011042 0x2234410c0cd09aa) (w 0x904444488d850a 0x906138869b02ca 0x2044446807d10c9 0x12c07882710482))))) (q (q (q (q (w 0x7040e781cd0036 0x12c0788271101e 0x20462cb853c8483 0x223c410488989aa) (w 0x75a446c65f0112 0x11e41de407780ee 0x110c10f8164911f 0x120423c83f706ea)) (q (w 0x204e40983bd057e 0x3c408d82710096 0x70c3b945d98bb2 0x332336c6850cda) (w 0x19b440948899112 0x90444685d90372 0x9c422a834d0692 0x12c08780f1050a))) (q (q (w 0x111408d811f051a 0x176640582be8483 0x1dba336c7f90651 0x16e43d788138862) (w 0x2246260888d8a26 0x902449c3b30ae2 0x5044418791056a 0x906222845300b2)) (q (w 0x1e460e1888b0ee5 0x7bc0dc81c10ee5 0x225607180db0b92 0xd3c1a8888b0e91) (w 0x1e443208243112a 0x7c21a8c2851102 0xa14121882100fa 0x29c12984dc8e93)))) (q (q (q (w 0x3e406481f70146 0x1d241b980890386 0x1354278813d035a 0x130425d84bd0a26) (w 0x21cc29b853d0a7e 0x191444383d100c2 0xd44308868f0d32 0x190a1a8c411050a)) (q (w 0xd421b9c6771102 0x7cc0948199032e 0x12ee087804b01e2 0x194c3cf83f70915) (w 0x14a413044bd84e2 0x12c444784bc8a7b 0x111422a834f0692 0x8f4138828d07f2))) (q (q (w 0x220407886530246 0x17621fcc285021e 0xe641a844bd8632 0xdcc0cc81971126) (w 0x3c414283f90252 0xd46180804b021e 0x43c1b988090975 0x22441043f9850a)) (q (w 0x12ee142864500c2 0x114c22a8349101d 0xfe425d865f0396 0x504441844506a2) (w 0xd4612082b500b2 0xfe6030805d0b91 0x12ee030888910e5 0x14fe066820b0769)))))) (q (q (q (q (q (w 0x12c43a4c3f70779 0x111422984990de2 0x126437885d88f23 0x9c418c834908a2) (w 0x11541a787908bb3 0x176614684450bb2 0x22440b87250199 0x1f440387b08f23)) (q (w 0x1e9c40780cd0382 0x93c03087910cde 0x126434e86870caa 0x1764087844508a6) (w 0x220c15a824106a2 0x12523cfc0590282 0xde43ec47a78862 0xec40408087014e))) (q (q (w 0x133c2b880cd0196 0xbec17a888d0982 0x1c9406547d99126 0x12f43cf472583fa) (w 0xd442ec812902c2 0x3c413882b50482 0x17a120c28d0096 0x6c18d80d900de)) (q (w 0x65c2c380e3003a 0x10c407881850332 0x7f405087af0392 0x134202fc24f021e) (w 0x366194806f8eb6 0x19cc02f887b0251 0x16e444688170732 0x43c07884450a26)))) (q (q (q (w 0x93c35e86f90642 0x128400442b58d16 0x70425543518946 0x1962250c1c30ce6) (w 0x1284066806110f6 0x1be419081c30ce6 0x28406a80e28943 0x65c3ec80cb0732)) (q (w 0x4a415f80610332 0x21ac43d83ed0cb2 0x1bdc190810f01e2 0x1a2c35e86390df2) (w 0x1962251c04b04e2 0x13403080f5029e 0x128c339879105aa 0x1284345824f021e))) (q (q (w 0x1494130825f0342 0xad426084cf0a0e 0xa341e1804b04e2 0x220c345824f0e02) (w 0x109a15ac44508a6 0xd3c1a480f1088a 0x111413882b508aa 0x1c0414683210096)) (q (w 0x127422942b58d42 0x12862088427888a 0x1640a08241056a 0x55427e81ea8283) (w 0x13ba120c1cb0ab2 0x128e26a82b58b2e 0x2ac39987390689 0x11143fd44ab8616))))) (q (q (q (q (w 0x504277c321097b 0x70c42183448283 0x2841a344fd8156 0x284123870c8b0f) (w 0x90609182408b2f 0x1766193806f018d 0x1e4607380eb05a9 0x4a2120c0f10481)) (q (w 0x32a3cfc0f1102a 0x220432d47d9814e 0x134a404c11f100f 0x208629488158b4a) (w 0x158e2b187b70035 0x1ede1d087bb0fe9 0x21b23ddc30b0fe9 0x12540c884050496))) (q (q (w 0xc043e848438922 0x9d402e82a28fa3 0x21b606d83390b9a 0x21ee08f88810c95) (w 0x149412f82250a2d 0x154c080801a9107 0x144c3d781c1101e 0x192c08d88830982)) (q (w 0x93c36283491102 0x3c4142827109fe 0x1b4c365804b021e 0x20a434984990d9a) (w 0x111422a80590282 0xd1c2cb87168aa7 0xe842ae85b90fea 0x154c2b1867c8b2f)))) (q (q (q (w 0x50402580f104e2 0x43c142887a8aa7 0x20a434984990d9a 0x174a2b1c0590282) (w 0x19f40e187730372 0x1b342a986650ac6 0x50408786930da6 0x17522a9c8290932)) (q (w 0x1b6c0e187730372 0x43c34a86670cfe 0x58c15f45638742 0x1cc1c5816383ae) (w 0xcdc3de8335059e 0xe2c0b184428ee7 0xc4199847b0722 0xd5c3b9806d0036))) (q (q (w 0x9c4146835f0626 0x58e02580f1088a 0xe461cc84990ac6 0x1a5436d88810c99) (w 0x47c3e5835f08f7 0x43c14283a10722 0x9d415143918932 0x172406d805d0672)) (q (w 0x28412380e3072a 0x1fd41a387170612 0x12e42ae85b90a76 0xecc2b885750982) (w 0x43c14288810602 0xa4c17482ed023e 0x1fba2b1c04b04e2 0xef4196816508f2))))))) (q (q (q (q (q (q (w 0x221c07a88190e92 0x1ce406545c98932 0xb2418480a10fea 0x11a40e882570886) (w 0x1dce09180f102ca 0x15c41d983030bb5 0x1fd421788428f7b 0x1ef4260855d0b72)) (q (w 0x18c4030877302ce 0x17242b186550dde 0xa4c15d82d708f6 0x1114142827106be) (w 0x1264025810f01e2 0x16441485530722 0x1d022b1c123023e 0x15743fa8309072a))) (q (q (w 0xc041d985710982 0x11142b184548b93 0x1a6c27f86d88ac7 0xc0444946d98d0a) (w 0x19fc34a87738db6 0x9c41ca87410626 0x1264025810f01e2 0x172434347418722)) (q (w 0x9c43a0885109fe 0x12c08780f1050a 0x158c2a983910932 0x38a2e4c0591052) (w 0x1c5c050824710da 0x14ec3fa83470612 0x130425c855d0b72 0xc041d985710aea)))) (q (q (q (w 0x1d06142867f0d0e 0xa143a084ff0ee5 0x197c42386948e83 0xe543a047738cee) (w 0xa4c17682e90ee6 0xe442b185c906be 0x12c087828504e2 0x154c414849900b2)) (q (w 0x158e1af87c28723 0x211437085c9851a 0x1d0637e810f050a 0x32c3dec05d0bc1) (w 0x7ec28984c1099e 0xe640b186e10156 0x43c34681c30e82 0x20a41c886750aa6))) (q (q (w 0x1a8c42e880900b2 0x16408782850722 0x21920b1c82908de 0xe46078811b0fc6) (w 0x1a8c42e86fd100e 0x27c237810f050a 0x1d0613880f10096 0xcd4167838b057d)) (q (w 0xa4c1af8313066e 0x2104424438b84e2 0x1f0e08782850246 0x3c409481cb0fd9) (w 0xe2c146847b0f86 0x27c24c810f050a 0x1d0413880f10096 0x164414855302c6))))) (q (q (q (q (w 0x220437847c38256 0x43c14287c30d36 0x1bc6414849900b2 0xdcc2b885bb0b2d) (w 0x11ec1d088930766 0x19541c58301051a 0x111414286450ca6 0x3c4025809f021e)) (q (w 0xd7c36c437384e2 0xdcc08f839108aa 0x58c04f87410de2 0x9c441484990aa6) (w 0x43c0788445050a 0x1e7a0b1c0590096 0x11541af82930576 0x27c222811f0236))) (q (q (w 0xdce13880f10096 0x110c18b810b0035 0x7ea1c8c2710717 0xefa2a9c3450866) (w 0x73c00d85978502 0x194e138809f03da 0x12c32981e70721 0x154a1c8c44501e2)) (q (w 0x32a2a9c5130aba 0x11b41c8465380c2 0xa4c15c815f02c6 0xe46025816104e2) (w 0xe44146835f0f11 0x58402580f104e2 0x3c404f882e82c3 0x586025827102c2)))) (q (q (q (w 0xe4613188210195 0xaec0b282190715 0x7ac0bd835f0526 0x4a40e587f308aa) (w 0x9c404f837302c2 0x27e02580f1088a 0x58622d824f0f69 0x3c408d85590a2d)) (q (w 0x22341cc805e8577 0x1a9408785130b72 0x6cc2e9405f8d96 0x17c260852504c2) (w 0x1b4c27f824f0d8a 0x43c22282850822 0x3c4094805902c6 0x90433e82bb0c96))) (q (q (w 0x504138804b0d96 0x2204366405f813e 0x9c415d864b00be 0x164025810f050a) (w 0x1a4c0a0809f0d96 0x33202fc141013e 0x684438409f810a 0x16b413183b308e6)) (q (w 0x1a4a120c5250ae2 0x21aa15dc2851102 0x28414d437384e2 0x16bc25b84d10196) (w 0x18422283e108e6 0x1b4c22d8693045e 0x13b43e281368537 0x68413185290972)))))) (q (q (q (q (q (w 0x20fc33e829b06e6 0x1b3434986d3045e 0x43c13880610576 0x17c33280590786) (w 0x1b1414681630da2 0x1b4a14dc1410ffe 0x1b4433e8693107e 0xa6c325811f021e)) (q (w 0x17c0b181410cca 0xa6e1af84548283 0xdce0a082bb888a 0xe2e36f88470d15) (w 0x1a52276c04b1061 0xdcc1c58847107e 0xa14087805902c6 0x58c208849c8a27))) (q (q (w 0x11b403b84428a2f 0xbb417480e301a6 0x28412384ed0572 0x1fd41a387110612) (w 0x904260855d0b72 0x145c3438773045e 0x144c342867f0742 0xa141b9838b08b6)) (q (w 0xf0c08780f1088a 0x90602f816300b2 0x1a321c5c56309d9 0xa6c14945138482) (w 0xa6e222804b04e2 0x98c23981a110dd 0x154c26085250b5a 0x127427e80ab085e)))) (q (q (q (w 0xa6c173828d0dc2 0x58c1e1810f050a 0x16428982410282 0x17240a0429b845e) (w 0x177a27ec1630df2 0x130426780cb00ba 0x13f436f80ab0aa6 0x16408782850536)) (q (w 0x904351851302c6 0xa6e3aa83b28483 0xfbc1dd44fd868e 0xa8c18482750962) (w 0x12e42ae853b0682 0xecc2b885750982 0x28443e869b088a 0x16414280610e32))) (q (q (w 0x1274120811f0c8a 0x1a5435183a102c6 0x145e3aa87f48a27 0x50434d85c90a25) (w 0x36c14083388a27 0x11040e9801b01ba 0x36e138820701c6 0xc5c19681350035)) (q (w 0x95c23681650886 0x9c422a80db03fe 0x36e37c804b01e2 0x36a06ec2810675) (w 0x21741d087190142 0xbb4174888100c2 0x43c22282850572 0x16428981230282))))) (q (q (q (q (w 0x1b7c120811f0cb2 0x1be40a0838b02c6 0x58c37c85c902c6 0x56c23640db8282) (w 0x4d621e83df0962 0x6841a2842b08f5 0x11cc131843307c2 0x14242d7852903c2)) (q (w 0x130425b84b90aba 0x31c26784d109a6 0x111414281350142 0xae422c822f021e) (w 0x36c1b984ed05ce 0x58c120811f0a26 0x1f9a0ffc3c300b2 0xddc19c82710502))) (q (q (w 0xba622c8475087a 0x77c21983450ba9 0xed403383bf01ea 0x6c140833906ee) (w 0x142c0658263016e 0x157426885270ae6 0x16cc26084b70972 0x28417485ad0b5e)) (q (w 0x10f4117828504e2 0xae40ff807d026a 0x12c078844509da 0x164120814102c6) (w 0x4d61b9851301b6 0x7fe25b85091039 0xf8423984311039 0x16b413181a10856)))) (q (q (q (w 0xba611785070a4a 0xbb613181b30bc1 0x10c417681ff0a4d 0x16c42d783bb0fd6) (w 0x196c176822f0a4e 0x18406641ff845e 0x78403e83388677 0xec4219830906ee)) (q (w 0x16c42b983a10fea 0x16dc29885110b5e 0xa340d985d48717 0xf84239838b0c9a) (w 0x8bc13181a10856 0x116c17485bb0aba 0xa340b1849d03fe 0xa141e1814105ce))) (q (q (w 0x7fc22d87f701b6 0x196a06dc0db045e 0x110a0ffc64d0742 0x1eac174c31703a6) (w 0x3c412080db026a 0x5040258271088a 0xdec18787b681b7 0x8c42e18842826b)) (q (w 0xec42bc85610af6 0x1ea1c5c3a108b6 0x74c23dc09501a2 0x2400e801b062e) (w 0xab42a385a30952 0x2a409a838b0706 0x197438c80a1014a 0x18433a84ff0742))))))))) (q (q (q (q (q (q (q (q (w 0x198433586411102 0x36c33386730c12 0x9c414280f1021e 0x17c0b180590096) (w 0x7614682d70282 0x17c00e85130cbd 0x197c27f8674803b 0x47c12086670cba)) (q (w 0x17c142810f003a 0x762228453051a 0x7413883730525 0x1d841da401d8096) (w 0x17e41a81de80b3 0x36e110821f0885 0x7b209ac1b304c5 0x111422841418216))) (q (q (w 0xefc16883bc82c7 0x90642682a48443 0x332149c01d0dd9 0x1841e8813d0946) (w 0xe2e146836086e7 0xf44228c0610279 0x12c63bc841c8953 0xaa225bc4450795)) (q (w 0x42c35d44b98ff2 0x12402582088983 0x13b6175840e89a7 0x164a27fc7210549) (w 0x112422a45098b4a 0x144614283ce8a17 0x142429d451387fa 0x14ee14283ca8a13)))) (q (q (q (w 0x88a2a3c1230409 0xfac243455381a6 0x157602283ca890f 0x222b1c2750551) (w 0x112c1e544b38966 0x1c0c0db85e08af3 0x16be0cd82048b4b 0x72c38681970411)) (q (w 0x16e63b884968b67 0x7b22e4c44d0e19 0x19b41524307860e 0x177e10c84428bab) (w 0x12d2297c5310a5d 0x11c10244b58b66 0x19b61f587428a63 0x11b20ebc0f303ad))) (q (q (w 0x9cc18f43df87be 0xa0e1378282863f 0x103a094c0f10251 0xf6c1fd440f87ba) (w 0x436077810c87f7 0x20ea236c4490e19 0x87c03b4685888e 0x87e224845280ef)) (q (w 0xfa2276c3dd09d9 0xf4c1f343e987a6 0x45e074811687cf 0xa2a08ac0e90229) (w 0xf54202428b84d2 0xede1eb83b6880b 0xb2207dc0e701f5 0xf6c3f042c9889a))))) (q (q (q (q (w 0xb7e1d382de87af 0x221edc0e709b9 0x129400444af895e 0x262568008894b) (w 0x55a256c4f502ad 0x13ec0ab44dd89ee 0x13d62a482ac82af 0xab227bc54b0559)) (q (w 0x153c17242ad8a9a 0xdb62b3836c85cb 0xeda27dc57f076d 0x167c21a43b78b02) (w 0x10d62d084348a93 0xb92232c5ab08c9 0x16c42a442e58b76 0x135e2bd84d68a93))) (q (q (w 0x1292256c5a70959 0x16a426e44a58b52 0x13162d184c489bb 0x14ca271c5a309c5) (w 0x168c27d45338b46 0x262c4800889f7 0x13d20abc58902ad 0x15bc26d44f58b12)) (q (w 0x152e2b7856a89b7 0x13da257c56f095d 0x148c27344f78ade 0xade15b801a89cf) (w 0x6a139c2730035 0x185c00d426f84de 0x1536359801a8a47 0x6a132c2650035)))) (q (q (q (w 0xac400d427184e2 0xaf615e801a8563 0x6a2a7c6490035 0x1a4400d45678d4e) (w 0x15be35f801a8ad7 0x6a2bdc6c30035 0x19ec00d457f8d6e 0x16262f8801a8b03)) (q (w 0x6a2cfc6ad0035 0x6415f401b8cc6 0x168630d82be8033 0xafa008c011057d) (w 0x18bc2d04015802a 0x1de0798076857f 0x1532291c0e50a45 0x1864132454d8c5a))) (q (q (w 0xede07683b684cb 0x153a076c0ed09f5 0x187c2b344fb8c0e 0x159e309856a8a9f) (w 0x15ea2b5c63b0add 0x18cc2bf456f8c7e 0x15fe30785808af7 0x167a2c0c5e50b11)) (q (w 0x182c00d45898c4e 0xb2616482028037 0x4400a80190d75 0x11341e5459f8dea) (w 0x7e22d1c11f0b43 0x215a2d3c5c50a3a 0xd0c1a383110512 0x16ae39e87128b53)))))) (q (q (q (q (q (w 0xaa22d8c3950919 0x1bc19545bb8602 0x1e840f0406f819a 0x215a2f8c78b0eb6) (w 0xe743cd46078146 0xbe417f82ac8c2f 0x186e21e83588c33 0x1062317c1b504c5)) (q (w 0x4e2324c3d307aa 0x2012331c0e901ce 0x19ee23383a90632 0x73c18d80b900f5) (w 0x1332068c09301a2 0xfa2348c0b50012 0xab21f4c4f70b0a 0x1d5c1d846a78746))) (q (q (w 0xde41ce86170d5b 0x1ade0e481f88d67 0xe741d846bf8146 0x1c5c19346c386f2) (w 0x15cc2b8875b0e96 0x55c29046c58762 0x242634157846e 0xeac1d4859e846f)) (q (w 0x159a290c357098f 0x159e00880150032 0x15ba365c43103ed 0x1b6637e8011002a) (w 0xed2378c377064d 0x29c30342ff85fe 0x1be63a584ce8c0f 0x1bda386c3810769)))) (q (q (q (w 0x1d061e983d908e6 0x11c211ac51f0469 0x117c23a451f87b2 0x6240c5849288bf) (w 0x9ac13383248e87 0x1dce03e80cc8ec3 0x6240c386cb0e85 0x140625685008d97)) (q (w 0x147a3a1c1cb03d5 0x5ac23b451f87a6 0x117e114845e82d7 0x332048c2370121) (w 0x1e2602a8237810e 0x4ea282c8570a09 0x2041c4479b80c2 0x13e427a88570ad2))) (q (q (w 0xf641ea84908f3f 0x1eae23184948f43 0x12423dac3130671 0xb761d183b305ba) (w 0x2423dbc24b04bd 0xcc137409180d2 0x1f1602787d88f87 0x1ae040806b064d)) (q (w 0x5aa3ecc3e708e1 0x9d43da416b82da 0x334251813e8fc3 0x1f0e07787c28947) (w 0x2d22b3c69b0acd 0x118c24940b58996 0x1a6e2c684048997 0x1e8a3dbc2290f6d))))) (q (q (q (q (w 0xf1a3f3c1a30356 0x1fb620487eb8246 0x1f3e1d987cf0551 0x1ee613087b90279) (w 0x9d426c87730f69 0x1fde1d987cf0afa 0x5923fcc30d0649 0x208406647ff84ae)) (q (w 0x16e62dc8260900b 0x7e2403c4690915 0x2026391874b1026 0x203e26a88110551) (w 0x592409c2550f45 0x11a41e583c50336 0x2066246848907e6 0xf32356c6ad0e21))) (q (q (w 0x9d415243cd8812 0x20be22d8560903b 0x13da41ac83d04bd 0x13e241dc3a3073a) (w 0x1b6241ec3a3073a 0xcd236cc6fd0032 0xec237ec31306be 0x82c1d948418702)) (q (w 0x1c8c0fc4843819a 0x1ecc13148478a4a 0x20223d9c23107ca 0x66c0944809849e) (w 0x14f2424c3cb078a 0x1494130453d902a 0xc9a404c24f1012 0x124a428c3b10eba)))) (q (q (q (w 0x1d5c24848658e96 0x116c248486b8762 0x151e12c854690db 0x21be04e855903d5) (w 0x45243dc5350515 0xa2a43ec29f09c6 0xa8a440c2a100a2 0x22041544883850a)) (q (w 0x140628081ba9103 0x221e13482670541 0xa4e1e28293078d 0xeca444c22f08e5) (w 0xb9c418488b8606 0x10e021855c911b 0x15761d887550685 0x15de20e85770769))) (q (q (w 0x1d562b0842f0ab9 0xef2447c3150671 0xce244ac3ef020e 0x10fc220848b0772) (w 0xff41e2489783d6 0xf1400e83c69133 0x226e14284b6803b 0xd622d7c19d0b5d)) (q (w 0x49c25b489d8626 0x1124298846c913f 0x111400e45318396 0x29405484b2803b) (w 0x228627c82ad0b52 0xffc14382df05c9 0x1d4216fc74b0e3e 0x502172c3eb0872))))))) (q (q (q (q (q (q (w 0x14dc15344398132 0x30e061889c9147 0xdec1cd830f0ab9 0x8c40b58262913b) (w 0x3a407581f682d7 0x229e0558344914b 0x22a619980310669 0x1d82455c75b0649)) (q (w 0x93c39e47618702 0xff400e48ad8742 0x170c458c497115f 0x8b413148b38286) (w 0x40c0f848b58362 0x22e60bf810c916f 0x4bc0d081450c8d 0x93c4008261021e))) (q (q (w 0x1364066804d0d82 0x156c07a852f0a3a 0x9ac04483290f1a 0xd7c1ab412f84ce) (w 0xb3c19b4145888e 0x211c12f478d866a 0x98245ec22f1177 0x116c3b748bf8366)) (q (w 0x9ac0e184349183 0xd5a461c45b04da 0x17ba462c3530092 0x2312097c68f025e) (w 0x231e223831306be 0xca43cb88c30d81 0x230e133826b0112 0x1152464c2bb0d49)))) (q (q (q (w 0xbbc20748cb888e 0x4961e583c5024a 0x1af2466c0bf06b9 0xfac1de48cf8ea2) (w 0x234e14183be91a3 0x1c861528721114d 0x99c13580890651 0x235e02e80ca91ab)) (q (w 0x122246cc3a11181 0x10f446248db887a 0xc5c19a48dd886e 0x6c40da887c91bf) (w 0x1600286af0c2a 0x21f60e1824f03f1 0x6041fd48e18156 0xf3e08783ce91c7))) (q (q (w 0x1072472c4450885 0x22bc24848e7836a 0x9a4459834091d3 0x1aac12783a104d6) (w 0x77a459c68f0cf2 0x22cc36048eb845e 0x1340bc86469167 0x204433082a310ea)) (q (w 0x1d842f785571186 0x1ac413482bb0d4a 0x20a4355867904ce 0xc0423788b30d52) (w 0x143d746b18d56 0x132c20e84310352 0x22bc33c824f0926 0x212c28e874b0b32))))) (q (q (q (q (w 0x1a3c44385410a6e 0x1636086ab0602 0xa0c241803103e1 0xaec1df83bd1016) (w 0x1d6424b468f8206 0x198409788c88eb3 0x141e886470d1e 0x20a433c86b10d7a)) (q (w 0x7b2002c8b30d52 0x1d84467412f8662 0x22cc15d86a88cf3 0xa8c18185d08d63) (w 0x1a9433c85571022 0x22cc35484470d62 0x1ad4355826904ce 0x1742e84005800a))) (q (q (w 0x1402002c5ef000a 0xeca280c6af0c2a 0x1435c45578732 0xc641d48356800b) (w 0x174645c83ba86af 0x82233cc7850419 0x40c3f946a9823e 0x1ac619883be8d5f)) (q (w 0x1cca3b0c22f04bd 0x1cfc0fd47858112 0x22ce0ca840e910f 0x22e608181cd03d1) (w 0x8f420481bd0851 0x112c41848c3891a 0x1fba464c3c70792 0x9543bf47ef889a)))) (q (q (q (w 0x116c39648cf84a6 0xcc08648ed8702 0xef41dd817b11df 0x12641f5877b11e3) (w 0xe0422d886a91e7 0x59411e880691eb 0x20c04584b2900f 0x5400c858091ef)) (q (w 0x7e22fdc5fb0022 0x1c7c39180ab0e7e 0x23ee119847491f3 0x1e9612783a10f49) (w 0x23f607380eb11d5 0x1812331c3d10cc5 0x41c3ff48ff8d5e 0x2f404c85228fff))) (q (q (w 0x8643f7490180da 0x48c291816500ea 0x91c29882050216 0x32c26b852d04be) (w 0x112431580e500c2 0x72c0f58225060e 0x23fc05089010fe6 0x1562298c6111202)) (q (w 0x11242d9862b01ca 0x3943ff47f38a62 0x72c3f981e90c56 0x14c423684490b66) (w 0x3a43cd40e58bc6 0x39431a40e781ce 0x14c63b4834281cb 0x1d22315c0ab03f5)))))) (q (q (q (q (q (w 0x20a431a4769820e 0x93c28c88a48f37 0x20e41bf83e88fe7 0xc0420b82bb0c3a) (w 0x185c1d083a30c42 0x14743af85c5092e 0x1fcc2ca87af0a36 0x18540a980eb01d2)) (q (w 0x18c4312846f0c52 0x1e6c308824f0932 0x189445780e50c1a 0x22920a9c63d0c6a) (w 0x1e6a3f9c2610992 0x2ac2f147ff8d1e 0x18943ff86210f4a 0x14742e2851b0286))) (q (q (w 0x183407480eb0f5e 0xf4430247ff81ca 0x18d424c86310ffe 0x184431e81530f36) (w 0x93c3ea849282a7 0x3a422d87af0fab 0x18e4072860d01d6 0xc0420e47ff82a6)) (q (w 0x23fe1688282914b 0x11c40d088710c61 0xe043f98839076a 0x116c465835f0c3a) (w 0x18e43ff83fd049e 0x1d7c28a872902a6 0x183431e87af0a36 0x189407480eb01ca)))) (q (q (q (w 0x18ac2f147f38c22 0x3ac07485c50a3a 0x1fcc31080e50c1a 0x116c1d0849081cb) (w 0x3943ffc63d0c57 0x18e43f986210c4a 0x39631288af02a6 0x18d20a9c3810e8d)) (q (w 0xc0c1da40e581ca 0xf3608d83cc8e8f 0x20c23f9c0a106b9 0x232e1e3887185d6) (w 0x240607288fd0c11 0x1ffa481c78b0c22 0x16f4312801d07fa 0xbfa3ffc6351206))) (q (q (w 0x1e442f142ff86fe 0x198a481c0e50c12 0x6d4481850d056a 0xd84285450d8c62) (w 0x183414285a28cc7 0x1c8c38f88010f76 0x182407489030a0e 0x18f4286860501ca)) (q (w 0x1e6c24c86250c22 0x14363ff86390c6a 0xfac3cdc32f0775 0x39c1e8863111e6) (w 0x1fd2073c60501ca 0x168c2178605850a 0x189431e83a111d2 0x39c2b8874b0e3e))))) (q (q (q (q (w 0xecc306857d09e6 0x187407483011126 0xe8424c86310a1a 0x1ffc31c88290c7a) (w 0x1832073c6250c22 0x15f428e88010a16 0x1844072860901d2 0x18c441380e70c7a)) (q (w 0x20a431e83a10932 0x178c31287ff0c72 0xb6421787f481cf 0x11343f5450d85ba) (w 0x1ffe0e885528fd7 0x14c2073c0e70c69 0x2402289c3470a26 0x116c23a85b7097e))) (q (q (w 0x18e431e822f0702 0x189407286090932 0x39c310844708a6 0x148c14880c29127) (w 0xddc37e88a9012a 0x12fc30685b71046 0x18f411788fd0f62 0x3ac07484990c72)) (q (w 0x18741af8313088e 0x182407386211126 0x224c30e868501ca 0x30e30880e70c42) (w 0x3ae07287910c11 0x148e07382bb0c41 0x20f2306c38110b1 0xdfc31e8801016a)))) (q (q (q (w 0xc0441c80c70766 0x3a431285e30112 0x18a430a80070006 0x18c407380e50c12) (w 0x1c8c291861d0186 0x143c3af84d70a0e 0x3ac30e40038c22 0xe2f180030a46)) (q (w 0xa0a003c3970909 0xeec1cb80b58066 0xbca061c48d077a 0xc31a40e587fa) (w 0x39e13680ec8007 0x512074c26d076d 0x23542f740eb8626 0x516226854681db))) (q (q (w 0xfa2136c49905c9 0x6c43d942e587a6 0xb7e1d382de85e7 0xb7a1dbc44b0885) (w 0xdfc15642df85ee 0x39c14f43e986f2 0x5cc0c8820f090b 0x147c23887110922)) (q (w 0x50c39485490b86 0x72405687130abe 0xa7a291c0030616 0x12440b98191041e) (w 0x170c28f84710e22 0xd142af81430e52 0x13141a88289015e 0xc0f980050986)))))))) (q (q (q (q (q (q (q (w 0x5cc1078812898b 0x170c28f84710e22 0xc2af81430e52 0x11c40b9829e8a8f) (w 0x16742de85ad0f42 0x7d410782550a92 0x76c04645e38006 0x178c24a85bd0a92)) (q (w 0x2ac42b84b301d2 0x13140f98005015e 0x33c1b641db8006 0x160c1f383ff09ee) (w 0x5cc1078255095a 0x147c23887110922 0x151c39485c309b6 0x1c4c2af81430f8e))) (q (q (w 0x7cc002852303b6 0xc13b82790616 0x12cc074859c819f 0x1c4414480ad03ea) (w 0x1c7c3a583410686 0x76e00181f3000a 0x154423a80cf064d 0xc2c13c81db0b5a)) (q (w 0x5cc2428434819f 0x11d40fa820f04aa 0xd0c38887a108e2 0x1e5c38f874b0b6a) (w 0xc2c06783250aa2 0x12e419240cf8006 0x90c24c877a82e7 0x30e1f580c283b7)))) (q (q (q (w 0x12640ed83950486 0x30e24c80c283b7 0x7d6391871f110d 0xef4167c2cf0169) (w 0x9b61f5826d0776 0xdb606387390e25 0xc0dd85010a09 0x83c10881f6886b)) (q (w 0x12e605580c8890b 0xc92262c0a50685 0x1ca43ad838510f2 0xd44261808c89b7) (w 0x2ac05680af0006 0x61c0c7841c811b 0x14061188474831f 0x93c0e1884704b9))) (q (q (w 0x7dc01e80b28a0b 0x12c424b40b383f2 0x11841d284908963 0x151e0e2871a8a47) (w 0x16d61d982c30761 0x221a8c00306a1 0xc25240098006 0x12ce00184b2894b)) (q (w 0x12ba2f1c00310ad 0xc3d144af8006 0xb8e00182e28c13 0x12b214fc003053d) (w 0xc26e44ad8006 0x16a600185a889bb 0x1dfa308c0030d21 0xc3f346158006))))) (q (q (q (q (w 0x55e00181568c3b 0x242310c0030f3d 0xc30340918006 0x189600188a08c0f) (w 0x23da314c003119d 0xddc47940038006 0x18d617a86148c63 0x18e62ff835f0be9)) (q (w 0x18f636884990d99 0x452348c499043d 0x15a238dc4af09ca 0x12bc304473989ea) (w 0x1dfe31c85f28ef7 0x20da3c8c7310411 0x47c1e3479f8112 0x1ec600182ac8f47))) (q (q (w 0x3ee07d84af09bd 0x1b1226fc3010961 0xde442846c58742 0x542c447b38736) (w 0x1f9e37280190022 0x1872409c4b30559 0x211e12f82630492 0xa8617a82870541)) (q (w 0xa60a68029028d 0x3ea428c0f110d1 0x215e0ef81e10046 0x3a6144800301d1) (w 0xf2a058c4a50161 0x129622581210522 0x1e02434c18b0809 0x112410182070232)))) (q (q (q (w 0x21e613b88128f03 0x1442354c44d0d51 0x2ac0fc4511821e 0x2d41de48878386) (w 0x11343d140b58776 0x11602288309127 0x22861e3804b0789 0x2332073c0e709f1)) (q (w 0xe8406748cd8522 0x136406440cf88b6 0x23560558346919f 0x161a2b1c0610ac5) (w 0xa0a2c3c20d050a 0x10cc45348f78062 0x23bc1dd48a783f6 0x9404648ef877a))) (q (q (w 0x2ac404408d864a 0x8b417148098742 0x1d9412e48fd844e 0x15561c085548ecb) (w 0x2c2480c061027d 0x77413149038106 0x1ea63d4888683bb 0xf761ee801d0dc9)) (q (w 0x1b9618083a1075d 0x169e39e873f0b4d 0x241612780ab1182 0x31a46ac3a111a9) (w 0x71c0fb49078146 0x242e01280909213 0x11ea2c1c4ad0b05 0x11ee18b81d3016e)))))) (q (q (q (q (q (w 0xbec15482c70769 0x243e12584ca921b 0x178a154c0610551 0x12ca089c29f0226) (w 0xe1a488c0a50152 0xed21c3c4f50ad2 0xe445344f586fe 0x1e1a01cc0ab0076)) (q (w 0x1f4357456986c6 0x244e26e84e0914f 0x452161c2c3083d 0x92c30449139226) (w 0xc2c26d491584a2 0x245e006828289b7 0x77a06ec09b01b9 0x12fc12e8817025a))) (q (q (w 0x133248cc52f0a3a 0xa0a004c0b30012 0xf7437a40b38056 0xb8416d841c87bb) (w 0x1336049807a85b7 0x124237ac0410275 0x124a48dc48b08b2 0x11942ce491d849e)) (q (w 0x9e4143881288cb 0x248625983e8923f 0x4fa491c1270795 0x792492c01f0046) (w 0x240a493c0f7045a 0xab2481c5ef0116 0x17bc058492988c2 0x3a4230859c8163)))) (q (q (q (w 0x20c1858277123e 0x167612987aa81d3 0xf6e0e180f707b5 0x118e231820f0929) (w 0x11923d5c28701cd 0x119614387ab09ee 0x1eae0d681a5053d 0x24ae1c2837d09f1)) (q (w 0x45a034c0690161 0x2c614382ad09ce 0x247e13b8289123d 0x4ea01dc03b0de9) (w 0xec1a2803d006e 0xe1c16582c28077 0x81209dc2db06d2 0xa92161c0f301e2))) (q (q (w 0x1ada16dc28900a6 0xfdc08646b7815a 0x24b60da841e8deb 0xb220b2c3dd02c9) (w 0xf7425a42c987ba 0x5e61ee8178896b 0x156211ec3dd0479 0xf743ef455987ba)) (q (w 0x1f8e1ee87e28fbf 0x52008c3dd0021 0xf7400c401587ba 0x20661ee88188033) (w 0x230a437c3dd10dd 0xf7440348c387ba 0x1e061ee8780900f 0x6a1eec3dd10a1))))) (q (q (q (q (w 0x93430448518022 0x8d62568234925f 0x12b600880190afd 0x21422b5c0190ad5) (w 0xef2428c019002a 0x24ce07f893187de 0x17aa49ac243116d 0x11da49bc65d0112)) (q (w 0x10c40ef4477845e 0x4400a856a9273 0x215c0b4825c8ad7 0x8b4304485783be) (w 0x224334493b844e 0x24e423a493d8bee 0xf061f583c09273 0x7b21a2c2890689))) (q (q (w 0x19ba49fc0f301de 0xd124a0c5fd0112 0x40c0aa4345815e 0x5924a2c2431287) (w 0x5924a3c1bd037e 0x5524a4c25904ae 0x54256415581fa 0x9c11680fa895b)) (q (w 0x3ee1f588c2804f 0xab20c6c18d0229 0x1b0c2da891105b2 0x9a41d080870766) (w 0x9e613c887885b3 0x21e605b80bd0b11 0x252e04080870965 0x1e524a6c4010925)))) (q (q (q (w 0x13b43d1479584b2 0x77a3d1c44d0b46 0x178c495417182e2 0xca419280830116) (w 0x253e07986a89257 0x1aea4a8c3eb0775 0xf2a4a9c0bd016e 0x2f419e88cb9196)) (q (w 0xf1a4aac6710892 0x2a4257495789da 0x256e2b8882692b3 0x1d7c38982d90681) (w 0x1ff216cc30b0286 0x19c43fec4490642 0x15640aa48a7914e 0x80c0aac2591292))) (q (q (w 0x1aec08e863712a6 0x47635780930132 0x812362c3810d89 0x72c2ac811902aa) (w 0x1b142c441198892 0xb0c123863b0026 0x24c22482430232 0x229c35789430132)) (q (w 0x4644a14155823a 0x46608e81550c7e 0xa208ec2790651 0x4644aa4155837a) (w 0x1140a64205823e 0xbac0b281bf0587 0x1cc42d1819d09da 0x112410481d10406))))))) (q (q (q (q (q (q (w 0x19c4305833d0d5f 0x46608f82050232 0xf1a102c0ff0e91 0x22b438946c58812) (w 0x2ac2ff48a78742 0xb7c14388a29287 0x25561fb81649147 0x1c1a4aec8a70e0d)) (q (w 0x257434f495f8742 0x5924aec6890dd2 0x250c4ae49618e92 0x25824a1c1190d12) (w 0x53c0c987e31172 0xe0406748b98296 0x257647f83bc819f 0xf1a4b0c52f0b35))) (q (q (w 0x1b924b1c49307fa 0x145c372475d8eba 0x259624183bc8a2f 0x1e6608187991171) (w 0x23fa45cc8cf0ac9 0x233e1df83bd0062 0x1fec47fc43b03da 0x250c19e83210206)) (q (w 0x73407e81648ff7 0x3f62ac81eb03e2 0x9824a1c0431195 0x1fec2f4496792c2) (w 0x2ac453865e92d3 0x19a44b486750cba 0x32a08cc1190ff6 0x1740dc853d8a7a)))) (q (q (q (w 0x25a60d482608ff7 0x13fe1a2828909fd 0x252c15682870e41 0x32a27fc30b09fe) (w 0xa0c3ef4721901e 0x226e087889a901f 0x25ae0b283dd0d89 0xd14495496d88d2)) (q (w 0x146c1d3875b0286 0x93c0fc85ab0a2a 0x1f24419496f8386 0x1f261d382871182) (w 0x322419c30b12dd 0xff41e4496f80a2 0x25ce08f86ae92e3 0x152239fc73f03c1))) (q (q (w 0x9dc1d383a501ce 0x7e441985ab0a2a 0x93c22d81c30616 0x14bc25f885681cf) (w 0x208c1be82788a93 0x15242ad85b71256 0x39c05780ad0f92 0x70c117830b049e)) (q (w 0x112408f88ca815f 0x39a224c0bd01cf 0x25243c040e78092 0x1f2619e89728f03) (w 0x2ba3fec7fd0935 0x1a0408c86ed0256 0x1712057c7fd000a 0x93c46c803d0a92))))) (q (q (q (q (w 0x20c0e1883f114e 0x180c1c0822f10b2 0x1405785550bd6 0x2be08c812b0ffa) (w 0x1192419c8ab0b79 0x1764267824906fe 0x12ac3d988a70e4e 0x180404480ab0f0a)) (q (w 0x1af43fe868b0386 0x46418580af0dd6 0x119619e84ee815f 0x1a5a255c6130f91) (w 0x2bc34f45d9815e 0x6442c183e68f0b 0x23ec31587110456 0x136c2e1847508e2))) (q (q (w 0x1c4c2af81430e52 0x8ae1d0845b0702 0x19da1f3c0a10955 0x46411583e7019e) (w 0x1e1424e84110d46 0x2be2ec80af0d42 0x1e8a067c7dd082d 0x1d3446c422b84b2)) (q (w 0x96410643e79046 0x17fc2aa86e884b3 0x11d638281190d3e 0x20a2255c80504bd) (w 0x51a057c475015e 0x25c223ac0ef01e2 0x67410144db850a 0x157e08f88930f46)))) (q (q (q (w 0xb522c1c27512a1 0x9e04481e1004e 0x98a2ecc95f0dd1 0x2241b6474d8362) (w 0x1eec14c83b28f0b 0x136438f8573019a 0xa662ad85510eb6 0x1c1c14c87db0651)) (q (w 0x209a14cc30b07d6 0xa6a2a8c75b0ae6 0xa5c48883410c32 0x247c1a042978042) (w 0xa5c06684cf0e3e 0xca405286b90616 0x1ecc14c86ff0aa2 0x1ba43c2830b0112))) (q (q (w 0x4642ff82978bb2 0x92449740af815e 0x74436281648233 0xa662268949041a) (w 0x25ca14dc3a10c05 0x39c4b94551929e 0x3b408e40e78b46 0x15cc2b8875b05be)) (q (w 0xc2c3d983010766 0x2be23280ae823b 0x18661e6823d1031 0x4721c3c2fd070d) (w 0x4761b680a50152 0xf6a3c2c8d10c65 0xd840b140f981f2 0xc2c3ae832682c7)))))) (q (q (q (q (w 0x1d76438884887b7 0x9e23d1c8b90e25 0x1843d147bb84ce 0x21da3e4c0890742) (w 0x11b42d989490fc6 0x13c17c862088db 0x15741d982ff0d86 0x1364043830b0196)) (q (w 0x1c4c38f85710aca 0x10340b242f98742 0xeec37a83be8abb 0x11e02383ca8b67) (w 0x79237ac9570795 0x28407147dd910a 0x2016232869e8ffb 0x59240cc4070db1))) (q (q (w 0x1fb4246885787e6 0x1e42438c48908d2 0x64c2144791889a 0x1ffe3ff81648853) (w 0x1e9a214c19b0851 0x23c424347a78ee2 0x1d4424c83eb086e 0x23bc0ba83bc890f)) (q (w 0x21de08784da82eb 0x592455c8190039 0x248245cc4690fda 0x22c0418289050e) (w 0x1f1c19483250fea 0x246c2de85bf0eb6 0xb341cb842b07fa 0x91413a80330506)))) (q (w 0x23bc1dd83bd02ea 0xe841f5830b0642 0x1ae437986e90e0e 0x23a2243c4870ce2) (w 0x1c7c01d48e988b2 0x1c00309e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4828673549910924171013987811697347524089380885),(2,1491011),(3,1153060609606910157),(4,51509329287318229683920247373133037572),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(14,16712056929),(19,419242000493701092102178197566111518703622),(20,96768366002309),(28,103374594950219900188172295),(29,846840451219166216171825692679),(33,16509902983),(34,117661570228361),(35,135253219008647),(44,176478126571600),(47,2398355985748044693540),(52,1992356458997481521156),(53,12544200348019135275027),(55,3394583752915957219336),(59,100067639189659),(70,56494056017969720086977077815275610133),(72,25389877416324768745963524),(79,1261037034399662085),(87,92915846799445),(88,17614096576439003012277370320161398790),(89,116561924366473),(90,15839428812),(97,1139547611097366716),(103,13577312605488242360389),(104,14429888659),(108,1265558230038773780),(109,135254024609947),(110,120960776315013),(114,1085497264380436561),(115,1121513967241732258),(116,4605276764553005239723485886665544237253304326),(117,1121518367436087446),(118,186922681524277),(124,421971238626495623837783361260723659489286),(125,9445872508950931644578),(126,815247201408401556),(134,810742502202318980),(137,17613609726801645310645872814238875652),(138,1324083581899038726),(139,1324087980348203014),(140,14905446628856175190060),(142,21103786607843360369111861915224842260),(146,1108017464695373959),(148,819750800968704134),(151,8006846303024618815652),(154,1441187618913329169),(157,61147003104703472210778589161245392944),(160,99517748904069),(161,3514711),(162,12282380463),(169,12544348973408069525524),(170,1085463728806477957),(171,37480611392548597437677612),(176,4686035995257544867895),(177,140754200215764),(178,102266259734690),(181,14020966716625669070893),(184,11363685274753373192237),(185,31435465893740974772355080),(186,129754453123240),(188,1157563654847406216),(198,1324092927747874822),(199,13577312602188096593959),(235,837769598330101906),(237,139104932995253),(238,11806208970290171781141),(250,15237433991081509568534),(255,963862685744357416),(257,104465886920854),(258,16979959977),(261,2892057),(271,17181909175),(272,1679524),(277,131954214625449),(282,32038895677780574549164076),(283,1261054626585706501),(286,139100905914530),(288,1337626268631859208),(300,9076622340865188479126),(306,80273342496835),(310,139104932995284),(311,887298196832829572),(312,896305396087570564),(313,950348591616016516),(316,262470492295739758674184388614),(321,116561924366468),(325,1468220762757849094),(329,136905708388478),(331,76473708153115250199535641),(332,8892154896828954067094),(333,53332690001944),(335,1783483730447679532),(336,12101532540046865457220),(340,12101532530699741241369),(342,15053020595190753755202),(344,923326993851793540),(346,3481897),(347,932334193106534532),(349,16711868629),(350,986377388634980484),(351,119860593524899),(353,7896134314484145922214),(356,104465886970006),(359,121510263562405),(362,11363577184513824161817),(364,8701468188776658409987367395074069),(365,12101532534548031938567),(366,14094897809210108289103),(367,1860056472676393039),(369,1842030525603495980),(370,37480722203628425615786028),(372,1126035161068527763),(374,1441221154353676329),(377,563012082002829357),(380,1416266118938182971031984620133814410435280917),(383,1585329197751640141),(387,99517749108884),(399,981902380739747986),(413,153934379556884),(418,1540278906819895303),(424,1751936540138848260),(426,999917878962077846),(427,1108005919353659542),(429,309521886228302930912586989648),(438,3468379745755899019284),(439,15200680126069894455316),(441,4169180355983011160084),(451,2515298597341762042045660530327618),(453,119311240388807),(456,2398346971949840908296),(475,137453383598258),(480,139104395755684),(486,1108018012773277865),(487,135255903748135),(491,9298240007366002417800),(493,38387564173824881884569620),(494,102266125492391),(495,138555311210682),(499,314474552489432276284576596023),(500,123314344747336099095494722),(508,11274493961),(509,1135039063399170220),(514,1648379043718479918),(519,131957436039342),(531,16913473776),(532,1153054011597119655),(538,18610368442077862137924355328336510980),(540,12148162693),(548,1121513967241732247),(552,10920940892388331929625),(559,1711436584052072507),(561,1720444882952626235),(562,16710819925),(566,76473745677160128451985558),(570,11812544675),(571,14020088505352482988085),(573,14295687315),(578,1396149423549374502),(579,9335137967774550909013),(583,2810167),(592,16913473649),(593,31433842382078812268691464),(594,14429790343),(595,12617949331),(596,10920981424784978264089),(597,2398355985746165399560),(598,981897982156128310),(599,1823994134176776196),(600,314470926191642825358326612016),(601,1842008532686258180),(602,9076622342513583374484),(603,16711729318),(604,10330568524683177787400),(605,4169401048307872243732),(606,16711860436),(607,3547445),(608,1116992224464355462),(610,12617996332616565071891),(611,136354408882380),(612,2629943),(613,1720444884026376251),(614,7748447760357436604563),(617,1107994922022486151),(619,3514649),(620,3547417),(621,11140980807),(622,1769972931565568044),(623,314470926191642827008533577776),(625,3252519),(627,3350823),(630,131957435981998),(631,16711860309),(633,3547433),(634,1585320400853270605),(635,14942340130748496445506),(636,14610298737421724516418),(637,756685010740740136),(638,3579091736498750930966),(639,1182081067942341869590793875923554139732353032),(640,14020088513049064382509),(642,38385793119740276307787798),(644,3023177),(645,16711876791),(646,945892588104301574292467490895),(648,135255902707751),(649,945889562248153332445908492310),(651,38387564173824881884545094),(654,3547447),(655,208915598762076),(656,74962477587087005037723798),(657,1720444884026613847),(663,3547457),(664,115465033918161135642271766),(665,3252551),(669,16510140487),(670,2398355979149095649288),(671,3579082725447514095624),(673,277331515939624790701357154348),(674,999903580948422798),(675,11363577188362718978073),(676,71945804071843358302318007261224648710),(677,3318109),(678,80273342496875),(679,954843394345042004),(680,1121513967241732246),(681,1126004373065261234),(682,4612122914324849532953),(683,193529012559952),(684,103915996954786),(686,1076474122878681250),(687,131953677639830),(688,4612235510914550038588),(689,12101951378660031537177),(691,119860593524800),(692,9335169511666661081236),(693,1135026966690889852),(695,80273342496894),(699,34156213156237184021954608),(700,14430027942),(701,1080944183911415920),(703,819735405523927094),(704,80273342496792),(705,16980516933),(707,6937193211099269804917620864696407),(708,80273342496864),(714,3481969),(715,14295531653),(718,1720444882952609847),(719,136354073264332),(720,13289054374),(721,13289054377),(722,131949851451433),(723,115759333124481663594061846),(724,119998505593084561080893444),(725,38386863152510234679238678),(727,1108016912255041711),(728,1153060608667197628),(729,1139518469945229444),(730,193520556818509),(732,4685968442362645954608),(733,12101573076292473487368),(740,104465887043734),(744,882804494286758020),(746,31435207625806546081054728),(748,16643776599),(751,1108000969739165874),(753,1787965337157812228),(760,15384967400829514850324),(765,119860593524760),(770,12618469232568678670418),(771,14647012062339038109700),(772,1819512527466643500),(774,4612122914324513988628),(776,25994340335139282386731012),(778,262470492037476332793191841836),(779,1720444883154198590),(780,633901773749088898778515447970),(781,9261373529272213880982),(782,14905446628855839596585),(784,168797668150216573936684183442075429158916),(786,56826646987983072070380302455355416580),(788,2576128490155799620174094440783916),(789,14093884498193632993367),(791,1441214007528095785),(792,9335174030107480490077),(794,2150175605558518084890695901233196),(796,119311306506264),(798,9482747966750479745108),(804,1657386792460812336),(809,153934379556886),(817,136903560691895),(822,77380587593326035186917524),(828,792355980832859738610583740464),(829,16980336855),(834,140754200223957),(839,9482766001496061812905),(840,139104932995255),(845,1837530228068040750),(851,1010197459362789713817104908354),(852,100617260703894),(854,4686035998008270356542),(855,75263528301725865496297622),(856,119311307145365),(857,572010485097603134),(859,1396163717401862163),(861,136349240836228),(863,1396149973036507155),(865,1585336894333083733),(866,135256104886438),(869,14094708658021262041135),(876,119860593524862),(882,12987079847173117673559),(888,1531345375045763092),(890,135256037769382),(892,3137817),(894,1121517267924459668),(901,3579091739243838603272),(902,1585335794821406800),(903,103366241099909),(904,1720444885033271358),(905,1540282755446382614),(906,114860497212369227316109380),(907,1720444882952806462),(908,3468379737509561810952),(909,19948973304261589440970756),(910,11363577188362450542617),(911,3383639),(912,3837283092686849622024),(913,3383607),(914,2287643984011888607240),(915,3136225745947647483926),(916,3416445),(917,4612235510914415722556),(918,4612235516962065334364),(919,923346238124015764),(920,15973376166),(921,1261055728110739476),(922,1153060609606951132),(923,1153060609002799323),(924,12876304794493026664514),(925,1265563178176757782),(926,12655038443398636167190),(927,846844077627690166491336065044),(928,208924121587772),(929,103366375415956),(930,1396149973036736534),(931,193520556802065),(932,16979959972),(933,3383679),(934,1441214007528095789),(935,12581251468754743345222),(936,139104933036273),(937,277332120402534598015944507438),(938,37782510954696409709248534),(939,3137889),(940,4685968444013859700798),(941,3416405),(942,9076874562236000305286),(943,3514721),(944,1441220604597878837),(945,176478126587984),(946,1391648023146627120),(947,6051095073206538248212),(948,16980025517),(949,1153060609606779061),(950,13154820265),(951,14093884496543291547703),(952,3137857),(953,153941627314184),(954,135802303979668),(955,11363577185613537116185),(956,3137905),(957,262463237744553761983627837444),(958,226505905651792),(959,119302783664152),(960,9187302802008508219542),(961,1343597),(962,139099228102768),(963,1139529467276443796),(964,1261054627659587589),(965,3416373),(966,972894631594926228),(967,3579082728199984545812),(968,130854165987478),(969,139100503318676),(970,100617059377302),(971,3514709),(972,139100369002632),(973,129757204914389),(974,9335052421375286984858),(975,25692072022796618007199769),(976,210015244607582),(977,28412966877232324765974536),(978,945889557857517472536567668758),(979,1445725305683034163),(980,26296534932603932728795161),(981,14610330271413866733609),(982,314474552304843223513463930918),(983,11437553318590417354790),(984,2150158272886700134584118252052486),(985,3579078225700204462100),(986,990910129817288852),(987,1441221708136063035),(988,31434469665959508711882760),(989,32039855016569794759639046),(990,8455921673),(991,1108005918950777010),(992,21103766337815877045774883699355557951),(993,108312969494662),(994,1261038134985170951),(995,3449175),(996,314466089639728548515462455318),(997,2040024),(998,3449161),(999,3837359668177857445896),(1000,4169401061503958065160),(1001,3449143),(1002,11474446838077608960055),(1003,38387896201690914952200230),(1004,940944446718709459338985570348),(1005,1933381),(1006,1265544484197007380),(1007,138554572898500),(1008,990910129816895557),(1009,1139514621721690274),(1010,1860016886029533206),(1011,119860593524832),(1012,3449129),(1013,15973408943),(1014,135256104951983),(1015,137453047865527),(1016,1387141674270367780),(1017,9076798001593970114583),(1018,12618144956902162448454),(1019,4462662491399397460933783316537352),(1020,1531274456948449348),(1021,4169256928720676110353),(1022,999903581216817175),(1023,75564874335439679986696354),(1024,11437553318590417379366),(1025,1126021967399051474),(1026,5839167552),(1027,9335115471767049961634),(1028,38386973832963681350451225),(1029,16980222116),(1030,1711458026743873628),(1031,1135039061721448580),(1032,3481929),(1033,262470492037476332790507159556),(1034,3449113),(1035,1396149973036736550),(1036,1085498916467212414),(1037,1441221704109449264),(1038,1477288986652753928),(1039,1139545960353513650),(1040,2629913),(1041,1711437685778513980),(1042,1387199398496583700),(1043,193521630584926),(1044,2097401),(1045,194068164886588),(1046,3579091739246523301948),(1047,4686035998008270356540),(1048,117661570228358),(1049,1724929240522702916),(1050,4612235516959917588540),(1051,2398355985748044693524),(1052,193521630584924),(1053,122408425186410819356295234),(1054,119688342092277903713206338),(1055,4686035980413466746918),(1056,1585335794821480533),(1057,3579091732646768836616),(1058,28412966809694825110355993),(1059,122113314174702019414515753),(1060,1107994372199481478),(1061,3514697),(1062,2695465),(1063,34155733387751284634075144),(1064,981897982156111924),(1065,238045945298952),(1066,1585329197751713809),(1067,9335137999111840972962),(1068,4612100396326377136148),(1069,15385147558010427047996),(1070,1157562001888608368),(1071,13154230309),(1072,114860497536637747409420373),(1073,1261030437330010129),(1074,1860056473280561214),(1075,1108005919286321330),(1076,1648379043718479921),(1077,4686022494356415168604),(1078,1720444885033402462),(1079,959366238379032738),(1080,633901773749088898777844474018),(1081,12101573072442370629640),(1082,12101573072442370629657),(1083,7449665575),(1084,100615448461408),(1085,1837515932202229766),(1086,11437553318590417379350),(1087,77380587498732848476881044),(1088,812187197062818173496804802585),(1089,1477290084553752584),(1090,2531609),(1091,11437373172956055117849),(1092,14020088513050138124341),(1093,193520556818449),(1094,117661771554950),(1095,990912328840544404),(1096,15237582613718174720038),(1097,15973408937),(1098,16174719149),(1099,76472675617387814373859476),(1100,16510402671),(1101,16710688807),(1102,563003285842878486),(1103,136902486712455),(1104,16510730375),(1105,38387564205347330027282440),(1106,13577312605488242499632),(1107,38386973832974677137874966),(1108,990910679573217413),(1109,9187564036078011662433),(1110,103670074941846170930438166),(1111,16711016545),(1112,14094433938446811381822),(1113,131957436039345),(1114,1441214007528038445),(1115,103366241099924),(1116,76473819464168309261697186),(1117,2398355985748178911254),(1118,37781330218940160975192086),(1119,1441187619047546897),(1120,14093884498192558989367),(1121,77380587593334831548014754),(1122,9076798002144061571207),(1123,1121518367436087431),(1124,130855709491334),(1125,135254292873350),(1126,1108007568553951367),(1127,14228422805),(1128,16980517028),(1129,116561924096132),(1130,103367843486942513972305945),(1131,153933305790481),(1132,115457101809195093984813111),(1133,1153060607593439420),(1134,1130525566757953671),(1135,990910679572709523),(1136,93696436884977388666396697),(1137,1135039063399170237),(1138,137455665299634),(1139,111225344864159681416273961),(1140,14094443012718288707678),(1141,11363757335096190189604),(1142,4686036004055785652309),(1143,129754453082280),(1144,129755057127592),(1145,9335174030110164943016),(1146,4686036005155297280085),(1147,116561924366485),(1148,15237433991081979469849),(1150,15089914069593136472110),(1151,135803914592420),(1152,10920940892388331913241),(1153,25691666153874806527926278),(1154,38388006882169101775986713),(1155,1261038133911388179),(1156,1396149973305188390),(1157,25389988159855548839403526),(1158,12987985065750416695304),(1159,1720444884026400827),(1160,15089828501747556081668),(1161,32038674249289998237229062),(1162,14905541226988472623148),(1163,116561924366483),(1164,1072075721353374567144484126761),(1166,14093884496544365289527),(1167,262470492369558261266127536146),(1169,135253219270791),(1170,10920940892388331790341),(1171,11363487112520941248532),(1172,123315119627687931564097602),(1174,111225344855152482161532969),(1176,16174653604),(1177,16174653609),(1178,139100369002644),(1179,819754093932625941),(1180,114859316620739711664037924),(1181,14905446628856040955950),(1182,98962489647125),(1183,12148039828),(1184,1080962874132307989),(1185,135254292873353),(1186,139100503318697),(1187,1085469776657326242),(1188,105015642783906),(1189,15089819494548301324294),(1190,14093884496544566591535),(1193,136351724003460),(1194,1139541010336301218),(1195,1108017463084564646),(1196,122406949266701350246432772),(1197,226506979418206),(1198,116561454334084),(1199,136345952182359),(1200,3023169),(1201,14094420449090419507262),(1202,141304224260260),(1203,202864257908784),(1204,1441214007528112175),(1205,9076883554041421176994),(1206,76473819464168308523475106),(1207,1261021641035644935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599016,get4 s2599016 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599016 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a164c9490591 0x11a44aa48fb80b6 0xfdc4a487fe9237 0xfd400347ff8916) (w 0x248627b8914800f 0xc2c134874f01d9 0x2a402787a281db 0x5bc08b81368e9f)) (q (w 0x12bc12884e5122a 0x2a4062826104c6 0x21c17c852d09e2 0x11bc16c88090102) (w 0x5be1d08805036a 0x123217cc0611085 0x139611e84891236 0x24b23d1c30105f1))) (q (q (w 0x249c30a491b87c2 0x96216fc4bf05be 0xa0c2d942598246 0x12a2497c00b1257) (w 0xa1427984b7021e 0xf4419485d50ab6 0x70c48145d580c2 0x1c7c192871301d2)) (q (w 0x15cc2b882890eb6 0x17bc18586e50a2e 0xdca074c3a10112 0x145e0da84bb1136) (w 0x2014237885d0c06 0xa843d846e58dda 0xc8c1bf837905b6 0x247c02988728543)))) (q (q (q (w 0xebc1cf839b04f2 0x1f343af82a1064a 0x16442c985990eb6 0x20c18083d10616) (w 0xb6c45788a485b7 0x1bec1e881b50dca 0x11bc42e86ed0d82 0x9e406c46e5900a)) (q (w 0x1ecc06682f5014a 0x18417c87c90e9e 0x1b9c2fe830b0742 0x1b944a086ef0d6a) (w 0x94416f40d99052 0x12c42cd858f0496 0xe840da83d1114a 0x1d2c3d042798602))) (q (q (w 0xf4445282790b1e 0xde445783a1036a 0x201407683db06fe 0xefc07a84a281db) (w 0xf4403085d504ea 0x4243a44279836a 0x3b413c85f685bf 0x3b618588050dca)) (q (w 0x150429b80f70005 0xa841ff82e5055a 0x239c20f837f06f2 0x11bc18582db01d2) (w 0x2242f781b507a2 0x1922001c8050602 0xe8400187a10ef2 0x24f440281b507a2))))) (q (q (q (q (w 0x20a437280d901da 0x3661d0811c8007 0x24ea074c2750b65 0x3642f340ed8352) (w 0x194432a865b0c9e 0x2242f340d98006 0x19d4001c00301b2 0xbe42f440d9890e)) (q (w 0x47633783010742 0x7c492884d0b75 0x1c4c144806884f3 0x13cc38f89250fea) (w 0x137c2cd858f049e 0x5bc00e83fd114a 0x6d4330866b023a 0x19bc1e883a1100a))) (q (q (w 0xc32086690616 0x98a001c48701b2 0x3dc0ef40d98ec6 0x4763d3883681ef) (w 0xc7a0efc44d04b1 0x98203cc07906e2 0x1e411142598a5e 0x78203cc1d10fde)) (q (w 0xa860e1824f0eca 0x3f216dc44d0fd9 0xbdc45140fd927e 0x2c614480b085cb) (w 0x129a09dc6490275 0xe5444b43718486 0xf6e121809d03e2 0x1ffa058c2690161)))) (q (q (q (w 0x11143a8441f847a 0x137e269889e890f 0x58a25cc0610971 0x22bc2584163867a) (w 0xe8418083d1036a 0xec3dd44b18bfa 0x1474279871f0d6e 0xee185859b0b1e)) (q (w 0x1c7c35b83450f75 0xa7409f84e90e46 0xf8407a803b125a 0xc2c13a83bb077e) (w 0x215a01dc1b507a2 0x8f4244848d08d2 0x11a41028164853b 0x1740664345883e))) (q (q (w 0x1756243866e8b67 0x18162d186050e0d 0x192621b843f0419 0x1bcc2ff82970ce1) (w 0x1e40b2429788ca 0x1da43f188b91292 0x1e60e5844d03be 0xa5c31b8321067a)) (q (w 0x1bfa35bc4650d12 0xdb405086b70f46 0x1c1c37483a10bfe 0x251414b436d88ca) (w 0x1194344836d0cae 0xd0c050807886db 0x18dc1858321067a 0x19e6087867880f3)))))) (q (q (q (q (q (w 0x1c1c055824f0b55 0x11941b688050bfe 0x119437487070742 0x1e6440580b286db) (w 0x133a059c1030eda 0x47412f46b78fca 0x1b9603e8792823b 0x1a1a389c0ab114d)) (q (w 0x1a34341864302de 0x16c29e474f800a 0x14f619080c280b7 0x15f441c47638486) (w 0x32c39084d90646 0x1c0c1e880610602 0x1d3c05588a70cb6 0x58a3a7c8050ec6))) (q (q (w 0x17ac12784b10932 0x20143a785e70c06 0xc920b1c3210dca 0x212c3ad85990276) (w 0x13fc17e82a90a72 0xf4417283a50076 0x14f437385ab036a 0x184121824f0156)) (q (w 0x1b8c32786ed0d02 0x1b9400281630bee 0xc2c23788050006 0x118c0ab400386da) (w 0x97c0d181ab0077 0x187409b413b84c2 0x136443185dc826f 0xfa20b1c3430aca)))) (q (q (q (w 0xecc1d8891105ea 0x1c7c26c85710196 0x1a2403080790aca 0x170c37f813b049e) (w 0xb64338816f0a5a 0x11bc2ff80870112 0x195c35c86f306da 0x1ba438388050742)) (q (w 0x10042dc40038006 0x4ee24c845680f3 0xc19080b3052d 0x2ce16682828007) (w 0x113438f853b0fe9 0xa5e05e856e82df 0x1c5c24882dd0f81 0x15f42e285b50f42))) (q (q (w 0x31a166c26b085e 0xdb605082d98e76 0x1e648a80790c11 0xb6618880a505b1) (w 0x3b4113822d00f1 0x23cc3cd836080f3 0x2482200c13b07d6 0xbe424b85b505ea)) (q (w 0x133c3a583a10a46 0x18406684d90afa 0x1e2c493870308c7 0x1bbc03080cd09a2) (w 0x145c00e83fd0d6a 0x2072258c33d0802 0x13fe25b83bf050a 0x135408780f51022))))) (q (q (q (q (w 0x18406683730946 0x100437381b507a2 0xbe2258c33d0962 0x1c1c1d0846301ca) (w 0x1ae437983eb02ea 0x63c1b480b081cb 0xdcc41c890d05f2 0x6d41e884bb0602)) (q (w 0x15f449380e50dfe 0x13643c588110b2a 0x18406684d109aa 0x2c625886e90de6) (w 0x944257893b03c1 0x125c05480570862 0x1d2c06380cd0922 0x15f42b884d9097e))) (q (q (w 0x196c0ff83b305b2 0xc043288647067a 0x7420083fd0caa 0xcf405886570c9e) (w 0x19a428b866e8163 0x2c433886410802 0xa6c1d940b1867a 0xff420e85990ebe)) (q (w 0x740da83d10602 0x179c20085f70bfa 0x2c619e80b10bfe 0xecc072c20b018d) (w 0x1a8c1d0884282eb 0x191434e80610602 0x2c419e84010d2e 0x1a7a0c7c0b10bda)))) (q (q (q (w 0x122a058c18f0162 0x63e164823d07e6 0x3ce07980f10411 0x9820ffc50d0765) (w 0x2454076c25f01da 0x113407982c88417 0xcf433186ce81e7 0x87c4af429b8006)) (q (w 0x10fc05086a88593 0x1c7c3a5851286e7 0x87c38380c7099e 0x113424482c906e6) (w 0x11242a84373823e 0x127a231c33d083b 0x1226324848b07d6 0x18140c184331049))) (q (q (w 0x16fc2cf87c700ca 0x168c1e3849505d6 0x251c245845908ce 0x1c1c24f83a107e6) (w 0x1224123894904ae 0xdcc08f844d0142 0xc3c16640658c6e 0xe841a184110307)) (q (w 0x1c7c34f8707093e 0x19406384cf09b2 0xa6c1ca837308c6 0x47438340658162) (w 0x10cc1b6820d048e 0x87c34f81e10382 0x259408f844d0592 0x19411281e501ea))))))) (q (q (q (q (q (q (w 0x19c2ee40658162 0xddc1b9822504c6 0x1a7c06683b10766 0x5ba033c2c9043e) (w 0x1c1c24f84110306 0x118c4af869f023e 0x135c3af852700ce 0x141c287878b097e)) (q (w 0x1aba032c0b100ca 0x19437486270892 0x196058811f067a 0x28418083a102e9) (w 0x1a4433786af0cea 0x194338860b0cd2 0x196058811f067a 0x12bc10580790e99))) (q (q (w 0x210c2be80570a5e 0x3ea033c3010766 0x4763078079872a 0x1a0c33b80670d0e) (w 0x1a341d080050cba 0xc33e80a50152 0xc3c18082cc814b 0x15f41d083430766)) (q (w 0x136438f868d02eb 0x19dc05280c7099e 0x140548066814b 0xe8416c86870d06) (w 0x1c7c0ba40678d1a 0x19c06384cf09b2 0x19dc05284990d1a 0x194344865d0d02)))) (q (q (q (w 0x77c27640658162 0x29641883c880cf 0x161a0c1c1b11229 0x91c1fe83c90e62) (w 0x5bc21787170922 0x1d2c38f844d0742 0x95e13885a283c3 0x60e12f818304c5)) (q (w 0x82c0c181511275 0x782105c4af0307 0x10742ff429b823e 0xcf405880650bd6) (w 0x2c6188871a80cb 0x23540fa88770a61 0xb6604a801a8593 0x2c21b6c957096d))) (q (q (w 0x23e40fa834304aa 0x2ac0f980050e3e 0x235426d85308163 0x21f408786970742) (w 0x1c8c38f874b03f6 0x70c0558733099e 0xb1c151437380ca 0xbec08a83b50512)) (q (w 0xe7c14f861509c6 0x5a4131439b8736 0x16a20b4c22d03ca 0x45400080390736) (w 0x7cc002829f09c6 0x5a437d839b8156 0x9240e180ab03f6 0xfce3768887049a))))) (q (q (q (q (w 0x1c7c408852d0afa 0x135c26c878b0e46 0x1ccc26884cf09aa 0x1a8c03283730256) (w 0x1d2c164437386e6 0xb261d080ab0e3e 0x112628e85c50929 0x31c26782c90ce9)) (q (w 0x19405583730cd2 0x146c26b84b886e7 0x21f438344678cae 0x119e34f80ab08ce) (w 0x133c391887d0dd9 0x122632784b90156 0xfcc229851710b9 0x13443c5844508de))) (q (q (w 0x14b426a88110e3e 0x21f426c857d09ae 0x2ac06384cf0e46 0xdcc03284670912) (w 0x7ec44d887487e7 0x133c26a87231022 0x1a740e180ab0972 0x121c1f986450d2e)) (q (w 0xfce1b9806508ce 0xf44152800b01d1 0xf1c14282eb1062 0x111420084b70dce) (w 0x19a4404867481d3 0x19c432f85d5036a 0x1941b983f30c82 0x8b40d882a086e7)))) (q (q (q (w 0xfce1b985fe8543 0xe8445844679052 0x209c2fb4489849e 0x12242e1875f0bfa) (w 0x12642f685f70742 0xdcc03283f308ce 0x258a032c3730c06 0x22321b9c43708b2)) (q (w 0x102414c842d017a 0x186414e8245037a 0xe5408f844d10e2 0x5400c826e817b) (w 0x916140827b057e 0x82a1f9c1270405 0x13e03f8085009e 0x1a2437f829b12b5))) (q (q (w 0x18dc05e429b8742 0x1ba419e829b023a 0x5bc078841e817b 0x10f42208309028a) (w 0xcf41b183950f0e 0x60c4ac80ca823b 0x21429284cf009e 0x195c08e816f80fe)) (q (w 0x1bcc35c869f0dfe 0x19b208ec07d0d12 0x47419e839506c6 0x1ba4032807d017a) (w 0x82a05ec0030d9e 0x47603f80850152 0x82e134826b0681 0x1c62135c0490405)))))) (q (q (q (q (q (w 0x122a14dc0510512 0x1b141e3823d0842 0x18dc1ca8569087a 0x1a2419e844d023e) (w 0xc367849f00fa 0x63c05081628683 0x11041848637028a 0xcf41b18335087a)) (q (w 0xe8403e8657072a 0x1b3c1a08689093e 0x19400180bd0dd2 0xce417e8562817b) (w 0x16a4184830f09f2 0x2a414d41458686 0x2f605e867082c7 0x50c2e287a50dd1))) (q (q (w 0x1a7c43e851b0a3a 0x2f605e86710156 0x7d4058804111a9 0x2c61d080ab0e3e) (w 0xcf40c7c41d0d01 0xa6e457853083eb 0x1c7c0fa82fd8742 0x1d7c41341f58e96)) (q (w 0x1a1c08e83a10a5a 0x1434186770d02 0xcf40fa80a10aa2 0xd0623180bc83eb) (w 0xe841a088270d0d 0xcf40fa8571031e 0x3ea0c7c0bd00ca 0x63c24c821f0c1e)))) (q (q (q (w 0x174a07dc0bd072a 0x7841d0857110aa 0x87c08f863d0d8e 0xc23780fb0cfa) (w 0x77409f40fb817a 0x135c15a852d031f 0xf440eec0cb09aa 0x1b9c0fac1b500c2)) (q (w 0x12a408780e88683 0x14a43e687e90c9e 0x19419e80c5023a 0x6d437186ab017a) (w 0x1a5c32783410c9e 0x100407d80650dce 0x3a607d80bd067a 0xb3402781b503b9))) (q (q (w 0x194c26b84d90a5a 0xd1c134874b0f42 0x1c7c1d08343061e 0x1d2c38f82fc809f) (w 0x15f4297811c83bb 0xc043e783b304ce 0x3161e880c50742 0x3c40918395083d)) (q (w 0xe843a581e111d2 0x7860ac80f2823b 0xecc18183010bb5 0x4761d0811d0ae2) (w 0x190c0b780c503b9 0x1434186770d0e 0x3ec05e8065023a 0x2f419e840101d2))))) (q (q (q (q (w 0xc36340e981f6 0x3141e8804e823b 0x1b24352811d02de 0x13e00186cd0c96) (w 0x1a4c02784870179 0x3ec032800301d2 0x93c3fd85d6809f 0x1b9c02780ab0d2e)) (q (w 0x4ac058895a818b 0x14740ba40b18742 0x1a74074c87d115a 0x2c605580850162) (w 0x94c07c87ab027d 0x178c2b2873d0a3a 0x21d41728289028a 0x13a429b806107a2))) (q (q (w 0x1a740ee8645072a 0x1fc042807d0d32 0x3a41d081f3000a 0x2f406280b10156) (w 0x1e2058c04f00ca 0x31620080798932 0x184c03c40f98c4e 0x2c407c80e90802)) (q (w 0x13c05580bd067a 0x1a4a058c11d00f3 0x13c05580b101d2 0xa6a027c00300f2) (w 0xecc2b8874b0e3e 0xaa203cc3a10602 0x190401280b187a2 0x28405485510122)))) (q (q (q (w 0xecc2ba87cd00f2 0xe84330833d0602 0x19a2048c0030cd2 0x24432e80ab00f2) (w 0x182c19e80c480f3 0x2f403280790cde 0x13e001804f0cca 0x98c12f824b0c39)) (q (w 0x246028871a80f3 0x63a054c04f0e0d 0xeca05ec52f09e6 0x15042be8875067e) (w 0xc040da81f5017a 0x1a8c05ec3d100c2 0xcf420e80c58cb6 0x100438140f98dda))) (q (q (w 0x2a419e841d01f2 0xe6a07cc04f00ca 0x7ec124824d116a 0x2044296857d110e) (w 0x135c26c87230e3e 0x1ef406584cf09aa 0x1c0c0e180ab0df6 0x31435186ed0256)) (q (w 0x1a3403286ed0e06 0x2a4243804f01f2 0x13e02786750153 0x130c04740c58bfe) (w 0x213a047c5ef06a2 0xa240298347007a 0x1a4188834280a7 0x9413c4069811e)))))))) (q (q (q (q (q (q (q (w 0x14c034402587a2 0x6d401283a10e3e 0x163c45788e6804b 0xf441808003004a) (w 0x118c2f385ed0bfa 0x31430181f30bee 0x1fd2012c04f00ca 0x1c5c24b810f09b6)) (q (w 0x1c8c38f874b0f5e 0x17b43be824f0742 0x17dc18086030742 0x942f581c30bfa) (w 0x314243804f0bd2 0x13e171869a804b 0x133c3c5871f0e7d 0x1772029c0c709a2))) (q (q (w 0x1f74066406580ba 0xcbc39b824480d3 0xfac00e83bb080e 0x71c3bd408f8276) (w 0x3e615f8272818b 0x3ee12881a304c1 0x46208ec10702c9 0x4ee131825f0362)) (q (w 0x24420a2c7390711 0x15404f416f80aa 0x1d2c38f81fe80ab 0x12440c8840482eb) (w 0x21403f84b2831f 0x77605b82968347 0x5220fac3110989 0x19e42544149832a)))) (q (q (q (w 0x135426b82b50a5a 0x101c1e241ff836a 0x91c060820684a3 0x113c1ea83d90926) (w 0x18b423686f284d3 0x9e636b80c1089e 0x1f43a5838106dd 0xaec25a82690d92)) (q (w 0x72c227862d07a6 0x9e437b80c10de6 0xd62134c6d70dc6 0x113c189835f0182) (w 0x23cc1bb832a84f3 0x134437782950eb6 0x3343d188430dee 0x22403083d311da))) (q (q (w 0xa56379866b0ca2 0x1bbc3ad86f111e5 0x3340ff86f709a2 0x110418486990aaa) (w 0xa541cc80c106ba 0x18413c86c90112 0x1bcc335844f0ca2 0x18c437b41ff8b46)) (q (w 0xa561e988ed0762 0xddc1c088f30ded 0x3041ae8309064e 0x21d437782950732) (w 0x13643ad88110afa 0x22406684d109aa 0x194403082790d92 0x19ac22781ff0b46))))) (q (q (q (q (w 0x155434c41ff8de6 0x21d42af865084f3 0x1bbc41c85750f9a 0xa5e3ca8344852b) (w 0xddc14b84bb0ca1 0x1bdc34886ef052a 0x3ac364808904f2 0x19ac31683990182)) (q (w 0x1f443774279850a 0xa5632888f300c2 0x47c115834f0405 0x80e22787510a16) (w 0x21aa047c499011d 0xf64101829506ee 0x9ba101c28507aa 0x22a419980950522))) (q (q (w 0x1b24189835f0dfa 0x1bdc39688ed06ee 0xf6431683d30406 0x7fe37981ff04f2) (w 0x7fa101c089018d 0x1bec2fc86e304d2 0x44a0ffc6830dae 0xf4445241118222)) (q (w 0xd3c26988308227 0xf1c1e58209080e 0x44430381fa8457 0x4460e1807f010a) (w 0xf1c1e2804b0251 0x4a64b0841a8097 0x174a12dc19d04b5 0x18c0a6426980ba)))) (q (q (q (w 0x5f447740638052 0x10dc30d4279877a 0xe8c1ff8496852b 0x334010832a852f) (w 0x1d6c2be84d9010e 0x7c06340218ae6 0x117c14f401f8196 0x127c246416b82d6)) (q (w 0xafe22283c48537 0x165a07bc23301ed 0x9cc1a942cd8216 0xc33e42e584e2) (w 0x22bc43642fd8cfe 0xf5a184c5710e96 0x3c41e5430f8056 0xcfe222836c8623))) (q (q (w 0xd0607880131195 0x221a1c0ef0779 0x260e180830116 0x1842041c0ef0441) (w 0x1d7c2ab40418082 0xd164b388a48117 0x1c521a3c2530995 0x128a1a8c27707c6)) (q (w 0x1324130436d836a 0x104419f436f83f2 0x3c35d815d01e2 0x1aea009c013002e) (w 0x8c408c415d888e 0x70c45e413b8276 0x104415887de867f 0x95a1cdc01304de)))))) (q (q (q (q (q (w 0x20402042578026 0xf4443a84510196 0x6d43c480610f46 0x13cc3e6825709f6) (w 0xecc2be857509b2 0xd7c3f3854f0602 0x3041ae83590732 0x9c415e826503e6)) (q (w 0x4c13982b1056e 0xf3a020c447067a 0x9c42dc889107fa 0x93c13085250026) (w 0xd74050865284af 0x14a440a82570732 0x9cc13881b504c2 0x15bc12784470026))) (q (q (w 0x24212bc0410afe 0x25340fe80cb003e 0x724391874b102a 0xdbc29285290862) (w 0x312048c24f04c2 0x7c35f81f900a2 0x31640a87d30196 0x1f428d84d7018d)) (q (w 0x55c0e3893503f2 0x6a4062852904be 0xe6c23780910362 0xd7c2a787270036) (w 0xe641ae82e50142 0x9cc13882650a9a 0x15bc12784470026 0x95c27d80410afe)))) (q (q (q (w 0x9c444c84968123 0x209c3f340c58026 0x24406285c30ebe 0x111c020857f049e) (w 0x4c15882b7057a 0xd42020c6bb0ade 0x1042fd4091870a 0x4c15e82b70562)) (q (w 0x20404384ae8083 0xf140cd840e818b 0xd7c19b41c78796 0x9c420881c68393) (w 0x5760ae8013056e 0xe0c1bd839f0c29 0x104422281c684af 0x1aec00982b704e2))) (q (q (w 0x32c48580cc84cb 0x1e2c394893884e7 0x62412482568563 0x98c12f83b50766) (w 0x10fc23e81ea8493 0x18fc0ee878084af 0xaf6081867483bb 0x18bc0d5824910b9)) (q (w 0x1b0437d86a30722 0x135c29682250e0e 0x2ac06584d90afa 0x1a8c27b88468493) (w 0xbd417d885d113a 0x135c29682490602 0x1b8403080ab0196 0x1f2c414835f0dda))))) (q (q (q (q (w 0x89438386c10df6 0x16bc43742498cb6 0x111431f81e7003a 0x1c1c30182490d1a) (w 0x169409f41e78dda 0x2ac06584d5056a 0x1840f581cb0d1a 0xd7c370870307a2)) (q (w 0xe7c14387188493 0x74204811c85cb 0x27412481eb039a 0x196c37680f50c7e) (w 0xa34128411d8c06 0x2743ba84548493 0x47436987070cea 0x1c1c33a82bd03ce))) (q (q (w 0x8bc158411d8da6 0x79e1bb83950e12 0xdb215ec7cb0e0d 0x8bc0344351817a) (w 0xd660bf83ba80d3 0x76401783310ba1 0xdbe06a881886db 0x1bb4237849d003a)) (q (w 0x21741e883508737 0x18435186ed0736 0xdbc38143518c06 0x1c2400e8069017a) (w 0x9ec06f83510b62 0x5ec0be8359065e 0x1bb40ec810d02fe 0x1a8c1b6835f0dc2)))) (q (q (q (w 0x196c301806101ea 0xeec1f688aa82f7 0x5f61408339062a 0x5f40f3852705d9) (w 0x1a411780bd0e06 0x1a630180610dda 0x5ec03480250e11 0xdb41af86e103b2)) (q (w 0x1a632d80f50d46 0x2ac3f888850195 0x5ee1f683ba817b 0x1a638380690579) (w 0xd120bec22f00bd 0x4d20f3c1b507a2 0x13f202cc30300b2 0x32a15ec39f05ea))) (q (q (w 0x2fc2b742ed8d6e 0xbc0e443458172 0x1c6a017c3130066 0x32c00f807f0072) (w 0x135c00fc1fb018e 0x141c28787230e3e 0x1b843d4824d0fe2 0x180c36080a1068a)) (q (w 0x2ac00f40398386 0x141c38f87230386 0x98c0c4850f09ae 0x1fc43c5852704be) (w 0xcca00fc6030d82 0xea436c82450726 0xd7c18980eb0756 0x3d401c801f0dc2))))))) (q (q (q (q (q (q (w 0x77434686a30256 0x474034810501fe 0x91200fc7070da6 0x3ac33d83330756) (w 0xe541af8313068a 0xe401286e08073 0x41400f822f0e12 0x1a40ec87070d46)) (q (w 0xd4a00fc6d3023a 0xe622583c505de 0x1a617582ef06a9 0x476028803d0195) (w 0xe1a023c0471091 0xea4122418985ee 0x77622282928393 0xa4e07d883b0c11))) (q (q (w 0x214217bc3a1105d 0x6a40ab4345871e 0x9433943518362 0xd66050872086ab) (w 0xd3c0f084ed0f21 0xdb608f85a303c3 0xed417f82970c41 0x135c3af85c5018e)) (q (w 0x146c28e805100ae 0x1acc18081fd0e4a 0xbfc41e41fd849e 0x12141a8436f8766) (w 0x14bc28e826104be 0xa2c02b82a286a3 0xa5c29986070f76 0x15042be85c506de)))) (q (q (q (w 0x7f405380a306a2 0x1acc180866b0cc2 0x1dc07141fd849e 0x13b41db819d033e) (w 0x199c2e2801d06e6 0x197c32e824f06aa 0x15c11b428b8cea 0x1afc08e81a90e36)) (q (w 0x14bc28e84d904c2 0xd341a783490516 0x93c0fe810f096e 0xd7c332836d0cba) (w 0x197c33a812b0cc2 0x19bc1aa86670bd2 0x220c30c41fd8f96 0xc0c1da83770b06))) (q (q (w 0x15f42a0860b00ba 0x29c38d8484846f 0x6bc0d38157010e 0x97c35f85b30196) (w 0x14bc28e84d904c2 0x19842e5805d046e 0x93c09586730cd6 0x1a44342865d0cca)) (q (w 0x197c2f481fd0932 0x199c22386750ce6 0x22bc2bb408786aa 0xc04043864107a2) (w 0x190433781b50cde 0x47413941a7810e 0xaa406684510646 0xf4433085e900c2))))) (q (q (q (q (w 0x136432081b50602 0x164c3e6859b09e6 0x190418083d111ce 0x19bc0d388af010e) (w 0xa741cb8344810f 0x7430584070812 0x197c33980870932 0xb4418740878cd2)) (q (w 0x47608283bd077e 0x69e12982550469 0x1c420d7c3ab0391 0x7261d080ab0b4e) (w 0x5ea0fec44b0491 0x3941da4235848a 0x304227835c81cb 0x15c02885e2846f))) (q (q (w 0x69e12781a68493 0x111c1af831306a5 0xa2e217891c84e7 0xc3e1d483ab10a1) (w 0x806220820106b9 0xeba0c7c18f0929 0x8221a2c3a305ea 0x2ee22781d30176)) (q (w 0x9c216cc09b05b1 0x9cc46380eb00da 0x1dbc285865c86a3 0x116c1d885710e96) (w 0xb621a9c65f010e 0x19a41a98399118e 0x2e413842d986ee 0x182c13988c701d6)))) (q (q (q (w 0x1e3419b8281061e 0xd4205cc31305b2 0x22a437e8333035e 0x19c4189860b0172) (w 0x3ae1c688028173 0x2e605c835f0ce1 0x19d2139c2810f69 0xd4437e40b98172)) (q (w 0xb66189835f1152 0xcd2187c24f117d 0x67420743378c72 0xb4169828286a3) (w 0x5d61d08174805b 0x7aa169c31d0f7d 0x172218ec1cb042a 0x1c6038831d00ea))) (q (q (w 0x8743a1806d0b91 0x113403884430432 0x24c0f740718396 0x59408383bd0302) (w 0x1c400b81cb0246 0x72c036820880eb 0x77a036c44d00ea 0x1b41838165016e)) (q (w 0x5e0e5801700e2 0x1b608588cf0281 0x7bc0b2831f0bbd 0x20c446783ef0572) (w 0x1c6005810b077a 0x1d607780130f09 0x8ec0b241418c76 0x9fc18381ef07f6)))))) (q (q (q (q (q (w 0x1c41df83bd119e 0x3c409382710216 0x11341e383c50fd6 0xc1a038c0170396) (w 0x6060e58107119e 0x113409384d30b41 0x87c35d41df8396 0x71c1dd82098842)) (q (w 0x77c13882b704de 0x1b40388017089a 0x87c31b406d8396 0x18cc1de81df8842) (w 0x1c403680ef0026 0x9140bd801480db 0x83410e8443062a 0x72c1e188310092))) (q (q (w 0xd0416d889502ca 0x1c6203844d00da 0x9ba106c1270981 0x83210cc3bf0b2e) (w 0x49c10c8421043e 0xd0400b80710796 0x1f0c1dd844d00da 0x1c41e581270432)) (q (w 0x11340368341002e 0x9c4085821880e3 0x5c1e383c5024e 0x836226806d0682) (w 0x42c15cc2650af5 0x12403343078432 0x72c18381270b42 0x11340368341002e)))) (q (q (q (w 0x1261068071041a 0x9c41dd82090789 0x864183810b0f86 0xf1a033c44d002e) (w 0x4c319834303be 0x19e226806701e2 0x1b622682911245 0x4411d840707f5)) (q (w 0x1f0c13f81ef077a 0x15ea018c26f0062 0xeec085815d0412 0x5944338031077e) (w 0xf1418881230302 0x5c0e5844d0796 0xc6024806d00ce 0x48c362847f07f5))) (q (q (w 0x219c18c81650886 0x233c13f81ef0022 0x9c408583bf077a 0x5c0e5844d0302) (w 0xc4146806d00ce 0x20c46940178092 0x5c007c00f01de 0x5e024806d00ce)) (q (w 0x207a009c0130c65 0x57c20740318632 0x24c04c82b88093 0x17cc00185f480cf) (w 0x193c47386e680e3 0x24e12283ba8107 0xfac1dd82cf11a1 0xf1c08d855881df))))) (q (q (q (q (w 0x40c46788ff116e 0x7ac0e7826481e3 0x18d2091c1f10216 0x16d41d883b306f6) (w 0x7e40c681fa82bb 0x9740b684728303 0x644436416d8462 0xc54075418d8e22)) (q (w 0x64621b896c81d7 0x13a01cc28d0071 0xa1c15e404f87aa 0x77e10585a88397) (w 0x16a104c1b311f5 0x1134115405b8366 0x9e13380268367 0x220b5c51f02d5))) (q (q (w 0x217c15840098bde 0x1ca413a832308ee 0x64c025420b845e 0xae20c9c42b078e) (w 0x40c4ae420d8022 0xe940c742198eda 0x53a0c7c58d055a 0x3c41de802b0846)) (q (w 0x3c63b681030432 0x1f620c7c929031d 0x14bc1c0845b02da 0x8ae2de87290b8a) (w 0x33406580a71295 0x20f415682490477 0xbec27a42658746 0x181c31080c684cf)))) (q (q (q (w 0xab411d805700a2 0xdfc1bc838109f2 0x12cc4a58906850f 0x8ee11d805700a2) (w 0x83e108820f03f1 0x5ec00a828f04a1 0x25446f4211888a 0x40c059819284a3)) (q (w 0xeec1de844b0216 0x64e124829e8167 0xa3e0e8893302c9 0xac61e383fd1239) (w 0x5d20d9c11f0365 0xaf626784d90afa 0x2124157800b101d 0x119438242cf838e))) (q (q (w 0xc7624e821e8623 0x11a18fc11d0431 0x112c1d4835d046e 0xc340c443238632) (w 0xd4e030870a8687 0x5be063816f0199 0x19920c6c3a10319 0x241205cc3810172)) (q (w 0x3d427f43558742 0x1fa409e8901021e 0x71a1b6c0610f9a 0x4ec4b4436f850a) (w 0x14412484af02d6 0x1ca406380cb0102 0x15f42b9852f09b2 0x2e404340819072))))))))) (q (q (q (q (q (q (q (q (w 0x14bc18740b98cd2 0x1dc40c6413b8b8a 0x1d7c0ba416b81f6 0x23620bac5250a5a) (w 0xdb42c9413b8276 0x741fe88e7031b 0xc3e1e881b50602 0x1edc0118117026d)) (q (w 0x139c1aa816f02d6 0x39c32040018002 0x13e431282490002 0xecc17a82ad09ee) (w 0x13cc3e3875f03ea 0xdec1c1852f09b2 0x21ac2e285bf0b86 0x197400e83fd0c56))) (q (q (w 0x19d422d83550742 0x1984335860b0cce 0x197c33485e9010e 0x19a418488408003) (w 0x6a011c0870cca 0x1e0405d81bf0052 0x6e30580c1023e 0x8ac39485011229)) (q (w 0x2ee2c2845b0b7a 0x245411880590b95 0x19ac41d80bb0926 0xd7c33280b90cc2) (w 0x19a4043845b0f96 0x220a05cc65f0c82 0x21442ba83230f9a 0xb0417d827704ce)))) (q (q (q (w 0x1f2c1af86650cd2 0x8c32080610172 0xff42f487cb06be 0x7f42088669003a) (w 0x1afc13382648173 0x170c28e84d90ebe 0x1974127891d0b8a 0x116c32f86610cd6)) (q (w 0x39e334839d010e 0x39c036801b0171 0x8c334801d07fa 0x17a43e5835f0cca) (w 0x741fe80e7063a 0x19a423786750046 0xd7c33285e9010e 0x982000c7cb0002))) (q (q (w 0x181c14f81a9049a 0x14bc17980210102 0x15cc394845f0afa 0xb14238401b9072) (w 0xaa2011c383075e 0x992040c2fb04ee 0x24cc4b540878d7e 0x29c4b740b988d6)) (q (w 0x6000867081cf 0x7c208bc46b0445 0x11c1ae41378d62 0xc4c1838291024a) (w 0x150a009c44b0026 0x97444482e10826 0x149c2db87110926 0x141c3c584bf0e96))))) (q (q (q (q (w 0x5ae4158838824b 0xc9a0b7c0170001 0x25415c41bf8702 0x22430640958136) (w 0x88e303883c83eb 0x143a115c6850c99 0x1dc0f1879d0116 0x120425684430382)) (q (w 0x22e00083f508f2 0x190a0c6c18d1149 0xf6c012425d861e 0xaa63e5835f0cfe) (w 0x57c0ebc1d70061 0x21241c584ed095a 0xbf4495800d0016 0x103c0ac88ee8017))) (q (q (w 0x2e00582af07ea 0x8140c880ef0e69 0x12043ed878e81df 0x7542ae419186ee) (w 0x15fc18d84430116 0xefc23c80f5020a 0x19f449b860f0776 0x129410286870602)) (q (w 0x7441484990016 0xaa417e84450f96 0x52c06983dc8117 0xa0c47b80df0056) (w 0x8141fa84830772 0x65403142f3805a 0x22c17988070236 0xc0410284a50322)))) (q (q (q (w 0x20a424c86870016 0x743078445126e 0x1f2c15482fd0cfa 0x1a3c12e86868017) (w 0xaa417e85eb0932 0x1a1a005c00b0cee 0x114a031c677061e 0x2e34084450016)) (q (w 0x4045c5550bd5 0x108433b83bd0206 0x1a0400e800b0d16 0x22c33b41919052) (w 0x86400086810d16 0x2c33e8191023a 0x40e088ea8117 0x3d408180b90886))) (q (q (w 0xef404984bf065a 0x101c21085c50776 0x1114346849d0c56 0xff4005868b0c1e) (w 0xd7c33f8681003a 0x22e33b87cb0116 0x20a205cc12904c5 0x18c2f5408b8116)) (q (w 0x18e04586430d02 0x19dc11781350b99 0x1714297808b0c86 0x400e83fd0c56) (w 0x1a04005868b0d1a 0x19f42aa8676823b 0x47433f835f0bd6 0x2c34587cb0002)))))) (q (q (q (q (q (w 0x34c397411d8d02 0x1bc03e82390253 0x219c256817b04ea 0x102444a8165039a) (w 0x19f40308063080e 0x183c222835f0bd6 0x190c340801d0f96 0x21aa031c11d0116)) (q (w 0x741fe868d0742 0x18e031867f0d02 0x1a2c031845b0d19 0x33c2dd40638016) (w 0x741fe830107a2 0x5940e681ea819f 0x1a1c20488950ab2 0x17043e68595019e))) (q (q (w 0x184346862b0b7e 0xd7c04e85eb0cfe 0x183c03183810cfa 0xff4005868b0f96) (w 0x22c3218681003a 0x23c136400b823a 0x185417a82f880c7 0x151a045c0fb0526)) (q (w 0x99c361808b044e 0x1e2c296857d124e 0x33426884d709b2 0xb8a045c0610112) (w 0x63c493890f01f6 0xbec3c5874b0a5a 0x134426784d7057a 0xe8403080cd05f2)))) (q (q (q (w 0x3ec49d8078823b 0x1d7c2da818e80f3 0x149429681750e96 0x1fc25784b300f2) (w 0xe840b1811d010a 0x22c368835f0dbe 0x1b7a0bac6f70d7a 0x1f43e1811d00da)) (q (w 0xc541c6833504a2 0x5d404586d10126 0x1af4203841107fa 0xeec1de87090dee) (w 0x400e88290842 0x6ca08ec659002e 0x4742858175851e 0x47616d81410c02))) (q (q (w 0x87c212847502e9 0x9ac44f414185b6 0x1f0c1238175824e 0x40e081d302fa) (w 0x137a0bec0f5002e 0x21942924191888a 0x2dc10382470ec2 0x116c0be819104de)) (q (w 0xeec1de8033003e 0x741fe84450842 0x2de00b80010aaa 0x20a20bec2d30031) (w 0xd7c1a040b7816e 0x11142aa80b70c3e 0x171a05bc0170002 0x18ac2e2852f026a))))) (q (q (q (q (w 0x411785e70c06 0x1642e341918efe 0x411783810bce 0x2dc00b83fd0322) (w 0x142c08e801d0282 0x2de187864c80b3 0x21642c8820b10b5 0xe040da822f0226)) (q (w 0x164213411d8be6 0x646157840e80b3 0x142c2d181e10839 0xf0c0f041b3823e) (w 0x23941a580f283c3 0xef43a480f388f2 0xd8403688290f86 0x5c495800d0f96))) (q (q (w 0x3ca0f5c0590366 0x8040f583bb07ee 0xf2c0e382af05de 0x1f2c414836103c2) (w 0x2c02c801d088a 0x2de0d980b681e7 0x120417480dd0571 0x103c0ac88ef08f2)) (q (w 0x1a1403683130072 0x111400b81b306be 0x17d405b86da8073 0xe400b8059004a) (w 0x2c02c801d01e6 0xe6005805900c6 0x1f0c0e9831b11c9 0x20cc315405980da)))) (q (q (q (w 0xf7c02c86950616 0xcc141815b0566 0xeec1de88ef04ea 0x741fe88290842) (w 0x1a841c080170d46 0x142a019c6930d22 0x222c2e740638282 0x18ac1d085c30ebe)) (q (w 0x741fe835f0d2a 0x1f2c351808f0d42 0xe400e80630066 0x165406740338016) (w 0x1b62df85c10f9a 0x184036862b0d45 0x741fe81b30c8a 0x5c01286a10d3a))) (q (q (w 0x64400e40b78bda 0x5cc2178766819f 0x203c1c082750212 0xc0434986a10fbe) (w 0xb7c49540f38d3a 0x1a7432283d101e6 0x105c429859a81e7 0x33c07988ef07c2)) (q (w 0x1a4c044801d07fa 0xf4400b80010602 0x6cc32280610d3a 0x142443a40cf8bda) (w 0x71c1f08285082e 0x33c0ac840d11de 0x6cc180864507a2 0x741fe8017088a))))))) (q (q (q (q (q (q (w 0x2c01985ed0d3a 0xd7c28540cf8072 0x2c05b8695019e 0x822019c0330072) (w 0x1b1c2eb808907a2 0x193c37386970bee 0x3d40bf810d005e 0x5c00083bb077e)) (q (w 0xe613f8010805f 0x1841e882410951 0x1b9c34b85f7036a 0xf1408782850c9e) (w 0xbc13a8445078e 0xc340c48082816f 0x17c4194832b045e 0x22435585390eb6))) (q (q (w 0x20e373864f07a2 0xca4195822f0685 0x12a4275875b0be2 0xa9414283cb021e) (w 0xdb42c980830162 0x6d4044806107a2 0x1b9c34b85f70d8e 0x11141af86ab0c9e)) (q (w 0x56427682948107 0x5c1de88ef00b2 0xb441ab87e680b3 0xff4041806900b2) (w 0xbc13a80c1016e 0x4222833d03fe 0xbe0058033002e 0xbc21380250da9)))) (q (q (q (w 0xbe0058033002e 0x36c093807b04dd 0xb6c0b2829903a2 0x1624070817480b3) (w 0x23c413c847b01be 0xa0443c805907de 0x1114198832f065a 0x175a02cc0170c4e)) (q (w 0x22242db852f026a 0x116c02c83bb07c2 0x193c34b86ed045e 0x1a4437580170002) (w 0x12fc49e81e480b3 0x8bc22d88890b6e 0x434b86ed0d8e 0xeec1df83e101ea))) (q (q (w 0x16434886eb002e 0x18426880cc80d3 0x8bc2fb893d0be2 0x9d432786970d8e) (w 0x5c000805900d2 0xbc3e586910dd6 0x6ca00bc0330016 0x2c00b889300c6)) (q (w 0x90c38780408017 0x20ec0c1401786e2 0x101c14683c8805f 0x1d843b887108067) (w 0x10e021856e80b3 0x9d40bd881903b9 0x1bb41c0806e80c7 0x1ddc07a83bf04ea))))) (q (q (q (q (w 0x2c301808900c2 0x180c044833a80d3 0x1a6034850f09ae 0x1b64006c00d03ad) (w 0x103447783f51256 0x24ba03dc15902be 0x13b42078849055e 0x77403d826d0107)) (q (w 0xc8400581f3088a 0x4ac034870909de 0x16cc2f0406983b2 0x3d43bb850f09ae) (w 0x180c044800b077a 0x934051819280f7 0x136413080c7019a 0x166c113822d0a5e))) (q (q (w 0x7cc002841b0172 0xf8403d40b78602 0x1bec0ee83fd016e 0x1bb430180890016) (w 0x6e42f0407b8d46 0x3ba03dc6a300f6 0x18fc2aa870910ba 0x1ec38186a30642)) (q (w 0x1bb430180690cb6 0x1bb4187870280d3 0x1bc03e812880f7 0x1b64031838102f6) (w 0x30c0e688670e12 0x7f4204855902ca 0x18fc222807b112a 0x180c0ee80610642)))) (q (q (q (w 0x1bb4034800109de 0x129400b40638d46 0x114c2778703093a 0x196c22280690002) (w 0x15ba00bc6a300c6 0x1be38784a7094a 0x55414880d10add 0x156411c83dd079a)) (q (w 0x13bc31f806f047e 0x11140348001002e 0x5e200bc0630cb6 0x8643b6868f0056) (w 0x1f2a031c44508a6 0x1a600b86d30662 0x1be0d087bd0721 0x51c026810f05d9))) (q (q (w 0x1c24117806f029e 0x1a8c0ec81c3004a 0x10a026c6030156 0x5dc1ee40438056) (w 0x73c021814b029e 0x40f681f1039a 0x111400f800b009a 0x1bf4370865b002e)) (q (w 0x10e00b86d300d2 0xe44391812d03f5 0x32c11784cf017a 0x9403080ab0e12) (w 0x10c00081c30c06 0x2c35186fd0dc2 0x13600b86d300d2 0x206442382c109ed)))))) (q (q (q (q (q (w 0x7bc00e889d044a 0x115c220831510ba 0x1bec0f98005066a 0x32c26b852d05ca) (w 0x7c30180ab00c2 0x5c36986fd0dc2 0x912037c4110016 0x7343df40b7880e)) (q (w 0x102405b889502ca 0xcb431f8445003a 0x1ec00b86d300de 0x1a4021804d0c06) (w 0x1f2a021c6a30dda 0x10c00b86d3065e 0x13621083bc8087 0x1a6189835f0665))) (q (q (w 0x5c00f8043077d 0x7e0dc80d8802f 0x4da021c46f0941 0x120c471406f8206) (w 0x1bc13d83bd0842 0x20a400e876d0206 0x1ee2f987cb0bee 0x171401e80ad0a91)) (q (w 0x93c46c883f01d2 0x70c30080170bda 0x17dc03d8001004a 0x7cc00282bb0bea) (w 0x1ee2f9812b0016 0x16b4087874b0561 0x2b622d88230f5a 0xc7a05bc22f00f5)))) (q (q (q (w 0x423785e501e2 0x46c36240b9816e 0x10c2fe809d01fa 0x111405b80010172) (w 0x89403780248087 0x1f2c03d86010bea 0x17b42f980430576 0x1b5437180ae8087)) (q (w 0xf4004407b8086 0x21f440081e30013 0x70c127851d097e 0x229c0468152807b) (w 0xf9c2de822f0eb6 0xc2c0f9800511b2 0x2c2f680170702 0x10c19080710c02))) (q (q (w 0x18a038c5f500f6 0x1ee03880430642 0x17ea046c03d0b89 0x46c01980af8cf6) (w 0x1264461829d07e2 0x17a05bc0710bca 0x19ec2fd880b01ea 0x1794112823d081a)) (q (w 0x3d404683728173 0x93c1fa880b0916 0xcf4207811b015e 0x2360e1824f0172) (w 0x200439185250305 0xa3427b84b7021e 0x17f400e808d05ae 0xde43008017016e))))) (q (q (q (q (w 0x7cc002838106fe 0x1ec00080710086 0x17dc1bb85f90016 0x11140568016811b) (w 0x1ec000822f0386 0x7da057c08d0016 0x260e181f90012 0x2de23481d511c9)) (q (w 0x2e62e2828b0649 0xf1c1fe803d0ab6 0x1f0c18d80b707ba 0x202c1dd80f504ea) (w 0xcf4005844507ea 0x234021807b0002 0x5c1028071094a 0x38a05ec0af0c02))) (q (q (w 0x125c03b80730732 0xf42fd85c50062 0x6740cf840d07fa 0x2dc1ee8165078e) (w 0x3d408285810636 0xcf402181f3088a 0x81403884a50002 0x2c2f28017049e)) (q (w 0x5940a483c68063 0x742fb403d87ba 0xc94217891d07fa 0x145428e875b0b8a) (w 0x57c37a810f1002 0x245c2c0802b007a 0x2f401883bf04ea 0x11142528205002e)))) (q (q (q (w 0x10c2f280710642 0x234005807b0002 0x2e2015c0af0c02 0x200428a851d0eb6) (w 0xae208802a8063 0x180401587510bf9 0xae2f68445015e 0x10e3a981510a85)) (q (w 0x2462038c40f0095 0xb8402140738386 0x230424983690596 0x171441187411112) (w 0x1422d80730b6e 0xcda021c22f03e6 0x17d41898377013a 0x1114206808280e7))) (q (q (w 0x171a03bc00b03e6 0x2c00b85e70276 0x17d42fb85ed0056 0x20e127801680f7) (w 0x472046c5ed0016 0x179c00e82bb07fa 0x17b42fb802b0002 0x21841df40af80f6)) (q (w 0x1644394875b0f06 0x6d400e83fd0226 0xe0401585e70bda 0x15e205cc5f70be6) (w 0x4e4020810f0522 0xf4405c80f50216 0xff4089859b09e6 0x17b42fb81b5003a)))))))) (q (q (q (q (q (q (w 0x4c01585e700f6 0x1ec015800b03e6 0x17f4057807b01a2 0xe0403985f28027) (w 0xd143fc84f68083 0x8d413a85f30176 0x1d6c3af82c102f6 0x219c2de85c30bf6)) (q (w 0x1040b28493039a 0x444a83fd0812 0x179c021801d03fa 0x14222845b0bf2) (w 0x2c01585e503e6 0xcf42f685f708de 0x4c046841100f6 0x93c0f34013802e))) (q (q (w 0x5c2f384990bfa 0xff4005802b0bda 0x180441485f7003a 0x4407c40138026) (w 0x101c12282108023 0x6400a820c8057 0x6e1c0801a8033 0x4c36d830f0d29)) (q (w 0x42c01c83be8083 0x10e1ff87588073 0x1d62039c2ff1025 0x8ec13282ad05ea) (w 0x1ee35981f3000a 0x125c13081ab0525 0x135c3a5852d068e 0x93c0f98005099e)))) (q (q (q (w 0x194c051807a811b 0x1f9a03dc24f011a 0x23605983ed01aa 0x1b9c1e881b50f71) (w 0x65c0cc80e3011a 0xd3c1a6824f021e 0x7741e3804b0716 0x2c0f98445057e)) (q (w 0x4031864f00c2 0xb3a025c0130f96 0x13c442582a5050a 0xef413a80f51202) (w 0x164c20c83e10776 0x1b9c1e881b506da 0x18400581f3088a 0x2361fe80130c9e))) (q (q (w 0x156406987730e5d 0x1f9c2e2817b09b2 0x116c0e68867123a 0x7f4204801702ca) (w 0x12c1fe808d112a 0x189c00584450dd6 0x4031864f00c2 0xdbc152404b8026)) (q (w 0xa0c27882af1096 0x9d407a810b027e 0x422283bb077a 0x772046c01300c2) (w 0xf8420c83fd1036 0xdb42948593011a 0x9b437383d1036a 0x18c34b864f0096))))) (q (q (q (q (w 0x4009800b097a 0x18e3f987248097 0x1afc3e287890ef5 0x147426c87b701f6) (w 0x93c0f980050a5e 0x93c02d85d6811b 0x2ac34b864f002e 0x2c009835f0daa)) (q (w 0x4ba02dc7cb0096 0x1db4081896b042e 0x16c037c89500de 0x1b9c3138001088a) (w 0x202dc7cb0096 0x128402580af87b6 0x69c24a404b80b6 0xe74156405b88b6))) (q (q (w 0x11c41f2805b0746 0x1ca43a5823b0122 0x15cc2b884d90eb6 0x14386872b0afa) (w 0xe0422d830103e6 0x2c164801680b7 0x5a048c04b0026 0x194c322865906aa)) (q (w 0x41ed8091099e 0xcf41b0800b0156 0x24602587cb0026 0x114c1a0806f0939) (w 0xcf41b083db088a 0x1be04880010f96 0xc540e680db022d 0x1024015855902ca)))) (q (q (q (w 0x188c44a801d0eba 0x2c0f9844506be 0xae02587cb0002 0xfe406686f90921) (w 0x1164397839900fa 0xff422180db06ba 0x7f400a82110ab2 0x22540b281cd10ce)) (q (w 0x11c00e84090002 0x1f2c00983610522 0x111400581f30096 0x11c21e8552808f) (w 0x1bc01581cd0ab2 0x1024000889502ca 0x1332023c04b003a 0xd241a7827101b6))) (q (q (w 0x219c01c80471092 0x7cc2228165039a 0x7f400088950016 0x1f2c037802b06c2) (w 0x3c025801d0812 0x55a007c06f0056 0x6a40d88415068e 0x14bc3e6881b1102)) (q (w 0xab42be857504ee 0x8ec41c816b0a6a 0x1acc0f98005050e 0xae12782970602) (w 0x83c24280a70229 0x6c4156861509ce 0x206c12f82670352 0x135c26c852d0afa)))))) (w 0x1c8c3a582970056 0x93c35981f3000a 0x57 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,16979255381),(2,1491011),(3,140754468946125),(4,767548819398283230912360677397),(5,2039862),(6,626472016896950999264666222725),(7,9187564020682432962612),(8,8043730788922128744582),(9,2039832),(10,119860593524871),(11,2039934),(12,131956026753228),(13,2535581006945450569915762968289305),(14,16712056929),(15,34155733495845923638968337),(16,1589821251701121029),(17,114860939934234693262360653),(18,16980017239),(19,51177002013390943920313896783812116486),(20,96768366002309),(21,37726427279722869759103646426877729859720666480665),(22,14228693133),(23,53171695977222787670108087562583679029),(24,2576138394280835031411292843188262),(25,132505581248678),(29,7748194942845528129706708777156652),(30,74355800869807169845084296),(32,9187559530272180060201),(33,38387564173825980926386238),(34,117661570228361),(36,131957436039355),(37,16710893620),(38,141303419363492),(39,4132570614954423861292),(41,28412966764657727445843988),(42,1261037035473543173),(44,4686035996357056512053),(45,2576175538829649039662823095304217),(47,2398355985748044693540),(49,40878264097695866566059376236701097992),(50,16643203081),(51,131953543258246),(52,1121517267924459716),(53,12544200348019135275027),(54,14131327418897648656392),(55,16710819892),(56,9076879061437581213864),(57,479136350120297424051801881389138249302020),(58,2072739),(59,626472924366187062018734194856),(60,122113314269300151913193513),(61,21103725760614549082009646155816050713),(64,99135754568062822179479577),(65,136893560250423),(67,28319716500495094961846065574789913801992484347929),(69,2576128492271678013880180729520153),(70,71947041447395284874866511582423490585),(71,1139547611097374817),(73,129757003555022),(74,131955690741894),(79,1261037034399662085),(82,1071974372884136070),(84,1139509667610140697),(86,609104887335280245057926914098),(87,16980287540),(88,12101573063096387575833),(90,15839428812),(91,1139547609016787091),(98,14942245541958624911366),(104,14429888659),(109,135254024609947),(110,120960776315013),(114,3579082725447514112020),(115,1261038133911388167),(116,38386973832963681350492182),(117,137453853434069),(118,122113314206249757130080309),(123,11363757328498919055401),(125,1441221704109383721),(126,99517480640660),(136,540419908405385789073630399235132445892629),(140,14905446628856175190060),(145,846776245681176689),(146,28226666638434625639941372714866884813253333393452),(161,3514711),(162,307041169708493863709275947074),(174,7139717697535322645810782765695020),(176,4686035995257544867895),(177,51682885181447),(178,102266259734690),(180,11807303351597028188180),(182,114859759342613973703311405),(183,1499188),(184,11363685274753373192237),(189,16174915780),(190,9076725937951074566291),(192,93702597953374572236685318),(193,122113314269304002955452469),(198,616528295777275614080832708633),(199,8276168942867422884366883184279618),(209,15089733919008555704326),(215,122609976647877),(223,12544348973407935283220),(227,135256038031558),(228,38388006895679900456771609),(229,53332153065494),(237,139104932995253),(239,14648255077280829849604),(243,4169459609948045951017),(250,4612122914324513988633),(254,16174997711),(255,7181353014),(257,1261054628464893974),(258,16979959977),(272,1679524),(273,21103644608692608973194863281422131204),(277,9445854479155769032744),(282,1085487371259592909),(283,999917328870719671),(285,15090697706923750776857),(286,139100905914530),(290,119861063303365),(292,1787965337627672585),(299,1157564209300938900),(300,238048629997616),(301,131404458836150),(307,193520556744781),(308,116553869893641),(310,139104932995284),(311,887298196832829572),(313,990910129816895621),(321,116561924366468),(331,14093884491595690663998),(332,8892154896828954067094),(333,9335169525961855828156),(335,1783483730447679532),(336,38387564029689350561570836),(342,15053020595190753755202),(346,3481897),(347,932334193106534532),(348,131951194325124),(349,16711868629),(353,7896134314484145922214),(356,15237582615368918556697),(358,14295670917),(359,76171403514786375196393640),(362,11363577184513824161817),(364,9187478468785342161058),(366,14094897809210108289103),(369,1842030525603495980),(379,4686035998008136097852),(391,9186987508795925930009),(392,138546787311701),(413,153934379556884),(415,4611978786491718869014),(418,1585336894333091919),(419,1720444884026351671),(424,131957436039359),(425,3579091739244912386068),(426,38388006895679900658098201),(428,5571385128606559838216),(429,309521886228302930912586989648),(440,16980025491),(453,119311240388807),(480,139104395755684),(493,16980287669),(494,102266125492391),(500,123314344747336099095494722),(505,104465886789767),(508,11274493961),(519,131957436039342),(532,1153054011597119655),(538,18610368442077862137924355328336510980),(540,12148162693),(548,1400689311288639550),(573,14295687315),(583,2810167),(592,16913473649),(594,14429790343),(597,2398355985746165399560),(599,1823994134176776196),(603,16711729318),(604,10330568524684251570196),(607,3547445),(611,136354408882380),(612,2629943),(619,3514649),(620,3547417),(622,1769972931565568044),(626,1153060607593136290),(630,131957435981998),(636,14610298737421724516418),(642,38385793119740276307787798),(648,135255902707751),(654,3547447),(656,74962477587087005037723798),(663,3547457),(671,3579082725447514095624),(673,277331515939624790701357154348),(674,999903580948422798),(677,3318109),(682,4612122914324849532953),(688,4612235510914550038588),(691,119860593524800),(693,1135026966690889852),(714,3481969),(715,14295531653),(718,1720444882952609847),(719,136354073264332),(729,153933305774097),(732,4685968442362645954608),(748,16643776599),(753,1787965337157812228),(760,15384967400829514850324),(771,14647012062339038109700),(772,1819512527466643500),(776,25994340335139282386731012),(778,262470492037476332793191841836),(779,1720444883154198590),(782,14905446628855839596585),(788,2576128490155799620174094440783916),(789,14093884498193632993367),(791,1441214007528095785),(804,1130507972356915350),(809,153934379556886),(829,16980336855),(851,1010197459362789713817104908354),(854,4686035998008270356542),(857,572010485097603134),(861,136349240836228),(863,1396149973036507155),(865,1585336894333083733),(866,135256104886438),(869,14094708658021262041135),(890,135256037769382),(905,38386973832974677137874969),(910,11363577188362450542617),(913,3383607),(914,2287643984011888607240),(915,3136225745947647483926),(916,3416445),(917,4612235510914415722556),(919,923346238124015764),(930,1396149973036736534),(931,193520556802065),(932,16979959972),(933,3383679),(937,277332120402534598015944507438),(938,37782510954696409709248534),(939,3137889),(940,4685968444013859700798),(941,3416405),(943,3514721),(944,1441220604597878837),(947,6051095073206538248212),(949,1153060609606779061),(952,3137857),(955,11363577185613537116185),(964,1261054627659587589),(965,3416373),(967,3579082728199984545812),(971,3514709),(974,9335052421375286984858),(975,25692072022796618007199769),(983,11437553318590417354790),(986,990910129817288852),(987,1441221708136063035),(989,32039855016569794759639046),(994,1261038134985170951),(997,2040024),(998,3449161),(1002,11474446838077608960055),(1003,38387896201690914952200230),(1008,990910129816895557),(1019,4462662491399397460933783316537352),(1022,999903581216817175),(1024,11437553318590417379366),(1027,9335115471767049961634),(1030,1711458026743873628),(1032,3481929),(1034,3449113),(1035,1396149973036736550),(1037,1441221704109449264),(1040,2629913),(1041,1711437685778513980),(1044,2097401),(1045,194068164886588),(1046,3579091739246523301948),(1050,4612235516959917588540),(1051,2398355985748044693524),(1052,193521630584924),(1053,122408425186410819356295234),(1054,119688342092277903713206338),(1057,3579091732646768836616),(1058,28412966809694825110355993),(1075,1108005919286321330),(1076,1648379043718479921),(1078,1720444885033402462),(1085,1837515932202229766),(1086,11437553318590417379350),(1087,77380587498732848476881044),(1092,14020088513050138124341),(1093,193520556818449),(1095,990912328840544404),(1098,16174719149),(1104,16510730375),(1113,131957436039345),(1117,2398355985748178911254),(1122,9076798002144061571207),(1124,130855709491334),(1126,1108007568553951367),(1127,14228422805),(1128,16980517028),(1131,153933305790481),(1133,1153060607593439420),(1134,1130525566757953671),(1136,93696436884977388666396697),(1138,137455665299634),(1143,129754453082280),(1146,4686036005155297280085),(1148,15237433991081979469849),(1150,15089914069593136472110),(1154,38388006882169101775986713),(1155,1261038133911388179),(1156,1396149973305188390),(1161,32038674249289998237229062),(1162,14905541226988472623148),(1165,111229919670200760267186217),(1166,14093884496544365289527),(1173,9335007376580302667908),(1176,16174653604),(1181,14905446628856040955950),(1185,135254292873353),(1188,105015642783906),(1193,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599016 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8ec13386a70765 0xc0401584cf0ae2 0x194432586550d66 0xae12781f3000a) (w 0x8ec3e2887b0545 0x15f42ba84d90f9a 0xaac13382fb04ee 0xff437786cd00f6)) (q (w 0xac030801d061e 0x2c0f98013000a 0x634009402b8096 0x12c00e83fd07a2) (w 0xe40db85ce8073 0xf6c01586450d3a 0x20ea015c00108de 0xe041ad860907c6))) (q (q (w 0x6940d6886d068e 0xe4036869307fa 0xd7c18083d1003a 0x1a5434e806108b6) (w 0x1434c86450d42 0x2c0f980130f96 0x1d5c48e40398096 0x1b3403d845b04ce)) (q (w 0xd7c1fe86ef0e02 0x1f2c020801d061e 0x4c02580390016 0xd7c02d864a8073) (w 0x193432886590caa 0x1f2c007802b0072 0x2c009806f0096 0x7cc002801a801f)))) (q (q (q (w 0x10618780128037 0x72007c00f002d 0x114c0258103009a 0x3c023c4450002) (w 0x19c2528360809b 0xdc415c405b813a 0x534022849d0522 0x65420680290796)) (q (w 0x7402d80fd0236 0x114c02587cb008b 0x13400784450002 0x114c0238044801f) (w 0x12c3e58001088a 0x11e00e804a808b 0xe4167849d0455 0xfe439280ab0056))) (q (q (w 0x5c27686f5021e 0x91c2228047033a 0x7cc0098045001e 0xb04043402b8016) (w 0x17142b3851d09b2 0x23d424981cd10ce 0x1a4c1fe825b0d66 0xd7c0fe801d08b6)) (q (w 0x1a640ed86950d42 0x1f2c0008005088a 0x7cc00982470096 0x3c015800b002e) (w 0x11e397817a8073 0x13618a831906c1 0x460be80150021 0x11c03e83f90199))))) (q (q (q (q (w 0x1114472804d0022 0x11401580130f96 0x87410a8001039a 0x171426c800f0436) (w 0xff4203825b123a 0x3c015800b03e6 0x7400b845b0072 0x4447240158096)) (q (w 0x73410e88670582 0x1b441fe825b00f6 0x1b7c1af81fd003a 0x422286590dee) (w 0x4c022800f0f96 0xe4015800b03e6 0x76c00a804b002e 0x1962008c02b0002))) (q (q (w 0x23e41ed84cf0ca6 0x2ac1d081c906c2 0x11400b8011067a 0x4c005800f048e) (w 0x3e02587cb0002 0x1ff2006c00d1255 0x70c40b81fb048e 0x1b2c09889128023)) (q (w 0x89c40d80cd045a 0x70c12787af04be 0xae2408828802b 0x22cc0e3819b0585) (w 0xc5c05b4039881e 0x12dc0b28121056e 0x41401c82eb081a 0x1a54187864d040a)))) (q (q (q (w 0x1b6c00e8623088a 0x2a41b086d5011e 0xe6009800f03b2 0x48440880b10c99) (w 0x2dc008826f0a32 0x12dc0b2810f01b6 0xbbc17582f1081a 0x74311800b088a)) (q (w 0x1b5404786db0602 0x4c00781d90152 0xcb413a87490b2e 0x461b08039077e) (w 0x2a432680410d29 0x116009800f03b2 0x1241ee89430079 0xe43a48011008a))) (q (q (w 0x1b5400e808f0db6 0x2a4222862306c2 0x46009800f03b2 0xd3c1a685450571) (w 0xe3c1cb80188073 0x441af826c807b 0x67c0148038808b 0x23244598351038e)) (q (w 0x81425283dd02ca 0x440228075088a 0x3600680188073 0xfd4477815900e1) (w 0x7cc2228039001a 0xd7c00781d90016 0x1c2006c0450022 0x57c00581f3088a)))))) (q (q (q (q (q (w 0xd3401e83748073 0x111418c80db038e 0x44022800d08d2 0x9bc18d80b6807b) (w 0xfd411083bb020a 0xe4252803d0032 0x11403a8011001a 0x8f406980de801b)) (q (w 0xfdc03a819b02ca 0xb446782af016a 0xc6c15c8105077e 0xf1403b84b7094a) (w 0x441af84450716 0x114006800f03b2 0xd7c15780b50056 0x9a200cc011001a))) (q (q (w 0x135c06380cb0112 0xd7405081fb0a36 0xf1408782ef0032 0x1114006838b096e) (w 0x4c005800f0386 0x1d62006c01106be 0xa7c17a80118806 0xba00cc83d09f2)) (q (w 0x27c42184d70a5a 0x1400c86070492 0xc04051824f03e6 0xae11388368033) (w 0x43c48981850de9 0x135c2938014805b 0x343e540158e96 0x116c3ea887c801b)))) (q (q (q (w 0x1e2c3918014805f 0xd7200ac5070a1e 0x1341d480290786 0xef4141856b0846) (w 0x1ddc07a83bf0442 0x2840538659002a 0x5c12787270116 0x7cc0028445080e)) (q (w 0x1b4404486f70016 0x743e5800f001a 0xdfc01840158026 0xe8c01680190f76) (w 0x1d6405180a7044e 0xa8439386b30f3e 0x70c2228017049e 0x4c00780890016))) (q (q (w 0x5438080410602 0x1b4400e83fd0d42 0x5600686f70576 0xd141b582770c51) (w 0x21b424981bf0656 0x143c3a587970ebe 0x1d9c07a81e30a0e 0x7d4119801708b6)) (q (w 0x7cc002801d07fa 0xe04044800b0386 0x3c00985550d32 0xaec3494019802a) (w 0x108424e40198032 0x3d4041805e8053 0x3c0e18029077a 0x8bc414800d0016))))) (q (q (q (q (w 0x7400a800f0032 0x6615d86c6802b 0x49429385b702d9 0xe141be878b097e) (w 0x8bc0f980050e3a 0x2b400c824f08b6 0x1b8c34b822f002e 0x4c00581c3088a)) (q (w 0x54007800d0dd6 0x24743b88760802b 0xff400b845b049e 0x3c00686df003a) (w 0x1a5400a86d50016 0x3a43504015802a 0x342504019802e 0x3c00c86ea803b))) (q (q (w 0x4c00a80ab001a 0x123c0ef400d8016 0x7cc002829f0222 0x1a6425c80850156) (w 0x70c267850701ee 0x4c00a800b001e 0xe841aa82c9001a 0x540e4825504a6)) (q (w 0x660058013001a 0x1440ef848f0301 0x292014c0ab00ae 0x63c08783fd05ae) (w 0xa242e188450c56 0x77c2f18143006a 0x7cc00282e3053e 0x95412980ab067a)))) (q (q (q (w 0x116c2d680230392 0x1fc16485710742 0x5c42394023810a 0xa4064402d8466) (w 0x133c1d080ab0046 0xb426e84e1053e 0x116c16485ad0a0e 0x72412982550386)) (q (w 0x3c00c83550d32 0x7400a80130016 0xb2c4114019801a 0x62c39487531112) (w 0xbc28a83a5074e 0x8bc28288e1120a 0x2ac0f980050d2e 0x74005800f08b6))) (q (q (w 0x5c00c86e30026 0xcfa005c015001a 0x93c41b400d849e 0x147440b400f8386) (w 0x560d782d88027 0x200bc00b0cad 0x73c0004019813a 0x11741bd8560803b)) (q (w 0xa60f480008047 0x2016c1ed0001 0x264000402f83de 0xe604b80008063) (w 0x201ec1010001 0x40c0004041839a 0x11e0838000808b 0x2024c2430001))))))) (q (q (q (q (q (q (w 0x344000404b8ed6 0x14643f8000809b 0x202dc4390001 0xb34000405f86e2) (w 0x960ec802480db 0x2037c2570001 0x48c000406780ce 0x644a800080e3)) (q (w 0x1d6194843305a9 0xa9a03bc00b0d9d 0xc4203dc13d0a22 0x20ec0ae40038006) (w 0x9d407a80748107 0x1d604483bb077a 0x167a004c0890011 0x12bc03c40878016))) (q (q (w 0xfc308408b80aa 0x1160228016807f 0xb8a047c00b0dd1 0x97c131824b0356) (w 0x1d12048c0fb11fa 0x2c31b40978892 0x27600586ba8133 0x150a04fc2af0469)) (q (w 0xc1400f40a587a6 0x2a60de8016803f 0x5a01ec03d002d 0x47c00b40ad8236) (w 0x2ce07f80168163 0xefa00bc105002d 0xe8c1f440b5808a 0x246a05bc3b50766)))) (q (q (q (w 0x1ba437f829b0602 0x9f404d83388173 0x5c2cb409b8626 0x187408c8908802f) (w 0x2cc49840bb8356 0x2ce05983bc817b 0x12bc07640c387ee 0x32647e82ac818f)) (q (w 0x7cc00286bf018d 0x70401e802e818f 0x2fc0fc8067013a 0x231201ec04d0142) (w 0x1c2050c2b906ca 0x104433406780ce 0x12bc06289068083 0x1ed2038c1f3000a))) (q (q (w 0x24740ff40bf848a 0x201a062c3d907aa 0x24415640c38186 0xaa048c39d05f6) (w 0xe8c021402b838a 0x14bc25f81688087 0x97c26480088197 0x61c0094009849e)) (q (w 0x100c24b85b90b8a 0x30a009c24f0746 0x614061c09907d6 0x3462d985dc819f) (w 0x79413a80f50781 0x34e3c580890be2 0x185417182f5016d 0x1e2c296857d02d2))))) (q (q (q (q (w 0x34426884d709b2 0x22435c86f30496 0x97c0698526816f 0x15f40dd825881a7) (w 0x140c42183b300ba 0x185426e883b05ea 0xac069822d1276 0x1ae43798411016e)) (q (w 0x10fc245402b8112 0xde401585fe80bb 0xddc067870706fe 0x26004800e8057) (w 0x167c0608649000d 0x2405bc67b0d12 0xcf402183e911fa 0x1bfc18086b90de6))) (q (q (w 0x93c05b4009893e 0xf1c14683510012 0x127c27280ad0796 0xac22583770e0e) (w 0x127c27240098132 0x61400440438132 0x2c01583770086 0xae04284348013)) (q (w 0x15b41d988fd1055 0xe241d182f50026 0xaa009c24f028a 0x222c1168227030e) (w 0x1d7c12f826101a2 0x28c053852f09b2 0x25c3eb85c50b86 0x10441ce84610c2e)))) (q (q (q (w 0xd72015c24f0386 0x167c146806506b2 0x25e225867b098e 0x245406081670531) (w 0x2de04c86f304be 0x8b447e89150021 0x15f429780b1016e 0xbd42b6854b0766)) (q (w 0xc0c3fb40118746 0x1a2205bc5dd00ca 0x4c0a283890022 0x18a008c6b90de6) (w 0xcc2258065021e 0x19ec263859f051a 0x17fc3838313049e 0x102c173842a8027))) (q (q (w 0x304263859f06ba 0x30c1f580a90cf6 0x1a24019c44f0626 0x2436782c10026) (w 0xabc019401386ee 0xce1b383eb0126 0x1a22031c09f0b3d 0x4c008802b0066)) (q (w 0x17fc23783770e0e 0x1e72008c0090d9e 0xcd405f80d7069a 0xa341488095013a) (w 0x10c22580ad0796 0x1b3c1898011002e 0x26005800906ee 0x88a008c0bd0531)))))) (q (q (q (q (q (w 0x3c0068059010a 0x42006c22f049e 0x3434480b10182 0x26435c86f30bfe) (w 0x1c141c18707001f 0x26c2cf40118012 0xe6400f85dc8027 0xa34009809c803f)) (q (w 0x7c11b88cd01d6 0x11ec22783130c92 0x2ca009c0b10182 0x91c4a4883507c2) (w 0x3434480990026 0x1bcc2ff870708b6 0x1bfc367822f0d72 0x1c141c083830022))) (q (q (w 0x1a2004c00906ee 0x4603b8099002a 0x18a004c00b0011 0x9cc04e401383fa) (w 0x1f403f8611006a 0x205402a8653019a 0x5603086b9067a 0x1e407d81ab0105)) (q (w 0x14a42ba87b704c6 0x34344847b002a 0x1ae4379822f0e0e 0xe0c00886cf0bfe) (w 0x361bb80090702 0x461e880130dfd 0x25a00fc67b016e 0xe8c0a282c1058e)))) (q (q (q (w 0x1c1c00f839d075a 0x241bb867b0022 0xc4c19086b90de6 0x1d2008c00d0e0a) (w 0x89405c401f87d6 0x7c37f83d10c5e 0x1e2c3ad85950a5a 0xcec26884d509ae)) (q (w 0x1c1400886cf0112 0x17fc1bb8009001a 0x208419d40098016 0x24047400d84c2) (w 0x4600b809c8013 0x1a7a00bc44b1199 0x1ea004c00b0012 0x21a00fc2b51022))) (q (q (w 0x14fa015c393071a 0xce2ee80650606 0x15c257811901d9 0x32c06680e70146) (w 0x1364297830101ca 0x31a021c8390afa 0x1c1c127887d014e 0x15f4297851d010a)) (q (w 0x1a7c37f80431072 0x2437986b90dd2 0xcc37440438bfe 0x11ec00840558012) (w 0x60c3834011806a 0x21403f8011095e 0x15f4297868900aa 0x1ba434f86ff1072))))) (q (q (q (q (w 0x4600486f30d72 0xdc0358433004d 0x1e3c1018327019a 0x1d6c00886cf0112) (w 0x15f42b984d9097e 0x1bfc00483011072 0x17fc02186e90d3e 0x61c17d80c88023)) (q (w 0x97c40d83b5068a 0x14b42be88010c2e 0x135c26c87230e96 0xed2013c24f099e) (w 0x14b441e875f05f6 0x22ec12f882d0c0e 0x1d1c2ee4037849e 0x1b2c05389128087))) (q (q (w 0x1d2c40d887d1002 0x15f42b8852f0a3a 0xdc11682270086 0x2401380d1010a) (w 0x1c1c0e186b90de6 0xca01bc6e90d3e 0xfc15140558012 0x15d426c87cd11ae)) (q (w 0x1943a383030afa 0x1f8435c833d0bba 0xbec007403f872a 0x1c14117845b0e56) (w 0x1f4042807f007e 0x1ba434f800900aa 0xca007c707006e 0x2400786cf0112)))) (q (q (q (w 0x3e2ff80110dd2 0xed417a80910e0d 0x135c26c852d0afa 0x460308353019a) (w 0x1a7c35c86f30012 0xde00786e90bfe 0x22c296875f0085 0x1ae437980270f8a)) (q (w 0xed41a28090804f 0x5429485750762 0x1c1c013868908f6 0x1ae43798009072a) (w 0xbd42978090802b 0x208c39585610b6e 0x1c14383822f08b6 0x1ae43798009002a))) (q (q (w 0x17fc01b807f0d3e 0x4200ac00f0dd2 0x2404486b90de6 0x17fc00a86cf0d3e) (w 0x592004c00f0dd2 0x264403400f8132 0x561fe801e8023 0x1c12004c00b0011)) (q (w 0x7e00486dd004a 0x9600485d90db9 0x72c15681a300a5 0x2ac3aa838302c6) (w 0x1b7437986b90d12 0x2434f822f0046 0xfcc04e40238bfe 0xddc12380dd12a6)))))))) (q (q (q (q (q (w 0x2436e82f700b2 0x1554367847b045e 0x8c38385ff0d3e 0x1ba400f8363004a) (w 0x272004c00b0012 0x240204017802e 0xa040d78016803f 0x2c38240178626)) (q (w 0x14aa011c009015e 0x93c40d81e7002a 0x960b78688802b 0x7600e80390059) (w 0x2402680170169 0xd5438340178dba 0x1ba42ff80170046 0x76004801c802f))) (q (q (w 0x29200bc0170d3d 0xee400e4027858a 0x1b1445084290d76 0x7c447800f0812) (w 0x4009802b00da 0x11bc24d81fd0896 0x600480190046 0xc041e880610029)) (q (w 0x17fc2258707036a 0x1ba400086ff002e 0x1a7a000c6dd0d3e 0x4011870706aa) (w 0x2401286e90bfe 0xb7443440018016 0x97c30e8213068e 0x162c12780c51036)))) (q (q (q (w 0x21c1d580a0801f 0x14421b83f50062 0x124025829b11b6 0x24000804d0cf6) (w 0x206c0da800e8027 0xed41ce8026801f 0xab200ac2dd0762 0x1c1200bc6c30476)) (q (w 0x1b3c1c0801991a2 0x7600480450002 0x13a00fc7291019 0x16f440d891d0d96) (w 0xe8c00f85270a2a 0x93c11482310d5a 0x2422d804502c2 0x1c1c37f801d0d3e))) (q (q (w 0x2437f80450032 0xe643a5803a8033 0x237426781ab0956 0xd9419d800d00c2) (w 0x11c04e8011030a 0x1bc014805b00fa 0x1234245805d049e 0xfac024805f0e0e)) (q (w 0xe0400187050dba 0x1bcc00086cf06ee 0x54238400d8012 0x2342be85b70b8a) (w 0x1c1c22d81610462 0x3437980010d9e 0x1a2437f80050032 0x14b400740118bfe))))) (q (q (q (q (w 0x20ec26784d70e96 0xec41a28267002e 0x1674040883c801f 0x2ec30e85e30266) (w 0x206c35f87c500e2 0x147426c874b0f9a 0x15c42ba80210a5e 0x1c1c127800f0afa)) (q (w 0x1b3c00680110006 0x6437f86f30002 0x1a7c2ff80050d12 0xe040098704801b) (w 0x1c4c36e849f06ee 0x3e00086cf0d3e 0x1afc14b878900e5 0x1c8c3a588150ebe))) (q (q (w 0x1494294852d006a 0x93c40d86b300ce 0x43678005036a 0x17fc00684110de6) (w 0x1c1a002c0090d12 0xf4290400f801e 0x1c1c24f824f000e 0x436780030dba)) (q (w 0x2438280490d3e 0xbc21d843f0882 0x15f428e803300fa 0x1a24024800f1072) (w 0x17fc00683650822 0x2402280010e0a 0x12400287068007 0x2434f80030e0a)))) (q (w 0x1bcc00d869e8007 0x3400180010d9e 0x600585ff0d12 0x23a001c00902dd) (w 0x30002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h80 h92 h100 h114 h115 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2599016 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1381,Z2815,(R Z3938 u76 76)⟩,⟨Z463,(R u114 Z1758 114),Z3198,(R Z4056 u112 112)⟩,⟨Z923,(R u36 Z2028 36),Z3545,Z4163⟩,⟨(R u85 Z1111 85),Z2341,Z3774,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1493 85),Z2887,Z3997⟩,⟨Z512,(R (R u36 Z1839 36) u44 44),Z3317,(R Z4077 u96 96)⟩,⟨(R u115 Z972 115),Z2117,Z3602,(R u115 Z972 115)⟩,⟨Z1182,Z2388,Z3840,Z1182⟩⟩,⟨⟨(R u1 Z104 1),Z1544,(R u121 Z2944 121),Z4017⟩,⟨(R u79 Z557 79),Z1905,Z3341,(R Z4101 u127 127)⟩,⟨Z1016,(R (R Z2191 u44 44) u59 59),Z3660,Z1016⟩,⟨Z1235,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3884,Z1235⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u57 Z3117 57),Z4036⟩,⟨(R u80 (R u79 Z753 79) 80),(R u37 Z1972 37),Z3500,(R Z4132 u127 127)⟩,⟨(R u85 Z1068 85),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3719,(R u85 Z1068 85)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2753,(R (R Z3917 u72 72) u127 127),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1391 u92 92),(R u115 Z2839 115),Z3983⟩,⟨Z475,(R u36 Z1774 36),(R Z3207 u122 122),(R Z4062 u60 60)⟩,⟨(R u114 Z928 114),Z2064,Z3564,(R Z4167 u127 127)⟩,⟨(R u21 Z1131 21),(R Z2354 u14 14),Z3823,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1504,(R Z2907 u116 116),Z4005⟩,⟨Z521,(R (R u36 Z1844 36) u44 44),Z3321,Z4083⟩,⟨Z983,(R (R Z2141 u44 44) u58 58),Z3616,Z983⟩,⟨Z1191,(R u79 Z2421 79),Z3868,Z1191⟩⟩,⟨⟨(R u65 Z129 65),Z1554,(R u121 Z3029 121),Z4021⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1911 37),Z3424,Z4118⟩,⟨(R Z1038 u116 116),Z2198,Z3666,(R Z1038 u116 116)⟩,⟨(R u57 Z1251 57),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R Z3900 u72 72),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 (R u1 Z1672 1) 37),(R u121 Z3138 121),(R Z4041 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),Z3508,(R (R Z4138 u60 60) u112 112)⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3746,(R u21 Z1077 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2778 u50 50),(R Z3923 u76 76),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1452 21),Z2859,(R Z3987 u96 96)⟩,⟨(R Z484 u14 14),(R u115 Z1811 115),(R (R Z3232 u59 59) u64 64),(R Z4066 u96 96)⟩,⟨Z941,(R u57 Z2080 57),Z3570,Z941⟩,⟨(R u21 Z1144 21),Z2372,Z3827,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1515,(R u57 Z2925 57),Z4009⟩,⟨(R Z533 u15 15),(R u101 Z1890 101),Z3326,Z4092⟩,⟨Z995,Z2158,Z3620,Z995⟩,⟨Z1197,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3875,Z1197⟩⟩,⟨⟨(R u36 Z150 36),Z1562,(R (R Z3099 u116 116) u122 122),Z4028⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1937 101),Z3433,Z4122⟩,⟨(R u21 Z1044 21),Z2211,Z3707,(R u21 Z1044 21)⟩,⟨(R u121 Z1274 121),(R u36 Z2666 36),(R Z3904 u72 72),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 (R u65 Z1698 65) 101),(R (R Z3179 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),Z3514,Z4155⟩,⟨(R u21 Z1083 21),(R u101 Z2320 101),Z3758,(R u21 Z1083 21)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2793,(R Z3927 u76 76),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1482 85),(R Z2881 u64 64),Z3991⟩,⟨(R u78 Z502 78),(R u36 Z1825 36),Z3301,(R Z4073 u96 96)⟩,⟨Z967,(R u121 Z2102 121),Z3577,Z967⟩,⟨(R u85 Z1167 85),Z2382,Z3831,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u78 Z1532 78),(R u121 Z2937 121),Z4013⟩,⟨(R u79 Z551 79),(R u101 Z1895 101),Z3333,(R Z4097 u60 60)⟩,⟨(R Z1011 u28 28),(R Z2168 u122 122),Z3653,(R Z1011 u28 28)⟩,⟨Z1202,(R u114 Z2586 114),Z3880,Z1202⟩⟩,⟨⟨(R u36 Z157 36),(R u79 Z1596 79),Z3105,Z4032⟩,⟨(R u79 Z657 79),(R u37 Z1959 37),Z3439,Z4128⟩,⟨(R u85 Z1060 85),Z2220,Z3713,(R u85 Z1060 85)⟩,⟨Z1288,(R u37 (R u21 Z2720 21) 37),(R Z3913 u72 72),Z1288⟩⟩,⟨⟨(R u65 Z450 65),(R u36 Z1727 36),Z3186,Z4051⟩,⟨Z897,Z2019,Z3521,Z4159⟩,⟨(R u85 Z1106 85),Z2330,Z3762,(R u85 Z1106 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2799,(R Z3934 u76 76),(R (R Z1364 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1388 u92 92),Z2826,(R (R Z3939 u76 76) u127 127)⟩,⟨Z469,(R Z1760 u100 100),Z3199,Z4059⟩,⟨(R u114 Z924 114),(R u36 Z2029 36),Z3546,(R Z4164 u127 127)⟩,⟨Z1128,Z2343,Z3810,Z1128⟩⟩,⟨⟨(R u1 Z43 1),Z1496,Z2889,Z3998⟩,⟨Z515,(R (R u36 Z1840 36) u44 44),Z3318,(R (R Z4078 u96 96) u127 127)⟩,⟨(R u115 Z980 115),Z2135,Z3613,(R u115 Z980 115)⟩,⟨Z1187,Z2390,Z3854,Z1187⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1545 78),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4018⟩,⟨Z558,(R u37 Z1907 37),Z3412,(R Z4102 u127 127)⟩,⟨Z1018,(R (R Z2193 u44 44) u59 59),Z3661,Z1018⟩,⟨(R u57 Z1239 57),(R u115 Z2639 115),Z3885,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u57 Z3118 57),Z4037⟩,⟨(R u79 Z776 79),(R u37 Z1974 37),Z3501,(R Z4135 u112 112)⟩,⟨(R u85 Z1073 85),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3722,(R u85 Z1073 85)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2767,(R Z3920 u76 76),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1392 u92 92),Z2842,Z3984⟩,⟨Z479,(R Z1791 u51 51),(R Z3209 u122 122),Z4063⟩,⟨(R u114 Z929 114),(R u57 Z2067 57),Z3566,(R u114 Z929 114)⟩,⟨(R u21 Z1133 21),Z2361,Z3824,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1507,(R Z2908 u116 116),Z4006⟩,⟨Z522,(R u37 Z1873 37),Z3322,(R Z4085 u112 112)⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),Z3617,Z989⟩,⟨Z1193,(R u79 Z2426 79),Z3871,Z1193⟩⟩,⟨⟨(R u65 Z130 65),Z1557,(R u121 (R u115 Z3039 115) 121),Z4023⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1913 37),Z3425,Z4119⟩,⟨(R (R Z1039 u92 92) u116 116),Z2200,Z3668,(R (R Z1039 u92 92) u116 116)⟩,⟨(R u121 Z1265 121),(R (R u115 (R Z2644 u113 113) 115) u116 116),(R Z3901 u72 72),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 (R u1 Z1677 1) 37),(R u121 Z3150 121),Z4044⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),Z3509,(R Z4139 u112 112)⟩,⟨(R u21 Z1078 21),(R u37 Z2287 37),Z3747,(R u21 Z1078 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u114 Z2790 114),(R Z3924 u76 76),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1456 21),Z2863,(R Z3988 u96 96)⟩,⟨(R u78 Z491 78),(R Z1813 u100 100),(R (R Z3233 u59 59) u64 64),(R Z4068 u96 96)⟩,⟨Z944,(R u121 Z2093 121),Z3572,Z944⟩,⟨(R u85 Z1156 85),(R u78 Z2373 78),Z3828,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1518,(R u57 Z2928 57),Z4010⟩,⟨(R Z534 u15 15),(R u101 Z1891 101),Z3327,Z4093⟩,⟨Z996,(R Z2164 u122 122),Z3645,Z996⟩,⟨Z1199,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3876,Z1199⟩⟩,⟨⟨(R u36 Z151 36),Z1566,(R (R (R Z3100 u92 92) u116 116) u122 122),Z4029⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1938 101),Z3434,(R Z4123 u127 127)⟩,⟨(R u21 Z1045 21),Z2217,Z3708,(R u21 Z1045 21)⟩,⟨(R u121 Z1277 121),(R u37 (R u21 Z2710 21) 37),(R Z3907 u72 72),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 (R u65 Z1703 65) 101),(R (R Z3180 u58 58) u64 64),Z4048⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3515,(R Z4156 u60 60)⟩,⟨(R u21 Z1085 21),(R u101 Z2322 101),Z3759,(R u21 Z1085 21)⟩,⟨Z1341,Z2794,(R Z3929 u76 76),Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1487 85),(R Z2883 u64 64),Z3992⟩,⟨(R u78 Z503 78),(R u36 Z1830 36),(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z4074 u96 96)⟩,⟨(R u115 Z969 115),(R u121 Z2106 121),Z3578,(R u115 Z969 115)⟩,⟨(R u85 Z1168 85),Z2383,Z3832,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1533,(R u121 Z2938 121),Z4014⟩,⟨Z554,(R u101 Z1896 101),Z3335,(R Z4098 u60 60)⟩,⟨(R Z1013 u28 28),(R Z2169 u122 122),Z3654,(R Z1013 u28 28)⟩,⟨Z1205,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3881,Z1205⟩⟩,⟨⟨Z158,(R (R Z1601 u96 96) u127 127),(R u57 Z3106 57),(R Z4033 u127 127)⟩,⟨(R u80 (R u78 Z698 78) 80),(R u37 Z1960 37),Z3447,Z4129⟩,⟨(R u85 Z1062 85),Z2221,Z3715,(R u85 Z1062 85)⟩,⟨Z1294,(R u101 (R u85 Z2736 85) 101),(R Z3914 u72 72),Z1294⟩⟩,⟨⟨Z455,(R u114 Z1755 114),Z3187,Z4052⟩,⟨(R Z906 u50 50),(R u36 Z2022 36),Z3522,(R Z4160 u127 127)⟩,⟨(R u85 Z1107 85),Z2332,Z3763,(R u85 Z1107 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2803,(R Z3935 u76 76),(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1389 u92 92),(R Z2829 u51 51),Z3981⟩,⟨Z473,Z1765,(R Z3205 u122 122),Z4060⟩,⟨(R u114 Z925 114),Z2031,Z3547,(R Z4165 u60 60)⟩,⟨Z1129,Z2346,Z3816,Z1129⟩⟩,⟨⟨(R u1 Z44 1),Z1500,Z2894,(R Z3999 u112 112)⟩,⟨Z516,(R (R u36 Z1842 36) u44 44),Z3319,Z4081⟩,⟨(R u115 Z981 115),(R (R Z2138 u44 44) u58 58),Z3614,(R u115 Z981 115)⟩,⟨Z1189,Z2394,Z3861,Z1189⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1546 78),(R u121 (R u115 Z3027 115) 121),(R Z4019 u96 96)⟩,⟨Z567,(R u37 Z1908 37),Z3415,Z4114⟩,⟨(R Z1036 u92 92),(R (R Z2194 u44 44) u59 59),Z3663,(R Z1036 u92 92)⟩,⟨(R u57 Z1242 57),(R (R u115 (R Z2641 u113 113) 115) u116 116),Z3886,(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z293 78),Z1659,Z3129,Z4039⟩,⟨Z830,Z1983,Z3505,(R Z4136 u112 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3724,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2768,(R Z3921 u76 76),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1393,(R u115 Z2851 115),Z3985⟩,⟨(R Z480 u14 14),(R u115 Z1808 115),(R Z3210 u122 122),(R Z4064 u127 127)⟩,⟨Z930,(R u57 Z2070 57),Z3568,Z930⟩,⟨(R u21 Z1140 21),(R u78 Z2362 78),Z3825,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1511,(R Z2910 u116 116),Z4007⟩,⟨Z528,(R u37 (R Z1888 u5 5) 37),Z3323,(R Z4086 u112 112)⟩,⟨Z990,Z2145,Z3618,Z990⟩,⟨Z1195,Z2437,Z3873,Z1195⟩⟩,⟨⟨Z141,Z1558,(R u121 (R u115 Z3040 115) 121),Z4024⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1932 101),Z3427,Z4120⟩,⟨(R (R Z1040 u92 92) u116 116),Z2201,Z3670,(R (R Z1040 u92 92) u116 116)⟩,⟨(R u121 Z1268 121),(R (R u115 Z2645 115) u116 116),(R Z3902 u72 72),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 (R u1 Z1678 1) 37),(R Z3155 u127 127),Z4045⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1997 101),Z3510,(R (R Z4140 u112 112) u127 127)⟩,⟨(R u21 Z1080 21),Z2299,Z3749,(R u21 Z1080 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u114 Z2791 114),(R (R Z3925 u76 76) u96 96),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1475 85),Z2866,Z3989⟩,⟨(R u78 Z492 78),(R u36 Z1819 36),(R (R Z3234 u59 59) u64 64),(R Z4069 u96 96)⟩,⟨(R Z959 u51 51),(R u121 Z2096 121),Z3574,(R Z959 u51 51)⟩,⟨(R u85 Z1159 85),(R u78 Z2374 78),Z3829,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,(R Z1521 u14 14),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4011 u60 60)⟩,⟨(R Z538 u15 15),(R u101 Z1892 101),Z3328,Z4095⟩,⟨Z1005,(R Z2166 u122 122),Z3651,Z1005⟩,⟨Z1200,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3878,Z1200⟩⟩,⟨⟨Z155,Z1571,(R (R (R Z3102 u92 92) u116 116) u122 122),Z4030⟩,⟨(R u79 (R u78 Z648 78) 79),Z1957,Z3436,(R Z4124 u112 112)⟩,⟨(R u21 Z1052 21),Z2218,Z3710,(R u21 Z1052 21)⟩,⟨(R u121 Z1280 121),(R u37 (R u21 Z2716 21) 37),(R Z3908 u72 72),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z447 65),Z1712,(R (R Z3181 u58 58) u64 64),(R Z4049 u127 127)⟩,⟨Z883,(R u36 Z2016 36),Z3517,(R Z4157 u60 60)⟩,⟨(R u85 Z1103 85),Z2325,Z3760,(R u85 Z1103 85)⟩,⟨Z1353,(R u114 Z2796 114),(R Z3930 u76 76),Z1353⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1488 85),(R Z2884 u64 64),Z3995⟩,⟨(R u78 Z504 78),(R u36 Z1831 36),(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z4075 u96 96)⟩,⟨Z970,(R u121 Z2109 121),Z3579,Z970⟩,⟨(R u85 Z1170 85),Z2385,Z3833,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1536 78),(R u121 Z2940 121),(R Z4015 u127 127)⟩,⟨(R u79 Z555 79),(R u101 Z1898 101),Z3337,Z4099⟩,⟨(R Z1014 u28 28),Z2170,Z3656,(R Z1014 u28 28)⟩,⟨Z1215,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3882,Z1215⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1628 u28 28) u64 64),(R u57 Z3111 57),Z4034⟩,⟨(R u80 (R u78 Z701 78) 80),(R u37 Z1961 37),Z3488,(R Z4130 u60 60)⟩,⟨(R u85 Z1065 85),Z2222,Z3716,(R u85 Z1065 85)⟩,⟨Z1305,(R u101 (R u85 Z2742 85) 101),(R (R Z3915 u60 60) u72 72),Z1305⟩⟩,⟨⟨Z459,Z1756,Z3188,Z4054⟩,⟨Z920,(R u36 Z2023 36),Z3524,(R Z4161 u127 127)⟩,⟨(R u85 Z1108 85),Z2335,Z3764,(R u85 Z1108 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2806,(R Z3936 u76 76),(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1390 u92 92),(R u115 Z2838 115),Z3982⟩,⟨Z474,(R u36 Z1770 36),(R Z3206 u122 122),Z4061⟩,⟨(R u114 Z927 114),(R (R (R Z2062 u72 72) u100 100) u112 112),Z3563,(R (R Z4166 u60 60) u127 127)⟩,⟨(R u21 Z1130 21),(R Z2353 u14 14),Z3820,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1501,Z2900,(R Z4000 u112 112)⟩,⟨Z520,(R (R u36 Z1843 36) u44 44),Z3320,Z4082⟩,⟨(R u115 Z982 115),(R (R Z2140 u44 44) u58 58),Z3615,(R u115 Z982 115)⟩,⟨Z1190,Z2399,Z3866,Z1190⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R u121 Z3028 121),Z4020⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1910 37),Z3417,(R Z4115 u112 112)⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z2195 u44 44) u59 59),Z3665,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u57 Z1248 57),(R (R u115 (R Z2642 u113 113) 115) u116 116),(R (R Z3895 u72 72) u76 76),(R u57 Z1248 57)⟩⟩,⟨⟨Z372,(R u37 (R u1 Z1666 1) 37),(R u121 Z3137 121),Z4040⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3506,(R Z4137 u112 112)⟩,⟨Z1076,Z2276,Z3737,Z1076⟩,⟨Z1319,(R Z2776 u50 50),(R Z3922 u76 76),Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1449 21),(R Z2856 u127 127),Z3986⟩,⟨(R Z481 u14 14),(R u115 Z1810 115),Z3231,(R Z4065 u96 96)⟩,⟨Z936,(R u57 Z2076 57),Z3569,Z936⟩,⟨(R u21 Z1142 21),(R u78 Z2365 78),Z3826,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1513,(R u57 Z2924 57),Z4008⟩,⟨Z532,(R u101 Z1889 101),Z3325,Z4091⟩,⟨Z992,Z2154,Z3619,Z992⟩,⟨Z1196,(R (R Z2456 u44 44) u64 64),Z3874,Z1196⟩⟩,⟨⟨Z149,Z1560,(R u121 Z3041 121),(R Z4025 u112 112)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1936 101),Z3432,(R Z4121 u60 60)⟩,⟨(R (R Z1041 u92 92) u116 116),Z2205,Z3680,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u121 Z1271 121),(R u115 (R Z2646 u113 113) 115),(R (R Z3903 u72 72) u96 96),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R u65 Z1692 65) 101),Z3158,Z4046⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),Z3512,Z4154⟩,⟨(R u21 Z1081 21),(R u101 Z2316 101),Z3756,(R u21 Z1081 21)⟩,⟨(R Z1339 u122 122),(R u114 Z2792 114),(R Z3926 u76 76),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1478 85),(R Z2880 u64 64),Z3990⟩,⟨Z495,(R u36 Z1822 36),(R (R Z3236 u59 59) u64 64),(R (R Z4070 u96 96) u112 112)⟩,⟨(R Z962 u51 51),(R u121 Z2100 121),Z3575,(R Z962 u51 51)⟩,⟨(R u85 Z1166 85),(R u78 Z2375 78),Z3830,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1525 u14 14),(R u121 Z2935 121),(R Z4012 u60 60)⟩,⟨(R u79 Z550 79),(R u101 Z1894 101),Z3331,Z4096⟩,⟨(R Z1010 u28 28),(R Z2167 u122 122),Z3652,(R Z1010 u28 28)⟩,⟨Z1201,(R (R Z2511 u50 50) u51 51),Z3879,Z1201⟩⟩,⟨⟨(R u36 Z156 36),(R u79 Z1591 79),(R (R (R Z3104 u92 92) u116 116) u122 122),(R Z4031 u60 60)⟩,⟨(R u78 Z651 78),Z1958,Z3437,Z4127⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2219,Z3712,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1282,(R u37 (R u21 Z2719 21) 37),(R (R Z3909 u72 72) u112 112),Z1282⟩⟩,⟨⟨(R u65 Z449 65),(R u36 Z1723 36),(R (R Z3184 u58 58) u64 64),(R Z4050 u96 96)⟩,⟨Z894,(R u36 Z2017 36),Z3519,Z4158⟩,⟨(R u85 Z1104 85),Z2329,Z3761,(R u85 Z1104 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u114 Z2797 114),(R (R Z3931 u76 76) u112 112),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1490 85),(R Z2885 u64 64),Z3996⟩,⟨Z505,(R u36 Z1834 36),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R Z4076 u60 60) u96 96)⟩,⟨(R u115 Z971 115),Z2112,Z3598,(R u115 Z971 115)⟩,⟨(R u85 Z1171 85),Z2387,Z3835,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1543 78),(R u121 Z2941 121),(R Z4016 u127 127)⟩,⟨(R u79 Z556 79),(R u101 (R Z1904 u69 69) 101),Z3339,Z4100⟩,⟨(R Z1015 u28 28),Z2188,Z3658,(R Z1015 u28 28)⟩,⟨Z1221,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3883,Z1221⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u57 Z3112 57),(R Z4035 u96 96)⟩,⟨(R u78 Z722 78),(R u37 Z1971 37),Z3495,Z4131⟩,⟨(R u85 Z1066 85),Z2252,Z3718,(R u85 Z1066 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2746 85) 101),(R Z3916 u72 72),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z462,(R u114 Z1757 114),Z3193,Z4055⟩,⟨(R u114 Z922 114),Z2025,Z3525,(R Z4162 u60 60)⟩,⟨(R u85 Z1109 85),Z2340,Z3769,(R u85 Z1109 85)⟩,⟨Z1378,Z2814,(R (R Z3937 u60 60) u76 76),Z1378⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
