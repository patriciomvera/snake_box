import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 132506252353743) (lf 16040714415)) (node (node (lf 9887797121271134789636) (lf 14362632278) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1548349) (lf 123709622509781) (lf 1711436586065690684)) (node (node (lf 10134634630) (lf 15772221512) (lf 10134634630) (lf 10134634630)) (lf 117111747322053) (lf 9298167940976811344076) (lf 3490073)) (node (lf 3154436103) (lf 12175328519692063703106) (lf 57731273252903) (lf 3244363))) (node (node (node (lf 4630585349) (lf 123154966773776) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 1728595) (lf 141303419363537)) (node (node (lf 44533509398537) (lf 14362673238) (lf 44533509398537) (lf 44533509398537)) (lf 95509714816837451367415836) (lf 6376104027) (lf 17249034479)) (node (node (lf 15944730714125) (lf 14362173526) (lf 15944730714125) (lf 15944730714125)) (lf 56630687899719) (lf 15101321435) (lf 3162411)) (node (lf 385069) (lf 7315628109) (lf 62129454227529) (lf 3424599))) (node (node (node (lf 2617368583) (lf 125354795368476) (lf 2617368583) (lf 2617368583)) (lf 12148170917) (lf 1531274456545771540) (lf 2023651)) (node (node (lf 12013707411) (lf 126455917625396) (lf 12013707411) (lf 12013707411)) (lf 4228243487) (lf 53332555817045) (lf 141304224751857)) (node (node (lf 1288063580369010702) (lf 16644866148) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 127008023044231) (lf 141302345490653) (lf 3522869)) (node (lf 4094042157) (lf 5436465167) (lf 68726792429645) (lf 3514795))) (node (node (node (lf 4899020807) (lf 15435874334) (lf 4899020807) (lf 4899020807)) (lf 2031784) (lf 52232641470535) (lf 16712130777)) (node (node (lf 5704491029) (lf 15435874371) (lf 5704491029) (lf 5704491029)) (lf 1614019) (lf 123709890978005) (lf 3482023)) (node (lf 55528894341157) (lf 12101532530700077006856) (lf 59930162520101) (lf 3178821)) (node (lf 3288719399) (lf 62127843434569) (lf 8855504637150434525356) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 3288702993) (lf 114912724066449) (lf 62129856946225)) (node (node (lf 918828892453707908) (lf 1335403) (lf 918828892453707908) (lf 918828892453707908)) (lf 33539064504349) (lf 136904298930391) (lf 141304224768221)) (node (node (lf 2293780) (lf 117661971955796) (lf 2293780) (lf 2293780)) (lf 117111478853765) (lf 9298167940976408625308) (lf 3490077)) (node (lf 96218610196615) (lf 1925325) (lf 13208337187768711561254) (lf 3391821))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 6107619411) (lf 1153054011731837104)) (node (node (lf 97317584773257) (lf 1376363) (lf 97317584773257) (lf 97317584773257)) (lf 103915996946589) (lf 6376087635) (lf 1153058960071049438)) (node (node (lf 10478164998020038606868) (lf 138552827412566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 56630687883271) (lf 14967070935) (lf 3309867)) (node (lf 1433773) (lf 15906513101) (lf 909419) (lf 3178845))) (node (node (node (lf 10134560903) (lf 16644276252) (lf 10134560903) (lf 10134560903)) (lf 12148056213) (lf 119311307530437) (lf 2056403)) (node (node (lf 14161207443) (lf 16644472884) (lf 14161207443) (lf 14161207443)) (lf 4228358193) (lf 51133398294557) (lf 1157563659344281824)) (node (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 1646665) (lf 141302345474209) (lf 3473719)) (node (lf 7315365933) (lf 14027448519) (lf 110016824881924623630434348) (lf 3424613))) (node (node (node (lf 9740205138888510980100) (lf 2031646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094124083) (lf 188022797295686) (lf 8389615707)) (node (node (lf 46731190509573) (lf 1597547) (lf 46731190509573) (lf 46731190509573)) (lf 1613893) (lf 121510733455517) (lf 3178761)) (node (lf 10773348927598900822020) (lf 119311039013063) (lf 13134568226422340206628) (lf 3211591)) (node (lf 4228243495) (lf 53331750395977) (lf 62129856897103) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 97318524493969) (lf 132506252353737) (lf 62129454063665)) (node (node (lf 9961593105863934074886) (lf 2031779) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8389107765) (lf 136903762026697) (lf 141304224653533)) (node (node (lf 50029859676187) (lf 14227955796) (lf 50029859676187) (lf 50029859676187)) (lf 125908377182341) (lf 53332690001999) (lf 3522847)) (node (lf 783718705347707014) (lf 1794243) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 11074183301) (lf 11275567132) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 14295916691) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 16912810108) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 851282596235411612) (lf 16846135515) (lf 1153056760510791870)) (node (node (lf 121508719730843) (lf 15772418144) (lf 121508719730843) (lf 121508719730843)) (lf 127007486189767) (lf 53332690051153) (lf 3211569)) (node (lf 1433763) (lf 13758931085) (lf 1958123) (lf 3211615))) (node (node (node (lf 13355835527) (lf 12080021534) (lf 13355835527) (lf 13355835527)) (lf 170428463464486) (lf 121510599237829) (lf 1728691)) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (lf 175926021685296) (lf 68725987057741) (lf 3227907)) (node (node (lf 303139) (lf 16108052592) (lf 303139) (lf 303139)) (lf 57729259986953) (lf 9445746397716005126304) (lf 3350935)) (node (lf 11879686285) (lf 14966972615) (lf 132507057823917) (lf 3359079))) (node (node (node (lf 92918464454789) (lf 12080021539) (lf 92918464454789) (lf 92918464454789)) (lf 12819341499) (lf 122610110881991) (lf 16980598971)) (node (node (lf 99516339626131) (lf 2031811) (lf 99516339626131) (lf 99516339626131)) (lf 55531042054213) (lf 123709890928797) (lf 3457297)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 130307497435301) (lf 3342663)) (node (lf 12819243183) (lf 62128917192777) (lf 132507192058063) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 9664225296) (lf 873787397950718084) (lf 873787397950718084)) (lf 797232803100295312) (lf 8855446076609906966728) (lf 13577312605488242360368)) (node (node (lf 113261375774854) (lf 1376323) (lf 113261375774854) (lf 113261375774854)) (lf 33538661785629) (lf 1117012018962530504) (lf 1153060609606910140)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 8412670172895966150788) (lf 52232641437727) (lf 3326245)) (node (lf 11342766217) (lf 6241787981) (lf 1108016365720617126) (lf 3490133))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 1387141674136125476) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 516155) (lf 14967070875) (lf 17249050849)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 127007083520135) (lf 193520556818512) (lf 3391797)) (node (lf 1925307) (lf 1695823) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 14227767326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 170428463464486) (lf 972894631594852500) (lf 16712130775)) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (lf 565315) (lf 51132995575837) (lf 3326211)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 12101532530700077023300) (lf 6913040483) (lf 3473729)) (node (lf 15906349229) (lf 16040714383) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 756683911430455428) (lf 1597603) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819325107) (lf 9076798002144061571222) (lf 2072701)) (node (node (lf 117108525670533) (lf 117661166649416) (lf 117108525670533) (lf 117108525670533)) (lf 55531042021381) (lf 139103053717709) (lf 3375385)) (node (lf 8412490009117514285188) (lf 972891882211803272) (lf 1062975421309026468) (lf 3457353)) (node (lf 11745419407) (lf 101553901283135817486237712) (lf 132507191861423) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (lf 1450033) (lf 123709085573265) (lf 8855513644349823500462)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (lf 4094124085) (lf 119311441764553) (lf 1711436586065559612)) (node (node (lf 14362534034) (lf 131954818023496) (lf 14362534034) (lf 14362534034)) (lf 125907840344261) (lf 8265136760400524181660) (lf 3522841)) (node (lf 6912598055) (lf 1695949) (lf 61029808136231) (lf 3260747))) (node (node (node (lf 4630618117) (lf 125353990062096) (lf 4630618117) (lf 4630618117)) (lf 3557187603) (lf 5839167571) (lf 141303419347153)) (node (node (lf 10035244958226898321416) (lf 15033761888) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 103916399665309) (lf 6241869907) (lf 17249001711)) (node (node (lf 51131384569883) (lf 15772336214) (lf 51131384569883) (lf 51131384569883)) (lf 47833655336967) (lf 123710025162959) (lf 3195179)) (node (lf 876589) (lf 100344827939109294114897932) (lf 1621357445551800392) (lf 3473751))) (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 12148170901) (lf 1531270608053633044) (lf 2023635)) (node (node (lf 14161191059) (lf 12080472116) (lf 14161191059) (lf 14161191059)) (lf 4228341791) (lf 68725987057755) (lf 141304224751841)) (node (node (lf 1288081174635470874) (lf 138553766936676) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 7896134315035445444742) (lf 123710025179345) (lf 3359031)) (node (lf 7315267629) (lf 6375989319) (lf 68726792429613) (lf 3539297))) (node (node (node (lf 1140924421) (lf 876574) (lf 1140924421) (lf 1140924421)) (lf 16644473000) (lf 1540282755446358086) (lf 17249018073)) (node (node (lf 3556941829) (lf 15436636262) (lf 3556941829) (lf 3556941829)) (lf 1630403) (lf 139103322218715) (lf 3514795)) (node (lf 55528894275589) (lf 114912455614661) (lf 57731139018789) (lf 3227973)) (node (lf 4228259887) (lf 44535523123217) (lf 9298240007368015970476) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 7583703085) (lf 132506252353741) (lf 62129722695761)) (node (node (lf 1171471) (lf 1925283) (lf 1171471) (lf 1171471)) (lf 68723570860085) (lf 136903762043081) (lf 141304224768189)) (node (node (lf 18790645768) (lf 123159530176596) (lf 18790645768) (lf 18790645768)) (lf 125907571875973) (lf 1826911) (lf 3522845)) (node (lf 127005338443943) (lf 1695939) (lf 13208364209916567142438) (lf 3457357))) (node (node (node (lf 11074084997) (lf 10469228572) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 6493974569610265067656) (lf 1925288) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905971885) (lf 6376087579) (lf 1153058960071049406)) (node (node (lf 10478164998020038557708) (lf 125359358771296) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 98531217785703672605851654) (lf 14967038159) (lf 3326251)) (node (lf 1417379) (lf 14027432077) (lf 876643) (lf 3277149))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 846776247694688404) (lf 121510330785989) (lf 2056371)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 175926021685296) (lf 53332555767885) (lf 3162371)) (node (node (lf 10805805200) (lf 16644882534) (lf 10805805200) (lf 10805805200)) (lf 44535120453701) (lf 9445746397716005191888) (lf 3506487)) (node (lf 90673421238059478307602444) (lf 14966989007) (lf 110016824868412175078228012) (lf 3457381))) (node (node (node (lf 92918464454791) (lf 16912449566) (lf 92918464454791) (lf 92918464454791)) (lf 4094124059) (lf 1540282755446358086) (lf 8389615675)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 46734412161093) (lf 139103053766813) (lf 3227913)) (node (lf 99517413531813) (lf 114912455614601) (lf 13134550210374361710628) (lf 3227975)) (node (lf 3154436111) (lf 62127843418185) (lf 62129856897071) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 123709085524113) (lf 13577312605488510992464)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 4094009373) (lf 136904298930377) (lf 141304224522429)) (node (node (lf 10404369013426366930962) (lf 15772319828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7822338331541218279556) (lf 53332690001951) (lf 3178789)) (node (lf 1035923583015338118) (lf 1053962173398220994) (lf 1108016365720846534) (lf 3391829))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 33538661834773) (lf 14698602707) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1135011022429913260) (lf 14832853147) (lf 1126035162746568894)) (node (node (lf 103914654638229) (lf 131956428636256) (lf 103914654638229) (lf 103914654638229)) (lf 113812943986823) (lf 1585320401457348688) (lf 3244337)) (node (lf 1532079) (lf 15906611405) (lf 1925347) (lf 3293535))) (node (node (node (lf 11208417415) (lf 548894) (lf 11208417415) (lf 11208417415)) (lf 20804255794) (lf 121510599237781) (lf 1126035161941164210)) (node (node (lf 1946329107) (lf 14228676692) (lf 1946329107) (lf 1946329107)) (lf 21475344432) (lf 53332555702301) (lf 3252619)) (node (node (lf 319523) (lf 2031723) (lf 319523) (lf 319523)) (lf 44535120437257) (lf 9445746397715736690848) (lf 3375425)) (node (lf 15906250925) (lf 16040714439) (lf 139104396091597) (lf 3408231))) (node (node (node (lf 110510650499205) (lf 12080930868) (lf 110510650499205) (lf 110510650499205)) (lf 12685107379) (lf 118211661586583) (lf 2056411)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 46734143692805) (lf 139103322218701) (lf 3227925)) (node (lf 125906229502117) (lf 936859236700815496) (lf 129757741859012) (lf 3375433)) (node (lf 11879702671) (lf 53331750363153) (lf 132507192058031) (lf 3506545)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 1080961229026328744) (lf 8265082710607389065360) (lf 13577312604388730732592)) (node (node (lf 1187857) (lf 1597608) (lf 1187857) (lf 1187857)) (lf 68723570810925) (lf 1117015867454570696) (lf 1153060609606779068)) (node (node (lf 102265051635858) (lf 123159664394326) (lf 102265051635858) (lf 102265051635858)) (lf 1630279) (lf 12913153249393756454942) (lf 3211559)) (node (lf 11879653541) (lf 7315529805) (lf 62129454243941) (lf 3539285))) (node (node (node (lf 1006706695) (lf 116558702215196) (lf 1006706695) (lf 1006706695)) (lf 1387141674136125460) (lf 1744981) (lf 679987)) (node (node (lf 5570207763) (lf 117659824472116) (lf 5570207763) (lf 5570207763)) (lf 4228341791) (lf 14698569883) (lf 17249018097)) (node (node (lf 8117414155484147122316) (lf 15301697636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 127008023109831) (lf 193520556802128) (lf 3424565)) (node (lf 1053944579064430754) (lf 5436465223) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 1122313) (lf 14362001438) (lf 1122313) (lf 1122313)) (lf 16711590057) (lf 990909030104334484) (lf 2023655)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (lf 581699) (lf 68725718556701) (lf 3350935)) (node (node (lf 1466531) (lf 16644964464) (lf 1466531) (lf 1466531)) (lf 12101424440460528091144) (lf 15504023779) (lf 3506497)) (node (lf 15906218125) (lf 8781650092566125265038) (lf 139104127590573) (lf 3211625))) (node (node (node (lf 900812293645844612) (lf 13423108168) (lf 900812293645844612) (lf 900812293645844612)) (lf 12819325083) (lf 9076770979996205891734) (lf 68727732019293)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (lf 97926090784102505085681668) (lf 121510330736797) (lf 3408153)) (node (lf 8412526037914533249156) (lf 647245) (lf 129757741613220) (lf 3490121)) (node (lf 16040452263) (lf 123709085573321) (lf 16040911055) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719377) (lf 123709085556937) (lf 1974385)) (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 4094124061) (lf 136903762043093) (lf 14020088513050138345532)) (node (node (lf 14362534022) (lf 16644636744) (lf 14362534022) (lf 14362534022)) (lf 112713432342661) (lf 9298167940976811344028) (lf 3244315)) (node (lf 6912532487) (lf 1679555) (lf 13208364209916567371846) (lf 3293515))) (node (node (node (lf 2483200005) (lf 9664552976) (lf 2483200005) (lf 2483200005)) (lf 483379) (lf 6107603027) (lf 132507057660081)) (node (node (lf 10035389073414974177288) (lf 15302197348) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 139100906021045) (lf 8255152219) (lf 17248936159)) (node (node (lf 51129237020685) (lf 131955757547606) (lf 51129237020685) (lf 51129237020685)) (lf 56629748359175) (lf 15101321431) (lf 3244331)) (node (lf 876591) (lf 14027432133) (lf 1925227) (lf 3490135))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 12685058213) (lf 12544200348022960848916) (lf 2023603)) (node (node (lf 10403111059) (lf 15772057652) (lf 10403111059) (lf 10403111059)) (lf 4228243487) (lf 53332555816989) (lf 141304224686305)) (node (node (lf 10551960982613777399822) (lf 15435915366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8486430125394151096454) (lf 123709890961617) (lf 3408183)) (node (lf 4094009381) (lf 7449731143) (lf 68726792233005) (lf 3375461))) (node (node (node (lf 4899020805) (lf 1925150) (lf 4899020805) (lf 4899020805)) (lf 1531963) (lf 188022797295698) (lf 140754200477912)) (node (node (lf 5704425477) (lf 876611) (lf 5704425477) (lf 5704425477)) (lf 1728707) (lf 123709890977949) (lf 3547567)) (node (lf 10773132750418740527108) (lf 119310502125765) (lf 59930162274341) (lf 3293509)) (node (lf 3288719375) (lf 62128917192783) (lf 9298226494919463764140) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 7583703057) (lf 123709085556881) (lf 62129722695729)) (node (node (lf 43432789811215) (lf 16107462768) (lf 43432789811215) (lf 43432789811215)) (lf 4094074925) (lf 123709622493385) (lf 139105067180253)) (node (node (lf 2293768) (lf 125358553464916) (lf 2293768) (lf 2293768)) (lf 125908377247941) (lf 53332690034775) (lf 3359007)) (node (lf 127004935774343) (lf 1794255) (lf 13208364209366475784230) (lf 3178833))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 12550824083) (lf 14430150867) (lf 1153054011731607728)) (node (node (lf 7674566190327676371080) (lf 16107503728) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100905971869) (lf 14967087323) (lf 1153058960070918334)) (node (node (lf 88521223397525) (lf 126458870415456) (lf 88521223397525) (lf 88521223397525)) (lf 98531217821735768159698950) (lf 1008928926708973774) (lf 3391789)) (node (lf 1532077) (lf 14832738501) (lf 1007723) (lf 3293533))) (node (node (node (lf 13355786375) (lf 1335326) (lf 13355786375) (lf 13355786375)) (lf 4228276263) (lf 121510330785941) (lf 1859795)) (node (node (lf 14161240211) (lf 13422362691) (lf 14161240211) (lf 14161240211)) (lf 175926021685296) (lf 68725987057749) (lf 3187075)) (node (node (lf 15033704604) (lf 138553901154406) (lf 15033704604) (lf 15033704604)) (lf 40136939708425) (lf 8302034753247350751392) (lf 3522871)) (node (lf 11879686309) (lf 16040730831) (lf 139104396091621) (lf 3506533))) (node (node (node (lf 110510650499207) (lf 1376291) (lf 110510650499207) (lf 110510650499207)) (lf 4228341787) (lf 122610110882003) (lf 2072827)) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (lf 55530505183301) (lf 123709890928845) (lf 3293453)) (node (lf 125905692598437) (lf 119311039013061) (lf 13134568224772871192612) (lf 3260743)) (node (lf 7449468967) (lf 62128917192781) (lf 13503521126143666798638) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 11275468816) (lf 1335443) (lf 1335443)) (lf 132503030833321) (lf 132505178546321) (lf 13577312605488510992432)) (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 8389107757) (lf 1008925627905638600) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 131955623329876) (lf 102814874558611) (lf 102814874558611)) (lf 8412634141899923931268) (lf 53332689936415) (lf 3227941)) (node (lf 11342766245) (lf 1679437) (lf 1108016365720846502) (lf 3424597))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 29140480991253) (lf 14430134419) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1135011022429847708) (lf 14967070931) (lf 17249050873)) (node (node (lf 8117288054694580748428) (lf 16644833376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127008023060679) (lf 193520556818524) (lf 3309873)) (node (lf 1925295) (lf 14832738445) (lf 2056427) (lf 3318163))) (node (node (node (lf 13355901063) (lf 1597470) (lf 13355901063) (lf 13355901063)) (lf 20804157478) (lf 990910679573217476) (lf 2040055)) (node (node (lf 3556941843) (lf 14362001475) (lf 3556941843) (lf 3556941843)) (lf 21475328048) (lf 68725987057693) (lf 3260675)) (node (node (lf 417827) (lf 2031851) (lf 417827) (lf 417827)) (lf 57729259970569) (lf 9445746396616225063072) (lf 3408193)) (node (lf 12684992677) (lf 13893165199) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 110512261111941) (lf 548899) (lf 110512261111941) (lf 110512261111941)) (lf 12685107355) (lf 9076798002144061571270) (lf 2056379)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 55530236715013) (lf 123709890863261) (lf 3277077)) (node (lf 125906229436549) (lf 972888033719779464) (lf 129757741858980) (lf 3408201)) (node (lf 16040468655) (lf 62127843385361) (lf 16175194319) (lf 3539313)))) (node (node (node (node (lf 1409359877) (lf 116557896908816) (lf 1409359877) (lf 1409359877)) (lf 1466419) (lf 8855378520966094717072) (lf 141303419363565)) (node (node (lf 26939175854089) (lf 13423149128) (lf 26939175854089) (lf 26939175854089)) (lf 68723570810909) (lf 1117015867454554312) (lf 1139548160517701820)) (node (node (lf 119859250946194) (lf 125358687682646) (lf 119859250946194) (lf 119859250946194)) (lf 47834058006599) (lf 12913148743045081579550) (lf 3227943)) (node (lf 11342749833) (lf 6241755205) (lf 57731273498697) (lf 3359063))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 1387137825643986964) (lf 51132995510293) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 516143) (lf 9224371956933029675162) (lf 17249018081)) (node (node (lf 8117414157133615890572) (lf 15772450916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 118211393151111) (lf 123710025212121) (lf 3473717)) (node (lf 1417261) (lf 6376005711) (lf 68727060930637) (lf 3473761))) (node (node (node (lf 1140924423) (lf 15033171998) (lf 1140924423) (lf 1140924423)) (lf 1474728) (lf 990910679573102740) (lf 2023639)) (node (node (lf 1946329093) (lf 15301640259) (lf 1946329093) (lf 1946329093)) (lf 680003) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 1859747) (lf 138554572243056) (lf 1859747) (lf 1859747)) (lf 12101532526851584983048) (lf 8634112179769926238370) (lf 3522881)) (node (lf 8707709976289488437388) (lf 1712209) (lf 130307497500845) (lf 3178861))) (node (node (node (lf 9887652997286160605188) (lf 14227767331) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16845889723) (lf 9076798002144061472918) (lf 68726792364093)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (lf 97926681079912863791333380) (lf 139103053717661) (lf 3424537)) (node (lf 8412526040113556504708) (lf 745549) (lf 1892455) (lf 3162443)) (node (lf 16040583343) (lf 132505178595529) (lf 16040911023) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 7583703087) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 8389107771) (lf 123709622509769) (lf 1711436585126035516)) (node (node (lf 18790645768) (lf 138551887888456) (lf 18790645768) (lf 18790645768)) (lf 125908377215173) (lf 9298167940976811278492) (lf 3326235)) (node (lf 10847144907794593103878) (lf 1794253) (lf 13208364209916567371814) (lf 3342667))) (node (node (node (lf 4630683653) (lf 16644177936) (lf 4630683653) (lf 4630683653)) (lf 417811) (lf 5704933395) (lf 1153054011731837136)) (node (node (lf 114910844559503) (lf 15436415078) (lf 114910844559503) (lf 114910844559503)) (lf 139100906021021) (lf 6241869851) (lf 16040845503)) (node (node (lf 51131384569877) (lf 16644751446) (lf 51131384569877) (lf 51131384569877)) (lf 56630687948871) (lf 15101321423) (lf 3260715)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 893035) (lf 3539287))) (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 12685058197) (lf 1531274456545656852) (lf 2056419)) (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (lf 12819316910) (lf 68725718605909) (lf 141303956250849)) (node (node (lf 1288081174635470862) (lf 15772467302) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 8486466157489704943750) (lf 123709890961569) (lf 3424567)) (node (lf 7315234853) (lf 7449862223) (lf 110016382146554406048989228) (lf 3391845))) (node (node (node (lf 4899086345) (lf 16107044894) (lf 4899086345) (lf 4899086345)) (lf 4228358203) (lf 188022327492678) (lf 2056315)) (node (node (lf 5704687637) (lf 1925187) (lf 5704687637) (lf 5704687637)) (lf 1859779) (lf 139103053766869) (lf 3383707)) (node (lf 10773348923200854310916) (lf 110514274869385) (lf 13134568226422340206660) (lf 3342661)) (node (lf 7449485359) (lf 62127843434513) (lf 1957999) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 25840603750407) (lf 2031651) (lf 25840603750407) (lf 25840603750407)) (lf 4094074909) (lf 136904298930389) (lf 139105067180221)) (node (node (lf 18790645768) (lf 126458065109076) (lf 18790645768) (lf 18790645768)) (lf 125907840311429) (lf 53332690034719) (lf 3490079)) (node (lf 127005338427527) (lf 1925327) (lf 127008828350631) (lf 3211601))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (lf 837768498751226002) (lf 14698586323) (lf 1153054011597390000)) (node (node (lf 7674638247921714299016) (lf 2031784) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139100905906333) (lf 14832853203) (lf 1153058959534047422)) (node (node (lf 103914654638235) (lf 15033262176) (lf 103914654638235) (lf 103914654638235)) (lf 118211393167559) (lf 1843297) (lf 3178801)) (node (lf 1925293) (lf 15906480325) (lf 1941739) (lf 3342685))) (node (node (node (lf 11208351879) (lf 1376286) (lf 11208351879) (lf 11208351879)) (lf 170428463464486) (lf 117112149942421) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 21475344444) (lf 53332555767837) (lf 3195139)) (node (node (lf 15033704592) (lf 16107044971) (lf 15033704592) (lf 15033704592)) (lf 44535120453641) (lf 9445746397716005191840) (lf 3277117)) (node (lf 12685025453) (lf 14027448463) (lf 132507057823949) (lf 3539301))) (node (node (node (lf 110512261111943) (lf 1376419) (lf 110512261111943) (lf 110512261111943)) (lf 8254906427) (lf 119311441748167) (lf 16980599003)) (node (node (lf 83418980840616371454885892) (lf 2031683) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 42336097181701) (lf 139103322218709) (lf 3326223)) (node (lf 125906229469349) (lf 972891882211819716) (lf 13134568226422339960868) (lf 3293511)) (node (lf 11879702695) (lf 53331750395921) (lf 16175194343) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 132503030800529) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 113811198697607) (lf 12080971828) (lf 113811198697607) (lf 113811198697607)) (lf 8389107741) (lf 1117015867454570708) (lf 1153060609606910172)) (node (node (lf 120407060603027) (lf 16644735060) (lf 120407060603027) (lf 120407060603027)) (lf 8412670170696942895236) (lf 52232909938719) (lf 3309861)) (node (lf 11879653543) (lf 5436448837) (lf 1108012517094375590) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 13087506460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538661720085) (lf 14698569875) (lf 811091)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 1564735) (lf 16846151899) (lf 17249050865)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 118210990497927) (lf 1585320401457348688) (lf 3375413)) (node (lf 1532067) (lf 15906480269) (lf 1941613) (lf 3375457))) (node (node (node (lf 13356032135) (lf 13422362654) (lf 13356032135) (lf 13356032135)) (lf 20804255782) (lf 990910679573217428) (lf 16712130791)) (node (node (lf 5704425491) (lf 14362894422) (lf 5704425491) (lf 5704425491)) (lf 1597507) (lf 68725718556749) (lf 3293443)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 57729796874249) (lf 1859683) (lf 3440961)) (node (lf 15906218149) (lf 16040845519) (lf 132507057627309) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 1335363) (lf 110512261177481) (lf 110512261177481)) (lf 16845873339) (lf 8191327264458147414166) (lf 16846119099)) (node (node (lf 99516339626117) (lf 116561655005256) (lf 99516339626117) (lf 99516339626117)) (lf 55531042086981) (lf 139103322218653) (lf 3326229)) (node (lf 6641602578041397330052) (lf 972891882211819656) (lf 125909249589412) (lf 3424585)) (node (lf 12819226791) (lf 62128917192721) (lf 16175194287) (lf 3359091)))) (node (node (node (node (lf 2483101701) (lf 117657408552976) (lf 2483101701) (lf 2483101701)) (lf 434227) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 44531361898505) (lf 14228455508) (lf 44531361898505) (lf 44531361898505)) (lf 68723570745373) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 56630151028807) (lf 123710025195735) (lf 3309863)) (node (lf 792726454291169416) (lf 7315497029) (lf 62129454243913) (lf 3408215))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 2056439)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 516127) (lf 1810525) (lf 17248952545)) (node (node (lf 52231030431771) (lf 131956697071716) (lf 52231030431771) (lf 52231030431771)) (lf 127007486173319) (lf 123710025212113) (lf 3506485)) (node (lf 3288703013) (lf 7449747535) (lf 68727060930605) (lf 3490145))) (node (node (node (lf 40133315338247) (lf 15301640222) (lf 40133315338247) (lf 40133315338247)) (lf 2031796) (lf 1761367) (lf 16577781975)) (node (node (lf 3557007381) (lf 15302418532) (lf 3557007381) (lf 3557007381)) (lf 811075) (lf 105181121517887267174711324) (lf 3449251)) (node (node (lf 1351717) (lf 16913465468) (lf 1351717) (lf 1351717)) (lf 12101532530700077023240) (lf 1876069) (lf 3547567)) (node (lf 1433647) (lf 53331750412361) (lf 139104127393965) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 14228414548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824091) (lf 9076798001593970114710) (lf 1711436586065690716)) (node (node (lf 810733704834072708) (lf 13422649416) (lf 810733704834072708) (lf 810733704834072708)) (lf 97926681115943859833552900) (lf 139103053652125) (lf 3473689)) (node (lf 1368103) (lf 745551) (lf 57731273482279) (lf 3195211)) (node (lf 16040452239) (lf 114912858284177) (lf 131407143362735) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a4b0c2bf059d 0x144423149638642 0x1ff43dd4965864e 0x108c23249678dfa) (w 0x19fc319843e92d3 0x25b640387c692d7 0x1e74234496f8fd6 0x4344b8c6f90dce)) (q (w 0x11a24bac51312e7 0x39c11d49778a26 0x14ac23a4979843e 0x20443ce497b8cba) (w 0x1d0a4bfc77312fb 0x260e37c89819022 0x261610f810904a6 0x201c402498781ce))) (q (q (w 0x19fc4c5c7b91313 0x1c4c0b3498d8a6a 0x263e00286cb0d9a 0x2646322864f0b29) (w 0x264e32186490d51 0x115c2e680330629 0x10bc337869708aa 0x4b405f811a932b)) (q (w 0x265e4be86f8825b 0x19c086899988ca 0x267631a82529337 0x624cfc63b08c9) (w 0x115422b803301e6 0x1a5c32484569343 0x269610f82529347 0x11e24d3c66d0d2d)))) (q (q (q (w 0x197c1a249a98cba 0x92a4d5c47708f2 0x108c23349ad833a 0x11dc321847c935f) (w 0x11f6291832f08ef 0x3f44d8c30908b1 0x26d64c487ea9367 0xa3c4dbc0df0475)) (q (w 0x7dc0c949b98c76 0x26ee35a89a68327 0x22fa4dec8c91196 0x26fe46388cb0b9a) (w 0x22e24e0c63f0d2d 0x270e46488b70922 0x27163ce88110f21 0x1fde37387f70c79))) (q (q (w 0x1dfa4e3c8070ea9 0x19b434d49c99002 0x273640887b69397 0x195c4e7c6b50cc9) (w 0x24b449b893513a3 0x27563fe873a93a7 0x14da4ebc8010e45 0x1efc29c49d98f72)) (q (w 0x27763ad89db8dc6 0x277e3ea87f10f45 0x15aa4f0c9810e6d 0x201c3c949e38c6e) (w 0x1e724f3c7b913cb 0x1ee429d49cd939a 0x9424f5c6dd13d3 0x27ac3c949ed8e86))))) (q (q (q (q (w 0x27be19a859693d7 0x1d6c4f8c7c10f7d 0x27d64e3873893e7 0x1e524fbc33508f5) (w 0x1b9c4f649f98ffa 0x27ee180845493db 0x1a624fec75b05a5 0x20443a949ff8cda)) (q (w 0x280e35c89ca9403 0x14da502c8111005 0x1d4a253c4ab094e 0xc0422e44ab9302) (w 0x282610f823c940f 0x241a505c2b705a5 0x173434f4a0d8d6a 0x284625582d2941f))) (q (q (w 0x1e12384c6e30e11 0x69c1c087290f6a 0x28562fb81ba9427 0x6250bc0f50031) (w 0x17dc3144a19866e 0xa0434d4a1b8b9a 0x1b6c3954a1d897e 0x10b422b472b834e)) (q (w 0x2886156869a943f 0xe4a511c4fd08ad 0xdda512c4e909f6 0x1ce2513c375074a) (w 0x23c400c4a29900e 0x174c34f48f19122 0x1f0439f4a2b89fe 0x1e5a517c799145b)))) (q (q (q (w 0x110c518c7cb0fe2 0x3cc22e4a338ad6 0x111a51ac30109f6 0x1f043cc4a3793d6) (w 0x28661718a189473 0x1f4251dc5b70d3d 0x19bc25e4a3d9022 0x2906279854a947f)) (q (w 0x110a521c4eb0725 0x1ca40d34a458c76 0x291e2778a028e53 0x189a524c4f71441) (w 0xeb41c94a4b875e 0x45c25e4a4d895a 0x215400c4117886e 0x13540954855909a))) (q (q (w 0xcec19888f88257 0x8bc13c86b2949f 0x294e25582ce94a3 0x96c0c881f70d65) (w 0x12c432980c714a2 0x115c22c83ad0726 0x952528c90102b2 0x1cdc52ac6e70e86)) (q (w 0x87c1478a578476 0x3e407e8839116e 0x294406880bd0032 0x10b40bf81591356) (w 0x27564ea88089357 0xa743418a518476 0x268252cc0df09aa 0xafc1284a25944a)))))) (q (q (q (q (q (w 0x1cdc373874310ae 0x296e14e821f0476 0x1a0a52ec7fd1011 0x5fc52d4a5f93aa) (w 0x285e07e8a1694b7 0x11640688a5b116e 0xe4c27c83ad120e 0x10b45128839095a)) (q (w 0x6ea530c1591202 0x62c0cb819503ba 0x241c338868b113a 0xe4c1d783b114b6) (w 0x30445b8653096e 0x344019801901ea 0x20e4530845708aa 0x10b433289ab144a))) (q (q (w 0xb8c480834311ee 0x164402b81590cae 0xac12541dd8b1e 0x13e41d382b506f2) (w 0xe4c00c830108ba 0xad6328842f0862 0x8ac345c4b10ca5 0xc2418080190726)) (q (w 0x285c15a845908ae 0xc0407c845c856b 0x10c41c9801909f6 0x281a480ca25085e) (w 0x10bc1c989ab89f6 0x1164526845694b7 0x2584255824e949b 0x1d4c167424f857e)))) (q (q (q (w 0x271e4e3880494c3 0x29963438a63859e 0x194a533c3070aed 0x1b9440746778cee) (w 0x3ec52d4a698d06 0x6a40d982b5144a 0x12440ac825b0322 0x296e31d823a856b)) (q (w 0x11e401980bd0031 0x12c425b845508ae 0x10b45124a6b885a 0x15c0ac82e30686) (w 0x1e863fe87a0944b 0x1eec536c7fd0eed 0x1aa2538c35f14df 0x1ff43a34a738cda))) (q (q (w 0x29d63fd86d08e8f 0x178a53bc0050e4a 0x29e62b9857703ae 0x6ea08ac1150275) (w 0x1e0253dc2a50556 0x29d61c0800514ea 0x14ec53ec98b0d05 0x2a061888a7894ff)) (q (w 0x1e02541c21f0471 0x18c42b44a858ff6 0x2a262ec8574950f 0x6ea545c21f04a1) (w 0x290a157c2a7055e 0x1b6c36c4a4389fe 0x33e11580ce8db3 0x8bc36dc6730ca5))))) (q (q (q (q (w 0xc4c00485e3035a 0x96c1c98a790866 0x2a3e31b8566951b 0x1b743c987c7087e) (w 0x2a463e087a48f8f 0x1edc29a4a938e96 0x118c54ac79d0dce 0x194a54cc423152f)) (q (w 0x3ac2204a9b8cde 0x177c0dd4a9d899e 0x1a6c33786710726 0x290e52182af0d3e) (w 0x14ea54fc3f10a71 0x27cc1674aa19316 0x22ea552c5351547 0x1994238825b1532))) (q (q (w 0x195c28584cd0636 0x15c0ac81f70322 0x1d0c15b8a8a9533 0x25e2553c7910dce) (w 0x1b9c39b8aa98522 0x110431d82510e86 0x39c15b84cd154e 0x2aae2388664954f)) (q (w 0x2a660bf8aa71531 0x19cc33284710a59 0x195c1e88a990d56 0x1a0a54cc5910a5e) (w 0x231c1488a6394c6 0x27d41674aa7899a 0xa44556c23b13eb 0x22fc0738aaf843e)))) (q (q (q (w 0x1b9c3a18a8a9563 0x14ea55ac8031567 0xcd445b8ab787e2 0x1b743dc8ab51176) (w 0x15d45584ab5900a 0x2ad433f85b70b72 0x175c1c94ab5899a 0xb8c31686290792)) (q (w 0x1b9c3a182568baf 0x16e45584ab99006 0xd942bb8ab90cfe 0x2a9c55a845f092a) (w 0x96c0ca81970bae 0x7dc33281910376 0x199c3398675056e 0x2a6435486b10b6a))) (q (q (w 0x5fc0ac852f0cae 0x10ec2c7859100ae 0xa4445f4365899a 0x1a0c2db85b90ae6) (w 0x29f429a4a998cfe 0x18b40e9862694fb 0x2ac654a8976954f 0x1ac433a81f7058d)) (q (w 0x12441a183d10d52 0x15c17189090cca 0x2ae655586b0956b 0x9f4555caab0d51) (w 0x2ad455c81f7058e 0x2aee2428664956b 0x2ace1678ab30ea5 0x2140574abd8522))))))) (q (q (q (q (q (q (w 0x19c14b88171066 0x1be43a9810d059e 0x22dc12b87430dce 0x2a4c2344abf957a) (w 0xf44339852c9583 0x14b2561c6b10d56 0x1aa432983d1096a 0x7dc163827d04f2)) (q (w 0x195c55a845f1586 0x9f62c785910a5e 0x12d63138aa70bc9 0x2ad60f781970321) (w 0x6ea13ec36504f9 0x271c34043658cea 0x2b1614882d51587 0x11a4563ca9304a9))) (q (q (w 0x124444e4ac9843e 0x2b362df86809597 0x1c0a567c7c10ef5 0xbc421f47038dca) (w 0x2b4e070883295a3 0x11024fcc9f91011 0x1e6456ac6830c66 0x1cfc36f86e31012)) (q (w 0xa444bc87998e76 0x2b6607384cd15af 0x1b4636986d10009 0x1102369c28112f1) (w 0x202431d86df0f2a 0x1b7e3cc86830476 0x18a431683a90bc9 0x2b6e14086828f2b)))) (q (q (q (w 0x19da56ecab110a1 0xbc445f4adf8866 0xa4436f4ae1916e 0x1be408446df81ce) (w 0x19fa571c7430dce 0x3442234ae5873e 0x1d36372874c95cf 0x2ba629d8a6f06b5)) (q (w 0x2822575c18b0375 0x18ec12a4a0981ce 0x2bbe372874095db 0x19fa53bca77034d) (w 0x29bc29d4af18b6e 0xfc40338ae895e7 0x2bc44e88ad102a 0x1aec0dd81f903de))) (q (q (w 0xe941d886530cea 0x1ec21a822b0712 0x5bc0b980190626 0x15cc2ba82e9006a) (w 0x15c0ac831b05c6 0x22741f888ac80f7 0x1b743dc86bb0a76 0x194c333867f100a)) (q (w 0x5d400c84350456 0x16dc02b815905c6 0x6a435d85e283f3 0x7e42bb83af0322) (w 0x56403d85af04b6 0x8ea03dc67900ae 0xa4407386350f32 0x133444b81f98dbe))))) (q (q (q (q (w 0xba43198a988dbf 0x20143c98a370882 0x133429d87b90dba 0x6414081148f33) (w 0xecc1db86870376 0x29e42db81d702e2 0x45633c85730aee 0x4541748aed087d)) (q (w 0x1e6406880e11066 0x1b743a18793100a 0x14ec3db87b90dce 0x231435d88c707e2) (w 0x5641718ad9116e 0x5fc36f84cd00ae 0x195c03d86df0316 0x133419a843b0b1e))) (q (q (w 0xfc41ac407b84fa 0x1b7e39281a6822b 0x1c9633f89f90881 0x200c22086330cfd) (w 0x18ec39247998f22 0x18c42b347258c6a 0x1e063c083809533 0x2ba615482a30375)) (q (w 0x29924e3c9c70d0d 0x1acc4a882b70b72 0x1a0a532c93d0d76 0x201421f8af58c66) (w 0x1fba3c9c6dd0f26 0x2bde3de87ef8fe2 0xd6257cc53b0c36 0x2bf629d8afb94de)))) (q (q (q (w 0xfc41788aff8b42 0x227445688a51603 0xc6c12d84cd0d76 0xfc457f4b03866a) (w 0x22fc57086bb118e 0x1ec56c8b03116e 0xcd418d827d099a 0xbc42d0835880f7)) (q (w 0x2c0e35a894295ff 0x2c1635a86bb12b9 0x241c555c66d1555 0x27b64f68772960f) (w 0x1e54584c1ad058d 0x25741f88afe9617 0x232c10f89ed1616 0x250c0c8825b032e))) (q (q (w 0x2aac15b81f712b2 0x195c18d8b071572 0x164402b817f02b2 0x96c45849ed866a) (w 0x42407388cb160f 0x2bfc3bc86e10dfe 0x1ad418d8b0507e2 0xcd44f68b03141a)) (q (w 0x6ec2ee85748dc3 0x19cc33a81950726 0x11c40fb86a90322 0x56417186651572) (w 0xebc54649ed80ae 0x5640ca85750aee 0x27b435d88b1141b 0x164432b82e312b2)))))) (q (q (q (q (q (w 0x2a3619d83350b1e 0x2c0e21d86e10d6a 0x1bea585c3f1146d 0x2aaa586c739100e) (w 0x195c3708a8d1606 0x1dd2370c43b0b22 0x1ec3704a8d92da 0x186c37287f480f7)) (q (w 0x39c11e46e18eba 0x1de63f887788dcb 0x39c5694b038dfe 0x32e065822e95a7) (w 0x2052587cb03021d 0x259c29d4b1180ce 0x15d258ac10f1627 0x260c0864b178bb6))) (q (q (w 0x2c6e4f286fa9633 0x1258ec4cb087d 0x1cda365c6cd0d96 0x265c23346cd92fa) (w 0x108c590c109163f 0x232c073831b1647 0x2c1e03d8929160e 0x87c592cac708cd)) (q (w 0x169c0e48a12964f 0x89415e867f0d06 0x14341cb81550c6a 0x95412b82d90a22) (w 0x1d2c21f85350a76 0x1b8c3c887b71006 0x119c3ce87a50dce 0x2ac2594c423099a)))) (q (q (q (w 0x16d41b24ab18a26 0x5fc18d8b2886cb 0x2cae58d81089653 0x96c45d4b2d8882) (w 0x1ec5838b2915b2 0x1ec5838b291142 0x1b9c3ce8466960f 0x1104597c7911653)) (q (w 0x2cce0738b229663 0x1d5c37ec7fd0df9 0xb4c59bc109166b 0x2cee15f82569673) (w 0x2cf63d286e30e96 0x228259fc4231659 0x1ad45834b4184b6 0x2d1633686aa9687))) (q (q (w 0x95a55ac1591569 0x2d265a28b47856e 0x16443a1817f0cae 0x2a725a5cb071686) (w 0x133c41e4b4d9372 0x7dc2858a430a6a 0x5644918b4514e6 0x1b8c3a58b489487)) (q (w 0x290c21184670f4a 0x12543db833105c6 0x1644297843b0cca 0x195c5a18b4b0dce) (w 0xc6c0bf807b160e 0x290e248834280f7 0x2d12583c2e31212 0x2d0e32b859103ee))))) (q (q (q (q (w 0x43a5a4c491113d 0x2d0c0c84b4b80ca 0x1e725a1c05702b2 0x2d3e16a8a019402) (w 0xd0c5a8c3d114e5 0x29ca5a9c45f05c6 0xd244e18ac90a16 0xc6c5a1825b16a6)) (q (w 0x1ec2c8805702fe 0x24225a1c6570cca 0x12525a9c3350922 0x2d4c2c8852f1556) (w 0x195c03d86651686 0x12145a88b0696a7 0x2d0c2c8805716a6 0x1ad432b807b0cca))) (q (q (w 0x2d4602d810c9687 0x14ec06884bf08ad 0x2d4e37c87b70212 0xde25aac9970219) (w 0x29543db4b5787ba 0xfc44924b598a72 0xb8c19882b496b7 0xad62c780570cae)) (q (w 0x1b8c3a58b3b109d 0x2bb423346e38f4a 0x1b9c371874316bb 0x22b432483f116a6) (w 0xd0c1e886bb0d66 0x227418d82e31142 0xe4c25886b28dc7 0x293422b8459075a)))) (q (q (q (w 0x1644171833b085a 0x6440fb86e31156 0x22ac13e82b50cc6 0x16440bf86571162) (w 0xb8c0ac8057142e 0x15da15acb4304b6 0x18ec23346e38622 0x1d0c3ce8b5c942f)) (q (w 0x293659a810c8f3b 0x29a43ae4b5f85aa 0x2d8612d889e94d3 0x19fa15ac07b056a) (w 0x24325b1c6dd100a 0x16dc2dc815f0aea 0x200c48a86810472 0x1b9c35d82910e6e))) (q (q (w 0x87c59386330f3a 0x2d9e071810e96cb 0x163c0bf831b16c9 0x246413e82b51172) (w 0x28325b2cb4300f6 0x283635d891305c6 0x2aca5acc50b16b1 0x199c5ac86b3056e)) (q (w 0x275c3d84ab3843e 0x12841e3851d034e 0x14ec30982bf0572 0x1ee43f582cf0a72) (w 0x81c40286dd0eaa 0x2acc56286810416 0x2454488887d0522 0x24342dc85a10d76)))))))) (q (q (q (q (q (q (q (w 0x1aec48a83f1141a 0xcd419d88f7113e 0x22e413e8b651212 0x16440bf86571232) (w 0xad45a1807b0b1e 0x2c1c480834293af 0x248c02b815905c6 0xd0c2488900941b)) (q (w 0x240602b815905c6 0x2ace11d86350d05 0x2c1e36e8739100a 0x28925acc53b0f72) (w 0x24064808335090a 0x24079831508b1 0x194c0ca822f0aea 0xb8c1a18485085a))) (q (q (w 0x2992512c05702b2 0x142c2ba89a1097e 0x2c9c56481950842 0x289419a8491141a) (w 0xe242d785b50322 0xb8c48081b50372 0x5fc0ac86570636 0xa442c7859100ae)) (q (w 0xcec5ad8a4e8713 0x1b743dc853b0f3a 0x1a0c40188050dce 0x198c4d046dd8636) (w 0x192433386dd097e 0x1aec55e82b70d66 0x5fc0ac865705c6 0xa444eb859100ae)))) (q (q (q (w 0xad403d838907a2 0x198c5a9438993ae 0xfc4210879d0dce 0xcc441e8839164e) (w 0x275c0bf831b0676 0x14c434146dd908e 0x1244373880316a6 0xd0c21086330f3a)) (q (w 0xb8c22f8b271592 0x10b45a948058636 0x95c15f882a9343 0xfc44d086e70e86) (w 0x20f419a84851072 0x1aec42386dd100a 0xa444eb805702fe 0x37c52b43898712))) (q (q (w 0x87c0bf82910712 0x1c04516823a8713 0x1b9e06f86dd8212 0x24044258743851e) (w 0x256410f89d70676 0x144c43548059686 0x24a4506cac91343 0x5fc18d8389100a)) (q (w 0x273429c43899686 0x2c0c086480588d2 0x28b6188845c944b 0xfc4402851310a1) (w 0x22ec45b86bb118e 0xcec15a831b0712 0x5fc5064a4f8662 0x293c13e88cb1252))))) (q (q (q (q (w 0xad45a1831b0676 0x199455d8a4284fb 0x25844284a0d85c6 0x1efc3e0875b1487) (w 0x1aec46383f10a76 0x20cc46584d5052e 0x7741c488c51202 0x2d0c1718343090a)) (q (w 0x9f4506807b056a 0x1ee32b805713ae 0x231c2dc82970d0d 0xde418386bb117e) (w 0x43429d805b07ba 0x135440186f90f6e 0x24043ce88331022 0xe2445d88cb118a))) (q (q (w 0xad45a1831b02fe 0xcd402b827d141a 0x275c32b807b0922 0x203439f8ab280f7) (w 0x9f64f9853a83bb 0x18b215ac3f11009 0x27ac54e43898d82 0x8e24ebc423099e)) (q (w 0x16e433f49f593ea 0x295e2168478949f 0x29962df829b0d01 0x1f041f987bf0a75) (w 0x27364e68532953b 0x1ec2559c60f05a9 0x272628e83811392 0xb52159c2750565)))) (q (q (q (w 0x14ec3df87c10eb6 0x2af654984668f7f 0x2034527425984b2 0xd0c24988a29607) (w 0x2ae435883d10cca 0xb8c0ac819103ee 0x15d44954b4380ae 0x200c34085b70b72)) (q (w 0x22f4148879d1022 0xadc55f4b539236 0xf441e483d50d62 0xc6c5a984930686) (w 0x245255fc66505c6 0x24942478b270846 0x24625adc933118e 0x24a42478b270846))) (q (q (w 0x2d6c55f89371196 0x19b41b286650bae 0x5fc2da86670ce6 0x2afe02b831b02b2) (w 0x2d6e16984ab04ad 0xd0c5b2c4930cc9 0x65455f86a907a2 0x2d0c12d818b0332)) (q (w 0x195c2c7807b156a 0x2da602b82e30b22 0x2da448d8ac91179 0x5fc55f86a90a16) (w 0x96c02b8ab50636 0x2d0c0ca81990316 0x195c2c7859100f6 0x2b265718256957f)))))) (q (q (q (q (q (w 0x149445e890b01ce 0x2946528868095c7 0x16e410f80e70522 0x22f448589371256) (w 0x19942eb84891266 0x199c339836513da 0x5fc57186a90b6a 0xadc5558abb02b2)) (q (w 0x62c55f833b1572 0x195c55a8b4304b6 0x1ec2c8858f00ae 0x2aae32b866493db) (w 0x15dc55ac3af0ae9 0x2afe0708b229573 0x39c41f89011215 0x240603d893101be))) (q (q (w 0x1162571cb3705a9 0xa5c16a4b37885a 0x2da612d88bc9687 0x8e4319815f16a5) (w 0x22f4148821f164e 0x246c3ce88110e6e 0x163c18d817f04b6 0x1ad449b86bb1266)) (q (w 0x1ec4f686bd1146 0x1e7612d88a28b1f 0x2d4e03d89ed0d7a 0x1af45b5c96110b9) (w 0x8ec39c88070eaa 0x22f4148821f1202 0xcec35a893716a6 0x1ec4f686bd0b1e)))) (q (q (q (w 0x1cec52e86868b1f 0x1cee31c85688e73 0x1ff43a087c9047a 0x1d0640788090ebe) (w 0x240631683a90c51 0x16124f6cb1904ad 0x110258cc4670c6e 0x156c2cb4b5389b6)) (q (w 0x29743e44b6d8cae 0x2dbe291847494bb 0x2dc6219851f08e9 0x11025b9c43508f5) (w 0x1f5a5bac969138a 0x28143e84b778f82 0x15642dc85870d02 0x28165bb877a8fa3))) (q (q (w 0xd72587cb0f06bd 0x18dc2c44b77951a 0x2dee4bf835c96f3 0x2cc25bec7fd0fd9) (w 0x1852598c4230642 0x1f5c2c4496f92de 0x9643d286390f82 0x10142aa47a588ce)) (q (w 0x1a125c0c4f316ff 0x1f225c1c44513f2 0x1f043e647c98ffa 0x2e1651885668ffb) (w 0x4a23eac7f10fa9 0x2b84221413f827e 0x153a5c3c3490846 0x1a025c4c51f09ca))))) (q (q (q (q (w 0xd4c2b74b8b8b72 0x1f2e3f887ca971b 0x119a3bbcb7d0eed 0x120452b4b7996f2) (w 0x2df62e6869894af 0x2e3e49283211205 0xd7a5c8c04d0b2d 0x1aaa3bdc7c10ef6)) (q (w 0x196c2cb4b938c8e 0x2e5e208862c972b 0x125ccc3b70111 0x196c2ca46d98db2) (w 0x2e7629284769737 0xdda5cfc5590b0d 0x1d7c3ae4ba18672 0x2e8e1fa861a8ebb))) (q (q (w 0x2e9619085590b11 0x1c025d3c41106ed 0x3c08147fd8ffa 0x13bc22b4103820a) (w 0x2ea62ad8592820b 0x15d25bac42316e9 0x271c1684bab83a6 0x1d7c38842d18b72)) (q (w 0x2eb619c8ba68e23 0x1ac435685f706c9 0x94c15b86ac975f 0x1d8a5d8c6350cce) (w 0x2a1617e8381150a 0x1abe357863f0d61 0x1ac648382f11285 0xd1a117c15b045d)))) (q (q (q (w 0x16c4301434785c6 0xd1617183448c07 0xd0a2aec2e70ab9 0xb9421c434385c6) (w 0xc6617083188873 0xc52189c2e10625 0xb8418b431585c2 0x11f6243847c862f)) (q (w 0x17820c8c1590321 0x16bc2f145e18b5e 0x17962d785e48bc7 0x5da0bcc15702f1) (w 0x55c0bd417782ae 0x5f60ab817c82f7 0x2aea0c9c1590325 0x9fc0654abb8cb2))) (q (q (w 0x9fe2d385ca8197 0x171a2e4c5a70b91 0x54c0c345c78b4e 0xbfe16c82fe830f) (w 0xcb217ec2d905f9 0xb6c195432d85b6 0x5960a881648657 0xbea2e5c5a90bd9)) (q (w 0x5440b342fb85b2 0x5a60a8816882cf 0x175a2f6c59d1749 0xe444ca41af835e) (w 0x26561c88a6a8baf 0x263a3e8c59b0fa1 0x1b5c002498f82a2 0x1b3e36780048daf))))))) (q (q (q (q (q (q (w 0x69a002c6d50009 0x1c8c0d346d58e42 0x69e39381a68e43 0xe020e5c72d0395) (w 0x1dfc1c047238efa 0x1cb63c183808e4f 0xe023bec7850701 0x1e241d143818f0e)) (q (w 0xe8e3c583a28eff 0x1c3231ec7f90c79 0x201c0e5470d9022 0x1dfe403877e8397) (w 0x1bc231ec8070c79 0x1fc41d146f18fe2 0x1c063e087008747 0x1c2a387c7c10e1d))) (q (q (w 0x1ffc36a470b8ebe 0x1c8e3ff87228dab 0x1c82367c8010d9d 0x200439347219002) (w 0x1bae3fd86ea8e4f 0x1c52379c7fb0de5 0x1fec38e47158ff6 0x1d7e3fd87628e3b)) (q (w 0x1db23b1c7fb0ed5 0x1f94002476b8fca 0x69e3f281a6800b 0x1bb2396c7e50e59) (w 0x1ed43b246ed8f6a 0x1db63da876e8ecb 0x1eca3b7c7b50f59 0x1ed436b47838f6a)))) (q (q (q (w 0x1df63da877c8daf 0x1c62377c7510ddd 0x1d4438347198ea2 0x1bde3a886f68e0f) (w 0x621c5c38b0031 0xb8400c42e585ca 0x1d46474801885c3 0x6216bc2d70031)) (q (w 0xb9c00c42e385c6 0xe161c2801885cf 0x621c8c3910031 0x237c00c47859136) (w 0x1e2646780188f0f 0x623c5c8d30031 0x23b400c47ad91ea 0x1ed646b80188f67))) (q (q (w 0x623e0c8e30031 0x22d400c47e591b6 0x1fe640d80188fe3 0xe4a00cc8370031) (w 0x21e41c94017802e 0x3600683928ff7 0x1fea009c0130725 0x5742ae43939116)) (q (w 0x32e0ad80ca8abb 0xb5a3a8c8890ea1 0x57417342d790ee 0x1e16437878485cf) (w 0x1e223c3c8850f0d 0x21fc3c5478990f6 0x1eb644a87ac8f17 0x1ed23d9c88d0f65))))) (q (q (q (q (w 0x221c3e047b59102 0x1f9644187e48f83 0x1fe23f8c8730fe1 0x20bc00c47f99026) (w 0x175e1c385d68033 0x15e23fdc63f1329 0x12fc32686870b6e 0xb923ffc45d08b2)) (q (w 0x115c22e84310612 0xa44425480189de 0x88453b4807851e 0xc1c1bc42238446) (w 0x5c47848118822 0x204e4aa800d0026 0x94a40dc2bf04a5 0x102c31348378e9a))) (q (q (w 0x149c00948798b9e 0x76434d488b8a42 0x192445ac5e11137 0x268c22b845d075e) (w 0x16e45d148cf89de 0xc8446048d3841a 0x17bc31448d7916e 0x1ab40fe82c691b7)) (q (w 0x1b4246fc66d14e6 0x1194234842b0646 0x146428b877c91c7 0x23b610f881a91d3) (w 0x23d614882971065 0x215a45ac8b50d2d 0xebc45a4995857e 0x269c33689a388aa)))) (q (q (q (w 0x17bc4c84a6b89de 0x2e8e10f8aac9323 0x1f2c2b44ba5857e 0x19fa5d9c6310e7a) (w 0x25b44c485690c62 0x109c2128a74976b 0x2ede070844694eb 0x2ee626780e1146d)) (q (w 0x43c5ddcb1b088d 0x2efe26780e1177b 0x8ea579caf306c1 0x2f0651489e5148a) (w 0xe025e1c66d0d59 0x14d25e2c3e507da 0x142c3544bc78a1e 0x89453b4bc98bce))) (q (q (w 0x2f2e113825294ef 0x2f0a5e6c4c1087d 0x13045e34bcf8cba 0x2f4e06b810897a3) (w 0x94a5eac5291025 0x26042208bd78c76 0x42437d86f913ca 0x2f6e338869a97b3)) (q (w 0xa8615081a70e9d 0xb5a002c0050de9 0x1a6a3a7c0f501fa 0xcbc4bd4bdd8766) (w 0x2f8627c89fa97bf 0x11d405f80fd1431 0x139c29484bd08ae 0x120c5ef8be11026)))))) (q (q (q (q (q (w 0x1974336842d1122 0x1dde3bb836097c7 0x1b5a5f2c0fd08ad 0x1cc05a4be781a6) (w 0x16dc3094be98106 0x14ea5f6c9ff17d7 0x1c440a14bef87da 0x2fce266853a97e3)) (q (w 0x169c2d6868112ad 0x16e42668bb497eb 0xec4017831497ef 0x2fe607d813d08b6) (w 0x115a5fdc5ad0cfd 0x1a0a5fec0fb0906 0xb6421f4bff8cd6 0x3440874c0185ba))) (q (q (w 0x1c8c3ee85c89807 0x1b5439745c98b4e 0xfe4391878c980b 0x197c19a84748f1b) (w 0x10b42418478980f 0x302e35b8a729813 0x95a606c6b7179d 0x2fea607c1e303c2)) (q (w 0x7043434bfb8b4e 0x1f1a609c5c31823 0x2ffa60ac5c105ee 0x140774c17850e) (w 0x79c0f08b9e800b 0x30661e38584973f 0x1b443994c1b8786 0x30762f7862c8e67)))) (q (q (q (w 0x51260fc5590acd 0x34c26f41458226 0x1cb436887ab01ae 0x192c34d4c218f02) (w 0x18e42b3464b8496 0x78c0f281469847 0x309e19a8592984b 0x10b422d4c298bde)) (q (w 0x30b614082ce9857 0x10b45fe4c2f856e 0x30c654c868097fb 0x15ba619c03505c1) (w 0xaec1674c358cfa 0x7940a24c37850e 0x78c0f28140828b 0x30ee1f983609873))) (q (q (w 0x3400b80130f0d 0x30460e18c10987b 0xc6261fc7010211 0x3ec22d4c418762) (w 0x55c6194c43885a 0x311616082d29867 0x311e2d385ab0acd 0x31264688c091199)) (q (w 0x312e22c83ad0a0d 0x27fa626c5f514e5 0x28a627c2ab0baa 0x1adc4e540818102) (w 0x314600b82e28147 0x314e3be87df0b8d 0x313a62ac9670219 0x4c3da4c4f8d6e))))) (q (q (q (q (w 0x248e4918017001a 0x29be29c8a6f06c1 0xdc262bc2971091 0x12440984070602) (w 0x2f7c23a847b0a52 0x316619b842d0cba 0x14ea62dc42d08fd 0x300c6154a7194e2)) (q (w 0x29bc3e182e90e06 0x109421f4a6f8a72 0x1bf43ab82ce9807 0x2cd659a810e98bb) (w 0x317e27f84eb1025 0x432630c70f028d 0x1de41b04c638e06 0xbd41ae4c658dfe))) (q (q (w 0x31a652e856698cf 0x301e241842d180d 0x6ea635c7d30b11 0x19c42cb859303f6) (w 0x1a7c34d85d50c8e 0xff4203881298db 0x11641d6831498df 0x2407a8c7188ae)) (q (w 0x31d62f9859898e7 0x11e423a80550201 0x31e60098c3298ef 0x11641d6800d0629) (w 0x191c2ca4c7b88ae 0x31f635d85ef0d52 0x1ec35486470b25 0x31f635d8c7d0bde)))) (q (q (q (w 0x298a63fc74d0fb1 0xb3a531c4d5052e 0x128428e4ac39586 0x2f362128bcc8a3b) (w 0x3206216848508ad 0x27b2641c6bb1575 0x1ad44ff4c85857e 0x16dc25f87c6990f)) (q (w 0x32263368c870d36 0x1062645c5b90c35 0x3845ec4c8d8792 0x32462668534991f) (w 0x14d21f7c3ef0a75 0x133c6474c9389aa 0x43c4b38538991f 0x13342dc87c6992b))) (q (q (w 0x3ec07e8018992f 0x326e4b685669933 0x3146197833718a1 0x254400b80130f65) (w 0x327e5e2853a993b 0x1d4c650c98104a5 0x329607a82e29947 0x329e30d8af70a6d)) (q (w 0xde2654c42d1365 0x19fa182c409060a 0xba45ab4cab8cd2 0x16fc4e382d496af) (w 0x1b41bb4cad852a 0x289c18c8374995f 0x32ce3e1853a9963 0x64264cc0f51931))))))))) (q (q (q (q (q (q (q (q (w 0x7ee2cb859303f6 0x111a039c0730609 0x289c20f430593ce 0x16cc2ae4cb586ee) (w 0xddc016836e996f 0x32ee18c836e9973 0x1a1a65ec0f508b1 0x279c2204cbf8502)) (q (w 0x7f43014cc18a6a 0x2f3e5e78a731987 0xb92662cbdd190d 0xc641b84cc7886a) (w 0x332e2fa84b49993 0x269a666c0870279 0x1992667c5d309f2 0x92a668c6550d76))) (q (q (w 0x1dc41964cd38456 0x30ee0338c3a99ab 0xf7c1ac83c30a71 0x3366030810c99af) (w 0x2d4a622c2051889 0xd3c0864cdb81c2 0x337e5cf82d299bb 0x3062670c2bf10d1)) (q (w 0x17042b34c19863e 0xa5416a4ce385da 0x339e1d7831499cb 0xd841ac80610659) (w 0x306e60d8538865b 0x171c17e87650fbd 0x170417b896a8ecb 0x3282674c98913ca)))) (q (q (q (w 0x258453187530c6a 0xafc0a34a63857e 0x3016602820e99d7 0x9420c9c193033d) (w 0x952128c2bd0306 0x33b639486d7030a 0xefe1df83bb0b09 0x1f8c2e54c1b9836)) (q (w 0xb641ac88cc8fc7 0x82416a4cef85b6 0x33ce28a853899e3 0x59267ac52908e9) (w 0x19746144cf7838e 0xbe407284469853 0x164c2c7859499f3 0xa44340458f8caa))) (q (q (w 0x14241c3850499f7 0x1426289884e8a0b 0x14e267ec30702f1 0xfec2a94cff87e6) (w 0x340e04580b29a03 0x1a5a682c4ef08b9 0x1fbc3094d078b9a 0x234a685c7a31a13)) (q (w 0x30c23bbc3f50eee 0x18dc5c148d38b72 0x28e42224b838c62 0x1a142b386330f9a) (w 0x12c5c844459706 0x2e462e7862e9707 0x34363db897d08c9 0x234a687c4d51161))))) (q (q (q (q (w 0x31a434348d38522 0x14d2634c2910b72 0x18cc53e4d119a1a 0x34564be89689a27) (w 0x344268bc3f70c35 0xfdc57c4d198a26 0xc844024d1b841a 0xd1268ec3f10a26)) (q (w 0x161268fc47907a2 0x14ea690c5e9063e 0x3442691c61915ee 0x33f2692ca7d0c66) (w 0x1d8417e4cfd8612 0x2a8434342fd8d96 0x2a862ed869c8ec3 0x349e2e881730ae9))) (q (q (w 0x34a62c9807b0b29 0x15d2695c5130a71 0x156c2b94d2d8ab6 0x34c6216847a9a5f) (w 0x1e12699c48b1139 0x2eda69ac0fd01ea 0x156c6944bb785e2 0x277c2c24d378cae)) (q (w 0x1e0269dc4691a73 0x34fe0b28d3d8e2a 0x140a6a0c9df0b11 0xcd41b74d438706) (w 0x10b422a4d458916 0x352632a8bc29a8f 0x12346a5c30708a9 0x287e2408a1e9a9b)))) (q (q (q (w 0x2c664be8a3d1631 0x1a7a68acd150df1 0x10443174d4f89de 0x354e5c284429aa3) (w 0x15a26aac2f1088d 0x34426abc5590b36 0x130c2868d598852 0x2adc4c586869ab7)) (q (w 0xb524c5c4d10b7a 0x357614a8c119822 0x94c5e5818314ed 0x12a42204a7784ae) (w 0x156c3294d5f8942 0x358e10f823a9ac3 0x115a6b2cc3f0e7d 0x22626b3c4550066))) (q (q (w 0x35ae4598d6984b6 0x133c5ddcbbb0211 0x3140804d6d81c2 0x35c638181089adf) (w 0x133455b89e71801 0x30062668c0093cf 0x1c0c08480e71ad5 0xb6c16e84670f4e)) (q (w 0x206c4294d7391aa 0x96c4594d75843e 0x1d3444c8d751aef 0xb6c16e84670f4e) (w 0x35e606f81089aeb 0xb4a6bdcb290ea5 0x28bc11d4d7d857e 0x1044243854a945f)))))) (q (q (q (q (q (w 0x3e4184845c9aff 0x2b6e56d824a9b03 0x164a6c1c4170aa1 0x196c2fd8d858662) (w 0x196c2f786a89b0f 0x362e32f8c269b13 0x363600b800d05ad 0x11ea6c7c0eb0475)) (q (w 0x75c0bb4d918cbe 0x1ffe18387fe9b27 0x116a4fbc65f13ed 0xc1c22c4d958ae2) (w 0x366619a83749b2f 0x32ea6cdc4fd0d39 0x1c540b34cbb9972 0x367e41b87a69b3b))) (q (q (w 0x1fda6d0c0e71775 0xb7e16f82dd0cce 0xa0416f86b50d35 0x1e6c3c88aef12f2) (w 0xb6416e80e70886 0x1b0c52442df843e 0x369620185529b47 0x11ea4cbc9970211)) (q (w 0x11e26d3c47907a2 0x273a6d4c659090a 0x1cdc11d4dab8caa 0x12243324dad8fee) (w 0x36c631e879e9b5f 0x4126a4c6b51a91 0xeb422c4db3891e 0x312c22b4db588ae)))) (q (q (q (w 0x57c101819e9897 0x8e416a817f1b6f 0x22cc10f8291164e 0x2bbc3ae88991ad2) (w 0x1e9c381810d00b6 0x2c9e16d82dd08ce 0xcec4bd4db991aa 0x1aec55b88ea9b77)) (q (w 0x36fe65182ce9b7b 0x289a6e0c4350201 0xb6c2354dc3866a 0x13b422e446b85ba) (w 0x371e32a86649b8b 0x15423c4dc98d7a 0x12e408e405588ea 0x372e1d785e08973))) (q (q (w 0xb7422180e71aed 0x121402a4dcd85b2 0x2aa26e7c659085a 0x39c221879b15de) (w 0x1d2a6e8c2d905ba 0xafc0a18dd38e1e 0x122c3324dd59036 0xf2c21980129baf)) (q (w 0xddc513847b08ee 0x12c02986590916 0x122436386648097 0x17342ba4dd98cb2) (w 0x3776029847a9bb7 0x5da593cb2711e5 0x9142ba45dd8bba 0x378632186649bbf))))) (q (q (q (q (w 0x1ab26f1c0670219 0x19546f2c6a91986 0x10b42418be09bcf 0x37ae1fe83789bd3) (w 0x37b625d84b308ad 0xce42ad818d1729 0x37be3a6881a972b 0x37c631f864900a9)) (q (w 0x15326f9c21f0c79 0xc1c22e4df5880a 0x37e6292854a9bef 0x36326fdc43108ad) (w 0x18aa6c6c8e70026 0x76c2f1462b83e2 0x37fe2188d969bfb 0x28fa700c55b0aed))) (q (q (w 0x28bc2214e038a3e 0x381616c82dd145f 0x381e1e583cd0d5d 0xea422a86490d2d) (w 0xcd42cc4e09874a 0x19643324e0b8cbe 0x4e604381389c1b 0x23ba566c2951599)) (q (w 0x7642f14e0f9b8e 0x23bc35e8e0e9c23 0x384e21980549c1f 0x123c46884891ae5) (w 0x23426b9c8ef1c1e 0x199445984911666 0x23ca599c2db04b6 0x28dc14884bf05be)))) (q (q (q (w 0x22cc10f80e71c0a 0x23341f8889904b6 0x2aec33288d10916 0xb646ba88d50cb2) (w 0x185a16fcd7311b2 0x1ad45934e058fde 0xa4411c4b2785be 0x167c4bf8cee9c1f)) (q (w 0xb7446683f112c6 0x12144f388d099df 0x359c05e82d69c2b 0x12fc23c80551902) (w 0x196429c8dbd0a16 0x1ec6db4dbd885a 0xa4423a82d50472 0x34dc45986a5043e))) (q (q (w 0x226447088dd04b6 0xd6c2cf85a100b6 0x1d745778a6d06b2 0x10b46de87c30f76) (w 0xb6416d89e711a2 0x233470a82df0cb2 0x35cc46c8b2711aa 0x34425f8b5880f7)) (q (w 0x10b41838d9708aa 0x23641488dd111a2 0x2c9c46a848b1ae6 0x14a46c649e780f6) (w 0x1d3c2bd80550766 0x2f7c6cb84550492 0x30023a7c42d060e 0x1d3c46884cd13d6))))))) (q (q (q (q (q (q (w 0x22ca3a7c48b0cb2 0x235446c874f13ce 0x1d3e6b9807b164e 0x363416b85291c25) (w 0x359c41a830101e6 0x12fc26a8c8108aa 0x23442168bdf0ec2 0x23742dc82911ba2)) (q (w 0x35cc46c86590e9e 0x1ec59388d50916 0x31c624407b9ad6 0xb5c3fd85290ca6) (w 0xc2419b8d8d0aba 0xddc5ef8301060e 0x234403b842d06f2 0x239c43b8dd104ba))) (q (q (w 0xfdc40c83dd0cb2 0x233459388d50916 0x35cc46c807b07e2 0x22622aecd691166) (w 0x157419a837700ee 0xfc440c88cd0916 0x236403d83dd07ee 0x1ee59388d51ae6)) (q (w 0x19640fd804b0b2d 0x142c29c404b866a 0x1ec35a88f28abb 0x156c025407b85be) (w 0x1ec66888ea85bf 0x122c668474f8916 0x23763a78db88ff7 0x23ac4f3c6c11b8d)))) (q (q (q (w 0x2ccc44c49eb80f6 0x23cc36089eb0cc2 0x235403d88eb11ba 0x2c6c085474f8e9e) (w 0x19b41568b7c91bb 0x35d464188d491e7 0x43a4f5c07b11d6 0x37343cd870301ce)) (q (w 0x35dc44c89eb11a2 0x2cec4294b1b9132 0x28240af819f02fe 0x206410b825b1166) (w 0x2bbc58d805b00ce 0x23446e6879b0e9a 0x1d3c466889913d6 0x1e7a03dc07b11d6))) (q (q (w 0xff4316474f9936 0x239443a8c049033 0xff4183836e90eb 0x17e431448e5865e) (w 0x27ae198837691d7 0x14d258dc5f50c59 0xd1423a4b278a26 0x2d661838d469667)) (q (w 0x11e203dc07b11dd 0x19342b94c018866 0x15dc6c98572980b 0x10441bc4c498c9a) (w 0x35a63628a0e9a8f 0x19b42e686b70d2d 0x35ce11a863c9ad7 0x269a6bac4ef08a9))))) (q (q (q (q (w 0x149c6264d778d72 0x3636156824a989b 0xc626c9c291059d 0x36de1b78cb9075e) (w 0x332a6dcc0e70211 0x332e35f83830802 0x4c00680170f15 0xd0466349139226)) (q (w 0x331e32f847708f2 0xabc2f982130c51 0x196c2c94dbd8d3e 0xe8425083809b9b) (w 0x166632d85989ba3 0x123c3324e158bde 0x386601a81769c2f 0x191c2ba857303aa))) (q (q (w 0x1b042e68a0f0d2e 0x34862cf8d209c37 0x36e06d80ed0db1 0x33a076c4cd0f25) (w 0x380a3c9c43101ea 0x4a701c4e30866 0x94a70ec3fb080a 0x387e4be8981133e)) (q (w 0x1a5c0ec82710375 0x3464e4e218d36 0x90c1174c9d92a2 0x88c11d4e238182) (w 0x19742198cf48447 0x27ee27689fa99eb 0x1a1a6cecd9d0dbd 0x28a414d8239038e)))) (q (q (q (w 0xeec1954e259312 0x21b612d886c9c4f 0x383e0a881551c1d 0x38a63a58a9112d1) (w 0xc842f689df08d1 0x135414b8a7c93bf 0x317662e81089c57 0x15aa654c4831951)) (q (w 0x2b1c2324e2d85e2 0x38be32c8dd6958f 0x365a718c173162d 0x952719c42d0906) (w 0x223a0a9c15502a6 0x196c5a2486d90da 0x156c6134e358bde 0x38de1d78312984f))) (q (q (w 0x31d271cc3f30a75 0xf4c1a14c758316 0x21c271ec5951c77 0x116a707c86d1c1e) (w 0x28a47074e3f860e 0x20662fa88189c1f 0x39060c683390b2d 0x54a721c49119a1)) (q (w 0xde2707ce0f0e8a 0xea42b94e458752 0x39262f7858e9c8f 0x54450489e102a5) (w 0x2fba4f0c86d10e2 0xf741b74bef8996 0x1a6a725c2e90636 0xa0411c4e4d89ee)))))) (q (q (q (q (q (w 0x20b427e866d0d36 0x28a4380810901be 0x5540a987450e96 0x21f4436887102a2) (w 0x1ad4707889313c2 0x15520a8ce0f1126 0xe6426f41538796 0x1044246855482ab)) (q (w 0x21b61ee8538905b 0x11620a8c151111d 0xd4189487181a2 0x174c205862e90fb) (w 0x5242098be8911f 0x27861db8dfc9127 0x38d25f4c42d1b51 0x120c5ac4da98d6e))) (q (q (w 0x2046246881096b3 0x34a263ec65b18f9 0x122c6e14d298cae 0x37f61d38e089b87) (w 0x23ca704c6571ac1 0x120c47248f38d6e 0x37462d38dd091cb 0x20022ebc4e70bad)) (q (w 0x135c6744801891a 0x33163368cc499d3 0x29aa1c7c38f1995 0x120c62c4a6b8d72) (w 0x2f3e32e8bce98b3 0x1dda656c20b1959 0x1ad464447778b42 0x31ce2188c729913)))) (q (q (q (w 0x3052662c6b51989 0x1dc4134c1589ae 0x1bc4784ccb915e 0x2f45b94e0f915e) (w 0x1304265838096e7 0x54406e8be69c6b 0x192c3248d9497cf 0xab427e869b0d3e)) (q (w 0x5c63c4d9581f6 0x66c1b6862d0bf2 0xebc0bc85e1062a 0x115c22d81bb006a) (w 0x19c4337815703ae 0x192c34f85b50c92 0x13f407d82ad1442 0x31e60b1823c8c97))) (q (q (w 0x29ca17ec15105f9 0x1afc6c14e4f8d72 0x19bc2758a209b07 0x394e1d7869e9ca3) (w 0x15d472ac3ad10f9 0x110c06d8e349caf 0x119a06dc15115a2 0x396e1908e598856)) (q (w 0x1cca68acd150211 0x1cce0a8820f10ea 0xfc443ac5b90ec1 0x397e19085849cbb) (w 0x24f461e4e618ab2 0x1754155869e987b 0x1044246854a9cc7 0x2adc5da87b89ccb))))) (q (q (q (q (w 0x1ec428d4e678b72 0xc842334e698e4e 0x39b64bf84669cd7 0xbb4737c5bb0acd) (w 0x3f46524e718c6e 0x1974219847e994b 0xe04263843e9ce7 0xbf60a886d905fa)) (q (w 0x10fa73ac22704a9 0x26244f284d715ca 0x39de2fe859895cb 0x1a8e35186a10ca5) (w 0x153a543ca871715 0x1ad4539415382a6 0x102c27a85509cf3 0x7840f686189cf7))) (q (q (w 0x39fe14a86829cfb 0x11da651cca30599 0x2dc2740c049009a 0x1192741c65f066a) (w 0x1dc41954e858a2e 0x3a263ae82cc9d0f 0x14d2745c64d08b5 0x1992746c5390732)) (q (w 0x3a4632c8e8f8d82 0x1b3a365c1510d95 0x54453a46cf82a2 0x1b660a886d894eb) (w 0x1b5a368c1510da1 0x54439446d782a2 0x1cae0a8872a8e53 0x1b5236fc1510dbd)))) (q (q (q (w 0x54439046d582a2 0x69e0a881a68e43 0x284a471c15111c5 0x5441504a1382a2) (w 0x30860a88c208543 0x33b2002c1510009 0x54453b4ced82a2 0x88e0a8822294ef)) (q (w 0x284a0a8c1511b39 0xc241ba4d9d87be 0x1b5c38f81869d27 0x3a5e39687aa9d2b) (w 0x1b5c394415582aa 0x3a6e38981669d33 0x8263c682091425 0x163274ec0e71559))) (q (q (w 0x1b2c3744e9f8c72 0x1b5c38b4ea180d2 0x1ca438281449d47 0x39e20a2c6d70da2) (w 0xfc430c4ea58caa 0x14342608cc09d4f 0x3aae0708d149d53 0x5c00680130fc9)) (q (w 0x1b641c049319262 0xf7c18e83589d5b 0x3ac62e6862e9d5f 0xdc2729c3ad1ca5) (w 0x359c0148eb3874e 0x20ea75ac3011b6a 0x2baa75bc0e701be 0x3ae62cc8aeb82b2)))))))) (q (q (q (q (q (q (q (w 0x263a5bbcb770acd 0x263e11c823b004a 0x3aee0d481b30561 0x197c0c683410b2d) (w 0x144428687809d7b 0x3b0625589609d7f 0x363a761c2bf04a6 0xbac7564d8f851e)) (q (w 0x3b1e02683429d8b 0x3b262ca80570b25 0x1d8e3c087630655 0x19646e7842d1665) (w 0x3b362df8a129d97 0xd6272fc6391cbd 0x196c3554ecf8642 0x3a1e36c8e869da3))) (q (q (w 0x38662ba8e190ae5 0xb8a769c2810495 0x119a05fc033017e 0x10b46b34ed597ae) (w 0xafc4324ed789de 0x3b6615e8a1290cb 0x269276dc02502c9 0x345276ec7531302)) (q (w 0xb1c3554edf81ce 0xa0c146872a9dc3 0x3b9614a8a129dc7 0x1b7a5bcc32916f1) (w 0x131c33f47158e2a 0x15c6ee4ee78cd2 0x3ba602b83449bbb 0x15d2775c5eb1425)))) (q (q (q (w 0x3b822d7c5b30b5e 0x16c40dc81b50caa 0x294c4d241b58b6a 0x16d61058a128373) (w 0x6d2455c25b1155 0x25f47354a538d6a 0x26041288cec9dc3 0x1d4c0b1816101aa)) (q (w 0xb3c4fa8aad0cd6 0xa4410f88651586 0x16942dc88ab118a 0x251c529895911ce) (w 0x25442d985b10b1e 0x27d20dac1b50d76 0x2314148821f10ca 0x24f42d7815f1156))) (q (q (w 0x6d65298959036a 0x2f022d2c74f12d1 0x2a341ac45af81ce 0x1ee455b45b18ace) (w 0xd2e1a586128b67 0x1be23a7ca4d05a5 0x2cd416a48659632 0x19fc4fc8ad09157)) (q (w 0x239e4f88ab6918b 0x110a49ec0510689 0x354676494785e2 0x15ac67b856692a3) (w 0x39c1788bc092b3 0x294e2e18d3e949b 0x2a3617884c71805 0x15323eec6d50fb9))))) (q (q (q (q (w 0x128433f4bc18826 0x130c5e24c038cd2 0x1a0267bc5350a72 0x1aba69fc66b0516) (w 0x82c1664eed856e 0x14e2778c2951ddf 0x132c29d4ef3978a 0xfc01e8b5c9deb)) (q (w 0x3bde02286d896bb 0x1c6a77cc1650add 0xadc1674efb8e42 0xef41e183589dfb) (w 0x3bee77d81869dff 0x28b2572c42315c9 0x18c42c34a2d81f2 0x144c4cf881a9e03))) (q (q (w 0xfbe26883ee9e07 0x2de2782c2bd05a5 0x72430d4b79830a 0x278e17889e28393) (w 0x2d32783c4bf0a75 0x67a5a6caef13ca 0x6d44aa417d82fa 0x255601f8ea0836b)) (q (w 0x119a784c6b91785 0x2922785c6d90652 0x1eac26e4f0d8d8a 0x170c34044dd8e5a) (w 0x3c3e33586808e5b 0x2a12788c613129d 0x42c1e18021069a 0xe744b48d5f08ce)))) (q (q (q (w 0x3c4e21184410886 0x3400980170fe1 0x3c5e18e83809e2b 0x341a396c2950e59) (w 0x231c78cc6b90cda 0x3c6e45e88cb117e 0x3ab278ec2871e1d 0x1fda78fc2f3063a)) (q (w 0x184a3fbc5ad0b56 0x37321e2c3bb078a 0x1e02790c5ef0ab6 0x2102791c4d7098e) (w 0x15ea792c92b09ee 0xb0436f4f278b9a 0x18d433f4f298576 0x232c6b588c69e57))) (q (q (w 0xc8c78f4f2d917e 0x9c450a4f1f85d6 0x7543208baf14e6 0x1734793857302ae) (w 0x28560da866d16fa 0x196c2ad85ef0b29 0x13cc6268f149e4f 0x1ae478d88c709c6)) (q (w 0x15ca78ac1b5117a 0x17f47274f1b8c8e 0x3c9c4634f2f8cb6 0xb3a798c8bf1182) (w 0x6d40dd4127824e 0x2a060da8a808377 0xaba3cac1b50f29 0x6d457442af836a)))))) (q (q (q (q (q (w 0x29e60da8a7895d3 0x29ea25ac1b50969 0x6d40064a7b836a 0x4e0da8012801b) (w 0x222a00bc1b5002d 0x6d4636488b836a 0x31ee0da8c7a98db 0x3882628c1b518a1)) (q (w 0x6d40254e21836a 0x36f60da8dbc8097 0x387216fc1b505bd 0x6d475c4e1d836a) (w 0x6d60da8aea9d73 0x1ca2575c00d0fe1 0xb0c7344f33857a 0x5c3d64f359426))) (q (q (w 0x5c00987c09e6f 0x39c4284f39801a 0x3cf64e28e6a9e77 0x3cfe00b801315d5) (w 0x3d060b685d10ae9 0x3d0e0b685d10af5 0x193c2db8cbf0495 0x1e1265fc5770af6)) (q (w 0x237a7a2c00d002e 0xda7a3c6450452 0xa4434340378106 0x3d2e31a82389e93) (w 0x2cec5e58ef708cd 0x3bde7348381057e 0x3cde00680131e6d 0x1ca27a6c1bf0599)))) (q (q (q (w 0x20c27a7c283051a 0x39c45e4f51852e 0x3d567a586829ea7 0x3bda7abc32308cd) (w 0x15aa7acc5190a2e 0x1adc50a4f5b8ab2 0x3d7607388c6942b 0x21427afc0e7117d)) (q (w 0x179c3574f619eb2 0x3d961438a129ec7 0x38027b3c5b90add 0xabc4e54f6982de) (w 0x1740864f6b8d72 0x84c10a81ba9edb 0x3dc61608a129edf 0x2f0c5a283d70a59))) (q (q (w 0x3dd600987f09ee7 0x3400b80130031 0x3de60ea869e9eef 0x282a7bdca7b0d35) (w 0x58411c4a0b8406 0x3cbc7b54f7d851a 0x4c7a24f7f89ee 0x3e062f586189e8b)) (q (w 0x2f2c7c1c1e9030d 0xbcc7624f859cea 0x35c07286d89d8b 0x110c1788f129f0f) (w 0x3e2e3688f229f13 0x3c6e68385cd1e35 0x212271ece3d0b2d 0x2bdc30c4f8d81c2))))) (q (q (q (q (w 0x3e3e28988688c33 0x1dda7c8c39d09b9 0x272a3bbc2f100ce 0x1b0c72649cb8d6a) (w 0x3e4e0b68b169c9b 0x204a7cac5f30b29 0x39ec2008f9789ca 0x110a7ccc5530a9e)) (q (w 0x1afc7cc4f9b91ba 0x110c0728f589f33 0x279460a898112fa 0x266c08686fb0df2) (w 0x3e76178842300ce 0x149c29084f51025 0x1afc20b8f990aaa 0x2cac2214f998292))) (q (q (w 0x342c2334f9f8846 0x39a41e183bd078e 0x387c60a8f589a17 0x1d54072898112fa) (w 0x108c4b08c5d0ea6 0x337429d4c15857e 0x35042334cdd88ce 0x3e345958b529eb3)) (q (w 0x2cb2595c8490846 0x28844244b539f1a 0x31727d0c4bf099e 0x3e8e14082ad1f1a) (w 0x3cf62118f3d15a1 0x27943808a911e25 0x21a27d2c7450e96 0x1b146834fa79036)))) (q (q (q (w 0x3eae2ed81ba9f53 0x3eb642484cf16a5 0x293a168c20d05a1 0x17f42c74a999532) (w 0x3ec628988569f5f 0x25941c08b790db1 0xd6477087729f67 0x178a7dac4230642)) (q (w 0xba41bc4fb7875e 0x3eee3ae87f49f73 0x3ef666285e1190d 0x110a611cc2304a5) (w 0xe02597c321165e 0x18e441b4fbf9f0e 0x11474348378f36 0x1d344be825708ce))) (q (q (w 0x94a7e0c7cf0f8a 0x10f431c8bb50e8a 0x3947e08f670ad2 0x3efa5dac42301ae) (w 0x135c26383e100c2 0x3efe21f835906ba 0x1caa7e0c0e11f3d 0xcc71b4fc38306)) (q (w 0x42a019c5770aea 0x6143d24e3780b6 0x1d2c5e547a58652 0x169261fc6d9187e) (w 0x135c263843d1a16 0x4322d2c5b90846 0x6146a04fc596ba 0x20126a0cf0b0652))))))) (q (q (q (q (q (q (w 0x3f1e28883e5064e 0x354a7e4c4cd1659 0x161a6a9c2f70742 0x3b322c3c5eb0306) (w 0x2e0c71e45eb8b7a 0x139427a80169d9b 0x2e165c2843e9f97 0x2e1451c86311605)) (q (w 0xb4a581c5b9087e 0x15646a04fcd9f76 0x3f3e68c88509a83 0x34dc69785e717d5) (w 0x110c00f88dc97d7 0x3e1c61f82f91466 0x1e942ac84d70702 0x19f477c48dd8846))) (q (q (w 0x39f474a4a33852a 0x3be65ae810a987f 0x3e644138f9d10d1 0x117c21d89050932) (w 0x34527cecb2b126a 0x92c2858fd181a2 0x264457483651b12 0x2a9c0cb819b0426)) (q (w 0x96c44885ef172e 0x29da4c8c4110d7e 0x110c2b380e50b86 0x1e7c3a689e512da) (w 0x237419384670f4e 0x156426384230f4a 0xc9c21e8b229fa7 0x21a415f88dd1fa6)))) (q (q (q (w 0x131c7ce89911296 0x96c49a89411656 0x2e5c178890491bb 0x21247b785f71f82) (w 0x280c78682a514f6 0x12fc46e895f0cda 0x24d435f89411122 0x1d4c66f48dd84b6)) (q (w 0x1d244c087290faa 0x35c0728a770dae 0x2f6414382950f4a 0x252c4348c15057e) (w 0x2d4c49a8f9d1322 0x108c12d894111ba 0x257c3368f0c99bf 0x108c46e8b5319be))) (q (q (w 0x27b246ec25b126a 0x284c368818100c2 0x337e26384d71e46 0x146457f8e1f0ee5) (w 0xa5466f83e1063a 0x3944348c15050e 0x33841788f9f01ae 0x18e46cf4cdf920a)) (q (w 0x108c68585a512d2 0x169626384d70b72 0x146438b81651769 0x2ed607285b911d2) (w 0x43412b803d0289 0x1be43a6871105a6 0x25a470f87a70ea6 0x30541438295176a))))) (q (q (q (q (w 0x39421e8fd30b4a 0x51626384d701ae 0x1cac380820713f9 0xe0414382950212) (w 0x34546858519182a 0x135c2dc8423028a 0x1c545194145898e 0x39421e8c31052a)) (q (w 0x1e7c4b689891a2a 0xafc15e8d0b12d2 0x337c1a481450572 0x16e421184d7098e) (w 0x3a1a0a2cb2b023e 0x95c233804514ee 0x1d743a6897d1de2 0xdfc601880f1006))) (q (q (w 0x267452745a59a16 0x387c3d388030e9a 0x35047c3471592d2 0x146414a8381176a) (w 0x35c2d28c150a2e 0x1e622d2c5b90846 0x1c542d287251942 0xbe417882f70b72)) (q (w 0x51467084231606 0x25820a2c25b00f6 0x1c0473482810eb6 0x3aac08483c31406) (w 0x132426c8abf097e 0x29244248f8d16a6 0x5144af866d0d72 0x108c49a88dd12b6)))) (q (q (q (w 0x51612d894100f6 0x108c56889c51ead 0x10fc41b856a8993 0x1e6668c88688e4b) (w 0x51412d8423099a 0x18c4406867e906f 0xbdc21f8b851472 0x1845aa48dd8b82)) (q (w 0x1d34611499d9eae 0x34543d387c5087a 0x16dc7c789691c3e 0x19b415684bf0d3a) (w 0x3eb441b8ce112be 0x108c12d8941028a 0x96c21181450f32 0x1e66632810c828b))) (q (q (w 0x152c41383dd00ce 0xd2424c86bf1f32 0x12fc595845f0876 0x3e2a41bc43d0a16) (w 0x252c43487a50a32 0x108c41b89051322 0x96c07280d71656 0xc747368efe906f)) (q (w 0x3c8c4ce86d09323 0x334a4e2c4231322 0xc2c2f188f10552 0x156c7b485750606) (w 0x1b4401c87a51296 0x241443485191e46 0x39421e8837138a 0x5bc21180d101ae)))))) (q (q (q (q (q (w 0x96c49a8b2b0cf2 0x3e7c78f8b228f4b 0xa547e14837898e 0x31741c080450ec6) (w 0x20dc43485191646 0x95c5e58253044a 0x157c03d87a51f4a 0x338426384d704b6)) (q (w 0x8422147a584b6 0x3f4412548378216 0x94c10e82cf0502 0x25a43d3874d0eba) (w 0x5bc3d28ce1138b 0x8343a747a584b6 0x18d456d49fd80ce 0x3b4c1674a77843a))) (q (q (w 0x1d743a68253043a 0x10fc1748cbe95b7 0x5bc56d879b101e 0x2b6c0688b2c95b7) (w 0x96c3d28ce10846 0x25f43dc8cdc8f4b 0x1e6c3c889e50e06 0x3f240688ada9607)) (q (w 0x3b1256dc4cd0846 0x1444581843f133a 0x3a1a4cec4231a22 0x29dc6ae8b5d19da) (w 0x25f4406810d08ce 0x28e43ae874d0e06 0x1d8253bc79b0f22 0xe5c1cf864f1da6)))) (q (q (q (w 0x10fc1748a850aee 0xae415e899d14ee 0x35c072851115b6 0x356c7e48d1101a2) (w 0x1ec21187a5099a 0x280a3d2c16f0abe 0x29de156899d89ee 0xab45014adb9f1a)) (q (w 0x2c0e25f893512be 0x256c595c20705a5 0xa4c6b4875b0e56 0xf0c1c08701050a) (w 0x13640848c5d1f46 0x12845818849157e 0x12fc4af893515b6 0x2c0c53b8b529607))) (q (q (w 0x257c0b78423138a 0x271253bcce1126a 0x338453b816f1f1e 0x1ec12d81450f4a) (w 0x3d5c1918b7a828b 0x27165bd84668f4b 0x1e947c38381063a 0x28cc16747a58846)) (q (w 0x264470f87530f8a 0x3e1c36b83810e2e 0x135c21187a500c2 0x10f407280d7098e) (w 0x10442d288c69467 0x39426b84bf0a96 0x22f451988b70926 0x22f435e850b1192))))) (q (q (q (q (w 0x28ce0a2807b1192 0x95c607803d1d29 0x1be43a682d3021a 0x25a470f87a70ea6) (w 0x39421e8fd31466 0x3bda519c07b01ae 0xf0c17c898112fa 0x2c8c68a8f9f0df2)) (q (w 0x135c2638a330212 0x51445f807b0846 0x61c0d0816485f3 0x1c5c38f82570e4a) (w 0x1e5c36b874d0f96 0x3cf456884c90f36 0x3d82264c42305e2 0x1e6c3c8874d12fa))) (q (q (w 0x1c9621188dd087e 0x351c0c0805b13d9 0xe044638a131f0e 0x14642d28287052a) (w 0xba44288c150a2e 0x124c21188dd0e4a 0x35c07284c9116e 0x51446488bd00f6)) (q (w 0x1c9666888c68b4b 0x22dc24985a50e2a 0x1ec06b80e50992 0x2cb40a288bd1192) (w 0x51445f842305f2 0x3ed47bf88c085f3 0x12844c884dd0732 0x21cc03d84230a16)))) (q (q (q (w 0x38456988bd1196 0x308a2d2c43d028a 0x26f43e2874d0b6e 0x1c564b48e1f0f4e) (w 0x18fc20884051169 0x22dc24986650a96 0x10f438a850b0b4a 0xbe446586c3117e)) (q (w 0x12fc0a288c9117a 0x94c31c8d528b4b 0x12844c8874d09ba 0x2e1c7e087150f36) (w 0x12fc45f842305e2 0x1c562498dc689bb 0x169426e88dd916e 0xbe446586c300f6))) (q (q (w 0x13760a288c9117a 0x35c07284c911b9 0x137459688c90d86 0x1ec21182f91196) (w 0xbe60a288bf117a 0xbe4264c2bf10a1 0x70410742f9828a 0xb4c1678fbf181e)) (q (w 0x1d4c3b987910e9a 0x26442338e1f0f4e 0x1b5c1c08735063a 0x1e9403380611f0e) (w 0x108c06b80e5087a 0x3cc226ec4c709ae 0xd4c7628c19187e 0x1f543f7810b00c2)))))))))) (q (q (q (q (q (w 0x119c3d387a30e06 0x108c7cf82f31e3e 0x18e468a817f0abe 0x3e945e5825704a6) (w 0x1376263855f09ba 0x22dc2d2c4931b91 0x232445e84dd0e6b 0x1e961898a7889bb)) (q (w 0xaba26ec4c909b9 0x280c6a48e7903fa 0x22f4439850b0caa 0xbe426e88cb097e) (w 0x514569807b1192 0x26461408a4291bb 0x237470f87531406 0x137446584bf117a))) (q (q (w 0x23760a2807b05f2 0x352473c81fd1c41 0x21cc28586550cda 0x137446586c3097e) (w 0x237468a88c9117a 0x13240a2807b05f2 0x2db446b44dd828a 0x95c233817f0636)) (q (w 0x1e6c3c8874d12fa 0x25f47358f3091bb 0x4344f686f902fe 0x105c40b80671467) (w 0x156c6f34a43918e 0x10342018a790c8e 0x27f440b4a778d7a 0x157c521860514ee)))) (q (q (q (w 0x19c4fe8a329487 0x1542519c149102e 0x205a53bc6bd1486 0x33ac101805b1a06) (w 0x1c44169810d1336 0x21443d387530df2 0x142c2a189691c3e 0x34e4735499b8846)) (q (w 0x1aa446088d70bce 0xd2432385570ab6 0x17d47e58f749607 0x15dc0cd81710c5a) (w 0x29dc27284f514f2 0x19e421f82e91486 0x266c1a488dd0d7a 0x3724211855f1466))) (q (q (w 0x13dc0fe8f6a9487 0x290c4658bc31c9e 0x2b4c519899b1606 0x19542af88730846) (w 0x11044648dc90d7a 0x2324211834911ba 0x137417c8145117a 0x51446488bd0e6a)) (q (w 0x232a17cc1450992 0xbe432a84cd139e 0x3a5226ec1451192 0x95c2338fb3008a) (w 0x1d4c4c0897d147a 0xb3c0ef80d701ca 0x1a6c14082af18ba 0x232c41986630cda))))) (q (q (q (w 0x133c26584c109ba 0x1ec21184bf099a 0x51446482f910e6 0x51417c84231f9e) (w 0x252a0a2c1450992 0x393a17cc50b1b12 0x3e5a26ec5fb0cb6 0xc0c2bd473589ea)) (q (w 0x149c40948dd8b9e 0xbe44b4499b8a42 0x2b443c8897d1e7a 0x12b428142f98846) (w 0x290e1788b849467 0x29de0dd81b51f29 0x94a581c6470ce2 0x1e8c3a687d51cbe))) (q (q (w 0x179c5aace6b0f4e 0x19546a48e79056e 0x138c2798f3e96f7 0x2ed610386de970b) (w 0xdd41bc83c9068d 0x5c4185857a982b 0x5b45d5819e9847 0x30fe4cf823a9757)) (w 0x3c4a632c3231d59 0x1cfc4be87011472 0x39c4bc8ca18e6e 0x197f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(25,8449626715836416032917),(27,59243416400319521383055493),(37,9187519004480523280552),(42,9076798002144061571207),(57,972890232943943813),(61,67),(64,45199187730642313031055823870435065860),(81,139104395952316),(95,7342691439533838475398),(101,12081062043),(103,7748447747163028619411),(109,3791270980257251462960290220463081835398078470),(118,15385147560759206117436),(129,1753239),(130,9335065929974743187604),(138,99136086640987943144570948),(139,9224371956933029240979),(147,1441203012210237461),(149,85838345315539249942134796),(150,102265387180181),(156,66498484090639526938230929),(159,703178657696796512912113115156),(162,6235476935654773530676),(168,32040223829836485148057604),(169,9445746396616225054880),(170,20605184100368234344513846969725632540),(178,1315079681447600132),(179,1315106069726666756),(180,1315106070263537668),(187,810742502202318980),(188,1026915284316102788),(189,1026919682362613892),(190,564555066070044689668406050948),(195,1324114368627269638),(200,95668787273862),(201,69520282076803788751044742),(211,1806001728584532012),(215,77380144857956366622785709),(218,1040433780048076967),(220,4161241141),(221,102266259734690),(228,111225344837124888237309997),(229,126034501461787381667758092),(238,15790975927630359339028),(252,68725651447861),(253,9076838540037124849798),(260,152464114477142015958780081212700852887598),(273,51177427936563469212387987540404125700),(279,102266662445202),(295,32988704587807),(296,170431214927919),(300,3210102802481974493222),(318,176478126571600),(319,13429788191944442740780),(336,307041168527758110209454997532),(343,1139514621251829917),(345,1135011022027194523),(346,4169401061505099178054),(360,37783101282031964128772113),(363,80273342496835),(367,9187519006129790722216),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(380,5192915903516762920332628465459273),(381,11953868503918762827780),(382,31058303734152935824407730688187686110136752979972),(383,11953940565911115702276),(386,1589821251701473300),(393,954875284611965060),(394,1026932878649892996),(395,1026937276696404100),(396,1026937276964839556),(405,12027736546106405347334),(406,6653437518339196800118881595760708),(417,963883583378350214),(418,1035941177416278150),(419,1035945575865442438),(421,911158025127214137755302420549),(434,138000387637410),(448,15053020595190753755202),(450,923326993851793540),(452,9335174030111373131952),(453,932334193106534532),(455,1135039612551176399),(456,986377388634980484),(457,119860593524899),(465,128452353245149422426816524),(479,13208337187768711651407),(482,13577312604388730724423),(503,1585335794821341201),(540,981902380739747986),(546,63140865368410444705342629295335899156),(565,188022797295683),(571,999917878962077846),(574,1013428127551529110),(595,1585320401255923739),(597,2629943),(602,77380550699847784177729740),(604,122608030015634),(612,12080111668),(622,1139537714419056847),(642,1135030266232471708),(644,92365487071319),(654,12913148744694349021214),(686,193529012559952),(707,13208377720715449483311),(711,136905171460322),(716,130857387475110),(722,16711950537),(727,1878047778421571637),(728,267426484283635819374929559620),(729,1873559573903409225),(730,2292174755704676234238832587186222),(739,13429734148748914294828),(740,307042983687519092713074475052),(741,1648379043718479918),(747,77380587593325485431103688),(750,71637304344289428509073540),(752,1080994217999302828),(753,1135039063399170220),(754,1135037413527748780),(757,2535581007852476998544656895000622),(758,13208332683068834390054),(769,1080995317645164718),(780,13023910283276955811888),(789,77380144857966262831538351),(798,1878068121400131634),(805,9445872501803636400285),(827,9076816018191502762162),(837,9076816019291618558130),(849,1157556511042060466),(855,140753462083774),(856,9298185943824139460677),(869,1751936540138848260),(870,2810165),(871,1769950938648330244),(872,1787965337157812228),(873,169337474949173),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(877,1108009767845642418),(878,32988906012692),(879,1783483730447679532),(880,11843318661460032880688),(881,1031448573777313925),(882,1387155418031472676),(883,32988906012701),(885,3252489),(886,3318029),(887,3350799),(888,3481873),(889,3252501),(891,3350805),(894,3449113),(896,3514649),(897,3547417),(899,3350811),(900,3514653),(901,3547421),(902,3383583),(903,3514655),(904,3547423),(906,140754200305865),(908,3350821),(910,3252519),(912,1769972931565568044),(913,14352044320389790793794),(914,1121515066551566388),(915,14499618272979467206722),(916,1819512527466643500),(917,1842030525603495980),(918,1711436586065633325),(921,2271773491464582780496249394085892),(922,1117016417478754461),(924,1391681011582730300),(925,13134568226422339821604),(928,115154169283443240294711316),(929,3557179421),(931,3449143),(934,3547447),(935,4161142792),(936,80273342496875),(942,3547457),(943,3252549),(944,4612172460519632535612),(945,2150187984958800258232302042628102),(946,277331515718200808123054522372),(949,3285319),(950,3318087),(951,3318109),(955,4612194980716322824209),(956,3481929),(957,15827774833589406449672),(958,14942340130748496445506),(959,126034501605920164077404172),(960,14610298737421724516418),(961,3318111),(962,92368775725188),(963,1026900988382969956),(964,900800198816596040),(965,954843394345042004),(966,2271892346101135253292025345753104),(969,959366236768223379),(970,77380550699847784177467564),(972,468418346611146760),(974,136904231526496),(976,3449175),(978,623994323798635252136325742724),(982,1134987379439861884),(985,1080944183911415920),(986,963850593599782998),(991,436899746759016496),(992,1035908187637710950),(995,126034501659974905484714052),(996,3449189),(997,3481957),(1000,309521886228302928163606331430),(1002,3481959),(1006,1643872141999194156),(1009,1765472634030112814),(1010,1008886589873487968),(1015,3481969),(1016,810728206269186100),(1019,227056332455986),(1020,657604719426961424),(1021,136905372655817),(1022,2924825),(1023,7707882691215480942744929978785852),(1024,76472860084835697019748486),(1026,436900846740570182),(1027,138548934582325),(1032,8892362091552025682056),(1033,136354073264332),(1036,1153054009651175600),(1037,20804157471),(1046,77380144799410671918325920),(1051,12545047024752906108933),(1066,80273342496798),(1074,10367565622565296332870),(1078,193528073035870),(1080,972894631594852373),(1082,37783101282034714921271356),(1084,9445818464106740195533),(1086,954875284611965093),(1093,123710025072775),(1095,9445872508951267483824),(1097,8301940153461960220805),(1101,9445872513899875238061),(1109,32988570222600),(1114,77380587633869427754893516),(1122,309521886043794948981476966473),(1127,633901773527669425848832401556),(1129,940942028867029693286547226677),(1131,8486403092793753395252),(1133,1153054011597578416),(1134,1085493418036633764),(1135,1153060609338359994),(1137,119998505593084561551015940),(1138,8892362086054467592393),(1139,1932106369059225673),(1140,122407650373614628820762655),(1141,9445818463005751771311),(1142,20804182047),(1144,136349240836228),(1145,1139543212245295261),(1146,98966516506685),(1152,1153054011731583152),(1161,981901280825409620),(1169,981902380337037398),(1176,1008926177124515936),(1182,1035941177416278159),(1187,12544240880419607224340),(1192,421967749342159459622588177011004198264836),(1194,21763284487969263985958916),(1196,881501563393400308432514744324),(1200,21475328031),(1201,12618036868861838114889),(1202,12618036870511105556559),(1203,2892057),(1204,188022797295701),(1205,114860497212369227316109380),(1206,3416421),(1207,13171484235866900856880),(1208,154487692648518),(1209,51682885550088),(1210,436896997308620808),(1211,1540284404713701407),(1212,169330495422517),(1213,972895731106570438),(1214,3383639),(1215,2810185),(1216,3383607),(1217,2547993),(1218,4161183764),(1219,5704761397),(1220,3416445),(1221,4612194978516762697788),(1222,4612235516962065334364),(1223,6247229765882061438279230744051718),(1224,175934545494068),(1225,140753462083795),(1226,13422362687),(1227,2809876),(1228,154487692648530),(1229,136354543165644),(1230,139103321948317),(1231,188022797295667),(1232,1134975282328625239),(1233,42540427933789595742189732397735125202),(1234,20804255797),(1235,140754468831452),(1236,999917878962176150),(1237,7969952819276588228756),(1238,6936791021115222950025),(1239,188022327517254),(1240,7969952822025367224453),(1241,7969952822025367494789),(1242,3121521),(1243,1387141674136125469),(1244,169330361147421),(1245,139104932954332),(1246,1062970470419103796),(1247,8744567407048492089396),(1248,1153060609405583580),(1249,977380080823631924),(1250,31435281412784490321313800),(1251,1445724207111176252),(1252,262472003637517751443241058334),(1253,139104932823228),(1254,1544788004811014224),(1255,139104933036248),(1256,139104932913368),(1257,1008925072109125728),(1258,3121461),(1259,3579060210201847570461),(1260,1873550777609060432),(1261,235851754487888),(1262,176478126587984),(1263,3800484194429417627686),(1264,138554573168781),(1265,107598235323379625314820132),(1266,3416405),(1267,139104932995288),(1268,228704928890960),(1269,8523368653936427344008),(1270,4161060872),(1271,9076838540038265970854),(1272,3514721),(1273,2892097),(1274,279256165802983460),(1275,8523368657784919367830),(1276,3121493),(1277,8302007727800893153481),(1278,62127306424337),(1279,140754468831420),(1280,2810177),(1281,139103322210492),(1282,2941257),(1283,8117540287063462060180),(1284,169330495365156),(1285,21476401329),(1286,77380440041887594685456518),(1287,9445872508951536042172),(1288,20871364656),(1289,262470492037476332793191841836),(1290,1139543212245631172),(1291,188022327394355),(1292,7933005284632488460420),(1293,9445872508951535681711),(1294,1153060609605738557),(1295,1013430876867567764),(1296,9445872513898734067869),(1297,9335025395928627650708),(1298,2695176),(1299,972890232944377992),(1300,3416373),(1301,9445872508949925167261),(1302,8449599696438547423365),(1303,25692699239116721896177684),(1304,2924885),(1305,8265145769249046364316),(1306,7969952819276588228755),(1307,3579082728199984545812),(1308,3514709),(1309,1153060607593250925),(1310,3383655),(1311,9335052421375286984858),(1312,77380587521269540660576461),(1313,267426484283635825972804730953),(1314,1531270607113969684),(1315,139103322153148),(1316,9445872513899069612189),(1317,9445818464105330745541),(1318,15385039467770274086965),(1319,14020088513050473963612),(1320,37783433354932895502188564),(1321,170159296342097310289177305555532859613188),(1322,27716370470),(1323,9076811516241478590614),(1324,4612235510911798231069),(1325,1387154318989631508),(1326,3121509),(1327,1391681012522254396),(1328,27649359932),(1329,563003283762044957),(1330,14020088513050473570349),(1331,1031448573777617060),(1332,1445724208050700348),(1333,76473413554725100480798930),(1334,3449161),(1335,4462662491399397460933783316930568),(1336,31435650392705809278091272),(1337,1153060609338491102),(1338,262468981064678267941168398340),(1339,609139345632452554493869236386),(1340,9298240002969432588484),(1341,1139514621721690274),(1342,4612235510914550038588),(1343,4612235510914415722556),(1344,76171182104325592368906373),(1345,169328817643556),(1346,2150183033198643116711202311913476),(1347,7708197100478707265419444872511524),(1348,1139536614974398628),(1349,170428463489062),(1350,12544348975607361216585),(1351,13134568226422340083780),(1352,3514711),(1353,2810167),(1354,188572754493532),(1355,3579091739247999860806),(1356,7708197100478707265419444872773700),(1357,9335160511064878760114),(1358,1932097572630503441),(1359,1585329197751713865),(1360,9335178527112722612397),(1361,23689936956),(1362,436900847075967036),(1363,1153054011731607725),(1364,169333179981877),(1365,140754200355032),(1366,279256165802983444),(1367,68723637919764),(1368,436899747228860447),(1369,1441214010481057852),(1370,1031448573240713380),(1371,1585329197751697481),(1372,125909249663140),(1373,140754200223957),(1374,170979897262150),(1375,47834460635165),(1376,170980367065158),(1377,563017030878871612),(1378,563017030878797872),(1379,423386199231971366),(1380,4161060884),(1381,1121515618522431560),(1382,1711436586065731629),(1383,3514697),(1384,12544240884268099321929),(1385,98966516178965),(1386,114860497212360430753120276),(1387,563000536660877332),(1388,68725986992181),(1389,9335169517711826526229),(1390,54405240974397560861540404),(1391,9076816018191838306482),(1392,8412616116498780954676),(1393,4026925076),(1394,15385147574503235821645),(1395,1531305793096949828),(1396,851279847053607069),(1397,65894058146388948185825332),(1398,20804427814),(1399,3547445),(1400,1711498158918287452),(1401,31435650392705809278074888),(1402,1711436584052219964),(1403,3023201),(1404,34156139369260889183748144),(1405,13023869734385554604100),(1406,31435650392705809278091332),(1407,99136086627470547662479430),(1408,34155881083315910609543238),(1409,626473529050466815860102471842),(1410,141303955292272),(1411,15385147558008749203476),(1412,12819218605),(1413,34155733486841473700233236),(1414,2531609),(1415,3837283095438648573960),(1416,92368641007625),(1417,154487894016080),(1418,436899746758688776),(1419,1139536614974136484),(1420,15237506058024617959494),(1421,1153054009718333616),(1422,12544222866021097775172),(1423,154487222845510),(1424,47834259308564),(1425,47834460635156),(1426,391858252256002086),(1427,1585320401323089951),(1428,227054990278726),(1429,175929444253743),(1430,50583239802900),(1431,31133049971396579913400340),(1432,3800443658184346378260),(1433,4990042282019735149658621567631494),(1434,21542109192),(1435,972895731307806868),(1436,4161142804),(1437,20804059167),(1438,23018651679),(1439,50583374045204),(1440,136903560437846),(1441,175930249445405),(1442,1153060609338491070),(1443,20805312550),(1444,1121515617717125204),(1445,153936526999557),(1446,15976758422209103831069),(1447,23018831920),(1448,2293897),(1449,1116978475669561426),(1450,33249297426088229769650238),(1451,972888029558087749),(1452,1031445275377049801),(1453,4161142822),(1454,1540401502701559815),(1455,4026925064),(1456,136903426220116),(1457,1878069772278399068),(1458,1153058410315129033),(1459,153935184723973),(1460,1121519463859748916),(1461,175936893616188),(1462,1121523316177813670),(1463,74357239914028594649227462),(1464,9076811514592278274246),(1465,9076770979995400183955),(1466,423388948346871828),(1467,267426484283635815526437519368),(1468,13209409045030117236743),(1469,626472923701496229484057739337),(1470,9445872513900143747260),(1471,77379554481080115515695264),(1472,77380587521266241387438240),(1473,1108012517093875847),(1474,9335065932723052249140),(1475,841868142126996347231526092820),(1476,77379554476576516559077533),(1477,14020088513050473963580),(1478,881445952805698026144964837385),(1479,8855401035659521876039),(1480,9445818459157528420528),(1481,1153056760510832830),(1482,1040457421494231175),(1483,9445818464106471563440),(1484,1067447680156934276),(1485,130857387704486),(1486,1013428677844189334),(1487,13208337187768912715823),(1488,8523368653936024158343),(1489,34088887427092),(1490,32988905857044),(1491,8892344072204908544136),(1492,1108016365720871110),(1493,8449626694393858932872),(1494,72846304040972138493051015),(1495,77380329338910101019656354),(1496,1396256638483808379),(1497,11400641839687277518884),(1498,14610330271413866733612),(1499,12544240884268099248157),(1500,436895898468384797),(1501,50583239688212),(1502,414377899525832712),(1503,436895897662758920),(1504,68010268698602296885641361),(1505,1153060609338359998),(1506,123314603042287727034376258),(1507,1585320401323122719),(1508,1153058960070008927),(1509,20804255763),(1510,1531277205727518788),(1511,77380587588827933520355534),(1512,1585320401255964703),(1513,18791178259),(1514,1117015317564473548),(1515,20804427838),(1516,50583239639060),(1517,1153060607593251003),(1518,9445872513899875115196),(1519,972895731106570441),(1520,9335025395928628043977),(1521,9335169512216416821429),(1522,8117540287063797440645),(1523,1823994134915096582),(1524,1121518367436087446),(1525,7464543298107294409687738402742352),(1526,911201249501394458749705191504),(1527,1585329197751640141),(1528,1950110319858933786),(1529,1585335794821406800),(1530,208924121587772),(1531,1032479775865302696979031826468),(1532,4624934147632914851794182187778205),(1533,208915598762076),(1534,8117535783463566090397),(1535,1711436584052031547),(1536,9076798003793396162710),(1537,1711436585126060123),(1538,129757741736132),(1539,1040453574143418569),(1540,9076798001594171465878),(1541,1139545961830138078),(1542,1139543211775811774),(1543,20804149295),(1544,14020966716625669029933),(1545,14020088501504192159789),(1546,69521204585161854402232454),(1547,208915598639163),(1548,108202698242201286787850313),(1549,108211847831768195333365839),(1550,1153054011261845680),(1551,13134568226422474448964),(1552,20605184100368234123130393486312914948),(1553,1062975419631083653),(1554,1288081173763186719),(1555,9076870067985376272585),(1556,1085494518957662409),(1557,990910129817288852),(1558,21476384830),(1559,21476401341),(1560,940942028867007175288410374204),(1561,108312969494662),(1562,881451090740431394915691765796),(1563,175930249535519),(1564,1288056434617212954),(1565,12101532540045925842961),(1566,1026940575633997924),(1567,103374521194786397276774420),(1568,1026937276494618756),(1569,8117535783463230546077),(1570,175925014814737),(1571,1603340298196131908),(1572,8449559153044570308740),(1573,623989487689483388551901184148),(1574,9445872511701120458959),(1575,139104395632813),(1576,65894390187793823386845316),(1577,2271899778577775274351287710793772),(1578,2891784),(1579,136349911851069),(1580,9150670546281929711751),(1581,9076798001594171441302),(1582,4161241108),(1583,1139547059999326365),(1584,1932095921349451790),(1585,3547144),(1586,17614096576439607659686152916426702852),(1587,99135754586070623149162501),(1588,309519165813126866775161995317),(1589,15348159500319019548710),(1590,5192923330552536308345291025121442),(1591,1117025213370474697),(1592,68916741670855888258367620),(1593,8412688192242479177875),(1594,9076883578782177681577),(1595,9076798002144061571218),(1596,11363649242107861958661),(1597,564566552341255224669725327508),(1598,1121528813870366817),(1599,2941239),(1600,1121517267924459668),(1601,136905372655829),(1602,2550390792),(1603,139104932954300),(1604,1032518466509423057179855462468),(1605,111225787599528250737033264),(1606,8855446076609772716231),(1607,53332018708509),(1608,1585335794821480533),(1609,1585335794821480477),(1610,436900846270316552),(1611,1032479775865302696979031826500),(1612,959366236432547868),(1613,15385071003414905503812),(1614,1080983771162443888),(1615,1010265461698437987236408148034),(1616,93393430725381527368646676),(1617,34088887402544),(1618,7859209291242790887558),(1619,279807093712985205293581991984),(1620,968391031363379333),(1621,1711436585126035547),(1622,68727060791341),(1623,7969930299079226695815),(1624,68916741666347340694356100),(1625,237501021913168),(1626,594278926672802243065335120008),(1627,15436906723),(1628,972891882211819653),(1629,68916741666351189388239046),(1630,7969952822025031950483),(1631,32040223960462316295127093),(1632,3579091739247865643028),(1633,1080995317645164735),(1634,139104932700348),(1635,69823657410009289765077124),(1636,4624924243810295344893577338617988),(1637,136352931848208),(1638,66498484090639526938181777),(1639,1153060609002741965),(1640,16712081624),(1642,15053002578593220976646),(1643,106397573658627413702680644),(1644,18791079943),(1645,1531292598487629853),(1648,2031679),(1649,107599010100150317097787465),(1650,175930249445421),(1651,1067478469435760772),(1652,1878069770868924493),(1653,157236471259150),(1654,51509735027119074660946957828498800644),(1655,60450460408816211336028227),(1656,175925887344657),(1657,1585320400517718047),(1658,120411020517574),(1659,1010265462141191375150966882370),(1660,1531279404817883141),(1661,1711436586065690677),(1662,7859218307238809895077),(1663,1585320401457192977),(1664,77379554490087314904653984),(1666,9335065929974743072916),(1667,9445872513900143747292),(1668,15680241429891399876688),(1670,194070111248466),(1671,1134999471584419869),(1672,436900847076171858),(1673,4612122919274464043068),(1674,51682885672980),(1675,111225344855152483302244369),(1676,436899747228958751),(1677,4169450606599229636625),(1678,4169428084752130842655),(1679,4990042280206309504225034221305990),(1680,13208377720165357969481),(1681,34156213156237184021954608),(1682,4612122919274464075836),(1683,1085493419445756077),(1684,1121527164602957921),(1685,1585320400987488287),(1686,129757876101284),(1687,129757876101316),(1688,9076770979996407218326),(1689,1121515618656649288),(1690,959366237707739270),(1691,1121527164602982497),(1693,33249297426094277889024070),(1694,10810269458237556883522),(1695,1711436585125765173),(1697,8265136760400524206236),(1698,9187518998432739565764),(1699,8892344072204908527752),(1700,139104932839614),(1701,8449599696438547857609),(1702,8449622216635707965641),(1703,9445872506202488479932),(1704,9445818463006959935664),(1706,12544240884268099248148),(1707,13134590746619634556964),(1708,436900847076204631),(1709,68725987041367),(1710,1711543788650594349),(1711,1531276106215890964),(1712,9224480049372071608498),(1713,169328817643540),(1714,2531348),(1715,990910679573217413),(1717,139104396026076),(1718,53332018757661),(1719,10403111046),(1720,3547156),(1721,126035018141776923609833493),(1722,9335065929974743187652),(1723,139104060448988),(1724,18790916125),(1725,176477455401030),(1726,21475229727),(1727,77380144799411771899830473),(1728,8117540287063193264261),(1729,8892344075504718184593),(1730,9076870067985174880457),(1731,127008761307337),(1732,1153058959735447774),(1733,1071983720075550921),(1734,9334867750697129189524),(1735,1387155418031472669),(1736,8523368657784919343254),(1737,175930249560117),(1738,9445872502353392214173),(1739,8449581680390569533588),(1740,8523368657784315347080),(1741,9335178530960543547549),(1742,17614238560735380151456110419145769004),(1744,50583239688245),(1745,9335178538108174377117),(1746,77379554490087314904318097),(1747,9076770979996205965462),(1748,139104396042430),(1749,16980582616),(1750,36875853429412795251048468),(1751,1153058410315129047),(1752,1544801748974714930),(1753,9335174021313602404500),(1754,972894631594926228),(1755,71637267500358471861739718),(1756,18791178293),(1757,1040450275608510671),(1758,5192923329041194566386265514852509),(1759,4161241138),(1760,118211661193350),(1761,9187518998432538239112),(1762,8302007727800557535380),(1763,17181909208),(1764,16711950552),(1765,1080994217999245484),(1766,130857387704518),(1767,1121518367436087431),(1768,15053034108739421585474),(1769,2547999),(1770,51680402202650),(1771,1153058410315047113),(1772,136905372737751),(1773,1139543212245663908),(1774,9076770979996205637767),(1775,1062975421308969141),(1776,140754200232147),(1777,18791079953),(1778,77380476935390587122335950),(1779,77380476948901386004447438),(1780,1139528917520589001),(1781,8892303534860459868296),(1782,986407079945396372),(1783,29058547743),(1784,1130525566757953671),(1785,1878068121400131637),(1786,68010268698602297154412704),(1787,8449599696438547783828),(1788,9445746396616225120464),(1789,990910679572709523),(1790,9445872495206566863053),(1791,8449581680389965119635),(1792,127008962543780),(1793,1139534415481462938),(1794,15680241429891399680048),(1795,140751515803838),(1796,9224493560170953719986),(1797,1071983719337238694),(1798,140754200232151),(1799,1117003218305491076),(1800,1135039063399170237),(1801,9076798003793396162695),(1802,132506654916774),(1803,1153058410315129045),(1804,8707894651362471149736),(1805,76473745654667421699965096),(1806,1013429776953188487),(1807,227055460081726),(1808,77380587633858430155210914),(1809,12483715221),(1810,15385147558008279416877),(1811,12027736547755672788998),(1812,170980367065173),(1813,563017030140936221),(1814,107598235323386772274618404),(1815,140754200223945),(1816,1139536614974202029),(1817,1031442526463664276),(1818,123314344747336099095494722),(1819,18791604244),(1820,1585320401322975249),(1821,1076477972109123718),(1822,74357461319992925010313350),(1823,8449599694789079015572),(1824,9076838540037326184583),(1825,136905372639433),(1826,8744729581171271827592),(1827,1031448573509214404),(1828,136905372786914),(1829,972888025867018309),(1830,9335178538108174434461),(1831,1139545961628704990),(1832,1153060607526084765),(1833,1153060606586691772),(1834,995412079304810661),(1835,71335072983983906331623621),(1836,188022327394323),(1837,1540287703248609299),(1838,37783101282034714921214012),(1840,108202919607636520111628361),(1841,9445872508950931742893),(1842,77380144799411771899814089),(1843,309519165813126866225406222372),(1844,262472306053458110236139733022),(1845,1540287703248683081),(1847,107598567378292548068548676),(1848,107598567378292547061915721),(1849,999919528229519510),(1850,20804059155),(1851,127006881996966),(1853,77380144799411770892746909),(1854,13577312602188096593959),(1855,1711436586065559597),(1856,999917878961578119),(1857,8523409192380991725769),(1858,1540281106178916383),(1859,252563344724350999821138575364),(1860,238048428654640),(1861,1022438075987951764),(1862,193520556818509),(1863,1139547611433148632),(1864,1139547611097399511),(1865,7969952817077363474565),(1866,30830043577577798159613956),(1867,12876304794493026664514),(1868,262463237744553761983627837444),(1869,1747451633954234372),(1870,382840057213919282),(1871,13208364209364596580390),(1872,21763099804354644795244548),(1873,1319590975911280644),(1874,139104932970718),(1875,111225344864159682557190192),(1876,3579078225700204462100),(1878,262470492037476332790507159556),(1879,99135754568063921825587268),(1880,9445872508951535943856),(1881,66801121450496542247518344),(1882,65289853518034010883276933),(1883,116558701961237),(1884,8781690619463803961513),(1885,103915929854108),(1886,1040455773166313607),(1887,119687567288493311217205314),(1888,20871348255),(1889,4026941471),(1890,2150158272886700121074969509773318),(1891,963883583378350217),(1892,1108016365720846471),(1893,616563660990074482535658275016),(1894,74357461319992925010313353),(1895,99135754595085519656919108),(1896,1153058959534121150),(1897,815249400095998013),(1898,1540401502702059582),(1899,9335065929974877429893),(1900,262470492037476332793527484460),(1901,1315079681447600149),(1902,21542453301),(1903,51682885673013),(1904,1860043276791988297),(1905,1842030525804879918),(1906,2535563670948496279326199804018734),(1907,1711436585126027349),(1908,1035941177416278183),(1909,18777597050402363529304283675741339692),(1910,140753462083647),(1911,1441214007326769197),(1912,1441220607819104301),(1913,1010265461698437987236542365762),(1914,1585320400853270605),(1916,12618969216239284682759),(1917,32040297616812779986280454),(1918,21476401212),(1920,13208422760010325221414),(1921,1540401503373287455),(1922,21475229743),(1923,193528878342224),(1924,1139545960756265150),(1925,1012738319093439253098075930628),(1927,1711436585125773371),(1928,111230030337156604477898832),(1930,626472015457695093261796638772),(1931,1010191111911895880212456988738),(1932,1139543212245655772),(1933,9445872508951536042180),(1934,208915598770235),(1936,132506655170758),(1937,119688268305299409180672066),(1938,9335079443514820132892),(1939,132506655170726),(1940,1783483730783207455),(1941,1711436585126035507),(1942,8117378108542367334452),(1943,1139537714419056815),(1945,1819512527802286124),(1946,17614218290707897049534109230584676396),(1947,1135026966690889852),(1948,1035947774888738918),(1949,98961750999061),(1950,3800484193329906098249),(1951,981897982156111924),(1952,1085493419445690537),(1953,1085493417432424617),(1954,119860593524904),(1955,1153060607727411379),(1956,1711436585126035509),(1957,1387176309222187044),(1958,1441185969645920293),(1959,1819512527668027438),(1960,92369446740029),(1961,1008905279020638229),(1962,114859316620739711664037924),(1963,1540278906820042759),(1964,31435871780660140451610662),(1965,13134550211474074664996),(1966,1080962874132307989),(1967,1026919677798555669),(1969,140752388079727),(1970,2535563670948496279326199803920428),(1971,107599010140684363212816420),(1973,9335065932171148804253),(1974,18790621191),(1975,1085469776657326242),(1976,2150158270771006118244577152696351),(1977,77380587615846232481251518),(1979,981897982155915292),(1980,9445872506202152607909),(1981,77380587633858429484122274),(1982,1387164214124494893),(1984,111225344837137533896097839),(1985,1324114369768120326),(1986,1396277519539396614),(1987,1842018981268070406),(1988,56831393532348856878730955387725955092),(1989,2535563671855448907461399987404804),(1990,136349911523349),(1991,136345952182359),(1992,2515281263158786803703399991230492),(1993,1139536614974136489),(1994,9076883578784056729766),(1997,382851052866797576),(1999,47834460618772),(2000,633901773896694355118328094805),(2001,9335169497920617226302),(2002,93997893635188841955999764),(2003,20805779506),(2004,9335178533710396661980),(2005,9335119980315284979874),(2007,136904701657263),(2008,900773258164101192),(2011,1135039063399112876),(2012,972891882211311685),(2013,3023169),(2014,9335174029560946065580),(2016,47834460618781),(2018,1540401515654209543),(2019,508963389251969103),(2020,563003285440184340),(2021,1013431426018943123),(2022,24763678768),(2023,6641264766282667540532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa669c6410aed 0x268468a4cdd8eea 0x25fe4bf83589343 0x95266fc4391c11) (w 0x144c68a4d0382fe 0x34e64ea8f489a17 0x350626b84c71425 0x171a6a9cb2710d1)) (q (w 0x27344b147dd8fba 0xfdc29d49cd87e2 0x367e0cb862c9ad3 0x267a455c20d1155) (w 0x25f4509823b0a32 0xaec160820b1452 0x317457186fb0df2 0x142c68a4e5f8212))) (q (q (w 0x2cfe0738b3e9cdb 0x328259acb35059d 0x108c4bc8a2f05e2 0x25e2517c21f01ce) (w 0x5141488db9161a 0x1be44c088ec9cf3 0x23b6073886b0212 0x206a73cc1451cf2)) (q (w 0x3e7a4d7c9af1526 0x3bde0738eab85e2 0x2cfa77fc2bf130d 0x268449b4f0d899a) (w 0x3c4e38e8ebe9343 0x3ab278fc6571c79 0x36a798c329064e 0x36e7578aff0646)))) (q (q (q (w 0x38a62898e291035 0x2774757c20d05a5 0x82c16a49dd87ee 0x3da668588689ec3) (w 0x3dd627184f31025 0x345a7bfc3cd1025 0xae47994f97841a 0x3dae27b8f6a9e67)) (q (w 0x3e6628b85191f21 0x36e27c8c3c31f21 0x3e7610f8d8f161a 0x25e27d6ceff10d1) (w 0xaf4514872b051a 0x2cb437d8e350572 0x3ece0848511130e 0x3e7a7dac29912f1))) (q (q (w 0x3e66477811f1f32 0xb145148fb50e51 0x261c37d88e90586 0x3e644248d7909b2) (w 0x23bc33c8869167e 0x39c73c8d1501ce 0x133c59648e9828a 0x39c7b488e8967f)) (q (w 0x39e435a88e9828a 0x31d41578c6c9f33 0x108c4cb8e6a98db 0x3ed6157869a932f) (w 0x14e250eca1d0475 0x3eca7dfc61315ee 0x3b7c073807b0846 0x357c7c884669f67))))) (q (q (q (q (w 0x279454884430882 0xadc4d287450e96 0x142c7d986551786 0x1ec0738edf1f3a) (w 0x39e433c81450846 0x223273ccf9911d2 0x1b4a7c8c1571bb6 0x12fc3d3869b15de)) (q (w 0x39c2118b7508ca 0x1ab415b89868da7 0x19b432a86d30a16 0x3c7c00383128da7) (w 0x57c0bf8e011512 0x2cc24c3ca0904aa 0xf5c5e14a1d943a 0x7ea5bac66d0d56))) (q (q (w 0x138c7a24e3b9c76 0x3b1616c8ec49f33 0x16627e1c4ad1e7d 0x32844c34fd18be2) (w 0x156c22f843b1f4a 0x213a4c3c21f01ce 0x16844ad4d0b9a16 0x5d42bb4fd39282)) (q (w 0x14c2cb4fd58616 0x3f662fe85949faf 0x3f6e18581711c01 0x166250dca1b1149) (w 0x4c3c44fdd8662 0x230a7efc017001a 0x32fc45f4df39be6 0x8fa65fc07b1276)))) (q (q (q (w 0xcc47e84fe1961a 0xf7410b862e9fa3 0x6ec0da8fd89fc7 0x13ac34d4fd98cb6) (w 0x3f9e2ea81ba9fcb 0x17562ea81cf0c51 0x33026c2c5f11b09 0x39344214cc181ce)) (q (w 0x17e43134e4d925a 0xdb40e6862e9fd3 0x156c6978e190aea 0x156c6978aab1cae) (w 0x395e003817686db 0x3fae44b80e71a15 0x228a7f6c49319a1 0x22bc44e8fed1fd6))) (q (q (w 0x15d4729887c9fd7 0x1b045be86470ae6 0x26bc4274fed8b9a 0x3bdc44b4fef8642) (w 0x229c10f8fee9fe3 0x173470d836d1fdf 0x1b0444b8ff1114a 0xdb64578feb0876)) (q (w 0x355a7f5c6031689 0x195c5b2496f92de 0x2b40f9821a9fe3 0x19c47d541f3816a) (w 0x176427f86968437 0xa0472f884e9f57 0x22a425f84cb0d36 0x3aa435a866d1132)))))) (q (q (q (q (q (w 0x397e07388ad0846 0x228c72f85091981 0x227435a865516ca 0x1a6a660c36d0846) (w 0x35245ba8cc51f86 0xb4c16a82b70502 0x225a72fc6550cda 0x1c71d4cc19982)) (q (w 0x258c21e897e9d53 0xfc421189cd0642 0x25fe695884e887b 0x108c2d082f101b5) (w 0x29b43dc89e507e2 0xabc7f240db8f76 0x3eac2fd85fd1e8a 0x25fc06d88a51a6e))) (q (q (w 0x19b444c886f1152 0x36e1f889d71062 0x82c2f482211425 0x186c309823b03be) (w 0x1fbc2db8281055e 0x1e8c34b869b15de 0x12fc26584c10f4e 0x27344b1859f087a)) (q (w 0x22a421180db114e 0x20c4336889910de 0x22b428483f113ae 0x10f61d488b481b7) (w 0xabc34d821b0d3d 0x25fe5ba8fea8437 0xac24e6c4bf1c41 0x3cbc4e649d784e2)))) (q (q (q (w 0x3b7c2858b2d1a92 0x228c336886f0846 0x1a5a06dc0db1fde 0x39c06d443d887a) (w 0x176c7bc8b1681b7 0x363e10f8d8e939b 0x36a76fc2071e9d 0x387c37c40db8d6a)) (q (w 0x3f0e27b821a9ef3 0xdb466080db112d 0xdb62f48eea81b7 0x10e2660c0db115d) (w 0x3a0a066c0cd0976 0x14a473944bb890e 0x309e32f8c269ce7 0x3132741c4811dad))) (q (q (w 0x16847384c4d8d72 0x223e362888e9ce3 0x29d276bc15d1f21 0x10a474242dd85ba) (w 0x3a162428eca94eb 0x2a12743c2db1d0d 0x3c544654a8585b2 0x1d8e16d87629d97)) (q (w 0x3cc22f5c5a70bd5 0x16a41b64eeb85b6 0x3c560018f8486db 0x399a4b7c59b12dd) (w 0xb7417e4e678b42 0x192e6ca864a85fb 0x3fc26cac59d1cc1 0x342c4514e618d86))))) (q (q (q (q (w 0x387a730c89d1cc2 0x36a46c482b70a16 0x3e62798c6b50cda 0x125453d8a03198a) (w 0x2aac2c785fb0bfa 0x1ad475588a50ab6 0x10ec730834910de 0x2d1a730c0db08be)) (q (w 0x142c37c8bc31302 0x228a5a3cd150212 0x195444e8d0b16ca 0x34644274d0b8d6a) (w 0x342c4cb88a69d57 0xeec74349979cc2 0x282446187269a17 0x1ec2d185630fb6))) (q (q (w 0x31b44a7456385ee 0x158c73c8889108a 0x2cfc7cf8b2d097e 0x1434288857d0846) (w 0x28a4591831b1a2a 0x22fa2b1c1090df6 0x1143b145a38da6 0x144459188c3168e)) (q (w 0x3eca369cd150a1a 0x1b4c3edc21f0fee 0x1f0c2d1856317de 0x108c08486f90e06) (w 0x158e32b857d132e 0x22f42d1ceff10b9 0x165c0bf8b468da7 0x158c591855b0636)))) (q (q (q (w 0x158e35a86570da6 0x5123edc4230fb5 0x230432a8b470b02 0x2c8c37c87db1186) (w 0x1b4e35a86d30212 0x215a2b1c9970ac6 0x372424988b71dfe 0x3f9a2b1c5630fb7)) (q (w 0xabc34d869f0ce2 0x265c12d85629413 0x12544e886d28ac7 0x274622f843b0a5e) (w 0x2cfe45e8ef71255 0x119c1a88c471cf1 0x1e443cb897d0f96 0x108c17889471f36))) (q (q (w 0xa047928a02968f 0x2cfc45f8cbf1f3a 0x24bc4c386d2967f 0x1b4e4e8807b117a) (w 0x32841408a1d1c99 0x87c5178f9d130e 0x261e5a3807b0692 0x2e147108e6d1a91)) (q (w 0x156c2c78faf0bf6 0x21cc765859f1182 0x195433c8e79130e 0x2cfc36986c30cda) (w 0x1b4e1a48b4713a2 0x1b4c4618eff10c5 0x43a2b1c9970ac6 0x96c2b146d380ce))))))) (q (q (q (q (q (q (w 0x3eb44644563932e 0xe8a4cbc563130f 0x191c34e407d80fa 0x10141fd800c8747) (w 0x162663f858893a3 0x3da250ecbdd13fd 0x295437c4a2f8ac6 0x12fc7d18a02967f)) (q (w 0x19b4524842316a6 0x1ae44348997057e 0x158e2b18a2f126a 0xbe24cbc2291fb1) (w 0x149c68042f99f42 0x28be07088309407 0x2d1e7ac86391649 0x25f426087b71de5))) (q (q (w 0x2d4e21184651a22 0x3aaa417c0e1105d 0x3844188a21097e 0x330433685630846) (w 0x9f47574b858d6a 0x2804169427d87ee 0x38a428982bf133e 0x2e165c288ae9403)) (q (w 0x2f762ad85fb0b1d 0x28ba5c2cb851145 0x158c06d866d1b46 0x1fbc3a440db970a) (w 0x36e06d88ae970b 0xb4c650ce1f0ea5 0x25f437e8fc4997f 0x1d4c3ab8cc19302)))) (q (q (q (w 0x368e3608aaa9a03 0x16842ce8f5d1182 0x36c2b188c3028a 0x1a404f84a69c9b) (w 0x1b2c38286e90226 0x33ac0a1803d0da2 0x1d34388810d1676 0x8943d386f90f6e)) (q (w 0xafc71484651c3e 0x144c569811f0846 0x3cec06b80e51ea6 0xd242b180e71166) (w 0x129e24a8daa813f 0x27e21d845f013e 0x1ba604f83490fb5 0x205c3edc7031bc5))) (q (q (w 0xe2423384170f4e 0x198463a85f30636 0x3d744608a090426 0x3d7c72685a10b3a) (w 0x21cc56984f70846 0x1b0c06d88c3028a 0x39c37488b7013e 0x5c57546e98ac6)) (q (w 0x176429385211116 0x19e44de865511be 0x1ba47e181b30d86 0x13dc36180e710e6) (w 0x96c2b18ad3013e 0x1ba64c3809f81b6 0x66c1e88f470495 0x27fc63788191b6e))))) (q (q (q (q (w 0x23cc35b84eb18be 0x3e3424b82ad0146 0x158c068843b08be 0x1ba404f890501b6) (w 0x82c103872a892f 0x28045a982251033 0x23bc43485131c52 0x125c4ad809f12a6)) (q (w 0x158a24bc09f126a 0xbe44a0498781ce 0x3e3433688f30d6e 0x232424b89350ac6) (w 0x92a17cc09f130e 0x5bc7c682ad132e 0x252c2ad8f930dd2 0x256c2d0859f1282))) (q (q (w 0x158c068849705f2 0x254c06d88e91122 0x2b6c2b140db813e 0x27e37480db013e) (w 0x36e7b781af1fb1 0x6be53d8bdb0375 0x5640ae85ef1735 0x5c00682e685f3)) (q (w 0x191c34d44978026 0x1ba640d885c8ac7 0x422474c4910cc9 0x385c47d49879332) (w 0x385c45e499791ee 0x25c64b881089333 0x3d124ffc6c31c2d 0x14e2500c4e709f2)))) (q (q (q (w 0x10c451146198c32 0x12fc55b4adb81e6 0x2d4e4b3810895d7 0x2f6e2898b9b8a72) (w 0x1b8c62fc03108b9 0x226c4d34c6f8622 0x3b7c169489b8cda 0x13cc4894db7859e)) (q (w 0x156c5334e2989c6 0x139c27c88129c9b 0x39b60f881ba9cc3 0x3dda765c65713fd) (w 0x3b7e27e84e709f2 0x3bce2ad81710dc5 0x3bde27784f71075 0x3c9614282930e51))) (q (q (w 0xa2614482990e51 0x238c2148e710f01 0x814169429988ca 0x3d4e20983789e77) (w 0x21627acc0f30fe1 0x260440d88691d96 0x87c04f81090df2 0xc8c1ce835a9ebb)) (q (w 0x1c741f481870a76 0x143428886df1426 0x8fc0df82d486b7 0xd6c4714f5f851a) (w 0x1c740c3800116ba 0x2a7a1adc07b0dbe 0x35244a788e38a16 0x15f47af835b1b52)))))) (q (q (q (q (q (w 0xae415b821f04aa 0x206c42e89a5057a 0x1d6c3e1825f043e 0x28a44c0897d0ef2) (w 0x1be437f87010e06 0x3da67ae81090df6 0x26047c2c21f1f4d 0x1eaa7c8c1090df2)) (q (w 0x11426f8e270ed6 0x3a3429c84291372 0x142c23284690a6a 0x3d747c8885d1a92) (w 0x269412a881b056e 0x28a44c0897d0f86 0x42437d86f90e06 0x87c2be809f0cf2))) (q (q (w 0xafc0dc476b9ed2 0x8940e0835a8f57 0x25f4129825718ba 0x1c0c3e186ff0ef2) (w 0x42437c8981181e 0x2f0c47188c686b7 0x270c1ad82b71b52 0x1f0c35a8dab1cbe)) (q (w 0x42438087030eb6 0x230c32b89ff117a 0x15f43b588c91172 0x2604374435b813e) (w 0x2ada374c21f0df2 0x23a23b5c10912ce 0xe5450948e38cae 0x1b5c38e8f149c4f)))) (q (q (q (w 0x13f47da4e5f8dbe 0x37de2468df69ebb 0xe4c009801705c1 0x31927b4c311061a) (w 0xd861b0835f05da 0x3196030832312e5 0x28327c8c03f1d0d 0x3a2c1e48315000e)) (q (w 0x3e542e985cd0712 0xe4c1714a0d8426 0xc241808431085e 0xde422b83310672) (w 0xb927ccc49106ee 0x10c42cb8b8302b2 0x117401683670c9a 0x195c2488f9908ae))) (q (q (w 0x31b40c58a0c9f33 0x368c24886571b7a 0x1b0427e8a090be6 0x17f47b54a0d84ba) (w 0xadc15f8b45109a 0x267435c82810372 0x37c42489350cb6 0x37dc4674c6d86b6)) (q (w 0x5a6dec4ef091a 0x37c4244df7822e 0x144c6868d2a9ed7 0x10844ad83f110d2) (w 0x117c1a4849b1446 0x31b47b580d10a5e 0x14447c84a2386b6 0x25da686c46508ce))))) (q (q (q (q (w 0x2a440868ea1007e 0x277470f874b0df2 0x21a428982bf1036 0x288c477895b043e) (w 0x31b41ad80d501c6 0x2582511c09f122e 0x387c1408c6d8ea6 0xadc285869b10d2)) (q (w 0x1adc6d48d8909fa 0xd6c06f88490cda 0x288e04f89171446 0xfc429c8def0f85) (w 0x20ac2898839108e 0x3d3c3878c249ed7 0x269465f81b90e96 0x1b5c7b58da9056e))) (q (q (w 0x20e4289821f18ca 0x1ec422883f1056 0x3e463d5885c9ed7 0x14b61c183870a59) (w 0x3d740da80111e3d 0x156c69b85fd04ba 0x1a6c153889b11c6 0x3e6e33686b509fa)) (q (w 0x3e6c45a82f91419 0xa9c46f8f910a5a 0x3dac27e869b0502 0x3b2c33686b511c6) (w 0x38c06f80d108be 0x288c32b835b01aa 0x267414087aa9447 0x3dae40d8858933b)))) (q (q (q (w 0x342a7cdc21f013e 0x25dc29c803f069e 0x1c0454889f1021a 0x242c2898f9b0e96) (w 0x288c41d8859133a 0x38c06f857d013e 0x3cfa4bbc35b01aa 0x25dc464499d89f2)) (q (w 0x342e2d086129447 0x25824cec4e71339 0x1ad4336869b0502 0x16ec3bf4f9b8eba) (w 0x16841b08781069a 0x50c45f81210222 0x37415b8bdd0da2 0x20cc7b98f3f01a6))) (q (q (w 0x12fc27e84e709f2 0x1eec3888a6d1f36 0xc8c18e87c30f72 0x117c1f888050a72) (w 0x22dc32d88b31186 0x214428986b511c6 0x22e45118ecb117a 0x4464bb835b013e)) (q (w 0x1d4c3db8127164d 0xadc5068e1f1066 0x144c08888c71b52 0x288c76588bd10a2) (w 0x27c4bb88b910e6 0x2b2088c35b01a2 0x1192090c02f005a 0x10ac232435b8852)))))))) (q (q (q (q (q (q (q (w 0x238e2698a128eff 0x2052506c52d11bd 0xf340094a23841a 0xc546ba4f73874a) (w 0xc1c6028d969f37 0x5e41254c058b9a 0x139c21784549f3b 0x1bec51489b89f3f)) (q (w 0x261e06f8d79130e 0x3e860848b0d1ac5 0x30fa373c21f0dcd 0x1bec37c8a2912fa) (w 0x2b0440d4c3f8212 0x25f47814ac1843e 0x19c4824f039302 0x10bc3294fa3904e))) (q (q (w 0x56c0ae83931f5f 0x89c05c8dd49f67 0x2c260d48b089f6b 0x8ba7e2c5f51d49) (w 0x3f96329845b0182 0x1a5c6b38ce708a9 0x3fae3238b7c9fcf 0x3f9a7f0cfe1021d)) (q (w 0x3f9e31f86430cc2 0x1d0a512ca2506bd 0x19bc7b44743843e 0x341a78dcd071e36) (w 0x17c42288f690cde 0x368c2e68d371a5e 0x95431b85889fdf 0x340c2cb4589964a)))) (q (q (q (w 0x114c0038f9c9a07 0x7dc53d81af0322 0x8747d78f449f3b 0xadc2e582530772) (w 0x2f9c3a68b450fce 0x277c3d385e703da 0x31942348d3b12e2 0x32dc190807b0cda)) (q (w 0x22942ac859d0afa 0x2dd40f88a1a8b97 0x35ac5be8a0114f6 0x20c428485cb0abe) (w 0x1954336860510de 0x23a444e864b199e 0x1c67345cb8caa 0x28041a189a708b6))) (q (q (w 0x42470a80d107a2 0x193c32686f91f3a 0x39246d18da91e62 0x313c22f88a718fa) (w 0x15ea3f3c65511d2 0x2df4668824508a2 0x269e3368d6b0b9a 0x277e0ae8e49110d)) (q (w 0x172e4d385cb0fce 0x16265a3863b0b11 0x36223f3c64908a9 0x23ac0dd49a78a42) (w 0x191c3388f931ede 0x1c0be48eb8b9a 0x3e6a0bec3431d8e 0x3a6250dc4ef1ace))))) (q (q (q (q (w 0xadc7b14b47844a 0x2f407f4c4f9632 0x37c37481089b53 0x20fc4518b690dd3) (w 0x191c6ef4b6989fa 0x17346838a0f1c36 0x286e3248a1a9bbf 0x1a6c67386491ae9)) (q (w 0x37f450d4e1b9a9e 0x27fa21ec4ef087a 0x37846d94ec78c7e 0xe4c1724f31891e) (w 0x13bc763869a9ec7 0xafc7bc81089d8f 0x22742cf88a69edf 0x149c26e4f79915a))) (q (q (w 0x206c31d8e6a89bb 0x25f418d8ed49f37 0x5fc37c85991302 0x6ba7cec9ed021a) (w 0x134c29d4e639cc6 0x213a7f9c3e91fe3 0x1edc5934ff59e06 0x1a6a7fbcf03164f)) (q (w 0xccc1ba47e78fce 0x3fee15f884e9ff3 0xb54167820b1e65 0x3fc61f68ff09ffb) (w 0x2f1274bce9709bd 0x3ffe29c8535098a 0x2caa800c3e90701 0x1df47fe8f25057a)))) (q (q (q (w 0xa6618e8298a007 0x2512802c03d0da1 0x3c42803c5a91b2a 0x1f8a788c5a70b52) (w 0x36542f6872703da 0x3c947fe47e3a00e 0xd6401082fea00f 0x1d7c75f42ff86be)) (q (w 0xd641ce900985fe 0x340e18d8d02a017 0x400a1ffc3ff13d5 0x35436c49eb9fe2) (w 0x3d74419500d81c6 0x1db438f500f90e6 0x404618383728edb 0x118631b84610b09))) (q (q (w 0x15be00f80210add 0xb92436c86d0c59 0x5745335013801a 0x2f9c792501582ae) (w 0xde4026836e9e4b 0x2f5e5eb8e6aa02f 0x40661fe84070019 0x11a2633c06518cd)) (q (w 0x2f9c803501b8652 0x5245e050078212 0x40761948b189783 0x17562fa85d513ad) (w 0x1b3c177806506b9 0xf1c28d8e690f62 0x11a415f84290b52 0x2f5c233807b1632)))))) (q (q (q (q (q (w 0x396c1908a3d16f2 0x2f9c5a542ef92fa 0xf1e38d871f0d9e 0x390214cc29908d1) (w 0x213a28dc64d0c86 0x2d2c36b47b192c2 0x19b445a4b4b97ce 0x9240cf4b799702)) (q (w 0x7d60fa819e9703 0x1cbe10786d50e5d 0x22ba720c6b5115d 0x3f9c332501f8d86) (w 0x172e2e588a2a043 0x94a811c25d115e 0xadc31d846118fe 0x3a946a48b7b0bce))) (q (q (w 0x11861f888050a16 0x22bc19088a3115a 0x229c72090231ef2 0x3f9c4ff4b7b913a) (w 0x407c5bd84ef115e 0x172c08849ff96f6 0x172e4ff88af0d82 0x12fc55b8ff50f6d)) (q (w 0x1a6c1528a0c96f7 0x19b45bd8a0d916a 0x44432b845f115a 0x28363368a0c96f7) (w 0x172c4578b7b1139 0x2da45064b7b93fe 0x195c22f811116f6 0x1ad42e589ff115e)))) (q (q (q (w 0x3b2c4ff45cb915e 0x394c2f045cb8b96 0x172e2e588ae93ff 0x58c39082830471) (w 0x3df40c38e950e36 0x16841788c96941b 0x1494243847496d3 0x325e0a4855096f7)) (q (w 0x39064a783f11e21 0x11d2765c4891b91 0x230a788c42d0902 0xbc46234f7d99f6) (w 0x3f9e2f88ba8988f 0x3fba52dca5b0881 0x26243434fef8d82 0x3fd645287550b72))) (q (q (w 0x397280fc39f0b8d 0x144c42c502389aa 0x36540b0836ca04b 0x1e8c4b687d51aae) (w 0x18cc33484670f3e 0xc842dc86811e1e 0x3c3e40187c519c6 0x6423a7c2bf0e9d)) (q (w 0x409e2ca859300ae 0x1c0451c8a911f11 0x1ae45e74f898846 0x9d4097811aa053) (w 0x40b634d902b818a 0xe1c1c685d70839 0x307c3fe86d2a05f 0x247407082f10b3a))))) (q (q (q (q (w 0x20f447c881f123e 0x10746d18fa91d22 0x1a5c2db8387071a 0x185a3fec66f09c6) (w 0x40bc48446179f76 0x1c5420e87fd1d22 0xd123fec387071a 0x40ac08d8477001e)) (q (w 0x1a6a08dc69b04ea 0x19bc2a78e03025e 0x40b46004da389c6 0x19bc1c6811b0cbe) (w 0x368c70184e30a9e 0x4bc6f084bc8237 0x105c3fe4da38a9e 0x1ff45558de68ffb))) (q (q (w 0x46c493869b1b46 0x138c2a5866f071a 0x4bc0a5411b813e 0x1c544938e030d36) (w 0x153c337811b0826 0x46e04f84e30a96 0x41425e82750259 0x4b6271866f085e)) (q (w 0x1a6c0968dc7122d 0x46c271854f0cde 0x56c0ae86528237 0x22e404f88ba825b) (w 0x9d61978474825f 0x228238ac2f1183d 0x121c13a47fd813e 0x1ff444f42758a46)))) (q (q (q (w 0x248c04f89128ffb 0x380e32e8e4e9b47 0x393e1e480130689 0x46a6d2c5231b49) (w 0x19745bd411b8a3e 0x3ea6080847a96f7 0x111a7ddc0070201 0x1c0c072810f0042)) (q (w 0x863dc89e50f86 0x3b3a815c3070af5 0xa743734ecf8b3e 0x17ec19d8dcca05b) (w 0x43400e8108a05f 0x6141948588a063 0x2f2c81886d8a067 0x1d4c3ab89810dfa))) (q (q (w 0x33ac6e98b3aa06b 0x146e9c03b007a 0x3ed4818810d1922 0x3c0c7b786f90f6e) (w 0x28429c50378a26 0x387c37c87b7021a 0x40c4802810c8143 0x1d343818bcb04ae)) (q (w 0x14441c083ef0f86 0x81436f872b0142 0xb3c1698295050e 0xf475640a19ab6) (w 0x40c408683ef1d5b 0x27c45e582570a22 0x1d6c4c08e1f0dfa 0x356c05087530eae))))))) (q (q (q (q (q (q (w 0x357460b86de8143 0x328e7998ca2a00b 0x3c2632e85251e11 0x2ea281cc66d0d39) (w 0x15c7934ba98cae 0x329422b503b9e42 0x40fe2618380a07b 0x81610282070f19)) (q (w 0x11d23c6c0fb143d 0x11d2322c6450ca2 0x6250fc2e305ca 0x133426a878b1886) (w 0x1f8413f5041897e 0xc8415a427f8e56 0x410e1b68612856b 0x3c3e2ce85591e1d))) (q (q (w 0x25f458c8bc908d1 0x39ac25487e29793 0x25b44be8a3d19c6 0x289437d86f9077a) (w 0x15642be8973021a 0x39aa254c3210b3a 0x1be4514897d1372 0x411606f81090df6)) (q (w 0x411e0ac815d0b2d 0x4126440865f066a 0x412e29585291e7d 0x2132826c4e50725) (w 0x15dc442504f857e 0x414e73c8784a0a3 0x15dc2ba8dab1f6d 0x3ede0ae81570356)))) (q (q (q (w 0x415632a86b512fd 0x4b282bc5cd1a59 0x13d48265059885a 0x5640088e3ca09b) (w 0x183c17f505b82ba 0x19b482c42ff8b72 0x380e2928e02a0b3 0x1a1a7d9c6731f65)) (q (w 0x15d282ec45d097e 0x417282fc15d02ae 0xd622b2c2e90aca 0xefe1df905d863e) (w 0xe4a82cc65d20b1 0x2df2830c5290a56 0x37d2831c66d0d6e 0xafc5564df589ea))) (q (q (w 0x614192858aa0cb 0x419e21384408b17 0x2dfa3bdc77b0fad 0x55c55c4b7f89da) (w 0x13444e44ab982ba 0x28f47de8d95112a 0x1fa42508281057e 0x186469182d505a6)) (q (w 0x222443b81ab1d4e 0x543c383f10c0a 0x147230cc0110016 0x147615f8f330f06) (w 0x3ef444a84d11ec9 0x128428e82cf0502 0x27c46ca8ab70a72 0x6ac3f487f3147a))))) (q (q (q (q (w 0xfc4302888910ee 0x4400580150f0e 0x41546178c868f07 0x1e0c30985b9112a) (w 0x6c430c820b040e 0x1f043c383f10c0a 0x30be008800b002a 0x82c6e8851d2069)) (q (w 0x3a9c3098ab70a72 0x1fbc4f88d950b16 0x1d4c3ac875b147a 0xee42f08891185e) (w 0x222443b81ab0706 0x16842af83f10c0a 0x27c42ae451d8afa 0x30bc44a875b1d4a))) (q (q (w 0x157c1f885b70b72 0x82c3c1455d8b42 0x1d7451e86190b0e 0x157430987f50fd2) (w 0x15642d0855f07e2 0x15f4302851d0c06 0x3a143da455d8362 0x14e43c5850b0a22)) (q (w 0x1f5c56789f115fe 0x14742ae831f1a42 0xd24008800b002a 0x14762ac857d07e2) (w 0x178a2aecfcd1d4d 0x23c22c5c5751572 0x178600880150016 0x414230cc5131099)))) (q (q (q (w 0x179c0ae81570a3a 0x41645e783830626 0xd2430286b51d4a 0x224430c87b50a16) (w 0x4400580150f82 0x36ac237812c8a3b 0x1474237d0470cda 0x5430c87b50cb2)) (q (w 0x147644880110016 0xd2432b846f20b5 0x1e1c25f8ad088df 0x16dc18985790d2e) (w 0x179c30186130706 0x6c40ae81570c0a 0x543e0859f0692 0x15e643f80110016))) (q (q (w 0x3a948308c2d1989 0x258c3da90590af2 0x19b435a812d0842 0x1fbc23787c10caa) (w 0x1ef43ae89e512fa 0x14e43e187b90f6e 0x4400580150a3a 0x1e12237c89107e2)) (q (w 0x2c00a851d84b6 0x180e43985798022 0x225430ccedd1b25 0x1474439446f88de) (w 0x4400a800b08de 0x162a237d04f1122 0x162e0ae81570356 0xfc42668b6913b1)))))) (q (q (q (q (q (w 0xc1618285328f07 0x3eca4b1c0ff08b1 0x25aa4ecc38d070e 0x21ca57fc2eb0b7a) (w 0x344073882f1b1a 0xbea417c15702b6 0xbee268872b0ece 0x17823b3c4c31955)) (q (w 0x2ecc3404c2d8af2 0xa440b18741047e 0x1e1c61687f101c6 0x5430286790b16) (w 0x3eda3a0c0110016 0x21fc04f87b50916 0x54302888514ce 0x5740ab80110016))) (q (q (w 0x178444a846f10f6 0x2bbc10f8c78910b 0x15be071856f0f9e 0x28a44b6873b18f1) (w 0x15bc087473b82c6 0x1d04442873b0df6 0x38bc3da456f81c6 0x1cee533887f013e)) (q (w 0x15be2f0856f0c05 0x22542c585b90f0d 0x4400580150c0a 0x87c6b28c788e83) (w 0x1fc482f878701c6 0x542b785b7185a 0x41222b7c0110016 0x5439d48858222)))) (q (q (q (w 0x5740ab80110016 0x1c0c5a8819e8e77 0x1a04562880f0406 0x1fe25a8c15902ae) (w 0x80c106819f00ee 0x55c008800b002a 0x160c5064bb382b2 0x119c0868615007a)) (q (w 0x28a437e87ef04aa 0x1d5c3ac898112fa 0xb5406a87530eaa 0x6e415e8bb315c6) (w 0x1954096842d1102 0x1e2c5a886670c66 0x96c3f8821f15b2 0x2254444887710de))) (q (q (w 0x17842c587870e82 0x2c302846f10f6 0x180a096c0150022 0x178444a812d0522) (w 0x160e5088252825b 0x162e0d882b720a9 0x11bc43d8bb310dd 0x3afc82c87b48c07)) (q (w 0x1b440028ff11ffe 0x160c81a8bcb043e 0x43401e882f0f16 0x1bf44f882570212) (w 0x1d4c3ab875b1302 0x44005801505a6 0x199e301888910ee 0x11bc43d8c2d1109))))) (q (q (q (q (w 0x17842c586668e83 0x4b43a086050ade 0x10845a78466825b 0x2254351831b0522) (w 0x221455590490b2e 0x166c44386571a52 0x56c24890150f0e 0x1fc4301815d02b2)) (q (w 0x11bc43d812d04b6 0x5400580110bc2 0x21fc77f884c825b 0x96c3f8812d08df) (w 0x1784008800b002a 0x4400580150f0a 0x15be3668466825b 0x21322c5c52514ad))) (q (q (w 0x17860738291174a 0x19542f08e170f15 0x2c09688830d7a 0x15e43f880150022) (w 0x440058015112a 0x3cc41238ec68af3 0x123c7db45e18d86 0x180e302812d1106)) (q (w 0x3fc2aa81331c35 0x180c27788cf087a 0x5430283490bc2 0x123c2bc86c30016) (w 0x1f9a2f0c12d1106 0x180e2778d4f13fe 0x91c158813316f1 0x21ec39d88cf0c06)))) (q (q (q (w 0x181424784ef0bc2 0x15e436181b70356 0x1fc4237812d1106 0x147400a800b0022) (w 0x4b6008800b002a 0x27ba237c20d05a9 0x13c43c645798cbe 0x13b427083928bc3)) (q (w 0x199e01e810a8c07 0x23c2366ca3b0acd 0x4400a800b025a 0x19642448474825b) (w 0x3cca39dc52511e2 0x1cea3a0cffd052a 0x1cee09682e505c6 0x2aea3c6c48b1b55))) (q (q (w 0x21de478882f8d6a 0x1fc425f80e717b1 0x204c35a825b0d36 0xa043c288770f16) (w 0xe441c2838b059e 0x94a43bc66d025a 0xb941738653043a 0x2604336865d025a)) (q (w 0x3ea243bc8770ea6 0x29e461e48858cba 0x1e2c55b87b916d2 0xb9c24584850f12) (w 0x18141c883850716 0x1eb409682e12082 0x24c417282e3110a 0xe2c40988770e76))))))))) (q (q (q (q (q (q (q (q (w 0x221609683850722 0x221e2428ad90f15 0x133462e88710f15 0x221c23a850b0a6a) (w 0xa44167875b13e2 0xb8c17088850fe2 0x1cec498865d05ca 0xe2c40988770f5a)) (q (w 0x1cee09683850722 0x2152438cbd1193d 0x2d1a39dc73b057e 0x40c45e5825300c2) (w 0x21de37e8747021a 0x1b5a442c4d715fd 0x1162443c0d701ca 0x13c422a4889890a))) (q (q (w 0x27fe24888f0919f 0x299414d81611e95 0xe444ff8fde941b 0x115409683850716) (w 0x28ee09682e505c2 0xdbc1ba8077083d 0x3f7c17182e10c0a 0x4b41c2838b0722)) (q (w 0x13c407f441f8f0a 0xb941708459083e 0x27fc0968a3b0462 0xe141c583911fbe) (w 0x2b64498441f825a 0x1e2c7ef88f10926 0x1cec20f8da30f5a 0x4b41c583850722)))) (q (q (q (w 0x39c14888aa93ff 0xdd402d80770ff2 0x1e2c6d187ad13fe 0xb8c1708785083e) (w 0xe2c1c88fdf0e76 0x1fc220fc12d070a 0x116a20fc41f04b6 0x22ae25f84d51932)) (q (w 0x7ea20fc41f11e1 0x124422a49ff8cae 0x107e20f87849477 0xb84173860514f1) (w 0xe2c39d8923013e 0x295e0968391070a 0x2bfe1f88b6919b9 0x1cec491875120a5))) (q (q (w 0x4b41c883850716 0x295c3c3841f0b42 0x1fbc1a588d294af 0x1d143a4896d1312) (w 0x87c2f38255164a 0xb8c78f817f0b26 0xe441c5873b1246 0x168428e87f10692)) (q (w 0x29e43c385b9083e 0x4b417083850cf2 0x3c3a1a5c60505ce 0x19541a587c11dc2) (w 0xe2c39d892305ae 0x29e43c3841f0722 0x4b417083850cf2 0x1fc4148860505ce))))) (q (q (q (q (w 0x6cc7f2434b8a3a 0x13f415b90550cda 0x41143a68f77134a 0xb9c30284670f4e) (w 0xc843f882e505c2 0xd2c3d681110f82 0x107c28e8a570f16 0xe141c5873b1246)) (q (w 0x35d21a5c12d0722 0xd2a5a3c931091e 0x233c4b1434b8caa 0x1845874963891e) (w 0xbb42158ebf0da2 0xad431b85b105ea 0xfc419085b90b42 0x18425f8a70961f))) (q (q (w 0xe0406886d908b6 0xbb417a8fc7161e 0x18dc16b87510b62 0x16e42d084290856) (w 0xfc439d89230642 0x29e43c389631262 0xd2c3d6860505ce 0xb9428e8a570f16)) (q (w 0xe441c2838b05c2 0x184a587c41f025a 0x24c41f88255170a 0x5fc2c985e712c6) (w 0x2c3c3e086571e3e 0x29e43c385a10b72 0xb8417386050f5a 0xe2c39d82e505c6)))) (q (q (q (w 0xd240968391070a 0x295c3c5851d083e 0xad21a5c34b0c76 0x19b435a8de70a16) (w 0xd2c08887c10c0a 0xe2c39d89230a3a 0x107c0968391070a 0xb841c8834b168e)) (q (w 0x4b417283850716 0x23c41a5ca570f16 0x258e2918054883f 0x373252bc51f00a9) (w 0x191c339867501b6 0x36e35f8d890bde 0x3eba587c63308cd 0x3bb41294b478ce6))) (q (q (w 0x119c234863b0a16 0x401a5a7c98112fa 0x29e25a8c75d0e06 0x18c45214b799c8e) (w 0x2e1633f8a438c66 0x12367c0d50d9d 0x2ece03d8bcb134a 0x5c64e800d0695)) (q (w 0x155429084051c3a 0x124c35e854f02a6 0x244c35e8a028697 0x124c27a84f109ca) (w 0x108c2b789789407 0x30b60738c3e8adf 0x30be51489891ea9 0x326678a8f130efd)))))) (q (q (q (q (q (w 0x27944b689e3087d 0xc8459487c493c7 0x3276268853a9653 0xcec7f34c9f87d2) (w 0x143428890029957 0x1d6c3e185351fe2 0x5ea66ec7010e06 0x348e22a8d67060e)) (q (w 0x312262fc03518bd 0x5ec6918d4f860e 0xf3c055417b98be 0x30bc3dc40ab816a) (w 0x43262fcab7079f 0x15ca691ca83161a 0x353c6cb4d8d8b9e 0x14441ef88049a9f))) (q (q (w 0x61459f810c9b9b 0x79c2c64b3f80c2 0x1d242c186370faa 0x60c12882bd04b2) (w 0x8e431a8b8a84b3 0x1f3c3e58aef1016 0x22222c1c5b91aae 0xc4444480b885a)) (q (w 0x2e6a01ac42d006a 0x276c3e6488987e2 0x12b41e88f6893b7 0x197c2168cc708f6) (w 0x164c1eb84749737 0xf5c23b4e1b8cbe 0x3f5c0fd4e2f87a6 0x13ec274800c9c8f)))) (q (q (q (w 0x197c19d8b6e9d4f 0x32f62188cbc96df 0x1b619c806d06e5 0x1a1a3b1c3c30ec5) (w 0x83a14fc29f0b7e 0x1c8436b87311eda 0xb5416781e30e52 0x4d4159813c9dbb)) (q (w 0x29a631a8a688567 0x110c14086370d99 0x16be4f2896d0b5e 0x152a366c51f1801) (w 0xde2770c4010d8e 0x13a422b4eed8c46 0xde18880369e1f 0x3c4e21880f508ad))) (q (q (w 0x2d363e18b4d0f71 0x8fa7a5c48b1d21 0x2ab211fc1c1037e 0x30727aac21f01be) (w 0xe342834c1d8d7e 0x1dc40b4f658706 0xb5444b820d1edb 0x3144197800c9f53)) (q (w 0x3db67b6837898a3 0x22fc460855b0dc5 0x2fa27d7c5a10b3e 0x3ece00380090202) (w 0x3ecc1ba84ad18a1 0xc2403a8379074e 0x359c01a8faf116e 0xd6242842d10e6))))) (q (q (q (q (w 0x12b41e583a71e7d 0x37161868dc49f5f 0x3ece20684031e7d 0x2d0a04cc1ff0131) (w 0x290c46249c7938e 0x2b0c31a8dbe9487 0x3f362dc88f51f6f 0x3ef27ebc5fb0b31)) (q (w 0x401c80781a91322 0x40cc3a986f90306 0x23a446b8bc90b12 0x195430288c31166) (w 0x166c46586b50cda 0x23024c8c55f0afa 0x264646589910222 0xfc455b900b0569))) (q (q (w 0x1dcc3db8e17117a 0x22dc46b859f1792 0x10ec32a88c31166 0x264408888e91182) (w 0x232c35a866d0caa 0x3f9e41788ca9323 0x34ea7ffcdab1195 0x230446b85590b3a)) (q (w 0x3ffc4e184910222 0x35245a2850b0bce 0x10ec46586b50caa 0x34ee45f8fe71176) (w 0x7f44288b4f18d9 0x21cc34d8e210502 0x142c56e4b4f8cda 0x231c47387d695bb)))) (q (q (q (w 0x3a942f385f51b2a 0x2d3c25f899d15ba 0x22f408888c111ae 0x1ad424789c30922) (w 0x232c7f388bb0876 0x2c9a3ebcd3b117e 0x1f5c6d548e79c3e 0x264479647d79196)) (q (w 0x3f9c45d87d70abe 0x231c2ea8b7c95bb 0x13f44ce8b751322 0x1ad4336865515ba) (w 0x1f5c7f388bb1196 0x16c00381928bab 0xba41d68bbf0626 0x225c7c9857b0ab6))) (q (q (w 0x1e3445c89d7039e 0x4bc64389bd023e 0x15ea0c9c8cb0baa 0x2dd42948f3f075a) (w 0x1ad432a81931a92 0x232c4de85d5025e 0x14ac3008ea48327 0x3eac15784eb1e7e)) (q (w 0x26f464381931066 0x4bc35a866d10e6 0x34220c9c8cb0baa 0x14ec46087bd0b3e) (w 0x12fc2758f3f17ba 0xfc435a88730436 0x12bc7048cc28c03 0x18047108503071a))))))) (q (q (q (q (q (q (w 0x179c0fe81bb04f2 0x176c8258d491d4a 0x16dc2e689bf0bb2 0x157c35a866d10e6) (w 0x4bc3c6852f116e 0x6ea300c8cb0baa 0x3a9413887d783fa 0x66c31749919a92)) (q (w 0x19544eb897f04ba 0x34bc27f8faf0d6a 0x7544c8904b075a 0x4bc4398c870326) (w 0x18044de88cb0baa 0x264482584ff1d76 0x26f4643819303aa 0x175409788730c02))) (q (q (w 0x3b2c45e41939196 0x232c2ea812f0326 0x1754765812e8327 0x32242d941d59196) (w 0x19b471082af097e 0x8746df46018d6a 0x3ae41408cb70ca6 0x412c238846d198a)) (q (w 0x6a40d981fd11be 0x4bc15b81930cda 0x1ad432a86650baa 0x2ee4419446d9196) (w 0x231c1f885a10c02 0x2b8445b88bf10e6 0x4bc3c681931172 0x75445e85d51196)))) (q (q (q (w 0x412c7e28f3e83ab 0x2f62300c4ff09d6 0x12fc0ea860115a6 0x19b4439846d1c42) (w 0x4bc45c82b70d6a 0x75644b88cb0baa 0x64c45f82f11ad9 0x4bc0ea8f09117a)) (q (w 0x20cc2ea88b91196 0x35248258cc5055e 0x7543c688b710e6 0x11b646585d5025e) (w 0x1c52300c9f10f99 0x26462cd83f113b6 0x16dc4c8878d116d 0x231c46084ff137a))) (q (q (w 0x11b42fb85fd1d76 0x142c82588bd198a 0x7546a48b451e12 0x22e40978193117e) (w 0x232c32a86b50baa 0x40c47578ea0825f 0x64e4598bcb021a 0x23a20eac6c30cc9)) (q (w 0x2c4c369446d8d82 0xd545f545d587e6 0x267600380fe9323 0x36ba4dec4bf17b1) (w 0x132412949bf8cb2 0x2b761fa879893b7 0x18bc31681d90fad 0xc941ae41d984e2))))) (q (q (q (q (w 0x2c4e2cd8c1e8faf 0x13347e74b278b72 0x133468c4b4f8846 0x2e4c6944bb98846) (w 0x293c17e4b938caa 0x16ce5b485b285fb 0x30423c84b70ca5 0x31c32944b7817a)) (q (w 0x11642588b9b16d3 0x197c21684b708ae 0x197c6554b9b8ab6 0x2fae2e78d2e977f) (w 0x26a2636cb530a75 0x384c1a24caba096 0xf6404c4cc399ea 0x19403086d08133))) (q (q (w 0x34260b88a6687b3 0x34ee790903b0685 0xf246cac99312f5 0x15146e44daf879a) (w 0x23222a2c8c9117a 0x2a8c29d4dc79b8e 0x3ae625f84e911ea 0x303c02285811d29)) (q (w 0x225c0a2825708ce 0x22cc211844101ae 0x1f0c3a688b91186 0x1edc4be87b913ca) (w 0x35c60787329e5b 0x3a7a7e2c3250212 0x22cc43b825103c2 0x26c4608fc51186)))) (q (q (q (w 0x106420d860518fa 0x3cb445d848b116e 0xe3435485e70042 0x1c0c3a683a70a5e) (w 0xb4c3dd87b7147a 0x1ee44c48d5d182e 0x1ab415b8eb91172 0x1d747d784b10caa)) (q (w 0xf7425f853b0f86 0x232409785451b8e 0x121421684748837 0x19944644dc78cb2) (w 0x18415b8bb29d3f 0x42408690311c0e 0x1c0c3a68507023e 0x195474f89c30f86))) (q (q (w 0x3cfc1ee84bf0a76 0x14bc20d85010876 0x4bc33c83a70a8a 0x2594509441b9192) (w 0x22e42118fce92cb 0xe9c79f84bf09d2 0x21d445f4e078a8a 0x231c25784bf1b2e)) (q (w 0x381c282849111ea 0x3cfc35d84190cf2 0x106c46483dd025e 0x21d62a2852f074e) (w 0x21d40688cdd0211 0x1aec4638e071066 0x151425f88c31166 0x11ba43ac41b1192)))))) (q (q (q (q (q (w 0x29e24f9cd6913e6 0x365c1838cdd8c9a 0x2142703c4911ad3 0x3d9408f88b3206e) (w 0x19e42a2852f10ea 0x140243ac8c9025e 0x32341c68e9f9b8e 0x3a7a646c3a70832)) (q (w 0xf261d3838d0792 0x22ec20d86bb1919 0x4bc33c8faf10ea 0x32362a2852f1192) (w 0x23d4068813f059d 0x12fc274880b1066 0x2fcc45c413f825e 0x1c2c4f88537027e))) (q (q (w 0x12fc407880d0eba 0x64a09fc8c9025e 0x1d3459d810d007a 0x2fca0c9c2bf0e06) (w 0x232409781930f86 0x3a7e4f88bf28e17 0x2324097870b0eb6 0x1aec46383490e17)) (q (w 0x15ec45f4eb99192 0xc434385b70b72 0x13a440588f51b52 0x231c09f8eb91172) (w 0x30041b188510d76 0x12bc646848b08ea 0x22ec32c83c91e7e 0x1514297841b10ea)))) (q (q (q (w 0xe9c464812f0cf2 0x4fe1ee84bf1f5e 0x2a121e4d04b1b11 0x106e21f8441004e) (w 0x2cea257cb3b10a1 0x149481445458e9a 0x14ac32e8c0a90eb 0x4bc4644c0b8bea)) (q (w 0xbac58e4c8d8cf2 0x3ae62ad8ebc963b 0x40426c8c3411b21 0x106a796c06f0666) (w 0x116a20dc4230a1a 0x3cfe183843101e6 0x11ec7d7c6591191 0x3f162168483066e))) (q (q (w 0xc041b8813f08a9 0x1247d780552096 0x22dc24183371f8a 0x143c5094faf885a) (w 0x3d6607c8f589f8b 0x373c5f480bd05c5 0x3c4ce4fcf9b8e 0x115405f84bc933b)) (q (w 0x3f9e3398de4817f 0x284a615c3111855 0x14e40f583c18782 0x26043e18ceb1676) (w 0xa1c37c87030e1a 0x34462e8109052a 0x23240978c810986 0x142c25f88c31166))))) (q (q (q (q (w 0x149445e904b072a 0x294a7ffc851057e 0x307c2b58c6719ae 0x1c0c4b687790f86) (w 0x15642ce86fb0dfe 0xb541608ee48ad7 0x333a529cc3705a6 0x7f45394ccf8d6e)) (q (w 0x335e33686ad1c42 0x12146b38fcf1901 0x5242a65003885a 0x3ffc80188c8a017) (w 0x33ca7ffc873097e 0x1adc66b500f87be 0x3ea47dc8566a023 0x203c404875d0f92))) (q (q (w 0x166c2ac85b90d0e 0xde22b3cc8d1196 0x38cc1838da90052 0x3ffc47a8567117e) (w 0x323446587fb118e 0x156c06386a28acf 0x22fc46087f11a6e 0xd642d0859f006a)) (q (w 0x424068880b05d2 0x1eec44b870314da 0x231c55b83f10f86 0x1974216866519a2) (w 0x3b2c45e84851ffe 0x371c6e78be90636 0x39b201ac8b71192 0x262461847f184f6)))) (q (q (q (w 0x156c7c94c8d92da 0xbc1d883129f27 0x16e45478946805f 0x2a3e4b689e505e2) (w 0x2dcc23d80c50269 0xd9c70040c5886a 0x156c0cc819d0b2e 0x38c36741358cae)) (q (w 0x9c40e78e6c86cf 0x11d46e08b9c839f 0x20f2138c65d0a4a 0x15f43f146cf81be) (w 0xb0415d86d48fc7 0x1a2e21b868a9b83 0x223233bc4370ced 0x55e0ab812d20ae))) (q (q (w 0x39b62bb86e305c1 0x5d43d9c41f0f65 0x4b44464e6d9cda 0x2a6e2198a9a911b) (w 0x2d1e2fd8b470025 0x249a7d4cf690ae5 0x26727dcc917013e 0x10bc22c845509d2)) (q (w 0x3ea42ee8e00a053 0xdd22eec55b1ed2 0x3e0a820c2e305c2 0x43a3b6c32b0eda) (w 0x395482b504981be 0x325a72ac5cd1a5e 0x5246c14c97882e 0x413e0ef86de9b07)))))))) (q (q (q (q (q (q (q (w 0x1b44077866704ad 0x19742c546678de6 0x14e42618d9c8b17 0x284a379ce8d0a6a) (w 0x3e0c12a4d9d993e 0x109c4a34f8384a6 0x1c4c38b86cb110e 0x1b42828c06100ca)) (q (w 0x414e79180d701ca 0x3e0680282071f01 0xa5416681c30d01 0x13842768812859b) (w 0x108c55e8256a0ab 0x4b60968ed6957b 0x22324efc9df1119 0x13bc71442f985f2))) (q (q (w 0x3b5e35d8aaa9c53 0x3cc27acc0fb1eb1 0x1b0c7634f318d86 0x27ee24689fa9d8f) (w 0x295a82bc6570b25 0x123c4674a578866 0x36be2958dae919f 0x9fa096c12d11d5)) (q (w 0x18fc581427f8b4e 0x5ee248817a91d7 0x386a01bc0f9006d 0x73c0ec4b038676) (w 0x36562958d9483b3 0x37323b6c0450ed9 0xbc44f14dcd863a 0x5561cc815493c7)))) (q (q (q (w 0x239a102c1a50409 0xa5c4e343998a26 0x271e0338adc91cf 0x4012102c2050411) (w 0x183417f420997f6 0xa66235829885ff 0x4102235c0e70b5d 0x30722d7cb951fb6)) (q (w 0x16ac6f94add8822 0x169c7be4b958b5a 0x2fae1818bea97f7 0x269e35f8673134d) (w 0x12d2678c29519e1 0x7bc2ca4a4b9496 0x7be32d864706ca 0x1a0a6f9c00d0f65))) (q (q (w 0x335a70dc6690942 0x4327bec5250d72 0xfa477a500587b2 0x1847c381089deb) (w 0x108c6885059821a 0x6fc2b45061899a 0x41a62dc856c8ad3 0x15da4dbc29d136d)) (q (w 0x99c129506b8616 0x156c4f7426784d2 0x149402a42698cbe 0x3cc6fd49ef8cba) (w 0xf0c0f48f349bf7 0x119c4d2825508ca 0x3cd610f898112fa 0x119c3b1c76308c9))))) (q (q (q (q (w 0x1194288876ca0db 0x2654129506f88ce 0x241412d88b6a0e3 0x184a838d071043e) (w 0x10141a2427f84fe 0xe0c2a58df108ea 0xdda6f8c6490c7e 0x1bec08450738332)) (q (w 0x41de0738a4d20eb 0x154a83ccdaf0aa5 0x1f5a83dc54f074e 0xefc3c082dd07b2) (w 0x2cba16ec425084e 0x23b448c44278846 0x2cbe21189468faf 0x22c412d88ed1195))) (q (q (w 0x232c70b89189197 0x3722465c6550d7a 0x17f41b2507d891e 0xdbc1d68cbaa0ff) (w 0x420e2788d80a103 0x2ec5e5826f0c79 0x1c4c36a86cb044a 0x307c01281c712b2)) (q (w 0x2ee4b685591eb6 0x3532137cdf518a1 0x21aa842c42f09c2 0x232c4af5087857e) (w 0x7fe0ff80aea113 0x2e4a845c34303f5 0x26825c9c6bb0bde 0x4ba4d0c0e72112)))) (q (q (q (w 0x22c44d0895f04b6 0x347668e886a9343 0x310a844c4bf1fed 0xccc1bb508d89fa) (w 0x33567c38cd4a11f 0x3272848c2b9059d 0x14442868381178a 0xedc2f24c9d99ee)) (q (w 0x1afc73243b783b6 0x33de1068b428bcb 0x22e2657c339195d 0x3852732c4cd1ffe) (w 0x1e7c7ffc4670636 0x1e9c33e8e88a127 0x59431c84670ada 0xaf46078f83063a))) (q (q (w 0x1c5c38f83810342 0x221c7c384d71d2a 0x10fc54680d701ca 0x22cc4618ae1170e) (w 0x68609788bf0692 0x1d343ae8c0f05a5 0x8943968efb0f4e 0x4bc46182530c6a)) (q (w 0x26625c3c7a70e9a 0x2e1c15b86bb1726 0x195c2be81a11172 0x33643d3874d117e) (w 0x25b44f287a70e06 0x3ffc0bf90931312 0x255455e41a182fe 0x2d3c097495593da)))))) (q (q (q (q (q (w 0x327401e8c549333 0x2e1e36f872b0da2 0x315614382251b7d 0x6041698e871af5) (w 0x25545c382070306 0x32b428880d701ca 0x13342119061165a 0x32724aacc550142)) (q (w 0x6045c3c9f1206a 0x81c1698b5b0eb6 0x2e1e5c3875a8303 0x2f2c81889550ccd) (w 0x1eec3a6870310ee 0x1cac14b8c9d0f86 0x315477882cf0dbe 0x230c459812f0302))) (q (q (w 0x1d5c6608b868ccf 0x22cc46186670ea6 0x2af40774667825e 0x434084803d007e) (w 0x285a4aac0010006 0x25f412b8253008a 0x1bd44aa86f91302 0xb3c1038297034e)) (q (w 0x31546808ef105a6 0x514501834a834f 0x61c2be858111ae 0x205c36f81490e3a) (w 0x83410388f508ce 0x3bc416982cf0c76 0x25f43ad825704a6 0x230c37c87011302)))) (q (q (q (w 0x4bc62a88970c0a 0x1a419081868697 0x81c36f86eb0e3a 0xd4417e46f5841a) (w 0x18d40a28ae51e46 0x94c5d983c30da2 0x387c4f289891796 0xb4c3a987551302)) (q (w 0x315444b88b30dea 0xd2c8188109021a 0x199c45e88c3034e 0xbf60978295052e) (w 0x1bd64c0897d1da9 0x61c72d8a931795 0x1bac38e86d100d2 0xb4c10682070dbe))) (q (q (w 0x22cc17e86f50ea6 0xd2c818810d18aa 0x199c45e88c3034e 0x3eca034c12f052a) (w 0x13c422b854d085e 0x1dfc45c850b091e 0x2a440a486d1110e 0x1d2c40b86df0e52)) (q (w 0x2d6c12b820d040e 0x22cc47a829500d2 0x424068903118aa 0x22f446181a70696) (w 0xe02034c12f0cce 0x26242de83c31c36 0x40d45618e1f0dea 0xb3c31a87530eaa))))) (q (q (q (q (w 0x230c0d380691b7e 0x1a6264812f1166 0x231c0c3c48f19a1 0x68459d41a780d2) (w 0x124c2ad8851116e 0x1a44638ed71c92 0x6860d388b90846 0x1ca43688887106d)) (q (w 0x89412682cd0dbe 0x60c2bf863d044e 0x9364c489e5030a 0x12bc126863513b5) (w 0x1d3438181a11182 0x119c3d3879f0eba 0x514211812f1166 0x68646181a71172))) (q (q (w 0x1b1c2be8b6511ad 0x367a0d3c069118e 0x3b5c2f78e150a86 0xc6c0d388c101b6) (w 0x1a446386c710e6 0x432034c1a10caa 0x1a444b41a1963e 0x69e6b784bc80d3)) (q (w 0x1a603489bf1175 0x1a2126c8870e51 0x10cc0d340698d7a 0x19e42b38504834f) (w 0xcd44608069025e 0x1d41bc42fd827e 0x60c5ad430b8616 0xf941f68a13040e)))) (q (q (q (w 0x214415f870b18aa 0xbf427488b9195a 0x300433981a7097e 0xcd462888c1093e) (w 0x22cc4618873066e 0x196482588bd0692 0x64a0d3c069025e 0x10fc3cd88510eba)) (q (w 0x19342668a7905d2 0x371c23a88b90842 0x18141a4904b034e 0x22f432c812f0cf2) (w 0xf747b6419380d2 0x22e4266870b04fa 0xcdc39d80bd166e 0x1a445e8349025e))) (q (q (w 0x6741d4857a834f 0xbf61818a2706de 0xafc0d380090201 0xbf419b830310a2) (w 0xea418541a78326 0x277440b430b9846 0x1a445e84090697 0xde403b834a895f)) (q (w 0x142c42882bf095e 0x1cec21a81a708f2 0xc0c17e83370616 0x196403488bd0326) (w 0x1f0c31a8dee8327 0x69e2668c91131a 0x36d47d78f591f99 0xafc1a4812f085a))))))) (q (q (q (q (w 0x6145fb8c6a8617 0x230418d85590b36 0x1b446e1837702ca 0x1c8c3c080770e26) (w 0x143c40b80e501ae 0x9f45ec8cad0a2a 0xc2c45c84cd034e 0x22fc2dc88b31186)) (q (w 0x22f41ca812f0326 0xd2e42882bf00d2 0x161c14a85151425 0xb446538c170ece) (w 0x1fa42668989147a 0x28ec68b88b90fd6 0x230421a85590b36 0x230c19b83350e76))) (q (q (w 0x22f409785b91166 0x11e615f820d00d2 0x22e441984cd11cd 0x53c39d830b018a) (w 0x214423c8a2700de 0x16e432c8069117a 0xe540978193117e 0xeac1d2813f07ba)) (q (w 0xd2c2048817041a 0x1df414a8ffc818b 0x3c742c285e906da 0x1d744c48a3d0ece) (w 0x345c3fa87eb0fd2 0x230418d85590b36 0x31403a8dc306ea 0x10241d28817041a)))) (w 0x22cc46183950696 0x22fc2dc8069117a 0x62c12f0326 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,194069977014277),(23,116561655931021),(25,8449626715836416032917),(26,8191322759758337179700),(27,69218862224589580804358277),(37,9187519004480523280552),(42,9076798002144061571207),(52,136904298627124),(54,8523332621290379026567),(57,972890232943943813),(61,67),(62,578524555094182224912445523076310490021892),(64,45199187730642313031055823870435065860),(76,16040190086),(79,16979255381),(80,37782843009597785174949905),(81,139104395952316),(85,7637744768020833730696),(93,4650127341642997458499982912847999035603329030),(95,340319257460493890709275695937201821098118),(98,5050854846393564094520653538795572),(101,12081062043),(102,117661972979867),(103,7748447747163028619411),(109,8892371098751884140706),(118,15385147560759206117436),(129,1753239),(130,9335065929974743187604),(136,139103724535895),(138,99136086640987943144570948),(139,9224371956933029240979),(141,9445872500154771898583),(144,7674732831760427630725),(147,1441203012210237461),(149,85838345315539249942134796),(150,77380587638373577205080233),(151,136901278269492),(154,9187519006128850935945),(156,66498484090639526938230929),(159,121510062096436),(162,6235476935654773530676),(168,32040223829836485148057604),(169,9445746396616225054880),(170,2515281262251981731508037960089628),(171,139103724937379),(178,1315079681447600132),(179,1315106069726666756),(180,1315106070263537668),(187,810742502202318980),(188,1026915284316102788),(189,75263749797780331957649573),(190,37887338825617033654401516684835102886),(192,309519165886895822622431887407),(195,136905372737749),(200,95668787273862),(201,5050887033137185904192932400734260),(208,47834259308552),(211,4612172460519766794271),(215,77380587498728999716487330),(218,1040433780048076967),(220,4161241141),(221,102266259734690),(228,111225344837124888237309997),(229,126034501461787381667758092),(231,105016045478050),(234,1139547611433017560),(236,9445818447611515347106),(238,15790975927630359339028),(247,9261337508718981775522),(249,594274089346039146732810502280),(250,8818331890087829471368),(252,68725651447861),(253,9076838540037124849798),(255,72240992360238507778736264),(258,18611342099260499994968271632409772081),(260,14611532850166615474222),(269,77380587539282836839481501),(273,51177427936563469212387987540404125700),(279,102266662445202),(287,1387137825576951828),(294,262468980437398880948345544710),(295,32988704587807),(296,170431214927919),(300,463918595072999471),(307,20804247611),(308,1040457422434017446),(311,37389040616189916651943964324111057053),(312,1013428677844189318),(314,9076811512392852299977),(318,508960090381336593),(319,500916249433740747871159991840370332123180),(324,14905446626656480772125),(332,7221384604042931439805398319177732),(335,14020088508101261893661),(336,307041168527758110209454997532),(343,1139514621251829917),(345,623988277361513036796581281932),(346,4169428084752600719433),(358,14020966716627682312237),(360,37783101282031964128772113),(363,80273342496835),(366,32704756601788517444756623521200286780203114971140),(367,9187519006129790722216),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(375,1022637615804382263351463043145),(380,1892515),(381,170158797699037395658621244847537489543172),(382,8449581675991919018153),(383,54504919637412299927791182603600052273),(386,29319919527918515213860884),(393,954875284611965060),(394,1026932878649892996),(395,1026937276696404100),(396,1026937276964839556),(405,12027736546106405347334),(406,6653437518339196800118881595760708),(417,963883583378350214),(418,1035941177416278150),(419,1035945575865442438),(429,188022797328471),(432,29961965646353279914391515904291907012083186728964),(434,138000387637410),(435,1769950940997263366),(438,279808000370424893023302664236),(448,15053020595190753755202),(450,923326993851793540),(452,9335174030111373131952),(453,932334193106534532),(455,1135039612551176399),(456,986377388634980484),(457,119860593524899),(460,436899747228794911),(465,1139540463332327612),(475,138554371768461),(479,886464203882927368394676707396),(480,2150158271677700482952799449350159),(482,13577312604388730724423),(483,89168609702059237611552774),(484,633900866870211708324888870964),(487,13023964316573926596644),(492,1787969188669833225),(503,1585335794821341201),(511,8523368653386268418184),(525,462801633311901609893676656335716558143560),(527,80273342496881),(531,3800421139085892550676),(540,981902380739747986),(542,5192923328738667936553635034046664),(546,63140865368410444705342629295335899156),(560,5132066158019428527440253883588678),(565,8458398706495535807934371929292853),(566,9335174032860353568969),(567,175929444237329),(571,999917878962077846),(574,1013428127551529110),(587,124809201172684),(595,9335174020763913715912),(596,309518863544778468921860177928),(597,2629943),(602,77380550699847784177729740),(603,609134811717862121814629720211),(604,122608030015634),(605,1040455223679312073),(622,139103724904655),(644,92365487071319),(653,1040447525889581191),(654,1121495822816559236),(662,123160269340877),(674,29058449439),(686,34156213156237182746738736),(689,1153060608063275196),(690,7707850503865366739109016880250917),(692,107598382910851810972803117),(693,25669016446495730098585757697381482943895631839284),(695,391859901523525685),(700,1040455773166575782),(705,37783101291044111051563044),(707,13208377720715449483311),(708,468430991934406694),(709,123709488275606),(711,136905171460322),(716,130857387475110),(721,123151745458229),(722,16711950537),(727,571997517122917380810880467080),(728,267426484283635819374929559620),(729,37783101282034714921312329),(730,2292174755704676234238832587186222),(739,13429734148748914294828),(740,307042983687519092713074475052),(741,9335079439123485098071),(746,436899746288926737),(747,77380587593325485431103688),(750,4685803660875844981924644397580420),(752,1013428127954018461),(753,1135039063399170220),(754,8892344075504718618825),(757,309519165997544756919495245870),(758,13208332683068834390054),(768,2924897),(769,1013431426489106595),(779,11843318662559812943920),(780,8389115957),(789,77380144857966262831538351),(798,1878068121400131634),(802,999917878962077875),(805,1153060607123431581),(819,75262273607837291609833524),(827,9076816018189959184531),(837,9076816019291618295955),(849,1157556511042060466),(855,140753462083774),(856,9298185943824139460677),(869,1751936540138848260),(870,9076811514592278274198),(871,963856087936049173),(872,1787965337157812228),(873,153936526999569),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(877,1108009767845642418),(878,32988906012692),(879,1783483730447679532),(880,11843318661460032880688),(881,1031448573777313925),(882,1387155418031472676),(883,4026966045),(884,123151745196061),(886,3318029),(887,3350799),(888,3481873),(889,58488567378209363114513462012817031212),(890,227054990180414),(891,3350805),(894,3449113),(896,3514649),(897,3547417),(899,3350811),(900,3514653),(902,3383583),(903,3514655),(904,3547423),(906,107598382910852910686052425),(908,3350821),(910,3252519),(912,1769972931565568044),(914,1121515066551566388),(915,14499618272979467206722),(916,1819512527466643500),(917,1842030525603495980),(918,1711436586065633325),(919,33853833920188962826453008),(921,2271773491464582780496249394085892),(922,1117016417478754461),(924,1391681011582730300),(925,968354193227153521),(928,14906410432165137170495),(929,434205),(931,3449143),(934,3547447),(935,3221479432),(936,80273342496875),(942,3547457),(943,3252549),(944,4612172460519632535612),(945,56826647007790112698964401252653916166),(946,277331515718200808123054522372),(947,1711436585126076507),(949,508960090381426708),(950,3763487111394867273767),(951,3318109),(955,4612194980716322824209),(956,3481929),(957,13245230663270069223432),(958,14942340130748496445506),(959,188022797295635),(960,14610298737421724516418),(961,37783101282034715055530057),(962,92368775725188),(963,1026900988382969956),(964,900800198816596040),(965,954843394345042004),(966,139104932782281),(969,959366236768223379),(970,77380550699847784177467564),(972,468418346611146760),(974,136904231526496),(976,3449175),(978,623994323798635252136325742724),(981,4026966047),(982,1134987379439861884),(984,21476212796),(985,131951194325124),(986,963850593599782998),(991,436899746759016496),(992,1035908187637710950),(995,126034501659974905484714052),(996,3449189),(997,3481957),(1000,309521886228302928163606331430),(1002,3481959),(1003,138552693194805),(1005,29058736145),(1006,277331515939669825596911108140),(1009,59485224696296771090072243376925253698),(1010,1008886589873487968),(1011,77380587498748243787415740),(1015,3481969),(1016,860284847150874779),(1019,227056332455986),(1020,657604719426961424),(1021,136905372655817),(1022,139102583947432),(1023,7707882691215480942744929978785852),(1024,76472860084835697019748486),(1026,436900846740570182),(1027,138548934582325),(1029,1121514519011033236),(1032,8892362091552025682056),(1033,136354073264332),(1036,1842034377115516977),(1037,20804157471),(1046,77380144799410671918325920),(1047,139104932782293),(1051,12545047024752906108933),(1066,80273342496798),(1074,10367565622565296332870),(1078,106394917944551470556520542),(1080,8276094662233603991440655213150239),(1082,9335133491666540486862),(1083,127243353552982407905656876),(1084,9445818464106740195533),(1086,954875284611965093),(1090,114860497212371975625351241),(1091,1824004582758588422),(1092,508960090515644436),(1093,123710025072775),(1094,1966243),(1095,1139543211977056432),(1097,8301940153461960220805),(1101,140754468700333),(1109,527425932573040667241065750621),(1114,77380587633869427754893516),(1122,309521886043794948981476966473),(1125,138555177050236),(1127,9187491975735597891741),(1129,940942028867029693286547226677),(1131,8486403092793753395252),(1133,1153054011597578416),(1134,1085493418036633764),(1135,1153060609338359994),(1137,17614238568165740544017971682778382365),(1138,8892362086054467592393),(1140,1153058410315030729),(1141,76473819441644812828483746),(1142,138546787295285),(1144,136349240836228),(1145,1139543212245295261),(1146,98966516506685),(1152,1153054011731583152),(1161,981901280825409620),(1169,981902380337037398),(1176,1008926177124515936),(1182,1035941177416278159),(1187,12544240880419607224340),(1192,421967749342159459622588177011004198264836),(1196,881501563393400308432514744324),(1200,21475328031),(1201,74357239914028594649227399),(1202,3813571725788089097428966604677465285943738412),(1203,2892057),(1204,188022797295701),(1205,114860497212369227316109380),(1206,3416421),(1207,34156213174254881670037540),(1208,51682885550100),(1209,51682885550088),(1210,436896997308620808),(1211,1139537711398051893),(1212,169330495422517),(1213,972895731106570438),(1214,3383639),(1215,77380587615855029379383470),(1216,3383607),(1217,2547993),(1218,4161183764),(1219,51682885410845),(1220,3416445),(1221,4612194978516762697788),(1223,6247229765882061438279230744051718),(1224,500937021014793877947694687402670017781769),(1225,140753462083795),(1226,13422362687),(1227,77380440041880440476958792),(1228,9187289249972436508724),(1229,136354543165644),(1230,98966516703367),(1231,188022797295667),(1232,138546787311701),(1233,42540427933789595742189732397735125202),(1234,20804255797),(1235,132506655138011),(1236,999917878962176150),(1237,7969952819276588228756),(1238,6936791021115222950025),(1239,391859901523443743),(1240,7969952822025367224453),(1241,7969952822025367494789),(1242,3121521),(1243,1387177408264028189),(1244,169330361147421),(1245,139104932954332),(1246,121501739630612),(1248,1153060609405583580),(1249,977380080823631924),(1250,31435281412784490321313800),(1251,508963937397014545),(1252,262472003637517751443241058334),(1253,139104932823228),(1254,9445872502354264948909),(1255,139104933036248),(1256,1013429776953188485),(1257,1008925072109125728),(1258,3121461),(1259,860291444757594268),(1260,135254628802723),(1263,16711442534),(1264,138554573168781),(1265,126034354072506568654004260),(1266,3416405),(1267,139104932995288),(1268,228704928890960),(1269,7140200496266596183360915615793181),(1270,4161060872),(1271,1013428677844287623),(1272,3514721),(1273,508960090381320209),(1274,279256165802983460),(1275,8523368657784919367830),(1276,3121493),(1277,1013427028241260745),(1278,62127306424337),(1279,9187519004479382159494),(1280,1139532216055480488),(1282,2941257),(1283,8117540287063462060180),(1284,77380587593326032367927453),(1285,21476401329),(1286,114859316620751259287593005),(1287,9445872508951536042172),(1288,20871364656),(1289,262470492037476332793191841836),(1290,1139543212245631172),(1292,7933005284632488460420),(1293,626473528386311963368935227592),(1294,1153060609606656188),(1295,609133602681357510002217107588),(1296,9445872513898734067869),(1297,92368641335345),(1298,468418346611163144),(1299,972890232944377992),(1300,3416373),(1301,9445872508949925167261),(1302,8449599696438547423365),(1303,92369446412309),(1304,2924885),(1305,8265145769249046364316),(1306,7969952819276588228755),(1307,3579082728199984545812),(1308,3514709),(1309,9187469457737461080260),(1310,3383655),(1311,9335052421375286984858),(1312,77380587521269540660576461),(1313,309517654655852345189689081929),(1314,1531270607113969684),(1315,139103322153148),(1316,9445872513899069612189),(1317,77380550699847784177729733),(1318,15385039467770274086965),(1319,14020088513050473963612),(1320,37783433354932895502188564),(1321,6490680590218210865775342847918111),(1322,27716370470),(1323,9076811514592278274183),(1324,4612235510911798231069),(1325,102770058275970783923052564),(1326,3121509),(1327,1391681012522254396),(1328,27649359932),(1329,563003283762044957),(1330,14020088513050473570349),(1331,1031448573777617060),(1332,1445724206037172275),(1333,76473413554725100480798930),(1334,3449161),(1335,4462662491399397460933783316930568),(1336,31435650392705809278091272),(1337,1153060609338491102),(1338,188022595969055),(1339,609139345632452554493869236386),(1340,9298240002969432588484),(1341,1139514621721690274),(1342,4612235510914550038588),(1343,4612235510914415722556),(1344,76171182104325592368906373),(1345,169328817643556),(1346,262473514794756239832910438404),(1347,7708197100478707265419444872511524),(1348,1139536614974398628),(1349,170428463489062),(1350,12544348975607361216585),(1351,1032479775865302696978226421780),(1352,3514711),(1353,2810167),(1354,188572754493532),(1355,3579091739247999860806),(1356,7708197100478707265419444872773700),(1357,9335160511064878801074),(1358,1932097572630503441),(1359,1585329197751713865),(1360,9335178527112722612397),(1361,23689936956),(1362,436900847075967036),(1363,1153054011731607725),(1364,169333179981877),(1365,140754200355032),(1366,279256165802983444),(1367,68723637919764),(1368,436899747228860447),(1369,1441214010481057852),(1370,1031448573240713380),(1371,1585329197751697481),(1372,15369609379),(1373,140754200223957),(1374,391859901523542054),(1375,47834460635165),(1376,423386198426689567),(1377,563017030878871612),(1378,563017030878797872),(1379,423386199231971366),(1380,4161060884),(1381,1121515618522431560),(1382,1711436586065731629),(1383,3514697),(1384,12544240884268099321929),(1385,98966516178965),(1386,114860497212360430753120276),(1387,563000536660877332),(1388,68725986992181),(1389,1139529467276009619),(1390,1085494518890438832),(1391,9076816018191838306482),(1392,8412616116498780954676),(1393,4026925076),(1395,1531305793096949828),(1396,851279847053607069),(1397,1585388572453380169),(1398,20804427814),(1399,3547445),(1400,1711498158918287452),(1401,31435650392705809278074888),(1402,1711436584052219964),(1403,3023201),(1404,34156139369260889183748144),(1405,13023869734385554604100),(1406,31435650392705809278091332),(1407,37783101282034714451451974),(1408,34155881083315910609543238),(1409,8523413694331284504783),(1410,141303955292272),(1411,15385147558008749203476),(1412,1564845),(1413,34155733486841473700233236),(1414,2531609),(1415,188024743452742),(1416,92368641007625),(1417,13134590746619634556996),(1418,436899746758688776),(1419,1139536614974136484),(1420,15237506058024617959494),(1421,1153054009718333616),(1422,12544222866021097775177),(1424,47834259308564),(1425,47834460635156),(1426,391858252256002086),(1427,13134644792563942072388),(1428,1607841697659240521),(1429,175929444253743),(1430,50583239802900),(1431,12544240881519320178708),(1432,3800443658184346378260),(1433,4990042282019735149658621567631494),(1434,34088887156744),(1435,972895731307806868),(1436,4161142804),(1437,20804059167),(1438,23018651679),(1439,56629748187143),(1440,136903560437846),(1441,175930249445405),(1442,1153060609338491070),(1443,609138741169542762024836415623),(1444,1121515617717125204),(1445,122414069741461539915972614),(1446,1589824000480419869),(1447,6641390869821013008436),(1448,130870389414862113992843270),(1449,2891796),(1450,33249297426088229769650238),(1451,972888029558087749),(1452,1031445275377049801),(1453,4161142822),(1454,1540401502701559815),(1455,4026925064),(1456,136903426220116),(1457,1878069772278399068),(1458,1153058410315129033),(1459,153935184723973),(1460,9224480046622016987283),(1461,175936893616188),(1462,1121523316177813670),(1463,8523409190731657134287),(1464,9076811514592278274246),(1465,9076770979995400183955),(1466,1153060609338237118),(1467,267426484283635815526437519368),(1468,9298240002969432629444),(1469,1013428127752855750),(1470,9445872513900143747260),(1471,77379554463064067738771616),(1472,6678514081137148731528),(1473,1108012517093875847),(1474,940872212773717115899065573449),(1475,6510963001938073101909690094698502),(1476,77379554476576516559077533),(1477,14020088513050473963580),(1478,881445952805698026144964837385),(1479,8855401035659521876039),(1480,9445818459157528420528),(1481,1121528813870104673),(1482,229260254863442),(1483,9445818464106471563440),(1484,1067447680156934276),(1485,4685803661178187157829537433280644),(1486,1013428677844189334),(1487,13208337187768912715823),(1488,8523368653936024158343),(1489,34088887427092),(1490,32988905857044),(1491,8892344072204908544136),(1492,1121527164602982598),(1493,8449626694393858932872),(1494,72846304040972138493051015),(1495,77380329338910101019656354),(1496,1396256638483808379),(1497,93694850352376715713495044),(1498,14610330271413866733612),(1499,12544240884268099248157),(1500,563003285574426655),(1501,50583239688212),(1502,414377899525832712),(1503,1085494519158989007),(1504,68010268698602296885616785),(1505,1153060609338359998),(1506,123314603042287727034376258),(1507,1585320401323122719),(1508,1022615852926659422878484324422),(1509,20804255763),(1510,1531277205727518788),(1511,77380587588827933520355534),(1512,1585320401255964703),(1513,18791178259),(1514,1117015317564473548),(1515,12618969118932506058814),(1516,50583239639060),(1517,436896997979709460),(1518,136904701681871),(1519,972895731106570441),(1520,9335025395928628043977),(1521,9335169512216416821429),(1522,8117540287063797440645),(1523,1823994134915096582),(1524,1121518367436087446),(1525,1085494519158907081),(1526,911201249501394458749705191504),(1527,1585329197751640141),(1528,1950110319858933786),(1529,1585335794821406800),(1530,208924121587772),(1532,4624934147632914851794182187778205),(1533,1711466822836895851),(1534,8117535783463566090397),(1535,1711436584052031547),(1536,9076798003793396162710),(1537,1711436585126060123),(1538,76473450452711899523522708),(1539,1040453574143418569),(1540,9076798001594171465878),(1541,139104395911375),(1542,1139543211775811774),(1543,20804149295),(1544,14020966716625669029933),(1545,14020088501504192159789),(1546,69521204585161854402232454),(1547,208915598639163),(1548,108202698242201286787850313),(1549,108211847831768195333365839),(1550,1085494518890496176),(1551,13134568226422474448964),(1552,20605184100368234123130393486312914948),(1554,1288081173763186719),(1555,1071983720276877513),(1556,1085494518957662409),(1557,8449599695888791535749),(1558,423386199433379893),(1559,15385147558008749203492),(1560,940942028867007175288410374204),(1561,108312969494662),(1562,881451090740431394915691765796),(1563,175930249535519),(1564,1288056434617212954),(1565,12101532540045925842961),(1566,1026940575633997924),(1567,423386197755600916),(1568,1026937276494618756),(1569,8117535783463230546077),(1570,175925014814737),(1571,13134563722822712729673),(1572,8449559153044570308740),(1573,623989487689483388551901184148),(1574,1139545961830031567),(1575,1022615851893002243052833128511),(1576,8043748802220925706402),(1577,2271899778577775274351287710793772),(1578,8389115963),(1579,136349911851069),(1580,9150670546281929711751),(1581,9076798001594171441302),(1582,4161241108),(1583,309519165554831903600538984484),(1584,1932095921349451790),(1585,3547144),(1586,51682885574663),(1587,12101532542244949114885),(1588,309519165813126866775161995317),(1590,53332488618004),(1591,8449626720235536687237),(1592,68916741670855888258367620),(1593,8412688192242479177875),(1594,9076883578782177681577),(1595,9076798002144061571218),(1596,11363649242107861958661),(1597,564566552341255224669725327508),(1598,1121528813870366817),(1599,2941239),(1600,1121517267924459668),(1601,136905372655829),(1602,2550390792),(1603,139104932954300),(1604,1032518466509423057179855462468),(1605,111225787599528250737033264),(1606,126035128867289459990233148),(1607,53332018708509),(1608,1585335794821480533),(1609,1585335794821480477),(1610,436900846270316552),(1611,77380144799411771899355281),(1612,6937351639313526013236104986640403),(1613,15385071003414905503812),(1614,1010265462141191375150966825026),(1615,1585335794821341257),(1616,176477925204030),(1617,14905446626106523648044),(1618,7859209291242790887558),(1620,968391031363379333),(1621,65289927305009754555990068),(1622,68727060791341),(1623,8523368653936024232071),(1624,68916741666347340694356100),(1625,237501021913168),(1626,594278926672802243065335120008),(1627,15436906723),(1628,972891882211819653),(1629,68916741666351189388239046),(1630,972894630655205523),(1631,51682885484592),(1633,609136020754375712235035672776),(1634,139104932700348),(1635,69823657410009289765077124),(1636,4624924243810295344893577338617988),(1637,136352931848208),(1638,66498484090639526938181777),(1639,139104395894989),(1640,16712081624),(1641,135805055565988),(1642,252565763055637102945328340998),(1643,9445872511699845349538),(1644,18791079943),(1645,1531292598487629853),(1646,9298240002968425955524),(1647,5071218964876397398796687138766994),(1648,2031679),(1649,107599010100150317097787465),(1650,175930249445421),(1651,1067478469435760772),(1652,1878069770868924493),(1653,157236471259150),(1654,51509735027119074660946957828498800644),(1655,60450460408816211336028227),(1656,175930249420817),(1657,1585320400517718047),(1658,120411020517574),(1659,1441220607818833937),(1660,1531279404817883141),(1661,1711436586065690677),(1662,7859218307238809895077),(1663,1585320401457192977),(1664,21542658055),(1665,11438089338217015337010),(1666,9335065929974743072916),(1667,9445872513900143747292),(1668,8449626716386238996613),(1669,111225344864161881848938569),(1670,6936836653536546731024375380779012),(1671,1134999471584419869),(1672,436900847076171858),(1673,4612122919274464043068),(1674,51682885672980),(1676,436899747228958751),(1677,4169450606599229636625),(1678,76166901937215307227258953),(1679,4990042280206309504225034221305990),(1680,13208377720165357969481),(1681,32988905897992),(1682,4612122919274464075836),(1683,1085493419445756077),(1684,1121527164602957921),(1685,1585320400987488287),(1686,129757876101284),(1687,129757876101316),(1688,9076770979996407218326),(1689,1121515618656649288),(1690,959366237707739270),(1691,1121527164602982497),(1692,1391681011582730293),(1693,8892371100950370828488),(1694,10810269458237556883522),(1695,1711436585125765173),(1696,2535563671855448907461402672087084),(1697,8265136760400524206236),(1698,9187518998432739565764),(1699,8892344072204908527752),(1700,139104932839614),(1701,8449599696438547857609),(1702,8449622216635707965641),(1703,567041827846181653771925487748),(1704,9445818463006959935664),(1705,1585403414786572375),(1706,12544240884268099248148),(1707,13134590746619634556964),(1708,436900847076204631),(1709,68725987041367),(1710,1711543788650594349),(1711,1531276106215890964),(1712,9224480049372071608498),(1713,169328817643540),(1714,2531348),(1715,990910679573217413),(1716,623994323798590216689807859860),(1717,139104396026076),(1718,53332018757661),(1720,3547156),(1721,126035018141776923609833493),(1722,9335065929974743187652),(1723,139104060448988),(1724,18790916125),(1726,21475229727),(1727,77380144799411771899830473),(1728,8117540287063193264261),(1729,8892344075504718160017),(1730,9076883578784056991945),(1731,127008761307337),(1732,1153058959735447774),(1733,1071983720075550921),(1734,1085493419445952708),(1735,169330495365149),(1736,8523368657784918950023),(1737,175930249560117),(1738,9445804941212290506950),(1739,8449581680390569533588),(1740,8523368657784315347080),(1741,9335178530960543547549),(1742,479138343962291101425352960164701283926060),(1744,50583239688245),(1745,9335034403677772824780),(1746,77379554463065167384281233),(1747,9076770979996205965462),(1748,810733704968315012),(1749,16980582616),(1750,36875853429412795251048468),(1751,1153040266292764879),(1752,1544801748974714930),(1753,9335174021313602404500),(1754,972894631594926228),(1755,14906410425567597281333),(1756,18791178293),(1757,1040450275608510671),(1758,77380587588825184137191572),(1759,4161241138),(1760,1751958533391613983),(1761,9187518998432538239112),(1762,8449622214436684669076),(1763,1121518367436087494),(1764,16711950552),(1765,1080994217999245484),(1766,53332153065545),(1767,1121518367436087431),(1768,15053034108739421585474),(1769,51679126953991),(1770,51680402202650),(1771,1153058410315047113),(1772,136905372737751),(1773,1139543212245663908),(1774,9076770979996205637767),(1775,77380587629366377950445736),(1776,140754200232147),(1777,18791079953),(1778,77380476935390587122335950),(1779,77380476948901386004447438),(1780,1139528917520589001),(1781,8892303534860459868296),(1782,986407079945396372),(1784,5192918373956085552022920585994445),(1785,8855419053362740609158),(1786,68010268680581851062206621),(1787,75566055071188231870718099),(1788,9445746396616225120464),(1789,990910679572783251),(1790,9445872495206566863053),(1791,8449581680389965119635),(1792,127008962543780),(1793,139104194666711),(1794,15680241429891399680048),(1795,623997044287571266022216900756),(1796,9224493560170953719986),(1797,1071983719337238694),(1798,140754200232151),(1799,1117003218305491076),(1800,1135039063399170237),(1801,9076798003793396162695),(1802,132506654916774),(1803,1153058410315129045),(1804,8707894651362471149736),(1805,1711436584253612092),(1806,1013429776953188487),(1807,227055460081726),(1808,77380587633858430155210914),(1809,12483715221),(1810,15385147558008279416877),(1811,507587455961990950708201242668),(1812,1139534415615606868),(1813,563017030140936221),(1814,107598235323386772274618404),(1815,1076479072627450006),(1816,1139536614974202029),(1817,1031442526463664276),(1818,123314344747336099095494722),(1819,18791604244),(1820,1585320401322975249),(1821,609138741169542762574323712134),(1822,74357461319992925010313350),(1823,8449599694789079015572),(1824,13577884560991651110985),(1825,136905372639433),(1826,8744729581171271827592),(1827,9076838540037124849815),(1828,136905372786914),(1829,972888025867018309),(1830,1040457422299799716),(1831,8486484173537817460935),(1832,1153060607526084765),(1833,1153060606586691772),(1834,76473450461726246140805320),(1835,810742502202318983),(1836,188022327394323),(1837,1540287703248609299),(1838,37783101282034714921214012),(1839,67298455096062616455718899196929032196),(1840,1139547059999383758),(1841,77380587593326032837787810),(1842,7932910668354020941876),(1843,37783101282034714921213988),(1844,262472306053458110236139733022),(1845,1540287703248683081),(1846,594280438199043157025853948038),(1847,107598567378292548068548676),(1848,13134590742770001485897),(1849,120410953269398),(1850,20804059155),(1851,127006881996966),(1852,761166618121920597),(1853,77380144799411770892746909),(1854,13577312602188096593959),(1855,1711436586065559597),(1856,999917878961578119),(1857,1139534415213011077),(1858,75264118773201901591314632),(1861,1022438075987951764),(1862,193520556818509),(1863,1139547611433148632),(1864,1139547611097399511),(1865,7969952817077363474565),(1866,30830043577577798159613956),(1867,2515281262251981731506388558430236),(1868,262463237744553761983627837444),(1869,1747451633954234372),(1870,382840057213919282),(1871,1932112966128934992),(1872,21763099804354644795244548),(1873,1319590975911280644),(1874,139104932970718),(1875,995412629462950021),(1876,609138741169542762574323712133),(1877,756658069886918738),(1878,2150158270771006118231380328521732),(1879,175929444253713),(1880,9445872508951535943856),(1881,66801121450496542247518344),(1882,65289853518034010883276933),(1883,116558701961237),(1884,1040457422433755271),(1885,103915929854108),(1886,1040455773166313607),(1887,119687567288493311217205314),(1888,20871348255),(1889,4026941471),(1890,262470492295739760873408970758),(1891,1139547610023633084),(1892,1108016365720846471),(1893,16711950551),(1894,74357461319992925010313353),(1895,99136086636478846428848196),(1896,1153058959534121150),(1897,815249400095998013),(1899,136905372786904),(1900,262470492037476332793527484460),(1901,1315079681447600149),(1902,53174799183416265153256422488200593412),(1903,1139532216055480348),(1904,75264524615086170844102863),(1905,1842030525804879918),(1906,2535563670948496279326199804018734),(1907,1711436585126027349),(1908,1035941177416278183),(1909,262474421489161483201370275844),(1910,77682376308355324911845512),(1911,1441214007326769197),(1912,1441220607819104301),(1913,1040457422299537541),(1914,1585320400853246025),(1915,1139534415614607388),(1916,12618969216239284682759),(1917,32040297616812779986280454),(1918,21476401212),(1919,5704687647),(1920,13208422760010325221414),(1921,227055661408287),(1922,21475229743),(1923,193528878342224),(1924,139103322169534),(1925,1012738319093439253098075930628),(1926,563003285574426677),(1927,8080646798916378140820),(1928,9076811516241478590662),(1929,990910679572979859),(1930,170444033146899),(1931,1010191111911895880212456988738),(1932,1139543212245655772),(1933,77380587593330983257678030),(1934,208915598770235),(1935,75264155684703896891342982),(1936,132506655170758),(1937,119688268305299409180672066),(1938,32038969464750270773895174),(1939,132506655170726),(1940,1783483730783207455),(1941,1711436585126035507),(1942,69218862422775455957721223),(1943,1139537714419056815),(1944,1139547610023633044),(1945,222108462866476),(1946,68623545455525960599561125613449682988),(1947,1135026966690889852),(1948,1035947774888738918),(1949,175926021578769),(1950,3800484193329906098249),(1951,8449599694788474675347),(1952,1085493419445690537),(1953,1085493417432424617),(1954,119860593524904),(1955,1153060607727411379),(1956,1711436585126035509),(1957,1139547611097391305),(1958,1441185969645920293),(1959,1819512527668027438),(1960,92369446740029),(1961,8302007721202883371144),(1962,34088887427101),(1963,1540278906820042759),(1965,13134550211474074664996),(1966,77380587633854580723564701),(1967,1441321209106374676),(1968,175929444237357),(1969,65894242622850078675615876),(1970,1135030266232430748),(1971,107599010140684363212816420),(1972,1031444175731146949),(1973,170438530072626),(1975,51682885230612),(1976,2150158270771006118244577152696351),(1977,1076480171736342663),(1978,1139547060267884750),(1979,981897982155915292),(1980,1080990367829262441),(1981,77380587633858429484122274),(1982,9335160510515190096034),(1983,1117024113858846924),(1984,539070414997285363182006972952370163187792),(1985,1396277519539650566),(1986,20805779509),(1987,1842018981268070406),(1988,129661205255272507137081364),(1989,2535563671855448907461399987404804),(1990,136349911523349),(1991,136345952182359),(1992,123151745253429),(1993,1139537714687090857),(1994,9076883578784056729766),(1995,13577312604388730871825),(1996,75264155657681749908463764),(1997,12618969118932506058783),(1998,1071983710746165256),(1999,1139531116745236676),(2000,4026966036),(2001,136352864796681),(2002,93997893635188841955999764),(2003,20805779506),(2004,8707894651365021622478),(2005,9445872513899338244253),(2006,16643694645),(2008,900773258164101192),(2010,51679127052307),(2011,68726725001276),(2012,139104865665236),(2013,10134634629),(2014,9335174029560946065580),(2015,34156213174255431157792848),(2016,47834460618781),(2017,77380587539285585618550941),(2018,17614238573113873849913672600012554271),(2019,508963389251969103),(2020,563003285440184340),(2021,1013431426018943123),(2023,75263823593770421912248452),(2024,1085494517682479270),(2025,1117024664284897353),(2026,1031448572972146821),(2027,127007486165158),(2028,8523413677835724071074),(2029,1040457421494231173),(2030,1071983718800367782),(2031,981897982156275784),(2032,270245117116448776),(2033,9445818463003201380433),(2034,5071211535724672348083226269925556),(2035,77380329334410901586665678),(2036,9445818463005819134127),(2037,9445872508951536099516),(2038,76473745654667421163258044),(2039,76473745654668521815842913),(2040,1585329197751574557),(2041,1585320400316342301),(2042,97024709496045067284742204),(2043,53332488675359),(2044,7969925795479465033863),(2045,1376319),(2046,1819630178902294588),(2048,1010191112170163810792387452994),(2049,9187478468785342161058),(2050,1788082988593463314),(2051,792366254119457978483499835398),(2052,29961965646353113902888719171839629873414008258626),(2053,68010268698602297355378833),(2054,1842008535035191302),(2055,1585320400450560031),(2056,9335160519311417376930),(2057,65894242622850079749456006),(2058,125908377215139),(2059,972891882211803271),(2060,1085487370991116421),(2061,1540287703718486023),(2062,15237506058024617959431),(2063,13429734148748914237484),(2064,633901773859710816426825261256),(2065,37783101282034713646039069),(2066,954816453692547156),(2067,9076870067985174610088),(2068,8080646798915438805127),(2069,1062975420436652196),(2070,8389042205),(2071,127008761372879),(2072,2293765),(2073,57181517570055),(2075,37782510923156916317446172),(2076,139104060407996),(2077,132506655170695),(2078,544758907139085351666620579974),(2079,1010196854899879905402200621122),(2080,65289410579971019784634500),(2081,500914421643819640010504582637496452988972),(2082,463918595274350621),(2083,135255433986211),(2084,153935184896008),(2085,1004420928095289396),(2086,1013431426018992285),(2087,1783521666820161580),(2088,102769504914180970155360265),(2089,309517049787042102961596702726),(2090,1117016417478811854),(2091,1121527164602958022),(2092,1842126184927273026),(2093,1108012516289085603),(2094,99135754595081671299113028),(2095,15839568035),(2097,139104396026044),(2098,270245118056062996),(2099,1531274456545263635),(2100,107599010140682713744048164),(2101,1031448572972007557),(2102,6936846558568128991572802887286790),(2103,846781818058660489626999316519),(2104,170437725462600),(2105,7969930299079226892455),(2106,3407892),(2107,454910296508039221),(2108,77379554490087315441574048),(2109,9445746397715736666272),(2110,16711950549),(2111,1130534913613070498),(2112,68916926151808524284928198),(2113,8302007727800288780421),(2114,1031448024424554697),(2115,16912449599),(2116,121502545141791),(2117,609136323133382044985303826566),(2118,9335020892328060952733),(2119,7969930302377962832007),(2120,21475328059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314421981011955 0x1c00480c510e6 0x307c74f87cc8617 0x16e403488bd0b36) (w 0x412c23a434b825e 0x12be32c864d08f3 0x34a42fd8cf50019 0x22e41a588c1095e)) (q (w 0xddc174830907ba 0x22f403a830b06ea 0x3140c988bf00d2 0x1cec21a84788617) (w 0x196419a84af1d7a 0x32403781008697 0x371c23b84751962 0x31c36d40c98cb2))) (q (q (w 0x314439d84331802 0x32dc82580c9066e 0x64c062830b0696 0x316392865910e6) (w 0xe3476b834519e9 0x205c54e875a8193 0x22f4101821705a6 0x1d04595419380d2)) (q (w 0x1841ec86d70412 0x2624084810d01ae 0x1f0c3dc875d0e06 0x3994097430b956e) (w 0x31c21a5c069117a 0xc2a23cc42d1f9e 0x230c257cab70042 0x22f445b834b1166)))) (q (q (q (w 0x31401a88b900d2 0x3a6201ac725025e 0x40c466c81eb0172 0x33ac0a18ef10212) (w 0x214415f8b3b186e 0x1c0c3888cd1118e 0x14d43e1875d0e9a 0x22cc46180350a16)) (q (w 0x31445b834b025e 0xd644b8069117a 0x1934624802b14cd 0x117409f8378818b) (w 0x42408680d100b6 0x1cac1058ce48287 0x1d6c3e18c9d03d7 0xaf40a187010e06))) (q (q (w 0x334446386670572 0x22ec09788b31186 0xba403488bd006a 0x13245a788b88993) (w 0x22ec03488bd025e 0xbcc18544c9806a 0xb2457c430b899a 0x2624086868706aa)) (q (w 0x2adc3e187b90e06 0xa54571450587e2 0x117450980d10416 0x22e428284bf09a2) (w 0xae415e85eb0616 0x356c66888c70cce 0x4bc45988c31b9a 0xd445d8069117a))))) (q (q (q (q (w 0xc2e26488b705d2 0x1bb43be829500f9 0x2d444c487410d0e 0x1f0c3dc87bd0eba) (w 0xae42f583f1156e 0x1848188de3057a 0x3264002407d821a 0x1f426884d5099a)) (q (w 0x424086903100c2 0x230c3d086fd0e8e 0x4bc6ad8dcd1166 0x1df203ec069117a) (w 0x1eec3a08ab709a2 0x3b3c03e44c98eae 0x37346ad84c914da 0x22cc46183f10cce))) (q (q (w 0x22ec03488bd025e 0x150e463830b006a 0x1e8474a8aed1a19 0x41bc73a45678e8e) (w 0x16e458985670856 0x2d740a18307117e 0xaf408690311172 0x4bc45986671332)) (q (w 0xd445d8069117a 0x150c45b88c70616 0x1f243a386fd0f42 0xae415e81ea8287) (w 0x1d5c3dd8c9d0cce 0x22cc46188c70286 0x22f401a88bb025e 0x408a01accd100d2)))) (q (q (q (w 0x13543df4143852e 0x2f7469d41eb852e 0x33406586528617 0x135472c8004819b) (w 0x434282834d00c2 0x1bf403e81092062 0xaf426485eb0f42 0x199c6e68d5b0572)) (q (w 0x22f409788b31186 0x3924463807d80d2 0x10ec45d857d116e 0x132601a8069092a) (w 0xe02282c7b91de9 0x12bc4634543a0b2 0x12141a588b91c92 0x4bc45988c30992))) (q (q (w 0x1a445e88b7006a 0xd2c2d988b88993 0x22f401a812f090a 0x51403e456780d2) (w 0x168444b85671176 0x22fc2be88b71186 0x21b203ec4c90ab6 0x32fc70f82030f6e)) (q (w 0x17bc5c9850b056e 0x22f445d86bb18fa 0x225a2bfc8c700d2 0xf2415b89010326) (w 0x22f435d85ef1726 0x15fc323834b00d2 0x22dc264807d118e 0xf26674850480fb)))))) (q (q (q (q (q (w 0x30ec5f98fe3102d 0x23143bc87b90b6e 0x2a34212879713ca 0x4bc03488bd0cd2) (w 0x2bf2264c0350cc6 0x225a282c3df063e 0x28da264c59d0992 0xc947c38bbd069e)) (q (w 0xd3c2b59058869f 0xf2428284c90702 0x159c45c88c715c2 0x22cc46184850696) (w 0x4bc03488bd006a 0x230445b88bf0b3a 0x2adc3f1434f80fa 0x1de451e87bd0793))) (q (q (w 0x10ac59444c98ee6 0xd7463383d912b2 0x22cc46187810992 0x22f42ce85050ab2) (w 0x17042d844c980d2 0x10a454b456787d2 0x1c64264456b8a1a 0x230c28285670702)) (q (w 0x15ac2ce85591166 0x132603488bd025e 0x25f43ea87b70791 0xfc425443c98f46) (w 0xf2472d83d914e2 0x13241768dcd0f02 0x4bc45988c30ad6 0xf262ce8069117a)))) (q (q (q (w 0xf6463285311449 0x1d045d944c98db2 0x1c0c3ea81090fc6 0x1e9c3d1875d0e9a) (w 0x167426480031cb6 0xe043c0877d09aa 0x130c45988c309a2 0x4bc03488bd0792)) (q (w 0x16e451e87e28993 0x319c17a8b770ee6 0x156445984c900ca 0xf2426884c30b3a) (w 0x373403488bd025e 0x22ec24a88d70876 0x1a445e8035069e 0x1f446088b7117e))) (q (q (w 0xd3e26a903685eb 0x4bc45983c99562 0x235c4288069117a 0x412c35644c980fa) (w 0x2c243178647074a 0x159e2e88f411e86 0x4fc1d5814f0565 0x4bc33c8b91081e)) (q (w 0x39fc43b413f80d2 0x26241698c0f1762 0x1ee43dd875d0e9a 0x6144f6414f8f86) (w 0xf7c3c086d107b2 0x53c5f98ef517a2 0x2b4c2b3813f2096 0x2f6406880e501ae))))) (q (q (q (q (w 0x1aec42882bf0326 0x22cc46184af118e 0x230403488bd116e 0x121445c834b00fa) (w 0x4bc01a84c91176 0x3b9a03ec89705ea 0x4be3f083810b8e 0x106a03ec65500f9)) (q (w 0x25f44f287b717de 0x22f209fc5110f3e 0xd244e180691332 0xd403e848b1176) (w 0xb4c1ec8f28806b 0x14ea034c10d17a6 0x1644359407d89aa 0x40143c0414f88fe))) (q (q (w 0xace1ef85388327 0x2f4477a900f0a85 0xd2e1038a5285eb 0xeae23490311dd5) (w 0x2e62207c2bd0da9 0x40473941db83b6 0x59682881648837 0x9ba264c38d1fcd)) (q (w 0x99c36f426f890e 0x23222a1cbcb07b2 0xf5449e4035806a 0x15fe1c98c508acf) (w 0x16122b3c3d50ace 0x13cc49145858786 0x149c491459189c6 0x15c1ba45b18a42)))) (q (q (q (w 0x295c4b180128ccf 0x1b6e2ad8d268dab 0x1bae32d86730d59 0x314a385c6c51481) (w 0x2ada38cca13040e 0x14ac5ea47239546 0x24a44d089188e4b 0x1d1e29484c88e83)) (q (w 0x1eca3d0c4cd0881 0x26c23dfc0f901e6 0x372445147e381f2 0x14a408b8a188fd3) (w 0xe7c3b247f58ce6 0x19742948c00873f 0x205e2768a068ecb 0x35fa419c33306dd))) (q (q (w 0x123440b48518a3e 0x21b669f8a12902f 0x178a439c4eb1e89 0x156c7008575061a) (w 0x391c6c8489782ee 0x395468348b38682 0x377a45bcf9311d6 0x5d470c48b99caa)) (q (w 0x29e42f183130aea 0x6a40c783430706 0x156c81385950b26 0x185e30b82d49177) (w 0x34ba33bc677002d 0x31bc54083110766 0x3544c743118ab6 0xf3c29a48bd8476))))))) (q (q (q (q (q (q (w 0x257456c8914879f 0x10661e68418917f 0x228a460c48b1b31 0xc3c00648c38912) (w 0x231e35e88a2861f 0x232608886c31235 0x11a246bc8cb126d 0x62c73b48e7952a)) (q (w 0x24f64fc8b8491d7 0x25562dc85a11485 0x11d24b1c2911cb9 0x255418d850b0842) (w 0x1e0e2668aff0f06 0xba43dc85571935 0x1a9422a85390b1e 0x2aac801842d0a16))) (q (q (w 0x36046fd841e931b 0x26c620685549333 0x28e43e5880d1861 0xa5439549bf8f2e) (w 0x18ec3198a509387 0x26fc4a349db8522 0x26fe2dc85a105e2 0x16e426d893d176d)) (q (w 0x20ec04f883c927b 0x27e67c38f1693bb 0x25a43198e2b0009 0x1c0c68890310212) (w 0x1edc4be877f0f86 0x37343c04a038a6a 0x3272503c0d507b2 0x16dc6434a178db2)))) (q (q (q (w 0x50e0a188309483 0x2a1a2d9c4cd0b65 0x290e2dc896d1312 0x274a4fbc64d13ed) (w 0x324e9c8fb0916 0x3b42528c4f509ca 0x2a0672485ef0c8e 0x2a1e2cc81971201)) (q (w 0x2a5627584ff1225 0x446483811111f1 0x201254bc97510d5 0x3a9c6b34a9d87ba) (w 0x17c419d85989547 0x27c78689a08677 0x1c0477c906c9563 0x135c263898112fa))) (q (q (w 0x25e40fc87370e7e 0x2684148842301ce 0x276c4df4ad3813e 0x26fe07385b90522) (w 0xd24edc18b1f29 0xe9c1b74ae184b6 0x1040404ae58602 0x3a542e086ed007a)) (q (w 0x26dc7a481631946 0x30bc71286f104aa 0x1d644c08a291312 0xb5415e87530eaa) (w 0xa4410f807b0372 0x8ac07a824a8103 0x117407e825c8b83 0x2be61488fa095db))))) (q (q (q (q (w 0x369a1adc50d06b5 0x262454c4afd8202 0x115254cc5b912da 0xd8257fc42d090a) (w 0x26044be87791932 0x1e6437c86ff05da 0x1ec6e68d5b021a 0x2c7e01f906c86c3)) (q (w 0x1c7c08489831f05 0x87c03d877d140e 0x3caa594c0611b9a 0x2c243ca4b2b8b7a) (w 0x1cac64e8edc8f2b 0x8e45fa82d5037e 0x262438089f10ea6 0x1d143a589811452))) (q (q (w 0x2d3e14880e301aa 0x1cac67d8dd10d05 0x26244be8bf5161e 0x1bec37c81bf0a22) (w 0x4346918b5f12e6 0x95474a803d008a 0x6e415e82b9169e 0x35410f807b0522)) (q (w 0x39c44834b4f81c6 0x5440cf807708ce 0x20a43be896d12fa 0x6fc10185110a1a) (w 0x3ff437d86f902be 0x348c5af897308de 0xf40228d01021a 0x35403d817f1d2a)))) (q (q (q (w 0xaf45a7895701c6 0x3c1a0a8c1b90572 0x10a42488999178a 0xfc0308b25120e) (w 0x6fc36b872b0072 0x8e408682d51ffa 0x28a438089f10ea6 0x9543a2874b1302)) (q (w 0x35410f807b02a2 0x37c425895701c6 0x25dc2be8b4f0e82 0xae415e845f0462) (w 0xadc5c9895d0372 0x25dc2be8b4f0372 0x28444d241518462 0x20a61188977210e))) (q (q (w 0x34ac53a83bb02a9 0x21ac7fb85131582 0x26943a58a9113e2 0x1ec0a888290592) (w 0x15f45a7895701ce 0x546118897701be 0x3c0c118897710d5 0x358a0aac1090df2)) (q (w 0x28a40aa82c98522 0x5460a881090df6 0x327439582bd0301 0x1d6c608415580f6) (w 0xa5437d87011312 0x27c415c81548777 0x1ec3ad8d01170e 0x284615c8c549053)))))) (q (q (q (q (q (w 0xb3c5e585431d41 0x20a403d81810142 0x1c0c0868b5d2062 0x1edc4be87c30e9a) (w 0x3cca0c0ca1102aa 0x2d740c082bd1cbe 0x1c0c4be810d2062 0x5543e187b70e9a)) (q (w 0x1c8a0aaca1100f6 0x34aa0c0c4d5052e 0x2b822a1cf030f6e 0x3dcc1bb482982a2) (w 0x2d461ba8599169f 0x21b25aec2bf10b1 0x23ac157486d94ca 0x36ac66b869b08e2))) (q (q (w 0x23ae32b86b50cda 0x14a454d82791a91 0x19c41168e0884f3 0x6ec0fa85948ce3) (w 0x247dd41f5836a 0x16e41788c8c94cb 0x13bc21e855496ef 0x2d1c1c385dc887b)) (q (w 0x2e162178f0e8bbb 0x16e464685651485 0x2ad470045659312 0x2ad65c18ba09487) (w 0x12a2a1c3f10a85 0x26ea4fbc48b13ee 0xbc444f4b8789fe 0x1ad466b4b91913a)))) (q (q (q (w 0x2e8627e883c9733 0x2fca5dec40906f1 0x1f0c21f84671c96 0x1be438189e512fa) (w 0x2f5621184cd0df6 0x1edc21f8b5717e5 0x34343cf897d13ca 0x35c5ea810d00b6)) (q (w 0x13342118b2d01ca 0x96c44f83490afa 0x1d0412d88a1006a 0xb8a5abc0351b56) (w 0x32e2528ca511f96 0x2d5c46349d193a2 0x231e01a8aab04b6 0x2f7c67a8dc31e89))) (q (q (w 0x1f0c381810d00b6 0x36ac458889f1922 0x12c32684750a16 0x12e32b833504b6) (w 0x12c5abcecb1145 0x12e01a825b118e 0x10141fd8e1d2025 0x235c54b8928918f)) (q (w 0x288c7fa82d4952f 0x24944ba88669447 0xa0454b8a231266 0xde402d802b0496) (w 0x3427c8073074e 0x27fc736831b0662 0x194425f825b05ca 0x10c4216842f0c9a))))) (q (q (q (q (w 0x1ce446844b089a 0x113619c8b8306e9 0x1ca511c00d1ec5 0x1934225844d0d76) (w 0x3292039c6571556 0xb8a54bc45905f2 0x40c3c94bd585f2 0xc045ea80170966)) (q (w 0xcc419a8339152e 0x5a259c0731366 0x228460384ad17be 0x1e4e65e830104b6) (w 0x22b254bcf511161 0x40a5fbc8a91ffa 0x6a467e4c1188be 0x166409881910b82))) (q (q (w 0x5c35a85fb1896 0x1e4c60880cf1bda 0x3c65e80f50602 0x12cc0398aab04b6) (w 0x4c67fb884e819f 0x6a601a825b097e 0x12b42cc8b4f1181 0x27dc6038ddd0092)) (q (w 0x26cc12d88a10f0a 0x12cc03981a90cae 0xd40258dc9019e 0x372401a825b1146) (w 0x1240298b5080e7 0x6a61848aec819f 0x19342178f730b25 0x343a259c45708ba)))) (q (q (q (w 0x1c0c3e1853b0d6a 0x3ec41887938212 0x96c1ee84b301a2 0x22b24fbc6571556) (w 0x20c43c983f71dae 0x34407d825b102a 0x2aac4fb8caf1f32 0xb9c4ff47938f3a)) (q (w 0x96c0d48f130f26 0x1e4c19c8bd48f27 0x37240398f130352 0x12e01a825b0096) (w 0xd0c1e98d291145 0x14745f2864d085a 0x7ea039cf1304b6 0x96c32b8be50c9a))) (q (q (w 0xb9c0fd41a980e6 0x96c32b80730352 0x50c45640739e26 0x50e458889d114a) (w 0x55445841a99146 0x55645488a1115a 0x172c55586bb0285 0x2820a1c25b1142)) (q (w 0x28446e68d5b1db2 0x22a444e88b1102a 0x7340de80af00f6 0x2ba4050c24b02f2) (w 0x2e0c1ca818f009e 0x193418a83b10b2e 0x31c422e84b30ca2 0x22842e5814301f6)))))))) (q (q (q (q (q (q (q (w 0x1c008825b0f3a 0x1662027c65700e6 0x371c6ee81798d4a 0x1cc32b804f085a) (w 0x90c351404f9556 0x63e2ad8aab08ae 0x73622e82491c01 0x19440e6830d168d)) (q (w 0x13c2ad8ba9031e 0x732027c0730cae 0x17f457441cd9ed2 0x195c2ca81430142) (w 0x15c02680510022 0xec41d283950c9a 0x1c328844f0026 0x73445188a10b96))) (q (q (w 0x1cc1a0833f085e 0x228a028c25b009e 0x117407d80a18286 0x96c21781cd00a2) (w 0x1cc0278341067e 0xd0412d80a080a3 0x115c07d8073009e 0x63c2ca40a180a2)) (q (w 0x15c02880a10ab6 0x372432b8073009e 0x1461a08598809f 0x13e01a804b009d) (w 0x2cc05681d10111 0x22637a86f880e7 0x37ca050c6bd1555 0x10b46dd40ad8026)))) (q (q (q (w 0x139c27c88a1015a 0x28463981a90b96 0x9046b0414384b6 0x1a4469785750896) (w 0x63e2ad86570d12 0x22b44188ffb0301 0x63c451889d1162 0x96c05081431556)) (q (w 0xd4025804f1dae 0x29e45ee8f688287 0x4c445141818ab6 0x2b42258dbb1142) (w 0x96c0c084bf18e6 0x13f427484fb1dae 0x3aac45141318142 0x2cdc22c88a10842))) (q (q (w 0x28407d825b0262 0xd40278143097e 0x1e0c456404f8096 0x227444f88a51162) (w 0x2b600b80ac8143 0x402a098c1491361 0xf141ac4143881a 0x6063f5877507c2)) (q (w 0x1e920c7c42512a9 0x6a62ad88bb1d52 0x228c0e6c4cd095d 0x22b43fe88b11b92) (w 0x1ec454889d113e 0xd412d804f0096 0x90e12d889c83a3 0x380218ace4708ed))))) (q (q (q (q (w 0x1d946638175061e 0x8ac080417597ba 0x5d41a084730d46 0x195c2c786a5062a) (w 0x156c555825b111a 0x22b42d088a482eb 0x195c05087e8861f 0x12c02781d102ea)) (q (w 0x3b5c6d5803504b6 0x13e2ad8e488097 0x3822050c55b1485 0x2840b9824120fe) (w 0x416c0d483870872 0x156c12d8e3b001e 0x91434f41758cae 0x6a654485d909e6))) (q (q (w 0x1a6c2ff866f1b45 0x1a3466f41af835e 0x90412281af09c6 0x6a41898e011a5e) (w 0x3c00381751c62 0x195c82d855b1c76 0x1ff445d417584b6 0x195c12d866302ea)) (q (w 0x13c0258495006a 0x6a657088a282eb 0x5d60ba804b0926 0xd40ba84890f39) (w 0x230c02541758096 0xd20d7c03504b6 0x74602584930486 0x139425a85f11e89)))) (q (q (q (w 0x52420b85511cf6 0x7643f881388483 0x2a0460e8aa7096a 0x524120853d0bde) (w 0x4e63638679082e 0x2cbc2338f5713f1 0x2794674897d151a 0x108c03d86fb0df2)) (q (w 0x90e06b8f8a8483 0x108c597905315a1 0xc3a122c323063a 0x95c12d817f1c2a) (w 0x18e439689591e66 0x1c5c38f8f830c6a 0xd42be80e5110e 0x1d34191831b05e2))) (q (q (w 0x20343cb87cb0f36 0x42403d82451472 0x592122c1d10482 0x3d9c5bb89c5038a) (w 0xbc44b6807b0b42 0x1e7c4f28b2f01ca 0x22b20b2c42308ce 0x20520e2c03504b6)) (q (w 0x416c12d88310272 0x378c1228165038a 0x124c01a86570482 0x7441788fc10096) (w 0x3440af8ed28273 0x2cbc2b68bf5043a 0x27944b689890c7a 0x16b42d382f10846)))))) (q (q (q (q (q (w 0xf7468541658b56 0x1af46c18551129e 0x25a4412850b0292 0x1bec3cf87eb1bc6) (w 0x211446284bf02ca 0x4e42d385ad0b52 0xd40e882f11f82 0xd45a084230cf2)) (q (w 0x235c04f8b408273 0x229209cc0350272 0x5d40d4813915c2 0xadc5404139835e) (w 0xd409c8b6082cb 0x17ec2958a728273 0x1bec66c900682eb 0x1e720d4c07b0eaa))) (q (q (w 0x12c01a8139091e 0x6be81b884e8273 0x192c08f807b1162 0x12c22f8495006a) (w 0x198c1a481390a5e 0x198c32541c58096 0x71657081c483a3 0x3d120e6c07b0399)) (q (w 0x5d41568e51198a 0x227c0e688b10d6a 0x228445488ad090a 0x4e402580350cae) (w 0x4e45c981c50483 0x63402841c595c2 0x902028cd2905ce 0x14bc025849508be)))) (q (q (q (w 0x90657083490272 0x213c2a1903712b9 0x90424281d11142 0x47c09c804b00f6) (w 0x1dfa0e8c03515c2 0x2ecc002874b1522 0x1be4032843b0212 0x387c7ce8c65092a)) (q (w 0x9061a4807b08be 0x5fc480820316b5 0x14a42958e151e8a 0x12c12088a108e2) (w 0x71415b811f0a5e 0x142c2f786bb15c2 0x7160e8813918fa 0x3e720e8c0131445))) (q (q (w 0x27ac45642418bde 0x1c043ad88a900f6 0x592122c7030f86 0x43412282410d76) (w 0x15f44c08f1507b2 0x714418813900f6 0x34c1ec42418e3a 0x90437c8109021a)) (q (w 0x20c4454807b0f02 0x13146ac4241838a 0x280466b42458a1a 0x229454b8bdd0d6a) (w 0xd4463e895917ee 0x267c233850b069a 0x1c4c7c186390c76 0x1843658b4b078e))))) (q (q (q (q (w 0x424086903101a6 0x1d34381896d12fa 0x1f0c3dc87b70eba 0x373412282411fe6) (w 0x195c2be886f1062 0x12c24a81c500f6 0x22841a481390a5e 0x22945c88d6c8483)) (q (w 0x7144188349009e 0x904242889f0272 0xba44c8404f8096 0x43c6aa8447114a) (w 0x1ef438189e50fde 0xfc455b87c30f72 0x4e4267804f115a 0x227c0e2883101c2))) (q (q (w 0x13e0258241090a 0x13a0e2c2f11775 0x168449e404f95c2 0x2b2c570889e8483) (w 0xc3e025804f15c2 0x12c18acd331141 0x122c492431d809e 0x96c18e433f9206)) (q (w 0xd0e1878035013e 0xd363a0848b120d 0x20a42858c7d1159 0xd3426684231a22) (w 0x13c187843b0686 0x96c18e81390096 0x32b40aa430f806a 0x19e4302857d099a)))) (q (q (q (w 0x227c22f8139061e 0x96c027804b1596 0x121447c4155806a 0x1d7477e43438922) (w 0x554570831c86a3 0x9942fe81ba82ab 0x23dc2458908870f 0x27c18e43b18686)) (q (w 0x13c0aa843b069a 0xf1601a825b0096 0xec409c88291691 0x215c025804f078a) (w 0xf141d881391fee 0x241a1e2c04b009e 0x14b21a6c34d0922 0x34dc18e88b508be))) (q (q (w 0x96c66b8f7b0bfa 0x12fc1a686b50cda 0x18144468155078a 0x4e4297804f061e) (w 0x12e32b80350096 0x33144ee84eb0159 0xadc74e8281051e 0x87c32b8d4919ae)) (q (w 0x1ad42be89df0096 0x4e625680ac809f 0x19b435a8cc50d36 0x133c5a6853482ab) (w 0x142c0aa82af13ba 0x12c2fe85fb009e 0x3ef2027c57d13be 0xadc74e82811612))))))) (q (q (q (q (q (q (w 0x195c0278d37168a 0x181435a804b043e 0x26541408e9c809f 0x5d4025821f02aa) (w 0x3f7a187c6570d6a 0xa3c662883909d6 0x335c15b8e9d0502 0x122c0ba830f1a92)) (q (w 0x87c32b8605009e 0x8c44bb83b10686 0x1ad42be89df0096 0x14a45438fde809f) (w 0x1ad42458c0b08e2 0xda463a430f8bde 0x19b40518e2103b2 0xadc1878111137a))) (q (q (w 0xcfc5c98c7d04ba 0x39c33c8657009e 0x12c11889770762 0x13e35a857d13be) (w 0x19e408884931235 0x446025823112ee 0x13c088848913a5 0x3d52027c6790afa)) (q (w 0x7b42ae4111851e 0x276c50441d983c2 0x277423585a1124a 0xa044dc84bf0ac6) (w 0xbc45268947088e 0x123c48487fd01ce 0x13c32b88c91236 0x8c44bb891d1102)))) (q (q (q (w 0x7b64f28a290096 0x8c44bb87431079 0xf440be430f8096 0x7c40fb8e1504ba) (w 0x17f42968b45116a 0x13f47ae8cd71136 0xd2432b848f061e 0x8c44bb8881009e)) (q (w 0x5f633686b50096 0x39c29781ed20e9 0xd240be8909092a 0x12c1188977009e) (w 0x335c2ec85b082fb 0x125436188811376 0x25dc0be804f0692 0x7b632b804b0462))) (q (q (w 0x12540f684dd0b21 0xd24025823112ee 0x395c0c841ed809e 0xf4c2ff8b6d032a) (w 0x380449185db0323 0x114427384f91a5e 0x7b4247891b1a6e 0x5f4025823112ee)) (q (w 0x12c118819083e3 0x1c779908a8323 0x9cc5a341f78ab6 0x26ec66b81550bb2) (w 0x156c4e686570376 0x10bc3378d60861f 0x3ea42ec8922863b 0xc3c0d9822f063a))))) (q (q (q (q (w 0x5dc0ca8f1f001e 0x195c4e6819103ee 0x12c11889771102 0x13c1a486630ab6) (w 0x123c48d8fef1a6e 0x8c44bb81ed02fa 0x22820c8c1f10096 0x6ec33882e1031a)) (q (w 0x22041e985ff16da 0x25dc247891b1a6e 0x2c5c371804b0462 0x64470084490ab6) (w 0x22820fbc1ed02fa 0xc3e025823112ee 0x7d2139c27302a9 0xc3c13981b51d9a))) (q (q (w 0x248c18e80cb147e 0x380458b844903ee 0x3fbc0f881910142 0x156c0f6848f1236) (w 0x25dc32b888102fa 0x13c1a4804b0462 0x13ac27f80ac82fb 0x156c7c98fd88323)) (q (w 0x8c412e41b582ae 0x6d40f8c04b03db 0x1b0445b88b8836b 0x5f4242804f0692) (w 0x168c48541f582ae 0x176413c80ac83ef 0x12c11886571c32 0x9e2139c1ad0ab6)))) (q (q (q (w 0x5f40da855b0cae 0xb8421a867084f3 0x17640508d2f02e2 0x9cc75c8279015a) (w 0x7d40ab817d036a 0x2c3463c415797ba 0x168a0dac06516ce 0x7d6025817d0912)) (q (w 0x9ce02790770095 0xa0434d84bf1775 0x39c35a866d04e6 0x9ce02782f10096) (w 0x1a6c1408d6512f1 0x236a13cc0e70cda 0x208c49f88a5042e 0x1c044f886d3156e))) (q (q (w 0xa0434a89790e7e 0x2f62187c4bf01ce 0x30f42948d49056e 0x9e425f830f198a) (w 0x12c07381f504e6 0x1ad40ba8157009e 0x20ea027c65702fa 0x5d40abca950e86)) (q (w 0x121402786570d6a 0x227a0bac04b02fa 0x5d43a1883b11d6 0x5f424289df009e) (w 0x6d2027c04b0afa 0x13c6d5417581c6 0x5f61418aac809f 0x6d627384f90159)))))) (q (q (q (q (q (w 0x18841e68cf50159 0x309c17e813506ee 0x7d6555833505be 0x368448581511211) (w 0x10dc06684bd097e 0x29e405682e9060e 0x361c0fa804f0cae 0x156c2c786a50d42)) (q (w 0x2aac12e81350b5e 0x336446804b0462 0x3341818e451a5d 0x12c118825d026a) (w 0x2aac7768d2e819b 0x12c118825d026a 0xd8c3108ba883eb 0x8b6116867684e7))) (q (q (w 0x2f5400a827994ee 0x7d41398ab506ee 0x97409a8fdb1e82 0x2aac0668beb1b0a) (w 0x12c11886570ab6 0x217447a87aa819b 0x13c025823111ae 0x216c47a824e826b)) (q (w 0x2e1409a81511252 0x5fc3518cf50182 0x8c482b859703f6 0x195c027804b043e) (w 0x7d621b800f1556 0x23d42dc8739136d 0x249448e883d03f7 0x20fa127c2311252)))) (q (q (q (w 0x235c499892b03f6 0x2e1425f824f1052 0x1a9406580c1097a 0x9742c786a10d46) (w 0x13c025821f0462 0x3cc5c241fb886e 0x7d419a81fa84e7 0x2aac06683191dae)) (q (w 0x1a2a0fac0170012 0x195c51d84591c46 0x24bc56941fb886e 0x242216fc90b1236) (w 0x1d040a882fd95b2 0x2302187c04f0096 0xb7a18ec5790332 0x97418e830f861e))) (q (q (w 0xd2402582310afa 0x8b40fa81fb063b 0xc3a0fac657002e 0x33d20fdc04b0afa) (w 0x341a481fb066a 0x974066831d0632 0x4d2187c04b0462 0x188418ec24f1052)) (q (w 0x163c027804b043e 0x10bc51d87e3097e 0x1d4006830906f2 0x33419a833917aa) (w 0x8c412e81f51556 0x410219fc30f0096 0x165c0c681991d26 0x974187833f208e))))) (q (q (q (q (w 0x195c025823103ea 0xd240fd41f59b0e 0x7a401e8efa83f7 0x1d3438189a50216) (w 0x2c9414d828b0f4e 0x39c211856f08ce 0x87c48d892f1216 0xbf617e891a807b)) (q (w 0xc3e02787410096 0xb7c19fc82904b9 0xc3c02582310afa 0x33d4498430f8692) (w 0xd8e67a89128687 0xba43818e3706e9 0xc1629983050f86 0xc142668cf51e6d))) (q (q (w 0xf2c1a1836301ce 0x11d465d850b07ba 0x12c32b830f066a 0x7d432680cd009e) (w 0xddc0cc825c860b 0x8c41eb83cb0b32 0x195c19a84750096 0xd0c67a84968687)) (q (w 0xc721a1c64d066a 0x12c10f84bf09d2 0x41a4492431d809e 0x41a44994363923a) (w 0x1f2c1b188291256 0x115c068823d0e7a 0x29c0cf815f063a 0x1bc1bb8059196a)))) (q (q (q (w 0x87c76b825d031a 0x3341a185570c9a 0xc1481482e90672 0x7d40258231092e) (w 0x16e469c89b680b3 0x20a44958933107e 0x40c02c40a7849e 0x29a02cc1f50686)) (q (w 0x29e027804b043e 0x29c0a884d51079 0xb841398103826a 0x97418e84551ace) (w 0x16402582311dae 0xd0c326815d092e 0x16606681f5060a 0x247440f829105a1))) (q (q (w 0x20209ac04b02a2 0x24bc4958821041a 0xf2c35982b7026a 0x16640cc837707fe) (w 0x2dc25f825d0bf6 0x8c42be838b1332 0x195c0ae86470096 0x16419880cd0686)) (q (w 0x7d432683050fc6 0x9740c68fd68103 0xcc402582310102 0xff4839408180b2) (w 0x249209ac3311fa2 0x97409a89331052 0x7d41a1804b0462 0x40c12e405980b2))))))))) (q (q (q (q (q (q (q (q (w 0x20430280cd0686 0x12c11881f500b2 0x24a40a8825c80b3 0x7d41a1805911ae) (w 0x166027804b0462 0xcd4040c1511251 0x235c0258a3b15ca 0x40e02c8301009e)) (q (w 0x12c081842d0101 0x11d2040c04f11ae 0x15e42cc864d0d4a 0x1d0419a8dc30332) (w 0x16432b8aab0102 0x6646e14081809e 0x20412e41038af2 0x3512040c04b0462))) (q (q (w 0x4d61808aff074e 0x10c46da80c10d45 0x66403a859717aa 0xc042268d291556) (w 0x195c02c810303f6 0x8342dc86168183 0x54440f89250522 0xde41ee84070812)) (q (w 0x40c0fd83010182 0x1640258d290bce 0x3b5c05340c18102 0x29e51d84bf09f6) (w 0x1640668301026a 0x6640bc41358102 0x57619a8dc308ea 0x195c3268135061e)))) (q (q (q (w 0x247209acaab00b2 0x4d408180c102a2 0x30602c80cd0096 0x284a09ac0771779) (w 0xf9c5148989141a 0x2b1430b87550cd2 0x24cc2dc820d08de 0xa44497807b1dae)) (q (w 0x179c2c741518096 0x36fc50882bd02a2 0xc0414881351042 0x12c10f857d05be) (w 0x20402c83950692 0x40c06080cd1256 0x57402c40c180b2 0x30432b8aab0c9a))) (q (q (w 0xc3c18080a68207 0x334060864d0206 0x1660f8808100b2 0x108c2d685ab1b59) (w 0x20610f80e715a6 0x25e439b89811a05 0x162053c21f0ade 0x101405640599b92)) (q (w 0x1da41b38aae8183 0x11941e1876d0656 0xd3403d857d08ce 0x12c1a4804f00b2) (w 0x5841458efa819b 0x1c6c1b3823d1ac6 0x2bbc4d28f8303d2 0x15f406687a70e9a))))) (q (q (q (q (w 0x1641a6821f00f6 0x40e0258349009e 0x3c3409ac829113d 0x1244249857d007a) (w 0x13c02c834d0916 0x1e7a01ec04b0692 0x1140668103172a 0x3360258231007a)) (q (w 0x122c248849305f9 0xd240278059069a 0x135c58f41038096 0x11046af8b950216) (w 0x5464f2823101ce 0x54409ac1351215 0x1d143a587011522 0xf40668255158e))) (q (q (w 0x12c10f857d0206 0x1641a684910926 0x4d201ec349009e 0x124c01e81030846) (w 0x4d201ec0590922 0x33602c84910926 0x24ac2ad8291014d 0x124c32b80cd1e1a)) (q (w 0xd240278059069a 0x12c17e803d0096 0xd3424584910926 0xf61a4804f00b2) (w 0x373c5f480c70e75 0x34dc55586a30d4a 0x1214027855b0622 0x12a02cc605085a)))) (q (q (q (w 0x2e6c7d440a78e86 0x2efc75c87ad0c3a 0x22542ad8ef31a6e 0x8c412e8aab009e) (w 0x142066c4850096 0x121401e8c7101e6 0x2bf45514051885a 0x121432b8009000e)) (q (w 0x1a945554103885a 0x225423c88b100a2 0x40c242804f007a 0x33402c895c80a3) (w 0x23b2028c04f00a2 0x13c48c804b009e 0x146027884b00a2 0x12a02ccb5317e5))) (q (q (w 0x5a066c05115b2 0x4d65cd8dfb09f6 0x4d609a85ef0f65 0x546446861d20bd) (w 0x3ddc7d483b315fd 0x4d400c8b9b1ed2 0x3bcc55d8b0302a2 0x3ae42ad8485085a)) (q (w 0x207404c80ae82a3 0x185c0e9820d02bb 0x245420c85e307e2 0x16dc47b85e70a5e) (w 0x15d4017802d1c92 0x13c0b88e010142 0x34dc2ad804b0522 0x173c13c402f807a)))))) (q (q (q (q (q (w 0x5e62ad8bbf1e82 0x80c106819d02b9 0xfc430b80a10752 0x5e448a87a513c2) (w 0x156c02786570b6e 0x23dc43f8d370bce 0x57675c878b007a 0x15d40af8b5d13e9)) (q (w 0x3ae40a8802f02ba 0x12c14880cd043e 0x97469b855b00a2 0xbe053804b0462) (w 0x57608680d507b1 0x2604025821f1ed5 0x2d740258d930ea6 0x121476b886682f3))) (q (q (w 0x258c25f898c8333 0x121402585a10b72 0x26541f8857d13be 0xf415f819910be) (w 0x324423419980a2 0x1a1c4208c4b0b72 0x31c425f80070206 0x1d5406889891902)) (q (w 0x10b40cc8d93155a 0xa440178179090a 0xf4027821f019a 0x12c05380510a5e) (w 0x39c37d86d2805f 0x11c40bf8e1480a3 0x191c0b28d891516 0x1d1476b8e490d76)))) (q (q (q (w 0x23ec4df8a4d1266 0x12c148892b007a 0x2172064c04f11ae 0x40c63880d120ca) (w 0x3244858485085a 0x87c765883f0522 0x12c02788d7007a 0x54445981348193)) (q (w 0x195c242842d0206 0x1d545b540cd8ab6 0x33448589791452 0x3242ad8bdd0b1e) (w 0x12c148883f1106 0xbc765804f11ae 0xafc30c402f814e 0x12c064c85b014f))) (q (q (w 0xbe017804f1252 0x33634089d51ac5 0x289437c804514a9 0x1ca2022c061021a) (w 0x34fc309861b03ce 0x28a44c487ef141a 0x40e2dc87450e92 0x87c0ba8b2906c1)) (q (w 0x20a445441359ab6 0x2a643dc4151805e 0x168426882ed156e 0x15f40a8813482f3) (w 0xfc42d0802f0096 0xa44025413582f2 0x95466c8e9482a3 0x203c06a874d0e06))))) (q (q (q (q (w 0x6940a88bf5019a 0x87c03d857d0b5a 0x32320bcc04b009e 0x3e0c3a2810306a6) (w 0x1841b386d70e36 0x16e403d810d0212 0x66610f81750b42 0xbb431986691e69)) (q (w 0x26246468a0d1716 0x1ec37d86f91452 0x6620d2c5a10b72 0x6660d2810901aa) (w 0x260412a81e91df5 0x3544c281090df2 0x21b20d2c21f0006 0x1145878e7107c2))) (q (q (w 0x300c74a83231eae 0x269412a829903d2 0x25b44c4898112fa 0x16e403d86fb0df2) (w 0x11610f81750b42 0x1d14081896d1719 0xd9c36b871b1f06 0x4340848061046e)) (q (w 0xa6c14581a5008a 0x5d409a81790332 0x87c03d857d0b42 0x1162dc804b005e) (w 0x39c084898320e1 0xf4025907d11ee 0x4d6414802e8207 0x114081803d11f6)))) (q (q (q (w 0x11601e8045113a 0x8bc5b683d30bb9 0x13c0038897035a 0x38ec007804b0462) (w 0x156c017845f007a 0x20a447d41758cae 0xbc01e889d0206 0x2adc2688a068207)) (q (w 0x1c044f8810d0212 0x5d40bf82550e96 0x2294454889f1a6e 0x1ec6ad8f0d026a) (w 0x114302804b043e 0x1c8209ac02f0206 0x28a46b183870536 0x1c6c1b381090df6))) (q (q (w 0xe45c18f831756 0x5fc0f48f1f0b2a 0x195c2be89a504aa 0xf4025821f00f6) (w 0x5d62ad802f08be 0x57c05085e30ae9 0x5444c78a83037a 0x434084806101aa)) (q (w 0x1d143a58a290e02 0x13c10f807b02ea 0x7c40818605111a 0x2862ad804b008a) (w 0x5e40a880e30199 0x54602585a70b5a 0x3e84073907d1219 0x28449582910096))))))) (q (q (q (q (q (q (w 0x114025813502a2 0x1eac42c40458206 0x2b2081c2910143 0x4c42a781530a42) (w 0xbc41488b0826b 0x13c022815191ae 0x5460278150808b 0xbc0258231067d)) (q (w 0x13c0cb879482eb 0x17bc01e845f0616 0x2a44234831b1c2a 0x2a0415b89a50e96) (w 0x191c6c4850b0096 0x97401786bb1c92 0x2aa2027c04b0462 0x24540738f890e7e))) (q (q (w 0x253c49986bd1c2e 0x1ec32b8175009e 0x12c0a88045005e 0x20a40738996809f) (w 0xa440b2825d1746 0x54402789030d76 0x8c401e802f008a 0x39e2017c6570096)) (q (w 0x1fdc04082550b02 0x25e42b787371302 0x27c4d0821f0522 0x206c42d403d8846) (w 0x122401e88f8808b 0x96c01a8e1711ee 0x16946e486bd0caa 0x15642cd8c68807b)))) (q (q (q (w 0x13e2788dfa8097 0x231a040c2811b7d 0x42146a683790862 0x38748474151860e) (w 0xbc4304165815a 0x5e61748b1282eb 0x2dc20cbc2b9081d 0x13d409841998cb2)) (q (w 0x12246d28b891e8a 0x139c05f84568263 0x1a7c45841a58cde 0xa0425f85b70cfa) (w 0x25b452684470e2a 0x6b6073859d13ca 0x22640f3c2f5109d 0x7c63dc86fb1152))) (q (q (w 0xbc32a85210991 0x7ee6a588b483eb 0x932127c8ab0069 0x2cc2126c183030a) (w 0x17a4112824d1a82 0x60c7788b5504a6 0x119c3d3874d0b12 0x3fec12dc3210846)) (q (w 0x229c7bc889d113e 0x22bc0178493091e 0x22b445488990ea6 0x181c80e88a684e7) (w 0x22bc33f802f0c16 0x25f458784690a62 0x9e637d86f91312 0x229c168c02f115d))))) (q (q (q (q (w 0x3442176d03305bf 0x108c2668467027e 0xc454829701de 0x262458786808007) (w 0xb543a9875512fa 0x3bc148800281df 0x1bdc1f882790212 0x22a444c8d5b178a)) (q (w 0x184416888a70b36 0xe01f88ad0c16 0x43413c832905bd 0x181400082ed0006) (w 0xe24988ae8003 0x36d475a8b730f09 0x124759403f885a 0x34c4180803f08aa))) (q (q (w 0x120c5ef865d1e8a 0xfe2418cf5085a 0x2f62077c5e10069 0x2d9444e413f899a) (w 0x3b2c45388a117ae 0x22bc01786550d7a 0x42437c898112fa 0x34415f813f1146)) (q (w 0x3ec54b8960827f 0x424380875b04ba 0x4fc44f80d10cf2 0x97607d8034827f) (w 0x9e633c8a970522 0x3b82098c1490261 0x44c0a042ed8a46 0x2cc342808b098e)))) (q (q (q (w 0xa5416582030386 0x16c1ec824d0e0a 0x4245e98635044a 0x26bc15f81a11676) (w 0x1c44381874d0eba 0x279466d89890f4e 0x108c19084670f3e 0x20c420b8149109e)) (q (w 0x27946f18cdb102a 0x119c3d3879f0e06 0x229c19088a91132 0x228444f8423005e) (w 0x3d14205870a8117 0x1aaa0d0c5251816 0x227a182c5f70c56 0x1aec706430b95b2))) (q (q (w 0x33e469e8958861f 0xc464f2896d151a 0xc4437d87b903cd 0x2e442ce85590a0a) (w 0xbc45388a91132 0x1fec185889d099a 0x2cea0f3c395113e 0x8246ae806903c2)) (q (w 0x1f0c1ec875d0e9a 0x213c17a8bd3021a 0x262426688a91132 0x3c14395406983e2) (w 0xef4317812f0406 0x1f0c5f98c9107ba 0x1c0438183bb0eb6 0x7c44c48c1700d2)))))) (q (q (q (q (q (w 0x22740f388a50b9e 0x226444f84cd0ff6 0x1aec30283951152 0x4be09f884e80d3) (w 0x1a4242842d1b6a 0x2f4c80240699162 0x1c0c4c487ef1f02 0x1f0c3dc87bd0eba)) (q (w 0x22641f8859f156e 0x133401788a71152 0x2f641268b3a827f 0x305c42781e7857e) (w 0x1f0c3dc874d1312 0x229c45488990a76 0x227c2668cad005e 0x7c64588069115a))) (q (q (w 0x1e6c4078af519b5 0x20c454b8a2f1ae2 0xd2a185c8b1099a 0x1c044e48a130eb6) (w 0x133465681091abe 0x2f441a5872a8623 0x305c3e18cad10e2 0x50218ec4cd101e)) (q (w 0x44c160808f0e1a 0x1c1c3958f870ea6 0x35c4388bd1063a 0x203c6488c170622) (w 0x1334656879b0f86 0x1d3461b81e6811f 0x213c047c08f0eba 0x7c41f2830b023e)))) (q (q (q (w 0xbc45388a91132 0x22b4656839508be 0x227c45884cd00d2 0x7c615f8aa48227) (w 0xb5411f82070445 0x194030875d15de 0x142c29c8c950f86 0x226444e8e8507e2)) (q (w 0x2962111c02f1152 0x81c5098669043e 0x32b46c982d504da 0x3f3c285853707ca) (w 0x1ca4376807f0036 0x11bc16a826d040e 0x4a458387551b26 0x20c438489f10256))) (q (q (w 0x12fc27d81dd195a 0x2264111830115fe 0xe541c1886f1152 0x10b46da827901a2) (w 0xcdc01f407f890a 0x1d6c4f88ab7113a 0x34d441884d50f62 0x9e403f803501f6)) (q (w 0x44c242842d1b6a 0x1a64588069115a 0x6ba03fc4911355 0x3ee4508c931132) (w 0x1c0c4be877f0755 0x22a407d87c30f6e 0xbc45383951ab6 0x228445885091142))))) (q (q (q (q (w 0x167445240fb80d2 0x116c298830d144a 0x1e04210868307b2 0x37347358469161e) (w 0xc841ca88a91132 0x227427d82911cb6 0x44e01788a700fe 0xaca094c4c30ad5)) (q (w 0x1c0c4f881930a22 0x396c089880f101a 0x4a41ca88a91132 0x229c03f889d0642) (w 0x281c0864113805e 0x44c3d387030212 0x1fc44e83210252 0x229c1ca88a91132))) (q (q (w 0x2c1c83a407f805e 0x2592089c4d501be 0xb5431d822103c6 0x8ec7af84c31b26) (w 0x28a4583897d0eb6 0xa4437d86f90e02 0x1fc06881090257 0x22a444c81131062)) (q (w 0xa441ca802f114e 0x1a445880fb1142 0x17400083f880ff 0x1edc0868bf307b2) (w 0x1e9c4be878f0e06 0x3afc36884670e4e 0x39406b8eeb0a22 0x22645968d5b1a22)))) (q (q (q (w 0xbc45383951152 0x227c45884cd0846 0x603488a100fe 0x1aec44e813f1159) (w 0x369c23b899318a2 0x1d947a2852b1c5e 0xc4202ec65910de 0x305c29a88ad077a)) (q (w 0x27944c487c3061e 0x16437d8703072e 0x22a444c8bbb0212 0x22c2034c4cd08be) (w 0x1344583407f825e 0x82207dc6fb0256 0x229c44c83d904a2 0x18ec08684cd005e))) (q (q (w 0x27944c480d7163a 0x28dc3ae874d0e06 0x3bd41f487c30f72 0x133422f831505d6) (w 0x221466888ac8227 0x3bd43dc89e51312 0x22b459582548257 0x305c332824d0d76)) (q (w 0x1d743a689891aba 0x22a444c87c30f72 0x133432c802f114e 0x1fec456412f8226) (w 0x4ac44e812f17de 0x44e08980690226 0x4ae1f685bd0ec1 0x79a089c1131161)))))))) (q (q (q (q (q (w 0x315437c83bb1302 0x35740f3412f857e 0x1ee43ae874d1312 0x315409782f50f86) (w 0x226409fc4cd057e 0x227c01788a71152 0x64e458889d109e 0x194c3ea85570b19)) (q (w 0xdb412680c70e92 0x32b4508810103ce 0x19cc67a8e130636 0x2f7c7a2849f0a52) (w 0xbc45388a91132 0x22b4427848b0cb2 0x3d141dc808e818f 0x1a407080c70866))) (q (q (w 0x1fec4568cad00ba 0x44c0c9848b109e 0x22a444c889f099a 0x117c01788a71162) (w 0x2da43c2405d8002 0x3d1419b86730eca 0x2f7c184803f196e 0x330a01fc42d1c66)) (q (w 0x2bea034c38d0a52 0x22b47bc8ab707e2 0x1214668889d005e 0x3d14216897b0636) (w 0xba464084bf00d2 0x174242880b007e 0xbc000807f0cb2 0xfe11580348003)))) (q (q (q (w 0x17661f8a0712e5 0x23e33484c314f9 0x144c47383291405 0x229c44c834f018f) (w 0x166c4694113805e 0x1ffc45682e9114a 0x12440bd8cd108ba 0x1e7c44e896d1312)) (q (w 0x1344775846900ba 0x229c4548899097e 0x3540478231005e 0x1761488c3f01c6) (w 0xa4402e8d131a31 0x44c2898bb9113e 0x1fc00088a1109e 0x203c56a405d9162))) (q (q (w 0xaa401a407f8f36 0x5ae0b580348227 0xd20bdc231045d 0x8c407f41938496) (w 0x3de07b803481ff 0xd2078c0f10069 0x91c01a40f581ea 0x3f607e8034835f)) (q (w 0xd20f1c2490069 0x8c415841e7935a 0x88e11480348413 0xd2114c2a30069) (w 0x5bc01a422b854a 0x5ce0b9803482df 0x97a117c23104c5 0x8c40bb423f8462))))) (q (q (q (q (w 0x91e156803482ef 0xd2124c2ab0069 0x2ba401a424b9442 0x32e11880ca84bf) (w 0xd2131ca7b0069 0x310c01a426d97c6 0xa8e5fc803484f3 0xd2152cc730069)) (q (w 0x292401a42a99366 0xab65fe80348557 0x3122158c8f30069 0x32a401a42b38462) (w 0xc3e32580348617 0x3aea188cca50069 0x3d1c01a431d8462 0xcfe7ea80348657))) (q (q (w 0x275a1a1c2311fc9 0x398c01a434b8462 0xd4e81e8034869f 0xd21b0c2311b51) (w 0x32f401a43639e26 0xe1e1188bfa86d3 0x2e521d4ce6d0069 0x349c01a43ab8462)) (q (w 0xf1e1189028878b 0xd21e6c2311339 0x8c406243d1a11a 0xf9e2e08034818b) (w 0xd2118c2311a9d 0x2e0401a43ed8db6 0x10c428d82e4806b 0x245c017890e87f3)))) (q (q (w 0x10262ad906a880b 0x103e27484fb0159 0x47608e84b90991 0x173c31783a50af5) (w 0x1c545188bb6874b 0x1a6434d85b7097e 0x106603b83fe882f 0x10de202809f123d)) (q (w 0x19742fd8f751ef9 0x3a040b244399c06 0xe0c08d852504e2 0x1ae4243887507a6) (w 0x3ee421c811b9c06 0x257c35c8dbd111a 0x2718b4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135044009724805217),(1,123709622395048),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,194069977014277),(23,2040039),(25,8449626715836416032917),(26,6494015113552253222964),(27,69218862224589580804358277),(30,136904298537032),(31,12013690932),(34,170438664306738),(37,37783101291044113199169589),(39,1013428677709635731),(40,1873544179129688081),(42,9076798002144061571207),(44,563003285440167956),(46,138555176583265),(52,9076834032590415126728),(54,8523332621290379026567),(57,515044717463179285298995593348),(61,67),(62,1585335794821365789),(63,15938549880221713530900),(64,12684083250),(68,154487222747198),(69,616566985646749878356603281481),(71,563003286044237884),(76,16040190086),(79,16979255381),(80,116553870180405),(81,139104395952316),(83,8389042207),(85,7637744768020833730696),(86,131956026753228),(93,4650127341642997458499982912847999035603329030),(95,340319257460493890709275695937201821098118),(96,8855450585157538005193),(98,567040921078029975301299183669),(99,309516143240282874724586258463),(100,117656133484597),(101,12013756469),(102,4612235516959581970452),(103,69823509836049005923197063),(109,8892371098751884140706),(118,15385147560759206117436),(119,1013428127953821748),(120,86321663205428),(122,117107988783156),(123,86321663090740),(125,46691668915620048241965111133765804052),(126,117107988668468),(127,702643465285042229),(129,116556621840437),(130,9335065929974743187604),(136,4161183773),(137,103915459944500),(138,99136086640987943144570948),(139,9224371956933029240979),(141,9335133491666540486857),(142,77380329334410899170222226),(144,7674732831760427630725),(147,1441203012210237461),(148,563003285842878534),(149,4612194978517769363516),(150,77380587638373577205080233),(151,695760084921420336626301157407),(152,77380439947313099471822993),(154,633897843965317322344148213905),(156,1080986520948162764),(159,309517050156031031480077008927),(161,68010268698602297154052241),(162,6235476935654773530676),(167,5071211537235903418585006428446870),(168,567044548187597775858069422216),(169,9445746396616225054880),(170,9335174029560610668732),(171,9335047913376739655733),(174,14647975842557651755029),(178,594279228978089160663209410695),(179,1315106069726666756),(180,1315106070263537668),(181,95119098552372),(183,125905424130100),(185,125905692565556),(186,16710942750),(187,774711505958502453),(188,13134969051737448308837),(189,102266595065909),(190,279255616047169556),(192,125732454690528032190963780),(195,136905372737749),(199,37783101282031966075134025),(200,1139542661952815261),(201,846774597487591476),(203,213862125658156),(204,9187491979034535583942),(208,76473450434698600727109800),(210,5131999341297973902823682334802054),(211,4612172460519766794271),(212,15348200034363255406621),(214,8458398680801545589490658151268405),(215,12684795956),(218,1139542661952872654),(220,4161241141),(221,102266259734690),(226,454914145604149268),(228,111225344837124888237309997),(229,126034501461787381667758092),(230,4612194983465907298377),(231,105016045478050),(232,981900731069595794),(234,1139547611433017560),(236,34155991763769905962672167),(237,130302598029444),(238,15790975927630359339028),(241,11074183220),(243,6936777505367129137204),(245,563003285104361501),(246,1376309),(247,9261337508718981775522),(248,436900847075950623),(249,594274089346039146732810502280),(250,1153058409912475867),(251,123159530176565),(252,68725651447861),(253,42540427933789595114946386847388500169),(255,72240992360238507778736264),(258,18611342099260499994968271632409772081),(260,851282595698409525),(269,77380587539282836839481501),(273,12550823988),(276,103916399468596),(277,139100906020916),(278,9076816011044274528403),(279,16644374581),(280,567041827846181647173513412661),(287,2031669),(288,4612194980716322824221),(289,2535563671855448907461400188731396),(290,53332421566493),(291,139100905775156),(292,139100905906228),(293,9445872513898733871156),(294,262474421304599456974683562005),(295,527425932572828993108897931316),(296,170431214927919),(300,463918595072999471),(301,435582201138410132480472609141742635597886),(302,117108525670452),(303,851275997957562420),(305,1139514621251829812),(307,20804247611),(308,1040457422434017446),(310,9335169512216416821300),(311,4564091872093458728512109260570781),(312,1080987619117138044),(313,124528214870891410024800343),(314,9076811512392852299977),(316,8117535783463230349364),(318,508960090381336593),(319,500916249433740747871159991840370332123180),(324,14905446626656480772125),(332,7221384604042931439805398319177732),(335,14020088508101261893661),(336,307041168527758110209454997532),(337,4624934147632914851794180778467380),(338,8412688192242478899252),(340,7969952822025367101492),(341,9445872513899069415476),(342,8117535783463565893684),(343,1139514621251829917),(344,1139543212245098548),(345,8449559153043764707381),(346,4169428084752600719433),(356,169333179719700),(358,14020966716627682312237),(360,1892520),(363,80273342496835),(366,32704756601788517444756623521200286780203114971140),(367,1376358),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(374,75264524615085071064031439),(375,1022637615804382263351463043145),(378,871594416375427377095636434975),(380,1892515),(381,170158797699037395658621244847537489543172),(382,8265105231898758266933),(383,54504919637412299927791182603600052273),(386,77380476935391137280688303),(389,968391031362986036),(391,1153060607123234868),(392,7859209280796557885492),(393,954875284611965060),(394,1121515615501860936),(395,1026937276696404100),(396,1026937276964839556),(398,103915594154037),(405,1153060607727394868),(406,6653437518339196800118881595760708),(413,1085494518219399334),(415,1031448572971753524),(417,5071211535724672348083226269925429),(418,1035941177416278150),(419,1035945575865442438),(421,860291444220592181),(422,1135044009858662472),(423,77380587593326032367927348),(424,29059702844),(425,544758907139085351665345282100),(429,188022998655063),(432,702644564997996597),(433,990910679572701236),(434,138000387637410),(435,1769950940997263366),(436,972894630654926900),(438,279808000370424893023302664236),(448,15053020595190753755202),(450,923326993851793540),(451,1711436586065682485),(452,9335174030111373131952),(453,932334193106534532),(455,1135039612551176399),(456,986377388634980484),(457,119860593524899),(460,436899747228794911),(463,33853944789817235360546820),(465,1139540463332327612),(466,9445818459157326856356),(468,594280438199043146579419643956),(469,229255355711541),(472,1121515609998917704),(475,138554371768461),(477,154489773064237),(479,886464203882927368394676707396),(480,2150158271677700482952799449350159),(482,1085493419445690420),(483,8080646798915438436405),(484,37782510923159116280397855),(486,85771907293237),(487,37782510954696407897251876),(488,9335020892328060756020),(492,1787969188669833225),(499,959370085729984564),(502,1085494519158644788),(503,1585335794821341201),(508,69823325346090268744761476),(511,8523368653386268418184),(514,14227914836),(516,1040457421494190213),(519,1080985420899664029),(523,42540427933773874799137803228567642141),(524,8523368653386268614801),(525,986406529182875782),(527,80273342496881),(531,3800421139085892550676),(539,1139537163924963430),(542,5192923328738667936553635033972896),(546,63140865368410444705342629295335899156),(560,5132066158019428527440253883588678),(565,8458398706495535807934371929292853),(566,9335174032860353568969),(567,175929444237329),(571,999917878962077846),(574,1013428127551529110),(587,124809201172684),(595,9335174020763913715912),(596,309518863544778468921860177928),(597,2629943),(602,77380550699847784177729740),(603,609134811717862121814629720211),(605,1040455223679312073),(612,9445840983204455760091),(622,139103724904655),(642,31435871776159289402007620),(673,508960090045882399),(674,29058449439),(690,8458299659200478544801664596746300),(691,8486484176836352336015),(692,107598382910851810972803117),(695,391859901523525685),(703,8043748803320638677191),(705,37783101291044111051563044),(706,108202919607636519910367311),(707,13208377720715449483311),(708,468430991934406694),(709,123709488275606),(716,130857387475110),(721,123151745458229),(722,16711950537),(729,4612194980717128228937),(730,2292174755704676234238832587186222),(739,13429734148748914294828),(740,307042983687519092713074475052),(741,9335079439123485098071),(746,436899746288926737),(747,77380587593325485431103688),(753,1135039063399170220),(754,8892344075504718618825),(757,309519165997544756919495245870),(758,13208332683068834390054),(768,2924897),(769,1013431426489106595),(779,4169459615996366520368),(780,8389115957),(798,1878068121400131634),(802,999917878962077875),(819,7969898771130975584391),(837,9076816019291618295955),(855,140753462083774),(856,9298185943824139460677),(870,9076811514592278274198),(871,963856087936049173),(872,1787965337157812228),(874,74357239914028594649202823),(875,1823994134176776196),(876,1842008532686258180),(878,32988906012692),(879,1783483730447679532),(880,11843318661460032880688),(881,1031448573777313925),(882,1387155418031472676),(883,4026966045),(884,123151745196061),(885,1153048513099817150),(887,3350799),(888,3481873),(889,58488567378209363114513462012817031212),(890,227054990180414),(894,3449113),(896,3514649),(897,3547417),(902,3383583),(903,3514655),(906,107598382910852910686052425),(908,18112881625602677411431079099358388268),(913,4169401060404647936060),(914,136354408882380),(916,1819512527466643500),(917,1842030525603495980),(918,1711436586065633325),(919,33853833920188962826453008),(921,2271773491464582780496249394085892),(922,1117016417478754461),(928,138552828133500),(929,434205),(931,9445840983204455735511),(934,3547447),(935,3221479432),(936,80273342496875),(942,3547457),(943,3252549),(944,4612172460519632535612),(945,56826647007790112698964401252653916166),(947,1711436585126076507),(949,508960090381426708),(951,3318109),(955,4612194980716322824209),(956,3481929),(957,13245230663270069223432),(958,14942340130748496445506),(960,14610298737421724516418),(963,1026900988382969956),(964,900800198816596040),(965,954843394345042004),(966,139104932782281),(972,468418346611146760),(976,12544348973407935283220),(978,623994323798635252136325742724),(981,4026966047),(982,1134987379439861884),(985,131951194325124),(986,963850593599782998),(991,1080981019094589574),(992,1035908187637710950),(995,126034501659974905484714052),(996,3449189),(997,3481957),(1000,309521886228302928163606331430),(1002,3481959),(1003,138552693194805),(1005,29058736145),(1006,277331515939669825596911108140),(1009,7969952822025367298181),(1010,1008886589873487968),(1011,77380587498748243787415740),(1012,136903694549088),(1015,3481969),(1018,544759813907196506535418372228),(1019,227056332455986),(1020,657604719426961424),(1021,136905372655817),(1022,139102583947432),(1024,76472860084835697019748486),(1026,436900846740570182),(1027,138548934582325),(1029,1121514519011033236),(1032,8892362091552025682056),(1033,136354073264332),(1035,1013427027905683604),(1036,1842034377115516977),(1037,20804157471),(1046,77380144799410671918325920),(1047,139104932782293),(1049,7969930302377963323527),(1051,12545047024752906108933),(1064,77380144799410672321093833),(1066,80273342496798),(1074,10367565622565296332870),(1081,9335047910078071242909),(1083,127243353552982407905656876),(1084,9445818464106740195533),(1086,954875284611965093),(1091,1824004582758588422),(1092,508960090515644436),(1093,123710025072775),(1094,1966243),(1095,1139543211977056432),(1097,8301940153461960220805),(1118,762601289780525077914945159174),(1119,9298239993615932465205),(1123,68010121084113462272213138),(1125,138555177050236),(1127,9187491975735597891741),(1131,138555176222816),(1134,1085493418036633764),(1135,1153060609338359994),(1137,17614238568165740544017971682778382365),(1138,8892362086054467592393),(1139,436900847076171846),(1140,1153058410315030729),(1144,136349240836228),(1152,1153054011731583152),(1187,12544240880419607224340),(1192,421967749342159459622588177011004198264836),(1194,37783101282031965672456265),(1196,881501563393400308432514744324),(1200,21475328031),(1203,2892057),(1204,188022797295701),(1205,114860497212369227316109380),(1206,3416421),(1207,34156213174254881670037540),(1208,51682885550100),(1210,436896997308620808),(1213,972895731106570438),(1214,3383639),(1215,77380587615855029379383470),(1216,3383607),(1218,4161183764),(1219,51682885410845),(1220,3416445),(1221,4612194978516762697788),(1223,6247229765882061438279230744051718),(1226,13422362687),(1228,66498890031621679220834417),(1229,136354543165644),(1232,138546787311701),(1233,42540427933789595742189732397735125202),(1234,20804255797),(1235,132506655138011),(1236,999917878962176150),(1237,7969952819276588228756),(1242,3121521),(1243,1387177408264028189),(1245,139104932954332),(1246,121501739630612),(1247,4612194980716322824245),(1248,1153060609405583580),(1249,15089999660526044921902),(1251,508963937397014545),(1252,262472003637517751443241058334),(1253,139104932823228),(1255,139104933036248),(1256,8302016736648811298949),(1260,135254628802723),(1262,1139528367697264668),(1264,138554573168781),(1265,126034354072506568654004260),(1266,3416405),(1267,139104932995288),(1268,228704928890960),(1269,7140200496266596183360915615793181),(1270,4161060872),(1271,1013428677844287623),(1272,3514721),(1273,508960090381320209),(1277,1013427028241260745),(1278,62127306424337),(1280,1139532216055480488),(1282,2941257),(1285,21476401329),(1287,9445872508951536042172),(1288,1024059),(1289,262470492037476332793191841836),(1290,1139543212245631172),(1291,58488567395543243858346433611403673604),(1292,7933005284632488460420),(1293,626473528386311963368935227592),(1294,1153060609606656188),(1295,609133602681357510002217107588),(1298,468418346611163144),(1299,972890232944377992),(1300,3416373),(1301,9445872508949925167261),(1302,8449599696438547423365),(1303,92369446412309),(1305,8265145769249046364316),(1306,7969952819276588228755),(1307,3579082728199984545812),(1308,3514709),(1309,9187469457737461080260),(1310,3383655),(1311,9335052421375286984858),(1312,139104932561005),(1314,1531270607113969684),(1315,139103322153148),(1317,77380550699847784177729733),(1319,14020088513050473963612),(1320,68010231742054406217244806),(1321,6490680590218210865775342847918111),(1323,9076811514592278274183),(1325,102770058275970783923052564),(1326,3121509),(1327,1391681012522254396),(1328,27649359932),(1329,563003283762044957),(1330,1237125),(1331,1031448573777617060),(1332,1445724206037172275),(1333,76473413554725100480798930),(1334,3449161),(1335,4462662491399397460933783316930568),(1336,31435650392705809278091272),(1337,1153060609338491102),(1338,188022595969055),(1340,9298240002969432588484),(1343,4612235510914415722556),(1345,169328817643556),(1346,262473514794756239832910438404),(1351,1032479775865302696978226421780),(1352,3514711),(1353,2810167),(1354,9335047913376740253780),(1355,138549740666941),(1356,126035128889807458127282244),(1357,9335160511064878801074),(1358,941305654743326790),(1359,1585329197751713865),(1360,9335178527112722612397),(1362,436900847075967036),(1363,1153054011731607725),(1364,169333179981877),(1366,279256165802983444),(1368,53332153114677),(1369,1441214010481057852),(1371,1585329197751697481),(1372,15369609379),(1373,140754200223957),(1374,391859901523542054),(1375,47834460635165),(1376,423386198426689567),(1377,563017030878871612),(1378,563017030878797872),(1379,423386199231971366),(1380,4161060884),(1382,1711436586065731629),(1383,3514697),(1385,3911169158622877384757),(1387,563000536660877332),(1388,68725986992181),(1389,1139529467276009619),(1390,1085494518890438832),(1391,9076816018191838306482),(1392,16711491636),(1393,4026925076),(1395,1531305793096949828),(1397,1585388572453380169),(1399,3547445),(1400,1711498158918287452),(1401,31435650392705809278074888),(1402,1711436584052219964),(1403,3023201),(1404,8389042196),(1407,1121517267924459716),(1408,34155881083315910609543238),(1410,141303955292272),(1411,15385147558008749203476),(1412,1564845),(1413,34155733486841473700233236),(1416,92368641007625),(1417,13134590746619634556996),(1418,436899746758688776),(1419,1139536614974136484),(1420,15237506058024617959494),(1421,1153054009718333616),(1422,12544222866021097775177),(1424,47834259308564),(1425,47834460635156),(1426,391858252256002086),(1427,13134644792563942072388),(1430,50583239802900),(1431,12544240881519320178708),(1432,3800443658184346378260),(1433,4990042282019735149658621567631494),(1434,34088887156744),(1436,4161142804),(1437,20804059167),(1438,23018651679),(1439,56629748187143),(1441,175930249445405),(1442,1153060609338491070),(1446,1589824000480419869),(1451,136903627440224),(1452,1031445275377049801),(1453,4161142822),(1454,14227767359),(1455,4026925064),(1457,1878069772278399068),(1458,1153058410315129033),(1463,8523409190731657134287),(1466,1153060609338237118),(1467,1032479775865302696978226421820),(1468,9298240002969432629444),(1469,1013428127752855750),(1470,9445872513900143747260),(1471,77379554463064067738771616),(1473,1108012517093875847),(1474,986407079945412756),(1475,1139547610761765021),(1479,8855401035659521876039),(1480,954873083440439365),(1483,9445818464106471563440),(1484,9335174032859078557858),(1486,1013428677844189334),(1487,13208337187768912715823),(1488,9335047914476721061916),(1490,32988905857044),(1491,8892344072204908544136),(1494,72846304040972138493051015),(1495,77380329338910101019656354),(1496,1396256638483808379),(1497,93694850352376715713495044),(1498,14610330271413866733612),(1499,12544240884268099248157),(1500,563003285574426655),(1501,50583239688212),(1503,1085494519158989007),(1504,68010268698602296885616785),(1505,1153060609338359998),(1506,123314603042287727034376258),(1507,1585320401323122719),(1508,1022615852926659422878484324422),(1509,20804255763),(1510,1531277205727518788),(1511,77380587588827933520355534),(1512,1585320401255964703),(1513,18791178259),(1514,1040440925128540292),(1516,50583239639060),(1517,436896997979709460),(1519,972895731106570441),(1520,9335025395928628043977),(1523,1823994134915096582),(1525,1085494519158907081),(1526,911201249501394458749705191504),(1527,1585329197751640141),(1528,1950110319858933786),(1529,1585335794821406800),(1535,1711436584052031547),(1536,9076798003793396162710),(1538,76473450452711899523522708),(1540,9076798001594171465878),(1541,139104395911375),(1542,1139543211775811774),(1543,20804149295),(1545,14020088501504192159789),(1546,69521204585161854402232454),(1547,208915598639163),(1548,108202698242201286787850313),(1549,108211847831768195333365839),(1550,1085494518890496176),(1551,13134568226422474448964),(1552,20605184100368234123130393486312914948),(1554,1288081173763186719),(1556,1085494518957662409),(1557,8449599695888791535749),(1558,423386199433379893),(1561,108312969494662),(1562,881451090740431394915691765796),(1563,175930249535519),(1564,1288056434617212954),(1567,423386197755600916),(1568,1026937276494618756),(1570,175925014814737),(1571,13134563722822712729673),(1573,623989487689483388551901184148),(1574,1139545961830031567),(1575,1022615851893002243052833128511),(1576,8043748802220925706402),(1577,2271899778577775274351287710793772),(1579,136349911851069),(1580,9150670546281929711751),(1581,9076798001594171441302),(1582,4161241108),(1583,309519165554831903600538984484),(1584,1932095921349451790),(1585,3547144),(1586,51682885574663),(1590,53332488618004),(1591,8449626720235536687237),(1595,9076798002144061571218),(1597,564566552341255224669725327508),(1599,2941239),(1600,1121517267924459668),(1601,136905372655829),(1602,2550390792),(1603,139104932954300),(1604,1032518466509423057179855462468),(1605,111225787599528250737033264),(1607,53332018708509),(1609,1585335794821480477),(1610,436900846270316552),(1611,77380144799411771899355281),(1614,1010265462141191375150966825026),(1615,1585335794821341257),(1616,176477925204030),(1622,68727060791341),(1623,8523368653936024232071),(1625,237501021913168),(1627,15436906723),(1631,51682885484592),(1634,139104932700348),(1636,4624924243810295344893577338617988),(1637,136352931848208),(1638,66498484090639526938181777),(1639,139104395894989),(1640,16712081624),(1641,135805055565988),(1642,252565763055637102945328340998),(1643,9445872511699845349538),(1644,18791079943),(1645,1531292598487629853),(1646,9298240002968425955524),(1648,2031679),(1649,107599010100150317097787465),(1651,1067478469435760772),(1652,1878069770868924493),(1654,51509735027119074660946957828498800644),(1655,60450460408816211336028227),(1656,175930249420817),(1657,1585320400517718047),(1658,120411020517574),(1659,1441220607818833937),(1663,1585320401457192977),(1664,21542658055),(1666,9335065929974743072916),(1667,9445872513900143747292),(1668,8449626716386238996613),(1672,436900847076171858),(1674,51682885672980),(1677,4169450606599229636625),(1678,76166901937215307227258953),(1679,4990042280206309504225034221305990),(1680,13208377720165357969481),(1682,4612122919274464075836),(1686,129757876101284),(1688,9076770979996407218326),(1696,2535563671855448907461402672087084),(1697,8265136760400524206236),(1699,8892344072204908527752),(1700,139104932839614),(1704,9445818463006959935664),(1705,1585403414786572375),(1706,12544240884268099248148),(1707,13134590746619634556964),(1709,68725987041367),(1710,1711543788650594349),(1712,9224480049372071608498),(1713,169328817643540),(1715,990910679573217413),(1716,623994323798590216689807859860),(1717,139104396026076),(1720,3547156),(1721,126035018141776923609833493),(1722,9335065929974743187652),(1723,139104060448988),(1724,18790916125),(1726,21475229727),(1727,77380144799411771899830473),(1728,8117540287063193264261),(1729,8892344075504718160017),(1731,127008761307337),(1732,1153058959735447774),(1733,1071983720075550921),(1734,1085493419445952708),(1735,169330495365149),(1737,175930249560117),(1738,9445804941212290506950),(1739,8449581680390569533588),(1741,9335178530960543547549),(1742,479138343962291101425352960164701283926060),(1747,9076770979996205965462),(1749,16980582616),(1751,1153040266292764879),(1752,1544801748974714930),(1753,9335174021313602404500),(1754,972894631594926228),(1755,14906410425567597281333),(1756,18791178293),(1759,4161241138),(1760,1751958533391613983),(1762,8449622214436684669076),(1763,1121518367436087494),(1764,16711950552),(1765,1080994217999245484),(1766,53332153065545),(1769,51679126953991),(1770,51680402202650),(1771,1153058410315047113),(1772,136905372737751),(1773,1139543212245663908),(1775,77380587629366377950445736),(1776,140754200232147),(1777,18791079953),(1778,77380476935390587122335950),(1779,77380476948901386004447438),(1780,1139528917520589001),(1781,8892303534860459868296),(1784,5192918373956085552022920585994445),(1786,68010268680581851062206621),(1787,75566055071188231870718099),(1788,9445746396616225120464),(1789,990910679572783251),(1790,9445872495206566863053),(1791,8449581680389965119635),(1793,139104194666711),(1794,15680241429891399680048),(1795,623997044287571266022216900756),(1797,1071983719337238694),(1798,140754200232151),(1799,1117003218305491076),(1800,1135039063399170237),(1802,132506654916774),(1803,1153058410315129045),(1805,1711436584253612092),(1807,227055460081726),(1811,507587455961990950708201242668),(1812,1139534415615606868),(1814,107598235323386772274618404),(1817,1031442526463664276),(1818,123314344747336099095494722),(1820,1585320401322975249),(1822,74357461319992925010313350),(1823,8449599694789079015572),(1824,13577884560991651110985),(1825,136905372639433),(1830,1040457422299799716),(1831,8486484173537817460935),(1833,1153060606586691772),(1837,1540287703248609299),(1838,37783101282034714921214012),(1840,1139547059999383758),(1843,37783101282034714921213988),(1844,262472306053458110236139733022),(1845,1540287703248683081),(1847,107598567378292548068548676),(1848,13134590742770001485897),(1854,13577312602188096593959),(1855,1711436586065559597),(1857,1139534415213011077),(1861,1022438075987951764),(1862,193520556818509),(1863,1139547611433148632),(1864,1139547611097399511),(1866,30830043577577798159613956),(1867,2515281262251981731506388558430236),(1869,1747451633954234372),(1870,382840057213919282),(1872,21763099804354644795244548),(1873,1319590975911280644),(1874,139104932970718),(1875,995412629462950021),(1878,2150158270771006118231380328521732),(1879,175929444253713),(1880,9445872508951535943856),(1883,116558701961237),(1888,20871348255),(1889,4026941471),(1890,262470492295739760873408970758),(1891,1139547610023633084),(1892,1108016365720846471),(1893,16711950551),(1901,1315079681447600149),(1902,53174799183416265153256422488200593412),(1903,1139532216055480348),(1905,1842030525804879918),(1906,2535563670948496279326199804018734),(1907,1711436585126027349),(1908,1035941177416278183),(1909,262474421489161483201370275844),(1911,1441214007326769197),(1912,1441220607819104301),(1914,1585320400853246025),(1915,1139534415614607388),(1917,32040297616812779986280454),(1919,5704687647),(1920,13208422760010325221414),(1921,227055661408287),(1923,193528878342224),(1924,139103322169534),(1925,1012738319093439253098075930628),(1928,9076811516241478590662),(1932,1139543212245655772),(1933,77380587593330983257678030),(1934,208915598770235),(1936,132506655170758),(1937,119688268305299409180672066),(1938,32038969464750270773895174),(1939,132506655170726),(1940,1783483730783207455),(1941,1711436585126035507),(1942,69218862422775455957721223),(1943,1139537714419056815),(1944,1139547610023633044),(1945,222108462866476),(1948,1035947774888738918),(1949,175926021578769),(1950,3800484193329906098249),(1951,8449599694788474675347),(1954,119860593524904),(1956,1711436585126035509),(1957,1139547611097391305),(1958,1441185969645920293),(1959,1819512527668027438),(1961,8302007721202883371144),(1965,13134550211474074664996),(1966,77380587633854580723564701),(1967,1441321209106374676),(1968,175929444237357),(1970,1135030266232430748),(1972,1031444175731146949),(1975,51682885230612),(1976,2150158270771006118244577152696351),(1980,1080990367829262441),(1983,1117024113858846924),(1986,20805779509),(1987,1842018981268070406),(1988,129661205255272507137081364),(1990,136349911523349),(1991,136345952182359),(1992,123151745253429),(1994,9076883578784056729766),(1995,13577312604388730871825),(1997,12618969118932506058783),(1999,1139531116745236676),(2000,4026966036),(2001,136352864796681),(2002,93997893635188841955999764),(2003,20805779506),(2004,8707894651365021622478),(2005,9445872513899338244253),(2006,16643694645),(2008,900773258164101192),(2010,51679127052307),(2011,68726725001276),(2012,139104865665236),(2014,9335174029560946065580),(2015,34156213174255431157792848),(2017,77380587539285585618550941),(2018,17614238573113873849913672600012554271),(2019,508963389251969103),(2020,563003285440184340),(2023,75263823593770421912248452),(2025,1117024664284897353),(2030,1071983718800367782),(2032,270245117116448776),(2036,9445818463005819134127),(2037,9445872508951536099516),(2038,76473745654667421163258044),(2040,1585329197751574557),(2043,53332488675359),(2044,7969925795479465033863),(2046,1819630178902294588),(2048,1010191112170163810792387452994),(2049,9187478468785342161058),(2050,1788082988593463314),(2051,792366254119457978483499835398),(2052,29961965646353113902888719171839629873414008258626),(2054,1842008535035191302),(2055,1585320400450560031),(2056,9335160519311417376930),(2058,125908377215139),(2059,972891882211803271),(2060,1085487370991116421),(2061,1540287703718486023),(2063,13429734148748914237484),(2064,633901773859710816426825261256),(2066,954816453692547156),(2069,1062975420436652196),(2070,8389042205),(2071,127008761372879),(2072,2293765),(2073,57181517570055),(2076,139104060407996),(2077,132506655170695),(2079,1010196854899879905402200621122),(2081,500914421643819640010504582637496452988972),(2082,463918595274350621),(2084,153935184896008),(2086,1013431426018992285),(2087,1783521666820161580),(2090,1117016417478811854),(2092,1842126184927273026),(2094,99135754595081671299113028),(2097,139104396026044),(2099,1531274456545263635),(2106,3407892),(2108,77379554490087315441574048),(2109,9445746397715736666272),(2110,16711950549),(2112,68916926151808524284928198),(2113,8302007727800288780421),(2114,1031448024424554697),(2116,121502545141791),(2120,21475328059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a221cccdd1b2d 0x205c24682710cf2 0x1cc0908378888f 0x252c0bc837080e7) (w 0x256c039841907aa 0x33dc41340739282 0x1d743e488af00e6 0x4154343880f1012)) (q (w 0x205c246854d097e 0xa5c4ad89410b72 0x1eac1b140739092 0x32bc184905511e2) (w 0x486246837907fe 0x5e62b2875512c1 0x5e2090c2970241 0x21a4090894b0b36))) (q (q (w 0x256c24680730296 0x111c4a088171336 0x1ce1388849052e 0xd8a090c09b1995) (w 0x1a0425f8635136e 0x1d5451489890d0e 0x1d403788f119ee 0x12340908827115e)) (q (w 0x212414b89410b72 0x204c21784568243 0x48403983fb20aa 0x256c2238817091a) (w 0xfe422b407384e2 0x1d544b68b131296 0x36042dc846f115e 0x2f04413845d05d2)))) (q (q (q (w 0x205c4cd848d09e2 0x17ec4b7894a8243 0x11c0b241798bce 0xccc0af817907b6) (w 0x194446380130326 0xd8c22b8999170a 0x83409082810522 0x1cc2788bc1104e)) (q (w 0x205c4cd848d111a 0x256c22389410b72 0x88c329407384e2 0x41f403941218cea) (w 0x3061fd80c080e7 0x228444f8a2f1a29 0x108c5178b2c82f3 0x142c2a584bf113e))) (q (q (w 0xbdc54c417982f2 0x26247738d411426 0x8a40c942718b72 0x12ac59d42298446) (w 0xf5632e8c5a86e3 0x41405e8055143d 0x149432e842d1d06 0x270a02ac4810b16)) (q (w 0x5842c14105850e 0x134409541618536 0x14842728d828257 0x307c52e844487b7) (w 0x10b42418bde87f3 0xffe15f811087f7 0x10b44fd441990d2 0x5405f8016888b))))) (q (q (q (q (w 0xd8407f847d08ee 0x10b4243863f1ace 0x15fc23d40bf888a 0x9d436a81010d9a) (w 0x10b432e8275890e 0x2fc6004447888a 0x2f423e80170a3e 0x1114243800f06c6)) (q (w 0x196411f400f888e 0x3cc13a800f01de 0x115c222842d001e 0x5a007c42d090e) (w 0x3c27684e107f6 0x13841fd80ac817f 0x2e9a13ac00f09da 0x9d405f81010092))) (q (q (w 0xcbe243832f08fa 0x3417182e106dd 0x104419780130c06 0x138427680bf04ea) (w 0x15a2007c487001e 0x14a435440bf8386 0x268213ac65d0ce6 0x149483c432f813e)) (q (w 0x28a44f28a5a86c7 0x25b461a89e2888b 0xc0c6c6444785e2 0xd241d88cd08893) (w 0xc40eb81768897 0x190c669857308b2 0x2e8449441778c82 0x15ea226c291051e)))) (q (q (q (w 0x40641bc444f82de 0x65e0cb8e9a88b7 0x18a2232cd8f1211 0x141a0e7cb45039e) (w 0x13545834469874e 0x1314471446f853a 0x125c2e68fa888e3 0xa747f044738a0e)) (q (w 0x11e60ce8a6688ef 0x11ee30f86230d51 0x190423d819d2055 0x365c014807908f2) (w 0x11cc21784ad0962 0xe9c208841507fa 0x11e6183837506de 0xc1c6f48f9f08e5))) (q (q (w 0x3146cb447b91ca 0x31618380750052 0x15ec30f862304e9 0xa4018845b06f2) (w 0x26a2018ce33060e 0x10b4719803106c2 0x38cc06884768063 0x16c28388dd02be)) (q (w 0x11ec256846906f2 0x257c4248307001e 0x3c23d803119a2 0x106620c88488063) (w 0xf4363817711d1 0x189a0bbc3070692 0x5dc7b285cd0d82 0x30541a3836b07a6)))))) (q (q (q (q (q (w 0x11e40188419005e 0x20442834031860e 0x8c4326806f0892 0xf341e38d97180a) (w 0xc61838031000e 0x19342188c6f01fd 0xc1c018845508ba 0x1bc6f580128063)) (q (w 0x10bc15982e50892 0x11545168dfb0c9a 0x5de0188307202a 0xacc17283fd1e59) (w 0xc1c80a843103a2 0x4c1fe88328463 0x10540ce80788567 0xb9c1ba836f14ce))) (q (q (w 0x8c46cb80f305c6 0x13ec27482b3202a 0x1e6183803102ee 0x13a403c80c508b5) (w 0xc6183803102ee 0x744159833f0715 0x26ac6cb8b850c9a 0xc41b4901504ba)) (q (w 0x10442394079860e 0xe2c172836f08aa 0xda480a82e3070a 0x1e603c83070062) (w 0x3161598407202d 0x5de19f864d0551 0x5dc18380c500f1 0x78c2bd40798062)))) (q (q (q (w 0xd2062c6650c46 0x15c457844f0c4a 0x405c32080c5009a 0xda480a81770722) (w 0xc403c842f1b2e 0x32cc4514057860e 0x1bc1ee810f0e06 0x421402b837500b6)) (q (w 0x115425f8d9701a2 0x1e41c89017085e 0xc41b4901502ee 0x78c5334057860e) (w 0x1e42178d9700ae 0x139c23940318062 0x10bc0e8405789fa 0xf5c02b40798862))) (q (q (w 0x285435b8d6b0c4e 0x123418385cd199e 0x12fc74540578062 0x316084839901a2) (w 0x3120bbc42f0461 0xadc4348f030df2 0x249c183848d126a 0x31601884830922)) (q (w 0xdcc18d83c910d1 0x24d4477826100de 0x120c2488927091a 0x21a20e8c3070062) (w 0x252c49388ef018e 0x354a063c64d049e 0x31a118c80d13e2 0x24d40e88e4d0906))))) (q (q (q (q (w 0xc1c018848d0922 0x31435540c794ce 0x188c30f864719a6 0xc1c53380c70af6) (w 0x3140b788ae818b 0x98a062c0310922 0x22ba063c6931fd2 0x3144af85cd089e)) (q (w 0x3160188491060e 0x124473083fd00ad 0x8c47a440578062 0x24d4183857b0b6e) (w 0x12fc2418927091a 0xc4248805712be 0x3e3c1e741d1818a 0x257c0e8815f0522))) (q (q (w 0x123449a84bf00ae 0xc42418491124e 0x3e3c4934057818a 0x123424889350906) (w 0x34461f415f8062 0x5dc684822e83a3 0x74471f8e8b0892 0x120c493830702be)) (q (w 0x314148849100ae 0x35ac4af40c58062 0x15c0188491018a 0x15e0798dfe8063) (w 0x2f6a062c0f91c1d 0x27cc66540f387ee 0x12fc27e895f0522 0x3cfc0628e8a81f3)))) (q (q (q (w 0xc1c246893501f2 0x383a062c03112b6 0x193406280570fc6 0x13ec27e8a78818b) (w 0x299c0158e0f1e7e 0xae0188307018a 0xc1c2278e1103cd 0x13f4062c8af0062)) (q (w 0x97479f803f09f6 0x193c06240f98056 0xc1c27d84fd14f2 0x316015825d0062) (w 0x314745833f1c1d 0xac12e830701f2 0x21a40798cca8057 0x256c015884901be))) (q (q (w 0xa045af40c58062 0x5bc1068e0f07ce 0x256c4578ccb00ea 0x316062805b0062) (w 0xecc6048da70271 0xc4183902b19a6 0x674241842d16b2 0xa44578e0f017a)) (q (w 0x2f606289271c66 0x10e2014c0291c1d 0xc1c0148dc51a0a 0x2f449a8031091a) (w 0x77438090488053 0x12fc02d829d01be 0x10c46ba895f08aa 0xa41b4802b1092))))))) (q (q (q (q (q (q (w 0x2f449a848d060e 0xc2c07a87b28053 0x23c2015c0311c66 0xd407e84530cce) (w 0x38440e9819307ce 0x23c201ac3b30bc6 0xf9c07e84531ff2 0xd434a8e610326)) (q (w 0x5bc2278a670c9e 0x22bc0148031060e 0x1d6c3e189ea806b 0x3f1c12287010e06) (w 0x252c4a988ef0212 0x9740f188491c9a 0xd45ac892701a2 0x299a05ec03112b6))) (q (q (w 0x2f474588af02de 0x54205ec035060e 0xd405e8935091a 0x22ba014c029202a) (w 0x2f6451803580ba 0x2274062c4911b55 0x3ce457884f0a86 0x23604683e30149)) (q (w 0x2960a48de31029 0x333207cc1730325 0x1214748413989f6 0x57e32c89ce82a3) (w 0x1fa20b9c82f115d 0x22bc0b98001090a 0x123c29787e88003 0x3cc4504173915e)))) (q (q (q (w 0x28042fa88ad0002 0x1ad4437865519ae 0x5cc451805d1d4a 0x19545cc40f3915e) (w 0x5de06288ae82e7 0x25c445180d11e61 0xc84079850b056a 0x2274457802f114e)) (q (w 0x3ce00088a102ee 0x172c42790891ad5 0x2284457865508da 0x607988ad0002) (w 0x190c34d81af1b65 0x13bc74781ed0c7e 0x1b0400088a3091e 0x645780f3115a))) (q (q (w 0x402e907d1145 0x1b046ef4001915e 0x14a42ec8f4481e7 0x5cc3fe89bb0a56) (w 0x443788af00ba 0x19742928cd682ef 0x443787fd0d72 0x37946f88f44833b)) (q (w 0x12243a3854b1b5e 0x746292865d1bb2 0x22ba0eec57d115e 0x228c0ee81e38d7a) (w 0x4d440a41dd82ee 0x2940458de304e6 0x1c0c4f28cdb1062 0x118c3d3879f12fa))))) (q (q (q (q (w 0x1af45b2889d0642 0x228421188af0caa 0x228c0ce88b103ba 0x4d6000889f02ee) (w 0xb7a0cec1bf1505 0xf843094135826a 0x66452b8344837f 0x3c020ccc6590912)) (q (w 0x37c472741dd9cfa 0x79e32484750a96 0x228c16886bd03a1 0x3de20bbc8af02ee) (w 0x227c017832f0116 0x17445188a1113a 0x2c8a0e8c0010ffa 0x8be000889f145e))) (q (q (w 0x1c0c13980a50a9d 0x22c23387a712fa 0x2d9444e8321045e 0x4d428586550d7a) (w 0x227c4508423065e 0x174451802f114e 0x40bb87fd115e 0x41ec1b18f448117)) (q (w 0x122401786bd0e8e 0xe340cc40a58cb2 0x35c403f4135805e 0x1ff41978a9700ff) (w 0x444f80a51142 0x22841908abe82ef 0x227c51781771bb2 0x227404584bf0002)))) (q (q (q (w 0x5de01788a71062 0x149400081791141 0x22c29e85410a7e 0x151c2a48e0c82f3) (w 0x22845178b308333 0x12fc000889f0332 0x5dc01788a7113a 0x5de457808b02f2)) (q (w 0x171c799859f04b5 0x3b143348ee71cfe 0x27944c4843f05d6 0x1e9c3cf87df0eba) (w 0x2cc423380d7110e 0x40ca0bcc3210846 0x22a4450817903a2 0x3d141dc855f1132))) (q (q (w 0xbc45384f509ca 0x5dc27b88b1115e 0x227c44e808b097e 0x4bc08641798002) (w 0x2940a4884f1622 0x444f88991152 0x148c6ec802f114e 0x227425f88af02f2)) (q (w 0x13947a284f71162 0x296045817709ea 0x29445186790069 0x184c57b8ab6806b) (w 0x3a947bc85b70bce 0xfc4457802f190e 0x91c7a288ad0a56 0x12fc27584ff0562)))))) (q (q (q (q (q (w 0x294451889d0116 0xd419788a11162 0x7ca097c001113e 0x43c124805b029a) (w 0x1c0c1da83a7198a 0x2adc3a387c30a06 0x2054017865d0c0a 0x444f8a2f0baa)) (q (w 0x53645186b5097e 0x173413185f7039d 0x1ad40a688ad16fa 0x29444e808b10de) (w 0x228432e88b10cda 0x444f8035065e 0x3032097c8af025e 0xfc416788ad056e))) (q (q (w 0x14d429d87550a16 0x3ac1478b4d088a 0x2902075c001113e 0x179c0fe8613055e) (w 0xbc6a48ea51ef2 0x2bac3de87ef115e 0x14ac60588ad07e2 0x20c427584ff1e8a)) (q (w 0x12fc437812f01d6 0x227405288a30116 0xd419788a11162 0x64a01ac001113e) (w 0xc54332408b95ce 0x17435a8655013e 0xd24000889f115e 0x1fa445740a5806a)))) (q (q (q (w 0x29445180350006 0x228c6ec88ae8007 0x2967a5805c806b 0x365201ac035115e) (w 0x4202075cc510bea 0x21bc27a84e518a2 0x4be24380030002 0x121c09781e30a95)) (q (w 0x78c264412f8a4a 0x149409780c10976 0x91a097c65d006a 0xd4295815503da) (w 0x53609788a300ba 0x2cb40eb80d10325 0x10846438fbd03da 0x12fc4bd82af0c8a))) (q (q (w 0x5cc5e781fd07a6 0x1ad40a68d491d4a 0x21bc017805d062a 0xd41a4845f0006) (w 0x444f812f1146 0x166c16f4035915e 0x4be4568003114a 0x272c64484bf13d1)) (q (w 0x2e441f8805d048e 0x22bc00188a50b42 0x444f8035113a 0x22c20a6c8af16ae) (w 0x227c24481d5137e 0x19644528001113a 0x53445780350006 0x1bec3dc82f482ef))))) (q (q (q (q (w 0x17435a884f035a 0x229c0a681771146 0x226445488af005e 0xd45c8889d113e) (w 0x53600188a50002 0x5de0518a2b10e5 0x14a47a285d3170d 0x302c0bb82a711be)) (q (w 0x53445686bb00ba 0xb7a0bbc8af0cba 0x227400188a50b3a 0x2ec522825282f3) (w 0x60c0c289e51302 0x378c4f686fb0df2 0x227c0d680508177 0x22940008b91113a))) (q (q (w 0xafc05d40518006 0x20544278b1100a2 0x226445486c70262 0x45c8889d113e) (w 0x5344568003114a 0xd40bc81771146 0x3c8a01ac2df115e 0xd741df80d707b2)) (q (w 0x1de43ea8b2f087e 0xcbc3cf87a313ca 0x119c19085590846 0x22745c881790642) (w 0x229c21188991152 0x444f88af005e 0xc45280351142 0x1442d288ae80a3)))) (q (q (q (w 0x401a87fd017a 0x108c0708b2c806b 0x227c028c32f09b6 0x2ee01a88310002) (w 0x1d1c5e78d4302e5 0x2f632c802f0d6a 0x55414081f1109d 0x21bc05e850b0a56)) (q (w 0x133c02e80bb1142 0x20c44518001113e 0x227a05ec5a5006a 0x4c601a8001145e) (w 0xfe20a6c4cf1615 0x22c454b84db0b72 0x534451848903aa 0x2f444e8b910262))) (q (q (w 0xc45288ad025e 0xd44188001113e 0x229c05d88a10cb2 0x2eec44f40bd805e) (w 0xc45280011722 0x136c0d088b0825f 0x20c4000889f025e 0x4d424480bd006a)) (q (w 0x227c51780bb1142 0x213a097c0350002 0x38b40e385c917a2 0xfa43e587b90e2a) (w 0x355451b879713ca 0x133c33c85050262 0x5e409788a300ba 0x227c44c889d1722)))))))) (q (q (q (q (q (q (q (w 0x156401a88310002 0xc452802f114e 0x228a000c0bd0c0a 0x2f400080a51bb2) (w 0x645780bb1142 0xe409802f1e71 0xd647f8c471275 0x3ee202ec9cb122d)) (q (w 0x3ee2052cae1148e 0x2b8443440bb95c2 0x2b844ad40bd92c2 0x21a47cd894a825f) (w 0x2604667899b1e5e 0x2b84448826312fa 0x2f43a980bb025e 0x2b8442440bb8502))) (q (q (w 0xa642858f2e817b 0x1bf417790311296 0x1d5c4c0897d14da 0x4be4a9852f0ea6) (w 0x25b4097896110d1 0x254c4a08fd30352 0x98c0ef860515c2 0x2f405d8605111a)) (q (w 0x29605282470502 0x251c03284d905b9 0x2b3c51c810f176e 0x1f143e68703147a) (w 0xbc42ac859d0f9e 0x2b8449340bb81c2 0x1b0c81040a5814a 0x2f62778349091e)))) (q (q (q (w 0xa04070c7ab10d1 0x2f605280bd148e 0x172087ceff10b5 0x216477b87ab0502) (w 0x242202ec09f208a 0x10dc02e810f821e 0x29405e8fb9005e 0x1a6c7298a1a80bb)) (q (w 0x2052c4ef0fce 0xc7434d405d80ba 0x23c205ec66d12fe 0x4be000807100d6) (w 0x2f02098c16d0001 0x403c7e2416d890e 0x36c00041778de6 0x167438a40db8a4a))) (q (q (w 0x257c266840482f3 0x25aa0ccc57d005e 0x2dea0d0c9e51312 0x18ec59641ad866a) (w 0x7465708000838f 0x4b6683812d1e35 0x8ec39b89810089 0x87c22680458d9e)) (q (w 0x75e0008ae109fa 0x1984683844b2041 0x75c21d86c10c7e 0x80415b8dbe83c7) (w 0x1e40c480970bf2 0x84c1a1843105ca 0xbc65b88810366 0x339c2e98ae1043e))))) (q (q (q (q (w 0x1a5c00081e311d2 0x11204bc1d70d82 0x2b8410f8881055e 0x75c360869b0002) (w 0xe241e58172808b 0x5ec32980790bf2 0x6cc10980970012 0x220434b85d3008a)) (q (w 0x1b040f1802f196e 0x19b400081d715c2 0x25e14089ca808b 0x1b040eb812d008a) (w 0x4570810f0002 0x23a40878ae0808b 0x4b635a86550002 0x5520bdc2bf10b5))) (q (q (w 0x87c0bd80450102 0x149c54f891a8103 0x114492850b0102 0x1d2c4f8812d11f2) (w 0x20f2040c17b134a 0x246c27b84ef08ca 0x2040b984bf156e 0x1d143a58a2913e2)) (q (w 0x1144928881134a 0x2b840bd812d11f2 0x39c36e40458002 0x4b67718bc48103) (w 0x20aac045124d 0x634000416b82d6 0x5be0b7800082f7 0x63617883f3146d)))) (q (q (q (w 0x242a0c5c18b0001 0x268c34b41b3a04a 0x78e23787b883af 0x7b63558a0b1201) (w 0x31420f8c5f31c15 0xcdc2168de9034a 0x2694630874a834b 0x167c4a541f38a26)) (q (w 0x8be24690828403 0x2872027c48d009d 0x14ac05642318cda 0x13f454a423b8a52) (w 0x1ecc6ec88f08493 0x96e35f8df8849f 0x23c2130c19f0001 0xc4a139c7b3030e))) (q (q (w 0x9cc4488ab90b4a 0x2a41bb428f85c2 0x18bc1a385550432 0xe0c1d683af007a) (w 0xc641a484110926 0xbc363828f062e 0x1ecc12782731122 0xf617081b10356)) (q (w 0x26ec3d68ad903a1 0xeb43c5803d0fca 0xf64788319075e 0x1eca054ce1b011d) (w 0x224401e848519a2 0x21ea10cc2e10f6a 0x85c3fc80671c86 0x564619805b033e)))))) (q (q (q (q (q (w 0x224400087b3007a 0x12a43d6415985c2 0x11443c48ce71376 0x195435d8cd111d2) (w 0x8643c382d7083e 0xbc3e087b3007a 0xf60ac82e11122 0x1eb417080a71099)) (q (w 0xb9c619803d1bb6 0xf647881d10f66 0x331434b84ff0411 0x19b460583930ba6) (w 0x1b0432c8a9b15c2 0x6ac17387b31122 0x43d681b702b6 0xe4c1638b7482b3))) (q (q (w 0x6c432a8ccf13b2 0x224443f86c1036e 0x1ecc0ac87b5013e 0x11cc07941598f5a) (w 0x123c2488ae10b96 0xe4440986c1061e 0x1ecc0ac83850716 0x204c3d989e70f5a)) (q (w 0xe2c1c883850f5a 0xa9c1a140f382b2 0x3b7c33686550146 0x204c07987430032) (w 0xb9401e82e70f66 0x5641c283910716 0x54447840198f5a 0x1ecc3d680190f6a)))) (q (q (q (w 0x1bec25f846a8033 0xbc40738db91776 0x54677f885481e7 0x74400c815b8f16) (w 0x30620880c08033 0x7d20acc01502b1 0x16b41c3419f8d7a 0x6c632e87468357)) (q (w 0x1a20dbc48d16fd 0x413452840698cba 0x50e27a814283eb 0x381a104c02f1bcd) (w 0x2ee419742198062 0x9ce2d387dc849f 0xea2061c0c3096d 0xb6c66a428f911a))) (q (q (w 0xa9e2d38c528533 0x38f2154c5a116ed 0x196c0a742b18cb6 0x7660f481d8829f) (w 0x31a0e7c6b7039d 0x16f417f40c78d2a 0xace0e1871883d3 0x35ca0f3c63f03cd)) (q (w 0x156479e81790cf6 0x157c01a8001028a 0x25b47ad84270692 0x16742118e6b0f3e) (w 0x201ac2f1065e 0x85c0004145842a 0x84e109800082f3 0x2108c2110001))))) (q (q (q (q (w 0x1c4000407780ee 0x1ae035800080e3 0x2037c06f0001 0x5c400041898312) (w 0x1d603a800082e3 0x20cdc19b0001 0x167420b4001832a 0x3ee14880fa832b)) (q (w 0x2f1a00cc01911e1 0x5bc2bb42158986 0xbe41718592842f 0xb4617387b30bde) (w 0x1ecc0a88c830f15 0x1b1c6f0415191e2 0x1ecc07f88f108b2 0x378446742db807a))) (q (q (w 0xf416d87b30d8e 0x123c478403d91e2 0x17143b0403d807a 0xe0479983e909a2) (w 0x2cfc6e686d90dae 0x195435d88e90f12 0x3e846ad80e301aa 0x1d4416b821f1b7e)) (q (w 0xf43f282910f66 0x1ed401787c10032 0x196c168401982a2 0x56c00c88f0807b) (w 0x2ec200cc8f103a2 0x7c11e41518e9a 0x1fa00fc0e30216 0x21247c6807f852e)))) (q (q (q (w 0x221c83386d68217 0x51410981ba82b7 0x14e461283c0847b 0x51e0a38bd11672) (w 0x14e40a383e51ee1 0x1f0c5e886f90e1a 0x42a0a3c1090e06 0x242085c84909b6)) (q (w 0x122417640418082 0x173c186857a8123 0x257c14880e085a3 0x6fe2f481be81c3) (w 0x2c216bcce11f6d 0x2b2023c0b5008e 0xa3477740b189c2 0xb767538d8085b7))) (q (q (w 0xb7467a84e90fe9 0x1bc00c42df87f6 0x29c42e42e180ea 0xdd2171c93503a2) (w 0x5ec2cc42e780de 0x347c69842eb8672 0x156c0b886e285db 0xbb621682ec85df)) (q (w 0x2b8c26b82c10b69 0x146428b822118ba 0x30b404080e715ae 0x396c1ec40818522) (w 0x98c1d3830485f3 0x19b42e982310d2e 0x14a42758cd68463 0x17dc13a42ff8cba))))))) (q (q (q (q (q (q (w 0x2c0088158860b 0xc362f782ea82b3 0xc562fa8daf0c59 0x6218bc18b1f29) (w 0x360068013002e 0x21f2009c4f309c6 0x8f42b98ddb111e 0x283c68382770c8e)) (q (w 0x5e2e6867902b2 0x31c13bcfeb1bb5 0x56633c815902de 0x5162e881450c5d) (w 0x197429289ef1665 0x307455381ee8633 0x36d405841ef8bde 0x32058c31108ae))) (q (q (w 0x6147c343118802 0x1384060431d8702 0x149c00643438a9e 0x12341a18552868b) (w 0x149c290800c8687 0x15d20dbc1b70686 0x36da098c5db0262 0x390447f43438dae)) (q (w 0xd7640c8380868f 0x7040e4436394a6 0xda6118800c8393 0x2cc04380930159) (w 0x100c0564047808e 0x17aa023c047081a 0x174c00640939a42 0x2c6a17fc2ff06d7)))) (q (q (q (w 0x5bc1d2800d0802 0x4400c436f8d7e 0x335a005c0150016 0x19f482140118026) (w 0x33ca00ac4c309a2 0xbdc737438387ca 0xddc272826e870b 0x104c03b8bc10292)) (q (w 0x22a137c4870016 0x15ec2ba82e90c9e 0x1394075800c8117 0x35fc243800b09ea) (w 0xaaa075c5250d7e 0x2bd43d042ab8cda 0xe1e26689e51312 0x19cc1b280950159))) (q (q (w 0xe2e294800c812b 0x219a04ac88d0129 0x5c4204438d9dfe 0x10d406782e48723) (w 0xcd40d68b9d13a2 0x3b22067c4870976 0x9d400641ad8bfa 0x9d660586b70462)) (q (w 0x1d603780750079 0x1024172c17b0079 0xba40d0426984d2 0xe4e2ba82170b6e) (w 0x361c0dd822d0079 0x5bc5f58409062e 0xc3432d855b07da 0x149435c8010807b))))) (q (q (q (q (w 0x1afc62683688023 0xda61d78e10845b 0x35da13fc36d04fd 0x4840dd43a58bb2) (w 0x3e608980f88753 0xaaa089c22315bd 0x327c0bb42238d72 0x302c118838a82ef)) (q (w 0xaae32e86b7181a 0x2624076901f0d0d 0x9c1cf438b899a 0x26241c380ed0d0e) (w 0xa2c5ff4027899a 0xece35b8eb0873f 0x418c13a85f704c5 0x221c08443b58cba))) (q (q (w 0x21e400643c180f6 0xf1e2f786bf134e 0x1ae03580710f65 0x37a411d81a508e9) (w 0x120c446842d0cba 0x69661b836280e3 0xd8e774805308fd 0x1241e4c16f04c1)) (q (w 0x12619e847f00a6 0x3ea201bc171006d 0x32c51f80ad0bb2 0x156c33681b51ac2) (w 0x3c445b780b080a7 0x10b432e848113de 0x28d462840b18016 0x120c16e82df1432)))) (q (q (q (w 0xea2065c00b07f6 0x3c9c2ad83ed0316 0x8f418a41b58016 0xc642fa86a90cea) (w 0x1974240800f085a 0x36a16ec00b0d7e 0xb7616e80db8016 0x216202ac00b00a9)) (q (w 0xe8c6ed42df899a 0x5f6110817c862b 0x13041ae8515028d 0x27c417a41478996) (w 0x8863ab875b0dfa 0x88416982db028d 0x36e20a3c0e702fa 0x14e416dc7c30e06))) (q (q (w 0xcf61ae8b388633 0x2b8a1d1c0e702fa 0xf945e2835d1dc6 0x3d7c79943a981ce) (w 0x1d743818aef0782 0x14e464a87c300c2 0x142c0b943c181ce 0x39c4c283f10782)) (q (w 0x261415f88630016 0x51c43443c181ce 0x12fc03d83c112a6 0xe3425f83c119c2) (w 0x87c04b8e9c828f 0xafc3c68856812f 0x130419e4097812e 0x5f6073817d0996)))))) (q (q (q (q (q (w 0xf9443485150631 0x25c670895302fa 0x25e0a3807b097e 0x25c481878d12b5) (w 0xbfc4dd4097828e 0x51e00586c11816 0x25e25f80971f5a 0x19748088ccf0e49)) (q (w 0xfcc537417d8016 0xbfe48288271f46 0x25c48b84bf02f9 0x37047718f608633) (w 0x1f0c3ae8db70582 0x1ebc3b788690706 0x19e474b84df0f52 0x256c4778953023e))) (q (q (w 0xd0a19ec0970632 0x26144c080d50ea6 0xd0e15f821f04a6 0x14e2ad902f00a5) (w 0x1e6403080650685 0x24144ad88ef12a6 0x8021a1c86900e2 0x10b41a18fd300a6)) (q (w 0x1c4482865d12b6 0xcf41ca839d0e4a 0x245c038890507e2 0x14e18c895b012e) (w 0x14e43e1874d1f09 0x1c44ad890507e2 0x25c02984a1122e 0x12fc0a340538632)))) (q (q (q (w 0xd445a2414780a6 0x3efc29c85e70f86 0x1ad448a88f707e2 0x16dc28582811bae) (w 0x26ec0b989cb0d6a 0x51c18cc00b0cb2 0xcf625f809700a6 0x2bfc11d83af1375)) (q (w 0x51c19e800b2006 0x36aa19ec4bf00a6 0x101448a859f0762 0x51c19e882f08be) (w 0x1064029c09700a6 0x5cc294836a812f 0x51e0058c0b1376 0x177c1a5433d897e))) (q (q (w 0x272c35a823b017a 0x196401789bb02e6 0x12fc19e80bd8016 0x2f2029c053012e) (w 0x32dc0614097828e 0x14c07040bd801a 0x1e040ae8c5c8187 0x1d6c37e89f1201e)) (q (w 0x3861488d930eae 0xc7c0df875f03d1 0xb54105835d1e52 0x1ef43ae8a6d0fde) (w 0x57615d87c30f76 0x2e94433888910ad 0x344801850b0522 0x8ea0f4c00b1902))))) (q (q (q (q (w 0x2bfc0f4833d8602 0x7a600584bf2006 0x7a4483888912b9 0x320428580d1067a) (w 0x2c25f900315fe 0x3840ae853883d3 0x5762cf83f10522 0xd742f586e114a5)) (q (w 0x38428a82c10576 0x3862cf83f102ba 0xae4105802512a1 0xb541288a830592) (w 0x1d743a68aef1b26 0xb7a012c21f0522 0x14c06180a703d2 0x5740f487d682bb))) (q (q (w 0x40a0aec0c300a6 0x30c0ae84cd1906 0x2c1455d87d683d3 0x30c0ae81e90c0a) (w 0x3eac11d405380a6 0x2c33681730d6a 0x10b433686b503ae 0xaec1d440c3890a)) (q (w 0x5761f283a30582 0x1b0455d8dd91215 0x242c24481d483af 0x12fc0eb86590186) (w 0x214409a40c380a6 0x102c12d41358d8e 0x12240488135001a 0x4d6641890b0123)))) (q (q (q (w 0x400c29282e311ad 0x79c10441d58016 0x14942a580c11b5e 0x1224060c6bd033e) (w 0x4d401781d51216 0x168c02984bf0186 0xbc06040c380a6 0x30c048c0910912)) (q (w 0x25c46b40c1897e 0x2d6418080bc812f 0xd8407f82ed1b4e 0x12146408d67079a) (w 0x1964017842d15fe 0x2f4048890a817b 0x20fc26d8096817b 0x12fc05e8091097e))) (q (q (w 0x115a048c0c100a6 0x14944f782dd0f7e 0x12fc48b842d0902 0x14e0488053126a) (w 0x2ac02380830031 0x3eb402940478292 0x14e04884190122 0x20e3df8c2b0031)) (q (w 0x34841b681dd1425 0x19ac2df8a3d0fde 0x1edc3de86310cd2 0x2adc4c58a7f0ec2) (w 0x23bc4a9890507e2 0x25e18d83d48123 0x32055ca5f1ac5 0x57205ec4fb09d2))))))))) (q (q (q (q (q (q (q (q (w 0xb6c5f7853b17a2 0x302c730817c8183 0x3fe00581ba8187 0xaba09ac00b06c9) (w 0x2c12f415d8016 0x6ee005826282fb 0x20020eac00b175d 0x2c7e141d78016)) (q (w 0x79e005821a83bb 0xd3a0f4c00b1eb9 0x2c1a942098016 0x96e0058fce8437) (w 0x335a12fc00b2021 0x2c0e742638016 0x5ce0058172839f 0x8c2063c00b018d))) (q (q (w 0x2c11e42318016 0x7be00581ee847b 0x9d2067c00b019d 0x2c01e42758016) (w 0x460058010807b 0xaaa116c00b0459 0x2c1da42ab8016 0x12e174804a8017)) (q (w 0x3fa157c3df20b9 0x17f407f42bb8bee 0xb6e073876a8583 0x1b9216ec76b1229) (w 0x72431d871702ce 0x11143f7844102b6 0x1841aa8aef13ca 0xbcc3e187b90f7a)))) (q (q (q (w 0x2adc58a82d905e2 0x56e16e83f1146e 0xe3416e416780a6 0x8fc242805302ce) (w 0x179c1408bec82cf 0x14ac15b8a73059e 0x9243ae87ef16ea 0x2adc18c87c30f7a)) (q (w 0x243c2cf86590d6a 0x72648a83f1005e 0x8de73382371cb9 0x18c469082b305a9) (w 0x3d244c58a7f0152 0x28f41cf82370522 0x1ee43db875d1312 0xbc4878ab70f86))) (q (q (w 0xfc4073891111a2 0x724124c919046f 0x59c75b80e7122a 0x59e11f848500a6) (w 0x233402980c110ad 0x121447b890311fe 0x7da060c167047e 0x8fc0608489090a)) (q (w 0x3040af823e8183 0x1c8c0cb8c5e82cf 0x1dac1488cad01c6 0x25ea0cbc945129a) (w 0x3da408ac1150636 0x1dac068845905d2 0x10b455b87bb14da 0xbc2af81970b3e))))) (q (q (q (q (w 0x246411b876a832f 0x1a4029819705b6 0x59c11f802f0182 0x167c2d08938832f) (w 0x31ec17481148393 0x29b43b580d108b2 0x1a42168ab70f76 0x922034c02f0392)) (q (w 0x65c034815b01ce 0x59c060823f00a6 0x4563d5886680d3 0x65e4ae815b8522) (w 0x215a034c16700d2 0x8de14881c98f56 0x8fc060815f120e 0x3724171406980d2))) (q (q (w 0x1a40b388d7047e 0x242a034c23f0182 0x13b400640c183f2 0x59e03b8f5282bf) (w 0x103c6e3833d08a9 0x1eac43540cb8196 0x2d642078249900e 0xace2458dab07f6)) (q (w 0x15ec285817104b5 0x3d2430785b70a6e 0x1d543dc880f05aa 0xacc1648b0715de) (w 0x2d64068840f100e 0x122c6d58e33060e 0x122c065417187f6 0x924065c42d07f6)))) (q (q (q (w 0x24e2124c48b1b56 0x17ac30485370b0a 0x3d243068bc50b72 0xaf440782d50e56) (w 0x16b431886690cd6 0x2bbc3aa87b90fa6 0xb2458380ab155a 0x2ae656807b043e)) (q (w 0x202c420804b1085 0x92405580d101be 0x32c403802f02e2 0x20fa025c48b1b56) (w 0x32c02580ab8dd2 0x2b64081404b9d96 0x122c6d580cb8fae 0x30449b40df8096))) (q (q (w 0x122c6d58ecb01be 0x8fc03480530096 0x1a42458dab032e 0x2c241a5404b847e) (w 0xecc0cd857a80d3 0x303451983a7075a 0x73c2fb815d00d2 0x19640a38fed0b9a)) (q (w 0x2532034cc830a5e 0x3b0a060c90f15b2 0x87c48c88590522 0x320c03480ca81bf) (w 0x243c07381c480d3 0x3ca065c8fd1272 0x3bfc42b885f0b3a 0x302c0a380cb02ae)))))) (q (q (q (q (q (w 0x2eea065c02f0d76 0x37c0738ad90d62 0x12c64180690196 0x7da029c053047e) (w 0x12c0298c831bb2 0x8fc02587fb047e 0x167c26a80908097 0x3547504053920a)) (q (w 0x42400f810d1f2e 0x25b43818aef0fd6 0xe841ce8c1f0f9e 0x36c41ad4069843e) (w 0x1a474b84a50946 0x1564819832f043e 0xaf409640698e86 0x87c4c286dd18da))) (q (q (w 0x3ce7508c628197 0x16ec29d8d1b0f86 0x3548068381178a 0x30fa065c0cb01c6) (w 0x31946e68381201a 0x3ee07d8108825b 0x28941c08061201a 0x51e19081291b9a)) (q (w 0x8cc29c8ab31aad 0x18f43db8109046a 0x25f43ae870312da 0x128c1ad87a70f3e) (w 0x3f1c2ac8e97094a 0x2bbc00f4157930e 0x10ac3e18eeb0e06 0x344429a863b0852)))) (q (q (q (w 0x25a200fc15711ce 0x1cdc193897d1cd2 0xcbc1488aa90ade 0x378c4b38cfe82af) (w 0x18bc6fe8f7e82bb 0x4d20b8c5d70c52 0x17ec50986b303be 0x1aca09ac65b0772)) (q (w 0x204c33981190582 0x196c4a988ef026a 0x4d62a188688233 0x3f720cbc6b71785) (w 0x13bc7dc41c58bf6 0x7de37c8d78839f 0x3a942f388651af1 0xc842cf82b50a16))) (q (q (w 0xbc1ff88608467 0x41144a442338466 0x8fc022802f0466 0xc8423042338096) (w 0x210c42382358b3e 0x8fc0258045005e 0xa2437342338466 0x9547f881830efa)) (q (w 0x9147e389810f86 0x87c6bc86f90e06 0x23fc47e89031072 0x1140178233119a) (w 0x7da119c23f0096 0x19b435a86551792 0x167c017892d0642 0x24cc47d892d107e))))) (q (q (q (q (w 0xbc02580450466 0x78c03e41f7847e 0x2494367892907e2 0x40b44a641e38096) (w 0x78c11f802f208a 0x38441541e383ee 0x4a41488ad91316 0x210c1908845106a)) (q (w 0x8fc025883d005e 0x7dc0f1884b108e 0x23e47d88d248253 0x20e426a829d0096) (w 0x4a60fb8129120e 0x20fc01790451259 0x8fc02588fb1236 0x2f840fd41298252))) (q (q (w 0x78e474863f0c86 0x17ac78586330d01 0x1f0c40782bd193a 0x284407180d50f4e) (w 0x3ec01286191ab6 0x12446d5884b100e 0x20d4558883b1f8e 0x211c0178843108a)) (q (w 0x12c41e8129047e 0x284a055c0ab0e86 0xa6c0c187f3037e 0x135c263867d0516) (w 0x2cc42b78b251f12 0x167c1908423043e 0x27742478daa81f7 0x8fc025852f11ae)))) (q (q (q (w 0x20aa055c7430156 0x2ac14881298f56 0x11449440ab8e86 0xa043d58860808b) (w 0x253427e802f1396 0x84413041bf805e 0x6fa0f3c1e703ef 0x2ac0258045046a)) (q (w 0xa040e441fb847e 0x2ac27e81fb1396 0xa047c841c9847e 0x13f40e489cb03f7) (w 0x6fa0e4c23f0156 0x2ac02580451a3a 0x8fc0e488d7120e 0x14341be801e8393))) (q (q (w 0x166c03480cb003f 0x316062823e80d3 0xde451d864d16f1 0x250a119c491060e) (w 0xe4037823300d2 0x12441a4832f1332 0x235c7e3895700f6 0x166c81980ca80d3)) (q (w 0xf7480b40cb9f8e 0x86406887bf18da 0x32a10cc491060e 0x13ec10c8943003e) (w 0x255c46b8069097e 0x7241a4807b018a 0x12c02281bf065e 0x28200fc23f0156))))))) (q (q (q (q (q (q (w 0x2162034c9cb0502 0x246403484bf1fee 0x12c11f8045065e 0x114197801f1216) (w 0x45200fc04b047e 0x13f44ae89cb0502 0x2ac197891512ba 0x8fc00f804b008a)) (q (w 0x294099843c803f 0x15c403581e680d3 0x15547d588cf083a 0x18fc32189c102a6) (w 0x77433281330312 0x13dc0f180691d8e 0x1efc2478adb0d86 0x8fc46580ab1e62))) (q (q (w 0xe941a24069803e 0x23dc02e819f02e6 0x2842498daa8143 0x7c46580ab09ee) (w 0x8fc022832f00d2 0xccc207401f8096 0xb841198375182a 0x1244017830700ae)) (q (w 0x1a6025885a80af 0x10ec034850f01c1 0xbc48f892111aa 0x12c47c898b047e) (w 0x216a034c01f0522 0x262c034808f01c2 0x2354490891f11f2 0xa4421d823f005e)))) (q (q (q (w 0x4032034c04b003e 0xa447d08ffd1a02 0x2960ba823e8143 0xd1a062c0690a26) (w 0x51a065c1ab136a 0xfc44c580cb10a6 0x144c00f82910b3e 0x1a4062851310ae)) (q (w 0x251409688fc818b 0x1a411f802f11c2 0xa44062808f0256 0x406c50b408f803e) (w 0x1e9c3e180e301aa 0x32e14880251f42 0x23c67782b511fe 0x1a600f8069018a))) (q (q (w 0x58c593858705f5 0x1f644078f1d1e92 0x16e42c181610f9e 0x247401285590b36) (w 0xbc0258921123e 0x9603d8291047e 0x23e3be80a10701 0x23a050c0a710c1)) (q (w 0x1434148812b00f6 0x354079408f8a22 0x203c0c2820d01c6 0x24ec3e88ac5019a) (w 0x169c2d685a90356 0x32a062c07b0522 0x284062808f811e 0xd2402b807b004a))))) (q (q (q (q (w 0x8fc017804b00d2 0x7c21d86790156 0x9600f82911f22 0x3734402900d2001) (w 0x15e10f8971167e 0x9600f802502b5 0x1a626883e914e1 0x16a40d58b191005)) (q (w 0x8fc83e80248143 0x2ae060892c804b 0x2ac48888d1011d 0x12c17e802f0cf2) (w 0x8fc00f8ad9004a 0x135c77f8156811f 0x2172055c1f9098e 0x2364497890b0102))) (q (q (w 0x9402582fd011e 0x22fc499408f803e 0x23c012801f0cf2 0x1e7c1d580fa811f) (w 0xc84211846700f6 0x9408740c181ce 0x9408140c58096 0x20443040cb803e)) (q (w 0x20601788e1128a 0x1ec05580c111fd 0x8fc06580810a5e 0x206062801f011e) (w 0x1ec39b87f702ad 0xa4410f8aa90f56 0x7e426384d70846 0x8fc2d280808157)))) (q (q (q (w 0x2e3c2b74081811e 0x2454148802f1292 0x7c0258925004a 0x8fc2d2823f0102) (w 0x324022401f811e 0x1f0a012c23f0096 0x327c2858a7f02a2 0xe0402b84d107d2)) (q (w 0x15e1908dcd1ab6 0x28a040c2bf10c1 0x210c047c28109fa 0x10dc04081110372) (w 0x8fc017804b129a 0x389c0064081803e 0x17d40de89570ce6 0x1abc0ea8d490d5a))) (q (q (w 0xaf4285850d0a22 0x26144b882b70572 0x9411f807b003e 0x13f40fd869a8147) (w 0x28c46b883f0cda 0x9404090450642 0x3d3c09440c1847e 0x2a741c440c5908a)) (q (w 0x97c2fb82130a16 0x1b5c06284fd03d2 0xc8410f8259167e 0x19b411f8025208a) (w 0x2b0442e40c5803e 0x20fc27e825f0a16 0x4114190801f018a 0x144c56040c5804a)))))) (q (q (q (q (q (w 0x35406288d710d6 0xc8403d80c101c6 0x306012823f0102 0x302062c4a71231) (w 0x12c1a480c50caa 0x23c41c40c1847e 0xd344ca81110372 0x7c32a8cd111d2)) (q (w 0x3a34509408f847e 0x65c1ad8f5f0a16 0x28a44be875b0f86 0xc9c15b82b9057a) (w 0x1bec37c87010e06 0x7c08480a3130a 0x8fc32a802500f6 0x1ccc04e810c8147))) (q (q (w 0xa0c560804303ca 0x7cc65f86f9051a 0x6cc15f8f031d86 0x28c07180d510b2) (w 0x23c48c89111216 0x7c30280810182 0x22f2021c025043e 0x284407859d15de)) (q (w 0x403402b81a30356 0x29c0528321167e 0xa44012821f00f6 0x83a02bc23f0caa) (w 0x378c4c785ed0306 0x1be439b87d50596 0x269437a87490ea6 0x87c59f83211e66)))) (q (q (q (w 0x1d4c7a682388103 0xafc3a289811452 0x1cc4040885d1036 0x181459f83670dae) (w 0x24bc06a80e3043e 0x7c57c8057125a 0x8fc017802500f6 0x23a411b40578522)) (q (w 0x37c11f80570caa 0x2702021c0430cf2 0x3bda02bce1709de 0x15c21b8017208a) (w 0xbc025805d0b9a 0xd24012823f003e 0x8fc0c3801e802f 0x1cdc0ce82ca8097))) (q (q (w 0x2045ae86f50ea6 0x3541b386d70e62 0x181459f8fa101c6 0xc844888291043e) (w 0x5c46b804b121e 0x8fc017807b003e 0x5e01280430a5e 0x12c47b85a5047d)) (q (w 0x2b4a00bc043002e 0x1cfc3fb8f890156 0x108c10f8aa90e6e 0x1ec1978ad901ce) (w 0x8fc35d8025002e 0x313c37a4017803e 0xc94030835e803f 0x18541f0835c804b))))) (q (q (q (q (w 0x102c188402f8c26 0x12e268903e8087 0x17941c784e102bd 0xc2400c40578062) (w 0x12341708d47175a 0x5e451a814a8103 0x2041c7800d036e 0x269c35f8add091a)) (q (w 0x7bc6c440318062 0x23e0fa8df68103 0xf1c20085270101 0x91c6cd40818d7e) (w 0x5c089409d802e 0x85c7b480ff0143 0x156c1f68bbf062e 0x2f52051c0170cbe))) (q (q (w 0x196c17781b50862 0x29600b903b1e42 0x29e0bd8b8304c1 0xac241833705cd) (w 0x3582015c017060e 0x5c01f83e70d1e 0x30600b81d08157 0x2c4ad40c592be)) (q (w 0x7da064c0170182 0x6243cc882700b6 0x2a8417480ff138e 0x9741e882290106) (w 0x304015890509fa 0x5c0b783e70c0a 0x4240938ab68107 0x260438089f10ea6)))) (q (q (q (w 0x32e15f881b0e96 0x5bc0c9821d10d2 0x19b410080831092 0xac064890507e2) (w 0x9fa066c0170182 0x134c26286ff0fde 0x424112820b040e 0xafc0658b3918da)) (q (w 0x34443480d587e2 0x157c0418849019a 0x252c33683f100f6 0x241406280c90402) (w 0x3082041c02b0182 0x28f45368d21004a 0x1d4c3ab84d3098a 0x2584391863901ba))) (q (q (w 0xfc415f80cb01aa 0xa04123884910d2 0x157c4a582010106 0xac482895300f6) (w 0x5c06280c10192 0x3fc0d688f0804b 0xbbc0908b170156 0x1974012855b1a5a)) (q (w 0x3040b780c5085a 0x15449a4025802e 0x9606280c1004a 0x418c0b8822b0479) (w 0x5c01485cd0d6e 0xac09a895a8057 0xa4482852f0936 0x5c4af8025124e)))))))) (q (q (q (q (q (q (w 0x1d4c37c90068057 0x8041909033003e 0x266c0ef8f2f1296 0xe940dd884912b6) (w 0x291c35c82231ad6 0x254c015893509de 0x249c014890511de 0x74400b895f004a)) (q (w 0xda42bb4025802e 0x5bc01286791a5a 0x1241b1402b802e 0xdc1e480b711e2) (w 0x16c0308fa3000a 0x10ec08681092062 0x10b4014890500f6 0x974114823d0146))) (q (q (w 0xde00b816f1092 0x85480781831dc9 0x327c03d8b3b12c2 0x26043ad87c310d2) (w 0x12637c87010e06 0x24144a98a11006e 0x1974051894b0052 0x940b782d10e4a)) (q (w 0x3b0459d4037802e 0x9414b817f10d2 0x3e8c0bc83c88107 0x434051c01700b6) (w 0xa44ad80370106 0xaf41394083802e 0x1a1c1678c9f0572 0xeec4c4875b0f86)))) (q (q (q (w 0x20c37d87010e06 0x157c01b84d5052e 0x256c0148905004a 0x2ada01bc935002e) (w 0xa543f789f1002a 0x206c76187490e96 0x21a400ac3f100f6 0x40c40308005044e)) (q (w 0x1ec21d810d0212 0x284401489050402 0x252c0128935006e 0x252c5088049002e) (w 0x24d4014890512a6 0x1baa024c017004a 0x3da411d85e31612 0x34b48178217075e))) (q (q (w 0x5bc01286790ab6 0xa5c0484083802e 0x8044a5804909aa 0x181433c86c90106) (w 0xa44828037004a 0x258201bc017126a 0x21a425f8ec314d2 0x14944f78f110436)) (q (w 0x10b401282970cba 0xdc07788490902 0x1201bc017124e 0x3dbc7da8c6500ca) (w 0x5c03d851312ea 0x24d4482843b10d2 0x1a41dd8a128093 0x5fc0c180a3021a))))) (q (q (q (q (w 0x28444a9807b0b12 0x24141908dcd1ab6 0x3b740e1868680d3 0x1f0c3dc875d1312) (w 0xd5c069807d03d6 0x1ec08690310212 0x1f614b84d51422 0x1f0c3438c9f054d)) (q (w 0x1bec38183bb1312 0x135414b806900fa 0x2944a583210092 0x254c03d855f12b6) (w 0xdc0128dcd1ab6 0x5c49a8029120a 0x1edc64f90088093 0xad4285801f0ee6))) (q (q (w 0x1ec100894b0642 0x23c200fc3f112a6 0x178c1f381d3014e 0x196c0158217075e) (w 0x7c2ad8d2d05de 0x157c02486050d92 0x5bc01286790876 0x24d40148037120a)) (q (w 0x2246f1401f802e 0x360c4348827057e 0x12648284f11336 0x315c034c6f514c1) (w 0x9448283210092 0xb446708029006e 0x12600b801f02de 0x7c02480811295)))) (q (q (q (w 0x2ecc54982f8803f 0x43481881090dbe 0x1bd403486f9052a 0x1261908a1100f6) (w 0x254c012843b19c2 0xc842c481832066 0x7c4ad8201006e 0x5c4a58029120a)) (q (w 0x28f4049868080fb 0x1be431986370852 0x284403d81091642 0x72a041c2970642) (w 0x82c14f85bf024a 0x2f9c38b872902d2 0x6a44c4808301ba 0x16240c1807d052e))) (q (q (w 0x8044a590330642 0x24144a9807b0abe 0x7c508895b0052 0xde00b8037004a) (w 0xfd410685e71c09 0x43441385990dfe 0x98402d806b009a 0xf9c0e9828f02f6)) (q (w 0x85c2db83af0bc6 0xdc2ad8d2d0056 0x24140b780250cf2 0x5c00f895b0052) (w 0x1f0c7838278803f 0x4343cc870305d2 0x30400f4025802e 0xf1432780f8803f)))))) (q (q (q (w 0xe441724029802e 0x173412383148057 0x245c25f84cd12be 0xde00b816f003e) (w 0x27944c48af10115 0x6145ad404d802e 0x2f641c082051f0e 0xef415f8bd11422)) (q (w 0x21a4035c53517e6 0x7c48b895307de 0x241401e894b006e 0x1d1203ec01712b6) (w 0x2cec1cd83970342 0xf240bf886900d6 0x1f44138ccb02f2 0x254c482803d1296))) (q (w 0x245c5f9895b006e 0x284a03ec017003e 0xeec61b8981181e 0x8845e882d30df2) (w 0x2fcc1de82bf05ea 0x21a4041cc9f0a6a 0x254c00f891700fa 0x3ec95b006e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1368229),(1,119860593524838),(2,207993875794555023565875363844),(5,1139543212245573684),(6,14631420108),(7,123709488275657),(8,1139545960756207822),(9,139103322218702),(10,2535581006341209075084376244895775),(11,53),(12,9798992004),(15,1876181),(16,194069977014277),(18,532378597985354064047905513480),(19,8458074323586180646774985300869164),(20,1085493415888789652),(21,1040457421494214802),(23,500914421684394363645333125108622640562234),(24,9298244507668504551625),(25,8449626715836416032917),(26,463926292795531337),(27,9150670553974752157789),(30,1085494519158874164),(31,12013690932),(32,9961593105865477586959),(33,132506252427473),(34,136903559970902),(35,4868335443788174236634706569470088),(36,20771337624599242919933679783236567046),(37,123315045764145496264917058),(38,1032511210703894517567466471509),(39,1013427027636887699),(40,5839167517),(41,614078710388724329625340575773),(42,139103322169557),(43,9298244504369768341705),(44,563003285440167956),(46,1139536065151549513),(52,47833453936700),(53,3925101314736192273593795339505813465583861791),(54,8523332621290379026567),(55,13490004103),(56,1139542661550219465),(57,1080987619922878612),(58,127007083085961),(59,13490069641),(60,117112150016204),(61,67),(62,871584749507039740165280768066),(63,563000536660680724),(64,132506655170785),(65,7139717697535322636814029878214687),(70,82209870648138246358401032),(71,5071159541033579993124540886704262),(74,9261346501074493776015),(75,999917329071652935),(76,16040190086),(78,1139548160517644445),(79,16979255381),(80,1108009767845683387),(84,1711436584387829820),(86,131956026753228),(88,72544072586071780674412596),(93,883921228384465493431780130845),(94,121510330744989),(95,13134550210374361554989),(96,249),(97,1139547061341577429),(99,76473450416678704055296052),(101,4169401049957743714333),(103,127008694264009),(109,132506655138007),(117,1085491219684466845),(118,15385147560759206117436),(119,1013428127953821748),(120,86321663205428),(122,117107988783156),(123,86321663090740),(124,8449410521610939695156),(126,117107988668468),(127,12483674284),(130,1842040974185308206),(133,136349911851093),(139,9224371956933029240979),(140,2765606862415047181750434169456475028956069932),(141,9335133491666540486857),(142,77380329334410899170222226),(144,1108009767241474100),(147,1441203012210237461),(149,563012082338471996),(151,136349240926345),(152,139103590695085),(156,64382863906313925882445969),(159,309517050156031031480077008927),(161,8302034751047588880529),(162,1153054011127627949),(166,34155733455309678903009300),(167,619039843300095640392799936662),(170,16980295766),(172,633901773564567415396318699572),(174,53332622778385),(178,594279228978089160663209410695),(179,1013428676904648849),(181,11611185204),(182,68010268698601747129802897),(183,15369281588),(187,58488567378209362339718681320772435999),(188,16174686353),(189,15503515783),(190,103915527053364),(192,125732454690528032190963780),(196,11745419399),(197,15503581351),(198,30528956027997586175721489),(199,37783101282031966075134025),(200,1139542661952815261),(201,846774597487591476),(202,5192923331759506196561926157836317),(204,1135034113918247005),(205,1450149),(210,6490680592334421399955598320615455),(211,4612172460519766794271),(215,12684795956),(216,1153053461439013079),(219,1153045213960806560),(221,139100905914420),(226,127007486189734),(227,50583239548948),(230,4612194983465907298377),(231,1139547060267884758),(235,9335065928324669931654),(236,4169432588350818476071),(237,130302598029444),(246,96723511428171236214948045),(247,9445863501752415559888),(248,8892371093252916764838),(255,72240992360238507778736264),(256,1117019159009239113),(260,9445872508950931685428),(264,11879702673),(265,16174686383),(272,97020208170713515693719583),(273,139103321694260),(276,842263300809064500),(278,9335160519311618687028),(279,1013427027636887685),(280,9445872511701120294964),(285,131956362371276),(286,16174760113),(288,4612194980716322824221),(289,2535563671855448907461400188731396),(291,139100905775156),(293,9445872513898733871156),(294,262474421304599456974683562005),(295,53332153114655),(296,170431214927919),(302,117108525670452),(304,96768164659336),(305,1153060609338360028),(307,20804247611),(308,8523427204579470901394),(310,9335169512216416821300),(311,8302034750497564631185),(312,4649875533854591027643909413584288548213080108),(314,9335160519312491077684),(315,9445872508951535780004),(318,508960090381336593),(332,30830781623002576042762246),(336,307041168527758110209454997532),(337,4624934147632914851794180778467380),(338,8412688192242478899252),(340,126035128889805807785943100),(341,1139543211305844788),(342,8117535783463565893684),(343,99135754595091017147949124),(344,8523413693230765883526),(349,132507191689388),(358,14020966716627682312237),(363,136347831337020),(368,13490077833),(373,130857387499655),(383,5030582340310521850520689634451550),(386,1153054010456596655),(389,968391031362986036),(390,132506654941319),(391,1153060607123234868),(393,954875284611965060),(395,1108018014988288175),(398,2150190460839137092419281716830229),(405,1153060607727394868),(406,6653437518339196800118881595760708),(407,8322211925),(413,1085494518219399334),(415,1031448572971753524),(430,279806488733480985624857493553),(439,8892362091552361021492),(440,21542256671),(448,15053020595190753755202),(449,1585329197751590943),(450,107598567378292548068614221),(451,15385147560759206051860),(453,8458666062854410707669097753575468),(457,1032511212105847067167379071028),(460,436899747228794911),(475,138554371768461),(477,154489773064237),(479,886464203882927368394676707396),(488,9335020892328060756020),(492,1787969188669833225),(493,1085491219952541841),(502,1085494519158644788),(509,118211795869897),(514,14227914836),(525,986406529182875782),(547,1032479775533247784055673954340),(568,2150175606465101724096830399414301),(602,77380550699847784177729740),(622,139103724904655),(674,29058449439),(691,8486484176836352336015),(708,468430991934406694),(716,130857387475110),(729,4612194980717128228937),(753,1135039063399170220),(757,309519165997544756919495245870),(768,2924897),(779,4169459615996366520368),(837,9076816019291618295955),(872,1787965337157812228),(875,1823994134176776196),(879,1783483730447679532),(887,3350799),(888,3481873),(890,227054990180414),(894,3449113),(896,3514649),(897,3547417),(902,3383583),(903,3514655),(916,1819512527466643500),(917,1842030525603495980),(918,1711436586065633325),(919,33853833920188962826453008),(922,1117016417478754461),(928,138552828133500),(934,3547447),(935,3221479432),(942,3547457),(945,56826647007790112698964401252653916166),(947,1711436585126076507),(955,4612194980716322824209),(956,3481929),(957,13245230663270069223432),(972,468418346611146760),(976,12544348973407935283220),(978,623994323798635252136325742724),(995,126034501659974905484714052),(1005,29058736145),(1015,3481969),(1035,1013427027905683604),(1037,20804157471),(1046,77380144799410671918325920),(1051,12545047024752906108933),(1083,127243353552982407905656876),(1093,123710025072775),(1097,8301940153461960220805),(1131,138555176222816),(1194,37783101282031965672456265),(1196,881501563393400308432514744324),(1200,21475328031),(1204,188022797295701),(1206,3416421),(1214,3383639),(1216,3383607),(1220,3416445),(1228,66498890031621679220834417),(1229,136354543165644),(1235,132506655138011),(1246,121501739630612),(1251,508963937397014545),(1252,262472003637517751443241058334),(1264,138554573168781),(1265,126034354072506568654004260),(1266,3416405),(1272,3514721),(1278,62127306424337),(1282,2941257),(1288,1024059),(1299,972890232944377992),(1307,3579082728199984545812),(1310,3383655),(1315,139103322153148),(1317,77380550699847784177729733),(1319,14020088513050473963612),(1326,3121509),(1329,563003283762044957),(1330,1237125),(1333,76473413554725100480798930),(1334,3449161),(1338,188022595969055),(1346,262473514794756239832910438404),(1351,1032479775865302696978226421780),(1352,3514711),(1357,9335160511064878801074),(1362,436900847075967036),(1371,1585329197751697481),(1374,391859901523542054),(1377,563017030878871612),(1379,423386199231971366),(1380,4161060884),(1382,1711436586065731629),(1401,31435650392705809278074888),(1408,34155881083315910609543238),(1412,1564845),(1422,12544222866021097775177),(1425,47834460635156),(1426,391858252256002086),(1430,50583239802900),(1434,34088887156744),(1436,4161142804),(1437,20804059167),(1438,23018651679),(1441,175930249445405),(1453,4161142822),(1457,1878069772278399068),(1474,986407079945412756),(1483,9445818464106471563440),(1487,13208337187768912715823),(1496,1396256638483808379),(1498,14610330271413866733612),(1503,1085494519158989007),(1505,1153060609338359998),(1509,20804255763),(1510,1531277205727518788),(1512,1585320401255964703),(1513,18791178259),(1516,50583239639060),(1527,1585329197751640141),(1528,1950110319858933786),(1541,139104395911375),(1543,20804149295),(1545,14020088501504192159789),(1547,208915598639163),(1548,108202698242201286787850313),(1549,108211847831768195333365839),(1552,20605184100368234123130393486312914948),(1556,1085494518957662409),(1561,108312969494662),(1563,175930249535519),(1564,1288056434617212954),(1568,1026937276494618756),(1570,175925014814737),(1573,623989487689483388551901184148),(1580,9150670546281929711751),(1582,4161241108),(1590,53332488618004),(1595,9076798002144061571218),(1599,2941239),(1602,2550390792),(1605,111225787599528250737033264),(1607,53332018708509),(1609,1585335794821480477),(1611,77380144799411771899355281),(1615,1585335794821341257),(1616,176477925204030),(1622,68727060791341),(1627,15436906723),(1636,4624924243810295344893577338617988),(1637,136352931848208),(1644,18791079943),(1648,2031679),(1649,107599010100150317097787465),(1651,1067478469435760772),(1652,1878069770868924493),(1654,51509735027119074660946957828498800644),(1656,175930249420817),(1664,21542658055),(1680,13208377720165357969481),(1686,129757876101284),(1696,2535563671855448907461402672087084),(1704,9445818463006959935664),(1710,1711543788650594349),(1726,21475229727),(1731,127008761307337),(1733,1071983720075550921),(1742,479138343962291101425352960164701283926060),(1759,4161241138),(1765,1080994217999245484),(1769,51679126953991),(1770,51680402202650),(1772,136905372737751),(1777,18791079953),(1786,68010268680581851062206621),(1787,75566055071188231870718099),(1793,139104194666711),(1797,1071983719337238694),(1802,132506654916774),(1807,227055460081726),(1812,1139534415615606868),(1818,123314344747336099095494722),(1820,1585320401322975249),(1845,1540287703248683081),(1848,13134590742770001485897),(1861,1022438075987951764),(1866,30830043577577798159613956),(1872,21763099804354644795244548),(1873,1319590975911280644),(1878,2150158270771006118231380328521732),(1879,175929444253713),(1901,1315079681447600149),(1909,262474421489161483201370275844),(1912,1441220607819104301),(1914,1585320400853246025),(1917,32040297616812779986280454),(1921,227055661408287),(1924,139103322169534),(1932,1139543212245655772),(1934,208915598770235),(1938,32038969464750270773895174),(1941,1711436585126035507),(1949,175926021578769),(1975,51682885230612),(1987,1842018981268070406),(1990,136349911523349),(2001,136352864796681),(2002,93997893635188841955999764),(2003,20805779506),(2010,51679127052307),(2011,68726725001276),(2012,139104865665236),(2020,563003285440184340),(2025,1117024664284897353),(2043,53332488675359),(2050,1788082988593463314),(2055,1585320400450560031),(2059,972891882211803271),(2061,1540287703718486023),(2071,127008761372879),(2072,2293765),(2073,57181517570055),(2076,139104060407996),(2087,1783521666820161580),(2092,1842126184927273026),(2106,3407892),(2120,21475328059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x94467680d70f41 0x252c02686350c66 0x2414013803d0502 0x256c0b789530abe) (w 0x245c4c48c1713ca 0x3e9a013c017003e 0xe2c140804d0c6a 0x357401390590fc2)) (q (w 0x1d743a687031312 0x1f43e187b90042 0x256c01b816f0abe 0x8600b801f122e) (w 0xcbc4af800b124d 0x7c48b80210017 0x8603d801712b6 0x9e14b838720e9))) (q (q (w 0x5c00f800b122d 0x256c00f8917004e 0x245c01088491f1a 0x332c130400b803e) (w 0x2b24101820d02fe 0x3082010c2bf1672 0x644f880390706 0xfc40d833f0e96)) (q (w 0x3940c9821d0c9e 0x91c434802101a2 0x133426084cb12be 0x5bc4a9801f122e) (w 0x844344027802e 0xde00b816f0043 0x3fc108818904c1 0x4c417088270032)))) (q (q (q (w 0x193c01f827d067e 0x91c4348193057e 0x5c0b7822912be 0x474280813a8073) (w 0x9a418189e10362 0x193c01f85770aea 0x5bc114801f0326 0x3b201ec0170cba)) (q (w 0x1d5428a850f150a 0xa041678aa50256 0x3fdc15f8927007a 0x254c297855f10d2) (w 0x245c33c83490c0a 0xe433c86c9003e 0x9c01b80d101ca 0x181400f89170a5e))) (q (q (w 0x82013c07b0016 0x245c0b780271f1a 0x8600b800b003e 0x10941f285eb16c5) (w 0xb1416186fb0c66 0x2f640848fc900b2 0x5c1c94027899a 0x1043778e34806f)) (q (w 0x1c343e181410706 0x42456486f90e06 0xfc63b4039857e 0xe406881930ca2) (w 0x12fc81c85d90476 0x257c297849d0c0a 0x35f410382bf13fa 0x19744a9807b0442))))) (q (q (q (q (w 0x2c010890510d2 0x7c48b832f124e 0x21dc3dd403d802e 0xa84135803d156e) (w 0x25846be820b040e 0x1ec4348221057e 0x24144a9801f122e 0x47c0b7800b0042)) (q (w 0xf600b895f048e 0x21247c684cf18d9 0xfc400f8917007a 0xf60058021120a) (w 0x245c4a981cd1209 0x2c010803d003e 0xcbc022400b8182 0x1d5c2df88768043))) (q (q (w 0xf615f89611f6e 0x64a020c22112c1 0x5c12e4045802e 0x16600b80f4809b) (w 0x3f203ec017035d 0x5c01f4089802e 0x22e00b8246807f 0x5f2048c0170495)) (q (w 0x5c0dd4093802e 0x29600b826c8147 0xa92053c0170545 0x5c15040ab802e) (w 0x1600b8004818b 0xc2a064c0170559 0x5c18740cd802e 0x37600b832a81ab)))) (q (q (q (w 0x3ba06fc0170411 0x5c4ac40e1802e 0x39e00b83d081c7 0x3c2076c01707d9) (w 0x5c07b40ef802e 0x3ce00b822881e3 0x31a07ac0170241 0x5c0b740c7802e)) (q (w 0x3ee00b816a81ef 0xdba07ec0170461 0x5c76d4103802e 0x44600b8158821f) (w 0xaaa089c0170459 0x5c13a4115802e 0x2c600b80b0823b 0x88a07cc01701f1))) (q (q (w 0x77c07f4017802e 0x2c06089348243 0x38a42008110824b 0x7c48c86c51e32) (w 0x4c20080c68223 0x3dc3628f1904ee 0x4e0928dd912be 0x23436b80230885)) (q (w 0x33c46a08729049a 0x32140c281831422 0x1bfc37886fb13ca 0x206c31d87010eb6) (w 0x2f2c08686f91302 0x21a408686f91302 0x12fc64b8fa3104e 0x245c29286bf12a6)))))) (q (q (q (q (q (w 0x37640758905003e 0x30dc1dd824c8047 0x254c4348bd9021a 0x3fc1828102811b) (w 0x3dc01480f3047a 0x8c5ec40298d7e 0x21a401482bf01a2 0x42c6ec801f122e)) (q (w 0x376403d801f122e 0xa009c013024a 0x34b407f85cf0142 0x3b45df865f062e) (w 0x4c07b894b0ab6 0x62001c1251bb2 0x3214434401381e2 0xa604780188047))) (q (q (w 0x1d040aa809f0221 0x20dc368408f803e 0x89416686df049a 0x1d345e582530c6a) (w 0x200c37c87910f4e 0x108c70f89690ea6 0x932050c1850306 0x94c6df8fa5052a)) (q (w 0x350459640c79422 0x3baa076c183049a 0x2b0c03480e50b8a 0x1464076829518ba) (w 0x18d411384230a2e 0x284415f80a1018e 0x2e5c07982ba8143 0x2d6c7d2820301a2)))) (q (q (q (w 0x1afc2af80a104ae 0x252c4248869057e 0x1afc0408051028a 0x30448b8953124e) (w 0x3dc047801f0822 0x5e41ed8102811f 0x1e9c3818de3104e 0x1444a588491cd6)) (q (w 0x249c48284230102 0x7c04780c1122e 0xe092807b0006 0xe00180c112b5) (w 0x3ee2040c8d712bd 0x2f2a010c7410042 0x41a047c0d71f4a 0x1ca412686d700c6))) (q (q (w 0x94c5e58635159a 0x6144c089890dfa 0x1d4c3aa87570306 0x284410682d316b6) (w 0x9bc4138ce100c7 0x14944a9891700f6 0x7c08d80811296 0x2c06780030c0a)) (q (w 0x46c04089170216 0x2c0018605003e 0x2c49a8905019e 0x7475040c7924e) (w 0x2af40118fa50652 0x23c19780a11676 0x157c031886912a6 0xc197895300f6))))) (q (q (q (q (w 0x76063801f122e 0x74c03a802b04c1 0x2b42f18673022e 0x15d439a83031336) (w 0x3dc2ad8d870aee 0x3b41938b228057 0x1d6211832f049a 0xac4a58ce10039)) (q (w 0x24d448280511092 0x181400580c7013e 0x7600f89170006 0x17a43f6867d005d) (w 0x21dc0e3837b06fe 0xf414a824d01da 0x2cec40d81830c76 0x2ed2015ca11057e))) (q (q (w 0x4347788d7d07b2 0x2604380875317a6 0xafc508802b0e96 0xae100894b10d2) (w 0x53c130402f92a6 0x19cc0e98b090202 0x24003802d0866 0xebc3d280ad0bc6)) (q (w 0x156c2ba8577205e 0xc302807b005e 0x14941a4891701ee 0x20400f801d124e) (w 0x260058935002e 0x2f0c13182b71379 0x136c03f402d8d72 0x2124005802d0102)))) (q (q (q (w 0x2400f89171f1a 0x24d4493865d0a4a 0x1ec01540098016 0xda005c953065e) (w 0x3e941e183230486 0x9545638b250e8a 0x3e4158821d02fe 0xc4c2f180070036)) (q (w 0x15d40198577075e 0x144424800b0ab6 0xc302807b0abe 0x27c197842301ee) (w 0x117c00e834912a6 0x304004801f122e 0x16404480188007 0x158438b80e28013))) (q (q (w 0x25b44f187c70dae 0x1ee407480d900be 0xfcc71c818d15e6 0x7c2005c2f1099e) (w 0x3bc009401b8316 0x767388b1c8027 0x7e17b85bb0f8d 0xae6718601193d)) (q (w 0xe041438f871669 0xb626b84c71a82 0x21a2019c0031281 0x3c940844037849e) (w 0x1a481986f90306 0xc842ce86f50b12 0x10b40558c76807b 0x240eb40598006))))))) (q (q (q (q (q (q (w 0x52c0ed81fe80bf 0x3544316800700de 0x84c208805f105a 0x17406f80d5120a) (w 0xc36281cf1f72 0xc6fa8cc8800f 0x1a60018c4080bf 0x1a9c00680dd1535)) (q (w 0x45435b8c0b01fa 0x25a03fc65d023a 0x339c285835914ca 0x39c04e853905d2) (w 0x1d2c424877913e2 0x21a440d80cb0e92 0x29448283f10cda 0x20600180c312b6))) (q (q (w 0x256c49a821d0b36 0x10b406180550ca6 0x19b4019857d196e 0xc493865d12be) (w 0xe0401d8f868113 0xe1408681090282 0x1c0438785150a1e 0x1d143a58dd512da)) (q (w 0xafc112826704d6 0x81c10580c48077 0x323c4b08d7d0076 0x2f4418e403b857e) (w 0x2cec60d83850212 0x28f44b686fd13e2 0x1d543ab875b1302 0x166c49a803b0ea6)))) (q (q (q (w 0x21a403f895b0236 0x156403d857d196e 0x245c493895f12a6 0x23e04480330006) (w 0x272201dc2210075 0x2adc77a85390982 0x2f341c0409787e2 0x27944b69059003a)) (q (w 0x25c3e187b90e06 0x2814157401d85e2 0x156401d801d1a42 0x65200ec2f10b3a) (w 0x5c0fe88490146 0x24d47848e030d72 0x241403f895b003a 0x249c0448917011e))) (q (q (w 0xcc03d857d196e 0xc4af866d12a6 0x3dbc3a98126803b 0xafc28983991e06) (w 0xec00389348077 0x1adc06a88691092 0x12003c45f1f72 0x3dbc37c8fb52062)) (q (w 0xee289803b1e06 0x166c819807f90d2 0x257c019800712b6 0x22603d801d065e) (w 0x24d4523807d00e5 0x117c7dc80070112 0x24d2003c95f003a 0x1742ce903300fe))))) (q (q (q (q (w 0x117c1978007120a 0xcc03d895f003a 0x2f406440078006 0x312c01f868a803b) (w 0xfe004801908ae 0x21a42dc82bf1f6d 0xa5c01f8c5912b6 0x10b41fd801d1092)) (q (w 0x19e40078483019a 0x1aa007c9270cba 0x1d143a58ce913e2 0xa547db403f899a) (w 0x2cec126806b8b86 0xafc5ec8a11007e 0xa1c848403f899a 0x1fe15e8f3a80fb))) (q (q (w 0x254c03d803f10d1 0x1c00789170692 0xc2be8cb70066 0x2cec1388744807f) (w 0x35f41268515040e 0x16e42cd8027034e 0x22603e84cd195a 0x224508824d06e1)) (q (w 0xfc6568869004e 0x245c4a9807b099a 0x32dc0198007001e 0x159a013c0030afa) (w 0x5b4059805f09ca 0x224c0a484130286 0x18c10188271996 0x254c03d82bf1afa)))) (q (q (q (w 0x32dc019800f122e 0x256c24385250afa 0x249c013893501d6 0x3caa01fc003000e) (w 0x26240b6881b097e 0x1d4c3aa88271302 0x21a415f803f00c6 0x3ac292895b0b72)) (q (w 0x254c03d8027126a 0x1c0078917124e 0xc2be8cb70066 0xfe0858916804f) (w 0x18bc04c83b7015d 0x1dc0b381791496 0x17e00184110296 0x3c48b80270215))) (q (q (w 0xcc003857d196e 0xfcc012400f8006 0x31fc607402780ce 0x9c031c72f173e) (w 0x16744b08d7d052a 0x1dec60c402780fa 0x12fc02582ff063e 0x1f0a025c90512a6)) (q (w 0x1cac0258e390fb6 0x26c1f98cf100fe 0x12e03e890512a6 0x254c003802710d1) (w 0x3c0198905124e 0x2f2c0c28004804f 0xafc59d81092062 0x1d5c4c086fd10d2)))))) (q (q (q (q (q (w 0x1ec21d80270ea6 0x4fc4344027823e 0x254c03d8027122e 0x9e0078007120a) (w 0xf6407d81210dbd 0xa5410e8227008a 0x28447db80150502 0x1341f882bf004a)) (q (w 0x2414033804a802b 0x3d400a88688097 0x16e40e68917085a 0x1ec2be8cb7004e) (w 0x249c32e8953000e 0x3c01989050b3a 0xa5c53140158006 0x2fc52e8c12804f))) (q (q (w 0x1f402582bd0e5e 0x156403d82cf1686 0x24142ce892712a6 0xcc14b800f00a6) (w 0x1c00a884909aa 0x324c60d89c88097 0x28f44c489f10152 0xa5c3a987550eb6)) (q (w 0x2ec05f872e80ef 0x12c15e89170016 0x1dc1678b4300fa 0x212414b8053004e) (w 0x156403d802b002a 0x24142ce8953000e 0x162005c033001e 0x1494007865d0902)))) (q (q (q (w 0x56493800b126a 0x61404683e30059 0x19c6228c850f32 0x258414a82bf12a6) (w 0x35f44b0829500c6 0xbc42ce895300f6 0x24140198015122e 0xae0038a11001e)) (q (w 0xefc31d872d01d9 0x29b440d8b3b1762 0x1d5c4c08a3d1312 0x284401587530eaa) (w 0x254c003855900f6 0x249c292859d0cba 0xcc00a891705e2 0x256c35f800f120a))) (q (q (w 0xbc434800b126a 0x3c482857d000e 0x2e03d8015122e 0x3e4ad85b91f6d) (w 0x205c039888b00ad 0x8bc027804d0032 0x266c1809016802b 0x104402b81b700be)) (q (w 0x21a415f800f0d7e 0x19e400a8849052e 0x61459e901a8033 0x24d4434803b0a26) (w 0x1c33c807b002a 0x6200ac43b0016 0x21a40138935091a 0x1c01980151092))))) (q (q (q (q (w 0x2f4c53a8eea802b 0x33a43808a912062 0x2cec55e87450e96 0xafc508806b00ea) (w 0x5448b895300f6 0x21a401980070016 0xd401e8048802b 0xc842c481832066)) (q (w 0x1c03d82bf0b3a 0x54482800b12a6 0x2662003c8690066 0x2e1440b82e102ca) (w 0x1234026804f09e2 0x561fd801c8017 0x311403e8cf11b39 0x1c04381875b0f86))) (q (q (w 0x5746f1850f0a2a 0x30e405c80048033 0x2b24387806500c2 0x303c0f0874b0046) (w 0x1f46be82950e5e 0x21a400c82bf059e 0x30ca00ec07b12a6 0x2f47458341016e)) (q (w 0x165470a8261000a 0x5fc66c805b0676 0x95c084810d2062 0x1d4c3ab89810dfa) (w 0x644138179003a 0x254c03d8869057e 0x17bc08e895f0c0a 0x13408f843b0cb6)))) (q (q (q (w 0x36c49a8015120a 0x16003894b124e 0x76424802710d1 0x17bc08e895f000a) (w 0x249c06d89350cb6 0x112002c0071296 0x24c000c0130002 0x6c1868e0b0c9e)) (q (w 0x1cba009c5ef1852 0x1f0c6be874d181e 0x88400c8287052a 0x241443480410106) (w 0x18144a9807b0026 0x140cc840512be 0x17bc08e80db126a 0x249c003894b0cb6))) (q (q (w 0x4744af8005007e 0x1c4a5865b0bde 0x8740404005924e 0x22c6e580fb008a) (w 0x13433680e7013a 0x24147e980e1126a 0xc0028927002a 0x3bec2a287c28027)) (q (w 0x35f4778820702ee 0xd7200cc2bf00fa 0x1d9c6458c9f201e 0x26243f789f11e3a) (w 0x643aa87590eb6 0x16e41f8802500c2 0x3f4c009895f10d2 0x38400a8935120a)))))))) (q (q (q (q (q (q (w 0x1c4a0895300f6 0xc002895b124e 0x166432780008027 0x619a8d8b05d6) (w 0x37dc006817b0835 0x3fc07d85df04c2 0x81c66580c504ca 0x35f475781c10406)) (q (w 0x256c08f8953059e 0x1a9434e85fd066a 0x142fd81910122 0x257c04580010cda) (w 0xafc003894b124e 0x2fbc756400190d2 0x2f4c8188bd10706 0x1bf44f88b3b021a))) (q (q (w 0x1d4c3ab875b1302 0x254c03d88690002 0x144ad8007080a 0x33a43dc40018026) (w 0x2ec4527400d97de 0x1d4c3aa89811312 0x142c2878515034a 0x21a426685b9034e)) (q (w 0x433c86c9001a 0x196c4a0895300f6 0x14bc00384051296 0xc009800512b6) (w 0x2fbc00f87b88003 0x2fc43e1400d8996 0xe200ac3830a2a 0xafc00a84c11842)))) (q (q (q (w 0x2c0414c8a368033 0x31413580150032 0x7040328061040e 0x8844e3879905a6) (w 0xbc42d982bf0082 0x3f4c434800d07e2 0x254c03d8001120a 0x47c002895b1282)) (q (w 0xc0038013080a 0xfac3ba832c8003 0x36178837b19d2 0x81c6a0818f06b9) (w 0x2a3c06b83d88033 0x641f081810f32 0x41436f8771001a 0x25846be8ef1040e))) (q (q (w 0xafc17885b900fa 0x43c66c8ea2801b 0x1bf414a80e501ae 0x1d5c1548a8f088e) (w 0x3f4c434800d0eaa 0x5c067895f120a 0x4c2028001126a 0x252c4a0895300f6)) (q (w 0x144ad8927000e 0xafc64740018006 0x33c202893510d2 0x249c003894b00e2) (w 0x360008849000a 0x4e23881230029 0x1f0c06987032009 0x1b7c0098ab718da))))) (q (q (q (q (w 0x35f41498285040e 0x4e15f83f112c2 0x33640ec80d31d29 0x1bf459d81092062) (w 0x4c3a987571302 0x1ec02a893510d2 0x21244ad800712a6 0x24140028fd30002)) (q (w 0xc493895f001a 0x24d426e80108027 0x10147c682f1029a 0x257c00689050026) (w 0x1c4a5865b1282 0x2124002895b124e 0x1012006c0030002 0x33c05889050482))) (q (q (w 0x3400e89350a4a 0x144ad80011092 0x1c4a58941124e 0x374c08640018006) (w 0x144c01d8f030df2 0x1ec000843b10d2 0x1401b8404800b 0x1d3a002c001000e)) (q (w 0xc410181791f46 0x10c08988690c5a 0x196c2f786bf134e 0x1449a80071296) (w 0x16e414b8616801b 0x29ac413895f041a 0x179c03c83dd0826 0xbac0e28a2706ee)))) (q (q (q (w 0x240bd833900de 0x2c039848d1092 0x24d4003894b1282 0xc006895b000a) (w 0x4bc0cd80468013 0x10c42178079008a 0x52409c80a70ca2 0x3c4fe8281104e)) (q (w 0x257c006895b1282 0x117c004890500ba 0x24d4278804d0002 0x2e6708003000a) (w 0x2c424829705ad 0x241402e895f0b72 0x24d4000845f0012 0x2504006895b000a))) (q (q (w 0x142c65040098006 0x12d40f786a903da 0x1afc4d3804319c2 0x24d44a5865b0bde) (w 0x2422f8fb9000a 0x2e0018001000e 0x1bd46748a750ec5 0x1d4c3aa8d0112fa)) (q (w 0xcc4014400d8846 0x2544cd837300da 0x2d4042808700d2 0x104c0a488930166) (w 0x80c10688271996 0x254c482800d1afa 0x8400289351296 0x1014028884908be)))))) (q (q (q (w 0x44a080070012 0x21a415f800b12b6 0x2a3c37d400d8006 0xf6482740118212) (w 0xf7413d8799058e 0x21c4cd854d0232 0x35c09e8137010a 0x209c0a4801101a2)) (q (w 0x126425f84c709ae 0x3f4c17889550eee 0x1ac140800d0692 0x21a415f800f1422) (w 0x24d44a5895300f6 0x108c22f8021000a 0x2420280511092 0x256c0008941000e))) (w 0x6080030016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h116 h122 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,Z2045,(R u127 Z2852 127)⟩,⟨⟨(R Z272 u5 5),Z3998,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1500,Z2250,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4109,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z1749,Z2376,Z3437⟩,⟨(R u27 Z953 27),(R u37 (R Z1888 u5 5) 37),Z2604,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),Z2064,Z2893⟩,⟨⟨Z372,(R Z4024 u20 20),Z372,Z372⟩,Z1525,(R u37 Z2278 37),(R u127 Z3239 127)⟩,⟨⟨Z676,Z4127,Z676,Z676⟩,Z1773,(R u127 Z2411 127),Z3517⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),Z2659,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3953,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u92 Z1316 92),(R (R Z2140 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1561 32),Z2330,Z3301⟩,⟨⟨(R (R Z745 u11 11) u16 16),(R Z4145 u60 60),(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,Z1811,Z2464,Z3570⟩,⟨(R u21 Z1078 21),(R u37 Z1962 37),Z2770,Z3763⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3974 u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2181,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z472 12),Z4089,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2356,Z3335⟩,⟨Z901,(R Z1844 u44 44),Z2548,Z3632⟩,⟨(R u21 Z1130 21),Z2017,Z2802,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1196 32),Z2050,Z2863⟩,⟨⟨(R Z298 u69 69),Z4007,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1506,Z2255,Z3187⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4114,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1753,Z2381,Z3456⟩,⟨Z968,(R u101 Z1892 101),(R Z2618 u59 59),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R Z2907 u116 116)⟩,⟨⟨Z396,(R Z4028 u20 20),Z396,Z396⟩,Z1543,(R u37 Z2287 37),(R u127 Z3258 127)⟩,⟨⟨(R Z694 u16 16),Z4131,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1785,(R u127 Z2420 127),Z3524⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3958 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1328 92),Z2145,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z447 65),(R Z4047 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1608 32),Z2336,(R Z3316 u96 96)⟩,⟨⟨Z818,Z4150,Z818,Z818⟩,Z1818,Z2477,Z3577⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),Z2777,Z3778⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3978 u60 60) u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1452 21),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,Z1712,Z2362,Z3351⟩,⟨(R Z907 u20 20),Z1849,(R Z2563 u58 58),Z3644⟩,⟨(R u21 Z1140 21),Z2022,Z2812,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1214,Z2054,Z2878⟩,⟨⟨(R Z323 u5 5),(R Z4012 u60 60),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1513 32),Z2263,Z3198⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,Z1758,Z2387,Z3467⟩,⟨(R Z983 u91 91),(R u101 Z1898 101),Z2639,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3943 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨Z403,(R Z4032 u20 20),Z403,Z403⟩,(R Z1547 u96 96),(R u101 Z2310 101),(R u127 Z3262 127)⟩,⟨⟨Z707,Z4136,Z707,Z707⟩,Z1797,Z2437,Z3546⟩,⟨(R u85 Z1065 85),(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3964 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2154,(R u121 Z2944 121)⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2343,Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4155,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1828,Z2485,Z3613⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),Z2792,Z3784⟩⟩,⟨⟨⟨Z179,Z3983,Z179,Z179⟩,(R u85 Z1475 85),Z2201,(R u121 Z3138 121)⟩,⟨⟨Z491,(R Z4098 u60 60),Z491,Z491⟩,Z1726,Z2368,Z3395⟩,⟨Z925,Z1866,Z2586,Z3651⟩,⟨(R u85 Z1157 85),Z2028,Z2838,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1229 u96 96),Z2058,(R Z2884 u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4020 u20 20),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1517,(R Z2273 u76 76),(R Z3206 u122 122)⟩,⟨⟨Z654,Z4122,Z654,Z654⟩,Z1763,Z2400,Z3496⟩,⟨(R u92 Z1023 92),(R u37 Z1907 37),(R Z2645 u116 116),Z3713⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R (R Z1310 u28 28) u58 58),Z2112,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 (R u27 Z1554 27) 32),(R u101 Z2317 101),(R u127 Z3293 127)⟩,⟨⟨Z721,Z4141,Z721,Z721⟩,Z1801,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3564⟩,⟨(R u85 Z1073 85),Z1958,Z2764,Z3759⟩⟩,⟨⟨⟨Z139,(R Z3970 u79 79),Z139,Z139⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R Z2167 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z466,Z4085,Z466,Z466⟩,(R u37 (R u1 Z1666 1) 37),Z2347,Z3327⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1839 u44 44),(R u57 Z2490 57),Z3617⟩,⟨(R u85 Z1111 85),(R u101 Z2000 101),Z2796,Z3792⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3992,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1484 85),Z2219,Z3158⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,Z1732,Z2372,Z3432⟩,⟨Z932,(R Z1870 u116 116),(R Z2592 u122 122),Z3656⟩,⟨(R u85 Z1167 85),Z2034,Z2842,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2046,Z2855⟩,⟨⟨Z284,Z4000,Z284,Z284⟩,(R u32 Z1501 32),Z2251,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z4110,(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z1750,Z2377,Z3439⟩,⟨(R u27 Z954 27),(R u101 Z1889 101),Z2613,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3910,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1245 57),(R u57 Z2067 57),Z2899⟩,⟨⟨(R Z374 u16 16),(R Z4025 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1532,(R u37 Z2281 37),(R u127 Z3242 127)⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,Z1774,Z2413,Z3519⟩,⟨(R u21 Z1048 21),Z1931,(R (R Z2672 u20 20) u60 60),Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3954,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 Z1317 92),(R (R Z2141 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1565 27),Z2332,Z3302⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4146,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,Z1813,Z2466,Z3572⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),Z2771,Z3764⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3975 u79 79),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R (R Z2191 u44 44) u59 59),(R u92 Z3097 92)⟩,⟨⟨(R u12 Z473 12),Z4090,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2358,Z3337⟩,⟨Z903,Z1845,Z2557,Z3635⟩,⟨(R u21 Z1131 21),Z2018,Z2803,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1197 32),Z2051,Z2871⟩,⟨⟨Z300,Z4008,Z300,Z300⟩,Z1507,Z2257,Z3188⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4115,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1754,Z2382,Z3458⟩,⟨Z969,(R u101 Z1894 101),(R Z2619 u59 59),Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3940 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1271 121),(R u57 Z2080 57),Z2909⟩,⟨⟨Z400,(R Z4029 u20 20),Z400,Z400⟩,Z1544,(R u37 Z2291 37),(R u127 Z3259 127)⟩,⟨⟨(R Z697 u16 16),Z4133,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1788,(R u127 Z2425 127),Z3525⟩,⟨(R u85 Z1061 85),(R u101 Z1935 101),(R u37 (R u21 Z2719 21) 37),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1339 u122 122),Z2148,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2340,Z3317⟩,⟨⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R Z4151 u60 60),(R (R (R Z824 u76 76) u79 79) u96 96),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,Z1819,Z2482,Z3578⟩,⟨Z1102,(R u101 Z1986 101),Z2778,Z3780⟩⟩,⟨⟨⟨Z173,(R Z3979 u79 79),Z173,Z173⟩,(R u21 Z1455 21),(R (R Z2196 u11 11) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,Z1723,Z2365,Z3353⟩,⟨Z920,Z1851,(R Z2565 u58 58),Z3645⟩,⟨(R u21 Z1141 21),Z2023,Z2813,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,Z2055,(R Z2880 u64 64)⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,(R u32 Z1514 32),Z2266,Z3200⟩,⟨⟨(R Z643 u5 5),Z4119,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1760,Z2389,Z3488⟩,⟨(R Z988 u91 91),(R u101 (R Z1904 u69 69) 101),(R Z2641 u116 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1294,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R Z1548 u96 96),(R u101 Z2311 101),(R u127 Z3263 127)⟩,⟨⟨Z709,Z4137,Z709,Z709⟩,Z1798,(R (R Z2456 u44 44) u64 64),Z3547⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),(R u101 (R u85 Z2745 85) 101),Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3967 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2156,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z460 12),Z4082,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2344,Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1831,Z2486,Z3614⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z2793,Z3786⟩⟩,⟨⟨⟨Z180,Z3984,Z180,Z180⟩,(R u85 Z1478 85),Z2211,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z492,Z4099,Z492,Z492⟩,Z1727,Z2369,Z3415⟩,⟨Z927,(R Z1867 u116 116),(R (R Z2588 u116 116) u122 122),Z3652⟩,⟨(R u85 Z1158 85),Z2029,Z2839,Z3831⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,(R Z1230 u96 96),Z2059,(R Z2885 u64 64)⟩,⟨⟨Z353,(R Z4021 u20 20),Z353,Z353⟩,Z1518,(R Z2274 u76 76),(R Z3207 u122 122)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4124,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1765,(R Z2406 u63 63),Z3500⟩,⟨(R u92 Z1026 92),(R u37 Z1908 37),Z2648,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3950,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1311 u28 28) u58 58),Z2117,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1556 32),(R u101 Z2320 101),(R u127 Z3295 127)⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,Z1808,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3566⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z2765,Z3760⟩⟩,⟨⟨⟨Z141,(R Z3971 u79 79),Z141,Z141⟩,(R u92 Z1435 92),(R Z2168 u122 122),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z469,Z4086,Z469,Z469⟩,(R u37 (R u1 Z1672 1) 37),Z2348,Z3328⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1840 u44 44),(R u121 Z2516 121),Z3618⟩,⟨(R u85 Z1112 85),Z2009,Z2797,Z3794⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3994,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1487 85),Z2220,Z3166⟩,⟨⟨Z504,Z4105,Z504,Z504⟩,Z1734,Z2373,Z3433⟩,⟨Z933,(R u37 Z1873 37),(R (R Z2593 u116 116) u122 122),Z3658⟩,⟨(R u85 Z1168 85),Z2042,(R u127 Z2849 127),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1190 32),Z2048,Z2859⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,(R u32 Z1503 32),Z2252,(R Z3183 u58 58)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R Z4111 u60 60),(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,Z1751,Z2378,Z3445⟩,⟨(R u27 Z956 27),(R u101 Z1890 101),(R Z2615 u59 59),Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3912,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2070 57),Z2901⟩,⟨⟨(R Z375 u16 16),(R Z4026 u20 20),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1533,(R u37 Z2284 37),(R u127 Z3245 127)⟩,⟨⟨Z689,Z4129,Z689,Z689⟩,Z1775,(R u127 Z2414 127),Z3521⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),Z2700,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1325 92),(R Z2142 u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),Z4045,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1570 27),Z2333,Z3304⟩,⟨⟨(R Z748 u16 16),Z4148,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1814,Z2472,Z3574⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),Z2773,Z3775⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3976 u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1447,(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u12 Z474 12),Z4091,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u101 (R u65 Z1703 65) 101),Z2359,Z3339⟩,⟨(R Z904 u20 20),Z1846,Z2560,Z3639⟩,⟨(R u21 Z1132 21),Z2019,Z2804,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1202 32),Z2052,Z2872⟩,⟨⟨Z309,Z4010,Z309,Z309⟩,(R u32 Z1511 32),Z2260,Z3192⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4116,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1755,Z2383,Z3460⟩,⟨Z972,(R u101 Z1895 101),(R Z2620 u59 59),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1280 121),(R u121 Z2093 121),(R Z2910 u116 116)⟩,⟨⟨Z401,(R Z4030 u20 20),Z401,Z401⟩,Z1545,(R u101 Z2304 101),(R u127 Z3260 127)⟩,⟨⟨Z698,Z4134,Z698,Z698⟩,Z1791,(R Z2430 u79 79),Z3528⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37),Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3962 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1352 27),Z2150,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4079,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2341,Z3318⟩,⟨⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z4152,(R (R (R Z826 u76 76) u79 79) u96 96),(R (R (R Z826 u76 76) u79 79) u96 96)⟩,Z1822,Z2483,Z3579⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2790,Z3782⟩⟩,⟨⟨⟨Z174,(R Z3981 u20 20),Z174,Z174⟩,(R u21 Z1461 21),Z2197,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z479,Z4096,Z479,Z479⟩,Z1724,Z2366,Z3378⟩,⟨Z922,Z1855,(R Z2566 u58 58),Z3647⟩,⟨(R u21 Z1142 21),Z2025,(R Z2830 u63 63),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3900 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1221,Z2056,(R Z2881 u64 64)⟩,⟨⟨Z336,Z4014,Z336,Z336⟩,(R u32 Z1515 32),(R Z2271 u76 76),Z3204⟩,⟨⟨Z650,Z4120,Z650,Z650⟩,Z1761,Z2391,Z3491⟩,⟨(R u92 Z1017 92),Z1905,(R Z2642 u116 116),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1296,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R Z1550 u96 96),(R u101 Z2313 101),(R u127 Z3291 127)⟩,⟨⟨Z719,(R Z4138 u60 60),Z719,Z719⟩,Z1799,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3550⟩,⟨(R u85 Z1068 85),(R u101 Z1940 101),(R u101 (R u85 Z2746 85) 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3968 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R Z2164 u122 122),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u12 Z462 12),Z4083,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2345,Z3323⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1834,Z2487,Z3615⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),Z2794,Z3789⟩⟩,⟨⟨⟨Z183,Z3989,Z183,Z183⟩,(R u85 Z1481 85),Z2217,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,Z1728,Z2370,Z3417⟩,⟨Z929,(R Z1868 u116 116),(R (R Z2589 u116 116) u122 122),Z3653⟩,⟨(R u85 Z1159 85),Z2030,(R u127 Z2840 127),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1235,Z2060,Z2887⟩,⟨⟨Z359,(R Z4022 u20 20),Z359,Z359⟩,Z1519,(R Z2275 u76 76),(R Z3209 u122 122)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4125,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1770,(R Z2408 u63 63),Z3501⟩,⟨(R u92 Z1029 92),(R u37 Z1910 37),Z2650,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1312 u28 28) u58 58),Z2135,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 (R u27 Z1558 27) 32),Z2325,(R u127 Z3296 127)⟩,⟨⟨Z723,Z4143,Z723,Z723⟩,Z1809,Z2462,Z3568⟩,⟨Z1076,(R u37 Z1960 37),Z2767,Z3761⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3972 u79 79),(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2169 u122 122),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u12 Z470 12),Z4087,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u37 (R u1 Z1677 1) 37),Z2353,Z3331⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4163,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1842 u44 44),Z2537,Z3619⟩,⟨Z1128,Z2011,Z2798,Z3810⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3995,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1488 85),Z2221,Z3178⟩,⟨⟨Z505,Z4107,Z505,Z505⟩,Z1735,Z2374,Z3434⟩,⟨Z934,(R u37 Z1875 37),Z2594,Z3661⟩,⟨(R u85 Z1170 85),Z2043,(R u127 Z2850 127),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1191 32),Z2049,Z2862⟩,⟨⟨Z288,Z4004,Z288,Z288⟩,(R u32 Z1504 32),Z2254,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4112,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,Z1752,Z2379,Z3449⟩,⟨(R Z959 u20 20),(R u101 Z1891 101),(R Z2616 u59 59),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3915 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u57 Z2074 57),(R Z2906 u116 116)⟩,⟨⟨Z389,(R Z4027 u20 20),Z389,Z389⟩,Z1536,(R u37 Z2285 37),(R u127 Z3257 127)⟩,⟨⟨Z690,(R Z4130 u60 60),Z690,Z690⟩,Z1782,(R u127 Z2416 127),Z3522⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37),Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1326 92),(R (R Z2143 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z446 65),Z4046,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2335,Z3307⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4149,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,Z1817,Z2474,Z3575⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),Z2776,Z3776⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3977 u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1449 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3105⟩,⟨⟨(R u12 Z475 12),Z4092,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u101 (R u65 Z1704 65) 101),Z2361,Z3341⟩,⟨(R Z906 u20 20),Z1848,(R Z2562 u58 58),Z3641⟩,⟨(R u21 Z1133 21),Z2021,Z2806,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1205 u20 20),Z2053,Z2875⟩,⟨⟨Z317,(R Z4011 u60 60),Z317,Z317⟩,(R u32 Z1512 32),Z2261,Z3193⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4117,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1757,Z2386,Z3465⟩,⟨Z981,(R u101 Z1896 101),Z2636,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1282 u91 91),(R u121 Z2096 121),(R Z2911 u116 116)⟩,⟨⟨Z402,(R (R Z4031 u20 20) u60 60),Z402,Z402⟩,Z1546,(R u101 Z2307 101),(R u127 Z3261 127)⟩,⟨⟨Z700,Z4135,Z700,Z700⟩,Z1796,Z2435,Z3545⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3963 u20 20) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u27 (R Z1362 u11 11) 27) u28 28),Z2152,(R u121 Z2943 121)⟩,⟨⟨Z455,Z4080,Z455,Z455⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2342,Z3319⟩,⟨⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z4154,(R (R (R Z828 u76 76) u79 79) u96 96),(R (R (R Z828 u76 76) u79 79) u96 96)⟩,Z1825,Z2484,Z3602⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),Z2791,Z3783⟩⟩,⟨⟨⟨Z177,(R Z3982 u20 20),Z177,Z177⟩,(R u21 Z1462 21),Z2198,(R u121 Z3137 121)⟩,⟨⟨Z484,(R Z4097 u60 60),Z484,Z484⟩,Z1725,Z2367,Z3390⟩,⟨Z924,(R Z1865 u116 116),(R Z2567 u58 58),Z3649⟩,⟨(R u85 Z1156 85),Z2026,(R u127 Z2837 127),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1227,Z2057,(R Z2883 u64 64)⟩,⟨⟨Z345,(R Z4017 u20 20),Z345,Z345⟩,(R u32 Z1516 32),(R Z2272 u76 76),(R Z3205 u122 122)⟩,⟨⟨Z651,(R Z4121 u60 60),Z651,Z651⟩,Z1762,Z2395,Z3495⟩,⟨(R u92 Z1020 92),(R u37 Z1906 37),(R Z2644 u116 116),Z3712⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,Z1305,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,Z1553,(R u101 Z2316 101),(R u127 Z3292 127)⟩,⟨⟨Z720,Z4139,Z720,Z720⟩,Z1800,(R (R Z2459 u16 16) u64 64),Z3563⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),Z2753,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3969 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R Z2166 u122 122),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z463 12),Z4084,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1659,Z2346,Z3325⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1837,Z2488,Z3616⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z2795,Z3791⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,(R u85 Z1482 85),Z2218,(R u121 Z3150 121)⟩,⟨⟨Z502,Z4103,Z502,Z502⟩,Z1729,Z2371,Z3420⟩,⟨Z930,(R Z1869 u116 116),(R (R Z2591 u116 116) u122 122),Z3654⟩,⟨(R u85 Z1166 85),Z2031,(R u127 Z2841 127),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2061,Z2888⟩,⟨⟨Z360,(R Z4023 u20 20),Z360,Z360⟩,Z1520,Z2276,(R Z3210 u122 122)⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,Z1771,Z2409,Z3505⟩,⟨(R Z1038 u116 116),(R u37 Z1911 37),Z2653,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 (R u27 Z1559 27) 32),Z2329,(R u127 Z3298 127)⟩,⟨⟨Z740,Z4144,Z740,Z740⟩,Z1810,Z2463,Z3569⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2768,Z3762⟩⟩,⟨⟨⟨Z148,(R Z3973 u79 79),Z148,Z148⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2170,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z471 12),Z4088,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u37 (R u1 Z1678 1) 37),Z2354,Z3333⟩,⟨⟨Z883,(R Z4165 u60 60),Z883,Z883⟩,(R Z1843 u44 44),Z2541,Z3620⟩,⟨Z1129,Z2016,Z2799,Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3996,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1490 85),Z2222,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z506 u76 76),Z4108,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1737,Z2375,Z3436⟩,⟨Z936,(R u37 Z1879 37),Z2598,Z3663⟩,⟨(R u85 Z1171 85),Z2044,Z2851,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
