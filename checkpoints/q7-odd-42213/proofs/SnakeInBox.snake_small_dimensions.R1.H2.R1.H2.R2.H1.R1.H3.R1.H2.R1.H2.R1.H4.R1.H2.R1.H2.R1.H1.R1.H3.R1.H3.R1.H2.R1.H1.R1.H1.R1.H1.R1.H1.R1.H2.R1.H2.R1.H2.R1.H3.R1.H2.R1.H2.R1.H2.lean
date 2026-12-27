import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2596047 : Store4 := (node (node (node (node (node (lf 286727) (lf 62125695688745) (lf 1728659) (lf 17114816699)) (node (lf 11745222791) (lf 136351858458792) (lf 139103053717709) (lf 3178821)) (node (lf 414364153214615572) (lf 106115288670369) (lf 1071983720075411622) (lf 16107462768)) (node (lf 468400752277372964) (lf 1679437) (lf 508966138500743216) (lf 131955623329876))) (node (node (lf 4630585349) (lf 106114751783057) (lf 14564253847) (lf 69827243663455)) (node (lf 10403111059) (lf 8389107771) (lf 17114603743) (lf 3293521)) (node (lf 6510092321) (lf 1613893) (lf 2056427) (lf 131952670539816)) (node (lf 483363) (lf 14832738445) (lf 2056437) (lf 139653412798566))) (node (node (lf 2617319431) (lf 3959857203) (lf 1794139) (lf 3227907)) (node (lf 5704687637) (lf 139101174472885) (lf 53332555735073) (lf 3219847)) (node (lf 1466531) (lf 15503777927) (lf 9298240007368015970476) (lf 12885450816)) (node (lf 7315365933) (lf 8781650092566125265038) (lf 2040053) (lf 7315365933))) (node (node (lf 2751537157) (lf 6936804533563976614036) (lf 53332555767885) (lf 3162411)) (node (lf 2214764553) (lf 12953575599) (lf 134156258132164) (lf 11275624488)) (node (lf 2751782919) (lf 745549) (lf 132507191861423) (lf 15436636262)) (node (lf 7449468967) (lf 16174948557) (lf 136905708437720) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 62125695672361) (lf 50583239802948) (lf 68727664902236)) (node (lf 1771031555610981269512) (lf 8254906427) (lf 1135028616763703500) (lf 3211591)) (node (lf 12819112087) (lf 869299194305052832) (lf 66528037642343) (lf 16912769148)) (node (lf 101716705222821) (lf 5436448781) (lf 1085498367919390896) (lf 126458870415456))) (node (node (lf 4630814725) (lf 132503030833321) (lf 1108004269683425430) (lf 69827176546366)) (node (lf 1220629) (lf 4362575917) (lf 17114603743) (lf 3244383)) (node (lf 53330676293649) (lf 1745093) (lf 62129722466349) (lf 105565196386356)) (node (lf 1925293) (lf 6376005711) (lf 2056439) (lf 16644923512))) (node (node (lf 4765048839) (lf 12550840499) (lf 6376087579) (lf 3350935)) (node (lf 117110136283283) (lf 1135012671898730668) (lf 53332488618016) (lf 98965710602256)) (node (lf 29139809902597) (lf 14564253893) (lf 62129856897071) (lf 126456722931776)) (node (lf 11879686285) (lf 62127843434513) (lf 16980549845) (lf 11879686285))) (node (node (lf 11342520455) (lf 9002857884217955877012) (lf 6510321741) (lf 3309867)) (node (lf 2147647496) (lf 17114325167) (lf 1099008066618687652) (lf 12886237248)) (node (lf 6912598055) (lf 876635) (lf 9372026984762366017742) (lf 16107044931)) (node (lf 11879702695) (lf 16175079633) (lf 136905708208312) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 62126769446953) (lf 121510330671253) (lf 139104127525053)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 69825498701903) (lf 3162443)) (node (lf 999903581619536014) (lf 565315) (lf 1925227) (lf 105564391079976)) (node (lf 828759099802157192) (lf 7315628109) (lf 1007715) (lf 136354475212896))) (node (node (lf 13221568645) (lf 132504104607913) (lf 1777877) (lf 1148555360443678910)) (node (lf 3556941843) (lf 68723570810925) (lf 17114587343) (lf 3178861)) (node (lf 123708011454609) (lf 14295801989) (lf 16175177933) (lf 123157382692916)) (node (lf 1053944579064430754) (lf 7449862223) (lf 2056419) (lf 17047576702))) (node (node (lf 11208351879) (lf 33538661720085) (lf 14832853147) (lf 3293455)) (node (lf 1237015) (lf 4362592303) (lf 8302034753247350751392) (lf 116557896908816)) (node (lf 12148088997) (lf 14564335813) (lf 69826438291503) (lf 136352327729216)) (node (lf 12684992653) (lf 12396644407632502292496) (lf 16443416757) (lf 12684992653))) (node (node (lf 1140957189) (lf 4161159190) (lf 8389369941) (lf 3326257)) (node (lf 14698373275) (lf 35738289143856) (lf 56631493189671) (lf 14228414548)) (node (lf 127004935774343) (lf 1794253) (lf 1974385) (lf 16912449603)) (node (lf 11745419407) (lf 1728595) (lf 8389615707) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 91882494582086001678942224) (lf 9002984002601856041108) (lf 1139548160517701820)) (node (lf 1812127763) (lf 4362575931) (lf 15101321435) (lf 3293515)) (node (lf 532513) (lf 1614019) (lf 1007723) (lf 123156577386536)) (node (lf 876589) (lf 14027432077) (lf 811059) (lf 15772467302))) (node (node (lf 13221666949) (lf 8855301943827497320616) (lf 2040025) (lf 9408965512754617893054)) (node (lf 434197) (lf 106115557187765) (lf 1843297) (lf 3285391)) (node (lf 417827) (lf 15503843527) (lf 132507057627309) (lf 131953475846196)) (node (lf 7315267629) (lf 16040730831) (lf 1859763) (lf 138555109113976))) (node (node (lf 1122313) (lf 270245118056103956) (lf 1810525) (lf 3309861)) (node (lf 1237127) (lf 8523341871) (lf 1013430876934635680) (lf 136349106503696)) (node (lf 6641602578041397330052) (lf 118760544960648) (lf 132507192058063) (lf 14228676692)) (node (lf 4228259887) (lf 14027448465) (lf 17114783975) (lf 4228259887))) (node (node (lf 1215997189231337478) (lf 136902151184565) (lf 139103053766869) (lf 3277119)) (node (lf 6241624097) (lf 106115691421881) (lf 495453140528185382) (lf 1925155)) (node (lf 26940786663461) (lf 1925327) (lf 62129722499121) (lf 123159530176596)) (node (lf 16040452239) (lf 1745107) (lf 17114833147) (lf 16040452239))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446959) (lf 14698569875) (lf 16846119099)) (node (lf 927837190414786694) (lf 136352328261800) (lf 1008927827197329612) (lf 3195205)) (node (lf 414364153214615564) (lf 7121298999747529801888) (lf 1108012517094375590) (lf 16643981347)) (node (lf 468396903785332744) (lf 5436448837) (lf 132507192107217) (lf 136353669906516))) (node (node (lf 2483134469) (lf 132504104607919) (lf 1108007568621060294) (lf 69827243663423)) (node (lf 12013723795) (lf 35738221977645) (lf 1843423) (lf 3342673)) (node (lf 4362346513) (lf 1459208065340948484) (lf 1941613) (lf 136350717116456)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 2007267) (lf 16107044971))) (node (node (lf 4764803079) (lf 3557187603) (lf 6376104027) (lf 3252619)) (node (lf 5704425477) (lf 139101174472877) (lf 53332622934096) (lf 9663963152)) (node (lf 1859747) (lf 15503843527) (lf 1957999) (lf 13087801408)) (node (lf 7315234829) (lf 1712209) (lf 16712114389) (lf 7315234829))) (node (node (lf 2751602697) (lf 9002857885867424759972) (lf 68725987057749) (lf 3195179)) (node (lf 2147663892) (lf 140200686117039) (lf 134156258132132) (lf 12080021539)) (node (lf 6912548903) (lf 876621) (lf 140203773452495) (lf 1925187)) (node (lf 4228243471) (lf 14027432081) (lf 136905708437688) (lf 4228243471)))) (node (node (node (lf 1597573) (lf 62126769446957) (lf 50583239802900) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 1135030266232471756) (lf 3227975)) (node (lf 999887088542466190) (lf 869299194036617376) (lf 62129454243881) (lf 17046683683)) (node (lf 828759099802173604) (lf 6241755205) (lf 1085498367919390896) (lf 15033262176))) (node (node (lf 9463472261) (lf 106114751766673) (lf 1108007568620961942) (lf 69827176415294)) (node (lf 172051) (lf 68723839311917) (lf 17114587355) (lf 3293535)) (node (lf 12953329809) (lf 14295801989) (lf 13429734148749316948012) (lf 12080144436)) (node (lf 1433763) (lf 7449747535) (lf 2023651) (lf 16912449643))) (node (node (lf 10134560903) (lf 12148170899) (lf 4501428942933745877018) (lf 3178761)) (node (lf 117110136283269) (lf 1564735) (lf 123710025212121) (lf 105562780467216)) (node (lf 10773096719422698307588) (lf 13356277897) (lf 69826572574799) (lf 12885778496)) (node (lf 15906250925) (lf 62128917192781) (lf 16980549813) (lf 15906250925))) (node (node (lf 9731907717) (lf 9002857885867424645268) (lf 8389402717) (lf 3326251)) (node (lf 1270064576834265106) (lf 1581121) (lf 134156257886372) (lf 1597475)) (node (lf 6912532487) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 16107724912)) (node (lf 12819243183) (lf 15101206673) (lf 136905573990584) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 62125695639569) (lf 9003002018649834406084) (lf 1139548161054703836)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 1576312652513886286) (lf 3195211)) (node (lf 999903581216882830) (lf 581699) (lf 893035) (lf 11274838056)) (node (lf 385069) (lf 14027432133) (lf 1007699) (lf 138553498501216))) (node (node (lf 10000375941) (lf 132503030800529) (lf 16711885013) (lf 1148555360443547838)) (node (lf 5704425491) (lf 8389107765) (lf 1827023) (lf 3309933)) (node (lf 1335331) (lf 1630279) (lf 16175177901) (lf 126455917625396)) (node (lf 1417261) (lf 4058707078566841466894) (lf 2056403) (lf 136355548954736))) (node (node (lf 11208417415) (lf 32988906012708) (lf 14967070875) (lf 3244315)) (node (lf 188435) (lf 8523358271) (lf 1013431976714764448) (lf 123154966773776)) (node (lf 11342749829) (lf 118761216065732) (lf 110620845065368920025317422) (lf 138551351017536)) (node (lf 15906349229) (lf 12396716465226540220432) (lf 17114800375) (lf 15906349229))) (node (node (lf 5167521805) (lf 3355754518) (lf 8389369933) (lf 3277117)) (node (lf 119859250946194) (lf 35738289143840) (lf 495453140528414790) (lf 15033720928)) (node (lf 783718705347707014) (lf 1925325) (lf 62129856946257) (lf 16913031292)) (node (lf 16040452263) (lf 6107603027) (lf 8389615675) (lf 16040452263)))) (node (node (node (lf 872488965) (lf 91882494649641645491191824) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (lf 5570224147) (lf 68723839311931) (lf 140202833862875) (lf 3342667)) (node (lf 794657) (lf 1630403) (lf 1941739) (lf 126455112319016)) (node (lf 385059) (lf 14832738501) (lf 679987) (lf 131956831289446))) (node (node (lf 13221798021) (lf 8855234388183685070992) (lf 15101272277) (lf 3162371)) (node (lf 696341) (lf 139101174472891) (lf 53332690051153) (lf 3342703)) (node (lf 811043) (lf 13893165191) (lf 16980484301) (lf 136351522422836)) (node (lf 4094009381) (lf 16040714439) (lf 1728691) (lf 139654620758136))) (node (node (lf 22541129293831) (lf 32988905898004) (lf 53332555817045) (lf 3326245)) (node (lf 2214780949) (lf 11732696719620923932718) (lf 1859683) (lf 138548129792016)) (node (lf 1368103) (lf 118761216065672) (lf 132507192058031) (lf 15033172035)) (node (lf 7449485359) (lf 132506252353743) (lf 2089207) (lf 7449485359))) (node (node (lf 9731956871) (lf 136901614280873) (lf 123709890928845) (lf 3309887)) (node (lf 4093812749) (lf 106115691421873) (lf 495452590436827174) (lf 1335403)) (node (lf 22542605918217) (lf 1794243) (lf 508967238281003088) (lf 126458065109076)) (node (lf 8781505959783715618958) (lf 14698586323) (lf 16980599003) (lf 8781505959783715618958))))) (node (node (node (node (lf 1106053) (lf 62125695688721) (lf 1744981) (lf 2072701)) (node (lf 26940249612297) (lf 4228358203) (lf 1135030266232520916) (lf 3227973)) (node (lf 414364153214566412) (lf 869299194305118384) (lf 1108016365720617126) (lf 16644333688)) (node (lf 468400752277372936) (lf 6241787981) (lf 132507124990160) (lf 138552693194836))) (node (node (lf 2483200005) (lf 132503030849681) (lf 999917878626533526) (lf 69826438225983)) (node (lf 14161240211) (lf 4362575925) (lf 140202833862863) (lf 3277139)) (node (lf 6509830161) (lf 14295867589) (lf 68727060930637) (lf 138549740404776)) (node (lf 1433773) (lf 1695823) (lf 2007251) (lf 16108052592))) (node (node (lf 2617434119) (lf 483379) (lf 6376087635) (lf 3293443)) (node (lf 5704687637) (lf 139100905971885) (lf 53332622934048) (lf 10939924496)) (node (lf 1351717) (lf 15503777927) (lf 69826572574823) (lf 116561118134336)) (node (lf 11879686309) (lf 62128917192783) (lf 16712114357) (lf 11879686309))) (node (node (lf 9740061023700435124228) (lf 9002857885867424759956) (lf 6510321749) (lf 3244331)) (node (lf 1476558856) (lf 17114341567) (lf 129757540286628) (lf 12080930868)) (node (lf 56627600613383) (lf 745551) (lf 140203773452463) (lf 1597547)) (node (lf 7449600047) (lf 132506252353741) (lf 1121531563521802424) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 62125695672337) (lf 46734747664404) (lf 68727664771132)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 1826911) (lf 3293511)) (node (lf 999903581619568790) (lf 869298094524989600) (lf 66527500754985) (lf 17046986878)) (node (lf 792726454291169416) (lf 7315497029) (lf 132507124760752) (lf 15772418144))) (node (node (lf 10000343173) (lf 132504104607917) (lf 1108007568218308758) (lf 69826371108926)) (node (lf 3556941843) (lf 8389140541) (lf 1827035) (lf 3318163)) (node (lf 15100813457) (lf 1613957) (lf 13429788191944845393964) (lf 13087703092)) (node (lf 1532079) (lf 6375989319) (lf 2023635) (lf 16913358972))) (node (node (lf 11208302727) (lf 12550824083) (lf 14967087323) (lf 3293453)) (node (lf 98966046916740) (lf 4362592315) (lf 123709890961617) (lf 9664225296)) (node (lf 10773132750418740527108) (lf 14564335815) (lf 69826572574767) (lf 15772155968)) (node (lf 11611185293) (lf 62127843418129) (lf 2007253) (lf 11611185293))) (node (node (lf 11342520453) (lf 4228177943) (lf 68725718556749) (lf 3178801)) (node (lf 12550627475) (lf 35738356260913) (lf 1892455) (lf 1335363)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 9372026984762365821102) (lf 16643981379)) (node (lf 16040468655) (lf 16174948497) (lf 2056315) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 8117540287063797563540) (lf 1139548161054703804)) (node (lf 1204243) (lf 1548349) (lf 1576329145255452762) (lf 3244363)) (node (lf 1318945) (lf 680003) (lf 909419) (lf 13087604776)) (node (lf 368675) (lf 14832771277) (lf 1007667) (lf 139653010145376))) (node (node (lf 11074117765) (lf 132504104607889) (lf 1843417) (lf 1148555359906676926)) (node (lf 46732801122323) (lf 8389107757) (lf 2089183) (lf 3342701)) (node (lf 303139) (lf 1468216364241534982) (lf 139104396091597) (lf 12080472116)) (node (lf 3288703013) (lf 14027448519) (lf 2056371) (lf 138554572243056))) (node (node (lf 13355901063) (lf 32988906012692) (lf 14698569883) (lf 3178789)) (node (lf 188423) (lf 69823350956079) (lf 1013431976714698912) (lf 126453501706256)) (node (lf 12148121765) (lf 972891882010476680) (lf 110621361578709332567638062) (lf 139650862661696)) (node (lf 1433647) (lf 15101206735) (lf 16712130791) (lf 1433647))) (node (node (lf 9887797121270329483268) (lf 4161060886) (lf 123709890978005) (lf 3162431)) (node (lf 4093911067) (lf 35738289045536) (lf 495453140528414758) (lf 15435874339)) (node (lf 1035923583015338118) (lf 1695939) (lf 62129856946225) (lf 17046683715)) (node (lf 12819226767) (lf 5704933395) (lf 8523833435) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 9003002018649834291348) (lf 1139544861982818492)) (node (lf 10134659219) (lf 4094124085) (lf 15101321435) (lf 3178833)) (node (lf 4362346513) (lf 1728707) (lf 1958123) (lf 11275165736)) (node (lf 483375) (lf 15906480325) (lf 67076786634802) (lf 136354877866086))) (node (node (lf 1105927) (lf 1466419) (lf 16711885013) (lf 3187075)) (node (lf 3556941829) (lf 139100906021045) (lf 53332690051105) (lf 3252619)) (node (lf 1351843) (lf 1892551) (lf 16980484269) (lf 138550545711156)) (node (lf 3020201997) (lf 16040845519) (lf 9224480056518695862450) (lf 139654889193596))) (node (node (lf 2751537159) (lf 99517816152213) (lf 6510321755) (lf 3162407)) (node (lf 1543675913) (lf 12953575611) (lf 13060772241828601151522) (lf 139647641436176)) (node (lf 3154452519) (lf 118761216049288) (lf 140203907735759) (lf 15033983072)) (node (lf 4228243495) (lf 123709085573265) (lf 2023655) (lf 4228243495))) (node (node (lf 11745239183) (lf 136902151184553) (lf 139103322218709) (lf 3326271)) (node (lf 270233571573268492) (lf 106115691389105) (lf 1108016365720846534) (lf 1925283)) (node (lf 57727112224777) (lf 1925339) (lf 508967238281003056) (lf 14227955796)) (node (lf 1450033) (lf 14295916691) (lf 16980598971) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 51132995510293) (lf 68726792364093)) (node (lf 44533509529617) (lf 4094124059) (lf 1135030266232520908) (lf 3293509)) (node (lf 10805797015) (lf 869299194305118368) (lf 9076870067985174806694) (lf 16912449571)) (node (lf 468400752277356552) (lf 7315529805) (lf 132507124990128) (lf 139652204838996))) (node (node (lf 4630683653) (lf 106114751766697) (lf 1108007568621060246) (lf 69827176546398)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 15101321423) (lf 3211615)) (node (lf 6510092321) (lf 1679557) (lf 68727060930605) (lf 139649252048936)) (node (lf 1417379) (lf 5436465223) (lf 2007219) (lf 16643981419))) (node (node (lf 4764917767) (lf 417811) (lf 8255168603) (lf 3326211)) (node (lf 46732801122309) (lf 864795044787683500) (lf 53332622835744) (lf 92368640737296)) (node (lf 29140078370853) (lf 14027382981) (lf 62129856897103) (lf 123158187999296)) (node (lf 12685025453) (lf 53331750412305) (lf 2072821) (lf 12685025453))) (node (node (lf 9731907719) (lf 9002839869819446395028) (lf 68725987057741) (lf 3260715)) (node (lf 2147663880) (lf 17114325179) (lf 134155586797732) (lf 12885426211)) (node (lf 3154436103) (lf 876623) (lf 131407143362735) (lf 1925315)) (node (lf 4058562945784431820814) (lf 123709085556881) (lf 1121531563521802424) (lf 4058562945784431820814)))) (node (node (node (lf 1335431) (lf 35737416572945) (lf 50583239688212) (lf 68726725247036)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 69825498701915) (lf 3342663)) (node (lf 999903581619568782) (lf 1597507) (lf 66528037642281) (lf 98967321215016)) (node (lf 828755251310133384) (lf 5167947789) (lf 132506990543024) (lf 131956428636256))) (node (node (lf 11074084997) (lf 106114751733905) (lf 15101272277) (lf 1148555360443678942)) (node (lf 5704425491) (lf 4094074925) (lf 17114587355) (lf 3309923)) (node (lf 15101075617) (lf 14295867589) (lf 16980517101) (lf 116560312827956)) (node (lf 1925295) (lf 7449731143) (lf 2023603) (lf 17046683755))) (node (node (lf 13355786375) (lf 1482805) (lf 16846135515) (lf 3326221)) (node (lf 116558232961156) (lf 69823350956091) (lf 1013431976714764496) (lf 13087408144)) (node (lf 11611218085) (lf 14564253833) (lf 69826438291535) (lf 131954281152576)) (node (lf 15906218149) (lf 62128917192721) (lf 2007221) (lf 15906218149))) (node (node (lf 11342585993) (lf 4161159206) (lf 6241820749) (lf 3211569)) (node (lf 14698111123) (lf 35738356260897) (lf 61029808365639) (lf 1597603)) (node (lf 127005338443943) (lf 1679555) (lf 9372022478413690945710) (lf 16644595832)) (node (lf 12819226791) (lf 132506252353681) (lf 8523849851) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 91880723694654925561987088) (lf 9003002018649834406036) (lf 1139548161054572732)) (node (lf 1543675923) (lf 35738222026805) (lf 1576329145188302926) (lf 3260747)) (node (lf 270353) (lf 811075) (lf 876643) (lf 116559507521576)) (node (lf 483373) (lf 15906513101) (lf 811091) (lf 15435915366))) (node (node (lf 11074183301) (lf 7084346957107568115856) (lf 16711950553) (lf 1148553160883421374)) (node (lf 172037) (lf 95509714830349899919687724) (lf 17114587343) (lf 3211631)) (node (lf 319523) (lf 1695943) (lf 139104396091565) (lf 15772057652)) (node (lf 4094042157) (lf 14966989007) (lf 1859795) (lf 139654083887216))) (node (node (lf 13356032135) (lf 29140413874196) (lf 9224371956933029675162) (lf 3227941)) (node (lf 1237139) (lf 8523341883) (lf 1013431976446263456) (lf 15771762704)) (node (lf 12148056197) (lf 114362498449544) (lf 140203907735783) (lf 14227767363)) (node (lf 3288719399) (lf 16174948559) (lf 2040055) (lf 3288719399))) (node (node (lf 112161729912964) (lf 106115288703145) (lf 139103322218715) (lf 3211583)) (node (lf 4093911061) (lf 35738154827808) (lf 468430992672604198) (lf 15436374118)) (node (lf 1384489) (lf 1794255) (lf 62129856716849) (lf 17047249022)) (node (lf 16040583343) (lf 12470404363979179180050) (lf 8523833403) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 132503030849705) (lf 14564352151) (lf 2089087)) (node (lf 10403094675) (lf 68723570860085) (lf 15101321423) (lf 3211601)) (node (lf 6509830161) (lf 1859779) (lf 1925347) (lf 15771959336)) (node (lf 876591) (lf 15906611405) (lf 2023669) (lf 138553901154406))) (node (node (lf 1543577607) (lf 434227) (lf 16711950553) (lf 3195139)) (node (lf 5704425477) (lf 106115557138605) (lf 53332689952801) (lf 3187075)) (node (lf 1368227) (lf 1630343) (lf 15906480301) (lf 139650057355316)) (node (lf 7315234853) (lf 16040714383) (lf 16980582645) (lf 7315234853))) (node (node (lf 1140924421) (lf 101716973625493) (lf 68725718605909) (lf 3211559)) (node (lf 2214780937) (lf 140200686117051) (lf 1892579) (lf 11274616867)) (node (lf 56628003282983) (lf 647245) (lf 140203907735727) (lf 15435874371)) (node (lf 3154436111) (lf 15101206733) (lf 2039929) (lf 3154436111))) (node (node (lf 13892722831) (lf 136352328261812) (lf 139103322218701) (lf 3350935)) (node (lf 414348759649124364) (lf 106115557171377) (lf 1108016365720846502) (lf 16107044899)) (node (lf 216195324652584968) (lf 1053962173398220994) (lf 508967238012370992) (lf 15772319828)) (node (lf 35737416622121) (lf 1794259) (lf 17114816731) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9aa3dfc0c101c5 0x18aa130c2610b4e 0x164c204426b8bde 0xb8c0d845a78c12) (w 0x164c31542df85be 0x18742d086188f83 0x187606082548c33 0x12c421147c3847e)) (q (w 0x166413947c58bb6 0x168c27547c789ee 0x57413744e589ca 0x19940a581a305b2) (w 0x190431e86430caa 0x18a2275c0030c76 0x16cc31747c98a8a 0x165413847cb8b5a))) (q (q (w 0x10742d284148f9b 0x107611f8270882b 0x1f3e2e485f90c25 0x10aa3e8c5db084d) (w 0xcdc212c4250b5a 0xcac20c442b893e 0x2e412a47d38196 0x5d23ebc2a50fab)) (q (w 0x14bc39e47d983de 0xb840d847db8e72 0x17e430b42e185ba 0x17ac2cf85e88fbb) (w 0x17ae36086928bd3 0x1f7e16085cb0fb9 0x134a3f0c5bf0bc1 0x1f423f1c12f0952)))) (q (q (q (w 0x1cbc39f83f9096a 0x1f9e284857e8fcb 0x13823f4c2e50c65 0xcf428147eb8a5e) (w 0x1fbe19e84288fdb 0x18523f8c3250825 0xcfc21247f38bf2 0x1fde169862a8feb)) (q (w 0x6c23fcc4a10fe9 0x77c13747fb844e 0x8fc12b41df83c6 0x1164291861a8ffb) (w 0x17142df873c8fff 0x200e29786189003 0xdac33486ad0d31 0x175c2f248058346))) (q (q (w 0x172c2df873a8bcb 0x202619f8016900f 0x202e2e582c10c2d 0x19aa406c46501fd) (w 0x5a335c1a30c92 0x1862382c7050ede 0xcfc214476f8a6a 0x202618d8808901f)) (q (w 0x1612408c5f50c55 0x17ec22b48138a5e 0x205e23f84ce902b 0x68a40cc59b0819) (w 0x114426946698cd2 0x15be1dd856e88a3 0x206e23582b30c19 0xbd240ec3290831))))) (q (q (q (q (w 0x138a40fc2d30422 0x45417b48218a46 0xf0c02c835c9047 0x209e2f7860c904b) (w 0x20a61c9839709c1 0x9ba415c2d305e9 0x17042f3482d85a6 0x20c611f8252905f)) (q (w 0x16f2419c32909cd 0xacc12948358c06 0x20e62ca860c906f 0x1ada41dc59b04a9) (w 0x20f62a9836b0bd6 0x9ba41fc2a505ed 0x17e43174841847e 0x211635e86409087))) (q (q (w 0x1502423c0030cca 0x212627084e7039e 0x212e15e82c50361 0xdac00188450d29) (w 0x2136165826e908b 0x16f2427c53b09c1 0x98a428c24d0bfa 0x544271485382aa)) (q (w 0x191e324864690ab 0x1822324c0a9081d 0x148c30448579042 0x18f4340832290b3) (w 0x21761b5869110b7 0x210242fc5ef0c11 0x314205486185a6 0x1654137486388ca)))) (q (q (q (w 0x219e10882f690cb 0x1782434c1270989 0x166c12b486b8b82 0x1832436c40b0182) (w 0x14e41bf486f854e 0xc6c2c68587076a 0x16340e5858490e3 0x21d62e085e290e7)) (q (w 0x10ce2e184330bc1 0xa9c2e1c12705e5 0x21e630081b090ef 0x182a43dc23f04e5) (w 0x15d4305487d8a4e 0x22061e784c690ff 0xa441c3c30991 0x1382320c6430c82))) (q (q (w 0x166c20546438b82 0x148c19085a6910b 0x207a443c4e309ce 0x18c073481f824e) (w 0x222e1ff88349113 0x14aa446c38d0c11 0xdac348863d0d62 0x22460b781b0911f)) (q (w 0x103a449c0c10ff9 0x211c0d148958182 0x225e09284c8908f 0x95244cc0c110d9) (w 0xa9c060889b8b2a 0x8fc12a486f90de 0x227e23184c8913b 0x9ba332c6650345)))))) (q (q (q (q (q (w 0x164c30448a18b32 0x1a541b548a38816 0x229615c81b08d2b 0x1024453c5930c19) (w 0x22ae29f84e29153 0x1322456c40110a1 0x2ec20748af88ca 0x30412b48b188ca)) (q (w 0x22d605d80e89167 0x18c07448b78236 0x22ee29e84e29173 0xa45ec5950c55) (w 0x102a31ec63d0c76 0x216c31d48bf88ca 0x1194262463b8006 0x230608d84c490b7))) (q (q (w 0x21e2461c48d0989 0x118c26248798a42 0x231e05d840a918b 0x23262ff84af0c71) (w 0x22fa465c0d501cd 0x166c41648cd8176 0x23462fc8630919f 0x189a469c2a50f85)) (q (w 0x2f407448d58b2a 0x23662bb84c691af 0xbda46dc33109cd 0x17bc40d48dd824e) (w 0x237e41c82549037 0x238611f82a70fa9 0x238e05c82b304a9 0xca41ae48e5847e)))) (q (q (q (w 0x23a6194841291cf 0x109a475c2b30c39 0xa3c2de48ed87f2 0xac4305428f8522) (w 0x17ac35342918a4e 0xbda2f5c49706d6 0xf3c26448ef842a 0x229615f88a491e3)) (q (w 0x96a479c43f10d5 0x128c26848f5828a 0x139c1ce84e291ef 0x23ee08c82f691f3) (w 0x23ea47ec3f90831 0x11c430648fb855a 0xe5c2c348ff8566 0x88445249018b1a))) (q (q (w 0x1792481c30b060e 0x71413145e5886e 0x16d60e586150b6a 0x242482c4710815) (w 0x1514313490780fa 0x242e26f85029213 0x108a486c5650361 0x10a2487c3ff0932)) (q (w 0x1eb445249118802 0x12a431949138582 0x1a0e3608682922b 0x133a48bc0bb1209) (w 0x154440249198912 0x170439d491b8a9e 0x247e0b184f8923b 0x1362490c59109e5))))) (q (q (q (q (w 0x249623f892387be 0x135a493c5ef0c4d 0x7a418549298946 0x24ae15f88a505c2) (w 0xc1c186822b05c1 0x88403e81fa925b 0xafc452892b05c2 0x11c441341fb925a)) (q (w 0x24be1f4858c9257 0x982476c42f11d9 0x13a2498c02d005e 0x14c0b949338a46) (w 0x14bc30a493583de 0x1e042a2877a926f 0x24ee02785029273 0x98a49ec545124d))) (q (q (w 0x99a49fc5a30b72 0x13622d1c5a30b72 0x191c0014941872e 0x250e2ec84fe8c8f) (w 0x10924a2c4990849 0xd041ad49478942 0x252e25087d09293 0xf024a6c5450af9)) (q (w 0x21e431843c180fe 0x3400280ce929f 0x254e23e841692a3 0x6c24aac1ed10f1) (w 0x18524abc2c30576 0x137c27e49598b8e 0x25762f7862892b7 0x18dc319855f10f1)))) (q (q (q (w 0x2586292885c92bf 0x184c4b1c5b109d1 0x6c4173863292cb 0x16a431b496790f2) (w 0x4fc49a46358c6a 0x15a628e85688c6f 0x10aa2b5c51d0ad5 0x4fc0b9442b886a)) (q (w 0x5d609f817482e7 0x15022b6c51d0ad9 0x4f40ac45418a36 0x1f6609f87d882b3) (w 0x10ca2b7c51d0add 0x144c29644338bae 0x14ae289852a8a5b 0xfda0b6c13702d9))) (q (q (w 0xc4419143f7862a 0xcd618983348647 0x154a2aac5150aa9 0x145c26e45538a2a) (w 0x52e09a814a89bb 0x1fe20a6c1350299 0x173441947f9886a 0x22ee2e388ba9067)) (q (w 0x259246dc5cd11b5 0xb142da49358b8e 0x21c60d488708b6b 0x2582496c12b1259) (w 0x145448d49618a26 0x7ee09581fa9237 0xa275c13509d5 0x18fc00146458c8a))))))) (q (q (q (q (q (q (w 0x18fe33081a28007 0x68a330c6630345 0x1a441b541a38cce 0x199e349836a8cc7) (w 0xdaa348c69706d5 0x1a6c1b546938d32 0xfde35283f686d7 0x19d226ec6af09b9)) (q (w 0x1afc32e46758d7e 0x18fe35f863e8cbb 0xa331c6bf0cc5 0x1b0433040038d82) (w 0x199e36086668cc3 0x1a1232bc6bd0cad 0x1af434546858d7a 0x68e35c81a28d17))) (q (q (w 0x1932348c6b90d21 0x1ab4328464d8d5a 0x1a1e35686868ca3 0x1a82346c6ad0d19) (w 0x1ab435546978d5a 0x191635686448d33 0x19f2349c6ad0d25 0x19fc32d467d8cfe)) (q (w 0x193e33f864e8cb7 0x5a338c67f0ce1 0xdd400b467f8ece 0xc7618e801686eb) (w 0x5a18cc319002d 0x1d9400b469b8dd6 0xc3e18780168d43 0x5a18dc31b002d)))) (q (q (q (w 0xdbc00b431f863e 0xdee1bd801686df 0x5a352c715002d 0x1d0c00b46ab8eb2) (w 0x1abe3b980168d5b 0x5a35cc777002d 0x1d8400b46bd8ed6 0x1b063ae80168d7f)) (q (w 0x5a375c72d002d 0x541bf40178d9e 0x1b3e377837e802b 0xdfa005c00b06fd) (w 0x1bf436740118022 0x19fe37e867e86ff 0x1a8234dc1330d35 0x1bb418746a18df6))) (q (q (w 0xc7e0a1831e861f 0x1a9226ec13b09b9 0x1bc435546a58dc2 0x1ab637486ac8d57) (w 0x1ae2357c7090d5d 0x1c0435e46b98e1a 0x1afe37b86be8d7b 0x1baa360c6f30d81)) (q (w 0x1b1400b46cf8dca 0x16d62e585b4802f 0x183a362c31112c1 0x90442346eb9266) (w 0xfa447346ef8486 0x4400a87048dfb 0xd7238ac7a90016 0x1612396c3e9065a))))) (q (q (q (q (w 0x99a3a1c53107ca 0x1cca133c1510496 0xbd23acc7390a8a 0x71c4aa475d842a) (w 0xc2c18386330c6a 0x71e2ed84b505ca 0x21123b0c29505ed 0x10b23b2c3f507e6)) (q (w 0x206412a4767891a 0x57c0b288468ed7 0x1dde2fc86328ee7 0x8ae11582210361) (w 0x10b240cc0d30c81 0x58c27a4845867a 0x20462478810908f 0x239e1e283cb06d5))) (q (q (w 0x1602499c0b701d1 0x6123ffc4c90ffe 0x15f24b0c0e704da 0x6024b2c5130a2a) (w 0x29a4b4c137026a 0x14b2053c40101ae 0x103a4b5c6930d66 0x91c138496d871a)) (q (w 0x116c204496f81a6 0x25ce24784c492e3 0x12d43bb497588b6 0x176c3bb49778bb6) (w 0x25ee25a82e512f3 0x38a4b9c45d12e5 0x58c27b497d8156 0x324065830e92ff)))) (q (q (q (w 0x260e1cf86169303 0x1fc24c2c3370f89 0x12b438a49878902 0x2ac32249898966) (w 0x4400a86ac9317 0x4435c498d8016 0x102a4c7c7b10016 0xb94184499188b2)) (q (w 0x26561e584c89327 0x265e28985150af5 0x1fd240cc0d51031 0x68c33c47f581b2) (w 0xc224ccc28505b6 0x1464304499b8596 0x267e2188416933b 0x1832407c0d9101d))) (q (q (w 0x268e15089a18be6 0x1f4a4d2c5db0c71 0x36438247d38ba2 0x76c31449a781ae) (w 0xc4420449a983b2 0x76c31649ab862a 0x21944d449ad83b2 0x1a72432c1d903ae)) (q (w 0x26be1e9869d8cc6 0x26c62ee833d0845 0x26ce1fc8431084d 0x9d24dac59909ed) (w 0x26724dbc1d903ae 0x4d40c1499d8a26 0x6dc30749b9826e 0x268614d89a09377)))))) (q (q (q (q (q (w 0x1d524dec12b1325 0x11c27b49bf896a 0x270e2ab879e9383 0x271603080bf01d1) (w 0x271e1d683b109e5 0x1ef24e0c0451381 0x155c2c649c9896a 0xd941b083d29397)) (q (w 0x1a54055864086cb 0x267e1fc899e939b 0x189a4e7c26d0305 0x18aa4e8c5190a2a) (w 0x275616789d38bee 0x155c4ebc33d09f9 0x276e291861293b3 0x124426383ab0c4d))) (q (q (w 0x277e16782f293bb 0x232a4f0c03b0631 0x940c149e380ba 0x2bc04d840a93cb) (w 0x26ee0dc89ba8137 0x279e1fc84310fdd 0x244e16087091225 0x27a62ed85570a09)) (q (w 0x10924f0c13d13c1 0x123421249eb81a2 0x26324f7c0d113db 0xccc4f6498d8e9a) (w 0x18a24f8c0d113db 0xe6c24349f38bee 0x14dc3f949f58832 0xc6a4fbc5cb058a)))) (q (q (q (w 0xe1c2d349f9802a 0x1aec2a949fb8706 0x1aee34586948aa7 0x277a4fec55709fd) (w 0x81c33449df8536 0xb5417a49ff83fe 0x10b42db84fc9403 0x18e2501c33d0aae)) (q (w 0x13f431b8a058b62 0x17742ab89e91406 0x32440e4637867a 0xfcc20449e98ba2) (w 0x281e16f895e9407 0x8b411182df129d 0x28261728634929f 0x2402505c12b0611))) (q (q (w 0x28362ab894f0aae 0x26c621883f91361 0x283e06883330849 0x121a508c33d06b5) (w 0x17f430a4a1386ee 0x210c0fb8966942b 0x278250bc9f712f2 0x11ac2624a198022)) (q (w 0x257e174895e9437 0x2876248848f0d25 0x287e248848f0d29 0x263a4b8c3f312e1) (w 0x1e1a4c7c7b1002a 0x150c3164a21896a 0x240c0fb88a49447 0x7ee095892d03f6))))) (q (q (q (q (w 0x240e11682230361 0x28960a0813d04c5 0x10b24fbc9f705bd 0x28a60688a278666) (w 0x28ae21685b70a05 0x1bc43bf81fb0da1 0xcdc19f89f8945b 0x5400886bc93f3)) (q (w 0xfe43e94a2f8f4a 0x28ce15582f69463 0x28d6068833d0849 0x28de19b84b30845) (w 0x140c27e81f302e5 0xd6c01883529473 0x28ee06484188063 0x51451ec1630301))) (q (q (w 0x29060fb856a947f 0x1fca521c9791086 0x12c1aa49839306 0x291e200831c948b) (w 0x292629a84810f9d 0x15b2525c5d30bc1 0x26ac3ab4a4d8772 0x294625a8638949f)) (q (w 0xcd24e3c9c7098d 0x1a1c3594a538092 0x295e2958a558646 0x206452cc16b04e5) (w 0x296e33486650c8a 0x29761d583a709e5 0x12ac21149c7938e 0x27662ed89d894bf)))) (q (q (q (w 0x164431c854309e9 0x182a530c60d0bda 0xdc42424a63854e 0xac03b44858916) (w 0x216a015c08f0122 0xf5426b448b8242 0x7d40414a65894e 0xddc24e810d0216)) (q (w 0xcc1d080768107 0x7d604580910392 0x253a24ec47d0829 0x1392533c5d90aae) (w 0x13449d4a698a46 0x29ae298858e9277 0x239a536c5cd0831 0x1514316464f8c9e))) (q (q (w 0x29c624687f494df 0x139a539c3c306ad 0x138a53ac59f0b56 0x138a53bc53302aa) (w 0xfe42144a7989be 0x32c06486a48853 0x29ee1fc84128197 0x1dda2f3c4390bcd)) (q (w 0xafc4294a7d8ba6 0x23a621d88e890a7 0x26ee15589bb05ed 0x441ea8a450855) (w 0xcfc23a841108f6 0x29fe1f484d6948b 0x11142054a81886a 0x4e413744458886)))))))) (q (q (q (q (q (q (q (w 0x3042064a83826e 0x1032542c311062a 0xc4418a8a878176 0x2a2e05c889c9513) (w 0xe420b4a8d854a 0x46c0714a8f8826 0x24aa549c0bb1523 0x46c2644a95855a)) (q (w 0x2a6623189aa952f 0x46c54dc0b901c5 0x2a7e09380e2953b 0x18a2550c2d30eb9) (w 0x8fc2ce487f90fe 0x209a551c317062a 0x11c44d54aa5855a 0x2a9e2af86349357))) (q (q (w 0x133a554c5cd082d 0x105a555c3e9086a 0x13f2556c4270b3e 0x2abe2ec85630672) (w 0x2ac62ec85570c5d 0x137c4ebc5dd13ad 0x14bc2e386129567 0x15742528634956b)) (q (w 0x54005830e956f 0x31415282549573 0x2af62e782669577 0x177419e84df1471) (w 0x2b060e78158957f 0x25fa3f7c5dd0fdd 0x1caa561c3170626 0x12a431a4ac5950a)))) (q (q (q (w 0x157425b8634958f 0x17e416186149593 0x1d5a565c53d0b8e 0xc4418a842f150e) (w 0x2b3626f8832950f 0x38a567ca890ead 0x2a143ab4ad18176 0x2b5616982f295a7)) (q (w 0x2b5e20b839b0831 0xbd24fac9f5082d 0x1704525420f841e 0x1fde2f787f695b3) (w 0x135a56dc2d30f91 0x1542134add825a 0x10e42f040558846 0x2b16562875695bf))) (q (q (w 0x10b256fc5d715bd 0x14bc2714ae181b2 0xf0c24684ce95c7 0x1400680cc95cb) (w 0x18bc520863295cf 0x2bae19484e095d3 0x2072576c2330b19 0x17244c3481d8b9a)) (q (w 0x1fd24c3c3f90862 0x10c42124aef8966 0x17242e58ac495e3 0x25064a0861895e7) (w 0x1fd257ac11905e5 0x114c2284af78946 0x114e2a2895c88a3 0xd4c1fe804f0639))))) (q (q (q (q (w 0xca44748833005e 0x2be637683e90dfa 0x1b3457dc0bb1171 0x2be43ab8115025a) (w 0x26ac41987568d9b 0x544271852f0ee2 0x173c54386cd0e26 0x1b341f484d88d9b)) (q (w 0x23a43ab46cd950e 0x173c36685b71512 0x17b42ed89148d9b 0x209c30682cb0eea) (w 0x1dc408a82ad05e6 0x1b3422c8a4f08fa 0x26ae2fe89028d9b 0x1b36366812f0e81))) (q (q (w 0x29fa55cc0111571 0x1b363668a870946 0x285208ec11d05ed 0x1d8c55c4a158a5e) (w 0x162e0f5858a94ff 0x104a55cc4df09cd 0x1d8c4c083f9148a 0x11ec2db88489303)) (q (w 0x260420a881d093a 0x173c54487570652 0x12763668a870ec6 0x24da366c4991029) (w 0x127456249378b8e 0x291616982f09303 0x2a261db83b90c69 0x2a453f83fb12a5)))) (q (q (q (w 0xa5416f82551512 0x1f3c3ee81d3072e 0x1bb63b186ed0b92 0x1bb43e7c8e30ee1) (w 0xa543ea46ed847e 0x1dc42e486170fab 0x8fc37687750bde 0x1f5c3a046ed8bda)) (q (w 0x1bb6551823f0dda 0x2a1c37684a3099d 0x1bb624e872b1302 0x2604376847d0f9d) (w 0x127624e872b047e 0x1fc2376c32906a5 0x8fc47547758b92 0x1f5e155887c8f9f))) (q (q (w 0x9c243ec14d030d 0x2b72475c23f05a6 0x175c2f349818952 0x29fe108857e8bcf) (w 0x178a543c5f9126d 0x1632551c5c504f2 0xee42c34ac587ae 0x46c3ad4add8b1e)) (q (w 0xa541794af9893a 0x2bfe26f84e095fb 0x209607488250991 0x2a422c8b018236) (w 0xca41fc881d0826 0x2a643ab84310b9a 0x209254cc49d0eb6 0x106420980a908b2)))))) (q (q (q (q (q (w 0x2b3c218832907f2 0x2a643b88af315f2 0x1bb224ec49d0eb6 0x20fa376c33707ae) (w 0xedc1aa48258242 0x29ee1948a7a907f 0x1d7254cc3ff084d 0x16dc2704acf8252)) (q (w 0x139c56084e095e7 0xd72560c5a50b6e 0xf0c26a4af987d2 0x14bc3094b03891a) (w 0x104a582c5c70bf2 0x186a583c47d0b92 0x12843174b0988b2 0x7360e681589617))) (q (q (w 0x2762586c0ed0525 0x1ac1aa4b0f89be 0x2c00a86aa80d7 0x291a588c77f0022) (w 0x17742128427068a 0x5441248262948f 0x1fee10e87fa9627 0xdaa58ac5d909f9)) (q (w 0x279a58bc3910886 0xb6440249e78bba 0xec0ac4b1985ae 0xf061ec83c08077) (w 0x71a4c9c12f1325 0x118c45441c7825e 0x11dc1ff86cc9637 0x16cc2d689148d9b)))) (q (q (q (w 0x74c14581b08b5b 0x28ba58ec6170c26 0x952517c7a50016 0x173453d46ef8dde) (w 0x176c1ff8a5e94f7 0x242e19e890a94bf 0x1fc229fc53f09d1 0x6fc30747f188f6)) (q (w 0x7e41df856a963f 0xac458f825283f3 0x2c86125869a963f 0x1392046c3c30119) (w 0x151427a4b238642 0x28c2592c13b026e 0x84c4b44a318862 0x2ca608c80e2964f))) (q (q (w 0x2cae09c81371059 0x1b7c2868abf0de9 0x1fec0b7818a957f 0x9dc0a88b130362) (w 0x143c28486df0dea 0x4cc297853d0dfe 0x2cb616085cb0df2 0x22ea597c5cb15bd)) (q (w 0x282c3614b3182aa 0x60c4b4806303fa 0x203a505c135026e 0x240c2c784e106a2) (w 0x28542ee84df0b66 0x2cb437f86f50c2a 0x282c55f850f0a1a 0x1b9c16082770dbe))))) (q (q (q (q (w 0x1be409982cb05a6 0x2a0c59787030b96 0xfe4218881c9417 0x2cb61608936957f) (w 0x1c2c54182cb12ed 0x2342505ca0b1667 0xb2c5414b358bb2 0x2cb44d58304966f)) (q (w 0xb0450586f90266 0x2cac37349ab966e 0xc124d5cb331356 0x4cc58987fb166e) (w 0xb0450585cb0df2 0xb2c0fe8304965b 0x1b7c2878a8312d2 0x1bfc50582c1165a))) (q (q (w 0x26ae59787031356 0x4e409b882d1665 0x186a4d5c9ab0dce 0xbdc22c8523052a) (w 0xf3c09484c90b02 0x7cc2814a0b842a 0x175c2e285e0965b 0x16cc21645c58872)) (q (w 0x2422599c639165f 0x17643194b37891a 0x2cee28684f49673 0x150c2d98a2709f5) (w 0x18cc2d9884489f7 0x2a0c16584b50bb6 0x4e409b827301a2 0x18ca59ecb2b0e16)))) (q (q (q (w 0x4ec09b863509f6 0x2a0c16584b50bb6 0x4e409b827301a2 0x1bd227dcb2b0e16) (w 0x6c227dc4fb167a 0x62c0b788a51626 0x1be409982310a66 0x138c27d86e704ee)) (q (w 0x2cae26f85cf02a2 0x229413189311641 0x62c0c8817102de 0x1b9c13b86f90266) (w 0x89c2a04b2189f6 0x138c2738b21064e 0x2cac2e784df02a2 0x89e27d86e71356))) (q (q (w 0x24408884b51499 0xb2c0fe86c30256 0x1445418969164e 0x28e40f980531276) (w 0x143c26f850309fa 0x177427d86e70dfe 0x1b7c19e85c50e06 0x1d9c3134051844e)) (q (w 0x14c2f7859d07e2 0x276451c85430e16 0x4ec09c850309fa 0xcf42ee89ab0e0e) (w 0x14626f8051044e 0x2c4a113c3fd13d1 0xae613b85cf0572 0x2a437fc11701d1))))))) (q (q (q (q (q (q (w 0x1b4361869b04ce 0x64402c806900de 0x1fec0a882770b9e 0x4cc27d86e70572) (w 0x2c9410d41338df2 0x1a3c33e867105b6 0x13dc03183af066a 0x2a0c4b489b909ea)) (q (w 0x65409d8001026e 0x143427d81a10336 0x14437a81330dbe 0x95a000c5c50e06) (w 0x157456240518172 0x4de23089948267 0x1b8c09a813900a1 0x157c4ab40018002))) (q (q (w 0x4d623f894080a3 0xfe42e4842f12a5 0x173422c8a8e8273 0x65618b84dc8277) (w 0x29ea0cdc43515ed 0x10ec37e41a18862 0x99e11a89bc8437 0x285218bc5cd11d1)) (q (w 0x10c437644dd8b8e 0x17162898b1689f7 0x25aa33ec5f91305 0x1764506469b8a26) (w 0x1b7e2ed8a428d87 0x284a107c123041d 0x82c51946e386da 0x14042d585048dcf)))) (q (q (q (w 0x14161b986c28a03 0x285a361c46d13f5 0x1bc36c46ed8bb6 0x27448846f58e46) (w 0x116c230836a8df3 0x405b898a8dfb 0x1c1e00a8a188e07 0x1c2e0b2805d0305)) (q (w 0x13d231dc0010c75 0x76c0ec87679142 0x176c1ff842c9143 0xdac22f840891d3) (w 0x244600086470c76 0x2506236888d0811 0x5324a9c1b50299 0x147448649698caa))) (q (q (w 0x5a486c5d90a0e 0x1b5c008800b002a 0x176c250842c92d7 0x75c0f0857e9307) (w 0x26ae2178b069317 0x1a6a4dcc2e51229 0x26f62bd857f0372 0x10924ecc2ab0c19)) (q (w 0x291a4f4c04b009e 0x4c00384a301ae 0x177419e890e800f 0x1ae195806a921f) (w 0x13424fdc7cd0c51 0x90430e49919322 0x1f862eb87e0941b 0x1dca48dc0011235))))) (q (q (q (q (w 0x431e47738002 0xe00080028c7b 0x191a3b2c0010ec9 0x432046478002) (w 0x191600086448c83 0x19aa334c0010cd1 0x4332466b8002 0x18fe000863e8ccb)) (q (w 0x68a330c0010cc1 0x440241a38002 0x27fe00089fe900b 0x26624e6c0011399) (w 0x440c49998002 0x284e0008a5a9033 0x1bba50ac0011631 0x1a1419140018002))) (q (q (w 0x285e32286688ddf 0x196032863d0c95 0x52c325c6450cb1 0x2c00886c09433) (w 0xdaa521c78d002a 0xb344ff4a4d8c8e 0x286a52dc2f305ee 0x166427a4a7b8242)) (q (w 0x2b160b18a8384e6 0x120a57bc52f0b1d 0x2c1e30a86190bf6 0xd52028c05111a1) (w 0x2a3c01688d1872a 0x2242589c32515ae 0x11540794891827e 0x9450c40a5814a)))) (q (q (q (w 0x2102079c25304aa 0x2854402895d03c2 0xac414f846d08be 0x189c1d4857a88ab) (w 0x6b41634a198a96 0xd1428141ad834a 0x237a1a2c5dd02e2 0x1c7a58bc471018a)) (q (w 0x161258cc7a50462 0x2c8628d851d07d2 0x256628d852112b1 0x1eb2592c4630815) (w 0x146c22c84630c32 0x146c2e68aea964f 0x8d43d24aeb8a3e 0x14744eb4b2b8dae))) (q (q (w 0xbec4ac4b3d8a3e 0x13fc02b84fc85f7 0x185259fc51f0a3a 0x2d0628d85210b96) (w 0x6125a1c16304dd 0x8fc5a14b4582c6 0x2d1e2df86149687 0x2c6248dc91b0c51)) (q (w 0x23c258cc5090a1a 0x18c59548f1824a 0x58c4ae81850a8a 0xb2c0fe82e50f62) (w 0x8c438f8b3d0f32 0xb943d884530f4a 0x1eb459e87990596 0x2cf43cc8b1905f6)))))) (q (q (q (q (q (w 0x146c2908b4685f7 0x170417e85e69657 0x17a217dc2fb0f52 0x161401d827906a2) (w 0x6a42e0864309c6 0xbf628f851b0a3a 0x138a1a8c11f115d 0x147c28d81fd147e)) (q (w 0xbf43d48b190e3e 0x179e06080e485fb 0xf0c5218463112d 0xdcc28e85851642) (w 0x1eb428d837d06f2 0xbf42e685c70efe 0xde41b9823512d6 0x1a741e842fd86fa))) (q (q (w 0x28fe2eb88748d3b 0x209c14a812b060d 0x2d1e2ed86309643 0x118c5908b498f62) (w 0x2c863bf851d0a42 0x1eb42e384830c25 0xdcc29084b91642 0x2b1a590c51b06fa)) (q (w 0x1f0c39b4b4b8a3a 0x12225a6c2950582 0x189a5a7c37d06e6 0x15142f7857f1606) (w 0x1eb45a78b4b0f62 0x1e340988307169a 0xc1e3bf850b1642 0xf0c246843509ad)))) (q (q (q (w 0x15142f7857f0c4e 0x1e942858b4b0f62 0x17419a4b038e3e 0x1a2c0af818509f2) (w 0xf142478a1f100a 0x189c2928527050a 0x114c4a688270afe 0x1d8c28885450bde)) (q (w 0x290c5938b490a16 0xbfc4ac87ad1606 0x7f43bf83070602 0xde41b9851d0a42) (w 0x6a411d82fb06fa 0x1c7c17e87a5035e 0x146c19484e882bf 0x28f211dc5cd0a3e))) (q (q (w 0x57c11d81450a16 0x1c7c17e87a503fa 0xbf6293880482bf 0x18c2180c16310f5) (w 0x2caa183c7b10ba6 0x28f60d787ad1226 0x1f0c0608455081d 0x2564190877f0f5a)) (q (w 0x1f9c1e484e51066 0x147c28d85110a8a 0x167c2714b038ec6 0x1ea458187b10c62) (w 0x9dc17f827d0e6e 0x147429081fd0312 0x25ac17d851f0a36 0xdcc1be8379045e))))) (q (q (q (q (w 0x6260af82310f4a 0x6bc3d689131681 0x2c0e575877e85ff 0x2c86290851d168d) (w 0x235412a42fb85f6 0xa5448987370172 0x146c0d785210c2a 0x1eb42a285c70f5a)) (q (w 0x1ec40af82310f4a 0x12432048d585f6 0xf2427a84f30d2a 0x90c03980710892) (w 0x41408087e70b32 0x1cdc05c811704aa 0x184c14a891308b2 0x14440d785210c2a))) (q (q (w 0x171c3d687630a36 0x8bc4b581fd11aa 0x15141b9837d06f2 0x8c43d28b190f5a) (w 0x12617d87b102be 0xdcc21f843d0905 0x16fc30985e906fa 0x14843d680490f52)) (q (w 0x1352024c1890a36 0x1e34575812f169e 0x1f9c24683c3079e 0x17bc30285451212) (w 0xbec3d88a3f0f52 0x25ac11887a50312 0xdcc1be8379045e 0x12602481fd02be)))) (q (q (q (w 0x275a038c5d90c61 0x124039c7990a3e 0x51459140498a3a 0x626031818482bf) (w 0x144422f84630d39 0x2cfc0b942438ec6 0x138c01d84e085f7 0x147c28d81a90077)) (q (w 0xa54495891286e7 0xdf61f7858486f3 0x13fa1f7c40b0efd 0x146c1be42fb85f6) (w 0x1d94204437d8a3a 0x1d8c28884910976 0xe404f831a887b 0x10fe1d48a4c8073))) (q (q (w 0x146c29085c90c25 0x147c28d88548bd3 0x215609082f48d3b 0x26aa46ac8bd04dd) (w 0x51441849ab87f2 0x1dfc58b87ac949b 0x293427185cd0b8e 0x1d3428f851b054a)) (q (w 0x29443d84a4d8092 0x1a762e7869c94a3 0x148416582d314a1 0x1a7439b4a518a3a) (w 0x1ec2526ca4d162f 0x294652882d30bb6 0x147429085db1615 0x2c8e231886e9633))))))))) (q (q (q (q (q (q (q (q (w 0x2cfe0b189b51059 0x1d340fe8a5110a9 0x8e41be878d0092 0x6bc0d48a4d046e) (w 0x117c30440498092 0xb2c56341a98be2 0x58c4da826e846f 0xdf608c82f48473)) (q (w 0x26d62cf85af04c5 0x94a526c48d11a9 0x15244024b41828a 0x2d3e2e08372969b) (w 0xbe43c688690e99 0x18c42f0848d0996 0x2cac28e85d31086 0x148428d861308b2))) (q (q (w 0x175417d42f98b7e 0x28f413e837285f7 0x2caa1b9c7ad0b7e 0xdcc3a682d315fa) (w 0x4643d682f90f62 0xbea17cc3730e9a 0xbee28f81af0a3a 0xdce13c827d169d)) (q (w 0x148416582d3060d 0x10cc3bf43078a3a 0x1cdc153823f0c3a 0xbe41b9874d04f6) (w 0x187610888548997 0x147429085d31615 0x174c22987b08ba7 0xbec3cc861d0f1a)))) (q (q (q (w 0x1d3418384cb0e3e 0x161c3d282f906e6 0xbe628d851d0092 0x28fa17dc5ef0c15) (w 0x206c39b42f985f2 0xdce169862c860f 0x102a265c2110e3d 0x1a7426545d387e2)) (q (w 0x23fc39b44cb85e2 0x21a624689268c3b 0x161a51ec2851009 0x1e9428d851d0092) (w 0x2c2e40c86648f4b 0x2cae0a288930efd 0x19fa5a7c0d301c5 0x209a5a8c09500f6))) (q (q (w 0x102a5a9c29508d6 0x34c2754b558eca 0x9141374b5781aa 0x12442a7862696b3) (w 0x128c21784d096b7 0x2d7e22f8a0296bb 0x191a5b0c63f0d61 0x18402e809116a2)) (q (w 0x2d46024876300b2 0x27ca4cfc5c9133d 0x10d447b4b63859e 0x84408c882a91ef) (w 0x2d9e3d2871f16cb 0x184c22c847d07dd 0x1f542cd80b90b8e 0x181417f873712b2))))) (q (q (q (q (w 0x25721f7c51b0a42 0x231a4acc805050a 0xa14303880507e6 0x61c031824296d3) (w 0x144422f88050376 0x1eb2121c3850ec6 0x1d345b5c3ef1256 0x30443e4b6d8f1a)) (q (w 0x111432a802701c2 0x1444402863f1406 0x3845aa487d8ec6 0x7740c2806100ba) (w 0x15f4293860710fa 0x1d8c2888625050a 0xbe43d487a50a1e 0x199c353849281c3))) (q (q (w 0x21f659e87988c4b 0x2db25aac2470b39 0x1d341f787ad01c2 0x2d42070c3a90f1a) (w 0xf4404986a3006a 0x61c02c80630dae 0x3843bf823b028a 0x114c29283c30752)) (q (w 0x15144a689090fce 0x1eb42f7804910fa 0x1e345b3874d07de 0x1e9417c87a90a1e) (w 0x28f2070c1150e3e 0x1824305845f08da 0x9ac313854b0aea 0xf462f787630a22)))) (q (q (q (w 0x2014351c0bb0889 0x1d8c2888285147b 0x2db6236860896a3 0x2d444954b6f8a4a) (w 0x1d341f787ad1257 0x1e9410482010f1a 0x2dc61d6891e96a3 0x2424229854516a2)) (q (w 0x1d341f787ad0bde 0xbe43d4850f0f1a 0x110c50a4b518f4a 0x2dce3b18511104e) (w 0x1a3c0b1833509f1 0x14445b982850cd6 0x2dc438f81450e16 0x14945a8877f0476))) (q (q (w 0x151448484530af6 0xfbc3d685ef10fa 0x143c3c68b670e9a 0x82410082f90f52) (w 0x8ee3d2871f01c2 0x15e430480f90c15 0x1eb42f780e10476 0x1e345b3874d07de)) (q (w 0x2da45b540e18f4a 0x9ac3b185110a4e 0x17bc313854b0a9a 0x8ee3d283ef0f5a) (w 0x182c2c082850485 0x1ea43d2850f0c12 0x149411d424385f2 0x189c2a6854b0486)))))) (q (q (q (q (q (w 0xfbc3d685ef04d6 0x2dac3c6423b8f4a 0x181c4d18a3c8487 0x15fc293854d0486) (w 0x1eb43b185110b02 0x1ea43d2850f07de 0x1e343a6823b05f2 0x1d8c2888a3c8e17)) (q (w 0x2574121828505b2 0xfbc3d685270ae6 0x90e3d2878d0e9a 0x90c51ec4710c11) (w 0xfbc3d685ef0e16 0x90e3c6874d0476 0x1c2e1d4854b0afd 0x8ec3858b6f0485))) (q (q (w 0x1d341f787ad0bde 0xbe43d4850f0f1a 0x1c7c5b38b030f4a 0x1024057863a8477) (w 0x165c0b284591322 0x13e41f588f7086a 0xeb459e879909e6 0x15d4292895d1256)) (q (w 0x84c36b81310ec6 0x82410083d1091a 0x143c3a683ef0f5a 0x28f43d282f90f52) (w 0xfbc3d685ef138a 0x8ec581878d0e9a 0x38638f8b6701c2 0xb54264866b11cd)))) (q (q (q (w 0xa540e08b27059e 0x49c17b82f512ea 0x5963d287630a22 0x102420580bf10b9) (w 0x15cc31385930bea 0x144426183cb078a 0x1e6211dc7a50ec6 0x1040c042438a8a)) (q (w 0x21740df843d030e 0x124445783cb0d36 0x46c4ba89c510b6 0x1e9428787630a22) (w 0x3821e8c2f90f52 0xfbe07084c70236 0x10f633281610c81 0x164c31482d704e6))) (q (q (w 0x36c05780bf0b36 0x144425e840f0812 0xe4426440db8ec6 0x12444de838d01b6) (w 0x15d42bc83ef091e 0x1d8c1e882010412 0x1e9438f850f01c2 0x17a206dc2f90f52)) (q (w 0x1eb408d84c508b2 0xfbe22c81a087a3 0x2a4082470b8992 0x10c440e81c30382) (w 0x1c2c1e584bb0d36 0x1244247811b0ec6 0x1dfc3d283d107f2 0x21f206dc0e101b6))))) (q (q (q (q (w 0xbe43d4850f129a 0x17dc40241c38f4a 0xf142bb86270bea 0xf463b185110796) (w 0x8041e8811b098d 0xf463d281c30412 0x14742bd854500e5 0xbe43d487a50a1e)) (q (w 0x1c2e16b89f280e7 0x1cc1e58577100a 0x8241e8848f0922 0x1d8c28881c30402) (w 0x1c7c07080db0f4a 0x15fc59e824280e7 0xbe43d487a50a1e 0x70e095899a81b7))) (q (q (w 0xf3c2b986d712ba 0x1240b2874d01b6 0x1e942318827052a 0x8042ba895881b7) (w 0x8ec247849101b6 0x1d8c2888463104e 0x2c0c3d285250a4e 0x5961f7882681b7)) (q (w 0x36c11dc46b0c11 0x1c7c07080730bde 0x1ec458c878c80e7 0xb2c31a40db80e6) (w 0x123403987b10a3a 0x90e58c87b081c3 0x2d1a1e8c11b01b5 0x1ec428e85210596)))) (q (q (q (w 0xb9418246d780e6 0x1cdc140823f0faa 0x1cc3d8804905fe 0xf4450d42f985f2) (w 0x21543a682f907a3 0x16f236bc6d701b6 0x1b5a3d4c7370ba2 0xb9431c40e181c2)) (q (w 0x21543a687d58bb6 0x148436b848d01c2 0x36c03987b10a3a 0xbe41e880da81c3) (w 0x1c7c07082110e9a 0x12343ea40db8f4a 0x384108874d01b6 0x148438f80730f62))) (q (q (w 0x17a2039c7a50a3a 0x4bc18440db88fa 0x1dfc070c7c3052a 0x1d3417f80db0e6e) (w 0x1eb402482cb14a2 0x116414a861885f3 0x1f0445e840b04aa 0x1ec439b877f0182)) (q (w 0x1d3458c82ff01b6 0x1e3428d82f906fa 0x1140b642f98f5a 0x198432f88d50f9a) (w 0x18ac31689d50a8a 0x82c03981770a22 0x1ec452887a50406 0xb2c07040459632))))))) (q (q (q (q (q (q (w 0x38606d877f0092 0x152c1c581b71009 0x102c2fa85f704aa 0x18ac45e862d081a) (w 0x3044d680e10f82 0xbfc06d87370efe 0x2c643d880450e9a 0x1e943b1851105f2)) (q (w 0x2852022c7ad0f1a 0x182c236845f0a4e 0x17bc3b18511104e 0xfcc292836a81b7) (w 0xac420586090cd6 0x9dc39b80c108aa 0x144406d82950606 0xb2c03980490ec6))) (q (q (w 0xb5c16c85ef0f4a 0x38609d882681b7 0xc0c13b82b30e6d 0x15433f80e1052a) (w 0x1dfc1fc842f000e 0xb2c039804901b6 0x128c528874d025e 0x189c3cc854b0bba)) (q (w 0x1e943c685ef1212 0xb2c5a587b1008a 0x132c39b40db8f1a 0x2c5a070c7a50f86) (w 0x38603980e1054e 0x9c411e823f0f51 0x14841fc88ed01a2 0x173c274413b8a3e)))) (q (q (q (w 0x9ac12142f982a2 0x11606d80450f1a 0x1cda06dc1b90af5 0x171c57584e31656) (w 0x1cc28f851b0d3a 0x24f443e42ff8f5a 0xb2c5a487a505fe 0x1d321bec51d0a42)) (q (w 0x2c8450d812705ca 0x1141be826b0f62 0x11ac460404585fe 0x280c19082f886fb) (w 0x1cc28f851b0886 0x198432f42f9808a 0x18241c2857a87a3 0x3843bf43858a4a))) (q (q (w 0x11424685dd0276 0x90a070ca5105fe 0x2944070879908a6 0x3863c687a505fe) (w 0x199a0d7c1af06f1 0x152c24986a716de 0x6bc18182cb0c52 0x1243b1851105f2)) (q (w 0x1cc13b87a5008a 0x5920d7c2ff0bde 0x1241658303052a 0x1e620b2c2ff022a) (w 0x594229813b0bba 0x11424681af0efe 0x1d340398277022a 0x1e9417f878d01c2))))) (q (q (q (q (w 0x2012070c78d0486 0xbd4101857516da 0x1f5c3b1851105f2 0x1dfa0b2c2ff0f4a) (w 0x1e642ee81650276 0x294431484530a96 0x1e94022848d13be 0x6ba09dc2ff0bde)) (q (w 0x1d34581878d025e 0x90c070878d0276 0xf440b640e18f1a 0x11640548aa88277) (w 0x59617f860d04aa 0xbfc2f780e10c39 0x8fc1598164835f 0x6bc3bf842f07f2))) (q (q (w 0x1cdc3c682ff0bde 0x3863c6824301c2 0x1d3413b8b530609 0x1cc02482cb14a2) (w 0x114c43e404985fe 0x1e9417f80e10092 0x1ce31a87b08093 0x1243d885db0c5d)) (q (w 0x114246851d0a42 0xb5416786688093 0x1cc40d82fe82cb 0x114246851d0596) (w 0x1ce024873701c2 0x38417f8049060d 0x6bc3ea87b0835f 0x1cdc03988770e9a)))) (q (q (q (w 0x147429080e10092 0x11617f8045091a 0x1262a289210f91 0x2424039c59109e9) (w 0x5e412940e18a8a 0x18320bcc2f11082 0xf0c1aa41af88c6 0xb3e0ad88408487)) (q (w 0xbe61d883a90afd 0x61a17fc1230eb9 0xebc49343078052 0xf4602e80e486f3) (w 0x18ea22ac5f30c15 0x15ec3d144cb8622 0x146e1c184c88a23 0x61228ec2d30c51))) (q (q (w 0x18ea28fc18312a6 0x8407445218042 0xc0e14083028bd3 0x140230ec3e906a5) (w 0xa6c22a465f9446 0x19fe160880288ab 0x2592186c2c10619 0x84183469d8422)) (q (w 0x1b5e00e89e4860f 0x61e00e8025030d 0x1c7e28c85170b39 0xe9e1d383af0af5) (w 0x1cde0a382a304b5 0x13aa3a6c2d713a5 0x13a23aec23f028e 0xa1431547638a7a)))))) (q (q (q (q (q (w 0x137c58a45f78bee 0x6542ce477f8aae 0x8241008664832b 0x10341c5863a8413) (w 0x5243fe463b8816 0xa242ce478d818e 0x1654304428984de 0xa5447a89348b3b)) (q (w 0x7323ccc52f1006 0x1dcc27a4035806a 0x176426f89fc839b 0x18842a281948f4b) (w 0x18863438658832b 0x18d23d4c5b109c1 0x13dc2a18599109a 0x2bfa3d6c163123e))) (q (q (w 0x1ec639987db0b8e 0x6c216fc04505bd 0x11417041b1808a 0x1f06022884885c3) (w 0x24b23e6c0451149 0x1144ab47d5808a 0x1f6e022884a8faf 0x2a424c04512cd)) (q (w 0x114115400b808a 0x4602280108457 0x1bb200ac0450029 0x1144a746ed808a) (w 0x21de0228a069097 0x240a0fdc04503f5 0x1144fb487d808a 0x22f60228a66914b)))) (q (q (q (w 0x2c7247ac04513f1 0x1143fd4903808a 0x1c1e02287068ff7 0x142448c0451121) (w 0x9141444045808a 0xa264ce87aa80a3 0x1b3a490c1bf0299 0xb44334492b8016)) (q (w 0x24d601f8184925b 0x1afa4a7c0150d5d 0x254e00580150022 0x24ae00a80111255) (w 0x1a92375c2950dd5 0x1fea4abc00b002a 0x2a9a186c30d0572 0xba40d8495985d2))) (q (q (w 0x26465a084e492cf 0x253e0058011129d 0x266e14b82a30cd1 0x87e10f82290361) (w 0x131c121c0590485 0xa431d49ad81d2 0x274e1cb83568c77 0x95a225c5f10895)) (q (w 0x255a31dc40d0c76 0x80c17a49578022 0x7740b649d585a2 0xae43fd819082db) (w 0x289418642b982a2 0x2fc323430d8b96 0xc4442e4647815e 0x1fee2a686288623))))) (q (q (q (q (w 0x52a42ec54d0af9 0x8fc38f49e58376 0x27e60fc810e93ef 0x13fa45dc14f1175) (w 0x3bc04149fd8ab6 0x246e50a891a8107 0x281e2a4816909e9 0x19217ec52505f9)) (q (w 0xeac2be4a1b8082 0x842064a238b02 0x257e4af8848944b 0x29462b185d91085) (w 0x299e298832709c9 0x24aa4dac1511369 0x298a575c47708fe 0x217244dc2a71136))) (q (q (w 0x7e431c485d8406 0xcb42724b038222 0xa43b54b1782a6 0x2c760f481749633) (w 0x2c86236845f1009 0x14aa593c1dd1331 0x48c4774b2b96c2 0x27e62ec89f8967b)) (q (w 0x163a5a0c2950f85 0x27e44dc4b4787c2 0x2a2438a85ff08a2 0x4bc26984d7072a) (w 0x114617284a90c6a 0x2424fcc5f51211 0xa8c0a54a8980fe 0x6c25a4c25504ae)))) (q (q (q (w 0xb344964b4b80fa 0x2ad42d88ae2925b 0x23bc36c4b518b8e 0xc9c3d4861291df) (w 0x96a3d4c5c70a76 0x2d0430b4b53803e 0x1d760a4875c96c3 0x18cc565cacb05bd)) (q (w 0x18c41de877696cf 0x4944444b698bf2 0x2dae32386fc9113 0x134a45cc1251171) (w 0xc9c5834b6d825e 0xcb40ab84e6960f 0x2dc6029850296df 0x21f41938add0e0d))) (q (q (w 0x1c1e27184e10bf6 0x2b8a43ec4dd10f9 0x4f40a18add8b8e 0x13742d8870695c7) (w 0x1c1e29785c7126e 0x2b2c3eb85651669 0x2dce2b284fe966b 0x2dd639c850f0e1d)) (q (w 0x2dde38d850f0f35 0x2de619681531571 0xa025bdc16301c1 0x1bfa5bec177049e) (w 0xfa457b406380c6 0x2b8e571870096ff 0x1f0a5c0c46f0815 0x1e624f2c89313ca)))))))) (q (q (q (q (q (q (q (w 0x22445b9479988b2 0x213a5b9c5d90362 0xb9c0d8484f864e 0x89611289069707) (w 0x138a483c5610b09 0x259a01dc03b038a 0x129c26741c585ce 0xf1c26342e787aa)) (q (w 0x129e09180e8878f 0x1a6a4b3c6451335 0xb2c48a499b870e 0x2e1614582c6922b) (w 0x94a5a6c5471699 0x10d44874253828e 0x23a625588e8921f 0x2dba34ec50f0d39))) (q (q (w 0xc543b24b6f8b9e 0x1bb625a86ec8ecb 0x2d124a6c5091299 0x17745154b458a1a) (w 0x1ec630287b09457 0xae2189c3130a41 0x9dc18642b984ee 0x20e0068082861b)) (q (w 0x2d3217ec51305f9 0x5a445045218a2a 0x24463b289109143 0xc32021c0430625) (w 0x3e4207430d8582 0xc4e4cd857e81f3 0x15861eb85610b19 0x15f24cdc6551691)))) (q (q (q (w 0xf540054b498382 0x52412b4b4d87be 0x2e260908ad4970f 0x1c825c5c3830995) (w 0x2dca5c6c5090a1a 0x115a438c21f10e2 0x220c2c74b7381e2 0x250a5c7c2f703fa)) (q (w 0x4fc0a1870d0aae 0x54005831e9287 0x14243994b918022 0xc8c5014b938e72) (w 0x2e5e2fd8612972b 0x2e6623c848112ad 0x10525cdcb350fb9 0x236e19888db006e))) (q (q (w 0x2c42500c1ff1401 0x1c52588c47708fe 0x5925cec4790902 0xaa433441658416) (w 0x59417b4b9f8532 0xfac1ae416585e6 0x96c0da82f69743 0x5418c42a38546)) (q (w 0xcc4197837f0022 0xcc61658afc865f 0x2bf623c84811255 0x2102412c2111049) (w 0x22a5d1c2d902ba 0xee40084ba580f6 0x2a420a43938726 0x154e3358552974f))))) (q (q (q (q (w 0x20725d4c5c714f1 0x1724297832915e6 0x11e41fd841295e7 0x2b2c5b44bab8b92) (w 0x26d613b89b49597 0x2eb616182df0089 0x106a5d7c27d10e9 0x2c008831d019a)) (q (w 0x14ec197837f002a 0xba4481441b8b92 0x16c449b42e98bf2 0x2ece2fd8ab49763) (w 0x25625dac49b1561 0xb9456444b7896e 0x11e42408a4292b3 0x26d616089b4976f))) (q (q (w 0x29425dcc09d0199 0x12dc5c14a51894a 0x78440244b79592 0x296e5cf8a5a9593) (w 0xbd25c1c4690991 0x7fe52d82d103fe 0x23e04781d10055 0x23a52dc295171d)) (q (w 0xaec03f822b0256 0x25342f689da971f 0x151456249db9212 0xbcc105892c9777) (w 0x6c07e4bbd85ee 0x2e0a07ec0b701d2 0x1844994b838796 0x1a7634e87a29267)))) (q (q (q (w 0x2efe154820705ed 0x239a5e0cb9f1779 0x2f0e26384c508ba 0x2f165de89d5173d) (w 0x14542884bc78d26 0x116452d45118a26 0x14bc2fc8b05126e 0x2f1a52dc73f126f)) (q (w 0xf645444bc99706 0x1a403686bc9513 0x1d3c28487489797 0x4f40a18832979b) (w 0x2d4e5a980e8979f 0x2f4616a85510c51 0x16b25e9c12f0e21 0x12345bd42e985d2))) (q (q (w 0x276c572857e8b5b 0x13c1a949db8a8a 0x45c369404f86ba 0x6d60da894c95cb) (w 0x21725eac20b1299 0xc4e0c982030626 0x2f5e2d785b91471 0x108a5ecc2d30e4d)) (q (w 0x108a5edc4a1086a 0x2cea5eec3f9085e 0x256a59dc5170a2a 0x169421145598ab2) (w 0x2f7e197841292b7 0x237241dc83b0815 0x57421e4be18422 0x264611f8990887b)))))) (q (q (q (q (q (w 0x1f025f1c38d0a55 0x23ca5f2c59f0b56 0x55c1bd48f38bae 0xd1c54c8a75027a) (w 0x3bc267819b084a 0x4bc07882c7020e 0x185c30981d309a6 0x171c36685fb08ee)) (q (w 0x41e2ed89b881df 0x74e0a081430b79 0xb1e24c843501dd 0x2e6a4dcc3370845) (w 0x10d44dc4be78b8e 0x10d453249b9893e 0x2fa6251842294cb 0x28bc18c88f50c39))) (q (q (w 0x10d400880150016 0x2fb62db842297d7 0x2fbe2e384e714ea 0x3ba5f8c5db1085) (w 0x167c4ad4bf38932 0x2f6e2ed8bda92b7 0x3444b581171535 0x4bc494842507d6)) (q (w 0x25ae21a8bf30946 0x2eec097830d12ad 0x2fa2186c50901a2 0x28ba5fac4350bba) (w 0x1094186812f1502 0x2fcc4b586cf0946 0xc365fa86bf086a 0xc3438a85d717d1)))) (q (q (q (w 0x2fcc47a86b906ea 0x29924b5c19b086a 0x2fde1bf8be9825e 0x2fdc4b5819b0639) (w 0x24924b5c43517e6 0x249621a896b025e 0x18b24b5c0150016 0x3ca5fbc4910a96)) (q (w 0x7407140f38a4e 0x81c5194bf981ce 0x26843324a33824e 0x25943d14bfb9376) (w 0x176c250877692cb 0x17f415d8b0c8eef 0x1dfc02b87a48577 0x177419c855880af))) (q (q (w 0xcbc23d84128673 0x94e15882528ab3 0x102c01f80210ec9 0xac607180e9081e) (w 0x285a3bfc9b705e9 0x2fe407382450082 0x25bc3bf827104ea 0xc6c18e8422936f)) (q (w 0xb4c3bb86b8961b 0x1ad42964bfd8596 0x50c2814bff8cd6 0x30062ee833d027e) (w 0x300e25884ab1255 0x1d9434480510cc1 0x9143304051866a 0x15544e086b704e6))))) (q (q (q (q (w 0x14bc5d4405180a2 0xfe42e481d29753 0x12845f841d38bf2 0x301e16989fa980b) (w 0x176c0e94c0981a2 0x171c29784e883a7 0x102a605c143027a 0x2d605a8c0d87ea)) (q (w 0x11d423d83d506fd 0x248a607c4d309ae 0x129424d837f08f6 0x229c2054923981e) (w 0x50c09e88f8981f 0x4f40d384e30a82 0xea415841a78286 0x11945c1885b0992))) (q (q (w 0x1bec47cc11b0176 0x1aee35d83348df7 0x304627a8a5309e5 0x1bee5e786fb0de1) (w 0x69a609c5cf034d 0x175c2f041a78b82 0x69e2b881a6982b 0x23b22dfc5bf15bd)) (q (w 0x4bc49448ed8942 0x30661ca84d2982f 0x1c320d3c5bf034d 0x10bc23e81d313b6) (w 0xbdc14a8269019e 0x1bec379813d0282 0x1c1428481190b96 0x3c0098009034e)))) (q (q (q (w 0x128c1ee84ce834f 0x11f44d58bf3065e 0x4c13480cf085e 0x172c09e80090282) (w 0x2ff65fe82f293b7 0x85400b89db052a 0x46437d86f3034e 0x69e0048013001e)) (q (w 0x2437d8bfd0de5 0x276e08c800f0026 0x2fcc19783430a05 0x9a4067842f1356) (w 0x1bdc2ee89db052a 0x4fc09e8141034e 0x172c37d86f30286 0x249209fc0130012))) (q (q (w 0x244c13480cf03a6 0x4f40a0813f0dd2 0x181437d86f30356 0x4fe00980090b96) (w 0x304a0d3c0bb181d 0x2fd209fc571027e 0x11c46074343867a 0xb4c43f8a448dd3)) (q (w 0x10ec49146f78bde 0x11ec23a837e90ff 0x21fe097887e9227 0x1b3c4bd87cf0e11) (w 0x4c004800f027e 0x248c46986ac9247 0x2409f86cf0de2 0x1ab2491c00f0026))))))) (q (q (q (q (q (q (w 0x248c0e9870911c2 0x24007813f0d9e 0x21fc49141d38026 0x74e37d86f303a6) (w 0x2409f88e50d9d 0x107243fc00f0026 0x249438448e181aa 0x74c37d86f310fe)) (q (w 0xbca37dc0130012 0x4fc36786ad054a 0x3c00980090df6 0x1bec35682d30232) (w 0x2400781d30e1a 0xfac47b413f8026 0x175c21b842283a7 0x56c28386be8df7))) (q (q (w 0x27ec13a85430a8a 0xc6c18f842d01a2 0x10b243fc13f063a 0xaac4964923896a) (w 0x2b4435549ab977a 0x12844c18bdd01a2 0x46409f831d0636 0x1a844db49db8bb6)) (q (w 0x3444914a45861e 0x176c18e831b148a 0x4fc08c82f50416 0xc8c50188e6948b) (w 0x1aac5fc84c9026e 0x26ac33584310d0e 0xc3c350846b0dce 0xdd44ed8a430232)))) (q (q (q (w 0xb34168837b06de 0x12d42168b0d01a2 0x176c09f831d0636 0x142435f46e7948a) (w 0x82c0e0890d0afa 0x19143348bbd0366 0x39c0ad8041015e 0xc7c1398bf9153e)) (q (w 0x4fc18d830f0d42 0x6cc21886aa8367 0x1c1411e82490a86 0x172c53e85bd0c72) (w 0x34437386af0bf2 0xb3425a842d161a 0xc7418d831f05a2 0x276c52185db0232))) (q (q (w 0x4fc1bd836f06ea 0x2c320d9ca450596 0x1b9e09f85db0862 0x46437387bf0d55) (w 0x34425a81b30d9e 0x176c18e831b1246 0x12445e441b3827e 0x123437d8a43091e)) (q (w 0xc6c1bd830f0d42 0x4fc18e836f06ea 0x1b9e0d986b90232 0x29bc2a184fd0d7d) (w 0xc6c18f86fb8c5a 0x175c16986e7027e 0x290a373c1b30d72 0x1234251862d11b2))))) (q (q (q (q (w 0x239e1d6833491b3 0x164433484f30d1a 0x151453787c913e6 0x10b42ee86bf0a12) (w 0x26dc06880d511b2 0xb4c17a820b0406 0xc6c1bd830f0d42 0x4fc18e836f06ea)) (q (w 0x1c140d986b90232 0x165c20441b38dce 0x1a34101c38d1822 0x1f9c0dc8669142a) (w 0x142416c82d70af6 0x2ec158468d8a8a 0x1a341e584bf0dcf 0x123c35f830f0d42))) (q (q (w 0x177421886ab0922 0x201246cc5d70e0a 0x11842bd87e70372 0x10c435588d90976) (w 0xc3c350848f0922 0x14242a282d905ae 0x175c38285dd0d7e 0x2bc05f864488c3)) (q (w 0x118421a8a4291b3 0x4fc1b7837b06ea 0xc6c18c835888c3 0x45c00b490d827e) (w 0x243402c806f01ce 0x3442848bbb0d4a 0x123409f831b084a 0x1afc2eb870508c2)))) (q (q (q (w 0x148c27040e78bba 0x118609f8319063e 0x15ec1d383cb0d75 0x24942798a4308c2) (w 0x5ac35785910bea 0x1a84070893d1212 0x187c0d9898d061e 0x175c38285090b3e)) (q (w 0x39c2ee86bf0a8a 0x4fc1b7837506f6 0xe9e2178a6c81cf 0x15b22fac0bb0d55) (w 0x1aee28184fd03e6 0xdd418d831f0ae2 0x2436073861f027e 0x108a2f2c2790bc9))) (q (q (w 0xc3421a86af10d2 0x1794434c705061b 0x263418e831b0b9e 0xdbc1bd83750366) (w 0x1afc2a280e7027e 0xc6c18645e5921a 0xdd40d9898d063a 0x39c09f836f06f6)) (q (w 0xc3648686bf0a8a 0xe4424881b91429 0x22042bd87e70886 0x4942a2850911e2) (w 0x21d438a4881879e 0x9dc0fd80171102 0x6cc4c6830f0d42 0x290c48686bf01ce)))))) (q (q (q (q (q (w 0xdec1b783750bca 0x16b421645e5827e 0xc7418d8bbb01a2 0x1a94285813f01ce) (w 0x16b648686bf0bca 0xe145ad848f1429 0x1a842f78291124e 0x16b43678545061e)) (q (w 0xa4648686bf0a12 0xa4614885c70d5d 0x179634a868b1821 0xdec14885c10e29) (w 0xa4609f836f06ea 0xa4452185c110d1 0x6cc4c6831d0636 0x4fc1b7837b06ea))) (q (q (w 0x243435f854501ce 0x12fc25e868c8523 0x124421886ab0f7e 0x1b3c18786a1091e) (w 0x290c48686bf0b5a 0xdec1b78375061a 0xc7418d842d01a2 0x12f609f80e7161a)) (q (w 0x15ec3df84c10815 0x10c423086ab0172 0xc3452182910a8a 0x3441bd836f06ea) (w 0x2c3418e831b085a 0x24242c9813f01ce 0x14242d686cf097a 0x15ea25ec90d0d7e)))) (q (q (q (w 0x1a94037846114e6 0x22041368bbb002e 0x290c25e848d01c2 0xc3c3508509061a) (w 0xdd418d831906f6 0x1afc2a2813f06de 0x2dea00bc291121a 0x2ebc35282918a16)) (q (w 0x39c0d9898d091a 0x5c38a890d0d7e 0x4fc1b7837b06ea 0x58c5d786a4861b) (w 0xc3421680d104e6 0x6cc4c6831d0636 0x1c5448686bf01ce 0xdbc1bd8375002e))) (q (q (w 0x16b4367823f027e 0x39e2e88412802f 0xc3635f85dd10fd 0x1abc135848d08a6) (w 0x11b43124461802e 0x151418644438886 0x5c3158629091a 0x58c4da86a4861b)) (q (w 0x21fc2ee826f0d7e 0x11840d9898d091a 0xdbc1868595002e 0xc3609f837b06ea) (w 0x1774283815b11a9 0x29bc31686bf0a86 0x5c18d831f061a 0x344578430d827e))))) (q (q (q (q (w 0xc6c314859504e2 0x4fc2a28a6f091a 0x118600b85dd0d7e 0xc3c4b780c10c75) (w 0x1b3c420816b0b26 0x15143148595061a 0x1aac00b85dd0d7e 0x123437d430d88c2)) (q (w 0x5c186831b063e 0x5c186887f027e 0x5c25a86b8802f 0xc342188422861b) (w 0x176c09f831d0636 0x38c2fa80170d72 0xc6c186842d01a2 0x1ae42ed813f063a))) (q (q (w 0x290a186c11b002e 0xdd41b7830d17b6 0x4fc18e831b06f6 0x1aaa00bc0170d72) (w 0x2e446f430d8f9e 0x21c458a44618566 0x155c2d885ff0c02 0xb8c16444bd9562)) (q (w 0x2e92145c28b034a 0x221412c406780ce 0x2e4159825a84b3 0xb8e1948ac08593) (w 0x2072260c53109c1 0x36435c42e385c6 0x11d44c7842b01ae 0x141e21883f90fe2)))) (q (q (q (w 0x46c4d689ef01c5 0x17d605487fc8b5b 0x1ae42d6c33f0b59 0x1e542fa873f0192) (w 0x10c42e681450a0e 0xdc05481a10652 0x1092283c787157e 0x130a2fac3bb077a)) (q (w 0x2dc451c463b892e 0x126423a8aac8d1b 0x174451d469587f2 0x149c30745d187fa) (w 0xea41e946fb856a 0x4721e9c4c9098a 0xc843cc411d855a 0x2a623ccc40d0816))) (q (q (w 0xcf430e47f18932 0x27c2d484568c3b 0xfe434a87f10932 0x1741c784ca8d2b) (w 0x3a4082840f0136 0x17605d80e31266 0x33204dc2ad15a9 0x105c5478bb90d2a)) (q (w 0xffc2e68475085e 0x118c36184c8871f 0x21a650e86688d2b 0x2a29cc539168d) (w 0x2242438c8f5066e 0x22ec3f686cf115a 0x137c5bc83450bba 0xd165ba8b930b8e)))))))))) (q (q (q (q (q (w 0xd1439d880715bd 0xe5449547ed8ae2 0x2afa1dbc44d076e 0xf744954807813a) (w 0x42426b43e787ce 0x175c40085e090eb 0x287c4fc45e18872 0x2006344868b0cce)) (q (w 0x179609b89c70bc9 0x291c06c80d71619 0xf6c1f2892a90ff 0x130619384c09103) (w 0x1b22442c2e71255 0x4c608a813115f6 0x10f2448c11b1189 0x10e452548ad848a))) (q (q (w 0x1f9606887e49177 0x1cea0c4c2130311 0x247a47ac91d182a 0x2004608490d8666) (w 0x23d421c873a9003 0x24762a1892691eb 0x1cfa491c3e114d5 0x12345304925896a)) (q (w 0x1cf43988463118a 0xa5402281150262 0x58c17283050616 0x1cfc2ed86e50502) (w 0x1ccc2ef81770a1a 0x249443b404591ea 0x176c3728045045a 0x249450440458e7e)))) (q (q (q (w 0x11639f80450aae 0x4c611187d710f9 0x88e2e685591255 0x1f42185c53115fd) (w 0x35c36745599806 0x24961f48b9290fb 0x1cc24d5c1210e51 0xf0c54b49ad8236)) (q (w 0x45c07149b588b2 0x2ec36480d113df 0x11f41ee84250e5e 0xedc4da8731099a) (w 0x225c36443b7876a 0x2a5c39843dd87da 0xf0c1db8aeb13f3 0x282624283b788b2))) (q (q (w 0x24aa08ec2150239 0x249451dc3d5121e 0x24aa492c3951412 0x24941ca847507aa) (w 0x291e1ca8486948b 0xca42e684df0f81 0xe5422c83c307ba 0x24945228731076e)) (q (w 0x24941ee8b92924b 0x291439884590786 0x24ac1ea8486924b 0x27e2522c3b7072a) (w 0x11641e18a4508ea 0x291626f86ba93f3 0xe544fc8a3b1411 0xfd421e827293f3))))) (q (q (q (q (w 0x10c0744a098b36 0x1824292852109e6 0x103c2c9859707ea 0x268c37d81170816) (w 0x110423a872f0176 0xf541f5892b0d92 0x1cac39c89b50e62 0xedc39e839508b2)) (q (w 0xede4fc8733124a 0xfa436488970e61 0x11641e183b707da 0x225e3e587c4876f) (w 0x24961e181210991 0x225a47ac3b711e9 0x183a44bc3b9076a 0x11ac39849b594d2))) (q (q (w 0x11c415681a693f3 0x2ec08c82b09497 0x270452c4a618e6a 0x29663eb87069383) (w 0x23d4534cbb31255 0x2964491858f0ac2 0xd1429786e50262 0x29ae30285e10e76)) (q (w 0x163c47a83d714d1 0x1cec1a2852f1246 0x1472534c6050bc2 0x12cc4954a6d8b26) (w 0x14343d84a73895a 0x1fb458b832d0e1e 0x178439d83450a5e 0x137c39947b18c0a)))) (w 0x1fb6387803b0a1a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098844208105591415719610859524),(1,1769950938648330244),(3,127008694272147),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(21,62871669684270893737582734),(24,118761216065669),(26,98967322140813),(28,7342691439533838475398),(29,9003074081739215610024),(33,342312608973602825),(34,72844901885711067526889513),(36,4685981958661636407358),(39,118761216049287),(40,772461571086648777962789929294114165142384245817313902596),(42,1108007568621060231),(43,140203907670151),(46,414377898989133856),(49,2751627281),(50,19948751844240868136501252),(51,936836693155217543),(53,7969952820925654245509),(56,1148555359906750654),(57,554003234286264358),(65,8302021209458690121872),(70,6493907013966452818001),(71,62871669742819887916654734),(77,69827377504288),(82,14161494171),(83,97866870849683),(90,50583239565331),(101,7859128219301800099880),(109,4169459613797343174701),(112,4685981958661636603942),(115,8117540287063797563573),(119,1139534415682822360),(121,20771479616315401206964439781539463174),(124,382843355815747604),(126,32987496529925),(131,140204511600833),(142,68727060570129),(152,1139543209829343394),(153,140203907473584),(154,9335065929974206136480),(155,508960089911697440),(156,139103322153108),(157,262474118076930293647676858374),(159,1335409),(165,1315075283132653572),(166,1315079681447600132),(172,810742502202318980),(175,15838257189),(178,122106193763037305243140128),(182,10847144917140509089798),(185,95668787273862),(186,126455515504774),(188,2398355985748044693545),(195,468400752277233669),(196,508963935249285137),(202,122106193763040056035655730),(205,1843335),(208,1802453),(209,1806001728584532012),(211,68725651447868),(212,68726725238869),(214,105565801316527),(215,563017030140862524),(216,102266259734690),(217,657599221734449217),(218,38387859393796452441759781),(225,869298093987864639),(226,140200551743650),(227,1148541612991119522),(230,149741855825782718108185127149784916967428),(233,123709823385745),(239,3355828239),(250,66800826099900788803485832),(252,131957436235919),(253,869295895300292753),(255,1819512527936364576),(257,6612337910546153313054603182981197),(260,14610330271413866733609),(263,35738288988177),(269,132506252386440),(271,1085469776657326242),(273,557138912105542943020330418228),(274,8892267488468502978696),(275,118761551470739),(277,869296994543485073),(283,140203706294335),(284,468430990793490473),(285,68727664902241),(289,972886384317177865),(297,562979093835259945),(300,3394583748519789887508),(304,846777897163456660),(307,1148550409084174481),(309,69827377741886),(324,16912310364),(325,1148556456263917743),(327,9076897086833086128283),(328,572019281996005417),(337,292763115857379348),(344,32039928803546090067722260),(348,869294245227544712),(349,9334921800491271078035),(355,16980386011),(356,8389042212),(359,11207688245),(367,1148524020670759074),(368,106115691282594),(369,7969952805530478215300),(371,123709823844559),(372,77078356151935925822840994),(380,508963938873499696),(381,69827377856572),(382,309519165997544756919495245870),(383,62126769553425),(384,56628405936150),(385,614076597166954545915079491744),(387,468412297619251205),(389,1099010815733375172),(390,7822077086474584432693),(391,80273342496835),(392,3911115110478942609412),(393,21104009731684090465343985154049712175),(395,123709823819986),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(401,178125984538628),(407,119861063303365),(408,105016044560416),(410,179225630400518),(412,16175128783),(417,15503990994),(418,9335133464171769569332),(424,53332018855953),(434,1513271053555212304),(437,15053020595190753755202),(439,923326993851793540),(441,69826371108929),(442,932334193106534532),(444,572025878461669447),(445,986377388634980484),(446,8389402718),(447,119860593524899),(450,4612235519711716900941),(455,123709756711092),(457,1076480171736342663),(467,1013427028241186964),(475,995410428694569012),(480,1071978770998018193),(483,436900846203306001),(488,22541464928263),(489,101553901355201108105232400),(494,72845492181505483783929908),(499,8302016732799110881332),(503,1744989),(507,1801489334609272850),(522,990910679573102740),(525,76473302838228012712444084),(526,4161183766),(530,122060287819926),(532,1108004269884752022),(533,15101190294),(537,2040021),(542,262463237744544753136515039236),(543,2150170653798360943369593620054020),(545,309517049897767611647740461122),(546,52232909922324),(549,4612109407376003186714),(552,77078171666480789949259896),(553,572025879736934462),(554,68726725025851),(560,8389361717),(578,138553499295956),(581,53332622876737),(590,67),(595,35735470219272),(603,1148550410023567522),(606,9408924972110560174242),(608,134156593676493),(613,342311506039324676),(622,139104395690171),(626,15839297700),(629,21103644531929143014340069997037010948),(637,16174981327),(640,130857387475110),(642,9408924972109419520162),(643,139649050722388),(648,131948576833616),(653,436899746557763616),(654,69827176546369),(655,88255421988844984502124548),(656,279808000370424893023302664236),(661,1639371844329504812),(662,1639378441399271468),(668,132504909906093),(671,9003029034199143522468),(672,1135039063399170220),(681,277332120402588641210264829996),(682,13503584177088541343790),(684,77076990939740536428478516),(688,132505044123823),(692,1144046262788341966),(693,1080995317645164718),(694,1144046262788145326),(695,1144045712428294318),(709,8892402629995650343087),(718,68726725247027),(721,1022418282630906004),(723,563009333223923780),(726,972885280712040468),(730,1139511872942645421),(735,2072825),(737,53330676531260),(738,15053034108739421585474),(744,972894630655205523),(745,116004651442196),(752,16711122996),(754,153825908883399168727402027755621644255264),(755,46732801130504),(756,37935298805765),(757,38085074455495893286748226),(762,131406136729750),(763,69825297096763),(780,139104060407996),(782,1085494518890561732),(784,2662693),(786,32040076422541273222185026),(794,140203706269886),(795,1148550411634589864),(797,105785658232686375024066638),(798,1751936540138848260),(799,1751958533056086060),(800,1787965337157812228),(801,136905037201604),(802,1823994134176776196),(803,1842018981268070406),(804,81919790981188),(805,1319590975911280644),(806,3318029),(807,81304430810679363213336642),(808,3318031),(811,3252517),(813,3350821),(814,3186983),(815,8523287566048020906046),(816,1769972931565568044),(817,14352044320389790793794),(818,1783483730447679532),(819,14499618272979467206722),(820,1819512527466643500),(821,1842030525603495980),(824,3350833),(826,3187007),(830,1148557009576632508),(831,1139543211641413813),(833,3219781),(834,3252549),(835,3318085),(837,3252551),(838,9076838540037124849815),(840,14794766178158820032578),(841,14942340130748496445506),(842,563003285440143392),(843,3318097),(844,3318111),(845,37480722203628425615786028),(846,1080930438203580457),(848,80273342496875),(849,6376087637),(850,756685010740740136),(853,954843394345042004),(854,864771401797632064),(855,1134987379439861884),(860,1143994578694602878),(861,76775866424604137023455430),(862,1080944183911415920),(863,1035908187637710950),(864,1008886589873487968),(865,68725181653069),(866,37783101318059662709923844),(870,139103322202266),(871,810728206269186100),(875,468396903785209861),(879,9408979020254428250318),(881,138553499295951),(883,3911124121526622322720),(884,68725181480980),(885,73752813807623138194727004),(886,1148557009375109282),(887,218258158952452),(890,1116968032187777040),(891,572025879736623164),(892,1108004268877717651),(893,68727060791341),(894,123314344747336099095494722),(895,1342316552),(897,222655533981702),(898,1116972980930379896),(899,1139543209829433506),(901,8523726907),(906,1117012568181407864),(911,7181320242),(918,1085491219751043205),(923,292763115857453076),(929,132507124900045),(934,8523595835),(940,8855473082259450224692),(942,2576128482901506729126833940480006),(944,103908211294240),(945,9335151503864080212132),(946,32039670540121858879045636),(947,495453140528119846),(949,382843355748802580),(951,1139543211641512124),(953,2150190453584585897409895756611588),(954,9335043411976606335181),(955,140204712927422),(959,292768063793922070),(966,46732801286149),(972,9335137915541976948756),(978,140203907670182),(980,16980345037),(982,9408839333890665005097),(984,1139509670697574452),(991,46732801212438),(992,9298258023415256023236),(993,5704745013),(994,1148536666329833670),(995,468430990793293846),(996,572024230469492798),(997,140203706269907),(998,869298644079460514),(999,8389304373),(1000,1148539965267394710),(1001,972894631594729605),(1002,869298094524874897),(1003,1139516821281816738),(1004,126456656355462),(1005,1139514621721690274),(1006,1148557009576755388),(1007,1148557007965921461),(1008,16980582616),(1009,1148541614803321025),(1010,7969804157050323107863),(1011,4464621033075656753200),(1012,1148555360443547841),(1013,1139544862318411972),(1014,604186072436247933308661211188),(1015,127008090243222),(1016,1108009218089877654),(1017,1148557009576886460),(1018,14899937415),(1019,69827377741889),(1020,140202833264775),(1021,572024230469156911),(1022,3557064724),(1023,42041906573270440252408935167459459104),(1024,172882219972604732501983094768178708447298),(1025,139104395952316),(1026,262470492037476332793191841836),(1027,14295425171),(1028,109412279795844),(1029,1139548159443738805),(1030,3579051173861910544396),(1031,135254427451527),(1032,69825498669118),(1033,139104396099792),(1034,9335052421375286984858),(1035,9335065933273479381197),(1036,218257487486980),(1037,69827377766453),(1038,118761551708308),(1039,572019281593114665),(1040,134155586535533),(1041,88515048603696),(1042,508960088569323561),(1043,69827377725500),(1044,134155586904269),(1045,69823350833184),(1046,69823350849574),(1047,136905708208312),(1048,4026966052),(1049,15168348324),(1050,74357940935341590908985522),(1051,68723033915428),(1052,68725651243059),(1053,414377898989232148),(1054,2271904730338006202848682145497134),(1055,8228220748206714683528),(1056,4161183782),(1057,1148557009711120606),(1058,1108012516826038422),(1059,495453140528414761),(1060,9408947485157673500834),(1061,77078097884015240020369570),(1062,12818202662),(1063,139104597328077),(1064,76473634987712128386293907),(1065,9002880403865561612461),(1066,53330676531248),(1067,9003029011654390005852),(1068,130300517498972),(1069,53332622876704),(1070,4685981960860726730799),(1071,69827377856604),(1072,69823350874150),(1073,53332018872373),(1074,8523227183),(1075,508942496047636512),(1076,2576128492272046993798201285656620),(1077,16712122584),(1078,414377898519330836),(1079,563000536660975669),(1080,119860459266210),(1081,132507124760749),(1082,8302034751047790485655),(1083,77078097884006443927306402),(1084,1148555905367113890),(1085,3557081110),(1086,810730955048255540),(1087,9076838537839309504644),(1088,8892344073304956895284),(1089,114905475416096),(1090,68010194902618802994184244),(1091,9003029011654389760085),(1092,53329065590801),(1093,9076897086833690108082),(1094,563017029805252677),(1095,277331515939624790701357154348),(1096,68725987065941),(1097,5704687652),(1098,50583239688245),(1099,1148539965267386575),(1100,50583239565348),(1101,563009331411722260),(1102,4026966036),(1103,563003285440167968),(1104,57181517258799),(1105,563009333223923732),(1106,77078356138407532808282274),(1107,68725651431484),(1108,563000536661000252),(1109,1099002567651074212),(1110,262463237486290336104581316612),(1111,53332018855968),(1112,6510256196),(1113,46732801359908),(1114,5704515592),(1115,6510256136),(1116,53329065574417),(1117,17114800372),(1118,9408924972108614082722),(1119,53332018872340),(1120,6510329948),(1121,122602056810528),(1122,563003286044188704),(1123,6174711890),(1124,1148553160883396798),(1125,2147549191),(1126,6510256210),(1127,69824558932006),(1128,8154433770812364849288),(1129,5704785973),(1130,69825297104934),(1131,29139205685253),(1132,1824004582758588422),(1133,1017934476562047109),(1134,53330676514864),(1135,563000534983155732),(1136,4161183751),(1137,8389042226),(1138,1024053),(1139,179226771251206),(1140,140202431004822),(1141,69823350874134),(1142,1148553160010932374),(1143,74958714018894319236644896),(1144,62128917282833),(1145,2040033),(1146,121510062096436),(1147,123709823778976),(1148,62129521303637),(1149,8389140528),(1150,1098997070629994644),(1151,68727664713781),(1152,132507124736176),(1153,76473782561661418252648610),(1154,68725181661204),(1155,1085497266528706735),(1156,572024230469492830),(1157,16510673062),(1158,896276805966422057),(1159,15503991003),(1160,2535563669437339004807910449528836),(1161,1013431426489106595),(1162,1148555360443572287),(1163,8389304402),(1164,623989790068521253647528100044),(1165,21103969149531606475260609450996088876),(1166,131400163369054),(1167,495453140528185385),(1168,1315111018065862660),(1169,16174915760),(1170,114905475416129),(1171,69827377872990),(1172,123709555343520),(1173,981897982156111924),(1174,1819512527936544812),(1175,132507124900016),(1176,846777897163235461),(1177,2751725573),(1178,3837138962656239214599),(1179,9408979020795257298976),(1180,8855473099851636269140),(1181,1108012517093875847),(1182,572025879736934494),(1183,1022420481855627428),(1184,563017029335531597),(1185,132506654630014),(1186,1013430327178739862),(1187,1148541614534738070),(1188,1040450275138142343),(1189,1148541614534836374),(1190,4686017992406793510960),(1191,1135026966690889852),(1192,14228299911),(1193,1035947774888738918),(1194,9408970012501860516002),(1195,981897982156013608),(1196,140203907473601),(1197,134705074340038),(1198,69827377872958),(1199,9408947495606255190178),(1200,3837206520499141869576),(1201,1130537662727880868),(1202,131948576833584),(1203,2150098845719558045365482201071620),(1204,1747425245675167748),(1205,76776124611460026378846401),(1206,490942942623146004),(1207,507923),(1208,53332421550148),(1209,69825498669088),(1210,572010485097603104),(1211,17114833086),(1212,140204712902846),(1213,17114833089),(1214,2147663891),(1215,468430992672604201),(1216,1148541614534819985),(1217,1148541614132084886),(1218,140202229776591),(1219,16980287693),(1220,136354408792184),(1221,508963937866604583),(1222,981897982156210240),(1223,1144034165945630846),(1224,129755525906485),(1225,1148541612991152304),(1226,508960090381459488),(1227,62129588469840),(1228,38085074315869460290191404),(1229,117268202818066882914058244),(1230,8389484636),(1231,139102986608788),(1232,68725651284027),(1233,8389361723),(1234,1148555359906676926),(1235,136349576364152),(1236,69827176046639),(1237,864790091011620897),(1238,123157382332449),(1239,277330608654923736974124138512),(1240,15503966421),(1241,135254830129302),(1242,882795695307456572),(1243,32038969482773466383122454),(1244,135255031431375),(1245,563000535318634528),(1246,2515298598550982996049172416266306),(1247,122608432431168),(1248,468430992672440327),(1249,9408974517205159870566),(1250,46731995906053),(1251,3837386691975785865248),(1252,138553431408764),(1253,1148550411634475184),(1254,262470492037476332790708486148),(1255,3837206516650515554312),(1256,8523702366),(1257,1067465824917815432),(1258,62126769430560),(1259,15973802210),(1260,563017029805154349),(1261,77077322692865000920195137),(1262,572024229395554336),(1263,572025876515348512),(1264,108312969494662),(1265,2751725575),(1266,1315097823993462788),(1267,15503892630),(1268,122060287320199),(1269,122060287819799),(1270,118757322907719),(1271,1476558865),(1272,118753631723543),(1273,69826370846779),(1274,623995532539951399431013286036),(1275,7181320245),(1276,1008905280966860852),(1277,69826370846742),(1278,9076883578784056729766),(1279,14905446628855839596585),(1280,571992889958408224),(1281,50583642480708),(1282,9408947493957323702462),(1283,508963939410526255),(1284,2150145892881401568039396918345732),(1285,626473226744648405331644784657),(1286,46733271195701),(1287,122060286779415),(1288,127008090226824),(1289,2150190453584585924434242635448324),(1290,314468809833471633322033012780),(1291,262463237744553761983627837444),(1292,4686022496006420889679),(1293,19948751938817560292696068),(1294,122408425186410819356295234),(1295,119688342092277903713206338),(1296,122609774608468),(1297,508966138500735024),(1298,382851049645481989),(1299,1108007568217915463),(1300,1108007568217268247),(1301,1040453573002182806),(1302,7822288783148149538832),(1303,1080983771162443888),(1304,14295670917),(1305,563003284097703977),(1306,127008492945431),(1307,135254427451599),(1308,9076838540037124849798),(1309,8523409186882627993652),(1310,68727664902229),(1311,2039992),(1312,1080995317645164735),(1313,1008926177124515936),(1314,9372054006909684531398),(1315,1135030266232520913),(1316,1148557009375371469),(1317,8389304385),(1318,122604069830694),(1319,14227832899),(1320,1148557008704381135),(1321,179225630400551),(1322,200665972908036),(1323,4132561606656395673604),(1324,1139543209829318818),(1325,626470504300429573925896618016),(1326,468430992672694351),(1327,140202431152326),(1328,54405056466416729800056884),(1329,563017030878896181),(1330,15101190304),(1331,16174915748),(1332,1139509673583255604),(1333,1139516820677271604),(1334,69826371018817),(1335,572019281996005438),(1336,14496620639),(1337,122609238179892),(1338,16577495204),(1339,1099010815397634221),(1340,134156258173092),(1341,68725987065921),(1343,4169459613797343305769),(1344,132506252460192),(1345,495453140527923222),(1346,5704802357),(1347,140204713058492),(1348,932341890627543176),(1349,491573),(1350,532533),(1351,9003002018649834406021),(1352,6509740052),(1353,6510256150),(1354,69827377668161),(1355,6510313552),(1356,1108007568822435990),(1357,3557031958),(1358,6509994006),(1359,53330676203540),(1360,572019279445360657),(1361,136905708019893),(1362,69827377725505),(1363,1148550411030347951),(1364,990910679573217428),(1365,132506252460252),(1367,140203236540623),(1368,1148555360108077278),(1369,1949927),(1370,139105000104156),(1371,1148550411231813822),(1372,134155922342052),(1373,46733606690866),(1374,828761848581095571),(1375,1745044),(1376,950367285595668612),(1377,57181517406249),(1378,495453140527947798),(1379,140203706294462),(1380,2251609936497372893390938084573223),(1381,9408979023551419392162),(1382,15503892644),(1383,508960088569397265),(1384,5704515606),(1385,14227628085),(1387,9002984002601856114836),(1388,17114800344),(1389,572024230469492801),(1390,139104396001444),(1392,1108007568218308743),(1393,16979878000),(1394,123154966773793),(1395,12080816263),(1396,77078245480486929828659406),(1397,9335065932723052249140),(1398,1085498366040023185),(1399,14497210503),(1400,122060086493334),(1401,1139543211373142164),(1402,4362584124),(1403,139104395854000),(1404,1085491219751534728),(1406,9335047913926496256052),(1408,972885278161862676),(1409,5172633493308612027649046307143830),(1410,140204713058524),(1411,76473561164705937151795388),(1412,9335178535360133562461),(1413,32038969451239472898433028),(1414,74357129233535011038216324),(1415,17114734823),(1416,9335065932723455115348),(1417,73752444949314405293146245),(1419,15839076485),(1420,3136216737647807332357),(1421,563003285440069692),(1422,126455716831366),(1423,563000534513369133),(1424,2535563671855448907461402672087084),(1425,563003285440045109),(1426,563003285440184340),(1427,38085074315869460290175015),(1428,4362256404),(1429,33853944816841031409844268),(1430,9076874571584802177199),(1431,1130538761300000918),(1432,139103388999853),(1433,77078097870495645380886678),(1434,9408979015304142626978),(1435,1004372544080191591),(1436,1148555359436914878),(1437,544994385696464934),(1438,62126769537041),(1439,4685941425713019625513),(1440,12684271669),(1441,56629010014249),(1442,544992182982221832),(1444,4169459613796068098093),(1445,837764099563724943),(1446,123709689569413),(1447,2147647507),(1448,139104395952292),(1449,270245116848013317),(1450,67076786634771),(1451,2576128482901506715617684325851140),(1452,4161232934),(1453,572024229798355023),(1454,1013430876733309088),(1455,68725584339012),(1456,9335178535359058976821),(1457,69826370871355),(1458,69826572197929),(1459,77078356178969068593225890),(1460,1148557009710866622),(1461,262472608211103519599786893318),(1462,1013431976714764481),(1463,15168086149),(1465,9224371956933029675195),(1466,8855247895680609230900),(1467,8855473075661977755750),(1468,134155922120837),(1470,136351857418281),(1471,139104395993264),(1472,46734747738132),(1473,62128917159968),(1474,864796144500637868),(1475,238718270792957957),(1476,69825498456124),(1477,364829504176177156),(1478,1080956277666685031),(1479,626460531658893266771336511633),(1480,124809201172684),(1481,8855473082259047522356),(1482,11953904540962991472644),(1483,1139544861982818523),(1484,9335047913926496157736),(1485,77078356151939224357576866),(1486,9335169515514951745656),(1487,1819512527936528430),(1488,1013428676568686728),(1489,69822545518633),(1491,990910679573102613),(1492,139104396042404),(1493,1139531116745236676),(1494,77078356160951919358484642),(1496,139104396009660),(1498,9408965510005369086171),(1499,9335061429123894853728),(1500,98966181159044),(1501,4685981958661636169750),(1502,14905478176593689411616),(1503,35737148137504),(1504,14905478176593689296928),(1505,123314603042287727302688800),(1506,1819516378978721824),(1507,279806488733480985624857550880),(1508,279806488991789446951831347232),(1509,1080956829100482672),(1510,8855473088856117289024),(1511,1745059),(1512,572024229798092847),(1513,1013402285940146216),(1514,38387859393796452441923629),(1515,1040440377587597446),(1516,1144006668691431464),(1517,140202833756358),(1518,1108009218291179718),(1519,73752592545788292178264270),(1520,508960088569380905),(1521,1639371844329447468),(1522,1135042911891194052),(1523,9408979015305954599074),(1524,15101190337),(1525,8302016731151454191728),(1526,1108010317802832070),(1527,9335052419174854328484),(1528,140204713033950),(1529,139103322202328),(1531,572019281593229374),(1532,2147663877),(1533,119688268305298858082418720),(1535,37480722275684918933962796),(1536,1892515),(1537,1148540514217656372),(1538,140204713033953),(1539,69826370871318),(1540,83021651624001),(1541,139104395755683),(1542,50583239294995),(1543,563000536660934676),(1544,12027772589199156068430),(1547,123709555343553),(1548,8302034751047857709216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596047,get4 s2596047 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596047 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc253ec12905e9 0xb4c52d42c7858e 0x4a60948a7d14b7 0xef421589e910f9) (w 0x1b94438892b06b6 0x161423f843507d2 0xb1c1f48ab5155b 0x87c2fe87b10e62)) (q (w 0x1b942e3852f0fda 0x18142f0873b068a 0x8cc364812914d2 0x1ca453481fd0fda) (w 0xd142e3852f14d6 0xd1630285e10e76 0x1ec60d084fb15f9 0x1fb60938a5b10a9))) (q (q (w 0x1fb439889b915d5 0xec2db85ab03fa 0x4c4394852f0b8e 0xec2d88ab50dca) (w 0x186a01dc52f0b8e 0x1d8629785c70ec2 0x4c439481fd0251 0x4a611986c90dca)) (q (w 0xedc39882c71559 0x4a430285e10e76 0x1b242fe81230ec2 0xec58b8233043e) (w 0x1b940fe81310e52 0x484398403b8a5e 0x216c094c03b16fe 0x1cbc01d8b7f0e62)))) (q (q (q (w 0x9c188421f8f62 0x10242058383076f 0x12ec2c4854314da 0x178624887350786) (w 0xc4620385e90621 0x87c4ba85e1115d 0x14bc09489370e7e 0x1cbc01d8b7f0e62)) (q (w 0x23d45cb41298f62 0x163c2b0892b043f 0x4a43948a591246 0x171c372852f0076) (w 0x4a62328a968077 0x158636483510e61 0xf0c49583d907aa 0x178647a81a10e5e))) (q (q (w 0x17841ef83e30ac1 0x1cbc1e185c7043e 0x1d6210fc8f50342 0x1cba2b0c5431566) (w 0x178416381a10252 0xf0c47a821f072e 0x2fcc3d488848253 0x176c565421f886a)) (q (w 0x18a411581c2858f 0x1b9430b85ed0bfa 0x70e39486e5171e 0x4dc4ba820d0d35) (w 0xf3c092857f0af6 0x1cfc2b081c30d92 0x4a4372872b058e 0x87c398803b0e72))))) (q (q (q (q (w 0x18140d083450e5e 0x24ac1d285c70e52 0x4ac03e808e8387 0x1ca437287d70442) (w 0xac0788b4a811f 0x7f4539812b102a 0x148c29e85610afa 0x23c3ee861b0e7e)) (q (w 0xd1401d87390dca 0x17ec1ff85c70e52 0x1b241e783508057 0x1cc43d481c30056) (w 0x1ce40d0872f043e 0x2a5a015c1290076 0x1022047c02b08b2 0x2912078c8bf076e))) (q (q (w 0x1ccc0e1c5dd067a 0x25ec2f585611822 0x1a241bb803b068a 0x1cac39a84410cce) (w 0x87e2ed8b66841b 0x46c2cb820d10b5 0x23c1e583c501e2 0x1cd422084790e5e)) (q (w 0x1ce401584590e52 0x2004399408f8076 0x120c42784db09be 0xd1439a872b080a) (w 0xf2c2b084b90b8e 0x3c601d8739078a 0x261c194887106a5 0x3c454b420d8862)))) (q (q (q (w 0x1b94106872f08b2 0x10241db840a81e3 0xd464bd873e8443 0x4a4394808f01e2) (w 0x10d460b402b8056 0x4a40158731011f 0x12ec110402b8e52 0x4dc2f289bd0b2e)) (q (w 0x16444ee862701e3 0x592094c9750bca 0xe941898693173e 0x177419e84df0d76) (w 0x187c4ba81290e66 0xd1409b87350e56 0xec39c802b024e 0x10d439884310e5e))) (q (q (w 0x2de400b41298c0a 0x16f402980a317ae 0x213c49583ff11d2 0x2acc26f85030ac6) (w 0xec39c85c7067a 0x1b7a051c5f90bb6 0x119453041659806 0x4dc0b283a50443)) (q (w 0x1cc4218872f024e 0xec39c802b086a 0x1cfc2e3884f0146 0x35413941658252) (w 0x10342cc84f10c8e 0x116c37e83110bca 0x232c2654311826e 0x102401380af0086)))))) (q (q (q (q (q (w 0xfcc09b83110562 0x136c27985e5138e 0x10c439787350e56 0xd1421a8731024e) (w 0x1ccc01d87390056 0x594094873f0146 0x1ccc2a382208087 0x4dc02185431566)) (q (w 0x10c4398872f024e 0xec39c802b086a 0x14ec60188428087 0x150c2b0873f0bb6) (w 0xcc430d41298076 0x132424684590c72 0x230a0b2c5f9098e 0xb2c30c863908b2))) (q (q (w 0x15dc17b82f5052a 0x176c2e3812902ca 0x1cfc60287310bf2 0x1ce401585430ac2) (w 0x301439881210076 0xac2a185610e7e 0x261457e41298076 0x59602183f90342)) (q (w 0x216c26483c501e1 0x1cd439584410242 0xac0b2872f0252 0x28c399803b0e72) (w 0x3c622c83450c0a 0x48426483c514c1 0x1164078892b0702 0x1ce401581650e5e)))) (q (q (q (w 0x3c602189850076 0x7442468b850c71 0x186c1d1812110b6 0x171c29d832707c6) (w 0x1cbc2fc85db05d6 0x9c20e8c02b02ca 0xb2c19984f30b32 0x156431c842301a2)) (q (w 0x10c07881d11806 0x282c36485db0252 0x1ce401585f90b8e 0xd1405187330076) (w 0x7441f888cc83a3 0x1cba0e8c1650e5e 0xfc420581650176 0x594397845901e2))) (q (q (w 0x8444b082f481e3 0x164090806f0e1e 0x17e42e38a0b0d92 0xd1401d87390056) (w 0x884021835c8443 0x1cbc2048321124a 0x13ca110c02b02ca 0x165c21183118666)) (q (w 0x1194110431387e2 0x4a40218c030626 0x1ccc0b2872f0bb6 0x186a110c3450146) (w 0xdb429d856b035a 0x171c0e880f10442 0xec01585f905d6 0x116446340f18146))))) (q (q (q (q (w 0x128452082e70626 0x3c43988c050eee 0x1cbc2ed81290086 0x28c399803b02ca) (w 0x137c59640a3868a 0x15a42b685dd067a 0x596604842481e3 0xcf439982d30091)) (q (w 0xdcc24681650666 0x10c09480a30e7e 0xd1401d87390056 0xee25086de8057) (w 0x2fc2021c3ed15d9 0x133a051c55d0962 0x23d426941299102 0x1d94204416589ae))) (q (q (w 0x176c43b41ad817e 0x596250816483a3 0x21f2110c47b1255 0x3b4053433181b2) (w 0x9d41228ac8814f 0x123c50a895d04e2 0xfe440e40ed9182 0x115c050837a868b)) (q (w 0x2861fc88710656 0x1cd439580d101d9 0x177448d873281db 0x25cc24680ed084e) (w 0xa8415a84c513ba 0x1cf42f7811b104e 0x116423d84810e62 0xe041fc87350e56)))) (q (q (q (w 0x1ccc2a2852a81db 0x285435985dd12ba 0x12342478a1d084e 0x1cac42f88c10382) (w 0x11ac41383f90e6a 0xe06398838106e7 0x17bc1c0811b13b9 0x1dd439e43818e62)) (q (w 0x88c07683f90702 0x3b61b8836d07f2 0xdc41b683f90445 0x88c54887308447) (w 0xd1405480ed01a2 0x88e372887081db 0x124442f838706e5 0x2bf42628a970e7a))) (q (q (w 0x1094111837708b2 0xd1405480e301a2 0x115a1b9c0ed0236 0xdcc1c0c4130072) (w 0x109c2cf85a90446 0x3b41fc86e5084a 0x2a408d80e301a2 0x3b4539834515ce)) (q (w 0x1fc0fa8b5c8447 0x45c02c86c907ce 0x2a407180e5022a 0x45c068842a822f) (w 0x88c39883451256 0x88c398838f01da 0x6dc17a40ed8862 0x49c16989b71712))))))) (q (q (q (q (q (q (w 0x2da4255841a822f 0x184c16182df12f2 0x1cf42e485f90fba 0x1cfc2ed86e508d6) (w 0x2ba20fac45901da 0xfa449582238bfe 0x133c1da83df1476 0x176c21784a117ba)) (q (w 0x1cc2161c0ed0e7e 0x7d622c82c303ea 0x1cc4015846b0e79 0x3b439f84a105bf) (w 0x240c0fb8842868b 0x1cf20fbc5f90c66 0x2744ed43738056 0x252c02a8a8f082e))) (q (q (w 0xb7c2ed83f9085e 0x1ca4076873f0e72 0xe3e22c834503ea 0xd1422c842f0251) (w 0xe3c1b9837113f2 0x2e9c07141298b9a 0x116443885ff0142 0x1ca408c81290dca)) (q (w 0x176c02a8bdd03ea 0x1cfc4a580d1068a 0xb7c21783f901da 0x4a623a82208143) (w 0x7d61cc83a109a1 0x183c2c889c101e5 0x142444e80b10c1a 0x1ff2058c2b3047e)))) (q (q (q (w 0x3ce46b80bd003e 0x132a110c3e300cd 0xb7e206840b0716 0x1d121a2c4031069) (w 0x173c53b4371855a 0xe5e00b86bc871f 0x1c921ccc13f0e01 0x84447d43a1947a)) (q (w 0x173c0aa853e8747 0xf9e05d86e8876b 0x100e2e781550ec5 0x1d4a20dc2b30ea5) (w 0xcbc270445b8f9e 0x2b9c20c44c78b9a 0x117c225441987f6 0x11ec4ab444b87e6))) (q (q (w 0xe1c40244d188ea 0xbdc179860f03b2 0x1c1a29fc9bb1342 0x92c00b45598de2) (w 0x9842e7815704ca 0x4fc4a187008ad3 0x4fe09f8ae28adb 0x1bac13445778e12)) (q (w 0x30420386e50b9e 0x50c09e81410152 0x7ac43c41438642 0x23b20f5c9cb1562) (w 0x5b413944078bb6 0x6b4207416d84e2 0xbc40dc860a835b 0x302c1cc45a98556))))) (q (q (q (q (w 0x17965c68b768bc3 0x2eda2f4c47d1621 0x126c07745fd88fa 0x29e12680a681df) (w 0xb9a24dc5c7109d 0xb7415d42e7886a 0x74e09681d28577 0xe9a16ec4350c39)) (q (w 0x12c444b43a787f2 0xba62d282e88c2f 0x21fa30ec51317fd 0xf7c51d46478bba) (w 0x154e28a85528ccf 0x2faa359c50d123d 0xb443bf46bd86fe 0x1ba62858bba8dbf))) (q (q (w 0x2822375c99d17f5 0x4845e44315862a 0x14fe4ce853e8dfb 0x1c063da85090f3d) (w 0x1024205899d076d 0xc2e193830a876f 0x272a384c5ff1769 0x7a427f4761917a)) (q (w 0x7a62ec85b110f2 0xe5a27fc12305e9 0xc9c35e47638016 0x15c416e8339121e) (w 0x128c5a6864685bb 0x1af64878435182e 0x242a3b2c32d09cd 0x2fc07247758bba)))) (q (q (q (w 0x3064494477f80c2 0x18742bd47a98946 0x1f5e22286248f63 0x249a1bcc3ad06f1) (w 0x13e23f6c3ab0752 0x2a820eec1dd03ca 0x58c3e348158246 0x11d418b47c78a1a)) (q (w 0x12bc319431787f6 0x16415c44af8bfe 0x12b4346842c906b 0x1382427c3ff0bba) (w 0x1e1243ec32713a6 0x1e943cf487f88ca 0x2d3a442c15b02c6 0x24cc0ff86450e06))) (q (q (w 0x2fdc37e41ff8232 0x19b4074805f0432 0x2e7c31f86450e06 0x34c415881110ca) (w 0x45c14c82a901aa 0x7fc16981271712 0x45e24e811701aa 0x2afa0ffc11b0dcd)) (q (w 0x26cc06880e30152 0x12d4076873f0bb6 0x19b608d80ed0e7e 0x7aa373c46b11e1) (w 0x1c2431a888110e6 0x227a0f5c6e50aae 0x175c43546fd824e 0x220646c86688e07)))))) (q (q (q (q (q (w 0x225e196806d06b9 0x16dc560802f1065 0xdac29581a8918f 0x10e4381436b8d6a) (w 0x1c243a1892a8e07 0x187c02248cb8aae 0x235e2e381f6808b 0x23b61b589a10cd5)) (q (w 0x1322481ca4b06e5 0x14fe23582ad0a7e 0xbd40eb81db09f1 0xe1c30441db83ba) (w 0xdaa0eec4670986 0x26e4094490b8cd6 0x103a094c3f90586 0x1cac44742c381ee))) (q (q (w 0x1cd44608491091e 0x1a5248dc72f08c6 0x18240e0891b0236 0x1cbc23185ef0c1a) (w 0x1cfc2b8802b0e7a 0x1cc4387872f008a 0x14345878732808b 0x246e38787030e76)) (q (w 0x11c34081db0c7d 0x1a544dd84cb0646 0x268439a80971356 0x25e394872f08c6) (w 0x16544a089d900a1 0x9cc16883af09de 0x25c54182750f8e 0x1cd420584090dae)))) (q (q (q (w 0x118c381873b0e52 0x13da028c1630e5e 0xfc42cb82731452 0x58c02880978b36) (w 0x176c2b886370e66 0x1cfc48d870f096a 0x76e168863e80a3 0x1cbc2318aa500a1)) (q (w 0x1cc402283730e52 0x1460138322808b 0x13be39789030e51 0x249c16c838510d1) (w 0x118c2f7885f0a4e 0x158439e895d0e16 0x1cbc39587350056 0x1cc4022873916ea))) (q (q (w 0x248227bc7030e76 0x280c00f83230c42 0xbe42f581850302 0x7044cc820102ba) (w 0x1cac39a860d0c12 0x18de015873d08c6 0xbe419186850411 0x102c20483b7004e)) (q (w 0x8262c985f10be6 0x28e449580350441 0xcf426f884f09ca 0x1acc08a86c90e66) (w 0xbe41d684c90426 0x1cec38783a5078a 0xb9418140358e06 0x132408a873f0e06))))) (q (q (q (q (w 0x1cf423181fd0af2 0xfcc46642138056 0xd410983070d8a 0xa5439f85db0642) (w 0x82430485230c1a 0xac39e84630e6a 0x1cec387873916ea 0x1dd439940358e06)) (q (w 0x24d2109c15b02c6 0x9c01a84cb0aea 0x166c123840b0812 0x182431b826f04ea) (w 0x1cec5ba87350412 0x1cf423182eb0e06 0x1c3c39c82130056 0x183c07b88a2806b))) (q (q (w 0x82623186950a4a 0x6a43048593076d 0x198c3438b948443 0x7c49086550cb2) (w 0x8842bc81850302 0x82401a84c3078a 0xac39e84630426 0x1ce45ba872b0e6a)) (q (w 0x13dc381873b0e1e 0x1cc4397804509de 0x2ca201ac7310cda 0x10c455f80a90fca) (w 0x3d42254045880a 0x130c1d582d9100a 0x7743a6892704d6 0x7043958735098a)))) (q (q (q (w 0x17bc0d7846310be 0x1a541c682c281eb 0x7043958735142a 0x17bc0d7846310be) (w 0x3d607a8491091e 0x8c42c483c307b9 0x82601a87310e52 0x1b22109c5710ac1)) (q (w 0x161c02181fd14fa 0x148c10987390412 0x3d44ae854310be 0x1cf4076872f08c6) (w 0xd639880350056 0xd4207ac1210a7d 0x224439e4209806a 0x1cc4336872f0412))) (q (q (w 0x1cbc05084c48427 0x84c39481270916 0x11439740a18e62 0x1baa022c729006a) (w 0x84e09389d50dde 0x2442110c9bb11d9 0x1b7c06a872b0e6a 0x2bc50182130442)) (q (w 0xea415885eb017e 0x1cd423186950dfa 0x49c05080350e56 0xdcc3988729008a) (w 0x1160ad8774806b 0x1a5444f83a903fd 0x1cbc39e8463135a 0x1cd401a866d0412)))))))) (q (q (q (q (q (q (q (w 0x1cf201ac0a10e62 0x283c13a40a19496 0xb4c0b1850d167e 0xcf45f689d683ff) (w 0x150c0ff87330bba 0x10d439e895d0946 0x1ca401a82d30056 0x82638787030e76)) (q (w 0xd40f584a10069 0xd20f5c2090e7e 0x8dc01a4213980a 0x25fc19989828443) (w 0x9bc13a859901a2 0x1cec28682210f96 0xd40b184a90e06 0x260c2d98914846f))) (q (q (w 0xccc2cc826f0bb6 0x2a0c27c84f501a2 0x58c01a82370a86 0x1ccc381873b0a1a) (w 0x1c3c104873f03d6 0x1284372884883d7 0x5d2104c5db006a 0x62c0c88237809a)) (q (w 0x9fc1048229029e 0x8262af81eb0e06 0x10c0fe84ff0d91 0xd411081eb125e) (w 0x2c82021c7290412 0x15442a7885f08aa 0x17bc4ae85230b52 0x20ac09186c88413)))) (q (q (q (w 0x1ca40f581fd0466 0x1cf410485888443 0x1cbc110802b07d2 0xd4395873501da) (w 0x10c39f82d30e66 0x25741b942098e52 0x1cfc16982090a86 0x20f2021c7290086)) (q (w 0x6744d0846d08be 0x9d421a8a34833b 0xec40ce855303c2 0x25742d484a304d6) (w 0x1cf42f780ed0e5e 0x1cac39a82d30056 0x13b43948571006a 0x1294465419d8086))) (q (q (w 0x10c0ce873f097a 0x10e01a86e503d6 0x4a2083c5ff020d 0x4a639f80350bb6) (w 0xd455584a30069 0xd40478042833b 0xd2021c19d11ea 0x474394419d87d6)) (q (w 0x23d439f80350fc6 0x67436480430e72 0x88a0cec035086a 0x260401a41eb86ee) (w 0xd421a873f033a 0x1cbc05d89ee833b 0x4a60ce86c90252 0x67609483510e79))))) (q (q (q (q (w 0x46417982a9136d 0x674394872b0e6a 0x4a439e87770596 0x592094c73f006a) (w 0x59601a873f086a 0x84c1dd8aeb11ad 0x1cfc2ed84a10dca 0x4bc394419d806a)) (q (w 0x6740504209806a 0x101c39781650412 0xd439f812901a2 0x1cf422c82e88143) (w 0xfc405d89050816 0x101c39780a11306 0x1b9439f812901a2 0x10c2b040a1806a))) (q (q (w 0xc432341298142 0xd437284350cce 0x2840948927091a 0x3b4397412986e6) (w 0x21407141658142 0x19bc46c821701ca 0x9b40b586610cd2 0xbe435984f90a4e)) (q (w 0x1a8c31283791432 0xb5c16c892702ca 0x1d645c9895d070a 0x1cac39a81290e66) (w 0x10c39c80350972 0xdcc2f787030e76 0xab437b40858142 0x1ce40508373010a)))) (q (q (q (w 0x4a619e80858086 0x2f9443883310fe1 0x10d41ef8347162e 0x1c3c2bd85230056) (w 0x1ce401a86e50d66 0x1d6439980850666 0x10c0948b930142 0x5961e187030e76)) (q (w 0x102420580c30995 0x1b3c22c8385012a 0x225c0cd88f70e7a 0x1c3c0b2802b086a) (w 0x165c27c816b0d66 0x14743948035025e 0x13cc2c880ed0e5e 0x1ccc3ac80850666))) (q (q (w 0x10c39c81291726 0xae05087030e76 0xaa01ac13116fd 0xfa43b040438f9a) (w 0x256160802a810b 0xe3a050c38b1119 0x17fc31940ed89be 0x1fec44741298bb2)) (q (w 0x9ac31483b1100a 0x59612388ac8263 0x6760158279147d 0x103a104c4ab03d5) (w 0x10e4435421397c6 0x1ff406e81828443 0xb5c06980d50eba 0x60e0b188410602)))))) (q (q (q (q (q (w 0x11f44c382e7145d 0x23943da422397e6 0x5a445081e68467 0x9e616c81df0aa2) (w 0x206213fc0b90ff9 0x2d5c07142c381e6 0x8fc14e811b01e6 0x79a128c2510376)) (q (w 0x77c2a8816910ca 0x94454541df85b2 0x79e3b487a304fe 0x2fcc5328135145d) (w 0x9460978135886a 0x88c1288b410f01 0x8cc0f3878f086a 0x25ec11941e78f6e))) (q (q (w 0xfc459241e783ce 0x88e25a80c1085a 0x295a119c38d14ad 0x1ff4451840f0052) (w 0x176c2558a9884a3 0x4d6160813484ff 0x2842cd81df1655 0x704150840f0816)) (q (w 0x11c42f788a307ce 0x1e6c4a580bb0f6e 0x89c3c0800701ae 0x4d43da87a30802) (w 0x1e6c0ef8a128583 0x166c1f883f50686 0xf9c0e082a10816 0x643b487a31146)))) (q (q (q (w 0xa8623880bb072e 0x1ea435e82090911 0xa843db85db0fc6 0x4d43c087b50732) (w 0xac16083971462 0xd4a09ac19b03ce 0x4bc09a42a18676 0x46c4614135886a)) (q (w 0x6841cb84590fea 0x1e3c113ca31044e 0xe6415c42c18056 0x3a215ccabd1796) (w 0x46c0548399106a 0x1e3c01587210572 0x2e2a15cc1e7026a 0x278c49984c907ea))) (q (q (w 0x119405d88bf1162 0x1e0415c82e98236 0x4d43c781e70582 0x9dc17487208573) (w 0x1e3c0f3802b0572 0x90c26442b9826a 0x1e02121c33f01d2 0x79c01582b9044e)) (q (w 0x10fa0f3c1350f1e 0xfcc010838301aa 0x38c26480e907ea 0x2ec45f88b110b6) (w 0x1322113c11b08ca 0x89c3c042b98752 0x1da43d181e70862 0xf4a09ac1350f1e))))) (q (q (q (q (w 0x11ac41c41e78d2a 0xbea160c8e30566 0xfa404742e98566 0x57e291815e811f) (w 0xbee08a80d115a1 0xba2181c7f106fd 0x21c421643318a46 0xd0e01683748677)) (q (w 0x521a3c2971419 0x2c8c3c04345868a 0x10dc5f943518f6a 0xe2e479879286e7) (w 0x8821d5c6c31009 0x141c56642218baa 0xacc235860e876f 0x14041c9835a87bb))) (q (q (w 0x56c515435b86b2 0xe4e475886101a2 0x1274138816504e9 0x5e611f817882cb) (w 0x2c00880150365 0x24ec4a441b388fe 0x101e5a6803084e3 0x10fe1a0893b06b1)) (q (w 0xd6a225c2ad0e49 0x1c42029c04b00a6 0x72403b435b8896 0x1d8a045c0910116) (w 0x285a0e4c0150022 0x28044b789e3138a 0x1156169849d13be 0x12962b184b11085)))) (q (q (q (w 0x6b2254c54b05f9 0x12040e441ad8996 0x4bc3d444bd88f2 0xd16126834489df) (w 0x2a3c22b809f0631 0xf7c0e444578826 0x13fe05680e289ef 0x301430b88750be9)) (q (w 0x246229fc4a10076 0x2ba4317836d0772 0x9ec015454f83d6 0x1586472802a84f7) (w 0x15d620080d7084d 0x76a20ec0d10839 0x12644ab41db859a 0x10d426c84d307be))) (q (q (w 0x176c0f543df94ca 0x17241c0841683d7 0x2dca1c0c5fb08f2 0x2f7a269c3ff095a) (w 0x128457444d189a2 0x13662d285a1130a 0x1c622bcc9a90afd 0xeec42145878236)) (q (w 0xeee2ed84b10f8a 0x7dc20984ab065d 0x176c1fc83bb1732 0x1c9a197c6e10b92) (w 0xb043924589896a 0x105c22787e88bab 0x175401580cb13ea 0x15419784b90b9a))))))) (q (q (q (q (q (q (w 0x1c9c2c483f90bb6 0xdf6246837c865f 0x105e38e8713044d 0xcbe197844f8e2e) (w 0xcbc20b84310e2d 0xed44aa8308865f 0xe6c0158c0f052a 0x1c5c24488ff0176)) (q (w 0x11642d885ed0bfe 0x18d43198725085e 0x176c3bb84d709aa 0xcbc38c86e10942) (w 0x10be39382e50e4e 0xe5430b810712ad 0xcbc38c842f099a 0xcbc38c83df0e4e))) (q (q (w 0xcbc38c82eb17a6 0x5a40b58880820f 0x119428d82b082d3 0x5ae38e80bb1162) (w 0x23c38c8717074a 0xcbc0478586865f 0x35c352432f89f6 0x1c4c44743df884a)) (q (w 0x1c62217c5710e3a 0x10ba20bc08f082e 0x2ee44d9442f8382 0x139406585ab006e) (w 0x17341948abf09c2 0x10bc0ee848d0fea 0x183420b87170862 0x23c38c86090a46)))) (q (q (q (w 0xd92217c1070bde 0x794330869f023e 0x249c26284c30bee 0x15c438e848f1022) (w 0x1c64304860d0382 0x47e08385ef011e 0x10bc3f684910985 0x41c0478719023e)) (q (w 0x47e047871908d6 0x17ec25687f508ad 0x10c44c3899f12ae 0x1c945cc85c907f2) (w 0x105c08f87170dc2 0x16b4065411f865e 0xca455f82810152 0x183436382950faa))) (q (q (w 0x1c842f786e111e2 0xfbc3818107023e 0x2ee421540cb8862 0xca455f84d10ba2) (w 0x10ec35283170b9a 0xa061fc80cb0e32 0xa061408a310ac1 0xa04065819b0e31)) (q (w 0xb9c5f989568197 0x1c944c3843108fa 0x12341ef42818196 0xf3c36384c500d6) (w 0x1c8408d84c90786 0xa0438c8431023e 0x6845cc833708b2 0x2e6457780cb0e4a))))) (q (q (q (q (w 0x32c21887250342 0x10245b5840c80d7 0x1c641f883570642 0x10ac19d803d1276) (w 0x1c74389868d1472 0xcf403587170dc2 0xee41de84df0bba 0x3c41d2837706da)) (q (w 0x1c0c39185e51566 0xf6083861f023e 0x1a92065c0c10561 0xfe456b8b130df2) (w 0x104c02588d08503 0x255c21483250502 0xfe421889850bb6 0xb441f89568097))) (q (q (w 0x1be440786a50502 0x10c41fc842311fa 0xa042088abe8503 0xfe421185cd089a) (w 0x1c62140c1a10862 0x1c740d0847d022e 0x1c6c2a2895d0e4a 0xa045ec85dd0e4e)) (q (w 0x12a140c06b0e22 0x10c42e6828114be 0x12e19b84fb0e42 0xa062af858b0c61) (w 0xaa173c4b512bd 0x16844b1424b8496 0xd962a68578865f 0xa8e08c80b90545)))) (q (q (q (w 0xf7e4a782ad1319 0x354069801b0c89 0x2ef407180e9020a 0x4121f7c2ad0232) (w 0x98c015410588e2 0x996132802a84c7 0xaa15fc2bf0055 0x984015426984d2)) (q (w 0x33612780cc84c3 0xaa214c5cf0055 0x97c01540c98192 0x10be2e5802a84bf) (w 0xaa13bc2770055 0x924015425d84ba 0xaf615e802a8493 0xaa0a8c1510055))) (q (q (w 0x55c015415582aa 0x566127815882af 0xaa162c2c50055 0x16d4015443b9262) (w 0x130e3ed802a88af 0xaa266c93f0055 0x1bb401544d18b46 0x146e3e9802a89ab)) (q (w 0xaa2b0c7df0055 0x7ec0154579945a 0x161e452802a83f7 0xaa2c4c80b0055) (w 0x28c4015458b9546 0x16b6598802a8b47 0x2ee22dacb6f0055 0x39c01545cb849e)))))) (q (q (q (q (q (w 0x173e2e8802a81cf 0xaa1dac3b50055 0x93c20c438f871e 0x17461278ae68833) (w 0xaa2b4c5690055 0x93c46344038806 0x17de33f802a8bab 0xaa127c24f05c5)) (q (w 0x214c01540ed81da 0x2df402189928057 0x1bc443b822d034a 0x5dc14184a10bb6) (w 0x10a40a28836834b 0xf42171c4e109ca 0x137c3b243d181aa 0x9ac1d886248bf7))) (q (q (w 0x273a30bc5ef0c52 0x18c63bf80610052 0x31e0638b1904b5 0x8fc1398ba31615) (w 0x191e05e8b868c6f 0x51c42082d70c6d 0x10d429f41478292 0xf5427b453f8eee)) (q (w 0x13de21a8a1087ab 0x2a041ea890f03d5 0x2aba0f5c4a109ae 0xcf42ee84230b6e) (w 0x168c02787048847 0xe543dc88e50192 0x26242088431130e 0x4226bcabf0823)))) (q (q (q (w 0xcfc21a842b128a 0x198e15988de8c6f 0x11d400a88070855 0xd0a333c1a108f6) (w 0xca440e835513d2 0x4d43a7434387f2 0x21c424f83428cdb 0x10d41cc81c907aa)) (q (w 0x199c0d0847b08ea 0xf7a33fc4fb0687 0x263c2f7860d182e 0x2c4a7831b17b6) (w 0xfa433f80111226 0x11d423d86670686 0xfe40d0845908fa 0xdc457a4343886a))) (q (q (w 0x11cc42f43df85d6 0x11d604a855888e7 0x1e043788a2103a1 0x12ac317447b8f0e) (w 0x1c1a23ec5db0bfe 0xb4c1ef4559812a 0x228c4b6825087bf 0x298c1c8852a84a3)) (q (w 0x21021c8c2a70c1a 0xb6a0f0c1e103ca 0x15fa295c1a30cf2 0x786287820103c2) (w 0x131a317c46b0cc5 0x198e2438b910a5e 0x13ec19489871756 0xca405c8b0089f7))))) (q (q (q (q (w 0x514164466788b2 0xb42ea881c8593 0x13822eac32900da 0x1f442d587950662) (w 0xfe419485cd1366 0xb2453343318686 0x172c198844d090e 0x13ec3c98abf0baa)) (q (w 0xcc2164c6670686 0x1e52198cabf013a 0x148c2c1847d05d2 0xcc41bd803709ca) (w 0xb241ae8a47089a 0x2afc1a184fb0f26 0xde1948bcf0cce 0x1a4260821b090d))) (q (q (w 0x2074579824f0b6e 0xdc00285d10832 0x33201bc3290b9a 0x10542db83fd11b6) (w 0xca42e680370826 0x441eb82a0806f 0x39c1f486628437 0xdbc1ba831d06a6)) (q (w 0xdc2e78bcf0636 0xf84027424f8652 0x16dc28d421b8436 0x86c12742a18b6a) (w 0x86e01b82a10652 0x18e36980630e31 0xa841bd85ab00a9 0x39c22685cf179e)))) (q (q (q (w 0x86c1fd8329006e 0x54454b8062849f 0xf0c1f6824f1066 0x39c0548459009e) (w 0xc5c1fd837b103a 0xdc2e782a10436 0xde2188329179e 0x13e299815509c9)) (q (w 0x130a031c5ab1409 0xa5443340e7920e 0x2e7440d87b88437 0x10943e883370f76) (w 0x93e21883f90822 0x93a150c62f0f71 0x68419485cf013a 0x27a204ecabf0862))) (q (q (w 0xb404e839709ae 0xdc55f81a10862 0x2761a18790805b 0x3241cb402d805a) (w 0x32601b8abf0b46 0x10c406484110fe9 0x1ee2127c1a1157e 0xb043dc42c988c2)) (q (w 0xd6204ec09d049e 0x6842188b9d066e 0xb604e802d0652 0x132407a83a914f5) (w 0x11ac04ec60d0be2 0x1ac388812706b6 0x18141a187190e26 0x1c940258b9880d7))))))))) (q (q (q (q (q (q (q (q (w 0x1c8a025c1a100d6 0xf54267406b8e06 0x1c5c5b0858881eb 0xba648485ed0096) (w 0x151430f8bd90c59 0x1c942e382e90e22 0x122c38b42e9927a 0x128c55543178096)) (q (w 0xba439083170e32 0xba420b87208663 0xcc4388804b0e2e 0x41c18b871085d3) (w 0x12840fb431785d2 0xcc637085c70bb6 0x12c38b835b07cd 0x41c198835b8e4a))) (q (q (w 0xc5c38c82e90e4e 0xc5e245871885d3 0x1a3431b82270e31 0x126c2ee833d1472) (w 0x1c5c26f87130e3a 0x247455943d78096 0xf5e1eb8725020e 0x1c4402583170e2d)) (q (w 0xc5e174871b07ae 0xb741ea82711471 0x177426f890f086a 0x1c6c18b83d7867a) (w 0x49c0b542e985d2 0xf86025844e862f 0xdaa1fdc3d70e32 0xfd45aa436b8752)))) (q (q (q (w 0xd944c5807287fb 0x31441d44118a8a 0x2aec2cd87988827 0x11c438b4415818a) (w 0x5a420544198096 0xeb427c84f30b2e 0x23dc1ea84410926 0x12c38b871317a6)) (q (w 0x1c7433086a70ae2 0x19a450e8bd90e32 0xe14229828505b2 0x187c389871d0a8a) (w 0x217c2f7860d0382 0x1a9c37e849282d3 0x19841af8361070e 0x1c444d0871d1656))) (q (q (w 0x12c38b8721023e 0x1c8408f871117a2 0x183442f81c102d2 0x1c6c17485ef0832) (w 0x200c392416987f6 0x294c039436182d2 0x198431480490d12 0x21745ea82ed0752)) (q (w 0x1864291894d0af6 0x151414a871d16c6 0x1a2460844198e42 0x27cc31486610b22) (w 0x13c4023887a889b 0x19cc6088335056e 0xa1433081a30d12 0x75c0394047889a))))) (q (q (q (q (w 0x9b456841a39352 0x19843378217010e 0x1134023828509f2 0x15ec0db83a90346) (w 0x12c38b871d129a 0x148c30c40478a8a 0xd843908419008e 0xfec38d82e9052a)) (q (w 0x80a023c1690e4a 0x19ac30e86890b8a 0x2f4c47b40878cc2 0xf0c1e7871903af) (w 0x19bc4a6857b042e 0x1c4c3858661010e 0x1c7402587170a8a 0x187c38e844d17b2))) (q (q (w 0x1c2c30e40878a8a 0x21c1af83a90af6 0x36c17c40878a8a 0x14420540db8752) (w 0x200434285970812 0x1462a284bb143e 0x1c6447b882303ad 0x6e43f383c300a2)) (q (w 0x36c389871d0a52 0x6e602587170a8a 0x75c38c83cb00a1 0x6e42bd8bd50786) (w 0x1c5c389871d01b6 0x18a2028c5450096 0xe1c34d844705b2 0x10440d183a9129a)))) (q (q (q (w 0x1c4c2a28051010e 0x12fc5ec82f280a3 0x1c8408f87110c3e 0x21c09088ae810f) (w 0x47c3888aab0e32 0x123402380510e42 0x1c5c1fd871b05d2 0xc5a023c1690096)) (q (w 0x123455587190922 0x1c5c01e871105d2 0xfec02385e50096 0x20a4438404780d6) (w 0x139c017835906ba 0xcb41ff85b70b4a 0x1fd418e402f8dc2 0x12343708401005e))) (q (q (w 0x41c1ad402f85d2 0x2ec54f4051808e 0x1c4402883310e32 0x1f44025871701a2) (w 0xba4246802f020e 0xae2017c0470e4e 0x12c38b816b08ca 0x11c0838711024e)) (q (w 0xba401784350e32 0x11e2a8895c805f 0x14616c81671081 0x1ae20783830561) (w 0xc4a043c64904d1 0x47e2a28593166e 0x29920b3c4350fc1 0x11dc4ab82eb17a6)))))) (q (q (q (q (q (w 0xbc1f0871908fe 0x1c5c22581a682d3 0xe820b5c6050096 0x5a431287250a4a) (w 0x151448484f3075a 0x105c083803d0e42 0x165c2c987130e3a 0xf5c38d840b07e6)) (q (w 0xbc22c83e10e32 0x255a01ec04b0e2e 0x34423f84770856 0x1c440b58b290e4a) (w 0xbc22c80bb007a 0xf8438c804b0e2e 0x128407780f4805f 0x11dc0d9403d886a))) (q (q (w 0x55419786148097 0x1784170842f0a7a 0x11fc3b740ef812a 0xd6386803481eb) (w 0xdfc008800b1619 0x12840518817002a 0x2fcc1f480350bb6 0xf5460b4035886a)) (q (w 0xd621a8bf3006a 0x13bc21a8bf312d5 0xd430f843517d2 0x5a60a38892820f) (w 0x5ae38a822112a5 0x228a0d1c0bb0dfd 0x35431e41a788c6 0x1040b641b381a6)))) (q (q (q (w 0x19740d9887b0bce 0x21fa020c9e50caa 0xcf45ed416d88d6 0x10611f80408373) (w 0x120a0a8c151005d 0xba0ebc36d06ee 0x250448541918322 0x15841cf87f28407)) (q (w 0x5fa136c42f012a 0x63c01742b7804a 0xce44808a42831f 0x1bcc45e855708fa) (w 0x12cc2568a428573 0x261c1c0887085d3 0x19217cc33f07f2 0x38c07480d301aa))) (q (q (w 0x14741d88552862f 0xa8c0ec8000865f 0x38c17b803f05e6 0x605c82a501d2) (w 0x185a0eccb290ea5 0x2d7a151c45f08da 0xfa440942f78642 0xcd62e387ea8663)) (q (w 0xd6e24c849f06fd 0xbec21a842b0605 0xbee21a85db03d6 0x138c2c2856f12b5) (w 0x133c22c885f0a46 0x1abc1ad82fb0d72 0xfa4355813f064e 0xe5c6008343086a))))) (q (q (q (q (w 0xc640d589e1063e 0xbee14a80868357 0xbec58d43039152 0x118c44a82fb88c6) (w 0x15dc18c41418282 0x10a41598b1a86b7 0xc84355835b0282 0xc640d586c113c2)) (q (w 0x2a1a0d5c319179e 0xc7c19a4319975a 0xcd635783970356 0xaea1adc3e907a9) (w 0x180c269424d849a 0xba625182e88577 0x82209fc13f0e0d 0x176425242098bb6))) (q (q (w 0xae214802a86c3 0x7aa1bbc4b10845 0x17e410f41eb886a 0xb9e2ed82e6843f) (w 0x2ae21bfc5131655 0x2f3c10643818b8e 0xe0e289888e841b 0x39a1d0c54d0951)) (q (w 0x8a401740e78c22 0x87610e802e8453 0xba117c22f005d 0x9f401742318462) (w 0x9de13b802e84fb 0xba037c06f005d 0x5bc017406980d2 0x5c60b8802e82df)))) (q (q (q (w 0xba0a7c14f005d 0x1b4017415382a6 0x9ee13d802e80db 0xba0c5c18b005d) (w 0x5dc0b9402f831a 0x5660bb815882e7 0x13fa0bbc1770505 0x144c098418d81a6)) (q (w 0x33606683a68263 0x140c27e81f302e5 0xc6c18f82838bba 0x18240e0837e874f) (w 0x118c0d781e507ab 0x249c13581dd0e9a 0xf5e2f7848d05d2 0x118c0d781dd07a9))) (q (q (w 0x1ab40f2808f1486 0x1fdc493826b0e9a 0xdec1b78397002e 0x77619a85ef06ea) (w 0x13844a0859f012d 0x18240e085230706 0x118c0d78b5b091e 0xd6c1a943d58bde)) (q (w 0xf540ee43e1886a 0xc7c187816307ae 0xe9c35f8335002e 0x6ac18d83e11486) (w 0x1aac1b7837506f6 0x167200bc397006e 0x10a413984e10a46 0x10b4068830102c6))))))) (q (q (q (q (q (q (w 0x5c35c85db096a 0x1aac1f08a4308c6 0xc7c1d386bf006e 0xc7418d83970356) (w 0xcd41ba837b06de 0x10a40a884e6802f 0xc7c0d587cf03bb 0xf740ee430f866a)) (q (w 0x1aac26385230356 0xdec1ba831f061e 0x33418643a7866a 0x5c0ee83a70d82) (w 0x5e19a81ab063e 0x1aaa066cb230d59 0xc361cb830f006e 0xc3428682830d7d))) (q (q (w 0x5e18d831f002e 0x10cc13e80cd0d55 0x175c19a81dd0bc6 0xdd41bd88f31486) (w 0x5c38285c106de 0x1aaa066c1ab063e 0xb9c21986b908aa 0x162c35683350d42)) (q (w 0x49c51985d7072e 0x3340ac858b0d5a 0x190c2738a43039e 0x1c142e085d711e6) (w 0xcd40d5831f002e 0x5e1ba837b06de 0x13f2066c1ef02e5 0xe5c2ab856d0636)))) (q (q (q (w 0xcd20acc6b9063e 0x17640ac41ef91ca 0x9f6047839682b3 0xa0e1a188b50d55) (w 0xe5c1f4843506b9 0xa0e14180590356 0xa0c13e81190d59 0x1aac01b839684fb)) (q (w 0x148c0a181a68507 0x5c09e814109d2 0x7bc18f81ab0852 0xa0c13e86c1066a) (w 0x4f60ac86b8802f 0x2f4072801f04ad 0xa945a98000817b 0x1eac000c1190172))) (q (q (w 0x303432240e58ee2 0xd24213414191b2 0x16ac4c48143885a 0x56627284e3064e) (w 0x5644c4859f0285 0x1394193832d134e 0x6ae13b830482b3 0x124425d83651009)) (q (w 0x65212bc5ef08ce 0xc442124195848a 0xa0e068848d0b22 0xee41388031002d) (w 0x177455984df01e2 0x1dd43c44031867a 0xeec2fe40f182c6 0xacc3c985c90fba))))) (q (q (q (q (w 0x2692138c3f9052a 0x25fc2a18599109a 0x1402186c163123e 0x2272187c34102e2) (w 0x239a138c0b904e2 0x27b4024431181aa 0x29340ff404994de 0x64458e818e8637)) (q (w 0x2abc4648a42831f 0x1e3c26f855714ce 0x143428781450f12 0x1ff218fc18502fe) (w 0x1e2219ac029004e 0x24b45ac43418f4a 0xd021a4c20713fe 0x11a1a0c15b02c6))) (q (q (w 0xae43c4404785aa 0xb563c787950e8e 0x19f41b2c4ab1485 0x2cd41b085c7043e) (w 0xb1c52143618de6 0x2eb2136c6f304da 0xafc173436f8bb6 0xdd63c988e50de6)) (q (w 0x6ae11882e50355 0x4545fc89e30005 0x212c2aa83090d6e 0xebc0f282470596) (w 0x2b1413982750a86 0xe0b185710f8e 0x18cc3d685b3144d 0xc06884b505ca)))) (q (q (q (w 0x1bcc3ad88e50356 0xdd42ed82b90f12 0x1bcc26a41e58f26 0xe5414042478f26) (w 0x14d433e86130986 0x1de2140c42f0bf2 0xae6582841508f2 0x290c52484150ef1)) (q (w 0x1d1c12380a30572 0xd940fb42478f26 0x1bcc2e48a490bfa 0x1d1a15cc5db0146) (w 0x1e4c15c8779082a 0x26342af847c8573 0x28c2ed82810986 0x104c3a2436586de))) (q (q (w 0xa5422c847906eb 0x2a1c1b2836f160a 0x2634524837486f7 0x2c1414a845906f6) (w 0x2a1c1b2836f0146 0xdbe562877a86cb 0x9fe13f834d11d1 0x253a187c557061d)) (q (w 0x11f431a84b11246 0xd362ed85771096 0x1d9a1bac16f13f9 0x5413e437b82c6) (w 0x11fc23b800b0022 0xeee0518b05074f 0x2b721eac1070e89 0x54407383d79762)))))) (q (q (q (q (q (w 0x163a1eec6050aee 0x253a114c5330452 0x7a21fdc3390e86 0x7a62ab89cb10e6) (w 0x22aa015c2770055 0x7242b281b1029e 0x4a431a85a10c02 0x4a626f83990c66)) (q (w 0x150c06887cb1305 0x1eb41bd82750666 0x5a208c4a102c6 0x2e00a80110016) (w 0x8c44e5890107b6 0x7ba008c5570e12 0x560098009001e 0x138a0f7c0370cd9))) (q (q (w 0x10562e3853d029e 0x72e0e581cf0321 0x6ba0e7c8d30e8d 0xb2c17786330bda) (w 0xa9c231809c882f 0x108e3d582268833 0x2d7c0d480bf0465 0x13e02782e6817f)) (q (w 0x1d5c23583710139 0x57c207409d8242 0x118c0608899034e 0x111e2dd826882bf) (w 0x28c29b83a70c31 0x6c414686cc8897 0x3d4225855f0016 0x3d63bb8c050146)))) (q (q (q (w 0x9f2146c4af0015 0x9f60098009001e 0x1e4a0fbc3a703ed 0x9f40e3444b92f6) (w 0x11362a189a4838f 0x1e143ab816d0161 0x281c4e08a168163 0x165c157829d066a)) (q (w 0x218c3e18c0d081e 0x1d243a780c508ca 0x942227c23f0e96 0x266a128c23f163e) (w 0x30407987bf0366 0x114e24e823f024e 0x89a22ac0d11605 0x1274229845f8e96))) (q (q (w 0x127416180e288a7 0x73e22981ce8587 0x26e422c80c10ba5 0xee2ed803b007a) (w 0x6fc19186210295 0x31c12d876b08da 0x304153886f1136 0xec063c0e5007b)) (q (w 0xa9e1ad88f684b7 0x31c229c0a3074d 0x73c12d84a11556 0xee01d845a818f) (w 0x1164229841b1075 0x31c060803b1556 0x1d1201dc1cf0942 0xb9a01dc03b151a))))) (q (q (q (q (w 0x1d12063c3e90452 0xb2c25741cf813a 0x2b742d584830b86 0xa54418814514ce) (w 0x96e3bc8a87160a 0x17aa20dc1cf0f09 0x1b0c4dd806b017e 0x50a05fc8c50752)) (q (w 0x7742da801701b2 0x114e2dc85bb0496 0x122a22dc49d044d 0x304434586a9092e) (w 0xd9c1b485150a2e 0xda624e861f044e 0x15f41e681c10c39 0xb344d285430fce))) (q (q (w 0xbfc10a89d50596 0xeca091c123167a 0x1254199854714ba 0xfcc237842d0d26) (w 0x103420783f10b2e 0x34406a802100f2 0x38c18b86510d32 0x2ec4ea8bc101d2)) (q (w 0x176c30f81230232 0x12d43c985f9093a 0x89a03cc3690f16 0x1e43c481238f2e) (w 0x89a03cca4b093a 0x108c24e84d50f46 0x1bf217fc577093a 0x127430f8127017e)))) (q (q (q (w 0xbfc30284630512 0xc842388302817f 0x10a425a804f08a6 0xbfe37985db02a2) (w 0x1bcc3c784d50f26 0x1e601d8079017e 0x2fe3a3874b08b5 0x13c229832105f5)) (q (w 0x13e2ed81510852 0x160203cc079017d 0x2fe0d48a230756 0x138c19085b9010d) (w 0x2892043c42909ca 0x34c4a5864507e2 0x3a45e080d101aa 0x46405d89d503b2))) (q (q (w 0x76621a87ab093a 0x76217dc523010d 0x1e42b8853f1496 0x1bec050852083b3) (w 0x164c1f983131346 0x2ec48b8471081e 0x7643a987410e92 0x12842ed85710a7e)) (q (w 0x14fa050c079086a 0x76613e803b09aa 0x1d3c181ca4b0f69 0x9f405081d9018e) (w 0x1d7c113407980f2 0x14243c480a18f2e 0xea4035427d80f2 0x2ec232848b0992)))))))) (q (q (q (q (q (q (w 0x2f343c787a3024e 0x12d402782fe80d7 0x240078016809f 0x108c3c940098026) (w 0x24027800f893a 0x1e413e806b09aa 0x2c92009c03b0012 0x1c02027c463114e)) (q (w 0x2403c80c71496 0x2f32035c01303b2 0x1e4009806b018e 0xc844da40138012) (w 0x11c4156806b9152 0x15ec26d882080f3 0x9f61e28547138e 0x3f4081820b00e9))) (q (q (w 0x3f60908b8311ba 0x3644a884470859 0x6c07f4103867e 0x284a00dc0e9062e) (w 0x2ac05b8269047a 0xaa414c801b0152 0x2f0432680fd052a 0x1314224812113aa)) (q (w 0x282c13e8bc708ba 0x1d5c3be81511706 0x10bc09087810a12 0x1de43bd803b0bf2) (w 0x1de420d80130e8a 0x2324244401b8026 0x24c04881f503f2 0x12842ed812d03a6)))) (q (q (q (w 0xb2c03783eb086a 0x47417981fd0da2 0x1e141b8811911f6 0x1d143c0801b03b2) (w 0x2743bc401b8026 0x6c26a87850e8a 0x31c009803b0de2 0x4e00986f10036)) (q (w 0x2a00dc4ab0015 0xb1c2e382090cfa 0x2704325403b8732 0x303419a85970296) (w 0xec0b6840f0816 0x22743fe82950376 0x4c09a8509047e 0x127409180c1093a))) (q (q (w 0xa5401d87928127 0x304049889d0f9e 0xe6c27040938026 0x153c244839f0b62) (w 0x82426c835b099e 0x27629f84a1086a 0x1e4a049c0930bb6 0x25401d40ab8f9e)) (q (w 0x8bc0378190816f 0x3f64ce8226818f 0x3fe0b6800f093a 0x228c08ec29505f5) (w 0x2ec3c9847107ce 0x24c0a880b701fe 0x24e2ed809d0026 0xa54193853b1321))))) (q (q (q (q (w 0xb1c01d82090392 0x1dec3bc80b10732 0xee00981350126 0xf5404ec8e50f09) (w 0x24c00982eb0076 0x1b42058c1510077 0x2dc0b688f1018e 0xec3bc82770162)) (q (w 0x71c00981350126 0xee009803b04ee 0x9fa049c11b1705 0x18cc11482cb083a) (w 0x2c25585ff03a2 0x5411881331246 0x14e400540158bb6 0x4cc17282e7095e))) (q (q (w 0x5401d40b18bb6 0xb043c240158026 0x2a9c480801a81ff 0x4cc021828b0abe) (w 0x5411881ab012a 0x4e00480130076 0x214409e81530bf5 0x105400581b107fe)) (q (w 0x5c426f849b0b8e 0x3a200ac77502de 0x1ff40208127003e 0xf4060849d0f26) (w 0x187c26f8aaf002a 0x1d4a01dc5d909da 0x137c0af8aaf002a 0xec3a385d90c3e)))) (q (q (q (w 0xc7201dc0130012 0x251c203840100a6 0x10d4487833d0372 0x4c004803b007b) (w 0x2abc1f2800a8077 0x128455885b103d2 0x14e00480438e12 0x2e6c33e84ab0905)) (q (w 0x2459a85c7043e 0x4c01d800f0267 0x9cc068822282bf 0xcf42ec877502b6) (w 0x57e009815f047e 0xec0af87cf0895 0x2abc172812882bf 0x176400884a109be))) (q (q (w 0x46009803b02be 0x187c26f8aaf0029 0x4c00ac0090bb2 0x54421488868077) (w 0x1b409e412989be 0xec007415f80d2 0x4c238812882e3 0x4f2008c1710022)) (q (w 0xdd455781b1068a 0x544214830b0bf6 0x176430f84df01da 0x92c0af4129861e) (w 0xe742a0802b0396 0x54421484e309ce 0x7da015c27709be 0x12842ec842f14a2)))))) (q (q (q (q (q (w 0x57e004803c827b 0x4600881718026 0x73c008803b0f09 0x4cc00887790077) (w 0x1de407f81ab8026 0x2a341ea41b98022 0x4404e80110372 0x1de4175803a813b)) (q (w 0x187c015403b8022 0x27401d87450356 0x4a40b880110026 0x460048013013a) (w 0x206439b89d50cc9 0xd1c09387bf138a 0x18ca009c49d0182 0xb2c0688333165e))) (q (q (w 0x176c5a183010f5a 0xee29087b08057 0x234c2878a85089d 0x1d3a04ec97b0022) (w 0x276469809d12f6 0xc32094c7cf0f3d 0x109c21285b30666 0x35416f41718bb6)) (q (w 0x8fc062864701a6 0x58c18085db012e 0x4a4008850f096a 0x1f3c3da40c5813a) (w 0x1d1a04ec09d018a 0x27446980ab12f6 0x34421a8170813b 0x143404e84a10602)))) (q (q (q (w 0x71c3a440c58022 0x177c0628b7d11a6 0x6ba04ec09d0022 0x1d1a062c29f0be6) (w 0x1a74009412986c2 0x25ec22f40138022 0x4e0078a850026 0x6ae54284170831)) (q (w 0xf141e580df0195 0x14ac10081e1030a 0x12d4420887b0356 0x94c4ce80b5087a) (w 0x187c0098463018a 0x143c542809d0bb2 0x4e008878d047e 0x4c05588d30251))) (q (q (w 0x4cc3a74013813a 0x4c04e88d30f6a 0x18141a8866c8157 0x4e009878f0156) (w 0x4e009815f0139 0x113204ec4df0935 0x58c13a8ac50596 0x15ac0ea861c8157)) (q (w 0x15f4291861b03ae 0xa6416589a50a86 0x219c5df82f5052a 0x143c10881211706) (w 0x4c21785f90022 0x102c3b98096818b 0x148c30d8459181a 0xb2c4d285430afa))))) (q (q (q (q (w 0x2efc17a82950532 0x46405d893310ce 0x176c062875b0f12 0x44287869d0422) (w 0x12d4009842f0bf2 0x14b452a8970818b 0x15f41e281c10d36 0x272431a40cb8fce)) (q (w 0x4dc16580cb0a86 0x49c46e8855138a 0x3143c9879f0ee2 0x44287861f0422) (w 0x2dc3a588f8818b 0x9b205bc013018a 0x31405b87470412 0x115405540b78026))) (q (q (w 0x202457040c58bb6 0x2dc00740cb872e 0x110404e800a816f 0x11642628a4f0bd6) (w 0x158c2be85230c36 0x1ffc31a83c50a86 0x4dc17a82950596 0x84405b861f10ce)) (q (w 0x10bc008850f0d3a 0x37e08c85f90026 0x37c24e813308bd 0x211206fc4b5016e) (w 0x38c20580d107e2 0x148c30d84590176 0x176c31a85430afa 0xb2c43382950bf2)))) (w 0x464287821105ea 0x10bc05b8011096a 0x1218026 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58278545989685),(1,23295425664684957676194761933760623552583277289494),(3,127008694272147),(4,163),(5,14631420108),(7,138553498501205),(8,140201960611880),(9,9408920458058793656373),(10,140204712976424),(11,9798992004),(13,140202699505868),(21,9408839333890664865833),(22,16644743288),(23,792724804889280552),(24,1144046262251356306),(26,139103321989246),(27,1974485),(28,7342691439533838475398),(29,168798831447851581446187846678836261797932),(30,140203236532386),(32,3763518633292515835908),(33,1148550411634614434),(34,1892391),(35,572025879065534511),(36,65287528854431370362806334),(37,9335065932723051700289),(39,563003285440004116),(40,69822545518599),(41,140203907670241),(42,1108007568621060231),(43,140203907670151),(46,414377898989133856),(49,1148548762098712766),(50,19948751844240868136501252),(51,936836693155217543),(52,9195020328),(53,738659064540209212),(54,9195003944),(55,9731907624),(56,1148555359906750654),(57,554003234286264358),(60,90168342782017),(65,8302021209458690121872),(66,9408924972110761697442),(67,8707709969686982205492),(69,62871669612198455084646532),(70,6493907013966452818001),(71,16175079617),(73,7584096333),(74,139101174472756),(75,9076797940563893182502),(77,69827377504288),(78,16980435149),(80,126450683093077),(81,140204713058511),(82,14161494171),(83,12550570131),(85,77078245372325763456770070),(88,1148550409084076194),(90,50583239565331),(91,5172608729671532664655998926856277),(94,29140413759493),(95,170159960996672405586308530137545950216236),(98,42374213562325846649235350612534419497),(99,869295894159302696),(100,14295285812),(101,74357793343369651699204228),(102,105014568730665),(109,4169459613798350053421),(111,42374274409552843846285060021055922261),(112,4685981958661636603942),(114,138546787131445),(115,626470505813431943620986159156),(118,132506654711860),(119,1139518470817833012),(120,1008897582438883367),(121,3557031941),(122,9408979020803848241314),(124,382843355815747604),(126,563003285909971010),(127,1135023660840157237),(129,609140251994712822843169628212),(130,4612068857383210876940),(131,16980385985),(139,69826102698049),(142,6051022999119355945012),(143,74356907471758818833915987),(144,42374274409552843846285060021055823937),(145,1035883995898486850),(152,21104030036376312076124459336202666028),(153,9408979015306223190209),(154,16107708528),(156,139103322153108),(157,262474118076930293647676858374),(158,9408979015306289889332),(159,139104395731132),(160,14942277077604128309252),(161,1108007568218300566),(163,38387305779774817938227237),(165,1315075283132653572),(166,1315079681447600132),(167,11611185192),(168,11073388584),(169,11074052136),(170,11611185204),(171,11074052148),(172,1117022464054165624),(175,17114652897),(178,3910988990995329368068),(179,16980582625),(180,38387305865350358489178150),(181,981897982155620454),(182,138552692973661),(183,127005338427432),(184,77077212327661326792712233),(185,95668719894569),(186,126455515504774),(187,136352328261673),(188,292768064666509353),(193,38387305950939093246844969),(195,468400752277233669),(196,508963935249285137),(197,828759099600830504),(198,3557031955),(199,8486331026406911295528),(200,828759099466383400),(202,122106193763040056035655739),(205,1843335),(206,16711688244),(208,1802453),(209,5704392712),(210,631424382328704117212195749929),(211,563009333559468052),(212,68726725238869),(214,262471096758649569833841115140),(216,102266259734690),(217,213859440975876),(218,38387859393796452441759781),(225,139654084747470),(226,140200551743650),(230,149741855825782718108185127149784916967428),(233,15101296785),(235,123160135106767),(237,1751958533525987372),(238,124257967702056),(239,69825900986415),(242,5172638443557021432155533327794272),(243,831933489464146074151954939920),(245,17114603680),(247,14295105600),(252,131957436235919),(253,869295894025084980),(255,67103352554075441764769833),(257,170161456459297296288763959029941179629612),(262,139102852391120),(263,35738288988177),(265,110016382146546708460699668),(269,851242456342405152),(270,106114751782952),(272,2040039),(274,8892267488468502978696),(275,58280626528322),(277,869296994543485073),(279,106114751537192),(280,132504104607784),(281,504463086280081412),(283,126455515504777),(284,468430990793490473),(285,68727664902241),(289,65289225990906151761608724),(291,9408924968260255842400),(292,12550823988),(293,12013690932),(294,139101174456467),(295,136353737015348),(296,4612190472168892964884),(299,1416267480067650672120021707233110163949305900),(300,3394583748519789887508),(301,631425893485974131892258611253),(302,98417364869172),(303,101715899752500),(304,846777896022474804),(305,9002857885867223318580),(306,9002857885867223187508),(307,1148550409084174481),(308,9002857882567748780084),(309,69827377741886),(312,9408848402669953089589),(315,106115287646248),(316,572014334193319983),(317,136901613223976),(320,77078356160951920163569716),(321,65286532653685248512221207),(324,16912310364),(326,1148553158735790270),(327,9076897086833086128283),(328,572019281996005417),(336,9298275971834409558036),(337,314474552821491687309735116862),(339,123709823860896),(344,32039928803546090067722260),(347,1771072099552969424901),(348,77077913339988015860940853),(349,14765744315),(350,139100906020916),(351,106115557072948),(353,218256615145492),(354,139100905906228),(356,1135043453593026613),(359,11207688245),(362,8264708860154424852544),(366,16175128801),(368,106115691282594),(369,1062973770027737138),(371,140203907186850),(372,14966947936),(379,108310284689493),(380,9335052419175860986018),(382,309519165997544756919495245870),(384,56628405936150),(385,1135039055009587265),(387,468412297619251205),(389,134156593717453),(392,179226771251223),(394,262468981064588178354757353476),(396,9408979023553701093538),(397,534828484830633015570338226214),(398,950348591616016516),(399,42374132393061257800559636903828439048),(401,178125984538628),(407,2576168110887034289506732560728108),(408,139104396099809),(410,4630945797),(412,16175128783),(413,74357129242568602464567446),(416,9408924968253812711463),(417,1843413),(420,14905446628855235551270),(422,77078319244944124535095420),(429,15101280465),(434,1148557009374953536),(437,67793163363561774816306347239704903724),(439,69521056542781569648369686),(440,954868682508107837),(441,139104932864219),(442,9076883578784056729640),(443,140203236458703),(444,69827377619015),(445,495453140528119849),(446,14966300769),(447,4132561606655657492524),(448,139103724667044),(449,33853944744784538091667500),(450,4612235519711716900941),(453,138555176222816),(455,132506319167540),(456,110016861820450413839032364),(457,8523395670031263604789),(464,314474553079813667132507963450),(465,68727060570153),(467,139103322218702),(474,1017926228882333748),(475,1144041313240334420),(477,140204713058529),(480,1071978770998018193),(483,436900846203306001),(488,2751627271),(489,101553901355201108105232400),(490,1139534415010627648),(491,139104395690148),(494,76473450416678704054173736),(495,954832948380205121),(496,123709689479364),(503,37783101304549962534101012),(507,1801489334609272850),(509,76171219038348886018834556),(510,67076786659347),(513,1139534963693428788),(520,9408852844689547051049),(521,50583239622709),(522,139103388934184),(525,1135023667215605844),(530,122060287819926),(532,2007092),(533,15101190294),(537,2040021),(541,846777894210412596),(543,9076838540038333038727),(545,309517049897767611647740461122),(546,52232909922324),(552,77078171666480789949259896),(555,1139511872674177076),(557,7114334293),(559,864744460473876544),(569,69827377856589),(570,9335137985368414650420),(573,7822288776547389014100),(578,138553499295956),(590,67),(595,35735470219272),(603,1148550410023567522),(606,1139542661952872654),(608,134156593676493),(609,1139514621251829812),(613,342311506039324676),(614,1022420481855488052),(616,1022418281489924148),(618,1148557009374953524),(622,139104395690171),(629,21103644531929143014340069997037010948),(635,127008694206600),(642,9408924972109419520162),(643,139649050722388),(648,131948576833616),(654,69827176546369),(655,88255421988844984502124548),(661,38085074315869460088864812),(671,1148557009308401889),(684,1139543209829220404),(692,6936804515419081547828),(693,1080995317645164718),(698,135254830153875),(700,7822288783141639716880),(707,77078356138407532808126516),(709,136905708019764),(718,68726725247027),(723,563009333223923780),(724,563017027993190445),(726,139103388934196),(730,15167692852),(735,2072825),(741,83023128199221),(755,46732801130504),(756,1139534415615606868),(762,131406136729750),(763,1139543211641413684),(765,134155922079877),(782,4575283464424686731308),(786,32040076422541273222185026),(792,3837305611237292580869),(794,140203706269886),(797,105785658232686375024066638),(798,1751936540138848260),(799,1751958533056086060),(800,1787965337157812228),(802,1823994134176776196),(803,29140413915141),(807,81304430810679363213336642),(811,3252517),(813,3350821),(815,8523287566048020906046),(816,1769972931565568044),(818,1783483730447679532),(820,1819512527466643500),(821,1842030525603495980),(822,16107044928),(824,3350833),(826,3187007),(833,3219781),(840,14794766178158820032578),(842,563003285440143392),(843,3318097),(844,3318111),(857,544996034964144169),(861,76775866424604137023455430),(865,68725181653069),(875,468396903785209861),(881,138553499295951),(883,68727060832273),(884,572019281995571222),(890,1116968032187777040),(893,68727060791341),(896,9298240003512342618217),(897,249),(900,1148550411634614491),(901,8523726907),(911,7181320242),(918,1085491219751043205),(954,1892518),(978,140203907670182),(991,46732801212438),(992,9298258023415256023236),(993,5704745013),(995,544992184458616854),(996,572024230469492798),(999,8389304373),(1000,1148539965267394710),(1003,262472306053435592238002880532),(1004,126456656355462),(1015,127008090243222),(1016,1108009218089877654),(1018,14899937415),(1019,69827377741889),(1020,140202833264775),(1022,3557064724),(1030,3579051173861910544396),(1031,135254427451527),(1032,69825498669118),(1034,69826572197905),(1036,218257487486980),(1039,572019281593114665),(1042,508960088569323561),(1043,69827377725500),(1045,69823350833184),(1046,69823350849574),(1047,136905708208312),(1048,4026966052),(1053,414377898989232148),(1059,495453140528414761),(1066,53330676531248),(1067,9003029011654390005852),(1068,130300517498972),(1069,53332622876704),(1071,69827377856604),(1072,69823350874150),(1074,8523227183),(1075,508942496047636512),(1078,414377898519330836),(1080,119860459266210),(1084,1148555905367113890),(1085,3557081110),(1086,1099002567651278984),(1089,114905475416096),(1090,9408974517197441671207),(1092,53329065590801),(1093,9076897086833690108082),(1097,5704687652),(1102,4026966036),(1103,563003285440167968),(1104,57181517258799),(1105,563009333223923732),(1112,6510256196),(1113,46732801359908),(1115,6510256136),(1116,53329065574417),(1117,17114800372),(1120,6510329948),(1121,122602056810528),(1122,563003286044188704),(1124,1148553160883396798),(1127,69824558932006),(1129,5704785973),(1130,69825297104934),(1132,1824004582758588422),(1134,53330676514864),(1136,4161183751),(1137,8389042226),(1138,1024053),(1140,140202431004822),(1141,69823350874134),(1143,74958714018894319236644896),(1144,62128917282833),(1145,2040033),(1154,68725181661204),(1156,572024230469492830),(1158,896276805966422057),(1159,15503991003),(1163,8389304402),(1167,495453140528185385),(1169,16174915760),(1171,69827377872990),(1174,1819512527936544812),(1177,2751725573),(1180,8855473099851636269140),(1182,572025879736934494),(1184,563017029335531597),(1189,1148541614534836374),(1191,1135026966690889852),(1192,14228299911),(1196,140203907473601),(1198,69827377872958),(1202,131948576833584),(1203,2150098845719558045365482201071620),(1204,1747425245675167748),(1207,507923),(1209,69825498669088),(1211,17114833086),(1212,140204712902846),(1213,17114833089),(1214,2147663891),(1219,16980287693),(1220,136354408792184),(1226,508960090381459488),(1227,62129588469840),(1230,8389484636),(1233,8389361723),(1234,1148555359906676926),(1235,136349576364152),(1239,277330608654923736974124138512),(1240,15503966421),(1241,135254830129302),(1246,2515298598550982996049172416266306),(1247,122608432431168),(1248,468430992672440327),(1249,9408974517205159870566),(1250,46731995906053),(1254,262470492037476332790708486148),(1256,8523702366),(1258,62126769430560),(1262,572024229395554336),(1263,572025876515348512),(1265,2751725575),(1267,15503892630),(1269,122060287819799),(1272,118753631723543),(1275,7181320245),(1277,69826370846742),(1280,571992889958408224),(1287,122060286779415),(1288,127008090226824),(1289,2150190453584585924434242635448324),(1290,314468809833471633322033012780),(1291,262463237744553761983627837444),(1293,19948751938817560292696068),(1294,122408425186410819356295234),(1295,119688342092277903713206338),(1296,122609774608468),(1307,135254427451599),(1311,2039992),(1317,8389304385),(1327,140202431152326),(1331,16174915748),(1336,14496620639),(1338,16577495204),(1340,134156258173092),(1343,4169459613797343305769),(1344,132506252460192),(1345,495453140527923222),(1348,932341890627543176),(1349,491573),(1350,532533),(1353,6510256150),(1354,69827377668161),(1357,3557031958),(1358,6509994006),(1359,53330676203540),(1364,990910679573217428),(1369,1949927),(1371,1148550411231813822),(1375,1745044),(1377,57181517406249),(1378,495453140527947798),(1379,140203706294462),(1382,15503892644),(1383,508960088569397265),(1385,14227628085),(1388,17114800344),(1389,572024230469492801),(1390,139104396001444),(1394,123154966773793),(1399,14497210503),(1400,122060086493334),(1402,4362584124),(1403,139104395854000),(1404,1085491219751534728),(1409,5172633493308612027649046307143830),(1411,76473561164705937151795388),(1412,9335178535360133562461),(1415,17114734823),(1421,563003285440069692),(1424,2535563671855448907461402672087084),(1426,563003285440184340),(1427,38085074315869460290175015),(1428,4362256404),(1433,77078097870495645380886678),(1436,1148555359436914878),(1437,544994385696464934),(1439,4685941425713019625513),(1441,56629010014249),(1442,544992182982221832),(1444,4169459613796068098093),(1448,139104395952292),(1458,69826572197929),(1462,1013431976714764481),(1471,139104395993264),(1472,46734747738132),(1473,62128917159968),(1476,69825498456124),(1477,364829504176177156),(1488,1013428676568686728),(1489,69822545518633),(1492,139104396042404),(1493,1139531116745236676),(1505,123314603042287727302688800),(1506,1819516378978721824),(1517,140202833756358),(1520,508960088569380905),(1521,1639371844329447468),(1523,9408979015305954599074),(1527,9335052419174854328484),(1539,69826370871318),(1542,50583239294995),(1543,563000536660934676),(1544,12027772589199156068430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596047 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c09081330e8d 0x6b205bc00f016e 0xac44e289e3015e 0x13241d483cb133a) (w 0x4408d8463098a 0x2406540af816e 0x58c04b89168197 0x4428785db0f12)) (q (w 0x502057c0af016e 0xa6c49680bf0c0e 0x275443382f50556 0x143c4e289e30422) (w 0xc8426f82e2817f 0x166c451840f0a46 0x2bc05d890508e2 0x2f6a057c4b5016e))) (q (q (w 0x1f1c05583330b66 0x12840b880d10942 0x37e0f580ae816f 0x1e7a090c2491115) (w 0x14fc3cb8749017e 0x10d405b80df022a 0x1274008850f015e 0x4bc0578009007a)) (q (w 0x32a057c0af01be 0x1da411340bf8b76 0x37e057878f0f46 0x4a62868435016d) (w 0x4f418141338f36 0x4c004874f0266 0x4d405780df0022 0x119c4ca4013815e)))) (q (q (q (w 0xf601e877a815f 0x29fc0e083cb0c39 0xb4431c85430afa 0xbd451082cb059a) (w 0x1e142fc812711ba 0x1de42ed850f0c3e 0x4400987810422 0xbac1b88be081bf)) (q (w 0x1de4008878101be 0x25ec3a240df8026 0x5ca099c01301be 0x1dd426f843f0aca) (w 0x4d62ed83271566 0x4c3bc813301fd 0x15cc486842c81ff 0x182407184c901a2))) (q (q (w 0x11ac2d985ed0236 0x22e4368812b018a 0x187c510850f0bb6 0x1de4099878505ca) (w 0x37c3a280110f02 0x147a062c0130ef6 0x1b5c0d980dd0caa 0x14ac293823a826f)) (q (w 0x9cc2a485ed048a 0x4dc1b780ab04ea 0x1df43bd8163018a 0x187c510850f0eae) (w 0x1de4099878501fe 0x4c06f80110f02 0x23a443e800a8157 0x15940b980d9009a))))) (q (q (q (q (w 0x2acc3ba84df0ac6 0x3fc21480ab067a 0x2dc01e40ab8022 0x2ac2878009086a) (w 0x4e00880130f02 0xf62868b0f0f11 0x6a055c9770f55 0x176c4bc80a30502)) (q (w 0xb2c05582268037 0xe341bf40a3893a 0x2de0ed89688157 0x118c58d8be30c1d) (w 0x13141b584c8818b 0x1ac406282ef0d2a 0xb3424e81db0cd6 0x1814231828905a2))) (q (q (w 0x31415588dc818b 0x28e00985710146 0x3161658977001d 0x36623180c104a1) (w 0x2c6c30781870465 0x69a06fc463181e 0xf4a07fc4630426 0x3dc31e869500b6)) (q (w 0x1a5c35a80ff0166 0x53432a86590cb6 0x12745938181030a 0x37c30284630512) (w 0xc1c0c3840e80b7 0x2cc06c805a8167 0x50433d405b88c6 0x6fc0c0816105b6)))) (q (q (q (w 0x118c059849d0c1e 0x18ea06fc193032e 0x4ce191835f0d86 0x16e02d82b501bd) (w 0x2c6c30780270465 0x79a06fc463009e 0x3fc07d80f70112 0x196432d86970d6a)) (q (w 0x226231817d029a 0x118c0d38233081d 0x1024119859c81ef 0x3dc06e831504e6) (w 0x14ac0f1808902fe 0x18142318289164e 0x16c06f828501b2 0x1ac406180fe80b7))) (q (q (w 0x840bf40898c7e 0x7415b40c38052 0x2240ae80c3081e 0xa2406f828500b6) (w 0xb6a00ec60508c6 0xe3419186810cea 0x118c30f8b1b0c1e 0x1a0c34c813280b7)) (q (w 0x169c16d86770cf6 0x187c02d81c10352 0x16e0c9819708c6 0x22602780271635) (w 0x7040d380270b4d 0x187c00e805b0112 0x28c00880130ae2 0xae200ec0c508c6)))))) (q (q (q (q (q (w 0x1e4c00d85db0632 0x1e22013c0130012 0x18e459c8543108e 0xdfa02dc5ed0b22) (w 0x226306860b08da 0xc7c0c0801f016d 0x4c2b883910682 0x76c35880110596)) (q (w 0x9c008805b0f16 0x7425a85db0596 0x740098011007a 0x6fc1a08180803f) (w 0x176c25a805b0c16 0x9c15580110026 0x4c01e80108147 0x2de30f81e4807b))) (q (q (w 0x2dc3a380a3003d 0x740138605007a 0x130200ec2cb0026 0x17fc00585b10b42) (w 0x176c2508633003f 0x1e7a013c013156e 0x9c00e40a38252 0x30e42a801d8596)) (q (w 0x150c19980d11665 0x58c1bd823904ea 0x270c31a40c58bb6 0x4c25a8979018a) (w 0x157400f40c58022 0x176c00986350c66 0x15c066401f896a 0xab412340578f4a)))) (q (q (q (w 0x74178801305d6 0xb943a940c38186 0x336009800906ca 0x2c9206cc2e50e91) (w 0x2d140b180dd012e 0x37602b80d8812f 0x3342ed8013012e 0xb944df40978022)) (q (w 0xa240598165012e 0x187c066860508c6 0x30c008801f003a 0x7945a18586812f) (w 0x30c04b874705aa 0x44004861f003e 0x25e00e80130ae2 0xbc41558855048d))) (q (q (w 0x25c00e801305d6 0x30e06680c48167 0x31630681c10c11 0x9bc0b180dd003d) (w 0x30c23180c50b2a 0x4c0598097003a 0x2d0c00d401f8022 0x1d1c16a81e505ca)) (q (w 0x2430f80b3003e 0x7400985710022 0x18cc2ff800a8037 0x7e25085db156e) (w 0x1e7c2ab870907f5 0xbc414a80f50822 0x4c004801d0022 0x7417882ad0036))))) (q (q (q (q (w 0x104406e8026812f 0x6c04b801d0022 0x2c3c009401b8026 0x16744a0837e812f) (w 0xf428681228167 0x25c008849d0036 0x45417a80d8819b 0x44286801d03d6)) (q (w 0x15c066801b004e 0x4c00880cd004e 0x23640698a9e8037 0xd2200ec49d0c8a) (w 0x271400e88850f56 0x234c26a812713c6 0x4400d80130012 0x7600982eb048e))) (q (q (w 0x34447489230015 0x15743598ac50666 0x1e7c3a9834d0a86 0x6c0fe800906ca) (w 0x30c16580130022 0x914059401d803a 0x116a013c5950b36 0x2ce30284630512)) (q (w 0xbb404484b500b5 0x81c2ed82cb059a 0x2c84013405b8e8e 0x8e413783af048a) (w 0x1e2c24e805b06f6 0x1d1c10388a102c6 0x18140598789016e 0x6c0098571003a)))) (q (q (q (w 0x1434050401b8022 0x25c00d803d0022 0x6c1dd80128037 0x10c008801b0146) (w 0x292c009801b0012 0x7ac0978748803b 0x6c00e80110252 0x6c0298012803b)) (q (w 0x96c009401b803a 0x4c00484d50036 0x6c3bc82eb0836 0x9e0088129003b) (w 0x1dec2ab8057158d 0x74008801b004e 0x2884015401d8026 0x99c36840278c3e))) (q (q (w 0xafc00181371172 0x187c2ed847b004e 0x4c3ab85710012 0x6c00e87450a1a) (w 0x1de43bd801102c6 0x141400540038036 0x1c42ff800912b2 0x155c00e874505ca)) (q (w 0xe00d80130006 0xafc165822d0609 0x9c208847b034a 0x4c2b8861f0bbe) (w 0x1dec286801d0e8a 0x21400180110036 0x1d1400480030026 0x2a001c01b003a))))))) (q (q (q (q (q (q (w 0x544017401188f2 0x10c454e82708037 0xd0c2ed89b301a2 0x10c402a80c90006) (w 0x7600183f90bb6 0x9e03681530321 0x1e4a015c81910f5 0x7201ec0d1153a)) (q (w 0x172c554401d896a 0xd641a9806d072a 0x10c41fc833d13ce 0x145428e4043864a) (w 0x23844b340538a32 0x1565d182d302f2 0x1e0a02bc4ad0015 0xd6c267405b88ca))) (q (q (w 0xe2c1b984370946 0x11c41a1878280e3 0x2260b18168810b 0xb204bc2050afd) (w 0x1c0c3c8805b0e06 0x41c04287b880b7 0x21602d8a8d0ea2 0x21422c843716d9)) (q (w 0x28602d84a300b6 0x1d12038c4b900e1 0x1c422c81a108e2 0x16c0428a8d0142) (w 0x23c436c405b88b2 0x1ecc02d812b00e3 0x245f387ba810b 0x43c20f828e8143)))) (q (q (q (w 0xefc17081b10222 0x105435d898902de 0x137c04e87751566 0x2419e85dd0b8e) (w 0xf0c0378a108147 0x28c47884c90db2 0x16c050861f010a 0xa843c8811b0f66)) (q (w 0x5a042c0b90f22 0x54c0d880a1849a 0x1ec0ba802f029e 0x4ac117809100fa) (w 0x132436c86f50786 0x2408d805b11e2 0x28e4bd87ba8123 0x2463c880910f65))) (q (q (w 0x6843c14085810a 0x1d4224864e8167 0xf3c0de80230202 0x41446282590796) (w 0x1ee415980b3113e 0x1db43d3805b010a 0x2e43c8811b0f66 0x17742188a368047)) (q (w 0x70a03ac4bd07f2 0x1d40eb80a30c3e 0x16c16480230122 0x13241e18af68047) (w 0x4fa03ac05b0236 0x8c403a4085852a 0x1d447187b880eb 0x8e0118791047e))))) (q (q (q (q (w 0x2e4016883b0f05 0x1d4403ac05b054a 0x234c3c140238046 0x142c0e64091806e) (w 0x5141c0879d0a8a 0xfd419088b30c8e 0x102c207859b0b2e 0x1f3c3dc876d0f4e)) (q (w 0xa7415787830182 0x28c02d87830826 0x1e0c3d987cf0f72 0x28e0118751005a) (w 0x8c3d988250f21 0x21420940238146 0x1f3c3dc875100b6 0x244011802d0f06))) (q (q (w 0x23943dc40238046 0x8e3a88023020e 0x10d421587f10015 0x16e00481b0805b) (w 0x21e2048c00905c1 0x2426140a38012 0x2de004822a8167 0x21c2061c0090639)) (q (w 0x2401c40cd8012 0x36600481c48073 0xb9a06ec0090675 0x240fd40df8012) (w 0x3de004855881eb 0x12da073c00901cd 0x2417c40fb8012 0x2c600480b081ff)))) (q (q (q (w 0x8a004c00909a9 0x2e82011c70300ea 0x1004061407580de 0x40621c8ad88187) (w 0x4160c582370321 0x1eda087c1f10225 0xf640054115904e 0x1b403480168247)) (q (w 0x4ce03e805a8253 0x1274332813b0055 0x2194470813a8057 0xb4c43080531056) (w 0x2064329413b824e 0x284c0df81b4827b 0x20c412a8025015a 0x9624e8023047e))) (q (q (w 0x189a056c1b71691 0x1a3a09fc54b0922 0x8a0a0c2170ce2 0x41c3a5414d803a) (w 0x14543d787ab0a3a 0x34c02a414f8a32 0xf543c2405591d6 0x30409c878682a7)) (q (w 0x743d041398152 0x58600e87bc82bb 0x1e520b2c01d0ea9 0x743d74169803a) (w 0x8c00e813882df 0x58c59d81828273 0x6ec3fe41718046 0x12040084179913a)))))) (q (q (q (q (q (w 0x90414e82548023 0x19a450e8bc282fb 0x46c049817d0cd6 0xfc074417f8172) (w 0x1de201fc0b91536 0xf3c04b415382a6 0x7401a8794812f 0x3cc032418182c2)) (q (w 0x2143e1418381d2 0x61601b877b010b 0x132405a80291715 0x1194458803f10da) (w 0x1e22014c0c10236 0xba205ac749011e 0x1eda0c3c9b1130e 0x220c1064193803a))) (q (q (w 0x68422c84790236 0x216c24882b0832f 0x30408d809308ca 0x41c3c481970ef6) (w 0xb6416741978e92 0x61433641a5805e 0x43cf8749032e 0x1442754185893a)) (q (w 0x5f43fe80f3031a 0x8fc05c811b02fe 0x8c40d24051893a 0x1d140a280590056) (w 0x1ff407980e901aa 0x46c0be8a9d044e 0x10c005402b8172 0x10e4d884b3095a)))) (q (q (q (w 0x1274028866d0056 0xa5c545402b830a 0x3ca015c02b0276 0x104028c33501f2) (w 0x61c0a980c10f86 0x3443f74041893a 0x103402c83f10bce 0xd6c060832109ee)) (q (w 0xd0c487815307c2 0xcf40208793086a 0x56c246865e8083 0xcf416988610726) (w 0xae0c2802b0082 0x21ec05e81251435 0xff406887bf0bce 0x26c41f8877d085a))) (q (q (w 0xcf4246878b0e3e 0x27440a785dd047e 0xac28c85170f2e 0xae011801d093a) (w 0x10c020c2270f0d 0x57400e816f093a 0x1b72021c0230056 0x13dc02c806f094e)) (q (w 0x4e4487816506b6 0x5840218795006a 0x8c00e802b02ba 0xac05c81788057) (w 0x3a408d87888057 0x51c3a4817b020e 0x2e43fe814900aa 0x1274011879702ba))))) (q (q (q (q (w 0x341f880ca806b 0xef40a3817313ee 0x17ec35d815b03e6 0x171c3ba8ab31752) (w 0x177424e801d09be 0x1ff40a28023067a 0x10e01580350172 0x8c00e8405076d)) (q (w 0x12743aa81810082 0x4011801d02de 0xac01a804302de 0x48a000c49d0046) (w 0xd0c01e403587c6 0x1140a3403d93ce 0x1dc401e87851126 0x1e7c01181610f56))) (q (q (w 0x5fa000c02b0002 0x15143858025015a 0x25a012c23f04f2 0x3cc03286650a92) (w 0x5e407482c301a6 0x2a7408d803f02fa 0x8c284849d0172 0x30441e781408057)) (q (w 0x145428b851112ca 0xac1b38199033e 0xae01185710a12 0x35406980f3142d) (w 0x2a7408d817d02f2 0x7ba01ec49d0172 0x60a015c0010056 0x270406083cf097e)))) (q (q (q (w 0x27443be851107fa 0x142401285190a2e 0x8fc0118ad30ae2 0x8fc0ef803c807f) (w 0x2143a5403d8002 0xfc336803d0efa 0x10201ec02b0002 0x2b4c00e803d02de)) (q (w 0x1b72015c0230056 0x33425985f50782 0x2a423c80111172 0x10c44c38abf0342) (w 0xc0456180d102e2 0xac0a680230a1a 0xa43c3403d8002 0x2b4c001850d02e2))) (q (q (w 0x4015803d0046 0x2b9454d4029951a 0xcac1aa8bab006a 0x34406b8129002e) (w 0xba407f87f5084a 0xae1a189870862 0x199432b80510295 0x224c3e180c102fa)) (q (w 0x30411f817903be 0xae0158153006b 0xac01ec14f0f15 0x14340b8402b8c3e) (w 0xae24e80230056 0xac01fc18102c9 0x40148a8d0046 0x1e541a187868053)))))))) (q (q (q (q (q (q (q (w 0x74c36e402b803a 0x19b438080248083 0x1dc42768023006e 0xa43c280010f56) (w 0x1eac113802901ca 0x1e4a012c0290ee2 0xa401287850686 0xd63d58034804b)) (q (w 0xd43b887ab0111 0x60148001004a 0xa400081610045 0xe8412b885e8003) (w 0x8e4ae826b1022 0x2012c0030f0d 0x1c018400191ca 0xa60478744800f))) (q (q (w 0x1a018c2310b19 0xe9c0e94007886a 0xb4c0b1831a806b 0x11600081208087) (w 0x29d4407405180b6 0xfe419480c90862 0x2bc202ac00102a2 0x1acc068848d0666)) (q (w 0x1ed42a286e90522 0x68437181c2810b 0x2143cf80898686 0x15400e8161006e) (w 0x301c0688048810b 0x42024c54505a6 0x684064843115de 0x20ba008c0850002)))) (q (q (q (w 0x93a042c00104f6 0x4621980010022 0x25e000815116a1 0x2b600082bd09b9) (w 0x28044ef832f0fed 0x26c0c940b98bde 0xe8c08c8011006e 0xe0a01bc0550022)) (q (w 0x28540984055870e 0x217c14480c51346 0x2774057846b12e6 0x442f7849d0c0a) (w 0x29c449e409b83de 0x443c480c90862 0x26c057c3430002 0x46c057409b83de))) (q (q (w 0x90a04dc1ef0136 0x32421880a908b2 0x10140158abf0342 0xaa057c0010652) (w 0x26c05784050236 0x181430f80888057 0xac0f785710022 0x742834011806e)) (q (w 0x10140158011159a 0x14942394011806e 0x4008824e803b 0x2c2404340118866) (w 0x217a015c0010852 0xde000806b023a 0x4d419e8a5f02d5 0x9ba035c79d06ee))))) (q (q (q (q (w 0x1ce2ca80730c46 0xa4424884bb1379 0x14c11340898a8a 0x26e3d7822680a7) (w 0xc3c3877d022d 0x14400540af8022 0x146559830b0ab6 0x2bc00180530135)) (q (w 0x5b2029c49d0022 0x1d1422c85f70022 0x152057c0010022 0x277426284c9091e) (w 0x209c42f81c10236 0xc3c385710bde 0x4423a40558022 0x2bc02a40bd8002))) (q (q (w 0x443a280bd0f0a 0x1274029846500ab 0x273450f83c6815f 0x278c44488b91032) (w 0x1541448226817b 0x2be057849d00a6 0x1274029845f00a9 0x15600080af01ee)) (q (w 0x1e043c286e70af1 0x33a057c00104ee 0x4402d821d004e 0x98c124824b04c2) (w 0x413b842902a2 0x2bc04a84cd082a 0x4008815104ee 0x8c1fb8194815f)))) (q (q (q (w 0x1a4450a896f12ba 0x2304292848f143a 0x4fc235885f018a 0xc3c387850bde) (w 0x1e04057850f0efa 0x19c0b940238022 0xee42b385ad00ee 0x70c04e812b0b6a)) (q (w 0x1b4426f8ab30eea 0x24cc04480bd0ef6 0x1df408d845d08d2 0x1e04057850f0f0e) (w 0x14c3a280230c0a 0x1274008800300aa 0x25f432040238002 0x278c2628a1f1032))) (q (q (w 0x8c08d8b831266 0x1df43c08745015e 0x44001849d0f0e 0x3f2011c05500a6) (w 0x12e424e800f08d6 0xc840ee400f8046 0x98426680a9081e 0x119422f809504ee)) (q (w 0x5ca033c00102a2 0x8a026c08b009a 0x132a03bc49d044e 0x12fc49988b113c6) (w 0x145c4cb89d107fa 0x143c03b851906c6 0x8c00780670cda 0x26c24e805300aa)))))) (q (q (q (q (q (w 0x44001849d0046 0x442c8086801f 0x17bc0a88827052a 0x133442b40238002) (w 0x562029c0010852 0x14bc56e80558b6e 0x1e0c0a880230f72 0x8e00087b30022)) (q (w 0x26407580610279 0x22dc5498b89050e 0x12444d78389101a 0x204423284c50992) (w 0x8c169820f0236 0x443c184650f4e 0x13e156804e8047 0x2600080090f71))) (q (q (w 0x1e0c01187bb009e 0x3da011c7b30022 0x27c087404f8002 0x4a43ec8175134e) (w 0x262426f84d100d2 0x215c0c8818b004e 0x544118827714ce 0x402787b90852)) (q (w 0x2c15d805a804f 0x8942c785310a66 0x8d409583ed1512 0x3a445c80590db2) (w 0x1d4402784850236 0x12743c180bb0046 0x4425c800f0f66 0x13c3dc85ef004e)))) (q (q (q (w 0x8c3a884650f66 0x443c180bb093a 0x8b4058400b801e 0x2ec011875101be) (w 0x1ecc00587bb093a 0x2e008800f0f06 0x35403280211161 0x49c59480e901a6)) (q (w 0x1d4416980bb159e 0x1c2011c0110f06 0x1e0c13b80c708ca 0x9e00081510022) (w 0x16e42dd814309cd 0x18600081510852 0x10a42da80c30b79 0xd3c01740678002))) (q (q (w 0x23242b581f303da 0x14ec19b80cd01b2 0x5643e8842d0a7a 0x54403080670b6e) (w 0x176c3dc80150bf2 0xd5a00ac001096a 0xcb41e1835d0842 0x1a64d384c900da)) (q (w 0x29406c80810225 0x32c16280b3057a 0x5400680050206 0x1ee42ed84b500d2) (w 0x1e0c23281510852 0x11941f780010022 0x8c09387bb0176 0x1e0c24e80270ea2))))) (q (q (q (q (w 0x15c400787a70022 0x262406540058016 0x10a427385b5064e 0x7b404640158002) (w 0x16c4d2807d0992 0x10ec019840301b2 0x92c12480cb065a 0x98426682630b76)) (q (w 0x1ee42fc85710852 0x8e00084b50bb6 0x15a4132800d017d 0x3600085710852) (w 0x27c14981330225 0x269c006825d019e 0x8c0aa815701b2 0x176c3dc85f908ca))) (q (q (w 0x40088783096a 0x5dc40f87bb0436 0x22e436c811b0ea2 0x1e0c00580050176) (w 0x52006c00f0022 0x16bc2dc85bb0496 0x287a00ac0010ae2 0x131407188190126)) (q (w 0x1e0c23287a70032 0x3ba00cc11b0022 0x10a4048853d160e 0x8e00080950022) (w 0x27c01188c30219 0x254400c89a7002e 0x12e4214801504d2 0x1b6409580950236)))) (q (q (q (w 0x11944bd87bb1172 0x400887830176 0x1ec050805a8047 0x1314246811100fa) (w 0x5540ab8091134e 0x1ee4006812b0046 0x119445c86d90236 0x1400887830176)) (q (w 0x4007849d0016 0x8e23283ee801b 0x1fc0e187c90f39 0x15c4086810b0596) (w 0x269c067809f0c3e 0x10a400a801904d2 0x1e0c05d88b90db2 0x5a00ac0010022))) (q (q (w 0x44405b807b014e 0x97c04889a70612 0x4ac00a815502ae 0x2ec45c86d901ea) (w 0x5600080110f06 0xdf400a829500b9 0x1d44232811b0bde 0x1e0c3d380bb0046)) (q (w 0x50c1da40158022 0x18c2d980a301ba 0x1dd40fc8b031192 0x44403e807b02e6) (w 0x12d417280e301a2 0x15c400a87bb0bb6 0x8c3a8812b0236 0x1b6424e87a7001a))))))) (q (q (q (q (q (q (w 0x443c180bb1172 0x4007800b000a 0x1fd45778056800b 0x10a426085b5002e) (w 0x3ec146400b8002 0x10a4260838f01b2 0x1c0c002400d8002 0x413d8a3e800b)) (q (w 0x5614a8052801f 0x98a00cc0010339 0x413440238002 0xce0008260804f) (w 0x10a2029c0010495 0x40aa40578002 0x18e000809480bb 0x1332034c00108ad))) (q (q (w 0x42da40718002 0x1ee000858a80ef 0x39a03ec00101d9 0x40a8407f8002) (w 0x21e00082768103 0x4da044c00107b9 0x400d408b8002 0x16e4029800a8003)) (q (w 0x914101400b886a 0x11c1bc85a90b36 0x58c59f82d3105a 0xaa00dc50d0bde) (w 0x2b742d88af5052a 0xb4c29787790102 0xae00880030f2a 0x166c0458b810fad)))) (q (q (q (w 0x20b446a8275075a 0xac0b1850d167e 0x1e543c5849d05a6 0x4400287790006) (w 0xac02787468057 0x110c01b402b800a 0x1fdc28e80810762 0x1de43c5849d0036)) (q (w 0x1e3c01587930bde 0x1400880030f2a 0x5600a860c808f 0x1de4040808708e2) (w 0x9e41bf404f8022 0x268c207859b071a 0x11c448b885f018a 0x13c28685ef0176))) (q (q (w 0x1e4c2f780470e8e 0xc3ca878f0056 0xae00880050ef2 0x1f426f805700a1) (w 0xac3c485dd0672 0x1de2015c0050f1e 0x16fc3c98011152a 0x1e442eb807b0e8e)) (q (w 0x1e52023c0050056 0x1e4402b80471176 0x222015c0050056 0x1e1404b85e907b6) (w 0x1cb400b40478022 0x5d200bc19b0252 0x401c87d9021e 0x7f4013842515f2))))) (q (q (q (q (w 0xbd414a80d100b2 0x46457a80e301d2 0x15c251819b0176 0x204005843509da) (w 0x1fa000c2d3008e 0x25c1eb83a707b6 0x40b0400b8102 0xac479800b0f72)) (q (w 0x14c4022894e8003 0x17741ba8a7900b6 0x1e7c26f807d0672 0x2c04080570002) (w 0xa8c01b40018056 0x441ef895d0a2a 0x9e1698005093a 0x9a01cca950f05))) (q (q (w 0x5a023c0010102 0x1e40124017886a 0x7a027c0810022 0x299c540802d0212) (w 0x13c3dd84a10bb6 0x20401588f3008e 0x1140b540018002 0xdd453c805b0a62)) (q (w 0x137c03e83390bba 0x7e04080570f3a 0x2354246843503fd 0x16a016c16305a6) (w 0xcc45bf806903da 0xb43dc8045815a 0xb617588f302ee 0xb416e80450f3d)))) (q (q (q (w 0xb617588f302ee 0x1eea023c04502c1 0x5dc01680470012 0x2e2004c2eb11e6) (w 0x14542d4801b0232 0x127400883df12ba 0x400485ef05a6 0x23cc00880390056)) (q (w 0x6e01580010012 0x240088a4b0049 0x600d802b0002 0x3402e853300a9) (w 0x1eec47985db01be 0xac479801b0002 0x4140f9818a8003 0x2604382310062))) (q (q (w 0x15d423885ab10ad 0x10d40408057002e 0x2c3a980110e8a 0x1d4c0b285ef0946) (w 0x20416e83e90012 0x2e01580010016 0x7c27683e90011 0x4040800b0ea2)) (q (w 0x8e2004c02b11e6 0x1cc315827513e2 0x5dc022400b82c6 0x36479808f0ea6) (w 0x228c20780c50155 0xb6401480bb08e2 0x44286800b05ae 0xb7405a85ef086a)))))) (q (q (q (q (q (w 0x2c04781648017 0x40158005001a 0xbdc31240098012 0x404787508017) (w 0x601588f30012 0x1914337805f0431 0x35443286690cc2 0xbd407482a90532)) (q (w 0x2ec08c8af51652 0x1e8c24e804312de 0xb4c00880010f02 0x452004c02b086a) (w 0x59c3da8471055a 0x1e0401580090f66 0x2630f80110002 0x362eb84370109))) (q (q (w 0xac00480070f35 0x4336861f0002 0x64c47987b28013 0x6000802b0012) (w 0x840ad88cf0819 0x3540fe8065005e 0x464594882b01d2 0x25bc369806f0176)) (q (w 0x443bc849d102a 0x1416980010102 0x4403b80ce8013 0x1c4019802300a6) (w 0x243a38063010e 0x2600280570102 0x2400bcb650001 0x3c200dc0050f26)))) (q (q (q (w 0x2e04312401f82b6 0x13d422283ad0b2e 0x143c2a282910d66 0x159c03b804c8043) (w 0x1dd404e83b9077e 0x1e2426f8ab30386 0x1b4c05d812b0042 0x15c424e850f0312)) (q (w 0x443bc861f0002 0x7c00d87470f16 0x2600287930012 0x1d1c00480190f21) (w 0x82004c0050036 0x6e0b186e90116 0x1de400fc471006d 0x20400480050022))) (q (q (w 0x249c1c2800a8043 0x150c1b683a50f82 0x15c402b8ab30386 0x137c2f786050c3e) (w 0x143c004801b0f12 0x443bc878b0042 0x2e002849d0002 0x1e2456d80190e8d)) (q (w 0x17bc00587910442 0x2600280010012 0x18b4314828313f5 0x6628480488017) (w 0x85421580350da9 0x46407182f501a2 0x643cf877b0176 0x2fba00cc43505a6))))) (q (q (q (q (w 0x13cc20683330642 0xea010c5910b26 0x1f5c36583c901b6 0x111422c846f03a6) (w 0xc8453a811e8047 0x2424011840f0816 0x12743a980bb0042 0xf40088153086a)) (q (w 0x42a2861f000a 0x1640d140218946 0x21c063818f0db6 0xb640cd8021020e) (w 0x1514284870b0016 0x640a984350102 0x1400880010012 0x1d24083879e8017))) (q (q (w 0x4400c800b0043 0x1d12005c0090002 0x20a00fc011003e 0x63c153812901ae) (w 0x5422c819b025e 0x2400f8087018e 0x20400580270bde 0x4b4544804a8017)) (q (w 0x1bd436c81fd03a6 0x1d4408c88151056 0x29d200fc7b9020e 0x269c2ba84250696) (w 0x66c0c7806d0252 0x21c21a893d091a 0x20400f8a950ea2 0x400887830f3a)))) (q (q (q (w 0x1c0058009001a 0x2430f80010ae2 0x400880188017 0x6c010400d8012) (w 0x143c0068153007a 0x4002849d0022 0x36004800b0c3e 0x1ee200bc0170015)) (q (w 0x27ac13940198716 0x13d427c85990666 0x58c21b84a3003f 0x1d443a485450a16) (w 0x3400b8019020e 0x240058001000a 0x2430f8006801b 0x3600680010ae2))) (q (q (w 0x247c21a8a0f1505 0x1dec49c84a302c6 0x58c59d801a802f 0x152c3eb401b8a1e) (w 0x132a010c95d04d6 0x84606840f0c62 0x2ec238801d07a2 0x4400b801b0f2e)) (q (w 0x342b88005093a 0x4004800b0a1e 0x15c4004861f000e 0x23cc3c140178002) (w 0x76479879c8037 0x384541831109f1 0x1bec335868f0a8a 0x58c31482d905ae))))))))) (q (q (q (q (w 0x151423887a70bde 0x34000800b0a16 0x4400480170036 0x72005c00911e6) (w 0x42b8800b000e 0x2600b80090c3e 0x1e42005c0250f05 0x17c020400d82d2)) (q (w 0x3a42158645074e 0x34406980d5178a 0x58405d8b290232 0x5200bc16f007e) (w 0x2ec23889050b26 0x5c5258755010e 0x1424e80110006 0x5604080090002))) (q (q (w 0x1842d985b700cd 0x176c21a87f91296 0x1d4477401b8942 0x46415689a7065a) (w 0x15c429f8019086a 0x6c0af80050002 0x1d4200dc0090f76 0x1eec21a801b08a2)) (q (w 0x2c0008571002a 0x24002800d0022 0x5943a8400d801e 0x1e540098790801f) (w 0x268c1f982fc8027 0x151c05d88a30816 0x74c00f84590a92 0x58c0c486dd0946)))) (q (q (w 0x5c003843502ba 0x2c24e80030a1e 0x15c40048013001a 0xe00880050002) (w 0x6422883a3001d 0x10d403584ed0a7e 0x4c00680030f76 0x1400085710012)) (q (w 0x4043ca40018022 0xe0008009000a 0x188f30001 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h107 h114 h116 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596047 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1189,(R u121 (R u107 Z2106 107) 121),(R u121 Z3144 121)⟩,⟨(R u79 Z343 79),(R (R Z1444 u76 76) u91 91),Z2372,Z3632⟩,⟨(R (R u14 Z694 14) u142 142),Z1649,(R Z2643 u116 116),Z4010⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R (R Z2885 u64 64) u184 184),Z4120⟩⟩,⟨⟨(R u1 Z39 1),Z1216,(R u107 Z2205 107),Z3225⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),(R u107 Z2414 107),Z3694⟩,⟨(R u14 Z793 14),Z1712,(R u101 (R u85 Z2746 85) 101),Z4030⟩,⟨(R u21 Z1053 21),(R u101 Z1940 101),(R u121 Z2931 121),Z4153⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2276,Z3321⟩,⟨(R u12 Z475 12),Z1539,Z2450,Z3868⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),Z2803,Z4065⟩,⟨(R u21 Z1085 21),Z2009,(R u121 (R u114 Z2974 114) 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1335,Z2340,Z3517⟩,⟨(R u12 Z576 12),(R u79 Z1587 79),(R (R u114 Z2588 114) u116 116),Z3982⟩,⟨(R u27 Z944 27),(R u37 Z1875 37),Z2842,Z4090⟩,⟨(R u21 Z1142 21),(R u100 Z2049 100),(R (R Z3099 u116 116) u128 128),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1195,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z374 u136 136),(R u21 Z1462 21),(R Z2380 u78 78),Z3644⟩,⟨(R u79 Z756 79),(R Z1656 u128 128),Z2652,Z4014⟩,⟨Z1026,(R u37 Z1909 37),(R Z2908 u116 116),Z4134⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u107 Z2220 107),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z459,(R u14 Z1514 14),(R u79 Z2418 79),Z3753⟩,⟨Z797,(R u114 (R u100 Z1752 100) 114),Z2769,Z4035⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),(R u121 Z2935 121),Z4157⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R u37 Z2291 37),Z3328⟩,⟨Z495,(R Z1550 u78 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨Z897,(R u100 Z1846 100),Z2813,Z4072⟩,⟨(R u85 Z1105 85),Z2021,(R u121 Z2978 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1339,(R u14 Z2344 14),Z3524⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),(R u114 Z2592 114),Z3988⟩,⟨(R u27 Z954 27),(R u37 Z1885 37),Z2853,Z4095⟩,⟨(R u85 Z1156 85),(R u100 Z2054 100),(R (R Z3103 u116 116) u128 128),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1200,Z2161,Z3204⟩,⟨Z404,(R u85 Z1493 85),Z2390,Z3661⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1666 1) 37),Z2700,Z4019⟩,⟨(R Z1041 u116 116),(R u37 Z1913 37),(R u57 Z2923 57),Z4138⟩⟩,⟨⟨(R u65 Z65 65),Z1226,(R u107 (R u100 Z2251 100) 107),(R Z3259 u128 128)⟩,⟨(R u14 Z465 14),Z1518,(R u107 Z2425 107),Z3810⟩,⟨Z823,(R u114 Z1758 114),(R u114 Z2791 114),Z4041⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u121 Z2939 121),Z4161⟩⟩,⟨⟨(R u65 Z126 65),Z1305,(R u101 Z2311 101),Z3388⟩,⟨Z512,(R u27 Z1558 27),Z2483,Z3907⟩,⟨(R u114 Z924 114),(R u100 Z1855 100),Z2824,Z4076⟩,⟨(R u85 Z1110 85),(R Z2033 u36 36),(R u121 Z2982 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R u14 Z258 14),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u14 Z2348 14),Z3551⟩,⟨(R u79 Z660 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z3996⟩,⟨Z972,(R u101 Z1891 101),Z2859,Z4099⟩,⟨(R u85 Z1167 85),Z2064,(R u57 Z3111 57),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,Z1205,Z2167,(R Z3208 u128 128)⟩,⟨(R u1 Z417 1),(R u14 Z1503 14),(R u107 Z2409 107),Z3668⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨(R u21 Z1048 21),(R u101 Z1935 101),(R u57 Z2927 57),Z4149⟩⟩,⟨⟨(R u65 Z70 65),Z1230,(R u107 (R u100 Z2257 100) 107),Z3263⟩,⟨(R u14 (R u12 Z471 12) 14),Z1527,Z2435,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),Z2795,Z4046⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z2943 121),Z4165⟩⟩,⟨⟨Z141,(R (R Z1313 u58 58) u154 154),Z2329,Z3495⟩,⟨(R u107 (R u79 Z556 79) 107),(R u27 Z1571 27),(R Z2487 u128 128),Z3915⟩,⟨Z930,(R (R u100 Z1868 100) u116 116),Z2838,Z4082⟩,⟨(R u21 Z1131 21),(R u100 Z2044 100),(R u121 Z3036 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1433,Z2361,Z3610⟩,⟨(R u14 Z687 14),Z1633,(R (R Z2619 u59 59) u179 179),Z4006⟩,⟨Z990,(R u101 Z1896 101),Z2875,Z4115⟩,⟨(R u85 Z1171 85),(R u121 (R u107 Z2093 107) 121),(R u121 Z3132 121),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1191,(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨(R Z349 u69 69),(R (R Z1445 u76 76) u91 91),(R Z2377 u78 78),Z3633⟩,⟨(R (R u14 Z695 14) u142 142),Z1653,(R Z2644 u116 116),Z4011⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),Z2888,Z4121⟩⟩,⟨⟨(R u1 Z41 1),Z1217,(R u107 Z2217 107),Z3226⟩,⟨(R u65 Z446 65),Z1511,(R u107 (R u79 Z2415 79) 107),Z3696⟩,⟨(R u12 Z794 12),(R (R Z1735 u36 36) u50 50),Z2753,Z4031⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,(R u121 Z2932 121),Z4154⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),(R u37 Z2278 37),Z3322⟩,⟨(R u14 Z477 14),Z1541,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3898⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 Z1808 107),Z2806,Z4066⟩,⟨(R u21 Z1086 21),Z2011,(R u121 Z2975 121),(R u21 Z1086 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1336,Z2341,Z3519⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1588,(R (R u114 Z2589 114) u116 116),Z3983⟩,⟨(R u27 Z945 27),(R u37 Z1876 37),Z2849,Z4092⟩,⟨(R u21 Z1143 21),(R u100 Z2050 100),(R (R Z3100 u116 116) u128 128),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1197,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,(R u85 Z1475 85),(R Z2381 u78 78),Z3645⟩,⟨(R u79 Z772 79),(R Z1657 u128 128),Z2654,Z4015⟩,⟨(R Z1037 u116 116),(R u37 Z1910 37),(R Z2909 u128 128),Z4135⟩⟩,⟨⟨(R u65 Z62 65),Z1222,(R u107 Z2221 107),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1515,(R u107 Z2420 107),Z3755⟩,⟨(R u79 Z811 79),(R u100 Z1753 100),(R Z2776 u50 50),Z4036⟩,⟨(R u85 Z1065 85),(R u37 Z1961 37),(R u121 Z2936 121),Z4158⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R Z2299 u173 173),Z3351⟩,⟨Z505,Z1553,Z2462,Z3903⟩,⟨(R Z906 u50 50),(R u100 Z1848 100),Z2814,Z4073⟩,⟨(R u85 Z1106 85),Z2025,(R u121 Z2979 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1340,(R u14 Z2345 14),Z3525⟩,⟨(R (R Z644 u5 5) u15 15),Z1606,(R (R u114 Z2593 114) u116 116),Z3990⟩,⟨(R u27 Z956 27),(R u37 (R Z1888 u5 5) 37),Z2855,Z4096⟩,⟨(R u85 Z1157 85),(R u100 Z2055 100),(R (R Z3104 u116 116) u128 128),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1201,Z2164,(R Z3205 u128 128)⟩,⟨Z405,Z1496,(R (R Z2404 u15 15) u43 43),Z3663⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z4020⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u57 Z2924 57),Z4139⟩⟩,⟨⟨(R u65 Z66 65),Z1227,(R u107 Z2252 107),(R Z3260 u128 128)⟩,⟨(R u14 Z466 14),(R u14 Z1519 14),(R u107 (R u79 Z2426 79) 107),Z3816⟩,⟨Z830,Z1765,(R u114 Z2792 114),Z4043⟩,⟨Z1076,(R Z1983 u167 167),(R u121 Z2940 121),Z4162⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3445⟩,⟨(R u27 (R u12 Z515 12) 27),(R u27 Z1560 27),(R Z2484 u128 128),Z3909⟩,⟨(R u114 Z925 114),(R (R u100 Z1865 100) u116 116),Z2829,Z4077⟩,⟨(R u85 Z1111 85),(R Z2034 u36 36),(R u121 Z3026 121),(R u85 Z1111 85)⟩⟩,⟨⟨(R u14 Z262 14),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u14 Z2349 14),Z3602⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4000⟩,⟨(R Z983 u91 91),(R u101 Z1892 101),Z2862,Z4100⟩,⟨(R u85 Z1168 85),(R u57 Z2070 57),(R u57 Z3112 57),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1206,Z2168,Z3209⟩,⟨(R u1 Z421 1),Z1504,Z2411,Z3670⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨(R u21 Z1049 21),(R u101 Z1936 101),(R u57 Z2928 57),Z4150⟩⟩,⟨⟨(R u65 Z71 65),Z1231,(R u100 Z2260 100),Z3317⟩,⟨(R u14 (R u12 Z472 12) 14),Z1530,Z2437,Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R u114 Z2796 114),Z4047⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),(R u121 Z2944 121),Z4166⟩⟩,⟨⟨Z147,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3496⟩,⟨(R u12 Z566 12),(R Z1577 u15 15),Z2488,Z3916⟩,⟨Z936,(R (R u100 Z1869 100) u116 116),Z2839,Z4085⟩,⟨(R u21 Z1133 21),Z2045,(R u121 (R u107 Z3037 107) 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1435,Z2366,Z3611⟩,⟨(R u14 Z688 14),Z1634,(R (R Z2620 u59 59) u179 179),Z4007⟩,⟨Z992,(R u101 Z1898 101),(R (R Z2880 u64 64) u184 184),Z4117⟩,⟨Z1180,(R u121 Z2096 121),(R u121 Z3137 121),Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1192,Z2117,Z3158⟩,⟨Z370,(R u21 Z1449 21),(R Z2378 u78 78),Z3635⟩,⟨(R (R u14 Z697 14) u142 142),(R Z1654 u128 128),(R Z2645 u116 116),Z4012⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),(R (R Z2906 u116 116) u128 128),Z4122⟩⟩,⟨⟨(R u1 Z43 1),Z1218,(R u107 Z2218 107),Z3231⟩,⟨(R u65 Z450 65),(R u14 Z1512 14),Z2416,Z3703⟩,⟨(R u12 Z795 12),(R u100 Z1749 100),Z2767,Z4032⟩,⟨(R u85 Z1060 85),Z1958,(R u121 Z2933 121),Z4155⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1248 27) 57),(R u37 Z2287 37),Z3325⟩,⟨(R u14 Z478 14),Z1544,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3899⟩,⟨Z883,(R u107 Z1811 107),Z2811,Z4068⟩,⟨(R u85 Z1103 85),Z2019,(R u121 Z2976 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1337,(R u14 Z2342 14),Z3521⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1589 79),(R (R u114 Z2590 114) u116 116),Z3984⟩,⟨Z946,(R u37 Z1879 37),Z2850,Z4093⟩,⟨(R u21 Z1144 21),Z2051,(R Z3101 u128 128),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1198,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z402,(R u85 Z1487 85),Z2382,Z3649⟩,⟨(R u79 Z773 79),(R Z1658 u128 128),Z2656,Z4016⟩,⟨(R Z1038 u116 116),(R u37 Z1911 37),(R (R Z2910 u116 116) u128 128),Z4136⟩⟩,⟨⟨(R u65 Z63 65),Z1223,(R u107 Z2222 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z462 12),(R u14 Z1516 14),(R u107 (R u79 Z2421 79) 107),Z3756⟩,⟨(R u79 Z812 79),(R u114 (R u100 Z1754 100) 114),(R Z2778 u50 50),Z4037⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u121 Z2937 121),Z4159⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),(R u101 Z2304 101),Z3378⟩,⟨(R (R Z506 u76 76) u78 78),(R u27 Z1554 27),Z2472,Z3904⟩,⟨(R Z908 u50 50),(R u100 Z1849 100),Z2815,Z4074⟩,⟨(R u85 Z1108 85),Z2027,(R u121 (R u114 Z2980 114) 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u27 Z1358 27),Z2346,Z3545⟩,⟨(R u79 Z656 79),Z1608,Z2594,Z3991⟩,⟨Z959,(R u101 Z1889 101),Z2856,Z4097⟩,⟨(R u85 Z1159 85),(R u100 Z2056 100),Z3105,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,Z2165,(R Z3206 u128 128)⟩,⟨Z406,Z1500,(R (R Z2405 u15 15) u43 43),Z3665⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z4021⟩,⟨(R u21 Z1045 21),(R u101 Z1933 101),(R u57 Z2925 57),Z4140⟩⟩,⟨⟨(R u65 Z67 65),Z1228,(R u107 (R u100 Z2254 100) 107),(R Z3261 u128 128)⟩,⟨Z469,(R u14 Z1520 14),(R u107 (R u79 Z2427 79) 107),Z3817⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1787 u36 36) u43 43),Z2793,Z4044⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z2941 121),Z4163⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3488⟩,⟨(R u27 (R u12 Z520 12) 27),Z1562,(R Z2485 u128 128),Z3911⟩,⟨(R u114 Z927 114),(R u100 Z1866 100),Z2830,Z4078⟩,⟨Z1129,(R u100 Z2042 100),(R u121 Z3027 121),Z1129⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2356,Z3606⟩,⟨(R u14 Z674 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4003⟩,⟨(R Z988 u91 91),(R u101 Z1894 101),Z2863,Z4101⟩,⟨(R u85 Z1169 85),(R u57 Z2074 57),(R u57 Z3117 57),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,Z2169,(R Z3210 u128 128)⟩,⟨(R u65 Z434 65),(R u14 Z1506 14),(R u79 Z2412 79),Z3689⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z4028⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4151⟩⟩,⟨⟨Z88,Z1235,(R u100 Z2263 100),Z3318⟩,⟨(R u12 Z473 12),Z1533,Z2439,Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),(R u107 (R u100 Z1799 100) 107),(R u114 Z2797 114),Z4048⟩,⟨(R u21 Z1082 21),(R u101 Z1998 101),(R u121 Z2945 121),Z4167⟩⟩,⟨⟨(R u12 Z149 12),Z1322,(R u14 Z2333 14),Z3498⟩,⟨(R u12 Z567 12),(R u79 Z1582 79),(R Z2511 u50 50),Z3917⟩,⟨(R u27 Z941 27),(R (R u100 Z1870 100) u116 116),Z2840,Z4086⟩,⟨(R u21 Z1140 21),Z2046,(R u121 (R u107 Z3039 107) 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1438,Z2367,Z3612⟩,⟨(R (R u14 Z692 14) u142 142),Z1637,(R Z2641 u116 116),Z4008⟩,⟨Z1005,(R u101 Z1901 101),(R (R Z2881 u64 64) u184 184),Z4118⟩,⟨Z1182,(R u121 Z2100 121),(R u121 Z3138 121),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,Z2135,Z3178⟩,⟨Z373,(R u21 Z1455 21),(R Z2379 u78 78),Z3639⟩,⟨(R u79 Z751 79),(R Z1655 u128 128),Z2646,Z4013⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),(R (R Z2907 u116 116) u128 128),Z4123⟩⟩,⟨⟨(R u1 Z44 1),Z1219,(R u107 Z2219 107),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z455,Z1513,(R u79 Z2417 79),Z3752⟩,⟨(R u12 Z796 12),(R u114 (R u100 Z1750 100) 114),Z2768,Z4033⟩,⟨(R u85 Z1061 85),(R u37 Z1959 37),(R u121 Z2934 121),Z4156⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1251 27) 57),(R u37 Z2290 37),Z3327⟩,⟨Z479,(R Z1547 u78 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩,⟨Z894,(R u100 Z1845 100),Z2812,Z4070⟩,⟨(R u85 Z1104 85),Z2020,(R u121 (R u114 Z2977 114) 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1338,Z2343,Z3522⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),(R (R u114 Z2591 114) u116 116),Z3987⟩,⟨(R u27 Z953 27),(R u37 Z1880 37),Z2851,Z4094⟩,⟨(R Z1154 u151 151),Z2052,(R Z3102 u116 116),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1199,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z403,(R u85 Z1490 85),Z2385,Z3651⟩,⟨(R u79 Z774 79),Z1659,Z2665,Z4017⟩,⟨(R Z1039 u116 116),(R u37 Z1912 37),(R (R Z2911 u116 116) u128 128),Z4137⟩⟩,⟨⟨(R u65 Z64 65),Z1225,(R u107 Z2250 107),(R Z3258 u128 128)⟩,⟨(R u12 Z463 12),(R u14 Z1517 14),(R u79 Z2424 79),Z3773⟩,⟨(R u79 Z813 79),(R u114 Z1755 114),(R u114 Z2790 114),Z4039⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),(R u121 Z2938 121),Z4160⟩⟩,⟨⟨(R u65 Z118 65),Z1288,(R u101 Z2310 101),Z3380⟩,⟨(R (R Z507 u76 76) u78 78),Z1557,(R Z2482 u128 128),Z3905⟩,⟨(R u114 Z922 114),(R u100 Z1853 100),Z2823,Z4075⟩,⟨(R u85 Z1109 85),Z2031,(R u121 (R u114 Z2981 114) 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2347 14),Z3546⟩,⟨(R u79 Z657 79),Z1609,Z2606,Z3992⟩,⟨Z969,(R u101 Z1890 101),Z2858,Z4098⟩,⟨(R u85 Z1166 85),Z2057,(R u57 Z3106 57),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1203,Z2166,(R Z3207 u128 128)⟩,⟨(R u1 Z408 1),Z1501,(R (R Z2408 u15 15) u43 43),Z3666⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z4023⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R u57 Z2926 57),Z4148⟩⟩,⟨⟨(R u65 Z69 65),Z1229,(R u107 Z2255 107),(R Z3262 u128 128)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1522,(R u79 Z2428 79),Z3820⟩,⟨(R u21 (R u1 Z842 1) 21),(R u107 (R u100 Z1796 100) 107),Z2794,Z4045⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R u121 Z2942 121),Z4164⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3491⟩,⟨(R u107 (R u79 Z551 79) 107),(R u27 Z1566 27),(R Z2486 u128 128),Z3913⟩,⟨(R u114 Z929 114),(R (R u100 Z1867 100) u116 116),Z2837,Z4081⟩,⟨(R u21 Z1130 21),(R u100 Z2043 100),(R u121 (R u107 Z3028 107) 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1431,Z2358,Z3608⟩,⟨(R u14 Z683 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4004⟩,⟨Z989,(R u101 Z1895 101),Z2869,Z4102⟩,⟨(R u85 Z1170 85),(R Z2086 u43 43),(R u57 Z3118 57),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1215,(R u107 Z2200 107),Z3211⟩,⟨(R u65 Z437 65),Z1507,(R u107 Z2413 107),Z3690⟩,⟨(R u14 Z792 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z4029⟩,⟨(R u21 Z1052 21),(R u101 Z1939 101),(R u121 Z2930 121),Z4152⟩⟩,⟨⟨(R u1 Z90 1),(R u57 (R u27 Z1239 27) 57),(R u100 Z2266 100),Z3319⟩,⟨(R u12 Z474 12),Z1537,Z2444,Z3866⟩,⟨(R u85 (R u65 Z868 65) 85),(R u107 (R u100 Z1800 100) 107),(R u114 Z2798 114),Z4049⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R u121 Z2973 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1328,Z2335,Z3500⟩,⟨(R u12 Z570 12),Z1583,(R u121 (R u114 Z2516 114) 121),Z3981⟩,⟨Z943,(R u37 Z1873 37),Z2841,Z4089⟩,⟨(R u21 Z1141 21),(R u100 Z2048 100),Z3052,(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1443 u76 76) u91 91),Z2369,Z3613⟩,⟨(R (R u14 Z693 14) u142 142),Z1643,(R Z2642 u116 116),Z4009⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R (R Z2884 u64 64) u184 184),Z4119⟩,⟨Z1187,(R u121 (R u107 Z2102 107) 121),(R u121 Z3143 121),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
