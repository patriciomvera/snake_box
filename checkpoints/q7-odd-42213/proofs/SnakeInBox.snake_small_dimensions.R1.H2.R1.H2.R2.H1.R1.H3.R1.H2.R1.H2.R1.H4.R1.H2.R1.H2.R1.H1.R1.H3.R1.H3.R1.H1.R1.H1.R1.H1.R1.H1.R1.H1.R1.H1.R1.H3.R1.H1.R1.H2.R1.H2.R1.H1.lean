import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 110510650499205) (lf 1335363) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 5436465223) (lf 7449976881)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 134705007206549) (lf 16980599003)) (node (lf 33537051025429) (lf 16980091037) (lf 53332690034775) (lf 3244321))) (node (node (node (lf 4630585349) (lf 123154966773776) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 43985364631620) (lf 136904835916005)) (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 16040714383) (lf 2007267)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 1098981675319574676) (lf 122609976631447) (lf 9335178535360133824700)) (node (lf 34636831121431) (lf 1597507) (lf 123710025097375) (lf 3244331))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 745551) (lf 909419)) (node (node (lf 927828394321764486) (lf 138549740404776) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040468655) (lf 114912858284177) (lf 16712114389)) (node (node (lf 12282224791) (lf 126458199326806) (lf 12282224791) (lf 12282224791)) (lf 135252212498582) (lf 14967087323) (lf 17249050873)) (node (lf 53328528793617) (lf 55531042086981) (lf 123710025212113) (lf 3350935))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957384) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 5839151123) (lf 16577781943)) (node (node (lf 10067542152) (lf 15435915366) (lf 10067542152) (lf 10067542152)) (lf 68723570860061) (lf 139103322218709) (lf 3326221)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 59380406698052) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3342715) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 118210990497927) (lf 60480052314150)) (node (node (lf 11342585993) (lf 14227767331) (lf 11342585993) (lf 11342585993)) (lf 3020201997) (lf 7449731143) (lf 60480387940400)) (node (node (lf 10537312403) (lf 15435874371) (lf 10537312403) (lf 10537312403)) (lf 33538661834773) (lf 1098995421161226388) (lf 2072701)) (node (lf 270233571774644236) (lf 34638576148511) (lf 53332689936415) (lf 3195173))) (node (node (node (lf 9463472261) (lf 15771762704) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 128106595147973) (lf 136904835915945)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 5436465225) (lf 2023651)) (node (node (lf 30238650327059) (lf 136352864600136) (lf 30238650327059) (lf 30238650327059)) (lf 30239992635415) (lf 135804116066455) (lf 17248936159)) (node (lf 52231030431767) (lf 811075) (lf 14967070879) (lf 3277107))) (node (node (node (lf 2617434119) (lf 10469859356) (lf 2617434119) (lf 2617434119)) (lf 26391030841352) (lf 1679555) (lf 1958123)) (node (node (lf 26940249612297) (lf 109963242962996) (lf 26940249612297) (lf 26940249612297)) (lf 1071953480082833550) (lf 123709085556881) (lf 16980549813)) (node (node (lf 14429905047) (lf 138552827412566) (lf 14429905047) (lf 14429905047)) (lf 4094124083) (lf 16846151899) (lf 3187075)) (node (lf 1297089471455674384) (lf 97926681115943859833552900) (lf 140752589668560) (lf 3342661))) (node (node (node (lf 40134925950983) (lf 126454441230366) (lf 40134925950983) (lf 40134925950983)) (lf 876603) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14698602707) (lf 1153058410315284712)) (node (node (lf 10404369013426501148690) (lf 16643981419) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570745373) (lf 139103322218653) (lf 3277077)) (node (lf 55528894341157) (lf 47834058006599) (lf 125909316706469) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 92368640737296) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 7379454313395251101828) (lf 15033172003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234829) (lf 14966989007) (lf 1007699)) (node (node (lf 117110136283283) (lf 1925315) (lf 117110136283283) (lf 117110136283283)) (lf 32988906012692) (lf 52232641470535) (lf 8389607484)) (node (lf 121506572181645) (lf 1432179319744348190) (lf 12913148743045081579550) (lf 3326245))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (lf 127005875298439) (lf 1044949476249747652) (lf 128108474212521)) (node (node (lf 87420906365063) (lf 109962437656616) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 6510223437) (lf 2056403)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 30239925518358) (lf 1108003719927611542) (lf 140754267521246)) (node (lf 122606218043535) (lf 1859779) (lf 14966972575) (lf 3244349))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (lf 97318121824393) (lf 1794255) (lf 8389501029)) (node (node (lf 97316511015049) (lf 125356405981236) (lf 97316511015049) (lf 97316511015049)) (lf 3288719377) (lf 1008921229322190992) (lf 2040055)) (node (node (lf 118208171532423) (lf 15772418144) (lf 118208171532423) (lf 118208171532423)) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3260675)) (node (lf 417827) (lf 125908377215173) (lf 106993846205060452603936802) (lf 3260743))) (node (node (node (lf 9740061023700435124228) (lf 138549069316126) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532077) (lf 14832738501) (lf 7449927759)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 46734814781461) (lf 140754200477928)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 12685107357) (lf 139103053652125) (lf 3227927)) (node (lf 88255274414894044026257412) (lf 47833655336967) (lf 8707908163813707907236) (lf 3309923)))) (node (node (node (node (lf 873787397950718084) (lf 13087408144) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137479) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 112709673787525) (lf 15435874339) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 16040714439) (lf 679987)) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (lf 103915996881045) (lf 51682885648454) (lf 9445872513900345131228)) (node (lf 990895282651824268) (lf 2097340) (lf 123710025162959) (lf 3309863))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 1044949476249731208) (lf 1117020816129196200)) (node (node (lf 113811198713999) (lf 125355600674856) (lf 113811198713999) (lf 113811198713999)) (lf 7449600047) (lf 5436416017) (lf 1728691)) (node (node (lf 10671546515) (lf 136353669906516) (lf 10671546515) (lf 10671546515)) (lf 100617260679318) (lf 6376087635) (lf 2105597)) (node (lf 122056462254222) (lf 42336097181701) (lf 6510329936) (lf 3211583))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 128104984289445) (lf 1053962173398220994) (lf 8389500973)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 5839167571) (lf 2023655)) (node (node (lf 10134659209) (lf 15301697636) (lf 10134659209) (lf 10134659209)) (lf 1126003273486450842) (lf 139103053766869) (lf 3350935)) (node (lf 1466531) (lf 117111747289221) (lf 59930162520133) (lf 3195211))) (node (node (node (lf 11342520455) (lf 12080930868) (lf 11342520455) (lf 11342520455)) (lf 1925295) (lf 14832738445) (lf 16040911023)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 5704810516) (lf 8389615675)) (node (lf 981886983818403986) (lf 12685058205) (lf 9298167940976811278492) (lf 3277083)) (node (lf 125906229469349) (lf 56630687883271) (lf 1892455) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 6641602578041397330052) (lf 127007486189767) (lf 60480052543558)) (node (node (lf 11342520453) (lf 1597603) (lf 11342520453) (lf 11342520453)) (lf 4094042157) (lf 6376005711) (lf 7315529777)) (node (node (lf 46732801122309) (lf 15033983072) (lf 46732801122309) (lf 46732801122309)) (lf 6863008549520194945170) (lf 1098999269653364932) (lf 16980598971)) (node (lf 33537319477269) (lf 139100905971885) (lf 53332690034719) (lf 3293473))) (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 40136872591368) (lf 128108608659657)) (node (node (lf 112711552966797) (lf 16644333688) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 8781650092566125265038) (lf 2007251)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (lf 1098977826827436180) (lf 118211661586583) (lf 9445872510601273245884)) (node (lf 52229017165847) (lf 565315) (lf 15101321375) (lf 3260715))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 26391030841380) (lf 876635) (lf 876643)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 123709085573265) (lf 16712114357)) (node (node (lf 14429708439) (lf 14362173526) (lf 14429708439) (lf 14429708439)) (lf 1107986125593821334) (lf 14832853203) (lf 17249050849)) (node (lf 53328528777233) (lf 55531042021381) (lf 141302345474257) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915941000) (lf 5167947789) (lf 139104127590605)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 14430150867) (lf 16577650871)) (node (node (lf 1228936) (lf 15772467302) (lf 1228936) (lf 1228936)) (lf 33538661785629) (lf 123709890928797) (lf 3211535)) (node (lf 29139809902597) (lf 8412670170696942895236) (lf 59380406698020) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 85771570872336) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 127007083520135) (lf 495452590436827174)) (node (node (lf 13490069641) (lf 14228414548) (lf 13490069641) (lf 13490069641)) (lf 7315234853) (lf 7449862223) (lf 7382630448)) (node (node (lf 12147925139) (lf 15436636262) (lf 12147925139) (lf 12147925139)) (lf 29140480991253) (lf 9003002017000365523092) (lf 68727732019261)) (node (lf 103914386186389) (lf 34638307647519) (lf 52232909938719) (lf 3227941))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 17043571204103) (lf 100066832859176) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 6510223439) (lf 2023635)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 1108007568553951430) (lf 1153058960071049438)) (node (lf 52231030431759) (lf 1614019) (lf 14967038159) (lf 3309875))) (node (node (node (lf 4764917767) (lf 15771861020) (lf 4764917767) (lf 4764917767)) (lf 26391030824968) (lf 1794253) (lf 1925347)) (node (node (lf 2951695233922430500872) (lf 116560312827956) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1450033) (lf 123709085524113) (lf 16443547861)) (node (node (lf 118208171532435) (lf 125359358771296) (lf 118208171532435) (lf 118208171532435)) (lf 8254890043) (lf 14967070875) (lf 3195139)) (node (lf 1335331) (lf 117111747322053) (lf 140752589652176) (lf 3162439))) (node (node (node (lf 22541129293829) (lf 10604077086) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318609442) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 14430134419) (lf 1153058410315284712)) (node (node (lf 87421711769747) (lf 16644923512) (lf 87421711769747) (lf 87421711769747)) (lf 11658617006051033448476) (lf 139103053717709) (lf 3293461)) (node (lf 55528894275589) (lf 56630151028807) (lf 128108474179749) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 98965710602256) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 9887797121270329483268) (lf 15033720928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 16040730831) (lf 1007667)) (node (node (lf 10537312389) (lf 16643981379) (lf 10537312389) (lf 10537312389)) (lf 29140413874196) (lf 52232641470487) (lf 68727664902204)) (node (lf 846763051944411276) (lf 17248526513) (lf 123710025195735) (lf 3211559))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 936859236700815496) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 116559507521576) (lf 96216999387271) (lf 96216999387271)) (lf 3154436111) (lf 53331750395921) (lf 2056371)) (node (node (lf 47832446984199) (lf 126458065109076) (lf 47832446984199) (lf 47832446984199)) (lf 34088551759894) (lf 1108007568553853078) (lf 140753999085790)) (node (lf 87421510402190) (lf 1613893) (lf 8265145767599913156766) (lf 3277117))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 128104984289447) (lf 1925327) (lf 7315693645)) (node (node (lf 114908697059465) (lf 126455917625396) (lf 114908697059465) (lf 114908697059465)) (lf 26941055115281) (lf 1008921229322158224) (lf 16712130791)) (node (node (lf 118209782210711) (lf 136354475212896) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 123709890978005) (lf 3293443)) (node (lf 811043) (lf 117111478853765) (lf 15504023779) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 11274616867) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1925293) (lf 15906480325) (lf 7449927727)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 5704925252) (lf 140754200461544)) (node (lf 120407194820755) (lf 16980091067) (lf 9298167940976811344076) (lf 3277079)) (node (lf 95119098552453) (lf 56629748359175) (lf 9003056068993060733092) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 109960827043856) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 13893165199) (lf 67076786634802)) (node (node (lf 14295408773) (lf 116561655005256) (lf 14295408773) (lf 14295408773)) (lf 134702859460757) (lf 51682885648406) (lf 9445872513900345131196)) (node (lf 1302559) (lf 17181409456) (lf 15101321431) (lf 3326247))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 647245) (lf 1117020815994978472)) (node (node (lf 96217938911367) (lf 126455112319016) (lf 96217938911367) (lf 96217938911367)) (lf 4058562945784431820814) (lf 6510223377) (lf 9224480056518695862450)) (node (node (lf 12282159251) (lf 138552693194836) (lf 12282159251) (lf 12282159251)) (lf 135252212596902) (lf 8255168603) (lf 17249018081)) (node (lf 122056462221454) (lf 55531042054213) (lf 6510329888) (lf 3244351))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 128104447385737) (lf 1679437) (lf 68726792429645)) (node (node (lf 936845489248256140) (lf 138550545711156) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879702697) (lf 6107603027) (lf 2023639)) (node (node (lf 10067542152) (lf 15772450916) (lf 10067542152) (lf 10067542152)) (lf 1548349) (lf 121510733455517) (lf 3178761)) (node (lf 1859747) (lf 125907840311429) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 13490004103) (lf 12214255651) (lf 13490004103) (lf 13490004103)) (lf 1532067) (lf 15906480269) (lf 16040714415)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 121510330785941) (lf 8255135803)) (node (lf 981886983952621714) (lf 16980091061) (lf 9298154428528259072156) (lf 3326235)) (node (lf 125905424130181) (lf 98530627489893313900199942) (lf 61029808365639) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 113812943986823) (lf 60480052543526)) (node (node (lf 13490004101) (lf 13422362659) (lf 13490004101) (lf 13490004101)) (lf 7315267629) (lf 7449747535) (lf 7382859856)) (node (node (lf 10182836931262867980292) (lf 15301640259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482805) (lf 990909030104334484) (lf 2056411)) (node (lf 33537319477261) (lf 139100905906333) (lf 53332690001999) (lf 3326241))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 43985364631560) (lf 128108608659625)) (node (node (lf 774704907479523460) (lf 16912449571) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218125) (lf 1712209) (lf 2007219)) (node (node (lf 7822230220957683957892) (lf 13422649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1098981675319459988) (lf 135804653068487) (lf 17249034479)) (node (lf 52231030448159) (lf 581699) (lf 14967070935) (lf 3309867))) (node (node (node (lf 4764803079) (lf 125354795368476) (lf 4764803079) (lf 4764803079)) (lf 216195324652584968) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 927837191354310790) (lf 12080144436) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 123709085556937) (lf 16980549861)) (node (node (lf 12282159239) (lf 15772336214) (lf 12282159239) (lf 12282159239)) (lf 1531963) (lf 16846135515) (lf 17249018081)) (node (lf 1297054836638056464) (lf 97926090784102505085681668) (lf 123709958095056) (lf 3227973))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 385069) (lf 7315496973) (lf 139104127590573)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 11879653521) (lf 14698586323) (lf 2039929)) (node (node (lf 1212552) (lf 136354877866086) (lf 1212552) (lf 1212552)) (lf 68723570810925) (lf 139103322218701) (lf 3178773)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 55531914428452) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (lf 25841275035655) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 110512261177481) (lf 14362001443) (lf 110512261177481) (lf 110512261177481)) (lf 4094009357) (lf 6375989263) (lf 7248412720)) (node (node (lf 14295408787) (lf 1925187) (lf 14295408787) (lf 14295408787)) (lf 33538661720085) (lf 1098999269653250196) (lf 8389607532)) (node (lf 121506572230805) (lf 1432179320012849182) (lf 52232641437727) (lf 3260709))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 114912455614601) (lf 136904835899593)) (node (node (lf 25840603750407) (lf 11274838056) (lf 25840603750407) (lf 25840603750407)) (lf 4228259887) (lf 53331750395977) (lf 2023603)) (node (node (lf 30238650327047) (lf 117661971955796) (lf 30238650327047) (lf 30238650327047)) (lf 34088551858214) (lf 999917328870719638) (lf 140754267586798)) (node (lf 2287540397372235497486) (lf 1630403) (lf 122609976598687) (lf 3178813))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 97318121824421) (lf 1925325) (lf 2056427)) (node (node (lf 2951695242168969052172) (lf 117659824472116) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 26941189333009) (lf 1008921229322191048) (lf 16443547829)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 14698569883) (lf 3227907)) (node (lf 303139) (lf 125907840344261) (lf 1859683) (lf 3211591))) (node (node (node (lf 40134925950981) (lf 15771877406) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 12214689846) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 14698569875) (lf 140754200477940)) (node (node (lf 102815008792731) (lf 16912449643) (lf 102815008792731) (lf 102815008792731)) (lf 11658900734477227884572) (lf 121510330736797) (lf 3326229)) (node (lf 88253503491431971867082756) (lf 43435608825863) (lf 9003074085041039229124) (lf 3195235)))) (node (node (node (node (lf 1335443) (lf 100065222246416) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 86321394720901) (lf 15301640227) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 14027448463) (lf 811091)) (node (node (lf 12147990677) (lf 16644595832) (lf 12147990677) (lf 12147990677)) (lf 32988905898004) (lf 47834326425623) (lf 8389492796)) (node (lf 990878240020267148) (lf 1540272) (lf 15101321435) (lf 3227943))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 1044945627757707400) (lf 1117020816129425576)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 6510223433) (lf 1859795)) (node (node (lf 10256632915856606773254) (lf 14227955796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 279253416822489110) (lf 9076798001593970114710) (lf 137455464202462)) (node (lf 999886538786652302) (lf 46734412161093) (lf 1843297) (lf 3309885))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 128104447402121) (lf 1794243) (lf 7315693613)) (node (node (lf 792713258540826760) (lf 12080472116) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288703017) (lf 1008921229187940496) (lf 16712130775)) (node (node (lf 118209782145159) (lf 138553498501216) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 139103322218715) (lf 3318163)) (node (lf 1351843) (lf 125907571875973) (lf 8634112179769926238370) (lf 3342663))) (node (node (node (lf 9731907719) (lf 11275624488) (lf 9731907719) (lf 9731907719)) (lf 1433763) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 92484965266054652776169490) (lf 5704925204) (lf 2056315)) (node (lf 981871590655615122) (lf 139100906021021) (lf 8265136760400524181660) (lf 3293463)) (node (lf 125905692598437) (lf 56630687948871) (lf 9003074083391570215076) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 116557896908816) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 44535120453641) (lf 9076870068535266164902)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 16040845519) (lf 2023669)) (node (node (lf 14295670933) (lf 117661166649416) (lf 14295670933) (lf 14295670933)) (lf 846776247694688404) (lf 47834259308566) (lf 9445872513900345000124)) (node (lf 34636831121435) (lf 2097328) (lf 123710025162911) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 745549) (lf 1925227)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 101553310987325458780586000) (lf 16980582645)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (lf 135252212596886) (lf 6376087579) (lf 2105593)) (node (lf 999886538786652302) (lf 46734143692805) (lf 53332622835744) (lf 3277119))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 5436448837) (lf 68726792429613)) (node (node (lf 936845489248256136) (lf 12214362166) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318524493969) (lf 5704933395) (lf 2023607)) (node (node (lf 10067542152) (lf 136354743648356) (lf 10067542152) (lf 10067542152)) (lf 33539064504349) (lf 139103053766813) (lf 3211529)) (node (lf 1351717) (lf 125908377182341) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 12215148598) (lf 110512261111943) (lf 110512261111943)) (lf 1925307) (lf 8707854109071898083468) (lf 1076488969238724782)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 117112149942421) (lf 13946297033705294348346)) (node (lf 1286173) (lf 12684992669) (lf 9298167940976408625308) (lf 3178785)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 61029808365607) (lf 3309935))))) (node (node (node (node (node (lf 1106053) (lf 3309947) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 127008023060679) (lf 56631426072614)) (node (node (lf 110512261111941) (lf 13423108168) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 6375989319) (lf 7382859824)) (node (node (lf 10182981046450943836164) (lf 15302418532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538661834789) (lf 1098999269653364884) (lf 2056379)) (node (lf 33537050976269) (lf 9298010295745849426076) (lf 53332690001951) (lf 3178789))) (node (node (node (lf 4630814725) (lf 9664552976) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 43985364615176) (lf 136904835915977)) (node (node (lf 918828891648401540) (lf 16912769148) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 53331750412361) (lf 2056439)) (node (node (lf 1237015) (lf 15772221512) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 122609976533143) (lf 17249001711)) (node (lf 52228882882575) (lf 680003) (lf 122610245099679) (lf 3326251))) (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 22542538801160) (lf 1695949) (lf 1941739)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 114912724066449) (lf 16980549845)) (node (node (lf 14429642887) (lf 136353804124246) (lf 14429642887) (lf 14429642887)) (lf 4228358203) (lf 14832853147) (lf 3162371)) (node (lf 1297089471455674396) (lf 97926681079912863791333380) (lf 140752589668572) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 125354929586206) (lf 40133315338247) (lf 40133315338247)) (lf 483375) (lf 486432745389064204) (lf 130307497500845)) (node (node (lf 3025491222364862709779) (lf 123157516910646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 797232803100295312) (lf 14295916691) (lf 141303956300009)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 123709890863261) (lf 3227925)) (node (lf 55528088969221) (lf 1630279) (lf 59380406452260) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 127008023044231) (lf 131407277777063)) (node (node (lf 13490266249) (lf 14362632278) (lf 13490266249) (lf 13490266249)) (lf 7315365933) (lf 14027448519) (lf 1007715)) (node (node (lf 117108525670547) (lf 1597547) (lf 117108525670547) (lf 117108525670547)) (lf 32988906012708) (lf 1761367) (lf 68727664902204)) (node (lf 121506572230797) (lf 1432179320012783646) (lf 12913153249393756454942) (lf 3309861))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 128106595147913) (lf 136904835899561)) (node (node (lf 9961593105864873598982) (lf 13087604776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449485359) (lf 5436448841) (lf 2056419)) (node (node (lf 47830836371463) (lf 123159530176596) (lf 47830836371463) (lf 47830836371463)) (lf 34088551858198) (lf 1108007568553951382) (lf 140754267586782)) (node (lf 122606218076311) (lf 1728707) (lf 14967038111) (lf 3195197))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 92919941079177) (lf 1695939) (lf 1941613)) (node (node (lf 97316511015053) (lf 123157382692916) (lf 97316511015053) (lf 97316511015053)) (lf 3288719401) (lf 941365585509941392) (lf 16443416757)) (node (node (lf 100615985488007) (lf 15033262176) (lf 100615985488007) (lf 100615985488007)) (lf 8254906427) (lf 16846119067) (lf 3252619)) (node (lf 319523) (lf 112713432342661) (lf 6913040483) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 136350046027806) (lf 40134926016521) (lf 40134926016521)) (lf 1417379) (lf 14027432077) (lf 1957999)) (node (node (lf 10403111059) (lf 15772074038) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 1744981) (lf 136905708437736)) (node (node (lf 120407194837147) (lf 16913358972) (lf 120407194837147) (lf 120407194837147)) (lf 12685107381) (lf 139103053717661) (lf 3211543)) (node (lf 88255274378863047984037892) (lf 56630687899719) (lf 9003074085041039229092) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 95117487743109) (lf 15302156388) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 14966972615) (lf 811059)) (node (node (lf 14295474325) (lf 16912449603) (lf 14295474325) (lf 14295474325)) (lf 99517816152213) (lf 52232641372183) (lf 139104127525053)) (node (lf 990895282651873428) (lf 17181409456) (lf 123710025195679) (lf 3260711))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (lf 8486322024707295297670) (lf 1044949476249747592) (lf 1049465172316979368)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 4228243471) (lf 53331750363153) (lf 1859763)) (node (node (lf 10256777031044682629126) (lf 15772319828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 100617327796375) (lf 1794139) (lf 17249050849)) (node (lf 122056462254230) (lf 55530505183301) (lf 53332689952801) (lf 3326269))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (lf 97318121808009) (lf 1925339) (lf 8389501005)) (node (node (lf 936828446616682632) (lf 15772057652) (lf 936828446616682632) (lf 936828446616682632)) (lf 3288702993) (lf 1728595) (lf 16712130743)) (node (node (lf 7896026205551422750854) (lf 126459138850916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845856923) (lf 123709890977949) (lf 3326211)) (node (lf 1368227) (lf 125908377247941) (lf 1876069) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 12080021539) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 15906611405) (lf 16040911055)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 46734747664404) (lf 8389615707)) (node (lf 981886983952629915) (lf 12685058221) (lf 9298167940976811344028) (lf 3326231)) (node (lf 99517145063557) (lf 56630151012359) (lf 9003074085041038983332) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 117657408552976) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 44535120437257) (lf 9076870067985174806694)) (node (node (lf 95118293049477) (lf 1335403) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 14966972559) (lf 2056437)) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (lf 1098981675319574692) (lf 51682885550102) (lf 9445872513899808129212)) (node (lf 52229017165851) (lf 17181409456) (lf 15101321423) (lf 3195179))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 876621) (lf 893035)) (node (node (lf 113811198828687) (lf 15771959336) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 123709085573321) (lf 16712114405)) (node (node (lf 10671546503) (lf 125358687682646) (lf 10671546503) (lf 10671546503)) (lf 1107986125593821334) (lf 549490837693284378) (lf 2105569)) (node (lf 53328528793629) (lf 55530236715013) (lf 6510215200) (lf 3326271))) (node (node (node (lf 13355901063) (lf 109961766567966) (lf 13355901063) (lf 13355901063)) (lf 1044928033423917192) (lf 7315529805) (lf 68726792233005)) (node (node (lf 936845489248239752) (lf 13087719478) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879702673) (lf 6107619411) (lf 16577781975)) (node (node (lf 1228948) (lf 138553766936676) (lf 1228948) (lf 1228948)) (lf 68723570860085) (lf 123709890928845) (lf 3178765)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 59930162274341) (lf 3342667))) (node (node (node (lf 9731907717) (lf 1597475) (lf 9731907717) (lf 9731907717)) (lf 1053944579064430754) (lf 1695823) (lf 7449976913)) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 121510330671253) (lf 2072827)) (node (lf 18143888236565) (lf 16980091053) (lf 1826911) (lf 3211553)) (node (lf 125905692565637) (lf 98531217821735768159698950) (lf 56631493189671) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146237ec6450df9 0x161428c497387de 0x1ab41a0497587ea 0x1a9419243398672) (w 0xbdc19e431d863a 0xd0626c851a864b 0x25de14d829d0325 0x25e6386869109e5)) (q (w 0x29a4bdc73f0b95 0x1a7c38f497d88ea 0xde4190471f8e46 0x1b6c2d5852a8e47) (w 0x181c34b833092ff 0x260e1f7851e9303 0x17c62f886a10bed 0x1caa2fbc2c70185))) (q (q (w 0x5ea4c2c6ab0d62 0x261e0ca819906a6 0x14124c4c6990a35 0x141a282c50d0d46) (w 0x1b1c38c850d8d62 0x2636175832e9317 0x1bfc38c498f8262 0x136427a49918d8e)) (q (w 0x265636d852e9327 0x4fc00c49978286 0x4c428e49998272 0x14ca4cec4d91337) (w 0x1004296c52d0d56 0x1a7419045338b32 0x26861e98508933f 0x1fec3cb49a38246)))) (q (q (q (w 0x26962e786028f2f 0x269e37f87390e39 0x1bc24d4c11d0a0d 0x1f62378c6f30d3a) (w 0x1bfc38e46f3900a 0xdec36489a69357 0x26be39f85c6935b 0x16bc4ca49b18b46)) (q (w 0x233442b88cb09c6 0x1cf439c89709367 0x18ce31986f0936b 0x17924dbc8f111c2) (w 0x26dc45549b98d2a 0x26ee36e833c936f 0x186a4dec6310bd9 0x101c29849bf880e))) (q (q (w 0x270e2ce852e9383 0x1c6a4e2c3cb0a05 0x1b3c4d449c78dfe 0x2726204852c9353) (w 0x4d24d5c7371355 0x47441f49cb8ede 0xb8413f49cd906a 0xadc159832c939f)) (q (w 0x27461e58504856f 0x22a24e9c2eb0625 0x23224eac8b3023a 0x1dd24ebc91b023a) (w 0x4740b047558eaa 0x1af436389388eeb 0x1e943f387dc93b3 0x1bb24edc26b088a))))) (q (q (q (q (w 0x1b5c37649dd8daa 0x24a436188c893bf 0x278e204801893c3 0x1e9a4f2c37b0e39) (w 0x141a3d3c26b0eb2 0x89c19c49e789c6 0x27ae084815a93d3 0xcf24f6c37b072d)) (q (w 0x1c0c13f49ef85fe 0x265e2d7899693e3 0x232a3b8c8010ee1 0x27364e68115022e) (w 0x10da4f9c2f70641 0x1dda4fac43508d2 0x245400c47778eb2 0x1a8c38e49159146))) (q (q (w 0x27e6204853093ef 0x97a4f1c3ad13c5 0x1c7a4fdc1d503ae 0x136427b49fd8c9e) (w 0x1aac35c833e93ff 0x280e34c84f69403 0x1bb23d2c7a504d5 0x168c2e44a058da2)) (q (w 0x18ac1158260940f 0x13b40b885509413 0x283608a81649417 0x2176429885d0031) (w 0x283e0a18147027a 0x223c47f899910c5 0x26644304a0f941e 0xcfa4ccc8fb1116)))) (q (q (q (w 0x76443e8a118dc6 0xe041cf4a1383ae 0x285e2a286ba942b 0x5724e8c56d13a1) (w 0x1940b24a198116 0x287604581629437 0x24c250fc3dd0a11 0x3d40b04a218ca2)) (q (w 0x592512c1271447 0xf442f94a278226 0x28ae34c83109453 0x1d32516c6ff0e55) (w 0x143d08a2f9002 0x17cc14f866c9463 0x28bc3ed4a338bda 0x1cd2517c445000a))) (q (q (w 0xf745194a358d66 0x28e6175830e946f 0x178a51dc8010fb5 0x198c2f64a3d8d1e) (w 0x29061ad8320947f 0x9fa521c2eb0659 0x17921bac375070a 0x1d643ab438583ca)) (q (w 0x1d6617d80f28eaf 0x291627986950bc1 0x90a523c2fd0d75 0xbf413f4a4983ca) (w 0x293608084f49497 0x23a2527c1dd0625 0x136428c4a518ca2 0x295625a85be94a7)))))) (q (q (q (q (q (w 0x16f252bc70704fd 0xeec2794a598976 0x1d3c3a6800494b7 0xc4c34c84f48e9b) (w 0x29760b681b68e9f 0x234252fc6511241 0x1c32530c8c90776 0x292c19e4a6388c2)) (q (w 0xc7a532c1d7045a 0x89413f4a6785ee 0x29ae32888d094d3 0x1092536c6511171) (w 0xb941ca4a6f896a 0x28c6518826a94e3 0x9aa539c4b50841 0x1a5c19647a18f42))) (q (q (w 0x13d4348870c94eb 0x29e634785e094ef 0x9fa3edc7db0889 0x1a443884a7b86de) (w 0x108253fc4f314fb 0x5bc2a84a818776 0xc82541c7050b52 0x3c41814a858536)) (q (w 0x12d425d881a81e3 0x1d243a38004950f 0x1d260b581b68e8f 0xb2c544c35b0729) (w 0x295e3268a569517 0x1cb2546c5a90e69 0xbac1984a8f8dfe 0x147434c83309523)))) (q (q (q (w 0x2a561ee85f29527 0x1c4254bc16b032d 0x141254cc3110d26 0xbfc35d4a9b87ba) (w 0x2742664a9d89ce 0x35a54fc0d501ba 0x49c0ad4aa180fe 0x2a962b785069547)) (q (w 0x2932553c16b0365 0x3d40af4aa989b2 0x2ab609381629557 0xc42557c6510e29) (w 0x13d2558c3670202 0x6fc2dd4ab381ea 0x2ade328870c956b 0x1aea55cc4e30a5d))) (q (q (w 0x1c3a1abc35706aa 0x56a55dc65906ca 0x2afe0938abd80ca 0x164422286f30fc5) (w 0x1bce04a8aa08b23 0x30a560c7070e69 0x23c0b24ac38586 0x29ee1bb8a7a958b)) (q (w 0x2b1e2f984730bdd 0x178a564c4e30a11 0x2b361898acb8d2e 0x180a567c2c30189) (w 0x2b4e28e8ad18d2a 0xe741cc82df14f5 0x2b5e355850295ab 0xc7a56cc37b0731))))) (q (q (q (q (w 0xa6438d86b30526 0x2b7636086ec95b7 0xb9a56fc67904fd 0xe641608ae1852a) (w 0x164c2954ae3873a 0x13ac2984ae589d2 0x1cba573c6e3029a 0x2bae3718ae98b36)) (q (w 0x2bb61bd896f14f5 0x2bbe1b8837d04fd 0xcfa578c5a30e5d 0xc72579c05f00c2) (w 0x1a543034af583ba 0x2be62e9861695ef 0x58a57dc6270ddd 0x52419e4afd80a6))) (q (q (w 0x594016832295ff 0x13142e54b018232 0x284a582c5651607 0x51411a4a138292) (w 0xcec19e81d7057a 0x2c260428a26960f 0x1c3a585c2c10e59 0xf9c30f4b0d8ca2)) (q (w 0xcea588c66f161f 0x179a589c72d0c1e 0xac0af4b158ca2 0x1afc3774b1782c6) (w 0x188636986210ddf 0xe7258cc4b9084d 0xa641cf4b1b857a 0x2c7e57b851c963b)))) (q (q (q (w 0x10ca590c16d06b1 0x1b7419d4b238766 0xac016831c964b 0x2bae39f8aea964f) (w 0xc9257ec05d15f9 0x15430d4b298dba 0x2cb608e85089657 0xc7a597c61f0c71)) (q (w 0xc8a598c6a10d6e 0x187a599c6a10d6e 0x138c5964b358dbe 0x2c2c1ce4b378d9e) (w 0x2ce623685ca9617 0x185a3abc7570009 0x109a59dc5d30db2 0xd6c1cc4b3d80de))) (q (q (w 0x2d0658d833a967f 0x2d0e34f869d0e59 0x20725a2c231067d 0xfbc28e4b4785b2) (w 0x2d2e1f786089693 0x2d3636682010645 0xcea5a7c66f0e59 0x173c3024b51858a)) (q (w 0x2a16542832296a7 0x55a5aac59b1329 0x2bd25abc009000e 0x19bc39a4af586b6) (w 0xce416181ba96b3 0x2d762e7860696b7 0x2dc2514b5f87de 0x2d8652b872c8947))))))) (q (q (q (q (q (q (w 0xc8c28483d10409 0x2d9616c882c96c7 0x206a5b3c2cb0729 0xb644114b6985b2) (w 0x284e1938a1296d7 0x141a5b6c7451409 0xb0452b4b6f8ac2 0xdfc1b9827e96e3)) (q (w 0x2dd655584f496e7 0xe1a5bbc4a50d19 0x2a3a5bcc26d04ee 0x1cb25bdcb730582) (w 0x2d041608b7d8d66 0x2b841ce4b7f873a 0x1422570cb7f0732 0x2e060b28b7f805e))) (q (q (w 0x1f125c1c14102bd 0xf1c51dc4451476 0x2e1e3288657170b 0x2e2617b81411375) (w 0x2e2e38c86af0be9 0x1cca5c6ca570e5d 0x257a398c7310d4e 0x55a399c92b0776)) (q (w 0x8125c7c2f705f6 0x17da5c8c033053a 0xd44be45f78942 0x2b3e02c8ace92fb) (w 0x2e42561c0591585 0x7641814b9183aa 0x10561d684148607 0x104a33ec6490cf9)))) (q (q (q (w 0xec42ea4413875a 0x10461d684108bab 0xf7a1f2c3ab07c9 0xeac1f043df8756) (w 0xf8e1d583e287c3 0x8da119c1d70465 0x75c11a423783ae 0x19ae323866a846b)) (q (w 0x19a2336c6470cd9 0x75410246698c8e 0x80e0ea8202840b 0x3c2103c1d5040d) (w 0x45439140f186aa 0x198631f866086ab 0x86a391c6ad133d 0x73c10f421b839e))) (q (q (w 0x8760e7821c843f 0xf2217ac1d105e9 0xe8c1e343c98746 0xfee1d283fa878f) (w 0xff21ffc3a507fd 0x7340f643fd874a 0xf161d183c483db 0x174233ac6410ce9)) (q (w 0x7340f745d18c86 0x7c60e681f083df 0x28220a7c14f13d1 0x1b2c514499f80fa) (w 0x28a63658a949413 0x2cb254ac6d315f5 0x1b145c54afb8d9e 0xe0e1c18ada965b))))) (q (q (q (q (w 0x28da532c6e114c9 0xe4c5bd4a378d96 0x2c4e36e8b1295b7 0x125bdc63f170d) (w 0x1d2c00247538ea6 0x163a880048e97 0x9aa3a8c79d04d5 0x1e8c135479d8f3e)) (q (w 0x1e7e3d482f484d7 0x111217ac7ab05e9 0x1f6422247a38fae 0x1eae3ee84448f53) (w 0x1742222c7df0889 0x1fcc2e847d78fde 0x1f763f685d08fb3 0x17423efc7f10ba1))) (q (q (w 0x202437e45d18fd6 0x1bf640386fc8fd7 0x1d423e5c8030f95 0x200c3d147519006) (w 0x174640185d08f47 0x1eba3c4c8050f11 0x20143a547af900a 0x1e76402879c8e97)) (q (w 0x1f723d4c8050f51 0x20043b347dd900a 0x1e2e400878a8ecf 0x1f123cac8010f29) (w 0x20043e747c59002 0x1f5e40087d68f9f 0x1f423c6c7fb0f19 0x1fec00247d18ff6)))) (q (q (q (w 0x9ae3fd826a800b 0x1e0a3b5c7e70ed5 0x1f9c3e347838fce 0x1f4e3f387d28f8f) (w 0x1eaa3a9c7e70ea5 0x1f043df47ab8fce 0x1e463e087908f7f 0x1e6a3bdc7c10ef5)) (q (w 0x1f043b6479b8f82 0x1ede3e087b68edb 0x1e123b0c7c10ec1 0x244400c47858f82) (w 0x113e22780188f83 0x621d7c3af0031 0x21fc00c43ab8756 0x1fb648780188fcf))) (q (q (w 0x621d0c3a10031 0xec400c43ad875a 0x112622480188763 0x6222ac4550031) (w 0x241c00c47ef915e 0x1fce47b80188fe3 0x623fdc8fb0031 0x23fc00c48019232)) (q (w 0x201646f80189007 0x62403c90b0031 0x231c00c48099206 0x206640c801890ff) (w 0x116200cc83b0031 0x220c22c4017802e 0x3600684589077 0x20ea009c01308b1)))))) (q (q (q (q (q (w 0x22843e044599142 0x17560ed85d48f83 0x1f9a078c1d901e1 0x227c3f647e78396) (w 0xe8644083a08fdb 0x1f621d8c1db0761 0x74c3ef47d983a6 0x17460e985d08fbf)) (q (w 0x1f5a3eec1d30fb9 0x21d43f747d783a6 0x1fc644b87f08fdf 0x1fea3f9c8870fe5) (w 0x229c40047fb9116 0x200e44788029003 0x201a402c87d1009 0x224c40448079136))) (q (q (w 0x20ee43c887e9013 0x62407c80f1031 0x1b241c140199062 0x206653283388707) (w 0x2b6243fc3a316f5 0x1b8c57f48838e72 0x231e0f28acc915f 0x1c5446fc64f0be9)) (q (w 0x1b2c28486b511ef 0x179e0f285e691f7 0x23fe17782ed1461 0x240e18a831103c6) (w 0xc8c542802d0409 0x4c00b8914920f 0x10e2485c96b001a 0x4ec1d5490f87aa)))) (q (q (q (w 0x4ec48a4911828a 0x1b8430d4919828a 0x4a566c22914cb 0x1c7257fc5950b3e) (w 0x2e1e3358b7b8546 0x141c28284730d62 0x262e2b0898b0d8e 0x2e2e12f8293040d)) (q (w 0x267e115862b133e 0xc8a5c9c2eb0621 0x1fba5cac1f905f6 0x234a5cbc10d0236) (w 0x1d325ccc8c907de 0x146c28f84e107e2 0x16342c587aa9737 0x2e1e5c38718973b))) (q (q (w 0x26a45cfc4e70755 0x11cc5c34ba18a0a 0x264437f8ba38a06 0x1fba5d2c5610d8e) (w 0x20ea5d3c1450276 0x1a325d4c1450276 0xa545b84bab8972 0x1cbc5d6c73116e3)) (q (w 0x1b6c2d7839d0732 0x2ec60f2830e975f 0x142a56dcadb0739 0x2b6c1cc4bb38766) (w 0x2c343498bb095b7 0x14c25dbc35b176b 0x129406f4bb9824e 0x2ef601b831e9777))))) (q (q (q (q (w 0x1c325dfc7c30789 0x28ba5e0c5e30d1e 0x109a517c4dd09b6 0x7742f24bc3896a) (w 0x3d434a831d178b 0x19aa5e3c4f909e6 0x1c7418f8477053e 0x2f2635386ad0e36)) (q (w 0x27c25e5c57f0a69 0x27c638f871d0532 0x28c25e6c6d515b9 0x1cba5e7c20f042a) (w 0x8241214bd18dfe 0x9fa5eac1dd17a7 0x11125ebc2e305be 0x1a125ecc4ab0962))) (q (q (w 0x84c5a94bdb8ca6 0x2f7e2c185ba97bb 0x2f86337857f0e55 0x2f8e31f86410d0d) (w 0x2f960e781cd0485 0x228c4b58bd71055 0x23bc43e8bd697cf 0x1fd43304be9902a)) (q (w 0xbcc19746618f56 0x2fae07a84f68feb 0x2f425f6c21f0485 0x99c1c84bef8db6) (w 0x11dc3354267871a 0xe4634c832e871b 0x2fba5f8c0b10375 0x2a25f9c7390b5e)))) (q (q (q (w 0x84c3034bf588ea 0x2fe6202843297ef 0x25fa5fdc4770e39 0x15644854bfd8802) (w 0x1bfc4e3871d08ee 0x30062b589c497ff 0x2f42601c2110661 0x12c42df4c058e72)) (q (w 0x18fc3208684980f 0x74c2f188949813 0x13c434d4c0b839a 0x3036245868489e3) (w 0x245c607c6510bc1 0x30461d183a9120a 0x18fc322870f12d9 0x30563d6836a9827))) (q (q (w 0x2f0260bc34b0ea2 0x1bdc5ec4c198ca2 0x30763d18c149837 0xd1c1c7826b0f79) (w 0x1c343228c16983f 0xd41f04c178e2a 0x19143864c2188ea 0x30961c583329847)) (q (w 0xd84613c6f90e21 0x30ae36d87349853 0x13ca4d1c6cf1345 0x271a616c3a70746) (w 0x101c2954c2f8e72 0x1d5c3e44c318dbe 0xf161d18025078a 0xcca619c6430bc5)))))))) (q (q (q (q (q (q (q (w 0xcb261ac2ad0556 0x18fc6114c37855a 0x73c0e682469847 0x30ee14187149873) (w 0x30f632d83c11489 0x117461fca790e19 0x12c3034c418cb6 0xabc1558b529887)) (q (w 0x311e2e785e2988b 0x31261bd8379109d 0x312e364837b13e5 0x21c2621c0491885) (w 0xd3c1c74c4d8b5e 0x31462e785e0989f 0x299a629c37b138d 0x24ea62ac6c906f6))) (q (q (w 0x101c30a4c578d9e 0x316e2d7885898b3 0x1c3a619c63f1865 0x1c3a62ec65d0506) (w 0x129c2124a7994f2 0x318601d83aa98bf 0x317632e8a3d18b9 0x1fc2631c023048d)) (q (w 0x319600680170026 0x315a61dc2851875 0x1b8c1924c578d92 0xdec4538aec98cf) (w 0x31a607a819695db 0x622630c1d518c1 0x11c42bc4c6b82d2 0x5c1d64c6d8a12)))) (q (q (q (w 0x117422f897898df 0x31ce3e787da98e3 0x200a63ac6f70e21 0x251400b800d0026) (w 0x31e6357873498ef 0xbec0888a8516c5 0x14c25b1c9a30d9e 0x31ee371840902aa)) (q (w 0x30c263ec4db09e5 0x11c41f04c3189c6 0x44463fc5070a12 0x55411a4c818012) (w 0x321627585349907 0x2182643c3b30845 0xf9c5dc4c898b5e 0x32362d7885e9917))) (q (q (w 0x1a1a647c1531375 0x19443464c918cea 0x325624c87349927 0x16fa64bc48f0999) (w 0x75418f44b38966 0x1acc1914c9983b2 0x49c1f385349937 0x2f1c1ad8a7e993b)) (q (w 0x32863288a44993f 0x328e41883791931 0x31be200840918dd 0xeb2652cbd90b7d) (w 0x138c4d14ca78222 0x32ae37b870c9953 0x10d2656c4070a59 0x8ca657c9f507ca))))) (q (q (q (q (w 0x32c630d8615058a 0x14222eac64b0ba9 0xd6c38a4cb38222 0x2ef65de8320996b) (w 0xf3c65bc4c70865 0x13ac1d740818102 0x32ee04e81989973 0x178265ec0b501b5)) (q (w 0x23e265fc3b70cb6 0x8641984cc1985a 0x121424086029987 0xe8c21088f4998b) (w 0x16242de4cc7874a 0x332e2d2852a9993 0x1a3c39a866f0c09 0x104a666c7110dea))) (q (q (w 0x18363068ccf8932 0x17c24b85270821 0x334e077817a99a3 0x15da66ac4b50b71) (w 0xc822bbc57d0896 0xf44102457d823a 0x37401480a899af 0x2a406f402981b6)) (q (w 0x4541904cd98116 0x337625f85c899b7 0x2a266fc08b02c9 0xa5c01884790322) (w 0x10520c8c0d701ba 0x1ec3f74ce1892e 0x339608c816499c7 0x1d0c56c4ce7810a)))) (q (q (q (w 0x33ae2bf851899d3 0x58c092800f0121 0x2b6a676cb1702be 0x1b845a24adb8dba) (w 0x33be0a4815e968b 0x104a678c3791065 0x50c4e14cf380aa 0x33d632785f09387)) (q (w 0x2812595c0531655 0x1b063608a058e7a 0xcfc67bc05302c1 0x33ee3a086ec99f3) (w 0x2b6a67ec1490a5d 0x1ce45474adb8e72 0x340625a85bc99ff 0x8d2681c07f02c9))) (q (q (w 0xcec5898145058a 0x1a7c35286f1067a 0x1b5c502873d1686 0x33ee35e8cfa9a0b) (w 0x341e0a48a010a61 0x1a32684c6bd1409 0x2c2c5774d0b8976 0x34362bf85b89617)) (q (w 0x1bba687c07b075d 0x125c2094d118c5a 0x4fc0b14d138a5e 0x180a68bc0751a2b) (w 0x58a68cc67107d6 0x161c1a04d1b828e 0x347e09883409a3b 0x812690c10b02bd)))))) (q (q (q (q (q (w 0x5822f5c03b0bd6 0x1440b24d23828e 0x50c0af4d2582be 0x335e1e98cd69a4f) (w 0x34a63a387c3078d 0x16fa542ca850409 0x8d2695c1c30976 0x6ea696c2c30dc2)) (q (w 0x70c6804d2f8186 0x34ce2c385b89a63 0x25ca69ac6cf0641 0x19bc5604d3795ee) (w 0x34ee2e985ee9a73 0x44c69ec07f02b5 0x350627185309a7f 0x350e09181110fdd))) (q (q (w 0x2c926a2c49d0cf9 0x2df6116867916fa 0xe726a3c05d0469 0x269a6a4c37117ae) (w 0x1a1a6a5c3810ade 0x173c6074d4d8596 0x354627185029a9f 0x2bba6a4cd490731)) (q (w 0xe741cc87310582 0x35565eb83949aa7 0x140a6abc73d0e5d 0xb043984d5987a2) (w 0x35761dd84f89ab7 0x141a6afc53909e9 0x289a6b0c5030072 0xbec6304d638106)))) (q (q (q (w 0xe826b2c31d0642 0xe945394d6781d6 0xb1c0dd4d698746 0x46c6b34d6b8e62) (w 0x35b647c85071acf 0xe9c1c08839149a 0x35c60e08a589adf 0x151c2a68d6f134d)) (q (w 0x8043354d6f922e 0xc7417d829f0742 0x4641d04d738642 0xdec3908d730216) (w 0x153c2258d6f118a 0x13da6b7c9170a8e 0x1c7a6b9c3a3074e 0xe8404f87390cd6))) (q (q (w 0x20e40b883810332 0x23146b980f50202 0x1b1c36286c911f2 0x151c22589171ade) (w 0x30463848c10813f 0x35be61688f90d96 0x27c6b78c2d1ad9 0x2ad204fc54d0a8e)) (q (w 0x3bc0af4d6d8b0e 0x151c2a585c69adf 0xea41d185e09ae7 0x266a6bbc6511aeb) (w 0x205a4cdc3a7074a 0x100c30a4d798116 0xc726bdc6d90cee 0x138c4cb4d7d83f2))))) (q (q (q (q (w 0x166425f85c49aff 0x360e36f8c589b03 0xe8c1d280650845 0x361e12686169b0b) (w 0x17226c4c59f0e61 0x341d04d8b8b36 0x266c42d4d8d802e 0x1b345ca4d8f91fa)) (q (w 0xd4c1bc81789b23 0x8042f289049b27 0xe846c9831d03ba 0x35bc6b383a90746) (w 0x361447a4d959ace 0xe94093851c9b2f 0x359c0af8d99874e 0x12dc2134d9b9982))) (q (q (w 0x23d40ba85631202 0x1fc0428143102e 0x23f40b28b1700ca 0xe8c6b783a11b36) (w 0x205e04f8cc11ace 0x35be1d183a50845 0xe126cdc6df0a61 0x80a6cec3a90746)) (q (w 0xe0438f4d9f853e 0x368e093815e9b43 0x286c2114da58a3a 0x359c6d3c3a3074a) (w 0x36ae04781609b53 0xe846ce80ef115a 0x23d41e883d3120a 0x14146ca88c51b52)))) (q (q (q (w 0x2140b24d679ace 0x3bc6cb83a11b2b 0x27026cbc15f02ca 0xe945fb49c18dbe) (w 0x166c4d74da98752 0x23e45f58d969b5b 0x27c1d183a71ace 0xf44284409f902e)) (q (w 0x359e2d18730902f 0x1b1437f837f0e35 0x1b1c5b74d978cca 0xe9c37a869a96df) (w 0x130c2e44daf8752 0x14bc24b85309b63 0xe9c1d2851c9b67 0x1d0435e89dc9b6b))) (q (q (w 0x1d06044815a8d7b 0x36de28384710a11 0x592636cc6d0a0d 0x10344bf4db98106) (w 0x36f639e86e89b77 0x180a6dfc11302bd 0x13cc47c4dc18cde 0x370e1d183a70ac6)) (q (w 0x14ba6e2c55f0a09 0x19aa6e3c52b00be 0x1c2c2f04dc988e6 0x124427480129b97) (w 0x10dc4fa85310a5a 0x3736029805d0daa 0x58a6e7c05d0a61 0xf442f64dd180f2))))))) (q (q (q (q (q (q (w 0x345603d8d149ba7 0xc440ee80f511f5 0x3d418848fb861e 0x375e03c82609bab) (w 0x205a6eccaad1b69 0x1b1c60048178d96 0xcba6edc4e31803 0x45c5524ddd8d26)) (q (w 0x58a552c4e30d8e 0xd9c1884ddf80f6 0x27de35889f69bc3 0x15362a685470a0d) (w 0x56a1a9c3530641 0x102c21a4de380f2 0x379e3a185c69bcb 0xe9c1d28ceb0b8d))) (q (q (w 0x37a659c871e99d7 0x23f26f5c2eb0d35 0x37b609381471b6a 0x58a6f7c2eb1bc1) (w 0x363a6f8cd851bda 0x1ec0b18147027e 0x237404f8df111ea 0x363e27b88f8813f)) (q (w 0x4746f8c3d10a09 0xbec27580f29be7 0x36326fac13d0216 0x36a44564d8d8026) (w 0x24346c649099212 0x188c31889089b1b 0x13dc6f68a229213 0x36a603d83a3074e)))) (q (q (q (w 0xf446c684bf17f1 0x23e46f985530abe 0x19b26d4c07b1b52 0x2ccc2fa4ded854a) (w 0x10e26fbc6cd1bda 0x37ee25f8df99212 0x15426fec90911b9 0x17cc6fb86af0aaa)) (q (w 0xe8408c8201007a 0x27c6fa84e90b26 0x36a46fd8d8d0d9a 0x1aea6fbcdfd11ba) (w 0xe8417d84ed0db2 0x17cc51982010e02 0x10d46fb84150ba6 0x1b344868d8d1bfa))) (q (q (w 0x37de46e8da91bf6 0x23746fb84c51bf1 0x23f46cc815c9bef 0xf541d0810b1bea) (w 0x36666d4809f1bee 0x33046fbc4e7102d 0x366404283a10216 0x174c2f94d999b52)) (q (w 0x35dc67489169b53 0x27926cccd99120a 0x369c47a49e58e86 0x1940b14d999b32) (w 0x3d408e8d8e9b4f 0x363e1d183a71b32 0x23e41d183a717d5 0x36342c988fc97d7))))) (q (q (q (q (w 0x15fc23784910a32 0xe9c1d285c70b96 0x2fac04f81950e7e 0x40427b4beb9b86) (w 0x20e26ccc3a3074e 0x231447c8d9917d6 0x1b1c6a54beb9b1e 0x124424987309a97)) (q (w 0x33ac6d688fc9b1f 0x12fc6634ceb8e7e 0x1cfc2e44cc7894a 0x36342cf8cc71b5b) (w 0x2fac67585530abe 0x140c358871897d7 0x331e363846908da 0x2ac2675c0850865))) (q (q (w 0x1b0c3764dc385d6 0x37ee2748dc69bf3 0x37f65f58d691201 0x186a6ffc4eb1381) (w 0x101c36a8cb11b9a 0x15fc2de4dcd8c4e 0x35a45fe88f49c03 0x380e2718beb1202)) (q (w 0x3632702c1dd0be1 0x380e2b585591c06 0x27c0de84a10e61 0x216c2bf81270e72) (w 0xe944cd85191b6a 0x380c47e88dd074e 0x6f62b585591b1a 0x14b403d84910865)))) (q (q (q (w 0x4f41d04d8d828e 0x10241d04e03828e 0x27c701853101e6 0x6f46bb89169c0f) (w 0x380c08d8a1e837b 0x1b2c27186db0a5e 0x216c09381b6943f 0x287c47e899b1b6a)) (q (w 0x287e46e809f0afe 0x129425d8d790871 0x24241e88a1f0b72 0x6f44828d6911ea) (w 0x6f646e8beb1202 0x14aa484c5870b75 0x6f46604a1f8826 0xf4c3528e06837b))) (q (q (w 0x138c0de85050a0e 0x49c2bf81b69aef 0x266c6da851910b6 0x380c4fc83a090b7) (w 0x23d46bb811b021a 0x30b447c84e31bfa 0x140c1e88c109337 0x6f4271899b0d3a)) (q (w 0x23d448b8c2d11f2 0x216c47e499b9bfa 0x27c1d383a51336 0xe9442d499b91ba) (w 0x216e46e809f074e 0x35d24fcc1270661 0x1b1c4f34c118c9e 0x3d452688f9185b)))))) (q (q (q (q (q (w 0xd6c1c08b931072 0x216c47e899b074e 0x20e26bac8dd037a 0x23e46cc84f718d2) (w 0xe9c6ba87210d8e 0x36bc0de809f0746 0x304446e899b05d6 0x20e608e89e6813f)) (q (w 0x27c46286c91982 0x23f44cd81bd120a 0xf446a8409f90b6 0x35a447a8cc111bb) (w 0x266c3628beb1202 0x6f442d88fd013e 0x27c0a48162813f 0x216e17f88ae837b))) (q (q (w 0x27c0de807b0742 0x266e274852e920b 0x524482808502c5 0x1ac45754905813e) (w 0x36140de49e796aa 0x17b20dec90511ea 0x1a8c35a85f31b3e 0x2bae07a8a4e920b)) (q (w 0x1ec47acd6f11e9 0x376447e4beb8742 0x4345f541bd837a 0x2c5c07a84f711f2) (w 0x1941d183a702be 0x21447a4beb837a 0x2fac028813b0742 0x6f604f81bd00ca)))) (q (q (q (w 0x377a47ac10d1bed 0x51467c4beb828a 0x31a607a8da29823 0xce2660c2090c0d) (w 0x23c0b14cf98452 0x158436385029aa3 0x158439b89909ad3 0x47436783229adf)) (q (w 0x14c02a8d069aeb 0x5926bbc1630dc6 0x36160178d798072 0x271a6ccc6e31571) (w 0x1b341914d9f963a 0xc8a6dac2f71b5f 0x376636681f90216 0x80a6fbc795043d))) (q (q (w 0x1b7439a4dfd853a 0x18ac043825e9c07 0x38264c483309c0f 0x4c00680170ff5) (w 0x4643fd4e0b926e 0x103c65c4e0d8216 0x32e636f852d0a5e 0x383e08481130ff5)) (q (w 0x38460fc82f9063d 0xcea4e7c2db139d 0x136428e4e138dc2 0xe427f83e49c2b) (w 0x385e36c861487cb 0x185c30c86df0821 0x291e3708a469c33 0x128a70dc03b0405))))) (q (q (q (q (w 0x40c3ab44a38982 0x13140094e1d81f6 0x26241974e1f897e 0x15c0a080c09c43) (w 0xc42060cac30672 0x1b2c46e48ff91fe 0x1b6c2748cca91bb 0x388e09f815c9997)) (q (w 0x389625b81c10b79 0xf6c713c6670be9 0x27162af89c49c53 0x1e2c0998c0303dd) (w 0x38ae3d287a10ea6 0x1c52716c53b0fd5 0x128433e4e2f8516 0x38bc1874e31858e))) (q (q (w 0x1acc5a04e2f86ca 0x1cfc1cc8aef1616 0x13428e4b0b8dba 0xff2719c1330662) (w 0x2e543f34e358902 0x147a5cac0790106 0x4645a64e3787ce 0x51409d87e71c73)) (q (w 0xfbc3034e3b85ee 0x302a71ec1d3039e 0x1792605c8950ca2 0x1cfc1cc4e3f8776) (w 0x223468e88911c83 0x49c5c4814910a2 0x4ec3f34e439652 0x4643f34e45828a)))) (q (q (q (w 0xd044444e478216 0x73c5af88851346 0xcec11688991c8a 0x5244468e3b112a) (w 0x38ee17b8325024e 0x161c398873f1121 0xbdc5a88e3b0afe 0x5044288149111a)) (q (w 0x146a428c6dd064a 0x135c71dc7350afe 0xbdc5a888510d62 0xc940a4888d024e) (w 0x8b457c48518dba 0x1b84116833a95f3 0x1b3c72188889c93 0x5147238a7b13e6))) (q (q (w 0x214444e81cb1652 0x320e641833a90a3 0xcc461c81271b4d 0x21ec0e881cf10e6) (w 0x73c1984da790a2 0x19ac38d4e4383a2 0x138c40b4e4b8aca 0x2f9416589ec9c9b)) (q (w 0x178c3278c529c9f 0x314e36481d3039a 0xdec1cb8e11139d 0x393c4398c53112a) (w 0x1ce4364889d0396 0x31662e98c5898a7 0x1cc2727c6c313b9 0xf7a728c66f0afe))))))))) (q (q (q (q (q (q (q (q (w 0x1ac429a4e5388e6 0x1bc272bc7351cab 0x1b643974e598e7a 0x4f404187e69cb7) (w 0x39762078e4702ca 0x327a72fce4702bd 0x397472f4c9f8776 0x2afc61c4e5d881e)) (q (w 0x21ec0e881cf0662 0x39744398abf90a2 0xcc272ec40f1c8e 0x21ec0e881cf1772) (w 0x2ee636f8e5d10a2 0x2e5272ec59b0a55 0x12740094b959c8e 0x51c03d852d13ea))) (q (q (w 0xb1453d83211c8e 0x22740e586150c36 0x1ad435c86a30dbe 0x397e2038bb909d2) (w 0x397c3118c191129 0x397e62988a5039a 0xc8c55f81f910e5 0x327c44a84f501ea)) (q (w 0x397c4428c53114a 0x1ae426b84e31112 0x2b1244acbb90d46 0x264c4444abf823a) (w 0x2d8a5dcc0f5023a 0x2ee40af4b6389ce 0x7440e78331024e 0x2254446885110f6)))) (q (q (q (w 0x314c60588a4912b 0x1b341b78e10914b 0x18c404782629773 0x72c5dc89cf03f2) (w 0x15fc66a4c0b913a 0x397439a889118a7 0x38f4303888d07ce 0x225444c81d3039e)) (q (w 0xc8c35686b30d72 0x1b3411182c51c8e 0x391e605888503f2 0x2e5636680791729) (w 0x7e45ca8e4704b9 0x22740e58bb9139e 0x15fc20c85b89c8f 0x14d427c86071122))) (q (q (w 0x22244c9888d1cba 0x3d408e86ad0d72 0x35f418f805d00c2 0x9747238a7b046e) (w 0x21440e981cf172a 0x2ee44e781f90d9a 0x225444c889d0396 0x22946d38c0b110a)) (q (w 0x74e0a28de28397 0xcfc04182ff0fcd 0x1b8411481d302b6 0x194123887283a7) (w 0x7340e7815b03a6 0x1f9e50d8c3883a7 0x39143f38db910e5 0x74e71e889903a6))))) (q (q (q (q (w 0x142a3f3c66f0d09 0x36f2428c6cb07a2 0x2f9443948898da2 0xe5444282cb158a) (w 0x368c198887b03a6 0xd6c18980f5039e 0x21dc0e881cd061e 0x11b42f641cf8396)) (q (w 0x21ce17e833a83a7 0x19aa442c35b13f9 0xcc2152c47b054a 0x1f341fe48919b46) (w 0x2266358850a912b 0x2be244ec4910b95 0x1b7467f48a58dc2 0x524721887a93fb))) (q (q (w 0x73c446815f024e 0x7340e8831301ea 0x37fa0e5c1cb10ee 0xb2c1cd41cd827a) (w 0x7462b28de8839f 0x66428286cb1841 0x46c63648778a0e 0x223635c88ae90f7)) (q (w 0x1f5a3efc3a90fbd 0xea43ec47d78752 0x17461d485d08fb3 0x37b23eec3a90fb9) (w 0x11c41f248af88f6 0x2be639c8d9687cb 0x20e25cac11d1c19 0x1b2c6ac48398d9e)))) (q (q (q (w 0x302e2358cc697cb 0x2792610c6d11aad 0x1b3470849e58d92 0x32063678c809873) (w 0x341a5b1c01516c5 0x1ce44f64cc78dc6 0x267e003899e93db 0x2f225d2c7371749)) (q (w 0x4745d04bc98d3a 0x2ffe3638bfe9743 0x2df2330c63f0cc1 0xa0462e4b7d8dc2) (w 0x135422384d298bb 0x1864354861c89a7 0x186617d8dd889ab 0x267a30ec4e71901))) (q (q (w 0xe4657499f80fa 0x7944e94c81886a 0x341e2e78384995f 0xa9638f82a50331) (w 0xd1c0718c431461 0x90c189830f055a 0x84c1758a430662 0xa0c1874a318396)) (q (w 0x84c1758a310486 0x28c400e83129463 0x28c6193809f05d6 0x84c1238bdd0c82) (w 0x19543d04d578b9e 0xc4a6acc1cb0c82 0x136452d41eb83d6 0x34a60e58d289b2f)))))) (q (q (q (q (q (w 0x1baa6d3c7371459 0x84c1984dbd8dae 0x378e239871e9bb3 0xcb26f4c6dd17a1) (w 0x18126f6c3470692 0x29d615782ad14ea 0xb44838079075d 0x180a6ffc1d50d72)) (q (w 0x38462e78e0d87de 0x38f637f87391cb5 0x3682632c95b18c9 0x2e244384da18e72) (w 0x492721c8db11e6 0x163a722c00f000e 0x396e3d48e478fc6 0x1a541db86530bc1))) (q (q (w 0x329e0918ca69cbf 0x13a429a4e618a0e 0x34a42794e638db6 0x4ac17983309ccb) (w 0x298e53184f29ccf 0x412734c2b50ce9 0x39ae0e587470eca 0xfa452984830849)) (q (w 0x39be14081f09cdb 0x3482738c1191a05 0x2a146ba4d21827a 0x36e2542c11d0d9e) (w 0x70c2df4e73823a 0xf273bc4b71ceb 0xf742fa88af915e 0xeac2bc850a9cf3)))) (q (q (q (w 0x340273dc44908aa 0x161c6804e7d837e 0x1b3c6ff8e7a9cff 0x13526ffc1d5023a) (w 0x1c9435d4e818cf2 0x70c41547258e4e 0x3a0e33c87348e4f 0x2c32111c22304b9)) (q (w 0x202251ec651147a 0x1872742c13f0272 0x2b141f04e878c32 0xc8435c8db70a12) (w 0x3a2608e86cf1afa 0x96e08e825b02c9 0x39cc1308dd71bfd 0x375e0fc837906f6))) (q (q (w 0x18726ffc25702c9 0x7e41308dd7011e 0x5926ebc11d1bfe 0x47412d8dd7049e) (w 0x9fa127ce731d12 0x115c03c89cf0446 0x1ae417d8c6d1cf6 0xde4127832303b2)) (q (w 0x3a241bb837b06de 0x88e739811d0d9e 0x20ba127cd250755 0x202a12dc80d0386) (w 0x96e12d81bf0382 0x2b7a6ebca7d0a35 0x2b7e36c861f0c92 0x12ec4938bd71035))))) (q (q (q (q (w 0x5c4074e73896a 0x39ee4148013001a 0x39aa44ec89d0b8d 0x28ba744c12b0266) (w 0x195c27a84f9077a 0x14e42dc4e8b8396 0xaac15a868a8a73 0x3a3e1148b249d1b)) (q (w 0x1982748c1e51831 0x1986342868b050a 0xcbc1968049026d 0x14402a852c9d27) (w 0x1b7c2038ae49d2b 0x3a5e3ea83fc95cb 0x3a6626484c30019 0x240a74dc7371bd1))) (q (q (w 0x72c5e749038396 0x1d1e0e58746979f 0x1d2a002c1cb0009 0x72c517474b8396) (w 0x1d5e0e58756945f 0x1d4a3a6c1cb0e99 0x72c3d247538396 0x1e9e0e587a68f4b)) (q (w 0x1d423d0c1cb0f41 0x72c3ce47518396 0x9ae0e5826a8f3b 0x305a5cdc1cb1735) (w 0x72c4ed4c178396 0xf160e583c493b7 0x23fa60fc1cb183d 0x72c70e48ff8396)))) (q (q (q (w 0x72e0e58e2a9c3b 0x1782715c5410b65 0x245274ec9db076e 0x87274fc1090226) (w 0x3162750c7530f32 0x1d4c3d24c598c46 0x3a9625a891c9d47 0x20b2753c08904b9)) (q (w 0x1112754c92b096e 0x1d1c3ad4eab9c3a 0x7bc3a9878e9d5b 0x1e843ca821a9d5f) (w 0x3ac625a868a8437 0x5c00680131011 0x1d5c2224eb392a2 0x13e41868a7c9d6b))) (q (q (w 0x3ae625a8b849d6f 0x3aee19886970c09 0xc4a6f1c4711bc5 0x196c4ed4ebd83ca) (w 0x1c4438a86f90dee 0x2a3c34e87189d7f 0x75c5344ec18dfe 0x51c74a815c94d3)) (q (w 0x36660a48d989d87 0xc3c18880231d5d 0x2f5c04b80d49d5f 0xa8c58e4ec580fe) (w 0xfc470e87d89d8f 0x1d2c4e54ec987de 0x8ac207861a9397 0x38c7354ecb8dbe))))))) (q (q (q (q (q (q (w 0x16142c087da9d9b 0x26ec1108a4a9d9f 0x40454c4a4b8672 0x3b4e1da8eb49da3) (w 0x264c27980ff01f2 0x3b561f883e909b2 0x14126c2cd8507bd 0x2c3a76bc3d30236)) (q (w 0x29c0c94b0f8412 0x57c3e0808b01de 0x212c5848d2502ca 0x113413980f50202) (w 0x264c63483409db3 0x1b2c3118dd298d3 0x10426e9c64b0c8e 0x7941254edb80aa))) (q (q (w 0x3b7e35c8afa9dbb 0x47469283211aca 0x9646c34ee18d9e 0x18526c3c64b0c92) (w 0x17ac771c61700c2 0xbec2848c611b0e 0xc7419086ad0d72 0x1b3c325864904e6)) (q (w 0x192c3248ee298c3 0x3b9602f81629dc7 0xff2773c0f51325 0x3392774c7db0f9e) (w 0x1ab45de4ce5964e 0x1b2438d4eeb8d3a 0x24da776c6470c9a 0x21b2777c11d1dce)))) (q (q (q (w 0x84c1244d1f9a3e 0xbac109832c9de3 0x3bd64c688ee9de7 0x3a60b180e902c9) (w 0x3bde09d81450f81 0x191c1e886cb0bd9 0x39d44254ef98c96 0x115c22684531d66)) (q (w 0x2b9e57387c09df7 0x824109833b11dd 0x3ade75b84f29dfb 0x1bdc27a830d0e21) (w 0x12ac75b8b8509b6 0x15fc2dc84b50962 0x193439f8eb30e6a 0x115c229844d0c92))) (q (q (w 0x78c4b7890d0c7a 0x3bf446b89370486 0x1a9436686cb0d8a 0x256c45f82cb0d3a) (w 0x58c0a387c09d6f 0x27fc63b8efd81d2 0x19422b8453089a 0x3b6418e88d69dff)) (q (w 0xf5449b8eff01ea 0x17e4372863907a2 0xc0c35d4eff8766 0x47408d84fd1dee) (w 0x59407481631b0a 0x3bfc4b5862d0dce 0x77403285ef0bea 0x9f432682430492))))) (q (q (q (q (w 0x22fc3258647089a 0x361408d8ef68607 0x1b9e032844d02ca 0x27fc63b815515cd) (w 0x10a41ea89371db2 0x299c46b86e707a2 0x114c22682730bd6 0x3bda2f5c3b308ae)) (q (w 0x191c2f585ef0076 0x84c47783390c96 0x3bda01dc209117e 0xec2fa8165006e) (w 0xce4325864700ca 0x82445f821311de 0x17e439e86388077 0x17ac1ea8ef68bd7))) (q (q (w 0x92c0ee85ef0bea 0x84c47783390076 0xb2c75b83030412 0x22fc4ad864b0c8e) (w 0x1b54688403b8726 0x15fc63489448607 0x193439687310db6 0x23ba2f5c9370c92)) (q (w 0x15fc2d189451a3e 0x1cb439886db0dba 0x17aa373c6490c9a 0xf4431c45eb8076) (w 0x192c32385ef0bea 0x84c121496b8d96 0x193439686dd11de 0x17ac4b581dd0c92)))) (q (q (q (w 0x22fc4ad85f90596 0x19644ed45eb8076 0x299e31686f093ff 0x17ac573c6d10e59) (w 0xee324864d0076 0xc8a2f5c73d15cd 0x7740f288d71dde 0x23bc10982cb0486)) (q (w 0x1ab436d86dd128a 0x192445f872d0d3a 0x235a573c03b0c9a 0x90c0ee81e5063e) (w 0x1ab436e88ef0426 0x3bbc18e4d118d3a 0x7741c981e511ae 0x25bc32888bf188e))) (q (q (w 0x347e573803b0e72 0x320e59482f71905 0x181c03283e7086d 0x320c47782130492) (w 0x39cc46b8d1f18ee 0x311c34681e5094a 0x173c13e82791142 0x19442eb85f90c6a)) (q (w 0x3acc688873912de 0x115c22684530e7e 0x19242f58ae70726 0xb2c45f803b0c9a) (w 0x2b9e09e815e8077 0x320e19d8d470679 0x2a12688c1490671 0x46c0b24a859346)))))) (q (q (q (q (q (w 0x249c6988eb29a3f 0x40449b8ac50ac2 0x115c229844d01ea 0xd6c1c0884b1726) (w 0x1b742bf871b11de 0x33fc76087310d3a 0xb9473d86470e72 0xec226845708a6)) (q (w 0xe1a6a3c64d0c92 0x2b141cc8937022e 0x2544493873f0dce 0x194434684bb0972) (w 0x9cc1658d4712de 0x114c1728e7b04fa 0xc1401d844d08ae 0x1cfc6858eb28dcf))) (q (q (w 0x114c1728e7b0596 0xec328844d08ae 0x3acc25d8efa9b0b 0x3ade22b8453089a) (w 0x24dc08e8dff1ae9 0x168c43681310682 0xd544a288ef1d6e 0x1ab436d86dd0afe)) (q (w 0x361439687310d3a 0x115c22982e51cf6 0x1934324803b089a 0x3bb26c2c6e711ae) (w 0x9e44b78aed0e72 0x1b9c46b8d851bff 0xe408e83de8dcf 0xc8c2f785f50c62)))) (q (q (q (w 0x192c323844d03f2 0x249c3188ef89b0b 0x3ade1a08983126e 0x3abc25d86590d19) (w 0xe642d1835b1d66 0x4c4095813310da 0x361446b82eb1d6e 0x1b742bf894511de)) (q (w 0x1cc434e86ad0db6 0x115c229844d0e5a 0x19244ad8239121a 0x16e47594d858c9a) (w 0x3ade22b844d08a6 0x3d446b835f1725 0x1e40bc815b19b6 0x6dc0dd80c3001e))) (q (q (w 0x115c229827d04f2 0x235c1af830e99b7 0x1f0400d8eeb03de 0xbc466d8139027e) (w 0x276c3c5869d0d5a 0x1604767873510da 0x19c475b857f0b0e 0x1a2c32b86590ce6)) (q (w 0x8e4486863d0d1a 0x3acc25d864d0c92 0x114c73d8d850e7e 0x3bf266dc44d08ae) (w 0x249c318808f121e 0x16bc43681c11a02 0x193436d87350afe 0x343439a490f8c92))))) (q (q (q (q (w 0x251466d88ef0dba 0x1934324895b121e 0x361439f8eb30976 0x113422b84531cf6) (w 0x36141c9873f09a2 0x114c1728e7b0596 0x1b9c01d844d08ae 0x37fc6a388d68077)) (q (w 0x108201dc03b12de 0x1b6439646e787de 0x336e31582e6921f 0x39ca6a3c7571d2d) (w 0xf7a6c2c27d1142 0x1b3418e85f50072 0x39ce3258647089a 0x17c42f6869d1b0d))) (q (q (w 0x5926c3c64b0c8e 0xecc27b8eb781ea 0x374c49b808f1b0e 0x17aa76cc03b12c6) (w 0x17ba775c64d0c92 0x185c4ad8eed8d3a 0x92c10481dd03ca 0x192c32386490492)) (q (w 0x17bc70d85ec9df3 0x386e325864704e6 0x3b644a284d9126d 0x192c3248d831ba6) (w 0x3bb26e9c03b12c6 0xf9c26a8615049a 0x374c49384b90842 0x191c3248d870766)))) (q (q (q (w 0x39ec01d89630c96 0x113422b845305ca 0x135636c8cfe849b 0x25bc324803b12c6) (w 0x249c25c868d0ca2 0x319416582e51cf6 0x114c2268457049a 0x81c01b8ac49b0f)) (q (w 0x23c182827304be 0x5e408987c09ba7 0x21b40d9815b01d6 0xbac19881270262) (w 0x374c104822911de 0x23c4cf89450186 0xb941268d871b06 0xec4b1827d04f2))) (q (q (w 0x192422984570c96 0x38544a2424d860a 0x8cc19e81270292 0x1854771893707ce) (w 0x17bc34e86a50d96 0x90c52481dd12b6 0x22fc32382790412 0x286a4cfc6490c96)) (q (w 0x23bc6328caf01ea 0x185c34e86e11c36 0x93445f8ef9133e 0x114c22686490596) (w 0xec4b1864b08ae 0x138434d424d860a 0x360e07a8b92933f 0x256c3118d850b71)))))))) (q (q (q (q (q (q (q (w 0x15fc4b78eb31d22 0x1cb439a8cff0e7e 0x1134324864d0db2 0xec4b1845708a6) (w 0x1cd26c3c8bf049a 0x56a6e9c51f0afe 0x3bdc4f74ed98226 0x4ac28d49ef8f82)) (q (w 0x194426a896e9dc7 0x18ac49384b90d1a 0x319416582e51cf6 0x115c1268d870c4a) (w 0xec4b18453089a 0x38e431d424d8c92 0x3bac37083251dee 0x235c17b8e130452))) (q (q (w 0x361e01d8963049a 0x9cc6c38cdf19b5 0xc9477b811904f2 0x235c01d89630dc2) (w 0xf9c6e94cdb849a 0x5244a28cdb0c2a 0x19343708325024e 0xec4b1864b0c92)) (q (w 0x16ca192c24d11ae 0x1b6439687350e7e 0x114c324864d0336 0x16c0dd4cdb88ae) (w 0x4e40af4cdf80be 0x361e67383ad0216 0x50c58b8d210759 0x361c2084dd39142)))) (q (q (q (w 0x361e22988a11ba6 0x235a6e9c10d02bd 0x258a6c3cd87049a 0x361c436803b19b6) (w 0x33442bd85c699b7 0x2c5c1bd83790726 0x228469083ad19ca 0x336c2038457089a)) (q (w 0x93446b803b12c6 0x4f4085815a99cb 0x1b342fa8201075a 0x1941d983bb12b6) (w 0x25446c284250842 0x191c45084ef19ca 0x93446b83e70c96 0x258c66d8407124e))) (q (q (w 0xe4c4874cdb8076 0x24dc5ca8c6119cb 0x193412688d719b6 0x318601d89630c92) (w 0x26742bf8cdf10d9 0xf9c19288ef14a6 0x258c630840f128a 0x1dd446b4a538076)) (q (w 0x318402f8055049a 0x8ca3baca53126e 0x17467b4a5380ba 0x187c30a82530466) (w 0x258c32582790c92 0x47419287750076 0x258c36c824d11ae 0xeec4ad4c618076))))) (q (q (q (q (w 0x135c4e089271ce6 0x3bbc27a894509f2 0x77413c823300ba 0x22fc16583250486) (w 0x187c104861504a6 0x258c63089370db2 0x1dd432586490076 0x339412688d701ea)) (q (w 0xec4b186490c9a 0x8cc02e805302b6 0x1b6430f861504a6 0x192c13c8649064a) (w 0xee3ba803b12c6 0x93609e810d02c1 0x94e01c80eb0759 0x57408981090759))) (q (q (w 0x1dd62718d68864b 0x58a500ca010a5d 0x16bc39a4c618282 0x2d7428b833299b7) (w 0xa1c14785e299cb 0x36160a1815a99ef 0x10da6c3c6a50675 0xeec6834e738116)) (q (w 0x5040a485b29ddb 0x34da77bc45708a6 0x3ab40394d3787de 0xfe40998b1e9d5b) (w 0x3bee3c587a0963f 0x50c2964eff83da 0x1860308dce9e03 0x276a6e7c7a70ffd)))) (q (q (q (w 0x7946234f038ce6 0x3bf2783c6511e0b 0x348473887c100ea 0x3c261bc884a9dfb) (w 0x38364b986951c19 0x84c3048c8b0661 0x3c2e08b85789917 0x3ac2786c11702bd)) (q (w 0x1d40b14f0f8c02 0x3c4e02d84129e23 0x193478ac6dd0e59 0x7742fa4f178c92) (w 0x3c6e176830e9e33 0x2d7278ec3bb18f9 0x171278fc21507f2 0x8443a645c58996))) (q (q (w 0x3c8e1988f218f42 0x3c9637c835f0e1d 0xa143424f2793b6 0x1ce478b4f298d16) (w 0xd4617683509e2f 0x1e4a795c3b70841 0x195c3864f2d8f3a 0x3cc639f87309e5f)) (q (w 0x276a796cf2d0439 0x19347014f339e5e 0x13645314f358c92 0x3cde1ad831c94c7) (w 0x3ce621283ef12c5 0x17c279dc4b91d19 0xe7279ec42f0856 0x25464a8873f0076)))))) (q (q (q (q (q (w 0x34da79fc73f0739 0x3d45624f418426 0x1a7430f4f439726 0x14c01789ee9e8b) (w 0x3d40ee85f502b6 0x2ed4188830f12b6 0x3d1e19c864b0c8e 0x53c4f780831db1)) (q (w 0xd6c1c38f47117e 0x235c17486a5072a 0x3bdc4b78b891376 0x1b7479a8f170b66) (w 0x115c229827d04e6 0x254428785b50076 0xcac71b8ade9def 0x9f445082730412))) (q (q (w 0x22c4934e378c96 0x16e409384b502b6 0xe541ad8eef1bae 0x254446b8dff0076) (w 0x3c5e15c868a9baf 0x276c74682cf065a 0x20a46eb85850b6e 0x23bc486863d0386)) (q (w 0x1c5432c86571852 0x212c38886f70d26 0xd6c77b895106f2 0x235c6ff803b072a) (w 0x82c30289629baf 0x19fc39a89db0db2 0x16ec2df857f0b0a 0x196434786f71bae)))) (q (q (q (w 0x1c5461487110cae 0xe541ad83791096 0x243431e86490c9a 0x235c6ff88ef0076) (w 0x258a33fcef712a2 0xcbc6ebc2131c6e 0x161c0988e091312 0x161443f4e3792a2)) (q (w 0x146c28e86f71daa 0x49c38887151096 0xe540af835b06f2 0x13cc01d890d0c7a) (w 0x16d4111893709b2 0x34726ffc9511bfe 0x946ff4f358262 0x24dc26c899309e6))) (q (q (w 0x3bbc33f88bf0446 0x19fe4a885b511ae 0x7740f2896b12b5 0xd6c1c0830f0aea) (w 0x1ce426a839b1d82 0x191c22b844d0c92 0x3bac4a885b50076 0x4cc3a6444d917e)) (q (w 0x1a2c25d8eac88af 0x25ae4a8890d1d62 0x1d5c2dc8c1b0e21 0x18f47338e090266) (w 0x249a60dc951121a 0x188c1f38dff94de 0x258c77c86d90c3e 0x824109823d0476))))) (q (q (q (q (w 0x2ed40f1895b1836 0xbac3258649061e 0x254433f8ef711de 0x90c0f1896a9d83) (w 0xb3c15c81330492 0x375c60f8e671c12 0x23bc33f8e370c7a 0x1ac125496b9dee)) (q (w 0x1d4c0e281e305b2 0x82c3ce87a50efe 0xcbc19681330256 0xd7c1b2836712d6) (w 0xbac486863d1d82 0x3bdc477867f1c6e 0x375e60f871092d7 0x181c304868f0572))) (q (q (w 0x3bcc10983310a2e 0x1cd471786d912c6 0x19344b58ec18afe 0x38dc175863d0c92) (w 0x25ae77b88ef0cfe 0x375a777c5bb12a1 0x3b047774ef99576 0x1934226896f12d6)) (q (w 0x38dc175863d0c92 0x3bdc477867f117e 0x25bc39c839c889b 0x3ce24b5c03b1836) (w 0x20a44938adf0976 0x194044808f1db6 0x9cc4b5820904ba 0x192c229827d1142)))) (q (q (q (w 0x774226850f0076 0x2544188830f0046 0x19fc77b88ef05d6 0x2c7a139c03b1512) (w 0x3afc0f7427d8432 0x243431e87a10f16 0xac415c86049143 0x1a3c37c88a112d7)) (q (w 0x25bc2c282390e22 0x1b644b187310e72 0x1924326857f0e6a 0xd6c188830f0046) (w 0x113401d8273072a 0x3bdc47782eb12a2 0x85c4504c1b8cfe 0x1c4460d86f9065a))) (q (q (w 0xc4418780231c5e 0x1b641ad896f12c6 0x1cc439a83950e72 0x8e4139857f0b0a) (w 0x23bc33f82eb089a 0xec324864d1dee 0x46c0b0427392a2 0x19243268cda889b)) (q (w 0x3a4c00287728cff 0xba455583109143 0x1b8c633833d11ae 0x25be13989450292) (w 0xec0e18f090729 0x29664a88a5912a2 0x251452c8efd1051 0x2a9c4254a5984e6))))))) (q (q (q (q (q (q (w 0x70c06187c110da 0x20a403d80850382 0x114c13c8a1902ba 0x684791445392a2) (w 0x19fc43683890716 0xbac486863d01f6 0xf9c0328c868c7b 0x1b2c298815d0bea)) (q (w 0x191c31e893709c6 0x3d422989270c96 0x386a31ec273128a 0x18f434e86df0c72) (w 0x114c46b8eeb117e 0x114e139894501ea 0x12ec4938a191051 0x254422985bd096a))) (q (q (w 0x187a229c0f514b2 0x1b6c39a89630a4e 0x49c52983310426 0x192c13c86490c9a) (w 0x256a13cc8ef117e 0x78c0f281df08a6 0x2e4c13c830f03ba 0x23bc52c88d705d6)) (q (w 0x22fc139894512de 0x20c511831084f3 0xcf411382e913de 0x524229c6e30672) (w 0x235c13c8273128a 0x20c12e463d94b2 0x4f419887c10412 0x2aac01d8127028e)))) (q (q (q (w 0xbac5c9830f03ba 0x9cc4a2863d11de 0x9e652c88d704f2 0x16ea31ec3e716b9) (w 0x101c6ff46478386 0x8f436f861f07ce 0x3bcc187820912c6 0x192c32482eb1486)) (q (w 0x192e139894512a2 0x9e4325896f11dd 0x192e52c88d7117e 0x2247498e251051) (w 0x1d2c12e89270ede 0x38c0ee80231b56 0xc3c07a82090092 0xbac5c98a43065e))) (q (q (w 0xec486845311de 0x9e4139894512a2 0x114e3258a5911ae 0x114c09381491de9) (w 0x235c13c8273128a 0x77412e427994b2 0xd6c01d839488a7 0xa3c346403b84f2)) (q (w 0x173c518824684f3 0xeec5e3464b83ca 0x1dbe1dd89b88cff 0x30aa3e0c6b90a69) (w 0x9cc4a286490c9a 0x10ca01dc03b0afe 0x40c3a642738812 0x11402682488c93))))) (q (q (q (q (w 0x120c345464d87fa 0x168c74d48298916 0x21b6243851c9097 0x22fe63886570d19) (w 0x111446bc3c718f9 0x38d428c48ef8f92 0x249e3f2858e921b 0x1f542228f1d07f9)) (q (w 0x25161e084f2926f 0x190475a4951888a 0x256e1098bdd1cce 0x91c12582ab043d) (w 0x25546248e4092c7 0x26e6026824692df 0x87a4f7c7b9071d 0x39bc0f8824904ca))) (q (q (w 0x1bf434d4a2392c6 0x1e4c3c78a228dfb 0x1cd2518c74b0ea6 0x39bc12347e78fce) (w 0x351c3c782131de2 0x39bc1244a538ea6 0x30ec60b4a59848e 0xe3a553c68d059e)) (q (w 0x106c6944c1b8572 0x212c4674c878042 0x212e461885711b6 0x1ece1b6826b0f65) (w 0x5c41d4cdb8506 0xbd63a982f49bff 0x37fe70f800d1bfd 0x1a6a70dc9ad12a9)))) (q (q (q (w 0x1e6c51145fb8bf6 0x38d62e887d90f0e 0x84c6948027048d 0x3ad271bcc8707de) (w 0x12f274dc3bd07d2 0x1d0c1cf44bd85b2 0x83c4ed439f86f6 0x37dc3d04ebf87ea)) (q (w 0x3b061a5869a9bef 0x3b6e24084890d09 0x318a775c2310c35 0x8c1254c63803a) (w 0x190c34d4eef803a 0x33a44734ef58c8a 0xb343d04c4b9896 0xa16142824a859b))) (q (q (w 0x3bde01283bb1461 0x3bf620d83ef12c5 0x92c784c0cd1d59 0xa360de8283051a) (w 0xfbc78ec7ab0fbd 0x1eac37e4f2387d2 0x20da37ec3e91e46 0x1b745474f398702)) (q (w 0xb5416787a09e8f 0xb3616982cc9e93 0x252c44b8b0b1089 0x91a169c03b11d2) (w 0x1e8416682ab1d5a 0x3c6a7a5c1bd0e9a 0x106c77b4f1b86be 0xd843894ef787de)))))) (q (q (q (q (q (w 0x12f43424f4d8df2 0x3c2412444bd8d0e 0x2f3c7a582429e13 0x17fc1214f4f837a) (w 0xdb43f582830d36 0x1d343d88f4f06ca 0x6f478447b1837a 0x11143cd821e9e13)) (q (w 0x39927a8c3e907de 0xd2c3f54f538876 0x1b1438b85f49eab 0x37b47a482429eaf) (w 0x3d6e10582429eb3 0x3d7608181e313a5 0x3d7e1418ded1e95 0xd2c34d85d90d09))) (q (q (w 0x1c52146c28d06da 0x3994279834b88c2 0x3d8615687a086db 0x1a6a70dce1b119d) (w 0x6227b1c32d069e 0xbc46f6832d069a 0x84c75680c9059a 0x10ec2318d4714a6)) (q (w 0xd360de874d1a52 0xcb47b2c6930e19 0x3da6576831c9ecf 0x3a6e1da83f11d35) (w 0x3dae0dd84a10e69 0x111428e812f1c39 0x3ec26c83b51d36 0x3dbe2c6858b1edb)))) (q (q (q (w 0x14744dcc0451371 0x162c2228e1d025e 0x91a7b8c4d90b1a 0x26e428e80490082) (w 0x3dce230868c9373 0x20a47b78b8508ba 0x37f27bac58b0206 0x3dcc2224dfd8066)) (q (w 0x1b746024f7397b2 0x1c727bcc8e91eef 0x3dee37f8f790d8a 0x2bc47bec6b30679) (w 0x1a6a7bfc6dd0282 0x15a44734307860e 0x37a479c88371ef6 0xcea7bdc1010afe))) (q (q (w 0x2c2c7c0c1d903ae 0x23cc4aa884f0dba 0x1ce47bd4f838076 0x3dee4c981011f06) (w 0x35327becf7d0e69 0x3ce4617839b0c9e 0x301439886dd0cde 0x3de67bc86c50e72)) (q (w 0x8247c2c0650491 0x3de62bf8f789f0f 0x3de44798b8310e1 0x161c52684f501ea) (w 0x3de663484d91ef6 0x3dee0ef83630629 0x19547c4c2ed1e9d 0x173c623853b0d36))))) (q (q (q (q (w 0x14742438d47088a 0xeec1e08f711396 0x387407d81031866 0x7944dc81bd1326) (w 0x13647bc84f309b2 0x4ac28e4f7998d2 0xcc41098d469f17 0x4c42c68f6f0a3a)) (q (w 0x3e3607d82eb09b2 0x1f6434d834f0fd5 0x1fae1758a430c12 0x1f641878f550d35) (w 0x10943f58213047a 0x121c241848b1ea6 0x1fae3f482eb0b1e 0x25527a9c7390e61))) (q (q (w 0x18243378f531e62 0x1a6c76487df0426 0x110421e853b11de 0x1d4c70e857f0fd6) (w 0xbac77a8f8d01f6 0x264c27981bd09b2 0xbac7198f5d18d2 0x7123f5cf7909b2)) (q (w 0x1184603868d05b2 0x161c76784f308ba 0x1d1c3a6877d0fd6 0x6f44c9810101f6) (w 0x38cc77a8f5d18d2 0x1fae7bc84d905d6 0x1c7442385691299 0x1bfc397869d0db2)))) (q (q (q (w 0x355c73484bc9e63 0x12f61dd83c103ca 0x3d560f28f5f1491 0x14ec34d85d90979) (w 0x1ffc3f081bd088a 0x3bd41dd8f550782 0xa3225ec4d905d6 0x12f4241848d0916)) (q (w 0x3bd41dd8f8d038e 0x4040f284d905d6 0x1d1c3d6877d1c3a 0x136427981bd01f6) (w 0x71c4a28ece838f 0x274c18780fb0e9a 0x3bd471987eb03ca 0x13647bc82eb1eba))) (q (q (w 0x3d220e3cc69037a 0x1472146c3c70f8a 0x3dc469489cb1dfa 0x1a4c389863f08c2) (w 0x26e43a587930612 0x3ec08184d90616 0x264c26c84f3037a 0x3b2429d869a8613)) (q (w 0x3dbc4e5851d1d36 0x3bd407d8103037a 0x1b74397430b89b2 0x1eb61868714897b) (w 0x147415981a30199 0x258c1fe824300e6 0xd943d28f4f1e96 0x163c3d6830f06be)))))))))) (q (q (q (q (q (w 0x1e4c3a3875b0ea6 0x351a039c1bd0e96 0x1474186835f0f62 0x1cc2c389cb06da) (w 0x10f422e846108c6 0x1fa418583c70876 0x6f470e87c90faa 0x3bd407d8103149a)) (q (w 0x1ce4c984d90612 0x2e143d48f6f1c8d 0x1be47a442b38206 0x1f0c3e285d10d36) (w 0x10941248609078e 0x122c28e80410092 0x6f415984870906 0xd2c26c8ef50206))) (q (q (w 0x1cc4dc830d18ea 0x71c4c984d90612 0x1a453742b398d2 0x11845c283f10617) (w 0xacc2c285810e2a 0x6f403989b9061a 0xc2477a89930206 0x1ce26c8c69038e)) (q (w 0x121c2c681350a39 0x387400284450ee6 0x3ec08181bd09b2 0xfc403484228567) (w 0x136403984f28613 0x1a6c32e8f8880e7 0x14746a385cf188e 0x272c52d84410a76)))) (q (q (q (w 0x40c07d8f710566 0x30f461989b91326 0x6f426c807303ca 0x1822039c1c718d2) (w 0xc347ac42b38426 0x1a6c3ec8c750426 0x3d7407d874d0a76 0x3bd471989931c3a)) (q (w 0x1e921a5c4d905d6 0xc341af82cd1eb6 0x16fc7178715038a 0x11142c7845d08c2) (w 0xdb63f482eb037a 0xbac18782411051 0x290c15682428883 0xc341b287a50416))) (q (q (w 0x1f6434d86f90882 0x122c1e384250566 0xdb421d84870906 0x1df42798f8d0696) (w 0x1d1c3a9874d0f92 0x6f44c980fb1c3a 0x3d740e38a4d18d2 0x13641758e331dea)) (q (w 0xab4521434b80e6 0x1d4c3d2820b1492 0xc3c07d835f06ca 0x38cc1a581e513a6) (w 0x1cc1758f5d1dea 0x1ce0de84d9038e 0x14745a4841b1445 0x239c62a88ce838f))))) (q (w 0xa2c125434b92aa 0x11063e3878e86db 0x1242128a59078e 0x121c241851d0082) (w 0x12428e475b8002 0x1e3c1f8806914b2 0x43ad87ab170a 0xefb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,62871669684270893469147278),(29,235),(48,1108003719927357575),(57,47834460495913),(64,923348437818286213),(79,1491011),(96,113261979762831),(116,1204360),(120,100067639189659),(167,100616656642183),(200,8154397711225463095432),(222,67),(227,26858348630881730379139266962632690227291327873028),(229,1182075622925584638699248678375628351238979588),(230,127008023060627),(231,17181409329),(232,1153060607928934588),(233,73753035317191154398240964),(245,454892702778163205),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599370608644),(257,810742502202318980),(258,1026915284316102788),(259,1026919682631049348),(269,262460819745340580137078677510),(270,10847144907794660253702),(271,10847144912193109417990),(273,123159597981865),(281,819750800968704134),(282,1035923583082487942),(283,1035927981531652230),(294,118211795378312),(295,887298196967145604),(297,7342691439533838475398),(301,711654512695975969),(307,174826577117214),(309,1806001728584532012),(313,7933036810931673301127),(316,43984559145005),(318,56630687752199),(322,490917101146767368),(326,2150183028967181355598220370452484),(338,77380587534779238151594132),(345,495452588557656105),(347,30239925592079),(358,14610298719827592028177),(361,1026875697064755228),(378,163425616602537183589726994436),(385,136904567349449),(387,4501446951832683716645),(388,391853304319385607),(389,436889300727308295),(398,103366241058964),(402,7342533810797765787782),(412,12282282134),(416,51682885672982),(421,8264880003536931700788),(422,9683563482590278335571809182613187306835983515652),(424,4501284810151336255514),(425,9002853380618328432788),(426,134152566751389),(427,9076897086833086128283),(438,490918750682685448),(442,9335106447525364908189),(449,1153060604975915181),(450,454917442998018089),(454,130307430523052),(456,45633893752854),(463,139103321890992),(464,80273342496835),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(482,25390246441303524251942918),(483,11953940561512800755716),(484,11953940565911115702276),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,125359158239381),(509,12027664488512367419398),(510,12027736546106405347334),(511,12027736550504854511622),(520,963883583378350214),(521,1035941177416278150),(522,1035945575865442438),(544,2662693),(546,15053020595190753755202),(548,923326993851793540),(550,117108055801989),(551,932334193106534532),(553,792726454290939941),(554,986377388634980484),(555,119989097627488584571437060),(556,119860593524899),(593,71939277553794800009076881),(601,53331481591825),(606,140754267390135),(617,123159329702032),(618,16980492519),(632,4501446953482488004629),(642,120960574849172),(646,1130537661654278292),(662,122060220711062),(665,1013428127551529110),(668,53332421533776),(678,1098998719897100436),(699,1135030266232471708),(702,1098995419684708530),(712,262472003637517751443241058334),(738,1013431976714641553),(744,213861857525859),(746,15436906723),(755,486444289657053225),(757,16779256046),(760,1062977070777794724),(763,131401304367238),(765,4501505510174121058354),(774,1076488417469587590),(780,125906229469331),(782,1026937826452086931),(784,16711999717),(793,140754200109225),(798,109408320004134),(803,53332622417937),(804,119989023840511190087385094),(805,32040334703960659788636198),(806,98531217785703672605704233),(816,307042378892567893171361120322),(820,138554371768492),(821,130307430383788),(822,138554371571884),(826,1648378493358686254),(830,131407076245678),(831,846776242526658633),(862,16980582615),(864,2040021),(883,463918595744276548),(887,136905708339429),(888,17181909224),(889,936835043887792261),(894,1382790498649648692285852684565661733483921458),(911,1153060608667254972),(913,135802303979668),(914,9482725463602595774642),(915,9150233644883486449693),(920,17181819102),(921,9298185943824139460677),(928,92918800089233),(931,1751936540138848260),(932,999886538987978899),(933,1769950938648330244),(934,1787965337157812228),(935,46732801245204),(936,1751958533056086060),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,7748447747163028619411),(941,16617276991650148049874006127336038407),(944,3350797),(947,3252501),(949,3318037),(950,3350805),(951,454910297179234340),(952,3252503),(954,1139534415213011140),(955,3350807),(957,3350811),(958,1182075624255299484123335678538351556589592583),(961,3318049),(962,3350817),(964,3219749),(965,3252517),(966,3285285),(968,3350821),(970,3252519),(971,3285287),(973,3350823),(974,1769972931565568044),(975,14757656497436332810258),(976,1783483730447679532),(977,14352044320389790793794),(978,1819512527466643500),(979,1842030525603495980),(980,14499618272979467206722),(981,14942340130748496445506),(982,563009330606284821),(983,3219773),(985,37480611392548597035008028),(987,3350845),(991,3350847),(992,9076798001593164652694),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,218259904036963),(1004,224307217989731),(1005,14610298737421724516418),(1006,216060880781411),(1007,222108194734179),(1011,1126035161671893072),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,900800198816596040),(1018,34088551628819),(1021,954843394345042004),(1024,1134987379439861884),(1025,963850593599782998),(1026,819735405523927094),(1027,1035908187637710950),(1028,1008886589873487968),(1031,657604719426961424),(1035,1031441426750709908),(1036,1053969318680035478),(1044,6375989296),(1052,120960709206197),(1053,810728206269186100),(1061,6641386365669414961182),(1064,8449599694789079015572),(1069,14429905043),(1070,711649014467035166),(1078,427889798859579414),(1081,135252481073318),(1083,66498779337645890406162580),(1085,623995532539951397781544075397),(1087,37782953658532082641051652),(1089,2072757),(1090,1153060607592603709),(1092,16712106216),(1094,14430134455),(1096,81367551852582),(1098,14462706763836066160646),(1100,9261364524271848161428),(1102,140752589652175),(1104,1744450652739608897727085804568580),(1106,8781695141208258961583),(1111,76171071275208273185276037),(1119,68725181620272),(1123,486444288650321940),(1131,97926681147474005497282564),(1134,1031445275377049801),(1135,9003042556542897651821),(1143,8275485591804491821769574339592196),(1146,125908377215123),(1147,73752924623199417563848764),(1149,69218862368687170989236274),(1151,2150098844208105591415719610859524),(1153,2150098844208105591415721020260358),(1154,70126147096801536703266948),(1155,73752887527039391577047177),(1156,53332152680479),(1157,1117012568181407864),(1158,807167736690847856388574085126),(1159,140754267521255),(1160,887309742778802308),(1162,1116972980930379896),(1164,1116993323036344440),(1171,14757827656764711616542),(1179,67792777973018993122619759036782362630),(1192,1010191112317737765581355597890),(1197,140213118500505720982149428001397092171780),(1205,56631426015279),(1207,1135006620221964316),(1209,463922444504809545),(1210,463924093772251215),(1211,779213455781740692),(1212,68726725189700),(1213,15101296848),(1214,108313439240333),(1215,118211594543302),(1216,463909248217432086),(1217,463922444504735766),(1218,140753462083795),(1219,66498963570875804693971084),(1220,51682885394454),(1221,9445872501804441968788),(1222,34088551882774),(1223,391847256133115935),(1224,1153060608667254997),(1225,5839167508),(1226,122060220809366),(1227,14430126239),(1228,954846142989500446),(1229,1108007568822427798),(1230,391859901523484703),(1231,549493036447842323),(1232,9002970490153102114949),(1233,959382182841196677),(1234,60480052568134),(1235,139104597278908),(1236,120960574963893),(1237,1139544861244620988),(1238,16980345013),(1239,15101313244),(1240,15101296799),(1241,6641503453764181721118),(1242,17247993976),(1243,9445552686847001804840),(1244,391858250309730311),(1245,12282380438),(1246,73753182891143743537709225),(1247,74357498236005668642955430),(1248,1040449725517078678),(1249,1108009217821393055),(1250,9003024534998502449353),(1251,1153060609204256956),(1252,999917328266346631),(1253,19949268407121976427069444),(1254,81919253839900),(1255,1053944579265732770),(1256,959379434061930644),(1257,30240126828564),(1258,756686656652083240),(1259,900801844728102964),(1260,139104663568468),(1261,262470492037476332793191841836),(1262,140754200461527),(1263,140754200461495),(1264,1103491867922202676),(1265,7933005284632488460420),(1266,1139548159779504309),(1267,123709488029846),(1268,100616656568455),(1269,86321730314376),(1270,16980025520),(1271,1765445692438200350),(1272,5192923329947815094563755007525026),(1273,1098981675453816980),(1274,1044947826982305928),(1275,1153060607593439420),(1276,83016819294246),(1277,127554691555464),(1278,16980492471),(1279,2535571103424878000936832075251758),(1280,9076798001592157913238),(1281,46733808001044),(1282,2040052),(1283,140752589553823),(1284,8560320698775009566884),(1285,9224371956933029240979),(1286,12147990664),(1287,83021986971678),(1288,968374537145335958),(1289,14429905059),(1290,140754468339869),(1291,74357940935342691024781490),(1292,110510986133649),(1293,1212425),(1294,13490110609),(1295,609136020754357694537387278470),(1296,1026937271662518356),(1298,9126993941),(1299,10537205893),(1300,8560320698775009263749),(1301,45633759518740),(1302,1153060609338491102),(1303,262468981064678267941168398340),(1304,16949685350642450149446969670903054340),(1305,623995532908949338447685451972),(1306,135255903944883),(1307,623992510520599813130888511621),(1308,32989040255012),(1309,11990861078954968186946),(1310,68726255222820),(1311,76473561146694288360972484),(1312,1098977826827305021),(1313,34088551882790),(1314,59380406591556),(1315,75566866777478066511241399),(1316,454892702644117542),(1317,8633900479797221671062),(1318,46734747541533),(1319,90713266470932),(1320,1026920778988101686),(1321,1115143439989502666448198445580239168839139332),(1322,6510157856),(1323,138000387637410),(1324,88255274414892394825711620),(1325,55531042127945),(1326,999901932285042838),(1327,1026930674592751688),(1328,8412616116498780954676),(1329,563017029469773901),(1330,8560329705973257527462),(1331,140754200338633),(1332,8634116660276118233255),(1333,1026919679476473908),(1334,1026913082406707240),(1335,53331213467656),(1336,12617851025),(1337,53331213467716),(1338,463901001477644326),(1339,68726725189652),(1340,563009333827764284),(1341,1053946228801650850),(1342,8389287996),(1343,68725181546556),(1344,454910296977907782),(1345,990912328638914717),(1346,68916630976875698041798824),(1347,109960827248721),(1348,1441853),(1349,499761),(1350,1126035162746544287),(1351,140754468913390),(1352,30240126844950),(1353,391851654179504150),(1354,136905574113481),(1355,8117414156583860076691),(1356,68723503702036),(1357,1031445275242299525),(1358,75566940623001156706558099),(1359,554659404659050865896937603208),(1360,936828446616682629),(1361,9933226007),(1362,139102651064477),(1363,4612172451171099025436),(1364,47834460495901),(1365,1228821),(1366,1114135),(1367,8389435452),(1368,562996686222671901),(1369,9999917138),(1370,53332622434333),(1371,8389607525),(1372,1108007568553975958),(1373,68727664451629),(1374,10067542025),(1375,117111478722729),(1376,135255903944891),(1377,113260906021007),(1378,13490266260),(1379,9003056068993060806820),(1380,1098996520874180756),(1381,59380406312996),(1382,8560329705973257527465),(1383,113260906135695),(1384,60480052420678),(1385,495452589698629654),(1386,1153050159615328401),(1387,1112523263144796356),(1388,17181941941),(1389,139103925887138),(1390,140754200477909),(1391,69823804902881143901438114),(1392,1153056756819361936),(1393,140753528750224),(1394,1040455223679312073),(1395,14429618323),(1396,1153058960070942935),(1397,90719708946482),(1398,103915996954748),(1399,1053946228331790493),(1400,1153058960070942879),(1401,1107994922022486151),(1402,99515734925349),(1403,56630419439654),(1404,16980418733),(1405,117112082825397),(1406,1368199),(1407,1053966022829768839),(1408,134152566751365),(1409,1153045214430601417),(1410,1153060607928934601),(1411,9076834012796655378600),(1412,13490167941),(1413,1053966020145070237),(1414,68727664844860),(1415,9076870067985173766183),(1416,9076838540034976899143),(1417,9445858993754741334194),(1418,68726255288356),(1419,1228933),(1420,40136737955848),(1421,17181302951),(1422,140753394696365),(1423,463918594066268167),(1424,9224218816401005338781),(1425,936859236700323909),(1426,12282380454),(1427,103366240837765),(1428,12282405014),(1429,9076843046387410083975),(1430,77380587570812985120686244),(1431,5030646720144626139966433471561894),(1432,124807187701924),(1433,124806717800596),(1434,8781690634858913120422),(1435,118211795779765),(1436,1153051811836035277),(1437,1071984270167023782),(1438,360328106927792145),(1439,2097213),(1440,1153056756819443887),(1441,17181876462),(1442,1040432131183132807),(1443,954842291477291049),(1444,463918595878494230),(1445,495452589698654246),(1446,1031423832416747653),(1447,140754267586671),(1448,1108016912255041711),(1449,60480052568102),(1450,123709488251030),(1451,963870386419851397),(1452,137455464071279),(1453,999899734335545494),(1454,56631627399206),(1455,463926292795432998),(1456,9445840982101185626274),(1457,959377233696587923),(1458,1134986279256465449),(1459,1540145),(1460,900799095143538729),(1461,1026899886588960809),(1462,16712106209),(1463,1139534415078768788),(1464,1130534910794539170),(1465,1139539361270186146),(1466,10067026002),(1467,14026637360),(1468,1135011022027219100),(1469,77380587633871627382128813),(1470,140752992002223),(1471,9002970490149545255045),(1472,1098995421160833157),(1473,12282224788),(1474,2150183033198643116711202311913476),(1475,77380587633871626778149068),(1476,12282405023),(1477,574473093641759578005508784260),(1478,9445840973305092604066),(1479,7896021713497137275014),(1480,125355601207437),(1481,32989040254996),(1482,99515802632276),(1483,959359089606967336),(1484,8486403092793753395252),(1485,119989355976491107170304004),(1486,122407650373614628820762655),(1487,7859263343234412232836),(1488,8117526758669507674244),(1489,5192923331761572835450359744471250),(1490,1139536065151541458),(1491,824251100920053800),(1492,824257697989820468),(1493,59378527240209),(1494,9445863491304236130466),(1495,140751918088351),(1496,454896551270432809),(1497,9003002017000365129797),(1498,563005482785480745),(1499,851249055828189225),(1500,125906632220841),(1501,792713258406576209),(1502,1098981675319574661),(1503,14315051745353585434628),(1504,68726725320740),(1505,53331213451272),(1506,90716488089668),(1507,846776242526658628),(1508,9445872512250003554485),(1509,9076766473646993752159),(1510,140754200223957),(1511,2150190453584585897409895756611588),(1512,140754468913374),(1513,91812442480676),(1514,91820294275113),(1515,1053944579265675409),(1516,15053020599039849799746),(1517,60479918178381),(1518,495452590638030889),(1519,53332421115935),(1520,1153058960070008927),(1521,876592),(1522,1031445275242807497),(1523,1116994974048518160),(1524,837769598127751184),(1525,13490380935),(1526,727939572700668332718904606726),(1527,140754468716759),(1528,999886538518175879),(1529,16980304031),(1530,887303695062114436),(1531,463924642386993193),(1532,7674777890300112208007),(1533,77380587633871627382005948),(1534,118211594543305),(1535,77380587624847383616520312),(1536,1139527817807634633),(1537,247725470047715335),(1538,16980558046),(1539,6510190624),(1540,876624),(1541,1153060607123661005),(1542,59380003897423),(1543,68726255534148),(1544,1107986125593673863),(1545,16912310332),(1546,14314948152665208881180),(1547,4612172435777533607964),(1548,8389435428),(1549,1432205708627492894),(1550,17614096554156082120650568836170743836),(1551,3910993503941141299230),(1552,16779256030),(1553,1024107),(1554,247723820579020822),(1555,8389099579),(1556,8389091357),(1557,137454927200471),(1558,1139531666433941652),(1559,139104597409980),(1560,1040453574143418569),(1561,7181475876),(1562,30239858483222),(1563,247725470584791078),(1564,1031427681311695017),(1565,8389009453),(1566,68726255427661),(1567,68726725320772),(1568,68726255394893),(1569,56631425687559),(1570,56631627227183),(1571,59380540940324),(1572,103915996545052),(1573,1139510221459947574),(1574,1135029716073283614),(1575,1432212305697161246),(1576,59380540940356),(1577,14966071369),(1579,134702322122836),(1580,9076870067985376272585),(1581,1004420926617862174),(1582,68726255132717),(1583,436892599463755784),(1584,12282224776),(1585,22542538678277),(1586,1026940575633997924),(1587,118209782390934),(1588,6308946005),(1589,5719862355572869688666277330173964),(1590,623995532539951397781544075412),(1591,579421832775745762476176982148),(1592,68725181653069),(1593,12064648055249806393410),(1594,8389353532),(1595,981902380337037398),(1596,135255903985886),(1597,968389382095954055),(1598,6107603012),(1599,73752887671172173986431108),(1600,70126110207819738898407560),(1601,9076834012796655354024),(1602,9076798001593164415123),(1603,247610980067397176060280905734),(1604,1004420928631373854),(1605,609131486839339345114072236073),(1606,1004420927825969182),(1607,118209782366367),(1608,13503503106795475697710),(1609,68726255386672),(1610,1126035161672704199),(1611,1008921229187940551),(1612,134153036538019),(1613,1130537659036631188),(1614,9076798001593969074199),(1615,815220258809487433),(1616,68726255427652),(1617,134152566628380),(1618,15053020599039849676832),(1619,7859209291242790887558),(1620,968391031363379333),(1621,8389492827),(1622,1040453574143320214),(1623,454893802491289620),(1624,609136625549358428175966994566),(1625,9002970490152766840979),(1626,12684599404),(1627,7564070402610823307400),(1628,8523395679379461947524),(1629,8117490733720443977873),(1630,7674638264415529607308),(1631,563005485335814217),(1632,91816133935174),(1633,463901001544548359),(1634,56631426162767),(1635,118210789040294),(1636,436893149621911583),(1637,14698602694),(1638,9076797952108765085734),(1639,1076486768202145926),(1640,122608969900183),(1641,981886983952621719),(1642,6510329929),(1643,7859218307238809895077),(1644,515044718975902386180072808580),(1645,37480611392548597236351004),(1646,1153045214564835529),(1647,122059146649735),(1648,1035950524204638342),(1649,7416347802642181816360),(1650,31133566525269388095316006),(1651,13490364549),(1652,16980385973),(1653,936859236700815493),(1654,64080447947945132453707920),(1655,14429905044),(1656,851279846649954332),(1657,1035941177416278153),(1658,1044961020786016365),(1659,55531914371117),(1660,127005875314838),(1661,16980582646),(1662,1108007568553951415),(1663,16980558062),(1664,53332622778400),(1665,9933299845),(1666,16711606440),(1667,463926291520200745),(1668,2072825),(1669,59380137852945),(1670,14966071376),(1671,7785431311700773118084),(1672,14429905062),(1673,609136020496080754009288392838),(1674,13490184327),(1675,10671497351),(1676,56631426146377),(1677,14429520007),(1678,436896998315253782),(1679,14295302277),(1680,14429888659),(1681,118207433212039),(1682,1212551),(1683,14429708436),(1684,247610980104290664207699984388),(1685,6509797393),(1686,9113515823514512384134),(1687,67102983830884043935842438),(1688,436900845800628241),(1689,53332153073695),(1690,959370086871089300),(1691,463922444504735782),(1692,135254829916271),(1693,9003074085041173471396),(1694,82473305383045),(1695,86321730297989),(1696,1108003720128938134),(1697,7859128219301800099880),(1698,131407076384942),(1699,252563344724350999821138575364),(1700,1153050158340219025),(1701,16980287645),(1702,11879170156),(1703,68726389776452),(1704,13490266262),(1705,1153050162366791837),(1706,1053945679381282961),(1707,3800484172986658922532),(1708,14610321265866765189166),(1709,140752387973295),(1710,55531042054164),(1711,52232909922324),(1712,1098999269653364869),(1713,11342684293),(1714,9002898420463094104198),(1715,140753462108319),(1716,1139534415078768836),(1717,1153043562142883990),(1718,53332152672285),(1719,139104060448981),(1720,53332622434321),(1721,140752589643931),(1722,117110136520868),(1723,118209782136967),(1724,13221560453),(1725,1044962122311262409),(1726,1031427680908943508),(1727,14430150815),(1728,1013430876867518665),(1729,81917643251765),(1730,118208171507848),(1731,135256373387430),(1732,140753462108367),(1733,140752589611216),(1734,7933032307332180639879),(1735,17181581519),(1736,1031423831812767891),(1737,981888634763567250),(1738,13490094213),(1739,55531176370249),(1740,122060220833975),(1741,1040449725517054102),(1742,55529833930793),(1743,1153060609203863725),(1744,139104060407965),(1745,1212439),(1746,81369699598406),(1747,1139545961628704990),(1748,9003056070092773687460),(1749,110512261218452),(1750,15101313232),(1751,1031423832416878740),(1752,1153045214564835473),(1753,1108003719927685270),(1754,1031424932129833108),(1755,1098995421161300116),(1756,11342610565),(1757,127008023134415),(1758,1153058410180968631),(1759,10537320581),(1760,131398552535110),(1761,562996686356914205),(1762,1013427027905642644),(1763,1108007568553951367),(1764,130307430326444),(1765,4612240016713468903485),(1766,616564870247980526487073112232),(1767,1652879341253935148),(1768,11342626951),(1769,14295416979),(1770,81917643235378),(1771,37783433345927345045078046),(1772,463901001544704022),(1773,1139528917520589001),(1774,67624126308374),(1775,13490110599),(1776,562979093835128852),(1777,1153060606586691772),(1778,8560329692229227577479),(1779,139103322226908),(1780,140754468716727),(1781,549493036112338997),(1782,33539064520742),(1783,562980193548083220),(1784,1031445275242733716),(1785,1031445275242733749),(1786,118209647952019),(1787,262474118076966323544475885574),(1788,140754200477877),(1789,1108007568822427783),(1790,98967322140813),(1791,4746640986166338136201148935602228),(1792,122602056712224),(1793,137454927200439),(1794,1062977070777794597),(1795,8523301078498788278405),(1796,423386197419933718),(1797,981901280825409620),(1798,495452590168531017),(1799,954849442665644116),(1800,495452590638293065),(1801,127005875388582),(1802,47834460635158),(1803,1071984270166999238),(1804,589329584920792348176835461254),(1805,1008927271132332084),(1806,15089819494550180372486),(1807,8634089656273023344775),(1808,423386197889835030),(1809,87421107634311),(1810,436900845800644625),(1811,73752924623204367514050724),(1812,73752924623204365970473093),(1813,8265145769249180598430),(1814,1837536825943253050),(1815,68723033915437),(1816,16040902799),(1817,391858251249369095),(1818,2069053397503233977329353310126084),(1819,140212952286131782259967586644992033177606),(1820,125906229543045),(1821,9224480053210831798294),(1822,16980435166),(1823,454917444139032612),(1824,1843388),(1825,1134975279442591774),(1826,954862087519248519),(1828,127005875388591),(1829,5192923331761572794916313897599148),(1830,1031442526463664276),(1831,140754200223925),(1832,17180778591),(1833,1067469673342738564),(1834,9261373532570748764310),(1835,9076870063036634284182),(1836,2040040),(1837,262472306053458110236139733022),(1838,1108009217821393094),(1839,55530907869257),(1840,604181237950603219490953248902),(1841,999919528229519510),(1842,2028451434957629088536018175442948),(1843,47832447107091),(1844,1648378493358686247),(1845,19949194611137382822494212),(1846,391859902127611912),(1847,10773348927599706152964),(1848,12147892357),(1849,1044949476249747601),(1850,53331682893841),(1851,53331213131793),(1852,5111771404078734273024585582575749),(1853,981897982155816976),(1854,436900845800644637),(1855,436896997509955615),(1856,1044962120431952038),(1857,1126035162276806831),(1858,1008893737839919200),(1859,959376683940782227),(1860,215421516141055859897210675204),(1861,2535571103424693533494445711982598),(1862,5369094183),(1863,127005875388585),(1864,68726255165481),(1865,84023517582450822507380754),(1866,122060220211335),(1867,15053002574194771812358),(1868,8634089656273022886021),(1869,2150158273491421285300415744196626),(1870,147019596829555599771721415410340885545004),(1871,1116979029250982008),(1872,252559716987521837668862312452),(1873,262463237744553761983627837444),(1874,963880277930328145),(1875,792726454291169425),(1876,9298059812248247607377),(1877,2150158272886700134584118252052486),(1878,21763099804354644795244548),(1879,2028404386586195586886435954900998),(1880,60479649685552),(1881,1008926177124515936),(1882,262470492037476332790507159556),(1883,1114133),(1884,17614299425298071924046803258659323908),(1885,495452587550883862),(1886,454892702778335252),(1887,144296839210555928168030771995941166981159),(1888,441397847553171506),(1889,122060220301447),(1890,70729023415463032382406789),(1891,17181810861),(1893,8560329705974398263431),(1894,19949194611138482535448580),(1895,119687567288493311217205314),(1896,562996686692458525),(1897,17614096571487847391846150224063021060),(1898,262470492369558262365773381661),(1899,120960574890117),(1900,86321730224261),(1901,7248404551),(1902,454892702644117512),(1903,117111143178419),(1904,14295728309),(1905,423386199232012307),(1906,13355778183),(1907,9999933525),(1908,2150187984958800258232302042628102),(1909,74357498236005667501957255),(1910,3800484189480675614761),(1911,26391030702085),(1912,463901001410486280),(1913,463904850171043881),(1914,7181320242),(1915,970198124271480909209272590962759206715932678),(1916,37783433345927345514856478),(1917,1319612968828518444),(1919,262460819671553603842240454660),(1920,122060220711071),(1921,2251609940426824538008949281472556),(1922,486445391383273513),(1923,563006585048571945),(1924,108902321440319556095613549205903391113220),(1925,76170591772482038597779605),(1926,14295474326),(1927,3800466168484962107431),(1928,10067517575),(1929,1035941177416278159),(1930,140754267521207),(1931,43984693362735),(1932,9003074083391570214949),(1933,68723436593188),(1934,262474119626695511910847709250),(1935,463926292795170823),(1936,17613609726801645310645872814238875652),(1937,2150183035919168982243682177048642),(1938,68726724976693),(1939,20771378196846996932004104412875571244),(1940,7382630445),(1941,454907547997511750),(1942,262474118076930293647676858374),(1943,8389607501),(1944,77380587507740042429464604),(1945,2535603289865899420818481357373484),(1946,436896998315450399),(1947,99516809379901),(1948,1139514621787815964),(1949,40135328849937),(1950,8707894637619850805385),(1951,1843376),(1952,3800452665382795665449),(1953,905316437860999221),(1954,9039976579837755703462),(1955,140754468847799),(1956,1783483730447704105),(1957,17613731421257453758138504710075760644),(1958,68726724976669),(1960,144294679154188313281223648958407906746374),(1961,16980492510),(1963,76473007717346079250292900),(1965,247724370938896420),(1966,382836208453361669),(1968,14610298722576975142956),(1969,3615931166055800913958),(1970,8389492787),(1971,563009331210412070),(1972,815247201072742524),(1973,9224480044422792470678),(1974,144294679154210597713161860815333819146261),(1977,1010191112170163809142515974192),(1978,144296340851469559562846092341902112448533),(1979,16980361399),(1981,238715522013962260),(1982,1108016365116514454),(1983,140752589349023),(1984,16510279843),(1985,1134975282261180444),(1986,75319768064038),(1987,91818415226921),(1989,391858252256043027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20023d8c0591a59 0x2ca409d87e1828a 0x257c47982f7169a 0x1df475a47eb91b6) (w 0x71a4a2c58b0b1a 0x71e071878f0f32 0x25145ce877d170a 0x258e2c5858d004a)) (q (w 0x13644e58ef70a39 0x34a4511c025037a 0x34b66f488c298ab 0x1fac6f4c7391896) (w 0x288a3f5c0f50afe 0xed43be87ab038e 0x71e0de84d9004a 0x391e01281bd170a))) (q (q (w 0xbd46da81dd1371 0x9a477a895901ca 0x215a6dac0f5037a 0x31a25c1c8c31706) (w 0x1fae4c980730fd6 0x15fc764cf771185 0x1fac2c38e431106 0x1fd23f5c07318d2)) (q (w 0x8412347f58256 0x3bde7338757004e 0x351e0128e9b1a8d 0x23242e484bf1bfd) (w 0x155441a80f91d36 0x23546f385650ad2 0xe0441a4dff8076 0x233c6ff84f29dfb)))) (q (q (q (w 0x37fe39c81bd09b2 0x3943fa83890df9 0x162c2c68945170a 0x1bf601281310a3a) (w 0xdec19086ad1809 0x4c428e8dff0d92 0x264c07a858b09b2 0x2ac0654dff8afe)) (q (w 0x20b45b280e114a6 0x594265880100ca 0x24ac67385c91a4a 0x1bf422e83b508c6) (w 0x163407a857f004a 0x25b426c81310a3a 0x255427988db0e7e 0x264c0de84d91bfe))) (q (q (w 0x32e0228a588157 0x32c28e46fd8422 0x1e243a581330422 0x1f2c10983fc8197) (w 0x1e443e186fd1dee 0x10f422188ef078e 0x1f2e3278f188f23 0xacc477c66f0e61)) (q (w 0x3d241b6868894a7 0xbc41058e690f42 0x1f643c3869b14b2 0x106c3ab874d0e8e) (w 0x14ec3c883f10832 0x1f8c3fb858f0886 0xdb60de84d90196 0x3cc436c837b11a5))))) (q (q (q (q (w 0x15fc1b680f917a2 0x249a1b6c739004a 0x2d2473380050f22 0x145c1b6821307f2) (w 0xdb601281bd09b2 0x7c414482870311 0x1bc0e48f490486 0x1a6c178832914b2)) (q (w 0x10f429d853d1a52 0x1f643c3858f0886 0x1d343a3877f0fc6 0x4cc74480cb0eae) (w 0xdb428e8a5301c6 0x942bf81bd09b2 0x2af473641c98e72 0x49c0718d290513))) (q (q (w 0x10ec243875b0a3a 0x3d40de84d90392 0xec13f41c9804a 0xdb601d8a3684ff) (w 0xdd2344c03b1031 0xec51943758076 0x249e01d8a7a9033 0x2dca519c03b15dd)) (q (w 0xec56a4a378076 0x3601d800c94f7 0x2f5a4f8c03b13e1 0xec0094ad58076) (w 0x5e01d80168027 0x2b6a577c03b15fd 0xec6374adb8076 0x2dce01d8d5495ff)))) (q (q (q (w 0x354a5ebc03b1a91 0xec5854c6f8076 0x352601d8dcc9617 0x387a4e7c03b139d) (w 0xec74c4d538076 0x373601d8ec49aab 0x292a534c03b14d1 0x1e2c7a4403b8076)) (q (w 0x38cc37e864d05e2 0x32c6a38e9b0f9a 0x13ca37ec02509b2 0x264c05584d90392) (w 0x31a403987090fd6 0x292e178869a8393 0x234a6ffc2f11ec5 0x313c34d4e1f9c7a))) (q (q (w 0x1cc4418e1e989f 0x3ab2736cc690afe 0x111422e83b51cea 0x31a40e485810b0a) (w 0x1e1c52c8ef71cd6 0x6f47338b1f0e8e 0x1fac012821300e6 0x38dc15941c98e12)) (q (w 0x2c7c0e4843f0c82 0x6f473682131cce 0x136427987090fd6 0x3b020e4c4d909ea) (w 0x188c40c443f85e2 0xecc22d83b51256 0x1fd271bc5d30d9a 0x1d5c10580e5189e)))))) (q (q (q (q (q (w 0x313e3df80251dee 0x111476787d70efa 0x39b62c085850b0e 0x236c4af8e3712cd) (w 0x313c74b851c9c6f 0x1a3c0c18e331d12 0x298c38a85bf0d26 0x11741da84611c6e)) (q (w 0x7240de807309b2 0x9463485850b0e 0x3a5e611896c9c6f 0x31a426c8e371cd9) (w 0x72474b81bd00e6 0x30ec1438bec9c6f 0x1ebc3cd836b04ca 0x14741fe87cd0faa))) (q (q (w 0x7c2132c1bd1d9a 0x41414387690f1a 0x60c13280031372 0x298c38a85bf0df2) (w 0x71c723845d08c2 0x136474b8e370fd6 0x16142c381c900e6 0x71e0128c690b02)) (q (w 0x7c23b4c14102b5 0x39a4330479b8516 0x13640e384f28f5f 0x1a6c1a4879e838f) (w 0x1e6c3c3878d0ba2 0x391c29d8cab18ea 0xc01287eb1846 0x31a4039875b1372)))) (q (q (q (w 0x106c71a478d89b2 0x38c072851d0d36 0x9403984d91446 0x1f0c2e8869a8837) (w 0x106c73283c701ca 0x31a426c8e470a76 0x1e3401281bd00e6 0x6f407189ca8837)) (q (w 0x23546da88ec8ba3 0x106c2e8886c8f3f 0x943cf8c690f1a 0x296220dc4d900e6) (w 0x1474024878d8082 0x1f564dc8e6f0c9a 0x1744511c3fd0a39 0x1f943c487d10faa))) (q (q (w 0x10f41da858f0fc6 0x31a426c841b0876 0x6b220dc02500e6 0x1c540c0c1810306) (w 0x4147a68751055a 0x1e1c3c782810ed6 0x11c0268a590492 0x26e4097851d008a)) (q (w 0xb3406640478006 0x28c43a68f4d1d5a 0x38c0d181a71d9a 0x99438a41a7837a) (w 0x1f343ee869b0df2 0x351c1fe80f901ca 0x118c02381a70a3a 0x258c22e83b508c2))))) (q (q (q (q (w 0x1e7c20d858d0b16 0x31a40de84d9004a 0x11e03981c70fd6 0x1a1433a82cf0d19) (w 0x136402384f2834f 0x14741f88790808f 0x31a426c81330efa 0x90a0d6c1bd00e6)) (q (w 0x107c7a481a70f36 0xbc4039832914b2 0x1c4c145828484cb 0x296410587a506d2) (w 0xbc4132851d190e 0x11143c3853b0d36 0x1d1c3a98d290fb2 0x31a40d687570e9a))) (q (q (w 0x6f403980cb0fee 0x49c144426589b2 0x121c3ad851d1a52 0x1cc26c80f904ca) (w 0x11c07a8c69037a 0xd1c3884265804a 0x1a6c3ec87bf071e 0x1fd41058e5b0a76)) (q (w 0x6b473580e51cce 0x994744851d090e 0x6f40398c6909b2 0x308c0128047038e) (w 0xe6433c8aec835b 0x259c4aa873f0e62 0x1cc0d688db04cb 0x71c0e48c690afe)))) (q (q (q (w 0x1f443ea8c4e835b 0x1f943f487890fba 0xa16012858f0fc6 0xa12144c1391001) (w 0x6b421d843d076a 0x6f40398c6909b2 0x1a2a0d6c047038e 0xb04493428585aa)) (q (w 0xb3639f8399073a 0xa143d243298e62 0x1064734820b0712 0x2e143fe8e670fea) (w 0x940de8b9d128a 0x31a4039858b0b1a 0x11c0d681310a3a 0x1b34520428589b2))) (q (q (w 0x3bd44ac871305d2 0x106e31f864511aa 0x6f455380f90df9 0x4c428e858b0b1a) (w 0x106c142846108ba 0x31a40e381ad0156 0x136403980f5008e 0x2ae37c8a4a808f)) (q (w 0x11e26c804709e5 0x2e143ab83ef0615 0x60c38a41ad888a 0x6b422e84610b7e) (w 0x16042c281bd01f2 0x1364279802518d2 0x2d240718104835b 0x6f42228b850eda))))))) (q (q (q (q (q (q (w 0x118455341c7804a 0x6b60d681c708ba 0x7740e3c2cb0485 0x6b2142c31d072a) (w 0x1cc26c84f30836 0x16042c2804701ea 0xb6406641ad98d2 0x118c0578ead0386)) (q (w 0xaa452c845d076a 0x1d8c3c384f3088a 0x39ac3a3875715da 0x2c7c63182850196) (w 0x25b446d82131cce 0x16142c081ad0fd6 0x1cc63484d90b0e 0x11c07a81c9037a))) (q (q (w 0xa141ad8c74815f 0x33410a8c54819b 0x6f40398c691cb6 0x13cc07f80f901ea) (w 0x1e3428e40cd89b2 0x1e243a583f9042a 0x163c21e80cc835b 0x3fc0d687e318d2)) (q (w 0x136403981bd01f2 0x1d6c2e8851c819b 0x11a0d6c43b090e 0x13cc0d680af019a) (w 0x1364634807301fe 0x6b671881ba819b 0x50439f81c98e62 0x33446788c310ae)))) (q (q (q (w 0x17e4634857f00e6 0x320a066c0af008e 0x85617b86dd1682 0x1e2c3a681f11371) (w 0x136445f8c3b1e92 0x11847a681bd00e6 0x6f403980cd12c6 0x13cc07f80f918d2)) (q (w 0xde44f940cd89b2 0xca20f8c8e71086 0x328c0f882858e7e 0x2c1a0f8c2d30d9a) (w 0x1b7425e839d0d66 0x7c446788c30e7e 0x31a42bf8073019a 0x11c2fc80f50472))) (q (q (w 0x19cc1c740cd815e 0x181c34b8c29065a 0x163a0f8c2130566 0x7c424383ef0f22) (w 0x32c3f187b9015e 0x318c73584f318d2 0x399c58f8073037a 0x136406680470426)) (q (w 0x6ac1a68f08815f 0x147422e8463034a 0x4c44a283331692 0x318c7358c6909b2) (w 0x399c58f8073037a 0x33427980af0426 0x136420d804709b2 0x2962057c0f500e6))))) (q (q (q (q (w 0x2c7c3a387871436 0x1fac1098e6718c6 0x1cc07a8047015e 0x1cfc6374047837a) (w 0x32e006883a815f 0x1eba023c0471325 0x6ea066c7fd0426 0x50419c833d0f62)) (q (w 0x1b341aa41ab85ee 0x6f40978ecc83e3 0x25b43d580cc85a7 0x77418e8b82819b) (w 0x368c28e8045048a 0xda44ed820d059e 0x83607a81bd06b6 0x2aba122cb251009))) (q (q (w 0x3b3c3a68c29041a 0x6f42c385850b02 0x2f0457a8714841b 0x1474156864c869b) (w 0x2b478f812f0302 0x396c4ed87cf0e9a 0xbd434d40ad8fb6 0x32ac2ef85d91372)) (q (w 0x2b438a412f8a76 0x1d344dc81e10bbe 0x1a12056cc290fb6 0x14742e889b90bbe) (w 0x121c241848b0b1a 0x1cc106812f015a 0x3fc07c8c69037a 0x13cc0238a5b187a)))) (q (q (q (w 0xdaa056cc2909b2 0x1be4557812f99ee 0x147477485cf0d36 0x41400180e301ca) (w 0x3b3c22287670f6e 0x13cc1e183bb0782 0x1cc26c85850b02 0x2b40238c69037a)) (q (w 0x3afc62282428303 0x14742438ee913b6 0x177c32e89b91d9a 0x31d438887150df2) (w 0x30f40de807318d2 0x136427983c314b6 0x1be4097420d808e 0x3ba42e7869b025f))) (q (q (w 0x1474082800301ca 0x111416987670f6e 0xb4e0de8e5b0fb6 0x26e434d80e51cd5) (w 0x14ec65585df0bb2 0x4bc38642f5837a 0x1dac2ee85df0f6a 0x38c2e881051372)) (q (w 0xb4c243858d0a3a 0x31a4039820d05ea 0x296c61e8181015a 0x11c26c84f30786) (w 0x194453c40ad9326 0x6060208248825f 0x2b2106c7511829 0xd1c38940ad9846)))))) (q (q (q (q (q (w 0x1efc627838f0bb2 0x3ba449b858b0a76 0x399c3fa820b0426 0x13d461e81bd0006) (w 0x11c05684f314b6 0xb4e634848709b2 0xccc0f08f610491 0x8444dc804505e2)) (q (w 0x41473587671c66 0xf0c744851d05a6 0x1cc26c84f509e6 0x41602380ad037a) (w 0xb4e4ed83891cb5 0xbd67a58f5b0f41 0x1d342ec865d0156 0x1d3417a441b837a))) (q (q (w 0xda438942f5837a 0x178c17a868f087b 0xbd64dc841b1e9a 0x30f42ef8cab0fb5) (w 0x3fc17a81bd0e9a 0x296c27984f501f2 0x2b402384d9020a 0x3c241568f668837)) (q (w 0x123438a8183030e 0x1e84105841b0906 0x78463481bd0e9a 0xbd42ef85dd0156) (w 0x296c27a80f901fe 0x2b408284d909e6 0x3d947194187808e 0x3fc17a85df030e)))) (q (q (q (w 0x13d452d84f301f2 0x11c05684d9020a 0x1c4c07a8f36815b 0x235461981dd09ea) (w 0x1364056863f0c8a 0x2f22056c04700e6 0x3014764837b0e72 0x4162bf85871c86)) (q (w 0x3e40828de91f05 0x1cc26c84f501ea 0x2b42eb8c690afe 0xdec18e4105808e) (w 0x1d3476489b903ba 0x6f42c38ecf1c86 0x312c42541878afe 0x2df44b342f59c86))) (q (q (w 0x106e6258f6911e6 0x1cfc20d8d2d11b5 0x26e478f81dd0696 0x16342c587db0e9a) (w 0x61c2bf81bd05ea 0x31a41e183c1020a 0x3d4056804700e6 0x136427984d909ea)) (q (w 0x4ac4ad8a22820b 0xab43d241878006 0xbc419981e10c9a 0x8444dc8f1f0a3a) (w 0x61c3a681331c66 0x160476787ab0f9e 0x1ce44b741878b0a 0x236a17acc490732))))) (q (q (q (q (w 0x84c17a834b9c3e 0xbd62bf8e6701f2 0x84c6ff8c1b19c9 0x99220dc5cf17ba) (w 0x136420d834b1106 0x162c3ed42658afe 0x6f43dd82650b1a 0x1ee4132434b8782)) (q (w 0xab4169879d0b16 0xccc0f084870c9a 0x26e478f851d05e2 0x1d340998e330422) (w 0x61c17a834b0f9e 0x13cc1e081bd0786 0x11c26c84f514b6 0x31a403980ad020a))) (q (q (w 0x41676488da808f 0x61e00680171009 0x201a132c0171001 0xbc600680170026) (w 0x25b4039888311a9 0x7b2023c0ad008e 0x194460c8715050e 0xe6416d8aec80e7)) (q (w 0x306432887ac815b 0x3b3c3c5807283db 0xbd627983c30782 0xc140de84d91c86) (w 0xbd4460434b808e 0xc140de804709b2 0x1d3458f896685eb 0x97407c8209044a)))) (q (q (q (w 0x3da418e82db1892 0x4e409f880103ee 0x21c4495808f02be 0xf04767878b00e6) (w 0x3d452d84f30786 0xd2c18281bd09b2 0xbd64c9804705ea 0xd2e43a8285116d)) (q (w 0x2b21a6c6510699 0xd344aa8f3f0e7e 0x11c17a8ee70696 0x7b445440ad8afe) (w 0x38ca0f6c0471182 0x1eb403942f585d6 0x23ca039c6511832 0x23c0ad814105ea))) (q (q (w 0x236c438892b1c3a 0x3b3c222878b00e6 0x296c27983c30782 0x6f402384d903da) (w 0x3d42c08585015a 0x31bc41940739326 0x22dc454873f0202 0x120c60641ed90ea)) (q (w 0x106e3288cab1cb6 0xf0420d8ac51255 0x7b40de8a5b09e6 0x2b42bf804709b2) (w 0x1ce4c980f500e6 0x2b624384830841 0xd320f6c0470695 0x229c194434b81ea)))))))) (q (q (q (q (q (q (q (w 0xca61a589550e7e 0xe7416d89270731 0xca619489928697 0x387458582f51155) (w 0x13d452684451066 0x230445b88a9187a 0x6f402384d910ea 0x118e52d87f28837)) (q (w 0x291438a830d14c1 0x3d456286511782 0x24aa2ecc9930bae 0x13d407a8ac514b6) (w 0xca420d84d90bb2 0x161c2c6858b0afe 0x301c75c407380e6 0x305a194c3a30b7e))) (q (q (w 0x1a1461d82af0306 0x2e1443f88bf0e2a 0x83220dc0250746 0x11844ff45d98df2) (w 0x1c4438a82a90df2 0x32a2eec35b1466 0x1772326c0170026 0x2c9a37ec35b18ea)) (q (w 0x14743f78ed519e2 0x59469281270272 0xca42db841b02be 0x161c2c2858110aa) (w 0x6f42bf830503da 0x13d4279802501ea 0x10920f6c4d9008e 0x3a6c0e2806780ce)))) (q (q (q (w 0x3dcc5c287851c3a 0x40401281bd117e 0x1d465b3871381f6 0x160437e83290b6e) (w 0x21d40de85870b0a 0x40441984f3004a 0x1bf602384d909ea 0x1a6c3ef82170c11)) (q (w 0x1a1c694870b0832 0x19bc16588bf0d16 0xd6c3a987310736 0x1d4c757835f0f4a) (w 0x22ac17582f51c5e 0x1bf445b873f1616 0x22a408080fb1066 0x13d4279802503da))) (q (q (w 0x11c26c88751182 0x7b60de80730afe 0x7640ea8daf112d 0x1fc46b188448dfb) (w 0x106c09c813f1daa 0x13cc0de895f10ce 0x106e26c81270a3a 0x1ab4359864f0fcd)) (q (w 0x1b3459983230bea 0x16dc0af841b03f2 0x13cc1d980250652 0x13642c385850b02) (w 0x106e07a83050afe 0xd6c27983b311ed 0x7e43668d7d1666 0x136420d894b12aa))))) (q (q (q (q (w 0x15fc07a86fd050a 0x1ab42fb8e3a850b 0x6e41ac8127027e 0x273c52b816d036e) (w 0xe5416d82e505c2 0x4e4041883a8837 0x215c0af81651a4a 0xb2c38946fd81ea)) (q (w 0x136420d8395109e 0x1d44438475b8202 0x13cc01283290eb6 0xb440e2475189b2) (w 0x11144ed87850eb7 0x1c5461d86f908c2 0xca40de87130e22 0x40426c84f3004a))) (q (q (w 0x1dae0a0803a8ec7 0x387475782811ee5 0x136417582f5061e 0x23ca3b6c0fb008e) (w 0x213c1be876d0ed6 0x1d441ad876310e2 0x40426c84f3037a 0x1c4c54587628ea3)) (q (w 0x5400580111002 0xca42db86fd0ea2 0x16142c084f3004a 0xa142bf84d90b0e) (w 0x20a2194c07303da 0x6f472d839d0596 0x20d237ec8cf0e7e 0x16344ce85dd1daa)))) (q (q (q (w 0x14ec25e88c30dfa 0x29fc38883b50dea 0x2b141cc88c906b6 0x236c43c88cf0e7e) (w 0x210a2eec1bd0afe 0xe6439f88650836 0x396c2438da48837 0x1c4438a853b08c2)) (q (w 0x106c1ad81bd09e6 0x213a20dc4d90afe 0x15fc20d8955015e 0x106e5448714815f) (w 0x3db47ba887f0596 0x163408184d909e6 0x3db4279453b8b16 0x162c29d8ac51256))) (q (q (w 0x6f426c80af0b1a 0xa1419485dd0202 0x2be0f680f500e6 0xbd47178b3f1d5d) (w 0x2c9439f880505d6 0x440eb88931002 0x2bc00a81d90016 0xa1419485dd01f6)) (q (w 0x6f4039804709b2 0x1092039c0f503da 0x75c12240af8082 0x540ec800b0022) (w 0x1ce039899283db 0x9163c0875b0f41 0x2542142cf390731 0xe52194c2f51c3a)))))) (q (q (q (q (q (w 0x2b64454453b939e 0xf041fc84451c3a 0x19bc27988bb134a 0x136460287310db2) (w 0x1ce40de857f008e 0x273a1e0c5810b0a 0x326419089ed05f2 0x273a2eec6c906f6)) (q (w 0x1bf61ce839906e6 0xa12389c73910f2 0x177438981010652 0x6f426c80f50782) (w 0x1cc39c86ff097a 0x264c2c085850afe 0x3400b87ee850b 0x155425f8d530653))) (q (q (w 0x22c46f38b050b92 0x11c26c88b714b6 0x1d464e7839c8783 0x118a37ec7390df9) (w 0x540058011158a 0x1bf2231c0f50dfa 0x118c27a475b83da 0x1ce426c82850782)) (q (w 0x1a12142c57f00e6 0x1d5c7678bd908c2 0x22a407d82f50e9a 0x13d4279802515b2) (w 0x136445587310cde 0x1bfc25e81bd008e 0xf062c0857f0e72 0xe62231cee70bb9)))) (q (q (q (w 0x4400c87638702 0x1ce437e80150016 0xf0423187131552 0x15a44d343c180e6) (w 0x40441984638702 0x1cc427a82cd1152 0x21d445c88b70d8a 0x1dae39c804709b2)) (q (w 0x225c00c86c508c5 0x5400580111126 0x13d438981010dfa 0xa141e0876b1106) (w 0x1ce039857f09b2 0x27c45dc87031c95 0xe7c16d8383139e 0x6ea142c6c906f6))) (q (q (w 0xf205ec13f017a 0x1a4c187403d812a 0xe7e3128da88707 0x996006801304c9) (w 0x14721e0c3830e21 0x1b640e4446387e2 0x1b6474141c9971a 0x1db647786848ed7)) (q (w 0x118a0e4cd6b0391 0x1cfc1a544638266 0xe641b887508efb 0x27a23a8c73f06e3) (w 0x44c4044785828a 0x7b456d478b8212 0x1e4644986fc8f1b 0x1e7e36e8f810ea1))))) (q (q (q (q (w 0x1eb64608f771155 0x62039c07318d1 0x1ebe00680170026 0x20c4118619101d) (w 0x23ca3d8c0790112 0x1e2c0af47b78fc2 0x1f4623083c68f7f 0xca23eac6c51355)) (q (w 0x4c0c343298026 0x1f86339868a830f 0x8723f2c6b71599 0x399c3fa87e78562) (w 0x14ee0b6853a8fd3 0xb9405347eb832e 0x1fac0c9839508f2 0x1d0c142453b8a76))) (q (q (w 0x3ae07581b6850b 0x2ee431889cf04c5 0x1e471147eb83f2 0x1b2464c82849097) (w 0x220e1de8ed2850b 0xfc428e80410845 0x23de145830e917f 0x258249bc7950fb5)) (q (w 0x190410482290c0a 0x2acc2ee49458c86 0x22f426c8c2312da 0x177603988d5008e) (w 0x11c45e89451649 0x1a6c17482eb11da 0x13642ee86430c8a 0xbac77a404780e6)))) (q (q (q (w 0x177645785f080e7 0x186a457c57f16b1 0x38c40dc49458b9a 0x4e409f891492a3) (w 0x258e68e886e92b7 0x9fa4b7c5a91215 0x102c640499d8cca 0x1e440049ab8c56)) (q (w 0x1d3476749b98106 0x27b6772841493d3 0x27c65c38b390e31 0x394a4f9c2810d0d) (w 0xe62f985ef0072 0x181250dc2a904fd 0x28c63398a23842e 0x20ea4ffc65713fd))) (q (q (w 0x159c00b4a418272 0x18bc4444a4b8aae 0x2e2c13048898d7e 0x2c24074883a94b3) (w 0x298e7468ea094c3 0x29e62ca859f1215 0x15d24b7c5b112dd 0x2cc401c4aa78a82)) (q (w 0x10140094acd9afa 0x15542b2864c95eb 0xa2609f8288960f 0x10d421c848f0829) (w 0x2cce1d98cf4963f 0x1cd251ace311469 0x17c259cc1bb1c62 0x2d0631881fb07aa))))))) (q (q (q (q (q (q (w 0x2a6251aca350375 0x2bcc1d64b5981ea 0x8de15e823695e7 0x10ca15ec2090661) (w 0x18bc3774b7d8936 0xb9431282628ddf 0x2e2e1588c1e9707 0x1e0c3d24b8d8662)) (q (w 0x24342dc4bc9838a 0x2bc436c8950921b 0x363c48587051ae6 0x1cc42e385c908d6) (w 0x165448549518b46 0x18bc35f8dbc97bb 0x18a631486f097db 0x1baa606c3bb09ed))) (q (q (w 0x3082317c62f0d7e 0x1bae16d85eb1a8a 0xfe61fc83f51d69 0x7ba60ac2191d45) (w 0x15944854c179df6 0x104430f4c1b8aaa 0x254c58289289867 0x312e2b882a49893)) (q (w 0x1eca627c6771459 0x18cc4914c55850e 0x16a42d8818698d3 0x320e0ee85f29903) (w 0x178a643c2cb0495 0x19e43964ca383ca 0xe044238831146e 0x1bc5374ce58dfe)))) (q (q (q (w 0x1cb424e8bd099e3 0x2c743354cf58dfe 0x220e1d18882963b 0x240a68ec2c50671) (w 0x22144634d2d9ef6 0xb1433e4885862a 0x351e14d82029a8b 0x9fa6b1c57f0681)) (q (w 0x1e344784d738176 0x369611889149b47 0x16e26d4c0851db1 0x17430d4daf8956) (w 0x27ec4e782609b6b 0x36f633c84d493f7 0x27ea6f4c6790c2d 0x19f24fdc08f14d2))) (q (q (w 0x4045c94e238582 0x38de03782489c6b 0x1fca6decdbd146d 0x390e00b800d0026) (w 0x37a20fcc1f91599 0x29a636c827f14d2 0x26aa51fc3cd147d 0xa6c2f749ab80fa)) (q (w 0x37a633e8a8e959b 0x2672723ca191045 0x15c438c47038e06 0x16c4721499d8cc6) (w 0x16a41944e4b8b52 0x39ae02585d09ca7 0x1c7a5c3c46d170d 0xdd61ba871d0e06))))) (q (q (q (q (w 0x1c62381ccf51bd1 0x19e44524b87970e 0x37a652e827e914b 0x380a736c6711e05) (w 0x171a0d6c141035a 0x77c1874bdd97ba 0x5ee2a5817a9cdf 0x30ca741c0690491)) (q (w 0x2ee05f80bb058e 0x383a5fac03517e9 0x16947314c33822e 0x316636f8c589c1f) (w 0x2bc271cc2f71c71 0x1b144ce4af18e7e 0x28be1d38a2e933b 0x2802694c3a31a51))) (q (q (w 0x6f47564a018dc6 0x272e0de89ca9cc7 0x1e32744c1bd1d99 0x1ce4672478d864e) (w 0x27ee31589fa99cb 0x39821bac6c506e9 0x2c6e64e618d9e 0xe8e1d18b849b9b)) (q (w 0x3c8a5c2c3a51dd1 0x1ce43b143a98752 0x27fe31f89fe8ec7 0x25421fcc3a507f1) (w 0x1b340fc49518e7e 0x39b63208e6c83f3 0x29d205dc2c30175 0xc3f44a75842e)))) (q (q (q (w 0x1fa60f28d568007 0x39926abc3f11ea1 0x245c0664e65945e 0xa161bd8284819b) (w 0xea274cc3671da1 0xe946ab43a98c86 0x3a2e31f8e8a9aaf 0x3ad274dc48f0c29)) (q (w 0x27c2756c4af00da 0x1c6a75cc7010aaa 0x1acc1a14b1d963a 0x3ab42114ebf8d4e) (w 0x2fec4e34ead8842 0x16c433b84a297f7 0x90c00f8e628947 0x313e36c8c4e9d83))) (q (q (w 0x19d244ac79d1129 0x5bc0db4dcf9b9e 0x5941f2843282df 0x2f7644e8bdc87cb) (w 0x306c762c59f19b9 0x1cdc4948c4917ba 0x404464473792a6 0x4044234bdd907a)) (q (w 0x2bbc00b80ca9837 0x1adc19e40cb8b2a 0x102c1d64c498d52 0x1adc17e8a689d93) (w 0x2902534c2291c26 0x7944424a41827e 0x87e021821e910b 0x3b362ac856b0651)))))) (q (q (q (q (q (w 0x269a70fc57f1c3d 0xdc2824ed39b7a 0x264276ac3dd1452 0x2dee36386ff16f6) (w 0xcfa772c6c7134d 0x2f6219fc1d903ae 0x24362dc890d09be 0x662774c22d04fd)) (q (w 0x6ea77bc095023e 0x15947054f03816e 0x188c5044f098aaa 0xf5c2fa4f198ba6) (w 0x1a32791c6c70cc6 0x242a140c28b0502 0x242a798c5590ad6 0x3cde35887011802))) (q (q (w 0x1eba79fc4af0d09 0x28a23d7c5590ad6 0x1e927a5c5d303f6 0x32027a6c35d06c6) (w 0x1b647698c050ad6 0x320642c86c710fa 0x2a5a7a7c2ed0621 0x130c705410f821e)) (q (w 0x3d4674682ba952f 0x4cc198804d0a3d 0x3d66249861e9eab 0x116400980170755) (w 0x14627adc3dd07ae 0xf221d2c3a5074e 0x77c0e54f5f8f86 0xc9c04f82eb03ca)))) (q (q (q (w 0x111c22585b28397 0x19e25c80668b67 0x14627b0c4df0a35 0x1d940834e6b9cd6) (w 0xc3a3b2c1bd0e8e 0x3b8a7b1c7650046 0x138428d4ee389c2 0x20222e8c7650ba2)) (q (w 0x35a7b2c10d0236 0x2cc06a4f678162 0x300e0998c028167 0x794565cacb1761) (w 0x3dc07e87529edb 0xf861f08d689edf 0x2ec27b7cf6f1e99 0x1b7467a4f7185d6))) (q (q (w 0x1aac3568a849ee7 0x3dd62728502950b 0x26427bcc6c70ab2 0xb143814f818cc6) (w 0x25bc7988f809f07 0xd8c60f4f818b62 0x3e364778ad29f13 0x3cb27c7c2131c11)) (q (w 0x1ae419d4f918716 0x4c47c74f938d56 0x221607a88849f1f 0x147c7c783ef1161) (w 0x4c428f4f958262 0x3cae2568f2a9f2f 0x76c22c84e50d75 0xaf430d4f9983b2))))) (q (q (q (q (w 0x15642b58eb2857b 0x1b1c6b083e09f37 0x4747b443e18ac2 0x19c45d98eac9ed3) (w 0x2e4c1598e6701ea 0xfbc17582131806 0x15fc3378e0c9767 0x2ecc4738f771e8e)) (q (w 0x3b4c4a6894f1202 0x1b1c4d3835b1126 0x247c1e88f789767 0x3acc27285371766) (w 0x3e6c70d89910cc6 0x7225d9c8b70e12 0x49c09888650b62 0x84c44982eb0662))) (q (q (w 0x233c1bd857c9c37 0x253435686c71c36 0x239c45b8cf50db2 0x2ece57c8bb31ee6) (w 0x394456947918f22 0x5c1d78d689c37 0x2bbc7ad8459001a 0x198c2b08de70b2a)) (q (w 0xeac2814aef9ade 0x43460584590026 0x172c75c86b10236 0x158436389f11316) (w 0x115403a80b29317 0x27c633d8d888167 0x2e1a728c5611139 0x1584363897b15de)))) (q (q (q (w 0x19bc67f4eb98dfe 0x142c1e286ab1c22 0x2e4c13e80f501ee 0x173c2f086c7008e) (w 0x3e76355850a8bc3 0x262e2b0889d1315 0x3e127cfc06f1041 0x1ac41f04fa18596)) (q (w 0x15843638b871816 0x3e8e22c83ae87c3 0x192a7d2c0f50549 0xad46ac464b8426) (w 0xf143a68e1116be 0xc5407282ed004a 0x193c617835b1762 0x3c7c68385e308c2))) (q (q (w 0x11c6ce85cf03ca 0x1d9466d8eee81cb 0x336e25685be878b 0x141c0ae84e71a1d) (w 0xd6c3278aca9a0f 0x794363871d1322 0x3b5c6834acb8dfe 0x4fc09c83aa9a0f)) (q (w 0x341e76b8d070a0a 0x2d4a6acc0e51299 0xa26cecc470476 0x16ea708c0db0542) (w 0x17843d68f1f8afe 0xe0476988331176 0x1c2445c88751152 0x116c327835b0d8e))))))))) (q (q (q (q (q (q (q (q (w 0x1786151866b08e6 0x2e4c67f80f51f39 0x1b1c5658f4711d2 0x248404580d89597) (w 0x1a1434384b516d6 0x3b4c3378e310582 0x3db444b8acb146e 0x11b4327835b0d8e)) (q (w 0xa8c335847308f6 0x1b1c56b8cfe81b3 0x19bc6ce86869597 0x21e476988d31596) (w 0x1b1c2f080d911a2 0xa8c33584730c9e 0x178656a8cbc88e7 0x70c0df881110aa))) (q (q (w 0xe041b98a371066 0x178442b4acb90ea 0x20d40e181bf1026 0x21e41c08373146e) (w 0x11b42398acb01b2 0x366151866b08f6 0x264210fc21f0485 0xa206cc37b01b2)) (q (w 0x2152239cad50172 0x2b2e2dd85e1837e 0x19ec398857f0b62 0x3b344198a3715af) (w 0xbc265ec56f10ea 0x116432680e51b7a 0x19ec39840e598ca 0x3dc443e42f1946e)))) (q (q (q (w 0x3dcc178889710f2 0x15fc0728f4786b6 0x225c7b888789edb 0xa40638ad517d2) (w 0x3d1c2d8849f04b6 0xdfc1b9835b1ee6 0x11cc51b40e581ca 0x392239c37f06e6)) (q (w 0x3db42dd85b9094a 0x15642b58cbd06f6 0x36636380d90ade 0x15ac36386ff1639) (w 0x3b1c33540e59dca 0x36606c80e4963b 0xc3c07b89f31d5d 0xbac5c9827d0cde))) (q (q (w 0x16ec2bf87ad0e62 0x22ec65e89910c9e 0xdec6de88331152 0x1c2445688750702) (w 0x1d5a072c35b0bae 0xbac5c98c0301fa 0x135c42847ad9dc6 0x3d45ec8073124a)) (q (w 0x1ce0de8b930f5a 0x20544708ed719b1 0x21461a289da8f5b 0x2f64049826918d5) (w 0x143ab875f0ef2 0x3f407b81df0e8e 0xbac5c9830f1806 0x3842134c4bb0962))))) (q (q (q (q (w 0xdcc3988e3115aa 0x9a4640887d102a 0xd6c3b684a50976 0x27c0be85870b02) (w 0x1d7e2bf86ff097a 0x19bc15985171d75 0x387c08282130e62 0xdec2bf87090ebe)) (q (w 0x4164c8864f0cc6 0x300c1098e670ec9 0x1b64423475f85d6 0x1d7a3bcc38119ca) (w 0x1d7e1098b9318c6 0x3ce24f9c37b1df9 0x1bfc25e87790ebe 0x4144f9835b008e))) (q (q (w 0x36407285bb0afe 0x1d7e3af8778820b 0xd6c02381bd04d2 0x16ec2c385810b7e) (w 0x21f4178818684d3 0xbc432647799eee 0x9a4635c37b10f2 0x15ac2dd857f0ef2)) (q (w 0x36407281050ab2 0x2b5c2668e1081cb 0x264407a86631a0e 0x2d44558cbd1726) (w 0x204442a878d15aa 0x20cc45481c3037e 0xe041b9837b146e 0xd6c06c86c710ea)))) (q (q (q (w 0x25ac3d2410581ca 0x243434786fb1de6 0x1cc22184df0a7e 0x2e4c0bf85b9096a) (w 0x1f343ab875303be 0x78c0de8ee30e96 0x1ce1758c03061e 0x5fe1ad80470ebd)) (q (w 0x9a62bf85b70ed9 0x3b8c3b2407380e6 0x11c039875e8887 0x1ce4c8864f06b6) (w 0x12d43c68be90f59 0x2dec0e185b9094a 0x1bec3c68f388df7 0x193c13483730702))) (q (q (w 0x264433180731322 0x19341e88f7480e7 0x2d40148d8f099a 0x204c42b8a3715aa) (w 0x1b1c1b9837b10f2 0x6fc4c8866316f6 0x1cc4f9817d0386 0x214c239880c8053)) (q (w 0xec47ab40739c56 0x4c0068f5b002e 0x1ca134c56b0ab2 0xf442fa40738b62) (w 0x1cc17881db110e 0x15bc36384a5096a 0x11ce13487170ad6 0x5e440780b70371)))))) (q (q (q (q (q (w 0x54005801110a6 0x11cc2dc857f05e2 0x70c0df81dd04d2 0x143c175817f061e) (w 0xdcc2ac856f06b6 0x1cc006820282ff 0x15fc2dc84a508e6 0x143c0e181bf0ef2)) (q (w 0xdfc2b585590ade 0x1ebc7b98f3880e7 0x15bc06c817f00e6 0x16c442b4073860a) (w 0x6fc1bd8c6b0c9a 0x15ac2ac807313e6 0x41407280d90052 0x19bc6a6839a8053))) (q (q (w 0x15fc072c73100e7 0x16c447741058b76 0x6fc16588550d0e 0x193c76681050736) (w 0x352c4e389a71066 0x22c219417f8d8e 0x217c24b83d104d3 0x70c2878e2b101a)) (q (w 0x15fc2dc84a5037e 0x22c1d6843285e3 0x347ad80171cf6 0x16c472584590026) (w 0x16e425284b505e2 0x193c07281c30afe 0x1c742ac89c70cc6 0x20ba072c6c70dfe)))) (q (q (q (w 0x16dc3988f8f0b62 0x1a1c34688470cde 0xe6c67a82cb0db2 0x3943d78f73106e) (w 0x1c742b789c70c9e 0x412072c6c70dfe 0xa436389c70c9e 0xa4072817e820b)) (q (w 0xce2014c10501b2 0x3b7c2be40d98282 0x41664c887881cb 0xdec6de8d59119d) (w 0x1b1c4a588b71126 0x5fe0148bb30052 0x311c4a686d919e9 0x2ecc327894b03ca))) (q (q (w 0x1c747cd89c7116e 0xa40bf86c70dfe 0x233c3848f6885e3 0x11dc335826d053e) (w 0x1b1c37f871d138e 0xbc45d9802902fe 0x16d4014c7390052 0xbc633b88ba82ff)) (q (w 0x2f0a239c27116e5 0x3a022b7c06d077e 0x12c42dc457d845a 0x1c5e270851c8df7) (w 0x2e123afcaf50865 0x1db628c851b0096 0x1a223bcc1170a09 0x174c31c447388e6))))) (q (q (q (q (w 0x193c0ee85f50be2 0x2cf4346824b0766 0x1eb620b82d900de 0x1fdc11f8607034d) (w 0x1a4230874b0d1a 0x1444537842100da 0x1ebe2c2869509c2 0x9fa3e6c7470f85)) (q (w 0x193c33286851a72 0x199637f876b0db2 0x70c40782e50739 0x5400580111062) (w 0xb9412e48ef8dfa 0x221c25d808f101e 0x2c00881d503ae 0x271e37e890d802a))) (q (q (w 0x2e4a56bc11b1075 0x88c3894af59ec6 0x10e25c2c5b50e27 0x2ece1e8808f0c62) (w 0x33540bf89c70b71 0x1ce46a588ee97d3 0x75c753880e91df 0x54005801103aa)) (q (w 0x1d6e3ad817e98d7 0x1d3222bc12b08ad 0x841e44c818086 0xcc264cc4250842) (w 0x326428b83ef1cd2 0x1ea43e287f70cc2 0x12d42c085851d9e 0x32643e28ece8cc3)))) (q (q (q (w 0x1d3422b8716997b 0x10841df83b71d9e 0x1bf238bc3ef04fa 0x2f6c3d44cd99136) (w 0x87439a87930cde 0xfc4198832f0562 0x3396604857f0a2e 0x115c0018c810661)) (q (w 0xefc1db8ecf0f2a 0x1b646728421084a 0x8e4604871719b2 0x1bfc2c08585037a) (w 0x2fa452a85b702fe 0x225c37e43bf85d6 0x5fc5c2817f077e 0x1d2c2708f8a877f))) (q (q (w 0x324038c0710eba 0x302433084610d1a 0x9f421084250042 0x8e4023870907de) (w 0x29542db81bd02fe 0xbac1df85d717d2 0xf9c28b82bc8cc3 0x17b40ea8664857b)) (q (w 0xaf421083b3073e 0x33642e986250db2 0x15fc0bf86c70cc2 0xefc5f48a550b6e) (w 0x84038439f85d6 0xfbc13e8421084a 0xe7c3894071837a 0x2e4a1cfc17f0b6a))))))) (q (q (q (q (q (q (w 0x1abc30f43bf81ee 0xe7e1cf875a8cc3 0x5fc1cf89c70b7d 0x28fa0bfc17f11de) (w 0xbac57a439f8d6a 0x1c4e3e987988ccb 0x23d41e88ec90869 0x3c640ea8f4b011e)) (q (w 0x4c1cf8c008eb7 0x3de421a848f082a 0xf44363808f1766 0x1d7600683ae873f) (w 0x2bba3ccc98b0051 0x1d0c01487991ca2 0x46c48240298052 0x1f4e2728a828f33))) (q (q (w 0xa2477c7431315 0x23bc0bf88930dfa 0xe461c88b488053 0x5fe0bf87390f21) (w 0x1804398857f1f2d 0x394475c47918cde 0xa6014873902fe 0x5fe569832b0c11)) (q (w 0x2022195c0e30ec9 0x3dbc5d848ef80f2 0x27340b2498b9d7a 0x28fe24c867c938f) (w 0x15ca541c3bb1941 0x5244e04aef8a8e 0x1f963f28e8e95eb 0x22f416c8e73104d)))) (q (q (q (w 0x12945f184070fca 0x1f9647689431812 0x3ddc1cd835b1825 0x12d44a7859b0e7e) (w 0x2e160a48b28904f 0x25642f181e511aa 0x1f943158623117a 0x30241658827124a)) (q (w 0x2584321863f17c6 0x25623f2c8ed1286 0x12d460448279946 0x26ec3528a0497d3) (w 0x32060f28e3e9803 0x2d32651c0850899 0x138c29541238246 0x279e0a489e6969b))) (q (q (w 0x28041f382090c15 0x52432186410a5a 0x1fb46df88488c17 0x223417f8061156a) (w 0x16bc43589bb0672 0x524371860b0afe 0x23b43f289e7129e 0x126c0dd40619286)) (q (w 0x190c32086048c17 0x2806351852a8fcb 0x180a66cc4d70a69 0x13d2672c6430c82) (w 0x27fc3874a2b9456 0x34e61058f209a0f 0x1e642814d4d9486 0x119404947998a0a))))) (q (q (q (q (w 0x120c34a85188127 0x16b42094465998a 0x1a1a662c52f0a62 0x1ab45904d598ca2) (w 0x168c63746a78d4e 0x379e2aa8de69c3f 0x38ae0ec81db0d75 0x233271fc5931bcd)) (q (w 0x361a725c8cb008e 0x165425e4d878d3a 0xa402387fa897b 0x39ee023888a9ce7) (w 0x2cbe1f3866f165d 0x174c30f81d71dd1 0x3ae62cc8cdc9d4f 0x3aee63b80471c15))) (q (q (w 0x3b1e092809102c9 0x172424986db1b4d 0x3b1c0068da78b32 0x1d0c6768147027a) (w 0x15a62aa85690aca 0x33b624780130825 0x24c459681dd0495 0x11a40378b471dba)) (q (w 0x22cc40e88cb08da 0x22742e5891b1c16 0x3b1e3a185c70b26 0x15a4764c59b0b8d) (w 0x1d0c7644edf8e86 0xebc36d852a9d93 0x4c00b8459075a 0x159426185c11aaa)))) (q (q (q (w 0x1d0c6c545558aaa 0x13bc2aa85688b83 0x3b7a2aac5c11d92 0x158478485991b62) (w 0x1dd22b4c5550e86 0x4c00b84590756 0x17062648d551c16 0x17047638c0b099d)) (q (w 0x172c2e3889d0b26 0x2b643a185550ad2 0x9d437e45558e86 0x38d444545698aaa) (w 0x302c43e88791062 0x172c1ad8381146e 0x1d0c3c6856503a2 0x116437e4285850a))) (q (q (w 0x155471f8569050a 0x155634e8a00850b 0xa163a18da70509 0x39722b2c2db04b9) (w 0x11641d78aff0db6 0x2c140068013002e 0x1d0c1428eb91c7e 0x15a61b48c1e850b)) (q (w 0x17c22e0c55b0fa5 0x3aba3bac3d10c62 0x27323e9c6590ca2 0x15e243ec8cd008e) (w 0x1b3c28285090a86 0x204c04588c89403 0x3d6c2af850295b3 0x369e1b28e6e9aab)))))) (q (q (q (q (q (w 0x36c635286b91b6d 0x14aa2e8c4430ba1 0x1c32705c3ad075e 0x238a2ecc7150bb2) (w 0x1eb271fc8e5008e 0x12c45ed4e6f8972 0x3b1e1b38bb497b7 0x1bb434f86a51625)) (q (w 0x2c4e72c86d70e7a 0x1c44764c6f713fd 0x1be47644edf9852 0x2fb458d82349d93) (w 0x24cc5af89310e7a 0x24b410481451626 0x8d25afcc010292 0x28143198b4316a2))) (q (q (w 0x51458986d70e7a 0x2d7c48d8c01066e 0x2d0c6c389de9687 0x2f8428f49df8e7a) (w 0x28cc1cc4b4395a6 0x2f8665f89da96bf 0x2fb634584b91041 0x24ba477c08311dd)) (q (w 0x186a600c0470052 0x1b7c20381d703b6 0x16943264ee5911e 0xa47254ee98b56) (w 0x155c22c4efd919a 0x76c0eb8b349e43 0x138c3638e2a966b 0x3c862b38f209e8f)))) (q (q (q (w 0x1a142108b33112d 0x2cce0ea84b51506 0x3d5e32886831931 0x11627b1c6ff1e8d) (w 0x3da62e485c708d6 0xf5c7b6c7051f31 0x3dd632785f51eb6 0x35d259ac4071669)) (q (w 0x3d8a7bcc1d503b2 0x4046964f8b8db6 0x16942d584589a5b 0x3ec08188a09f1f) (w 0x128472b48a185d6 0x116272bc6db0936 0x3e3e7c786db1336 0x192272bce570375))) (q (q (w 0x137427a464981f6 0x395a7cec0fb1f33 0x3e3e7c78e578b5a 0x1a5426d896b13b5) (w 0x13d44b5c89f1102 0x2e4c1898347050e 0x11ec6d04fa785d6 0x11ee1c085710332)) (q (w 0x30c25b8d0d0375 0x440058015101e 0x16bc4294fa984ea 0x136c37b853e9f57) (w 0x16ec0e2877f0f52 0xcc27d6c89f1102 0x1d2c10c83f3015e 0x29540e285b70efe))))) (q (q (q (q (w 0x3eac0db81671f5a 0x11ec4538fa9018e 0x111c17588810fe6 0x20c408180fb01ea) (w 0x3e3c22d8fa70202 0x540058803141e 0x3bc2057c8530022 0x203c3f7806505b2)) (q (w 0x2bc50c8dab02ba 0x3e3c22d8fa701ea 0x4400a880310a6 0x492057c00b141e) (w 0x104c50c85c5031a 0x6dc296849b0186 0x2c00a859d0376 0x30a0b3c2750022))) (q (q (w 0x440d981b70b5a 0x2bc44940c384ea 0x214c18285f902ce 0x283c00880151006) (w 0x1092057c4ef0016 0x224c16584b71e1e 0x13bc2fc8167072a 0x440058d510fe6)) (q (w 0x59e0b18065002a 0x59a0c6c3bb0fe1 0x5427781250316 0x214c40180c30016) (w 0x54008880f141e 0x21d40af83050016 0x31aa061c00b141e 0x21d406180c705ca)))) (q (q (q (w 0x2be0578ef31486 0x114424d81790369 0x4400a85250826 0x16b422c40c384f6) (w 0x10bc50441258b4e 0x494296852f0186 0xc441b388a71e46 0x57c0b1801901ea)) (q (w 0x4400580151e1a 0xbac27181db03aa 0x34c444941258bf2 0x14b4407857f0b3a) (w 0x331400c80c30112 0x354478681630fe6 0x4943f887e910ea 0x5400585f909c6))) (q (q (w 0x283c05787fb0022 0x4400580151006 0x378400c40af90a6 0x57c78680f50187) (w 0xbac008800b002a 0x62092c029114e 0x30cc061416786ce 0x44005801501ea)) (q (w 0x2d243488ef88187 0x85c43a8ac50fe6 0xcbc19880c30426 0x2c00a8029114e) (w 0x13bc175889f0022 0x11ee0578125024e 0x39ea292c2131521 0x203a057c0af08f6)))))))) (q (q (q (q (q (q (w 0x5403280891632 0x221a23dc0110016 0x21d456983ef1b56 0x229c10987910186) (w 0x55c09880290662 0x66c1758327111e 0x4400a800b0ff6 0x1fa456288748b3b)) (q (w 0x544438e4d0fe2 0x224a2d6c0110016 0x15542bf859b1c4a 0xecc212850907ce) (w 0x194271847b0972 0x2c00a8089101e 0x31b22e2c1650022 0x1cb47868b550a92))) (q (q (w 0x19bc09386cb0e62 0x1fa46458331112e 0x542e287ef0426 0x138c17580110016) (w 0x30c36d8f630b5a 0xbac36d8f63114e 0x5400587fb0b3a 0x49c6a845498022)) (q (w 0x1676779832f10ea 0x30c2d6479185d6 0xbac36d8f63114e 0x4400a800b0ff6) (w 0x6a40d08d008b5b 0x84c1988ef31413 0x224c06185c50fde 0x1b6c7b1873f114e)))) (q (q (q (w 0x1fec2a485ad05d6 0x30e00880150016 0x137c48689ff0d09 0x3e5c28d89830c02) (w 0x84c44988750b0e 0xe241c588a70e7e 0x4c44c780290662 0x1fec2a480c3111e)) (q (w 0x2c05782eb1102 0x16fa061c011002a 0x14fa2d6c5b9034a 0x1bdc2c18bdf033a) (w 0x16b46388bd912d6 0x224c0cece2f0f4e 0xe2c39c873f114e 0x227c44087910712))) (q (q (w 0x14fe06180af05d6 0xbac44f88810339 0x171a0cec38b0712 0x224c75c859b1e42) (w 0x229c5588831033a 0x17e413a86db0e06 0x11c40180af05d6 0x4400a800b0186)) (q (w 0x14fe175859d0a7e 0x1ce450a81010031 0x37ac37b88a709ea 0xed444185ff145e) (w 0x19423d8425077a 0x754635825d0972 0x290c061889f03ae 0xbac197812d0252))))) (q (q (q (q (w 0x1fcc7798875015e 0x4400a800b0a7e 0x167639c8a2c88f7 0x3ac42bf866f0db6) (w 0x171614288931c4a 0x3b2421084f11d15 0x1a2c5d585fd0c02 0x203c25c85c5114e)) (q (w 0x85c23d82cb05ca 0xcbc5218875025a 0x2bc17588811de6 0x1fcc06180471006) (w 0x4400a800b0a7e 0x17242498f2088f7 0x1cfc2cd85c70e62 0x67455888931062))) (q (q (w 0x30c023880305d6 0x4400a80af08f6 0x1ce438140af8016 0x200c36d80af114e) (w 0x2c00a80c3008e 0x2be2fc82750022 0x1caa061c48f0825 0x67633e84590a8a)) (q (w 0x154c2af84bf08b1 0x2c0a23dc5c70b92 0x165422c84f18abe 0x11ee39f847b0b3e) (w 0x29f2057c0af03d9 0x3d408284f506b6 0x171653e84f48a7f 0x7540ec853f0645)))) (q (q (q (w 0xc6c1a6453f90f2 0x2c00a86cd0fe2 0x25ac19a431b8022 0x30a410c812d06d2) (w 0x64517869914fa 0x3d408a83c309ea 0x30f418d831d178e 0x1b344cb87f110ba)) (q (w 0x201444f853f0d46 0x11c40188a71426 0x2bc43c8d751116 0x5400581d903aa) (w 0x11ac0ce431b8022 0xdec3648104833b 0x2bc18d85ff90f2 0xc6e6a88874815f))) (q (q (w 0xc6a3c8cdaf015d 0x162424382b3141e 0x2bc3c8848b0b0a 0xc6e00581ed110e) (w 0x16e23c8c57f1809 0x19c4159485d8b12 0xb2c338868a921b 0x25ae0eb81d504ba)) (q (w 0x1944b5890d0fdd 0x440058015084a 0x2bc18d83eb094e 0x6742e4431b83da) (w 0x200c36d859b0b8e 0x1cfc23d888b008e 0x11fc2fc8275110e 0x2c18d8893015e)))))) (q (q (q (q (q (w 0x3da20cec011002a 0x3e32486c59b1996 0x49442981270b46 0x1fec6ba883b0a92) (w 0x1cfc486888f008e 0x224c0ea81d903da 0x5400583eb0636 0x11fc0ce84170826)) (q (w 0x2be2fc8011015e 0x2b1a092c73f1b15 0x17bc33681db03aa 0xc6e0148e7a833b) (w 0x6721f5c0af100d 0x6760ed81d504de 0x1b6439a86f5156d 0x227c44087171136))) (q (q (w 0x3354337857f03da 0x152632884b50d0a 0x276c7928b3710f1 0xf9c21083b3076e) (w 0x200c27186db0a56 0x317424582af0a92 0x1944655868d0d0a 0x4400580150fe2)) (q (w 0x15fc25a889f1102 0x14aa2a4c8a719aa 0x17d41d9842107ce 0x15fc0ed81d50c9e) (w 0x2c40184e30d96 0x12d43868011002a 0x138c71586f519aa 0x4400a800b1006)))) (q (q (q (w 0x1b6c45385490d96 0x4400a800b1006 0x4430584108cdb 0x214c287857f082e) (w 0x3d6c2fa47178b0e 0x243634286770c9e 0x12843378f750d09 0x75438b81bb0c3e)) (q (w 0x15fc25a81db03ae 0x1c5e2c388530d96 0x214e228844b1ed9 0x76c0ea866f1219) (w 0x1ebc4f4490d8d96 0x1474036806909c2 0x243430f83e7084a 0x1fbc38b812710a6))) (q (q (w 0x54057889b0c4a 0x76c0eb80110016 0x67425a889f1102 0x19b466a85490d96) (w 0x67436c83ea833b 0x676008800b002a 0x44005801507d5 0x3e2c18d888e8a93)) (q (w 0x7475a419d833a 0x296c6ae84dd1cbe 0x2b463e889f1102 0x109c540804519aa) (w 0x2c00a87f10776 0x12d40ce888b0022 0x33543c888a68637 0x19b436f83ea8cdb))))) (q (q (q (q (w 0x5400580471006 0x19b60ce888b0022 0x20c40f8898d1075 0x542d681bf0346) (w 0x16fc008800b03b2 0xed432b89788e2f 0x227c44085908f5f 0x14d2440c7af008e)) (q (w 0x1a8c39a860d141e 0x193c2fa889f8d3e 0x2b43428b330766 0x76c0ea848b090e) (w 0x33542bf84b5082e 0x222c02388030636 0x4400a800b033a 0x1cd4306853492d7))) (q (q (w 0x17d444f85f092f3 0x32ac63e864f0766 0x1b6c38b896b1102 0x5402388030cda) (w 0x76c0ea80110016 0x15fc0f684b5082e 0xc6c0ce888b19aa 0x7b63138e58833b)) (q (w 0xfac59a849d1861 0x39cc401819d110e 0xc6e00880150016 0xd6c5768b931075) (w 0x19ac3718721100a 0x30b446e8f4701ea 0xc6c22c85590e02 0x9d41378ddb0d8e)))) (q (q (w 0x200c384819d110e 0x4400a800b1ce6 0xc6e63983fa84eb 0x1ce46658c4b08b1) (w 0x4041ad88310cee 0x7946578a3901ea 0x1fc466388050bfe 0x2cd431586230fde)) (w 0x2bc44d8ee5080e 0x39cc40182751116 0x2c0ce888703ae 0x13ac011002a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,16980287575),(28,604184865318429938479321612437),(29,824253301151514774),(30,59243416400319521383055493),(35,712789),(48,7181353014),(51,40136872173575),(56,31133049948873632766033936),(57,140753528914028),(64,923348437818286213),(73,9887945740058032709636),(79,1491011),(85,563003834994483255),(86,52232104517700),(87,1335399),(89,542270936400149693301561327748),(93,609136323133382041685091147919),(94,122059683520647),(96,113261979762831),(97,1035942826683719814),(101,8302039249149591191604),(102,41873197133630914443450250343842390055),(108,12282282143),(114,1098995420221636789),(116,1204360),(117,999886538518208659),(120,100067639189659),(130,134153036390452),(135,8117526762517597233299),(145,1031441424804364421),(146,15101255888),(151,68726255288380),(167,100616656642183),(179,47153494017794987226800181),(183,999919524471087254),(189,1004404982089474194),(191,4058747614811174461495),(192,216195324652478471),(195,981897982156128310),(198,68914158770858309687255109),(200,8154397711225463095432),(206,10939539529),(211,13503503106795610161193),(213,999899734738272415),(214,1126026365579485343),(222,67),(227,97309530832932),(228,9445732859425439604886),(229,17614035657403322253988199937570127876),(230,127008023060627),(231,17181409329),(232,1153060607928934588),(233,73753035317191154398240964),(245,454892702778163205),(246,16711999689),(247,10773348923201055662084),(248,125906229543069),(252,70126147101307335890870441),(257,810742502202318980),(258,1026915284316102788),(259,1026919682631049348),(262,32038784983802034472189980),(266,1153047960726446248),(269,262460819745340580137078677510),(270,10847144907794660253702),(271,727939572700668332718904606729),(273,123159597981865),(281,819750800968704134),(282,1035923583082487942),(283,1035927981732978822),(290,980480549788283978516755890204),(294,118211795378312),(295,887298196967145604),(297,7342691439533838475398),(301,711654512695975969),(306,1135026966690889852),(307,174826577117214),(308,936859236700815505),(309,1806001728584532012),(313,7933036810931673301127),(314,16979877985),(316,43984559145005),(318,56630687752199),(319,102266259734690),(320,5369077797),(322,16980386007),(324,1134994527406293116),(326,2150183028967181355598220370452484),(338,77380587534779238151594132),(345,495452588557656105),(347,30239925592079),(350,4990047236500343779694526687797298),(358,131406740496546),(361,144295676237479092629783422816950273032236),(376,1076474121670148136),(378,391858251249393671),(385,136904567349449),(387,4501446951832683716645),(388,391853304319385607),(389,436889300727308295),(397,2150158273188931589491075288940550),(398,103366241058964),(402,7342533810797765787782),(404,981897982156013608),(405,3099179117818564100100),(412,12282282134),(415,135252212474006),(416,51682885672982),(421,140749636444322),(422,99515735449701),(424,4501284810151336255514),(425,9002853380618328432788),(426,134152566751389),(427,9076897086833086128283),(438,76170886956420413016080517),(440,140748831080605),(442,77380587539282836839481501),(449,67623992074276),(450,454917442998018089),(454,130307430523052),(456,3800421132488084480022),(463,626467786062473783474191409321),(464,80273342496835),(465,262473514794756239832910438404),(466,6308945987),(468,30226798351064124178899015),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(479,270246217769000979),(480,68723503702052),(482,168797667967603080935804582264696155029510),(483,11953940561512800755716),(484,11953940565911115702276),(495,954875284611965060),(496,77380587534781988608811208),(497,1026937276696404100),(498,8412710707491904209032),(501,1035917534291869828),(508,262474421489161483201370275844),(510,12027736546106405347334),(511,12027736550504854511622),(520,963883583378350214),(521,1035941177416278150),(522,1035945575865442438),(525,11812184172),(542,563017030878732317),(543,441397847553171511),(544,2662693),(545,232759024621528827622867386372),(546,15053020595190753755202),(548,923326993851793540),(550,117108055801989),(551,932334193106534532),(553,792726454290939941),(554,986377388634980484),(555,14647106643980540108804),(556,119860593524899),(561,391858252457369607),(562,463918595811434566),(569,8523242539399945306257),(573,123709353959587),(593,8523328117690885988497),(601,53331481591825),(606,1153058958661607607),(617,123159329702032),(618,16980492519),(632,1153045213960839369),(642,120960574849172),(646,1130537661654278292),(658,463901001746030614),(662,122060220711062),(665,1013428127551529110),(668,53332421533776),(669,465517444817275579891757252740),(671,1098967927665369140),(676,1884323),(678,1098998719897100436),(682,134705074331846),(690,788222854663798920),(692,37782842856461102850752541),(695,454916893577650181),(699,1135030266232471708),(702,1044962120432017583),(712,262472003637517751443241058334),(718,139104731644126),(726,53331683172383),(729,1008928926440464542),(736,120410818732189),(738,68725181480980),(744,232759024621416237632183123972),(746,15436906723),(748,37782916837087233863680028),(750,623991905946860888497117528197),(752,6198817630836532453405),(755,486444289657053225),(757,16779256046),(760,1062977070777794724),(763,131401304367238),(765,4501505510174121058354),(767,16979877940),(773,999912930085691542),(774,1076488417469587590),(780,125906229469331),(782,1026937826452086931),(784,16711999717),(788,140754200354985),(791,1153058410315161769),(793,140754200109225),(798,109408320004134),(803,53332622417937),(804,14647097636781151133702),(805,3911173669917072728105),(806,981897982156111924),(816,9261373541367915528358),(818,25389656068923176257732614),(820,138554371768492),(826,1648378493358686254),(830,131407076245678),(831,846776242526658633),(836,127005875339414),(851,1112492474604183709),(862,16980582615),(864,2040021),(883,463918595744276548),(885,1126036811476770985),(887,136905708314793),(888,17181909224),(889,936835043887792261),(893,6510329933),(894,16979927202),(897,1153060609338425518),(905,2679079),(911,1153060608667254972),(913,135802303979668),(914,9482725463602595774642),(915,9150233644883486449693),(920,17181819102),(921,9298185943824139460677),(923,1139547053220429896),(928,92918800089233),(931,1751936540138848260),(932,999886538987978899),(933,1769950938648330244),(934,1787965337157812228),(935,46732801245204),(936,123706400850077),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,7748447747163028619411),(941,8560329707623531749545),(942,65894242622850079749456006),(943,65894131933376791251583111),(944,3350797),(945,2072733),(946,3099179116718851145732),(947,3252501),(948,100615985463432),(949,137454457438383),(950,2150187986168168849249794175631432),(951,454910297179234340),(952,3252503),(954,8707894644217054830756),(955,3350807),(956,120960574849181),(957,3350811),(958,123707206213794),(961,3318049),(962,12282306695),(964,3219749),(965,1008892638194090080),(966,2072759),(968,16980557919),(970,3252519),(971,3285287),(972,604184865318402917431044898984),(973,10773389486384832880644),(974,1769972931565568044),(975,123707340431517),(976,1783483730447679532),(977,14352044320389790793794),(978,1819512527466643500),(979,1842030525603495980),(980,14499618272979467206722),(981,14942340130748496445506),(982,614092012409910543211359969297),(983,68725181620297),(984,815244450481340432),(985,37480611392548597035008028),(987,9297839136966555172918),(991,1008892638261198944),(992,9076798001593164652694),(994,3252549),(995,3318085),(997,9003042556542897201189),(998,1463706163987136516),(999,3252551),(1000,11953981107103586623492),(1001,2535571091334512887541831674511366),(1002,1139536614907412668),(1003,218259904036963),(1004,224307217989731),(1005,14610298737421724516418),(1006,216060880781411),(1007,222108194734179),(1008,56630217932847),(1010,7181492262),(1011,10847144917140509089798),(1012,463926290647785513),(1013,8449514108801221148808),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,900800198816596040),(1018,47832917008403),(1021,954843394345042004),(1024,1134987379439861884),(1025,963850593599782998),(1026,819735405523927094),(1027,1035908187637710950),(1028,1008886589873487968),(1031,657604719426961424),(1035,1031441426750709908),(1036,76171329691790631067287748),(1043,8412201745201760739369),(1044,6375989296),(1052,120960709206197),(1053,810728206269186100),(1061,92919404068999),(1064,463021614547717266309927780396),(1065,1108019663450316963),(1069,14429905043),(1070,53331683303455),(1078,427889798859579414),(1081,135252481073318),(1083,66498779337645890406162580),(1085,623995532539951397781544075397),(1086,963869286303432732),(1087,37782953658532082641051652),(1089,262470492295739760873408970758),(1090,77380587498711402630520873),(1092,16711983273),(1094,14430134455),(1096,81367551852582),(1098,2150187981331801415933833607741446),(1100,9261364524271848161428),(1102,140752589652175),(1104,1744497695670285838739836405719046),(1106,1044962122512392367),(1111,137455463161951),(1119,391858252457476103),(1123,486444288650321940),(1131,97926681147474005497282564),(1135,9003042556542897651821),(1143,1008899235062554720),(1146,125908377215123),(1147,490925348289396781),(1149,69218862368687170989236274),(1151,2150098844208105591415719610859524),(1153,2150098844208105591415721020260358),(1154,70126147096801536703266948),(1155,73752887527039391577047177),(1156,53332152680479),(1157,1117012568181407864),(1158,72241841149180322732335184),(1159,140754267521255),(1160,887309742778802308),(1162,1116972980930379896),(1164,1116993323036344440),(1171,103915996954786),(1179,10884056434532395089986),(1186,9076843046385531273315),(1192,136354542641272),(1197,1116980128896811128),(1201,74959230527719588487667734),(1207,1117015316825890936),(1209,463922444504809545),(1210,463924093772251215),(1211,779213455781740692),(1212,5071211537840366328392321686749318),(1213,15101296848),(1214,108313439240333),(1215,118211594543302),(1216,463909248217432086),(1217,463922444504735766),(1218,140753462083795),(1219,66498963570875804693971084),(1220,51682885394454),(1221,2150185501824244315472405742198790),(1222,34088551882774),(1223,391847256133115935),(1224,1153060608667254997),(1225,5839167508),(1226,122060220809366),(1227,14430126239),(1228,954846142989500446),(1229,1108007568822427798),(1230,9445872513899338244253),(1231,549493036447842323),(1232,9002970490153102114949),(1233,959382182841196677),(1234,60480052568134),(1235,139104597278908),(1236,120960574963893),(1237,69823878752916079658573959),(1238,16980345013),(1239,15101313244),(1240,15101296799),(1241,6641503453764181721118),(1242,17247993976),(1243,9445552686847001804840),(1244,1135000024628928636),(1245,12282380438),(1246,73753182891143743537709225),(1247,74357498236005668642955430),(1248,1040449725517078678),(1249,1108009217821393055),(1250,9003024534998502449353),(1251,74772428259356),(1252,999917328266346631),(1253,1992383480595044417540),(1254,81919253839900),(1255,102266461036706),(1256,959379434061930644),(1257,30240126828564),(1258,756686656652083240),(1259,900801844728102964),(1260,139104663568468),(1261,262470492037476332793191841836),(1262,140754200461527),(1263,136903426236500),(1264,1103491867922202676),(1265,7933005284632488460420),(1266,1139548159779504309),(1267,15101255863),(1269,86321730314376),(1270,1035945575865442440),(1271,1765445692438200350),(1272,140752589545647),(1273,139100904914972),(1274,1044947826982305928),(1275,1153060607593439420),(1276,83016819294246),(1277,1040442027324833961),(1278,16980492471),(1279,37782953658532082238308398),(1280,623989487504961895271482228884),(1281,46733808001044),(1282,2040052),(1283,140752589553823),(1284,436889300257464343),(1285,9224371956933029240979),(1286,12147990664),(1287,83021986971678),(1288,968374537145335958),(1291,74357940935342691024781490),(1292,110510986133649),(1293,102266125434927),(1294,13490110609),(1295,609136020754357694537387278470),(1296,1026937271662518356),(1297,495452590436704303),(1298,9126993941),(1299,10537205893),(1300,8560320698775009263749),(1301,46733271146516),(1302,1153060609338491102),(1303,32039670540121858879045636),(1304,56631425949743),(1305,103915527094429),(1306,9076834034237199081622),(1307,139100905914530),(1308,32989040255012),(1309,11990861078954968186946),(1310,68726255222820),(1311,131407076188334),(1312,810735354235617332),(1313,34088551882790),(1314,59380406591556),(1315,75566866777478066511241399),(1316,454892702644117542),(1317,1013431426018943123),(1318,46734747541533),(1319,90713266470932),(1320,1026920778988101686),(1321,9445732821486113579049),(1322,6510157856),(1323,138000387637410),(1324,70126110063686956488917124),(1325,55531042127945),(1326,999901932285042838),(1327,1026930674592751688),(1328,7416401851884957122612),(1329,252563948965760251819355848708),(1330,8560329705973257527462),(1331,140754200338633),(1332,8560329682332012585122),(1333,1026919679476473908),(1334,1026913082406707240),(1335,53331213467656),(1336,12617851025),(1337,53331213467716),(1338,56628540219439),(1339,68726725189652),(1340,1117016417612955768),(1341,140749636386961),(1342,8389287996),(1343,68725181546556),(1344,454910296977907782),(1345,68726255427657),(1346,9113718510239037694120),(1347,109960827248721),(1348,1441853),(1349,499761),(1350,1126035162746544287),(1351,140754468913390),(1352,30240126844950),(1353,391851654179504150),(1354,136905574113481),(1355,68010121088617062100770900),(1356,68723503702036),(1357,1031445275242299525),(1358,75566940623001156706558099),(1359,554659404659050865896937603208),(1360,936828446616682629),(1361,9933226007),(1362,139102651064477),(1363,8265145769249046364316),(1364,47834460495901),(1365,1228821),(1366,1114135),(1367,8389435452),(1368,562996686222671901),(1369,9999917138),(1370,53332622434333),(1371,8389607525),(1372,1108007568553975958),(1373,68727664451629),(1374,10067542025),(1375,117111478722729),(1376,135255903944891),(1377,113260906021007),(1378,13490266260),(1380,1098996520874180756),(1381,6198817630840156389405),(1382,73753182904656193364926637),(1383,113260906135695),(1384,60480052420678),(1385,495452589698629654),(1386,102266460979345),(1387,7859123705256610938932),(1388,810723254305456144),(1389,16980041890),(1390,140754200477909),(1391,69823804902881143901438114),(1392,1153056756819361936),(1393,140753528750224),(1394,1040455223679312073),(1395,14429618323),(1396,1153058960070942935),(1397,90719708946482),(1398,103915996954748),(1399,9298167940976408625307),(1400,137455464095903),(1401,74356280534697629862477956),(1402,1040449725517078711),(1403,56630419439654),(1404,16980418733),(1405,117112082825397),(1406,1368199),(1407,65894390187793823386845316),(1408,134152566751365),(1410,1153060607928934601),(1411,9335065932723052249140),(1412,13490167941),(1413,123707340374173),(1414,68727664844860),(1415,9076870067985173766183),(1416,9076838540034976899143),(1417,16711999671),(1418,68726255288356),(1419,1228933),(1420,40136737955848),(1421,17181302951),(1422,140753395024076),(1423,70126184003803232857030790),(1424,9224218816401005338781),(1425,936859236700323909),(1426,12282380454),(1427,103366240837765),(1428,12282405014),(1429,9076843046387410083975),(1430,77380587570812985120686244),(1431,5030646718633210493919930423828551),(1432,124807187701924),(1435,118211795779765),(1436,9224480048821845614742),(1437,1071984270167023782),(1438,360328106927792145),(1439,2097213),(1440,1062975419631083653),(1441,77380476935315260978020374),(1442,1040432131183132807),(1443,954842291477291049),(1444,463918595878494230),(1445,495452589698654246),(1446,1108007568553976006),(1447,140754267586671),(1448,1108016912255041711),(1449,60480052568102),(1450,123709488251030),(1451,963870386419851397),(1452,81922005368885),(1453,999899734335545494),(1454,56631627399206),(1455,140749166624925),(1456,9445840982101185626274),(1457,959377233696587923),(1458,1134986279256465449),(1459,1540145),(1460,900799095143538729),(1461,1026899886588960809),(1462,16712106209),(1463,1139534415078768788),(1464,1130534910794539170),(1465,103366576586897),(1466,10067026002),(1467,14026637360),(1468,1135011022027219100),(1469,1153060607593455789),(1470,7674777890300112265352),(1471,9002970490149545255045),(1472,1098995421160833157),(1473,8523427179288220278920),(1474,14429905077),(1475,77380587633871626778149073),(1476,12282405023),(1477,3910993503941007040542),(1478,262462331160910051150930362390),(1479,7896021713497137275014),(1480,125355601207437),(1481,32989040254996),(1482,99515802632276),(1483,959359089606967336),(1484,8486403092793753395252),(1485,119989355976491107170304004),(1486,122407650373614628820762655),(1487,7859263343234412232836),(1488,8117526758669507674244),(1489,5192923331761572835450359744471250),(1490,1139536065151541458),(1491,824251100920053800),(1492,824257697989820468),(1493,59378527240209),(1494,9445863491304236130466),(1495,140751918088351),(1496,454896551270432809),(1497,1031441426616492201),(1498,563005482785480745),(1499,851249055828189225),(1500,125906632220841),(1501,792713258406576209),(1502,1098981675319574661),(1503,14315051745353585434628),(1504,68726725320740),(1505,53331213451272),(1506,90716488089668),(1508,262460819450183661710485979152),(1509,9076766473646993752159),(1510,140754200223957),(1511,2150190453584585897409895756611588),(1512,140754468913374),(1513,91812442480676),(1514,91820294275113),(1515,140748361277585),(1516,15053020599039849799746),(1517,60479918317645),(1518,7379508363184359145493),(1519,53332421115935),(1520,170158797780179415287230888715701123924012),(1521,876592),(1522,1031445275242807497),(1523,1116994974048518160),(1524,7181443145),(1525,13490380935),(1526,8264789923847803052080),(1527,140754468716759),(1528,999886538518175879),(1529,16980304031),(1530,108313439338637),(1531,463924642386993193),(1532,7674777890300112208007),(1533,9445872513900344877244),(1534,118211594543305),(1535,77380587624847383616520312),(1536,139103254085719),(1537,391843407506776071),(1538,16980558046),(1539,6510190624),(1540,876624),(1541,1153060607123661005),(1542,454910297112125460),(1543,68726255534148),(1544,1107986125593673863),(1545,16912310332),(1546,17614360195764928077432756408097587204),(1547,262473513614020486333089488900),(1548,8389435428),(1549,8486204891529061244949),(1550,17614096554156082120650568836170743836),(1551,3910993503941141299230),(1552,16779256030),(1553,1024107),(1554,247723820579020822),(1555,8389099579),(1556,8389091357),(1557,137454927200471),(1559,139104597409980),(1560,1040453574143418569),(1561,86321663098964),(1562,30239858483222),(1563,247725470584791078),(1564,1031427681311695017),(1565,8389009453),(1567,68726725320772),(1568,68726255394893),(1569,56631425687559),(1570,56631627227183),(1571,59380540940324),(1572,15235211414),(1574,1135029716073283614),(1575,1153060608331727055),(1576,59380540940356),(1577,14966071369),(1578,37480611392548597034950684),(1579,134702322122836),(1580,1071983720276877513),(1581,1004420926617862174),(1582,68726255132717),(1583,436892599463755784),(1584,12282224776),(1585,22542538678277),(1586,1026940575633997924),(1587,118209782390934),(1588,9445854488501685108808),(1590,623995532539951397781544075412),(1591,140752387850397),(1592,68725181653069),(1594,8389353532),(1595,981902380337037398),(1596,135255903985886),(1597,968389382095954055),(1598,6107603012),(1599,73752887671172173986431108),(1600,3726683702386955296809),(1601,9003056068993060732965),(1602,9076798001593164415123),(1603,97309530816520),(1604,1004420928631373854),(1606,1004420927825969182),(1607,118209782366367),(1608,13503503106795475697710),(1609,68726255386672),(1610,1126035161672704199),(1611,1008921229187940551),(1612,97926681115946059326627910),(1613,1130537659036631188),(1614,9076798001593969074199),(1615,815220258809487433),(1616,68726255427652),(1617,117111478468741),(1618,15053020599039849676832),(1619,7859209291242790887558),(1620,968391031363379333),(1621,8389492827),(1622,1040453574143320214),(1623,454893802491289620),(1624,609136625549358428175966994566),(1625,9002970490152766840979),(1626,12684599404),(1627,7564070402610823307400),(1628,8523395679379461947524),(1629,8117490733720443977873),(1630,144296340892054186415794374466761719857218),(1631,563005485335814217),(1632,91816133935174),(1633,463901001544548359),(1636,436893149621911583),(1637,14698602694),(1638,9076797952108765085734),(1639,1076486768202145926),(1640,122608969900183),(1641,981886983952621719),(1642,6510329929),(1643,7859218307238809895077),(1644,9076798001593164415059),(1645,53331481927712),(1646,1153045214564835529),(1647,122059146649735),(1648,1035950524204638342),(1649,7416347802642181816360),(1650,7181492294),(1651,13490364549),(1652,16980385973),(1653,936859236700815493),(1654,8486484173537817460935),(1655,14429905044),(1656,436889300727308305),(1657,1035941177416278153),(1658,140754468913359),(1659,55531914371117),(1660,127005875314838),(1661,16980582646),(1662,1108007568553951415),(1663,16980558062),(1664,53332622778400),(1665,9933299845),(1666,16711606440),(1667,309521885379608565241174507566),(1668,2072825),(1669,59380137852945),(1670,14966071376),(1671,7785431311700773118084),(1672,14429905062),(1673,609136020496080754009288392838),(1674,13490184327),(1675,10671497351),(1676,56631426146377),(1677,14429520007),(1678,131403921875094),(1679,14295302277),(1680,14429888659),(1681,118207433212039),(1682,1212551),(1683,14429708436),(1684,30225949719762040749342724),(1685,6509797393),(1686,2150145887743245451231439786057734),(1687,67102983830884043935842438),(1688,436900845800628241),(1689,53332153073695),(1690,959370086871089300),(1691,463922444504735782),(1692,2150098843603716459575852614696964),(1693,9003074085041173471396),(1694,82473305383045),(1695,86321730297989),(1696,1108003720128938134),(1697,7859128219301800099880),(1698,131407076245671),(1699,851279296895164548),(1700,75264155684704446714396840),(1701,16980287645),(1702,17613609736706072651375553358132822020),(1703,68726389776452),(1705,1013429776953188487),(1706,604183958476455246671172452557),(1707,2150158273491089243907087965470759),(1708,68726859538480),(1709,140752387973295),(1711,52232909922324),(1712,1098999269653364869),(1713,122601385664534),(1714,9002898420463094104198),(1715,140753462108319),(1716,1139534415078768836),(1717,1153043562142883990),(1718,53332152672285),(1719,139104060448981),(1720,53332622434321),(1721,6862963503626974257287),(1722,117110136520868),(1723,118209782136967),(1724,13221560453),(1725,1044962122311262409),(1726,1031427680908943508),(1727,14430150815),(1728,1013430876867518665),(1729,81917643251765),(1730,118208171507848),(1731,16443170982),(1732,140753462108367),(1734,7933032307332180639879),(1735,17181581519),(1736,1031423831812767891),(1737,981888634763567250),(1738,13490094213),(1739,55531176370249),(1740,122060220833975),(1741,1040449725517054102),(1742,4058770141607484596265),(1743,1153060609203863725),(1744,139104060407965),(1745,139104864895030),(1746,74961924036119613473325176),(1747,562979093835259945),(1748,110511455912069),(1749,110512261218452),(1750,15101313232),(1751,6510329935),(1752,117111747141780),(1753,1108003719927685270),(1754,74357498236005667501695111),(1755,1098995421161300116),(1756,11342610565),(1757,127008023134415),(1758,139103724609698),(1759,10537320581),(1760,131398552535110),(1761,562996686356914205),(1762,1013427027905642644),(1763,1108007568553951367),(1764,130307430326444),(1765,4612240016713468903485),(1766,837764648178663557),(1767,33551602663459632861003820),(1768,11342626951),(1769,14295416979),(1770,81917643235378),(1771,37783433345927345045078046),(1772,463901001544704022),(1773,1139528917520589001),(1774,67624126308374),(1775,13490110599),(1777,1153060606586691772),(1778,8560329692229227577479),(1779,139103322226907),(1780,67101803230257777141325974),(1782,33539064520742),(1783,562980193548083220),(1784,1031445275242733716),(1785,1031445275242733749),(1786,118209647952019),(1787,262474118076966323544475885574),(1788,140754200477877),(1789,1108007568822427783),(1790,98967322140813),(1791,441397847418920998),(1792,122602056712224),(1793,137454927200439),(1794,1062977070777794597),(1795,8523301078498788278405),(1796,423386197419933718),(1797,74357129229031411410845828),(1798,495452590168531017),(1799,120410953269398),(1800,62871669742819887648219278),(1801,127005875388582),(1802,47834460635158),(1803,1071984270166999238),(1804,589329584920792348176835461254),(1805,9445196888733550952470),(1806,15089819494550180372486),(1807,1153045210537910429),(1808,423386197889835030),(1809,131407076245681),(1810,436900845800644625),(1811,73752924623204367514050724),(1812,73752924623204365970473093),(1814,1837536825943253050),(1815,68723033915437),(1816,16040902799),(1817,391858251249369095),(1818,382838957366747165),(1819,328789163828887569),(1820,125906363785349),(1821,9224480053210831798294),(1822,16980435166),(1823,117661972742198),(1824,1843388),(1825,981897982156275784),(1826,954862087519248519),(1827,8412620603609962020880),(1828,127005875388591),(1829,117661972725812),(1831,140754200223925),(1832,1153060607929000143),(1833,8228175710559159967784),(1834,9261373532570748764310),(1835,118211392823446),(1837,262472306053458110236139733022),(1838,1108009217821393094),(1840,66498779337645340180627590),(1841,2656412220204165152772),(1842,17614299395583884019244364937715302404),(1843,47832447107091),(1844,1648378493358686247),(1845,232759024547737348828047777796),(1846,33551491928950896100589612),(1847,74962403858631657636831249),(1848,12147892357),(1849,1139490979067232343),(1850,53331682893841),(1851,53331213131793),(1852,5111771404078734273024585582575749),(1853,14228414551),(1854,436900845800644637),(1855,436896997509955615),(1856,1044962120431952038),(1857,328789163828887559),(1858,1008893737839919200),(1859,959376683940782227),(1860,1918587497101152796676),(1861,309517956186227380807954235398),(1862,5369094183),(1863,127005875388585),(1864,68726255165481),(1865,84023517582450822507380754),(1866,122060220211335),(1867,2064491),(1868,68725181423645),(1869,74357719601440902302277839),(1870,147019596829555599771721415410340885545004),(1871,1116979029250982008),(1872,252559716987521837668862312452),(1873,262463237744553761983627837444),(1874,963880277930328145),(1875,609138438938101360918879723692),(1876,9298059812248247607377),(1877,2150158272886700134584118252052486),(1878,17614096554155175573891340048665821190),(1879,2028404386586195586886435954900998),(1880,60479649685552),(1881,1008926177124515936),(1882,262470492037476332790507159556),(1883,1114133),(1885,981902380739707084),(1886,454892702778335252),(1887,138000991568022),(1888,178277874279734295862272139270),(1889,122060220301447),(1890,140752589545673),(1891,563005482315620381),(1892,4612240021110173220910),(1893,8560329705974398263431),(1894,9335047913926496157736),(1895,119687567288493311217205314),(1896,562996686692458525),(1897,1139544861647274146),(1898,8560320698775479427205),(1899,120960574890117),(1900,86321730224261),(1901,7248404551),(1902,454892702644117512),(1903,37782953604482289237344285),(1904,14295728309),(1905,51682885427219),(1906,1044962120633180246),(1907,9999933525),(1908,1004420928095289396),(1909,74357498236005667501957255),(1910,3800484189480675614761),(1911,26391030702085),(1912,463901001410486280),(1913,463904850171043881),(1914,7181320242),(1915,8117526762517462917253),(1917,1319612968828518444),(1918,139102583685172),(1919,262460819671553603842240454660),(1920,122060220711071),(1921,999912927401263249),(1922,486445391383273513),(1923,563006585048571945),(1924,9335065932723455115348),(1925,76170591772482038597779605),(1926,14295474326),(1928,10067517575),(1929,1035941177416278159),(1930,140754267521207),(1931,43984693362735),(1932,1040457422299799716),(1933,68723436593188),(1934,262474119626695511910847709250),(1935,14966071328),(1936,1013431426018992285),(1938,68726724976693),(1939,20771378196846996932004104412875571244),(1940,7382630445),(1941,454916893846347846),(1942,262474118076930293647676858374),(1943,8389607501),(1944,9335169515514951745656),(1945,2535603289865899420818481357373484),(1946,436896998315450399),(1947,76473819473160116897390712),(1948,1139514621787815964),(1949,40135328849937),(1950,8707894637619850805385),(1951,60480387915849),(1952,3800452665382795665449),(1953,905316437860999221),(1954,9039976579837755703462),(1956,1783483730447704105),(1957,8560329707623531487365),(1958,14905446626656480772125),(1959,32989308690452),(1960,4058644018274373066766),(1961,16980492510),(1962,423386197420032007),(1963,802222928410557927520064815153),(1964,74357461319990176701268134),(1965,1031444175731146949),(1966,382836208453361669),(1967,14315123807345938309124),(1968,51683154124822),(1970,1008923424519667808),(1971,7674561686727914750087),(1973,9224480044422792470678),(1975,262463237855265752723526688774),(1976,454896551404675113),(1977,140754468593847),(1979,16980361399),(1980,14295670947),(1981,238715522013962260),(1982,1108016365116514454),(1983,140752589349023),(1984,633901773822821833528099201144),(1985,9445872511700986282151),(1986,75319768064038),(1987,91818415226921),(1988,32038858784289677948207133),(1992,17614339905927684190041041413173665798),(1993,14161469606),(1994,60452489550662669649240095),(1995,423386198426705951),(1996,5704417299),(1997,9335061429123894853728),(1998,5704687635),(1999,8264789916149677891593),(2000,97315973308454),(2001,65894242622850078675615876),(2002,77380587534779238151594005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc1fdc1e51781 0x9bc057889b13f6 0x54008800b04f6 0x39ec772466b8ca2) (w 0x19b60ea86231e32 0xd6c18e866b1075 0x3d413a88a703aa 0x2bc44d866d0fe2)) (q (w 0x2c00a819d110e 0xd3443c466b8022 0x19b43f8866b176a 0x2bc44d89fb0fde) (w 0x674443827b04de 0x229c00880150016 0x1c32335c0f504ea 0x19b444d471791be))) (q (q (w 0x6744438897015e 0x35d453b888a8cdb 0x27ec3f788c710f2 0x5413780af1136) (w 0x754008800b03b2 0x19ac336865104f6 0x6744438275114e 0x76618285fe833b)) (q (w 0x1412137c6510bcd 0xc1429f42758ac6 0x9ee0ec88a71116 0x1a8c34e84071cb9) (w 0x179e55787f08a7f 0x764453827b0d9a 0xd6c00880150016 0x154c2e341d99ef2)))) (q (q (q (w 0x11c7bc87fa84f7 0x17fe00880150016 0x1b3427c818d0fe5 0x41444580f50a7e) (w 0x2bc7bc831d1136 0xc140ce889303aa 0x2c2ff880303b2 0x2432082c011002a)) (q (w 0x194444b86cb10a6 0x154c22c418d8d0a 0x167c2e441d98abe 0x1cfc4bd81d908b3) (w 0x75c2478f588a7f 0x19bc0c645ff83b6 0x12942ff84110c3e 0x2bc44d86d90a7e))) (q (q (w 0x224c0ed81d708f6 0x39cc453850f033a 0x39ec00880150016 0x171c2ff8f20831b) (w 0x1cfc2cd86db024a 0x20ec4538e991062 0x2c0c68803020a 0x6744498011002a)) (q (w 0x634401828507d6 0x2c008819d1126 0x762082c88b002a 0x49444d85c70bfe) (w 0x166c082873f015e 0x200c0ce88930db6 0x4400a800b031a 0x6362d78534820b))))) (q (q (q (q (w 0x140a0cecbdf1949 0x1cf45e641d78d9e 0x390c134880e83b3 0x115425284b50976) (w 0x112422783ad0756 0x166c7598d0d020a 0x41422a8449089e 0x4141d783ad0a56)) (q (w 0x2dc41cc41db8db6 0x2a62134c731073a 0x30cc00c83eb86ce 0x11ee3fd881701ea) (w 0x11c23d8e910fe1 0x113c0ed8c77075e 0x11ee08284550892 0x112422781db1d75))) (q (q (w 0x200229fc10508aa 0x76c63b8e7308f6 0x41422a8449089e 0x112422784551c86) (w 0x1b2c281447b820a 0xd940f483828bff 0xd9c55743839576 0x20043bc80190cd7)) (q (w 0x17fc3f885030d8e 0x17fe08283af0756 0x115472185011589 0x1fbc0828449089e) (w 0x3c2a280c5ff08f6 0x11540ed8c771ce6 0x17fc0828449089e 0x10d431885e68cdb)))) (q (q (q (w 0x200400c8367011e 0x14243368d690ac6 0x390c1d783ad0756 0x14042ff847b0fde) (w 0x41422a8449089e 0xeac57d447b8a7e 0x1fec23d883b075e 0x113c0ed8c77008e)) (q (w 0x11ee08284550892 0x8761f489370439 0x2bec2b181671075 0x16042dc45018a06) (w 0x3acc2f3c4b50a7f 0x1c4463286cb0a02 0xebc1d586f7156e 0x39cc40080470ff6))) (q (q (w 0x112422781db18ee 0x140623d810508aa 0x27fc1678e8d0485 0x1a6c31283490fde) (w 0xfbc28883a9100e 0x17d43e281dd1932 0x161476786cb1032 0x16e4632864f0cae)) (q (w 0xec455b87110e1a 0x1fec1d583a10fda 0x31dc7398801008e 0x1154224844f03b6) (w 0x11ec25a8501020a 0x641b38b0c8743 0x141436581170fe2 0x20ec73988010a06)))))) (q (q (q (q (q (w 0x11c3fd83af15f6 0x112422781db18ee 0x140608283ab08aa 0x14042b181670e21) (w 0xe847598afb1076 0x11c3fd83af0756 0x76c63b8e731002 0x41422a8449089e)) (q (w 0x17d40ee830e82cf 0x193c3288c650d96 0x641b383a18e2a 0x11c3fd83ab0762) (w 0x76c63b8e731002 0x41422a8449089e 0xe8200cc1670d26 0x11c3fd83ab0762))) (q (q (w 0x39cc40081670d26 0x112422781db18ee 0x1a321d0c10508aa 0xe841ad870b16ce) (w 0x20040b3847b096a 0x113c0ed8c771ce6 0x59e08284550892 0x30cc0b382751d65)) (q (w 0x11c3fd83ab0032 0x112422781db18ee 0x176200cc10508aa 0x1a143468c3b055e) (w 0x2bec41d41678e16 0x1fec1d783ab0032 0x113c0ed8c77008e 0x6608284550892)))) (q (q (q (w 0x13ca0edc6910a39 0x74c40c43a189b2 0x46c28441d38862 0x2ca402e8b248763) (w 0x464401405d85ee 0x51440144558216 0x47469a45018276 0x1fc03a88028bb3)) (q (w 0x1e404188028bff 0x1de03b8f668cdb 0x1eaa3b7c76f09e5 0xf4448247ed87d2) (w 0x37c24a80d48fe3 0x203e16f8a32900f 0x260a3f8c7f1102d 0xbf413f48318b0e))) (q (q (w 0x36d4658433d867a 0x156c403800c90a7 0x156c00648818ada 0x1b3c65948878ada) (w 0x226e2e98a64912f 0x34e244bc4e7112d 0x196438a489f86be 0xa745fa48c786d2)) (q (w 0x237601b8db8853b 0x1f6a46fcb8d065d 0x27e40ae490598ea 0xf22486c065047a) (w 0x164c4cd445d88ba 0xec61e983b0926f 0x372a4b5c55b0a0d 0x45c13a49e98d1e))))) (q (q (q (q (w 0x139c088850684eb 0x3b41d641118d9e 0xbc5cf40ed806e 0x9d469281650a0e) (w 0x34941d743ad8ac6 0x27ee63885be93f3 0xac086807b1075 0x285609e85309427)) (q (w 0x299622384510af1 0x2b1e57f84010019 0x1504248846b0c99 0x2c0e1eb8dc495ff) (w 0x232a599c2c70189 0x1cec56e8b35808e 0x1cb239dc8cd0da2 0x166c39d4ae395c6))) (q (q (w 0x2db434f8c208e77 0x4f441d473b8e76 0x19443424b6d828e 0x13045be86f296e3) (w 0x342446d4b7d810a 0x1cee39d88ce971b 0x32e40a8814b1c15 0x2f0c03483fe82a3)) (q (w 0x20ea1ffc4b51502 0x133a5cfc155029a 0x19bc5b84bc788d6 0x1a7c629872a96e3) (w 0x191c41a472b8da2 0x2b6403d847b0212 0x23240b18b1702be 0x6fc520885688f7)))) (q (q (q (w 0x191e46589cd0236 0x2f363968e23072d 0x1cb4397849d196a 0x1a7c35f88d10ca2) (w 0x30b65c6873d0da2 0xaa438a8ec90e21 0x172261ec35b1466 0x2dc44684c4b9b1e)) (q (w 0x12d45c686bf0e56 0x2dc6235857a8e57 0x232239dc73b11b1 0x1bc461686270e56) (w 0x236439d873d140a 0x1cae16a868c8c4f 0x58a39dc125119d 0xf9c7074c2d96da))) (q (q (w 0x1b2c6aa864c98cb 0x31ce76b8b6c98d7 0x20ec2078b6d0a61 0x3ba44ca4c8b8dbe) (w 0x332c6fd8412994b 0x32d66e9883a9967 0x33160a986e30a69 0x30a250c4a11665)) (q (w 0x2465c852d085a 0x5ac2bc442d801e 0x20ec52081b502e6 0x2bfc069807f00ea) (w 0x2db4216417388d6 0x20ec42b8d33119a 0x21e403f807502e6 0x5ce4678aff094a))))))) (q (q (q (q (q (q (w 0x10b60e08f0110ad 0x204a599c2851df9 0x12942df81c11a06 0x16fc0df88350226) (w 0x2db459988cf094a 0x123c296814310ae 0x58a663cefd15fe 0x204c0a181b501a6)) (q (w 0x16fc0df81c310ae 0x151c77e8aff094a 0x11ac326855d106a 0x34e6638b07119e) (w 0x1932583c6e319f9 0x2902572c4bf15ca 0x6ec34f86b11342 0x215c08b86d90e6a))) (q (q (w 0x12fc46785791a66 0x12943268493092a 0x30c446680d308d6 0x205c53549a195fe) (w 0x6dc33786470d0a 0x34cc42b86d90e6a 0x15142a388cf0b7e 0x23344d084e50aa6)) (q (w 0x2bfc25284ef1862 0x14aa4d0c0d311b6 0x2b9420385730a86 0x232c02388cd0dbe) (w 0x34c2358aff1342 0x1fc46e8b829343 0x137469c833091bb 0x30943d24a6b8d32)))) (q (q (q (w 0x13d407c87531a72 0x2374454806914d6 0x231c540842511a2 0xf9c42b801b1852) (w 0x270c0938b6d1186 0x1b7c4cd8b070a56 0x232c41a8047119a 0x133c2a985570a86)) (q (w 0x129446a88c50c9a 0x34c46d846b15fe 0x39ba46ec9a11192 0x177c46885d31e8a) (w 0x92c58c868d0412 0x22a416c806f0492 0xb5c5f049c38dca 0x1a3c37b86f905a2))) (q (q (w 0xb463288ab70d1a 0x23442e986251c2d 0x129446a88c505a2 0x204c247849308fe) (w 0x130c40989c30986 0x129446e8493091e 0x268446480d311b6 0x63c52081b485af)) (q (w 0x2b5406a418f812a 0x215c36c8ac1031e 0x233c25288791a66 0x134c0b984950926) (w 0x268416b84cd14ca 0x5ce0698aff08d6 0x5cc46686df1699 0x133464b84510ae6))))) (q (q (q (q (w 0x34c2358aff05ae 0x347c5b641739342 0x13440458ca5031f 0xb5e22884e308d6) (w 0x15da294c5290e5d 0x32945b682d71612 0x11ac43c8ac70a86 0x170c29442d781a6)) (q (w 0x15142a18ca505ae 0x11ac57f8879158e 0x12fc665864c85af 0x1932294c2d708d6) (w 0x7044098ccb0982 0x215c29488cf0b7e 0x129416b852d0286 0x6d216bc46b15fe))) (q (q (w 0x391476141b58162 0x154c2ab8ccb0186 0x30e0b982d715fe 0x124c294c98512fd) (w 0x170c061864d19da 0x5cc16b846b15fe 0x15cc271897e8187 0x30c2668c9708a2)) (q (w 0x30e06982d708d6 0x29045b98b0909a5 0x6e40b6885710f2 0x125442b8c3d0376) (w 0x233c3268d3308fe 0x21e446285630ab6 0x232c2358aff094a 0x236c06188cd008e)))) (q (q (q (w 0x363c32642d781a6 0x232c23585c30aa6 0x15ce06188cd008e 0x1cd41e9869d0a11) (w 0x6dc7188a410c8e 0x150c26688570372 0x16fc69985450a8e 0x15cc467857914ca)) (q (w 0x11ac57f84a505ae 0x233402388cb02e6 0x14a2061c0d30186 0x189a069c493091e) (w 0x1b6c29840c38186 0xb5e6218cc282e7 0x33d22a1c0250745 0x50c0b145738db6))) (q (q (w 0x1ce436d872e8b87 0x261655a883491bb 0x10ca4d0c285119d 0x1ce42b949c39426) (w 0x3ba44ce89848ae7 0x2fcc46e88570afe 0x3bf4509c7390dfe 0x2862560cb33119e)) (q (w 0x14d2572c0f50286 0x14b219bc6b9066e 0xf9c3014aff958e 0x2e0e26b86950a56) (w 0x343a5f0c07b0865 0x21e40b18c25810a 0x13ca61ecefd09d6 0x193441a8b7d0766)))))) (q (q (q (q (q (w 0x2db442b8081037e 0x148421688130286 0x13a426b8c3d0a46 0x10b677e84e31196) (w 0x16fc2528d790865 0x10b461681630a46 0x3bf443c84eb184a 0x1932216cefd1342)) (q (w 0x148677e842d17fa 0x3bf436d8ee90e5d 0x2a3a290c5210e02 0x234c4d2866f0db6) (w 0x2b0446883e7080e 0x15fc5f749a19dfa 0x23c31a4b7d9dfa 0x1c7c23684310866))) (q (q (w 0x20d44f985711bc6 0x2b044d08b7d156a 0x2e3459988cf0a42 0x2fcc42b49f38e12) (w 0x27024f9cefd13e6 0x3bf421689f30286 0x1ce0398cfe9583 0x20d42b8871f0c9e)) (q (w 0x2b0442b8ab51b7a 0x27cc36f852b0afe 0x233c77e842d10f2 0x1ce429089a11666) (w 0x1486086883a885b 0x2a24d0c3b509e5 0x189476540a98542 0x1bf446d42a18ba6)))) (q (q (q (w 0x234446488791506 0x27ce02388cd0542 0x58c0b28b6d10f9 0x232243ec079000e) (w 0x11c73b88cb0eb6 0xb941508813119a 0x1e4003826114b2 0x322a150c87d15fa)) (q (w 0x2966003800f09c6 0x194417284531781 0x3bf473b88db1026 0x23244f988cb14b2) (w 0xa84312862b11a2 0xa8643e8afd00f2 0x12d403887851185 0x234c43e82391cee))) (q (q (w 0x215a150c8cd0542 0x58c52086471212 0x11c15088c9158a 0xa8603c8007119a) (w 0x114e2e480c30b8d 0x135c5868c6b11a1 0x16542cf851b0d22 0xe641ad84530afe)) (q (w 0x232c0b181270e7e 0xa8402388db119e 0x1e468d88cd1dfa 0x191e2078d9a8543) (w 0x2ae4079854b158d 0xf2c43c8c73142a 0x141c352869d0a0a 0x51c0b9478589c6))))) (q (q (q (q (w 0x5ce46484e30812 0x114a43ec11b16fd 0x24262cd84538e7e 0x12dc4f9c1c10b7d) (w 0x215c40988c9142b 0x2db40a1807f010a 0x15fc2b6898494b3 0x26162718995194a)) (q (w 0x13bc2878a591365 0x4343c28a59130a 0x23240b980851076 0x204c2bf8e2482e7) (w 0x1e160b980751d2a 0x12dc0e08e010a5d 0x1fc43e88130d3a 0x138c0b98785196a))) (q (q (w 0x1e1648488ce82e7 0x13bc28789b302e6 0x5cc52c878482e7 0x58a0c7c18f02e7) (w 0x19320b9c18f02e6 0x94c2a8418f8abe 0x182c20942538a06 0x53e19c814f0452)) (q (w 0x1cba2a8ca330729 0x129c664460b8e0a 0x63e2a9818e8f0b 0x2616124806f0389) (w 0xd601a847507bd 0xf7e46481151079 0x1b7439a86b30675 0x1a3c16b87d28677)))) (q (q (q (w 0x2e4c07b87110e2a 0x11924d9c36705d6 0x4ec3fd44658902 0x10bc6794481828a) (w 0x3ab2217cdb30a62 0x1da3fdc4df09c2 0x174c31d4077898e 0x104424b8c9494b3)) (q (w 0x1b842058eea9583 0x13b62768a1695fb 0x1c8250bc5af02ed 0x7f471347218ad6) (w 0x5145a24b7d8d9a 0x2dfe02388b4968b 0x3d6c2f64bef9166 0x25245588840985b))) (q (q (w 0x20f261ec92d119a 0x31ae48d892b1562 0x31ce118805f0671 0x23644b88ab11099) (w 0x1b2c61648d99272 0x30b602389469563 0xeec5224c8b9272 0x43408d844e992b)) (q (w 0x154c2af8328992f 0x1140218a92994b 0xff438987e6808b 0xc8417d801887fb) (w 0x1c4e18e86cd0402 0x1d4c197869908c5 0xcc2549c7f508ae 0x1cd23f3c32f0fce)))))))) (q (q (q (q (q (q (q (w 0x32d637a868f1b82 0x330e2a9855f1215 0x3dca0dcc16d0371 0x15847844cc78e72) (w 0x33ce2b08f9a99db 0x27c267ec6251e95 0xa4404949f18e7e 0xa460a485008127)) (q (w 0x3b2280c5951bcd 0x9c46e640ed83aa 0x1d6e318875a84e3 0x34a25ec7050979) (w 0x1b1c39040d38b56 0x39636780e48e43 0x542687c6e11d4d 0x5146bb41518dbe))) (q (q (w 0x14a62d585289a67 0x7221fec04d07f9 0x1d6c1cf41c9820a 0x11ce0a08472873f) (w 0x2e6a3adc3bb0edd 0x1b2c3cc43a5874a 0x1e660de88a08edf 0x59a1d3c3a714d5)) (q (w 0x8e473741679812 0x35c15f80c49143 0x308c2a14a6b81be 0x622a1c4f309ea) (w 0x3c7434d4b9b801a 0x11c4984d359dea 0x30de61b82429aa3 0x355631183d50be5)))) (q (q (q (w 0x357609e81471011 0xd261a48347065d 0x1b7c2e98623137d 0x35a608c831c937f) (w 0x35de36d859b1b8d 0x362e2a9855f1c85 0x366e02380291265 0x12ec0e085870b79)) (q (w 0x36d616f83949b67 0xd2414786571839 0x22ca60ec7110e1a 0x18226e0c8c10052) (w 0x108a6e2c2b10572 0x5ba6e5c42508ba 0x2cfc1884dcd8b52 0x9ea6f3c2eb1bc3))) (q (q (w 0x11ac2e4427b8b2e 0xaf428e45978b8e 0x37ae23c80de857b 0x2f926fdc2131301) (w 0x38b2705c4e50aa6 0x42c4004e23869e 0xbfc4dd4e2b8232 0x1d5a718c13b1c5b)) (q (w 0x2c243db4e4383c6 0x39364dc81648f6f 0x2afc023893b1d0e 0x36a72cc0471276) (w 0x154c7ad84c30172 0x25542c38e7c81b7 0x225c16f8bf501b6 0x2c0440080911742))))) (q (q (q (q (w 0x229c0cd8b8f120e 0x57c4278c570a1e 0x2bb4692892b1cb2 0x11c49d8ee106ee) (w 0x1ae458040db82ca 0x21c4144890790fa 0x315c49d816501b6 0x200206dc15f008e)) (q (w 0x36c5b18ce71a4a 0x36e72c80471276 0x274a020c0410089 0x2002022ca391ede) (w 0x214a576c07f00ea 0x1b7c2d38535198a 0x4f440044e989d2 0x154c4d445a7828e))) (q (q (w 0xd5406d49a989ca 0x169c1448949171e 0x57c6928165120e 0x241a06dc6cf023a) (w 0x42c57942898d9e 0x326a579c2f70232 0x34847264b018d3e 0x36c49d80471292)) (q (w 0x136c26e8882971f 0x169c4dc816297eb 0x25245c781190216 0x26e606d893b008e) (w 0x2e3e27c8bf509e9 0x28425fac1471bbd 0x2e144794a1185ee 0x36c49d80471292)))) (q (q (q (w 0x14d41b78a16970b 0x13ac3ac871303e2 0x1d45768e2b05f6 0x383c36687ad105a) (w 0x29bc5e183e70e66 0x1b6c4dc88c100ca 0x36c49d80471292 0x1b940b184b5082e)) (q (w 0x160c2c487da8eb3 0xbcc3a689a119aa 0x21c400d82110d32 0x50c2d38333065e) (w 0x245c4b68759024e 0x2e1446080471292 0x1d6606d893b1372 0xa2c32a80cd0485))) (q (q (w 0x276c25a82d50e56 0x6942c1858919b6 0x245c4b6838b0712 0x1d644dc8b851182) (w 0x9946328420819b 0x252422d84ad076a 0x38ac0ad42d5808e 0x194037882d0162)) (q (w 0x23042438483084a 0x21c40a181bb1372 0x24ec0238949019a 0x120e2bf895501b6) (w 0x252443881431579 0x1d6606d893b008e 0x2df4163835304fd 0x1ac435c86b50e6a)))))) (q (q (q (q (q (w 0x1d6421283e70a6a 0x6dc0dd86db114e 0x24ec02389490286 0x12d4366887101b6) (w 0x99455983b30e66 0x164429b84db18fa 0x50c72b82d50906 0x25b42bf80cd10e2)) (q (w 0x105c0238949122e 0x33544aa80db1276 0x348440040cd92aa 0x11c4a48ce717ea) (w 0x24ac132c0db1276 0x363c5e340cd819a 0x26bc39f81251ce2 0x2524066859b0b4e))) (q (q (w 0x36c49d8265008e 0x4941aa8b7084cb 0x1a8c35c859b135e 0x334132893716aa) (w 0x24ec02389490db6 0x26d472740cd81b6 0x11c4a480cd12e2 0x367a066c0db1276)) (q (w 0x45c0b240db86fe 0xb1e0df85be84cb 0x1c5476485891b5d 0x12ec4f942d58e22) (w 0x16e4457868a86a7 0x2b645fa8a6086ff 0x23240df88350907 0x120e24188c88b4f)))) (q (q (q (w 0x131c32684e517c9 0x22c21984c10186 0x114c467475987a2 0x20063c688da88a7) (w 0x236a453c1731df9 0x1b7c4a248af9666 0x84c11e88d30bca 0x39b41ff45e58412)) (q (w 0x1f6c51787cf1bfe 0x9042ed8eb10912 0x235432986550eb6 0x15bc63e850f118a) (w 0x10841f385e500d2 0x22bc4678bc3096a 0x200446188c90776 0x236c216863b1dfa))) (q (q (w 0x291411c8b8d0bae 0x236c21688c90776 0x9040b988ca8483 0x2efa120c8db1dfa) (w 0x79c37b89e90f46 0x19445e08ab70e2a 0x15be76d851887ff 0x15fc22984b507fd)) (q (w 0x90462088c511aa 0x27a420c85188bb7 0x2adc38a83ff0d22 0x176c62080470ca2) (w 0x11c6ac868d090a 0x90432888c511aa 0x291456c8b2287ff 0x2324203873b0976))))) (q (q (q (q (w 0x9044698651192a 0xffc46681731196 0x904328868d094a 0xb2c328841a87ff) (w 0x35621ffc24107fe 0x10d220dc6511b3a 0x232456c823b0c7a 0x39b462083b70d1a)) (q (w 0x31c55b86f70df2 0x8e43728635118a 0x31441d985d70bf2 0x106c3288c4703c2) (w 0x78612083ff0c4e 0x10e4484805519c1 0x12e446484530862 0x342c34688cf094a))) (q (q (w 0xecc0f0881305b2 0x189c372863518a2 0x90432882390bae 0x18120f0c3ff0bf2) (w 0x2f62120c673041e 0x2ada1dbc6511956 0x194465589db0df2 0x106e1f48c5e87ff)) (q (w 0xc921ecc3d90a09 0x1cd2192c4090116 0x381a218c67d14ae 0x8c441d448583e6) (w 0x8a4170825c8bb7 0x17940418ba88bcb 0x7cc5d445e599f2 0x1cd22f2ccf90bca)))) (q (q (q (w 0x9fc56f867919a2 0x3a3c35986b705fa 0x8a437088790bca 0x12145d445e599f2) (w 0x33e42f2862b14d2 0x22a2242c22910f2 0x12f22f2c48503c2 0x389c32646278e7e)) (q (w 0x291a31ec6cb1eb6 0x206239dc27f14ae 0xf443b785ed08ee 0x1f3e77e8e4b0d96) (w 0x23442e984850c46 0x162c4e548018bca 0x3ab428e851900da 0x38418487fb0846))) (q (q (w 0xdb440c883b0766 0x8c4208844708fe 0x235470b861707ce 0x174c45486e1118a) (w 0x12141938e4b0d96 0xdb646688c91dfa 0xdb430884970675 0xdb640085e511a2)) (q (w 0x20041b68c730821 0x2ea4716883a86db 0xdb430f82310823 0x179446885d30dc2) (w 0x18460ff863c892f 0x18f643c870514ae 0x135c71d81271375 0x1844687873b05fa))))))) (q (q (q (q (q (q (w 0x18f443c86cb119a 0xdb430f822d092e 0x23442e98e4b0dc2 0x150428546118bca) (w 0x18f439a861109ca 0x1b2c24b811b07ba 0xdb430f822d1c96 0x179446885d30dc2)) (q (w 0x6fc3798834892f 0x233c7128d011026 0x124424f859f10ae 0x1c5a308c57f0b62) (w 0x1cd437a8a5703fe 0x1b2c43c83dd0c22 0x8b411884970822 0x236c370836d0c3e))) (q (q (w 0x392c46485d31dfa 0x8b62f288d11002 0x1c1432686671561 0x8c4307883b153a) (w 0x19dc36585d30dc2 0x174c43c873b0672 0x17944688e4b0d96 0xdb65d4822d0cf2)) (q (w 0x1ae427385db0685 0x392c3708ba906da 0x17b423b8ed48687 0x2c921b6c3dd0d96) (w 0x1394326836d0c1e 0x234472585d30d72 0x8b433b83430bca 0xd0c08d83dd0a12)))) (q (q (q (w 0x17944688e4b0d96 0x14d43098734845b 0xd0c7148ee88687 0x1a2435986a503fe) (w 0x1b844dd888d0672 0x22a40f088d10ba6 0xdb61168149090a 0x26ec19c82ff0bb5)) (q (w 0x8b6116836d173e 0x1ddc02484e10269 0x16dc2228d3712e6 0xabc3044135895a) (w 0x117c386436d8556 0x2b644e344118b72 0x161c2dd81c1037e 0x36ac651852088bf))) (q (q (w 0x125e4f5883a890b 0x16e425a804708bd 0x2234583445f8b0e 0x117c466857f0a43) (w 0x20d425a84828bb7 0xd4c2dd85b9037e 0x117e2ed845f119a 0x14d402c814f0469)) (q (w 0x1b8c446833916b6 0x314c11681530376 0x53e20b845f10ae 0x260c23284df0269) (w 0x231446a85b912e6 0x8b4469845f064e 0x4d60a788cd14aa 0x32d455b8f2f1979))))) (q (q (q (q (w 0x4d42bf85b70dba 0x3bf40238b9911b6 0x231446a814f119a 0x295411688d3082e) (w 0x6b42bf847a826b 0x8b409a89bb0d66 0x4d622f88570282 0x2de414a867d16c1)) (q (w 0x114c1cc839d0b3e 0x21e436e873f1616 0x4d4467878d045a 0x53e5eb8ae0826b) (w 0x181a0a9c73f0ea2 0x135c34a8331193a 0x6940ce422d8d32 0xd1e1a38c1f0f4e))) (q (q (w 0x7c1e384410f35 0x1644124824318fa 0xb3c1c5820b1052 0x1c44386828f068e) (w 0x78446188c511aa 0x10b446d8135008e 0xa3441443479192 0x13d42798543004a)) (q (w 0xa3634886f70df2 0x32c43268dfd00ed 0x188c2e984e90be2 0x215c40988d3080e) (w 0x121c2c482d90566 0x2344461847f1052 0x1de09a88a903c2 0xf1e01080270495)))) (q (q (q (w 0x2f7c6af8ae510ad 0x16dc40983c710fe 0x1dc5b3868b0976 0x1c441ad86db0766) (w 0x784146870d0c9e 0x232421688db11aa 0x26fc46940779152 0x4d446182090426)) (q (w 0x34a434081808883 0x13d4279802500ee 0xcb4199869905e6 0x2354146870d068e) (w 0x10b446d81351186 0x78446888c90882 0x60c0b340779152 0x195c386871514ee))) (q (q (w 0x150a146c9fb18e2 0xbce655870d0d22 0x1e3c3d187c711ad 0x90c00f879b0f0e) (w 0x12ac17986830492 0x110414680770b72 0x2354464842d11b6 0x22a40f088d1118a)) (q (w 0x1ed43c1898480ef 0x37b4106836b059e 0xa3609a88c311aa 0x82c1068e890691) (w 0xef40c1828d0422 0x31f42c18c751abe 0x16e42df88c311aa 0x30720c1c135096a)))))) (q (q (q (q (q (w 0x16b40d181bf1bba 0x230c46288d50b22 0x8362dc85bf026a 0x1c443bf86f90f39) (w 0x16fc46a828d038a 0x3e427a428d896a 0x30a43d2875309ba 0x1094034823f051a)) (q (w 0x16241de82d9059e 0x8340568829090e 0x11c46288d50306 0x1caa056c4b50b72) (w 0x12d405681838cb2 0x1dc50988db0f5e 0x232c0f08e4b11a2 0x19d203bc8a9119e))) (q (q (w 0x1f143fe8c9907de 0x16142c08ecf0f56 0x1a1415785b9015b 0x13bc46288d50d1a) (w 0x3b8c3e6420d896a 0x161464c804100da 0xcca146c3e90836 0xb3c1058eb10572)) (q (w 0xea428b80ab13fe 0x3b3c3e28c990a22 0x8341468cd50b02 0x230c27788c511aa) (w 0x83625a81351152 0x15a423383b91525 0xb3c3d081850f4a 0x1a342c386f902ce)))) (q (q (q (w 0x16fc2dc870d0e2a 0x12d40c1820d0cae 0x22a446188c511aa 0x59e0b988cd026a) (w 0x61631185d30f9d 0x2fdc06183e71385 0x1ad42e68be5102e 0xf4409a88a91186)) (q (w 0x1a343e58242841b 0x37ea146c4bb05b2 0x2b643ac83e7155a 0x84c106828d1026) (w 0x23241e8818511a6 0x230c46886cb02ce 0x7840b981351152 0x236c45488cf00ee))) (q (q (w 0x169a03bc077114e 0x16142dc41678382 0x78646781858956 0x49c0ad80650835) (w 0x1092106c3e90a3e 0x2b5a020c3f10082 0x1094032815b021a 0x12d472585b90a2e)) (q (w 0xa36093850f1192 0x12140ad8ee71195 0x49c146808f055f 0xa3603b82a1119e) (w 0x1dc04782a1055d 0x2cd408d8ac4855f 0xabe03b82af1482 0xbce52087491075))))) (q (q (q (q (w 0x76c3398f2f0159 0x33f44698b9915a6 0x70c468883505e6 0x78446288d505a2) (w 0xa3420b80770542 0x15fc2df80471c96 0x236c2dc858710ae 0x233c25a850f1dfa)) (q (w 0x3a341568334815b 0x1a4c37a8ec906fe 0xd6c36c87110e2a 0x204c0388a7111a6) (w 0x231425a828d015a 0x3bf446d81351186 0x8e40f088cf0a1e 0x3ac0ad40ad80ee))) (q (q (w 0x55a075ca411076 0x392c24282af01d2 0xa8405688c9011e 0x2b603b81350a1e) (w 0x2b44668167119d 0x135c5598daa82cf 0x59c42b89970286 0x233c20b80770b76)) (q (w 0x2b446681731196 0x78466a88c883c3 0xf9c66c41e1919e 0x20ea146ca81181a) (w 0x3a40b280df0062 0x12ec4098ad905ca 0xa8446784a5096a 0xabe46785bf00ee)))) (q (q (q (w 0x23c0b385c310ad 0x2b44668077082e 0x50c72b4167855e 0x2545b6849685a3) (w 0x204c41a82e5100e 0xb4442b8353037e 0x2b446688cf055e 0xb52179c0770542)) (q (w 0x2a7c06282a91512 0x6fc409883505ca 0x233c462885706a6 0x1bf446d82a102ce) (w 0xbcc43c8077055e 0x70c538881285ab 0x44c2e2883506b6 0x50c0ad80eb01ea))) (q (q (w 0x5cc465857f05aa 0x78446780ad119a 0xabc37e88db0542 0x3212075c87900ee) (w 0x10945b6883b07ce 0xa8407580650106 0x1b6c03b81671192 0x16dc05688cd0afe)) (q (w 0x1de46781e1055e 0x1cfc4d7889d0195 0x141423480ad80ee 0x30c46680471196) (w 0x2b606180ac8197 0x38841e383891a71 0x2cf416c82490306 0x22a4771813100de))))))))) (q (q (q (q (q (q (q (q (w 0x26c4150857f10ae 0x1324464881308a6 0x46c41d80ad098a 0x231446a80cb021a) (w 0x232c2da81351186 0x236c03b88cd008e 0x25ec06184a51dfa 0x167c22940ad80ee)) (q (w 0x232c2da80ad031e 0x242403b88cd008e 0x126c789407780ee 0x57c0858802815b) (w 0x218c7388d17141e 0x16ec0e181bf103e 0x2dca061c93d1082 0x2f2065c19302da))) (q (q (w 0x35423784cd0922 0x2f6058807501ba 0x31da06ec9071741 0x26f421a846d091e) (w 0xf443658bb30c62 0x4d61058c3681d7 0x2c142808ec51d75 0x11b42808c7682cf)) (q (w 0x15846b785cb113a 0x63e2ca89ae82e7 0x1da0f0c92700ed 0xdec03b42a19772) (w 0x16542cf8c76855f 0xbce36c860a85ab 0xcd61a787a71c45 0x2c821a3c0291aa1)))) (q (q (q (w 0x6e456a43018602 0xdae0868018869f 0x191a1bdc55f07b1 0x4e400c43a9828e) (w 0x24ea20dcd150773 0x182a216c949008e 0x18b437444418b4a 0x1a846a444538d7e)) (q (w 0x169450589e288bf 0xd7c61344658e0a 0x11be2b185c688cf 0xcbc1a482b118a9) (w 0x198439a447b8662 0x177c01f8d288907 0x6426e8461004e 0x274c27a8a7709f2))) (q (q (w 0x121607a81090226 0x7342038be10031 0xcc41588c14892f 0x6224dc2eb131a) (w 0x13a66d4815d00f6 0x140636d85a51335 0x622a1c553135d 0x15a66738d2117ea)) (q (w 0xee22c8cd250031 0xc740fb815f1096 0x1b3c6b28ac88b4f 0x9fc52b83588bb7) (w 0x17962808c6c8bbf 0x62308c08f0fd5 0x5245fa8b1710b6 0x6dc24f81b28c27))))) (q (q (q (q (w 0x18b6177899e893f 0x20fa31ec13b0031 0xce2326c841008e 0x24ca330c05300a2) (w 0x2b32333c941008e 0x13841fc42a38546 0x1a0e023892e8d03 0x2502015c02b089d)) (q (w 0x300449e444f9b36 0xd1e1a3893e8dc3 0x74a123c1df048d 0x74e2e9840707aa) (w 0xbca374c3db0019 0x38b400c42f38b2a 0x1c5e08289110de7 0x1cae77b810f0031))) (q (q (w 0x14a2314c73d0c51 0x172a294c677081a 0x117c54a47598992 0x2a0c35e88f288bf) (w 0x11c472845f11c2 0x1dde31088e90c52 0x238a3bfcb8118fd 0x1dde58987770d82)) (q (w 0x623c3c06f1db9 0x1cf40a747b580fe 0x349409d87b4829f 0x13da3e3c15f02ca) (w 0x623e5cc810d2a 0x34cc3df47cd8462 0x20723dfc8430292 0xeec3e547cf9c4a)))) (q (q (q (w 0x1fae57781928f97 0x30fa3fdc5811ec1 0x221c1ec48018ca2 0xee40af43d9801a) (w 0x4cc1f8851e9027 0x20d600181069033 0x3c9a0a8c5af02a1 0x1243cc483b9576)) (q (w 0x212e175832f065a 0x6242bc13d0a5d 0x19e42f5485b828e 0x4145af45eb9466) (w 0x229e33b8d8890f3 0x6ec0038d3f0bed 0x3a72454c14302a2 0xf842e548af99ee))) (q (q (w 0x216c65c43e18ac2 0x4d4601898a9187 0x7941758327013e 0x176e2ed8076918b) (w 0xc9c04f8365113d 0x32e2464c30f113f 0x57a461c8c3027a 0x1642465cb1706d6)) (q (w 0x4541bc8d21164e 0x17ac1cc48cd941a 0x4145418e99108a 0x1cf46fc80770d3e) (w 0x17ae3108a050da6 0x24844588a5f07f5 0x24c474888b287f7 0xc9c22f83fb0bd6)))))) (q (q (q (q (q (w 0x1cf46fc80770eee 0x18a431081d90da6 0x7943ad892a87f7 0x76449d48cf92be) (w 0x33403b88cf03b3 0x117c31083fb1182 0x18a43bb83270d7a 0x10b44da8adc87f7)) (q (w 0xfec36986e519f6 0x117e39e839887f7 0x18a44598bb506b6 0x3a444f0477787f6) (w 0x18a445886e5140a 0x17ac0f686211242 0x1dc3bb893083db 0x1b4c39e8df915ba))) (q (q (w 0x7b61fd81ed0c42 0x128a1fdc4e512d5 0x39c440944a38806 0x354c3ae45eb9a2e) (w 0x10d2310c4c5097e 0x3e8a314c40b1656 0x4c5cd400d801a 0x159c52585570da7)) (q (w 0x1b4e00b86d28aaf 0x3b2c12f85cd1789 0x16ac516475d8456 0x194468547778cee) (w 0x36009800c9027 0x4e2ae85710da5 0x233e2ac856b0da5 0x14a608285291da6)))) (q (q (q (w 0xcc2468c4c50da5 0x3d7a464c2eb1192 0x165436947a38f46 0x1d642e3889d11a7) (w 0x171c26488d28eb3 0x23dc38748d58b96 0x1afc31b470f86ca 0x18de0f686f10dda)) (q (w 0x182a376c1411a7d 0x94c283460b8db6 0x94e38085590d8e 0x155a46bc37900ed) (w 0x1d1431b48db81a6 0x1a7c57447458da2 0x194432b8c9891ef 0x24265ac8164920f))) (q (q (w 0x1da48bc2cb1d61 0x126451649379dc2 0x251636d85ab12fe 0x140c2d28f5b1b91) (w 0x3b344c88bd116f6 0x22d436d84e3128a 0x25ae39c80290d8e 0x26162bf85af1595)) (q (w 0x1b3c6a18db71401 0x266e55788b89317 0x249c33c85690825 0x141c2a287351aca) (w 0x21d46a1898b18da 0x371c4b5817d0b6a 0x151627186db0a56 0x230c56483dd1335))))) (q (q (q (q (w 0xd9c4d988bb172e 0x21d4456854500ee 0x138c6e3896b1182 0x19ac45c45458db6) (w 0x151436786cb00ee 0x15164b588c1130a 0x31b245dc69f0e69 0x371c24c88bb172e)) (q (w 0x151422885ab12fe 0x5f42da86db09c6 0x196c3ed454592d6 0x3f4719874d1d5e) (w 0x1c5434886f701ee 0xd9c71787111726 0x30940b2465b85d6 0x249e40b8b631177))) (q (q (w 0x20442df85eb0bc1 0x249c4588e77096a 0x230443a834d1172 0x61432d45e192d6) (w 0x22b42f080770cb7 0x3d44b588c1117a 0x1dc4ea85e0924f 0x230427789271bde)) (q (w 0x15162a288b512d6 0x16fc25a85691161 0x230c20945e1837e 0x2c5c2968e9505a2) (w 0x50c2d785c30ad2 0x1dc43a85e110aa 0x178602388b51d32 0x1e4636d87910b75)))) (q (q (q (w 0x23045f98855037e 0x22cc02388b50bc2 0x33d419445458a8a 0x1b6c39c85710aba) (w 0x30122f0cd4b17de 0x1b6c03949278db6 0x1c7c3278d4b17de 0x1ce2f083810e72)) (q (w 0x27422f0ceab171d 0x52c3a4497f822e 0x22a459c414b8b5e 0x50c36d88750e6a) (w 0x151441988550b5e 0x212c1548c1e9153 0x7740ff89d304fe 0x193c3f786e90bea))) (q (q (w 0x1dc66f828f1172 0x14d43888ab70e1a 0x1ac435986f506aa 0x2974454869f0d5e) (w 0x50c0a588b302de 0x21546bf85af05a2 0x1cc4608875117a 0x151441986db0a1e)) (q (w 0x16b40d1898c82df 0x12d4374c5b90b7e 0x3b5a4c2c8b11153 0x138c5fe898b910e) (w 0x2bec4c28076933f 0x22c425a84210766 0xf9c09e87ef133e 0x45c5a68ec3132a))))))) (q (q (q (q (q (q (w 0x5924cfc6db09c6 0x261420b808b090a 0x267c45983531022 0xcba4c2c0731182) (w 0x16fc2d682e90346 0x22e425a81f10b72 0x15a408a834d1162 0x1cc460898500ee)) (q (w 0x51c24284e88347 0x22c5358077001e 0x2044458809d0ad2 0x16e41a984a5096a) (w 0xd6c4cd49858336 0x27446db88770d96 0x22cc27181170ada 0x16ac2d28329130a))) (q (q (w 0x23040b781a30afe 0x5be2a2883300e6 0x22b44588f950439 0x3b6c4ed41a3917a) (w 0x22e43288aaf19ee 0x22f44568117102e 0xe241c584110346 0xcbc34884d70d2a)) (q (w 0x146c3fd851f1c12 0x4c445989891eaa 0x1cc4608f350b0e 0x8761a487108347) (w 0x1ea43cb83f50fcd 0x8741c787b90f7a 0x13415886910822 0x147c70489890a36)))) (q (q (q (w 0x68c45e88ad0ff6 0x1cc460816f116a 0x127a10ec5451066 0x1ec19487ef02d6) (w 0x45c0ae89d11b52 0x127c02388b2893f 0xcba24fc1271b9a 0x215424f8989043a)) (q (w 0x20cc0b788b50346 0x1764459421d8a8a 0x1dc1bc832f05d2 0x11c1bcc833131a) (w 0x197c61d86868f2f 0x18043dc87a90f3a 0xcc415883fd071e 0x1e5c34986f903b6))) (q (q (w 0x105c10e85850b02 0x22b445e80731182 0x20cc0b788b50346 0xbac60e43fd8a8a) (w 0xa3c60f82b10662 0x22f445687110e1a 0x1ea661a8f168cbf 0x16043cb81a30cbd)) (q (w 0x5bc45a821d0b0a 0x151441980731182 0x68c42a849f07fa 0x1514419816f116a) (w 0x109408b8abc843b 0x22cc41981270a2e 0x30ec60f43fd808e 0x197c76487150d1a))))) (q (q (q (q (w 0x11c1fe83790f52 0x230445e88ad096a 0x151441981a300e6 0x16042c2821d1162) (w 0x22c466a816f116a 0xa45f74073843a 0x31ea0b7cbf3116a 0x38b43f741a3911a)) (q (w 0x5343f741a38346 0x36fa0a6c1a302aa 0x22ac0a688ab0292 0x68e6298520829b) (w 0x5360a688b11156 0x87642a85af0a41 0x8721bccf1f0a41 0x5344198379037e))) (q (q (w 0x16c4729414d9156 0x15fc2dd81bf10aa 0x1c545148a6c843b 0xbfc14d87ef1166) (w 0x8c43078e9906ce 0xce4624833d08e6 0x2d6c59c80771376 0x215440881ab0282)) (q (w 0x230443a81bf0386 0x6ae36e87351eee 0x204445881411439 0x161c25d84b510aa) (w 0x6ae0d585bb0b7e 0xd6c1b38bbd00ed 0x1bd44dd8711174e 0x23040d5869f0d66)))) (q (q (q (w 0x39ac28d41ab9eee 0x1c44188869101fa 0x1dc4dd836705d2 0x5bc5c481411182) (w 0x8742dd85b3037e 0x22ac2da81ab0afe 0x338a0b7c14d116a 0x26ec0ad8da905fe)) (q (w 0x8760a68b7e8357 0x16ec0e08d031021 0x2e9c0a088550b0e 0xfbc17887348383) (w 0x221c2dc84250afe 0xbc408850b096e 0x14c45887ef1a7e 0x1a9435c82ff00ca))) (q (q (w 0xce40ad81ab0d66 0x1b7408b81c11376 0x5bc41988b51156 0xbe10e88b3029a) (w 0x3c0a0a6c5b11ed5 0x1ac4284416f8b62 0x1cc01741ab8d3e 0xbc6d688b6805f)) (q (w 0x167c2ab897a80e7 0x1ce01788b700e6 0x11a402382751165 0x167c2cd8329116a) (w 0x70601788b70b2a 0xbc45b873f08dd 0x171a10ec0730382 0x22cc02388b511b6)))))) (q (q (q (q (q (w 0x1cfc03981c1043a 0x22da039c02f116e 0x32920e0c02f024a 0x22cc2e485cb0b3e) (w 0x1cfc0e088b5008e 0x1da0e0c02f116e 0x1104194421d94f6 0x70439f846b01a6)) (q (w 0x22dc02388b50db6 0x22d42cd85c7005e 0xbc45b873f008e 0xca4652818e8537) (w 0xbc45b84c5097e 0x22ac36e8ae085e3 0x141407a89d51bde 0x329446a84cf08d2))) (q (q (w 0x230439f80731066 0xbc401788b712d6 0x363c0e0829b1166 0xbc45b873f0382) (w 0x1ce34f8898805f 0x37ba0e0c1271381 0x10046c6429b81ea 0xca60238dc085e3)) (q (w 0x1da1bcc3d10edd 0x45403b41218242 0x11442d28cb2822b 0xbee17d807687fb) (w 0x24d21bdc11b06f5 0x3ac2200c96d0052 0x1ce4547866f039e 0x73e36c888b1b7a)))) (q (q (q (w 0x24c434a84190709 0x1dc28d851f0d0a 0x2794098864f0cc6 0x33b443086d30e3e) (w 0x15fc3708af105e6 0x33d45e881cf0cde 0x36f437f86d9151e 0xa4445850f0e72)) (q (w 0x222c37e41cf808e 0x73c1948029070b 0x35aa0e7c0470e12 0x4c46ec43298b46) (w 0x11ce2648a968833 0x34a0fcc62503f1 0xaea069c1250e7e 0xd5403b449f856e))) (q (q (w 0xc7e18f807686ab 0x1da191c32300ed 0xdbc03b43218642 0xdde1bb807686df) (w 0x1da08ec11d00ed 0x42c03b431d863a 0x46608c80768217 0x1da2a2c6c300ed)) (q (w 0x1b3c03b45958d92 0x1b0e36680768cbf 0x1da0fbc1f700ed 0xc141c342f785ee) (w 0xc5e18b8076870f 0x1da17cc2f900ed 0x80403b41fd83fa 0x80e18282028403))))) (q (q (q (q (w 0x1da103c305040d 0x283403b43198632 0x3c618280f08d93 0x1da366cb2900ed) (w 0x2bec03b46cf964e 0x1e5e59b80768edf 0x2de23dccb3100ed 0x364403b47e7860a)) (q (w 0x204663380768fdf 0x1da30ec61d00ed 0x268c03b485596c6 0x221e4d6807690eb) (w 0x1da44ccce700ed 0x35f403b48ab9be6 0x22c66b28076915b 0x1da459cd9300ed))) (q (q (w 0x393c03b48b99bea 0x23065ca8076917b 0x1da46dcd7500ed 0x20e403b496b9952) (w 0x261661c80769073 0x1da30cc61900ed 0x88c03b499b9cc2 0x267e69080768447)) (q (w 0x1da4d0cc9f00ed 0xc1472249a3994e 0x26e655f8076935b 0x1da4e0ce3900ed) (w 0xb3403b434d869a 0x85610a8076859b 0x1da0f8c1f100ed 0xd2c03b477d8efa)))) (q (q (q (w 0x270e67480768697 0x1da3d8c7b100ed 0xc145ee47238e46 0x17662ec8076938f) (w 0x1da4e5ca8500ed 0x3de403b40e581ca 0x2786500807693ab 0x1da088c11100ed)) (q (w 0xc146a341d783ae 0x225e44b807693cb 0x236202ec05d00ed 0xc1461e48d9860a) (w 0x1c4e389807693d3 0x1da091c12300ed 0x284403b49a99352 0x336066807693d7))) (q (q (w 0x1da4f9cb0100ed 0x2bcc03b49fb9ad2 0xa2614480769403 0x1da2d3c5a700ed) (w 0x30c03b45698ad2 0x115622a80768187 0x1fc206ec0dd00ed 0x184403b47f1860a)) (q (w 0x19fe33f80768c23 0x1da466c8cd00ed 0xc141bc45eb8bd6 0x1de0fc8076860b) (w 0x7e61e18a0303d5 0xde649c81ed1265 0x34921e1c2d90495 0x174c6aa49ad935a)))))))) (q (q (q (q (q (q (w 0x282e1678e829407 0x1932506c7430731 0x28341ad83811c6a 0x1e3471f892d1386) (w 0x2846447877c941b 0x2394175875113d1 0x1d464478a0d1422 0x34e2509c0f50b89)) (q (w 0x3ec6d38a17984e 0xbac5218b930206 0x2504166890e945b 0x1a4c37a83310426) (w 0x2834216888f0e22 0x1cfc3a888b511ca 0x369c50b8330859b 0xbac5c9810301f6))) (q (q (w 0x10b447e8943059a 0x22d449688e5141a 0xb3639f8b3f0ea2 0xd6c388869116e9) (w 0x24b4506842d1c82 0x56a166c2cd024e 0x1e923a8c39d1f42 0x1dcc09b83890716)) (q (w 0x2b82487c0050ea6 0x193250bc6dd043a 0x1cfc50b8e991616 0x2834216892d111e) (w 0x2cbc2f84a17859a 0x1a2c21286a10412 0x9241d981dd0c9e 0xf0c5d584b91142)))) (q (q (q (w 0x1b9416c806f1632 0x1092517c239082e 0xf2520c249161e 0x8e450b4a458226) (w 0x285c50888b4942f 0x3a643cf864c9423 0x24b450b88b51422 0xb361668a0d085a)) (q (w 0x1e7e2ad856d0da5 0x28362cf873f1895 0x2354148803b15c1 0xa54369855f06f6) (w 0x28341cc839d097a 0x223c16686dd0e7e 0x141a25ec93d0077 0x235627289a91b06))) (q (q (w 0x139c508cd251005 0x1b2c282850707ba 0x7bc1088a0a942f 0x1eac222878f0eae) (w 0x3dc37b86571d92 0x210471787110e2a 0x285c2b085631292 0x175c58186d308fe)) (q (w 0x3d416688fd1286 0x2e4c175830f0046 0x282e2da84bd11ca 0x2abc4a4874307c1) (w 0x282c50bc2cd127e 0xb7c7084a0b882e 0x2447ad84c30172 0x187430c88970abe))))) (q (q (q (q (w 0xeb4144880301ba 0x24dc0f081651a4a 0x223c505865f023a 0x285a05cc417059a) (w 0x2e42a988d50d96 0x16d425e88e5059a 0x227436940b9882e 0x196a06ec74303a2)) (q (w 0xc9c04f87110c8a 0x11c43141d186ce 0x12fc468461d90c2 0x196e2a38176897f) (w 0x166c2e4860b097d 0x101c675849691a3 0x26d46de871e892f 0x3c0238fc8a312e2))) (q (q (w 0x19dc39a48d58b5e 0x101c36f852b0d62 0x196477d879a9417 0x1b64429479b8ca2) (w 0x138c5fe48538ba6 0x46c4f285f4942f 0x279628185050d6a 0x182a523c11b1535)) (q (w 0x23da2c9c5930e7e 0x138c4e2869d0e7e 0x36042c986d28c17 0x4f429945938c16) (w 0x164c2af8553002e 0x10cc74a802a8c17 0xf4c42d402b89fe 0x16642aa802b0a12)))) (q (q (q (w 0x1b4c25f8ac70a66 0x157c2a984e3020a 0x246a015c60b0b26 0x24cc49681cf02ce) (w 0x14ce14284ff8e86 0x345420d88c102bd 0x9c77f441b9132 0x19445e088011852)) (q (w 0x16661b383c08b27 0x182e34e86ad0645 0xcc419682d7121d 0x2452400c69909ba) (w 0x23de69981491c5a 0x23de47b8149162d 0x251a06dc73901b5 0x23de02388f111ee))) (q (q (w 0x846108812d0661 0x111c228857b1139 0x49423589ae8af7 0x50c66941258b36) (w 0x348a1abc3570a6a 0x42422449c580f6 0x2c2414844498226 0x3b745458f709497)) (q (w 0x29a637288a094c3 0x2986530893f0d96 0x1b32019c033014d 0x19b40b240a78522) (w 0x31da30cc11d0c32 0x4744d48b0313e2 0x27841ee824e8cdb 0x78433688d7055e)))))) (q (q (q (q (q (w 0x27e2127c11d111e 0x93c6d88db70246 0x48e08e888f0d96 0x250409386931bb1) (w 0x153436c80f30e22 0x3d6c47285e909da 0x139c0538a6511b6 0x2408882fb112e)) (q (w 0xd6c30c88b5023a 0x235c44781e10cda 0x48c15789490d96 0x4746924111926e) (w 0x188c29289408247 0x239409388b50fe2 0x3094608816101d6 0x1aac35c86b509ca))) (q (q (w 0x223c47a88171006 0x25241b380b881d7 0x24f41d685611082 0x139c283891d111e) (w 0x4440758d251006 0x14dc3d5424f8d96 0x6fc6368cdb0f0a 0x1eaa1d6c5b502fa)) (q (w 0x16fc2dd84ad0b06 0x12b40d28cd4895b 0x21041fd801708fe 0x1c2471787a5075a) (w 0x139c6db88fd1286 0x1f6c07e874c875b 0x160c7a682191726 0x336c2dd84ad1282)))) (q (q (q (w 0x33d40df847f0db2 0x156439c8841002e 0xe241d689491a96 0x250c1978a910716) (w 0x36dc070891d11fa 0x49c17584e70a0e 0x5e0af8a0f02be 0x5c472829102bd)) (q (w 0x3ac6928803049e 0x207a00bc1110d96 0x218c0b285ff142a 0x2474004815f0282) (w 0x17fc530881e81d7 0x36e40b288b500ca 0x2448e80eb11ca 0x2bc45ab40eb9b2a))) (q (q (w 0x3ac49e84bd02be 0x142435581ab0222 0x5e365801707ba 0x1b2c00b8a05128d) (w 0x112c2668a6a802f 0x1bb404a898708a2 0x3ae00480070226 0x251a0d5ca831259)) (q (w 0x6ac48e424f8e7a 0x24fc127863315ba 0x25220d5c9470dde 0x6ae4a381ab19f6) (w 0x6aa127cb57162d 0xa420d5c9470da2 0x114c48e43ad9382 0x1514502444b928e))))) (q (q (q (q (w 0x1b044964453928e 0x1a54400447f928e 0x14261ad8310895b 0x404175873d1bc1) (w 0x114e4a3847f08a6 0x6ac2298d0511c9 0x38dc2254453928e 0x22d41098f07127e)) (q (w 0xe7416581ed1282 0x112e4a381ab0da2 0x112c40f880f08bd 0x223c1ce87631292) (w 0x1cf42298841128e 0x1b5c0a7444b928e 0x6ac2298841029f 0x117a0d5c947111e))) (q (q (w 0x6ac472844b11ae 0x6ae4a384531082 0x283a225c1bf14a9 0x19443a0893f19fa) (w 0x26cc38a881f1282 0x2e449e8e770896 0x4044968ac5123a 0x28cc5c9884101ea)) (q (w 0x23f4447835b03c2 0xae452144538472 0x14e42fd445f856a 0x12243d58dcf1d92) (w 0x11fe32c87a50cae 0xd4c1bf86a710c5 0x14e625d8e771082 0xd4c242853b10c5)))) (q (q (w 0x252444784ef13d2 0x2bac3ba453b85d6 0x14ec4964545958a 0x194449f8b410a8a) (w 0x25241758d0b0c9e 0x324c49f453b923a 0x12ec29c853b130a 0x273c49e881f14ae)) (q (w 0x1cfc16582e505c2 0x25242298399072a 0xd32229c88f0dfa 0x1844496893f1426) (w 0x3d0c1ad888f0446 0x6944c6453986b6 0x49c2df85b9141e 0x14ee49e815f1b72))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,10847144930335655264275),(2,1805979735667294212),(6,981900731069595794),(9,139103053660317),(11,1031441976707416150),(12,9798992004),(20,16980287575),(21,123709488275657),(23,1376296),(25,918828893057712269),(26,116561655931021),(28,604184865318429938479321612437),(29,123709420920918),(30,59243416400319521383055493),(32,391857152945741831),(34,262463237633904823839481896966),(35,712789),(46,12282028084),(48,7181353014),(51,40136872173575),(56,31133049948873632766033936),(57,1130524467044843668),(59,69823915646403678597095476),(64,923348437818286213),(73,1207024624592855044),(79,1491011),(83,100614173016116),(84,918838238302544004),(85,563003834994483255),(86,126457260597391),(87,1335399),(89,542270936400149693301561327748),(92,1013427569674494012),(93,609136323133382041685091147919),(94,8265042161715047964807),(96,113261979762831),(97,8265105201110352314420),(101,56825490983126115453902988),(102,16912449588),(105,15101255887),(108,12282282143),(109,16980541613),(110,1139534415548596412),(114,117111143235636),(116,1204360),(117,554663635899451042296440619141),(118,896314743211597958),(120,100067571884085),(130,163),(133,10000425012),(135,8117526762517597233299),(136,1031441976706908212),(138,10537312308),(140,10000310324),(142,14295408692),(144,117108525670452),(145,14295294004),(146,15101255885),(151,68726255288380),(154,247725470450524196),(165,118208171581587),(166,1126035160665677974),(167,1121496923804811421),(168,1040449722295509124),(169,1108009215673516189),(179,9445872500154436321481),(183,113810125013137),(185,9445872500154436329558),(189,1004404982089474194),(191,4058747614811174461495),(192,216195324652478471),(193,68724845813801),(194,6510272591),(195,981897982156128310),(198,9076766473646993825942),(199,15101296859),(200,8154397711225463095432),(206,15053020599038238785567),(209,118209781702729),(211,13503503106795610161193),(213,14362280022),(214,1126026365579485343),(218,8191070525740255682695),(220,999901932285042830),(222,67),(224,1040449725517078551),(227,97309530832932),(228,1153043561941557398),(229,17614035657403322253988199937570127876),(230,127008023060627),(231,1139537705156812855),(232,37782510923150869070675997),(233,623995532835157858552481652869),(235,990909030104334388),(236,1135044009724444756),(237,67625804152854),(240,103915527094324),(245,454892702778163205),(246,2040039),(247,10773348923201055662084),(248,125906028044340),(251,92919806599220),(252,454910295165534213),(254,125905692565556),(256,125905155432500),(257,774711505958502453),(258,1026915284316102788),(259,1026915284114505781),(262,5460673146664767840329),(264,247725470047789063),(266,1153047960726339636),(269,262460819745340580137078677510),(270,140748361179188),(271,727939572700668332718904606729),(273,123159597883444),(278,74357129228998971589320742),(281,819750800968704134),(282,1035923583082487942),(283,1035927981732978822),(288,56631425884201),(290,980480549788283978516755890204),(291,238715522014035976),(294,118211795378312),(295,117659959279749),(297,626464763342024317485643481222),(301,711654512695975969),(306,14295474312),(307,174826577117214),(308,140754334498978),(309,1806001728584532012),(311,563005483322351657),(312,95117487751301),(313,7933036810931673301127),(314,123709353918621),(316,43984559145005),(317,1153045214363558047),(318,56630687752199),(319,102266259734690),(320,5369077797),(322,16980386007),(324,117107183362100),(326,4990022472861050915551807011364884),(328,100615448461398),(333,671105067646361629),(334,108312969576589),(336,125906632122420),(337,9003056068993060675757),(338,77380587534779238151594132),(343,16980090932),(345,495452588557656105),(347,30239925592079),(350,40878466961410816243257568673749418006),(355,53331682910237),(358,123709421158486),(360,14430101663),(361,144295676237479092629783422816950273032236),(362,1013432526067826774),(363,463924641380319239),(376,968387732828618887),(377,140752992346331),(378,391858251249393671),(379,12282388532),(380,12550823988),(381,12013690932),(384,9224218816399730253971),(385,136904567349449),(386,70126147137343280607723573),(387,4501446951832683716645),(388,391853304319385607),(389,436889300727308295),(395,98417364869172),(396,103914923008052),(397,2150158273188931589491075288940550),(398,103365100077108),(399,1098981675118133300),(400,1098981675118002228),(401,1098976176620339252),(402,64987179291709346206105745),(404,1153045211410325654),(405,3099179117818564100100),(410,37481238784529428497416236),(411,74357129229051205103542439),(412,12282282134),(413,130856783372454),(414,9076622338665963864214),(415,135252212474006),(416,51682885672982),(417,619044377103992116526489854102),(419,139103523487844),(420,33539064520726),(421,140748831080500),(422,81372249890868),(423,67101913865684573723173006),(424,4501284810151336255514),(425,6509813777),(426,134152365252660),(427,4990076945549982334363380362035355),(437,117107988676740),(438,56629546852399),(439,12685107252),(440,140748831080605),(442,77380587539282836839481501),(443,12684992564),(444,116556286443604),(445,123709353992325),(447,1126035153283055664),(449,68726255165485),(450,139102449377364),(451,9298010295745312423989),(454,130307430523052),(456,3800421132488084480022),(463,76473118411317473239965865),(464,5839167556),(465,262473514794756239832910438404),(466,14647138180724011745284),(467,2150145892881106406623418683408388),(468,127008023134343),(469,887298196832829572),(470,1031424930115928116),(471,950348591616016516),(472,1098995421161267333),(475,123315045764147695556632642),(476,87421308944516),(479,270246217769000979),(480,68723503702052),(481,22542404427784),(482,168797667967603080935804582264696155029510),(483,37936372719621),(484,11953940565911115702276),(492,8043739796118229385349),(495,900801843922632732),(496,9445872501804441968840),(497,1026937276696404100),(498,8412710707491904209032),(501,68723033743380),(508,262474421489161483201370275844),(509,1098998719897116820),(510,1108011966868938952),(511,309517050082158481844046512172),(512,68176902283348),(520,563017030140936269),(521,1035941177416278150),(522,1035945575865442438),(524,3800421122591674408991),(525,110511589589044),(534,138552828133500),(535,74357535124984168784773257),(536,74357424408485979290435746),(542,563017030878732317),(543,441397847553171511),(544,140753998930135),(545,232759024621528827622867386372),(546,15053020595190753755202),(548,923326994590113926),(549,53331213148189),(550,117108055801989),(551,139103657705574),(553,963865989111005239),(554,963852242866847796),(555,14647106643980540108804),(556,140752589553871),(558,11953940565911451246596),(559,61026586763311),(561,391858252457369607),(562,544759813907196506535418372228),(563,8389091381),(567,1153045214564884637),(569,8302016734450324480084),(573,307041168527744598310457147414),(575,170159628709955866845187345365786834649134),(576,954863736451006548),(577,9076870067984906371238),(578,47455836112604848051380277),(587,1040449725382860996),(589,17614360195764928077464281604348329988),(591,33247747683392912806502438),(592,131402243891334),(593,1040445326866243729),(598,17614360245290690931238112318923784196),(601,53331481591825),(606,117660025880662),(607,123709689569481),(617,123159329702032),(618,16980492519),(628,905309846831792274),(630,74357940935342691024519315),(632,1153045213960839369),(639,76472860089345339934015543),(640,14698602646),(642,120960574849172),(644,103907406004244),(646,1130537661654278292),(656,14899929271),(658,463901001746030614),(660,9445872510600937660629),(662,122060220711062),(665,9335065927768269815863),(668,554661822547642136693589065783),(669,554661821366865822758702866485),(671,53332421566544),(673,123709958086869),(676,1884323),(680,96768701513885),(682,134705074331846),(683,123709890871453),(690,788222854663798920),(692,14430052404),(695,486440442641662031),(697,16980304079),(699,1135030266232471708),(701,9445867996554674692252),(702,1044962120432017583),(712,9933308036),(713,309517050082041371759584018461),(714,16980549684),(715,140752589668557),(716,68723033800733),(718,139104731644126),(723,846769649349722164),(726,53331683172383),(729,1008928926440464542),(736,120410818732189),(737,14429708424),(738,68725181480980),(744,232759024621416237632183123972),(746,15436906723),(748,117110606282804),(749,7933059321779763331124),(750,623991905946860888497117528197),(751,6936777508117519024282),(752,2150158272886700134587967415427078),(754,5111771402567171170161966808481940),(755,53332421566537),(757,87421107707956),(760,1062977070777794724),(763,131401304367238),(767,963850594338021462),(773,135800693096500),(774,1076488417469587590),(776,1031434826929160244),(777,14430052535),(782,117661972545566),(784,68010121084113462272213138),(787,15101288631),(788,74357498236005667703390343),(790,549493036447866899),(791,1153058410315161769),(793,140754200109225),(795,1153058410314924200),(798,100615448477828),(803,1040449725516660871),(804,14647097636781151133702),(805,3911173669917072728105),(806,117661972529180),(813,995397782834741403),(815,16443416628),(816,12282044551),(818,25389656068923176257732614),(819,126458200227942),(820,138554371768492),(821,68726255165469),(826,1648378493358686254),(830,131407076245678),(831,846732260987707444),(832,262474421489161487049996951556),(833,123159530176599),(836,127005875339414),(851,1112492474604183709),(862,16980582615),(864,2040021),(865,16443547700),(868,10537205812),(870,12282150964),(871,103363288014900),(873,14631420108),(880,139103255052384),(883,463918595744276548),(884,436893148011470879),(885,1126036811476770985),(888,17181909224),(889,100615381368964),(893,6510329933),(894,16979927202),(897,1153060609338425518),(903,563017027187785773),(905,1031427678694064180),(907,108314177355908),(911,9150648037080355012728),(912,9335178530960543686844),(913,135802303709236),(914,9482725463602595774642),(915,9150233644883486449693),(917,66498779238544156535169158),(920,17181819102),(921,9298185943824139460677),(923,1139547053220429896),(925,604184562976222496841069330594),(930,136904298791080),(931,1751936540138848260),(932,999886538987978899),(933,1769950938648330244),(934,1787965337157812228),(935,46732801245204),(936,1153003977911377958),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,140752589652113),(941,55531042054180),(942,574474001627360327196016943172),(943,65894131933376791251583111),(944,3350797),(945,2072733),(946,3099179116718851145732),(947,3252501),(948,100615985463432),(949,137454457438383),(950,2150187986168168849249794175631432),(951,117112082825268),(952,3252503),(955,9445872511700449288399),(956,120960574849181),(957,3350811),(958,123706400849972),(959,9003038045797384519828),(961,3318049),(963,3726571094802407170065),(964,3219749),(965,1008892638194090080),(966,2072759),(968,139102650114080),(970,3252519),(971,118211795779636),(972,212951378718396210411173224454),(973,309517956960900548364993863684),(974,1769972931565568044),(975,121510330744989),(976,1783483730447679532),(977,2150183033198864486649485104529412),(978,1819512527466643500),(979,1842030525603495980),(980,360322608497287190),(981,14942340130748496445506),(982,614092012409910543211359969297),(983,68725181620297),(984,761183660283428880),(985,37480611392548597035008028),(986,80274080735366),(987,76169742933987433670213686),(988,124807187562548),(991,1008924526312685596),(992,9076798001593164652694),(994,3252549),(995,12282134673),(997,3726625148993387438100),(998,1040432130444902532),(999,64078381538769421149478943),(1000,11953981107103586623492),(1001,2535571091334512887541831674511366),(1002,1139536614907412668),(1003,218259904036963),(1004,224307217989731),(1005,14610298737421724516418),(1006,216060880781411),(1007,222108194734179),(1008,56630217932847),(1010,7181492262),(1011,1135011021691519029),(1012,463926290647785513),(1013,5111721884058794669231065498026124),(1014,1002763471676183598563062243394),(1015,1031417233333706804),(1017,900800198816596040),(1018,47832917008403),(1021,53332421566486),(1026,819735405523927094),(1027,932341889620869256),(1028,1008886589873487968),(1032,118209782136884),(1033,563005485268467729),(1035,1031441426750709908),(1036,423386198628032519),(1043,8412201745201760739369),(1044,6375989296),(1048,3800466176181677580310),(1050,48854727042712331440346837525450629124),(1052,120960709206068),(1053,20771662155538044358540889757403488302),(1061,25995041347460474903707669),(1064,463021614547717266309927780396),(1065,70126220964843724479987863),(1066,959377232824000564),(1067,1108007568553951379),(1069,118207634620548),(1070,53331683303455),(1078,427889798859579414),(1081,135252481073318),(1082,959382182840803380),(1083,66498779337645890406162580),(1084,17181294749),(1085,623995532539951397781544075397),(1086,1098995421160743045),(1087,37782953658532082641051652),(1088,547233879157993619320214716549),(1089,262470492295739760873408970758),(1090,77380587498711402630520873),(1091,16980344884),(1092,16711983273),(1094,14430134455),(1096,81367551852582),(1098,2150187981331801415933833607741446),(1099,117111142899764),(1100,13489971252),(1101,8560329707622524969126),(1102,140752589652175),(1103,2535563662182935433296210846433284),(1104,9150684064767996665873),(1106,1044962122512392367),(1107,140752992346319),(1108,436889299720773663),(1109,1031445275242733620),(1110,1031427680103465012),(1111,147019596829555599771721415410341086969902),(1112,9002898420460879396916),(1113,981888633018662964),(1116,118207835955252),(1117,950370033166614674),(1118,140754200223796),(1119,391858252457476103),(1120,81922609545268),(1121,1040453574143000708),(1122,32040260853933970167242781),(1123,8388976669),(1124,2535563660369472862852026797801476),(1125,14295416966),(1126,14429691956),(1127,139103053717710),(1128,140752589611209),(1129,123710025089228),(1130,14430027935),(1131,12684861492),(1132,76171477175631088907100210),(1134,139104999948503),(1135,32038784970290135944118294),(1143,1008899235062554720),(1146,125908377215123),(1147,136347495604278),(1149,69218862368687170989236274),(1151,2150098844208105591415719610859524),(1153,2150098844208105591415721020260358),(1154,119688268305291162239385660),(1155,97927603565741934780162118),(1156,74775179788341),(1157,1117012568181407864),(1158,5460483971288075116553),(1159,17614015394803177156301048845757890564),(1160,887309742778802308),(1162,1116972980930379896),(1163,97314161827913),(1164,1116993323036344440),(1171,16980361431),(1186,1153060607257886927),(1192,136354542641272),(1197,1116980128896811128),(1201,74959230527719588487667734),(1205,968391031362986036),(1207,1117015316825890936),(1209,463922444504809545),(1210,463924093772251215),(1211,779213455781740692),(1212,5071211537840366328392321686749318),(1213,15101296848),(1214,108313439240333),(1215,117111747322013),(1216,463909248217432086),(1217,463922444504735766),(1219,66498963570875804693971084),(1220,51682885394454),(1221,959379983817744517),(1222,34088551882774),(1223,391847256133115935),(1224,1153060608667254997),(1225,5839167508),(1226,122060220809366),(1227,14430126239),(1228,954846142989500446),(1229,66498779337645338905329716),(1230,9445872513899338244253),(1231,14429610036),(1232,563005484463366196),(1233,7859209280796557885492),(1234,60480052568134),(1235,139104597278908),(1237,69823878752916079658573959),(1238,116558702633013),(1239,15101313244),(1240,15101296799),(1241,37782732189504161410514973),(1242,17247993976),(1243,9445552686847001804840),(1244,117111478624308),(1245,12282380438),(1246,73753182891143743537709225),(1247,1040457422434017446),(1249,16980385844),(1250,118210990080135),(1251,7379400237759766896661),(1252,999917328266346631),(1253,9113718510239037587508),(1254,81919253839900),(1255,102266461036706),(1256,959379434061930644),(1257,30240126828564),(1258,14295523380),(1259,900801844728102964),(1260,139104663568468),(1261,262470492037476332793191841836),(1262,140754200461527),(1263,136903426236500),(1265,7933005284632488460420),(1266,4949492320208670982637319609450549),(1267,15101255863),(1268,76170222797034074375888946),(1269,968374536339898420),(1270,1035945575865442440),(1271,1765445692438200350),(1273,137999716352052),(1274,1044947826982305928),(1275,1153060607593439420),(1277,103365099954228),(1278,16980492471),(1279,37782953658532082238308398),(1280,9076694401207132921908),(1281,9003051565391755378821),(1282,2040052),(1283,140752589553823),(1284,436889300257464343),(1285,1040453574143369417),(1286,1843407),(1288,963851693916717142),(1291,118211795869897),(1292,110510986133649),(1293,102266125434927),(1294,13490110609),(1295,609136020754357694537387278470),(1296,1026937271662518356),(1297,495452590436704303),(1298,9126993941),(1299,10537205893),(1300,8560320698775009263749),(1301,46733271146516),(1302,2535563669436896219896450585632809),(1303,9076829475105120002065),(1304,56631425949743),(1305,103915527094429),(1306,9076834034237199081622),(1307,139100905914530),(1308,32989040255012),(1309,11990861078954968186946),(1310,68726255222820),(1311,131407076188334),(1312,4990062091780815136696132941717512),(1313,34088551882790),(1314,7231862353554427674757),(1315,125908847075461),(1316,454892702644117542),(1317,905324140952739926),(1318,46734747541533),(1319,90713266470932),(1320,1026920778988101686),(1321,9445732821486113579049),(1322,6510157856),(1323,138000387637410),(1324,9150634526281943285928),(1325,55531042127945),(1326,999901932285042838),(1327,1026930674592751688),(1329,252563948965760251819355848708),(1330,1135030266232430748),(1331,140754200338633),(1332,9003042498810281795601),(1333,62871743390167550533894278),(1335,53331213467656),(1337,53331213467716),(1338,56628540219439),(1339,68726725189652),(1340,1117016417612955768),(1342,8389287996),(1343,68725181546556),(1345,68726255427657),(1347,109960827248721),(1348,1441853),(1349,499761),(1350,1126035162746544287),(1351,140754468913390),(1352,30240126844950),(1356,68723503702036),(1360,936828446616682629),(1361,9933226007),(1362,139102651064477),(1363,8265145769249046364316),(1364,47834460495901),(1365,1228821),(1366,1114135),(1367,8389435452),(1368,71335183677961896652873934),(1370,53332622434333),(1371,8389607525),(1372,1108007568553975958),(1373,68727664451629),(1376,9224480040024276525190),(1377,113260906021007),(1378,13490266260),(1379,8043748802220925706402),(1380,1098996520874180756),(1383,113260906135695),(1384,60480052420678),(1385,495452589698629654),(1386,102266460979345),(1389,16980041890),(1391,69823804902881143901438114),(1393,1153058960070475920),(1395,14429618323),(1398,1134987380178100348),(1400,137455464095903),(1402,1040449725517078711),(1403,56630419439654),(1404,16980418733),(1406,8560329705973458854023),(1407,67103426737414140121596054),(1409,1031448024021835924),(1412,13490167941),(1413,123707340374173),(1414,68727664844860),(1416,9076838540034976899143),(1418,68726255288356),(1419,1228933),(1420,40136737955848),(1421,17181302951),(1422,140753395024076),(1423,70126184003803232857030790),(1424,9224218816401005338781),(1426,12282380454),(1430,77380587570812985120686244),(1436,9224480048821845614742),(1437,1071984270167023782),(1441,77380476935315260978020374),(1442,127005875388551),(1443,954842291477291049),(1444,463918595878494230),(1445,495452589698654246),(1446,1108007568553976006),(1447,140754267586671),(1448,1108016912255041711),(1449,60480052568102),(1451,963870386419851397),(1454,56631627399206),(1455,140749166624925),(1458,1134986279256465449),(1460,900799095143538729),(1461,1026899886588960809),(1463,1139534415078768788),(1465,103366576586897),(1467,14026637360),(1473,9076798001587258450003),(1475,77380587633871626778149073),(1477,3910993503941007040542),(1479,3911092592480604028934),(1480,125355601207437),(1481,32989040254996),(1486,122407650373614628820762655),(1489,5192923331761572835450359744471250),(1490,1139536065151541458),(1493,59378527240209),(1494,9445863491304236130466),(1495,140751918088351),(1496,454896551270432809),(1497,1031441426616492201),(1498,563005482785480745),(1499,851249055828189225),(1501,792713258406576209),(1505,53331213451272),(1508,262460819450183661710485979152),(1509,9076766473646993752159),(1510,9445859000901499994300),(1511,2150190453584585897409895756611588),(1513,91812442480676),(1514,91820294275113),(1515,140748361277585),(1516,15053020599039849799746),(1517,60479918317645),(1519,53332421115935),(1521,876592),(1522,1031445275242807497),(1523,1116994974048518160),(1524,7181443145),(1525,13490380935),(1526,8264789923847803052080),(1528,999886538518175879),(1529,16980304031),(1530,14430052487),(1531,463924642386993193),(1532,7674777890300112208007),(1533,9445872513900344877244),(1534,118211594543305),(1535,77380587624847383616520312),(1537,391843407506776071),(1538,16980558046),(1539,6510190624),(1540,876624),(1541,1153060607123661005),(1543,68726255534148),(1545,16912310332),(1547,262473513614020486333089488900),(1548,8389435428),(1549,8486204891529061244949),(1551,3910993503941141299230),(1552,16779256030),(1553,1024107),(1554,950370033166598281),(1556,8389091357),(1557,137454927200471),(1558,136353804124245),(1559,139104597409980),(1560,1040453574143418569),(1561,86321663098964),(1565,8389009453),(1569,56631425687559),(1570,56631627227183),(1571,59380540940324),(1572,15235211414),(1574,1135029716073283614),(1575,1153060608331727055),(1577,14966071369),(1580,1071983720276877513),(1581,1004420926617862174),(1582,68726255132717),(1584,12282224776),(1585,22542538678277),(1588,9445854488501685108808),(1589,76170148956014583069712434),(1590,623995532539951397781544075412),(1591,140752387850397),(1594,8389353532),(1596,135255903985886),(1598,6107603012),(1601,9003056068993060732965),(1603,97309530816520),(1604,1004420928631373854),(1605,136353804877944),(1606,1004420927825969182),(1607,118209782366367),(1608,13503503106795475697710),(1609,68726255386672),(1610,59380406591561),(1611,959380530956247174),(1612,97926681115946059326627910),(1616,68726255427652),(1621,8389492827),(1622,1040453574143320214),(1623,454893802491289620),(1627,7564070402610823307400),(1629,8117490733720443977873),(1631,563005485335814217),(1632,91816133935174),(1633,9150598491986426708088),(1635,16980238519),(1636,436893149621911583),(1637,14698602694),(1638,9076797952108765085734),(1639,1076486768202145926),(1642,6510329929),(1643,7859218307238809895077),(1645,53331481927712),(1646,1153045214564835529),(1650,7181492294),(1654,1139534415615606868),(1655,14429905044),(1656,436889300727308305),(1657,1139532216055480416),(1658,140754468913359),(1663,16980558062),(1664,53332622778400),(1666,16711606440),(1667,309521885379608565241174507566),(1668,2072825),(1669,59380137852945),(1670,14966071376),(1672,14429905062),(1673,609136020496080754009288392838),(1674,13490184327),(1675,10671497351),(1676,56631426146377),(1677,14429520007),(1678,131403921875094),(1679,14295302277),(1681,118207433212039),(1682,1212551),(1683,14429708436),(1684,30225949719762040749342724),(1685,6509797393),(1686,2150145887743245451231439786057734),(1687,67102983830884043935842438),(1688,436900845800628241),(1689,14429905031),(1690,2474706541639984282934696663859250),(1691,463922444504735782),(1692,2150098843603716459575852614696964),(1693,9003074085041173471396),(1694,82473305383045),(1695,86321730297989),(1696,1108003720128938134),(1698,131407076245671),(1701,16980287645),(1702,17613609736706072651375553358132822020),(1703,68726389776452),(1705,1013429776953188487),(1707,2150158273491089243907087965470759),(1708,68726859538480),(1709,140752387973295),(1710,1008924524165496928),(1712,1098999269653364869),(1713,122601385664534),(1715,140753462108319),(1718,53332152672285),(1720,53332622434321),(1721,6862963503626974257287),(1723,123709488251015),(1724,13221560453),(1725,1044962122311262409),(1727,14430150815),(1730,118208171507848),(1731,16443170982),(1733,8302030245798761529416),(1735,17181581519),(1739,55531176370249),(1740,122060220833975),(1744,139104060407965),(1745,139104864895030),(1746,74961924036119613473325176),(1747,562979093835259945),(1748,110511455912069),(1750,15101313232),(1753,53332152672273),(1754,12617900177),(1755,1098995421161300116),(1756,11342610565),(1757,127008023134415),(1758,139103724609698),(1761,562996686356914205),(1762,56629546967087),(1763,1108007568553951367),(1765,97926681115942210632744964),(1766,120407194837142),(1767,33551602663459632861003820),(1768,11342626951),(1769,14295416979),(1770,81917643235378),(1771,37783433345927345045078046),(1772,463901001544704022),(1773,1139528917520589001),(1777,1153060606586691772),(1778,8560329692229227577479),(1779,140741179777044),(1780,67101803230257777141325974),(1781,8154397742013869072520),(1782,33539064520742),(1783,562980193548083220),(1784,1031445275242733716),(1787,262474118076966323544475885574),(1792,122602056712224),(1793,137454927200439),(1794,1062977070777794597),(1796,423386197419933718),(1797,1031448024424554697),(1798,495452590168531017),(1799,120410953269398),(1801,127005875388582),(1802,47834460635158),(1804,589329584920792348176835461254),(1805,9445196888733550952470),(1806,15089819494550180372486),(1807,1153045210537910429),(1808,423386197889835030),(1810,436900845800644625),(1815,68723033915437),(1816,1499283),(1818,382838957366747165),(1821,9224480053210831798294),(1822,16980435166),(1823,117661972742198),(1824,1843388),(1825,123615100264526885496700934),(1827,8412620603609962020880),(1828,127005875388591),(1832,1153060607929000143),(1834,9261373532570748764310),(1835,118211392823446),(1837,262472306053458110236139733022),(1841,2656412220204165152772),(1842,17614299395583884019244364937715302404),(1843,47832447107091),(1844,1648378493358686247),(1846,33551491928950896100589612),(1850,53331682893841),(1851,53331213131793),(1852,5111771404078734273024585582575749),(1855,436896997509955615),(1856,1044962120431952038),(1857,328789163828887559),(1858,1008893737839919200),(1861,309517956186227380807954235398),(1862,5369094183),(1864,68726255165481),(1865,84023517582450822507380754),(1866,122060220211335),(1867,2064491),(1868,68725181423645),(1869,74357719601440902302277839),(1871,1116979029250982008),(1872,252559716987521837668862312452),(1873,262463237744553761983627837444),(1874,963880277930328145),(1876,9298059812248247607377),(1878,17614096554155175573891340048665821190),(1879,2028404386586195586886435954900998),(1880,60479649685552),(1881,1008926177124515936),(1882,262470492037476332790507159556),(1883,1114133),(1886,454892702778335252),(1887,138000991568022),(1888,178277874279734295862272139270),(1891,563005482315620381),(1892,4612240021110173220910),(1895,119687567288493311217205314),(1896,562996686692458525),(1897,1139544861647274146),(1899,120960574890117),(1900,86321730224261),(1901,7248404551),(1902,454892702644117512),(1903,37782953604482289237344285),(1905,51682885427219),(1910,3800484189480675614761),(1911,26391030702085),(1912,463901001410486280),(1913,463904850171043881),(1922,486445391383273513),(1923,563006585048571945),(1926,14295474326),(1928,10067517575),(1930,140754267521207),(1933,68723436593188),(1935,14966071328),(1938,68726724976693),(1940,7382630445),(1941,454916893846347846),(1942,262474118076930293647676858374),(1943,8389607501),(1944,9335169515514951745656),(1945,2535603289865899420818481357373484),(1947,76473819473160116897390712),(1948,1139514621787815964),(1949,40135328849937),(1950,8707894637619850805385),(1951,60480387915849),(1952,3800452665382795665449),(1956,1783483730447704105),(1959,32989308690452),(1960,4058644018274373066766),(1961,16980492510),(1962,423386197420032007),(1963,802222928410557927520064815153),(1965,1031444175731146949),(1966,382836208453361669),(1970,1008923424519667808),(1975,262463237855265752723526688774),(1976,454896551404675113),(1979,16980361399),(1981,238715522013962260),(1982,1108016365116514454),(1983,140752589349023),(1984,633901773822821833528099201144),(1985,9445872511700986282151),(1986,75319768064038),(1987,91818415226921),(1988,32038858784289677948207133),(1992,17614339905927684190041041413173665798),(1993,14161469606),(1995,423386198426705951),(1996,5704417299),(1998,5704687635),(1999,8264789916149677891593),(2002,77380587534779238151594005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5437c8651182d 0x14ea2a2c7111c5e 0x12d41ad82eb1baa 0x252429c891d127a) (w 0x17143d88eb68a77 0x21044968e771342 0x247429d88d70446 0x1cfc1ad893d0a72)) (q (w 0x114c16d839d072a 0x114e44786fd1292 0x174c30d864f1e79 0x77468586d90c46) (w 0x92c40f82091282 0x19404582491de2 0x27a420b848502ca 0x24f41758709116a))) (q (q (w 0x14e616584ef059a 0x1e0c2c18cf10389 0xd7c3d289ff08fe 0x1a344148ec90e22) (w 0x12d422f85bf0b72 0xb2c29c891d1d62 0xbac6d388fd1286 0x24f422988b51b86)) (q (w 0xe3a23fc4ef059a 0x9ac25587bd0b5a 0x28b415486f91d92 0xd6c51987110e2a) (w 0x27a449e847f072a 0x223c4a184ef059a 0xbac6d3870911fa 0x1a2a23fc453116a)))) (q (q (q (w 0x2f0a29cc2cf08be 0x37bc420453b8792 0x5c2a6c0f5022e 0x3a4449f847f125a) (w 0x1d4200bc453116a 0x84c548847f824e 0x36f45c9894101ea 0x252439c839906b6)) (q (w 0x114c45a888f002e 0x27cc3058ae2802f 0x25043118b3a8ab3 0x24fc0378213123a) (w 0x77451e824b0486 0xb2c160881f0ab2 0x22d41ce821d1636 0x252444781e106b6))) (q (q (w 0xe3c74945e9855e 0x24b406180f90b12 0x24fc3aa87bd0222 0x3b7c34987a504d6) (w 0x1c444638c290ca2 0x17a439f893d0e2a 0xabc15488411292 0x250c1ad81e111ae)) (q (w 0x114c447801711fa 0xbe456f426b81ea 0x1b0c2e9805f0642 0x306449f45e98e26) (w 0x84c0ad89410bd2 0x92c12180650412 0xb2c0ee82931292 0xe641ca831d0e72))))) (q (q (q (q (w 0x5c07a826b0bd3 0x9ae22988b5111e 0x17a645a888f0bd1 0x24fc27a81111259) (w 0x1c5438886510d22 0x17a41ad82af1292 0xabc38889488bd3 0x3a2c73245fb86b6)) (q (w 0xf1c53b8f2f156e 0x1ce416589491052 0x13742fd8399072a 0x30c27a84f90d22) (w 0x47401f892d059a 0x9ac2f4811508aa 0x22d400b88fd1286 0x3a942df401788a6))) (q (q (w 0x57c78884548187 0xf1e00b88e484d7 0x2842135c26b075a 0x235c17d831d0402) (w 0xd56361811506aa 0xd5449e8d2b1081 0x9ac40f8111059a 0xd5608b881684d7)) (q (w 0x10cc2028c9702c9 0x4141e888f5184a 0x20dc1b388f2875b 0x188c1d689ec88a7) (w 0x138c1e884390866 0xeb647a8105184a 0x22ea22ac46b0af1 0x13ee47a810509f6)))) (q (q (q (w 0xc4448186970481 0x210c4a783671ef6 0x23fa2bcc8b7129a 0x77c0f186970482) (w 0x1f8218ac3150622 0x14fc4ff45e9859e 0x116c260800c8bf7 0x14fc16c89db1016)) (q (w 0x25d42f485fb0d1a 0xd9c1af83651082 0x20cc25284d7062a 0x15e460483eb108e) (w 0x4fc5f84619894a 0x6fc2bf882d10e2 0x25542df85b90386 0x188c01f8619109e))) (q (q (w 0xc143bc83af01ea 0xf4427d8ed71be2 0x188425284e3037a 0x23d42728105075a) (w 0x11b4247800c860b 0x1b2c31889bd086a 0x309427286b507a2 0xebe1d688f5020a)) (q (w 0x233c23689e50e41 0x139435886cb001a 0x13ee355859c891f 0x22d440f82d90d19) (w 0x124427d459d8052 0xf44182848f0926 0xc161d788f5075a 0x44401481f108a9)))))) (q (q (q (q (q (w 0xeb431083051156 0x41435c84e509c6 0xd6c617411191ea 0x167445a864f062a) (w 0x13445328029089e 0xc16252846b1812 0xc5642083eb1291 0xb642f485fb0d19)) (q (w 0x20cc40581850976 0x2a641f5835f108e 0x20b4695884e875b 0x15e44aa43ad875a) (w 0x233c18a83ad075f 0xfc1828433080a 0x157c6a9875e860b 0x1ec5f283d11c16))) (q (q (w 0x4441d888f50032 0x13045fc43ad8d96 0x10cc02d8190880b 0x20cc2f48bc8891f) (w 0xfac1af8365108e 0x4fc0da44919532 0x151c2c3849110e2 0x11542df85b90a82)) (q (w 0xebc74b848f094a 0x31c20288cf062a 0xfc07a81bd060a 0x188c6f241b580f6) (w 0x233c2a08454860b 0x1024178852d0866 0x6d4178c07b028e 0x17c50e84d0836b)))) (q (q (q (w 0x2ecc21a8a6508d6 0x1dbc0da8631073e 0xbc403d8305102e 0xec447a8019075a) (w 0x4441aa8be50d96 0x1394006411187a2 0xbec35d400d89ce 0xbc63548c78836b)) (q (w 0xc162de84b31d9d 0x214a1aaca791b59 0x2b4428c439f8c46 0xebe2c2867107ea) (w 0x32ea1e8c6cb1a75 0x13410d44058ada 0x124626b84f6891f 0x4da259cc7513b5))) (q (q (w 0x12a434244c181c6 0x139603a8d2289a3 0x12ca100c20113f5 0x1244c644b39512) (w 0x11c43f540499486 0x2e3a27bc577006a 0x40c0fc44fb8c92 0x146602382cc83f3)) (q (w 0x1d0c0b3454189de 0x59c014817282cf 0x39420b3c2850e86 0x3e5c30e41738e86) (w 0xe122a3c57f0b42 0xba2bcc2850a82 0xfbc2a3857914a6 0x1504166891b09fe))))) (q (q (q (q (w 0x5cc0b38743050a 0x1c7438080dc82e7 0xd1a06ec7430d8e 0x15e4017864b0faa) (w 0x33b406e893509fe 0x3760b982850a82 0x49c098832910c1 0x1d0c2bc802f1bb2)) (q (w 0x13fc0828a3705d6 0xa142a0892d01ba 0x2dbc08680b28653 0x2a4369800d15aa) (w 0x172c5238c0b099e 0xe0451b832907c2 0x150467680dd06e6 0x1d0c0b98105050a))) (q (q (w 0x3a6a054c9c302ce 0x7dc18e40b38926 0x59e33186d281bb 0x263a0b9c4e11691) (w 0x272449441f78712 0xe3438e4285828e 0x1a7451743298e36 0xe3611c86e50f5a)) (q (w 0x1e921f0ca5706fd 0x13dc0cc44ff9e4a 0x2a43c688e489ef 0x151e3c683c68a83) (w 0x29c4a481190699 0x24fc00b88e50f1a 0x10246a040a784d6 0x21d401583ab1aba)))) (q (q (q (w 0x26e408889cb10aa 0x9ae271879713aa 0x138c08e865f0efd 0x22e2135c0a704d6) (w 0xeac46b836f0cb6 0x20e432f89d51162 0xeae08e8d270f2e 0x48c1d583dd04d5)) (q (w 0x22f2135c0a70f2e 0x98c01745798e7a 0x167608c816484c7 0x29f452d8a2f1295) (w 0x3342bc895306b6 0x182c157891f1042 0x1b3c042807f005e 0x242ce88ef005a))) (q (q (w 0x9ac053892f0232 0x166c39f872e8b3b 0x59401689f30c16 0x167605381190b3a) (w 0xc722d0c99f0031 0xabc19045bd91ae 0x16742d045fb8b2a 0x11dc617459d814e)) (q (w 0x11de2ca82af110e 0x2b7a2d0c9a11295 0xdbc0f08e8114b2 0x774643461986ee) (w 0xbc30c831d072a 0x56c032807900a6 0x77418f461d8022 0x191c12586a30d72))))))) (q (q (q (q (q (q (w 0x51c0328079005e 0x1ca43e0831e8c43 0x186c30f863b0d86 0x192e3dc840f0dbe) (w 0x165436185a10199 0x92456a8f9e8b2b 0x192c18f820905f2 0xbc165891f0022)) (q (w 0x383c0ba85de8b43 0x18c41082bf0162 0x90c125820900de 0x16840ee83170526) (w 0x247c008800f005e 0x1d72007c2cb081e 0xbe41dd831f04b2 0x3c03b89cf1296))) (q (q (w 0xe5416586210b2a 0x45448f80110732 0x15e45fa840f0c3a 0x1592007c147125e) (w 0xc64117861900f2 0x103c30e800f03c2 0x51c5fa85790022 0x30a446387a4801f)) (q (w 0x171407f80f90ea6 0x78406688430552 0x6f41ad82af11ae 0x165418f4063929e) (w 0x7744108ad505f2 0x84c778824300de 0x19fc4a540778596 0x1dc01789cf0542)))) (q (q (q (w 0x3c4a68063072a 0xfc008881111ce 0x24bc5fa891f028e 0x3e2ce826b014e) (w 0x3c0b1859b1d29 0x3e053859d028e 0x29fc38a80250fa1 0x2484389835b0b8a)) (q (w 0x42c3e2891b069a 0x1fc00c8f490756 0x20f46148b6900ea 0x13ac5e54063924a) (w 0x642dc83e7027a 0x1c4203bc4b514de 0xab419686931512 0x1da07cc2cb0556))) (q (q (w 0x1b6c032807500fe 0x20743d784b281ff 0x121c40587971852 0x29bc16c83b30b72) (w 0x3e407f8bc3150e 0x1c240de8e971876 0x233403182cb00ca 0x3c0538569005e)) (q (w 0x79c2e2893080c7 0x1be41458d391dde 0x1b0c60987110e2a 0xeac18e832306b6) (w 0x24070810b05f6 0x260ee8709037a 0x1c4438a86f90f35 0x6c367835b1826))))) (q (q (q (q (w 0x2400c40f98e12 0x92410580f90013 0x3e601780650496 0x3fe2dd857f1d29) (w 0x3fa0bac1150b79 0x5d407c807504b6 0x194017824b03ba 0x16bc3b58b3881f3)) (q (w 0x1b3c30589f303c2 0x2e0a1800b0232 0x14b42bf8a870b71 0x2c0a1809100aa) (w 0x3fc03a800881ff 0x7742b480f90016 0x29c031824b0492 0x260178065001e))) (q (q (w 0x5d440a8e77106d 0x1da005c02d00fe 0x194470800b0db6 0x18e0a488108017) (w 0x2684474400b8016 0x1ae45e5407791c2 0x4540f885b90e46 0x3e625b8e77106e)) (q (w 0x3e473b88d7106d 0x2384471881500ee 0x1d4029805513d6 0x2e00581470246) (w 0x1ec042899f1009 0x29c004800b00c6 0x204c4984009801e 0x62005c81d168e)))) (q (q (q (w 0x29c09e81471132 0x1de78f852c80ab 0x278c03b40f9880e 0x46408580f90a92) (w 0x15450e816104b6 0x3c05386c90b86 0x6fc64640558012 0x15fc2dd8cd507be)) (q (w 0x1de0078055014e 0x42c08c80631009 0x14d426b84f480c7 0x4407a86e31402) (w 0xb3c7a84011828e 0x6fc246848b04ce 0x16fc2dc87bd0f4a 0x137425380050ea6))) (q (q (w 0x13e427a8b8f077a 0x20dc2e2836906c2 0x29c0de803f0022 0x3c08a80f500c2) (w 0x29c031801111c2 0x103c5fb89228023 0x18e36d853507ce 0x1dcc09b8349074d)) (q (w 0x33545c780050b12 0xfc0a38063077a 0x135c27c863f037a 0xa3c27a84dd0d2a) (w 0x1a4438880a70032 0x440078a7709ea 0x16085811901ea 0x16fc0df8bf110c1)))))) (q (q (q (q (q (w 0x39dc40e891b096a 0x47448d88c1139a 0x1dc00288c1028e 0x154017800f014e) (w 0x176a002c00902ca 0x2372004c11d0246 0x1bfc23b8763154e 0x3341578009110e)) (q (w 0x3c2da80a7000a 0x2608286fc800b 0xd640ad80ef10b5 0x273c12b82f90e0e) (w 0x235c0ba80dd072a 0x62008c105022a 0x15609e81471b72 0x14d433c867b0825))) (q (q (w 0x16ea031c6db0e6a 0x15fc2d7807784b6 0x5dc16886d281bb 0x11f406e80630a9e) (w 0xdbc0f080a50cd2 0x16d4269810506ee 0x15a400c88b909d6 0xc7412b839480c7)) (q (w 0x643f783e300c6 0x56c03c80830112 0x24008857700aa 0x262da82230ad2) (w 0x42c00c81471ba1 0x1405380090232 0x51c48a4005801e 0x333c39a4009827a)))) (q (q (q (w 0x46557895c801f 0x24e202ac0470009 0x1acc1904063808e 0xd3449840a58d3e) (w 0x176406ec047014f 0xc8436185fb019a 0x35b443340ef800a 0xd3407cc94b108a)) (q (w 0x335c07240ff83fa 0xf0c497806f123e 0x140ee8239008e 0x88c45680dc8247) (w 0x24ba06ec0051c82 0x35c442f407780ee 0x3e468081111036 0x11c03b834d04b6))) (q (q (w 0x1dc091882080ef 0x390407f827f1b6a 0x75407782f9000a 0x15fc06e802f063a) (w 0x1de05287230e6a 0x64c4bb8ad50065 0x7542d9817b072a 0x1c8c002850f0e6a)) (q (w 0xbe418e8e41014a 0x33403b80ef05f6 0x29a019c72319fe 0x64100804701ca) (w 0x5e40d9813f1162 0x33fc06682fb000a 0x2943918a8d0d4a 0x169c14982e7057e))))) (q (q (q (q (w 0xbe418e81d516e6 0x1de019839501de 0x1b3c0c981af02b5 0x1642053c2051722) (w 0xa4c03b80a70402 0x1cd401985a7072a 0xbec18e80a50e46 0xd4c40a403381de)) (q (w 0x218203bc8e710b2 0xe52052c92f0b0e 0xc740ea827f0582 0xce01980ef05f2) (w 0xc7401982930729 0x59401680188067 0x1cfc2ac402d9a4a 0x11c5a3824b03ba))) (q (q (w 0x19400280a7805e 0x6442a81650116 0x3765628d251132 0x143c0ab80150439) (w 0x17ac0af8d25000a 0x246c03780a6802b 0x1401780dd103a 0xa246928090814f)) (q (w 0x11c053409182ca 0x37400a8091000a 0x4143be40158e7e 0x27544454015802a) (w 0x16142c68864814f 0x1c540c28ede81bb 0x3be088891e81cb 0x3e60888aaf01f1)))) (q (q (q (w 0x29f4764858d0a35 0xd6c0de87110e2a 0x1447388650262 0x5444981e10552) (w 0x3fe01982af019a 0x1fec1c486911a0d 0x20f4710820d0a36 0x20bc07c85870262)) (q (w 0x11c072883f106e 0x33446b835b037a 0x1407f8015055e 0xcc08281e10552) (w 0x106c2f5809081f3 0x392048c0f909de 0x29c41f81e10552 0x140de805501f3))) (q (q (w 0xabc06688d706b6 0x61476440ff8066 0xd6c0de87110e2a 0xaa400282af019a) (w 0xcc07f89d503c2 0x246111809081ff 0xfbc303868f0e21 0x19444a541238426)) (q (w 0x4de16c8a2f1756 0x3fc34180150121 0x1200ac005002a 0x6f407c40918d06) (w 0xabc066800506b6 0x244023803311ae 0x2d4471d4091800a 0x1bd436686dd024e)))))))) (q (q (q (q (q (q (q (w 0xd6c17b8a7d0e22 0x78415780cd000a 0x54019809113aa 0x1cfc1a582148123) (w 0x29c0f08e4901f3 0x5417b8091008e 0x3e200ac0050066 0x1e82019c0af0bf2)) (q (w 0xe2c349879b087a 0x266419983310712 0x1ac3a68163024e 0x399c778824300ca) (w 0xbc40e8b470426 0x33439f834b043a 0xfc01988e30152 0x11c32688c1126a))) (q (q (w 0x45408c850f037a 0x140578015023a 0x27346b6892e8067 0x922048c11d008e) (w 0x22cc1ca82cb1d82 0x399c0d981bb0a96 0x84c695881d0162 0x24bc47188611332)) (q (w 0x4740488055139a 0xfc20b8033000a 0x464085801900ba 0x238a01fc02f002a) (w 0x231c02e85931462 0xe1449880cd0b9e 0x6402a89cd126a 0x46401f82390c22)))) (q (q (q (w 0x2bc00a810b023a 0x21840938830807f 0x39dc40e8d171e22 0xcc49788c1139a) (w 0xfc4eb811d000a 0xce0028047002a 0x26aa01fc079005d 0xbdc5a2405d8c22)) (q (w 0x2be1f285ca80f3 0x24cc053805d1181 0x1760198015023a 0x2bc5a3865116ed) (w 0x1cfc1cf821d1262 0x3340b1805d005e 0x1e447180a70a66 0x24cc460840b00f6))) (q (q (w 0x1760198015023a 0x1468a809110c1 0x5402a88c1023a 0x29202ec05500ba) (w 0x39dc2dc881d1a2e 0x872048c92f096a 0x275c04880a70e7e 0x1544e688c100ba)) (q (w 0x3e60028015023a 0x2d1c5178a211755 0x207436c877d005e 0x73c066809101f2) (w 0x29c4e6805d13ae 0x1e4471800506f2 0x15446080331266 0x2aa4002c015023a))))) (q (q (q (q (w 0x33542bf8c6e802b 0x105c1b88745129a 0x152439e8015108e 0x3a444ab401583da) (w 0x248c6348a67005e 0x1cf40f68005002a 0xdc44e384f4802b 0x140f685490c66)) (q (w 0x3a6441e40338e7a 0x11fc1984055800a 0xbac10984f501ea 0x152402a814f11c2) (w 0xbc39e800503da 0x15600a84d90066 0x1417582131121 0x1c5202ec0f5005e))) (q (q (w 0x23a203cc05d14a2 0xc3402e8a51188e 0x299c00a800500f2 0xcc02a8d050e7a) (w 0xce26c84f509b2 0x15639e82691841 0x7b42a489730afe 0x56019801509b2)) (q (w 0x152431783711089 0xce368873d03da 0x31aa02ec73d0c65 0x7b42a4873d06e2) (w 0x14175870909de 0x2fd4074801880f3 0x17403c40919612 0x642248ae680bb)))) (q (q (q (w 0x7b42a48b0917ea 0x3c1c74c884480f3 0x211c7638956814f 0x2ff43698079014e) (w 0x1cf450284410d46 0x1b540f680050606 0x1e637280150356 0x1b5403c873d0c6d)) (q (w 0xbc37280150356 0x10bc074405d80ba 0x3c1c4744079827a 0x23ac47089b714ce) (w 0x26b400c8b170292 0x1e402e84ef000a 0x1cf43788a050d46 0x1b9400a81ab0daa))) (q (q (w 0x2c2400c405d83da 0x1741b8863717ea 0x281437886a300f2 0x1b540f685490e7a) (w 0x17637280150356 0x2a0c39e80330c6d 0x1b9400a81ab0daa 0x1474c805d082e)) (q (w 0x37c24a80c4802b 0x1fc13682e304e2 0x3143f383948067 0x17606a80df092a) (w 0xbc6828caf11e5 0x281435f895f000a 0x1b9402381ab0d7a 0x1bac1ce40a7802a)))))) (q (q (q (q (q (w 0x281439e869f0c6e 0x1b9402381ab0daa 0x40442740cd83da 0x18cc00c80a71612) (w 0x1a8c03c80cd17ea 0x1439e8a050de2 0x6ac35e86d503da 0x563728015008e)) (q (w 0x1e600a86bd03b1 0x1e603c86c10859 0x1e2053cba30e31 0x15fc7a040799a12) (w 0x7b42a48055019b 0x238c1bc8889005e 0x54533891b13be 0x1afc39e89dd0356))) (q (q (w 0x19ac41f40558dca 0xbc0f6854906e2 0x1403c86511e0a 0x1b941bc80551262) (w 0x238200ac73d002a 0x18f202ac8e90222 0x1e67868b0917d6 0x1c5206ac1450031)) (q (w 0x1b0400a40f986ce 0x3fe12f802e802b 0xd9c05581230fb1 0x117428a8eac8157) (w 0x14e43e18a910952 0x7940e58747113e 0x13841758c0303c6 0x108a085c35f09be)))) (q (q (q (w 0x1b40128f2f0fda 0x274c09a87650f4a 0x137c332835f0216 0x300c0de869109c2) (w 0x1eaa085c2eb1b4e 0xfa4257869b0dee 0x108c2138b150fb2 0x1b463180250426)) (q (w 0x1eac25781a680db 0x1f6208cc6f70e16 0x121c08c869b156e 0x115c771851d1692) (w 0x1e9c3ff806d0e9a 0x28e478d87a10f4a 0x369c60189d3026a 0x3b24648406d85d6))) (q (q (w 0x1f5c3ff823b0d36 0x72c3d087a71cce 0x4660f281e305d6 0x82c167841d0491) (w 0xfbc23381190a72 0x42c1758da7037a 0x53e0988e088247 0x138c6ed8253158d)) (q (w 0x2fd474f41578812 0x3cdc38e4175802a 0x87c12541779e62 0x6ae011832a82f3) (w 0x2fea0d7c0471239 0xa471f41b38dfe 0x16ac36941d591ca 0x15740c341d98b4a))))) (q (q (q (q (w 0x50c0c641878ae2 0x11c200418d8db6 0x79e2cd82d483c3 0x11020f6c6ad066d) (w 0x191419a41f18db6 0x47e08f83d883fb 0xff2100c6d90eed 0x16ac50542058db6)) (q (w 0x85603f8a44841b 0xcf210ec73f1c3d 0x414461421f867e 0x8be3208dce8447) (w 0x2202019c0070065 0x40c0f54253812a 0x97e36c834284af 0x14a20e9c62303a5))) (q (q (w 0x1b1c05342678d8e 0x72e0f181ca814f 0x243a134c6571ead 0x121408a426b837a) (w 0xa26170802e822b 0xba0f9c1f3005d 0xb94017428b85b6 0xa4e312802e851f)) (q (w 0xba150c631005d 0xb7401742ab8c56 0x946128802e855f 0xba12cc259005d) (w 0x23401740898112 0x23e047802e811b 0xba041c083005d 0x954017407d80fa)))) (q (q (q (w 0x886110802e84ab 0xba112c225005d 0x8a4017422b8456 0x7d60fa802e8453) (w 0xba0fdc1fb005d 0x89c0174087810e 0x97612e802e844f 0x8ca017c261005d)) (q (w 0x8e411a42338472 0x80e11c8202846b 0x18ea130c23905cd 0x8e431c42bf8472) (w 0x8e611c863485ab 0x2a440d081a90b75 0x80a0d4c2131de6 0x80e2f985ed053e))) (q (q (w 0x375a16dc08f0869 0x6a46d3868f08be 0xfbc5fb82b31de6 0x8a419c42dd85d6) (w 0xb8e36585f485c3 0x73e28781cf089d 0xce44dd86b304bd 0xb6476e425f911a)) (q (w 0x2bfc49442e580de 0xb9e22884471146 0x1abc35880ad06ad 0x2ce40dd81b70d3e) (w 0x50c36d85af1b9a 0x7ec1ea85dc85ef 0xc0e1148b2485f3 0x6218bc67109a1))))))) (q (q (q (q (q (q (w 0x20c68f43198cc2 0xc7e01f8162863b 0xc8e00c8321828a 0x35607480d502c5) (w 0x352195c13b1ba5 0x2bdc5a443198632 0xcac191433387de 0x8c0f74323863a)) (q (w 0xd7c1768f1b0622 0x6219ac7890f3a 0x33bc58b8d330212 0x7cc12e43378292) (w 0xcfe01f8d1a867b 0x55611381550671 0x2022113cccb1d65 0x3aca1a1c96b112e))) (q (q (w 0x197c09089d107f6 0x332c2ad84648243 0x3aca1a4ca171316 0xd264498349142e) (w 0x28ca1a5c05f02b9 0x82430b81970cf2 0x4ec47388931522 0x10540b880f3024e)) (q (w 0x10a4215834b0032 0x34090898b0692 0x1a8434e855b0ef2 0x274475983fb0d4a) (w 0xd6c0cb400d822e 0x3cc097894a81e7 0x353c4a640f382e2 0x8ac30d412f9296)))) (q (q (q (w 0x252c0978e910556 0xecc00680f31012 0xfec34e86a10ef2 0x25540908eb30ab6) (w 0x45c4e883490dc2 0xee2006c98b0222 0x23c0b240f3827e 0x252c7488117025f)) (q (w 0xd2437089550222 0x1bca0b8c11713a2 0x5240b0808500f6 0xb041ba82a482c3) (w 0x2a3c67a839b0026 0x3a444a541978702 0xd263588b388583 0x2b1c75985ab0a59))) (q (q (w 0x14121a5c5011126 0x33ca1a6c56d07ae 0x1b1c39c89a7128a 0x138c1ad836712aa) (w 0xd6639c826686af 0x31b41ee8d5d0a01 0x2ed44a586cb1592 0x210c1ab835912aa)) (q (w 0xd6627183a91eca 0x8243598b4f16a5 0xd8636e83391376 0x30aa1b4c88d15e9) (w 0xdc6159836f8cde 0x252a1bac0830899 0x19ac4aa43778d96 0x252c00288430dc2))))) (q (q (q (q (w 0x344c6a043798222 0x174c0fd8a28870b 0x35e46ae439f8526 0xb6e16d89f50696) (w 0xb6c1a5c52302c5 0xa845ae894a85b7 0x3b410f828904c6 0x26ec104822107ce)) (q (w 0x58419083390a62 0xd9c5c988e70292 0x24bc08086db12aa 0x10ca076c0051086) (w 0x376c1e581d708aa 0x285c2718ccb1d66 0x101c2ea84ec82c3 0x44467982fb18da))) (q (q (w 0x10244cd89e31346 0x224c32f887502c2 0x58650b84e30db6 0x285c1e5842b044d) (w 0x10240288d40844f 0x1b6c0b082270686 0x5861ee8ac880a3 0x384a113c08f02c5)) (q (w 0xa24145827f05fa 0xbee1558229005e 0xe1206acd1f01a9 0x8dc07f434389c6) (w 0x88413f423784c6 0x8864dd82fd0672 0x5ac0b68d730031 0x1f6a0b6c1b70376)))) (q (q (q (w 0xcac00c4317862e 0xeae0fd80fe870b 0x89a1dcc3dd05c5 0x8c438b4227824e) (w 0x3d6a1dec9110672 0x3ab4093816f0a6e 0xe2c7338a9110ca 0x17d41ee83bd11ce)) (q (w 0x107c20e882103ba 0x3a0c03784a90486 0xa4c2e9891f0492 0x19444a581110d96) (w 0x2404343868b0c9e 0x1b844aa894f1126 0xac415680050a1e 0xef6023892f0572))) (q (q (w 0x2d2c077c0ef1295 0xf5e023892f16a6 0xac41de83d9929a 0xac41ec43bd8572) (w 0x5c41bc43d98572 0x28cc14e4171800a 0x37c2f785ed072a 0x174c365828f0112)) (q (w 0x129425c894b1042 0x1a1c345864f0ca2 0x25544498171123e 0x193c1e8429d8dc2) (w 0x90c343894b03ba 0x11c497829d1492 0xac415c83bd07b2 0x14154850f055a)))))) (q (q (q (q (q (w 0x356415a8a488573 0x7fc00c4379859e 0x3e4c0a2813b0e76 0x82410588e70672) (w 0xaa444981dd0486 0x621dec5d3059e 0x51409d864f0772 0x82415a83390d0e)) (q (w 0xce04b80328773 0x4ec0a0873b0032 0x25e19c8f93028a 0x56c09d8e790031) (w 0x19404b82311eca 0xaa444983b90492 0x4dc41085d3059e 0xef436c8111123e))) (q (q (w 0x25541bc894b0d96 0x82c5214097800a 0x11c497809711ce 0x254c15c850f0dc2) (w 0xf5a04bc005002a 0x25c4a6820f0ce6 0xfbc1d8891e812f 0x49c09d8ad30032)) (q (w 0x82419c8f931b0e 0x11c497867307ae 0x83e4a680970642 0x253400282171485) (w 0xee410788e68773 0x20c19e420f8572 0xbfc39d80190512 0x8a435286b70d72)))) (q (q (q (w 0x208219ec3030642 0x23c044891f1e76 0x290c4c6812702c6 0x25c107833d11ce) (w 0x224c15480050572 0x9c01289d2812f 0x1a1460f87d2804f 0x2a4433a81311e52)) (q (w 0x1d2c75087f71486 0x10941f483f1004e 0x208425c8b1901c2 0x20c044891f1012) (w 0x2404032803f011e 0xbac2fc8097129e 0x1428786e112aa 0x27ba154caad041f))) (q (q (w 0xe0c79282b98f3a 0xa4c1d543b98ca2 0x58c74283b91296 0x1b844aa894f10ca) (w 0x385449743ab800a 0xa2c33783e7053a 0xbc30b861b0596 0x143c36c82930ba6)) (q (w 0x2c3406e88ae853b 0x1a5426f851f123e 0xbd402681710d22 0xe0c0238f2d125e) (w 0x7dc14e894b0ca2 0x2a4419783ab0336 0x25c4a789010552 0x1b844aa82eb0bf2))))) (q (q (q (q (w 0xa7610780050a1e 0x3d43c58def1085 0x8ac548812702b6 0x2554107829d0412) (w 0x83e002850f0dc2 0xa760228c290395 0x72a154c10b00d9 0xbd64e98b9306be)) (q (w 0x5bc03a879f0e55 0xf0c51c882106b6 0x289442181ab00ca 0x4ac43282f5053a) (w 0x253c48081270262 0x1b844aa8c03012e 0x24bc00282eb0a1e 0x247a14ec20f008e))) (q (q (w 0x2c544a581110552 0x240402288c9004a 0x143c3708955129e 0x24bc1758c03012e) (w 0x30a43b24025808e 0x253c01281e30396 0x25c28786e112aa 0x9602382eb1806)) (q (w 0x253c0f2812301dd 0x24bc28786e112aa 0x1b444a42a9808e 0x147424382a91e36) (w 0x9407b8ee309c2 0x300c04b894f1202 0x143c37089551b4e 0x20a408c402585d6)))) (q (q (q (w 0x8ec1af8ee309c2 0x944e98b9305ea 0x83c6d3829d1522 0x25c4a7890105d6) (w 0x1b844aa85f9000a 0x3cfc48f40258a1e 0x1e9c11789ff088a 0xd7c243853d0222)) (q (w 0xc4428e851b1296 0x13840738da71d7a 0x25c4a7890105de 0x1b844aa8047125e) (w 0x3b24183406d8a1e 0x356434381790fb2 0x141ad83950596 0x31d43498d0681cf))) (q (q (w 0x1e5407341198622 0x1e9c3d0822f01cf 0x253c480811906ca 0xd7c7a74119800a) (w 0x17e404b811882f3 0x25540028179004a 0x3cca08cc50f0dc2 0x1a6434884df1b4e)) (q (w 0x25c4a789010232 0x1b844aa800502f2 0xc2448f41198a1e 0x1f2408887530792) (w 0x1e9c3d2894b03c6 0x24046d38ebd0626 0x5e44978097129e 0x83e28786e112aa))))))))) (q (q (q (q (q (q (q (q (w 0x83c34c886d1311 0x17e403681190876 0x146a036c005008e 0x1ed208cc51d090e) (w 0x56c17f882100a6 0x5044dd82d90672 0x9447380dd1052 0xfa432880ee80a7)) (q (w 0x24bc029851f1db6 0x143c3708955008e 0xb02029c06d01ea 0x1b6497891f0222) (w 0x195c78d8e430889 0x3cbc41d40dd93fe 0x138426f83f101ba 0x3be28d851f0d22))) (q (q (w 0x83e0c1822f0d09 0x10744ed8d57048d 0x3c94655820f095e 0x8bc0738c74848f) (w 0x24044ff87a70f42 0x34d2073c659129e 0x39c1af82ed18ea 0x91c76486510cae)) (q (w 0x25c4a789010a22 0x11c03680250bf2 0x143c3708955000a 0xc243e283c881cf) (w 0x195c06e87db0002 0x138426f870d0ca2 0x3bc073851d03b6 0x2404023805300da)))) (q (q (q (w 0x25540028097129e 0x2b02000c50f0dc2 0x1adc56f86170556 0x9b413b86790d66) (w 0xcf418183210452 0x3d9469e40538db2 0x208417f82311012 0x49c09b89bb0672)) (q (w 0x11c000892f00da 0x1b6401288e700a6 0x254c37089551126 0x6002850f002a) (w 0x1cd42bf8d3700d9 0x1acc10483d70cde 0x11c36e89bb0672 0x2554000894d000a))) (q (q (w 0x2aa012c50f0dc2 0xfbc3ab8bf70d2a 0x247c0f181cb0356 0x307c0888a391726) (w 0x4c40958da71296 0xbac7798c030fd2 0x2404093802511ce 0x11c4978097129e)) (q (w 0x2554000894d000a 0x1b2055c50f0dc2 0x253400280470666 0x143c37089550002) (w 0x19bc19d406d8156 0xfbc28f8ad30afe 0x361c1d880dd923e 0x202403682091f26))))) (q (q (q (q (w 0x239c01281450276 0x11c49780ab0a4a 0x96000894d000a 0xce40b8812701b9) (w 0x24bc000894d0a1e 0x3cbc169406d808e 0x76c26f848b0e1e 0xcbc5a4817f0a3e)) (q (w 0x1b844aa894f1202 0x1417580970a1e 0x2ae000894d07de 0x32fc3f18e2f0669) (w 0x1a6c37b8e5b0b1e 0x25544a789010a26 0x1404b850f0dc2 0xd7c3e940dd804a))) (q (q (w 0x1c3c797883b1cda 0x3744b9869109be 0x25544a789010ce2 0x1404b850f0dc2) (w 0x17f4000894d004a 0x144a6821905d6 0x247c05581310256 0x4023892f02e2)) (q (w 0x82403688e70a1e 0xa241458de881bb 0xd6c1b383951086 0x1a3c2bf870f1d5e) (w 0x3744d286031c1a 0x49c098812b10ca 0x5c448f83ef0156 0x1b447382eb0432)))) (q (q (q (w 0x224c4808047125e 0x1428786e112aa 0x8240128001129a 0x11c0b8892e80db) (w 0x3aba055c50f123e 0x4c47338463183e 0x25c4a789011486 0x2aec34b8b5d004a)) (q (w 0x1a545a480050d1e 0x2ac03683ef0c0e 0x253428786e112aa 0x1b747be40258002) (w 0x15fc093802511ce 0x19bc34a89731692 0xfbc03683d70c0e 0x6000894d0156))) (q (q (w 0x178a012c6dd10e5 0x24f2036c65d03d2 0x169475940978002 0x80436289270366) (w 0x1b82055c8931b7a 0x65c42140dd9996 0x79475e804501ea 0x82430d82ab0422)) (q (w 0x24041978a910716 0x219436d8893129e 0x101c055894b17e6 0x11dc0e082eb0dc2) (w 0x3acc0d986a30d42 0x1b84100840701ba 0xa9206ec8931b7a 0x3d408088430026)))))) (q (q (q (q (q (w 0x39e4a583bb09f2 0x8040738267125d 0x1b8405588931b7a 0x27f47c18d108157) (w 0x78c63189d281cf 0x84c7798da704d6 0x3be094812d05d6 0x4ee0f281010e9d)) (q (w 0x1d343d0845f1445 0x7a45158f9906ba 0x173c17589d304ae 0x33452941718202) (w 0x4444af40cd87de 0x2a420e0c92b02ff 0x641048375024e 0x1d6a123c24d04ba))) (q (q (w 0x59c4c8425783ca 0x15cc49388cf0b4a 0x2a43c688e282cf 0x166c6bb8a1e84cf) (w 0x494369426d8db6 0xa2413f427783e2 0x1cc41cd87070cf2 0xbcc369429d8e5e)) (q (w 0xb0606981250553 0x9b213bc0d304ed 0x138c5a687310932 0xdec369426d8b36) (w 0x189c7188a0d0632 0xaa645382a885a7 0x49406982050da5 0x4960938b4281a7)))) (q (q (q (w 0x2a42176c0ef0a49 0x154c25f42ef8412 0x234a179c5c90b8e 0xbce27882f30b3e) (w 0xfe01f80830031 0x20e14c829f04c5 0x380c0aa860d03d9 0xa662d78339191e)) (q (w 0x30a14fcbe91249 0x39fc43040c3808e 0x30e061891b125a 0x1b4a13cc28304f1) (w 0x13da141ce571b9a 0x29fc27c835b01ea 0xb5a01ac3b3006a 0x129c42e42ff8d1e))) (q (q (w 0xc1e1fb86028607 0x20da184c13f0bed 0x239c42c84b5058e 0x19f41628d108667) (w 0xcf6663833593fa 0xcce5f987630666 0x20b4712857f12f1 0x98c14c88710066)) (q (w 0x26ec0f982890d66 0x223400c803f0442 0x23cc0aa8e310292 0x41436d833312aa) (w 0x24ac19e88e083e7 0xcf619e88ea8533 0x210a0f9c1f30531 0x16ac5e642999152))))) (q (q (q (q (w 0xa6471a835b124e 0x1bfc39c80050db6 0x346444142998ec6 0x137426d84f905ae) (w 0x20bc52681010d2a 0x14175829910d6 0x1e9a14cc76317e6 0x1a541ae83631462)) (q (w 0x29340df8e35033a 0x247c492885f107a 0x140f981bd0532 0x211a0cec76317e6) (w 0x253449188690896 0x6765f98763033a 0x2ce405686b10319 0x21c40a182998376))) (q (q (w 0x255449588a9189a 0x1436d81f3033a 0x6401f8ed8833b 0x7ce0aa8e310292) (w 0x1c44717835f0f4d 0x182434b868f0ce6 0xfcc21280430c0e 0x160c3ed844509f6)) (q (w 0x12d466a87af0606 0xd4c405404391ce 0x6411080331086 0x554718814903e6) (w 0x6f4082819b0086 0x143c03080051d32 0xbdc0f988588087 0xb44209818c8443)))) (q (q (q (w 0x20dc4178155111a 0x7cc41e41558442 0x7cc423418d91c2 0x5540c6804311d6) (w 0x2602021c0051d32 0x5561f9812d0432 0x3ec32487d3062d 0x6361758c751726)) (q (w 0x117c33884fb0f41 0xa3c41084b90d16 0x6341af83650596 0xd6c1ca87af129e) (w 0x1ebc454894f031a 0x8860028155037a 0xbac0c682ff0e21 0xa2414583e0831b))) (q (q (w 0xd6c17fc3950596 0xa7c25a818d062f 0x1ebc0de81050db6 0x16bc14c418d90ca) (w 0x1b6c110818d0286 0x2eea0c6c043000a 0x263400c85ad012a 0x13940ad8127027a)) (q (w 0xd4c40d828f0112 0x20f408a82f710be 0x140218e99123e 0x22a417b88688443) (w 0x8840c6894d108e 0x140ce8e990086 0x25545f988648087 0x67639f8276831b))))))) (q (q (q (q (q (q (w 0x3332021c0d30085 0x20fc104836718a6 0xccc0f98d111276 0x24cc49786db11c6) (w 0x34042bf872e83e7 0x1d8c430883f037e 0x1b6c39c86ff17e6 0x886021891b125e)) (q (w 0xa2c7588a5706dd 0xa661ca82cb0512 0x2f0c00f801d13a5 0xfc12e401f804e) (w 0x1d9454880e10412 0x28e45c981dd0356 0x1f3a199c35b0726 0xe5414c828f0afe))) (q (q (w 0xbdc43081550666 0x7cc00f888b02fa 0x10c48d8933125e 0x23e44d9883e82ab) (w 0xa2c5af436f9276 0xdbc0aa8375873a 0x246c44581f30442 0x34c00280431266)) (q (w 0x289c16388408087 0xfc00c8c6110c6 0x247425a8e310642 0x38fa0aac043008e) (w 0x24f40aa81f3802e 0x20fa0aac043008e 0x2945138d01037e 0xc84630801910c2)))) (q (q (q (w 0x3e22052c92f1c62 0xe445c9883f0f52 0x49c09f80f51866 0x36cc430816302ca) (w 0x24d405288e300e2 0x24bc25a842500ca 0x246c499892d07de 0x492052c04302aa)) (q (w 0xa24145821f14ae 0xdd2092c6dd073a 0x26cc32641558e7e 0x41409288e302aa) (w 0x24ec1f788f90e7e 0x246c166804704ce 0x29433382cd008e 0x3322021c0050086))) (q (q (w 0x82412e40a58956 0x37340b786d2824b 0xdee15082f88443 0x2d4c16581dd0249) (w 0x19045f18959188e 0x4f400c41258c7e 0xeae04780908723 0x1cb414582c5005d)) (q (w 0xb1639c86ff0e06 0xf541a5885713c5 0x12942bf8439086e 0x1b6c08285bf0b76) (w 0xd2e021808f0542 0x3b604782db01d9 0xa3c02e80310031 0x96c4d6816501d2))))) (q (q (q (q (w 0xb14076834b00bb 0x23c36d85c30756 0x11c0f980430542 0x211c1f5896681db) (w 0x1b6c1d582c51836 0x250216dc2a1011e 0x10c07682db008e 0x6fc3c888f281db)) (q (w 0x20dc47388591d32 0x274c094847a85b7 0xb5c70e874d1726 0x7e42e784450fb6) (w 0x20bc4228bdf014a 0x2e0a0fccc0705d6 0xd8c26d857f1cda 0x38d452685bb06ba))) (q (q (w 0x379a0fccc0703f2 0xd2e39c816501ea 0x21142e78a3107fd 0x16fc74c8e2f0956) (w 0x1741758c0703f2 0x4942e186db0696 0x5c202ec043011e 0x210c4a585cf05ae)) (q (w 0x49416d82eb00ba 0x23c2e180ed013e 0x259a02ec0430756 0x2ad474c857f180a) (w 0x1744a68869108e 0x23c36d85c30756 0x17602381f30086 0x1cfc02382770599)))) (q (q (q (w 0x2a2451c405d80ba 0x49613180ed83ba 0x15cc0f8899d0da5 0x1b4a0b8c7390dfe) (w 0x15cc36281f10366 0xc3453b41f38e72 0x11c49e41f99832 0x7d40128a1a859b)) (q (w 0x180c2f88209091e 0x1c34736864f0c0a 0x1a4434a84db1e5e 0x13d41af83650766) (w 0x9619385c509f2 0x1a3c6948671060d 0x1c54388865710fe 0xe520faca7f18ea))) (q (q (w 0x184c02142d7851e 0x3d4012430780ba 0xb1400c842d05f2 0x4140478e310642) (w 0x250c0de805d0dba 0xa8418380471282 0xc3427a40258086 0x194460c87150d22)) (q (w 0x2b6c21642c5956e 0x11c012893f058a 0x96183805d020a 0x98a02ec3d5163d) (w 0x1217cc28f011a 0x381451c4025804a 0x1b4c1ad83cd0cc6 0x1ce42b981f303e2)))))) (q (q (q (q (q (w 0xa3c0468124860f 0xeac1b7408d8542 0x24cc47182a1060e 0xdfa183c043004a) (w 0x28cc13f88610d4e 0xa2c6d984bb14ae 0x49440e82cb0512 0xa84082808f011a)) (q (w 0x98a1a5c0250086 0x28dc51c828b03ba 0x1ce4047839906b6 0xc1c496834b06de) (w 0xa84499810511c6 0xc1e012892f0086 0xc84309805d0031 0x176150808f1c62))) (q (q (w 0x20fa183c043060e 0x23c0aa81650536 0x94133893b020a 0xd9460b434b8086) (w 0xeee5c989d302f2 0x238a183c34b060d 0x10c012830700ba 0xcbc37483b8860f)) (q (w 0x1e9c3d08457076e 0x19441c180271e4a 0x1d8c496893b181e 0x24bc47c89350756) (w 0x24c42e78a3105d6 0x944998043060e 0xd741df874c804f 0x28da197c9db0fb6)))) (q (q (q (w 0x1ce41ce83990516 0x24cc082802706de 0x23c5134027804a 0x38c419080190086) (w 0xdbe012802711c6 0x15fc6448d711039 0xe0e0a48521143a 0x147c28d87fb0d01)) (q (w 0xd842bf81270df6 0x24ea1b0c7391eee 0xe0c49683610cd6 0x6c1b7883f126a) (w 0x238c71883210032 0x24c44998043004e 0x9e012892f060e 0x9a18bc3170e29))) (q (q (w 0x15ec20a434b8696 0x23c13b8321015e 0x41436e81530e7e 0xd2c4718627097e) (w 0x94183802704ce 0x1332012c0050086 0x37c40382a708da 0x27d436940278136)) (q (w 0xaac0478ccb041a 0xb2c3454043880e 0x36f426a83970cde 0x23cc04dc4b50e72) (w 0x2be012810511c2 0x2bc0a9c2291a21 0x1e344aa40af804a 0x23a2057c0af11ce))))) (q (q (q (q (w 0x9de4708a51192a 0xe6408287290531 0x9408286791466 0x1cd42938162854f) (w 0xe54144825114ae 0x185c30a82251466 0xa4c15382518db2 0x3a6441b82770ba6)) (q (w 0x2bc012810511c2 0x239a057c02502a6 0x2be01280af02a6 0x2142076c0ed04b9) (w 0x117c24486530caa 0xa2c758868d04fe 0x19407682cb0512 0x1ccc2108c7d1786))) (q (q (w 0x41425a809b12be 0x3b6193809f004a 0x27c00f84b514c5 0x28245214153864e) (w 0xa32153c2eb0662 0x21c46268d8501ea 0x257c1988127054e 0x3b404d820904aa)) (q (w 0xa4c17586d9020a 0x3b614f84b5004a 0x24ac39c8dbd0731 0x9408280ed04ab) (w 0x1ba443840ed815e 0x52c01f428d896a 0xe4c71a8125109e 0x16bc5d7829906b6)))) (q (q (q (w 0x2bc04d80ed051a 0x15d204dc105004a 0x3b4c0d985a50026 0x4146de86c5124e) (w 0x952076c7390402 0x26e01281050136 0x212c2a282ad06fd 0x1c442e28a390dea)) (q (w 0xbac287829906b6 0x7c45487091d2e 0x41425a8cd50afe 0x26c05780250db2) (w 0xbfc16b8a86824b 0x1b6412886791466 0x2aba12ac2930ba6 0x7e64908a5f03f2))) (q (q (w 0x1c240928c6b04aa 0xbac01281050136 0x1ce4055409b815e 0xb5c1658bec8157) (w 0x19bc33c8a33072a 0x252c14985d304a2 0x255474c88431506 0x41404d891f0156)) (q (w 0x26e0128043004a 0x9fc51983010031 0xa2c0fd840b14ae 0xbc07f861b0512) (w 0x38fa057c5d30db2 0x26c012810500a6 0x59409c803e81ff 0x3fc0238016824b)))))))) (q (q (q (q (q (w 0x1cfc160409b8136 0x9404d851901ff 0x3804602409b800a 0xa3c40e84bb0386) (w 0x1ce43b1883f073a 0x26c49780250db2 0x8a4688805284a3 0xfc0c5815a8453)) (q (w 0x50c0a58299036e 0x1ba408288611912 0x10c48d892f096a 0x414012822911c6) (w 0x2246c242558136 0xfac430881d01ea 0x95441f86e91a56 0x24bc021891b096a))) (q (q (w 0x8a447182511276 0x95604d8105004a 0xe2c40c8ee31d41 0x53e4c78587029e) (w 0x1d3214cc3f100cd 0x3402153c7950006 0x324a156ccdb1d9e 0x1e3c14381ef048a)) (q (w 0x1d4c4e98b9302f2 0x7be0e88ee30ba2 0x15fc637833305fd 0x74415382ad03de) (w 0x10400f814f096a 0x24d436c85f9096a 0x238c0e8883f11f2 0x26c08280250452)))) (q (q (q (w 0x1ea41dc83ba8083 0x115c001898d020e 0xc5a083c7670f2a 0x7ba160cecf0cae) (w 0x41c18282c11eaa 0x36cc25d81d105d6 0x8ac05789308583 0x56c07a8c3303d6)) (q (w 0x2184160801b1332 0x24d436c85f91b66 0x74441f82eb11f2 0xaac082822911c6) (w 0x10448d808f004a 0x77460c40af8136 0x207404682f91262 0x41411488e3015e))) (q (q (w 0x10448d80250556 0x24ec12a892d0136 0x10604d892f04a2 0x94046c1050451) (w 0x26c1338040815f 0x10407f802483d7 0x19c147881c8453 0xe2c750839d009a)) (q (w 0x23e4098898f1522 0xe745d6829c80cf 0x1cfc36c85a315e2 0x19c097891a84a3) (w 0x3d407e825110c2 0x5543268def01ee 0x414114892d0e7e 0x238c02080250bf2))))) (q (q (q (q (w 0x26c0f5893b015e 0xabc1644041800a 0x19e33c8225016a 0x7b204dcd1d1c05) (w 0xce44dd8c2b147e 0x3954397409b8136 0x1494529812707ce 0x3bb447440af8db6)) (q (w 0x4be79c88e103e6 0x7ae4fe8d450671 0x16ac55a8335025d 0x4be36d8c050afe) (w 0x1020f6c3f30615 0x8e421c412f825e 0x8a66f1808b098e 0x1ce479c881503e6))) (q (q (w 0x1ce40f886d3066a 0x15fc2d58ab51ae2 0x104372812f124e 0x216439c80e6825f) (w 0xcf45f986db025e 0x219c0b8882e81cf 0x2f7c18d412f97e6 0x4bc45481a1014a)) (q (w 0x18140258695149a 0x1b4c337845b0566 0x2bc3f285ab19fe 0x84c77985250fd2) (w 0x1ce40f881bd0db6 0x211a052c0470a8e 0x95c0df895702e2 0x2fcc052886914aa)))) (q (q (w 0x8a2057c0470a8e 0x211c41281710702 0x16ac55a8d710da6 0x2bc49189270afe) (w 0x2fcc0f880a510d2 0x151c37280e70e72 0x1782052c041008e 0x1ebc0f683030b06)) (q (w 0xe2057c1bd19aa 0x1a940ad80f5149e 0x20b46248aed05d2 0x28bc0a48e311376) (w 0x3bb4057895f11e6 0x1b6c020804700c2 0x73 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,10847144930335655264275),(2,52),(4,1117010915222388856),(5,68916593786108188136472617),(6,8265100725005696868448),(7,75566940559948562027831430),(8,1117018060303040572),(9,139103053660317),(10,249),(11,14362001463),(12,9798992004),(15,436889299720773637),(18,15436775464),(19,4543754984059695882088566936969352),(20,16980287575),(21,123709488275657),(22,11074175122),(23,1044931881714384936),(25,95118360191109),(26,623989487468050393273698590805),(28,23021237967082814664669366460995251137014594445343),(29,123709420920918),(30,59243416400319521383055493),(31,9799016488),(32,1736744),(33,127008023060520),(34,262463237633904823839481896966),(35,712789),(36,34088551882759),(40,67707778957748160909017140),(41,1040449173949005864),(42,959366782899519542),(46,1035953821866975272),(48,7181353014),(49,136353669906519),(51,1040427731861512232),(54,563005485335617581),(56,31133049948873632766033936),(57,1130524467044843668),(59,1008906382693498934),(60,117111478739101),(62,110510113611816),(64,923348437818286213),(65,1067480666646577192),(67,110510113595432),(68,9731907624),(70,15503646760),(71,13490004008),(72,118210990153864),(73,1207024624592855044),(75,15034138720),(77,9224407986829291610262),(79,1491011),(82,76473044547728849660190773),(83,77380587633862830148198610),(84,16980385847),(85,9335092955962701062197),(86,126457260597391),(87,2535563674878206209884789984796703),(89,9076843046387410673871),(92,1013427569674494012),(93,609136323133382041685091147919),(94,8265042161715047964807),(96,113261979762831),(97,7896161336630457409568),(101,56825490983126115453902988),(102,9445196884334564794409),(105,126458938450120),(106,14295687304),(108,12282282143),(109,16980541613),(110,77380587548292236928876599),(114,37782510923156916854439965),(116,1204360),(117,554663635899451042296440619141),(118,9335092958720071229652),(119,2535563674877800246396183631880215),(120,100067571884085),(121,10671546500),(124,68726724927517),(127,15503990999),(130,163),(131,297082087974048643629687404177506722168189451082366980),(133,20771337584984254931543308019343630364),(135,8117526762517597233299),(136,15369674953),(138,5792948744214458990647),(140,47834259382294),(142,14295408692),(143,981901830580838533),(144,67707705139246668746326068),(145,1393940869088796793962869365431262466275581980),(146,87421309059112),(154,247725470450524196),(155,609134203786536521247909814289),(157,454910295165706269),(165,118208171581587),(166,1126035160665677974),(167,16949624555412863758636742565744074756),(168,1040449722295509124),(169,2069045962005017335543813650923526),(170,123705931046952),(171,76472749413385053704609954),(176,9003042550496724418693),(179,1153060608197451989),(182,67101729398243836627697796),(183,113810125013137),(184,139103590604957),(185,463918595274096659),(186,968384431340560504),(187,5192923331157109817544558197047416),(188,68723436593172),(189,1004404982089474194),(191,1135024217575620708),(192,216195324652478471),(193,68724845813801),(194,6510272591),(195,9335047910076594757686),(198,1008924522353262622),(199,15101296859),(200,8154397711225463095432),(203,9445872511695818301588),(206,1843415),(209,118209781702729),(211,13503503106795610161193),(212,3800466158588149440543),(213,3099219652964123844614),(214,1126026365579485343),(215,117661166641224),(217,1153060609204003004),(218,75566940623001156504936500),(220,999901932285042830),(222,67),(224,1135024212408041544),(227,97309530832932),(228,1153043561941557398),(229,2150150837085366486082543937691666),(230,127008023060627),(231,1139466786656821303),(232,37782510923150869070675997),(233,76171329687287030701695109),(234,139102583701558),(235,990909030104334388),(236,14967038156),(237,67625804152854),(240,8322375767),(243,123710025072726),(245,1139537163387854998),(246,463924092832391175),(247,19886624624802915867413498395071941613363209452877127465615364),(249,139103590604988),(250,309516143350931805722711834628),(251,391845606865674271),(252,8412616086262211215413),(253,125905155432488),(254,4575346525265165926444),(256,1153060608331669711),(257,604184865318429929678664278057),(258,126458535796936),(259,1026915284114505781),(262,127008023109833),(263,309517654581970785604282466345),(264,247725470047789063),(266,882795697455374469),(269,262460819745340580137078677510),(270,123705931063453),(271,1107986125325435030),(272,918821745695309969),(273,127008492937348),(274,127005338427432),(275,13489209367),(277,127004801294376),(278,74357129228998971589320742),(279,4095636594410358423596),(281,819750800901324841),(282,1035923583015108649),(283,70126183859667699789512744),(284,1117020816129425449),(288,56631425884201),(290,980480549788283978516755890204),(291,4361245480440631920808846766284840),(294,118211795378312),(295,117659959279749),(296,1040455219853647912),(297,66801010639403517983391877),(299,454910296507981865),(300,128104984256552),(301,711654512695975969),(302,792724804889280552),(303,1040453574143172758),(304,797232803100098601),(305,1044931881580167208),(306,14295474312),(307,139103322144852),(308,97927603565741934310375473),(309,2150148362716445149295238034014212),(310,77380329289372156064080072),(311,563005483322351657),(312,95117487751301),(313,7933036810931673301127),(314,123709353918621),(315,8412616117600977068086),(316,5369208877),(317,1153045214363558047),(318,56630687752199),(319,102266259734690),(320,5369077797),(321,968386080742285462),(322,9150584977883774517320),(324,11879686184),(325,11879702568),(326,76168156365348615232086069),(327,11879456808),(328,100615448461398),(329,128108608659496),(332,47833654894599),(333,671105067646361629),(335,13422649441),(336,128108474212392),(337,9003056068993060675757),(338,77380587534779238151594132),(339,982955222011022847953982242820),(340,140752992346316),(341,128108608430120),(342,119687567288488912231088160),(347,30239925592079),(348,3910993502291873857566),(350,40878466961410816243257568673749418006),(351,1117020815994978345),(354,68726255427637),(355,53331682910237),(358,123159664394325),(360,14430101663),(361,15101239479),(362,1117020816129196073),(363,12617654312),(365,554662124077981146811961098293),(366,2535563674878206218891989373853737),(368,127005875159080),(369,8707894651364685938852),(370,454903698095939601),(371,74961592138863465278144584),(374,309517050155981475390159134751),(375,91812912341014),(376,15973769438),(377,140752589594825),(378,2535563670040953260794049395326994),(379,1035946125218275485),(381,8523301086195101007912),(385,53331616145439),(388,1076447732250574991),(394,9298122869237550063636),(396,12282118276),(398,14295277608),(399,10067435560),(400,12282028072),(401,14295687208),(402,64987179291709346206105745),(404,77380587633871626777886892),(405,14295687315),(407,1182062010135729149805757042325336450314321924),(411,14429905053),(412,12282282134),(413,130856783372454),(415,14429511720),(416,51682885672982),(417,74357424376964631934189702),(419,139103523487844),(420,9076834034239346565270),(422,1031441426414805140),(423,67101913865684573723173006),(424,4501284810151336255514),(425,6509813777),(426,1117016416606322808),(427,67707778957690430172864541),(428,571996005928803410421265899561),(436,127008023060663),(437,117107988676740),(438,56629546852399),(440,75566055048613599891611689),(442,140748361277480),(443,1103505068303089760),(444,563005482315669545),(445,76170776149812295070949416),(447,1126035153283055664),(449,7933054825329310048340),(450,117110270378116),(451,9298010295745312423989),(454,8449153765299250864145),(456,118207634522244),(463,1040457422299242536),(464,5839167556),(465,262473514794756239832910438404),(466,14647138180724011745284),(467,2150145892881106406623418683408388),(468,127008023134343),(469,118210990153768),(470,125909182619849),(471,56631359103055),(472,1098995421161267333),(475,123315045764147695556632642),(476,37782843027598988672352286),(480,68723503702052),(481,22542404427784),(482,168797667967603080935804582264696155029510),(483,14362787926),(498,8412710707491904209032),(501,68723033743380),(508,262474421489161483201370275844),(514,7859236316688510255249),(520,563017030140936269),(521,1035941177416278150),(524,3800421122591674408991),(534,138552828133500),(536,74357424408485979290435746),(543,441397847553171511),(545,232759024621528827622867386372),(546,15053020595190753755202),(551,139103657705574),(553,9297978754047796494389),(554,9298167940976811319452),(555,14647106643980540108804),(556,140752589553871),(559,61026586763311),(561,391858252457369607),(563,8389091381),(567,1153045214564884637),(569,8302016734450324480084),(576,954863736451006548),(577,9076870067984906371238),(584,116004181540884),(587,1040449725382860996),(589,17614360195764928077464281604348329988),(591,33247747683392912806502438),(592,131402243891334),(593,1040445326866243729),(598,17614360245290690931238112318923784196),(606,117660025880662),(608,10256777031044682653702),(628,905309846831792274),(637,982956430863109539381197053958),(639,122106119953543011462660140),(640,14698602646),(642,120960574849172),(644,103907406004244),(646,1130537661654278292),(652,123709421158485),(656,14899929271),(658,463901001746030614),(662,122060220711062),(668,360318210316558377),(669,802215372181463478318693154820),(671,53332421566544),(672,139103322161238),(673,123709958086869),(675,16980295766),(678,64685390333463130842521653),(680,96768701513885),(682,134705074331846),(683,123709890871453),(695,486440442641662031),(701,9445867996554674692252),(702,1044962120432017583),(715,140752589668557),(716,68723033800733),(726,53331683172383),(736,120410818732189),(737,14429708424),(744,232759024621416237632183123972),(746,15436906723),(754,5111771402567171170161966808481940),(755,53332421566537),(756,56630217924649),(763,131401304367238),(767,963850594338021462),(777,14430052535),(787,15101288631),(788,74357498236005667703390343),(790,549493036447866899),(803,1040449725516660871),(804,14647097636781151133702),(815,16443416628),(818,25389656068923176257732614),(819,126458200227942),(821,68726255165469),(826,1648378493358686254),(836,127005875339414),(851,1112492474604183709),(873,14631420108),(880,139103255052384),(883,463918595744276548),(884,436893148011470879),(911,9150648037080355012728),(914,9482725463602595774642),(915,9150233644883486449693),(920,17181819102),(923,1139547053220429896),(925,604184562976222496841069330594),(932,999886538987978899),(934,1787965337157812228),(935,46732801245204),(937,1823994134176776196),(939,1842008532686258180),(940,140752589652113),(944,3350797),(946,3099179116718851145732),(947,3252501),(948,100615985463432),(949,137454457438383),(950,2150187986168168849249794175631432),(952,3252503),(957,3350811),(963,3726571094802407170065),(965,1008892638194090080),(966,2072759),(970,3252519),(972,212951378718396210411173224454),(975,121510330744989),(976,1783483730447679532),(977,2150183033198864486649485104529412),(978,1819512527466643500),(979,1842030525603495980),(980,360322608497287190),(981,14942340130748496445506),(983,68725181620297),(985,37480611392548597035008028),(987,76169742933987433670213686),(991,1008924526312685596),(994,3252549),(995,12282134673),(997,3726625148993387438100),(998,1040432130444902532),(1004,224307217989731),(1005,14610298737421724516418),(1006,216060880781411),(1007,222108194734179),(1010,7181492262),(1011,1135011021691519029),(1012,463926290647785513),(1017,900800198816596040),(1018,47832917008403),(1021,53332421566486),(1043,8412201745201760739369),(1050,48854727042712331440346837525450629124),(1053,20771662155538044358540889757403488302),(1083,66498779337645890406162580),(1084,17181294749),(1085,623995532539951397781544075397),(1086,1098995421160743045),(1089,262470492295739760873408970758),(1090,77380587498711402630520873),(1099,117111142899764),(1101,8560329707622524969126),(1102,140752589652175),(1103,2535563662182935433296210846433284),(1104,9150684064767996665873),(1106,1044962122512392367),(1108,436889299720773663),(1119,391858252457476103),(1122,32040260853933970167242781),(1125,14295416966),(1127,139103053717710),(1128,140752589611209),(1130,14430027935),(1132,76171477175631088907100210),(1135,32038784970290135944118294),(1147,136347495604278),(1149,69218862368687170989236274),(1154,119688268305291162239385660),(1155,97927603565741934780162118),(1156,74775179788341),(1157,1117012568181407864),(1158,5460483971288075116553),(1162,1116972980930379896),(1163,97314161827913),(1164,1116993323036344440),(1171,16980361431),(1186,1153060607257886927),(1192,136354542641272),(1197,1116980128896811128),(1201,74959230527719588487667734),(1205,968391031362986036),(1207,1117015316825890936),(1213,15101296848),(1214,108313439240333),(1215,117111747322013),(1217,463922444504735766),(1219,66498963570875804693971084),(1222,34088551882774),(1223,391847256133115935),(1225,5839167508),(1226,122060220809366),(1227,14430126239),(1228,954846142989500446),(1234,60480052568134),(1239,15101313244),(1240,15101296799),(1242,17247993976),(1245,12282380438),(1247,1040457422434017446),(1250,118210990080135),(1257,30240126828564),(1260,139104663568468),(1261,262470492037476332793191841836),(1265,7933005284632488460420),(1267,15101255863),(1275,1153060607593439420),(1279,37782953658532082238308398),(1281,9003051565391755378821),(1283,140752589553823),(1291,118211795869897),(1292,110510986133649),(1294,13490110609),(1299,10537205893),(1303,9076829475105120002065),(1305,103915527094429),(1306,9076834034237199081622),(1307,139100905914530),(1308,32989040255012),(1309,11990861078954968186946),(1312,4990062091780815136696132941717512),(1313,34088551882790),(1315,125908847075461),(1317,905324140952739926),(1318,46734747541533),(1320,1026920778988101686),(1323,138000387637410),(1326,999901932285042838),(1332,9003042498810281795601),(1333,62871743390167550533894278),(1335,53331213467656),(1337,53331213467716),(1338,56628540219439),(1340,1117016417612955768),(1342,8389287996),(1343,68725181546556),(1345,68726255427657),(1347,109960827248721),(1348,1441853),(1349,499761),(1352,30240126844950),(1356,68723503702036),(1360,936828446616682629),(1361,9933226007),(1362,139102651064477),(1364,47834460495901),(1365,1228821),(1366,1114135),(1367,8389435452),(1368,71335183677961896652873934),(1370,53332622434333),(1372,1108007568553975958),(1373,68727664451629),(1377,113260906021007),(1383,113260906135695),(1385,495452589698629654),(1386,102266460979345),(1398,1134987380178100348),(1404,16980418733),(1406,8560329705973458854023),(1409,1031448024021835924),(1412,13490167941),(1413,123707340374173),(1416,9076838540034976899143),(1419,1228933),(1420,40136737955848),(1422,140753395024076),(1424,9224218816401005338781),(1430,77380587570812985120686244),(1443,954842291477291049),(1444,463918595878494230),(1446,1108007568553976006),(1451,963870386419851397),(1458,1134986279256465449),(1460,900799095143538729),(1461,1026899886588960809),(1465,103366576586897),(1475,77380587633871626778149073),(1477,3910993503941007040542),(1481,32989040254996),(1486,122407650373614628820762655),(1490,1139536065151541458),(1496,454896551270432809),(1498,563005482785480745),(1499,851249055828189225),(1511,2150190453584585897409895756611588),(1513,91812442480676),(1514,91820294275113),(1515,140748361277585),(1516,15053020599039849799746),(1517,60479918317645),(1523,1116994974048518160),(1529,16980304031),(1531,463924642386993193),(1535,77380587624847383616520312),(1537,391843407506776071),(1539,6510190624),(1545,16912310332),(1551,3910993503941141299230),(1553,1024107),(1556,8389091357),(1558,136353804124245),(1559,139104597409980),(1560,1040453574143418569),(1565,8389009453),(1569,56631425687559),(1570,56631627227183),(1572,15235211414),(1574,1135029716073283614),(1575,1153060608331727055),(1577,14966071369),(1580,1071983720276877513),(1581,1004420926617862174),(1582,68726255132717),(1584,12282224776),(1590,623995532539951397781544075412),(1601,9003056068993060732965),(1604,1004420928631373854),(1605,136353804877944),(1606,1004420927825969182),(1609,68726255386672),(1611,959380530956247174),(1612,97926681115946059326627910),(1616,68726255427652),(1622,1040453574143320214),(1623,454893802491289620),(1627,7564070402610823307400),(1632,91816133935174),(1633,9150598491986426708088),(1635,16980238519),(1637,14698602694),(1638,9076797952108765085734),(1642,6510329929),(1645,53331481927712),(1646,1153045214564835529),(1650,7181492294),(1656,436889300727308305),(1664,53332622778400),(1669,59380137852945),(1670,14966071376),(1674,13490184327),(1679,14295302277),(1684,30225949719762040749342724),(1685,6509797393),(1686,2150145887743245451231439786057734),(1687,67102983830884043935842438),(1688,436900845800628241),(1690,2474706541639984282934696663859250),(1692,2150098843603716459575852614696964),(1694,82473305383045),(1695,86321730297989),(1698,131407076245671),(1701,16980287645),(1702,17613609736706072651375553358132822020),(1707,2150158273491089243907087965470759),(1709,140752387973295),(1710,1008924524165496928),(1712,1098999269653364869),(1713,122601385664534),(1715,140753462108319),(1718,53332152672285),(1720,53332622434321),(1725,1044962122311262409),(1727,14430150815),(1733,8302030245798761529416),(1735,17181581519),(1739,55531176370249),(1740,122060220833975),(1744,139104060407965),(1745,139104864895030),(1746,74961924036119613473325176),(1747,562979093835259945),(1748,110511455912069),(1753,53332152672273),(1755,1098995421161300116),(1757,127008023134415),(1758,139103724609698),(1761,562996686356914205),(1762,56629546967087),(1763,1108007568553951367),(1765,97926681115942210632744964),(1769,14295416979),(1770,81917643235378),(1772,463901001544704022),(1773,1139528917520589001),(1777,1153060606586691772),(1779,140741179777044),(1781,8154397742013869072520),(1782,33539064520742),(1783,562980193548083220),(1787,262474118076966323544475885574),(1792,122602056712224),(1804,589329584920792348176835461254),(1805,9445196888733550952470),(1806,15089819494550180372486),(1810,436900845800644625),(1815,68723033915437),(1816,1499283),(1818,382838957366747165),(1822,16980435166),(1823,117661972742198),(1824,1843388),(1827,8412620603609962020880),(1841,2656412220204165152772),(1842,17614299395583884019244364937715302404),(1843,47832447107091),(1844,1648378493358686247),(1850,53331682893841),(1851,53331213131793),(1857,328789163828887559),(1862,5369094183),(1864,68726255165481),(1868,68725181423645),(1871,1116979029250982008),(1872,252559716987521837668862312452),(1873,262463237744553761983627837444),(1876,9298059812248247607377),(1879,2028404386586195586886435954900998),(1880,60479649685552),(1882,262470492037476332790507159556),(1883,1114133),(1886,454892702778335252),(1887,138000991568022),(1891,563005482315620381),(1892,4612240021110173220910),(1895,119687567288493311217205314),(1896,562996686692458525),(1897,1139544861647274146),(1899,120960574890117),(1901,7248404551),(1902,454892702644117512),(1903,37782953604482289237344285),(1905,51682885427219),(1911,26391030702085),(1912,463901001410486280),(1913,463904850171043881),(1923,563006585048571945),(1926,14295474326),(1930,140754267521207),(1933,68723436593188),(1935,14966071328),(1938,68726724976693),(1941,454916893846347846),(1942,262474118076930293647676858374),(1943,8389607501),(1944,9335169515514951745656),(1945,2535603289865899420818481357373484),(1961,16980492510),(1962,423386197420032007),(1965,1031444175731146949),(1966,382836208453361669),(1970,1008923424519667808),(1975,262463237855265752723526688774),(1976,454896551404675113),(1979,16980361399),(1983,140752589349023),(1984,633901773822821833528099201144),(1986,75319768064038),(1987,91818415226921),(1988,32038858784289677948207133),(1992,17614339905927684190041041413173665798),(1995,423386198426705951),(1998,5704687635),(2002,77380587534779238151594005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312469f86a50405 0x206c01a81491376 0x7e474c8353107a 0xb5401c88e11256) (w 0xe602080a50dca 0x1dc048c08b0121 0x148401c819b05b6 0x29ac1e6827281cf)) (q (w 0x22c04e84c711d2 0x23cc16d88151e0e 0x2874405412f8082 0x2ad40978149066e) (w 0x16ac2d28d710da6 0x66c05280e70afe 0x335464640398072 0xd244cb40e78afe))) (q (q (w 0x21640d0c143025f 0x20ba0f8c6db0a42 0x313462d8e99066e 0x29401c81f10b5e) (w 0x375456a8a888073 0x57c17482fd03e3 0x80e08281f99376 0x3ec1ca8bcf038d)) (q (w 0xf043a7835b06ca 0xf5410a81dd1e36 0x207c10182910036 0x6f40578353035e) (w 0x3c1c49f8e991082 0xdfa057c041008e 0x207c16c81af8976 0x5044dd82030d66)))) (q (q (q (w 0x218c0e3c6dd0082 0xe471f842d015e 0xe60238061014a 0x1acc4918c530135) (w 0x25040a489bb0c26 0xe6023803911d6 0x211c49180911049 0x259c74c88a906a6)) (q (w 0xe402080a50352 0x21c417b884e8123 0x307c1868134815f 0x2bc6d38ccd09ea) (w 0xbac073822d149a 0x3bcc10987e50db6 0x21c4626812e815f 0xf9c1b8412f8db6))) (q (q (w 0x1b6c297852d0d62 0x45450c880c8453 0x16bc2dc882f0976 0x4bc74c82290afe) (w 0x149409380af082e 0x24401c8041014a 0x16bc36d81a0815f 0x2440578869025f)) (q (w 0x7b400f826a8123 0x12b2057c5251de6 0x6f44e984f503c6 0x68610982eb1b4e) (w 0x7d40258dc5183d 0x2bc0d0810304d6 0xbac6d38f07008e 0x3e740d485251de6))))) (q (q (q (q (w 0x24421689411286 0x29402080470072 0x255474c87be8073 0x1acc04d85ab03d6) (w 0xe416681491376 0x210c1ad8d2c8097 0x5c40f982110716 0x253c4808955031a)) (q (w 0x2464a68ef305d6 0x253c077812f10c9 0x1fa44a58091129a 0xb3402588e70a4a) (w 0x10401c894d008e 0x8a2025c19d0073 0x8d2048c525024e 0x12c28c409b8586))) (q (q (w 0x221415240398072 0x80409d8837030e 0x36f4076873911d2 0x12e0208039020a) (w 0x27fc764835f06a1 0x29bc0268249059e 0x1ff427d81a700d2 0x160c0cf87ab0fb6)) (q (w 0x1ebc0de83030b5a 0x29625a85bf19aa 0x9fc00c81ff0429 0x29740dd80b50162) (w 0x29442c814b0286 0x9dc01a8a2f102a 0x1842fc810511c2 0xe436c88e70a1e)))) (q (q (q (w 0x12c4798e99106e 0x20403b40358082 0x83411188d50da6 0xe401a84071996) (w 0xf3465088e8806b 0x238425284970766 0x169466a85b90da6 0x23cc01a857f0b56)) (q (w 0xd601c88e70096 0x1a940d9404b9eee 0x1b4c6de87391376 0x41402585ab0b4a) (w 0x12e01a81490072 0x1f32030c14904bd 0x213c71883391a7e 0x31346b88ab5105a))) (q (q (w 0x12c4aa80610afe 0x12e01a81490072 0x12a403483ed0849 0x2a1c13887f280d3) (w 0x1a243098231159e 0x33542dc8e310672 0x5ec0c940778292 0xbf41be80a30f16)) (q (w 0xce44dd86890462 0x1b4c03b88431c62 0x15fc2d585af0b4a 0x5240258e9900c2) (w 0x3e9201ac039006a 0x24841008caf0026 0x20f46de80ed0e72 0xe2025c041020a)))))) (q (q (q (q (q (w 0x12d469440619c7a 0x3e743748c0703c6 0x6fc09d89d309f2 0x1de17582110202) (w 0x28424b846b130d 0x88c36983cf0226 0x101c0e68ccb041a 0x18442788a91256)) (q (w 0xe4020819b00ee 0x95c4334061806a 0x2fcc020803901da 0x20bc2b88ed28143) (w 0x83446a85550da6 0x28402584071996 0x219a050c039020a 0x4ec5f980a381da))) (q (q (w 0xd402080390142 0x20b4576815c8143 0x2ec407a895f145e 0x50c17580411726) (w 0x174c58840af8296 0x8f44af8eb114de 0x8244e98caf0476 0x3be52180490f32)) (q (w 0x213a097c279183d 0x3bc0978e35015e 0x32b449584b50a72 0x284438896d0286) (w 0x143c01c86d900c2 0x3992030c0350082 0x1d5c25584b1076e 0x6f410888a90dd2)))) (q (q (q (w 0x3e746118f5d05d6 0x9ac16781808143 0x34e45218a910572 0x3e740508467015f) (w 0x143c0308da71846 0xd47ae82eb037a 0x37448f40618082 0x127a055c7390156)) (q (w 0x82c22f82cf0716 0x119c3d040dd85d6 0x3740de8f9d0e9a 0xbac6d38f5d0422) (w 0x1fc0ff803c81df 0x9fc3c5801907b6 0x252c41080b50162 0x32b448f8a83026e))) (q (q (w 0x29740dd814b0506 0x210c07788650286 0x253c05589551d32 0xe436c810500c2) (w 0x202a01ec0350082 0x131c236846b1b42 0x12c39c8de3092e 0x1242025c1051b7a)) (q (w 0x27141d483b301ea 0x2742038a6b0866 0x20b4495808b098e 0x35c4454804b109e) (w 0xd4020803900ee 0x169436985af0afe 0x20ba025c03d0b56 0x32bc09d80f5032e))))) (q (q (q (q (w 0x12c62680a30e72 0x10401c86d9020a 0x12e01e85af006a 0x454548812709d1) (w 0x308c7ce8d39039a 0x119c66a80e7105e 0x12c74c8da70142 0x3d7417581bd0072)) (q (w 0x16bc2bf8041006a 0x3bc4aa404b807a 0x12c4a780ab10ca 0xe401a803d0b5e) (w 0x3fc01c40358082 0x11c2a38035806a 0xb2c252837e807b 0xcc1ca8aa114ae))) (q (q (w 0xa4451980c5012a 0x80c4528d7b15fa 0xd4c48e881f0c46 0x4140e38863014a) (w 0x21044a186d90bf2 0xb1449f85d31d32 0x12e0208047127a 0x2847ae8da7015d)) (q (w 0x12c472846705d6 0xe401e842d1f3a 0xd449e894311fa 0xd428c8041008e) (w 0x1dac6974035800a 0xf65e9861e8073 0x88c66583cf0da5 0x12e203820d092e)))) (q (q (q (w 0x246a030c1270441 0x24bc01a83830346 0x1de01a88e3006a 0x1dc01a89e711c5) (w 0xd6c0f9893080ef 0x286407a8b93195e 0x1403b8041006a 0x149c0408018812b)) (q (w 0x246c04a813d028e 0x24bc6b8881d1152 0xd40028bf310c2 0x249c0ec857f00ee) (w 0xbac09a80448103 0x276454891a812b 0x74c36984c70015 0x83411185551996))) (q (q (w 0x244499804b080e 0x9bc498404b9276 0x24cc24b83b3079a 0x35c440e84c705da) (w 0x274025857f03b2 0x24ec497850f126a 0x1403b80410102 0x19e4119409d806a)) (q (w 0x26fc31185d30c52 0x28636d83cd18b2 0x1f2411e845b0a75 0x20fc3d38a430506) (w 0x37bc4e98179183e 0xbac6d389351726 0x7c43081431276 0x12c48d84b50a72))))))) (q (q (q (q (q (q (w 0x204002809d1912 0x10401a8077125e 0x7fc03f80268147 0x28cc56a827f0032) (w 0x2c405a8a5d0296 0x3532013c1430376 0x20fc61480f70572 0x28bc40e80a3004e)) (q (w 0x23e449a81050bae 0x24ec1758da70db6 0x12d429c801f10c2 0x274644804b1236) (w 0x1dc4978081000a 0x227a013c041006a 0x3af4521898d01c6 0x9c4988f710772))) (q (q (w 0x246c25a801f0a72 0xbac04e8c890096 0x24ec4978935000a 0x1dc02080350102) (w 0x24407f8932804f 0x10401a80270b36 0x99c49d402780ee 0x1203bc0350097)) (q (w 0x1e3449d4027804e 0x20fa040c03511c6 0x1f1c18c81bf0226 0x2460cd892f0186) (w 0x1a44270841107f1 0x1fec28d851f0036 0x6e49a81270902 0xf5444d8bd50429)))) (q (q (q (w 0x3b6c41d409d8c46 0x1542051c3790ca2 0x188c04e857d0596 0x104441f80a31262) (w 0x24cc34883e7156a 0x6c3fd851b0a3e 0x24d408281270902 0x36cc40e858711f2)) (q (w 0x204718809103f2 0x24bc0828db3103a 0x238c013892d0082 0x2c5c18c401b806a) (w 0x20745a381ae8103 0x26ec3598041125e 0xd443086dd0282 0x2440f8815e8123))) (q (q (w 0x5044dd82e905fa 0x238c082801b10c2 0x14fc6ab401b806a 0x3d4a048c4b51d1a) (w 0x12ec345866f1a1a 0x104497881d168e 0x65c41f409d806a 0x1b644e9804501ea)) (q (w 0x149477189330396 0x4c42c380dd03ee 0x24bc47c8935020a 0x10400d82eb1806) (w 0x1ce40138035125a 0x29606681ce8147 0x37aa055c73917ad 0xf341b98b2d15aa))))) (q (q (q (q (w 0x1ce426381b30cc6 0x16a436940af8d8a 0x24ca058c16f0392 0x49c4cc85251406) (w 0x1b1457c80af0162 0x25446281dd1262 0x246c04580ab107e 0x2740518861014a)) (q (w 0x24d4082893b0e72 0x6c1758c0311f2 0x9c01a892d0082 0x1ac3b28b92813b) (w 0x1494778812f0256 0x1ae1758c031de6 0x2a4412181ab05e9 0x188c30b82091cce))) (q (q (w 0x1ac49986d90ba6 0x14e41758c03126a 0x1a2c337838d1236 0xd4013892d0082) (w 0x28e1b380e480d7 0x12ec6d9853900d6 0x27440e8b470016 0x9c496892f0036)) (q (w 0x2e020803511f2 0x1fec3d38bd90dd1 0x369c09880dd03ee 0x160469a406b85d6) (w 0x195c0c285b91d92 0xbac47c8c930d1a 0x12d429c89350216 0x300c3b282f4814b)))) (q (q (q (w 0x8ec51c40ab85d6 0x2ac3fa8e67025e 0x7c16e8539014a 0x6c04e806b096a) (w 0x23e4013892d125e 0x2960208035126a 0x90c057c1e31cc5 0x14941098ef10256)) (q (w 0xaf2058c2eb1806 0x188c0958ee309c2 0x78c49880ab0ba6 0x2d6175893503ca) (w 0x3bbc5c587f51a71 0x274c51c8f1b0486 0x922061c2eb1b4e 0x2d41058e671cc6))) (q (q (w 0x24cc36c80c303c6 0x300c47c89350162 0x9c496804105d6 0x2aa058c0351236) (w 0xae40958f1b03c6 0xbac6d38ef30a4a 0x26340938a188187 0x274c51c80f5183e)) (q (w 0x30c49986d9016a 0x29448d80b1059e 0x2c06382eb1b4e 0x24bc00d809d00d6) (w 0x24d447c8027125a 0x3ad2005c0350082 0x8c07b86570dee 0x3e42cc81850e22)))))) (q (q (q (q (q (w 0x274005836707d6 0x300c49788f9126a 0x24b4020801b05d6 0x2e0028027006a) (w 0x16404d401b80ee 0x5040dd81ad1d7e 0x1b4c04c8aa080b3 0x514240849d0942)) (q (w 0x87c78a872f08e6 0x1f9c14a8a5704c2 0x2c2c1cc839d1efe 0x238c36e873f0c4e) (w 0x1c240058041020a 0xbd203bc0350036 0x3b8c3a9809b9dde 0x24cc154845b173a))) (q (q (w 0x7dc09887a50a4a 0x369c39f8c0301ba 0x9c496801b05d6 0xd4020893511f2) (w 0x1294503401b8016 0x21846b3866f0d16 0x2c03b873f0036 0xd6c51c401b806a)) (q (w 0x4c4548839b0476 0xb2c1ce40278596 0x2e005801b0e7e 0x162c11789ff0d0d) (w 0x2e00580048037 0x3a01ac2eb1b4d 0x138c36d8b4d1b8e 0x7640ab852a801f)))) (q (q (q (w 0x41427186db1bb6 0x6403e84328083 0x225c3cf845513c6 0x414271896b03ae) (w 0x104a03bc6d30796 0x251203ecb4d067e 0x27627188f30e72 0x1f636d807d0015)) (q (w 0x325c09e803f02c9 0x138c36d833f0a5e 0x1f6005807d020a 0x414144828b0861) (w 0x213c0ee8044814b 0x2c04783ab048e 0x864158809f12da 0x23cc093898d1522))) (q (q (w 0x138c6e3804112ce 0x1f455c8a17014a 0x20da022c00b0db6 0xeac04fca5101f2) (w 0xb2058c00b0222 0x6404782470236 0x114058813d0016 0x138c6e38a17014a)) (q (w 0x1f400586db1572 0x6d2016c00b1b32 0x4444f187050baa 0xb432f896b00ee) (w 0xac50b80410a56 0x2c27186db00fa 0x26944af402d820a 0x347c00c404592ce))))) (q (q (q (q (w 0x36ec4678d6080ef 0x1f636384e30446 0x2c016831d0445 0x2a441048482805b) (w 0x19dc2068535024e 0x29600584e30db6 0x3862058c3670e21 0x49c548820905e2)) (q (w 0x138c36d83a90a5e 0x296052800b1862 0x249c04e852512cd 0x104c016852f024e) (w 0x138c36d8dc7169a 0x289c636409d8016 0x46c007869f10fa 0x814297813d0032))) (q (q (w 0x2c36d84e31b8e 0x255a007c09d0e12 0x1a147488a5106e2 0x129439a866f008a) (w 0x21411c869f0872 0x10408883b107a6 0xf9c09e8019001e 0x1b945a6852f1b8e)) (q (w 0xb400584e30db6 0x24ac14688f2801f 0x2763658160808b 0x29ba05ace9111d1) (w 0x3a444908eb1047e 0x2d454880a50cde 0xf9c03e8d7f008a 0x138c2978127169a)))) (q (q (q (w 0x46c04e82bf0db6 0x30c401686e50446 0x2552022c00b001e 0x274022894b1d22) (w 0x2c03e82230236 0x1d4a007c00f005a 0x3b7c07b87a500d2 0xd9c1f580f91852)) (q (w 0x2c6cc800e805b 0x3fc136400f800a 0x3c01586db0e7e 0x59c053400f8016) (w 0x138c37f856b0e72 0x11608d80188057 0x1a6044824d00ed 0x313419f8e25105a))) (q (q (w 0x15fc005802b12aa 0x16ac2d286d30b36 0x47c1c84077801e 0x1a412d407d9e1a) (w 0x15fc0058d0100d3 0xdda052c00f0b5e 0x3d941b38db7155e 0xcfc03e80a51086)) (q (w 0x1b4c2cd800b09c6 0x1dc00785ab0b4a 0x138c08e8db680ef 0x169436980a58cbe) (w 0x1dc005800f0b56 0x2d6629800e80ef 0x1d40c880ad0a61 0x3d9422a8d5d06b2)))))))) (q (q (q (q (q (q (q (w 0x140c410811b022e 0x1b2c7ad88a11b6e 0xac4aa8e911296 0x105c27186db0dca) (w 0x16ac2d286d3014a 0x166c05a80770016 0x3c7c0074077801e 0x45c1f5883c815b)) (q (w 0x24843658db701ea 0x169436984e31d22 0x1dc005800f0b56 0xcfc03e8068816b) (w 0x1dc05a892a80d3 0x16ac2d286d30056 0xdaa015c00b001e 0x149c535815d0132))) (q (q (w 0x22c26384330812 0xac1e5897f04b6 0x169436985af0016 0x2b4034800f0b56) (w 0x16ac2d285af0016 0x1b4c00580a5001e 0xae00785ab0b4a 0x210c4a58357155d)) (q (w 0x376c4aa800d0222 0x1b4c0058077123e 0x3c2cd85ab0b4a 0x484028400d8056) (w 0x1dc015891f001a 0x2c007859b0b56 0x4341d48018801b 0x32bc4ae400f89c6)))) (q (q (q (w 0x130c26486d28057 0x1acc6a2872c80a3 0x368a034c9bb0672 0x2ed44ae407d8152) (w 0xd7c1b287a08133 0x2a65db895c814b 0x9fa043c08706f5 0x41452b40ad820a)) (q (w 0x30e0828a32816b 0x2dca062c105146d 0x4146de40c7820a 0x376082821c819b) (w 0xc92071c1050e75 0x4140a840e5820a 0x32e08280ca81cf 0x5b2077c105069d))) (q (q (w 0x4140294115820a 0x476082815480a7 0x65a08fc10506e9 0x41417d4121820a) (w 0x4160828250826f 0x6fc09dce01124d 0x12d44268bf310de 0x220a2c9531252)) (q (w 0x138c1a1820510f6 0x3c2f2414b8db6 0x52c1cf800f8012 0x25720a8c4e30d96) (w 0xcfc0a881558cd6 0x24e20a8c971109a 0x21341b381511da2 0x371a0a8c14512e2))))) (q (q (q (q (w 0x138c36d814b1c02 0x254c6bf886f037e 0x46c04e414b909a 0x138c365814b001e) (w 0x3c763895c801f 0x254c4b884b5109a 0x3a6449c400f9252 0x5144b88151001e)) (q (w 0xc4004400f909a 0xa3c50e80df02ca 0x23c25284bb1056 0x1b6c0a480688063) (w 0x6fc018813a813b 0x213404785c310de 0x24e206fc00f12a6 0x14240f940418082))) (q (q (w 0x23c41758caf12ba 0x26d449385ab013a 0x37c02081010e12 0x1c7a020c84d001e) (w 0x378c24b846d08d6 0x8340668ccb1216 0x1c240208407136a 0x13ac4ca4041801e)) (q (w 0x8dc0fd80090032 0xa840478417050a 0x554018805d1c02 0x23c2e1886f037e) (w 0xd9c71a88f08063 0x257408889390c26 0xc642680311d8e 0x242c1b480a10131)))) (q (q (q (w 0x101c021820d1996 0x1044b883670062 0x3e4a9884d001e 0x34a018c5ab05cd) (w 0x2342020c00f01fe 0x3c02080438e7e 0x57c084803e801f 0xfc513404182c6)) (q (w 0x3c020813d0012 0x25c44da812080bb 0x3bca04cc00f0db6 0x12d466a85bf034a) (w 0x5c407a802a813b 0x23c2015c9710132 0x21bc02e8337013a 0x25944a9800f05ee))) (q (q (w 0xac00740999252 0x2640ba800e8057 0x2747c2815c813b 0xcdc478821305b2) (w 0x2764b2805d001e 0x20ac04580e5196d 0x140448583cd013a 0x26420b800f0062)) (q (w 0xc458480088063 0x23c40158f0712ba 0x26402e800f066e 0x4a43a6400992ca) (w 0x34c004402b825a 0xe52004c0090086 0xc60c581150512 0x3a7c27a84d70c8d)))))) (q (q (q (q (q (w 0x3e943e5404381ea 0x3b4100895d0026 0x3c00480cd0e72 0x34e419640999272) (w 0xc4c27a81e309ba 0x27623382eb1c5e 0x27408180fb1a99 0x244c1758e2f08ce)) (q (w 0x25c402e893912d2 0x78c01583a6813b 0x1e8417584f50626 0xac10886488057) (w 0xe2c1758e2f0f42 0x25a4489809d0712 0xae4b8893900ba 0x141c43b86cb0151))) (q (q (w 0x138c4b88dbb0f3e 0x3c0048aa5022e 0x34f401c409d80ba 0x16bc16886b1000e) (w 0x3c021899701ce 0xaa003c0090286 0x24e4003886f0132 0xcdc4788929013a)) (q (w 0x2902003c05d001e 0x3fc004402b8cde 0xea474f4007800e 0x1ce400982a513ee) (w 0x241c0820d03e6 0x2572007c00f000e 0x242c05080139d22 0x3c4b8820d1996)))) (q (q (q (w 0x2400384070c26 0x3cb2003c01500ba 0x1a7c28640098532 0x66423a890a801f) (w 0x1dac39a80c30cee 0x170436c8505001e 0xa2c0628398801f 0x25c401cc739073a)) (q (w 0x26d406683988087 0x25c41758dd912ca 0x1764b88da30086 0x58c0b2811b12b5) (w 0x30bc04183288133 0x20e37f82ab019a 0x29c5c384fd0865 0x3cc46c783e4813b))) (q (q (w 0x93c48a805f013a 0x27640b180e902ca 0x2640888947008e 0x2764b886ff1916) (w 0x354042807b0709 0x12d403284248143 0x24a4003894707de 0x1dac35780ba814f)) (q (w 0x39d442640a98db2 0x4e441581b702d6 0x264062c03f0112 0x21bc2bf8929096a) (w 0x33600389470b0e 0x25944c980a71d6d 0x29e49c8007128e 0x98c73a828f1055))))) (q (q (q (q (w 0x4fc74f8037109a 0x3140b1816512b6 0x365c4ae80a70526 0x15fc49484b51272) (w 0x1c4a3858710de 0x19c451d4037819a 0x29e346868b120e 0x9740178293040d)) (q (w 0xb5c061837d044a 0x3354494402f851e 0x24a401b8cd4818b 0x45c07c884c806f) (w 0x4444ae865102ca 0x1c5548946819b 0x34e04780cd1272 0x56c0db8da90061))) (q (q (w 0x21c0084031811e 0x15fc018895b0226 0xdc069884d0e12 0x1c4a3834100ba) (w 0xdc04780cd1272 0x33449c896300ba 0x1c4a38037011e 0xdf44be401180ba)) (q (w 0x139c087850b032a 0x26449c403182d6 0x1cd437a8710810f 0x23c206ac6d901a7) (w 0x37e4b280590a4a 0x1c24175809911b1 0x53406040e580ba 0x39463088f08183)))) (q (q (q (w 0x3c4392839c81cb 0x6ec0db84e701a2 0x1d403f895b122a 0x1b2c06a8d2b1056) (w 0x23645da895d0ba6 0x2134384832705d6 0x38c40a0808080eb 0x37c072807511e2)) (q (w 0x1d6008805d0afe 0x1dac0618b210159 0x1ce28580730d72 0x34a007c117001d) (w 0x1b64007879f0cee 0x3a7c02781ba801f 0x118c70e404f82b2 0x57c0a088f11532))) (q (q (w 0x13cc1da8445009e 0x2424007893909b2 0x16042c280df00ea 0x251c4b489130afe) (w 0x1740088929000e 0x3352007c92919aa 0x3c437804f8b0e 0x3e00389471252)) (q (w 0x2a6408183a314fd 0x1c5203ac5850b02 0x2ed403a80818cae 0x1c4a3841712d2) (w 0x1c4a380870682 0xd042bf874880eb 0x2574088893911b2 0x38c447882eb176a))))))) (q (q (q (q (q (q (w 0x6400389470e12 0x1d4042807b12b6 0x24e41a0894680eb 0x1c4a38587019a) (w 0x36cc415407b90de 0x21bc03d808b010f 0x1c4a3800f00ea 0x2452007c01100ba)) (q (w 0x3454042895b1ba6 0xfc0ad40118132 0x1d644183a080bb 0x26404487270b7d) (w 0x25a442680751272 0x16142c08929096a 0x33540208007128e 0x4cc09581271252))) (q (q (w 0x1d60038947001e 0x1b744dd857f1469 0x1d447882e119aa 0x1d6494800f024e) (w 0x1d443785870189 0x3c1138007128e 0x2be47c081c880eb 0x145c678407b8e72)) (q (w 0xdcc1728be6810b 0x1ec1ce839912ba 0x251c098886f136a 0x24a403a800f024e) (w 0x26600389711916 0x36c663868903d5 0x11c4ec809911e2 0x49c003894712e2)))) (q (q (q (w 0x2aac54c4099801e 0x26604c800f024e 0x36c663868900d1 0x21bc09888f10dba) (w 0x26d464589d90022 0x49c4a38971008e 0x2574088806280d3 0x1a40038947176a)) (q (w 0x26403a800f000e 0x18e13c87b2801f 0x313c03d812701bd 0x1c645896f163a) (w 0x1a4163886e80d3 0x6cc49484b50086 0x251c02389d9185e 0x26d45ff8d4b109a))) (q (q (w 0x1c645800f06b6 0xc240dc404392e2 0x2902034ca5d0e6a 0x3b3a03ac06f05b2) (w 0x161427983b509f6 0x72a03dc4d908c6 0xb6412582490416 0x25f4039409980de)) (q (w 0x1d2039c199052e 0x1b2c039879f0cee 0x174c03d8939022e 0x244c41582e512ba) (w 0xd6c1ca84b512d2 0xd9c42680df0db2 0x161c437800f0086 0xdc4948007128e))))) (q (q (q (q (w 0x3a7c06540738afe 0x3bc52e8057019e 0x1ca02bc395018e 0x20ac01b8929010a) (w 0x251c2c3886f00ae 0xd9c426857f000e 0xde007835b0086 0x6ec56186b30299)) (q (w 0x1b740a083391376 0x21bc02b803711e2 0x1c4a3857f0b0e 0x10c1b3884d06b6) (w 0x3b8c04c4037801e 0xde01b80c48087 0x2b442686a700d1 0xa2c1448367016a))) (q (q (w 0xe41ca8971051e 0x44458e403986b6 0x322c4ec8c2f0366 0x251c4b88047136a) (w 0x3bcc2f48c1e80d3 0x21bc01c836512d2 0x15fc00389470b0e 0x2572039c4bb001e)) (q (w 0x102c2fb40759926 0x35ec56186170c36 0x1ee36c86230ba6 0x1ec0dd812711bd) (w 0x12ec03a807312ca 0xdc4b4882b05b2 0x21bc01c82eb06ca 0x15fc00389470b0e)))) (q (q (q (w 0x36a46d24073801e 0x38c402c81410672 0x213402b807311e2 0x21bc01c806906ce) (w 0x1c4a3857f0b0e 0xe601b800f06b6 0x1c6458011006d 0x331c047809c8023)) (q (w 0x2764645873902ee 0x23144b88947008e 0x21340bb8cc711e2 0x4444ae8d4b0e72) (w 0x25c40238c8b13b2 0xdc007835b12d2 0x21a02bc007128e 0x1c4a3835b05ae))) (q (q (w 0x1a6007801110de 0x15c01b81110025 0xd0449c401380d2 0x1c4a381310026) (w 0x46008886f0072 0x23c47188b090631 0x15c1b3884d0022 0x112007c037001e)) (q (w 0x4e0b28011821a 0x2ac201bc31f1195 0x140c35a82e304b2 0xe7416580750d96) (w 0x129453c846908da 0x172c2e3818f113a 0x3c4a9807d12e2 0x157c6c783548073)))))) (q (q (q (q (q (w 0x254c39f80391986 0x1cfc1794039801e 0x24e40038c2c808b 0x11a453c40398072) (w 0x23da02bc5c70b96 0x24644dd4069864e 0x15845d28ed70d72 0x13244bd4073875a)) (q (w 0x1cc42498cc280eb 0x1ee39f89af0b92 0x9d203ac55f00e9 0x15e426856300ae) (w 0x358c39f8d5b10f1 0x37bc4b840858262 0x21e007895300fa 0x25745818a7900f5))) (q (q (w 0x20ac03782d91dba 0x254c04380f50072 0x14203dc929001e 0x1d41aa8a790a86) (w 0x21c03d8056810f 0x15e00789530e7e 0x21bc39f80850739 0x251c554884d01ba)) (q (w 0x23c402b8939000e 0x24e202bc00f12a6 0x15c007895305a6 0x1ec034805680f7) (w 0x3c4a8895280af 0xbcc6e1893880d3 0x23c403e873f12e2 0x1ee02b800f12a6)))) (q (q (q (w 0x1ce4a980731915 0xe643f3829504c1 0x1ec039873f073a 0xe40078953000e) (w 0x10ca003c84d00ae 0x11c453580d700b6 0x25ec1aa857b08f2 0x22c26580870e7e)) (q (w 0x254c003873700d2 0x1e02b8417001e 0x1cfc4d78cdd0aad 0x13142b3897a8073) (w 0x15c003803914f2 0xc4a003c00f12a6 0x1a007c30f1ede 0x1442674007802a))) (q (q (w 0xe60928040802b 0x203202bc2eb0831 0x45c01c405b8eb2 0x1734641830e8073) (w 0x113c4b340698d2e 0x213c014884080e7 0xfbc70d898280f7 0x195c122868c80fb)) (q (w 0x7bc76784671c5e 0x41c3c081c50532 0xbac00f81d1029e 0x28e2042c4b5037a) (w 0x46428e88df0246 0xb4055810b0256 0xbac035801f0a72 0x21e25a8183037a))))) (q (q (q (q (w 0x31141348c5d09fd 0x1eac05387a30f8a 0x8621280210fb6 0x2522038c0710435) (w 0x1cfc6b3408b8a82 0x27600688e48133 0x209a053c00d1291 0xcb2055c63f0c86)) (q (w 0x23ca062cc1f1e5a 0xa1c4e940cb83aa 0x144421040cd9726 0x3461758e2e819f) (w 0x24fa045c08b1279 0x7844a140d3801a 0x11c014804a81ab 0x2472023c6e10116))) (q (q (w 0x34420404b801a 0x369c3498aba81af 0x3763488f3281b7 0x51c01f8a270031) (w 0xf1a00cc041027a 0x34003800b0646 0xc8c0054041800e 0x114c55740df800e)) (q (w 0x37c06588e9023a 0x1c00580290a1e 0x206fc0410002 0x208a072c041008a) (w 0x2a441c58ea10532 0x2114098898f01ee 0x39e0de892110ce 0x2a440fb838b0011)))) (q (q (q (w 0x20b4438892b131a 0x39c0f48aaf024e 0x8c0b2815f0112 0x2e4c51c8c1301ea) (w 0x4740828e4106b6 0x2c01480df01ca 0x2600380410002 0x1b64115805f0c35)) (q (w 0x2cc2e4405f8022 0x154c36986d90b3e 0x59401f84e70a0e 0xdc39f805f1606) (w 0xa4c02080010d96 0x1c00580090ba6 0xecc58c88248013 0x59447d80650112))) (q (q (w 0x2e4c55780f512ae 0x3904022835b1246 0x1cc19188eb05d6 0x143c00080090cce) (w 0x6ac18840018082 0x1dc00b4009861e 0x106003804b000e 0x20a00cc019002d)) (q (w 0x29a025c6c70e72 0x23c069804b0cd6 0x6406b80410222 0x49c1774019800e) (w 0x224147815b04ba 0x3b3c14c82a68083 0x20b40e18d3119b6 0x77401180f50082))))))))) (q (q (q (q (q (q (q (w 0xbac0de830f0622 0x24ac0f085f90002 0xe5422f89168097 0x53c46f8133018a) (w 0x417581bd003e 0xd7402fc35b03c2 0x24ac2fc804b06c6 0x2f6c3ee862c8097)) (q (w 0x1ea4734879303fa 0x1fe473387f50006 0x1d9400485851d9e 0x20b414c85d1054e) (w 0xc440ee82810082 0x12d40f082eb061e 0x40de801f029e 0x4cc0a98dec8007))) (q (q (w 0x9e446f805f0256 0x12d400f814f0006 0x24ac025807b022e 0xbac27781bd03c2) (w 0x400c80290a1e 0x41c15640038bf2 0x53c0e884b5010a 0x20d2025c001037a)) (q (w 0x2202fc7670f2a 0x110a032c2eb0266 0xc4418780231eaa 0x119c1c7407785d6) (w 0x2a4415880770b0e 0x17c3dd8065131a 0xbac18783110046 0x12a02fc00103a2)))) (q (q (q (w 0x2a42025c001003e 0x3d54098898f1f22 0x1de00082eb0b0e 0x1dc46f8127006d) (w 0x17c1af836505d6 0xc2fc84ef0032 0xe2fc8001053e 0x1de03b8aad11bd)) (q (w 0x994424408385d6 0x17c1b2835f0106 0x23c277800103a2 0xd8c1ae807680bf) (w 0xc4203bc1e105d6 0x99442780771d6e 0xa4001808f00be 0xe2fc82eb0032))) (q (q (w 0x2a1c05a86d906fd 0xb5c165828b0512 0x662fc8001072a 0x17203bc053106d) (w 0x1a843cf81b10062 0x2ec03380bf0152 0x89416486d9022e 0x56a018c6790516)) (q (w 0x2054044802f16ae 0xc442c85871c4a 0x4287805311c2 0x6406181170bf2) (w 0x3cc0ad40198006 0x2f45288011073e 0x224147885901f2 0x39dc2df8815037e))))) (q (q (q (q (w 0x42da88e1096a 0x6403b80530bf2 0x27a00cc50f0006 0x444047813704ca) (w 0x23ca00cc0030032 0x143c014801900a6 0x23404e40198006 0xe00380030032)) (q (w 0x1a009cd150025 0xaea001c0030016 0xadc53a845f1b8a 0x248a00cc2eb042e) (w 0xc4b389610096 0x1940b98664805f 0x7c22b403184fa 0x29417581bd11be))) (q (q (w 0x14e2c38f968097 0x6406880310096 0xa401783ef19ca 0x217a025c1d109de) (w 0x37201cc83d0072 0x263c28d87fb0716 0xe40fb85870262 0x7441d78925037a)) (q (w 0x13bc014802f0096 0x3a8a01cc2eb1c5e 0xa24056801f068a 0x237c1ca812b0516) (w 0x12e17581bd06b6 0x20b47958ecf1a61 0x3dc020874d1d5e 0xc407a81dd0046)))) (q (q (q (w 0x6f402583111472 0x14c00c827d05d6 0x3aa413c401987de 0x12e1ad8395051e) (w 0x1f240e18cdb1931 0x1043ab8ea9105a 0x77401181e901ee 0x3d40258a390062)) (q (w 0x9f41f78019019a 0xbc01c80d51256 0x6601484ef037a 0x3840118e2f0935) (w 0xfc6098a39068a 0x594144835b070e 0x3d408f839d0732 0xa417581bd1bce))) (q (q (w 0x24aa011c037024e 0x49c39f802300fa 0x640008097006e 0x259a000c0170052) (w 0x66014800300be 0x1b4348841113b5 0x146c3fd838907ea 0x4c44c780530716)) (q (w 0x20bc42485cf0b0e 0x8e0de81d1108a 0xbe0008045012d 0x8c4388d6d109d) (w 0x4c1328019005e 0x404781110052 0x310c0384001802e 0x76c064836d0c0e)))))) (q (q (q (q (q (w 0x3c943468c3b0d1e 0x10942308cdb1e5e 0x12d41d78a730042 0xfbc47681bd0bce) (w 0x2d2200bc00311d6 0xdc229812714fa 0x238400b8097023a 0x4277800311d6)) (q (w 0x330419d40178052 0x2b4c2bf86950cde 0x661f789831692 0x5a010c25301d5) (w 0xfc55140178646 0xc8471880190022 0x5c03980cb1256 0x5e01480010006))) (q (q (w 0x20dc0228d6d012d 0x4c132832310b2 0x4e0008017011e 0x4c000832311c9) (w 0x1c0068003004a 0xe00680068003 0x44b387e912bd 0x218c0148870801b)) (q (w 0x1fa41a340138006 0xc000800d00e6 0x274c00783c4801b 0xe2c77181cb1472) (w 0x6f44c781f70b0e 0xbac00180d50002 0x5e2a38948801f 0x40018211001e)))) (q (q (q (w 0xf2007c2eb09de 0x16c42018b6505e2 0x1b4c36c84a30cee 0x5fc4bf800d03ca) (w 0x362e080010222 0x8f421f851514dd 0x1d5c4e98caf0fb2 0x290c4c687f50eca)) (q (w 0x6f409780631de6 0xbac601800301aa 0x425a8539003e 0x3ac436c802a8033) (w 0x8ec11e80730ba6 0x28e40188a9112be 0x12d400c80651ee2 0x403d800d1256))) (q (q (w 0x4c001894909de 0x1fd40e5400d801e 0x660008f8906ba 0x290c33a823b1d61) (w 0x425a85391de6 0x2fdc1d980688047 0x17e41f786e705aa 0x9600380010dca)) (q (w 0x69c34d8461019d 0x8c0fe80250fbe 0x3dc3a687530ff2 0x160419780191726) (w 0x12d466a85390b0a 0x7040ef81e30d96 0x231404a817f12be 0x6f44a48c03001a))))) (q (q (q (q (w 0x3c17580d50002 0x151a006c0030196 0x36001800d0052 0x165c416857f0085) (w 0x15c03982a900ea 0x32c06a800103ee 0x114495873f0006 0x157c6c78014801f)) (q (w 0x4c4d88a0704f6 0x11c39f8045001e 0xc00680970116 0x444454891c801b) (w 0x2007c003127e 0x24fa007c00f1d22 0x400181111d22 0x237c2028060802b))) (q (q (w 0x2200cc2eb06b6 0x26175898d0092 0x2600484670571 0x1b2c450881f0032) (w 0x250c01a84ef0dca 0x5448e88630a9a 0x1c06b80030002 0x1243b884c08047)) (q (w 0x32bc1dc80a511be 0xb4011893f1ee2 0x247425a801f0a72 0x6f44a1800f002a) (w 0x401a82eb0006 0x40de806a801f 0x217c0888866803f 0x960888e468047)))) (q (q (q (w 0x9441e801916d1 0x3d400e8eef0786 0x49c09581e305ea 0x6f405288df08ae) (w 0x21c011803505d6 0x13bc007801f0002 0x7c00080350012 0x2ba004c4ef001e)) (q (w 0x4d412484bb1cce 0x300c16785390416 0x28a00cc00105d6 0x3a44004401d837a) (w 0x40438019003a 0xa7a004c4ef001e 0x400480ab0222 0xd340f3846e8013))) (q (q (w 0x3a441b3893f01ae 0x5448e873f0172 0x25c00380010a9a 0xe92007c0030012) (w 0x1e840988ee30136 0xd44c7838b03ee 0x124c36940158002 0x7e08b834c8033)) (q (w 0x7c581829b1079 0x11449089230552 0x163400d40258e7e 0x9439f8027002a) (w 0x4c40fb838b0a4a 0x3c01a81bd131e 0x2404b80011d22 0x172200ac00d0006))))))) (q (q (q (q (q (q (w 0x1cfc0228d8b0926 0x8c4d885a30132 0x22842b1805a8037 0x1b94433882f0d96) (w 0x62012c0070002 0x264503827b0abe 0x6c39f80251362 0x6f43a689048033)) (q (w 0x372c1f48081004b 0x3f448687570f92 0xd9c04a80f501ee 0x5400d80191bde) (w 0x3c60184ef037a 0x25c0008e9105d6 0x308c00680030012 0x335402a4009801a))) (q (q (w 0xc47280970b0e 0x340008e910012 0x1fc1298a46801f 0x88405b80f301de) (w 0x562e0801f0da6 0x195c01287a3117d 0x3e407b80fd14fa 0x6f441b845307d6)) (q (w 0x33542c285e70e12 0x13bc00688ed00aa 0xc00488e5012e 0x205466a857f002a) (w 0x23a402a86cb1142 0x1c04b80010dca 0x2400788590006 0x3e000800d1d22)))) (q (q (q (w 0x154c369805108b1 0x205439f875900ea 0x23a402a86cb1142 0x34004800f1d22) (w 0x2c00380010dca 0xc00b4009800e 0x45c525815e801b 0xb7c05a837e801f)) (q (w 0xa4401980210596 0x38c42ff815b0282 0x247425a81170dba 0xc04b8009001e) (w 0x1342338df6802b 0x3ac41248601056a 0x207c16c806f19e2 0x3c48e80db002a))) (q (q (w 0x250c00483270002 0xc04b8841001a 0x2401d80070016 0x1da4431400f8006) (w 0x38c40df80f50bfe 0x29a42df8315103e 0x444365891d096a 0x425e8bb5127e)) (q (w 0x1c240048003000e 0x34007836702fa 0x54768892c802b 0xc006800f06ce) (w 0x704450882c801b 0x3401480010dca 0x3e36585d7000e 0x50406c8f8702b5))))) (q (q (q (q (w 0x206c5b48db30046 0x45c000800d0012 0x5e027800c802b 0x1b7435980c10375) (w 0x50466a89bb0afe 0x544508017101a 0x1b2c2eb80090dca 0x5608880070002)) (q (w 0x5408b87c70011 0x1eda00ac003012e 0xc9c495815f0656 0x3a444904019822e) (w 0xa4004801900f2 0x257a00cc001001a 0x45b2882d0f0e 0x195c04882488037))) (q (q (w 0x2dac6858cf100de 0x2ac00483271046 0x324a00fc001001a 0x6c00f8bb51516) (w 0xc04b84b50002 0x1a542c2856e803f 0x3c1c78d85e3041e 0x40f2865106f2)) (q (w 0x7a010c4b5001a 0x45c00a80190f8e 0x5600680290012 0x5400480a11079) (w 0x1c53480008033 0x25c00b8018803f 0x183c15140178006 0x1cd43b580e3018e)))) (q (q (q (w 0x1acc35c82fd00b2 0x3644dd857f1892 0x5c4178cd50282 0x1b2c00f880b0dba) (w 0x25c00080190012 0x211200bc0150006 0x1ec00c80170042 0xb4c0018097002a)) (q (w 0x28449540158012 0x5e00680290012 0x161c0b480930311 0x1db43bd87610b6e) (w 0x90422286dd06fe 0x1bd434786f7059e 0x29f407e80f70cae 0x304c0c284671a56))) (q (q (w 0xfac07c80b1003a 0x240de801706ce 0x25c00a80290002 0x9200bc00d0006) (w 0x195c74682cf1d06 0x6625a801d030a 0x34014800f0035 0x335404b400f802e)) (q (w 0x4200dc0170006 0x36402c815b0462 0x15fc2c380130282 0x3c7188aed0036) (w 0x25c00680290002 0x62007c0090006 0x3e460980fd01ee 0x5c007836707d6)))))) (q (w 0xa40008003012e 0x22000c015001a 0x1c005800105a6 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h46 h52 h56 h58 h59 h63 h64 h76 h80 h92 h95 h96 h108 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,Z1796,Z2613⟩,⟨⟨Z180,Z3991,Z180,Z180⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R u56 Z2863 56)⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,(R u121 Z1280 121),Z2162,(R u121 Z3137 121)⟩,⟨Z677,(R u96 Z1542 96),Z2383,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2675⟩,⟨⟨Z291,Z4008,Z291,Z291⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨⟨Z504,Z4106,Z504,Z504⟩,(R Z1337 u92 92),Z2209,Z3209⟩,⟨Z730,Z1659,Z2417,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3951,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z348 u69 69),Z4032,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1159 85),Z2044,(R u121 Z2975 121)⟩,⟨⟨(R u76 Z544 76),Z4126,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1392 u92 92) u95 95),(R u101 Z2304 101),(R u96 Z3303 96)⟩,⟨Z786,Z1729,Z2463,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u92 92),(R u37 Z1911 37),Z2778⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,(R u96 Z1219 96),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4148,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1510,Z2367,Z3380⟩,⟨Z896,Z1761,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3872,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1800,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z184 76),Z3995,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1082 21),(R u37 Z1970 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨(R u76 Z486 76),Z4089,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1294,(R Z2167 u108 108),Z3158⟩,⟨(R (R Z695 u46 46) u142 142),Z1565,Z2391,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3913,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,Z1847,Z2682⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u56 Z2017 56),(R u121 Z2936 121)⟩,⟨⟨Z524,Z4111,Z524,Z524⟩,Z1355,Z2216,(R u127 Z3245 127)⟩,⟨Z743,(R u37 (R u1 Z1678 1) 37),(R u127 Z2424 127),Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z370,Z4038,Z370,Z370⟩,(R Z1180 u95 95),Z2052,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z548 76),Z4131,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1452 21),(R u101 Z2316 101),Z3318⟩,⟨(R (R Z802 u12 12) u32 32),Z1737,(R (R Z2486 u80 80) u108 108),Z3641⟩⟩,⟨⟨⟨Z151,Z3974,Z151,Z151⟩,(R u21 Z1057 21),(R u101 Z1932 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u121 Z2102 121),(R Z3099 u108 108)⟩,⟨⟨(R Z644 u5 5),Z4156,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1520,Z2371,Z3417⟩,⟨Z901,Z1770,Z2577,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,Z1813,Z2630⟩,⟨⟨Z190,Z3999,Z190,Z190⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z495,Z4094,Z495,Z495⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2181,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z715,(R (R Z1578 u32 32) u63 63),(R Z2408 u63 63),Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,Z982,(R Z1865 u108 108),Z2689⟩,⟨⟨Z331,Z4022,Z331,Z331⟩,(R u21 Z1140 21),(R u56 Z2025 56),(R u121 Z2940 121)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2220 u108 108),(R u127 (R Z3261 u95 95) 127)⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),(R u127 Z2428 127),Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3961,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u101 Z1895 101),(R u56 Z2764 56)⟩,⟨⟨Z385,Z4042,Z385,Z385⟩,(R u56 Z1192 56),(R Z2061 u120 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,(R Z1470 u157 157),Z2325,Z3323⟩,⟨(R u21 (R u1 Z847 1) 21),Z1752,Z2511,Z3647⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3979,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u56 Z2812 56)⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),Z2126,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,(R u96 Z1529 96),Z2375,Z3425⟩,⟨Z908,Z1774,Z2590,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,Z1819,Z2643⟩,⟨⟨Z286,Z4003,Z286,Z286⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z499 76),Z4100,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3205⟩,⟨(R Z723 u80 80),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),Z2413,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R Z1870 u108 108),(R Z2698 u120 120)⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,(R u21 Z1144 21),(R u56 Z2030 56),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z539 76),Z4121,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1388 u92 92) u95 95),(R u37 Z2287 37),(R u127 (R u96 Z3294 96) 127)⟩,⟨(R (R Z774 u80 80) u95 95),Z1725,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R u56 Z1201 56),(R u57 Z2067 57),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u76 Z593 76),Z4142,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1496 u95 95),Z2361,Z3328⟩,⟨(R u85 (R u65 Z873 65) 85),Z1756,Z2547,Z3663⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3984,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1068 85),(R u101 Z1940 101),(R u127 Z2850 127)⟩,⟨⟨Z466,Z4081,Z466,Z466⟩,(R u121 Z1268 121),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R Z669 u69 69),(R u96 Z1538 96),Z2379,Z3446⟩,⟨Z924,Z1785,Z2594,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,Z930,Z1797,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z181 76),Z3992,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R u56 Z2875 56)⟩,⟨⟨Z479,Z4086,Z479,Z479⟩,Z1282,(R Z2164 u108 108),(R u121 Z3138 121)⟩,⟨Z683,Z1544,Z2386,Z3473⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨Z293,Z4012,Z293,Z293⟩,(R u85 Z1111 85),Z2009,(R u121 Z2933 121)⟩,⟨⟨Z505,Z4107,Z505,Z505⟩,(R Z1338 u92 92),Z2211,Z3210⟩,⟨Z731,(R u37 (R u1 Z1666 1) 37),(R u127 Z2418 127),Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),Z2046,(R u121 Z2976 121)⟩,⟨⟨(R u76 Z545 76),Z4127,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1393 u95 95),(R u101 Z2307 101),(R u96 Z3306 96)⟩,⟨Z792,Z1732,Z2475,Z3632⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,(R Z1041 u92 92),(R u37 Z1912 37),Z2796⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1222 96),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4149,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1517,Z2368,Z3384⟩,⟨Z897,Z1762,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,Z941,Z1801,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u76 Z185 76),Z3996,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z488 76),Z4090,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1296,Z2168,Z3167⟩,⟨Z703,Z1570,Z2395,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1848,Z2683⟩,⟨⟨Z305,Z4018,Z305,Z305⟩,(R u21 Z1130 21),(R u56 Z2019 56),(R u121 Z2937 121)⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,Z1358,(R Z2217 u108 108),(R u127 Z3258 127)⟩,⟨Z744,(R u101 (R u65 Z1692 65) 101),(R u127 Z2425 127),Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3956,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z376 u136 136),Z4039,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1182,Z2055,(R u121 Z2980 121)⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,(R u21 Z1456 21),(R u101 Z2317 101),Z3319⟩,⟨Z830,Z1749,(R (R Z2487 u80 80) u108 108),Z3642⟩⟩,⟨⟨⟨Z153,Z3975,Z153,Z153⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R Z3100 u92 92)⟩,⟨⟨Z645,Z4157,Z645,Z645⟩,(R Z1521 u32 32),Z2372,Z3418⟩,⟨Z903,Z1771,Z2583,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1814,Z2639⟩,⟨⟨(R Z270 u5 5),Z4000,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z496 76),Z4097,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2183,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R Z718 u80 80),(R u96 Z1647 96),Z2409,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,Z983,(R Z1866 u108 108),Z2693⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,(R u21 Z1141 21),Z2026,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2221 u108 108),(R u127 (R Z3262 u95 95) 127)⟩,⟨(R (R Z771 u80 80) u95 95),Z1712,Z2430,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1022,(R u101 Z1896 101),(R u56 Z2765 56)⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,Z1194,(R Z2062 u120 120),(R u121 Z3027 121)⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,(R u85 Z1481 85),Z2356,Z3325⟩,⟨(R u21 (R u1 Z849 1) 21),Z1753,(R u121 Z2516 121),Z3649⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3981,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u56 Z2813 56)⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R u57 Z1251 57),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z3104 u92 92) u108 108)⟩,⟨Z657,(R u96 Z1530 96),Z2376,Z3427⟩,⟨Z921,Z1775,Z2591,Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z957,Z1822,Z2644⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z500 76),Z4103,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1333,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3206⟩,⟨Z724,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u127 Z2414 127),Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,(R u37 Z1873 37),(R Z2699 u120 120)⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,(R Z1154 u151 151),(R u56 Z2031 56),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z541 76),Z4122,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1389 u92 92) u95 95),(R u37 Z2290 37),(R u127 Z3296 127)⟩,⟨(R (R Z775 u80 80) u95 95),Z1726,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3609⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1031,Z1905,Z2770⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1213 96),(R u57 Z2070 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4143,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1500,Z2362,Z3351⟩,⟨(R u85 (R u65 Z875 65) 85),Z1757,Z2548,Z3665⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3985,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R u127 Z2852 127)⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,(R u121 Z1271 121),Z2150,(R u57 Z3124 57)⟩,⟨(R Z670 u69 69),(R u96 Z1539 96),Z2380,Z3449⟩,⟨Z925,Z1787,Z2606,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,Z1798,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z182 76),Z3993,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R Z480 u12 12),Z4087,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1288,(R Z2165 u108 108),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z685,Z1546,Z2387,Z3475⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2677⟩,⟨⟨(R Z294 u69 69),Z4013,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1112 85),Z2011,(R u121 Z2934 121)⟩,⟨⟨Z510,Z4108,Z510,Z510⟩,(R Z1340 u92 92),Z2213,(R u127 Z3239 127)⟩,⟨Z734,(R u37 (R u1 Z1672 1) 37),(R u127 Z2420 127),Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3953,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1012 u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z352 u69 69),Z4036,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),Z2048,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z546 76),Z4128,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1447,(R u101 Z2310 101),(R u96 Z3309 96)⟩,⟨(R (R Z798 u12 12) u32 32),Z1734,(R (R Z2483 u80 80) u108 108),Z3635⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R u21 Z1044 21),(R u37 Z1915 37),Z2797⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1225 96),(R u121 Z2096 121),Z3052⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4151,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1518,Z2369,Z3412⟩,⟨Z898,Z1763,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,Z942,Z1808,Z2626⟩,⟨⟨Z186,Z3997,Z186,Z186⟩,(R u21 Z1084 21),(R u37 Z1973 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z489 76),Z4092,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1305,(R Z2169 u108 108),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z704,(R (R Z1576 u32 32) u63 63),Z2400,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,Z1851,Z2687⟩,⟨⟨Z317,Z4020,Z317,Z317⟩,(R u21 Z1131 21),Z2022,(R u121 Z2938 121)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2218 u108 108),(R u127 (R Z3259 u95 95) 127)⟩,⟨(R Z745 u143 143),(R u101 (R u65 Z1698 65) 101),Z2426,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1016,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z377 u136 136),Z4040,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1188,(R Z2058 u120 120),(R u121 Z2981 121)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R u21 Z1461 21),(R u101 Z2320 101),Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),Z1750,Z2488,Z3644⟩⟩,⟨⟨⟨Z157,Z3976,Z157,Z157⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,(R Z1524 u32 32),Z2373,Z3420⟩,⟨Z904,Z1772,Z2588,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,Z1817,Z2641⟩,⟨⟨Z284,Z4001,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z497 76),Z4098,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2185,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z719 u80 80),(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),(R u127 Z2411 127),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,(R Z1868 u108 108),(R Z2695 u120 120)⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R u21 Z1142 21),(R u56 Z2028 56),(R u121 Z2942 121)⟩,⟨⟨(R Z533 u12 12),Z4118,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R Z1367 u59 59) u155 155),Z2222,(R u127 (R Z3263 u95 95) 127)⟩,⟨(R Z772 u80 80),Z1723,Z2435,Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,(R u101 Z1898 101),(R u56 Z2766 56)⟩,⟨⟨(R Z400 u80 80),Z4044,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u56 Z1195 56),(R Z2063 u120 120),(R u121 Z3028 121)⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,(R u85 Z1490 85),Z2358,Z3326⟩,⟨(R u85 (R u65 Z862 65) 85),Z1754,Z2537,Z3651⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3982,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1065 85),(R u101 Z1938 101),(R Z2832 u63 63)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,Z1256,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3105⟩,⟨(R Z666 u69 69),Z1536,Z2377,Z3428⟩,⟨Z922,Z1782,Z2592,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,Z1825,Z2645⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z501 76),Z4104,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1335 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3207⟩,⟨Z727,(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),Z2415,Z3517⟩⟩,⟨⟨⟨Z87,Z3949,Z87,Z87⟩,Z992,(R u37 Z1875 37),Z2700⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,(R u85 Z1156 85),Z2033,(R u121 Z2973 121)⟩,⟨⟨(R u76 Z542 76),Z4124,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1390 u92 92) u95 95),(R u37 Z2291 37),(R u127 (R u96 Z3297 96) 127)⟩,⟨(R Z776 u95 95),Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1036 u92 92),(R u37 Z1906 37),Z2771⟩,⟨⟨(R Z404 u80 80),Z4051,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1214,(R u57 Z2074 57),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4145,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1506,Z2365,Z3352⟩,⟨Z883,Z1758,Z2551,Z3668⟩⟩,⟨⟨⟨Z177,Z3986,Z177,Z177⟩,(R u85 Z1073 85),Z1957,(R Z2855 u120 120)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u121 Z1274 121),Z2152,(R Z3129 u63 63)⟩,⟨Z671,(R u96 Z1540 96),Z2381,Z3469⟩,⟨Z927,Z1788,Z2607,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3871,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,Z1799,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z183,Z3994,Z183,Z183⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R Z481 u12 12),Z4088,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1293,(R Z2166 u108 108),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z688,Z1551,Z2389,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3912,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2681⟩,⟨⟨(R Z296 u69 69),Z4014,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2016,(R u121 Z2935 121)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,Z1341,Z2214,(R u127 Z3242 127)⟩,⟨Z742,(R u37 (R u1 Z1677 1) 37),Z2421,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3954,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R u85 Z1171 85),Z2050,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z547 76),Z4130,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3317⟩,⟨(R (R Z800 u12 12) u32 32),Z1735,(R (R Z2484 u80 80) u108 108),Z3639⟩⟩,⟨⟨⟨Z148,Z3973,Z148,Z148⟩,(R u21 Z1050 21),(R (R Z1931 u46 46) u166 166),Z2798⟩,⟨⟨(R Z429 u137 137),Z4056,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1231 u120 120),(R u121 Z2100 121),Z3083⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1519,Z2370,Z3415⟩,⟨Z899,Z1765,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,Z1811,Z2627⟩,⟨⟨(R u76 Z187 76),Z3998,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z492,Z4093,Z492,Z492⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z706,(R (R Z1577 u32 32) u63 63),(R Z2406 u63 63),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,Z1854,Z2688⟩,⟨⟨(R Z326 u5 5),Z4021,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1133 21),(R u56 Z2023 56),(R u121 Z2939 121)⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2219 u108 108),(R u127 (R Z3260 u95 95) 127)⟩,⟨Z763,(R u101 (R u65 Z1703 65) 101),(R u127 Z2427 127),Z3599⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1018,(R u101 Z1894 101),Z2753⟩,⟨⟨Z382,Z4041,Z382,Z382⟩,(R u56 Z1189 56),(R Z2060 u120 120),(R u121 Z2982 121)⟩,⟨⟨Z555,Z4135,Z555,Z555⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),Z1751,(R u57 Z2490 57),Z3645⟩⟩,⟨⟨⟨Z160,Z3978,Z160,Z160⟩,(R u85 Z1061 85),(R u101 Z1935 101),Z2806⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2117,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z648,Z4159,Z648,Z648⟩,(R u96 Z1527 96),Z2374,Z3424⟩,⟨Z906,Z1773,Z2589,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1818,Z2642⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z498 76),Z4099,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1322,Z2188,Z3204⟩,⟨(R Z720 u80 80),(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2412,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3945,(R u65 Z69 65),(R u65 Z69 65)⟩,Z988,(R Z1869 u108 108),(R Z2696 u120 120)⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,(R u21 Z1143 21),Z2029,(R u121 Z2943 121)⟩,⟨⟨(R Z534 u12 12),Z4119,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1381,Z2276,(R u127 Z3293 127)⟩,⟨(R (R Z773 u80 80) u95 95),Z1724,Z2444,Z3604⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,(R u101 Z1901 101),(R u56 Z2767 56)⟩,⟨⟨(R Z401 u80 80),Z4045,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u56 Z1198 56),Z2064,(R u121 Z3029 121)⟩,⟨⟨Z564,Z4141,Z564,Z564⟩,(R u85 Z1493 85),Z2359,Z3327⟩,⟨(R u85 (R u65 Z868 65) 85),Z1755,Z2541,Z3661⟩⟩,⟨⟨⟨Z174,Z3983,Z174,Z174⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R u127 Z2849 127)⟩,⟨⟨Z465,Z4080,Z465,Z465⟩,(R u121 Z1265 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R Z668 u69 69),(R u96 Z1537 96),Z2378,Z3430⟩,⟨Z923,Z1784,Z2593,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,Z962,Z1831,Z2646⟩,⟨⟨Z290,Z4007,Z290,Z290⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R u121 Z2931 121)⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,(R Z1336 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3208⟩,⟨Z728,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u127 Z2416 127),Z3519⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z995,(R u37 Z1876 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,(R u85 Z1158 85),Z2042,(R u121 Z2974 121)⟩,⟨⟨(R u76 Z543 76),Z4125,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1391 u92 92),(R (R Z2299 u46 46) u173 173),(R u127 (R u96 Z3300 96) 127)⟩,⟨Z781,Z1728,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u92 92),(R u37 Z1908 37),Z2773⟩,⟨⟨(R Z405 u80 80),Z4052,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1216 96),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4146,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1507,Z2366,Z3372⟩,⟨Z894,Z1760,Z2560,Z3670⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3990,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u56 Z2862 56)⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,(R u121 Z1277 121),Z2161,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z672,(R u96 Z1541 96),Z2382,Z3470⟩,⟨Z928,Z1791,Z2610,Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
