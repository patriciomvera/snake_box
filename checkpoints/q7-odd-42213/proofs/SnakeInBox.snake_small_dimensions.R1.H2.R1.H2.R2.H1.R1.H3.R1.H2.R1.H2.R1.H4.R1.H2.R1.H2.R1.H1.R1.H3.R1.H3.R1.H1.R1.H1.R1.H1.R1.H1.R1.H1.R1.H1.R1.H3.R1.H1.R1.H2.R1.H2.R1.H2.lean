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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 495422350444249102) (lf 9224371956933029675162) (lf 3227973)) (node (lf 7379454313395251101828) (lf 2105521) (lf 59380406452260) (lf 11274616862)) (node (lf 10256632915856606773254) (lf 43985364615176) (lf 7315529777) (lf 15435874358)) (node (lf 6641602578041397330052) (lf 53331750363153) (lf 9445872513900345131228) (lf 16644923512))) (node (node (lf 4630585349) (lf 3557187603) (lf 139103053652125) (lf 3318163)) (node (lf 2951695233922430500872) (lf 46734143692805) (lf 9076870068535266394310) (lf 12080930868)) (node (lf 1286173) (lf 1679555) (lf 2007251) (lf 15436636262)) (node (lf 92370185240710) (lf 6107603027) (lf 3162371) (lf 92370185240710))) (node (node (lf 2617319431) (lf 1098981675319574676) (lf 12913148743045081579550) (lf 10939924496)) (node (lf 7748434236364146507923) (lf 7822338331541218279556) (lf 1049465172316979368) (lf 11274731560)) (node (lf 53328528793629) (lf 14832771277) (lf 16980549845) (lf 138551887888456)) (node (lf 1044931881915957412) (lf 121510330671253) (lf 3326229) (lf 1044931881915957412))) (node (node (lf 40134925950983) (lf 33538661785629) (lf 123709958095056) (lf 10940022812)) (node (lf 12147990677) (lf 113812943986823) (lf 8389501005) (lf 116560312827956)) (node (lf 55528357437477) (lf 14027448519) (lf 140754200477928) (lf 125359358771296)) (node (lf 3020201997) (lf 1108007568553951430) (lf 3309863) (lf 3020201997)))) (node (node (node (lf 1204357) (lf 3288719377) (lf 139103053766869) (lf 3211591)) (node (lf 112709673787525) (lf 581699) (lf 9003056068993060733092) (lf 1597470)) (node (lf 117657878806662) (lf 1044949476249747652) (lf 7382630448) (lf 16912449590)) (node (lf 30239724216359) (lf 123709085573321) (lf 9335178535360133824700) (lf 30239724216359))) (node (node (lf 9463472261) (lf 12148170899) (lf 9298167940976811278492) (lf 3309923)) (node (lf 936828446616682632) (lf 97926090784102505085681668) (lf 136904835916005) (lf 1597603)) (node (lf 144131132739452940) (lf 1794255) (lf 2056419) (lf 16643981379)) (node (lf 22542605918217) (lf 14698586323) (lf 3252619) (lf 22542605918217))) (node (node (lf 4764917767) (lf 3691397158) (lf 15101321431) (lf 9664225296)) (node (lf 46732801122323) (lf 47834058006599) (lf 893035) (lf 116559507521576)) (node (lf 1297089471455674396) (lf 15906480325) (lf 16443416757) (lf 126458065109076)) (node (lf 385069) (lf 1098999269653364884) (lf 3178785) (lf 385069))) (node (node (lf 9740205138888510980100) (lf 11658617006051033448476) (lf 1859683) (lf 10469531676)) (node (lf 14295670933) (lf 127008023109831) (lf 139104127590605) (lf 126455917625396)) (node (lf 55528894341157) (lf 14966972615) (lf 8389615675) (lf 136354475212896)) (node (lf 11879686309) (lf 1108007568553853078) (lf 3244331) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 3288670225) (lf 139103322218709) (lf 3162443)) (node (lf 112710479093893) (lf 1630403) (lf 61029808365607) (lf 15033171998)) (node (lf 10067542152) (lf 1044949476249731208) (lf 1007667) (lf 14228676692)) (node (lf 56628540153895) (lf 114912724066449) (lf 17249050849) (lf 56628540153895))) (node (node (lf 10000375941) (lf 33538661720085) (lf 53332690034775) (lf 3309935)) (node (lf 1204243) (lf 125907840344261) (lf 136904835915945) (lf 15033720928)) (node (lf 990878240020267148) (lf 1053962173398220994) (lf 1859763) (lf 116561655005256)) (node (lf 216195324652584968) (lf 14698569875) (lf 3326211) (lf 216195324652584968))) (node (node (lf 13355786375) (lf 30239925518358) (lf 1843297) (lf 117657408552976)) (node (lf 46732801122309) (lf 47833655336967) (lf 1941739) (lf 126455112319016)) (node (lf 417827) (lf 15906480269) (lf 2023655) (lf 138552693194836)) (node (lf 1417379) (lf 52232641470535) (lf 3178789) (lf 1417379))) (node (node (lf 110512261111943) (lf 16980091061) (lf 8634112179769926238370) (lf 117658213859356)) (node (lf 7822230220957683957892) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 138550545711156)) (node (lf 88255274414894044026257412) (lf 16040714383) (lf 2056411) (lf 15772450916)) (node (lf 11611185293) (lf 6376087579) (lf 3309875) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 11879653521) (lf 139103322218653) (lf 3342667)) (node (lf 25840603750407) (lf 46734412161093) (lf 60480052543526) (lf 1925150)) (node (lf 119857237680274) (lf 745551) (lf 67076786634802) (lf 15033983072)) (node (lf 88858040197222780681601030) (lf 941365585509941392) (lf 2105569) (lf 88858040197222780681601030))) (node (node (lf 13221798021) (lf 32988905898004) (lf 53332689936415) (lf 3219847)) (node (lf 10403094675) (lf 125907571875973) (lf 128108474212521) (lf 1925283)) (node (lf 52229017165847) (lf 7315497029) (lf 16712114405) (lf 126457259802696)) (node (lf 97318121824421) (lf 5704925204) (lf 3178773) (lf 97318121824421))) (node (node (lf 13355901063) (lf 1548349) (lf 53332622835744) (lf 15771762704)) (node (lf 12147925139) (lf 98531217785703672605851654) (lf 1941613) (lf 12080037940)) (node (lf 1466531) (lf 6375989319) (lf 1153058410315284712) (lf 14362173526)) (node (lf 3288703013) (lf 47834259308566) (lf 3309861) (lf 3288703013))) (node (node (lf 13490004101) (lf 139100905971885) (lf 59930162274341) (lf 15771861020)) (node (lf 30238650327047) (lf 44535120437257) (lf 13503516619794991923246) (lf 14227767350)) (node (lf 125906229469349) (lf 6510223439) (lf 68727664902204) (lf 15772467302)) (node (lf 3288719399) (lf 14832853147) (lf 3309885) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 123709890978005) (lf 3293509)) (node (lf 1155085) (lf 17181409456) (lf 9003074085041039229124) (lf 12080021534)) (node (lf 10256777031044682629126) (lf 110514274869385) (lf 7382859856) (lf 876598)) (node (lf 8412490009117514285188) (lf 5436416017) (lf 9445872513900345131196) (lf 16912449643))) (node (node (lf 2483200005) (lf 3959873587) (lf 9298167940976811344076) (lf 3342687)) (node (lf 2951695242168969052172) (lf 55530236715013) (lf 9076870068535266394278) (lf 442403)) (node (lf 33537051025429) (lf 1794253) (lf 2007219) (lf 1925187)) (node (lf 126455045701766) (lf 5704933395) (lf 3187075) (lf 126455045701766))) (node (node (lf 4764803079) (lf 1098977826827436180) (lf 123710025195735) (lf 92368640737296)) (node (lf 1220629) (lf 8412634141899923931268) (lf 1117020816129196200) (lf 11274838056)) (node (lf 53328528793617) (lf 15906513101) (lf 16980549813) (lf 117661971955796)) (node (lf 1044928033423917192) (lf 134705007206549) (lf 3211543) (lf 1044928033423917192))) (node (node (lf 40134925950981) (lf 68723570810925) (lf 140752589668572) (lf 92369446043676)) (node (lf 14295474325) (lf 127008023060679) (lf 8389500973) (lf 117659824472116)) (node (lf 29139809902597) (lf 14966989007) (lf 140754200461544) (lf 126458870415456)) (node (lf 7315234853) (lf 999917328870719638) (lf 3326247) (lf 7315234853)))) (node (node (node (lf 1335429) (lf 26941055115281) (lf 121510733455517) (lf 3227975)) (node (lf 95118293082253) (lf 680003) (lf 9003074083391570215076) (lf 13422362654)) (node (lf 10067542152) (lf 936859236700815496) (lf 7248412720) (lf 13422362691)) (node (lf 25841275035655) (lf 114912858284177) (lf 9445872510601273245884) (lf 25841275035655))) (node (node (lf 10000343173) (lf 1482805) (lf 9298154428528259072156) (lf 3342691)) (node (lf 936845489248256140) (lf 97926681079912863791333380) (lf 128108608659657) (lf 13423108168)) (node (lf 270233571774644236) (lf 1925327) (lf 2056403) (lf 16644595832)) (node (lf 26940786663433) (lf 14295916691) (lf 3260675) (lf 26940786663433))) (node (node (lf 4765048839) (lf 3691397142) (lf 15101321423) (lf 13087408144)) (node (lf 29139004465157) (lf 56630151028807) (lf 909419) (lf 117659019165736)) (node (lf 1297089471455674384) (lf 13758931085) (lf 2040055) (lf 14227955796)) (node (lf 483373) (lf 1098995421161226388) (lf 3211553) (lf 483373))) (node (node (lf 9731907719) (lf 11658900734477227884572) (lf 6913040483) (lf 13087506460)) (node (lf 117108525670533) (lf 127008023044231) (lf 139104127590573) (lf 12080472116)) (node (lf 55528894275589) (lf 16040714439) (lf 13946297033705294348346) (lf 138553498501216)) (node (lf 11879686285) (lf 9076798001593970114710) (lf 3309867) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 123709890928797) (lf 3195211)) (node (lf 918828891648401540) (lf 1728707) (lf 56631493189671) (lf 15301640222)) (node (lf 1228936) (lf 647245) (lf 811091) (lf 14362001475)) (node (lf 56627600613383) (lf 123709085556881) (lf 2105597) (lf 56627600613383))) (node (node (lf 13221601413) (lf 32988906012708) (lf 53332690034719) (lf 3342703)) (node (lf 1543675923) (lf 112713432342661) (lf 128108608430249) (lf 15302156388)) (node (lf 990895282651873428) (lf 1679437) (lf 1728691) (lf 117661166649416)) (node (lf 22542538801160) (lf 1744981) (lf 3350935) (lf 22542538801160))) (node (node (lf 11208351879) (lf 4094124083) (lf 53332689952801) (lf 123154966773776)) (node (lf 10182836931262867980292) (lf 56629748359175) (lf 1958123) (lf 11275165736)) (node (lf 811043) (lf 1695823) (lf 2023639) (lf 123159664394326)) (node (lf 1925293) (lf 52232641372183) (lf 3195173) (lf 1925293))) (node (node (lf 9731907717) (lf 12684992669) (lf 1876069) (lf 123155772080156)) (node (lf 1237015) (lf 1646665) (lf 1957999) (lf 548918)) (node (lf 99517413531813) (lf 1712209) (lf 2072701) (lf 136354743648356)) (node (lf 15906218149) (lf 14967087323) (lf 3178813) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 1466419) (lf 139103053717709) (lf 3342673)) (node (lf 13825597574) (lf 55530505183301) (lf 56631426072614) (lf 16643981342)) (node (lf 14631010459) (lf 876635) (lf 2023669) (lf 15301640259)) (node (lf 88859811084653856798556166) (lf 1008921229322190992) (lf 17249050873) (lf 88859811084653856798556166))) (node (node (lf 7231862348606289805445) (lf 134702859460757) (lf 52232909938719) (lf 3342715)) (node (lf 14161191059) (lf 125908377247941) (lf 136904835670185) (lf 16644333688)) (node (lf 52228882915351) (lf 5167947789) (lf 16712114389) (lf 13422649416)) (node (lf 128104984289447) (lf 46734747664404) (lf 3227925) (lf 128104984289447))) (node (node (lf 13356032135) (lf 33539064504349) (lf 6510215200) (lf 136349106503696)) (node (lf 14295408787) (lf 98531217821735768159698950) (lf 8389501029) (lf 12080144436)) (node (lf 1859747) (lf 7449731143) (lf 1153058410315284712) (lf 15772336214)) (node (lf 4094042157) (lf 118211661586583) (lf 3326245) (lf 4094042157))) (node (node (lf 11342585993) (lf 139100905971869) (lf 59380406698052) (lf 136349911810076)) (node (lf 47830836371463) (lf 43985364631620) (lf 16040911055) (lf 14362001462)) (node (lf 125905424130181) (lf 53331750395977) (lf 8389607484) (lf 136354877866086)) (node (lf 7449485359) (lf 14967070875) (lf 3326269) (lf 7449485359))))) (node (node (node (node (lf 9518817198302440767492) (lf 26941189333009) (lf 139103322218715) (lf 3342661)) (node (lf 86321394720901) (lf 1597507) (lf 9003074085041039229092) (lf 442398)) (node (lf 14429642899) (lf 128107132035271) (lf 7382859824) (lf 1925174)) (node (lf 8412526040113556504708) (lf 6510223377) (lf 9445872513900345000124) (lf 16913358972))) (node (node (lf 4630683653) (lf 3691405331) (lf 8265136760400524181660) (lf 3162467)) (node (lf 114910844559497) (lf 55531042086981) (lf 9076843046387410583718) (lf 1335350)) (node (lf 33537319477269) (lf 1925325) (lf 2023635) (lf 1597547)) (node (lf 1384489) (lf 5839151123) (lf 3195139) (lf 1384489))) (node (node (lf 4764852231) (lf 1098981675319459988) (lf 15101321435) (lf 98965710602256)) (node (lf 29139004465171) (lf 8412670172895966150788) (lf 1117020815994978472) (lf 13087604776)) (node (lf 53328528777233) (lf 14027432077) (lf 16443547861) (lf 123159530176596)) (node (lf 1044931881915957384) (lf 1098999269653364932) (lf 3277079) (lf 1044931881915957384))) (node (node (lf 40134926016521) (lf 68723570810909) (lf 140752589668560) (lf 98966515908636)) (node (lf 12147925125) (lf 118210990497927) (lf 68726792429645) (lf 123157382692916)) (node (lf 55528894308389) (lf 16040730831) (lf 2056315) (lf 15033262176)) (node (lf 4094009357) (lf 1108007568553951382) (lf 3162411) (lf 4094009357)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 139103053766813) (lf 3260743)) (node (lf 112710479126669) (lf 811075) (lf 9003074085041038983332) (lf 14227767326)) (node (lf 10067542152) (lf 1044945627757707400) (lf 1007715) (lf 13423370312)) (node (lf 56628003282983) (lf 123709085573265) (lf 2105567) (lf 56628003282983))) (node (node (lf 11074084997) (lf 33538661834773) (lf 9298167940976408625308) (lf 3211631)) (node (lf 936845489248256136) (lf 97926681115943859833552900) (lf 128108608659625) (lf 14228414548)) (node (lf 121506572181645) (lf 1794243) (lf 2056371) (lf 16912449603)) (node (lf 26940786647049) (lf 14698602707) (lf 3293443) (lf 26940786647049))) (node (node (lf 10134560903) (lf 30239925518358) (lf 14967070935) (lf 109960827043856)) (node (lf 46731190509573) (lf 43435608825863) (lf 876643) (lf 123156577386536)) (node (lf 303139) (lf 15906611405) (lf 16712130791) (lf 15772319828)) (node (lf 483375) (lf 1098999269653250196) (lf 3293473) (lf 483375))) (node (node (lf 11342520455) (lf 12685058221) (lf 106993846205060452603936802) (lf 109961632350236)) (node (lf 117110136348821) (lf 7896134315035445444742) (lf 139104127393965) (lf 15772057652)) (node (lf 88253503491431971867082756) (lf 13893165199) (lf 2072827) (lf 126459138850916)) (node (lf 15906250925) (lf 6376087635) (lf 3326251) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 139103322218701) (lf 3244363)) (node (lf 918828892453707908) (lf 1859779) (lf 61029808136231) (lf 15435874334)) (node (lf 1212552) (lf 745549) (lf 811059) (lf 14362894422)) (node (lf 56628540203047) (lf 123709085524113) (lf 17249018081) (lf 56628540203047))) (node (node (lf 11074183301) (lf 32988906012692) (lf 53332690001999) (lf 3252619)) (node (lf 3422724115) (lf 125908377215173) (lf 136904835899593) (lf 15436374118)) (node (lf 990895282651824268) (lf 5436448837) (lf 9224480056518695862450) (lf 123158724870216)) (node (lf 26391030841352) (lf 46734814781461) (lf 3178761) (lf 26391030841352))) (node (node (lf 13355835527) (lf 8254890043) (lf 6510329936) (lf 125353990062096)) (node (lf 10182981046450943836164) (lf 56630687948871) (lf 1925347) (lf 15771959336)) (node (lf 1351843) (lf 6376005711) (lf 16577781975) (lf 125358687682646)) (node (lf 15704883362) (lf 51682885648454) (lf 3227941) (lf 15704883362))) (node (node (lf 110510650499205) (lf 16980091053) (lf 59930162520133) (lf 125354795368476)) (node (lf 30238650327059) (lf 44535120453701) (lf 7449927759) (lf 1597494)) (node (lf 125905692598437) (lf 53331750412361) (lf 68727732019261) (lf 138553766936676)) (node (lf 15906349229) (lf 14832853203) (lf 3195197) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 121510330736797) (lf 3211615)) (node (lf 1187857) (lf 42336097181701) (lf 60480052314150) (lf 16912449566)) (node (lf 119857237680274) (lf 12175328519692063703106) (lf 2056437) (lf 15302418532)) (node (lf 88859811120685952352403462) (lf 1728595) (lf 17249050849) (lf 88859811120685952352403462))) (node (node (lf 1105927) (lf 846776247694688404) (lf 52232641437727) (lf 85771570872336)) (node (lf 10403111059) (lf 117111747289221) (lf 1117020816129425608) (lf 16912769148)) (node (lf 52228882882575) (lf 486432745389064204) (lf 16712114357) (lf 15772221512)) (node (lf 97318121808009) (lf 5704810516) (lf 3277077) (lf 97318121808009))) (node (node (lf 1122313) (lf 68723570860085) (lf 123710025212113) (lf 138548129792016)) (node (lf 117110136283283) (lf 118211393167559) (lf 7315693645) (lf 13087703092)) (node (lf 1351717) (lf 7449862223) (lf 140754200477940) (lf 136353804124246)) (node (lf 7315267629) (lf 122609976533143) (lf 3211559) (lf 7315267629))) (node (node (lf 13490069641) (lf 1548465) (lf 59380406698020) (lf 138548935098396)) (node (lf 47832447049751) (lf 40136872591368) (lf 131407344877774) (lf 15033172022)) (node (lf 125906229502117) (lf 6510223437) (lf 68727664902204) (lf 138553901154406)) (node (lf 3154436111) (lf 14698569883) (lf 3350935) (lf 3154436111))))) (node (node (node (node (lf 1106053) (lf 3288719401) (lf 123709890977949) (lf 3162439)) (node (lf 95117487743109) (lf 565315) (lf 8707908163813707907236) (lf 548894)) (node (lf 14429642887) (lf 128106595147913) (lf 60480387940400) (lf 16643981366)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 9445872513899808129212) (lf 138555109113976))) (node (node (lf 4630814725) (lf 92484965266054652776169490) (lf 9298167940976811344028) (lf 3195235)) (node (lf 792713258540826760) (lf 55531042021381) (lf 9076870067985174806694) (lf 1335363)) (node (lf 33537319477261) (lf 1695939) (lf 2023603) (lf 1925315)) (node (lf 26940786663461) (lf 14430150867) (lf 3227907) (lf 26940786663461))) (node (node (lf 2617434119) (lf 30239992635415) (lf 123710025162959) (lf 9664118800)) (node (lf 46731190509587) (lf 1630279) (lf 1925227) (lf 109962437656616)) (node (lf 1297054836638056464) (lf 14832738501) (lf 16443547829) (lf 125358553464916)) (node (lf 1044931881915941000) (lf 990909030104334484) (lf 3293463) (lf 1044931881915941000))) (node (node (lf 9740061023700435124228) (lf 68723570745373) (lf 140752589652176) (lf 10469425180)) (node (lf 14295408773) (lf 127007083520135) (lf 68726792429613) (lf 125356405981236)) (node (lf 55528088969221) (lf 14027448463) (lf 8389615707) (lf 15772418144)) (node (lf 7315365933) (lf 1108003719927611542) (lf 3195179) (lf 7315365933)))) (node (node (node (lf 1204359) (lf 3288702993) (lf 123709890928845) (lf 3342663)) (node (lf 95118293049477) (lf 1614019) (lf 1892455) (lf 14362001438)) (node (lf 1228948) (lf 1044949476249747592) (lf 1007699) (lf 14227767363)) (node (lf 30239321546759) (lf 123709085556937) (lf 1153058960071049438) (lf 30239321546759))) (node (node (lf 13221568645) (lf 29140480991253) (lf 1826911) (lf 3285391)) (node (lf 936845489248239752) (lf 117111747322053) (lf 136904835915977) (lf 14362632278)) (node (lf 846763051944411276) (lf 1925339) (lf 1859795) (lf 16913031292)) (node (lf 26391030841380) (lf 14430134419) (lf 3318163) (lf 26391030841380))) (node (node (lf 11208302727) (lf 3691298838) (lf 14967038159) (lf 116557896908816)) (node (lf 46732801187861) (lf 56630687899719) (lf 1007723) (lf 125355600674856)) (node (lf 319523) (lf 14832738445) (lf 16712130775) (lf 136353669906516)) (node (lf 10994736881380318609442) (lf 1761367) (lf 3326241) (lf 10994736881380318609442))) (node (node (lf 13490004103) (lf 12685058205) (lf 15504023779) (lf 116558702215196)) (node (lf 117110136283269) (lf 8486430125394151096454) (lf 1067481769849749676) (lf 136351522422836)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 16980599003) (lf 15301697636)) (node (lf 12684992677) (lf 8255168603) (lf 3277107) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 11879686289) (lf 123709890863261) (lf 3293515)) (node (lf 17043571204103) (lf 1613893) (lf 60480052543558) (lf 876574)) (node (lf 120407060603027) (lf 876621) (lf 679987) (lf 15033172035)) (node (lf 56628540137479) (lf 1008921229322191048) (lf 2105593) (lf 56628540137479))) (node (node (lf 13221666949) (lf 29140413874196) (lf 53332690001951) (lf 3187075)) (node (lf 10134659219) (lf 117111478853765) (lf 136904835899561) (lf 1335403)) (node (lf 52229017165851) (lf 7315529805) (lf 16980582645) (lf 125357748158536)) (node (lf 26391030824968) (lf 5704925252) (lf 3211529) (lf 26391030824968))) (node (node (lf 11208417415) (lf 549472143847866394) (lf 6510329888) (lf 126453501706256)) (node (lf 10537312403) (lf 56630687883271) (lf 2056427) (lf 138549740404776)) (node (lf 1368227) (lf 7449747535) (lf 2039929) (lf 126458199326806)) (node (lf 1417261) (lf 51682885648406) (lf 3260709) (lf 1417261))) (node (node (lf 11342520453) (lf 16980091037) (lf 55531981545509) (lf 126454307012636)) (node (lf 47832446984211) (lf 40136939708425) (lf 7449927727) (lf 13422362678)) (node (lf 99517145063557) (lf 5436465225) (lf 8389607532) (lf 15435915366)) (node (lf 15906218125) (lf 16846135515) (lf 3244349) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 139103053717661) (lf 3277151)) (node (lf 26940249612297) (lf 55531042054213) (lf 131407277777095) (lf 11275624488)) (node (lf 14631002258) (lf 1695949) (lf 2007267) (lf 15435874371)) (node (lf 127004935774343) (lf 5839167571) (lf 17249018081) (lf 127004935774343))) (node (node (lf 1543577607) (lf 1098981675319574692) (lf 12913153249393756454942) (lf 9663922192)) (node (lf 12013723795) (lf 125908377182341) (lf 1117020816129425576) (lf 98967321215016)) (node (lf 144132232251097102) (lf 14027432133) (lf 16980549861) (lf 136352864600136)) (node (lf 792726454291169416) (lf 121510330785941) (lf 3293461) (lf 792726454291169416))) (node (node (lf 40133315338247) (lf 68723570860061) (lf 141302345474257) (lf 10469228572)) (node (lf 10537312389) (lf 127007486189767) (lf 7315693613) (lf 109963242962996)) (node (lf 29140078370853) (lf 6375989263) (lf 136905708437736) (lf 138552827412566)) (node (lf 4094009381) (lf 135804116066455) (lf 3227943) (lf 4094009381))) (node (node (lf 13490266249) (lf 2105533) (lf 55531914428452) (lf 1335326)) (node (lf 47832446984199) (lf 43985364631560) (lf 7449976881) (lf 15301640246)) (node (lf 125906229436549) (lf 6510223433) (lf 8389492796) (lf 16643981419)) (node (lf 7449468967) (lf 16846119067) (lf 3178821) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf522b5c4cf0ad5 0x10d41ea4789859e 0x148c122478b85aa 0xe7c1eb423d847a) (w 0x15dc28783b68f1b 0x136c14f84808f1f 0x1e4e2cc84668f23 0x161e2c5851d0b0d)) (q (w 0xf822c5c26f0481 0x9323cac553089e 0x12323cbc49b0a2a 0x163a243c4870a3e) (w 0x4c2246c5250a56 0x145c1eb4799823e 0xf3429083c68f37 0x160429583c8878f))) (q (q (w 0x87412543cd8a82 0x16023cfc0fd0f3b 0xee23d0c5410ada 0x154c1f247a3873e) (w 0x1e9e07e83d88f4b 0x14941f447a9873e 0x111c16e83e387c6 0x1eae28d824087d3)) (q (w 0x1eb607782b70795 0x1ebe2cd859f0ed5 0x1ec62b685930b09 0x15823d9c0e90791) (w 0x184a2b0c5630a36 0x150c3d845638c72 0x166423147b584e2 0x165c2c987868f6f)))) (q (q (q (w 0x1eee25d85608f73 0x11fa3dec7070dee 0x1ef436047bf8a26 0x1f0625c84828f7b) (w 0xf9a3e1c2e30949 0xabc1e247c585c6 0x1f262b685828f8f 0xf8a3d9c5490f65)) (q (w 0x170c08047cb85ca 0x1994074866e8f9b 0x1f462e181028f9f 0xf1a3e9c21303a9) (w 0x87411b47d5855e 0x1b2407486be8faf 0x1cc407486de8fb3 0x14f429b86f08fb7))) (q (q (w 0x16be2d785c68fbb 0x171e29b85410e9d 0xc742f586210c2d 0x153c2ae47df839e) (w 0x1cfc29e86de8fc3 0x1f9617280188fc7 0x17b60e785b30bd9 0x42a3f3c3a70791)) (q (w 0x5cc0ea47e981ae 0x9ec2a185848fd7 0x38407186e084f7 0xcfc18747cf8f9e) (w 0x7a40ea47ed861a 0x1aec39580188fdf 0x1cae29085848d77 0x1f923f8c2e507cd))))) (q (q (q (q (w 0x14cc1f347e58522 0x5540ab81c28fe7 0x1fde26c85868feb 0x73a3fcc5170775) (w 0x152c2ae45eb8bd6 0xec408b84008ff7 0x1ffe07081148ffb 0x1a2633f86890031)) (q (w 0x20063478107020a 0x14d2401c2770505 0x10743ea480587ee 0x202603e810c900f) (w 0x44a405c05d0229 0x14ec2af480d80fa 0x204615f83ca901f 0x442409c4db0e8d))) (q (q (w 0x37c08a48158186 0x206615a8488902f 0x163a40dc5170469 0x18d42d3481d8ada) (w 0x208600285e9103f 0x120c24481f309e1 0x1440f86149047 0x874119481f863a)) (q (w 0x209e31a8614904b 0x120a414c50d08f9 0x964120482b89d2 0x20be10e8248905b) (w 0x16c2418c16508fd 0x8a406045b18b66 0xedc289847a8b67 0x20d60b281ae9067)))) (q (q (q (w 0x1bfa41bc0cf0771 0xe7c1ea483989b6 0x20f61bf845a9077 0xeda41fc38508b1) (w 0x169c0024841853e 0x145c1dc45a78b52 0x136c39b45a9846e 0x1b7c14f86e69087)) (q (w 0x1bfc14f86f6908b 0x212619c8576908f 0x73a425c37f05fd 0xdfc17d48219042) (w 0x17a62f481ce909b 0x15da427c5150491 0x11ea428c3b90a1e 0x185418e48538a1a))) (q (q (w 0x2156287857a8c2b 0xa7c17d4857876e 0x216e0f7824090b3 0x21761bf83850c99) (w 0x16862d185a10009 0x14e43ee81650ee9 0x217e10e824c8b47 0x21861ec85170499)) (q (w 0xf62431c2bf0911 0x22c05548658a2e 0x8d4288857a8117 0x2b404683968157) (w 0x1cc0544867814e 0x21ae20f83c890d3 0x44a436c39f106d 0x136c2bf486f81e6)))))) (q (q (q (q (q (w 0x994067823490e3 0x21d606183b890e7 0x15da43bc14108ad 0xe9c1f2487989b6) (w 0x21f62a6880e90f7 0x21fe27182630af1 0x1872440c05d0215 0x1106220831d0ac6)) (q (w 0x4522b1c08510d1 0x9b40ea486980fe 0x22161d383ca9107 0x221e11b851508f9) (w 0x752444c513092d 0x15b4138858309d6 0x223610b81d49117 0x7a411f488f8506))) (q (q (w 0x22460f685830a5a 0x1f82449c53b0ab9 0x110c1f048958b3e 0x1efc1dd4897875a) (w 0x7a411e4899853e 0x1e14441489b8506 0x9cc0ea489d84e2 0x22860ae823c913f)) (q (w 0x157a451c5130935 0x13c08948a5895e 0x4540168242914f 0x167c2b048a981ca) (w 0x22b61c784669157 0x101c23148af882a 0x22ce03c88169163 0x43a45ac4db0af1)))) (q (q (q (w 0x157a45bc1130056 0x1534254855f8a72 0x22ee1c183009173 0xf6245ec1ed0505) (w 0xa5c18548a39146 0xac016823c917f 0x229e02b88a69183 0x682461c7a30eb5)) (q (w 0x14425248c580ae 0xa0c3f78244918f 0x232607483ca848b 0x8fa465c4a70985) (w 0x90a466c51f0a62 0x129a298c51f0a62 0xe9c46448cf8aaa 0xd0c23348d18a92))) (q (q (w 0x16c62d8800491a7 0x193a46ac0650601 0xb3c1ec48d78422 0x151c0bf824291b3) (w 0x2376235849891b7 0x1e9242dc85b0485 0x1c08448df8892 0x96445048e18012)) (q (w 0x238e235849a9143 0x90c1e582b50305 0x239e108865c91cb 0x1fea474c2110c99) (w 0x10441e448eb8b3e 0x23be13a81d491db 0xf2a478c3730a15 0x23d608a88f3805e))))) (q (q (q (q (w 0x163a47bc53b0ff5 0x209c30048f9893e 0x23ee1558827863a 0x122a47ec4db09c2) (w 0x160a47fc5810a52 0x904122852d09a2 0xa7c3ba424584e2 0x14c04d452d8e82)) (q (w 0x23160ab88c480a7 0x13f2178c29105e1 0xa4417744fd89a6 0x11c614a847085df) (w 0xb12176c29105d9 0xa3c16042c5851e 0xb0e14782c28583 0x68a0d0c1570341))) (q (q (w 0x134427741a382ae 0x13c626884f089df 0x6020c1c1550305 0x5540c2418182aa) (w 0x168e29b85a2830b 0x162a3f7c1550fdd 0x149c3d5458b81c2 0x6660a781988f57)) (q (w 0x66a0cec14f0339 0x544113419b829e 0xab614382ac844f 0xb6a155c2870555) (w 0xa2416c42db8512 0x5b60a6816c85b3 0x13e2154c2870551 0x133423644f98996)))) (q (q (q (w 0x5be0a6816e88db 0x20620a6c14d02e1 0x151443141718a8a 0x218e2a688a49033) (w 0x23fa452c5491191 0x9e444848c98a7e 0x224626488fc84f3 0x222a3f5c1550fd5)) (q (w 0x16b4002488b8a7e 0x16962d280048b5b 0x73a002c5ab0009 0x179c0e745ab8bca) (w 0x17962f78226839f 0xc72113c5f1044d 0x184c18e45e78c22 0x17c630b831c8bdf))) (q (q (w 0x11b218ec6190639 0x189c23646118c56 0x185e314846c8c27 0x15aa236c62508d9) (w 0x18dc303456b8c76 0x16ae31b85aa8c0f 0x11b22f3c6370bcd 0x18e42e9446d8c6e)) (q (w 0x17d631c85f48ba7 0x73a2d2c6390b49 0x18e42f741cf8c72 0x184e31c86128bdf) (w 0x17522ddc6350b75 0x18d42ef45d58c6a 0x180631a86008bbf 0x175a305c6350c15))))))) (q (q (q (q (q (q (w 0x18bc30645d78c5e 0x1631780048c1b 0x17322dfc6210b7d 0x188430145cd8c42) (w 0x16b631085ac8c07 0x176a2f8c6210be1 0x17f42f145db8bfa 0x17062fe85c08bc7)) (q (w 0x173a2fdc5fd0bf5 0x1c9c00c45cf8bfa 0xc9e19380188bfb 0x62149c2930031) (w 0x1c9400c428f851e 0xa1614280188c33 0x62148c2910031 0xc8400c4295852a))) (q (q (w 0xcb619680188643 0x62310c6c50031 0x1c3400c46258e3a 0x18a638880188c4f) (w 0x62315c72f0031 0x1bd400c462f8e2a 0x18de39080188c6b 0x6231cc7190031)) (q (w 0x192c00c463b8dba 0x6633580188c97 0xcc200bc0170661 0x34198466b8d52) (w 0x4e0098330801b 0x17f2198c6b90cd5 0x56c23845fd8d72 0x186635b861888e3)))) (q (q (q (w 0xa52142c6a70509 0x54c308429582b6 0x185e0a986168c23 0x184a236c15308d9) (w 0x1a7c310415382a6 0x188635986248c27 0x18a2312c6ab0c4d 0x1af431546278d5a)) (q (w 0x18ae357862e8c53 0x18da317c6a50c69 0x1ac431c46358d6a 0x18e6350863a8c6f) (w 0x6231dc6410c95 0x150c13c40198cc2 0x1906143889084f3 0x221a325c5931115))) (q (q (w 0x1364245466b82ca 0xf2c29786a98afe 0x59424046c58a8a 0x88410f88208903) (w 0x8e411a81630443 0x4c00b86ba8dbb 0x4a37ac781001a 0x1612386c4450896)) (q (w 0x14ac388c4ef03ea 0x15041e483c70692 0x6121e6c411079a 0x8d20c2c1c303d2) (w 0xb3c3744715843a 0x10ec2f847198dbe 0x1c442c0471d887a 0x1c861e283490e23))))) (q (q (q (q (w 0x8ca392c3830a15 0x22d4288872782ca 0x8fa3c0c2590e5f 0x9e40ea4887806a) (w 0x17fc15442798506 0x11f428685768553 0xe8c1d0881e9117 0x22461bf8300903f)) (q (w 0x144c11e815d08fd 0x23f61de83b70186 0x23fe1a681f309dd 0x752480c42f07d5) (w 0x224a0f6c58703da 0x64c41049038a9e 0x9c413c4193831a 0xde41be831c84f3))) (q (q (w 0x24160c888dc9043 0x1412483c43308ad 0x129a484c4c90996 0x894125490b85c6) (w 0x243e06183ba921b 0x92a488c19d035d 0x64424d49138a2e 0x245e170830a922b)) (q (w 0x1e5248cc34d0b09 0x106c3e3491b85ba 0x247e07983e4923b 0x116a490c18f0499) (w 0x132c281492386fa 0xed428c49258992 0x249e1ae8502876b 0x1cb4494c4db08f5)))) (q (q (q (w 0x24ae143828d0e36 0x132426785790f05 0x24be2f98268925b 0x222a498c2550b56) (w 0x179c497493389b6 0x15dc2678930926b 0xcc16149318afe 0x133c2bb40338696)) (q (w 0x24de2b4857a8697 0x15243d6493984be 0xa2c14383b68f5b 0x24f62c987c89277) (w 0x24fe2aa82e307c1 0xd2a4a0c4cd08f9 0x76c2bf434b8992 0x139415288329287))) (q (q (w 0xcd44298576928b 0x12424d494789ca 0x7ec0fc88dc8093 0x252e235847c9293) (w 0xee41de82a5103d 0x11c024494d9276 0x253e235847a8093 0x25462a182710f91)) (q (w 0x25024a9c2e30941 0x76c2bc49418992 0x214c2bc495589ce 0x255e1ba82fe90a7) (w 0x25524acc039051d 0x6ca414c4e71052 0x4c31049558046 0x250a4adc00d002e)))))) (q (q (q (q (q (w 0xe9c3e2494383ba 0x9c435e889c92bb 0x257e0618132913b 0x10a24acc15512b1) (w 0xa424b0c3cb068e 0xcdc3c74963802e 0x159c2bd4337866a 0x34009862a92cb)) (q (w 0x23924b3c75b002e 0x152411480dd10b6 0xe841db48e58f5a 0x24fe1d3893e92d3) (w 0xf241e583470585 0x25b61d783ea92d7 0x163a4b7c361072d 0x55411f497189ae))) (q (q (w 0x134c4b8497382b2 0x23f412c885692e3 0x25de26d883292eb 0x25e6330826f12e5) (w 0x258e16e82e512c5 0xa424bdc82108b5 0xe9c3d6497d81ba 0x26062b3857692ff)) (q (w 0xc324c1c2e307c5 0x12924c2c7ed058a 0x135423849878342 0xc3c017830888e3) (w 0x262e16283089313 0x9024c6c0dd0795 0x13f440e4887910e 0xacc1c8830a931f)))) (q (q (q (w 0xebc149407580ea 0xa6c272847a9323 0x265649d870e9327 0x1c2a4cbc1970499) (w 0x2666144828705f6 0xf824cdc43908b1 0xdac177499d889a 0x2f408f499f893e)) (q (w 0x268e1bf84549343 0x109e2168323084d 0x252216c38908c9 0x7ac018834f025a) (w 0xbc204ac0a9015a 0x39408a412d86d2 0x226a1a7c07903d7 0x226e2cc81d504da))) (q (q (w 0x1674122c5430489 0x269e21783d4934b 0x44c078800f0101 0x23aa4d4c8b7021e) (w 0x14417749ab8a72 0x231e02788c6935b 0x1fea47bc59f11ed 0x26be29d87fb8b2e)) (q (w 0x11624d8c59b0ab9 0x1cc08a49b386fe 0x26c629b89b0936b 0x142a4dbc5370ff5) (w 0x10bc22a49b9870a 0x26f603782929377 0xbba4dfc4b50abd 0x125a4e0c3e506d2))))) (q (q (q (q (w 0x44a4e1c4f50596 0x3f43c649c5820e 0x272606c810e938f 0x4524e5c1070221) (w 0xaaa4e6c10f009a 0x60a4e7c5a10bfe 0xe1422d485b90b6 0x10dc22a49d1828a)) (q (w 0x27562a4824093a7 0x184a4ebc3a707cd 0x1ec206ec0ef01ba 0x156a4ecc277083e) (w 0x24a24edc54d0952 0xe9c1e249dd88d6 0x278615a83c493bf 0xee24f1c29f0779))) (q (q (w 0x54412443ed87da 0x167c231414f829e 0xf1401b83c882a3 0x904114895893cb) (w 0x2e41424959847a 0xa1c144884c93cf 0x279e07389e693d3 0x20dc4f5c70f0792)) (q (w 0x27b614582770cd2 0x1ec241fc143107d 0x1cb41fc83fd13da 0xa140bf84ee93db) (w 0x90411e822903e6 0x364072828493df 0x1b6c138858913de 0xfe41ff832313da)))) (q (q (q (w 0xa2c1dd43ff8e5a 0x13bc2c349ed850e 0x4d4142808f0b26 0x33c334811704ee) (w 0x1c3c36d89ed0186 0xffc2a0853f0a86 0x23e1fc83230e5a 0x15141ffc5731255)) (q (w 0x27aa495c93b0e1e 0xfe4047892b1276 0x10dc43b408f87fa 0x24ae05e810e87fb) (w 0x27ae146828708f5 0xa243d349ed89b6 0x1f432447a78516 0x13ec16f84a093df))) (q (q (w 0x5e411e42df8aa2 0x111c1c4846093e3 0x254e2aa895288c3 0xa244f9c05d05f9) (w 0x112423249f5850e 0x5c006828493ef 0x1a1e3d3868693f3 0x9bc08e47a78e26)) (q (w 0x5fc23f871a823b 0xa1408e823d02ba 0x24ac4f3828d050e 0x27d4385411d93ce) (w 0xa2407983d893f7 0xe0418049fd8516 0x1c2c08c84130e2e 0x17403980790c92)))))))) (q (q (q (q (q (q (q (w 0xa1c4958285022a 0x466047899513ce 0x20c2324c55507cd 0x602418c28d050e) (w 0x9dc2c3492b83e6 0x2806079810e93ff 0x202c17e4a0387b2 0x279c502c2870512)) (q (w 0x282603f8110940f 0xa1441880bd0d86 0x1c2c15a82b70e36 0xf1c08e86db140e) (w 0x1e408a411d93ce 0x45405e89fb050a 0x15543e24831821e 0xa3414489148f8b))) (q (q (w 0x27ee22487b693cf 0x474387890f1061 0x46404782870516 0x46615a83ca811f) (w 0x160a08ec9891315 0x13ac29f856d04ea 0x20c62a088ec89d7 0xa3414585650a31)) (q (w 0x26261c6846491db 0xda61f2836907cd 0x262e145828907b1 0x14de2cd85370fc1) (w 0x166e1e483470795 0x4524b0c9610791 0xba43ca4a0780ee 0x15662cb85589417)))) (q (q (q (w 0xa2c20983b70e1d 0x103c1e34a0d850e 0xf8402c83e4941f 0x284e2ba847a9423) (w 0xf8c1b183ad0025 0x153c18787ed07ce 0x44a027c04f00ae 0x13f42c74a1580da)) (q (w 0x1b1250cc54b142f 0x8cc11a815d0186 0x4662a281188d8b 0xe9c48ec5411239) (w 0x2876288824a9437 0xe9c2a080e310d5 0x287e037811290d7 0x1caa510c2650469))) (q (q (w 0xb9c186472b8a56 0x28962ce84629447 0xa2c14489a708c5 0x289e4698586934f) (w 0x1c4a514c21d0a31 0x262e07981071316 0x44a515c21d1441 0x1e9a4fac9f51316)) (q (w 0x1c2c0378113020e 0x23e379808f13ea 0xf1a4fac3bb0e1d 0x28be0748a2d856a) (w 0x36411483af0181 0x4c4fc4a31820a 0x1c7c4f386c293f3 0x279e39189f88e3f))))) (q (q (q (q (w 0x1c7e25584b90e3d 0xa2c1dd898b1029 0x245a40ac06f050e 0x103c15a89e70712) (w 0x20543878a2f0806 0x7dc278498b80de 0x13c4298848a89e3 0x1c7c18844f18a8e)) (q (w 0x1bca519c38913f3 0x10142004a358e3e 0xec24484f10a52 0x110c14280e502fe) (w 0x151c0478a31075a 0x1bcc4c58a3313ce 0x154429a403b946a 0x15bc14282290762))) (q (q (w 0x11bc244882302fe 0x28d4186803b05e2 0x28cc2a3872313ce 0x27e201dc6f31316) (w 0xee379803b071e 0x28c438989fd0219 0xec15c828501b2 0x46201dc98b011e)) (q (w 0x3644ca84f18756 0x262c01d8079050a 0x1cb42ce83cc8077 0xec074871b13da) (w 0x39440a82848a53 0x14a6294870f01b2 0x1a9c4f689a50e59 0xee294803b0e36)))) (q (q (q (w 0xee01d8a050e15 0xec06180e913e9 0x243a01dc2870516 0x14a638782870516) (w 0xf544f384430e25 0x119c217834506c6 0x1664145828908c6 0x2834294808f0262)) (q (w 0xa2c06783ba8263 0x4c43344289850e 0xec36d870f0512 0x4c62a089d88077) (w 0x16644d389fb0e25 0xdcc1c48998868b 0x20562cc84648a53 0x103c4f3844b0a52))) (q (q (w 0xee01d83450806 0xd0c1e2852b0b01 0xc2a1a2c541067e 0x14f42ae452980f2) (w 0x262e1d68a10921f 0x266601d89e90e2d 0x12924d2c3af0f89 0xb8c2a78987009e)) (q (w 0x10bc22c404f895e 0x27a448d870a934f 0x279c1d3803b0e2e 0x1bca4ecc41b0812) (w 0x276438986878d0e 0x1bc1b1830a93b3 0xa124f3c10707c6 0xa124fac107020a)))))) (q (q (q (q (q (w 0x27d41f380c105ca 0x27b439649f9811e 0x39c40849d993b2 0xe9c2a983e513ea) (w 0x1bcc21787a70a8a 0xe144f783109023 0xad4408845506e6 0x1c6c4f4870b0e3e)) (q (w 0x1bcc01d871713b2 0x204621b84568e3f 0x27e238fc71f1329 0xf1c1e482b70a46) (w 0xa124ecc3a70e3e 0x39c06d89f50fe2 0xe9c4cc870b13b2 0xffa3f8c93b0e1e))) (q (q (w 0x1fc428d83c5056a 0x24ec387871f074e 0x1e9c4cc870b0e5a 0x3cc12643ff8de6) (w 0x1fc626c89ea8f4f 0x1c3c49dc5410fcd 0x1c5433480c3106e 0xffc145825904ee)) (q (w 0x1bcc38f86870e26 0xeec4af86689333 0x16242a0870f0512 0x23c143828b1332) (w 0xffc10e88ed0e3e 0x1f9a047c7f10de6 0x150c4ca828981d2 0x1c7c38d808f0db6)))) (q (q (q (w 0x23e343871307fe 0x2654334c2b513bd 0xec38b89e90e16 0x1c4c04783ff0a7e) (w 0xf9201dc71f0d0e 0x24ac241408f875a 0xffe290852f0912 0x2802278c0db09e1)) (q (w 0x1fc08946878186 0x10442a083c48de7 0x10442c887a08e17 0x3a42a482428e2f) (w 0x1c7e25788aa8e37 0x90a3d0c0370229 0x36412147e78a8e 0x163a3f8c54702f2))) (q (q (w 0x5c31348ed8892 0x24ae3a68013001a 0x257e06c80e50c4d 0xf8c1f282eb1321) (w 0x37c31349918aaa 0xe7c1ec499581ae 0xdc1e082c49333 0x27662a884a0858b)) (q (w 0x16c24aec55512b9 0x4a4efc0c901a2 0x92a4f4c389071e 0x7d40ea479b8f36) (w 0x6fa0fac5850b02 0x8d24f5c0350056 0x151433442218442 0x154c1d6899c8cd3))))) (q (q (q (q (w 0xe040a18458933b 0x1f1e20787c693db 0x175407f892102dd 0x27be2f585e90b5a) (w 0x98c11981e30afd 0x93402583d893eb 0xa7c23f49f981fe 0x53e0a786a293f7)) (q (w 0xb02351c53d0fc1 0x165c2b049fd8692 0x25d614f8974940b 0x21a2506c44907c1) (w 0xeac4724a3381d2 0x28d621789a291cb 0x120a2acc54b0ab1 0x14e43fd4a378686))) (q (q (w 0x1fde12c87f69473 0x7de1a881f709dd 0x119a1a8ca010499 0x4144d24a3b86c6) (w 0x289e20a8a26934b 0x4d41e385450065 0x39c4b040338792 0x185e1468616947b)) (q (w 0x11b2308c28d0c21 0xa340a9446d851a 0xb161a382c482a7 0x257a275c59309d5) (w 0x1524144495f81d2 0x27862a289e08513 0x23921a2c3410689 0x154c4c748e5802a)))) (q (q (q (w 0x20a60ec8828931f 0x26123f8c2290fe1 0x1f5a4c2c30d006e 0x7dc09a4a3f82ca) (w 0x112c2c741f78b0e 0x290628e851b09f6 0x8da521c191105d 0xe7c4204a4582d6)) (q (w 0x273e0a789ce948f 0x9322c8c5911039 0x103413d4a498322 0xd242c3427b8ade) (w 0x292e12982488693 0x27fa4adc77112b5 0x144c1dc49ff8b26 0x3c00380f0949b))) (q (q (w 0x294630e843e949f 0x137423d4a538bde 0x25f252ac5130536 0x25f61e480ef81de) (w 0x295e2a983ad07d5 0x93252cc9cf076d 0xeda52dc0f7044a 0x7fc27c48499092)) (q (w 0x16842dc80d294bb 0xd5417f4a5f829e 0x53241dc2c91076 0x3944da4a6183b2) (w 0x272608289c894c7 0x3a42a4885b0e35 0x29960a2845a90b7 0x136c3924a678702))))))) (q (q (q (q (q (q (w 0x18fc0a2865e94d3 0x5040a1863c94d7 0x22343264a6b94d6 0x29b61bf83850e7a) (w 0x4c00680170c75 0x28ec2314a6f8cb2 0x3dc07f8a5e9477 0xef4150881e94e3)) (q (w 0x29ce0a784e10772 0x29d60fc81ff0a11 0x40a53bc1651265 0x29e61258249008e) (w 0x29ee026805107c5 0x29f62aa82e3112d 0x3253fc60f05b1 0x1b72540c393071a))) (q (q (w 0x53c0c946dd829e 0x16860a785a08327 0x1692002c14f0009 0x53c40f45a5829e) (w 0x16c60a785b0903f 0x16b22d3c14f0b4d 0x53c2f545ad829e 0x17b60a785ec8bd7)) (q (w 0x16aa2f4c14f0bd1 0x53c0e745ab829e 0x25360a7894c839f 0x1f7a498c14f1261) (w 0x53c11047df829e 0x277e0a789de8443 0x1aea0a7c14f13dd 0x66a4f7c0d701be)))) (q (q (q (w 0x1b2a541c5ad0bc2 0x6fa542c75502ca 0x277c18e4a8780f6 0x2a2e2d085b49513) (w 0x2a360b785ad0bb1 0x6662f485df0331 0x18da2efc37f0a11 0x1d9c00b800d0026)) (q (w 0x2a462d8831c951f 0x23ea549c89f0505 0xd1c1a44a9586fe 0xd260b28236868f) (w 0x43254bc15703a9 0x2a3254cc10714f6 0x2a3611982350046 0x1cc4468087014d))) (q (q (w 0xb444ef86109537 0x16943e64a9d859e 0x67c17584a48f9b 0x2cc52f4a9f8aaa) (w 0xee41ba881e9543 0x2a8e14c82a108b6 0x2a9621a84310c29 0x25c2553c0cf0155)) (q (w 0x2aae0068aa98aa6 0x31c556c2991521 0xe7c3d183b7019a 0xf1a557c2d10592) (w 0xc2a558c2b701ce 0x2ace15b83c70056 0xef23c8c1650f21 0x2ad620c8679019e))))) (q (q (q (q (w 0x2ade14f84d10b0e 0xa0455b8a770f09 0x2ad43c24ab784fa 0x29bc1cc846714d2) (w 0xa7c55b86d50432 0xcac192820305e6 0x230a534c281065e 0x134c25988c392a6)) (q (w 0x5942d44a6f89aa 0x4ba537ca6f0daa 0x17f403e80bd0126 0x22cc4e68115021e) (w 0x74c06180cf0cf2 0x1cf45378093864a 0xee205ec27d14d2 0x1d6c1cf827d0126))) (q (q (w 0x135426984ab12a6 0x160a05ec0bd0ee2 0x29a626884d70a7e 0x1a1e3d186870f19) (w 0x10bc343844912cd 0xc941cc8ab588ca 0xa0405e832f0656 0x874437824a817b)) (q (w 0x2ad40528ab78e0a 0xcbc1958325017a 0x15444b840bd8502 0x1ae45368455085e) (w 0xc941958a8f0502 0x12ac46146b9865e 0x1ae40498a6f0ee2 0x9f426a84d3017a)))) (q (q (q (w 0x135c2a08582817b 0x99433c46b989a2 0x30c07187151187 0x87412580f3021e) (w 0x1d3435c87850e0a 0x2f6140827d017a 0x6a408580c30fad 0x874125882f01e6)) (q (w 0x5940db46b980ba 0x256429988a494db 0x152407489cd0482 0x128c02d84a094df) (w 0x29ba55ac4d509a6 0x2ae605e86ed04fa 0x8f255dc0590225 0x6bc28b815d10ea))) (q (q (w 0x61c0dd86d50492 0x2af638286ed0406 0x42c55fc0c30f45 0xbac02880590eb6) (w 0x134c55a8abd094e 0x1e1255ac74d09aa 0x151c4ad854312ea 0x1cf41958325065e)) (q (w 0x1d6c4378998957b 0xb1c55e830705c6 0x14d405d85fc9333 0x135426b88870482) (w 0x129c0dd81a08177 0x6ee26a84d31332 0x8f4443cabf0eb5 0x68455e81b912a6)))))) (q (q (q (q (q (w 0x135426981bb0946 0x1bb455c874d04fa 0x2ae455a80bb017a 0x2ee05e86ed04fa) (w 0x6e630a860b05b1 0x146c2aa88870481 0x2f4376827d0176 0x92205dcab90e9a)) (q (w 0x134c17584a7030e 0x1d6a0ddc70509aa 0x10bc34c81bb138e 0x86c55c874d12e2) (w 0x2ec29382810e0a 0x7ae46081ea8377 0x8a40dd85fd04fa 0x2ee05e86ed0176))) (q (q (w 0x134426b85430b05 0x3a455f874c817b 0x4540de81828377 0x7ac0e981bb047a) (w 0x2fc2fe41bd84fa 0x273405fc10f0482 0x7ac0de85470376 0x6440da41bb84fa)) (q (w 0x1b438286d5037b 0x17f4083811300ba 0x7ac0dd89671392 0xcbc19583250406) (w 0x6ee05d877904fa 0x1c120f5ca430e09 0x2ada251c0f30f3a 0x1de40f586d500da)))) (q (q (q (w 0x221e0dd86ed0176 0x21041dc80930e79 0x1fc1774093873e 0x259c082811307ce) (w 0x14843a6895b0126 0x160c2a08a690a36 0xcbc195832509ae 0x230c11a409389a2)) (q (w 0x3cc08780c301ae 0x87404987850496 0x2ec13e82810e0a 0x221c2fe81bb0dda) (w 0x44c05b81148127 0x24c0f586d484fb 0x6ec37680bb0ef2 0x2ee079824a8127))) (q (q (w 0x1bb410e8093116e 0x17f2049c7050376 0x6ee13e8113020e 0x1f7a0f5c54f137d) (w 0x12d42b0488789c6 0x230e06d85fc896b 0x254e08a80e70375 0x216a4b8c105021d)) (q (w 0x39c08a49998f5a 0x22742c980bc937f 0x16c453f49c78f0a 0x122c01b82c094d3) (w 0x13441928547047a 0x227405e42c189aa 0xb1c42540bd8f0a 0x2ade0618714956b))))) (q (q (q (q (w 0xf5a55cc0df0215 0x3942fe4abd81ee 0x36c0874abf81b2 0x21f6257887c9583) (w 0x16742a184250b11 0xc9426b8785017a 0x1dc205ec4d1065e 0x36c0884ac3853e)) (q (w 0x2e41484ac5820a 0xe9c38540b9806e 0x15041d389e4958f 0x39c4614ac98822) (w 0x77c0f3847c9187 0x135c2a988ec9597 0x2a2c03448ed89a6 0xb5c07f88a29517))) (q (q (w 0x2b3606b85fc9147 0x8fa567c5d50bd1 0x1f7a568c51b0a4e 0x5944a54ad389ee) (w 0x6ea56bc4db15ab 0x272453185fd00d6 0x298e07184288377 0xbba56cc0e3021d)) (q (w 0x5742454adb80aa 0x17a40c785a695bb 0x15a412e857895bf 0x95e10f825695c3) (w 0x15da571c1cf0bb9 0x2b8c0cd4ae589c2 0x21261cf88488337 0x2afa571c2590479)))) (q (q (q (w 0x2b9e087811300da 0x41c55f8a070bf9 0x15ea574cae71392 0xa0c12c8aeb943a) (w 0x1c1434c80fd0126 0x2bb63b389c70b32 0x1bb4382879f0d31 0x16644764aed95da)) (q (w 0x1d9e3b38aed0eb6 0x1e6a476c51b094d 0x2bb621b879b81fa 0x2bbe38286990ece) (w 0x1cf2578c0ff0b4d 0x65c4514af39096 0x2bde073811095eb 0x2be653c80050b89))) (q (q (w 0x115a471c2c711c5 0x43c0708679028a 0x5163b381bb0cb2 0x1de42aa8ab5094d) (w 0x135426981870322 0x6ee577875b0ece 0x51657781450eb5 0x15e43b884e70bd5)) (q (w 0x271c00d88db0b5a 0x88c1128189031e 0x93c55f85fd0436 0x41c082824b143a) (w 0x1c8c263814501e6 0x1b543828aef0eb6 0x1fc456183008af3 0x1b432c85fd0702))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c02e807700f6 0x1d6c57485788fe3 0xb8c579457995de 0x6a42aa84a7058e) (w 0x290c11981870ef2 0x1354269821d105e 0x1c14577875b0ece 0x236e2bc86ed0daa)) (q (w 0x1ec53c89ed0cb1 0x16940df873d0b86 0x2cc0ae80231412 0x8cc0618187008e) (w 0x87438a882f0496 0x1d9c04987230e0a 0x236c2bc86ed15de 0x15e62bc86ed0946))) (q (q (w 0x242a2e1c15d037d 0x61c0c887790aaa 0x93c269c4d509a6 0x1d344e389750e7a) (w 0x5dc3b888d10daa 0x17f411e817f0072 0x41c0828705157e 0x2bbc3ad814501e6)) (q (w 0x20ba01cc57904b2 0x1c14577875b09a6 0x1d9a0a2c0390dda 0x1b540a2873d1346) (w 0x5de05d8704828b 0x1ec32c838108a9 0x1f5c0ae81bf0af3 0x236e3b380930186)))) (q (q (q (w 0x1cf446d85790215 0x1d9c41781870de6 0x51401c86ed0e0a 0x230c50482ee828b) (w 0x236e10e80ba8af3 0xe437684a30289 0x51614f88fc8073 0xb8c28a849b0ef1)) (q (w 0x134c1f18249058e 0xe42178aef0eb6 0x8a42a985348947 0x1d6c26a84d7075e) (w 0xa7c3df44d395de 0x1de60dd81b289ab 0xfaa3dfc0df1599 0x149c29985fd00a2))) (q (q (w 0x60c2a3824109a6 0x384085823d1182 0x2bbc3ad81d304de 0x2fa0c1c039085e) (w 0x5043e840bf957e 0xa84551824b0b4a 0xee41de85170746 0x1d9c5778723098e)) (q (w 0x42c02e877883a7 0x2fc01e81d30186 0x151c160815d02fe 0xecc05e89750ee2) (w 0x19e438284a30e7a 0x2f413f8aa8817b 0x10bc577875b0306 0x6ea05ec6d50072))))) (q (q (q (q (w 0x128c417873d0d72 0x1c1405e86ed0daa 0x1d341d387a4817b 0x10bc577875b017a) (w 0x1fc408540bd8072 0x2f4379873d01c2 0x6fc0c3882e817f 0x1b438287d702ba)) (q (w 0x43c04980c30f7e 0x2fe05e80bf0dda 0xf920c1cae70179 0xe743c285890a36) (w 0x8d441b825904ca 0x1d6c26884d7043a 0x109401c842f15de 0x114419783b3064a))) (q (q (w 0x60c37680cf0ece 0x2fe38280bf0cf2 0x155450a832b0af1 0x1d341d383e307ca) (w 0x2bbc3ad80bd017e 0x185205ec039085e 0x15dc11285a709c2 0x93c50e8177031e)) (q (w 0x3cc39184c70daa 0x1e1400d84390866 0x1a6455587050b26 0x17f401c842f0ece) (w 0x1d6c05e8107020a 0xcbc192832b15de 0x26843df8132817f 0x17f42178aab04fe)))) (q (q (q (w 0xc941958107020a 0x2bbc3ad80bd065e 0x2b432c41778072 0x50422d8373070a) (w 0x2fc03b81770cf2 0x114404983b30846 0x10bc55585930136 0xcac08381050bfa)) (q (w 0xe434c832f064a 0x2bbc3ad80bd0ece 0xf1c09784288127 0x230c4a9802f0052) (w 0x9fc2c980930e9a 0x4144d085fd1556 0xe421780bd020e 0xcac1928aef0eb6))) (q (q (w 0xa63b38451065e 0x6d2017c0d10b4d 0xe616c80430096 0x24e1ae83550a11) (w 0x142a056c35907b1 0x25a205ec33709c2 0x181418e80bf8556 0x60e30f843e82ef)) (q (w 0xc740ddc2a5076d 0x6dc0fc819c83a7 0x12c0d942c18366 0x6d40e4819c864b) (w 0x6761608a61029a 0x16942d685dd0bb2 0x6f453081b28657 0x16b453485d90322)))))) (q (q (q (q (q (w 0x6cc53081b4865f 0x81c4a189308947 0xbdc4e744c78a16 0x5c31c44d18042) (w 0x89e2d6822689a7 0x134e4f4800d09a5 0x18442e885e30339 0x9c0d944d788da)) (q (w 0x13441678191139e 0xa841648a908af3 0xe1e10883868bfb 0x1966138859d0505) (w 0x19e616a818d0fbd 0x6da34cc01d12a9 0x146235cc01d0046 0x91236ac4cf099a))) (q (q (w 0x150c37e859d12e6 0x8142f446ed84e2 0x7760ee81b6840b 0x1c16012829f0655) (w 0x1c8e17b82cf0581 0x7940db80a31515 0x185a0f2c03b03b6 0x1cf616482cf0be2)) (q (w 0x17a23a6c2770ccd 0x8123adc20d040e 0x2a2c0d942058416 0x169c2f4820503f2) (w 0xbdc382420b8076 0x97c2be4705859e 0xe1c28147678ad2 0x82c0d743878a0a)))) (q (q (q (w 0x6ba0c9c03b0326 0x15ac0ed85190926 0x17dc0c9826304d6 0x29622fbc03b0b4e) (w 0x9542b547718626 0x292c3ad81ae8ad7 0x1e160c481ae8ef3 0x1efe06881630fad)) (q (w 0x76e0ed8a4b0415 0x95428c84750a05 0x15fa0f2c1e504d6 0x29641db82558672) (w 0x1f46288857684d7 0x227411e47f18492 0xa6416885fc9187 0xf6407d89de8bfb))) (q (q (w 0xe7c14c85fd063a 0x10f421d890b8192 0xc96021832492a7 0xc744ef80fb07b2) (w 0x25561cf843d0876 0xf64023803f0365 0xce42854325864a 0x16124d0c821063a)) (q (w 0x271e2b686ff0a7e 0x199c4e384190df9 0x1c242c980cf0e9a 0x10dc34249c78f46) (w 0x271e34389c71547 0x2aa60af82610471 0x137c555c21f0325 0x11ac4a583ef0a32))))) (q (q (q (q (w 0xf641ac8a69063a 0xa7c15289550f9a 0x277c06480d11282 0x594192803b0f46) (w 0xe7c4e383b7073e 0x3dc1ec49c78d0e 0x9340c88a68956b 0x3f421e895307b2)) (q (w 0x2afe064821d073e 0x1844119856b0a31 0xbfc41781910352 0x10fc1ac83550ee2) (w 0x185a2b5c623043a 0x15ac1f785191486 0x2afc06485ad13be 0xec1cf821d0daa))) (q (q (w 0x1efc34387a3076e 0x271c1cf821d13f2 0x142c10881468ad7 0xedc19a83391246) (w 0x17242b58437154a 0x33c06485a10b4e 0x1efc343803b0f46 0xe7c10e89f90daa)) (q (w 0x29741c3456b938e 0xe1e14f82a51486 0x76e0b281db1069 0xfbc28c8475070d) (w 0x18cc30d803b063a 0x1b5414f81db054a 0x7920edc39f043a 0x76c1aa835f06ba)))) (q (q (q (w 0x1b5414f8abf0292 0x33c0b2839f043a 0x16842f985c913be 0xe7c1db803b0192) (w 0x5240dd8aa48293 0x1f5c11980c90b4e 0x1b544fc856b02ca 0xe7c4e3821d0f7e)) (q (w 0x1d6a0a4c6870076 0xf620ddc2ab0c02 0x25544e787cd0e46 0x14442be84c90672) (w 0xc942d285dd045a 0x324068839f045e 0x1e8c1cf83b70076 0x2a741f7851883b7))) (q (q (w 0x254c3e683d90bfa 0x1b5406480d10076 0x8c42bf41e5873e 0x7f409c80a2845b) (w 0xb640d7806907b2 0x17ac0c9820b0582 0x8b4119825d04c6 0x16842da85ad087e)) (q (w 0x1a601d85a50bba 0x8c412e85f714d1 0x10dc3e6826b07b2 0xcd419c833b00d2) (w 0x7941558313062a 0x277c302860f0c46 0x32406888370076 0x1e8c1cf81db0daa))))))) (q (q (q (q (q (q (w 0x17bc4a98a5080d3 0x1d6a0c9c0d111f6 0x180423685190ad2 0x6d424e82ab0bfe) (w 0xf6401f804705fe 0x64c1ac835506ba 0xe7c36a80d10076 0xc94118896504aa)) (q (w 0x1e8c1cf81db00d2 0x212a0c9c6870292 0x23ec16881e580c2 0x10d4218857f0672) (w 0x1a419282310326 0x1b543d180d10076 0xe7c343814903b6 0x10f408083d880d3))) (q (q (w 0x1418e85c506b2 0x34401d839f13be 0x1a41db41018192 0x139c5554069873e) (w 0x29a4235894b0a32 0x210418c83ef07b2 0x3244aa81010f9a 0x250419287a301a2)) (q (w 0xe7c0348165128a 0x1a60a486870076 0x1de2080c1910939 0x18444b281910462) (w 0x3242d383ef0a32 0x27e43d189df0f7e 0x64e1cf821d0daa 0x97410287850bd5)))) (q (q (q (w 0x27d42bf81470462 0x10fc19a833908b6 0x188c10e803b063a 0x8cc0d6809283b7) (w 0x62441741fd843a 0x98c12ac5eb045f 0x184428c856903fa 0xd7415582ff0202)) (q (w 0x76c189835906aa 0x17241db8abf0326 0x16842d685a70c0a 0xec3d180c913be) (w 0x1efc0a488370d0e 0xe7c10e89f90daa 0x16b412a419380d2 0x8cc064825d04c6))) (q (q (w 0x27e40c981650fae 0x1a410e87bf0daa 0x1a601d839f0292 0xf6446c82f70339) (w 0x64e0f181b68293 0x128c15586030bb1 0xf6401f804705fe 0x676000835906aa)) (q (w 0x184251804707b1 0x17c447d85d905a2 0x2a44000c001033a 0x5220edc43b087a) (w 0x52605985d90bc2 0x76c38e800111f6 0x7f621d843d004a 0xe7c3e6870507b1))))) (q (q (q (q (w 0x1b6212ac0250076 0x9ae06187090dda 0x42f8814904a9 0xec1cf80250532) (w 0x9401d88fb0293 0x1e8c034826a8583 0x2432135c6871546 0x840d9431981ee)) (q (w 0x6ce52d85b1004e 0xe1e01285fd14d1 0x1b7c232838909a5 0x101433280c70bfa) (w 0x1bac51284150832 0x9dc33244d38052 0x1b9426983b68ad7 0x134e2c9803b073e))) (q (q (w 0x940edc31903b5 0x1726014889a8b6b 0x17762a1827112e6 0x1d8435884eb03a9) (w 0xf6426985dd0052 0x30c21d839f01fa 0x282269c42f0f46 0x239c058832f012e)) (q (w 0xe54314805d0cba 0xd3c23289cd022a 0xcd414c833b0e82 0x30c21780250b6a) (w 0xe7c07e83d9087a 0xedc37885990f06 0xec1cf84d30ed6 0x10c25140978f46)))) (q (q (q (w 0xf62197c18f0143 0x169407f818f0142 0x64416c40a18ba6 0x17fc19781b30c0e) (w 0xc6c0bb82ab0bb6 0x136456e4177862a 0x644427849a89a7 0x1d6c0c985068b6b)) (q (w 0x88c0c48a5d0bd2 0x18442e885190946 0xbdc2d885a70b42 0xfbc0bb82d105ea) (w 0x1874316843f0636 0xc6401d839f0142 0x5dc0c14193804a 0xb5c46c8a5b000a))) (q (q (w 0xe7c1e981930322 0x4aa0c1c0250076 0x6bc0a681e103be 0x128c032814b0eb6) (w 0x273c28c8223048e 0xc6c18a83ef07e2 0x187430885d1087e 0x16c42d385a10b96)) (q (w 0x2cc07f8a710142 0xe7c0c183d90b6a 0x20ea095c0250076 0x2cc4e7814b9102) (w 0xd640ce83d901e6 0xec1cf812b0626 0x752095c0250186 0xa43f541838052)))))) (q (q (q (q (q (w 0x75601488228327 0x227a0f0c0291105 0xa4325431b8052 0x141e01487ee87e3) (w 0x322edc02911dd 0xa413c400d8052 0x1776014888e84f3 0x22320f6c02903d9)) (q (w 0xa400945e18052 0x5e01480168027 0x258a2f7c0290e19 0xa40fa45f38052) (w 0x13e014804e83eb 0x27a22fbc0290fa5 0xa454046078052 0x186e0148a928c2f))) (q (q (w 0x2a5a319c0291535 0x17543ad40298052 0x27e419780390446 0x2841c385fd0c12) (w 0xeda197c025073e 0x1e8c04b839f0256 0x1a1c034857304d6 0x192e11185188257)) (q (w 0x13e2376c2230491 0xce4281850b03f6 0x10d42d8831d066a 0x18b4343812b0862) (w 0x15cc13580250142 0x1c161cf803b00d2 0x1c1407f832f07b1 0x9ac01d8069073e)))) (q (q (q (w 0x4ac21884350ae6 0xfc43b747058d0e 0x1a0c18c87050d6e 0x10dc2b9826b00d2) (w 0x2a2a1f8c6870256 0xc7419a829914ca 0x1a1c0958431086a 0x174425181b314be)) (q (w 0xec52d88a30b42 0x9ac012819100d2 0x15e4080412b8ae6 0x228c09583170996) (w 0xec1f8819114b6 0xe7c1db857304d6 0x752095c39f0772 0xccc14c87410956))) (q (q (w 0x6ce2378547052e 0xc5e01283190b61 0x10c421a831d0002 0x1dd40d9877c87e3) (w 0x29fc1ec41b38de2 0x4944fc8a71062e 0x21242bf845b0a22 0xcd414c83390366)) (q (w 0x4ac01d8069073e 0x6ce0128687086a 0xfc22bcc34b0f05 0x1a4343839f0366) (w 0x6ce09585790076 0x7244a181df1221 0x183c2fa85e304d2 0x2a841ec82d90c12))))) (q (q (q (q (w 0x175c0a641c98076 0xc9406981df0b7a 0x15a409281c90006 0xce4424857f08b6) (w 0x9ac0a482c1066a 0x1a41cf85790366 0x10c421a84370256 0x5320a4c0250d0e)) (q (w 0x5241db41b383c6 0x94c2f24149873e 0x17442eb846d0a32 0xfbc4c089650366) (w 0x94135834b0582 0x1a40ce83250006 0x135a1f8c39f0d0e 0x2d41ec851905ee))) (q (q (w 0x1a41cf82550166 0x11b428c4255804a 0x296415580b50bfe 0xe7c16083ef04aa) (w 0x9401d80690d0e 0x2cc3e6425587e2 0x95405682c18076 0x94381868707e2)) (q (w 0xfc25140ad873e 0x298401c83d9008e 0xb641ec4039864a 0x174c30680390582) (w 0xa6421f861d0c3e 0xe7c0568313062a 0x2b601280690d0e 0x48e0918125027d)))) (q (q (q (w 0x17642df80d30afe 0x10c022804b0946 0x11600180fb07b2 0x1d9c54582050145) (w 0x4f4550832b0b4e 0x28e01d80b30272 0x14642b481c90afd 0x31c05a860902a6)) (q (w 0x28c1ec838705b2 0xa6419c833b008a 0x10f421d81fd066a 0xe7c0128703015a) (w 0x52413586870076 0x81c285404580d2 0xeda051c50309f2 0x5da022c39f008a))) (q (q (w 0x3fc00083d905a2 0xec0348687073e 0x28c0d981ae8003 0x91c25182f90eb6) (w 0x772056c22300d2 0x17ac133857d03c6 0xf6426884a30312 0xfbc28c8223015a)) (q (w 0x273c308831d0ba2 0x16c42d385a10b5a 0x28431686870002 0x2b61cf803b00d2) (w 0xf644e780f30295 0x31c0568359033a 0x1a1c01d8069073e 0x2b601280450186)))))))) (q (q (q (q (q (q (q (w 0xd64000831914bd 0xe7c0568a7107b2 0x11401d80690d0e 0x4ac34e834b004a) (w 0x183401c83168003 0x187430f86230ba6 0xc5414c8025087e 0x1a1c1cf80010626)) (q (w 0x1140a4803b00d2 0x9401d81da8003 0x114000868700d2 0x151c4164039873e) (w 0x1b543b7857d0436 0x2b626484cf0dd6 0xec26380c7065d 0x3f41ec843b087a))) (q (q (w 0x2b401c8339066a 0x1a1c0a48001012e 0xe7c03480c3008a 0xe62b4864a8003) (w 0x61cf8001076d 0x23ec2d882cf03c9 0x4942bf4045863a 0xcd419c845b012f)) (q (w 0x10d401d80c7008a 0xedc01286870862 0x2cc0694045873e 0xc7447d85c111b2) (w 0x131a09ec0250076 0x11409e83350672 0x1a41cf83b7015a 0x10c421a80010186)))) (q (q (q (w 0x1a1c21b869d0d0e 0x53419240458256 0x250c3ad85d50b4e 0xec034839f017a) (w 0x1a140fe83390ece 0x31c343803b00d2 0x4ae1cf83b7019a 0x151c4bc85c90df9)) (q (w 0x1a409586d90dfe 0x10fa095c0450186 0x16d41ac82cf02ee 0x1a1c050861d008a) (w 0x1a401d8699076e 0x4ac000819114b6 0x3f41274045873e 0x409580450322))) (q (q (w 0x30c034839f015a 0x174440584a2808b 0x296c34c88a30b42 0x4022826b0322) (w 0x601d80690186 0x1e8a022c00d0c71 0x151c2c540018002 0xec07d8aa08143)) (q (w 0x57411e86d8815b 0x28041ec80430362 0x99c3ef818b040e 0x21c4061803b04b2) (w 0x10c455285a71272 0x15fa095c03b086a 0x48a09ec88b1142 0x1f7c2d3809901f6))))) (q (q (q (q (w 0x146204cc61514a6 0x11e423a8325044e 0x15fa07dc3ef1302 0xc940b084790132) (w 0x26649c86150b4e 0xb0419284790a05 0xd541ae843d07b2 0x4ac07d809906b2)) (q (w 0x31c343803b00d2 0xedc0008945019a 0x9a204cc939073e 0x15a443880fb9596) (w 0xf640dc846b0a32 0x34c00180b3016a 0x2a9418e85bb0bf6 0xedc153829f054a))) (q (q (w 0x1a41cf84350862 0x26400086870076 0x19e44a481ae8247 0xf641ac81b90fbe) (w 0x11e427383251542 0x25942bd857f0ad2 0x251401d80690d0e 0xe7c1db82a71082)) (q (w 0x15a407d412b8002 0x6e4235851901f7 0xf640698003016a 0xc7405685bb0bf6) (w 0xe01d8a530c2a 0xc9428c80b514bd 0xfbc4c0847908ea 0x3ec2bb40ad8076)))) (q (q (q (w 0x16fc23b84790bf2 0x2cc16080d3064a 0xc1ac843d07b2 0x1a1c034812b015a) (w 0x21044a281230132 0x41cf83b7054e 0x136c42940038f46 0x2b601f81b48133)) (q (w 0xa059c5ab125d 0x2d618c80038696 0x297c069c18f049d 0xedc1538a71016a) (w 0xec034839f0772 0x17a205ac0010006 0xe407dc20b0f0a 0xec2d3847509ce))) (q (q (w 0xec2d380fa8247 0x1434133857c81f7 0x48c3b3847d01f6 0x6243f840fb864a) (w 0x58401d85a70bd2 0x3ec23c84770072 0x21041dc80c7019a 0xc05a839f076e)) (q (w 0x1f444fc41238002 0x33407d84790246 0xee442083b7018e 0x4001839f016a) (w 0x15f40618ae28007 0x1bac4a0815d0772 0xe7c00184c9099e 0x9ac001c00100d2)))))) (q (q (q (q (q (w 0x169c07f80d2816b 0x150c4b9827881a7 0x1a742c980fb84e2 0x10ec30a41238d06) (w 0xa9401d8123087a 0xec153831901a6 0x2d4000839f076e 0x634380690006)) (q (w 0x2d600680170c5d 0x9e2069c0170c51 0x1a437586b70b26 0x600180010f06) (w 0x24cc2bf81df02d9 0x1724366400389b6 0x136c09e40698d3e 0x4ae10e89f88247))) (q (q (w 0x136c499822d0005 0xa9455285d50d3a 0x41cf83b7054e 0x249a001c7a30076) (w 0x136c4c08a5306aa 0x4f44348740827b 0xec42083b7054a 0xc000839f0d02)) (q (w 0xbea001c7a30186 0x1a209ec35906aa 0x1a6000839f10ea 0x172209fc0c30245) (w 0x30c09f876b0d7a 0x17dc0f08282827f 0x4fe09f87a28293 0xc744ef812b0d81)))) (q (q (q (w 0x1b5c35f89450772 0x52e01d8001073e 0x21120a6c8410c49 0x222c419857f0462) (w 0x11cc061886909b6 0x21043a041538f46 0x54c1dc80c310d2 0x10ec09f814b073e)) (q (w 0xe0018437087a 0xa1c22d89231529 0x52e2b480b2827f 0x11600b80130089) (w 0x1a020a9c5f70505 0x40348177886e 0x51c02f82fe80d3 0x23ec2e789df0bfa))) (q (q (w 0x9401d80bd1342 0x5da02fc0c9019e 0x1e7c34040bd8002 0x403486bf0d82) (w 0x5543f386b280d3 0x9fc4f8417782b2 0x5dc21b81490d26 0xa5c354418b8186)) (q (w 0x27c42988259076e 0x1d843b581790a8e 0x5dc2e4839f0316 0x9742f441778186) (w 0x20bc2d38a8d14ea 0x250c342821d0256 0xec000869d00be 0xe7c1db8025027e))))) (q (q (q (q (w 0x44344405f8192 0x1a0a0c5c0150016 0x9409f845300be 0x10dc21a8431076e) (w 0xc0348177073e 0xc6c557866480bf 0xfbc36c86830f52 0x54c36f82590af6)) (q (w 0x1a84372859910d2 0x1a4209fc03b0de2 0x280a0cec1530b32 0xfbc19c8a5306b2) (w 0xec1db857b0afe 0x1a741cf819d04b2 0x16643cf86fc833b 0x19042bf825902a6))) (q (q (w 0x3441cf83b71216 0xeda0d8c43b087a 0x6c443487411216 0xe7c0ce843d0876) (w 0x5dc02f813f0076 0x67603480c30006 0x18941db89530d11 0x54005801110d2)) (q (w 0x5dc02f813f033a 0x1a401d8003073e 0x4431740038186 0x1e8a02fc0150016) (w 0x277c0e940038006 0x64c11e40698256 0x1a4342412b84e2 0x30c05e812b0d06)))) (q (q (q (w 0x10dc001803b073e 0x1a63d18431086a 0x4fe00680170c25 0x119420283890c0e) (w 0x21043638a25115e 0x5de000839f0d9a 0x64e2c985db02a5 0x2c00888690299)) (q (w 0x5360618193002a 0x150c138897302a5 0x1a840c9419d8b26 0x5dc0a683b88363) (w 0xc2c9839f00d2 0x62c0c94069885e 0xc21b80bd029b 0x9dc20c87b0817b))) (q (q (w 0x62e275818282ef 0x6e6000869f0d9e 0x1acc00c853f02ed 0x5400580110d62) (w 0xee40d880cf0326 0x1a405e81b9033a 0x1962001c003073e 0x144411940698bee)) (q (w 0x3400980d2817b 0x3fc16883d881a7 0x6762cc814882ef 0x16640d8c31b02a5) (w 0xe00186868373 0x4fa0e4c3390555 0x4c05a413f8026 0x74e27b8508816b))))))) (q (q (q (q (q (q (w 0x5e425c85f7038d 0x150c4b9806883b7 0x7761508aac80d3 0xd2c3c188750255) (w 0x1bac00086d3073e 0x87438140018006 0x426684cf0a32 0x1292000c003073e)) (q (w 0xe7c46c400388d2 0x12cc17389848257 0x1dc036862883bf 0x81655d82f083fb) (w 0x82e38888d30b01 0x1224242803713f9 0x89e16b83d8806f 0x13dc116c1950931))) (q (q (w 0x9562708886848f 0x5a135c1ef0505 0x156213cc407082e 0x71213fc539096e) (w 0x9f431c4185830a 0x29d454142a59166 0x13ec2a885908557 0x27c446680368583)) (q (w 0xb5e21b8682806f 0x11216cc2e10025 0xc2a17bc405082a 0x12dc2af42f986da) (w 0x86425681c68627 0x51c2e685ea862b 0xc962588560862f 0x156a195c29f0775)))) (q (q (q (w 0x44a197c4b70a72 0x10840fb433b93e6 0xe1e3dd873886ab 0x11f2113c0ff044d) (w 0x9dc3d843ef82ca 0x9dc33085da87e3 0x10f6032884a8877 0x77221fc8bd09dd)) (q (w 0x1fdc33541dd850e 0x7bc0c0446d8472 0x7be03c8ab88303 0x129223ac37908a9) (w 0x17dc0e2405780ae 0xa603f80290fea 0x189223bc0cf0e29 0x121600b800d0026))) (q (q (w 0x20aa01bc179006d 0x1c40ef41798562 0x16041a1871083bf 0x128e27a8ad28913) (w 0x6d225bc15f0465 0x38c4ca44c780c2 0x13462268a56899f 0x207a26bc53913b5)) (q (w 0xa1c4e744e78516 0x14fe01d8aa08a63 0x25f2014c4b30051 0x2c31945598a92) (w 0xa1e14388fa8ab7 0x952146c28d0e79 0x151c01b42558992 0x128e26584a2806f))))) (q (q (q (q (w 0x1a22afc4e714b1 0x994553406984e2 0xa36266828c8afb 0x12822ddc4c914e5) (w 0x101410544a186c2 0x10fc2c145bd8ade 0x160e48c87c8887f 0xb1608a82c50615)) (q (w 0x199a2dfc44b0859 0x33c36f45c1819e 0x33c33b45cf8cda 0x175617382908ba7) (w 0x4fa236c16508d9 0x1ec22ebc4090836 0x15043d845e38bb6 0x198420f86268bcb))) (q (q (w 0x107e00a800b0022 0x17d620284151255 0x5c623784ab02e1 0x20620f6c1ed0505) (w 0x17aa2fdc46f02f6 0x8d22fec25b04c2 0x29d4100421f843e 0x18261b284a68403)) (q (w 0xcc40098017051d 0xab2306c2bf0576 0x57c0a7460f8bfe 0x53e01d821d02ca) (w 0xec2d085b901a9 0x16e61d28abc81ab 0x184606d80e70c6d 0x16b207fc0ff1241)))) (q (q (q (w 0x1c2a30ec0c50196 0x18742fe461f8586 0x187610e87268bfb 0x188e29285271331) (w 0xf12316c0cb1489 0x18ce2a084090752 0x8fa236c0c308d9 0xea429a464b82e6)) (q (w 0x19660ac815b0662 0xa8e0b382a308fd 0x19e6204841b151d 0x10442a089e50c3d) (w 0x1a1e07488c28c3f 0x1c2a34cc6b10315 0xcc400680170526 0x289422285ef0c1a))) (q (q (w 0x13a638b84e90822 0xcc4009828f0789 0x14ac07380db068a 0x82c1e684670b7a) (w 0x28ea105c4110a82 0x13a424443cd8822 0x15b420885410f26 0x104451d820a8b7b)) (q (w 0xd14295861e8417 0x122620885410912 0xb022f7c3310525 0x30c0fb42c18896) (w 0xdee1bd845a8c3f 0x1aa64a581a711b9 0x176a36ac42f08ad 0x1a842ed47058d3e)))))) (q (q (q (q (q (w 0x1c460a086808e1b 0x1874352471788ae 0x9642ed86b30d42 0x10fa30ec70504e2) (w 0x179420d85410ada 0x19fc0c545e58c3a 0x15aa382c4370c3b 0x1c1422b456b84e2)) (q (w 0x9c438647058bca 0x50433f85da8e1b 0xc2a21dc7050876 0x50430e471d80fa) (w 0x187420f818a8c3b 0x15042b685850002 0x107e38285e50876 0x176a21dc9730d41))) (q (q (w 0x1a422f2c41f0d62 0x107c30ec6fd0f3e 0x1b942b986868e0b 0x1f241a684ef03e6) (w 0x17942a0856d0b0a 0x107c3828699083e 0x107e22881f38b26 0xf1a16cc2d90615)) (q (w 0x11bc26145e581c6 0x13640ae848b090e 0x235428581b7052e 0x130e179821100ca) (w 0x6fa2d0c5a10bfd 0xe1403f863b0432 0x440aa81570d56 0x17fe0c980150016)))) (q (q (q (w 0xad403f84b90621 0x107c2ff84548d0f 0x2a1c31d45ff9346 0x2c008815502ae) (w 0x3dc5784705802a 0xbec01082ac8e47 0x53420f472785fe 0x2ad20a6c5ff086e)) (q (w 0x19c2db85a5074a 0x2bd417d82ff0042 0x1c52033c03b059e 0x14bc0bc43a5818a) (w 0xad42ea830c82f3 0x5542fd807f09e2 0x5e448e441f82e2 0xc341b082f10026))) (q (q (w 0x150403f86870c66 0x341494179856a 0x169610581f285e3 0x7cc2d283cd09d1) (w 0xffa0f9c1f30b3a 0x167410543ff81ce 0x1ac40c981f28417 0x23620f9c20b029a)) (q (w 0x53434c420b9226 0x5341e685bc829b 0x18da0a6c1f30b26 0xa7c4bb41f380da) (w 0xfbe1f7876e89d3 0x27ea2d2c37f1249 0x1e457b45b782ca 0x17561d383e08b7b))))) (q (q (q (q (w 0xee22fdc52107c1 0x62456f45ff9036 0xf1239ec82f0c67 0x14121ffc3c707fe) (w 0x1014512476789b6 0x5640ad85348ee3 0x1e1613a85868ef3 0x1b8a3d4c4430ee1)) (q (w 0x189a3e4c6e10002 0x1ab23e6c14d0002 0x13cc46547d38002 0x111c21647e7858e) (w 0x259c000892a885b 0x3c404081148fd7 0xf8429784a681e3 0x154c2c847ef8aaa))) (q (q (w 0x1646223846506ca 0x41c08280f1001a 0x106420a859d1352 0x4c17740f1880a) (w 0x5740db47f186c2 0x235c53687471192 0x1b841a1833f00ca 0x1cc449586c90c9e)) (q (w 0x118c2218a3b08ce 0x112423147f58b3a 0x202e2ce80f10fef 0xf823fbc59d0fed) (w 0xcc414882930aa6 0x117430b8013002e 0x11762028415071a 0x3c240dc59d13ed)))) (q (q (q (w 0x206c3fb83b308ba 0x111c4c4880a81e3 0x3c42ce84110bea 0xcc41478ac688bb) (w 0x185c4958013002e 0xd141cc46178726 0x28ec22186170fea 0x3c422e846708c6)) (q (w 0x3c62ce80fb0b3a 0x1a8433084770d59 0x9dc2ed83450d4a 0x1054513846704b2) (w 0x64a034c0690b3a 0x3c43d480690662 0x3c628d85fa80d3 0x1a62ce859100d1))) (q (q (w 0xa4c2f985531419 0x3400980170662 0x1a421687a9115e 0x136c54640698b3a) (w 0x43e740fb89c6 0x1f436f43458dc6 0x103c1e2442d8c8a 0x98c25b445d8c1a)) (q (w 0x15fc0a58576896f 0x1bec00086f88297 0x17ee1c184c28b23 0x95230bc2650e5d) (w 0x24e42bd86a58ace 0x1a962b486a48f53 0x7ca3fac9930fbd 0x5343a241f380ee)))))))))) (q (q (q (w 0x17dc0df47f78002 0x55c0ad84a49017 0x206e357855505c6 0x207e227844d0089) (w 0x208e371814d0f91 0x233a415c4070661 0x1de2416c15b02ae 0x20aa41ac3a70a82)) (q (w 0x1404393482b882e 0x15b441a483b89b6 0x118c1a08330906b 0x15c432c484588ca) (w 0x20b6171882c8cb3 0x21260aa81590e35 0x20d2161c59b0585 0x34457c484f8aa6))) (q (w 0xba429c21d0192 0xe8c1dc402f8192 0x1882440c0c910eb 0x288400c4883853e) (w 0x22361328018910f 0x5406184cf110d 0x443c0110016 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,9076843046385531273315),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,127007083298985),(23,14647097636781151133702),(25,66498779337645890406162580),(27,70126147101307335890870441),(28,563003834994483255),(29,67),(34,981897982156111924),(36,56631425687559),(39,9187519004480523280552),(41,13825794191),(43,74357498236005667501695111),(47,1335350),(51,31133049948873632766033936),(52,16980386007),(58,923348437818286213),(69,7674638263315883761806),(71,1108007568822427798),(73,6375989296),(74,8154397711225463095432),(75,563009329264042005),(76,68726255288380),(80,125906229543069),(81,13503503106795610161193),(85,68723503702036),(86,216195324652478471),(89,32038784983802034472189980),(90,119860593524790),(92,7342691439533838475398),(93,10133889074),(94,67623992074276),(95,97926681147474005497282564),(105,1135026966690889852),(106,3099179116718851145732),(110,7859128219301800099880),(119,7859209291242790887558),(120,134705074331846),(125,2535571091334512887541831674511366),(127,391843407506776071),(128,495452588557656105),(140,1031441426750709908),(142,70126110207823587592184006),(145,99515735449701),(149,463918596079820822),(150,1035950524204638342),(152,16980287645),(158,52232104517700),(159,981897982156013608),(162,846776242526658633),(164,140749636444322),(165,37782916837087233863680028),(166,16980287575),(167,17614035657403322253988199937570127876),(168,136904298971356),(169,140750106206370),(182,10773132750418941878276),(183,10773348923201055662084),(184,1040457422299799716),(187,391858252457369607),(188,626467786062473783474191409321),(192,851279296895164548),(193,1409186),(194,70126110063686956488917124),(197,16980418722),(201,16979927202),(204,262460819745340580137078677510),(205,262474118076930293647676858374),(206,123707206213794),(208,11275657350),(209,15436406918),(216,140748831080605),(217,10773389486384832880644),(220,123706400850077),(221,2150183028967181355598220370452484),(222,463901001410486280),(228,11953981107103586623492),(231,1769972931565568044),(233,56630217932847),(234,76171329691790631067287748),(237,8449514108801221148808),(238,262470492295739760873408970758),(239,69823878752916079658573959),(240,12685058210),(242,436889300727308295),(245,136904567349449),(246,1153060607593250978),(247,110511455912069),(249,1008899235062554720),(250,9445872513900345000098),(251,77380587534779238151594132),(254,1135000024628928636),(256,495439942697476110),(258,1035945575865442440),(261,463918595274366998),(271,32989308690452),(272,2150098844208105591415719610859524),(275,463918595878346759),(278,495452590436704303),(279,30240126918697),(286,103366241058964),(290,1153060604975792276),(291,56631425949743),(298,37782953658532082238308398),(299,549472143847890970),(309,140749300932773),(316,1013431426018943123),(317,1153060607526084765),(318,1204360),(319,16711983273),(322,80273342496835),(323,262473514794756239832910438404),(324,120960709206197),(326,30226798351064124178899015),(327,887298196832829572),(328,896305396087570564),(329,950348591616016516),(330,124804368744580),(337,454917443333464069),(338,7416401851884957122612),(340,14315051745353585434628),(341,252563948965760251819355848708),(342,11953940565911115702276),(352,139103724904655),(353,604183655802242449300132102276),(354,8412710707491904209032),(363,810701265616691252),(364,65894131933376791251583111),(365,12027736550504854511622),(367,1044962122311262409),(374,963883583378350214),(375,1035941177416278150),(376,65894242622850079749456006),(379,9335065932723052249140),(380,7674777890300112265352),(393,136905708314793),(394,8523427179288220278920),(395,262460819450183661710485979152),(396,5838921747),(397,12684902557),(398,15053020595190753755202),(400,923326993851793540),(402,140754200354985),(403,932334193106534532),(405,454910297112125460),(406,986377388634980484),(407,1153058410315161769),(408,119860593524899),(411,68725181653069),(413,82468271603780),(418,963869286303432732),(419,1153060606586691772),(420,454892702778335252),(421,1024107),(423,13490364549),(424,81367551852582),(426,77380587534770991814385812),(436,1108003719927685270),(445,53331481927712),(451,9445854488501685108808),(466,270246217769000979),(474,4501446953482488004629),(483,120960574849172),(486,1153060607929000143),(497,122060220711062),(500,1013428127551529110),(502,52232909922324),(503,8412201745201760739369),(504,139104597278877),(510,53332152672285),(511,604184865318402917431044898984),(527,8560329707623531749545),(531,1135030266232471708),(534,810723254305456144),(541,134153036390452),(542,436889300727308305),(543,77380587633871626778017980),(544,262472003637517751443241058334),(558,604183958476455246671172452557),(560,1013430876867518665),(566,77380587498711402630520873),(568,15436906723),(570,6510329935),(571,382838957366747165),(576,486444289657053225),(578,981897982156275784),(579,1062977070777794724),(580,77380587534781988608811208),(582,140753462083795),(592,74357719601440902302277839),(593,33551491928950896100589612),(602,140754200338633),(603,562979093835259945),(609,614092012409910543211359969297),(611,328789163828887559),(615,86321663098964),(616,120410953269398),(617,9003042556542897201189),(618,454910297179234340),(619,140754200355045),(627,32039670540121858879045636),(628,68726255427657),(629,16980418733),(631,130307430383788),(632,125908377215123),(636,1648378493358686254),(638,16040902862),(643,1450149),(660,936859236700815493),(662,9298185943824139460677),(664,30225949719762040749342724),(667,16980582615),(671,1918587497101152796676),(684,66498779337645340180627590),(685,95117487751301),(687,17614299395583884019244364937715302404),(688,17181909224),(689,936835043887792261),(693,139100904914972),(700,2064491),(702,68725181423645),(705,9445872513900344877244),(707,1153060608667254972),(709,134152566751389),(712,14363033654),(717,1098995421161300116),(720,1463706163987136516),(721,1121531005711491109),(722,7181443145),(723,1787965337157812228),(724,46732801245204),(725,1751958533056086060),(726,1823994134176776196),(727,3318039),(728,1842008532686258180),(729,7748447747163028619411),(730,56629546901545),(731,3726683702386955296809),(732,51682885427219),(733,309517956186227380807954235398),(734,117111478468741),(735,140752589545673),(736,702608274738290709),(737,792726454290939941),(739,139104663568468),(740,123707206156436),(742,3318049),(743,7379508363184359145493),(745,8486204891529061244949),(746,1108007568553976006),(747,9335047913926496157736),(749,16980091042),(750,140750106149009),(751,60479649685552),(752,11879596177),(753,139104597278882),(754,120960574849181),(755,14352044320389790793794),(756,1783483730447679532),(757,1819512527466643500),(758,1842030525603495980),(759,65894242622850078675615876),(760,14942340130748496445506),(761,65894390187793823386845316),(762,9335065932723455115348),(763,11879653538),(765,74962403858631657636831249),(766,262463237855265752723526688774),(767,46733271146516),(768,3252549),(769,3318085),(771,1013429776953188487),(772,74357461319990176701268134),(773,3252551),(774,1031444175731146949),(775,14315123807345938309124),(776,1008923424519667808),(777,756685010740740136),(778,14610298737421724516418),(779,563005482315620381),(780,80273342496875),(781,140749300842653),(782,123151745474613),(783,77380587534779238151594005),(784,1026900988382969956),(785,9113718510239037694120),(786,900800198816596040),(787,954843394345042004),(788,1134987379439861884),(789,963850593599782998),(790,454892702778236933),(791,80273342496822),(793,2150098843603716459575852614696964),(794,1035908187637710950),(795,1008886589873487968),(796,810728206269186100),(797,657604719426961424),(800,37782953658532082641051652),(804,1040449725517054102),(805,9002857884217955950761),(812,74357940903813094714212515),(820,1031445275377049801),(821,486444288650321940),(828,9335061429123894853728),(835,1031441426616492201),(836,80273342496798),(844,139103590678624),(849,140754200223925),(850,4612240021110173220910),(852,4058770141607484596265),(860,26391030702085),(861,1116972980930379896),(866,69218862368687170989236274),(874,14966071328),(878,2150098844208105591415721020260358),(886,3959873574),(889,13490266262),(890,1117012568181407864),(898,96768365977616),(901,1139534415078768836),(902,16980090932),(904,756658066396815389),(906,32989040254996),(907,756658070020751389),(908,8486403092793753395252),(909,117110136520868),(910,936859236700815505),(911,136904701649097),(912,5192923331761572835450359744471250),(913,14647106643980540108804),(914,59378527240209),(915,97926681115946059326627910),(917,1153060607593439420),(919,563005482785480745),(926,2150098843603716500109898662690820),(934,139100904931356),(941,1783483730447704105),(947,68726859538480),(952,139103322226907),(956,1126035163149123747),(960,851249055828189225),(962,1153060608667254957),(964,463922444504809545),(965,463924093772251215),(966,51682885672982),(967,68726725189700),(968,4612140928723895885865),(969,15101296848),(970,118211594543302),(971,463909248217432086),(972,8117549263472565567628),(973,51682885427231),(974,3691421718),(975,47832447229983),(976,13221560453),(977,5839167508),(978,122060220809366),(979,83016819294246),(980,37782953604482289237344285),(981,135802303979668),(982,959382182841196677),(983,141303955292256),(984,139104597278908),(985,120960574963893),(986,16980345013),(987,15101313244),(988,17247993976),(989,140754200109225),(990,1152987480136794152),(991,382836208453361669),(992,73753182891143743537709225),(993,74357498236005668642955430),(994,1040449725517078678),(995,9003024534998502449353),(996,117661972725812),(997,999917328266346631),(998,1139490979067232343),(999,81919253839900),(1000,8389492787),(1001,14228414551),(1002,990909029768831124),(1003,30240126828564),(1004,756686656652083240),(1005,900801844728102964),(1006,136905640345652),(1007,262470492037476332793191841836),(1008,140754200461527),(1009,1103491867922202676),(1010,7933005284632488460420),(1011,5030646718633210493919930423828551),(1012,86321730314376),(1013,981902380739707084),(1014,1044947826982305928),(1015,8781690632659889864870),(1016,8486484173537817460935),(1017,1108003719122149526),(1018,170158797780179415287230888715701123924012),(1019,139103254085719),(1020,46733808001044),(1021,2040052),(1022,9224371956933029240979),(1023,12147990664),(1024,83021986971678),(1025,140754468339869),(1026,74357940935342691024781490),(1027,959379434061930644),(1028,110510986133649),(1029,761199607497900168),(1030,13490110609),(1031,136905708339413),(1032,53332152680479),(1033,1026937271662518356),(1034,15101313232),(1035,10537205893),(1036,8560320698775009263749),(1037,1044962120633180246),(1038,1153060609338491102),(1039,1004420928095289396),(1040,15053020599039849799746),(1041,139102583685172),(1042,32989040255012),(1043,11990861078954968186946),(1044,68726255132717),(1045,1013431426018992285),(1046,1071983719337238691),(1047,3691421734),(1048,1139534415078768788),(1049,59380406591556),(1050,1139545960085102755),(1051,46734747541533),(1052,125352715067446),(1053,802222928410557927520064815153),(1054,6510157856),(1055,53332622434321),(1056,55531042127945),(1057,1026930674592751688),(1058,9445746397715870892195),(1059,1026930671908069430),(1060,14295670947),(1061,53331213467656),(1062,53331213467716),(1063,139102651064483),(1064,68726725189652),(1065,212951378865970163000849637382),(1066,8389287996),(1067,68725181546556),(1068,454910296977907782),(1069,8412674663849934520452),(1070,109960827248721),(1071,30240126844950),(1072,391851654179504150),(1073,136905574113481),(1074,47833453846550),(1075,554659404659050865896937603208),(1076,13490266260),(1077,139102651064477),(1078,47834460495901),(1079,1114135),(1080,8389435452),(1081,562996686222671901),(1082,5704417299),(1083,53332622434333),(1084,8389607525),(1085,1108007568553975958),(1086,136904701550793),(1087,68727664451629),(1088,5704687635),(1089,68914158770858309687255109),(1090,1098996520874180756),(1091,6014309673098906345522),(1092,60480052420678),(1093,68726725320740),(1094,47153494017794987226800181),(1096,53331213451272),(1097,140754200477909),(1098,136905574064343),(1099,1108009218089869510),(1100,454910296507842580),(1102,12685058172),(1106,117112082825397),(1107,1368199),(1108,134152566751365),(1109,16712007905),(1110,1153045214430601417),(1111,1153060607928934601),(1112,1153045214564933789),(1113,13490167941),(1114,68727664844860),(1115,1228933),(1116,16711999717),(1117,40136737955848),(1119,936859236700323909),(1120,103366240837765),(1122,11275657367),(1123,9076843046387410083975),(1128,118211795779765),(1131,954842291477291049),(1132,463918595878494230),(1133,10133889077),(1134,60480052568102),(1135,123709488251030),(1136,14362534021),(1137,109408320004134),(1138,959377233696587923),(1140,900799095143538729),(1141,16712106209),(1142,9039976579837755703462),(1144,14026637360),(1145,9002970490149545255045),(1146,1098995421160833157),(1147,16711950549),(1148,77380476935386738898747591),(1150,846776242526658628),(1151,130307430523045),(1152,9076766473646993752159),(1153,140754200223957),(1154,495452590638030889),(1155,53332421115935),(1156,876592),(1159,140754200477877),(1162,463924642386993193),(1163,7674777890300112208007),(1165,118211594543305),(1167,1108007568553951255),(1169,6510190624),(1170,876624),(1172,68726255534148),(1174,16912310332),(1176,4612172435777533607964),(1177,8389435428),(1178,17614096554156082120650568836170743836),(1179,8389099579),(1180,8389091357),(1181,1139531666433941652),(1182,139104597409980),(1183,1040453574143418569),(1185,8389009453),(1186,68726255427661),(1187,68726255394893),(1188,56631627227183),(1189,59380540940324),(1190,32040260844939413081341956),(1191,59380540940356),(1192,140754468831413),(1195,436892599463755784),(1196,9002898420463094104198),(1197,1026940575633997924),(1198,1040449725718405270),(1199,99515802632276),(1200,623995532539951397781544075412),(1202,8389353532),(1203,981902380337037398),(1204,6107603012),(1205,73752887671172173986431108),(1206,9076798001593164415123),(1207,1008921229187940551),(1208,14429618323),(1210,815220258809487433),(1211,68726255427652),(1213,15053020599039849676832),(1215,968391031363379333),(1216,8389492827),(1217,1040453574143320214),(1219,74357498236005667501834374),(1221,1108007568822427783),(1222,9002970490152766840979),(1223,9445872502903752286414),(1224,8523395679379461947524),(1227,463901001544548359),(1229,436893149621911583),(1230,14698602694),(1231,1076488417469587590),(1233,6510329929),(1234,127008023060627),(1235,122602056712224),(1237,16711983329),(1238,1035941177416278153),(1239,2040021),(1240,16980582646),(1241,53332622778400),(1242,9933299845),(1243,2072825),(1244,59380137852945),(1245,14966071376),(1246,7785431311700773118084),(1247,14295302277),(1248,609136020496080754009288392838),(1249,56631426146377),(1250,14429520007),(1252,14429888659),(1253,118207433212039),(1254,1212551),(1256,6509797393),(1257,53332153073695),(1258,959370086871089300),(1259,1108003720128938134),(1260,1071984270166999238),(1262,68726389776452),(1264,1031445275242807497),(1265,55531042054164),(1266,1098999269653364869),(1267,7933032307332180639879),(1269,792726454291046533),(1270,436900845800644625),(1271,1116979029250982008),(1274,68723033915437),(1275,140752589611216),(1276,391858251249369095),(1279,139104060407965),(1280,1212439),(1282,2040040),(1283,11342610565),(1284,110512261218452),(1285,127008023134415),(1286,1108009217821393094),(1287,1013427027905642644),(1288,1108007568553951367),(1289,4612240016713468903485),(1290,11342626951),(1291,9445859000901500125390),(1292,9445859002550767567054),(1293,1139528917520589001),(1294,8254840854),(1295,13490110599),(1297,8560329692229227577479),(1299,1153060607928934588),(1300,549493036112338997),(1301,562980193548083220),(1302,1031445275242733716),(1303,1031445275242733749),(1304,118209647952019),(1305,117111478722729),(1306,14966071369),(1307,73753035317191154398240964),(1308,2040037),(1309,140752589652175),(1310,623995532539951397781544075397),(1311,454893802491289620),(1312,1153056210285240527),(1313,56628540252201),(1314,454892702778163205),(1315,55531176370249),(1316,463901001544704022),(1317,33539064520742),(1318,6644473876),(1319,954862087519248519),(1322,55530907869257),(1329,76170591772482038597779605),(1331,53331213131793),(1333,85771571437601),(1335,14295728309),(1338,5369094183),(1339,68726255165481),(1340,10256777044790390013970),(1341,122060220211335),(1342,1040455223679312073),(1346,8412679160296561352741),(1348,2150158272886700134584118252052486),(1350,2028404386586195586886435954900998),(1351,1008926177124515936),(1352,262470492037476332790507159556),(1356,122060220301447),(1359,8560329705974398263431),(1362,119687567288493311217205314),(1363,562996686692458525),(1364,238715522013962260),(1368,120960574890117),(1369,8117526773515532419205),(1371,81917643251765),(1376,14295416979),(1378,118211795378312),(1380,1139534415213011077),(1383,1319612968828518444),(1384,135802303979684),(1386,486445391383273513),(1387,563006585048571945),(1388,14295474326),(1389,1035941177416278159),(1392,68726724976693),(1394,8389607501),(1397,68723503718422),(1398,53332152868895),(1403,117108055801989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea447c19110bd 0x5402e807b1176 0x1aba44dc0110016 0x21a434f489f8f3e) (w 0x1ac2450c6ab1486 0x3c4217844913da 0xa5c17f83cb058e 0x1741d3889b0706)) (q (w 0x2c00a807b0c76 0x184a451c1150022 0x2c00a88a31486 0x1af444388a10022) (w 0x227c10e8553106a 0x4400a800b0c4e 0x1a7c07986f2906b 0x19fa443ca430496))) (q (q (w 0x8744434835906a 0x200c0678018910f 0x159c35e83b90b26 0x77424984e71452) (w 0x226c17f82a10532 0x1c140df838300ba 0x20d435b815702aa 0x92c07c80f5105e)) (q (w 0x290c34f867f043a 0x5400588870c4a 0x164c40e44938022 0x10bc27985530e0b) (w 0x1a435889ed0bbe 0xbec1da85ba9007 0x1c9424884950d4a 0xe0c40186bd0a12)))) (q (q (q (w 0x124c10182190c76 0x20bc34f80f9032a 0x8743538a430496 0x20d4000862b0cfe) (w 0x5400588870c4a 0xd8417743b58022 0xcc41fb858e8923 0xe24198449389fa)) (q (w 0x118c2328403081e 0x16ee20788ac892b 0x125422584450662 0xed402f44958b32) (w 0x200e12c8854876b 0x221e061843b0772 0x90a44dc8550771 0x1a840aa8159110e))) (q (q (w 0x188411d8122910f 0x4400580150a8e 0x94607c82508477 0xee42738517032e) (w 0x8f447e80c3054e 0x188434489450476 0x18bc35b88870a8e 0x1a8438d86ad0d7a)) (q (w 0x2c0ac8155076a 0x124a11dc011002a 0x150c21d44938682 0x8ec273c6a104e2) (w 0x1bcc34f423b876a 0x1bce23a823a876b 0xd6408088010769 0x1bcc1ae84350872))))) (q (q (q (q (w 0x2c02f86ab0476 0x1bce21c8454876b 0x1422080c4f50201 0x5540df820309ea) (w 0x404309480182ae 0x5417f805d1002 0xb2c1ba80110016 0x40602f823b076a)) (q (w 0x1124231849308c9 0x1ab4000862b0aa6 0x123c3558599092a 0x404358823b06a6) (w 0xed600880150016 0x124e224899d1089 0x189c38d88350c71 0x166424986af0002))) (q (q (w 0x1ac40aa815900be 0xbbc00a800b0202 0x8ec1a983b505e6 0x27da080c48f0022) (w 0x5343e9423b8b32 0x124e0808634876b 0x20064d184370cfd 0x1f7c57088d10d41)) (q (w 0xb1c17d82970536 0x18ac1d3855307c2 0x20a41ae81fb1002 0x136c4c0850b0a06) (w 0x4400580150c42 0x10bc1bf86b70d4e 0xf8241ac6bd1346 0x122c14b82fb058e)))) (q (q (q (w 0x10bc0ad815509b2 0x2c31583a70a8a 0xdfc2bb8011002a 0xe9c3bc85651346) (w 0x4400a800b0c56 0x154c35e88350a8a 0x4400a800b0c56 0x1364306848a8acb)) (q (w 0x19623bcc50309f6 0x1de2191c3290646 0x15140ad815509e6 0x159640085648cb3) (w 0x4400580150925 0x213c1da86ae8ef3 0x7454843b58aca 0x21044f183a314aa))) (q (q (w 0x4f44b486b70d4e 0xc0442c80431346 0x2c00a8621053e 0xdfc1da86ad0022) (w 0x2843ce86388603 0x540a081390cc2 0x116c008800b02b2 0xa64270878e876b)) (q (w 0xdfc1da867e8acb 0x17e18089a300be 0x24fa180c4af1409 0x1aac249882d06de) (w 0x2c3e6862b00be 0x18e21b7c011002a 0x18bc12c889d0e2a 0x19a406184ef0b12)))))) (q (q (q (q (q (w 0xcc4204856f1276 0x74450d854106de 0x18ac2b9805f0d56 0x4400a800b0f9a) (w 0x26741aa833086df 0x96433084fb0b26 0x28fc41280c3019e 0x188431784e702ca)) (q (w 0x20b425984ab0c26 0x40435a881b05c6 0x1f34315836f0d5a 0x54005805f0d56) (w 0x59444543558022 0x1ad4014861306df 0x4400581d10202 0x206a1dac4db002a))) (q (q (w 0x55425581710fa6 0x8f41da863882e3 0xd5435e815504b2 0x1ad40b886210186) (w 0x5402f86ab0202 0x1a821dac0110016 0x18841da872f0246 0x1ad4014861302e2)) (q (w 0x17c35581d10202 0x1af400880150016 0x1ad21dac0c306aa 0x1aac359810102e2) (w 0x2144356417180be 0x184c33586a10e36 0x74408086b50052 0x440058159002a)))) (q (q (q (w 0xed40b884db02aa 0x17c35583550d7a 0x17e11584e68053 0xf1a0acc4db0901) (w 0x112443d41718826 0x1ab4115888683a3 0x28321aac05f0d7a 0xed6290851b05c6)) (q (w 0x151c277c8710c41 0x2c02f86bd06aa 0x212412c8011002a 0x4424862680bf) (w 0xd5600880150016 0x151c1de88830c49 0x10ec35680c3076a 0x404424823d0d6a))) (q (q (w 0x8ac01486b102aa 0x2c1aa862b00be 0x196202fc011002a 0x136c35985450646) (w 0x100c19843238a06 0x112c2324331881e 0x16643c9833106ab 0x55c1b08608876b)) (q (w 0x13cc191443b82b6 0xdcc21d82ed094e 0x40435a8551076a 0x1ac40ad8157092a) (w 0x1f3435e83cf0052 0x1f4c00880150016 0x118c21d882a82af 0x166422485530476))))) (q (q (q (q (w 0x18e435e857d0cc2 0x2c0ab862b00be 0xa43588011002a 0x55c31580690926) (w 0x2c00880290d62 0xcc202fc6ad002a 0x8ec35a84630876 0x112402f85990202)) (q (w 0x18ac01486b10aa6 0x4400a800b02ae 0xa62a783e0802b 0xf1202fc90712f5) (w 0x165c48141578a92 0xa6224802882b7 0xe14242871d0c75 0xa3c196837306fe))) (q (q (w 0x5419083270522 0xc9c2248a8f1376 0xf8400a832d0642 0x154c00a82930522) (w 0xc8e13280aa85db 0x46406184cf0032 0x29dc31043318c4e 0x259c14980010662)) (q (w 0xcb4190832705da 0xbb43f54331802a 0x541968321064e 0x1f341988628876b) (w 0xc8419382ed12ce 0xcb42428015065a 0xcc600a8321064e 0x2f221dc5450789)))) (q (q (q (w 0x2f643f826302d2 0x64249c26510e1 0xf142a086290bca 0xa4c147843b0c42) (w 0xf0c434443b802a 0xc84193832d090a 0x10ec1988613002a 0x259c3e68a628787)) (q (w 0xc84193832d05da 0x13ba24ac43b002a 0x99403f830d0972 0x1c2c20986290032) (w 0xa4414783cb092a 0xcc430984850526 0xc8419383c30876 0xa461da8015065a))) (q (q (w 0x18e4149828f1149 0x259c00086270522 0xcb4190832705da 0x223431c4291802a) (w 0xcc61e288a50826 0xdfc1dac43108a9 0x15141988a8f0787 0x159c43c857b12b6)) (q (w 0x43138293051e 0xbb44b387cd0c52 0x541968321064e 0x29d40d743318522) (w 0x94c3098255040e 0xa3431a8519095a 0x57439382cf07a2 0x15140ea848b0c02))))))) (q (q (q (q (q (q (w 0x13642708435154a 0x15ec2bb845512b6 0xa1430c829510f2 0x18a40008627051e) (w 0xc9c17689670f9a 0xcc400a832d0642 0x22d2142c29106fe 0x38c310801904ca)) (q (w 0x18a41e283c70a8a 0xa4c45286390f9a 0xbb44b380010c4e 0xa3c1968321064e) (w 0x22342bd4331802a 0x229431c83310826 0xa4c1478285151e 0x1f3431480010c4e))) (q (q (w 0xc8419382ed12ce 0x8ca142c015065a 0x256c2a2848b02ba 0x9942bf84d909b6) (w 0x189c14782950032 0x259c3e686290002 0xcb4190832705da 0x661428511002a)) (q (w 0xdfc22a84370d11 0xc9c17689670522 0xa1600a832d0642 0x133c1428171151d) (w 0x4313828f0032 0xc8419382ed12ce 0x52a00cc015065a 0x140c285894303f6)))) (q (q (q (w 0x229431c42858aea 0x189c149828f0032 0xc9c17689670002 0x6600a832d0642) (w 0xeda148c50f07b1 0x28dc0ea4295873e 0x39c1e542ed8612 0xcc607489d4865b)) (q (w 0xf66039806b0c55 0x10ee03680770c55 0x2292242c4d5076d 0x29a161c53b0586) (w 0x9aa24ac0af06ce 0x15c4c341e983d2 0x1074205800c80af 0x129e2a4898c84d7))) (q (q (w 0x129a08fc3f9023d 0x97431944a78756 0x25e04b814a899f 0x52e13384e30afd) (w 0x185201ac035140d 0x1e9c08644d592ca 0xab2277c05d0352 0x110c04742ad866a)) (q (w 0xcb615b832c866b 0x284a288c40b0791 0x38c0b845198a1a 0x26dc475876a82e3) (w 0xcdc22d457588a2 0x36c03786388c13 0x4141f346198056 0xc7c19484288c43))))) (q (q (q (q (w 0x17cc16e800c8c4b 0xd8c1a080448be7 0xaec507462787e6 0xe4c1c680448c6b) (w 0x196607886e28c77 0x165444980010dc1 0x198622486e30a96 0x12bc1cc415182a2)) (q (w 0x14742c7836509fa 0xd042b0854b11d6 0x19a60a8866108ca 0x163c523849f0cb1) (w 0x1b9c2a588eb1432 0xe342b086e11472 0xe5436f863b07ee 0x19840a884650cd2))) (q (q (w 0x41431c415191ee 0x167c0a84395820e 0x127e26d850282a3 0x1e41c582f90ac5) (w 0x158e4db86f085f3 0xb6a32cc1510dc9 0xdfc42c889100c2 0x1986279849e85b7)) (q (w 0x152c28e8a350b1d 0x19fe0a086828cd3 0x75c0c146898f9e 0x177432246a78946) (w 0x115c332814304e6 0x1a840c1868307fa 0x18ca16bc59705ae 0x19a43f046ab8446)))) (q (q (q (w 0x158c1bf849f09e6 0xcbc3dd86df0dce 0x54437285970a96 0x1984373449f8dde) (w 0xdfc2b185390cd2 0x54437285970fc2 0x1a9c48241518dde 0x1b6443c85670ad2)) (q (w 0x1ba450c881f0666 0x148437384af1236 0x1f840f585610a3a 0x127c35f81510dbe) (w 0x158c2cb86a10db6 0xd0421541518dde 0xb5c32c86ee8857 0x54637781510dc6))) (q (q (w 0x1b9216bc20d0a15 0xe54089449f8476 0x151422e80448cb3 0x1986558839488bb) (w 0x18e4175839507cd 0x207c3d246698aaa 0x26744c582ee8d4f 0x1ad656086388d67)) (q (w 0x208a35bc1430d05 0x26d432246ef80d2 0x37c1b9845b0286 0xdcc22d81410cca) (w 0x1a0c1ca86ef0dca 0x208c313836107c6 0xdcc33f845a8e17 0xd04022840d0cca)))))) (q (q (q (q (q (w 0xbde38582f70dca 0x19fe1c48a7d0089 0x1b94385c9d30d05 0xdcc02283890e37) (w 0x189c49f86e30682 0x1c74201871a8e3b 0x189c1b9893f0dc6 0x108c1fa83e08e3b)) (q (w 0x1b8c2aa867f05c6 0x189c38e86e10002 0xc5233fc2f70682 0x93201ac073006a) (w 0xc5628b83a30c66 0xee40638633049d 0x1b9c01a86bf062a 0x6c49c814b10b2))) (q (q (w 0x3cc1ca86d9058e 0x1b8c2aa808f07c2 0xfd437086650002 0x1141cc8403080e) (w 0x189c1b986eb0db6 0x1b7c17b86f10682 0x23b42fd40358cfe 0x61c23c86e708de)) (q (w 0x6d40db88bb0a16 0x155c35f821100ca 0x82410787f48e3b 0x142c28685670ad2) (w 0x2762104c4db10f2 0x824373846f095a 0xd4c1b986eb0db6 0xe34322836106ca)))) (q (q (q (w 0xd841c686450e3a 0x1bc41b9803506ca 0xd633f86df05ee 0xd437283730e15) (w 0x1b8c2aa85d48413 0x25bc19484230412 0xd043138035072e 0xe5201ac67f05ee)) (q (w 0x1f43538209937e 0xca41d383410736 0xf7e1ef8a16841f 0xe5410788b3084d) (w 0x1a842f983f50d4e 0xf7a107c2f70682 0xfd4353820f08be 0x1a841b085f307ee))) (q (q (w 0x83e01a83410c4e 0xd041c4899d0089 0xe2c02243df841e 0x116c0a18645133a) (w 0x83c34183df0dca 0x2a62107c34106e6 0x101c4ce8491149e 0xd410786270806)) (q (w 0xfd6246879487bf 0xf7c02287f106ca 0x83c1a0862708be 0xe9c3ca43df806a) (w 0xe5c4b783290846 0xbdc107834107be 0x23644018152841f 0x1a0c03280fd0d7e))))) (q (q (q (q (w 0x191436f871905fe 0x100c022863b0712 0xd041b986a108be 0x83c37180010dc2) (w 0xd437482f70de2 0x1b8c1b986d90e36 0xd841fa4035841e 0xd40a8420f86ca)) (q (w 0xbde2a983e6806b 0xa1a1cbc049132d 0x21dc3324287804a 0xfde03486e487bf) (w 0x62a211c6190615 0xb1c24b44278d42 0x117e1ce851307c2 0x26f2246c06f0615))) (q (q (w 0x1a84089849180f2 0xeda24bc823075e 0x11433282f9052e 0xe5434180750282) (w 0x125c1ed86b70c8a 0xe9c37083ad073a 0x1e8418542f99046 0x44c1ed845b06e6)) (q (w 0xebc24882f90cb2 0x208c1fb88230d42 0xbe448d804485f3 0x267441143ad9046) (w 0x154c40f8a1687ef 0xca441183f705c6 0xf7a1d6c3ad0ade 0x9d427685870842)))) (q (q (q (w 0xfde3418183085e 0xc7c35082e3131e 0x125e37786e51046 0x208c30cc42f131d) (w 0xc2c03f84be8c4f 0xd1c2c383430612 0x21dc332856b0842 0x109c24b831f0c4e)) (q (w 0x158c37786e5075a 0xf822b5c6830ae6 0x1a842b5855507ee 0x1bbc372882305f2) (w 0xbe62c983ad092e 0xeda1d6c0db0c71 0x12b454f42998532 0x64c37843f788de))) (q (q (w 0x1b9c36f86a109d2 0x125e00086e307ee 0x44c08a83950689 0x1b7a1a2c06d000e) (w 0x453386e1083e 0x8641fb86450dc6 0x1b400381c5030a 0x19a20c2c345114e)) (q (w 0xfde003800f074e 0x136c10c85c31115 0x208c53386f10c8a 0x1b7c24b86e107ee) (w 0x61425684b30dce 0x6161a288a700da 0xbcc0a885570979 0xfdc0ba818287ef)))))))) (q (q (q (q (q (q (q (w 0x191410c81c5037e 0x229c03686a114ce 0x1a0a0c2c185068a 0x1b7c43486891022) (w 0x6163718001030a 0xd16232803508c5 0xe7445a845d0dcd 0x111422583d70a1e)) (q (w 0x54c12c8345085e 0x1b8408980f30b32 0x61400086f10dca 0x1a844e286e31046) (w 0xbac324418580da 0x3041fd85f287af 0x1a84330862110f6 0x148c28d83c7055e))) (q (q (w 0xbda060c3a70792 0x1b7c1d382e5020e 0xfde07388f285ef 0x11241a2c5990689) (w 0x11760a1845a87f7 0x191436f84978702 0xe5403980790d06 0x10bc20e83de8ad7)) (q (w 0x1a0c1d387a50d4e 0x18e406d80c10ad6 0x30636f82f700f2 0x29ec322842f13d9) (w 0xf9217bc0c100d6 0x146c1c08143134e 0x1ad403983f70c8a 0x3061d380c105ee)))) (q (q (q (w 0x30417bc3fb0dc9 0x15ac17b40c18d06 0x82610480c18182 0x30610480c10225) (w 0x2e61e280b90801 0x7d2104c571142d 0x1940a341f58ada 0x38433642f7836a)) (q (w 0xe5c07d43df8dbe 0x3142bd857f0a1a 0x1006132821d0e2a 0xda41f383071359) (w 0xec61d88804860f 0x1b2a2b5c41b0b11 0x19c22c3c6c90002 0x1d0c371875f10e6))) (q (q (w 0x1d04439866c8b13 0xa7c41945c38e62 0x36c07383268c43 0x100c207813e8c4f) (w 0x10c02088608c77 0x13b627687848087 0x5fc12082290031 0x5da0bfc23d0a8e)) (q (w 0x1c8c2d6824b0a2e 0x540c141778632 0x7462a981d08633 0x19e22fac4110be9) (w 0x11143b846498822 0x192e136864a8cb3 0x15d220fc4b9083d 0x113c10745758a76))))) (q (q (q (q (w 0x15ae2a0856a841f 0x5e21fac44f07e9 0x3a41614179883e 0x107e14f84848587) (w 0x214a1ffc54507fd 0xa2c18a44858076 0xa1649282848517 0x2a218ac1a50bf5)) (q (w 0xd2c14340a98136 0x62143c3b70772 0x41c31b45fb801a 0x94c1254661820a) (w 0x11bc25587c28cd3 0x112450846798aaa 0x5343a4467f8aa6 0x10dc22c46898002))) (q (q (w 0x24d222cc3850286 0x15dc33481e709c2 0x53436446a18af6 0xab417e46a78dae) (w 0x1f742ae42ad85fe 0x1584182899e85fb 0x225c4c585710b1e 0x11941a0820f01a6)) (q (w 0x11242ca854b08c6 0x1d7c167833a860b 0x14e425d852d0e82 0x12c43be853b0ea2) (w 0xcec18381128677 0xcee25885210a36 0x3cc182812b0ebd 0x12c43a0877d0676)))) (q (q (q (w 0x22ac29d87510976 0xe7c195412b8dae 0x4ae09588ea8677 0x1d7a258c5750ea1) (w 0x10bc07983050f1a 0x33c19544bb8ea2 0x12bc45887410cfa 0xd941a084fd01a6)) (q (w 0xe7c17e846508c6 0x1dd42b083050ebe 0x23ac28e858f1356 0x12c41d984bb0a96) (w 0xbf43eb870881a7 0x4ac47585a30a96 0x1ebc069810f0186 0x6443cb40d388a2))) (q (q (w 0xea420189e08257 0x39406c862885fb 0x12c60fe8114860b 0x43a8889d14dd) (w 0xfdc29988a88977 0xfe01f804287ef 0x10e41285fd0fad 0x13f6039806b0c51)) (q (w 0x14ee08381050c51 0x22e4161853310b5 0x100c3d942c390fa 0x12ec3af45758752) (w 0x43c08a83f70a76 0xfda25dc54901d2 0x272425843f78a92 0x12ec3a880010ebe)))))) (q (q (q (q (q (w 0xe841d181dc8963 0x14ec0fe81128b1f 0x1d7c25880e501b2 0x12c625d87510002) (w 0x163e1de858f0771 0x46a2cac107143d 0x8a41d785b30142 0x197403584fd060a)) (q (w 0x14b426885470986 0x1744258891058e 0x43af84b10dae 0xdfc17984bb0ea2) (w 0x1852261c5570226 0xa644d184330872 0x63c28b82250b4e 0x93c125869d0036))) (q (q (w 0x1e0c26180f30a76 0x1b5c000875f0e5a 0x12ec3a884b10e12 0x272431442998ed6) (w 0x43af834f0b2a 0xa643a084bb0ea2 0x4141d788de8533 0x41c18285c88963)) (q (w 0x43af82990d7a 0x10aa182c4bb0ea2 0x11243db823b0b16 0xcd446f85210a66) (w 0x1d7c2a98299060a 0xa6625d87510002 0xa643c387b90d45 0x12ec3a880010ebe)))) (q (q (q (w 0xc1607181148533 0x11d219ac14108b5 0x15ec2bf86a50872 0x11761c2845c8857) (w 0x954129824b0db1 0x10e409c84330aee 0x10ac22d8455050a 0x165415242538db6)) (q (w 0x1b7c0a08665085a 0x1141d489e0854b 0xc2c1c580350722 0x1b92022c2b500fa) (w 0x3044114345868a 0x11d637786f08857 0x1ba423f85550005 0xe0c381910352))) (q (q (w 0x182c37684a305b5 0x6b42ef835b0c2a 0x1bac26e84df083e 0xc4b483cf0db6) (w 0x22441bf82fb058e 0x1b7c14f84750dca 0xbe426288230db2 0x6942b184730de2)) (q (w 0xbe436f829f1066 0x30437040038de2 0xe37888230006 0x159c28c85e70551) (w 0x222c43c857f02ce 0x25c42841a989b6 0xd141bf81a8812f 0x251c36d86eb085e))))) (q (q (q (q (w 0xbd41ea41ad8006 0x15fc0d4850f0a32 0x251c00084db10f2 0x1d9c2858357035a) (w 0x136c36d86eb0002 0x10b445f41a98006 0xb8c24f83851066 0x1ba426d86210dbe)) (q (w 0x1b8c06086e10006 0xc2a0d4c3730352 0x1b7c216829705c6 0x1b84274838512ee) (w 0x142a0d6c3730182 0x6a600184db0352 0xaa61d983fb0f91 0x1b940d6809708b5))) (q (q (w 0x1bac1d987c90552 0x81c00186e909b6 0x93204bc1a9041a 0x15a43ad86d90e46) (w 0x21e43e88167034e 0x136c36d86eb1116 0x1b8406086e30352 0x1d9a04bc003012e)) (q (w 0xc320d4c4db0d52 0x1b7c21681a711c6 0x128c4a3829b0a16 0x27443c85670ad2) (w 0x6942ab84bf0db6 0x253c14b8473091e 0x6a426d894b02c2 0x586001809702a2)))) (q (q (q (w 0xc441fd80510259 0xe0c36f83450612 0x26e428586e506e6 0xa5c0b086450422) (w 0x5442ab84bf129e 0xc26d81a508e6 0x1262001c097091e 0x208204bc4f7031a)) (q (w 0x255a096c4db1302 0x219412541518592 0x63615e83c682c3 0xffc241834d03a9) (w 0x208c3e48545056a 0x7e40fd849c834f 0x28242de83ac8353 0x7563f48638835b))) (q (q (w 0x7e628b83a314f1 0xa1c01281bb0125 0x159c2b483b9076e 0x10e434141bb8a1e) (w 0x1a0c0a08252841b 0x1afc103850108b6 0x6da129c2f90de2 0x1a0a14dc021004e)) (q (w 0x114c14d8641120e 0x15dc10682530a12 0x1bc437580030376 0x83635f86df05f2) (w 0x61c0c886790dd1 0x13fc05642538db2 0xedc012820d0a62 0x93c28b82250772))))))) (q (q (q (q (q (q (w 0x1bac0dd85770492 0x94c17c86f10db2 0x1afc00186e70dbe 0x21440928284815b) (w 0xcdc27085770afe 0x143c14341bb8c12 0x2fa106c9810aee 0x17442ec85e70c06)) (q (w 0x6d40d7801f0366 0x11541bc820d0a02 0x1bc412981bb015a 0x1b6c37586df05f2) (w 0x2b635f80030dce 0x81c2fc85cd05ed 0x1bac52580b304d2 0x14fc33440bf8db2))) (q (q (w 0x2fc0c781890166 0x25941f682a1024a 0x1b6437589690866 0x4961bf845508b6) (w 0x4e40a08a1d0d41 0x1b6436d86eb0882 0x73a0ddc45508b6 0x51c2bd85cb0ad2)) (q (w 0xdfc22d86eb017e 0xe8c06383b8817f 0x2fc49c85eb0b5a 0x81c17f80610356) (w 0xd6421c82a10422 0x4940dd813d0126 0x115400086db0dd6 0x138c16b409386fe)))) (q (q (q (w 0x15941bf8093017f 0x1b9c05684270de2 0x1b9437080030f92 0xb3c27c40938d7e) (w 0x17c430086310e4e 0x115421a8431154a 0x1bac285850303f6 0x2b61bf83b30db6)) (q (w 0xfc03185b90b41 0xb240a884350e4e 0x9540c4824e807f 0xf4414683d30072) (w 0x10c455286010e4e 0x1bac056803f1346 0x1afc36c83b30db6 0xa740bb403986fe))) (q (q (w 0x17a409385eb067a 0x142c2b48285040e 0x138422d85770afe 0x1bac1bf80bf0072) (w 0x1b8c35f86d90db6 0x11bc0d340398182 0xb1c211403f8956 0x278408c8915006a)) (q (w 0x1afc36c852f08d2 0x134c0d74035856a 0x18e1c282110a16 0x114163886f0255) (w 0xd40318645085a 0xad401f86e90322 0x1b9c2a280390dbe 0xc06086bf0db2))))) (q (q (q (q (w 0x1bc435f86e50126 0xa92001c0930856 0x10d422a40358286 0xdfc385403986f2) (w 0x9f4084403f8dca 0x1b7c03f87c9035a 0xc1e78185007e 0x1b8c01a86e4807f)) (q (w 0x115c01ac683007e 0x1b7a022c6e505e6 0x11637280451346 0x45405780310c71) (w 0x1914216821904fa 0x1b941b9837f070a 0x1b9422d8003030a 0x18c179803480c7))) (q (q (w 0x2141ca81d4806b 0x19143328219092a 0x18c341845d0282 0x61401f86e30dca) (w 0x26c43340858006 0x50432286650432 0xd4372868308ba 0x2140018063030a)) (q (w 0x18e4163896c810b 0x17403b82ff072a 0xd436f8185010a 0x1b8c21785530006) (w 0x1140318453007e 0x1e6c34140038dca 0x114436c8345085e 0xc1fd80030dc6)))) (q (q (q (w 0xd619482088007 0x92201fc36d15b5 0x16fc3f540458312 0x21645780638cb2) (w 0xa049c4450f6d 0x10544b340ad83c2 0x3d42d640c1880a 0x16ac111824b072e)) (q (w 0x9c0b685d10bb2 0x11ac23e847b03b2 0x11142258966818f 0x49e06d8018824b) (w 0x4f61d388311592 0x1aaa0a1c10707ad 0x43a84147844a 0x113401a41518ebe))) (q (q (w 0x13e28f804e82db 0x15c422687fd0fc9 0x61612e893682ef 0x14c20d3c41308c5) (w 0xce40138479007a 0x21441de80190746 0x35c06f87d70772 0x123400c41ab8186)) (q (w 0x620d6c9a505c6 0x6be0f7810d00de 0x23e2a9844d011d 0x620ddc40f0fa9) (w 0x73e1a789c90b2a 0x8f20eac9cd0031 0x9c449e87b511fe 0x7be047896083b3)))))) (q (q (q (q (q (w 0x19ba0edc07f03b5 0x1d220fdc6710002 0xc9a104c7570002 0x1a243ab402b8056) (w 0x88e3fb8752841b 0x11bc17182b905d9 0x34e069876a844b 0xfd2129c5970649)) (q (w 0x119a134c4fb05d2 0x13c43142718726 0x13a429b8708809f 0x437d804f0dee) (w 0xa1645c86ff04a6 0x1be2143c8f512d5 0xeea142c285135e 0x4ba146c5b70a26))) (q (q (w 0xa7c146411f823e 0x34135818c825f 0x9240238484831b 0xf92146c21d0496) (w 0x1204001429b820a 0xa7c26d85970d46 0x13c3b086cd0e6a 0x41c00c429d9172)) (q (w 0x112447c8028854b 0x147429080298a9a 0x281414e859f112a 0x1e4439a429d84a6) (w 0x158429e84af0006 0x22e43b085970aba 0xaa6129854d0d9a 0x20413c80a508cd)))) (q (q (q (w 0x290430d88e10212 0x173c08789cd022a 0xc3c880150186 0x167c2a6855d0a7a) (w 0xc26d866b0e3e 0x167c2a6855d0a7a 0x20418d85dc814b 0x43c4e6811511c2)) (q (w 0x20dc331833b0186 0x29436386cb073e 0x14f4001871f002a 0xa742cf854d0aba) (w 0x1a4a040c2530552 0x157429e80030f3e 0xa142a684d70eaa 0x204154859f053a))) (q (q (w 0x22ac40787448103 0x4263cf868c814b 0x157429e8003050a 0xa162cf854d1126) (w 0x148414280290e85 0x1534449855d0a3a 0xdbc36640298b3e 0xfdc08a428589b6)) (q (w 0xa1400182c301d2 0x12a401487450ec2 0x94c2a68081014a 0xa44d880d28053) (w 0x51c12740298a9a 0x119a040c03b0496 0x2642052c4110912 0x98c26740d3854a))))) (q (q (q (q (w 0x4144c841478076 0x49c08740d381a6 0x23040ea4285916e 0x1ffc070826f1392) (w 0x177424b865483ab 0x1a4c2be86750636 0x243c001801509d2 0xa445c854d0b2e)) (q (w 0x1b1c421836e853b 0x29dc36442a98e6e 0x13c154829d0e8e 0x15342cb890f0006) (w 0xaa612988b902b6 0x1dd40b2841f0e81 0x56e0ad8750857b 0x1b5c14c8003057a))) (q (q (w 0x14dc02788b90552 0x1ee4449404f84a6 0x15342ab89b102a2 0x7842ee404f809e) (w 0xaa62cb85dc83c3 0x96415488d70a15 0xdfc00a86c90e5e 0x13c26d82530052)) (q (w 0xaa62ee864c8053 0x155c3fd8a770fc5 0x22e439b82530d8e 0xa7614e82538602) (w 0x224c00180290e8d 0x22e42a68597121e 0xa6027829d04a6 0x13e06480d1028d)))) (q (q (q (w 0x1b22129c3a90a21 0xbc214ec6c7053e 0xaf61c783890c0e 0xb0e17388c70619) (w 0x17ea006c00d0bdd 0x9e420382d78026 0x5c16b4279882e 0x13ec227881c85af)) (q (w 0x20428a82a285b7 0x136c4dc40818496 0x36009800c8547 0x4e206842105ad) (w 0xba6204841b05ad 0x9a600a82690bc6 0x183a176c38f05ad 0x111416b42f18bce))) (q (q (w 0x9c42318a3b05eb 0x157429c84c084e3 0xd217bc0290ac2 0x2e41e440358aa6) (w 0x2e62b784090a82 0x9e2137c26f0005 0x167c17b42f9841e 0x112450b43018a96)) (q (w 0xc26290851d1236 0xc9626d84e10e4d 0x2072193ca6f0005 0x154c227879506d6) (w 0xcdc2eb81f4866f 0x5342a086cb074e 0x1c5a0fac69f0b26 0x1e74001433b885e))))))))) (q (q (q (q (q (q (q (q (w 0xf9407988d1067b 0x1b3a1a2c3a70aa6 0x152419e435790e2 0x3cc1328aea867b) (w 0x1b5c2a983a707ca 0x60c136895886b3 0xcf41ac800301ba 0x28440fa869f068a)) (q (w 0xe9c2a983e501e6 0x139430a40dd8676 0x32c4fc85a7151a 0x15fc2878567018a) (w 0x9944fa857b0e2a 0x124408a426d843a 0xcf608c88e50677 0x1b1c1bf871108b5))) (q (q (w 0x1a7c09186cf067a 0x9b219ec1f50dae 0x1b0c19e80030072 0x30c0fa86d70da6) (w 0xc3ec833c84db 0x1b5c1d9826d1456 0x37606e86cb03ea 0x116c1bf81cf0d8d)) (q (w 0x15f400186810282 0x20ca136c0010d96 0x5b436782e3053a 0xd34212818b133a) (w 0x1a7c4a887b509b2 0x164c2a986c908a2 0xcf648f879c853b 0x115c2178837073a)))) (q (q (q (w 0xa7400181410aa6 0x1b2c13686d70d02 0x48406e86c90002 0x91c063850481bb) (w 0x1b3c40e846b09e6 0xb6c0c5844f0da2 0x9ec26c8421027e 0x1b0c11589510f6a)) (q (w 0x154c2c9869f0da6 0x31e09885870d02 0xd9432182170115 0x60c40e845d06e2) (w 0x1084206813f089e 0x1a042a985930d3e 0xcf2045c1310b0e 0x13b418c426d8aa6))) (q (q (w 0x9b4227844d027e 0x4c406380030b0e 0x22c1f885930a42 0x31e544858e8117) (w 0x1e72098c0e3100d 0x9b622a845b0272 0xa76363827b86fe 0x246c135c26b1561)) (q (w 0xa74001433d874e 0xdfc17d8297114a 0x414309833d0d8e 0x175454c87a5058e) (w 0xbee2a983a701c6 0xbcc03e81ab0229 0x1b2422e8643053a 0xa7604586d705f6))))) (q (q (q (q (w 0x116c10d81390495 0x1b3c1bf80a108aa 0x73c07081230d8e 0x22c36b829d0006) (w 0x41c0d581ae8273 0x1f40548003001e 0x190c363808d039e 0x115422e837306fe)) (q (w 0x151412c8356801f 0x1074403859b0066 0x3c36483a701c6 0x10bc227844d027e) (w 0x22c36b86810272 0x1a02007c0dd0cc6 0x1b0400786cb15da 0x3c40a86cc801f))) (q (q (w 0x112c13c87928117 0x22e00786cd0116 0xcfc00081710d91 0x112c224813f0d96) (w 0x37600786cd088a 0x4e61688a750335 0x3c3668599034d 0x118a0b8c08b01ba)) (q (w 0x1b2400086cb05f2 0x166404580dd02e2 0x1b32045c00f0d9a 0x18ea06ec00f0476) (w 0x1b2423284670896 0x166406e86cb0002 0xa06ec00f0d9a 0xe642be817183c2)))) (q (q (q (w 0x10140b686d714fa 0x1a7c1a0820f027e 0x37404586630b32 0x1b3400086cb0aa6) (w 0x1b2c2248463001e 0x3c36685990002 0x4fc31d80928337 0x3c366838f0712)) (q (w 0x83c31d84628127 0x4e4127413f8892 0x1b0407e81610416 0x1b2c49c814b0d02) (w 0x1b5c04986c7027e 0xdcc0cd86c903ea 0x1b342cc86d301ba 0x3e0458663001e))) (q (q (w 0x1f12045c2450005 0x30c515409381e6 0x4e616e89e681bb 0xffa09fc0010d4d) (w 0x3b4001414b856a 0x386070800281db 0x586194844d0d65 0x1d2a0cdc2290005)) (q (w 0x2020f0c783029a 0x75c346874701fa 0x78435681830316 0x206000814d0ae6) (w 0x4fc0a686ad0325 0x20600085730102 0x83a01bc4ad006d 0xa09fc23b0b32)))))) (q (q (q (q (q (w 0x8fc001417382e6 0x7d6121800283c3 0xa105c2410005 0x8f400140e981d2) (w 0x36606c8002841f 0xa072c0e50005 0x150c00142298a7a 0x8fe2a48002847b)) (q (w 0xa120c5470005 0x1ffc001417d82fa 0x91646080028487 0xa13cc8a50005) (w 0x2394001429d91a2 0xbe63d6800285a3 0xa17dc7b50005 0xd3c001433d8b92))) (q (q (w 0xd165178002867f 0xa1a7c9590005 0x1a8c00143579462 0xd6e4af800286b3) (w 0xa1b5c97f0005 0x156400142898512 0xdbe4e4800286db 0xa1b8c9750005)) (q (w 0x8ac52740ef81de 0xeb65198002872b 0xa1e8cad10005 0x28400141238246) (w 0x6760ce80028143 0xa0a4c1490005 0x8ac2e743d38f56 0xcc6198800287af)))) (q (q (q (w 0xa1f6c64b0005 0x212400143f18c46 0x55e0ab800287eb 0xa0c0c22b0301) (w 0x8ac2c443f7894e 0x5fe0bf800287f7 0xa1ffc5750005 0x73c00142998532)) (q (w 0x76e0ed8002839f 0xa0ecc1d90005 0x7540014145828a 0x52e115814a83ab) (w 0x2912001c0370005 0x1d2201bc2a70ff2 0x51a115c74f0052 0x1c543eb80f502c6))) (q (q (w 0x6da0a3c79d105e 0xe544e642a78422 0x30c067808a872b 0x10542ce80628117) (w 0x65c160875680c7 0x145c34780f9049a 0x18c399858f0772 0x1d642c880c106a6)) (q (w 0x1d0c357808b0e86 0x18e20c81fb0b3a 0x7b2045c207098d 0x7b2060c59d0e1a) (w 0x7b6031859d0d5e 0x96413b847703f5 0x1abc03180c103da 0x672031c5910e86))))) (q (q (q (q (w 0x6e41fd40c18d5e 0x18c06086fb043a 0x5f418c40c18d5e 0x6e6120846f0916) (w 0xa5c0dc84db0ea9 0x6e626c806302a2 0xef40f6c0c30679 0x24c40c887570372)) (q (w 0x73449c825d1496 0x18c0a886af0396 0x30436587430df6 0xe8c06686328397) (w 0x2cc0dc83b7077a 0x72c3a187130eb2 0x6443ab818903ce 0x2ce06086cb0df6))) (q (q (w 0x13c0a381f90771 0x1d0c03181510166 0x1b2c0c485eb0b5e 0x79c3ac86fb0182) (w 0x7b41dc40b38396 0x2cc41782490a2e 0x2ce3a186fb0d5e 0x30c124804f0679)) (q (w 0x1d6405988510fa2 0x1bec03181510d5e 0x13e06086cb0e86 0x1abc19e80c31135) (w 0x13c03181510e86 0x12dc49b86328167 0x20bc38a80d10192 0x1d6402780b3043a)))) (q (q (q (w 0x1bec03181510e26 0x13e06086cb0e86 0x147c0c387e7090d 0x57426c850905fe) (w 0xe0c18a81b5052e 0x19445d82a70e4a 0x69417985570422 0x102c20e82d680c7)) (q (w 0xffc55b83c880cb 0x273431540b38752 0xf1c1e482bf0756 0x63c04540c18a8a) (w 0xc742ec85b102de 0x159c27086a50be2 0x27d42bd857f018a 0x1044209875f0ce2))) (q (q (w 0x18d416b83530182 0x13c389875908e6 0x87411980230186 0x292011c6fb0e2a) (w 0x1d54438875f0b3a 0xbcc011808b809e 0x8c05683268047 0x22a011c04f0d5e)) (q (w 0x8c20180b30a8a 0x8e17986fb009e 0x16745138a3b05ad 0x2961c482ec8117) (w 0xd2059c3f90235 0x112423280a514fa 0xb8c29481ac8183 0x12cc46287ee819b))))))) (q (q (q (q (q (q (w 0x14bc1f182df09f6 0x46e171855507c2 0x136c2718acf0365 0x11bc2a8805682df) (w 0x6b61d3891a80af 0x14bc07381810915 0x2920c0c3c5078e 0xd20d9cab3112e)) (q (w 0xd653e84430b32 0x1f1c28d85990611 0xd416b41b9874e 0x6e60dc803588c2) (w 0x2dc185804d0031 0x6e44ae82e30366 0xabc0dd87c70a36 0xd61d38035071e))) (q (q (w 0x100c00b810507d1 0xaa00bc035081e 0xae1e0830b14f6 0xac1e582b70549) (w 0x17cc1f4844701e2 0xe9c00a82d7014a 0x5c01a840f0806 0x2040428730802f)) (q (w 0x1a4015c59d0e86 0x146c29381f4806b 0x9cc08f8134810b 0x47e0c78250816f) (w 0x112411d83410f6d 0x63e03789ca826b 0x6ce06f80d70641 0x6e619386af0159)))) (q (q (q (w 0x1d0a0ddc0e91399 0x165c3ae41cb89d2 0x224c0e58732839b 0xc4c3aa81cd0f76) (w 0x26c43af41cb8eba 0x1d742a5875d0396 0x1d7411487fa8397 0x1d5c0e586cb1486)) (q (w 0x72e37d875d0052 0x1d542c989330ebd 0x574283817d0506 0x1e720e6c319041e) (w 0x7360e681ed9402 0x64c0fcc4eb1509 0x1d0c06783fb0fae 0x8a6338821d0d5e))) (q (q (w 0x1d7a119c1411079 0x64e35781931456 0x9943af81f9046d 0x87433881930e2a) (w 0x30c18c80e901c6 0x62c3af4193839a 0x1d643658a85028e 0x51e3eb868f0d5e)) (q (w 0x51c109843b037d 0x35c0ae882f030e 0x30c18c82290fae 0x4a20a3c193039a) (w 0x145c041824b0276 0xee41ec85e1015e 0x115c1b983850ca2 0x364338814108b6))))) (q (q (q (q (w 0x13c3a9814701c2 0x73406181930e86 0x7b2041c68f0d5e 0x9640568129956e) (w 0x20ba041c6af0106 0x81c284813b83fe 0x38c5158670828f 0x20c37d41938186)) (q (w 0x7b60718118839b 0xc2c17086270229 0x5415a84f10922 0x199c132870883f3) (w 0x12ac0fc820483ff 0xe9c15a83110616 0x7e627880150922 0xcea102c3410851))) (q (q (w 0x8a62788015077e 0x8d436e8515012d 0x19cc3b282651552 0x882126c6cd0ec6) (w 0x57c0b18515012e 0x74a04bc239046a 0xed412a415f840e 0xccc1c5800c83a7)) (q (w 0xed410887df0c7a 0x1e2c0af81d30a16 0x99412e82630ce2 0x198c1b9839d012e) (w 0x93449283230cee 0x50434e422186e6 0x88433e876b08b6 0xa4c06184ab007a)))) (q (q (q (w 0x2ac4516814b0bca 0xe9c01d82b50452 0x540fc82bd06e6 0x320a5c4f10752) (w 0x1f04186834306c2 0x14bc15a85450972 0x13c400a84910752 0x6042b5422183f2)) (q (w 0x151400682e90686 0x1c12006c3a90a56 0x84428541818a4a 0x8a60a686cb0ca2) (w 0x341b283630301 0x13c40fc82b50296 0x284102400d8442 0x341a281b9029a))) (q (q (w 0xea41d381f9057a 0x3627880150a66 0x136404b82591279 0x53410682290d96) (w 0xd04492839b0c4a 0xc8c3af409786e6 0x74c285414b8ce2 0xe41c2821102be)) (q (w 0x97433b86630c7a 0x19f201cc0ab0646 0xe601c865d13a2 0xe40c0c24d0ed5) (w 0xc2c17082e90296 0xb6201cc03d012e 0xad417e840f0c0e 0x13c400c806f13c2)))))) (q (q (q (q (q (w 0x25e2a2800d065a 0x2520dcc38b122d 0xc5a02ac30b00aa 0x98c33b866302be) (w 0x1a74055832304ba 0xdcc22d8455086e 0x52c0c0857900aa 0xe404e81b905d2)) (q (w 0x1bc01e80c30076 0x1562558a228073 0xc2c17483f30409 0x41c172813907c6) (w 0xe601c809d80de 0xd0402c880d0735 0x5e4343830d0c4a 0x46413c80390972))) (q (q (w 0x25c04e806f00aa 0x151419684f10032 0xad400681ed13c2 0xe60cd8534801b) (w 0xf5202ac4ab00ad 0x10d427a82d51112 0x25e1ce83ba80af 0x272a04ec3770a05)) (q (w 0x11c3ce40ab80d6 0xbc2c74047905e 0xde06880368233 0xecc09cc001009d) (w 0x57e2ce83cc8297 0x57c034814b0055 0x16142b7808a82bf 0x17d4015859d0a82)))) (q (q (q (w 0x176c0af80690296 0xd94250402b802a 0x41c3e5873e80d3 0x52e57085ea8117) (w 0x57e18f83290849 0xa3c33082e513ad 0xfc416882f9002e 0xa741fa83ad001a)) (q (w 0x8fc1434179874e 0x7340bc83a701d2 0x9bc059835682f3 0x8fc1fa834f051e) (w 0x2ce074829d0512 0x6ec05982bf02f1 0xd620bcc1cd053a 0x71c00741818b2e))) (q (q (w 0x71e07281148373 0x215442080630ec1 0xa640c0876904b2 0x21438687350ca6) (w 0x91403c8073001e 0x240e381f3005a 0x5e40e6874501ca 0x2e00580e5067a)) (q (w 0x83a042c36f0031 0x1c34105418184de 0x2c04241c7847a 0xd3449e400b839a) (w 0x21611e870d05f6 0x90414c83710ec1 0x5143b041d3847a 0x54e1408152828b))))) (q (q (q (q (w 0x14cc02d858d07d5 0x5cc1f683d11016 0x54c14181d30306 0x1cd4083801100da) (w 0x30c2c7405b8b2a 0x86c3b281d30416 0x6442da82cb0492 0x1cd401e805b001e)) (q (w 0x174153405b8b2a 0x41c055810b0ca6 0x1d840be81828157 0x57405580c31132) (w 0x2ae00885950e6a 0x41c12087f303c1 0x2ac0a282eb0aaa 0x165439a805b0ec6))) (q (q (w 0x54c0df40ab8e8a 0x22620a2c19f0022 0x1d84061814502ba 0x3c03680030216) (w 0x41c02d87630156 0x1bf43a285950e6a 0x2b40e681790016 0x29ea001c00b0022)) (q (w 0x41c00181130892 0x722001c1cd0016 0x226c42b857f004a 0x48c39b817f04b2) (w 0x2cc06c86010e62 0x1ac03980190eb6 0x1cec336893911d2 0x4141d789008017)))) (q (q (q (w 0x212c00c8455058e 0x1ac039801186fe 0x116a02dc55300ba 0x2c02d885d14d6) (w 0x7340e7800f03aa 0x226c3a3400b8006 0x78c31986b902ce 0x24b42bd857f0ad2)) (q (w 0x83c0fa82590482 0x2c406c819b0166 0x5742b9803b0012 0x15fc2b4816e8013) (w 0x91412c892d0af6 0x6200dc5730036 0x6d40c4801b0012 0x26007805d036e))) (q (q (w 0x6e22b842f14f5 0x6a02dc0e10301 0x16c004806b14d6 0x17400781b702ba) (w 0x2600181cd0016 0x16c3238a670ccd 0x42005c02d00e6 0x17437b800b0aa6)) (q (w 0x1bdc1b886fe8017 0xf4c29989008023 0x199c07080a108aa 0x199a00dc38114ce) (w 0x4400d8a6704de 0x14437b86f90c8e 0x2c08381bb00d6 0x1e41b7862e8017)))))))) (q (q (q (q (q (q (w 0x734004800b00de 0xa8c3a340098006 0x62005c64f11ae 0x7340828107067e) (w 0x6e36a83e28023 0x1f9400d405185c6 0x39406c80510ef2 0x44406811114d6)) (q (w 0x2400181cd0486 0xf7c0a0868a8023 0x4421784571346 0x394317401b8006) (w 0x81c100405181b2 0x11542f5835f06ba 0xa841d183750b5a 0x97c1de83b90b1e))) (q (q (w 0xf4333889b04ce 0x38406187030076 0x14602886f70006 0xb1c17589150e71) (w 0xa2a02dc55307d6 0x10e42e281030cd2 0xa844d1858f000a 0xec01e810700b6)) (q (w 0x144c1ce83bd0992 0x640f383b90746 0xee4287857b039a 0x30c028800310a2) (w 0x1a32002c0d901ca 0x1cc41bf845b0282 0x6c00280e90f9e 0x454008800f0006)))) (q (q (q (w 0x62c21f40038012 0x139c2c9856d010a 0xc14c823d0e1a 0x160b981828007) (w 0x83a004c0150159 0x1600a8009000a 0x64008c1071429 0x73400280e501b2)) (q (w 0x41c35d40038006 0x40014005820a 0x409187468037 0x9040e382990662) (w 0x1a4a01ec0030416 0x48c3b0867507fa 0x7c405b405182fa 0xf40cd820f0632))) (q (q (w 0x2860c581d880b7 0xc18c805b00a1 0x148c0508299067a 0xf61078155007a) (w 0x1bf4342845d0c8d 0x1d1421b868c80a3 0x454016801880b7 0xfd4356402d939a)) (q (w 0x26004803c8143 0x17408980f3049d 0x3c46b8191037a 0x1be42cc814902e2) (w 0x40400480e90002 0xff43a2403d8006 0x2ae07480010f9e 0x3a4055801b0d19))))) (q (q (q (q (w 0x2401e80ab8006 0x1b6036800e807b 0x119a056c1db03bd 0x2b41ad40b1858a) (w 0x2407487490142 0x136c47840ad807a 0x5c43a380b111ae 0x2b4007859900aa)) (q (w 0x28401a82990226 0xd6c173806f0df2 0xf400480e90e92 0xd40558008806b) (w 0x16c22a40358036 0x5c202ac74506fe 0x1f6c02a80a10b32 0x24074801b006a))) (q (q (w 0x204c392405b8006 0x67400788d700c6 0x15402d864f0aa2 0xd43ed80810532) (w 0x1be4001822b0142 0x3a400d803d0e92 0x2643680038012 0x1d8c4d184370d29)) (q (w 0x19dc17981b10602 0xa43bc85970012 0x3c53b876c8037 0x6c39c8387096a) (w 0x6e2cb80290006 0x1eec0d883d70771 0x165c00180290ef2 0xc52186f6806b)))) (q (q (q (w 0x6c1cf8035001e 0x8740c88350807b 0x156061800f0006 0x16e02a88390afd) (w 0x15441c894b0dfd 0x6c001805b0462 0xd401e8597096a 0xd61cf83b9073e)) (q (w 0x1a14113869703b9 0x10c421a87a30192 0xc3c48295086e 0xf601a801b073e) (w 0x15610e8a49001d 0x1de419781b10ce9 0x16e2a585970052 0x152031ca470d25))) (q (q (w 0x18c07e8a4700b6 0x6c402a40638006 0xc348867301fa 0x1bc4d5806280df) (w 0x18e2cb80290ef2 0xa43bc85f70601 0xd4031801a80df 0x199a00dc03d0012)) (q (w 0x6c37e806f0c36 0xd4179803d0012 0x2601487790b2e 0x170a00dc5970f75) (w 0xa43bc85970362 0xc10e85730766 0x165413e8018806b 0x6c01a403d9166)))))) (q (q (q (q (q (w 0x640d989708037 0xa43bc88b30b2a 0x2b5c2be8674806b 0x19dc30b876c80c7) (w 0x246c16b803500c6 0x165c3fd816d0a42 0x153c014800303d6 0xd62ab80090396)) (q (w 0x153c01a859705ed 0x3c2ab80090396 0xc1c13e401b8036 0x2b5c37f4035820a) (w 0x1c0437b87bd096a 0x155c2cb801b0006 0x16c17b401b8052 0x72c2a784e90b2e))) (q (q (w 0x6c17985570012 0x26a004c0030afa 0x156c00dc0af06ce 0x29a02dc073042e) (w 0x28fc384401b8036 0x14e43ba8003001e 0x40e585370ff6 0x27aa031c0090aae)) (q (w 0x7f400c81150346 0x1de417b80110bee 0x14842cb8561006a 0x72c2a785370ff6) (w 0xa42ab80090002 0x22cc067867c8023 0x16543dd801900c6 0x158429080350022)))) (q (q (q (w 0xa400185970ff6 0x40e585370a9e 0x56a004c5570012 0x542008c0090a6e) (w 0x1602008c011135e 0x26dc00840358e42 0x15407e868c8023 0x1be4115827f0006)) (q (w 0x165c3f081cb0012 0x19ba02ac5570a72 0xa43bc81b10926 0x4426d8ad5001e) (w 0x8ac02a87470006 0x262cb80090aae 0x4637f800d0ded 0x22014c2650afd))) (q (q (w 0x70c0074009935e 0x286c05c85f280ab 0x160a031c2e5074e 0x5342c8406f8ada) (w 0x113c16b40738df6 0x103405a4081889a 0x11c2c7409b8842 0x112409240a1851a)) (q (w 0x2b62a9816c8157 0xb6a058c0eb0319 0x154c0b040b38aa2 0x2de227811a816b) (w 0x16a05cc01501a5 0x3445224007800e 0x34e255822480b7 0xd206cc54104d1))))) (q (q (q (w 0x58c0a740358a82 0x3ae270883a81cb 0x3a070c1ab01c1 0x85400740fd8426) (w 0x40e10c800e8203 0x3a088c4ad001d 0x12cc007411b8972 0x1ee03d800e8247)) (q (w 0x3a03fc07f001d 0x1c4007407780ee 0x4960cf800e80e3 0x3a0a2c175001d) (w 0x704007414982f6 0x5460df800e829f 0x682007c1c5001d 0x69425f4153834a))) (w 0x2ab 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,52),(2,1117010915222388856),(3,95117487734917),(4,249),(5,68916593786108188136472617),(6,15369674953),(7,1044931881714384936),(8,117104699834422),(9,139103053660317),(10,163),(11,123709488275657),(12,9798992004),(13,792713258406576262),(17,1013427569674494012),(20,68726724927517),(21,16980385847),(22,11074175122),(23,14647097636781151133702),(25,66498779337645890406162580),(26,77380587633862830148198610),(27,55531041890309),(28,75566940623001156504936500),(29,67),(30,118210990153864),(31,126457260597391),(33,262463237633904823839481896966),(34,30239925592105),(35,3691421703),(36,56631425687559),(39,123709421158486),(40,15033565238),(41,13825794191),(42,1044926384022028328),(43,56631359103055),(45,454910295165779973),(47,15053020599038238785567),(49,76472749413385053704609954),(50,121510330744989),(51,31133049948873632766033936),(52,9076843046387410673871),(54,9195020328),(55,1153060609204003004),(56,110510113611816),(57,16980295734),(58,923348437818286213),(59,9195003944),(61,9731907624),(63,13490004008),(64,14967038156),(65,14362001463),(66,16980222004),(69,9150584977883774517320),(71,14698602646),(73,1040449725517078551),(74,8154397711225463095432),(75,116004181540884),(76,68726255288380),(77,1139532215585316918),(78,60480387932233),(80,262469283369920146243295027230),(81,13503503106795610161193),(82,123709689569481),(84,7674773355910401163398),(85,123710025072726),(86,140752925188311),(88,981901830580838533),(89,1153060608331669711),(90,126458535796936),(91,127008023109833),(92,127008492937348),(93,10133889074),(94,68726255165485),(95,68724845813801),(96,140752589611209),(99,2150158272886700134587967415427078),(102,1040449725382860996),(105,76171329687287030701695109),(106,3099179116718851145732),(108,1153060608331669717),(110,671105067646361629),(112,5792948744214458990647),(114,2150150837085366486082543937691666),(116,14295408692),(117,97927603565741934310375473),(118,117108525670452),(119,7859209280796557885492),(120,134705074331846),(125,2535571091334512887541831674511366),(126,11879686184),(127,391843407506776071),(128,97318390079528),(129,11879456808),(132,954810955395948597),(136,128108608659496),(140,982956430863109539381197053958),(141,128108474212392),(142,70126110207823587592184006),(143,247725470047789063),(145,128108608430120),(146,127004801294376),(147,117107988676740),(148,4026982453),(149,463909248217456662),(150,123315045764147695556632642),(151,3726625148993387438100),(152,117111747322013),(154,15101255885),(156,123709421158485),(157,61026586763311),(158,1139534415213011078),(159,15101255887),(161,127008023134343),(162,125905692565544),(163,360318210316558377),(164,125905155432488),(165,122106119953543011462660140),(166,16980287575),(167,1044931881714614312),(168,792724804889280552),(169,11208278057),(170,1117020816129425449),(171,990909030104334388),(172,563005483322351657),(175,1008927826794635420),(187,544759813907196506535418372228),(193,1409186),(194,8389091381),(197,16980418722),(199,118210990080135),(201,64685390333463130842521653),(204,262460819745340580137078677510),(205,12013690932),(209,15436406918),(211,1153045214564884637),(212,56629546852399),(214,118211795869897),(215,905309846831792274),(220,1044931881580167208),(230,1753174),(232,123709488275606),(238,262470492295739760873408970758),(242,436889300727308295),(244,17181286565),(247,5111771402567171170161966808481940),(251,77380587534779238151594132),(253,117661972529180),(255,1134992872098414645),(258,9298167940976811319452),(260,126458200227942),(262,139103657705574),(271,32989308690452),(273,139103255052384),(278,495452590436704303),(279,30240126918697),(281,53331213148189),(285,15101255888),(287,16443416628),(291,56631425949743),(297,1098998719897116820),(298,37782953658532082238308398),(299,549472143847890970),(309,959379983817744517),(310,436893148011470879),(312,140752589652113),(317,436889299720773663),(318,1204360),(322,14295416966),(326,3173222816886496149525),(328,67625804152854),(333,1108007568553951379),(340,9445633789029729763344),(341,252563948965760251819355848708),(342,97926681115942210632744964),(353,74357498236005667703390343),(363,14631420108),(372,139103053717710),(375,1035941177416278150),(376,2150183033198864486649485104529412),(378,123710025089228),(380,959382182840803380),(386,14295474312),(394,9150684064767996665873),(396,172),(397,12684902557),(398,15053020595190753755202),(401,68723033743380),(402,97927603565741934780162118),(405,454910297112125460),(406,1098995421161267333),(410,53331682910237),(411,1153060607257886927),(419,1153060606586691772),(420,454892702778335252),(421,1024107),(426,140752589553871),(436,1108003719927685270),(437,968391031362986036),(438,66498779337645338905329716),(445,53331481927712),(458,116558702633013),(459,463924641380319239),(466,270246217769000979),(472,74357940935342691024519315),(481,53332421566537),(483,120960574849172),(497,122060220711062),(503,8412201745201760739369),(507,117111142899764),(510,53332152672285),(512,37782732189504161410514973),(527,55531042054180),(542,436889300727308305),(556,53332152672273),(558,6509813777),(559,9076798001587258450003),(566,77380587498711402630520873),(568,15436906723),(571,382838957366747165),(578,25995041315934176456908806),(585,68726255165469),(586,932341889620869256),(593,33551491928950896100589612),(600,15101255827),(603,562979093835259945),(618,119688268305291162239385660),(628,68726255427657),(631,5460483971288075116553),(664,30225949719762040749342724),(685,95117487751301),(687,17614299395583884019244364937715302404),(690,68725181620297),(702,68725181423645),(711,3911092592480604028934),(712,14363033654),(717,1098995421161300116),(722,7181443145),(723,1787965337157812228),(724,46732801245204),(726,1823994134176776196),(728,1842008532686258180),(730,56629546901545),(733,1153045213960839369),(736,702608274738290709),(739,139104663568468),(745,8486204891529061244949),(746,1108007568553976006),(749,16980091042),(753,139104597278882),(754,120960574849181),(756,1783483730447679532),(757,1819512527466643500),(758,1842030525603495980),(760,14942340130748496445506),(767,46733271146516),(768,3252549),(774,1031444175731146949),(776,1008923424519667808),(778,14610298737421724516418),(779,563005482315620381),(780,9445872502903282450527),(781,140749300842653),(782,123151745474613),(783,77380587534779238151594005),(784,59380406591561),(787,959380530956247174),(790,454892702778236933),(793,2150098843603716459575852614696964),(794,1031448024021835924),(795,1008886589873487968),(804,1139532216055480416),(816,1008924524165496928),(828,1040457422434017446),(831,123709488251015),(844,139103590678624),(850,4612240021110173220910),(866,69218862368687170989236274),(874,14966071328),(889,53331683303455),(890,1117012568181407864),(906,32989040254996),(913,14647106643980540108804),(917,1153060607593439420),(919,563005482785480745),(926,2150098843603716500109898662690820),(934,139100904931356),(960,851249055828189225),(969,15101296848),(970,118211594543302),(971,463909248217432086),(972,8117549263472565567628),(974,3691421718),(975,47832447229983),(978,122060220809366),(980,37782953604482289237344285),(984,139104597278908),(988,17247993976),(991,382836208453361669),(1003,30240126828564),(1007,262470492037476332793191841836),(1010,7933005284632488460420),(1014,1044947826982305928),(1027,959379434061930644),(1028,110510986133649),(1030,13490110609),(1035,10537205893),(1036,8560320698775009263749),(1038,1153060609338491102),(1043,11990861078954968186946),(1044,68726255132717),(1047,3691421734),(1051,46734747541533),(1052,125352715067446),(1055,53332622434321),(1057,1026930674592751688),(1059,1026930671908069430),(1061,53331213467656),(1062,53331213467716),(1064,68726725189652),(1066,8389287996),(1071,30240126844950),(1077,139102651064477),(1080,8389435452),(1082,5704417299),(1083,53332622434333),(1085,1108007568553975958),(1088,5704687635),(1090,1098996520874180756),(1095,463901001746030614),(1096,53331213451272),(1117,40136737955848),(1132,463918595878494230),(1133,10133889077),(1134,60480052568102),(1155,53332421115935),(1156,876592),(1165,118211594543305),(1169,6510190624),(1172,68726255534148),(1177,8389435428),(1180,8389091357),(1183,1040453574143418569),(1185,8389009453),(1188,56631627227183),(1189,59380540940324),(1190,32040260844939413081341956),(1200,623995532539951397781544075412),(1202,8389353532),(1205,73752887671172173986431108),(1211,68726255427652),(1217,1040453574143320214),(1223,9445872502903752286414),(1229,436893149621911583),(1230,14698602694),(1233,6510329929),(1234,127008023060627),(1235,122602056712224),(1241,53332622778400),(1247,14295302277),(1248,609136020496080754009288392838),(1249,56631426146377),(1250,14429520007),(1256,6509797393),(1259,1108003720128938134),(1262,68726389776452),(1265,55531042054164),(1266,1098999269653364869),(1270,436900845800644625),(1271,1116979029250982008),(1274,68723033915437),(1279,139104060407965),(1285,127008023134415),(1288,1108007568553951367),(1291,9445859000901500125390),(1293,1139528917520589001),(1301,562980193548083220),(1306,14966071369),(1310,623995532539951397781544075397),(1311,454893802491289620),(1313,56628540252201),(1318,6644473876),(1333,85771571437601),(1339,68726255165481),(1351,1008926177124515936),(1363,562996686692458525),(1368,120960574890117),(1378,118211795378312),(1388,14295474326),(1392,68726724976693),(1394,8389607501),(1403,117108055801989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x26fa04ec4f50139 0x1b4089415b80ee 0x59e03689c482c3 0x18da0b6c99d151d) (w 0x2a3a0b7c36b07ee 0x8fc076880704a6 0x2674205817681db 0x2a3a0b8c1ad04d6)) (q (w 0x5c63588171035a 0x4ca0b9c0590219 0x6408b86b10636 0x1794135830302e6) (w 0x38c4038a8f0816 0x4ce12c813282e7 0x45c09980990ec1 0x1d844ee87628133))) (q (q (w 0x48c09284a4822f 0x18dc3b0811714ee 0x179414b81730132 0x102c129851b0a3e) (w 0x88c3b580ed151e 0x34071880702e2 0x1dc08a409984d6 0x3cc09586fc822f)) (q (w 0x2a3c3ca8369058e 0x1d141d38763016a 0xf1a095c7530aa6 0x1922099c41d0576) (w 0x15042c987b1066e 0xe9c12c82650ed6 0x5ce2c980d882e3 0x258415f8661011d)))) (q (q (q (w 0x1cbc3b08545110a 0x19cc0b881730ed6 0x23e1d381430c22 0x1d820b9c07715ed) (w 0x27044eb41758a8a 0x11bc0a4881882ef 0xf6c08941798222 0x99438a86fc82f7)) (q (w 0x19cc3a280cf0ed6 0x814185417d8006 0x2a3c50d82af02ae 0x5fe0d683a7133a) (w 0x258417184710761 0x3bc00686490336 0x5fc172836d0fca 0x154c358823f05f2))) (q (q (w 0x5b2077c1ad074e 0x5b60d682af0606 0x5bc172804d13ad 0x1362a980ef02da) (w 0x5da077c2bf1109 0x68c02a416d874e 0x27604e861480ab 0xa003c087000d)) (q (w 0x65441740878c3a 0x1f5a0b7c7630006 0x392012c027004a 0x9e3eb871504ba) (w 0x1d4a072c25d043d 0x26741114177810e 0x214049879c82ff 0x5fc547806f0a42))))) (q (q (q (q (w 0x176c11180b305c6 0x4c0fb406f8d62 0xef406180cf0ce6 0x1d12042c761053e) (w 0x176c059808501b2 0x21611186990d62 0x24e0b280cf0b51 0x3663b68a430dfd)) (q (w 0x169c2f4813b0459 0x5a42ff887504b6 0x11ac10e87d700b6 0x3cc42f405b819e) (w 0x54400c818702e6 0x59420f413b958a 0xae01586f882e7 0x5fe056813505ad))) (q (q (w 0x2e41cc80070305 0x5409f823b026a 0x4fc0bf41818892 0x4fc05a82d682ff) (w 0x100c0524135826a 0xbd2052c46508c6 0x2962dd80a50896 0x1b603680770031)) (q (w 0x7c424a8053014d 0x1ec08081b9001e 0x14e2d2873a801f 0x270a03bc3750de5) (w 0x3f418c40a7949a 0x164c09fc61b0203 0xdfc19a86668307 0x540c186fd0d0a)))) (q (q (q (w 0x19ca0c6c6f70e12 0x61c0a7419184f6 0x12f441780fd029f 0x542ab818b0632) (w 0x1f5c0ae819b8006 0x60c0018191019e 0x270c0ee4191802a 0xe8c1d083bd072e)) (q (w 0x197c41b80cf0a26 0xc10e81910d2e 0x17b20c8c0150306 0x144c12d8261048e) (w 0x20dc0a0847700be 0x1cd439d868b0cda 0xc0c6803b0322 0x19da02fc0150306))) (q (q (w 0x1d8c39c86950466 0x17e00a818300be 0x1d040c8c27b0d39 0xc0c6805f0ed6) (w 0x27d412e85ec80bf 0x145428684f70af6 0xbfc020849b093a 0x185418e811905a6)) (q (w 0x268c2b280770866 0xc01d86fd06fe 0x1a1437b87010e06 0x3e40cb87968083) (w 0x3ec04e40f985a6 0x259438a80c9005e 0x29c2c7409d843a 0x9740b785e9005e)))))) (q (q (q (q (q (w 0x9ec3b2809d04c6 0xc07c803b0aca 0xa3405380a0805f 0xbc34883cf00a6) (w 0x42a017c0410006 0x1174326807b11b6 0x1cd433680e10d16 0x27600180410afa)) (q (w 0xbc3b1827b0d29 0xc02f8041013a 0x1062cc817e805f 0xc62017c135005d) (w 0x17e2c9819b03d2 0x224400f801d0fad 0x3942f4401d804a 0x3d40ca85a701aa))) (q (q (w 0xc643ce882f03ae 0x7e090868d01f2 0x1d4438784010cdd 0x17c3a8801d003e) (w 0x1d14387874b0df2 0xc01787490e62 0x20c2c8401f826a 0x17e00f8001005f)) (q (w 0x1be403384590d19 0x1d243a1874506fe 0x17e00f805f0e62 0x7ea04ec599027d) (w 0x5437c809d0802 0x401587510e1e 0x7c02f8209009e 0xde44cd401f8006)))) (q (q (q (w 0x5740c3815080bf 0x1dbc4a588dd0406 0x28626484cb1212 0xf2053c1050031) (w 0x540c540e580fe 0x5ec14d87e481f3 0x10bc188830f0572 0x5422d845706e6)) (q (w 0x7c03f811b0aa6 0x6c018801881f7 0xe5408a827d0206 0x5f407d801b94d6) (w 0x7c03f80e501f2 0x186207dc001005e 0xe7422b85931236 0x15f441b81410e12))) (q (q (w 0x42e33386fd0d0a 0xe5c2d380f50495 0x17c01b846b0c2a 0x87432f8675120e) (w 0x128c22f40379246 0x96c13083a1085e 0xdc23b883708ae 0x2842a9801b1246)) (q (w 0x16a00dc01f00fe 0x19cc3b0846b072e 0x284085821d0036 0x39403f80fb0076) (w 0x11c4a6401b803e 0x21dc3eb843902d6 0x1db434a85d30cee 0x6c3b187770e02))))) (q (q (q (q (w 0xbc07d801f01ca 0x5fc027401b8002 0x6e00d85990002 0xbe0dc81450631) (w 0xde499823110a1 0xba00dc01b0005 0x7c08d807f0202 0x45406e866e805f)) (q (w 0x1d4400a807f013a 0xae00f801b0056 0x2b842f487230495 0x24a426d80bd004a) (w 0x3940c187430ea2 0x874387874b002a 0xbc3a3846b048e 0x7e00d8749003e))) (q (q (w 0x185412d83a50b4d 0x17c49189070fbe 0x10c0b4868d0282 0xe5c00f866f0c5a) (w 0x1c3c3a5821d048e 0x1d24017874708d6 0x6c37c801b0e8a 0xc00d86f90056)) (q (w 0x2dc3f682d68037 0xb8c091807f133a 0x60c2e083bc803f 0x62c00a88470e12) (w 0x1bfa012c0150e12 0xae37b88390c42 0x44418c800f00a1 0x3e012802b0036)))) (q (q (q (w 0xe8c07a832b0d25 0xdfc15540258192 0x94015c03b003a 0x9641780470f3a) (w 0x176c33689d10551 0xbe3a085930306 0x644247818b0049 0xbc00a801b001e)) (q (w 0x21d40154025802a 0x9ec4178047090a 0xae1e7801b091e 0x20bc07e8145029d) (w 0xac007402f8632 0xbe088802e8057 0x1cdc421803710e1 0x6c012802b005e))) (q (q (w 0x164c0424025801e 0x13a401787608057 0x9439a802b0ed6 0x6c00f801b001e) (w 0x20a012c591001f 0x3e00780250002 0x4e4012c01f0301 0x3e001801b001e)) (q (w 0x7c398827b0d19 0x3c00d86f90e8a 0x3c08486f8805f 0xbe007802f0e86) (w 0x9601780250035 0x1be401281090e85 0x792007c003001e 0x5cc06c402585a6))))))) (q (q (q (q (q (q (w 0x3c00a86f70316 0xb741b2811c805f 0x263c40e8155063e 0x542ab80378316) (w 0x11e2c98553001e 0x1f41c881550621 0x191c07c804f868e 0x2b416b85930e9a)) (q (w 0x113c43b883f0b26 0x155c0178047085e 0x1db2017c685001e 0x11e521817301f2) (w 0x164c2a98015006d 0x3e413b804e806f 0x20fc16b86770cae 0xdc217844f10ee))) (q (q (w 0x290c34a80470e72 0x155c0178593015a 0xbe0078001039a 0x9403b8433018d) (w 0x1c2401d89a30aca 0xbc37b800f0e06 0xde03e803c804b 0x96012810b00a2)) (q (w 0xf621789a30d15 0x1c042c880250d09 0x1ce401b8656804b 0x15f413d845d0cee) (w 0x3c0178a430efa 0xb1c2da402f804a 0x290c007403787c6 0xbe0178695004a)))) (q (q (q (w 0x940178a430ead 0x1d8a012c00f0002 0x3c01286fd1486 0xda017c041004b) (w 0x4e201bc88f01e6 0x7da012c025005e 0x24c333809b08da 0x3e42c986ff0166)) (q (w 0x3c01280150bb6 0x1a9412e8256805f 0x12c0da820704aa 0x46405180611096) (w 0x4dc2f886150c62 0x159401d80770866 0x1a141bf845b1346 0x1bf4381848f0dee))) (q (q (w 0x3c0178709004a 0xb5c03a80508083 0xb8c4ce80b70172 0x1bfa020c0250082) (w 0x33414b82b112ee 0x115416b86f706e6 0x10bc227844d1346 0x1bf401787090082)) (q (w 0xb3417f402f804a 0xba020c37700c2 0x4c30f404784f6 0x164c39b80b3147e) (w 0x5433685db01f2 0x236c4c1404b801e 0xbc01280470096 0x58c1bf8530808f))))) (q (q (q (q (w 0xef4440826d1246 0x33c0a080930fae 0x1e62027c21d023e 0x37c04880cd0682) (w 0x2dc05c82d70566 0x1d0417189a5133a 0x13c023867d04f6 0x11e0178025001e)) (q (w 0x3c07c81730d25 0x197c21085e280a3 0x267405b80f105ae 0x54028804b05c6) (w 0x3e43494051804a 0x3c028809300b7 0x11e023869d005e 0xde41be812d0abd))) (q (q (w 0x47c13d826d0b62 0xd2c3df821d0076 0x61439e40519102 0x11c25b834b1102) (w 0xbc3df821d0076 0x1bc39a4047801e 0x17a2015c5930056 0xec44085a7030a)) (q (w 0x12dc3df811f045e 0xac3b58691043a 0x94023802b8eca 0x18f2023c02f001e) (w 0xe441a1834113fe 0x12c2c98347019a 0x25a025c0150bb6 0x63c0a182970186)))) (q (q (q (w 0x23417180a90616 0x19743a0807d0722 0x20fc13d804b0cfa 0xbc0078025009e) (w 0x113c22682d7085e 0xa3451f404b808e 0xf3c025869d00b6 0x6ba025c02f001e)) (q (w 0x2694070885f01e6 0x197c1a588810c66 0x1440c289a3007a 0x94025857d096e) (w 0xbc3df821d0076 0xac023842f001e 0xae0078025005e 0xbe2cc80c10301))) (q (q (w 0x40e6802b004a 0xacc16b40018006 0x2dc06680b9133a 0x437c402585c6) (w 0x35400e87308057 0x3cc07a80431306 0x1e740b283490312 0x290c3a38749105e)) (q (w 0x1c3c3a580150316 0x3c346811f0e8a 0xac0008003043a 0x28fc07c8746807b) (w 0x3c00088090186 0x62023c0030056 0x41408383dd00ea 0x193c13d8731008e)))))) (q (q (q (q (q (w 0xc3468745107e 0x204217802b0002 0x114021403d807a 0x9ec3984043843a) (w 0xb5c1c8800a808b 0x2e4078899d01a6 0x1d2401282e3016e 0x1d1a005c751006e)) (q (w 0x33414b82b102b2 0x193c1c88a430e92 0x2c2178081107e 0xf43a88745008a) (w 0x4001802b001e 0x11bc16181528017 0x154c15886790956 0x4005868c804b))) (q (q (w 0xdc01787488017 0x3c000800b0892 0xaa005c0030056 0x2c00087430f3e) (w 0x9a000c0010d1a 0x2e10e80ff01aa 0xf82000c0010005 0x154c50d808100c6)) (q (w 0xc2a007c015074e 0x8143f2801900e2 0xdac0ab83f700ca 0xb5c1578015074e) (w 0x17540b382ee804f 0x452015c5530002 0xf94313810500da 0x541d3855302ce)))) (q (q (q (w 0x1c22015c0010056 0xac43d800f11b6 0x199a01bc0010aa6 0x39401ec8390052) (w 0xb2022c001001a 0x6403f813b01ce 0xdc02281050002 0x21ec1d38a110202)) (q (w 0xb601580010aa6 0x1f942b884710071 0x8fc1b58027001a 0x6b400783e1005a) (w 0xe9c2a9802b002e 0x6200bc0150002 0xba44f24027937e 0x15041d380b91416))) (q (q (w 0x5c0ad80b88057 0x2ec1f240178002 0x87400083a70aa6 0x1bdc21e8646805b) (w 0xb1c18c879d0ab6 0xf94082801901e6 0xfc00b83a71422 0x4ac2a980010baa)) (q (w 0xecc1e782ef063e 0x154c50885d5002e 0xc6201bc001074e 0xc441a0839b000e) (w 0x2ac415b807902aa 0x6401b81ad001a 0x155c1f28a11020a 0x5c00083a70aa6))))) (q (q (q (q (w 0x1d040c88708800f 0xe62a280ee806f 0xb4022ca770dfd 0x39c01c802b006e) (w 0x1c49f80170172 0x29dc3b5402d8002 0x39c01c802d0ec2 0x5c000802b0172)) (q (w 0x1042d64007800e 0x24e43d480c50bd6 0xa613283230052 0x1c22003c0070005) (w 0x1e741d3867f027a 0x400381d101e6 0x39c01c80448057 0xe9c33f84b10032))) (q (q (w 0x5c0158001000e 0x1c0e880f30f3a 0xd2003c0030002 0x15b420d85930316) (w 0x6200bc015074e 0x2b14013402b81ce 0x27b432e802780f6 0x5c3b5869d02ce)) (q (w 0xb5c224842f0002 0xb6003844f089a 0xde56c80b1014d 0x26cc013c02714d5) (w 0x106003842f0002 0x9942cd887102e9 0xdc02086730c22 0x112400083a702ce)))) (q (q (q (w 0x1c227844d05ae 0x3a42cd402d805a 0xb5c020c23f074e 0x4003844f089a) (w 0x28d4003402d805a 0x25401f83e6808b 0x814330808f00d6 0x194c07380e30c22)) (q (w 0x183418a859b078a 0x1dac53b87610a8a 0xe9c2a98557002e 0x113416b804105e6) (w 0x1140168001089e 0x1a016c0070892 0xc8c336403f8daa 0x15142cd80c301c6))) (q (q (w 0xb5c1d38a770e6e 0x4003844f089a 0xdc0134045805a 0x1143a0402782ce) (w 0x113416b8017005a 0x5e0008007089e 0x2a40868089024d 0xe4418582e507ba)) (q (w 0xabc0988a6b00fa 0x113416b8001002e 0xfc0138007089e 0x1c227844d0002) (w 0x113416b80010082 0x21c200bc007089e 0x34339876102e2 0x1cd450d876b0132)))))))) (q (q (q (q (q (q (w 0x113416b8001005a 0x5c0038449089e 0x9c076804c804f 0x113c01680170e6a) (w 0x1e00080070892 0xe9c06d81430031 0xe341c982d6802f 0xb63978772804f)) (q (w 0xf244f28167024d 0xde3a785c7074e 0x176a01fc7810ee5 0x543134041802a) (w 0x5600a809c808b 0x11407c811712d5 0x171c1d3816705d2 0x1dca01bc74f006e))) (q (q (w 0xdc06780f913c6 0xba201bc73f0cf6 0xe9c07c8035066e 0x3e43b940358ada) (w 0x1d3c067812f008b 0x15cc01b87b9006a 0x1201ac73f0cf6 0xe9c0b680b5147a)) (q (w 0x5c0f740378aa6 0xdc0bc8017800a 0x1dca023c3a70a8a 0x59c023804b8926) (w 0x1d3a023c7870cf6 0x19ec1328047154e 0x2842023c0350f0e 0xe9c2a98037134e)))) (q (q (q (w 0x19ec3b4869b0282 0x5c0738038806f 0x5e1d38545006e 0x19ec00b86170ee5) (w 0x1cfc3b4878706fe 0xde2be874e802f 0xd43c38047002e 0xcb400c40178cf6)) (q (w 0x171c1d38167158a 0x1201ac07f0e9e 0x203405781150062 0xdcc1c2865b0206) (w 0x9d4395403180fe 0x285c18c815f1236 0x7c4d3856d0aa6 0xd41d980310f72))) (q (q (w 0x1da433d869b0282 0x1d3a01ac573002e 0x28fc022400f801e 0xd400780cf0e0e) (w 0x1e92007c67b002e 0x5240028019075e 0x1fc179808b00aa 0x12c01889a70236)) (q (w 0xda00cc69b0282 0x6430b8773001a 0x9401640198cf6 0x7c05b899d0dea) (w 0x1e1c132801905c6 0x1da433d8017001e 0x3c0178134801f 0x5c2cc80c0802f))))) (q (q (q (q (w 0x35c036400f801e 0x205a00bc113021e 0x5c082800500da 0x290c3834005801e) (w 0x4ba00bc77b000a 0x2cc3b980130c3e 0x5c020859301f2 0x92200cc74f001e)) (q (w 0xee40b183a30c66 0x61410e89f5046e 0x344064873c803f 0x8744fa8185003e) (w 0x143a7877f0e52 0x151401f401f8f0e 0x282c03283c90066 0x21ac07183a70f0e))) (q (q (w 0xb6002800f002e 0x1cfc0168019003d 0x27ba00cc0050e0e 0x4c0fb872b0286) (w 0x9dc05b80f90b26 0x3e0078019002e 0x1bd40128a770ee5 0x3c3c380b7133a)) (q (w 0x1400b801905c6 0x13d441340058012 0x3e2858509064a 0xaa009c4e10afd) (w 0x584142401781b6 0x7e2cc80a48033 0x9620783930f25 0x1a6c002879f0eb9)))) (q (q (q (w 0x18fa002c0090e0e 0x8343be400984e2 0x2c07b824a8057 0x87400e81470052) (w 0x2e1bf80bf0076 0x252407588290295 0x17c400782f10c02 0x3e17f80210c2a)) (q (w 0x1bea00ec0670331 0x13341f74021800e 0x1cc38440298992 0xbe0038670805b) (w 0xc600280070399 0x1bfc00a81ff10e1 0x40a683cf005a 0xce0188087000a))) (q (q (w 0xd62cc81010505 0xcc01a82590251 0x1292019c031010e 0x5c2a8812500b2) (w 0x112c0348464802f 0xf2420182d70aa2 0x18d408a806d0756 0x151400c8599002e)) (q (w 0x11bc0888031010e 0x5e00280010066 0x1ec14b88bb0cad 0x1db408a86c500ba) (w 0x1ce438a88710186 0x87401a801f04b2 0x5c104802b0e02 0x5e01883cf010e)))))) (q (q (q (q (w 0x87412580f30031 0x10dc4d186f68057 0xac342848f002e 0x1fc182803c802f) (w 0x1c240158017001a 0xac010802b029a 0x40024017800a 0x12400e4017802e)) (q (w 0xa4404f81a90936 0x2b8428589430a1a 0xbfc19c837b15ca 0xdfc02b884d001e) (w 0xb3c381803b0786 0x2362007c0170e02 0x640ff80f310aa 0x1bdc0078177002a))) (q (q (w 0xac1d980170e02 0x3e015802d029a 0x199c00f83fd02ed 0x3c03f83050d0a) (w 0xac37d400f8056 0x1400b801b001e 0x12007c005000e 0x53434e4007800e)) (q (w 0x73200ac0070d1e 0xb400a80070f3e 0x9ec3994015800e 0x5e0038755001a) (w 0x5e00b8a77001d 0x1c0068a770ea9 0x5c3474019801e 0x343494017800e)))) (q (q (q (w 0x3c005801b8d16 0x29dc1d980170f3e 0x34029400b801e 0x2e007800b0052) (w 0xbc09980ab034d 0x8c53b82650eaa 0x64c00c87330b32 0x2c0bb8005001e)) (q (w 0x543cf800d800e 0xc542098008802f 0x155c349865f0a8a 0x6c2cc8005001e) (w 0xec2d384d48013 0x181415682c90026 0x31406584ef0b62 0x28ac13280430186))) (q (q (w 0xec00b801b0012 0x87400680ff0766 0x2c0bb800f14ee 0x541a58015000e) (w 0x10dc4d180108013 0x2400386fb02ee 0x1a1400a800f14ee 0x9c1aa40078012)) (q (w 0x9c4012840305ae 0x151418a86470b32 0x1c53b86ff0022 0x3c2ab80150012) (w 0xc0028001000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1154 u31 31) u151 151),Z2325,Z3635⟩,⟨Z190,(R u96 (R u95 Z1641 95) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3963 u79 79)⟩,⟨(R Z533 u12 12),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2875 56),(R Z4058 u91 91)⟩,⟨Z930,Z2029,Z3205,Z4157⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2375,Z3756⟩,⟨(R Z376 u136 136),Z1727,Z2641,Z3984⟩,⟨Z671,(R u101 Z1890 101),(R u121 Z2933 121),Z4090⟩,⟨(R (R Z983 u87 87) u91 91),(R u57 Z2070 57),Z3317,(R (R Z983 u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1337 u92 92),(R Z2408 u63 63),Z3899⟩,⟨Z455,Z1760,(R Z2696 u120 120),(R Z4018 u91 91)⟩,⟨Z781,(R u101 Z1933 101),(R u121 Z2978 121),Z4112⟩,⟨(R Z1037 u92 92),Z2161,Z3420,(R Z1037 u92 92)⟩⟩,⟨⟨Z151,Z1517,(R (R Z2483 u80 80) u108 108),Z3942⟩,⟨(R u76 Z497 76),Z1798,(R u56 Z2767 56),Z4039⟩,⟨Z896,(R u101 Z1985 101),(R (R Z3103 u92 92) u108 108),Z4133⟩,⟨(R u21 Z1082 21),(R Z2217 u108 108),Z3505,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 Z1192 56),Z2361,Z3644⟩,⟨Z286,(R u37 (R u1 Z1672 1) 37),Z2591,(R Z3968 u79 79)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1865 u108 108),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4063 u91 91)⟩,⟨Z941,Z2042,Z3209,Z941⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1271 121),Z2379,Z3773⟩,⟨(R Z401 u80 80),Z1734,Z2675,Z3992⟩,⟨(R (R Z693 u46 46) u142 142),(R u101 Z1895 101),(R u121 Z2939 121),Z4097⟩,⟨Z992,(R u121 Z2096 121),Z3322,Z992⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u127 Z2414 127),Z3904⟩,⟨Z469,Z1770,(R u37 (R u21 Z2710 21) 37),Z4023⟩,⟨(R (R Z800 u12 12) u32 32),(R u101 Z1937 101),(R u121 Z2982 121),Z4117⟩,⟨(R u21 Z1044 21),(R Z2166 u108 108),Z3469,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1521 u32 32),Z2488,Z3947⟩,⟨(R u76 Z501 76),Z1808,Z2796,Z4043⟩,⟨Z901,(R u101 Z1995 101),(R u57 Z3112 57),Z4138⟩,⟨(R u85 Z1103 85),(R Z2221 u108 108),Z3521,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1201 56),Z2367,Z3661⟩,⟨Z291,(R u101 (R u65 Z1698 65) 101),Z2607,(R Z3972 u79 79)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z1870 u108 108),(R u57 Z2925 57),Z4082⟩,⟨Z945,Z2050,(R u127 Z3293 127),Z945⟩⟩,⟨⟨(R u65 Z66 65),Z1305,Z2383,Z3824⟩,⟨Z406,Z1750,Z2682,Z4000⟩,⟨(R Z719 u80 80),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4103⟩,⟨(R (R Z1012 u52 52) u148 148),(R u121 Z2109 121),Z3327,(R (R Z1012 u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2435,Z3908⟩,⟨Z479,Z1774,(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),(R u127 (R u121 Z3036 121) 127),Z4122⟩,⟨(R u85 Z1061 85),Z2181,Z3488,(R u85 Z1061 85)⟩⟩,⟨⟨Z177,(R u96 Z1539 96),Z2537,Z3951⟩,⟨Z510,Z1817,(R Z2803 u120 120),Z4048⟩,⟨Z908,(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127),Z4143⟩,⟨(R u85 Z1108 85),(R u37 Z2291 37),Z3560,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1225 96),Z2371,Z3670⟩,⟨Z317,Z1723,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3976 u79 79)⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩,⟨Z957,(R Z2060 u120 120),(R u127 (R u96 Z3300 96) 127),Z957⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2391,Z3868⟩,⟨(R u65 Z437 65),Z1754,Z2689,Z4008⟩,⟨Z731,(R u37 Z1911 37),(R u121 Z2974 121),Z4107⟩,⟨Z1016,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3412,Z1016⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨(R u76 Z488 76),Z1788,Z2753,(R Z4034 u91 91)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1969 37),(R Z3099 u108 108),Z4127⟩,⟨(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1544,Z2560,Z3956⟩,⟨Z529,Z1831,(R Z2832 u63 63),(R Z4054 u91 91)⟩,⟨Z924,(R u56 Z2019 56),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4149⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3603,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2356,Z3639⟩,⟨Z247,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2588,(R Z3964 u79 79)⟩,⟨(R Z534 u12 12),Z1848,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4059 u91 91)⟩,⟨Z932,(R u56 Z2030 56),Z3206,Z4158⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1248 57),Z2376,Z3757⟩,⟨(R Z377 u136 136),Z1728,Z2642,(R Z3985 u91 91)⟩,⟨Z677,(R u101 Z1891 101),(R u121 Z2934 121),Z4092⟩,⟨(R (R Z988 u87 87) u91 91),(R u57 Z2074 57),Z3318,(R (R Z988 u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1338 u92 92),Z2409,Z3900⟩,⟨Z459,Z1761,(R Z2698 u120 120),Z4020⟩,⟨Z786,(R u101 Z1934 101),(R u121 Z2979 121),Z4114⟩,⟨(R Z1039 u92 92),Z2162,Z3424,(R Z1039 u92 92)⟩⟩,⟨⟨Z157,Z1518,(R (R Z2484 u80 80) u108 108),Z3943⟩,⟨(R u76 Z498 76),Z1799,(R u56 Z2768 56),Z4040⟩,⟨Z897,(R u101 Z1986 101),(R (R Z3104 u92 92) u108 108),Z4134⟩,⟨(R u21 Z1083 21),(R Z2218 u108 108),Z3506,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1194,Z2362,Z3645⟩,⟨Z287,(R u37 (R u1 Z1677 1) 37),Z2592,(R Z3969 u79 79)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z1866 u108 108),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4079⟩,⟨Z942,Z2044,Z3210,Z942⟩⟩,⟨⟨(R u65 Z63 65),Z1288,Z2380,Z3774⟩,⟨(R Z403 u80 80),Z1735,Z2676,Z3994⟩,⟨(R (R Z695 u46 46) u142 142),(R u101 Z1896 101),(R u121 Z2940 121),Z4098⟩,⟨Z995,(R u121 Z2100 121),Z3323,Z995⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u127 Z2416 127),Z3905⟩,⟨Z476,Z1771,(R u37 (R u21 Z2716 21) 37),Z4024⟩,⟨(R (R Z802 u12 12) u32 32),(R u101 Z1938 101),(R u127 (R u121 Z3026 121) 127),Z4118⟩,⟨(R u21 Z1046 21),(R Z2167 u108 108),Z3470,(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1524 u32 32),(R u57 Z2490 57),Z3948⟩,⟨Z503,Z1811,Z2797,Z4044⟩,⟨Z903,(R u101 Z1996 101),(R Z3129 u63 63),Z4139⟩,⟨(R u85 Z1105 85),Z2222,Z3524,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1219 96),Z2368,Z3663⟩,⟨(R Z296 u69 69),(R u101 (R u65 Z1703 65) 101),Z2610,(R Z3973 u79 79)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u37 Z1873 37),(R u57 Z2926 57),Z4083⟩,⟨Z946,Z2052,(R u127 (R u96 Z3294 96) 127),Z946⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2386,Z3825⟩,⟨(R u1 Z408 1),Z1751,Z2683,Z4002⟩,⟨(R Z720 u80 80),Z1905,(R u121 Z2944 121),Z4104⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2117,Z3328,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1452 21),Z2444,Z3909⟩,⟨(R Z480 u12 12),Z1775,(R u101 (R u85 Z2742 85) 101),Z4028⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,(R u127 (R u121 Z3037 121) 127),Z4124⟩,⟨(R u85 Z1064 85),Z2188,Z3489,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u96 Z1540 96),Z2541,Z3952⟩,⟨Z512,Z1818,Z2806,(R Z4051 u91 91)⟩,⟨Z920,Z2011,Z3158,Z4145⟩,⟨(R u85 Z1109 85),(R u101 Z2304 101),Z3598,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2372,Z3696⟩,⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z1724,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3978 u79 79)⟩,⟨(R (R (R Z668 u69 69) u79 79) u93 93),(R u37 Z1885 37),(R u121 Z2930 121),Z4087⟩,⟨Z959,(R Z2061 u120 120),(R u96 Z3303 96),Z959⟩⟩,⟨⟨Z87,Z1333,Z2395,Z3872⟩,⟨(R u65 Z441 65),Z1755,Z2693,Z4012⟩,⟨Z737,(R u37 Z1912 37),(R u121 Z2975 121),Z4108⟩,⟨Z1022,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415,Z1022⟩⟩,⟨⟨(R u65 Z130 65),Z1506,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3915⟩,⟨(R u76 Z489 76),Z1791,(R u56 Z2764 56),Z4036⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),(R Z3100 u92 92),Z4128⟩,⟨(R u21 Z1078 21),Z2211,Z3496,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1545,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3958⟩,⟨Z530,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u127 Z2849 127),(R Z4055 u91 91)⟩,⟨Z925,Z2022,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4151⟩,⟨(R u21 Z1133 21),(R u101 Z2317 101),Z3604,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1188,Z2358,Z3641⟩,⟨Z284,Z1659,Z2589,(R (R Z3965 u79 79) u91 91)⟩,⟨(R u76 Z542 76),Z1850,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4060 u91 91)⟩,⟨Z934,(R u56 Z2031 56),Z3207,Z4159⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1251 57),Z2377,Z3765⟩,⟨Z398,Z1729,Z2644,(R Z3986 u91 91)⟩,⟨Z683,(R u101 Z1892 101),(R u121 Z2937 121),Z4093⟩,⟨Z989,(R u57 Z2080 57),Z3319,Z989⟩⟩,⟨⟨(R u1 Z101 1),(R Z1340 u92 92),(R u127 Z2411 127),Z3901⟩,⟨Z465,Z1763,(R Z2699 u120 120),Z4021⟩,⟨Z792,(R u101 Z1935 101),(R u121 Z2980 121),Z4115⟩,⟨(R Z1040 u92 92),(R Z2164 u108 108),Z3427,(R Z1040 u92 92)⟩⟩,⟨⟨Z160,Z1519,(R (R Z2486 u80 80) u108 108),Z3944⟩,⟨(R u76 Z499 76),Z1800,Z2770,Z4041⟩,⟨Z898,(R u101 Z1987 101),Z3105,Z4135⟩,⟨(R u21 Z1084 21),(R Z2219 u108 108),Z3517,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1195 56),Z2365,Z3647⟩,⟨Z288,(R u37 (R u1 Z1678 1) 37),Z2593,(R Z3970 u79 79)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z1868 u108 108),(R u57 Z2923 57),Z4080⟩,⟨Z943,Z2046,(R u127 (R u95 Z3247 95) 127),Z943⟩⟩,⟨⟨(R u65 Z64 65),Z1294,Z2381,Z3820⟩,⟨(R Z404 u80 80),Z1737,Z2677,Z3996⟩,⟨Z715,(R u101 Z1898 101),(R u121 Z2941 121),Z4099⟩,⟨Z1001,(R u121 Z2102 121),Z3325,Z1001⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 Z2420 127),Z3906⟩,⟨Z477,Z1772,(R u37 (R u21 Z2719 21) 37),Z4025⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),(R u121 Z3027 121),Z4119⟩,⟨(R u21 Z1050 21),(R Z2169 u108 108),Z3473,(R u21 Z1050 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1537 96),Z2511,Z3949⟩,⟨Z504,Z1813,Z2799,Z4045⟩,⟨Z904,(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127),Z4141⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3525,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,Z2369,Z3665⟩,⟨(R Z298 u69 69),(R u101 (R u65 Z1704 65) 101),Z2613,(R Z3974 u79 79)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u37 Z1875 37),(R u57 Z2927 57),Z4084⟩,⟨Z954,Z2055,(R u127 Z3296 127),Z954⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2387,Z3854⟩,⟨(R u1 Z414 1),Z1752,Z2687,Z4004⟩,⟨(R Z723 u80 80),(R u37 Z1906 37),(R u121 Z2945 121),Z4105⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2126,Z3351,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3910⟩,⟨(R Z481 u12 12),Z1782,(R u101 (R u85 Z2745 85) 101),Z4029⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R u121 Z3039 121),Z4125⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3491,(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93)⟩⟩,⟨⟨Z180,(R u96 Z1541 96),Z2547,Z3953⟩,⟨Z524,Z1819,(R u56 Z2812 56),(R Z4052 u91 91)⟩,⟨Z922,Z2016,Z3167,Z4146⟩,⟨(R u85 Z1111 85),(R u101 Z2307 101),Z3599,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),Z2373,Z3752⟩,⟨Z353,Z1725,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3979 u79 79)⟩,⟨(R (R Z669 u69 69) u93 93),(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121),Z4088⟩,⟨Z962,Z2064,(R u96 Z3306 96),Z962⟩⟩,⟨⟨Z88,(R Z1335 u92 92),Z2400,Z3896⟩,⟨(R u65 Z443 65),Z1756,(R Z2694 u120 120),Z4014⟩,⟨Z742,(R (R Z1931 u46 46) u166 166),(R u121 Z2976 121),Z4109⟩,⟨Z1027,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3417,Z1027⟩⟩,⟨⟨Z141,Z1507,Z2463,Z3916⟩,⟨Z495,Z1796,(R u56 Z2765 56),Z4037⟩,⟨Z883,(R u37 Z1972 37),(R (R Z3101 u92 92) u108 108),Z4130⟩,⟨(R u21 Z1080 21),Z2214,Z3500,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u96 (R u95 Z1634 95) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3959⟩,⟨Z531,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2855 u87 87) u120 120),(R Z4056 u91 91)⟩,⟨Z927,(R u56 Z2025 56),(R (R (R Z3183 u46 46) u58 58) u190 190),Z4152⟩,⟨(R u21 Z1141 21),(R u101 Z2320 101),Z3613,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z1189 56),Z2359,Z3642⟩,⟨Z285,(R u37 (R u1 Z1666 1) 37),Z2590,(R Z3967 u79 79)⟩,⟨(R u76 Z547 76),Z1854,(R (R u56 (R Z2882 u52 52) 56) u184 184),(R Z4062 u91 91)⟩,⟨Z936,Z2033,Z3208,Z4165⟩⟩,⟨⟨(R u1 Z45 1),Z1256,Z2378,Z3767⟩,⟨(R Z400 u80 80),Z1732,Z2646,Z3991⟩,⟨Z685,(R u101 Z1894 101),(R u121 Z2938 121),Z4094⟩,⟨Z990,(R u121 Z2093 121),Z3321,Z990⟩⟩,⟨⟨(R u1 Z102 1),Z1355,Z2413,(R Z3902 u91 91)⟩,⟨Z466,Z1765,Z2700,Z4022⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1936 101),(R u121 Z2981 121),Z4116⟩,⟨(R Z1041 u92 92),(R Z2165 u108 108),Z3428,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z162 u12 12),Z1520,(R (R Z2487 u80 80) u108 108),(R Z3945 u91 91)⟩,⟨(R u76 Z500 76),Z1801,Z2771,Z4042⟩,⟨Z899,(R u101 Z1988 101),(R u57 Z3111 57),Z4136⟩,⟨(R u21 Z1085 21),(R Z2220 u108 108),Z3519,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1198 56),Z2366,Z3651⟩,⟨Z290,(R u101 (R u65 Z1692 65) 101),Z2594,(R Z3971 u79 79)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R Z1869 u108 108),(R u57 Z2924 57),Z4081⟩,⟨Z944,Z2048,(R u127 Z3258 127),Z944⟩⟩,⟨⟨(R u65 Z65 65),Z1296,Z2382,Z3823⟩,⟨(R Z405 u80 80),Z1749,Z2681,Z3998⟩,⟨(R Z718 u80 80),(R u101 Z1901 101),(R u121 Z2942 121),Z4100⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2106 121),Z3326,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u127 Z2425 127),Z3907⟩,⟨Z478,Z1773,(R u37 (R u21 Z2720 21) 37),Z4026⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),(R u121 Z3028 121),Z4121⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,Z3475,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u96 Z1538 96),(R u121 Z2516 121),Z3950⟩,⟨Z505,Z1814,(R Z2802 u120 120),Z4047⟩,⟨Z906,(R u101 Z1998 101),(R u121 Z3137 121),Z4142⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),Z3559,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1222 96),Z2370,Z3668⟩,⟨Z305,Z1712,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3975 u79 79)⟩,⟨Z651,(R u37 Z1876 37),(R u57 Z2928 57),Z4085⟩,⟨Z956,(R Z2058 u120 120),(R u127 (R u96 Z3297 96) 127),Z956⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2389,Z3866⟩,⟨(R u65 Z434 65),Z1753,Z2688,Z4007⟩,⟨Z728,(R u37 Z1908 37),(R u121 Z2973 121),Z4106⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3352,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1470 u31 31) u157 157),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3911⟩,⟨(R u76 Z486 76),Z1785,(R u101 (R u85 Z2746 85) 101),Z4032⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3052,Z4126⟩,⟨Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3493,Z1076⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1542 96),Z2551,Z3954⟩,⟨Z528,Z1822,(R u56 Z2813 56),(R Z4053 u91 91)⟩,⟨Z923,(R u56 Z2017 56),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4148⟩,⟨(R u85 Z1112 85),(R u101 Z2310 101),Z3601,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2374,Z3754⟩,⟨Z370,Z1726,Z2626,Z3982⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),(R u101 Z1889 101),(R u121 Z2932 121),Z4089⟩,⟨Z972,(R u57 Z2067 57),(R u96 Z3309 96),Z972⟩⟩,⟨⟨(R u1 Z90 1),(R Z1336 u92 92),(R Z2406 u63 63),(R Z3897 u79 79)⟩,⟨(R u65 Z446 65),Z1758,(R Z2695 u120 120),Z4017⟩,⟨(R (R Z745 u31 31) u143 143),(R u101 Z1932 101),(R u121 Z2977 121),Z4111⟩,⟨(R Z1036 u92 92),Z2150,Z3418,(R Z1036 u92 92)⟩⟩,⟨⟨Z148,Z1510,Z2475,(R Z3940 u79 79)⟩,⟨(R u76 Z496 76),Z1797,(R u56 Z2766 56),Z4038⟩,⟨Z894,(R u37 Z1973 37),(R (R Z3102 u92 92) u108 108),Z4131⟩,⟨(R u21 Z1081 21),Z2216,Z3501,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u96 (R u95 Z1636 95) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3962 u79 79)⟩,⟨Z532,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2863 56),(R Z4057 u91 91)⟩,⟨Z929,(R u56 Z2028 56),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4156⟩,⟨(R u21 Z1142 21),(R u101 Z2322 101),Z3632,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
