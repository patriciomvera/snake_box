import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2612076 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 16040714439) (lf 140204578824383)) (node (lf 92919001391241) (lf 846776247694688404) (lf 122060220711062) (lf 3227975)) (node (lf 118207768879239) (lf 11732696719620923932718) (lf 53332555735073) (lf 1884262)) (node (lf 25841275035655) (lf 118210990497927) (lf 140203773452495) (lf 25841275035655))) (node (node (lf 10000375941) (lf 16040452239) (lf 6510223377) (lf 3326211)) (node (lf 26940249612297) (lf 855784546461073558) (lf 68725718605909) (lf 3162467)) (node (lf 720660063086346376) (lf 292768064666468384) (lf 15839543492) (lf 116560312827956)) (node (lf 127005875364007) (lf 468418346611163144) (lf 1007715) (lf 127005875364007))) (node (node (lf 10134610055) (lf 106114751783081) (lf 6107619411) (lf 3195173)) (node (lf 14161191059) (lf 68723570860085) (lf 123709890928845) (lf 83572547584016)) (node (lf 6509830169) (lf 1613893) (lf 127008761233574) (lf 123158187999296)) (node (lf 792726454291169416) (lf 5436448837) (lf 8389615707) (lf 792726454291169416))) (node (node (lf 40134926016521) (lf 12550840499) (lf 117112082825364) (lf 3178801)) (node (lf 954862087049461892) (lf 139101174472885) (lf 12913288357932669026382) (lf 105563317338136)) (node (lf 24741763391493) (lf 954875284611965060) (lf 1639378441399271468) (lf 138552827412566)) (node (lf 4094009381) (lf 1695823) (lf 139105067180253) (lf 4094009381)))) (node (node (node (lf 1106053) (lf 4228243471) (lf 8781650092566125265038) (lf 140204511576254)) (node (lf 7379454313395251101828) (lf 30239992635415) (lf 8255152219) (lf 3195211)) (node (lf 819738705199775878) (lf 140200686117051) (lf 53332488618016) (lf 100066832859176)) (node (lf 56627600613383) (lf 127007486173319) (lf 139654017630414) (lf 56627600613383))) (node (node (lf 13221798021) (lf 3288719401) (lf 123709085573265) (lf 3293449)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 68725987057749) (lf 3178861)) (node (lf 87971199107208) (lf 35738289045536) (lf 15839297700) (lf 139650057355316)) (node (lf 1035927981531652230) (lf 936859236700815496) (lf 811059) (lf 1035927981531652230))) (node (node (lf 13355901063) (lf 106114751766673) (lf 14295916691) (lf 3162407)) (node (lf 12013756563) (lf 68723839311925) (lf 1008927827197329612) (lf 100065222246416)) (node (lf 35736342700049) (lf 1459208065542299652) (lf 7047274569) (lf 116561655005256)) (node (lf 385069) (lf 7315497029) (lf 13946306041455445753914) (lf 385069))) (node (node (lf 84122371432583) (lf 12550824083) (lf 52232641470535) (lf 3162431)) (node (lf 47830433718291) (lf 1135012671898730668) (lf 123710025162959) (lf 123155503644696)) (node (lf 99517413531813) (lf 56630687899719) (lf 139104127393965) (lf 139653010145376)) (node (lf 11879686309) (lf 6375989319) (lf 139105000063164) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 6510223439) (lf 3187075)) (node (lf 95117487743109) (lf 30239925518358) (lf 14832853147) (lf 3342667)) (node (lf 18143619768329) (lf 140200551866551) (lf 123709958095008) (lf 117659019165736)) (node (lf 10847144907794660253702) (lf 1646665) (lf 7449976913) (lf 10847144907794660253702))) (node (node (lf 2617319431) (lf 3288703017) (lf 941365585509941392) (lf 3211543)) (node (lf 1204243) (lf 16845889723) (lf 8389402717) (lf 3211631)) (node (lf 14631002258) (lf 106115691323553) (lf 61029808136231) (lf 117659958689846)) (node (lf 26940786663433) (lf 647245) (lf 2056403) (lf 26940786663433))) (node (node (lf 22541666164743) (lf 1466419) (lf 1744981) (lf 3309863)) (node (lf 117110136283283) (lf 4094074925) (lf 53332690034775) (lf 117657408552976)) (node (lf 10625756967207516176400) (lf 112713432342661) (lf 860233) (lf 138551887888456)) (node (lf 1433773) (lf 15906513101) (lf 17114816731) (lf 1433773))) (node (node (lf 110511187370119) (lf 4026966066) (lf 51682885648406) (lf 3326271)) (node (lf 47832446984211) (lf 69823350956091) (lf 140202699579599) (lf 1376296)) (node (lf 12148088997) (lf 56630687883271) (lf 7449927759) (lf 12148088997)) (node (lf 15906218149) (lf 6375989263) (lf 2089087) (lf 15906218149)))) (node (node (node (lf 9463472261) (lf 11745419407) (lf 6510223437) (lf 3252619)) (node (lf 112161729912964) (lf 104465887019174) (lf 1810525) (lf 3277151)) (node (lf 17593863946248) (lf 1144019321196298414) (lf 1859683) (lf 139649252048936)) (node (lf 127005338443943) (lf 44535120437257) (lf 60480388137040) (lf 127005338443943))) (node (node (lf 4765048839) (lf 4362477609) (lf 1728595) (lf 3326231)) (node (lf 369322658980085779) (lf 35738222026805) (lf 8389369933) (lf 3187075)) (node (lf 32987496529932) (lf 106115624304800) (lf 495453140528185382) (lf 139650191573046)) (node (lf 468400752277372936) (lf 1695949) (lf 1728691) (lf 468400752277372936))) (node (node (lf 40133852209157) (lf 3959873587) (lf 6174711876) (lf 3244331)) (node (lf 117110136283269) (lf 106115557187765) (lf 69825498701903) (lf 139647641436176)) (node (lf 123708011454609) (lf 14295867589) (lf 1941613) (lf 138552693194836)) (node (lf 1417261) (lf 13758931085) (lf 68727664902236) (lf 1417261))) (node (node (lf 110510650499205) (lf 103915996881045) (lf 118211661586583) (lf 3293509)) (node (lf 10256777044238822162438) (lf 69823216705591) (lf 1843297) (lf 1638472)) (node (lf 12148056197) (lf 118211393167559) (lf 7449731119) (lf 12148056197)) (node (lf 8707709976289488437388) (lf 14966989007) (lf 69827176546398) (lf 8707709976289488437388))))) (node (node (node (node (lf 155653) (lf 4228243495) (lf 13893165199) (lf 140203773386943)) (node (lf 110511187435657) (lf 103366241058964) (lf 999917328870719638) (lf 3293511)) (node (lf 118209782161559) (lf 11732696719620923899950) (lf 53332622934096) (lf 2064508)) (node (lf 56628003282983) (lf 127007083520135) (lf 140203773452463) (lf 56628003282983))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 101553310987325458780586000) (lf 3350935)) (node (lf 114910844690577) (lf 4228358203) (lf 6241869909) (lf 3228003)) (node (lf 720660063086346376) (lf 35738289143856) (lf 15839543460) (lf 117659824472116)) (node (lf 127005338427527) (lf 468418346611146760) (lf 1007699) (lf 127005338427527))) (node (node (lf 11208351879) (lf 106114751783057) (lf 5839151123) (lf 3227941)) (node (lf 10403111059) (lf 8389107771) (lf 139103322218709) (lf 1179664)) (node (lf 4362346513) (lf 46734412161093) (lf 130857387475110) (lf 126456722931776)) (node (lf 92919873962120) (lf 6241787981) (lf 8389615675) (lf 92919873962120))) (node (node (lf 40134926082057) (lf 12148170899) (lf 990909030104334484) (lf 3211569)) (node (lf 954862087250813060) (lf 139101174472877) (lf 12913288357382577635406) (lf 109961363914776)) (node (lf 29139809902597) (lf 1630279) (lf 16980484301) (lf 139652339056726)) (node (lf 3020201997) (lf 5436465223) (lf 139105067180221) (lf 3020201997)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 1712209) (lf 140203706269886)) (node (lf 7379454317793767399558) (lf 34638307581975) (lf 6376087635) (lf 3244363)) (node (lf 963853893275631750) (lf 106115691372719) (lf 123710025212065) (lf 105564391079976)) (node (lf 56628540203047) (lf 127008023044231) (lf 131407076245678) (lf 56628540203047))) (node (node (lf 7231862348606289805445) (lf 35737416622097) (lf 123709085556937) (lf 3326217)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 6510321749) (lf 3195245)) (node (lf 87971199090824) (lf 35738154827808) (lf 1892455) (lf 105565330604086)) (node (lf 1384489) (lf 110514207752328) (lf 679987) (lf 1384489))) (node (node (lf 13356032135) (lf 106114751733905) (lf 14698602707) (lf 3211559)) (node (lf 7748434236364146507923) (lf 4362575917) (lf 1135030266232520908) (lf 105562780467216)) (node (lf 53328528744465) (lf 1459212463857246212) (lf 7047274537) (lf 117661166649416)) (node (lf 483373) (lf 7315628109) (lf 17114833147) (lf 483373))) (node (node (lf 92918464454791) (lf 837769598330101906) (lf 52232641470487) (lf 3211583)) (node (lf 30238247673863) (lf 1135011022429913260) (lf 140202833862871) (lf 126454038577176)) (node (lf 95119098552453) (lf 47833655336967) (lf 138554371571884) (lf 138553901154406)) (node (lf 12685025453) (lf 7449731143) (lf 139104999932092) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 11879702671) (lf 5436465169) (lf 3195139)) (node (lf 112709673787525) (lf 34088551759894) (lf 14967070931) (lf 3178833)) (node (lf 17593863946248) (lf 140200551833775) (lf 1013431976714698912) (lf 123156577386536)) (node (lf 10847144912193109417990) (lf 44535120453701) (lf 7449976881) (lf 10847144912193109417990))) (node (node (lf 4764803079) (lf 35737416605713) (lf 1008921229322190992) (lf 3227927)) (node (lf 1812127763) (lf 12550824091) (lf 68725718556749) (lf 3285391)) (node (lf 14631256219) (lf 106115557105825) (lf 495453140528414790) (lf 123157516910646)) (node (lf 26940786647049) (lf 745549) (lf 2056371) (lf 26940786647049))) (node (node (lf 40133852209159) (lf 3691421747) (lf 50583239802948) (lf 3326247)) (node (lf 99516071190661) (lf 68723570810925) (lf 69825498701915) (lf 123154966773776)) (node (lf 106113677861009) (lf 14295834821) (lf 860201) (lf 139651399532616)) (node (lf 1532077) (lf 14027432077) (lf 17114816699) (lf 1532077))) (node (node (lf 110512261111943) (lf 3557179428) (lf 47834259308566) (lf 3350935)) (node (lf 47832446984199) (lf 35738356211759) (lf 1008928926708973774) (lf 1474612)) (node (lf 11342749829) (lf 12027664488512367419398) (lf 7449927727) (lf 11342749829)) (node (lf 12684992653) (lf 7449731087) (lf 69827243663455) (lf 12684992653)))) (node (node (node (lf 10000343173) (lf 16040452263) (lf 6510223433) (lf 3260675)) (node (lf 96216999387271) (lf 104465887019158) (lf 53332555817045) (lf 3293535)) (node (lf 2147688456) (lf 1581121) (lf 23757373539) (lf 100067638165556)) (node (lf 100616656707719) (lf 468418346611163204) (lf 60480388137008) (lf 100616656707719))) (node (node (lf 10134560903) (lf 3288670225) (lf 5839167571) (lf 3244315)) (node (lf 10134659219) (lf 4362575931) (lf 123709890978005) (lf 3219847)) (node (lf 1318945) (lf 869299194305052832) (lf 131407143297191) (lf 109964048269376)) (node (lf 468400752277356552) (lf 1794253) (lf 137454121795762) (lf 468400752277356552))) (node (node (lf 40134925950981) (lf 3691405331) (lf 117112149942421) (lf 3260715)) (node (lf 810731505810817156) (lf 139101174472891) (lf 69825364451415) (lf 1245208)) (node (lf 123156108083344) (lf 117111747289221) (lf 8389501005) (lf 139652204838996)) (node (lf 3288703013) (lf 15906611405) (lf 68727664902204) (lf 3288703013))) (node (node (lf 92919001325701) (lf 103366241173668) (lf 122060220809414) (lf 3342661)) (node (lf 100615582834835) (lf 69823216672815) (lf 53332690051153) (lf 1736788)) (node (lf 810742502202318980) (lf 127007486189767) (lf 69826438291535) (lf 810742502202318980)) (node (lf 1433647) (lf 16040730831) (lf 69827176546366) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 3154436111) (lf 16040845519) (lf 140204511707358)) (node (lf 110512261177481) (lf 1499191) (lf 1794139) (lf 3342663)) (node (lf 118209782145171) (lf 11732696719070832541742) (lf 53332622934048) (lf 2080894)) (node (lf 30239321546759) (lf 127008023109831) (lf 131407143362735) (lf 30239321546759))) (node (node (lf 11074183301) (lf 1450033) (lf 123709085573321) (lf 3178761)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 8389369947) (lf 3309923)) (node (lf 87971199107220) (lf 35738289143840) (lf 15168209060) (lf 126455917625396)) (node (lf 127005875298439) (lf 114362699792580) (lf 1007667) (lf 127005875298439))) (node (node (lf 13355835527) (lf 106114751766697) (lf 14430150867) (lf 3309861)) (node (lf 12013723795) (lf 35738221977645) (lf 139103322218701) (lf 92368640737296)) (node (lf 6509830161) (lf 46734143692805) (lf 1071983720075411622) (lf 138551351017536)) (node (lf 96768366002312) (lf 7315529805) (lf 8523833435) (lf 96768366002312))) (node (node (lf 79791760533807327459983364) (lf 12550856883) (lf 120960574849172) (lf 3227955)) (node (lf 1237015) (lf 139100905971885) (lf 123710025195735) (lf 116558433779736)) (node (lf 1315075283132653572) (lf 47834058006599) (lf 16980484269) (lf 126458870415456)) (node (lf 7315234853) (lf 6376005711) (lf 139104127525053) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 53331750412361) (lf 1148555359906676926)) (node (lf 7379454317793767399556) (lf 34088551858214) (lf 14967087323) (lf 3260747)) (node (lf 963870385950048390) (lf 140200686117047) (lf 123709958095056) (lf 109962437656616)) (node (lf 56628540137479) (lf 963883583378350214) (lf 139654017433774) (lf 56628540137479))) (node (node (lf 1105927) (lf 4362477615) (lf 114912724066449) (lf 3178765)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 68725987057741) (lf 3309933)) (node (lf 1270064576834265106) (lf 106115691421873) (lf 61029808365639) (lf 109963377180726)) (node (lf 26940786663461) (lf 114362699792520) (lf 67076786634802) (lf 26940786663461))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 14430134419) (lf 3227943)) (node (lf 99516071190675) (lf 68723839311917) (lf 1135028616763703500) (lf 109960827043856)) (node (lf 53330676293657) (lf 117111747322053) (lf 7047274569) (lf 123158724870216)) (node (lf 483375) (lf 14027432133) (lf 16980599003) (lf 483375))) (node (node (lf 110510650499207) (lf 1482805) (lf 52232641372183) (lf 3277119)) (node (lf 47830433718279) (lf 1564735) (lf 140202833862863) (lf 138548666662936)) (node (lf 11611218085) (lf 56629748359175) (lf 1957999) (lf 139653412798566)) (node (lf 15906250925) (lf 5302181903) (lf 1139548160517701820) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 53331750395977) (lf 3219847)) (node (lf 112711552868493) (lf 105015642841239) (lf 16846151899) (lf 3211601)) (node (lf 2147688470) (lf 864796144299327662) (lf 123709957996704) (lf 126455112319016)) (node (lf 100617059377319) (lf 40136939708425) (lf 7449747505) (lf 100617059377319))) (node (node (lf 2617434119) (lf 4362477613) (lf 1008921229322158224) (lf 3277079)) (node (lf 3422740499) (lf 9224227824150620029082) (lf 6241820749) (lf 3252619)) (node (lf 6241624091) (lf 869299194305052832) (lf 495453140528414758) (lf 126456051843126)) (node (lf 468400752277372964) (lf 745551) (lf 1859795) (lf 468400752277372964))) (node (node (lf 40134925950983) (lf 3959857203) (lf 6174711890) (lf 3162411)) (node (lf 117108257235077) (lf 8389107765) (lf 53332690001999) (lf 126453501706256)) (node (lf 123705863905425) (lf 117111478853765) (lf 7047028777) (lf 123159530176596)) (node (lf 1532079) (lf 14832738501) (lf 2072701) (lf 1532079))) (node (node (lf 84122371432581) (lf 4026966052) (lf 51682885550102) (lf 3178821)) (node (lf 10256632912558071889926) (lf 69823350956087) (lf 1144037465621479630) (lf 1490998)) (node (lf 12148121765) (lf 12027736546106405347334) (lf 8523735119) (lf 12148121765)) (node (lf 15906349229) (lf 4058707078566841466894) (lf 69827243532351) (lf 15906349229)))) (node (node (node (lf 11074084997) (lf 12819226767) (lf 53331750363153) (lf 3293443)) (node (lf 113811198713999) (lf 100617260679318) (lf 68725987057755) (lf 3318163)) (node (lf 88520954929301) (lf 35738356260913) (lf 1892579) (lf 105565196386356)) (node (lf 127005875314855) (lf 3837283095438648967176) (lf 60480119504944) (lf 127005875314855))) (node (node (lf 11208302727) (lf 4362477585) (lf 6107603027) (lf 3211553)) (node (lf 10403094675) (lf 68723839311931) (lf 139103322218715) (lf 3277179)) (node (lf 2214797329) (lf 106115624206496) (lf 130857387704518) (lf 116561118134336)) (node (lf 792726454291169416) (lf 1794255) (lf 2056315) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 11289668611578937106450) (lf 120960574963908) (lf 3309867)) (node (lf 954846693886673028) (lf 139100906021045) (lf 69825364418639) (lf 92369177608216)) (node (lf 1351717) (lf 13758931077) (lf 8389500973) (lf 123159664394326)) (node (lf 4094042157) (lf 15906480269) (lf 68727664771132) (lf 4094042157))) (node (node (lf 110511187370117) (lf 103366241173652) (lf 122060220809366) (lf 3162439)) (node (lf 118207768879251) (lf 11732417495893935570990) (lf 53332690051105) (lf 1753174)) (node (lf 1368103) (lf 113812943986823) (lf 69826438291503) (lf 1368103)) (node (lf 3288719399) (lf 14027448463) (lf 69827176415294) (lf 3288719399))))) (node (node (node (node (lf 141838207991812) (lf 7449468967) (lf 16040714383) (lf 140204511707326)) (node (lf 110512261243017) (lf 34638307680295) (lf 6376104027) (lf 3162443)) (node (lf 118209782145159) (lf 106115691405495) (lf 53332622835744) (lf 98967321215016)) (node (lf 56628540153895) (lf 118211393151111) (lf 140203773255855) (lf 56628540153895))) (node (node (lf 13221666949) (lf 35737416622121) (lf 114912858284177) (lf 3211529)) (node (lf 7674566190327676371080) (lf 4228341811) (lf 53332555767885) (lf 3342691)) (node (lf 84122707067016) (lf 292768064666468384) (lf 129757540286628) (lf 138550545711156)) (node (lf 1035923583082487942) (lf 936859236700815496) (lf 811091) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 97318390276241) (lf 14698586323) (lf 3326245)) (node (lf 14161207443) (lf 4362575925) (lf 139103053717709) (lf 98965710602256)) (node (lf 6510092321) (lf 46734412128261) (lf 860263) (lf 139650862661696)) (node (lf 96768365985928) (lf 6241755205) (lf 8523833403) (lf 96768365985928))) (node (node (lf 79791760605864921497911300) (lf 12282388627) (lf 1761367) (lf 3309875)) (node (lf 30238247673875) (lf 864795044787683500) (lf 140202833862875) (lf 117657945423896)) (node (lf 1315079681447600132) (lf 56630151028807) (lf 15906480301) (lf 138553498501216)) (node (lf 7315365933) (lf 7449747535) (lf 139105000063196) (lf 7315365933)))) (node (node (node (lf 9798992004) (lf 11879702695) (lf 5436465225) (lf 3162371)) (node (lf 9887797121270329483268) (lf 34088551858198) (lf 16846135515) (lf 3293515)) (node (lf 1253401) (lf 140200686117039) (lf 1013431976714698912) (lf 116559507521576)) (node (lf 10846928735012546469894) (lf 1035941177416278150) (lf 7449976937) (lf 10846928735012546469894))) (node (node (lf 1543577607) (lf 35737416605737) (lf 123709085556881) (lf 3244301)) (node (lf 7674638256168252833928) (lf 16845873339) (lf 6510321741) (lf 3342701)) (node (lf 12483518610) (lf 106115691421857) (lf 56631493189671) (lf 116560447045686)) (node (lf 22542605918217) (lf 114362699776136) (lf 2056419) (lf 22542605918217))) (node (node (lf 1122313) (lf 864788446912544912) (lf 981902380739747986) (lf 3260711)) (node (lf 117108257235091) (lf 8389140541) (lf 1826911) (lf 116557896908816)) (node (lf 53330676293649) (lf 13758963909) (lf 7047274537) (lf 126457259802696)) (node (lf 163831125229612) (lf 14832771277) (lf 16980598971) (lf 163831125229612))) (node (node (lf 92919001325703) (lf 32988906012708) (lf 51682885648454) (lf 3309887)) (node (lf 47832447000599) (lf 35738356244535) (lf 140202699612375) (lf 139648178307096)) (node (lf 99517145063557) (lf 56630687948871) (lf 8523735143) (lf 139654889193596)) (node (lf 12684992677) (lf 7449862223) (lf 139104060407996) (lf 12684992677)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 5436448841) (lf 3227907)) (node (lf 112161729937549) (lf 105015642742935) (lf 9224371956933029675162) (lf 3211615)) (node (lf 1677901832) (lf 1144019871287689390) (lf 123709823778976) (lf 138549740404776)) (node (lf 96218610196615) (lf 44535120453641) (lf 7315529777) (lf 96218610196615))) (node (node (lf 4764917767) (lf 35737416572945) (lf 1008921229187940496) (lf 3293463)) (node (lf 5570224147) (lf 1548349) (lf 8389369941) (lf 3162491)) (node (lf 6241624097) (lf 106115624304816) (lf 468430992672604198) (lf 138550679928886)) (node (lf 468396903785332744) (lf 181425459019852) (lf 1859763) (lf 468396903785332744))) (node (node (lf 22541666164741) (lf 3557187603) (lf 5704925252) (lf 3195179)) (node (lf 117110136316053) (lf 8389107757) (lf 69825498701911) (lf 138548129792016)) (node (lf 123708011454617) (lf 13490495621) (lf 7047028777) (lf 126458065109076)) (node (lf 12483674284) (lf 15906480325) (lf 68726792364093) (lf 12483674284))) (node (node (lf 92918464454789) (lf 99517816152213) (lf 122609976631495) (lf 3227973)) (node (lf 10256777027746147745798) (lf 69823350956079) (lf 1144036915530088654) (lf 1572928)) (node (lf 11611185285) (lf 12027736550504854511622) (lf 8523735087) (lf 11611185285)) (node (lf 15906218125) (lf 14027448519) (lf 69826438225983) (lf 15906218125)))) (node (node (node (lf 13221568645) (lf 16040583343) (lf 5436416017) (lf 3318163)) (node (lf 113261375774854) (lf 104465886920854) (lf 6510321755) (lf 3342687)) (node (lf 88520954929289) (lf 35738356260897) (lf 15906414757) (lf 109963242962996)) (node (lf 127004935774343) (lf 468414498119122952) (lf 59380607877168) (lf 127004935774343))) (node (node (lf 13355786375) (lf 91880723694654925561987088) (lf 5704933395) (lf 3178789)) (node (lf 12013707411) (lf 4094124085) (lf 139103053766869) (lf 3309947)) (node (lf 4362346521) (lf 106115489988768) (lf 130857387704486) (lf 117660629778496)) (node (lf 96768366002340) (lf 14631420108) (lf 8523849851) (lf 96768366002340))) (node (node (lf 40133852274697) (lf 12282405043) (lf 120960574963860) (lf 3326251)) (node (lf 954862087250813074) (lf 106115557138605) (lf 12913153249393756520526) (lf 100065759117336)) (node (lf 29140078370853) (lf 14295801989) (lf 7315497005) (lf 126458199326806)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 68726725247036) (lf 7315267629))) (node (node (lf 110512261111941) (lf 99517749035156) (lf 118211594469526) (lf 3211591)) (node (lf 100615582834823) (lf 11732696719620923932726) (lf 53332689952801) (lf 1835104)) (node (lf 30239724216359) (lf 127008023060679) (lf 13503584176538181550126) (lf 30239724216359)) (node (lf 4228259887) (lf 14966972615) (lf 69826371108926) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd23b8c36908dd 0x1d400747738a8e 0x1dde12f829a8eeb 0x11c23bcc5bf0bf9) (w 0x168c229477b8876 0xc3c0eb477d8bb2 0x168c2fe43098612 0x1c403e800e8eff)) (q (w 0x1e0e12982708f03 0xa423c2c4f108f5 0x11d23c3c5370b52 0x5fc146478986d2) (w 0x19640b281cf05f6 0x185c30886190c7e 0xefa3c5c0070c1e 0x16dc29f478d891a))) (q (q (w 0x1e4607781148f1f 0xa023c9c56f0bf5 0x1e562dc845b02e2 0x4ba3cbc5b10c09) (w 0x16941474799817a 0x1e762d584708f37 0x179a3cfc253051d 0x10ec22a47a18b96)) (q (w 0x334069800e8f47 0x13a41bc84808f4b 0x3641aa84608f4f 0x1eae16382708f53) (w 0x17aa327c6b30c9d 0x35c22f47ad8b96 0x1ec635d86888f5f 0x4a43d9c1570dfd)))) (q (q (q (w 0x1ede17087ac8f6b 0x1ee637086ed0dde 0x1eee2e582e50bd5 0x1d023dec5470b39) (w 0x55c37b47bf8f6a 0x1efe09487bf0f83 0x15023e1c3810099 0xdfc23f47c5833a)) (q (w 0x1f262d185f88f8f 0xd3422e47cb88de 0x1f3e2e585e88f9b 0x17f23e8c3810901) (w 0x18c407a47d385ea 0x1f5e0b481d68fab 0xa323ecc24503ad 0x9ca102c209040a))) (q (q (w 0x15642f6420984a6 0x17e418247db8932 0x1c7a3eec5a504aa 0x18da3efc74901ae) (w 0x35c3ad461f8c3e 0x1a7434746378e52 0x1f860e783b70cba 0x9f23f1c0bf001d)) (q (w 0x3a3f2c0d104c6 0xfcc3e547e781a2 0xe0400743ed87da 0x1f2e176829a87e7) (w 0x197a3f4c2e10bd5 0x117a32fc1cf0c46 0x66c14f47eb888a 0x5a418483368fdb))))) (q (q (q (q (w 0x173c0eb47ef85c2 0x1fce17683288fe3 0xeb2319c6b50c65 0x18e23fac3ab079a) (w 0x7a40eb46398c46 0x1fe6133800e8fef 0x75a3fdc195053d 0x10ec22b43118622)) (q (w 0x1f4627287d08ffb 0xa723ffc5c50bf9 0x173424b48018b72 0x20162d584569007) (w 0x3a32ec65d039d 0x2026080880781fa 0x202e07f80fb001d 0x1772406c35f001d))) (q (q (w 0x1f9a407c4b105aa 0xd641df47e781b2 0x204e1a984609023 0x35440ac0cf001d) (w 0x206611c8328902f 0x4a240dc13b0655 0xd7c230481d8106 0x20862df85dc903f)) (q (w 0xf34411c3d10a41 0x209e17a8328904b 0xefc414c35908b9 0x20b617a828c9057) (w 0x20be10b820f0669 0x1492418c2c91041 0x16ac138483386a6 0x20a62638828906b)))) (q (q (q (w 0x20de41685a50fa5 0x1b0241cc5cb0c09 0x1ad430b483b80c2 0x20fe0038659107b) (w 0x1a1c30886750695 0x7c42b54841876e 0x75a421c5210a4a 0x1a2a422c2dd05ca)) (q (w 0x20f61db8007107a 0x1f52423c017036d 0x185600386130c2a 0x9fa3eac25304dd) (w 0x135c237484984be 0x21362b185209097 0x16ea427c5630a45 0xa32428c2690b9e))) (q (q (w 0x5d413d485384a6 0x86610c809e90ab 0x16ea310c6230c41 0x19d41a4462384ca) (w 0xedc34388578c22 0xbb42de85fc90b3 0x217613281d690b7 0x176242fc43b08dd)) (q (w 0xbd442948618b7e 0x21962d3845690c7 0x1152433c5cd0b75 0xd0429248698956) (w 0x21b62b183be90d7 0x1772437c5ab04e5 0x106c28448718592 0x21d6164832490e7)))))) (q (q (q (q (q (w 0xcaa43bc5d303ad 0xe8243cc14d0592 0x18c43dc5550836 0x21fe07786f490fb) (w 0xa42440c0ef08e9 0x135c440488384a6 0x22162ae85da9103 0x6e2443c41b0a0d)) (q (w 0x164c2ed48898aaa 0x223621085069117 0x1a447c2c90f05 0x115230bc6190c2e) (w 0x57429446198b56 0x83c19b48918ab2 0x18641394893842e 0x15641a0877c8c33))) (q (q (w 0x11ca44ac5230a4a 0x226621d889781de 0x45244dc02902f5 0xf242ec489d81ca) (w 0x68442e829a913f 0x228e12f827a9143 0x228413282b10b75 0x3a452c1a103ae)) (q (w 0x6640eb48a784c6 0xcd417685fa9153 0x73a455c2250b26 0x5e4453483f907e) (w 0x228a453c28304fa 0xf5c1b048ad82ea 0x22c620e8508915f 0x9c2435c15d10d5)))) (q (q (q (w 0x21c416488b38b4a 0x22d620d839a90e3 0xa3232cc659039d 0x168c2ec48b78b52) (w 0x18c1cf48b988aa 0x1a2e34583b69177 0x177245ec2d903ad 0x230622988bf8b46)) (q (w 0x1162461c5670a45 0x7bc0bd48c58956 0x23260f7827c918f 0x183c308863f02c9) (w 0x53437b48cb800e 0x326064826a919b 0x9ae20d84210d99 0x1b16031805f0d89))) (q (q (w 0xcaa467c5650a45 0x16942fe48d1858e 0x1844307800691a7 0x183a46ac0eb0c23) (w 0x1412307c00710ae 0x50428248578956 0x236625487a291af 0x46246dc4cf0a09)) (q (w 0x19ac17e48dd81d6 0x238621d847291bf 0x1bf2471c5cb0c0d 0x16408d48e581de) (w 0x131c25f83be91cf 0x23ae26b850691d3 0xa42476c179001d 0x1492477c4730b56))))) (q (q (q (q (w 0x23ce00788f186be 0x3a47ac0ef11dd 0x16942ee48f78052 0x9c247dc27111f3) (w 0x23fe12988fd85aa 0xeba480c41b0df1 0xd4c22e490386a6 0x1cac0ce870a920b)) (q (w 0x242625587a2920f 0x5ea44dc89b0a41 0x7d42b5490b8046 0x243e222847c921b) (w 0x24462ae82d30bb5 0x1ec61db87b10d2d 0x21c09544e389c6 0x245611b832a9227))) (q (q (w 0x245e28484210d85 0x22f248cc4d70e09 0x7bc17448bd85be 0x24760bc827e9237) (w 0x247e0e881d505d1 0x9d2490c5770bf1 0x1192491c52502ba 0x15642cd49258682)) (q (w 0x24a62228460924f 0x2222495c4b70f45 0x18c0dc488980c6 0x24be2d38532925b) (w 0x90c45e493188e6 0xc22499c33d0672 0x24d619c833f0492 0x17a42d981e904f5)))) (q (q (q (w 0x107c1d0493783da 0x24ee25b84549273 0xc5a49ec56f0bf1 0x150249fc1d103a6) (w 0xc2c0eb49418a3a 0x160c0eb4943860e 0x251e274847a928b 0x252622584e508f5)) (q (w 0x252e082844d08fd 0x18224a6c105001d 0x1b324a7c30d09d6 0xa724a8c06300ba) (w 0x14324a9c0490096 0x10042c64955899a 0x15ec2be87e092af 0x256e2d3853692b3))) (q (q (w 0x69a4aec51d0a7d 0x61c29c495f842e 0x258e01e812892c3 0xa7414d895312bd) (w 0x14ca4afc10308fe 0x12dc2ee49658b42 0x1314215851692cf 0x25ae2df85f892d3)) (q (w 0x15b44b6c3630a89 0x4a400d812492df 0x9f4155891a92e3 0x107c1d1491b84fe) (w 0xcf24bac06112e7 0x68414c4977841e 0x256e4ad847292f3 0x75a4bdc4b71041))))))) (q (q (q (q (q (q (w 0xc3414c497d860e 0x6c00e828292ff 0x155c2a7874e9303 0x26162ac85269307) (w 0x15023fbc2110fed 0x9843fb4987807e 0x262619f827d0506 0x25aa4c5c0d708c1)) (q (w 0x16dc13d498d8ade 0x26462db827e931f 0x181a4c9c4451315 0xf4428b4995842a) (w 0x18863108006932f 0xe8a4ccc4eb0901 0x25dc14c499b80c2 0xda4239499d8616))) (q (q (w 0x26861b48538933f 0xc4218bc2ab062d 0x86c14c43118626 0x172c18986071347) (w 0x1ddc10b829c934b 0xd8c23749a784be 0x269c18b49a9809a 0xe0c1d643178eee)) (q (w 0x2326464827e9357 0x4324d6c4eb08f9 0xa7a4d7c00b0012 0x166a4d8c17d05da) (w 0x15b430649b38ade 0x26de107829e936b 0x9f24dcc3110eed 0x17ba18bc25f062e)))) (q (q (q (w 0xadc4bd49bb83e2 0x26f611d86c092f7 0x21124dfc30d0eed 0x1b3a4d2c25f134a) (w 0x8ec36649c18476 0x271602382989387 0x117a4e3c41f0d81 0xb6c0eb49c98986)) (q (w 0x147429349cb85c6 0x7440ea82ea939b 0x272c10a88e285d7 0xc2c4db833c939f) (w 0x274600f8460936f 0x24524e9c5bf0bf5 0x245638186c3059e 0x149a4eac2cf0ed5))) (q (q (w 0x27662f389d78b5e 0x262617089890671 0x276e12f82630219 0x322021c0430431) (w 0xb9449b40c98566 0xace26e83ec8433 0x1a1f6c2530fb9 0x184c003461d8c3a)) (q (w 0x1e30d80068c27 0x73a30dc655039d 0x196c0e746558cae 0x195e332825c839f) (w 0xeda12ec66704b9 0x1a241db465b8d0e 0x199e34683b68ccb 0xeda343c68f076d))))) (q (q (q (q (w 0x1a8c28d43b78d22 0x1a36353851a8d13 0x146a347c6a50a35 0x1af42e4451b8d42) (w 0x1a8635f85c88d23 0x19a22e4c6b70b91 0x1ae432446698d72 0x19f635c867c8c93)) (q (w 0x196a30dc6b90c35 0x1ae428d465b8d72 0x172635c85c88a37 0x1aaa320c6bb0c81) (w 0x1aec30946a38d76 0x195635d86548c27 0x190a332c6bb0cc9 0x1ad432646438d6a))) (q (q (w 0x19de35a86768c9b 0x195a340c6b50d01 0x1ad434446578d6a 0x1e35980068d13) (w 0x199a0e7c6b3039d 0x1a7431446678d66 0x19e634e86788c53 0x1a6a341c69d0d05)) (q (w 0x1a7430e469b8d3a 0x1a1e34e86868c3b 0x191a338c6730ce1 0x19cc32946478ce6) (w 0x18ae339862a8ca7 0x25d2339c8a1053d 0xcb44e7469d8aaa 0x1a962d48272865b)))) (q (q (q (w 0x20fa353c9850bbd 0x58c355c25704aa 0x17aa359c27504e2 0x84412746b583ea) (w 0x2324174827c849f 0x9fa35bc5b30ba6 0xa6a35cc17104c6 0x35400746bb8622)) (q (w 0x1c7c1b487248d7b 0x182410f83148d7f 0x185a3eec5cb1072 0x11c423a844306d6) (w 0x24de11e83289143 0x9fa4bac0ff001d 0x3a4c2c25f02de 0x107c2cf49cf8336))) (q (q (w 0xc3c19e49dd8aa2 0x25f2196c9cb065a 0xcfc19c82430492 0x277e185833c92fb) (w 0x27864be89cb0486 0xce24f1c34108c5 0x15b42fd432d865a 0x27962d785bd0a8a)) (q (w 0x2924f3c14d10e5 0x9ea4f4c211043a 0x10f441e49eb804a 0x106c1d149ed887e) (w 0x27c6267848293df 0x1fc2402c80504e1 0x1fc62f785eb03da 0x27ce0c18189107d)))))) (q (q (q (q (q (w 0x75a4fac5cb0c11 0x185a4fbc2490486 0x134c3ff49f981ce 0x104420c83b693f7) (w 0x27fe2d8847e93fb 0x1f6e28487db0b3d 0x280608c828b0371 0x1b22501c2390655)) (q (w 0x1c31a4a0593ee 0x1ab42b04a0781f2 0x10f422a4a098d0e 0x283612d828e9417) (w 0x4ec44e4a0f81ce 0x284e24d84529423 0x6d250ac4d30a09 0x7341814a178326))) (q (q (w 0xc3438242ff85fe 0x13bc1df43038dea 0x286e2d5828e9433 0x285250ec5cf0bd5) (w 0x61c29b4a15893e 0x28861be83a6943f 0x1f32511c3790f09 0x169414647cd898e)) (q (w 0x289e0c28290944b 0x1662514c49908a9 0x10642844a2b8ab2 0x27e607589f8945b) (w 0xc04517c1cf0cd9 0x1772518c2a30603 0x28d61618a338b86 0x253251bc61d0c89)))) (q (q (q (w 0x8042fd494d820e 0x8042ff4a3983fe 0x289451c4a3b83fe 0x1982512c1ff03fa) (w 0x196c3494a3d8c36 0x29061bf847a947f 0x14da521c25f04f9 0x7742ef4a458b52)) (q (w 0x28ce15e8a32948f 0x46a524c0370a6d 0xb845214a4b80ae 0x292601a8a48949b) (w 0x1a2a527c2ed0519 0xb844514a51881a 0x295617e85fa94a7 0xa0452bc5b30bd5))) (q (q (w 0x296e2e385fc94b3 0xdfc29e4a5d85e2 0x298615b832494bf 0xe82531c5590bcd) (w 0xf9c2fc4a6580c6 0xc92533c4d90a0e 0x18c08d4a6985e2 0x29b602888dc94d7)) (q (w 0x291a537c0b708a9 0x11143e34a4783be 0x29ce0d7829094e3 0x17f253ac4cf0ef1) (w 0x12c2414a7785da 0xd8c267848094f3 0x17ea53ec0e514f7 0xf542654a7f8b8e))))) (q (q (q (q (w 0xf143be4a8188c2 0x17042ee4a838782 0x29a615e8a68950b 0x2a1e113822f0cb9) (w 0x11f2544c66d0609 0x3444094a8b929a 0xe04083847e951b 0x2a461888608951f)) (q (w 0xefa549c187036d 0x11145204a958b9a 0x2a5e1b184809483 0x16bc29f4a9981ca) (w 0x2a7616785dc9537 0x2a7e26c84d30d0d 0x2a8626c84d30d15 0x17fa509c43d1425))) (q (q (w 0x12642824aa38ada 0x2a9e2588504954b 0x120a554c5b304fd 0x2ab60728aab86c6) (w 0xefa557c4a90e6d 0x11143d44ab186f2 0x2ace166832a8f53 0xe9255ac37f0901)) (q (w 0x118255bc3ad003e 0x27ac13e4ab981a2 0x2aee10f858a93d7 0xe9a55ec9f51072) (w 0x1e603c8351085a 0x12021a8c56f0e01 0x3a216c381020e 0xf841df4abf889a)))) (q (q (q (w 0x2b0e01c83729583 0xa32562c04f0381 0xa42563c2f30316 0x18744fc8ac9831a) (w 0x14ca565c65d0cb2 0x3a566c3e707c6 0x2aa03bc06b00ee 0xcaa567c0ad0032)) (q (w 0x65414c42338466 0x2b4e277847a95a3 0x1684306856d0a69 0x176a56ac5dd0b7a) (w 0x10041c74ad78592 0x130425d83be95b3 0x2b7620e850695b7 0x3cc0c84adf8296))) (q (q (w 0x2b400c809895c3 0x51c42b4ae38156 0x2b9e17a832495cb 0x2ba574c0e5053d) (w 0x1452041c0830132 0x26bc0704aeb884a 0x2bb6038800e935f 0x2bbe03e80d30255)) (q (w 0x1192578c50b0bd5 0x340444af38986 0x25c4092812901c2 0x2bde0f6824c95eb) (w 0x17ba196c30d0659 0xe3a57bc33f15ee 0x11f423f84e9007e 0x2bee2ac852895f3)))))))) (q (q (q (q (q (q (q (w 0x49a4c3c03d130d 0x11f257ec29d007a 0x15942f44aff8206 0x2c0e2b285ee9603) (w 0x2c16081880108fd 0x11f4583c3ff071d 0x15c41b385329613 0x2c362b785fe9617)) (q (w 0x4aa587c3090671 0xdd2588c1250076 0x147c2314b1387d6 0x2c5e28e8522962b) (w 0x268a58cc51d0a41 0x36448e49a3843e 0x2c76222847e9637 0x1dda58fc35308c9))) (q (q (w 0x69a4e2c25f138a 0x15d42fc4b21808e 0x3a407686209647 0x1a2c1db88a1164b) (w 0xace15983f4964f 0x1a2a1fac57506ca 0x111422e4b298c86 0x18244d188769657)) (q (w 0x2152596c3110c16 0x1edc38b485585be 0x2cc602f8972965f 0x24e2599c4c30bdd) (w 0x5644f0493980be 0x2cd60838b1c93c3 0x291e1668a470655 0x2cde243848b08a9)))) (q (q (q (w 0x117a59cc51d0b75 0x46a59dc45d004e 0x5042844b3d8282 0x9f413188f6967f) (w 0x50408a4b418506 0x2d160a681149687 0x2b92445c88b0bf5 0xdec29e4b4789ae)) (q (w 0x5c4141437b8b02 0x2d2e276860a9693 0x5ea5a6c357074d 0x21c0934b4f83e2) (w 0x2d4e1bf83aa96a3 0x15942e582e30bd1 0x2d5e321816496ab 0x14a25acc51d1065))) (q (q (w 0x10a428a4b5b86a6 0x11f41ff847e96bb 0x2d862b185ee96bf 0xf542304b63898a) (w 0x2a0422f4b6588be 0x2d9e1c287849503 0x1f4a5b4c2370651 0xbb419e4b6b8b7e)) (q (w 0xbd43c94b6d844a 0x2dc6260846496df 0x2dce23d804908f9 0x4625bac04708fd) (w 0x2aec3044b7780be 0x135c5b54abb8c0a 0x2dee12987aa96f3 0xeaa5bec4450f99))))) (q (q (q (q (w 0x16c42f54b7f8706 0x2e0e2d88b729703 0x14424cbc9970bdd 0x4fc1924b8582ae) (w 0x2e261a783a6970f 0x15bc4e94b8b8856 0x2e3e06b8b1e971b 0x334131844d0195)) (q (w 0x1f441df4b9181fa 0x85c19e47d18f4e 0x2e2c3e84b93837e 0x1f4603881010702) (w 0x14925c5c4491025 0x13944014b958a3a 0x2e5e17a83229007 0x2e6627385d1092d))) (q (q (w 0x2e6e1fc83fb0c15 0x2d325cecb73001d 0x16c42f34b4d80fa 0xf341e8845d173f) (w 0x2e8e03e83a69743 0x22125d2c1570a29 0xbd41474ba7859a 0x16725d5c2531753)) (q (w 0x2dca5d6c23d083e 0x8e42ce4baf8896 0x1f1e22687c69763 0xe9a5d9c1470649) (w 0x404240807107f2 0x207e06a881e976b 0x70a5dbc38f08f5 0x35c3f54bb9833e)))) (q (q (q (w 0x2eee1a98b2a8fd7 0x253a5dec44b08f9 0x2d3c2904bbf8b96 0x2e2a5a7c5b50a4a) (w 0x1c40944b8b819e 0x2bf25e1c0ff1783 0x5f429b4afd81fe 0x2f1e186829e978b)) (q (w 0x11725e4c087075d 0x130c3d04bcb8986 0x2f3e0ce829c979b 0x2f4600f8027024d) (w 0x2f4e01e803f1609 0x2f560b880cd04fd 0x64a5ebc0870251 0x5c44244bd98c9a))) (q (q (w 0x2f763ce829097b7 0x120423e838b157d 0x2f7e10a858c957f 0x2f860b8826104f5) (w 0x1f823ecc2410fb1 0x63a5f1c2f905f6 0x2f962998537040e 0xe6a5f3c51d0f89)) (q (w 0x156c20b85d9078e 0x15262a48b0a97d3 0x1582585c14d0db5 0x112c4014beb8592) (w 0x10ac1df4803897a 0xc444714bed884a 0x3bc3ce828e97df 0x7d415581d697e3)))))) (q (q (q (q (q (w 0x6f25f9c5eb0bce 0x6f200cc0230032 0x9c2011c0250036 0x112c56946ab8d56) (w 0x203e2df880e95a7 0x94c12b80170c29 0x25025fac27104ea 0x40c2404bf786fe)) (q (w 0x3cc513816497f3 0x197432c861d0c86 0x884203858a97f7 0xa4401c84728443) (w 0xf8c1ba4bfd81e6 0x30061858ad097ff 0x2fe2601c4991041 0x5c45294c0589d6))) (q (q (w 0x66c061810a980f 0x25760d0895c9813 0x46a3e4c7c908e1 0x2f4c0944c0b80ba) (w 0x303e2dc827e981b 0x204a608c175119d 0x35c5a44c13888a 0x156415b85ec982b)) (q (w 0x14242cf832b0932 0x305e11e8421029e 0xe6a52fc51d14bd 0x133c3054c198792) (w 0x16c42414c1b8ada 0x307e267893c983b 0x120a610c2df0611 0x11245464c2381ca)))) (q (q (q (w 0x309616c8be0951b 0x482613c13d0235 0x15b42cc4c2980de 0x30b61a984629857) (w 0x28b2617c0ef17b9 0x2e044e44c31894e 0xfe428b4b818986 0x30d62e285ac9867)) (q (w 0x299c1f185a31095 0x30e618688e2986f 0x1f1a61dc07b0255 0x13144cb47c781fa) (w 0x30f622289c8932f 0x2e8261fc5bd0c11 0x172c35b4ba1879e 0x2e4e1208b928d6f))) (q (q (w 0x2aca5f5c1e117d5 0x13741fa4c41846a 0x22c004808c87eb 0x10dc1dc84348117) (w 0x37c00580e2811b 0x38e1318bd481bf 0xfd221ac4b31505 0x5a452943f5881e)) (q (w 0x126c25383b6886f 0x29642d88b149507 0x1b8a52cc5eb0bde 0x196241dc9511076) (w 0x1a342d649518546 0x2f56077877a962b 0x1ae2621c3d70bdd 0x18c08b4c4581a2))))) (q (q (q (q (w 0x11ca624c0ef188f 0xda4625c44301d2 0xa8c152828c989b 0x22de45b8534989f) (w 0x14ca628c20103fe 0x10e44f14c5386d2 0x45a4f1c46f0736 0x169c22a4c5581de)) (q (w 0x3166018818e98af 0x70a62dc0e908e1 0x38262ec06f0336 0x138262fc00d0012) (w 0xa42630c6650d2e 0x114a631c0f104b6 0x15fa632c4b3113e 0x76c0b3457f840e))) (q (q (w 0x3f4066812498cf 0x31ae0ab812a98d3 0x35c0b7899111e1 0x31be48c86fc98db) (w 0x3a638c1710379 0x31d60378c7381c6 0x31d4638819718e5 0xb643ec88bd18da)) (q (w 0x5143614c15982a 0x31c64a2854498db 0x27b2619cc330a21 0x156c22a8459068a) (w 0x13ac2414c738bae 0x7f4103859c98eb 0x2c8e2d18b2298ef 0x16642ce81df1411)))) (q (q (q (w 0x8ce0a4823298f3 0xa3c146803501ed 0x11c025848098f7 0xec01f848098fb) (w 0x25261bf894898ff 0x32062e284db0bf1 0xdd2641c79b0bf5 0x13743f04c858d0a)) (q (w 0x9541384c8789b6 0x10bc21483be9913 0x32362b285e69917 0x323e28383c30a09) (w 0x642648c48d09e5 0x13d2649c61d0ca2 0x2d643af4c95891a 0x106c3a54c978e96))) (q (q (w 0x14740ce853e9933 0x189630886249937 0x327632c864d031d 0x167264fc4dd0bfd) (w 0xd941cd4ca18836 0x51c5534ca3881a 0xa442d48534994b 0xc22654c187194f)) (q (w 0xbec4294cab96aa 0x41423e4cad8316 0xf546214caf889a 0x32c603f800e9887) (w 0x1b8a659c5b30bcd 0x55c28b49c7938e 0x31f463f87c2996b 0x40c48747c38202))))))) (q (q (q (q (q (q (w 0x27dc04880a498fb 0xf942cc4cb780ea 0x11ba65cc5750bf2 0xb9a65dc4dd06ca) (w 0x2a220eac1d103aa 0xe2c2a041cf839e 0x1354268868a9513 0x1aec0ca885c997b)) (q (w 0x12dc47d4cbf853e 0x330e069891c9983 0x25a662c3110c19 0xd0c41e4cc783ee) (w 0x7c013812a9993 0x3542324ccb86c2 0x6c1d34ccd86aa 0x25b2667c35508ca))) (q (q (w 0x3bc1474cd182fa 0x31bc3bc4cd384a6 0x335e01f838c99ab 0xdd266cc5b91315) (w 0x1a2a66dc68b0d02 0x40c14e4cdd8d12 0x4a405d812a99bf 0x338e0c3885299c3)) (q (w 0x514672c4ab0a11 0x33a60a2850899cf 0x14e251fca3f0845 0x15743f04a97952e) (w 0x33b62d48c5299d7 0xa6a677c1870371 0xa4a590c2991642 0x3546354cf18bee)))) (q (q (q (w 0x33d606a812a99e7 0x33de42c801704e9 0x321267cc3630a85 0x16ac44b4c858c42) (w 0x226c2914cfb8522 0x33f622185ac9137 0x11c267fc6890b59 0x11c4b14d0181e2)) (q (w 0x3f4067812692c7 0x341608181289a07 0x2f601380bd001d 0xa32683c3e51079) (w 0x286c44b4d0991a6 0x11145e54d0b81de 0x130c2228b3a9a1b 0x3446400847c9a1f))) (q (q (w 0x344e32581e10ca9 0x1dc268ac46d0525 0x95c4f94d178efe 0x5341944d1984aa) (w 0x61c522882c9a37 0xbb407282a09a3b 0x189631280649a3f 0x256e1b880f312b5)) (q (w 0x34862e084a10bb1 0x29160c38a450519 0x6ea691c103053d 0xbb45744d2580c6) (w 0x347468a8d0895d3 0x2dd268ac18705ea 0x12c1c74b758096 0x34a62b987e09a4f))))) (q (q (q (q (w 0x2e32695c5bf0bb5 0x18743284d2d85ea 0x34c603481289a5f 0x1962699c43908a9) (w 0x39c08a4d3593f2 0x34e612a826e9a6f 0x281a69dc4db1079 0xbc453f4d3d84ae)) (q (w 0x350603183a29a7f 0x185a6a1c2030371 0xc8a6a2c659030a 0x35261768d478472) (w 0x352e2e084870bb1 0x1414283849d13f9 0x353e2bb86589a9b 0xc8a6a8c1dd0fc1))) (q (q (w 0x16626a9c2cd046a 0x355e2ce8d5583be 0x21d26acc3410ff9 0x12c446b4875829a) (w 0x3b400a862091af 0x19726adc11b01d2 0x129c2844d5d845a 0xcc0188cfa9abf)) (q (w 0x19543254cfb81de 0x358e17683249ac3 0x1662119c23300cd 0x35962ad85d90786) (w 0x19726b0cd610321 0x1e4a6b3c2f705e2 0x10ec6324d6992ca 0x35ae00f846498cb)))) (q (q (q (w 0xa4a6b6c3eb076d 0x8dc4684d6f82fa 0x35ce2d085349ae3 0x185a6bac56f127a) (w 0x2d5c32c4d7781e6 0x256e0c6895a96af 0x35e6101820b0a69 0x9ba6bdc0d5024d)) (q (w 0x6b61918853035a 0xe9a6bec34508b1 0x79c2cf4d7f8816 0x1eac2d588689b03) (w 0x36160b282089b07 0x361e02880ed022d 0x16726c4c4a30cc9 0x359a6c5c3ef07ca))) (q (q (w 0x6ea6c6c32b0596 0x12242d64d8f802e 0x364e1f5896a9b23 0x46a6cac4dd08de) (w 0x12845424d97827e 0x1eb43bb87389b33 0x366e37b82e10606 0x64a6cec2a704b9)) (q (w 0x367e0db81bb03fa 0x2934529802501b9 0x368e02e81ba9b43 0x366a6d2c051022d) (w 0xfa426e847301ca 0x36a601c81b69b4f 0x36ae0b381cb04b9 0x19142448d9f0b5a)))))) (q (q (q (q (q (w 0x18c1b28b270c96 0x183c309861d0d1a 0x3b407480ef164a 0x292a6d6c3c708de) (w 0xda43078daf827e 0x36c46d78dac9b63 0x3a421d846f04da 0x176a6d7c3c701da)) (q (w 0x36bc37b4db18b86 0x1dec21d845508ae 0x6e40e481929b5f 0x36ce6cf8c6702ce) (w 0x7240f083050641 0xc1663381670396 0x894190c2e1067d 0x5c52581bb0276))) (q (q (w 0xda43078db5802a 0x11bc3bd80ed01d2 0x10ec22a8457078e 0x36dc6da8dac9b6f) (w 0x115422b877b04da 0x24ac3814dad8876 0x36b66d78dad1b6b 0x183c53283e5076d)) (q (w 0x36be23680e9164a 0x36bc525813f0ded 0x115c59b8d87078e 0x36de6d6843b08aa) (w 0x24ec6dcc3210e05 0x6ec09d82251b6e 0x36bc00a80171496 0xf1c6c38dad166e)))) (q (q (q (w 0x36de21d845508ae 0xfa4031805710b1 0xf1c6db8473022e 0x10ec22a8457166e) (w 0x14c42fd4dad9b5a 0xbd42fd4db78b8e 0x1a8635085ac9b77 0x187432586451b65)) (q (w 0x319c0dc4dbd8c26 0x30ac3054c67836e 0x541ca860e9857 0x541ca88589b7f) (w 0x3706239811707d2 0x1bc26e1c0150235 0x2cdc6e04dad9b5a 0x115422b83c70ef6))) (q (q (w 0x14c41494dc58876 0x36341944dc79906 0x2c9a6c6ca5d150e 0x10ec23783650946) (w 0x1dec07680e90c1e 0x10ec22a8457078e 0x372e09b82749b93 0x14c46cf4dcd8de6)) (q (w 0x25ac1f587e09b9f 0x374e1b787e09ba3 0x115422b80171b99 0x36b421d8dc91496) (w 0x361c6d78dc09b93 0x115422b83c7166e 0x9726d7cdc90876 0x36b43794dc18c3a))))) (q (q (q (q (w 0x192c2998d9e9b5b 0x7f43f0865507de 0x9540ee81b70376 0x36b413982750b52) (w 0xf1c00b846d0376 0x115c59b8c55022e 0x36bc000805708aa 0x373a6d6c43b1b92)) (q (w 0x6dc1db8c790ca6 0x183c1b283b69b5f 0x372607680e9164a 0x17f42ff84891ad9) (w 0x10c26b6c61d1ace 0x20bc1504dcd932e 0x37426e7c33b0fe2 0x37464b587790416))) (q (q (w 0x16b26d6cdad0de1 0x122464083750a5a 0x50c0324dd5876a 0x21641b78d8d1b66) (w 0x19f4323862b1baa 0x19d433d86790c92 0xf1c3078349016a 0x36ca6c6c46f006e)) (q (w 0x196c345863f0c9a 0x18840788db29baf 0xda41db86470ca6 0xefa6ecc365072a) (w 0xa246334ddb89ce 0x194c6d94ddd8b5a 0x377e28d868d0c7e 0x2d41ca83690b5a)))) (q (q (q (w 0xdc3e986151b1a 0x3c46c64de188de 0x11bc01b83c70c1e 0xf1c6f084891bb2) (w 0x1dec37b846f006e 0x97c14e4d8d8876 0x150a6f0c17d1bb3 0xa2c0c387431546)) (q (w 0x39438e8de10e56 0x5f421d846f06c6 0x64c6ea8dd29547 0x195432586590cae) (w 0x345458985fe8caf 0x2a1c341865705ea 0x7f45518a5d045e 0x5400b81bb036e))) (q (q (w 0xf1c6c68003068a 0x1dec21d846f006e 0xdbc25188588caf 0x73450b4aa3878e) (w 0x8dc0a185c9060a 0x1a3c1da80650b5a 0x10ec55183751b66 0x183c0788679016a)) (q (w 0x19f43248669006e 0x19ec31586470cea 0x375a032c3c70692 0x2d46ef85ad0912) (w 0x12246ee42379b7a 0xedc182c68d0c8a 0x8dc07886210c3a 0x1941b2839506d2))))))))) (q (q (q (q (q (q (q (q (w 0xdc1e3843b0dee 0x16b4341868e80cb 0xed61da848906ea 0x5c0dd82390ded) (w 0x11bc3bd8065002a 0x183a032c6570876 0x36fc1b48187108e 0xd141b2883c8c57)) (q (w 0x115c49580648caf 0x1966d6843b08aa 0x16b4323852f18cd 0xd2405a84890cf6) (w 0xdc1e3860f10b2 0x36bc11d84228cd3 0x196c34984238376 0x5c0db85311902))) (q (q (w 0x1dec01b83c70cd2 0x10ec237836f06d2 0x16b42968c808cd3 0x36fc42c80b50912) (w 0xda41b78669002a 0x10ec2378037078e 0x191c6d944898ef6 0xd2433a867b0c92)) (q (w 0x8c42b085988cd3 0x1a0c1ba8bff07d6 0x367c32586510d46 0x19a633480170376) (w 0x19a41a28365046d 0x8de01b83c70876 0x16f437987e90e05 0x2d433a851b0b5a)))) (q (q (q (w 0x541ca8dbf0692 0xf1c24c8489046e 0x1dec21d846f006e 0x336c1f58c9e846f) (w 0x6dc1458289076a 0x18ac6df860f002e 0xed61e3803701e2 0x195c310861d0609)) (q (w 0x18ac6df843b068a 0xc161e3803701e2 0x10ec2378237076a 0x366c37942378ef6) (w 0xc6c24c80e50e06 0x12260ab8db8876b 0x12243b387b70ed1 0x5c0dd82250de6))) (q (q (w 0x3c41828dbf0c1e 0xf1c24c8237076a 0x1dec21d846f006e 0xcfc610833c846f) (w 0x1944958236860b 0x115422b8dad0db6 0x18846b640658876 0xdbc0c187e0846f)) (q (w 0x12265ec8658876b 0x216431c800301e9 0x146e24d83c71506 0xa6a315c0151b1d) (w 0x12ac0324669861a 0x2c32032c43b08aa 0x1502349cd751362 0x216c19c46a3834a))))) (q (q (q (q (w 0x29dc14d48478bd6 0x250c14d485b8b7a 0x29de6ec8736942f 0x31c2541c1550d85) (w 0x1de43814aa38a3a 0xf8c1f585989627 0x11bc01b861497b3 0x26225ffc77b0876)) (q (w 0x36b436d4c7182ae 0x34560ab8320993f 0x35b60af82c504e9 0x36360af81dd04e9) (w 0x17f41f585c5076d 0x320442c4d8f8bfe 0x366e1b4836f0ade 0x1e2c32b82f90ffd))) (q (q (w 0x3c4104815f0c1e 0x1dec237803704a6 0x10ec22a8457078e 0x193449e8d9e8fff) (w 0x9540ee81fd0cb2 0x9d40dd81b70b4a 0x58c3ff4daf84e6 0x1a244a847ff8412)) (q (w 0x16f42d689210bfa 0x57c15b8d9b0bd6 0x2ffc12b827304e2 0x115c1e3849908de) (w 0x36ba490c43b08aa 0xdc4908163002a 0x10ec22b877b08de 0xda46cf49218ffe)))) (q (q (q (w 0x57c3c54951872a 0x16f42f54daf84a6 0x1946d689209b73 0x12841608dd09243) (w 0x11bc12b82710e06 0x10ec22a8457078e 0x367c25183b49b7b 0x7f46c686590c9a)) (q (w 0x6dc0dd8255076b 0xdc0b1801504e6 0x115c1e3877b08de 0x36f26c6c43b08aa) (w 0x2ffc12b827302be 0x248403287ff1b1a 0xa8c2fe47ff9b5a 0x254430749218b8e))) (q (q (w 0x183c251865692a3 0x25425ffc3c702c6 0x115c1e386130c96 0x10ec237803708aa) (w 0xed40dd49518ef6 0x9544a88015036e 0x115c1e38bff04e6 0x10ec237803708aa)) (q (w 0xda466e43b58ef6 0x1a1c350495186ca 0x16b2350c36512a2 0xdbc2e48bff8d1e) (w 0xd2442c86750cf2 0x24ec25182bf0d42 0xed4001825704e2 0x11bc22a8457078e)))))) (q (q (q (q (q (w 0xed63ff80650876 0x172611882290cb1 0x1a2a350c3cb0ac1 0x34e23ffc4b30942) (w 0x269413e4d398582 0xaec1924d8d84be 0x195c3478d909b7b 0x94c22a8457078e)) (q (w 0x183a6c8c3690876 0x183e22a8457078e 0x183a6e8c1630411 0x374430e843b1b22) (w 0x11bc03280f101e6 0x19621d83b50ef6 0x195a1dac255150d 0x36a232bc34306d6))) (q (q (w 0xbc0db4da98066 0x36a66d48473006a 0xb1c3d583b50645 0x13ec27086871ace) (w 0x2824332859f0d2e 0x115c59b8d6d078e 0x10ec11c8d8b08aa 0xc344fa43b580ca)) (q (w 0xc0c4fa87049ba7 0x19438184cf0dee 0x1541d04dd5876a 0x133c5c286fe9baf) (w 0x377637b86db09ae 0x377e0af82d104e9 0x10ec22a84991bb9 0x375403283b51b5a)))) (q (q (q (w 0x2e607880b8876b 0x16b41f785390d1d 0x1a446c883b702fe 0x183c3108daf17f6) (w 0x4d405c80070c3a 0x2cdc5fe8dd1057e 0x115c1e3825304e2 0x8240af843b08aa)) (q (w 0x2c562fa8b148d23 0x2fee148828f030e 0xed61da869100c9 0xe7a348c30d0c11) (w 0xed26c8c36b00aa 0x36ca1dac43b1276 0x2d4239899f072a 0x11ca1cac3490c42))) (q (q (w 0x18c407a84e11b6e 0x19446cf86650d2e 0x31e26dbc1b70d0e 0x146c27d84730a62) (w 0x36740db8d9f1b6e 0x5c1a2801504ba 0x194433a83950006 0x1a1c32d83b70c8a)) (q (w 0x115422b83c7166e 0x193c6cf425d8876 0x185431a8017002a 0x11cc29980b501ea) (w 0x16a412e83e907de 0x36aa12ec43b08ae 0xf946eb43958c8a 0x19e4343834907d2))))) (q (q (q (q (w 0x140008da9072a 0x115c59b83c704ba 0x1946d6843b08aa 0xf1c630425d876a) (w 0xf941f78bb0872b 0x29fa1cac3950a37 0x8bc54385311ace 0x367c0dd81b708e6)) (q (w 0xc00b801501ea 0x15bc5ff4a878ca2 0x7940dd45f38be6 0x2ec42cd83991412) (w 0x216434382390be6 0x1a1c3328631150e 0x9746d6839509ba 0x115c1e38065166e))) (q (q (w 0x19121cac43b08aa 0x2ffe1a48a878cf2 0xbc01a83a118ce 0x41f483e508e6) (w 0x319c01a84729b3b 0x2164322836b00aa 0x36760008d9d0d0e 0x72c151808f0271)) (q (w 0x2cc2d085fb05fa 0x11cc29981510306 0xe4c20f8db318ce 0x21642f98c790732) (w 0x19bc32886450c42 0x196c316863d0d0e 0xedc332869709c2 0x2cdc22a83c71b3a)))) (q (q (q (w 0x11ca059c43b08ae 0xd1400a80f50846 0x18c40598003002e 0xf1c6ce86650d2a) (w 0x10ec22b8b3708aa 0x11541e38d9d072a 0xed412e8457166e 0x2ce21d8dad00ca)) (q (w 0x2cc3798da70e05 0x12641e38d9d072a 0x10ec22a8457166e 0x2ce48483b500ca) (w 0x2474464880b1371 0x1bb439b876f04be 0x374c38e41518e4e 0x14220e5c7290e36))) (q (q (w 0x17d42d6425d828e 0x21142c18838872b 0x146e28d8c608847 0x6ea316c0f11419) (w 0x5c00a863d8472 0x13746ce83b70c42 0x146e28d82f50c5a 0x1edc3d684230e85)) (q (w 0xfa41f789610e0a 0x18b2211c4cf18c2 0x11ca1cac25b072a 0x540db83750512) (w 0x16b43108017068a 0x137421d868f072a 0x5c00a81b68513 0x6ea337cc630c42))))))) (q (q (q (q (q (q (w 0x321c00b80150462 0xa241ca85c70c42 0x19bc0bf81870d1e 0x1a1c33283b70cfe) (w 0x108c26e843b1b3a 0x126459b86f30a36 0x10ec22a8457078e 0x31c43a342898e06)) (q (w 0x27d21cac6ef0ed2 0x5ea211cb550612 0x8e42cf417b8aca 0x16a4527860a8a37) (w 0x61c4b085370ada 0x1a5616e87dc8cdf 0x1314506c4bd077d 0xed414480b298cf))) (q (q (w 0xe54394406580ca 0xa263db86f28167 0x24240d585d500c9 0xa1e14385ac80cb) (w 0x2c821cac7b30db5 0xed612f830d133a 0x36d2590c2250669 0xbcc32e406580ca)) (q (w 0x81c10189d298e3 0x33164d18cc49b3b 0x2cb26d3cbe318c1 0x2ff26d4c25f0f76) (w 0x22f45874bfd84a6 0xc161828241048a 0xce419f82450611 0x36ae03286f0961f)))) (q (q (q (w 0x9f43f782610fb1 0x1f623f7c2e10506 0x1f6419e4db385b6 0x2c3c17182db0612) (w 0xc8461287d8961f 0xce418387d88643 0x1f644ef4db5867e 0x277e6da82db1396)) (q (w 0x99415a8c090531 0x2f92604ccbf03ae 0x16941374db79492 0x375e29781909bab) (w 0x377615c82c50cb9 0x30aa662c5cb1989 0x754205855917e6 0x172c3d685130bce))) (q (q (w 0x142421086c083ab 0x378e1e08a089bc3 0x1b6a6f2c1711145 0x12d463083e91132) (w 0x24243d184870dea 0x1c0c34a87ac9133 0x1c2a6f3c1570d2b 0x1edc37b4b2f965e)) (q (w 0x37a418287449bd3 0x1a52597c065165e 0x1bfc6f38b2f0636 0x1e8c24c84cf096e) (w 0x2e5234ac8991212 0x242437f489982e2 0x238607288e0965f 0x1c0a6f3c31115a1))))) (q (q (q (q (w 0x133c34a892b1b52 0x1a5637987a30932 0x172c304831317e5 0x1fb607f87ec9b53) (w 0x1bda6f4c0ef1b89 0x1bd43818deb9ba6 0x23c11588d09bdb 0x4b409c81e30d56)) (q (w 0x5c30b862f0c76 0xb1c09f8c8904ea 0x11cc07680e91bda 0x1b6c22b8c6107d2) (w 0x13e424384cf0876 0x12d425b8695165e 0x2f9c3a1408f8f46 0xbac1228876825b))) (q (q (w 0xc346da8691067a 0x1d146d4872a8273 0x1e8c25b8499099e 0x78e0478b2f02ae) (w 0x2a0c4fa82ed126d 0x78c09d84cf0e06 0x1e8c25b808f165e 0x1cac5878736811f)) (q (w 0x1c246e9870a83c7 0x4e43a2422b8e2e 0x19411581e31b52 0x1a541368499099e) (w 0x4e604787a3096e 0x75618d81d50e6d 0x14cc0728bcf0e01 0x31841f483ef08e6)))) (q (q (q (w 0x9442d48dab03aa 0x12d404781390f56 0x1264267843b096e 0x1a5413687a3090e) (w 0x16b2047cb2f09f2 0x2e446541399bae 0x115c00b813505a2 0x2ff4129820904e2)) (q (w 0x19421d8695011e 0x1dea047c7050f46 0x91460440b981ca 0x4d618683370482) (w 0x1b6a0eac04f1afd 0x1014279422b97aa 0x32fa317c9f511c6 0x5c307463b8622))) (q (q (w 0x2f5625487028d2b 0xd220f7c1ef0bdd 0x1eec38143b18762 0x39425b86f50c76) (w 0x1e8c24c8c9f0ef6 0x23c11586f3011e 0x269c5f987768f77 0x1c5c3bd85cb01ca)) (q (w 0x542604c0650e12 0x363437a4151821e 0x5463dd892b02a2 0x273e39b89cf14ed) (w 0x65c0de82131351 0x9e4422800f00de 0x33406989cf0f5a 0x30243bd80e502a2)))))) (q (q (q (q (q (w 0x24ac3d184990876 0x195a0a8c08f0f76 0xeaa13cc6f90946 0x115c1a08279010e) (w 0x3c423783630de2 0x19421d81510ef6 0x5463d1808f0f76 0x128c21d865708ad)) (q (w 0x5460a886f284f3 0x1eee00b86570c1d 0x9c413a845704ae 0x9ca4d4cd990876) (w 0xa6a34ac4570d2a 0x273e07286f70606 0x273c13c82510d29 0x10ec22a803701d2))) (q (q (w 0x172c171813494ef 0x18ec53b86e10dda 0x24ac07284670dea 0x54464f808f0ef6) (w 0x8ac047843b08de 0xb244d44a77811e 0x2f9c3b549a9806e 0x67429a87009813)) (q (w 0x2fbc150856d02fa 0x15942d482510622 0x2f9c38046958d2a 0x1a546bfc369197f) (w 0x39464f87030f42 0x11bc4d4803706c6 0x3a421d84550932 0x29dc36d86f50ef6)))) (q (q (q (w 0x23c115808f02a2 0xc34122833c8d2b 0x1c5c0ab832c9353 0x323253bc70b0e12) (w 0x18ec646c4550932 0x1cac3a285cb0172 0x19453b843b02ae 0x1d142e58c8c8173)) (q (w 0x1dec072863b1352 0x10ec53b80b903c6 0x78446540b980ca 0x8241388457002e) (w 0x94c5fe877b01e2 0x19421d892b0172 0x1a545978151011e 0x78e21783be8173))) (q (q (w 0x128c12b87bb04e9 0x115401b87ab058e 0x1cda34ac43b08ae 0x1a5423747bb9812) (w 0x2e421d808f0ef6 0x272a047c70502a2 0x2f3a05ccdb5136e 0x8b4194415184be)) (q (w 0x16dc3e2469585e6 0x8f446847c5979e 0x29de10181909353 0x254625089510b59) (w 0x1d9a597c7910de9 0x2cba526c733149a 0x4ec1ca8703180e 0x302419087029813))))) (q (q (q (q (w 0x1bdc6d589091256 0xbec09c4c098de6 0x4e614782910bea 0xa9c2d6852d0d1d) (w 0x71a296c5bf0bf2 0x1a3e0b88c250fb2 0x32360cb806f0379 0x114a6c6c0110c41)) (q (w 0x1a0c1a3837504f2 0x192c32886650c26 0x14c410380390322 0x10ec2398c830526) (w 0x36a61a2845684f3 0x115a664c3451991 0x192c3328613068e 0xfac29882070322))) (q (q (w 0x3c42ff8d090b8a 0xdc03282f50fa6 0x23c3bd843b08de 0x36ac5ed86f4868f) (w 0x136c03282788a63 0x23c17a862d09ba 0x4fc6ad811484f3 0x1e8c1e383b70db6)) (q (w 0x10ec22b84dd09b6 0x17ea3e9cc09011e 0x8440de4d098aee 0x1bc3f6819b108a) (w 0x1c0c00781711bca 0x63a6adc0d3019a 0x168429c879305ee 0x1cd41b48be50ade)))) (q (q (q (w 0x5c4016806f1772 0x3340328d5b001e 0xb2c2b04bb981a6 0x8f438083271366) (w 0x4ec54182ed02a2 0x3c5e187ed01fe 0x1bd4193c6ff0df2 0x1944356892b1772)) (q (w 0x1e8c22b83c70d0e 0x10ec29880cd01a6 0x137426d84d71812 0x1ab63e98dab011e) (w 0x18b421d8cc908ad 0x3cc604808f05ea 0x4ec49b8a8297cb 0x1bfc37c80870252))) (q (q (w 0xbd413c80e517ca 0x136c26e87d30d5a 0x36ac0478c0909ae 0x10ec2df895084f3) (w 0x2ee46c4864a8d5b 0x1e8c1e38cbb1256 0x14c4047843b08ae 0x1cb2298cdab1812)) (q (w 0x1dec0728bdb16a2 0x1f4e2988dab04f2 0x1aa4380836f0cb5 0x128c37a8151064e) (w 0x11bc072808f096e 0x2d1c1e3877b0876 0x33406987a308ae 0x9e46d585310fa6)))))))) (q (q (q (q (q (q (q (w 0xc9e0478c090876 0x14c636f81510dd5 0x2c946e0868d1869 0x1ff407483450cae) (w 0x29746d583690a62 0x10ec237803701ca 0x23c60482790ef6 0x1fec42247d3864e)) (q (w 0x546cb86da92a3 0xb2c1198d96968f 0x184c11b86150c4e 0x8ce21d846f006e) (w 0xf1c1198327168d 0x9e43bd87d30f46 0x1ff4032808f1812 0x3a46cd85308467))) (q (q (w 0x3946d582330006 0xc9c3bd843b08de 0x23c3d183c704f2 0x302413c83470ffa) (w 0x255c64d42338de6 0xd8c65f423797ce 0xc8a13cc473133e 0x359c193c5fb0b26)) (q (w 0x16fc16485db1222 0xc8c2fb859a868f 0x9d40b281e503b6 0x191c1198065058e) (w 0x137426d83c7076e 0x33da298c345011e 0x39413c4615858e 0x14c437b87b30172)))) (q (q (q (w 0x12dc38184d70876 0x28e41914279811e 0x2e1430a86f68a63 0x8cc24c83c704f2) (w 0x23c26e84db099e 0x135c37f87a30ffa 0x95c3564279811e 0x9e437a46158cae)) (q (w 0x79400b816484f3 0x191e16485db04ea 0x46a32bc5770b35 0x2c9400a80171b96) (w 0xf1c1db82331b8a 0x1b6c04784dd09b6 0x1e8c13c86ad8ffa 0xbf213cc0650de2))) (q (q (w 0x190c335852d0c8e 0x12843ff86650d0e 0x115c10585bf18ca 0x10ec237896b07d6) (w 0x19421d877908aa 0x14b613c8233011e 0x3724323c2c717e9 0xd1401b83c70946)) (q (w 0x9e43bd843b08de 0xc7c13a47d38466 0x36fc307811b002e 0xdc1e3843b01d2) (w 0xdc3d5864711a6 0x11bc119808f0fa6 0x1ffe13c877b0876 0x128c05c8b270729))))) (q (q (q (q (w 0x32ec1b487bb025a 0x39427c83c7068a 0x2e621d846f06c6 0x171c096c65511bd) (w 0x17e42ff8a3b03be 0xf8c1f58bd90b3a 0x2e4251869319b6 0x39423780370ffe)) (q (w 0x9e4047843b0ef6 0x2e63fe83c70a5a 0x3a296c16504e5 0x12ac37f47bb80de) (w 0x17fa05cc6f50172 0xf8c1f5859d16da 0x2e605c87a28fff 0x1f4e21d87d308ad))) (q (q (w 0x319422b84a10c29 0x2bda30ac43b0b7e 0x1c5c4f089b71396 0x1f4c38581570c2a) (w 0x1c2464f8233011e 0x1dec21d846f01ca 0x126413c80650172 0x8cc32384568c2b)) (q (w 0x10ec23780371b5a 0x191e05c82790ef6 0x128c34987ff19b5 0x1c2c0ab8457078e) (w 0x327c04786150c8e 0x11bc01b80e50e12 0x19405c877b0876 0x9e621d845504f2)))) (q (q (q (w 0x1c4a30ac1e102c9 0x2e421d827910d2 0x194c58a40b980ca 0x11b41b48139051e) (w 0xe6a13cc2530876 0x33241db86478786 0x11cc6d480f10c42 0x10ec5fe806504f2)) (q (w 0x137426d82330172 0x14bc1ba4279811e 0x19442fa86830b5a 0x11b409c8291051e) (w 0x5c41e413989ba 0x3c422b8273078e 0x137413c813908e6 0x2ff4129806509b6))) (q (q (w 0x2e4119808f0876 0x196417d8d8e80cb 0x5c0f086210c2e 0xf1c5fa82731242) (w 0x217c3bd80f108ae 0x2ff4129810f00ca 0x2e4119808f0876 0x194356822a80cb)) (q (w 0x19621d84550172 0x255a047c9570a7d 0x2f3c3c7829f043e 0x4e60ce80b98f8a) (w 0x372115cc011179 0x37605d800901fe 0x228a115c25f0455 0x5b4467423382d2)))))) (q (q (q (q (q (w 0x30943ec8d1484f3 0x263c46781d68d5b 0x71c107884517c2 0x5c404387178386) (w 0x1f4e09f81148f8b 0x1f723ffc4a908a9 0x1f7614182dd05c2 0x195a38bc1710e2d)) (q (w 0x9c457485f9472 0x1f5a013c5250a46 0x1f5e13e828304c2 0x14d2457c4d70ef1) (w 0x33aa46fc5730316 0x2c562e08af78ab6 0x17ea515c56d1455 0x31dc6494b27840e))) (q (q (w 0x167c1f3859a968f 0x2ee624684c896db 0x2f665a4898f004d 0x14c25f0c37d077d) (w 0x22cc56b453185ee 0x8b432b4be58592 0x2ff6029811697eb 0x3322600c56d0a85)) (q (w 0x16041c64c098a92 0x319600b8804986b 0x3a418c4a91061 0x83c0d4495392a6) (w 0x12cc25087e08353 0x52c2108508993f 0xbb409d83389977 0x30061b18c00997f)))) (q (q (q (w 0x33ae26d85c51279 0xa6413289450f1d 0x53e0a78936928b 0x9c413982c502c9) (w 0x356e1fd83be99ef 0x31c22b4c569077d 0x4c13a4c7185de 0x4d62e581349b13)) (q (w 0x10ec22b8dc30c1d 0x344e68981909b1f 0x1fc26cdc1631b5d 0x36a619f83390422) (w 0x36ae23880e50d25 0x27d26d6ccab0c11 0x172c3038daf880a 0x370e17086f29b83))) (q (q (w 0x25026e2c14b1815 0x377c3594dc982fa 0x27d46e0878c9baf 0x14923c6cb550612) (w 0x26ba0bdc52102f6 0x5e42924b5599c2 0x21b43e74ded86ae 0xfac6dc85f89bdf)) (q (w 0x1264253849b19b6 0x212c3bd80370f46 0x1c321f5c43b09ae 0x154c378477b8aa6) (w 0xd0449147a380ca 0x1efc5aa89129247 0x119c2288db5010e 0xfac37c839504da))))) (q (q (q (q (w 0x7121f5c6db0f46 0x21c37c4b558fb2 0xb8c16d88a916aa 0x1c0436d87a307d6) (w 0x2d562a9871887d7 0x1eb43e783db0f19 0x160c471478d96aa 0x2d5466dccab1396)) (q (w 0x1234317478d8f1a 0x18be65587ad13ea 0x36e623384f90e0a 0x2f5c6708db5135d) (w 0x21c3b481571226 0x2c3c0ab862e935f 0x36d44d787529b6b 0x9b423384511b72))) (q (q (w 0x36d62c1853e935f 0x714043851d0ea6 0xb6c4e587d91152 0x1c043c689af05c6) (w 0xfae03286db07d6 0x9e43ec88a9037d 0x1bcc28e8c2502e2 0x1c523c6c7a307d6)) (q (w 0x1d3c39285530f8a 0xfac032878d0dd6 0x1c521f5c0650aa2 0x151c032478d8aa6) (w 0x25721f5c3eb135f 0x23c2a04db9842a 0x37c64a18298811f 0x24f26f9c5630f9d)))) (q (q (q (w 0x154c0324df58b42 0x37e609d81149bef 0x363a6fdc4b508a9 0x4ec08a80ed01d2) (w 0x18543c14d8f93be 0x363c37a46158412 0xfac6fb8de90de2 0x363e0fd8dd687d7)) (q (w 0x2f626fecc33077d 0x15440324bd982e2 0x36d21f5c6f707d6 0x21326dac1d71152) (w 0x1f14370484d869e 0x7a42914dff8e16 0x5f46004e019136 0x380e2c588e29803))) (q (q (w 0x226a702c61d1bb9 0x26ca703c5e70b5e 0x10445044e098a96 0x38366cd826e9c17) (w 0x2822707c4cf0bfd 0x14408c4e11878a 0x365e0318d969c27 0xb9a701cdc11c05)) (q (w 0x37046ed4e158556 0x15940f788ce9c2f 0x2b3e6458ace83df 0x21ea70cc5f70b39) (w 0x15546504e1b80aa 0xe6a70fc2391c3b 0x8b46ee4e21882e 0x38962c1895c9c47))))))) (q (q (q (q (q (q (w 0x9ba694c5711a51 0x385c3044e2782be 0x38a602a81b89c2f 0x331a715c3890a81) (w 0x97c66143dd87ba 0x26ce2a389b29987 0x3312663c54f19dd 0x62c6284cc583a2)) (q (w 0x216e2d9885a98a3 0x36fa4e7c285139d 0x54c65b4cef8066 0x330616a8cc0996f) (w 0x1e424e7c5f1139d 0xfdc29e4dbf827e 0x105c02d883c9c5b 0x38be09b8458907b))) (q (q (w 0x46a718ce110b39 0x16cc1504e3380be 0x15d42b78c849c6b 0x38e60f3859a9c6f) (w 0x15541cd883d073d 0x38ee2a581b4907b 0x9ca119c8450465 0x202c0944e3d82c6)) (q (w 0x17a42d788ce9c7f 0xc1c4a187f70aca 0x2672467c33f0672 0x51c573499d8b6e) (w 0x39060c3829095cf 0x390e30b8cbd0a09 0x1dea3ebc8450fad 0xc7c459477b8aa2)))) (q (q (q (w 0xb1c49187fc9c8b 0x391e2db829a9247 0x87c1b188e10ce5 0x14740d0895d0a82) (w 0x39261c1800e91c3 0x28764228a1d03ad 0x36d2725c5af0bd5 0xc4414c85b704ca)) (q (w 0x87c11b4e4d833a 0x39462a387009c9f 0x8da729c5470e49 0x147413c88e11c9a) (w 0x8de0328e510f46 0x248a470c2b904e1 0x248e37983eb0a3a 0x248c7298b7b0ee5))) (q (q (w 0xfae1f5823700ca 0x1e8c1f58d591131 0x37a43e286ea9247 0x8dc3b985470e9e) (w 0x248c2a887a307d6 0x151c3a7423780ca 0x1e8e12b827287d7 0x4523e2cd670651)) (q (w 0xc40c9492381d2 0x37a62e685e69ab3 0x2bca726c2370df5 0xd4c419817b004a) (w 0xc346e04e538a3a 0x395e66d87ac9cab 0x1fc272cc02508c9 0x9d272dc33b0486))))) (q (q (q (q (w 0x216a0d9c32b0366 0x16cc580485b89ae 0xbb407286730536 0xcac15b8d1b022a) (w 0xb1c0d94e5d8472 0x397438d811b1cbf 0x172c35a87a09cbb 0x397672e86f08d6b)) (q (w 0x15c07484191c85 0x361c08d81150a12 0x110431089fc9c87 0x141c2088c851096) (w 0x395c382484b89ae 0x45402b80e91096 0x29ac2958d870236 0x397472184990dee))) (q (q (w 0x363c4e5484b8de2 0x5044254d8f856e 0x30de61b85069097 0x250c0d082510541) (w 0xadc17189cb04e2 0x39760d081d69c87 0x1d02425c84b0db5 0x229272fc4c31cbe)) (q (w 0x16c42d9829d0aca 0x392c2f585ef114b 0x397c37b81b3056e 0x46c07282370df6) (w 0x397e2b28b328367 0x1cea0d9c1b30de1 0x388c1944e619ca6 0x398e6b38e23864a)))) (q (q (q (w 0x1bd4379884b0365 0x22942f541b3822a 0x22962618b331c96 0xbb419182270d55) (w 0x9d412881630536 0x1bfc45282b704e2 0xbb468448a59ada 0x1bda732c6b31c97)) (q (w 0x367a452c6fb114a 0x212c4524e6782c6 0x1bcc07282371b0e 0x1bfc72986f8914b) (w 0xfa46424e6980c6 0x16ac12b879d08e6 0x212c7348e4c990b 0x229637888a5022e))) (q (q (w 0x6cc452813f0e55 0x1fc40d08e348367 0x1bfa3f8c33b0bd6 0x390c3f848a59096) (w 0x272c72f81d68fe3 0x3943f8830b060e 0x130c72d47f18986 0x394e729883a9cbf)) (q (w 0x397c734c5651285 0x9c415b8b331ca6 0x45c0318057190a 0x1bcc6c3852b0fe2) (w 0x7940ed859e8fe3 0x1fc63f886f0990b 0x46c378805d0d85 0x22943f8813b02b2)))))) (q (q (q (q (q (w 0x2cba3f8c1b31c9a 0x130c6c78da90276 0x1c6c39787331b0e 0x8dc0d987f10e12) (w 0x75a0d9c6db1096 0x7c40df471b8422 0x16cc19889430bd2 0x277c0ce8bcf053e)) (q (w 0x1f4c68f83248663 0x9c412887f1827e 0x894562484b858e 0x359a452c32b0236) (w 0x6744254ac5846a 0x14740b988f09a3f 0x347e68f86f29acf 0x1bda726ce4f1935))) (q (q (w 0xca268fc1b31a3e 0xbb415d82cb1aba 0x39409f82a10fe2 0xb2c32e47f18fa6) (w 0x2b141954d5d8576 0xb4432e4ac5864a 0x390c1984e4f857e 0x277c09d811501ca)) (q (w 0x6ce0d98d1f0de6 0x398c56281c91bb9 0x1b6c0d986f48663 0xc4413282a08367) (w 0x15142db82989a3f 0x1dfc1b1856d05da 0x394e23884750f92 0x1dfc2b6896d08dd)))) (q (q (q (w 0x33e4685496d8bfe 0x35bc0778c830ada 0xa8c6b04cf981de 0x1e0c1018cfb03c2) (w 0x824669829118aa 0x1f2267dc0ef04a6 0x22045ee8c019802 0x119422480da9103)) (q (w 0x35be1a984c3120a 0x94c1048a7319f5 0x14ac62a86f301de 0x76c19541b38366) (w 0x2202539c2c504ea 0x1b6a440c4d701de 0x25a41df41b38366 0x39ae63b820c9cc7))) (q (q (w 0xefa0f7c1ef1c0d 0x15442cc4e6d87ee 0x14fc20083be9cdf 0x118c45483590a82) (w 0x14742d885cf0b9a 0x39c611c86f088c7 0x384a739c14d0649 0x261c0074e1381da)) (q (w 0x8e416587c49ceb 0x1a8c00747c5958a 0x249e10589269cef 0xeee1dc83bb09e5) (w 0xb9a279c5b51099 0x110423842e7855a 0x157c6a74e7989b6 0x172420b859f0b3a))))) (q (q (q (q (w 0x110c68045c98d16 0x141c50a8a509a03 0x5fc4294a51991e 0x102c28d4d4f85f6) (w 0x39ee2f385170ab2 0x2e60ce880b0171 0xc8a405c3411795 0x69415082ed1ce2)) (q (w 0x9c4128800f01fe 0x35405c8e7d858e 0x143a05cc1b3019e 0x15142058811080a) (w 0x48c027803f0746 0x11941a080ff034a 0x4ac03d800e9cff 0x2bf417683250276))) (q (q (w 0x2342740c19d0532 0x2032738c13b1ce2 0x11943bd8e711cfe 0x11241638e81088e) (w 0x117c1c885b90b6a 0x2e40d986ff0986 0x3c66686f8901b 0x112473e4e7f81fe)) (q (w 0x7c73881229cfb 0x6cc73f8e811cfa 0x11242dc8af30986 0x203405c82c71392) (w 0xe2440840b98dfe 0xbb459c85cd13ca 0x130c52b81a50542 0x375c72582a0901b)))) (q (q (q (w 0x9c438582510b4a 0xb440682b71c86 0x390c6d4480d834a 0x2f2a52bc74713cb) (w 0x4e452b8801101a 0x33c06a800f034a 0x202c34e480d8986 0x55c365870b1002)) (q (w 0x69409c880d02aa 0x1a7606780d5001e 0x202e26189e51cc1 0x4e440581571cc1) (w 0x3544ba869d0366 0x4e60d980b9019e 0x16e457e8bd1001d 0x1a7657989c90892))) (q (q (w 0x202e2678b850ded 0x1a74072880d88e2 0x130c09c89c90872 0x1bcc37f80b90366) (w 0x4e649f824e8173 0x1bd2127ce4d0531 0x26a4541469d96f6 0x2e434e493f8276)) (q (w 0x18b42fb8d0092eb 0x8ec20f8d9b0b3a 0x1b2c385873b057e 0x8243c182b71b52) (w 0x363c6d4470b8ef6 0x1d1a4d4c7090e56 0x1e0c38582b71b52 0x1a403780711352)))))))))) (q (q (q (q (q (q (w 0x3c3e0802d0252 0x33c4ba84c30172 0x49205cc1b301aa 0x6cc4ba80b90f82) (w 0xf346ad40b98de6 0xadc6d486f68e17 0x474405879d04e2 0x20324d4c0e50986)) (q (w 0x25d44d489c90872 0x2e407281b30986 0x80c32f40b98de6 0x318c3168d0117f6) (w 0x94c6cd844301e2 0x2036104878303c2 0x20344bac0f3144d 0x18742f9480d84a6))) (q (q (w 0xa3c316818508d6 0xbe46278a7f1242 0x94c1048163101a 0x2e605c86fe88d7) (w 0xcf419f82171395 0xd4c5cd83ae8be7 0x2e84219462d9956 0x18b61a9862d075e)) (q (w 0x203625f844708b9 0x2d0a4d4ccab1b81 0x39024f2c28510fe 0x3b46eb4a2784a6) (w 0x5045fdc11514af 0x356e15b89cb03f6 0x26226c7c16904f5 0xb1c3954dc181ae)))) (q (q (q (w 0x390e6c38dd69c83 0x9f2725c5b108b9 0xc3c5a54e6181ae 0x2dde09e8b76861f) (w 0x158c2618ddb1709 0x1e0c37a4ddb979a 0x130c3d68e7d856e 0x61c47a4e7f9ba6)) (q (w 0x72c72b87250d7e 0x17c473f86db0e0e 0x111c48284e70636 0x1edc5e68ddb10da) (w 0x1ebc17348f58986 0x130c3d684471732 0x1ca40fd8e4285cf 0x17ac3f482b71396))) (q (q (w 0x55c6194b998986 0xc3e2c3830e9c87 0x39fe26187ad1396 0x2e6c3cb87af1c29) (w 0x3856276850d07f6 0x45c09d80e51b9d 0xe242a24dcf8236 0x45a1c4c5850346)) (q (w 0x272c39481fb14ae 0x46252bc2b705c2 0x32fe0778cd3197e 0x32fc39c89431b9d) (w 0x2ccc2b285b30e52 0x24143a9806314ae 0x1bbc2618b990b62 0x15b449847198e32))))) (q (q (q (q (w 0xc2439286bf0c16 0x1ad407787831cae 0x15b467646bf8f6e 0xc2439a860b04e2) (w 0x1afc0e5872d1cae 0x1edc35a85f10636 0x15441f541cb9ba6 0x1b6c0e58e5707d7)) (q (w 0x21b422384e7120a 0x2f343d682b71bb6 0x16cc13d41cb8986 0x1afe17087e902e2) (w 0xefa52bc4250a19 0x36a173c2e71c2a 0x1843694cbf8176 0x2f34276886c99db))) (q (q (w 0x21b45cf8bca9b9f 0x19725cfc4c31022 0x5043754ddb85f2 0x3a0625785089c2b) (w 0x89c1944e83882a 0x36f61788dbc9d0b 0x3a12743c1410db5 0xbe47064e8585ee)) (q (w 0x383612989751a02 0x9bc4ba8a5b1b35 0x25d61298d011c1a 0x7ce05581f315c5) (w 0x2b8a52dcd590369 0x182a04ec9f7013a 0xb8c4e583090b0e 0xb6c04e89ca8b0f)))) (q (q (q (w 0x54c72d409d85c6 0x6cc2b78e1495c7 0x38360a286c09ab3 0x2b142ca8c810d0d) (w 0x28543434e158656 0x238a3e2cc8f0f8a 0x2fbc3c1872b0612 0x1ad415b859b0ada)) (q (w 0x396e2a987a10ab2 0x1cb40a98ccd0105 0x1f82041c72b0d92 0x8c415b8e899912) (w 0x10446478e5b0452 0x1bcc282849f0a0e 0x1e444d2872a9cb7 0xb8439d8b8f0f72))) (q (q (w 0x2e3e44385d51cb6 0x54c72dcbc3001d 0x1ce4666cb8b199a 0x1ca46ad87830dde) (w 0x1d1c3a986d905c2 0x141c4438421171e 0x2a4473e4b8f856e 0x2a4637984cf0b96)) (q (w 0x2a446adc2e10ded 0x2e3c2338c6f0d6a 0x161c1df4a918de2 0x14142678b8f8dee) (w 0x131c233850518de 0x2a465488499097e 0x11ba73ec2b70f05 0x16ac3ce86b3006e)))))) (q (q (w 0x167c1388ddf0402 0x1b7a280c5010b32 0x106c1968a050106 0x51428085030816) (w 0x156435a813b0282 0x20e16d82b70f42 0x133c27f83031855 0x1bdc3d085590106)) (q (w 0x1e842b185531cfa 0x20c6e186f68107 0x27436140838e0a 0x131c20585871922) (w 0x2e3c267850311d2 0x126409d8467028a 0x1c1437b84c7097e 0x20e3788a910106)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,792726454290980997),(17,792726454291046533),(19,1017930077441392789),(33,13825794191),(50,6980034645),(59,92918531629193),(60,923348437818286213),(65,5132004291243745988034688287694912),(69,900812294652559497),(70,123159329702032),(71,1144041314113142950),(89,628950009975867557095984758808),(92,76776124638478873618284631),(94,108312298430598),(100,100067639189659),(110,954863736451145863),(111,116560313385109),(113,99517144965267),(150,2361467000100808409132),(154,631425892489710327135999434904),(156,1144019871287615632),(167,53330676531217),(168,1040432131384615062),(189,9335070422577039343748),(212,1035927981732978822),(214,19647332235249081842548777),(217,1139537711398584407),(229,77078356066360934893363287),(231,4648863265240792809516),(234,905332389906620425),(241,1013429776953229457),(247,9335115475068671918248),(249,62871669742819887916654734),(258,30239925592079),(260,3691421732),(268,139100369068205),(272,16040902799),(277,869298644213735593),(281,9334876759546322591913),(283,16979255381),(295,9371986421575635509414),(302,53332488618049),(309,109960827248721),(316,139103388934313),(323,4501446951832817950759),(324,1148557007965921332),(345,38387453479846891496267846),(371,42374274372413433779157852300279906457),(373,138551150149807),(383,1432213955031851062),(384,4648867771589467684908),(385,106115690905654),(386,1148524019999645856),(388,140200686117036),(391,1148541613930717359),(392,140200551833772),(395,9371810781190369230996),(400,1139516820744904864),(403,4686022493804511608892),(406,1148557006153900192),(408,1819524072808554528),(419,1819524076835184693),(424,15436079215),(445,1148544913740783817),(452,1040455772629491847),(458,106113677393944),(472,1459209714809741316),(474,77077507372001861825790112),(475,224306412503116),(477,123160269340877),(494,15905980557),(501,15436677225),(502,96113661366432238636785710),(505,968384434159108228),(506,69824827482185),(529,140204712902849),(534,999917328266616967),(538,68725181653069),(539,9334921796642577686697),(561,626473528496969908161036492948),(565,4685864841428603412521),(580,30829748465705265861550086),(625,4649007398023202455628),(633,139102382563529),(653,486445939729899561),(662,10773137257317372592132),(664,572024227247915055),(676,56631426146377),(692,1139541012484047021),(703,13503584176538181550119),(740,980486898346122076380306292777),(761,1139516820409344160),(775,3136315827283694764036),(776,213856219611140),(777,216055242866692),(778,1315081331319046148),(779,218254266122244),(780,50583239565348),(781,213858904293420),(782,222652312633348),(783,3318039),(784,224851335888900),(785,1126024165750956215),(786,21761550277852453192908804),(788,3318025),(789,468412297619251205),(790,631425892858735287750234341512),(791,9408979011457261248700),(793,3252503),(795,9371635122109512581172),(796,3350807),(797,1148518521837527190),(798,468410098126192648),(800,3219749),(801,3252517),(803,3837341644433029382212),(804,3186983),(806,3252519),(807,3285287),(809,3350823),(810,216057927548972),(811,572016533283668015),(812,217707194990636),(813,213861052039244),(814,222105241501740),(815,224854020571180),(818,216060075294796),(819,220458121805900),(820,1148524020133937302),(823,77077211823232327721869353),(824,3350847),(825,1040435979809554582),(827,3252549),(828,3318085),(830,3187015),(832,3252551),(833,3318087),(835,222657145061452),(836,26643054691),(837,217709342736460),(838,27381252195),(839,106115020169352),(840,1148555358832697527),(841,6752183940747769995358),(842,35737819275296),(845,3318111),(846,12214345781),(848,1639378441399410732),(849,1040455772025577607),(850,6644211748),(851,8338811117012024787004),(853,2213848004917117108228),(854,9335065917328211648665),(857,2213848004917117394950),(858,140204712886445),(859,1148555906575147156),(860,99517144924307),(861,1148518522240204950),(862,959350843269857414),(863,1139531664957284521),(866,756683907134595081),(901,131406270963909),(907,139100369002632),(908,42208120872938202936882688280627232855),(909,105015844151468),(952,463922444504809545),(953,126456051867702),(954,689131017068421254),(955,104465887043734),(956,69827377741886),(957,13423149161),(958,563009333223923780),(959,69825297276990),(960,110511187443849),(961,4026982453),(962,1148536116574019782),(963,3837386676579804168214),(964,463922444504735766),(965,2576009637332894140240437096529924),(966,126455112343654),(967,130857387319462),(968,47832447057945),(969,69827176489022),(970,7859263343236157448361),(971,140203706269907),(972,12483518613),(973,67624126308374),(974,51682885394454),(975,34088551882774),(977,3557064723),(978,99516071190662),(979,1013428127551529110),(980,968391031363379333),(981,4362510386),(982,140204712886460),(983,990909030104211609),(984,192970331111500),(985,106113677860960),(986,869278850789474400),(987,1148557007965921461),(988,66497598484775708381413400),(989,761192459464155268),(990,60480052396080),(991,689133215487361088),(992,123705863905344),(993,8191322753158112985223),(994,38386973864496026238656544),(995,1040449724912705683),(996,572017632124526614),(997,100617260548159),(998,1139527817807634633),(999,140204713017532),(1000,1013428127148482695),(1001,4362280982),(1002,32989040255012),(1003,1139510223205376148),(1004,106115355779241),(1005,626473224678572532830096982048),(1006,77078356052833091903062164),(1007,7379386762146062336052),(1008,3320765255823988736044),(1009,98416291004548),(1010,117110606307475),(1011,117110136283270),(1012,1139548159443738805),(1013,990910129817165977),(1014,855784545856987271),(1015,9408978994412616229012),(1016,14905793468156801982489),(1017,105007722922016),(1018,112713432350856),(1019,105015844151461),(1020,100617327526020),(1021,855784546259771542),(1022,5839167556),(1023,68725986992210),(1024,116010759012502),(1025,1139534415481462938),(1026,46733808074805),(1027,968358042658717828),(1028,118207768879236),(1029,1013430872705851456),(1030,139102919499972),(1031,69827377766453),(1032,119861063303365),(1033,117112082866324),(1034,959350843269759108),(1035,117108257235078),(1036,35738288988192),(1037,88515048603696),(1038,905311496300576913),(1039,117112082473093),(1040,69827377725500),(1041,124258841370820),(1042,15168315597),(1043,571992890495336480),(1044,139102516822221),(1045,990911779084845262),(1046,571992890495352870),(1047,869298093920936096),(1048,4686035998007666155573),(1049,124259109773476),(1050,5570527285),(1051,572008834085085222),(1052,140204713033950),(1053,900803498021822473),(1054,222852783818390858872406556678),(1055,2140029502323630850052),(1056,3320792278522472734724),(1057,138553633374404),(1058,139100905971886),(1059,76472675527315820416852062),(1060,100617461989524),(1061,824249995636416537),(1062,139103389196489),(1063,139103389196452),(1064,1139534964633067667),(1065,34088551882790),(1066,106115020243117),(1067,53332622876704),(1068,3320765255824928448516),(1069,9261089766205899415639),(1070,100617327853740),(1071,572024230133956655),(1072,69827377856604),(1073,571992890495377446),(1074,6644473924),(1075,1139534965237235890),(1076,6510256210),(1077,15167168549),(1078,139104127500494),(1079,5570469924),(1080,68725651284021),(1081,53332488560672),(1082,4612122903329531928601),(1083,140204578291884),(1084,4612122903328927907865),(1085,436889300727308296),(1086,436889300727308313),(1087,100061396803607),(1088,8522967772538641768473),(1089,30240126844950),(1090,68727664508973),(1091,53332622778400),(1092,328789163828887577),(1093,4686036011750017957937),(1094,53332622442513),(1095,68723839262773),(1096,13154230309),(1097,106115489980583),(1098,1017903684128571477),(1099,391858252256043033),(1100,127006747828393),(1101,1062973768954380456),(1102,10133700633),(1103,563017029805252677),(1104,14647138180724011745284),(1105,103366375415972),(1106,51083240936376631245930521),(1107,103366240927878),(1108,1040433780048076967),(1109,58337607492823340026798129),(1110,103366375415981),(1111,572025878663061566),(1112,436899746289025041),(1113,8254881845),(1114,468427692459999300),(1115,4058752127206357917734),(1116,68726725247061),(1117,3837251568591855493145),(1118,106115557138606),(1119,68725651431484),(1120,563000536661000252),(1121,124258572673188),(1122,6510256196),(1123,851279296895164548),(1124,99517749108884),(1125,1623493642813708484612),(1126,105559626096665),(1127,1139516821214781600),(1128,35737685065760),(1129,69825297104947),(1130,14351814601070975533060),(1131,68725987065881),(1132,68725987008597),(1133,122602056810528),(1134,247715573369208839),(1135,468430992672481327),(1136,35738087759922),(1137,140204713033918),(1138,117651435364375),(1139,40134322102277),(1140,139103053717710),(1141,572010484829126688),(1142,99516876472454),(1143,391851654179504150),(1144,124259109470341),(1145,1017930624781140102),(1146,631425892895628778646432710743),(1147,108312969494662),(1148,68725651243059),(1149,68725651243061),(1150,8389042226),(1151,8389058613),(1152,13422567505),(1153,117111948648584),(1154,120960574963913),(1155,8523260544995784310824),(1156,6510272597),(1157,810742502202318989),(1158,138554371571901),(1159,122060220833942),(1160,68727664451629),(1161,905316444572688532),(1162,1134986275296976928),(1163,79171347513376),(1164,139644487065687),(1165,9298023809293577765012),(1166,99517748904069),(1167,138551351550127),(1168,69825297096763),(1169,47830903496723),(1170,120960574455877),(1171,1067410290519703599),(1172,118211795779732),(1173,8389320789),(1174,3837251556495415623705),(1175,495453140528291910),(1176,4058752127208035762198),(1177,869299193835159697),(1178,1148524020469334161),(1179,35738288914449),(1180,468414498118770705),(1181,8389304402),(1182,69827176489054),(1183,1013398437112586293),(1184,15503769766),(1185,106115691372716),(1186,9408879913571680878758),(1187,1013428127752904902),(1188,1040455223679312073),(1189,118210789040275),(1190,118209782145156),(1191,9408965501208202059959),(1192,76471568704654251964833942),(1193,896316943107244164),(1194,76170628670473785577177292),(1195,139654017376430),(1196,38387490413869084560539692),(1197,468430991934283783),(1198,130857387352239),(1199,69521167673649411661299865),(1200,4058752127206894788649),(1201,91819959591047),(1202,554003234286264390),(1203,68727664713788),(1204,1139534414541824160),(1205,69827377872990),(1206,69823804758733514997424190),(1207,1040455769877504071),(1208,87971199107205),(1209,468414497984487432),(1210,38386863152496490314113065),(1211,869299193432563872),(1212,1040435979809603759),(1213,103912372674645),(1214,869298094457749649),(1215,1148524020133937318),(1216,103366240837765),(1217,126457259827241),(1218,824258248953725061),(1219,127008760733831),(1220,1139516820744831124),(1221,959382182505652377),(1222,69827377815646),(1223,124807187701924),(1224,124806717800596),(1225,968391031027835033),(1226,1148555356685082799),(1227,1139534414541717664),(1228,1148541614467629206),(1229,3837283095438514528273),(1230,1022423230567538848),(1231,463918595878494230),(1232,4058752127208035786790),(1233,131403921899695),(1234,1148557005885464757),(1235,100617462079638),(1236,140204712779969),(1237,1040445876621869191),(1238,1148541614467727510),(1239,6912925781),(1240,100615380787239),(1241,69826236964912),(1242,1148555358832672879),(1243,869295345141809302),(1244,1148518522441531542),(1245,1139531664621674661),(1246,684626311486185496),(1247,1148524020133961878),(1248,954842291477291049),(1249,900799095143538729),(1250,104465887043719),(1251,900803498022150168),(1252,1139534415078768788),(1253,139101174472878),(1254,129757875830948),(1255,1148518522239320087),(1256,959382179284066437),(1257,69827377872958),(1258,1135033556780195901),(1259,138004548583588),(1260,1139540462862368932),(1261,963869838073323654),(1262,59378527240209),(1263,1139516820879122592),(1264,1139534413736370321),(1265,4462657519994195737160312458649670),(1266,53332152868889),(1267,436899746289295385),(1268,7047444454062500708488),(1269,103366241173637),(1270,3136320334185749331972),(1271,468427692459982856),(1272,968389381894357087),(1273,31131979875570177766735876),(1274,140204712902846),(1275,106115355779217),(1276,1787959290313760772),(1277,69825498669118),(1278,224306882363473),(1279,138003139313814),(1280,257510570782376071020819980296),(1281,35738154770464),(1283,3173083187703512612868),(1284,4575283472122610548780),(1285,6174761045),(1286,1139534415615606988),(1287,34088551653395),(1288,10805764121),(1289,53332421550148),(1290,69825498669088),(1291,869295345343234198),(1292,1148540514956067020),(1293,45633893752854),(1294,1139531664151920812),(1295,3837386691973973729321),(1296,7674777890300112208007),(1297,1148536116574019785),(1298,69822679752751),(1299,463901001746030614),(1300,14831755346),(1301,131407545172048),(1302,53332488593440),(1303,175375997321260),(1304,4648867771589669011500),(1305,68725651284027),(1306,8389361723),(1307,161079661477892),(1308,69827176046639),(1309,69825296998447),(1310,167679415926828),(1311,29017540449518823783596048),(1312,1040453574143418569),(1313,103366375415956),(1314,3837386676580274069545),(1315,563000535318634528),(1316,468430992672219143),(1317,22542136057861),(1318,67706967156864590407270454),(1319,105007051849766),(1320,14610393316863263711264),(1321,1139516820879220900),(1322,787368252881775604444546121774),(1323,1013431976714690761),(1324,9335043410325660934292),(1325,5963285945831363328468749115490313),(1326,69825297129531),(1327,130857387614409),(1328,103908211408928),(1329,139104999932013),(1330,3837283095438648746009),(1331,572024229395554336),(1332,572025876515348512),(1333,40134926139417),(1334,247720521641435143),(1335,50583239319571),(1336,1040449725718405270),(1337,35737685041184),(1338,122604070346814),(1339,10847144917140509089798),(1340,8191322758106854899847),(1341,118207567093831),(1342,118203875909655),(1343,69826370846779),(1344,9298167939327208341652),(1345,123705863905296),(1346,68725651497020),(1347,2662693),(1348,1040455773166289031),(1349,999917328870596740),(1350,117111478722707),(1351,968389382095954055),(1353,3837386668332527419400),(1354,139105066926284),(1355,67103315764164038528655398),(1356,122060219670551),(1357,138004683088038),(1358,68727664771137),(1359,1824027674583752780),(1360,1783495277937418316),(1361,9408879917969928716454),(1362,121502545199136),(1363,68725987065888),(1364,138000857333908),(1365,999917328870326343),(1366,999917328869679127),(1367,9297978721614351212598),(1368,981902929958609095),(1369,562985690770808864),(1370,1040453574143320214),(1371,114362699792517),(1372,959382182505652371),(1373,1148555359369806030),(1374,1148557008637247694),(1375,1040453574142902404),(1376,14631403599),(1377,12027664488512367419431),(1378,1819524072808611872),(1379,463906499438460975),(1380,463901001544548359),(1381,2089231806845254059076751080964100),(1382,468430992672694351),(1383,68010120926460533521105029),(1384,855784546461147305),(1385,140202431144134),(1386,5172564151737207253092909745405990),(1387,563017030878896181),(1388,1076486768202145926),(1389,123709890928846),(1390,436900845800652817),(1391,436900845800595473),(1392,727939573918184966781059522583),(1393,76472675527316921807741073),(1394,53332622876737),(1395,572010483352567863),(1396,100616454529047),(1397,1013431975842226336),(1398,905307647540011140),(1399,905323041642455173),(1400,9335178524913900683425),(1401,1139534415078654100),(1402,524947029589566527259999912080),(1403,4612176960270029504558),(1404,69521536631063728872407177),(1405,13154680941),(1406,824256598612541575),(1407,999917328870596761),(1408,139104999669933),(1409,139102986404013),(1410,968382783818088601),(1411,1035950523265114246),(1412,69521167673658758919274630),(1413,83569393803297),(1414,69825901346878),(1415,1148557006153785504),(1416,87971199090823),(1417,138546988695614),(1418,4612240021110173155374),(1419,15839584420),(1420,15839584452),(1421,117110136520837),(1422,118211795796118),(1423,120960574890132),(1424,869299194304921649),(1425,69825297277007),(1426,1842020078028251140),(1427,572024227046481959),(1428,161084493905996),(1429,120960709206212),(1430,1148539963052540076),(1431,100061396860953),(1432,468414497984552977),(1433,1139540463198052540),(1434,968391031162069127),(1435,6376087637),(1436,137454457340082),(1437,120960574963845),(1438,6509764616),(1439,53332488618009),(1440,887312492832915590),(1441,6509764630),(1442,53330676228118),(1443,257522358731418487443280674820),(1444,103366241099924),(1445,1148548761964372158),(1446,936859236700463237),(1447,950367285595668612),(1448,905316444102901908),(1449,1040449724913057928),(1450,139649252049001),(1451,2140029502325107499012),(1452,127007888842916),(1453,129756667912356),(1454,1013431975841890449),(1455,118211594543254),(1456,139102986543292),(1457,139103322087612),(1458,117112082899092),(1459,1148544913002610895),(1460,292768063391268881),(1461,572025878461554743),(1462,59380607868976),(1463,572024229798092855),(1464,1013427027905642644),(1465,122060220809351),(1466,118211594215559),(1467,40133852315665),(1468,4686035998007800373303),(1469,4362526773),(1470,1139528917520589001),(1471,1040442027995627655),(1472,1139534415078588564),(1473,138003609215111),(1474,1013431976714576025),(1475,35738289143833),(1476,936861435925414024),(1477,117111478493331),(1478,69827377815614),(1480,968373436022988947),(1481,869290946692677792),(1482,15503753380),(1483,571992890830938160),(1484,42208120934838832416538832562538487833),(1485,140201759989950),(1486,999917328870293636),(1487,1139534415414337742),(1488,139102516814029),(1489,7674750867053080682629),(1490,1013431975909269657),(1491,68727664549933),(1492,571992890495352854),(1493,571992890495377430),(1494,495453138514878481),(1495,122060489285767),(1496,495453138984640553),(1497,53330676531260),(1498,64987400661665223802036359),(1499,69521425950599287018160262),(1500,1008928926910283980),(1501,120960709206217),(1502,122060489285782),(1503,9408979012007084171447),(1504,905311496300576903),(1505,905324141154082951),(1506,752158319288533062),(1507,1148524020133838998),(1508,936859236566376601),(1509,1139534415078768836),(1510,1148557009039925461),(1511,1040432131183288470),(1512,108312164221061),(1513,968374535467376775),(1514,138544975421525),(1515,905316444572688534),(1516,954873084783272105),(1517,100617462030484),(1518,423386197419933718),(1519,139654017433777),(1520,981896882443313287),(1521,38386715538020300621275180),(1522,68726725025845),(1523,127006882062505),(1524,4612235514761699729478),(1525,110016271317448633482649637),(1526,123709689569481),(1527,1148557009173799084),(1528,423386197889835033),(1529,1139548159443722414),(1530,572016533283807279),(1531,127008023060646),(1532,999917328065290393),(1533,26296350424623101465853977),(1534,40133852315655),(1535,1319596477093814276),(1536,69820151979125755559075862),(1537,121504558719036),(1538,9408852905718818726041),(1539,1139516820879220905),(1540,255045270096165674416850747398),(1541,22542136057873),(1542,7932924198398115102855),(1543,116010624778388),(1544,139103388999853),(1545,118211795820692),(1546,959372835650085017),(1547,9335178458384990478353),(1548,4021858626415561875526),(1549,140200484135007),(1550,1130525566690705558),(1551,122604070322279),(1552,1148524020670898357),(1553,999917328870719511),(1554,106115422920873),(1555,1677860872),(1556,6235720156976914792583),(1558,990909030104375444),(1559,423386197419933721),(1560,53332018831392),(1561,123709823770784),(1562,77077839584549018143350918),(1563,4685909895568966672416),(1564,1148557009173881015),(1565,761196308224704645),(1566,1139534415213011092),(1567,140202632265851),(1568,68723839180832),(1569,139101979844796),(1570,117110136447123),(1571,40134926082070),(1572,391853303446970393),(1573,47833453633555),(1574,463918595274121235),(1575,33539064520742),(1576,468430989786751023),(1577,4058752127208774099017),(1578,47832447000584),(1579,6644531285),(1580,10846928735012546469897),(1581,423386199231766547),(1582,824251651548455047),(1583,116560313360519),(1584,4649011904371877331020),(1585,47832447107091),(1586,382838957232398341),(1587,139103322218702),(1588,968373436425642131),(1589,1013416029299310728),(1590,9664471073),(1591,139652338819167),(1592,1819489987813892140),(1593,37782953636014084571242502),(1594,9408852905719624155286),(1595,57179973738535),(1596,37480759160173565156376652),(1597,84023517582450822507331602),(1598,999917329071923353),(1599,122060220211335),(1600,69826371084375),(1601,572017629976780822),(1602,57179973722149),(1603,38386900045993434027507756),(1604,4027015221),(1605,123709689569425),(1606,6494042136800291659911),(1607,53332622811168),(1609,30829305680793252013326340),(1610,1144037465621504206),(1611,7896165820435117293640),(1612,963880277930328145),(1613,130857387352233),(1614,17531416839961858464342022),(1615,37782363340203724858834988),(1616,495453140125556784),(1617,3837359664329499680836),(1618,68725987065921),(1619,4058752127205888016406),(1620,4058752127205888040982),(1621,140204712665279),(1622,572013781216305199),(1623,122060220588179),(1624,905316443633033350),(1625,139104060407987),(1626,1013430876397641881),(1627,58337533764408135539343493),(1628,572024230133956687),(1629,53332488167441),(1630,1783478785128718412),(1631,810731505945059460),(1632,8389304373),(1633,100617461899397),(1634,9408979010355669123247),(1635,463901001410486280),(1636,27203967239142594794635270),(1637,7822338331541218001049),(1638,66498779297109645133553809),(1639,8117526773515532419205),(1640,1071983720074371111),(1641,391847256133115929),(1642,9371909829592087273534),(1643,963883583378350217),(1644,959374484917608601),(1645,1148557008704118973),(1646,459421593857802316),(1647,968374537145335961),(1648,87971199082632),(1649,463904850171043881),(1650,53332018855968),(1651,53332018855953),(1652,53332488618001),(1653,69825901322327),(1654,8264789916149677891593),(1655,342312608973602825),(1656,4685972946511357853718),(1657,8301994206003068993669),(1658,959354691828908165),(1659,10773191302162571132932),(1660,8522967767039405907993),(1661,3763527634444456624153),(1662,549493036447842323),(1663,1787996129121157170),(1664,51682885427219),(1665,968391028141875336),(1666,968374535937269896),(1667,28715308994614063085436932),(1668,69827176153135),(1669,391851654649405465),(1670,1139534415213011140),(1671,1139534415213011077),(1672,999917327058518166),(1673,252558206272996199300352745478),(1674,9335065917328211706009),(1675,4685936917166730846270),(1676,31131795439656287464644612),(1677,436884902143983641),(1678,38387232159441056772317225),(1679,9408681751339047633046),(1680,68726725238869),(1681,968378385771577497),(1682,3837251556495415607321),(1683,1035941177416278183),(1684,4095641104608263618604),(1685,69827377856572),(1686,572025879065534519),(1687,162179173105668),(1688,720660063086321799),(1689,14160724053),(1690,17531453733450004876681220),(1691,30238717452307),(1692,68723436593188),(1693,314465485176787228646323568644),(1694,25993897608793307228454916),(1695,69826370871355),(1696,3837283095438514528281),(1697,3837206520499544596488),(1698,143617668984422448746939432964),(1699,35738289143849),(1700,105007723020329),(1701,68726725271643),(1702,1837537373954228256),(1703,571987392802971689),(1704,27203708975711765798461486),(1705,68723839320109),(1706,495453138984509485),(1707,60480119504941),(1708,626452067148667294001603993633),(1709,139100905971776),(1710,222105711386670),(1711,436895898468458528),(1712,30829748429675369062522886),(1713,105007723020320),(1714,563017031013433421),(1715,127007888580741),(1716,4685968447862754295870),(1717,990909025943101573),(1718,35737685041193),(1719,76472860084835698227740804),(1720,292763115588943889),(1721,554003234286264358),(1722,572014334193680422),(1723,14647106637931078631428),(1724,468430992672546863),(1725,959350843336884357),(1726,50583239729157),(1727,7305734904835362857031),(1728,468418345805676589),(1729,53332018733109),(1730,10773146266165894774788),(1731,47831507476487),(1732,32988905676805),(1733,57180980633648),(1734,224859053506566),(1735,846776247694762153),(1736,3837314620635906121735),(1737,572025878461669447),(1738,572025877991931983),(1739,40136536825881),(1740,68725584339004),(1741,314454301432251563378183651334),(1742,69827377356839),(1743,727940178934492589958258294790),(1744,76472380379407893694447762),(1745,3837138962656105013265),(1746,22541666271239),(1747,237713202851774116047855476780),(1748,1139531664957341856),(1749,55313042188794999373226066),(1750,1148557009979424961),(1751,1148557009241104574),(1752,68726724984891),(1753,1139516821281841321),(1754,9408879933363091505321),(1755,727940178971584252433408524311),(1756,127005875380399),(1757,572024230267854903),(1758,69823350923296),(1759,47833118335001),(1760,9335011874132683128985),(1761,139101174472756),(1762,53329065615377),(1763,4685936904520669257750),(1764,15503769639),(1765,51130847756321),(1766,626465669667422616287645532304),(1767,9408979012007621247189),(1768,30240126869509),(1769,1148557008100139191),(1770,67623992074276),(1771,270245117787709446),(1772,100617462005910),(1773,14905541203348301398060),(1774,1819489987679658030),(1775,3557138473),(1776,5608458770086533267480),(1777,37480722203630075017469996),(1778,103366375415977),(1779,9408663734191960457385),(1780,139104060408027),(1781,1148557008100057152),(1782,124258304303237),(1783,1148557007831810236),(1784,869295345343234214),(1785,140204712763580),(1786,69825901387870),(1787,5839167529),(1788,10804731926),(1789,5704925261),(1790,1013430877068820640),(1791,76471974546533565092659224),(1792,1062973768954421416),(1793,1148557008636985518),(1794,19647295310230786880356356),(1795,9335115471767452614824),(1796,572016533216559145),(1797,37480722235160220412772396),(1798,684626314707345432),(1799,122604070223934),(1800,4575283472122811891756),(1801,391835709717291015),(1802,314463067103787070506614095904),(1803,9408979025751650697406),(1804,4685941421315644186672),(1805,436889300727308295),(1806,495449290224042025),(1807,495449290224181289),(1808,468416697343721540),(1809,1819489987746766880),(1810,140203236188335),(1811,270245118056177705),(1812,3837251556495415623687),(1813,1040455772629418119),(1814,1071983720075501775),(1815,46733808082977),(1816,307042379224672342390474145836),(1817,40134322102289),(1818,1130507972356915350),(1819,38387490274247046858850308),(1820,495453137709432877),(1821,463897152650002468),(1822,29140413915141),(1823,824246703007793284),(1824,864791188107345973),(1825,1013430876330533017),(1826,553978492522766369),(1827,124807321936022),(1828,1040442028197036164),(1829,138003474981060),(1830,1144041311764406441),(1831,222105442885678),(1832,1884265),(1833,69822218338743175975985174),(1834,1148557007093506231),(1835,1148557008704340161),(1836,990909029164556421),(1837,7416415364334247624836),(1838,1040433780786299047),(1839,626465669814938016584607989905),(1840,959370086871089305),(1841,9335065931073784979616),(1842,472931482903063828590546460678),(1843,5963285945831363350983996258435077),(1844,1139541010806202551),(1845,33249297322491692162867214),(1846,119860794851527),(1847,60480387940425),(1848,92369781792821),(1849,436884902144081945),(1850,1040455768535539844),(1851,8523413684433531846788),(1852,69825095983126),(1853,626473226044154046477605806121),(1854,12684025909),(1855,9408979012006950068417),(1856,53331683287072),(1857,53331481927712),(1858,571992889958408224),(1859,10201341985),(1860,27203708975711215707078700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc04184670c5d 0x333436d40838e0a 0x27637a86f90d86 0x2c3449e82a905f9) (w 0x25d45fd809c8553 0x223444385050932 0x272c15b81fb09ae 0x14060a9833c85fb)) (q (w 0xb8437882fd0de5 0x250c121850085fb 0x272c1718c6d0dea 0x356445985f88a03) (w 0xb8415b84d70a02 0x140615b84d712ea 0x1bca2c3c5bd14c5 0xbf417086f10a02))) (q (q (w 0x168c6d542fd8106 0xbf437b4501927a 0x24f42d1877085fb 0x1e8666c8e608c5f) (w 0x11ae26b846b12e9 0x16c44828ae30d99 0x27dc0ad49758bd6 0xbb44ba8847066e)) (q (w 0x17ac2de85cf0bfa 0x221c282888d0932 0x17f617e808309ae 0x211e09d897d18d9) (w 0x1bd2446ce4b0bd5 0x11ae378846b108e 0x1bca423c3531119 0x11ae235813b1b82)))) (q (q (q (w 0x25d60078389077d 0x3a1a4bec1871ae9 0x17f417e808308d6 0x2f841d340838dee) (w 0x20c50186f085fb 0x11ae0418147056e 0x12642cd8c1b0a09 0x172c3e785eb0ab2)) (q (w 0x281610581ce8bfb 0xca417685fd0e09 0x20c37881470472 0xdec47445fd88d6) (w 0x172c3c685eb0a3a 0x17f45aa85470ef6 0x10443e2446b88d6 0x1bc40a384d70a0e))) (q (q (w 0x20e37f808308d6 0x11ae49e85871365 0x161e4d985591c0d 0xcac192823518e1) (w 0x357449385ec8bfb 0x51c1958d1b056e 0x1a1c20c87da8f8b 0x51c19587c5056e)) (q (w 0x249e20c8e808f8b 0x140a531c0571649 0x30da548c419095e 0x8bc1954ae389ae) (w 0x127c3e24b558596 0x80c1544b8f8932 0x1bca154cd75161a 0xd044484be181ae))))) (q (q (q (q (w 0x266c2cf81bb1123 0xe9a4cdc23b00c2 0x221c37c4aed95da 0x20e27c808297f7) (w 0x1e0a60dc15d0411 0x106c2818c2b826e 0x127c4fe4c37910e 0x272a648c5070a0a)) (q (w 0x2b419f833d043a 0x3336125808102a6 0x18d4237803701e9 0x199c2d582570f3a) (w 0x2a4409b849f04e2 0x2f0c67086bc81eb 0x1cec39580871226 0x17f434a8d5c893f))) (q (q (w 0x51c37b46678d0e 0x305461b86f28f3b 0x221c0a386f70106 0x2d265a486f29523) (w 0x16ac237836501e9 0x106c281813704e2 0x2f0e60a86f281eb 0x35c5ed4c378106)) (q (w 0x3d461b872b0e3a 0x43c0418887028e 0xd4c5e440f59522 0x2a4407a86f89523) (w 0x2f2604185070816 0x1be261bcc2b0de5 0x3366281840b1522 0x2f243ce8c15186e)))) (q (q (q (w 0x2723cec0f50106 0x336204ec49f021e 0x4ec0a2809d0932 0x3d43ce8bc9028e) (w 0x396c37a409d8106 0x21c4898ce101aa 0x3c46bb40f58276 0x1bcc06b87d681e3)) (q (w 0x1e766ae85fc893f 0x7ec74187d78d0e 0x541a54913893e 0xa425e4c3a10736) (w 0x2f2423683690afe 0x199433b86b118f2 0x134426a84d7197a 0x3724380457f8836))) (q (q (w 0xd8c23683690522 0x106c28483c70736 0x94c11b85d50afe 0x244c37b457f813a) (w 0x1354041857f1786 0x1bd22bfc09d09a2 0x97c66246b19bd6 0x244e37a86f3093e)) (q (w 0xf1c5e486771979 0xd8c6bf4c158736 0x1bd420d8509182a 0x15fc04e8083046e) (w 0x305658786f68aff 0x331609d8c37828e 0x15fc09d8c370105 0x30de2d785448aff)))))) (q (q (q (q (q (w 0x15fe04e857f1231 0x1bdc04381530c59 0x20c27c86f9182a 0x37fc38e462d8afe) (w 0x12bc34385fc9233 0x2a442058509058e 0x134426a80830df2 0x51c316857f013a)) (q (w 0x249c3eb44af8c5a 0x199a24fc49f03f6 0x127c04147d7924e 0x18b404e84d109aa) (w 0x31bc0418cc5095e 0xc9224fc09d08ce 0x18b617684af858e 0x249c11682351d11))) (q (q (w 0x134426a88d1058e 0x274267849f0d62 0x3d607a86f88d63 0x20c07a86b11225) (w 0x127c2bf809d099e 0x276233809d18de 0x3a1c04e87910db5 0x27436d40f5813a)) (q (w 0x15fe1a983a8893f 0x97c1728de71089 0x93a489cde50d63 0x11a4299424f833a) (w 0x1fec70144698b4e 0x17c407286f70606 0x3d40418b2f022a 0x2cbe04e81b3093e)))) (q (q (q (w 0x15bc3358c810cc9 0x323c20887050552 0x2cbc60ac0f50a0e 0x2cbe04e81b30e02) (w 0xfb2658c0731961 0x8b473982710ce2 0x23441638c910b2a 0x2cbc379849f0a0e)) (q (w 0x4c3528db687db 0x45408d846d164a 0x135465e83b70c9a 0x127c1f6892709a2) (w 0x1bcc04181ab01ea 0xfb604e81b30e02 0x1eda338c9130e55 0x14e2352c3ed154a))) (q (q (w 0x8b42bf818f06c6 0x32445c786530b2a 0x104420585050356 0x305c36480850a0e) (w 0x3b42e588870e5a 0x3d43528671022a 0x15fe24f808307da 0x15fc4d382331371)) (q (w 0x20c1f6811501ca 0x15fe60a8233893e 0x39cc2cac2ed12a1 0x19c66f28653856e) (w 0x320418e85bd0f89 0x15bc70a893d161a 0x394338873915c6 0x141464781150932))))) (q (q (q (q (w 0x20c119857f0a0e 0x8ce1f6849f01ea 0x1aea2bfc0f50de9 0x1ac44518169113a) (w 0xfb42bf867184be 0x8cc637849f0106 0xc4414c423388ce 0x228c3a1890702d2)) (q (w 0x97c0d586b1026a 0x8cc6038742826b 0x4d4127808307da 0x8cc07a809d08ce) (w 0x2761f6825f0106 0x194c3b6885b0bd5 0x19c408a80e502a2 0x127c04e85050932))) (q (q (w 0x20c1f6857f0466 0x2743388c6e813b 0x127c04184670afe 0x27624f814107da) (w 0x6cc37540f58a8e 0xd4c72483aa826b 0x8ce6b380871716 0x2742a880830df2)) (q (w 0x4d607a81350e02 0x1c92127c5510ea5 0x6ac07a873519f6 0x4d408781b30106) (w 0xfb62a8872c826b 0x20ca24fc5510df1 0xfac0b882e1131e 0x1baa2bfc5470e86)))) (q (q (q (w 0x3d438046538a8e 0x38c3dd871681eb 0x16ea071c5510dc6 0x36d416e82610f2a) (w 0x15443a986718b96 0x2d6460880e31102 0x3d444c851d1ace 0x1a9604e808302e2)) (q (w 0x22642a883530e59 0x20c09a86a50ee6 0x13cc3e6409d813a 0x20341d583f7077e) (w 0x4d61a980871522 0x232a279c3eb0ca6 0x29cc13a825701da 0x1a961638271022a))) (q (q (w 0x1a94392cd890235 0xc4472646a5858e 0x8cc0b881b28ee7 0x1dcc3f6423396b2) (w 0xe3402481510366 0x147420082790466 0x27407a8c9b17ce 0x22ea041c4670106)) (q (w 0x20c37f409d86d2 0x7bc2ac8e6e81eb 0x7be28985190816 0x1dc41a084391795) (w 0x144420584cf0736 0xda426181570a2e 0x1dce73f88f48467 0x133c629839503dd))))))) (q (q (q (q (q (q (w 0x8cc38c862f0ade 0x7be3b984c30106 0x16641df85591bd1 0x390c28b840b1742) (w 0x1d4c371856f02ae 0x1dcc261877b03de 0xedc6c6817a83df 0x314c29c85190312)) (q (w 0x29941a083c107ea 0x32041b4809d189a 0x8c451745198ade 0x11ac15481830b8e) (w 0x1be2154cd75127a 0x7bc08787190a32 0xb9a0f7c77b0ee6 0x2f343d686b50ac6))) (q (q (w 0x202c31742e78986 0x1c040f786f68a33 0xcea0f7c6f101ea 0x8944de82ed02b2) (w 0x1ee42b789b30bf6 0x29ac09d8da88b8f 0x56472f46b585c2 0x26cc2fd89c305da)) (q (w 0x171c35a87530ade 0x16f43db85d50de2 0x1ebc1708b330ab2 0x7bc26187e90b62) (w 0x250c3bb45c781ea 0x312408b873501ca 0x1d3c37580630aca 0x16c43d785c70e2a)))) (q (q (q (w 0x130c17087e91666 0x7be37b81ef01ea 0x1eb473d82b71035 0x2a522e3c2390b96) (w 0x30cc28b8e7b1742 0x1ca473886b58986 0x1c660ec8e108e2b 0x161c4d98bb11902)) (q (w 0x171c38a856f07ea 0x1bc426185d50472 0x320426e87188e2b 0x11ac2c389b31762) (w 0x8e42e387530ade 0x1dec2ea87150e1a 0x11ae07a81ef0986 0x2e0415b881b0d69))) (q (q (w 0x1bc436d823901ae 0xd2c592867a8b0f 0xf0409f8a4b0232 0x1bc4031809d14ca) (w 0x1be411b83690b0e 0x7bc07a877b08d6 0x7be0aa850e813b 0x276204ec09d0e01)) (q (w 0x16a46bc446b8682 0x171e17386e08b0f 0x390c1df467b8ee6 0xaa235ac7470dde) (w 0x102c28684cf12fa 0x1ad4154c56f0b32 0x179c2ac85630cf6 0x16c41a9880d0a8e))))) (q (q (q (q (w 0xefa35ac4c3120a 0xd4c4068dcf14ae 0x24142d885e70ac6 0x2e643a347158986) (w 0x179c2ac87150552 0x130c48285b10a8e 0x206c73d42a98d6a 0x151c44682b70472)) (q (w 0x130c48285b106a6 0x27437880f50552 0xaa631b86ee813b 0x2b4204ec09d0e01) (w 0x18de2dc89cb065e 0x17d414346b5911a 0x286c4cf42879906 0x168423685328beb))) (q (q (w 0xbd46e38d0a8e2b 0x4fc257471981de 0x1e562218c5a8ee7 0x24c2352c13f0d49) (w 0x72a1b8c0ed06e2 0x171e2e381cb9cfe 0x55c6d48db30679 0x130c2e387470dde)) (q (w 0x32ac3b447b781ea 0x147c2f347b98e82 0x272c2e6880d1726 0x390c5c28da909ee) (w 0x171c3a386ef02ae 0x119c3db87b90986 0x39f43d647b78106 0x158c70b47b98986)))) (q (q (q (w 0x1b7a3ddc5cb179a 0x15943dc87bb0622 0x1c1418d8bcd05ce 0x1ede04e87b701ea) (w 0x1ee6498828b0a71 0x15bc2fd85a118a5 0xda42b787b88f77 0x1b6c04e81350df2)) (q (w 0x202c28047c58f6e 0x1be426182330e56 0x1f1436d809d026a 0x1be2119c0f50f6e) (w 0x15bc2fd85a118a6 0x8cc36d809d026a 0x1c5458642338f6e 0xbd45d5856f0f26))) (q (q (w 0x102c11a859c8e2b 0x133c01a850f193a 0x15bc31789310a72 0x6ac1b482f705e2) (w 0x39409447c58df2 0xd045e58439133e 0x102c1d0839b009e 0xda468b84cf0a1e)) (q (w 0x24fc3e286f90986 0x1edc09a84c30e2a 0x8ce04e80f50466 0x8d4332855f1365) (w 0x157e0c78c9d0c96 0xfd44988539006a 0xbc42b78c8106d2 0x8cc36d471585ee)))))) (q (q (q (q (q (w 0x171c15480b28467 0x1cea059c083046e 0x2cc28c871f0d5a 0x3d426184f30466) (w 0x303a059c09d026a 0xaa439489c902e2 0x171e17a87ba8a33 0x1f7c0b88c0f0f5d)) (q (w 0x1c543dd46ad8e3e 0xb9c28c86ad0b8e 0x8dc09a80b30636 0x130c27982330356) (w 0x20ca059c09d01ea 0x1b6a119c9050b6a 0x72c37b40b38166 0x146607a870509e7))) (q (q (w 0x334c3c485f71261 0xe822e3c36901de 0x1ab6309841700b2 0x80c0c7864b0cca) (w 0x314c29c85a10bf6 0x15bc1fa83711902 0xda462685190b8e 0x5cc119418f8356)) (q (w 0x13cc3a985199ade 0x13ce13684c3021e 0x1f242978469050d 0x334c148856f0f72) (w 0x63c27980ef04a6 0x1ad4288428781ea 0x133c37c8353120a 0x1bdc26186f50a02)))) (q (q (q (w 0x3d40c784f3050e 0x24c42fb8474831f 0x1bca143c0ef1a16 0x3d426186f70d7e) (w 0x5c4119418f831e 0x2740c780b28467 0xfac2bf8518831f 0x3d4261810f031e)) (q (w 0x23820c7c09d0166 0x193c62c446984aa 0x138420b86990742 0x169c220853718c2) (w 0x13ce1b48789133e 0x7241168e3117e9 0x14660d586a48a03 0x2722bfc2f70abd))) (q (q (w 0x1466059818f0a32 0x138463086ad0d2d 0x24c423a844107de 0xda4077895b112e) (w 0x15c427945c7989a 0x13ce1b489310ae6 0x379415b85950649 0x13cc072813f10fe)) (q (w 0x6ac04185c70de6 0x16560b886f289e7 0x13cc37982330df1 0x157a119c0f50986) (w 0x11b42808d7514ba 0x13ce2b78c8106de 0x1e4c26e82f10afd 0x14e429985a11bea))))) (q (q (q (q (w 0xdc464087d309e6 0x146411987190ade 0x63c04e81ab0baa 0x2fb41d740b38166) (w 0x20342248cb1031f 0x2cc1f58353120a 0x1c0404e80f50986 0x2ce11d8da2813b)) (q (w 0x8ce4168ae1051d 0x28721b8c2f70645 0x4fc50144f39376 0x13ca28cc2b70a03) (w 0x239c30e44f3908a 0x97c0d287f08abf 0x1e4407487090abe 0x1c34016813f0fa6))) (q (q (w 0xbd4119457f8fce 0x3574074855e8467 0x157c32e45c78fa6 0xb2c11681510e5a) (w 0xca407280ed01d2 0x4fc3e98dbd064a 0x17b428f828081d3 0x2e4087867a8a3f)) (q (w 0x193e04e80830366 0x193c2618d5b14b1 0x25d40eb467b81ea 0x173c2e685630aca) (w 0x147417087e90bde 0x19ec06880d90dee 0x27407a864f0986 0x6cc17380b88c9f)))) (q (q (q (w 0x2112173c09d0106 0x204428f800f0712 0x16e4224844706be 0x35c3d78af30b62) (w 0x1b6c1c4c4c30a3a 0x27407a831b05ce 0x1bc428c867b8c9e 0x18c31e45198c9e)) (q (w 0x1dec0ae86f10db6 0xb9c1c485190506 0x27407a864f0636 0x14666df86da8713) (w 0xe2433d8d970afd 0x3d4327831b05ce 0xb9a1c4c6f9013a 0x27404180b90396))) (q (q (w 0x67c715408381ea 0x1124223800f1022 0x359c28e89c915e6 0x8540e040b981ae) (w 0x22a40eb89870f1e 0x72e1318261001e 0x20c26186bf0ded 0x2292173c0f50712)) (q (w 0x22a428c86df027e 0x147413c82b705ba 0x2f6c231851f02e2 0x3d417380b90986) (w 0x20c0b888990396 0x14741c48d6704f2 0x178c2dd42dd813a 0x9e40b881cb0a46)))))))) (q (q (q (q (q (q (q (w 0x1ac0e041cb8a3a 0xc8c0a182250d82 0x3884643406b864a 0x644469829308da) (w 0xaec32a864b0466 0xbd45fa806b0596 0x6ac11b80e30552 0x36fc016817104da)) (q (w 0x67c44c83410a56 0xbdc2e388a480d7 0x1b7c39c813f01d2 0x67c0e58de500d6) (w 0x34422d800f005a 0x9e46b3867105ba 0x5c429185591132 0xe2404180b90a3a))) (q (q (w 0x1be4173809d01ea 0x2fb41c183a480d7 0x2c7c40680d1001e 0x20c0bc80f50986) (w 0x2740358b5906a6 0x20e0d883a280d7 0x86c29d84010b15 0x182c2d88e350906)) (q (w 0x13ac23d409d8c12 0x253c071c5b10173 0x3d6693829e81d3 0x11ea0b8c07d1af5) (w 0xbb47074191888a 0x2be20d8c29f1a22 0x39408b41c1889a 0x2adc00741cb8906)))) (q (q (q (w 0x9e641a84548467 0x3512154c2c70ded 0xb9e14682dd82fe 0x25da1c4c8210e09) (w 0xab40974463842e 0x17aa061c5eb0186 0x8dc37e412f8b9a 0x200c061847c8a33)) (q (w 0x12f42e685190896 0x125c15687988187 0x12f42e684471392 0x12f42e685eb0df6) (w 0x2ab41d040c38186 0x94c69e41198232 0x46c138802f00b2 0x1ac37d42ad822a))) (q (q (w 0x14ee0a18d708a3f 0x1bbc375856f1cdd 0x12c150457f8dc6 0x178e27280c28b8f) (w 0x1a4231ec2370a3d 0x178c37e464b89ce 0x250c19c464f8c7a 0x19c652982e102ea)) (q (w 0xcda33dc3ff199d 0x224c14c46918fb2 0x5d44a18337049a 0x2784529825f05c2) (w 0x1a661bc847a8d2f 0x17bc4ec82e31215 0x10ac1a7856307be 0x1a962748a5687bf))))) (q (q (q (q (w 0x343c54584e9173d 0x1bec32786fd088a 0x41450b46ad8a3e 0x10de12f84371b42) (w 0xa6c06583070265 0x32e133844d020a 0x11f428585690bdd 0x13a423e43078f4e)) (q (w 0x193c183847f1a4e 0x16c4580430793be 0x285c14e832f060e 0xc1e4ef8bcf0536) (w 0x15a619787fb1395 0x16e42b48af108f9 0xc1e4ef83070b66 0xa5613282950d21))) (q (q (w 0x39a419b82b50fb1 0xa5432781310bd2 0x5ac00c81f88263 0xa5c58185e1001e) (w 0x173c3ec83371286 0x193c06581070262 0x10041114019860e 0x142c23d83bf0806)) (q (w 0xf441df40cb898a 0x11ec286813187ee 0x5ac274886c82d7 0xa640658cb30196) (w 0xccc4e58637032a 0x10dc06f8019065e 0x1ab4228864f13be 0x15bc6b985fa8033)))) (q (q (q (w 0x5ae28c86ac8197 0x13a434c40198032 0x10b4657823283f3 0x88e274842506f2) (w 0x15fc08a813d0d85 0x147472e8544852b 0x120c0728294852f 0xd040ae802b169e)) (q (w 0x381c2ac880504ea 0xb6c1718097052e 0xfdc0458da9056e 0x144c205842907f6) (w 0x1a5c22880df177e 0x13a41dc86ad0032 0x20ec386408b82d6 0x266a06fc11b0d8a))) (q (q (w 0xa5637186c1138e 0x5643bd80df0dba 0x22e00c808b0276 0x9d4402815d08d5) (w 0xefc2b185ef056e 0x1bcc356864f0116 0x1bca045c0190d2e 0x281a14bc0190d2e)) (q (w 0xa1408b81b9006a 0x18c37c42b5844a 0xadc19d82b505b7 0x11542d5843f04e2) (w 0x59215ac61902c6 0x9c4321830785a2 0xd0c2d5843d0d16 0x186422c8455068a)))))) (q (q (q (q (q (w 0xefc38683e1065f 0xb6e16d81168667 0x29242b289cd0e01 0x169c1428a071286) (w 0x116422a8a6f0682 0xb6c30c815d02c6 0x12643278333056a 0x8dc00c808b098a)) (q (w 0x6e215ac2970d5a 0x15472781810452 0x10f44f682710d0e 0x116422a83430b56) (w 0xefc1f0861902c6 0x6063bd86dd0dc6 0xad409d815901bd 0x131414b877b0302))) (q (q (w 0x64327808b0932 0x13141ef408b8d5a 0x60624c8d3281bf 0xefc352829783f2) (w 0x64327869701be 0x66356808b02d6 0x226a045c4e915d5 0xb8c2f289cb133a)) (q (w 0x19c400c8157119e 0x55c4ef801902ae 0x193c4b48dfd0032 0x13da06fc01902ae) (w 0x265c4e589b70206 0x144461985170862 0x37c0ab832d0c9e 0x19c215ac01913c2)))) (q (q (q (w 0x2bd216dc01902ae 0x278416d816b0206 0x37c15a84c313be 0x4aa00cc01902ae) (w 0x11ea06fc0e10112 0x940b5c5250b6a 0x4ac00e816a856b 0x13a428a83f7056a)) (q (w 0x40407e80df077e 0x13140ab8ccb15ea 0x5740dd40df897a 0x1844e0855513b2) (w 0x1c3c36783d1079a 0x30cc65a8749077e 0x5ae0ab851109ca 0xefc1e883cd13b1))) (q (q (w 0xadc129826f02ba 0x139465a8c331b9a 0x266a15ac1570a22 0x1cb438486c90aae) (w 0x32d42058019056a 0x10bc06fc0df0de6 0x13946198cb5077e 0xad622881570a22)) (q (w 0x1e2a16dc42918cd 0x13a41df4333857e 0x12f426281570a2a 0x114416d80de8677) (w 0xad615a833b056a 0x319c2748b5d01bd 0x10c206fc1570986 0x13940f1816b1742))))) (q (q (q (q (w 0x37c65a85111866 0x2d7206fc157056a 0x934633816b89d2 0x86419c8da90422) (w 0x55c06f8d1505c2 0x10bc011809881bf 0x272c66685f313d2 0xcfc19e812b05c6)) (q (w 0x78e0ab824b0102 0x78c2188a0d1969 0x118c54d424d81be 0x55c120833d043e) (w 0x33842268af90bce 0x2e841e880e101fa 0xc8412684c5196a 0x201a126c15701be))) (q (q (w 0x55c12681251622 0x9340118c3a849b 0x37c0ab824108c6 0x55c4e589968047) (w 0x8e2f18023077e 0x1b244ee85590bd1 0x1204072879f0e5a 0x2774363424d85da)) (q (w 0xc8400c824d0e3e 0xcfc112833903c6 0xfdc2f4855901be 0x8c27481570a2a) (w 0xcfc19c87d90562 0x78e0ab80df1396 0x9412084630379 0x3c0f1807b1876)))) (q (q (q (w 0xfdc240810101fa 0x37c01184e90a2a 0x178c731402382ae 0x55c01180df8116) (w 0x78e2f183be8047 0xefc2748c7f0759 0x178c558800f17da 0x10ac01d8b88849b)) (q (w 0x27fc2f342b58702 0x13141c082b50ac6 0x1e9a126c24d001e 0x42215ac08b1422) (w 0xb5c51842db8012 0x124c27a42e3859e 0x17fa19dc48108fe 0x14f21e8c4d90aea))) (q (q (w 0x2aca1efc581070a 0x13ac4fa422f845e 0x10961698e268807 0x27b2216c5b916c9) (w 0x116422a802f002a 0x11ea21bc1150236 0x8dc39744638b72 0x19439f446b8e62)) (q (w 0x13de20f899a8927 0x144632f86af0ac1 0xc8a2b0c5c31629 0x34a42cc45698592) (w 0x110426d87708aff 0x8dc03587548b9f 0x8ac6c789428bc3 0x2862115c77704be))))))) (q (q (q (q (q (q (w 0xf1c32345e589e2 0x17ce3d884de8bcf 0x11fa31bc4eb1071 0x11140818c7d160e) (w 0x6341b685388c8f 0x19c621f84548c9f 0x15bc5c68ae91261 0x1a5e45f84548d23)) (q (w 0x14d41f485a10bf1 0x1a9627585148d33 0x29fa356ca3d047d 0x156c3be46b585f2) (w 0x42424146bf8686 0x141424c8bba8d8b 0x14d456185328d8f 0x1b76275890e8d9f))) (q (q (w 0xcaa384c4b70d2d 0x2e5a11ec23d0292 0x1c362df82f51116 0x25f235fc4b30d7d) (w 0x1fdc19f470f8a96 0x12a428147158672 0x1c7e16a88fa8e33 0x1ca620d84d10a05)) (q (w 0x2dca3b8c4e916e5 0x168c239477d89ca 0x1e3e41188428f17 0x1e666c5857512d5) (w 0x197c57b82d70bb5 0x1ede06a84608f63 0x2dcc07e881f001d 0x11c4bf47bb88fa)))) (q (q (q (w 0x1dba3e2c25f137e 0x1f823e4c2370952 0xb0c16b84a50972 0x1f7e25685088f9b) (w 0xa472c47ed882a 0x1fc611c8e3a8053 0x285a2b4c2390ad1 0xffc40847fb90ba)) (q (w 0x111455f847f091a 0x14f4202847a900f 0x100420284809017 0x206e0318118880b) (w 0xe144a3481f899e 0xa656d80289047 0x20ce0f381df0655 0x1e7a41ac05311b9))) (q (q (w 0xb5413a485b85da 0x21b62248ab890bb 0xea61c1806d0751 0x220616b855d0bbd) (w 0x22c2445c5571a49 0x2ef2446c1450962 0xd543db489389ca 0x1124068845e86ab)) (q (w 0xb86170890c8f6f 0x22660ee81db04e9 0x1422012c0250fc5 0x11fa3f1c4a9086a) (w 0xef4265489b81fa 0x2ec60948a58772 0x22c61ac8b709153 0x36a45dcc93189d))))) (q (q (q (q (w 0x29842f448bf8012 0x233e60185129197 0xb72468c38b1669 0x2e6c28a48dd84b2) (w 0x1554118859e91c3 0x11f424a85ba91cf 0x16ea05fc0bb017e 0x11842478807018a)) (q (w 0x147422280bf08be 0x204423040bf8016 0x2b4c5d7838e818b 0x1640298616891f) (w 0x10fc16e8290900f 0x1e5c3c248f58b56 0x35a2483c3fb07ee 0x106c12e490b8ade))) (q (q (w 0x244e5248ac884bb 0x11145dd8a2311d1 0x11ec1b18532927f 0x15024a3c4390b4e) (w 0x16341bf851d0436 0x1e6c6dd45898b12 0x25462758abc8f37 0xdda4adc4f11071)) (q (w 0x25a61cd83a30066 0x25d626c840d0a05 0xa724bbc38b08fd 0x27424bec267020a) (w 0x3546b5499781aa 0x267626083be9337 0x125a45fc00d117d 0xd2a05ec45d017a)))) (q (q (q (w 0x77419444978cee 0x26de5508a50934f 0x20e24dcc5d11575 0x172c3048bf3043e) (w 0x26f610e809e9377 0x26fe30685b30531 0x1c6e15581eb0e35 0x113408449c1837a)) (q (w 0x2736275847b1332 0x110e22084431079 0x20f65d385a50849 0x46c4e8c0130411) (w 0x27761c186a293b3 0x5d429181f51145 0x87c15049df8a3a 0x290a4aec1a112ba))) (q (q (w 0x31c3bb42ab8556 0x1dda155c0c10556 0xabc1588a430176 0x97c28e82ab0b76) (w 0x6844ef81d68557 0x2ec14e41a18556 0xa024efc1a104be 0x7d60ba852303ea)) (q (w 0x277c0fa89a303ad 0x147415581a10a7e 0x9c48e41a184be 0x39da155c1791bda) (w 0x97c28e82ab12a6 0x20ec59e42ab8342 0x247638886e70eba 0x694476c8ed11e5)))))) (q (q (q (q (q (w 0xaac0d0851d0a7e 0x7d422d852491e7 0x180418885bb02ea 0x1244ae82a112ae) (w 0x147447681a50a82 0x23cc15581a104be 0x18c2ab839e8343 0x116e1c586a28557)) (q (w 0x3a351c44b10cd 0xd74293486792fa 0x19437e435d82f2 0x255e26385ec91e7) (w 0x22b64a188bd1159 0x97c46486bb062d 0x257628c86fa862f 0x9ba4efc0490a81))) (q (q (w 0xb3c50142a98552 0x1c9c38e870713c3 0xc3419a42a98552 0x16ec30082a08e0f) (w 0x1c9e63686fe8e3b 0x1c443b085690e7d 0x27d6408852093db 0x5b44ffcd1f03ad)) (q (w 0x1bea506cb951c4a 0x159c29047fd8ffa 0x286e03286fa9423 0x5b462e49ed93da) (w 0x1dec4f6463b8c76 0x1c840328722943b 0x1c1e0ab87068e43 0x48a154c13b0551)))) (q (q (q (w 0xa8412882a901c2 0x6943908a1d05da 0x1dec024803f0716 0x6840ae800f0706) (w 0x18ec46387070f9e 0x48e0d0800f0092 0x1824154c2ed13d9 0x1c1e3bd87210b66)) (q (w 0xeec38382a90541 0x1dec390800f0092 0x6841c58383034a 0x7a409180490c76) (w 0xefc2b3851d13ea 0xf542f64123801e 0x231c09185cb02f6 0x2f1c31d81a10a3a))) (q (q (w 0xefc2b381a50092 0xefc2b38523001e 0x69471289ff0a3a 0xc42091c00f0092) (w 0x69428e829f1422 0x1ff448e417b8092 0x180c054850d0682 0xf3428e853f1c02)) (q (w 0xa7c1ec83d507ae 0xe2c1df81a502f6 0x114024803f0706 0x11609181a1001e) (w 0x1144a988bf0859 0x48c00783bf0342 0x2a64088a0c808b 0x994291816d1b69))))) (q (q (q (q (w 0x1474506871d07ae 0x114054844f1936 0xefc0d2838b0092 0xc9c56b4045801e) (w 0x1fda054c2c90b7e 0xf143f0412384ca 0xcac19285df03fe 0x23ba0bdca471466)) (q (w 0x5aa0f4c0330062 0x29dc148416b82b2 0x14442cc42a9851e 0xe0e1fa8686864f) (w 0x179c43083c51831 0x11bc22083828777 0x25aa1c1c65d190e 0x1e321e6c7790416))) (q (q (w 0x139c06143d98a8e 0x113e0e98cb68187 0x192a2b3c1570d49 0x112c3be45e78ba2) (w 0x18ee226889a8c07 0x22b2325c4f1120d 0xe1440546a58616 0x1c7607f8c0c8e0f)) (q (w 0x1722390c54f12c1 0x51c3eb45558aaa 0x29c109809e8b93 0x21c34740a7815e) (w 0x1a3e2a3876a8427 0x24ac391c2370e05 0x2c6058800e8efb 0x1d423c6c5591631)))) (q (q (q (w 0x33742d647f78aa2 0x202e24f80648ffb 0xb4c69581e50fa9 0xedc2df87b09137) (w 0x170424385dc8f63 0x105620a8d5e915b 0x231e39e877d0e7d 0x23be4b585910a05)) (q (w 0x3a483c3570a49 0xa8c147491d8202 0x13ac5b942a5854a 0x27d60a18b6893db) (w 0x27fe11b806b0ead 0xe3a506cb370be5 0x14345c1847b0856 0x364a215c5b10772))) (q (q (w 0xf944b54a1187d2 0x82c29c4a1d87ce 0x192c28a4a2f8406 0x290e2c18876947b) (w 0x1e1a523c35f1251 0x29462a78787830e 0x296622384bb1209 0x1bca310c1630c41)) (q (w 0xbc0f441a18342 0x111c25d87ae83d3 0x265c00e8c0e8f5f 0x3344a940d781ae) (w 0x33224cbc25f01a6 0x116422a843d087e 0x2a2e0808bc094df 0x2bbc5458c69001d))))))))) (q (q (q (q (q (q (q (q (w 0x3f422689ac952b 0x27ec1e885c89537 0xdf41d645c985ea 0x454531811a954b) (w 0xedc4fe87de94c7 0x13466a684d509a2 0x20723efc4d70799 0x60c29a481d82a6)) (q (w 0xd6c23249fd8ae6 0x162c43b860c86b7 0x2ace2ab8a6488cb 0x2cfa4cdc99b19e5) (w 0x2b0e20d8ab98962 0x188e0eb88770c45 0x14e20bdc17b0a11 0xca443bc1fd0402))) (q (q (w 0x2ab429b4ac9945e 0x16ac21c85a70522 0x16ac21f8c7a8a6f 0x2b862ae88e695a3) (w 0x3a571c4d315ed 0x2a641494ae98042 0xbd40c3854f1a3a 0x2bae02c83a29533)) (q (w 0x29bc578c0eb17f9 0x26e61de89b895e7 0xaa257ac4eb1b59 0x77c3564b0184b6) (w 0x30ba356c5990b3a 0x2f8a581c0ef19e2 0x1dfc2fc82d107ce 0x168c21e83c10f06)))) (q (q (q (w 0x12ac281886908b2 0x98c066827c87cf 0x2b41e98098960f 0x2660e8824313d2) (w 0x2b629081310755 0x1bca098c8bd0de5 0xf1c44f4243984a 0x227e035870287a7)) (q (w 0xefa45ec0e71595 0x1552301c6030ee2 0x174430447718c2e 0x2c560a08a6a93d3) (w 0x75a597c4ab0eb1 0x53419542af855e 0xfbc68487e09667 0x2f8a59ac7790bf6))) (q (q (w 0x167259ec77f1646 0x3a4b7c39b12de 0x343c40a4b3f92ee 0xd6a40ac4451392) (w 0x4044bb435b8982 0x1ade35b86f2969f 0x26e246ec25b11b9 0x14643814b5d89de)) (q (w 0x3ac6cd820896d3 0x214c51382f901ce 0x31441064b71830e 0xbec102857d0316) (w 0x62c512820c9703 0x81617d82050afa 0x2bb2106cc370c19 0x1422576c7c706fe))))) (q (q (q (q (w 0x341a0eac11b03aa 0x10f400a83c101d6 0x454284811b087e 0x12ac43488c510ae) (w 0x2d0449448c58282 0x2e3e26788569713 0x23f416a84b111f1 0x1f1c226895e91f3)) (q (w 0x2f5c4b8800f04ce 0x33f24afc1031516 0xb546954b9384ae 0x2e6e3be86fa9733) (w 0x330437d4ba18dfa 0xf401d829e977f 0x2f2e44983be9783 0x34ac5e6c1e504e9))) (q (q (w 0x23bc4304bcf85a6 0x1f1c0d348ef8962 0x6c0074bd7801e 0x27fe4ff875e97b7) (w 0x1de22f0c5e10eb9 0x8e443c4be7825a 0x139e27389e890f3 0x197a5feca9f0661)) (q (w 0x253459f4c03859a 0x134653184d0967f 0x2cfc00781a51001 0x2c4407d8774834b) (w 0x1c0a3bac1250256 0x10d43f04801911e 0x98c0688280886b 0x278609f89e094c7)))) (q (q (q (w 0x3ce079836b08e9 0xeac2a1870b0759 0x1c2e25488708a87 0xa4a59fc0fd08f9) (w 0x2d2a46ec28f11ba 0x94c0d64b4b8b02 0xdde1bb839c835b 0x1bca1cec91d157d)) (q (w 0x3f455f4b899712 0x3084499439d873a 0x261c4d54935926a 0x9f613e86f29357) (w 0x150a55bcbed156d 0x6ea2a1c03b008e 0x8e468d4abf8476 0x30362e285f2980f))) (q (q (w 0x304639e82370e7d 0x157a4adc58112b5 0x2bda60acd5d01d6 0x23a472b4c198aea) (w 0x322c63385169843 0x23a28bc15902d6 0x14ac0be8d6103f6 0x30be56983be984b)) (q (w 0x18141dc83fb12a9 0x34a24aac9b91576 0x30de2cd859f0786 0x63e1a98a59031d) (w 0x2a961df8bed1549 0x117a3f8c1870fe1 0x2f62e684bf017a 0x20e225fc55b1791)))))) (q (q (q (q (q (w 0x173627887850802 0x1e1620884d50a05 0x11824f5c9eb0de5 0xbec3d84c3b8b62) (w 0x274c35a8d6509ba 0x31262df8c8112d6 0x16725dac3791769 0x138251dc5771476)) (q (w 0x18a403344e1915a 0x1e6e17a879a8c53 0x123a3bbc7770de5 0x1bca247c3bd09de) (w 0x3541ad426384c6 0x11d46258d3a86b7 0x28e42ce4c4d8776 0xb046444c4f8aee))) (q (q (w 0x185c12b88fc8583 0xe5c62782c10cb2 0x14c2df8911189a 0xca2626c55107ea) (w 0x2d841df4c539c32 0xda42a6828698b3 0x316e0f289b2850f 0x375262ec13f14e5)) (q (w 0x20cc1958ad703b6 0x105c1d14833858a 0x2d42394c8187a6 0x185c51784430ffa) (w 0x15546b283970732 0x155c2bb8d09189e 0x16c02a83f50b7e 0x110e25c87b08733)))) (q (q (q (w 0xfd41cc8af710c2 0x187405a8cfe8733 0xe5c570865d0cb2 0x11bc31783cd08e2) (w 0x16fc1cc844109b6 0x159a02ac05b00aa 0x2ec4d643998c96 0x5a437940c18182)) (q (w 0x9ee13d86f282d3 0x1bca13fc27f0de5 0xb7c37942d985b2 0xa0614086f285bf) (w 0x36a141c2830de5 0x9b407040db84da 0x33606686f281c3 0x1bca068c0d10de5))) (q (q (w 0x36437940d381a6 0x5be0b786f281b3 0x1bca12fc25f0de5 0x984379427784ee) (w 0x5d60ba86f284c3 0x1bca0bcc1790de5 0x228c37942e585ca 0x18be42486f28aab)) (q (w 0x1bca064c26d0191 0x262c37948499302 0x26064c986f29147 0x1bca10cc2190de5) (w 0x246c37948c99192 0x211642286f29237 0x1bca4c5c9a50de5 0x263c37949339266))))) (q (q (q (q (w 0x26464c886f2931f 0x1bca175c26d05d5 0x276c3794985930a 0x1ae635c86f29327) (w 0x1bca4d2ca530de5 0x1f9c37949db951a 0x27164e286f28fcf 0x1bca529cb410de5)) (q (w 0x2e4437947e98fd2 0x1e963d286f2951b 0x1bca3d4c7a90de5 0x31a437947eb8fd6) (w 0x2e4662286f29683 0x1bca622c26d18bd 0x330c3794aef95de 0x31a66ec86f298bf))) (q (q (w 0x1bca526ca4d0de5 0x54437943b5876a 0x320e6f286f282a3 0x1bca182c3050de5) (w 0x262437943218642 0x1fbe3f786f29313 0x1bca3eec7dd0de5 0x1ac43794c8f9cc2)) (q (w 0x1c5e38b86f28d63 0x1bca279c4f30de5 0x8ac37947a18f42 0x6ce13681b28457) (w 0x1bca649c26d197d 0xb8437947b78f6e 0x21b643686f285c3 0x1bca3f2c7e50de5)))) (q (q (q (w 0x1a9437947c58f8a 0xc5e18b86f28d4b 0x1bca1aec35d0de5 0x7d437948ed91da) (w 0x9b613688be83eb 0x1bca453c8a70de5 0x1ebc37948bf9636 0x2aa655486f28f5f)) (q (w 0x1bca58dcc0f0de5 0x35c3794997932e 0x2a5654a86f281af 0x1bca531ca630de5) (w 0x84c3794b07960e 0x24d649a86f28427 0x1bca42ac8550de5 0x21bc22b46f397b2))) (q (q (w 0x2f6600a801310df 0x2c4255fc553157d 0x3ac6d24c0f988a 0x241e28e89069963) (w 0x17ec3bc83ef0be5 0x90c3ec4cb38b7e 0x287450883a08fb3 0x32de4fc8116996b)) (q (w 0x13da632cc6504e9 0x33441d04cbd8aa2 0x17c6134cbf8372 0xa446a78d34984f) (w 0x57c42982f904a6 0xc344704cc382c6 0x28e46a848e189da 0x32e42cd8d4b0546))))))) (q (q (q (q (q (q (w 0x35944b589d31a56 0x31fc5524cc58b7e 0xee42f184eb139a 0x273631b89510802) (w 0x4ca4d1c9a30b15 0x25244dc41338922 0x1246275851517da 0x204a415c4451055)) (q (w 0xfc3f388ed0b6a 0xe9643683a5075e 0x2e724dcc26103ad 0x111468789c90176) (w 0x300a05dc6dd09d6 0x2e8c5764aa5857a 0x16d41bd4aed86fe 0x18725cec37f08f6))) (q (q (w 0x2bba5d1c2dd1c52 0x11145114c0382ae 0x384c49186169447 0x3a1452582f10cb2) (w 0x248e0a38bb316aa 0x2c7c224826d17b5 0x1e9a0c7c905031e 0x130425d83bf1152)) (q (w 0x31fc5ed48a99776 0x11141a98813074e 0xefc5f68ab109d2 0x22a45dd84c10976) (w 0x12f42628ab09027 0x2f7460084749153 0x2c0e5818ca697b7 0x3bc67c85f717b5)))) (q (q (q (w 0xf741ae809697b7 0xac4c8815305be 0x2bbc03e83570506 0x6437b409782f2) (w 0x1c0c37f835d8dea 0x2bbe00c86f487bb 0xf7617b82fb07b9 0x34345af88931021)) (q (w 0x162452f4c01888a 0x118e231827e994f 0x28f24b3c2d512cd 0xf3c5c24a3d89d6) (w 0x1f825c2c4eb0ace 0x1440dd4ccb94ce 0x81c1058852999b 0x154c114859d0417))) (q (q (w 0x326664c8508999f 0xaa668c1750a4d 0xae0bb852703ee 0x177a0bbc5a50bb5) (w 0x1e0448141f78962 0xf3c26545279716 0x1acc2d489fc8997 0xb542edcddf04e2)) (q (w 0x23e4389c7130eca 0xd4c05649038e06 0x2e2c3c084470b6a 0x8ec2cf40ad8a4e) (w 0x149e03587110da2 0x16743e7856f0ec5 0x15642ed823b056e 0x27fc29387110da2))))) (q (q (q (q (w 0xf3c21988a500d6 0x1084674423b8816 0x149e47c86d70843 0x23a429387130ecd) (w 0x126411d83a706fa 0x2fb417e423b805a 0x24141a98a590982 0xd545c5800f00e2)) (q (w 0x109c51042fd815a 0xdf4474890286fb 0x8ee038802d0476 0xe9c474848d0995) (w 0x4041c08bb50902 0xf6411d442780e2 0x28c0e2423b884e 0x12402584330252))) (q (q (w 0x2a441d588a5079e 0x2dfc451823b026a 0x2e2c00782fd00e2 0xd4c056890506aa) (w 0x28e63685088097 0x1cda056c8210ed1 0x239439841358412 0x1242e3423b90fe)) (q (w 0x153c0c38b0285fb 0x12c36d435581de 0xf660728b42879f 0x1c12213c06b0df9) (w 0x344007443399aa 0x1b6036837c891b 0x12321bec94d0eed 0x2592246cc130f52)))) (q (q (q (w 0x149e2ef85dd0b22 0x15c41b7892f08dd 0x3464139446f89aa 0x135c47745c7835e) (w 0x77c5348cca8bb7 0x14c419584ad093a 0xb244108ad7029a 0x2fb428641df8b7e)) (q (w 0x1c4e5f683a48e23 0x8d413781e50b35 0xe464e426f858a 0x166c0f383228f03) (w 0x12dc54e4235846a 0x1f8464f8a848647 0x2396695855d10ff 0x1f5238cc41b0e31))) (q (q (w 0x106c73741db83b6 0x23be20785988fab 0x148c1a0815d10dd 0x31dc6b9486f8a42) (w 0xc92481c56f189e 0x10ac736492f934e 0x10ae2d8847b0a1a 0x19542d0867f0d9d)) (q (w 0x35ca2fdca7f0bf6 0x362a367ca3903fa 0x274a4b2c3e51aaa 0xd0c59449a78afa) (w 0x116400b8165087a 0x1e7a4fec61908aa 0x1162510c853006a 0x2f8c5684a858686)))))) (q (q (q (q (q (w 0x10f43328631118a 0x11641e084368ccb 0x2a765a6800e9523 0x30e27580c30e21) (w 0x29ba0f7c42f03dd 0x126426284bd1582 0x1c462ab8e28885f 0x147e37e85190a3d)) (q (w 0x2b0636d804b12b9 0x17bc2d8850b08f5 0xe5406f450b8bd2 0xb6a06fc4f91582) (w 0x11340fc42db8016 0x1e9c16d824d03f3 0x43c142856303c6 0x1e0c6e1424d81be))) (q (q (w 0x22c28582db856e 0x17ba045c24d06f2 0x22c0f184c505b6 0x211a045c95d049a) (w 0x93604584c31b86 0x36a16dca59173d 0x11245f68a570cf6 0x241452c8b1f05b6)) (q (w 0x43c04584c3049a 0x8ec6fc408b81be 0x45206fc28501b7 0x4ec14284e90476) (w 0x120211dc4c31866 0x37c687824d9926 0x390c11d850d07ee 0x36a06fc4c31866)))) (q (q (q (w 0x30cc06f845f088a 0x93206dc4c3050a 0x1114286845f07ee 0x1ac37384e91a1e) (w 0x36e2618e4301b6 0x37e36d80230a3d 0x308a06dc0db0df5 0x17c2f581170b62)) (q (w 0xfdc13886c3056e 0x8ee27485130852 0x94c11d849915e5 0x36c28c80df07c2) (w 0x8ee71986c281b7 0x37c06d813b02b2 0x2bd206dc08b0df2 0x32435140df8b96))) (q (q (w 0x39f45b140c99006 0xefc25e812e849b 0x36e06d8e7d049a 0x2624097cbe10df5) (w 0x36c01181570a32 0xb6e1fd8e2c849b 0x3a25ec4270df5 0x343c62187b70c06)) (q (w 0x1fa42d884bd1a1a 0x36c6e186fb0986 0x13a4411842a897b 0x8ec37c442b8b62) (w 0x36c6e18c588477 0x178c06d87e90856 0x142e6e1827c8857 0x5bc14145eb84c6))))) (q (q (q (q (w 0x39408b82948c07 0xfde41d83f70902 0x4ec41d811b0529 0x1bc43bd83f70a2a) (w 0x5ac274824d0116 0x10ac26285e3077e 0x4ec11d86da852b 0xefc0b582950642)) (q (w 0x36c2f1842b098a 0x1022045c08b049a 0x2e8c32e40db8ada 0x22c28c84bc82d7) (w 0x2fbc1888dae8477 0xbec5938852849b 0x1de03b86f0852b 0x27ac0b4894d0d75))) (q (q (w 0xc8612f86b10aaa 0xaca1fbc9c10531 0xace50e857b09ba 0x1bc2204cc9b0de1) (w 0x12a445c442b9906 0x11e623c82a0897b 0x13166dd85a308ad 0xaa228ac0e711a9)) (q (w 0x145444181170062 0xc630a863f0c92 0xaa617d889b1bb5 0x1cba28ccbb91b59) (w 0x12c45974649955e 0x1a8e255872e8cf7 0x1ac63ad82370ec5 0x1dee29f8c350a81)))) (q (q (q (w 0x1cc23dbc35716a5 0x2e23f4c72f0efa 0x94c01840b986fe 0x1644fc89b68063) (w 0x200e08d81151d06 0x13222cac5950de1 0x1cc21dcc3b9077a 0x2a32423c23b0032)) (q (w 0x294c00782d90266 0x4ce5f089810fd6 0x49c46ac03f1639 0x4ca482cbe10202) (w 0x26de4c0890506be 0x71c37849c18dfa 0x34c0bc8282838f 0x12dc4c886a6943b))) (q (q (w 0x7442482b7003e 0x262409587030df6 0x270406986ff02ae 0x55c5a0800e8d4f) (w 0x1ae635c86f09313 0x26463538b07001d 0x2644529c2b70e11 0x334131850b0e06)) (q (w 0x1a9c4c48755001e 0xdf2353c9c10dfa 0x1c438b49898d4a 0xa241ed87ce8e2f) (w 0x153452249919b86 0x155c37986f0948b 0x2a36352873294af 0x1da2557c5b704f9)))))))) (q (q (q (q (q (q (q (w 0x1c0c25b88211546 0xadc6e182df05b2 0x16e40ae827a9547 0x1bc37889770376) (w 0x2a22560c101009e 0x27dc6764ad1931e 0x9ec0be82610372 0x1bc4112874d15a2)) (q (w 0x5746e481b495a3 0x8941c586f115a2 0x1d3452b83350de6 0x68c55146f39516) (w 0x1d541c586f30262 0x370c38487028347 0x98413d46f3856e 0x57436989f71547))) (q (q (w 0x61c66381b500c2 0x1bc2568c54d044a 0x1bcc19a8ad10fb2 0x1ddc39981a30eca) (w 0x1d54545874d0202 0x1bce3ec833e8347 0x115c0db84b519dd 0x16ac13d815d14de)) (q (w 0xa4c14680b504a2 0x1bc40c38a4506ce 0x2a2c3a6802d0de6 0x2abc4c340b585da) (w 0x1c0a379c1010242 0x115449d849909e6 0x75c15885bb0872 0x1bcc13b851d02ea)))) (q (q (q (w 0xa0c4c7802684ef 0x2d43b282770563 0x68c545874d14ae 0x16d423f40b58eaa) (w 0x9de080838b0a8a 0x13c0378a930de1 0xd8c522859489e7 0x1360ae84f3009a)) (q (w 0x61c146825104f5 0x1d940268c8d0de2 0x87c10e821104ee 0xbb408080b5105e) (w 0x2a2c3a68a570346 0x1a9c3d981a3151a 0x2b2026c6fd1382 0xb7c3818309096e))) (q (q (w 0x68c02682b71b86 0x270437e87550f66 0x1c2437d404d8d4e 0x2b043b640ad856e) (w 0x1bc40278779198e 0x25044c140b580de 0x1de405a87388347 0xcfc17682250346)) (q (w 0x1bc401f89630672 0x31fc26784eb015a 0x404094871d00de 0x55c0118a8b0e06) (w 0x1bf44e086a7009a 0x229c15b8696809b 0x3c09980cd0e92 0x12c44e1806900ea))))) (q (q (q (q (w 0x3f422689f0815b 0x21ec007850306c6 0x1a403a80b58836 0x9ac0514211809e) (w 0x2b605682110147 0x2b424c87eb0cf5 0x11f2056c6f10baa 0x47c007844d11b6)) (q (w 0x1f42588a950276 0x13437e80ad00e2 0x3c3e38700815b 0x334131827e823f) (w 0x1bea10fc15d0423 0x7941f283c510fe 0x177c28285090b86 0x26042588c6d0bba))) (q (q (w 0x212400f8075056e 0x7c10f800e803f 0x13c0dd81b902fe 0x133c63f401f8de2) (w 0x1a42588c6d0a0a 0x13437e80ad003e 0x2b63e3800e803f 0x7e3788553003d)) (q (w 0x1d40bfc88d0d91 0x4cc32480b4843f 0x13c2ea872d043e 0x1a943bb40b58de2) (w 0x2d605a81030267 0xf4634817f0e59 0x2d605a810100d2 0x31a43bb830b17ad)))) (q (q (q (w 0x1f403886f50206 0x13437e801f016a 0x20240698096803f 0x236c24040978dfa) (w 0x34c06684b107e6 0x25c40e812718da 0x25e00f804d0dfa 0x4bc26787190df1)) (q (w 0x1ffa05ac04d012e 0x4044cb84830872 0xbfc1148e6a82ff 0x19b432e83f107de) (w 0x1034003861d0a06 0x29bc1a2843f12ea 0xb5c161845908aa 0x12c418d802d0d2e))) (q (q (w 0x1e940bf872d009a 0x5fe02686fd0aa6 0xd8c1c58a1f0e9d 0xa9447a421f8906) (w 0xd14003863501ee 0x43c0168101043e 0x10fc2d3843908b2 0x1bf400781e708aa)) (q (w 0x22e422a85a30bba 0x1c58c8982800f 0x22e42ac84590682 0x12c406680d302fe) (w 0x1bc405a812f009a 0x26dc37d4007812e 0x177c1a08afa816b 0x5e414182b71182)))))) (q (q (q (q (q (w 0x3f4080800f0952 0x14220bfc0b50242 0x4ec0a9821f84d6 0x2d4254817f04ef) (w 0x1bf400f8097000e 0x339c3664007809a 0x133c2558502803f 0x404090803f0906)) (q (w 0x16e41318179001e 0x9ac6e1850b0506 0x5144ba86d8812f 0x7c255850914de) (w 0x334007802d04d6 0x339200fc04d01a6 0x9ac00f80970276 0x1bf402680070e06))) (q (q (w 0xa341a18082803f 0x167c47385f70cca 0x20e2d584d90faa 0x61428e8cc912dd) (w 0x15bc146870102fa 0x20c4558e1d0bee 0x134c2d585a3087e 0x1be437a845509b2)) (q (w 0x1bc448085030e0a 0x1c0c00f81531b86 0x17aa00fc04d000e 0x12ac00f4083819a) (w 0x3c0808133009a 0x20c6e186fd143a 0x26200fc0070e06 0x2403483190136)))) (q (q (q (w 0x24145c4409782a6 0x370c37d809997c2 0x26e00387030dfa 0x54c05ac4ab122d) (w 0x7a0bfca950276 0x13404d817f0aa6 0x146200fc6fd0de2 0x7c14485cb1322)) (q (w 0x1c3818dc30132 0x1e02684f90dfa 0xee41df8bb91779 0x2c3c1448991023a) (w 0x141200fcbc30fde 0x4ec10f409998da 0x12c418281530426 0x1bf427c801f0e06))) (q (q (w 0x30a200fc04d000e 0x370c301800f0202 0x12ac37d409b8106 0x24745a8417f9786) (w 0x1c5c007421f8c06 0x20c6e1821f01a6 0x87c0bf8276843f 0xcd4121809684d7)) (q (w 0x3c6e180a30496 0x404115808301a6 0x9ac04d80d3001e 0x20e0bf8083043e) (w 0xe2204bc277067d 0x5fc3ec8097056e 0x7c10980830e06 0x1e02686fd000e))))) (q (q (q (q (w 0x26200fc3f308fd 0x2b64306404d8cf6 0x25e0a98d308107 0xcda04cc5b304f9) (w 0x5d418481d7132a 0x9f413082830132 0x1d341a987a08137 0x19455f875500c2)) (q (w 0x186003815d0aa6 0x1362ea804d0ea9 0x221c051c04b0df1 0x154c032804d18da) (w 0x18603086d2809b 0x5d6381863d000d 0x1c1403084d70099 0x1bc4130871502a6))) (q (q (w 0x1c0ba8b4904fa 0x1a026c09b0506 0x264c13e40619736 0x1c2338b11024a) (w 0x2a9a026c04d02ae 0x26e23386ff18de 0x300c00789db00c1 0x7ca0bac1571622)) (q (w 0x11845b288110852 0x24cc10e8b9b0f5e 0x434063813113ee 0x13416c800708ce) (w 0x31e0ab81251622 0x31ac06b8b110111 0x5d4063806102ae 0x4345c88b9a80c3)))) (q (q (q (w 0x2c44092800708ce 0x1bfa030c06102ae 0x12c421040c7954e 0x370c38186ff0d86) (w 0xb7c184833d02a6 0x31a06bc061009a 0x1846e187030e4e 0x182c26782d913ee)) (q (w 0xc2409880d7042a 0x10ca063c04d05be 0x119c49986ff05da 0x1346e18703000e) (w 0x35e0a980c700c2 0x370c381809b000d 0x18406b8727018e 0x317c0074061809a))) (q (q (w 0x250c3bb89c501f6 0x136030804d05be 0x132030c3050769 0x1e003877d025e) (w 0x1a026c06f0de1 0x16fc4b3406f9982 0x2bc1fe809e8137 0x54c0e88249089e)) (q (w 0xbac19a40c780ea 0x2bc1fe89bd013e 0xb540fb409f814a 0x133c4438752814b) (w 0x1ce43b48c7d151e 0x1ccc443872c81af 0x2c742678bc707e6 0x3c080847d16ea))))))) (q (q (q (q (q (q (w 0xc2c5f98b12821b 0x125437a829f05da 0x2d7c26784f5192a 0x43406b8b7316ea) (w 0x404094813b02ae 0x1bc206bcd03001e 0x40423e410d8386 0x1be456e86c2825f)) (q (w 0x4a409d8097099e 0x1ed204bc12f0202 0x25e02580970202 0xefa097c2a314fd) (w 0x2f455841758fea 0x2f61c0844516fa 0x14420bfc3dd1a11 0x296c0dd41c3878a))) (q (q (w 0x31740ff86aa83e7 0x454195802f064a 0xfda0fbc2c70236 0x27ac00d8845032a) (w 0x84e0b7825f130a 0x85625084b31965 0x33607d80cd062d 0x1b6a10ec1430d85)) (q (w 0x2c2c37f421f827e 0x50c03a86c28457 0x2c4409580fb001e 0x87203ac13b024a) (w 0x1e9406e812900d2 0x87c09d807517c2 0x21842c889d280eb 0x144c4678499063e)))) (q (q (q (w 0x1c0206ec13b0816 0x1bc42a7821d8342 0x9ae59b84de8487 0x262c3e781f10aa9) (w 0x1bc213bc4030622 0xca4380823902a2 0x1ddc0be82ed0196 0x1c1403a889d18d2)) (q (w 0x162464d415184ee 0x90c24f82230e02 0x1c0c13b81510a8e 0x8762a3821c82a3) (w 0x1ddc0be82ed0195 0x84c382894d18d2 0xbb41be42138642 0x8e415b8d1b13d6))) (q (q (w 0x1c0410986f11406 0x1d412f821d0342 0x147c38181510dfe 0x302c36141518e06) (w 0x2f4687874c8427 0x11145b9847b001e 0x1cc4035846a817b 0x88e02c8c4c843b)) (q (w 0x29bc4038a49022d 0x152421f83430d16 0x315c22a8459166e 0x8b419342438aa2) (w 0x138c15c8d8b07de 0x141c53982ad17fa 0x1544032841b029a 0xa264eb85ec84fb))))) (q (q (q (q (w 0x2e72151c0070db5 0x97c6f842d789e2 0x2600480c685b3 0x1b3a063c5e30a2d) (w 0x15dc60c42018402 0xbfe18489e885d7 0x14c20d2c94d0349 0xdbc15943058b7e)) (q (w 0x232415780988567 0x91437840998b66 0x91e12386f0848b 0x1bc20b4c1690de1) (w 0x92c37842418482 0x20604086f08497 0x1bc2042c0850de1 0x1ec3784087810e))) (q (q (w 0x1ce03986f080f7 0x1bc20b7c16f0de1 0x65c3784195832a 0x6660cc86f0832f) (w 0x1bc20cfc19f0de1 0x5b4378419d833a 0x5ce0b986f082db 0x1bc203fc07f0de1)) (q (w 0x6fc378419b8336 0x6f60de86f0837f 0x69a0e2c1c50de1 0x6ac04441a78356) (w 0x6ae2ca85248113 0xeaa157c19d0a81 0x66c0074319810e 0xc9e12f8c8e8643)))) (q (q (q (w 0x4b2195c19d053d 0x22b40bd4337979e 0x222a0bdc50907ca 0x2f8c53b81610462) (w 0x11d45f888a106d2 0x1a2c32680f317ba 0x9ca079c0ef1cf2 0x6f20b0c1170026)) (q (w 0x1ec433433982da 0x184c12b8cf6867f 0x4dc338436f8c82 0x1454308811506fb) (w 0x1c940fb438995e2 0xed609f81f7858e 0x1f821e2c6710c39 0x136427d83f1989e))) (q (q (w 0x5921fbc5bf095a 0x186c07b863f0006 0x377415c82c50c3e 0xa3c0c6827104e6) (w 0x25fa07bc253051a 0x2cac37e418d833a 0x19ca147c4c106b2 0xabc4a1838d0092)) (q (w 0xe362b888ee86b3 0xff63058a430c11 0x3bc44b852f1105 0x23fc381440d8b4e) (w 0x10ce2528af68853 0x110e41084a50885 0x33ca067c0cf0249 0x39945e0444f80f6)))))) (q (q (q (w 0x33a230c02d009a 0x118400740cf81f6 0x55c067899b1c7e 0x38fc5e0800e88c3) (w 0x11d61a889d288d7 0xf343bc82c10259 0x88a24ac5bf1222 0x16fc1dd8c8108da)) (q (w 0x24441608c868447 0x18f438182230b7e 0x130637c849f0db6 0x1b0c0ac824b0679) (w 0xbb4101841f1112 0x130451c8d09189e 0x1bfc34383470dee 0x119c26d8c6f0446))) (q (q (w 0x16fc36d849f0be2 0x1be41fa863d0e06 0x244416087e08447 0x156c5cc43478b7e) (w 0xd1e1e683f5068e 0x9d42c880170745 0x201c30b82c915ae 0xe8e4888659025a)) (q (w 0x3b41d18a5d0929 0xd1c1d98e7901e6 0x25ac1e687790f2a 0x1be42df83f50446) (w 0x18f424f86db0e06 0x1db 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,12953264180),(4,7121222419309793476741),(12,139103321989303),(15,7933045818127841116292),(17,1139534415212847257),(18,98417364869254),(19,1017930077441392789),(20,1013427027972497541),(21,8338811121961370976389),(24,3763383518155996602372),(33,13825794191),(34,631419243545334952107684544644),(37,14295834777),(38,84121834545192),(42,38388006850636207333122057),(48,9408875411621320851508),(50,6980034645),(53,16980287575),(54,932355636938809479),(55,106113140760661),(57,110510113611816),(58,100609676443681),(59,80274080735272),(60,923348437818286213),(61,84121834528808),(63,110510113595432),(64,84122371432488),(65,631424986385772037510161481862),(66,110510650499112),(67,110511187370024),(68,7379346223155702169641),(69,1139534415212847159),(70,123159329702032),(71,1144041314113142950),(75,64987622063123753298100359),(76,138000387440692),(77,69827377668149),(78,9408839394919399743638),(79,5111645118174024777867010040184885),(81,14295441480),(82,68726725287989),(83,62871743399174749788635270),(84,572025876515373109),(86,8523364146484884848772),(88,8993669139),(89,468396903651024913),(90,79171347456032),(92,9408879932815282159817),(93,1148557008301646037),(94,76472749413385050012778568),(95,1040451924875976851),(96,1148541614467227795),(97,9408979012007419896009),(98,981901830849675412),(99,1139534415212847249),(100,76472897032376939128995893),(101,572014334193418278),(102,864791744037937204),(103,959367336682528915),(104,117107988783156),(105,84122639835188),(107,532378599941109787018038116406),(108,117107988668468),(109,8191291231262276173935),(110,68010268279717495707279393),(111,1148557008301646017),(112,954845044417790005),(113,1148555908790018246),(116,9408852905718818807991),(118,900803496881348661),(120,1787976884513071108),(122,69520835587228885514117270),(123,2089301134510211351803833256050712),(134,91270472073256),(140,4503227309700006360497964179464200),(143,7933005259341841858662),(145,860288146155643045),(150,2361467000100808409132),(151,69826370838587),(152,106115557081140),(153,106115154231348),(154,1135007169977425956),(156,1144019871287615632),(167,53330676531217),(168,824226905892225049),(176,238718269719232517),(180,95118829191208),(181,17281444704722641977908873823422398468),(182,11611185192),(183,90718635196456),(184,959377231817392261),(185,11074052136),(186,981897981954932872),(187,68726724984883),(188,11074052148),(189,37782510959200007860224032),(191,572025330585042991),(192,14832787541),(198,9408879915220948369448),(199,8302025742198798221365),(200,122060220833990),(202,100617059360808),(203,96218475716648),(204,127005338427432),(205,100616522227752),(206,127005875298344),(207,127004801294376),(208,15503646772),(209,900828788266180649),(210,1040449723704688772),(211,1035923583015108649),(212,1035927981732978822),(213,124257967702056),(214,2398355985748178935849),(216,7932924201696448471150),(217,1139537709519003701),(222,792724804889280552),(223,96768164659240),(224,69521536631058227958800521),(225,4575283467173465800748),(226,96768164429864),(227,96768030212136),(229,8191322758108934250504),(231,4648863265240792809516),(234,60755828229047164464267289),(237,270246217769164845),(239,4686035998006323879961),(241,1139534415212953804),(244,47832446869511),(247,8302034753246612103313),(249,727940178934492593807220351012),(250,1017911383931650100),(251,35737684934681),(252,1013428127551529107),(256,572014334193311791),(258,572013781216280623),(260,3691421732),(261,61026586763311),(262,77077802691065268636467366),(264,90170222338100),(265,79167588925465),(266,38388006891179600975142974),(268,139100100599860),(270,139102583701558),(271,10201079841),(272,16040902799),(277,123155503390753),(279,562985690569449504),(281,936859236700405894),(282,495453137977983021),(283,16979255381),(285,139103321989175),(286,35738154639377),(288,106114751782952),(289,3800457171732007559193),(290,106114751766568),(291,97318390079528),(293,106114751537192),(294,1148557007093424300),(295,139651399532649),(302,53332488560705),(303,12282388532),(304,12550823988),(305,12013690932),(309,12913153249393488076878),(310,83572884037685),(311,4058752106315032969261),(315,9408979012007084089396),(316,50583239622709),(317,103366039732276),(318,2515258978424395726478184861311001),(319,97867541938228),(320,846774597487591476),(321,103365100077108),(323,4685936913317500477465),(324,9335115471768526487716),(327,123709353992278),(330,572024226576769071),(331,8302030246898340274261),(337,12952436760),(338,33539064520726),(340,14905541237433698803765),(341,328801260268757017),(342,3173168776439746789401),(343,1040455772025577512),(344,954873084783132724),(345,572025879065714767),(346,1013428127551528985),(352,8389091381),(363,1148544913002586313),(364,869295344940531764),(365,127008761323727),(366,17531453724441157293981700),(367,106115557072948),(368,1067465274826399796),(369,567522276753776686),(370,139100905906228),(371,153522096325138618491951267844),(373,4686036005705858367546),(382,896320791733747847),(383,1148539965468582060),(384,4648867771589467684908),(385,106115690905654),(386,572025876515356719),(387,10773173287763390537732),(388,140200686117036),(391,1148541613930717359),(392,140200551833772),(395,864791743836618804),(396,905332389907210280),(400,824250550828695592),(401,68727664713793),(403,959370087005102132),(405,1040435979809374248),(406,1148557006153900192),(407,3394583758416736854056),(408,1819524072808554528),(409,21102731796260786667618108036480024580),(411,314474551271816547086895587374),(412,792728653314195496),(413,9371954913972309246102),(415,64986515060298955814387752),(424,15436079215),(426,4685936913316292403225),(428,4685796232026425168583139261775912),(429,1013427027905290373),(430,139103320932406),(439,14499433605051229192196),(440,571992890830880815),(443,54168150451399864465723891528436350982),(445,1148544913740783817),(446,46733338091539),(449,314463066919297108472376967212),(452,117571172232811529457836036),(454,486445941273518153),(458,106113677393944),(460,9408852905719422787737),(462,1040453574142926980),(466,959381083329691700),(468,8523332621290379026567),(472,1459209714809741316),(474,4362510361),(475,224306412503116),(476,123160135106767),(477,4686036001855420047430),(482,1824008432324231172),(486,69827377741871),(487,14295834648),(488,69825498570814),(489,68727664648261),(492,10134233113),(494,572025328839942191),(495,1148544913740849359),(499,4685909895568832258101),(501,15436677225),(502,109963377451062),(504,2576168108468739860872858805157932),(505,968384434159108228),(506,69824827482185),(507,2576175536109233895133781820915756),(510,1148544913472209068),(513,1148557008301646014),(514,131406069620886),(516,130857387352104),(518,3800475183379724541977),(522,436895898267099168),(528,6510313489),(529,140204712902849),(530,562979093835259945),(531,16980295893),(532,16911884341),(533,103366374359080),(534,117111747141780),(535,9335065932714931200006),(537,4612176961919296946222),(538,309512213788597724866498904108),(539,3394583758416938008601),(545,4686035987560627912750),(551,8301994206003068969000),(557,1040455773166428295),(560,306290688319359848050513481549691463573548),(561,8191322751509583790132),(562,77077507502618896007282860),(564,4362559541),(565,7010586994712637489284),(567,468430992605634639),(570,126452361044030),(572,64987548226606215304986790),(580,30829748465705265861550086),(582,968391031362994228),(583,1148544363515273416),(584,1148541614467653792),(585,963875880353570880),(587,1787975236655292420),(591,1638505),(599,35738289086496),(606,68726725288021),(607,802222928410648003911128522822),(610,4685968437415044980791),(613,1135030266232520913),(616,4612122915422750375961),(624,105785658358789363949223996),(625,4649007398023202455628),(627,140202833830078),(635,57179503927313),(640,35738154770457),(648,4575283464424686731308),(650,1751930493294796804),(653,486445939729899561),(659,37782769249645837886734396),(662,10773137257317372592132),(667,67103315556994605969236006),(669,35737685008401),(673,8523377657286786998407),(676,56631426146377),(682,103366375276596),(687,14942191480071398768646),(688,563017580701925422),(691,9408852905719489896601),(692,562985691710398505),(703,267426484357386766872950030380),(707,468430990323638319),(708,1144045711421718729),(714,11073388584),(739,31131795408129440671145988),(740,69825498456119),(742,1148557007630516431),(743,572013783632502857),(749,69827377766487),(752,139103255052384),(754,140202699579596),(755,1148541614736023735),(761,3542202753600629358668),(762,3800421132488084480022),(765,21103725755664602350500046195415957548),(766,1819489987612565536),(775,3136315827283694764036),(777,216055242866692),(778,1315081331319046148),(779,218254266122244),(780,50583239565348),(781,213858904293420),(782,222652312633348),(783,3318039),(784,15089675365617135403014),(785,9408857406568660320428),(786,21761550277852453192908804),(788,122406395747280599906304004),(789,468412297619251205),(790,105007722962976),(791,100616321007668),(793,3252503),(795,1148557009174143191),(796,3350807),(797,118210788794515),(798,2072663),(800,3219749),(801,3252517),(803,69521167687169556727668870),(805,140202162659535),(806,3252519),(807,4058752127207096115207),(809,126454038601752),(810,216057927548972),(811,572016533283668015),(812,217707194990636),(813,213861052039244),(814,222105241501740),(815,224854020571180),(819,3320765255824458571808),(820,1148524020133937302),(823,77077211823232327721869353),(824,6174711827),(827,3252549),(828,3318085),(829,138552692973661),(830,3187015),(832,3252551),(833,3318087),(835,222657145061452),(836,26643054691),(837,217709342736460),(838,27381252195),(839,138553901154409),(840,453136229485999189580994764870),(841,6752183940747769995358),(842,35737819275296),(844,38387453524891683795820582),(845,3318111),(846,12214345781),(848,1639378441399410732),(849,954863183070994486),(850,106115691372596),(853,2213848004917117108228),(854,272378243665860954894954201104),(856,1144053407936053374),(857,2213848004917117394950),(858,69826370822199),(859,1148555906574876724),(860,81373725884456),(861,1148518522240204950),(862,959350843269857414),(863,68725181620297),(866,549710364954037452123342520454),(867,7933059328923166031904),(878,1148541614467752086),(899,1040455773166649551),(900,8389304380),(901,563003285440045109),(902,572025876515356727),(903,572013783833567273),(904,328789163828887559),(905,8302016734999543840820),(908,563003286044188745),(909,12819341489),(910,968374535937269895),(911,8389361717),(912,495452588557656105),(913,8322211925),(915,15033565217),(916,436899747497435209),(952,2576088872447580480642132840857604),(953,35738289086489),(954,824246703007891601),(955,104465886789684),(956,69827377741886),(957,77077544414125840653402246),(958,712789),(959,69825297276990),(960,21460573363691889757585447),(961,4026982453),(962,53332488675407),(963,3837386676579804192790),(964,463922444504735766),(965,67625804152854),(966,15503753325),(967,138553633415364),(968,47832447057945),(969,69827176489022),(971,140203706269907),(972,572025879132758064),(973,572017630178107414),(974,1819489987276947488),(975,34088551882774),(977,3557064723),(979,1013428127551529110),(980,968391031362986036),(981,4362510386),(982,140204712886460),(983,1013430326977044532),(984,38388006864149756202401838),(985,106113677860960),(987,1040449724912566405),(988,33249297426088228964261943),(989,999917329072144537),(990,60480052396080),(991,689133215487361088),(992,123705863905344),(993,8191322753158112985223),(994,1148524020133584948),(995,1040449724912705683),(996,9371513496330056687701),(997,100617260548159),(998,563001085946994734),(1000,1013428127148482695),(1001,4362280982),(1002,60480388079689),(1003,3579073717151432368160),(1005,626473224678572532830096982048),(1006,77078356052833090762080308),(1007,572025878663061551),(1008,3320765255823988736044),(1009,563003285440143392),(1010,117110606028852),(1011,117107988676660),(1012,117661972742198),(1013,990910129816936500),(1014,563003284903239712),(1016,463906499438387236),(1017,105007722922016),(1019,138551887888489),(1020,100617327526020),(1021,869295345074798742),(1022,36876001039406278252265522),(1024,138542827626549),(1025,4685909884021946712089),(1026,46733808074805),(1027,1787969185918369801),(1028,118207768879236),(1029,13422485589),(1030,139102919499972),(1031,69827377766453),(1032,119861063303365),(1033,123709488275657),(1034,9335065929424986906758),(1035,117108257235078),(1036,35738288988192),(1037,4503227309700006360497964783501337),(1038,905329638242435217),(1039,4361238031037185552546585131614233),(1040,69827377725500),(1041,1040455223410835663),(1042,15168315597),(1043,571992890495336480),(1044,139102516822221),(1045,990911779219087566),(1046,571992890495352870),(1048,4686035998007666155573),(1049,562985691106353184),(1050,328793011515498503),(1051,572008834085085222),(1052,140204713033950),(1053,900803498021822473),(1054,562985691106353193),(1055,2140029502323630850052),(1056,3320792278522472734724),(1057,138553633374404),(1058,139100905914420),(1059,1139534415145738326),(1061,824249995636416537),(1062,139103389196489),(1063,139103389196452),(1064,1139534964633067667),(1065,34088551882790),(1066,106114818875444),(1067,53332622876704),(1068,3320765255824928448516),(1069,105007051874326),(1070,8389042212),(1071,572024230133956655),(1072,69827377856604),(1073,571992890495377446),(1074,6644473924),(1076,6510256210),(1077,15167168549),(1078,117111142899764),(1079,129757539377205),(1080,68725651284021),(1081,53332488560672),(1082,4612122903329531928601),(1083,468430990793383983),(1084,4612122903328927850521),(1086,436889300727308313),(1088,8389361709),(1089,30240126844950),(1090,68727664508973),(1091,53332622778400),(1092,328789163828887577),(1093,328789163828871193),(1095,68723839262773),(1096,7315431461),(1097,123709756727446),(1098,1017903684128571477),(1100,3557171245),(1101,572025875844210733),(1102,10133700633),(1103,14295203927),(1105,959382182505422900),(1106,138553499295951),(1108,9335065932723656401095),(1110,68725852823612),(1111,572025878663061566),(1112,123709353992340),(1113,8254881845),(1114,468427692459999300),(1115,4058752127206357917734),(1116,68726725247061),(1117,2068956826090948387987620001529860),(1118,2089231806845254059076751081005060),(1119,117109934825524),(1121,124258572673188),(1122,53332018651161),(1123,117661972824128),(1124,97868145918004),(1125,9335178530950610403360),(1126,105559626096665),(1128,1040449725718257799),(1129,69825297104947),(1130,968391027940466823),(1131,68725987065881),(1132,68725987008597),(1134,2287643987311497232388),(1135,468430992672481327),(1136,9408852901320436670624),(1137,140204713033918),(1138,314474552046647362073114656814),(1140,139103053717710),(1141,572010484829126688),(1142,1017930623573082164),(1144,124259109470341),(1145,14362148949),(1147,108312969494662),(1148,8389402677),(1149,68725651243061),(1150,8389042226),(1151,8389058613),(1153,572014334193565743),(1155,127007083233413),(1156,6510272597),(1157,572014334193483838),(1158,138554371571901),(1159,122060220833942),(1160,68727664451629),(1161,3837386691972967055367),(1162,1134986275296976928),(1164,76471974546469242857127960),(1165,9298023809293376192564),(1167,138551351550127),(1168,69825297096763),(1169,38386973832963681685938201),(1170,120960574455877),(1171,6510190624),(1172,118211795779732),(1173,8389320789),(1174,3837251556495415623705),(1175,35738289020960),(1176,4058752127208035762198),(1178,1148524018590162996),(1179,35738288914449),(1180,468414498118770705),(1181,8389304402),(1182,69827176489054),(1183,1148557007630541001),(1184,15503769766),(1186,9408879913571680878758),(1187,8191322703127045267539),(1188,1040455223679312073),(1189,118210789040275),(1190,118209782145156),(1191,9408965501208202059959),(1192,9408979014756534509774),(1193,896316943107244164),(1194,77078319285472125282664660),(1195,9335178530960543686844),(1196,38387490413869084560539692),(1197,1148557008704299215),(1198,16980295892),(1199,968384433085481113),(1200,4058752127206894788649),(1202,495453139991388205),(1204,807168341448901064183173947460),(1205,69827377872990),(1206,69823804758733514997424190),(1208,87971199107205),(1209,468414497984487432),(1210,572010485164662857),(1211,1040449725516660871),(1212,1040435979809603759),(1213,103912372674645),(1214,118209782268051),(1215,1148524020133937318),(1216,968391031027605556),(1217,126457259827241),(1219,127008760733831),(1220,968380035038740532),(1221,1148557005885464628),(1222,69827377815646),(1223,124807187562548),(1224,1148557006959288372),(1228,1148541614467629206),(1230,1013431426824708302),(1231,463918595878494230),(1232,4058752127208035786790),(1233,1076486768604668082),(1234,1139516820879081524),(1235,572025879065509935),(1236,140204712779969),(1237,1040455772696813703),(1238,1148541614467727510),(1239,6912925781),(1240,100615380787239),(1241,69826236964912),(1242,1148555358832672879),(1244,98417969037364),(1245,140204712902876),(1247,9408911456361728368806),(1251,900803498022150168),(1252,1139534415078768788),(1253,139101174472878),(1254,631425893080150267527395983512),(1255,1148518522239320087),(1256,30240126607365),(1257,69827377872958),(1258,1135033556780195901),(1260,247727118711201797),(1262,1040455772226904199),(1263,1040455769877831815),(1264,68723839148057),(1265,4462657519994195737160312458649670),(1266,53332152868889),(1267,436899746289295385),(1268,140202632503486),(1269,103366039478324),(1270,1148541614467727495),(1271,468427692459982856),(1273,31131979875570177766735876),(1274,35738288988177),(1275,106115355779217),(1276,1787959290313760772),(1277,69825498669118),(1278,27808430148949908308459560),(1279,139103657705574),(1280,257510570782376071020819980296),(1281,35738154770464),(1282,4649079440771954163756),(1283,3173083187703512612868),(1284,4575283472122610548780),(1285,6174761045),(1286,3542202751401538994252),(1287,34088551653395),(1288,69827377619015),(1289,53332421550148),(1290,69825498669088),(1291,869295345343234198),(1292,1148540514956067020),(1293,14227931223),(1295,3837386691973973729321),(1296,34088551882759),(1297,1148536116775346377),(1298,69822679752751),(1299,463901001746030614),(1300,14831755346),(1301,131407545172048),(1302,53332488593440),(1303,468430990793498671),(1304,4648867771589669011500),(1305,68725651284027),(1306,8389361723),(1307,161079661477892),(1308,69827176046639),(1309,572014333589585967),(1310,1148541614467702944),(1311,29017540449518823783596048),(1312,1040453574143418569),(1315,118211795386501),(1316,468430992672219143),(1317,22542136057861),(1318,67706967008232606685118516),(1319,105007051849766),(1320,463909248217456662),(1321,12684599381),(1322,787368252881775604444546121774),(1324,123709756711113),(1326,69825297129531),(1327,130857387614409),(1328,103908211408928),(1329,959370085729984564),(1330,3837283095438648746009),(1331,572024229395554336),(1332,572025876515348512),(1333,40134926139417),(1334,247720521641435143),(1335,414377900197355526),(1336,1040449725718405270),(1337,35737685041184),(1338,122604070346814),(1340,8191322758106854899847),(1341,118207567093831),(1342,118203875909655),(1344,9298167939327208341652),(1345,123705863905296),(1346,50583239761993),(1347,2662693),(1348,1040455773166289031),(1351,968389382095954055),(1352,3394583760066339667993),(1354,968384431541919796),(1355,67103315764164038528655398),(1356,67103315660577396190797865),(1357,1148541614467260563),(1358,7674750867050194944134),(1359,1824027674583752780),(1360,1783495277937418316),(1361,103366643712052),(1362,1842040971433844782),(1364,137999716352052),(1365,999917328870326343),(1366,999917328869679127),(1369,360328107062009881),(1370,1040453574143320214),(1371,1013429776416292997),(1372,68725986951193),(1373,1148555359369806030),(1374,1148557008637247694),(1377,68725986893849),(1378,1819524072808611872),(1379,463906499438460975),(1380,3837386676580475330592),(1381,2089231806845254059076751080964100),(1382,468430992672694351),(1383,68010120926460533521105029),(1385,140202431144134),(1386,5172564151737207253092909745405990),(1387,563017030878896181),(1388,1076486768202145926),(1389,123709890928846),(1391,436900845800595473),(1392,562993938785738793),(1393,314474552932176656450661597230),(1394,53332622876737),(1395,572010483352567863),(1396,81923415318662),(1397,3837283095438514397189),(1398,8523364150336397279385),(1399,139103321989174),(1400,40135865606151),(1403,4612176960270029504558),(1404,69521536631063728872407177),(1406,824256598612541575),(1407,999917328870596761),(1408,88859811125186252303917062),(1410,968382783818088601),(1411,103364361871412),(1412,69521167673658758919274630),(1413,83569393803297),(1414,69825901346878),(1418,53331213230105),(1419,15839584420),(1421,116009483796532),(1422,118211795796118),(1424,869299194304921649),(1425,69825297277007),(1426,1842020078028251140),(1430,1148539963052540076),(1432,468414497984552977),(1433,436884902009765913),(1434,314474553411760466723284140076),(1435,6376087637),(1436,137454457340082),(1437,120960574963845),(1438,38386863166019934989246508),(1439,999917328870350995),(1441,6509764630),(1442,53330676228118),(1443,257522358731418487443280674820),(1445,1148544913673674942),(1447,1040449725516685447),(1450,35737148137504),(1451,2140029502325107499012),(1452,127007888842916),(1453,129756667912356),(1454,140203169374423),(1455,118211594543254),(1456,139102986543292),(1458,117112082899092),(1459,1148544913002610895),(1460,14362312789),(1461,572025878461554743),(1462,59380607868976),(1463,572024229798092855),(1464,4685936895723972141081),(1465,122060220809351),(1467,40133852315665),(1468,4686035998007800373303),(1469,4362526773),(1470,1139528917520589001),(1472,4685941425712012869679),(1473,138003609215111),(1474,9408852905719288570009),(1475,35738289143833),(1478,69827377815614),(1479,122602056753184),(1481,549493036447866899),(1482,15503753380),(1483,571992890830938160),(1484,69827377856565),(1485,1736791),(1488,1753300),(1490,1013431975909269657),(1491,68727664549933),(1492,571992890495352854),(1493,571992890495377430),(1494,495453138514878481),(1495,122060489285767),(1496,495453138984640553),(1497,53330676531260),(1499,69521425950599287018160262),(1501,120960709206217),(1502,122060489285782),(1503,14228103221),(1506,752158319288533062),(1507,1148524020133838998),(1508,97926828689898649003040838),(1509,1013428127484444822),(1510,59927410679853),(1511,69827377405997),(1512,108312164221061),(1513,968374535467376775),(1514,138544975421525),(1516,46732801024005),(1517,8522967780235223162905),(1519,139654017433777),(1520,117108257234996),(1521,38386715538020300621275180),(1522,68726725025845),(1523,314474552378625695109095997484),(1524,4612235514761699729478),(1525,110016271317448633482649637),(1526,123709689569481),(1530,572016533283807279),(1531,127008023060646),(1532,999917328065290393),(1533,109957673107488),(1534,38386973868998526354497568),(1535,1319596477093814276),(1536,1139534415213011094),(1538,9408852905718818726041),(1539,436884902143926297),(1540,255045270096165674416850747398),(1541,22542136057873),(1542,38387933104204405648506956),(1543,954851092201529397),(1544,1139528367697559616),(1546,1480776851709827138538265917972498),(1547,9335178458384990478353),(1549,11073413173),(1550,1130525566690705558),(1551,122604070322279),(1552,9408979015305484943553),(1554,628943363761245478770639691782),(1555,4899151889),(1557,51130982113313),(1558,990909030104375444),(1559,1148536116305559750),(1560,53332018831392),(1563,267426484357400283168182239276),(1564,1148557009173881015),(1565,138003005079700),(1566,1139534415213011092),(1567,140202632265851),(1568,68723839180832),(1570,116558232870965),(1571,40134926082070),(1572,4686036005155766984759),(1573,47833453633555),(1575,572024229865324591),(1576,468430989786751023),(1577,38387232123417757311434784),(1578,47832447000584),(1579,6644531285),(1581,572013780746477605),(1583,100615582687284),(1584,4649011904371877331020),(1585,47832447107091),(1586,46733271146501),(1587,139103322218702),(1588,100616455241780),(1589,1013416029299310728),(1590,9664471073),(1591,139652338819167),(1592,1819489987813892140),(1593,37782953636014084571242502),(1594,9408852905719624155286),(1596,37480759160173565156376652),(1597,84023517582450822507331602),(1598,999917329071923353),(1600,4612235514761699729416),(1602,57179973722149),(1603,38386900045993434027507756),(1604,4027015221),(1605,123709689569425),(1608,224306882396192),(1609,684630166488514613),(1610,1144037465621504206),(1611,7896165820435117293640),(1612,7896107236805650858016),(1614,17531416839961858464342022),(1615,37782363340203724858834988),(1616,495453140125556784),(1617,3837359664329499680836),(1618,68725987065921),(1619,1144041313375207625),(1620,4058752127205888040982),(1621,140204712665279),(1622,572013781216305199),(1623,122060220588179),(1624,30239321432071),(1625,38388006891177951707627582),(1626,4686036001855554265096),(1627,1787959290313637892),(1628,572024230133956687),(1629,53332488167441),(1630,4899282961),(1631,4827785482275393497908434744713224),(1632,8389304373),(1633,38385424153325907137044505),(1634,572025879535648872),(1635,463901001410486280),(1636,27203967239142594794635270),(1638,3837138962656105013255),(1639,360318210316558377),(1640,1062973770028130356),(1641,391847256133115929),(1643,963883583378350217),(1645,1148557008704118973),(1647,968374537145335961),(1648,87971199082632),(1649,463904850171043881),(1650,53332018855968),(1653,69825901322327),(1658,959354691828908165),(1659,10773191302162571132932),(1661,3763527634444456624153),(1664,51682885427219),(1665,968391028141875336),(1666,968374535937269896),(1668,69827176153135),(1669,391851654649405465),(1670,1139534415213011140),(1671,1139534415213011077),(1673,252558206272996199300352745478),(1677,436884902143983641),(1680,68726725238869),(1681,968378385771577497),(1683,1035941177416278183),(1684,4095641104608263618604),(1685,69827377856572),(1686,572025879065534519),(1687,162179173105668),(1690,17531453733450004876681220),(1691,30238717452307),(1692,68723436593188),(1695,69826370871355),(1696,3837283095438514528281),(1697,3837206520499544596488),(1699,35738289143849),(1700,105007723020329),(1701,68726725271643),(1703,571987392802971689),(1705,68723839320109),(1707,60480119504941),(1710,222105711386670),(1713,105007723020320),(1714,563017031013433421),(1718,35737685041193),(1721,554003234286264358),(1724,468430992672546863),(1726,50583239729157),(1728,468418345805676589),(1729,53332018733109),(1730,10773146266165894774788),(1731,47831507476487),(1733,57180980633648),(1736,3837314620635906121735),(1738,572025877991931983),(1739,40136536825881),(1740,68725584339004),(1742,69827377356839),(1743,727940178934492589958258294790),(1747,237713202851774116047855476780),(1752,68726724984891),(1756,127005875380399),(1757,572024230267854903),(1761,139101174472756),(1762,53329065615377),(1765,51130847756321),(1768,30240126869509),(1769,1148557008100139191),(1771,270245117787709446),(1775,3557138473),(1776,5608458770086533267480),(1777,37480722203630075017469996),(1783,1148557007831810236),(1784,869295345343234214),(1785,140204712763580),(1787,5839167529),(1789,5704925261),(1793,1148557008636985518),(1794,19647295310230786880356356),(1796,572016533216559145),(1797,37480722235160220412772396),(1798,684626314707345432),(1805,436889300727308295),(1807,495449290224181289),(1809,1819489987746766880),(1810,140203236188335),(1815,46733808082977),(1817,40134322102289),(1819,38387490274247046858850308),(1820,495453137709432877),(1822,29140413915141),(1823,824246703007793284),(1824,864791188107345973),(1826,553978492522766369),(1827,124807321936022),(1831,222105442885678),(1832,1884265),(1833,69822218338743175975985174),(1834,1148557007093506231),(1835,1148557008704340161),(1843,5963285945831363350983996258435077),(1849,436884902144081945),(1850,1040455768535539844),(1852,69825095983126),(1857,53331481927712),(1858,571992889958408224),(1859,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ce376806b0dc9 0x88e23381b313fd 0xa7417685b712d9 0x67472980e5053e) (w 0x38fc026800e868f 0x1ecc067c44f019e 0xc1417884428747 0xe8c37b82c90152)) (q (w 0x18f438186fb0dfe 0x119c2f8834718de 0xdac24443a387ea 0x156c1c180550372) (w 0xc1441e82f10472 0x16fc16480a915ae 0x154431e87030dee 0x118440786fe8153))) (q (q (w 0x16fc48888210932 0x1c0c37d82d50e06 0xa141d180a90c7a 0x18f421486f48153) (w 0x1be440580ed0152 0x3944d840a98e02 0xda4498853908ea 0x14ac31e87030df2)) (q (w 0x3b605485470ade 0x18f43818c490de9 0x3b405485470ade 0x3b60b981be8153) (w 0x3d21b5c04d012d 0x3d62228b1d16be 0x1b7a1c1c0810251 0x26ac11943a38032)))) (q (q (q (w 0x297c28e858907f6 0xdc08b423386fe 0xc3419e40378066 0xa6c18981a6867b) (w 0x3c3e3826712fa 0x49c03e808700e2 0x2b4c0ba43138206 0x1cc007417585ae)) (q (w 0x40c07a43b380fe 0x247c0d3829881eb 0x97c1938afd1236 0x1832193cbe1000e) (w 0x287c2b685a9149e 0x26021fac18712c2 0x9443d543fb86be 0xc94176829b0887))) (q (q (w 0x4742dc801e889f 0x2c1c141827b01a6 0x3fc0cd8bc6803f 0x11865848b1c81ff) (w 0x11d628e817311e1 0x16c41bc84771575 0x1fec12281c688ef 0x2f1c3348195004a)) (q (w 0xc4e081831301fe 0x1d9c16a87830e66 0x1f1c1194495800e 0x133c0be8a968983) (w 0x6c62b786930362 0x25e2228bd3012d 0xdaa279cc9508bd 0x29ec485436b888a))))) (q (q (q (q (w 0x33d471f44f5961a 0x145e20b85108a17 0xa0a1ffc3ff1a4d 0x123228cc0d302de) (w 0x118228fc445151e 0xec46a4461888a 0x14c60ce833e8a5f 0x25f414d8217034d)) (q (w 0x205a10bc267020a 0x4960928129009a 0x6a60e381a90219 0xa7c14e81230389) (w 0xa7c0ca81d68247 0x99635d831104ca 0x18ba14ec3c318c1 0x24400443c38b2a))) (q (q (w 0x24613386688013 0x11c22a0c0170411 0xeda239c47307d2 0x2bdc2ad8d390c42) (w 0x424b8d908a8b 0x125e2ad85450d16 0x2502048c0fb0121 0x48c0864545833a)) (q (w 0xa6438d81be8247 0xbde17b89a68b6b 0xb62002c0050d55 0x4c616f8131032a) (w 0xf40eb8169038d 0xffc65742d9832e 0x1ec19f800f1296 0x256c610433f809a)))) (q (q (q (w 0x12643278a6e87ff 0x61c45b45bb9376 0x11343e18a9c8b87 0x17ae00c87348bc7) (w 0x311c301c5a71491 0xb444fe845514de 0x64396461184f2 0x6439746218476)) (q (w 0x26ea317c73d0476 0x18d6275895b18ce 0x101c2e6864b0bc5 0x22a4275863718ce) (w 0x153430844078186 0x11543018a6e8bc7 0x13ac4f68bb68c07 0x2d745c283be8c23))) (q (q (w 0x192e0ac89348c93 0x160c0eb816d1185 0x27a430585d3077e 0xbfa332c51d0c12) (w 0xe741df84310012 0x13ac1cc8567170a 0xbfe1cc86488013 0x1f9c18780990c09)) (q (w 0x64430889ed0802 0x184204cc4eb088a 0x11140c8860b0802 0xd6c1df430f89d6) (w 0x55c04888e108d6 0xefa1adc5e7061a 0x10b2218cb4b09ce 0x99c4a7810b04da)))))) (q (q (q (q (q (w 0x6740c6829f0b66 0x10b6186843106b6 0x2e141cc848f077d 0x10c647f876a8733) (w 0x15b4072879718e9 0x19bc2e1829306c6 0x6fa235c4eb030e 0x55c06742d985b2)) (q (w 0x159e098842a819f 0x268a2e1c8bf1299 0x253c305837f0b66 0x16ce275830d01d2) (w 0x1cac39686a304b9 0x5b429145e78e66 0x1ec00746498aca 0x7c40e34669809a))) (q (q (w 0x5a42aa41f183da 0x31a4069832082d3 0x388a069c0cd062e 0x45436d43178c3a) (w 0x2cdc13e43219616 0x19a13ec415110e 0xdbc313827d182e 0x1b6c08d8bd9005e)) (q (w 0x2c2c2e585d50642 0x19e37b83eb0df6 0x41e0cd810718d1 0x12ba13ec2e502d1) (w 0x380c17686f7028e 0x1bd4081826503a2 0x1422172c95d0dfe 0xc8637c841b17aa)))) (q (q (q (w 0x1bec1b7c70b0e05 0xb9637f82e50dee 0x10aa249c4930e79 0xb942f384af9316) (w 0x34e08180d28bcf 0x1cc2313c2e50dea 0x3262336c72f00ca 0x1bfc37d80650952)) (q (w 0x189c249866d00ea 0xfac17285e70e06 0x1bec585832085cb 0xb9437f80670dee) (w 0x2cb415b816880cf 0x12a428284cf02f6 0x1bec03a825f0e06 0x10aa0b4c6f7095e))) (q (q (w 0x5a43aa876714a6 0x19e37a8067095e 0x3de1298ac701ed 0x6f20b4c1dd1b01) (w 0xbbc53042e58b2a 0x16642ac85110bde 0x126427183ef12ca 0x221c34a8509090e)) (q (w 0x51c20d8065082a 0xfac1f7c5f10643 0x2aa430245e78e06 0x179c254825c8c0b) (w 0x1bdc03386fb0df2 0x283c18b40678dfe 0x18541c4863e84bb 0x355c1e58510862f))))) (q (q (q (q (w 0xbcc306856d0b32 0xe2626782ed05de 0x16c45c18ad908f5 0x5ea23dc6090c16) (w 0x22f22f3c505059e 0x1d436f461594e6 0x224422c4627829a 0x19b62548619097a)) (q (w 0x4ec19281031c81 0x18dc51e82ed080a 0x18b2339c9510806 0x4a414d862d8276) (w 0x1cdc57f81030b72 0x19cc54d866909d6 0x19c3be86fd0ce7 0x6042e6469396f6))) (q (q (w 0x1d1427589511376 0x6060338693118e 0x602349c77d0df9 0xbb43b941819982) (w 0x1a5e39b86df0806 0xbb410f85651195 0x172c4a88403049a 0x15961da86ec849b)) (q (w 0x19c0c08697049a 0xed4373424d96f6 0x9360c0877d049a 0x59431f85490cb5) (w 0x8b42bc859c8d2f 0x18fc32d861b081e 0x2f9413a81e502ca 0xb246cc86bf08d2)))) (q (q (q (w 0xfac12682c918ca 0x178c24c89ba849b 0x1d0c275895107c2 0x16a448886968af3) (w 0x366413882750b4a 0x315a2f1c6bf18ca 0x1a5e2a4838d0bae 0x21dc1c988650a69)) (q (w 0x34a461b859903fa 0x27f425085d7193e 0xb042f182d30d2e 0x1b842bc87450d7e) (w 0x60412688c70e86 0x19ca0c0c3eb00ce 0x1df43a5873b16f6 0x7f43b986e283fb))) (q (q (w 0x1d4420182ed0e76 0x604660877d0e96 0x474231418180ce 0x28f420084050b2a) (w 0x13ac38189510c6e 0x15b42dd86de823b 0x254431b84af07c2 0x2e1a0fec4eb0dda)) (q (w 0x7f4381840305da 0x2a442cc424d87d6 0x17a424c8559027e 0x18dc3d683e10ada) (w 0x1cda1c9c5cb12a2 0x10ba1c9c3930856 0x18dc3d6856d0c9e 0xadc0fe83930e06))))))) (q (q (q (q (q (q (w 0x1c041f5811d049a 0x604033877d0dfa 0x476167870880cf 0x1a5c537406780ce) (w 0x1bda0c0c4b715e2 0xa6a033c6f900ce 0x19c37d41fd9ac6 0x9360be89a080cf)) (q (w 0xc342c5821b1a45 0x1c0c37a8e551872 0x244c604439380ce 0x169c21f843d08b2) (w 0x94c37f88690956 0xe4c37c800707d6 0x19c037870100ce 0x374c0a08b8e80df))) (q (q (w 0x1bfc1c9c6db0e06 0x101603780670dea 0x101436d88c50dfd 0x90c38c440580de) (w 0x1b6c37f86f90952 0x1be202806f0e02 0x1bb20c0c1810e11 0x37c39b42438746)) (q (w 0xe8e201870281bf 0x101666085f10606 0x180a06fc56701bd 0x12dc09e81130d2e) (w 0x1b7c364805f0e12 0x192c06f85670e6a 0x37e17f83eb080a 0x1162089c3170f05)))) (q (q (q (w 0x8ec38143179856 0x17741848c3e880b 0x165415882b705be 0x37c20288ff096e) (w 0x1be4033806f09d6 0x27444f740678df6 0x175c2bf406f8a82 0x1d3206fc49d095a)) (q (w 0x19c5d042b18a9a 0x10e42678afe80cf 0x1d04202c86910ae 0xb1c22744638276) (w 0x4ec0818463095f 0x1bd403380871a0a 0x15e631d800e88c7 0x150446f8913107d))) (q (q (w 0x11642d382d1057e 0x12ac43487830ce2 0x118c5bd82530e86 0x2162168ce510dfe) (w 0xc74564859d07c6 0x18a471143e3839e 0x126c69483e3029e 0x10fc338827108ae)) (q (w 0x2f640178a0704ae 0x45408d8a731862 0x8ac38086db08d2 0x1bdc23383910be2) (w 0x53e37f82d100ce 0x53a1f1c14d03ed 0x94c67b414f9ca2 0x276408a85150c7e))))) (q (q (q (q (w 0x1bfc37b86db029a 0x30a0a7c2d1029e 0x592061c951052e 0x12cc0f28349150e) (w 0x2f946328275100a 0x1c0c0f2c2c910e2 0x19c0a780c30722 0x1bec34986fb0dee)) (q (w 0x9c42c381ce8187 0x83c422414f8582 0x16540e3801f021a 0x211200fca95010e) (w 0x253414c89eb032a 0x97c13e86bb0622 0x1c0c06186f5041f 0x1c0a13ec6f7023a))) (q (q (w 0x7e0618067003e 0x9f400f88c50db5 0x4ec2f3401f8dfe 0x1f8214bc4a9152a) (w 0x310428483e5166e 0x28cc34a8c310a0a 0x1bfc14b822b0952 0x9f40618067003e)) (q (w 0x273200fc8f30dee 0x9f60338407041e 0x34845b684350b3d 0x14a41a08458852f) (w 0x47438142998ab2 0x7e061801f04fa 0x28d444083d31a51 0x11642d1843d128e)))) (q (q (q (w 0x1bda061c93b096e 0x7e72888f3003e 0x1bea168c54713fd 0x86c0e2401f803e) (w 0x32ac70186070482 0x2cfc1f943d38b96 0xebc1d6835708ee 0x1424282840b099e)) (q (w 0x19c04383d30cf6 0x21c24a43ad803e 0x92c574809e875f 0x31b4607812b19c2) (w 0xf4c1d783ad0276 0x1bf4033801f010e 0x23e43b5409f935e 0x27c3b2808707a6))) (q (q (w 0x1bf204fc01f00ce 0x7c04f877d05fe 0x26a45ae8dee813f 0x5944898a36875b) (w 0x115433885410b4e 0x7841d6867b08b2 0x94c3c18209056e 0xebe00f85470dea)) (q (w 0xebc37588c50e69 0xeb43b343af813e 0x1ccc3c18cc1056e 0x23cc1d7c01f075e) (w 0x1a3c46c875e880f 0xebc203854705a2 0x1d944d7875c85a3 0x1482168c3af05a2)))))) (q (q (q (q (q (w 0x13341ed85af07aa 0x2d745f6850d12aa 0x1bf44e684eb075f 0x19c04f82d10efa) (w 0xb460438312813f 0xcb41e9808502b5 0x12f4381415b85a2 0x11641a085290ab2)) (q (w 0xb4633d861902ba 0x56c1688cc10ecd 0x56e033801f013e 0x56c07483790b65) (w 0x1a4c04f801f00ce 0x3a66e183ac813f 0x2161258085038d 0x1b220adce0d1bc1))) (q (q (w 0x19ec0ad8cbb118a 0x12dc14c88b882b7 0x3a4042815b0ece 0x27c00380670b2a) (w 0x7c04f8567003e 0x13ac13e83ae803f 0x1a4c04f8067003e 0xb4c5ab401f8df6)) (q (w 0x19e3c182090582 0x1bda042c141124d 0x2da204fc6f516f6 0x14c4091415b8e16) (w 0x147422d819d0206 0x27c00f86db04fb 0x7c0ce884a85a3 0x188c2dc84788627)))) (q (q (q (w 0x389428e86490622 0x1bda196c19d1282 0xb4604f82d10626 0x1dec4c380490245) (w 0x1260ce851d1282 0xb4600f809f05a2 0x2b2189c84d185d 0x67c1bf831906ae)) (q (w 0xc4c376431997ee 0x241a189c6e90e16 0x112c428800f02e6 0x213432483bf03ae) (w 0x2fdc0cc819f0a3a 0x534009811a86af 0x1cdc3b381350062 0xc64189835703ca))) (q (q (w 0xe44295851d06f6 0x21c0ba413586fe 0x6745fb417586fe 0xd5c3a24135826a) (w 0x1d0428e866d06f6 0x4d600f82d1026a 0x56e09a815b0dfd 0x1d120f2c3111289)) (q (w 0x56c3a08c110cda 0x150c0074135826a 0x2e44cc8ab7089a 0x1a4c0adc94906fe) (w 0x4d61688135003e 0xb46037841b168d 0x395c6f984ef0991 0x1c0c188ccdb0846))))) (q (q (q (q (w 0x2da4660801f026a 0x5d400443139982 0xf7c181866486f3 0x1a4c27585f10a3a) (w 0xeb600f81350626 0x44c00b831713b1 0x44e37682090ea2 0x56c1d6823b1982)) (q (w 0x4d4189869306f2 0x15443714135803e 0x14741bd83568627 0xf5c4868282862f) (w 0x16542918525004e 0x68437a43578a3a 0xeb609a801f06f3 0xebe28e85951129))) (q (q (w 0x9c4278a190fb9 0x1c0c28e859507be 0xa1409a801f02ea 0x2c0844175875a) (w 0xd842778baf177a 0x14941ef884f077e 0x5d4142851d0b2a 0x1c0c00f8135075a)) (q (w 0x2e381801f062e 0x27a20bac4a9075d 0x7440e984ef062a 0xf7c1eb856b077e) (w 0x14742ca85230356 0x17541428135003e 0x5d45b483ad0016 0x2e37f8135003e)))) (q (q (q (w 0x6320bac95d0e05 0xb84141418d84be 0x148c292802707ae 0x2c170c51d0b2a) (w 0x30ba18ac01f026a 0x148c292837b07ae 0xc541bf851d0b2a 0x87218bc01f026a)) (q (w 0x87638182a3118a 0x21540f882630765 0x148c29283d70ad6 0x17540f8c51d0b2a) (w 0x2c0c68315043a 0x63618b801f026a 0x6342f081f105c1 0xc5c0058135003e))) (q (q (w 0x18d40ad83568017 0x1a4c00f81350016 0xf5c486400b8df6 0x4d628b859a803f) (w 0x18220c6cd830dfd 0xbb40728363183a 0x7c66718a270cde 0xe4a10ec36d1c35)) (q (w 0x30e4701821b1a46 0x17c437b86f50606 0x21a20c6c5d5031a 0x238c2b685350b4e) (w 0x154c0c38ce305da 0x8dc37e818d0e02 0x3304381418d8016 0xd8c1fa418d831a)))))))) (q (q (q (q (q (q (q (w 0x8de23e84810b62 0x28a20c6c18d0dfd 0x20e42b689bb128e 0x2c2a7870309d6) (w 0x86c0d34315831a 0x69e17e860d0542 0x69c37b82ed0ad1 0x2bfc08185b10b72)) (q (w 0x63427586f5180a 0x63417f800b062a 0xbb410f83288437 0x2c11c87030806) (w 0xbf610d818d0dee 0xb2441e814f0ad1 0x153c17e86f70be2 0x32f4360414f8016))) (q (q (w 0xbf641d81170dc6 0xbfe0ac89f7159d 0x2fb44a38a290a19 0x15b411082ff05fa) (w 0x27430580e5129a 0x13ac4a7830d0ba6 0x53c0c68b5d0a9e 0x7c437a800b0436)) (q (w 0x2c2a7818d09d6 0x254204ec6930e02 0x6bc104414f947a 0x86e18886f6831b) (w 0x1c0a110c1691461 0x8ac44342fd8436 0x2746c182fc85ff 0x332217ec6ff0cda)))) (q (q (q (w 0x154c53282ab081e 0x311c07382dc8623 0x12440044315925a 0x18d404e400982ae) (w 0x276660870305fa 0x1bf217ec51d1099 0x2760058df7013a 0xa6a18bcdf70df9)) (q (w 0x97c03a81030fe6 0x17c419086f886f7 0x8e41bd86f50aa6 0xc8604e87030016) (w 0xcc148825b0c49 0x61c11b83f501ca 0xe4e2678ae48067 0x1fc466380130066))) (q (q (w 0x8e42e585530e02 0x1bd408783210722 0x154c60b823906f6 0x27438185cb0016) (w 0xdec37a40338dfe 0xc8604e800b0472 0xdee381855307dd 0xefc03c83930739)) (q (w 0x1be41bf82d715a6 0x172c60b86c306f6 0xc8400587030aa6 0xd1417340338066) (w 0x115422c86710b56 0x351c15d82cb026e 0xce01986fe80f3 0xa4c65482ed1369))))) (q (q (q (q (w 0xcc37b42e7830e 0x1442019c09d000e 0x17b41dc858b03f6 0x18342b6859b0ab2) (w 0xca415b82bb05da 0x51c4938a0316aa 0x172c00585530472 0x27cc29b8a068643)) (q (w 0x17b424c867108aa 0x18342b6859b0ab2 0xadc15d82ed00a2 0x280c5aa83290236) (w 0x1ba409f87d31496 0xcc23383210eca 0x172c00585530472 0x141424c8b608643))) (q (q (w 0x1bfc1bdca03056e 0xc8426785e50456 0xc86381800b0066 0xc8404e80e90ded) (w 0x2cdc27140e98e06 0x17b424c85050643 0x10442b6859b0ab2 0xadc17687db0c16)) (q (w 0x17c45018c310652 0x2c2a9823908ce 0x86c019822b0b96 0x8ac1bd40e981d2) (w 0x133c2f289910dee 0xcc04e800b01d2 0xc82019c7030dfe 0x1f8c282850907ca)))) (q (q (q (w 0x51c25484670be2 0x1c37b40e98066 0x3a6074809d0437 0x106420884370db5) (w 0x3a474384a90a12 0xd043c640338066 0xce01986fe81d3 0x31c414b85d70789)) (q (w 0x280c19482cd057a 0x292c53682390d2a 0x18d40a742978aa6 0xb9c1b180e2829f) (w 0x8dc07284eb14a2 0x47437b40e389d6 0x1c0a78703046f 0x100a0a7c09d0066))) (q (q (w 0x1bdc4fa891505da 0x53c09d81551506 0x2c019809d000e 0xb9e18483fc829f) (w 0x542061c0c30e85 0x18437b86db023a 0xde437a814f013a 0x53c36d4151813a)) (q (w 0x1d440318cc68643 0xbb423543798ed6 0x1b8408e87030806 0x20621bdc5530dd6) (w 0x11ac3a7874300f2 0x1e62a9840305da 0xde611c811d06f1 0x1d143a181810e75)))))) (q (q (q (q (q (w 0x154c1bd807906f2 0x61c29b893a80f3 0x8ec381870109d6 0x154c0a8814f00f2) (w 0xcc248800b0066 0x8dc6cb874480f3 0xcc03c86db0c6a 0x1cea0c0c00b029e)) (q (w 0x18d40c08751023a 0xc420c0c03300f2 0x10e421e80e51556 0x24ec65881170ce2) (w 0x13ac0318703096e 0xd0428e8cd0846f 0x12dc45c84590ab2 0x60417382370ea2))) (q (q (w 0x5440a784eb0db6 0xcc03c86350016 0x7458d4151813a 0xe9c01d800f0036) (w 0x2fb41df850f07aa 0x252416b8481089a 0x1e40a8837f0172 0x6e01984eb013a)) (q (w 0x1b6c09d8a6b0df1 0x76005814f0036 0x26b44cc85b1034d 0x97c3e980e509d6) (w 0xca417684030e6e 0x9dc39540798472 0xc8409d80790e8a 0x2c04e80330036)))) (q (q (q (w 0x1e408e80c280f3 0x2c019855309d6 0xdfc44e848080f3 0x6c09d84eb00f2) (w 0x1e60198321003a 0x27343a182970ed5 0x38c00d813b029e 0x154c0198321003a)) (q (w 0x56c03c82850016 0xc8200ec033003a 0x4ec00e81590426 0xc5c00580330036) (w 0x28b2005c6fb0016 0x51c501401b895a 0xae4502401d8592 0xa4412c83008067))) (q (q (w 0xa7423840798526 0x170428d8b6d0bbe 0xb345d3855d0b46 0x362c270409d8472) (w 0x30e02b8c548173 0xdd418f80631401 0x34046258d8b0172 0x8e40c3818505ba)) (q (w 0x31c434d868305de 0x187205cc0ef013a 0x2e463181b903d2 0x30c077809d18e2) (w 0x30c46e85530472 0x2760778553013a 0x1dda05cc34908ad 0x51c19440e38206))))) (q (q (q (q (w 0x53e1298424823b 0x5462ee81e70bb1 0x20a0adccb70cb1 0x20e222819116e6) (w 0xf5c3c182b712ad 0x216a0c0c4c708ba 0x11f4041818581ca 0x2c22281810bca)) (q (w 0x61423e41818b96 0x616005844508f6 0x6142678147110d 0x1bd437b86f90dfe) (w 0x100447b8604834f 0x17941df819116e6 0x1fac5f083d50d72 0x111424781a71302))) (q (q (w 0x69e005804b0016 0x1ccc39583e30dbd 0x2b1c30a8b4483cf 0x1f5a0f4c14d04a6) (w 0xadc2f78559071a 0x12642438389064a 0x172c2ea88870a12 0x27e458042138836)) (q (w 0x31c432c861d0c9a 0xbcc306856d1aae 0x197211bc2ed05de 0x24bc30e822d1176) (w 0x8dc5078e731a36 0x84c08c805300b2 0x172c00584450836 0x69c36d4213829a)))) (q (q (q (w 0x31c4002861c834f 0x15b4650826f063a 0x97434a82ed0c16 0x53444384cf04a6) (w 0x19e41b38bc8800b 0x355c1e58c7109c6 0xbb4305856d0b32 0x96626784870be2)) (q (w 0x346c30e822d0f39 0x164029814d141e 0xfa433c8bc884df 0x1fb45d384e318e2) (w 0x964304876b0b7a 0x1bd4109826f05da 0x221c24384cf0232 0x11442f889e70836))) (q (q (w 0xfac005844508ce 0x1bfc37c81a7029a 0x1cc1d341a78dee 0x21b426583f3001e) (w 0xd3422287a908ba 0x200437a4213877e 0x1bdc005893f04b3 0x288c49f8b5d0426)) (q (w 0x1b6a0d3c00b034e 0x9de005826f98fa 0x69a14bc2ff0dc5 0x18b4094429d84ee) (w 0x40c07a80d30a5e 0xa5c069c00b0c8e 0x1ba40d3829d099e 0x83a069c1a701a6))))))) (q (q (q (q (q (q (w 0x3d606981a707c6 0x119c38182c90559 0x2322107c6f9029a 0x97c0838b2d0fce) (w 0x69c07a800b041e 0x133c5fd40f581a6 0x1bfc06980f5029a 0x340c1f940d38dee)) (q (w 0x40c043817108fe 0x23e42b240f5888a 0x2d7410986f701ea 0x69c069893f1446) (w 0x5ea069c6ff0016 0x5ee1678ca50962 0x7a20d3c35f1875 0x5344ec87830572))) (q (q (w 0x349c023848283d3 0x205c523800e841f 0x27b436f8a9b0427 0xb243c18297888a) (w 0x100441c87030016 0x2c137800b0322 0xbb40d3860c853b 0x205c007872b0f3e)) (q (w 0xa7437086471536 0x100436e80e513da 0x2c0c884450c22 0x298c15b8526834f) (w 0x24a42ca835f001e 0x27b43f3845f0932 0x2a6c371429d888a 0xd7c14e800f0736)))) (q (q (q (w 0x27b43f389290682 0xfac380800b088a 0xfec007429d8e06 0x20e40d3829c8573) (w 0x18440c8840106c6 0x69e005844501a6 0xa760c8836b071d 0x1cda166cabd0dda)) (q (w 0x249216bc4450b9a 0xd8c40b88b5114a 0x1d44376819106d6 0x2c16689a90ece) (w 0x37a166c3eb034e 0x1b6a06fc7830582 0xa760d3800b053a 0x11141b588171501))) (q (q (w 0xa7436d83bd0016 0xa760d382cd0baa 0xa741cc81850dbd 0xa76005826f034e) (w 0x914120830908c9 0x349c01f82e4859b 0xec17242dd871e 0x83e16e8483041e)) (q (w 0x92c650808d01b5 0x10401d82e5044a 0x11141c38483008e 0xa8a01dc3eb0016) (w 0x1bda020c1a7053a 0x1b7402080e50fa6 0x1cca046c0d30016 0x88413840d391f2))))) (q (q (q (q (w 0x226406f887281b7 0x12fc1d0859f0222 0x1454241867506c6 0x2c222845101ca) (w 0xc0a06fc06f0836 0x2342f8847b030a 0x6166e987028223 0x1ae20d3c8f90dfd)) (q (w 0x83c362422581a2 0x2c22282cd05ba 0xb7c184860c841f 0x120c1418aa90802) (w 0x3c08480d902de 0x1114112820f0076 0x44404c8041021e 0x26437f800b011a))) (q (q (w 0x159c005808d0222 0xee37c808d0222 0x2c01d893f0e05 0x2c02586de8083) (w 0x3940208b4311fe 0x10601d800b121e 0x10439988ff0ecd 0xec0058813127e)) (q (w 0x2365a186ec8083 0x1bfc072893f11f2 0x243c020881318fa 0x2dcc246800b0076) (w 0xee00584450076 0x10603f8173038d 0xe745b388e91675 0x8dc12e407f888a)))) (q (q (q (w 0x1bc20d814d106a 0x172c29586f50dee 0xec0058a410df2 0xec005807f0db6) (w 0x11d41ce407f8dfe 0x5ea04cc00b0076 0x11a40e74111828e 0x5345998833045a)) (q (w 0x1cdc39588750592 0x1fc04c86db0be2 0x53441a800482df 0x2884168400580de) (w 0x1bda0b9ca0f10a6 0x223c39d417b800a 0x1b6c0b7817b0ea2 0x26401d800b1482))) (q (q (w 0x6fa03fc6ff00fe 0x75c0b6852303da 0x18040078b3904d2 0x120c29f838b0b06) (w 0x1e7c42980e502fa 0x14740058475088a 0x14741ef866505da 0xec520807f07da)) (q (w 0x306c292407f8016 0x5be2d785d11022 0x220c176817d0419 0xe1424180e50f3e) (w 0x5ee00584450b02 0x15b42ce81ff01b5 0x94c18d85f10c1a 0x5bc0b982ed0836)))))) (q (q (q (q (q (w 0xec295817b0016 0xec0058a410df2 0x26403f86f50db6 0x23fc3fb40998dfe) (w 0x2641f6807f07fe 0x1fe005803b1482 0x11d41df80bf001d 0x1fc4f68823051e)) (q (w 0x2c01d844508ce 0xa841c587f880ff 0x2660ce894d0906 0x36e005826f00fd) (w 0x5be01d832d00fd 0x1c0a0bdc807073d 0x11d404c416f82de 0x111443a82ed0133))) (q (q (w 0x1fc00580db0076 0x36e0b786ff0dee 0x111406d830d0131 0x266005807f0076) (w 0x26436e84751299 0x1fe005807f0076 0x3c04cc19f1511 0x20442e88b3904c6)) (q (w 0x165428e83df0a4a 0x111401d807f08ea 0x34dc2af403b8016 0x236046876680ff) (w 0x20c7208d490e55 0x2c38185cb0302 0x289c3b540838076 0x39404189a905ae)))) (q (q (q (w 0x6441c7803b08fa 0x20e005844516e6 0x3f400780d51501 0x11145b9848f08fa) (w 0x12c04185d50016 0x2ab41fa40838016 0x387c3a140db944e 0x18342b680db0e9e)) (q (w 0x2c22285cb03ce 0x5be041803b1306 0x1cdc3a880050e89 0x301c37541818dda) (w 0x5bc06d82ed0e86 0x11140c085cb03ce 0xec4c180830016 0x1d942e580da82df))) (q (q (w 0x2af206dc7670e66 0x2ab443e41819352 0x1cdc3b58751144e 0x36c0b781810dda) (w 0x260c041800b088a 0x7437040db8076 0x5be43c872a803b 0x7c43a780050e85)) (q (w 0xec4c1801d02de 0x1ccc0f88764800b 0xec4c18083000a 0xd8c0e5400581b6) (w 0x1b7c00ec87d00c6 0x1aca0b7c4450e5a 0x87420d8ccf0442 0x53c37586e319c6))))) (q (q (q (q (w 0x37c37c414f9306 0x37e01d8983144e 0x111406f801d0e9d 0x5bc0a7803b0016) (w 0xc6c01d800b0be2 0x20c06d80050dfe 0x34c0f88430800b 0x243c0728553011a)) (q (w 0x2c0418005127e 0x35452340058076 0x1b6c002800b073a 0xec0058445003a) (w 0x140058a410df2 0x8ac19440058dfe 0x2ec42b6860d05da 0x1b842e5841b0472))) (q (q (w 0x2c63e86ed0dc6 0x233440d401d8076 0x111400e86f90836 0xec2a9800b000a) (w 0x23200ec005030a 0x31f449f890f01ca 0x29aa041c00b000a 0x1ba46e987410456)) (q (w 0x20c00e874d0ece 0x2c0028c7d0076 0x84a002c6ff11f2 0x11143dd401d81fa) (w 0xd0445a40838016 0x2c0c8898106c6 0x1436d803b0aae 0x504535803a811b)))) (q (q (q (w 0x29aa046c6f9011a 0x2dcc24640d380ea 0x140058445011a 0x2dcc07e82b8800b) (w 0x236005844508fa 0x1fa002c0050dfd 0x205436f40d5906a 0x36e22289ed0e6e)) (q (w 0x36c3cf82ed0745 0x2c00286dd01ca 0x2d94060810881b7 0x12004c3bf0012) (w 0x1b82060c00b052e 0x22041c083111e 0x20c18784e71696 0x36c060879f05da))) (q (q (w 0x39422289ed1026 0x311c00580050dba 0x1436e80e50076 0x1adc1fa40098016) (w 0x208c14b808d0dd6 0xd8c49483410556 0x117c25d8b65077e 0x11140c889ed0fce)) (q (w 0xec00285570012 0x19bc37540838016 0xaac14b8083000e 0x12ec1df83411046) (w 0x1f9c22f8b651252 0x27b401d85570012 0x140c88363088a 0x154c01d40098016))))))))) (q (q (q (q (q (q (q (q (w 0x208c3c3874e8107 0x23fc3f3845f15b6 0xec004872d0ea2 0x39422289ed1026) (w 0x2ec0c883630dba 0x9dc041800b000a 0x1b74072803b188e 0x204c37c80050016)) (q (w 0x2a002c00b000a 0x2c22287031052 0x1427884ef077e 0x340c35e812a8013) (w 0x13ac08886fe8077 0x20e00486f7000a 0x4ec63680810075 0xdac40b8b648077))) (q (q (w 0x13bc1df800b088a 0x20c36d800509e2 0x2647c80088107 0x1b6c2228be116c9) (w 0x20c0a08886811b 0x13ac37f8005099e 0x240464083800a 0x13c427783bf0016)) (q (w 0x1bfc0418b15000a 0x1be2004c00509d6 0x20e004800b079e 0x1b1a004c0090df1) (w 0x2c0028009099e 0x13ac37f80830282 0x2a7c4434005800a 0x20e00287048013)))) (q (q (q (w 0x2363a38d830eb5 0x48205dc4ab0eb5 0xc1c13c40c18206 0x13ec53780010c32) (w 0x1054343864519ca 0x215c04184d309b2 0x1e0a06dc6f90df6 0x17fc07b820b1a26)) (q (w 0x82443182f5006a 0x37e52e82531752 0x27ba07bcb210b39 0x1ab45f180a10686) (w 0xbe417d8d570b3a 0xbb42fb80f68143 0x11642a0861281ef 0x94c5108c7b0c62))) (q (q (w 0x248464440fd8ce2 0x4460b681c68213 0x1ad417c856f02e5 0xcd40ca89ca8243) (w 0x1b64181824b1a46 0x5143b786ef0e8e 0x1ce46608141028e 0x17fa095c13b000a)) (q (w 0xd420a7c5f91c8a 0x11641a18c7904fa 0x134c26c86db1982 0x4ac27e84ff0dea) (w 0x1f2a0b7c6f901b6 0x1154070877f04ce 0x20406080af0042 0x106c28140218206))))) (q (q (q (q (w 0x82057c16f0956 0x1cec0a286cd0496 0x140c20580af0dc6 0x4ec0b786f50956) (w 0x50406d81470256 0x13f407e402181b6 0x53404682f501be 0x36c00284670636)) (q (w 0x92c19a40af8042 0x3f436c82b705da 0x2ec04681450f06 0x23609d800508ce) (w 0x30606d8c2b0041 0x134c26c84ff0141 0x30407e86f90bee 0x36c01080af011a))) (q (q (w 0x8404683e708ce 0x1bec06d814101b6 0x1bd413e87008043 0x1b6c01086f90a9a) (w 0x48c0ce83ea811b 0x45408d80e5009e 0x8404683ed0282 0x11644358208811b)) (q (w 0x2341f5851d0956 0x15a2010c6fb0042 0xfc2046cbb1140a 0x168c21e8a85057e) (w 0x377c434897504f2 0x84382841b0956 0x3812050c6f9000a 0x353c17a81ad1442)))) (q (q (q (w 0x9b45dd8460815f 0x362c2f940c19926 0x37e4a5823281b7 0x5541c140e186fe) (w 0x1d04254874481fb 0xd2a0aac73d0257 0x13a4415416f802e 0x2f7c076418189ca)) (q (w 0x25f429f8385001e 0x14740ce82af08b6 0x25f40ce8af881db 0x6461a28aea830b) (w 0x1bea0d6c36709bd 0x12dc37241bf896e 0x2eac075825c8397 0x4140c241e785ea))) (q (q (w 0x2f2a0c2c44500ee 0xfe457641f18f4e 0x69455a833b17a2 0x7fe3e3837f0206) (w 0xe2c09380250379 0x6e2012c6690272 0x60209cc1830402 0x31f4106c4e9133a)) (q (w 0x84e1638ae6841f 0x1bfa10ec0eb06e5 0x93434842219026 0x5ea112c3690ade) (w 0x23f442e825702de 0x5ee25c868b0cee 0x14fc0e8858506b1 0x8de28e819d011e)))))) (q (q (q (q (q (w 0x311c592816310b9 0x93625284b9076e 0x9044bc80410ff1 0x14744ee808f0616) (w 0xf340964041833a 0x2b2a12ec4db0ef2 0x3c446e42639726 0x3ee07d866881e3)) (q (w 0x71c29182450ad5 0x2824114865684d3 0x9be02586ea84db 0x23ea034c069102d) (w 0x63e087818f0932 0x1b6406806d077d 0x9de20d814d11d5 0x248a13ec3050d65))) (q (q (w 0xbec5ab428f858e 0x5ce0b9806f0242 0x5ca14bc1411005 0xe4413981e1093e) (w 0x5ce37f870504a6 0x1b6a004ce830011 0x1ab20b9c78302e6 0x106c090856f184e)) (q (w 0x486129854d1702 0x15341058c511941 0x7a409087048417 0x1ab411f81348243) (w 0x2e0430d8661184e 0x15bc35a82530a9a 0x77471c413591fe 0x7745bd813483bb)))) (q (q (q (w 0x4843b4856f0f06 0x3612090c1730a9a 0x355c32c864300de 0x15bc10586b50836) (w 0x153409086e90dde 0xdc07c406f82e6 0x201c26b81170742 0x106c138825711a6)) (q (w 0x48632c812d0c66 0x135c39b83470ed5 0x322409041738446 0x15d426c85f88243) (w 0x4844598c4e83d3 0x321413a420b8836 0x22105c41b0416 0x27ba14ec65d0282))) (q (q (w 0xe82150c059002e 0xa7215cc053006e 0x106c1058169057e 0x19f44b442cd8aee) (w 0x28240b283c90c7e 0x13642d282730542 0xa7451d8c4f09a6 0x1f5420d816902e6)) (q (w 0x313c0964173825e 0x4bc0b985bf13a6 0x106c1058169059a 0x3b411b416980de) (w 0x5a62a8816881db 0x136434183c712d1 0x9dc443833117fa 0x5ce0a6841b13ce))))) (q (q (q (q (w 0x46656f84cf0231 0x1c140b4855102e5 0x355c481812082d3 0x4862a6841b0ade) (w 0x355c090812f0539 0x153420d856f1206 0x1f541e58bfc8243 0x5342b789e7110e)) (q (w 0x1bc0b487050242 0x221a037c6db0dfe 0x48620d8557103e 0x1ba050c0a10df5) (w 0x38f4199406f962a 0x1e0c10480e701d6 0x281a075cddf04a6 0x28ec0c886b306fa))) (q (q (w 0x45c0758ddf0572 0x20120b4c55700c6 0x1bc37f41739c5e 0x4b41148d4280df) (w 0xb0428084a5166a 0x244416a88ff0e3e 0x155c03185bf1902 0x8a46a18d088323)) (q (w 0x1be03786da8417 0x1c0c0058005084d 0x1437e406f80de 0x1be47c806e846f) (w 0x1bfa13bc9ff0ed5 0x103c559406f80de 0x93438f429d86ca 0x1c7c252817a849b)))) (q (q (q (w 0xa8624e872882f7 0x561d080151081 0x2c72045c08b0e05 0xa40de42b9913a) (w 0x674125897d034a 0x1dac39b86d71046 0xe6c02783411a1a 0xae41b189390742)) (q (w 0xa622285510116 0x31e00c80c70d91 0x29c4be80930349 0xe2c0ce8159030a) (w 0x31c3b587370dae 0x3944498b5f077e 0x107c04582b9022a 0x11141c880290816))) (q (q (w 0x27640f387048053 0xe2c05840938dee 0x14c02c8701140e 0x1c0c687811b022a) (w 0xa601480930572 0x2cc202cc08b0ded 0x22e68680c70682 0x24e3b580ed0e6d)) (q (w 0x1bdc02c83910116 0xa4037821f0aa2 0x2764018402980de 0x24c577806e80b3) (w 0x7dc1c880590dee 0xc42a0817280b3 0x44c3ac40a78c5e 0x29e0378391014e))))))) (q (q (q (q (q (q (w 0x32441282db077d 0x126419740b18a3a 0xefc1f084e90a26 0x2c443780c90ac6) (w 0x18bc00c87350a3a 0x29c37b80930276 0x16409f806f0722 0x28ac29040298052)) (q (w 0x1bf202cc51d0812 0x3ac3a340298052 0x1bc1ae8c470476 0x29e423873e8127) (w 0x2c72049c0930051 0x45c15580e506c6 0x2c60318d0d0682 0x156415b83410511))) (q (q (w 0x10fc2cd8d4708ae 0x122450382070406 0x11a401a8315085e 0x57449686fb188e) (w 0x8e4445816302be 0x39c05740358aa2 0x2c437e40af9756 0x1bc0148093006a)) (q (w 0x5a41f48a0c8053 0x29ac0b983431566 0x24e13687e0806b 0x42404984a31415) (w 0xd0c01a840f141a 0x29ac2a88ddf02e6 0xa60148702806b 0x36a049c2d50559)))) (q (q (q (w 0xbac096896b1472 0xb042ad84a51966 0x31e2df8b990e3e 0x23fc2a885bf1222) (w 0x24c09f870509f2 0x56a014c02900de 0x303458640938582 0xf740bf840f082e)) (q (w 0x14e2064c5511206 0x1fc3568c9d072e 0x15bc15f8e4f03ee 0x14c2a882ad1c66) (w 0x32415681dd0236 0x14e2b7855109f2 0x77444c8c5b04e9 0x39e2b7855101b7))) (q (q (w 0x14e014805300dd 0x27242618d0f0181 0x1d62060c4450e06 0x2d5c13a40eb8c5e) (w 0x103c35641099912 0x42409b812f13fa 0x3040758173068a 0x14ac2a88c27027e)) (q (w 0x42627c80c90ade 0x36ec48585c50359 0x14d2089c56f05ea 0x1e4a0adc5330f02) (w 0x16a42d08271063e 0x422089c11302b6 0x44c0a740e781ce 0x34fc32e869b0aa2))))) (q (q (q (q (w 0x39c37e41098ade 0x14e029802900de 0x1ce2053c0a70ec1 0x1c1200cc23b0032) (w 0xe5c517405380a6 0xb2409a812d1206 0x1544160811b055a 0x39e2df8911171a)) (q (w 0x16fc4888135018d 0xbdc08441138aa2 0x44c07385bf1222 0x1bc02984f90e0a) (w 0x62429c40538052 0xd407540e786da 0xd605384f90182 0xd2060c56f01b5))) (q (q (w 0x105c5f540358a56 0xd411c8bb11366 0x187c35780f90f46 0x1acc097865d0cbe) (w 0x2dc403181170182 0x3242a8856f01ce 0xa4037870509f2 0x644382402980a6)) (q (w 0xa611b80530052 0xd63268e670c2d 0x1c12029c2230e05 0x932064c3910152) (w 0x28bc09640db853a 0x39e1608b8d179e 0x2a064c0c90051 0x42601480c9113e)))) (q (q (q (w 0x2eb449b82c50065 0xce2a88149047a 0x1b52089cc270d91 0x2c089842d184e) (w 0x2cc41a080588227 0xce202cc6cb083e 0x1142238623048e 0x38942c08cd7001a)) (q (w 0x11d420485450ef6 0x9c2006c19d0a3a 0x33ec089404582ee 0x4be67d86f48227) (w 0x44c0ac824b067a 0x1cac01986c88227 0x1b540198742826b 0x1662a880588293))) (q (q (w 0x52402c80330d85 0x17c40898cfb026a 0x4bc00687008067 0x119c03783910066) (w 0x36c01480c90016 0x5ea006c1090052 0x19447e85a90a92 0x42401483690aa2)) (q (w 0x28bc4e9400d801a 0xeec5e789590fc2 0xda42a682b30b9e 0x8ec37640298582) (w 0x3436d40338486 0x343c4a68c00801b 0x82c6438be680b3 0x16fc48880551902)))))) (q (q (q (q (q (w 0x52c20e811880ab 0x1d94010875e80df 0x36e04186fc8193 0x42639880050e71) (w 0x44e3b680050ebd 0x4663b780050ec1 0x16fc51c8d9d0371 0x4d60ef86fe825f)) (q (w 0x5263a380050e7d 0x1da202fc05f00dd 0x9aa037c75d000a 0x274c3bc869b0af6) (w 0x1120a5c12d0cba 0x8220a7c2d3179a 0x220acc78303c2 0x76c5cb415b828e))) (q (q (w 0x99c50b4169858a 0x297c3984105820a 0x1c020bbc72d0e6a 0x29520bbc1770812) (w 0x8fc20987e10b8a 0x198c28885990b36 0x1bd20bdc6550cd6 0x3e40b041858a8a)) (q (w 0x95415f827081f3 0x197454f8c908313 0x50404281890cbe 0x454017811a810b) (w 0x29e053875c8323 0x1da20d2c0eb0ea9 0x46405380050032 0xe00180f88033)))) (q (q (q (w 0x2cf207cc8130df1 0x115c22c84a709fa 0xc42a089d91426 0x6b611d85ea8233) (w 0x1bea0dcc3d914e1 0x61208cc1b90232 0x3437c811906fe 0xed439d41198e02)) (q (w 0x6163a8874d0c42 0x6e62a08e2f13b1 0x8840d287830062 0x115c25a8bfe8063) (w 0x1e8c05b867102ca 0x46c0178bd9140e 0xad4399402f822a 0xc452f85890a8a))) (q (q (w 0xed40c2837f000a 0x36c00687010232 0x1be2018c0530dfa 0x5640184053801a) (w 0x16dc6f886f68233 0x76437a819d055e 0x14c1da870106fe 0x1bf2018c1190062)) (q (w 0xc408cc2770366 0x6160ce81e48063 0x1d92018c0310e05 0x6bc0d6811b0282) (w 0x58c0578cc30e86 0x2be23381130412 0x8245fb817d1985 0x20c0298031015e))))) (q (q (q (q (w 0x195c705859c815f 0x249c50a82290aee 0x6b62a98141010a 0x1ccc15a82fd03c5) (w 0xdfc00280de8367 0x14c01881ad0366 0x14e04180af0e02 0x7cc66680571a5d)) (q (w 0x72411885530376 0xc40af87a302be 0x4643818053015e 0x63462a40318e06) (w 0x195a029c0ef1106 0x21448182011c16 0x5044938a150182 0x18f406d80310a8e))) (q (q (w 0x2be00586b0810b 0x88439d86210e99 0x190c0dc816481bf 0x8243c181890cb2) (w 0x6941298159040a 0x784017411981be 0x281c12b87a304e2 0x46c5ec8191022a)) (q (w 0x5c09b8618805f 0xf04356401798ca 0x57e2b780c102f6 0x16842e28acd1bc5) (w 0x8040bf89030cae 0x5cc09e80c102be 0x62408c8467005e 0xbe2a380df034a)))) (q (q (q (w 0x29c3be806b01d5 0xbe01780a78bc2 0x256442c86990a71 0x19c422b84a3096a) (w 0x15f429a40c1816e 0x183c30e85a70cba 0x64452585c70182 0x6246ef81150236)) (q (w 0xec42fd40c18a9e 0x3ae32e812d0cf2 0x3ac0c18d7302fd 0x3040b980170ade) (w 0x6246ef8b7108ce 0x153c05380df034a 0x640a44017805e 0x29c23380170033))) (q (q (w 0xc40068085076a 0x1da4409875a802f 0x1c0a017c0050ea6 0xfdc4304017802e) (w 0x274c3bc89fb05d6 0x21616083368063 0x29e3a580050ea5 0x3060c2816d16b1)) (q (w 0x1d6a06fc8f9002d 0x15645ad40eb8016 0x23fc063411982ba 0xf842c68176818f) (w 0x25ac04285f303f6 0x163c2ad84a513a6 0x23fc0638d2b1042 0x36c0a785f105aa)))))))) (q (q (q (q (q (q (w 0x31e00680df002e 0xa2c29c8a1106e5 0xaa400081610d06 0x19e129820500ce) (w 0x190431c800302c9 0x16a433f868504e6 0x284401b8d7906e6 0x53c03380e7010a)) (q (w 0x36c2a3856f171a 0xe063800d002e 0x1d3c39d80ed0e59 0xcac3f440378be2) (w 0x45c0728b5b0eae 0xbb432181650026 0x5742df8b350d16 0x16ac25c8d950ab2))) (q (q (w 0x23f442e88211a56 0x33ec12e846705aa 0xdc3be814f0582 0x304005401399f6) (w 0x1d943a687690e66 0x1d4c216872c806f 0x112033c74f0e76 0x19c16a885d0232)) (q (w 0x4c01b877d01d6 0x37c00b800d19f6 0x58413140138006 0x1034656889b05f2) (w 0x16fc1298cd301de 0x16a40b0852c806f 0x197c0738d7908da 0x1a2c1db82c10c86)))) (q (q (q (w 0x15bc4c689111aca 0x16fc2a38b8d19d6 0x11c201bc0370566 0x12e44e7847318c2) (w 0x1c7c12885ab094a 0x2d6c3a9872d11fa 0x2174022815d0ab2 0x23fc4d780eb05aa)) (q (w 0x340018013006e 0xe1da80df002e 0x1c12009c8130df9 0x4c37c40378016) (w 0x8e43cc4013801a 0x11a41828c9f0aa6 0x1161648871029e 0x8a46c540678df6))) (q (q (w 0x26340a58d65141a 0xb040a785bf0ade 0x38438040c18aa6 0x13e406086f50be2) (w 0x4c37d80670dfa 0x330a033c0170006 0x24e1048093035e 0x53c0338dd1052a)) (q (w 0x19e00b80030b7e 0x1a6c59b857509bd 0x4b432e877913a6 0x25ac6b28a0c8183) (w 0x30411485770f32 0xb040a785bf0aa6 0x37446a780928183 0x1140608093829e))))) (q (q (q (q (w 0x13e400980670e92 0x4e00b8003001a 0x95c05b80e70ff9 0x1a0430b811506e6) (w 0x35942698aa109fe 0x313c02b805112d6 0xc4096812f0aee 0x7a42a982c1029e)) (q (w 0xc09a86ff0b7e 0x24c0098017001a 0x9f2009c0170006 0x15c01a40318592) (w 0x2e343468b930c3a 0x21432e865f0cb2 0x361c01882c10aa6 0x28fa01ac5bf1222))) (q (q (w 0x313c26e805d1aca 0xd41e6820b0aee 0x361c160803104ba 0xc62df89110aa6) (w 0xd626e8b231b29 0x22ba018c0530061 0x1f7c1478093010a 0x5c00680130062)) (q (w 0x4e06d80038006 0xc621285a51221 0xb543be818f01d5 0x1be40018013002e) (w 0xe00b81a7001a 0x1b6a006c2450221 0x1c8c07940038006 0x329c0fc82328027)))) (q (q (q (w 0x289c53e8960802f 0x139410640458e1e 0x1ad2028c475073a 0x5f4612853f0ada) (w 0xbd40b488631442 0x1c742988d0480a7 0x2c14012829e80af 0x40c4be80fd19be)) (q (w 0x960018005033a 0xc012815700ad 0x15e2d1817e804b 0x1402980250de9) (w 0x26c37d40258a3a 0x1bf401286f680a7 0x940118702804b 0xc37e805100a6))) (q (q (w 0x1bfc37e80830e02 0x335c6dc81c4804b 0x10242a2808f0802 0x2a2028c51d033a) (w 0x14e00180250096 0x12637a804900a1 0xc01284670096 0x1ac381888f00a3)) (q (w 0x494001405d804a 0x2160cf89de80cf 0x1d12049c7c10005 0x21440b409b91fe) (w 0x13b416d8ba4810b 0x93c4b986d8816f 0x12ec1df80b70ea6 0x2041a0844908be)))))) (q (q (q (q (q (w 0x31ac421804f0cd2 0x26c03380851162 0x14c02e80510126 0xc37f806b0096) (w 0x1df437d851d004a 0x312012c701004a 0x2d3c0078817017e 0x147437e84450e0e)) (q (w 0x122027c00308ea 0xc025804f08ce 0x13e03584290093 0x84c012405181b6) (w 0x12602880490a56 0x1bda028c04b0005 0x13c37e40498092 0x117c24c8872809f))) (q (q (w 0xdac40b803b0df2 0x94027803b888a 0x12c00180490a56 0xc6401040498006) (w 0x12447f8174809f 0x14ac0128003009e 0xdbc3a340538092 0x176005875b0d62)) (q (w 0xd1c39588310e5d 0x9426b804900a6 0x94024805d0a56 0x1240ba86fd0a56) (w 0x194020824e80bb 0x2c3ad87630e72 0x2a402e80530092 0x12400580408103)))) (q (q (q (w 0x104484872e8083 0x12429580250102 0x13c37e805d00a6 0xc29580250092) (w 0x1bf40358428804b 0x142c07d80668083 0x9438040498006 0x73c1538270809f)) (q (w 0x4ec41983251592 0xb241b486f50092 0x1bdc02783eb0df2 0x1ac3818041004a) (w 0x1bd2024c0030096 0x2f144df40418082 0x24c426785a70ada 0x1be41b48789133e))) (q (q (w 0x14e027830d01ca 0x994723835f0055 0x205c334800f00a6 0xc07f8091061a) (w 0x542ad80a48057 0xa8420d846f116a 0xac3b6875306d2 0x33c37f8451004a)) (q (w 0xfac00180490082 0x12c0358703004a 0x1be200ac6fd0006 0x12c00a804f0052) (w 0x5603587030006 0x1bf2004c1450011 0x5637e8b9b002a 0x196448985410c2d))))) (q (w 0xafc33885a708b2 0x1e0c255886902b2 0x94c5c080510df6 0x82015c0250e02) (w 0x27c00a802b0076 0x2b8006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1245237),(2,2089175),(3,12953264180),(4,1824027674583572497),(5,2089172),(6,106114483028008),(9,83571205922840),(10,14361731112),(11,1144041314046369993),(12,567521729212760128),(13,68725986926624),(14,968391028141908102),(15,138554371514557),(16,7933054824773782511656),(17,1139534415212847257),(18,15502581800),(19,1017930077441392789),(20,4686036001306335322165),(21,55010810733888040927141928),(23,968343195560345672),(24,68723033874473),(25,1013416029232005144),(26,69827377684559),(27,1736830),(33,13825794191),(34,532352604346238409888808476713),(38,84121834545192),(40,14295834677),(42,21104029991803820942599542879136686121),(43,572025328840106031),(44,1139534415213011127),(47,64987510905224968611766289),(48,9408875411621320851508),(50,6980034645),(52,959350843269849225),(53,16980287575),(54,76472417322445533625852039),(55,123153758814294),(57,110510113611816),(58,100609676443681),(59,80274080735272),(60,38083524748825525051768854),(61,84121834528808),(63,14942191492716252307462),(65,1761406),(67,110511187370024),(68,7379346223155702169641),(69,5132006767729173024895985177247769),(70,20937876492328590543127312419338420265),(71,1144041314113142950),(75,7933059324530891366535),(76,1040455773166034984),(78,311998672373945497493923242009),(79,12886392885),(80,7933054824774252634165),(81,14295441480),(83,109959619199048),(86,8523364146484884848772),(87,139102583947390),(88,76472860093849487370690585),(89,468396903651024913),(90,79171347456032),(92,11953873010817193541636),(93,1144030862041161821),(94,76472749413385050012778568),(95,1040451924875976851),(97,391843406902665221),(100,569520125739493608946569486376),(101,572014334193418278),(102,864791744037937204),(104,117107988783156),(105,6751837129488111837209),(106,1823997984950714393),(107,532378599941109787018038116406),(108,117107988668468),(109,1032278),(110,68010268279717495707279393),(113,968378385771470900),(116,15503040581),(120,119989097609474187471429636),(122,7933059328928937877544),(123,477901680581208791602986352703),(124,123709488275528),(126,1013394038865403944),(130,968380035039068307),(131,968374534258720808),(132,100064014549046),(134,91270472073256),(137,126452293746774),(142,53330676531248),(143,7933005259341841858662),(144,64987510873686574933213209),(145,824250001341349928),(149,9298167925025503092800),(150,2361467000100808409132),(152,869298644212678696),(153,106115154231348),(156,4685941425711475925000),(164,105561572687936),(168,68727664771117),(170,9298167936027263213632),(173,1824027674583572545),(181,17281444704722641977908873823422398468),(183,1459212463857246245),(184,959377231817392261),(188,11074052148),(192,1013432526470570197),(202,100617059360808),(203,96218475716648),(204,127005338427432),(205,100616522227752),(208,15503646772),(209,900828788266180649),(212,8486322019207656554536),(213,124257967702056),(216,7932924192898811756647),(222,792724804889280552),(223,14228103261),(224,69521536631058227958800521),(225,4575283467173465800748),(227,96768030212136),(229,954846692275626008),(231,4648863265240792809516),(234,60755828229047164464267289),(238,60480119349293),(244,69827176439887),(247,8302034753246612103313),(248,1013428127350202518),(250,1017911383931650100),(254,6752310054179102490656),(255,76775312950215533928046745),(261,4686022491054524407816),(262,1013432526336352469),(263,8302016736099860668569),(264,90170222338100),(266,38388006891179600975142974),(267,8486470648441458442281),(268,139100100599860),(269,10268180532),(270,807162900397206027469699883031),(274,55313042283371141907800137),(277,123155503390753),(279,562985690569449504),(282,495453137977983021),(285,139103321989175),(288,106114751782952),(290,106114751766568),(293,106114751537192),(300,138550679445557),(302,314474552268048816757071593516),(303,12282388532),(304,12550823988),(308,76170665482883392586448936),(311,1035945025773289496),(316,50583239622709),(317,103366039732276),(319,97867541938228),(320,846774597487591476),(321,103365100077108),(323,4685936913317500477465),(331,572010483889397785),(332,90167269097557),(334,391856603189813273),(336,563003285842878537),(337,12952436760),(338,33539064520726),(344,1008916274741043296),(364,6862981519123384008744),(368,8523350635138930606120),(369,567522276753776686),(373,4686036005705858367546),(386,572025876515356719),(393,109961364185112),(401,68727664713793),(403,76170813097362880612171817),(415,69521167628613413709619240),(426,4685936913316292403225),(427,9298199461225191342120),(429,9408852904618971553945),(437,7933059324528877953064),(440,571992890830880815),(443,54168150451399864465723891528436350982),(458,106113677393944),(466,959381083329691700),(468,8523332621290379026567),(471,8522958762590473715752),(481,100615246479400),(482,1824008432324231172),(488,69825498570814),(501,15436677225),(509,968391028141760564),(514,7932924194546065776672),(528,6510313489),(531,16980295893),(533,103366374359080),(537,4612176961919296946222),(545,12013019189),(551,6752183906659956334624),(560,8486470664937689759878),(564,4362559541),(570,127007888285736),(582,968391031362994228),(585,963886881375584320),(587,1393944955301931053011244577345952338074214418),(591,1638505),(599,824241199543394336),(608,1144041313375166617),(610,4685968437415044980791),(616,4612122915422750375961),(633,76775054691293803459494036),(634,7932775561465181298750),(635,57179503927313),(645,959367336682528904),(652,846760851511083048),(653,486445939729899561),(655,968391031363395636),(669,35737685008401),(682,103366375276596),(688,563017580701925422),(692,562985691710398505),(700,968382781804560516),(714,11073388584),(730,6973693516461695598632),(737,7933059319032997666868),(740,69825498456119),(749,69827377766487),(761,3542202753600629358668),(762,3800421132488084480022),(766,1819489987612565536),(779,218254266122244),(781,213858904293420),(782,222652312633348),(787,5608247083309310836769),(789,468412297619251205),(801,3252517),(803,69521167687169556727668870),(805,1148541612990799924),(807,4058752127207096115207),(809,126454038601752),(810,216057927548972),(812,217707194990636),(813,213861052039244),(814,222105241501740),(819,3320765255824458571808),(820,84122438541352),(824,6174711827),(827,3252549),(828,3318085),(833,3318087),(835,222657145061452),(836,26643054691),(837,217709342736460),(838,27381252195),(846,12214345781),(848,1639378441399410732),(850,106115691372596),(854,272378243665860954894954201104),(858,69826370822199),(861,1148518522240204950),(863,68725181620297),(902,572025876515356727),(903,572013783833567273),(904,328789163828887559),(905,8302016734999543840820),(910,968374535937269895),(911,8389361717),(912,495452588557656105),(913,8322211925),(915,15033565217),(952,2576088872447580480642132840857604),(954,824246703007891601),(956,69827377741886),(958,712789),(962,53332488675407),(964,463922444504735766),(965,67625804152854),(967,138553633415364),(968,47832447057945),(969,69827176489022),(972,572025879132758064),(973,572017630178107414),(979,1013428127551529110),(981,4362510386),(983,1013430326977044532),(984,38388006864149756202401838),(987,1040449724912566405),(988,33249297426088228964261943),(990,60480052396080),(991,689133215487361088),(994,1148524020133584948),(995,1040449724912705683),(996,9371513496330056687701),(998,563001085946994734),(1000,1013428127148482695),(1008,3320765255823988736044),(1010,117110606028852),(1011,117107988676660),(1013,990910129816936500),(1021,869295345074798742),(1026,46733808074805),(1028,118207768879236),(1032,119861063303365),(1033,123709488275657),(1035,117108257235078),(1038,905329638242435217),(1040,69827377725500),(1043,571992890495336480),(1046,571992890495352870),(1051,572008834085085222),(1056,3320792278522472734724),(1057,138553633374404),(1058,139100905914420),(1066,106114818875444),(1071,572024230133956655),(1072,69827377856604),(1088,8389361709),(1090,68727664508973),(1091,53332622778400),(1092,328789163828887577),(1097,123709756727446),(1103,14295203927),(1105,959382182505422900),(1110,68725852823612),(1112,123709353992340),(1116,68726725247061),(1122,53332018651161),(1128,1040449725718257799),(1131,68725987065881),(1138,314474552046647362073114656814),(1140,139103053717710),(1142,1017930623573082164),(1148,8389402677),(1151,8389058613),(1153,572014334193565743),(1157,572014334193483838),(1158,138554371571901),(1159,122060220833942),(1164,76471974546469242857127960),(1173,8389320789),(1182,69827176489054),(1189,118210789040275),(1190,118209782145156),(1193,896316943107244164),(1199,968384433085481113),(1204,807168341448901064183173947460),(1205,69827377872990),(1208,87971199107205),(1211,1040449725516660871),(1213,103912372674645),(1214,118209782268051),(1215,1148524020133937318),(1216,968391031027605556),(1217,126457259827241),(1220,968380035038740532),(1222,69827377815646),(1223,124807187562548),(1231,463918595878494230),(1234,1139516820879081524),(1239,6912925781),(1244,98417969037364),(1251,900803498022150168),(1257,69827377872958),(1258,1135033556780195901),(1264,68723839148057),(1265,4462657519994195737160312458649670),(1266,53332152868889),(1269,103366039478324),(1271,468427692459982856),(1277,69825498669118),(1281,35738154770464),(1287,34088551653395),(1288,69827377619015),(1290,69825498669088),(1293,14227931223),(1298,69822679752751),(1306,8389361723),(1315,118211795386501),(1317,22542136057861),(1318,67706967008232606685118516),(1324,123709756711113),(1329,959370085729984564),(1331,572024229395554336),(1332,572025876515348512),(1333,40134926139417),(1338,122604070346814),(1340,8191322758106854899847),(1345,123705863905296),(1356,67103315660577396190797865),(1361,103366643712052),(1362,1842040971433844782),(1372,68725986951193),(1377,68725986893849),(1378,1819524072808611872),(1386,5172564151737207253092909745405990),(1392,562993938785738793),(1393,314474552932176656450661597230),(1403,4612176960270029504558),(1418,53331213230105),(1419,15839584420),(1421,116009483796532),(1434,314474553411760466723284140076),(1435,6376087637),(1447,1040449725516685447),(1452,127007888842916),(1453,129756667912356),(1455,118211594543254),(1460,14362312789),(1461,572025878461554743),(1463,572024229798092855),(1465,122060220809351),(1467,40133852315665),(1468,4686035998007800373303),(1470,1139528917520589001),(1475,35738289143833),(1478,69827377815614),(1481,549493036447866899),(1482,15503753380),(1483,571992890830938160),(1484,69827377856565),(1485,1736791),(1488,1753300),(1497,53330676531260),(1501,120960709206217),(1503,14228103221),(1517,8522967780235223162905),(1520,117108257234996),(1521,38386715538020300621275180),(1524,4612235514761699729478),(1530,572016533283807279),(1532,999917328065290393),(1541,22542136057873),(1544,1139528367697559616),(1546,1480776851709827138538265917972498),(1551,122604070322279),(1558,990909030104375444),(1566,1139534415213011092),(1570,116558232870965),(1572,4686036005155766984759),(1577,38387232123417757311434784),(1583,100615582687284),(1584,4649011904371877331020),(1587,139103322218702),(1590,9664471073),(1592,1819489987813892140),(1593,37782953636014084571242502),(1598,999917329071923353),(1600,4612235514761699729416),(1605,123709689569425),(1611,7896165820435117293640),(1617,3837359664329499680836),(1618,68725987065921),(1620,4058752127205888040982),(1624,30239321432071),(1625,38388006891177951707627582),(1626,4686036001855554265096),(1628,572024230133956687),(1630,4899282961),(1631,4827785482275393497908434744713224),(1632,8389304373),(1634,572025879535648872),(1638,3837138962656105013255),(1666,968374535937269896),(1668,69827176153135),(1669,391851654649405465),(1685,69827377856572),(1686,572025879065534519),(1690,17531453733450004876681220),(1695,69826370871355),(1696,3837283095438514528281),(1699,35738289143849),(1701,68726725271643),(1705,68723839320109),(1707,60480119504941),(1710,222105711386670),(1714,563017031013433421),(1718,35737685041193),(1726,50583239729157),(1729,53332018733109),(1731,47831507476487),(1743,727940178934492589958258294790),(1747,237713202851774116047855476780),(1752,68726724984891),(1757,572024230267854903),(1761,139101174472756),(1762,53329065615377),(1765,51130847756321),(1771,270245117787709446),(1787,5839167529),(1789,5704925261),(1796,572016533216559145),(1819,38387490274247046858850308),(1832,1884265),(1850,1040455768535539844),(1852,69825095983126),(1857,53331481927712),(1858,571992889958408224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xac01dc0251ca1 0x1bfa015c0150106 0x8e00187030046 0x27c01588ff002a) (w 0x6c43ab402b8dea 0xac07a8103004a 0x4ec2028003002a 0x5401580871a0a)) (q (w 0x12bc3df40418006 0x21c682813b0082 0x54001802b0206 0xcfc0cd81228083) (w 0x40c01280210c8e 0x12600a80030056 0x40c01281c10cd1 0x12e00a80030056))) (q (q (w 0x40c682813b089d 0x13e00a80030056 0x14e02080490dfd 0x12c3df82c7009d) (w 0xc015810300a6 0x1060208049002a 0x50c03780fd0db1 0xa6c17683251766)) (q (w 0x1040a482c70886 0xac081800508ce 0xee01d80150006 0x207463680b50df5) (w 0xac001810301ea 0x191a024c03b002a 0x124010804f86d6 0x3414043804a8093)))) (q (q (q (w 0xac00a800302ae 0x1243b4404b8076 0x94001804b0082 0xec0158015000a) (w 0x65400687fa8083 0xac08180870246 0x3601d80150006 0x13c06480210561)) (q (w 0x119c0128003001a 0x10401d802b002a 0xb1c6eb400d8096 0xb40a3800d1d0a) (w 0x144001810308c2 0x8640b84f2802b 0x31f4002801511a2 0xc081844516be))) (q (q (w 0x1bea00ac6f7013e 0x1bfc37b80151b06 0x341138370802b 0x5600a8082804b) (w 0x1bec0818893041d 0x5412c87031982 0x14ec006402b8006 0x7bc60f8700805b)) (q (w 0x7c41a78b9518ce 0x1f8201dc0030f4e 0xd0c25186a11972 0xec37c880504f2) (w 0x57402c86a90df6 0x1eac13a861b0b4a 0xb436184691ada 0x1a7408182c7004a))))) (q (q (q (q (w 0x54006802b0baa 0x1bdc23380db0006 0x3c3e38216802b 0x96006800300fa) (w 0xfc038803d0345 0x260a015c00d0006 0x43c222897704de 0xc080800d0a9e)) (q (w 0x4040158127188a 0x1edc380402b8006 0x1be400a800d0a9e 0xb600680150aae) (w 0x153c001807d023d 0x342ab86f9001a 0xb405686f88077 0x153c2ab803b0e02))) (q (q (w 0xc00a800d0056 0x15bc022800c802b 0x119c06d86f50e02 0xc00284c08057) (w 0x9406b402d8056 0xa14222809702e2 0x960018103002a 0xc08181b10e01)) (q (w 0x55c4af403b805a 0x1b6201ec0150006 0xec3b480bb0842 0x40c00a881d000a) (w 0xb401e80250006 0xc016803d03fe 0x960068553000a 0x13cc487402d8142)))) (q (q (q (w 0x11145a7881716be 0xf600e80028077 0xc01580050075 0xac2228b4f007a) (w 0x83201dc4f90006 0x243c37f803d9126 0x2d3c00e803b007f 0x76001802b088a)) (q (w 0x2efc00a8023005a 0x2d7c010401d803a 0x40c2228c7d012e 0x1400184f90142) (w 0x1bfc00e8025002a 0xefc04a80aa8043 0x25f41c282490086 0x322c4a58217020a))) (q (q (w 0x4a438e8089001e 0x840ab889312e2 0x40c00a8025001a 0x1be200ac003003a) (w 0x3400a8557004a 0x7644f86fc802b 0x5437e4021802a 0x8e0518002802b)) (q (w 0x9637a88ff0041 0x960128a1b0029 0x82015c1530ee9 0x10ca016c6ff11f2) (w 0x2084182879905e2 0x8e42b482d51732 0x1c7c010403b801a 0x1a2c38886168083)))))) (q (q (q (q (q (w 0x73c12b840f0406 0x58c23487ab011a 0x10425284b91b96 0x15a411c8a030076) (w 0xc40118025050a 0xc6006802105aa 0x55c01580690a15 0x125a015c7470db2)) (q (w 0x15434481cd1726 0xa42ad84a50d16 0x16fc5cc8821006a 0x8c0328025050a) (w 0x54006802105aa 0xd6c37b40218062 0x3427b80210056 0x9400180310046))) (q (q (w 0x5403286fb005a 0xc2ab80a28043 0x52001c021001a 0x15e2001c0031736) (w 0x2d7a006cb4f070a 0x1fac1fd88e91012 0x740018703088a 0x4545078c14802b)) (q (w 0x4fc1928827144a 0x1dc471b402185ea 0xa4c2ba82a50072 0x2e5c73c8d0b141e) (w 0x30c07782f50f36 0x1e3c1d240238472 0x96001851d06a6 0x243413487e51ce9)))) (q (q (q (w 0x2c5c23a81ab07ae 0xa600185950a3a 0xeaa015c5c30265 0xd4c246838100e6) (w 0x39427a402d8006 0xc62b782f50f36 0x27ec1158e830ccd 0x1b8417a86e907a2)) (q (w 0x1ac37380050dde 0x1f9c0c08b72806b 0xd401ccc3d0986 0xc03586e7088a) (w 0x197400486ac806b 0x15bc48186b51aae 0x26437540098836 0xa0c4c787e70012))) (q (q (w 0xc6c0198dc30dd2 0x1bbc2ca8313006a 0x1b9c01686e3000a 0xc00a870300d6) (w 0x41c3f383c28013 0x1b9c00486df0067 0xc381806b002a 0xd601686f88013)) (q (w 0x1c0c035802101b5 0x1bda01dc009006a 0x10e37f80418476 0x2401a8703052e) (w 0x29e40de40458076 0x92c03b84cf01ca 0x1b640078887022a 0xa0c02f80d90282))))) (q (q (q (q (w 0x52400c8dc314c6 0xd42a8803b008a 0x242ca870300d6 0x260018005088a) (w 0x2b1200cc0030065 0x314c116815b1aba 0xc20d86270a0e 0x105c24285f28067)) (q (w 0xcc01c8732806b 0xc0358109088a 0x2400c86f48067 0x16d2004c703084e) (w 0xc215825f0b2a 0xe600a86da8033 0x12340368dc50d85 0x1be40018b7d06a6))) (q (q (w 0x1b4c3938c0a8077 0x2df41a9848d00da 0x2f2022c0031026 0x30f426180d10302) (w 0xe401d80450e9a 0xee00180090e06 0xe2022c0d91311 0x12601d8009162a)) (q (w 0x34a025c1410241 0x84021404f8006 0x12401d80390e06 0x155c06980328043) (w 0x1643a040338006 0x2932019c0330e56 0x22c0018733008a 0x12400a80210066)))) (q (q (q (w 0x2401d85570072 0x2c403740158e06 0xec01c8049002a 0x74004870300d6) (w 0x5606c8a468013 0xc4d281791311 0x6f40238126803b 0xd7c0f5800f009a)) (q (w 0x844451826105d2 0x2f841418b1b04fe 0xc2ca80090baa 0xa8a019c6db0043) (w 0x296438940398006 0xca01dc00306a6 0x2a644ea40338072 0x17543bc8821099e))) (q (q (w 0x34408404385ea 0x11145a7800f017e 0x10c00183fb1302 0xc00487eb0932) (w 0x3637b80330dfa 0x167a021c5db0011 0x2e5c06e82bd15ee 0x136c2bb82390652)) (q (w 0x154c3bc89d3099e 0x22c43d783bf07c2 0x2402186ff17c2 0x3437b800305ea) (w 0x3601c86db0066 0x175458b801f0a49 0x7e00185950012 0x8600180070041))))))) (q (q (q (q (q (q (w 0xe62ef82f30ac1 0x1a1c02d8c7101e1 0x10e65189ef0d16 0x1e141b2849913c5) (w 0x10c315884109aa 0xa84570851b0ab6 0x2f8422882390836 0x8406d80a30aae)) (q (w 0x10e0018009001a 0x10c022c0030435 0x351c01c85dc8087 0x322c2878499059e) (w 0x13b427b8a830d86 0x22c41df83e10e0a 0x242ab87af17c2 0x8402186ff0146))) (q (q (w 0x1c37b8003001a 0x192a006c6db0006 0x7a457140218006 0xe62df874d198a) (w 0xe45ad85591989 0x15bc4c682f905f6 0xc2ca8009171a 0x1724014873a8073)) (q (w 0x1754016874d0e9e 0x165401c8c970012 0xb424f40298006 0x16540148547192e) (w 0x22014c0db0006 0x3401486ff1586 0xa637f800d13ca 0xb3c5c382f501b5)))) (q (q (q (w 0xc00a402d8012 0xe601d86f8802b 0x352c2ac8b1713a9 0x2a942ba869f09be) (w 0x2dac6dd8b8d1a12 0x17542df82f50e1a 0x10e00180090b2a 0x36a023c0d50bf9)) (q (w 0x26e2021c4f90086 0xcd413d8241048a 0x1e646d388ad056e 0x198c09d813d047e) (w 0x157432e865500fe 0xbec17c82ed198a 0xc2a885bf1aca 0x15bc4c6864f0dee))) (q (q (w 0x13e40048595171a 0xc02180390aa2 0x217c65c87cc8087 0x2c5c2ac88611a56) (w 0x242df80430e02 0xc2ca80390aa2 0x4fc023404381b6 0x2401d86f9059e)) (q (w 0x1c045ed8c48808f 0xe42a882870093 0x1e4201cc0090086 0x1cec32586cd027a) (w 0xb62028c0030ea6 0x15ac47681d303da 0x7c0d583d714c6 0x242ea851d162e))))) (q (q (q (q (w 0x318200fc0030b2a 0x1e2c5f484410ae2 0x1e242fa899f0f72 0x14e2a880ef06d2) (w 0x1db43a1864b0da9 0x14400f8b7700a6 0x10c07780470072 0x2401484f90076)) (q (w 0x3200fc003001a 0x8c04e4029805a 0x240148791029a 0x2cd2011c01f001a) (w 0x28540a88a3517c6 0x16fc533801b0962 0x3e437f401b8012 0x87200dc01b0053))) (q (q (w 0x16a432a82910cfe 0x14e429a855d1422 0x15bc17c82fb198a 0x154c3af8187171a) (w 0x6c0a08028805b 0xa6004802d0037 0x123424c838103a9 0xd4c228802f1776)) (q (w 0xa406d402d8006 0x3400d86fc8053 0x11240688c2c8037 0xf6c36883a911da) (w 0x14843c780b3000a 0x2d640ae87051086 0x147400d80a706a6 0x342a985d50052)))) (q (q (q (w 0x16001801f0012 0xfa00dc03d121d 0x1114025811701ca 0x7c00286fd00c6) (w 0x9437c4005801a 0xd542a98048804b 0x12e443040298012 0xa400f402f8ab6)) (q (w 0x1e2014c00d000a 0x15cc2d282e3110a 0x61c65482930522 0x1c0201cc55301de) (w 0x8c2ea8039004a 0xa4004800d000a 0x279437f4025803e 0x1b0a002c00d000a))) (q (q (w 0x1437b87050042 0x942a984f70052 0x3502002c01f0046 0x66c00c400d8b2e) (w 0x1bd200cc3c30fce 0x1754193401f800a 0x7c0d086db0006 0x8e00180330012)) (q (w 0x4b2012c14109a1 0x17cc2ae84a5146a 0x2e342b7893d198a 0x32014c02f0b7e) (w 0x64c6cf888902de 0x19d41618db11b0e 0x1a1c32d87b10ca2 0x16fc105802f053a)))))) (q (q (q (q (q (w 0xc00c400d80c6 0x544c4873a8033 0x278437e80031026 0x2784004402f8012) (w 0x6d40ae85548067 0x165c4e9812d0406 0x208443082b70b22 0x242588881146a)) (q (w 0xadc56a40398006 0x25fc085817d0fca 0x21543b186bb0f8a 0x44c0a4802d0d4a) (w 0x97c0d0810f0072 0x2ae40a084b10032 0xc00488d7099e 0xb600c80330df2))) (q (q (w 0x1d72019c0030a3d 0x1d32019c033005e 0x640168033005e 0x6c00a894c805b) (w 0x540158740802b 0xa200ac00304be 0x843b18cb50272 0x32f43ae873f0da2)) (q (w 0x13c56180150ebe 0x684004802d00c6 0x14011801f0032 0x9400c40158006) (w 0x7c00a86ff0012 0x6e37c803b0046 0x129451a888104b9 0x11440278225001a)))) (q (q (q (w 0x1400c80150036 0x160048023003e 0x29ac09d80610e09 0x1437b80030342) (w 0x7c00c801b009e 0x7c00c85530046 0x2626b8ca4800b 0x6a2006c29910c1)) (q (w 0x75a00ac00f00f6 0x8640cb88451546 0xc02681c7021a 0x4340cc88448033) (w 0x3c00a807b0a32 0x6600182110032 0x6e00185950e06 0x36a00fc0050df5))) (q (q (w 0x32010c6f50b92 0x13e4002873d02aa 0x1b6c01080448047 0x26004801a8043) (w 0x1c0c4d783af0ed9 0x24057875b0f92 0xc002800b08ce 0xbd411c811c8013)) (q (w 0x966fb872e8037 0x9400d8df70eb5 0x1400580210012 0x1bbc5bc80128013) (w 0x1400580090dbe 0x165401140098042 0x2c3a384671822 0x14003873d0e46))))) (q (q (q (q (w 0x3a43a140138006 0x4c2a7845310c2 0x10ec00587470926 0x13e439e812b0e46) (w 0x1423380071822 0x2401086db0006 0x2e00280368013 0x1bd400488c5003d)) (q (w 0x4e00182808013 0x59a00dc00304bd 0xc42240218006 0x96001898e8047) (w 0x317a014c00313d5 0xc48c402b8006 0xbe00181f4805b 0x6aa019c0030341))) (q (q (w 0xc2ca40398006 0x1e00180068077 0x84201ec00300e9 0xc215403f8006) (w 0x11e00189888087 0x41a024c0030199 0xc098404b8006 0x13e0018356809b)) (q (w 0x38a028c00305c1 0x1f4400a40038006 0xca200ac03b007e 0x14e17a8b97026e) (w 0x6202ac0090dfd 0x85400640198076 0xbd400480050df6 0x1060208702801b)))) (q (q (q (w 0x145d0405980aa 0x169c6fd85f280bb 0x1c8429a8b3707d2 0x61c2a9856f0e1e) (w 0x22e46588c7280bf 0xfac0184061896e 0x1402a8757002a 0x1400c86e480cb)) (q (w 0x194c01840678e06 0x8ec01680150dd6 0xc439d402d80aa 0x1664350845280d3) (w 0x186c20b83430d52 0x17141b3818b0fc2 0x1e4c48580cb0b46 0x15bc35a82f5046a))) (q (q (w 0x15411d80690082 0x19c381802d07d6 0x944009402d8e02 0x5f40cc882d0046) (w 0x1b84262856d0a7e 0xe401380190682 0x14016851d002e 0x1c0c11d803b0be2)) (q (w 0x148a009c06700aa 0x17742ac82b7004a 0x5436d40198bb2 0xc8c032401580aa) (w 0x8e00386f70b7e 0xcd407b824b138d 0xe540e58821056e 0x25ac3708b8d05da)))))))) (q (q (q (q (q (w 0x8c375856f1a5a 0x4c004800507d6 0x5c0274015802a 0x1400985d5002a) (w 0xc2009c0550be2 0x15402087010a8e 0x140df8018802b 0x6601d80150b7e)) (q (w 0xe6c1df8035106d 0x14fc1b1838502fa 0x119c2b685750a7a 0x1e6c35a8d348047) (w 0xbd45fa8023046a 0x2437c85510082 0x441a085590026 0xec29183d706c2))) (q (q (w 0x1542f88017000a 0x4600c851d0072 0x154465c8be30519 0x1cf439d84b30942) (w 0x16fc002800d10c2 0xbc047825102fa 0x17542b581d103b2 0xe42ac83d70022)) (q (w 0x5c01380510a46 0x1401d80190a3a 0x3623380550be2 0x19c422a805702d5) (w 0x5c37c40119afa 0x5e02a85f10027 0x14c15d82cb0021 0x2400286fb1a8e)))) (q (q (q (w 0x342a9823905ea 0x4602c8015002e 0xdda00ac01313a9 0x5ac000805b0c56) (w 0x122c2d6825b002a 0x1a14346851b05d6 0xca415e8aa501ba 0x15dc2678d471aa6)) (q (w 0x154c4e987790f32 0x175402a84670be2 0x345b7823905ea 0x1c02000c0110b7e) (w 0x2400286fb00be 0x239200ac00d08ce 0x4c00a401780c2 0x32fa009c0550be2))) (q (q (w 0x15b46a585910b26 0x32044e987791966 0x25a200cc5530b7e 0x19e4341859702de) (w 0xa2c32e8889036e 0x129408b85d91102 0x32d400c82f90f62 0x1b94031820b1902)) (q (w 0x24002873d000e 0x154c00085bf08ce 0x1474295800d0022 0x1b6a003c013002a) (w 0x1afc00b4023808a 0x18c65a85bf0416 0x18c00c82f90aa6 0x147400980070046))))) (q (q (q (q (w 0x342338009002a 0x2c02e80010022 0x3940fe40018dea 0x10c15b801b022a) (w 0x3a003c001007a 0x401d802b007e 0x26000804b0db6 0x1bda006c92b0df9)) (q (w 0x3e0008043009a 0x2da4003c0070011 0x1c0064009803e 0x1e0078009003e) (w 0x1ef470481dd0385 0xf45018e851a7e 0x1c000854b0472 0x401987010ade))) (q (q (w 0x12cc05c40098016 0x18741e28a6b087e 0xac4a98bf8801b 0xbb453a80010036) (w 0x1b6c00080030092 0x3400340038636 0x8411c8553199a 0x196432e86430cee)) (q (w 0x8bc5348e851496 0x400f803d0006 0x1bf4004800b000e 0x1e3be801e8007) (w 0x1c0a001c6f70006 0x74023802912f6 0x400d86fd0006 0x1401b8007003e)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h108 h114 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) u128 128)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),(R u101 Z1996 101),Z3252⟩,⟨Z184,(R Z1339 u122 122),(R (R Z2221 u108 108) u123 123),Z3645⟩,⟨Z547,(R Z1577 u15 15),Z2450,(R (R Z3974 u15 15) u79 79)⟩,⟨Z942,Z1800,Z2849,Z942⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1171 85),(R u56 Z2031 56),Z3327⟩,⟨Z370,(R Z1393 u123 123),Z2335,Z3765⟩,⟨(R Z612 u92 92),(R (R Z1627 u28 28) u160 160),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4039⟩,⟨Z980,(R (R Z1843 u44 44) u164 164),(R u57 Z2923 57),Z980⟩⟩,⟨⟨(R u65 Z125 65),Z1213,(R u57 Z2076 57),Z3489⟩,⟨(R u65 Z441 65),Z1507,Z2366,Z3895⟩,⟨(R u14 Z790 14),Z1712,(R (R Z2644 u116 116) u123 123),Z4070⟩,⟨(R Z1038 u116 116),(R u37 Z1906 37),(R u57 Z3111 57),(R Z1038 u116 116)⟩⟩,⟨⟨Z160,(R u121 Z1268 121),(R (R Z2167 u108 108) u122 122),Z3545⟩,⟨(R Z510 u78 78),Z1539,(R Z2406 u15 15),Z3925⟩,⟨Z895,(R Z1760 u97 97),(R (R Z2778 u50 50) u53 53),Z4131⟩,⟨(R u21 Z1081 21),Z1958,Z3192,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1143 21),Z2009,(R (R Z3260 u123 123) u128 128)⟩,⟨Z190,Z1355,(R u37 Z2284 37),Z3663⟩,⟨(R Z559 u79 79),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4018⟩,⟨Z946,Z1810,(R (R Z2853 u117 117) u120 120),Z946⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1189 56),Z2046,Z3357⟩,⟨Z402,(R u21 Z1462 21),Z2341,Z3810⟩,⟨(R (R Z616 u92 92) u108 108),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4049⟩,⟨(R Z988 u81 81),(R Z1867 u116 116),(R u57 Z2927 57),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u121 Z2100 121),Z3498⟩,⟨(R u65 Z449 65),Z1513,(R Z2377 u78 78),Z3902⟩,⟨Z794,(R (R Z1735 u33 33) u50 50),(R u56 Z2653 56),Z4103⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),(R Z3129 u53 53),(R u21 Z1044 21)⟩⟩,⟨⟨Z172,(R u121 Z1280 121),Z2181,Z3606⟩,⟨Z516,(R Z1550 u78 78),Z2413,Z3931⟩,⟨Z920,Z1773,Z2799,Z4140⟩,⟨(R u85 Z1103 85),(R u37 Z1969 37),(R (R Z3206 u122 122) u128 128),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),(R u56 Z2019 56),Z3318⟩,⟨Z285,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3670⟩,⟨Z570,Z1592,(R (R Z2484 u108 108) u128 128),Z4024⟩,⟨(R Z959 u17 17),Z1818,(R u56 Z2862 56),(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1195 56),(R Z2060 u120 120),Z3424⟩,⟨Z406,(R u85 Z1488 85),(R u14 Z2345 14),Z3820⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1640,Z2613,Z4055⟩,⟨Z995,(R u37 Z1873 37),(R u121 Z2940 121),Z995⟩⟩,⟨⟨Z149,Z1235,Z2117,Z3505⟩,⟨Z495,(R u14 Z1517 14),Z2383,Z3908⟩,⟨(R Z802 u15 15),Z1751,(R u60 (R u56 Z2664 56) 60),Z4112⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u121 Z3143 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z176,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3612⟩,⟨Z528,Z1557,Z2425,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u114 Z924 114),Z1785,(R u56 Z2812 56),(R u114 Z924 114)⟩,⟨(R u85 Z1109 85),(R u37 Z1973 37),Z3211,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1167 85),(R u56 Z2025 56),Z3322⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1389 u92 92) u123 123),Z2329,Z3754⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1605 u79 79),Z2488,Z4033⟩,⟨Z969,Z1831,(R (R (R u56 Z2880 56) u64 64) u184 184),Z969⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1200 56),Z2064,Z3430⟩,⟨(R (R Z429 u10 10) u137 137),Z1501,(R u14 Z2349 14),Z3866⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R (R Z1655 u92 92) u128 128),(R (R Z2619 u59 59) u179 179),Z4064⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1889 101),(R u121 Z2944 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z156,(R u57 Z1248 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3521⟩,⟨Z505,Z1527,Z2390,Z3917⟩,⟨Z823,(R u114 Z1755 114),Z2753,Z4122⟩,⟨Z1076,(R u101 Z1938 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1076⟩⟩,⟨⟨Z180,Z1331,Z2211,Z3639⟩,⟨(R Z538 u15 15),Z1566,Z2435,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u114 Z929 114),Z1796,(R u56 Z2816 56),(R u114 Z929 114)⟩,⟨Z1128,(R u101 Z1986 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1140 21),(R u101 Z1997 101),Z3257⟩,⟨Z185,(R (R Z1340 u92 92) u122 122),(R Z2222 u123 123),Z3649⟩,⟨Z548,(R Z1578 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3979 u15 15) u79 79)⟩,⟨Z943,Z1801,Z2850,Z943⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2033,Z3328⟩,⟨Z399,(R u21 Z1449 21),(R u14 Z2336 14),Z3769⟩,⟨(R Z613 u108 108),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4040⟩,⟨Z981,(R (R Z1844 u44 44) u164 164),(R u57 Z2924 57),Z981⟩⟩,⟨⟨(R u65 Z126 65),Z1216,(R u57 Z2080 57),Z3491⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),Z2367,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u14 Z791 14),Z1723,(R (R Z2645 u116 116) u123 123),Z4072⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1907 37),(R u57 Z3112 57),(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z161,(R u121 Z1271 121),(R Z2168 u122 122),Z3546⟩,⟨(R Z511 u78 78),Z1541,(R Z2408 u15 15),Z3928⟩,⟨Z897,Z1765,(R u114 Z2796 114),Z4132⟩,⟨(R u21 Z1082 21),(R u37 Z1959 37),Z3193,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),Z2011,(R (R Z3262 u123 123) u128 128)⟩,⟨Z192,Z1358,(R u37 Z2287 37),Z3665⟩,⟨(R Z560 u79 79),Z1584,Z2465,Z4019⟩,⟨Z954,Z1811,(R (R Z2855 u117 117) u120 120),Z954⟩⟩,⟨⟨Z87,Z1190,Z2048,Z3359⟩,⟨Z403,(R u85 Z1475 85),(R u14 Z2342 14),Z3811⟩,⟨(R (R Z617 u92 92) u108 108),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z4050⟩,⟨Z989,(R (R Z1868 u108 108) u116 116),(R u57 Z2928 57),Z989⟩⟩,⟨⟨(R u65 Z130 65),Z1225,(R u121 Z2102 121),Z3500⟩,⟨Z455,(R u14 Z1514 14),(R Z2379 u78 78),Z3903⟩,⟨Z795,(R (R Z1737 u33 33) u50 50),(R u56 Z2654 56),Z4104⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),(R u121 Z3132 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z173,(R Z1282 u81 81),Z2183,Z3608⟩,⟨Z520,(R Z1551 u78 78),Z2414,Z3933⟩,⟨Z921,Z1774,(R (R Z2803 u117 117) u120 120),Z4152⟩,⟨(R u85 Z1104 85),(R u37 Z1970 37),(R (R Z3207 u122 122) u128 128),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1158 85),(R u56 Z2021 56),Z3319⟩,⟨Z286,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3689⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1597,(R Z2485 u128 128),Z4025⟩,⟨(R Z962 u17 17),Z1819,(R u56 Z2863 56),(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),Z1196,(R Z2061 u120 120),Z3425⟩,⟨(R u1 Z417 1),(R u85 Z1490 85),Z2346,Z3823⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1646,(R (R Z2615 u59 59) u179 179),Z4056⟩,⟨Z1001,(R u37 Z1875 37),(R u121 Z2941 121),Z1001⟩⟩,⟨⟨Z150,(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3506⟩,⟨Z499,Z1518,Z2385,Z3909⟩,⟨Z820,(R u114 Z1752 114),(R u60 (R u56 Z2665 56) 60),Z4113⟩,⟨(R u85 Z1062 85),(R u101 Z1935 101),(R u121 Z3144 121),(R u85 Z1062 85)⟩⟩,⟨⟨Z177,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3613⟩,⟨Z532,Z1558,(R Z2430 u79 79),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u114 Z925 114),(R Z1787 u33 33),(R u56 Z2813 56),(R u114 Z925 114)⟩,⟨(R u85 Z1110 85),(R u37 Z1974 37),Z3225,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1168 85),(R u56 Z2028 56),Z3323⟩,⟨Z332,(R (R Z1390 u92 92) u123 123),Z2330,Z3755⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1606,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4034⟩,⟨Z970,(R (R Z1839 u44 44) u164 164),(R (R (R u56 Z2881 56) u64 64) u184 184),Z970⟩⟩,⟨⟨(R u65 Z116 65),(R u56 Z1201 56),(R u57 Z2067 57),Z3445⟩,⟨(R u65 Z434 65),(R u14 Z1503 14),Z2356,Z3868⟩,⟨Z777,(R Z1656 u128 128),Z2639,Z4067⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z157,(R u57 Z1251 57),Z2152,Z3522⟩,⟨(R Z506 u78 78),Z1530,Z2394,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z825 u78 78) u79 79),Z1756,(R u56 Z2767 56),Z4123⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨Z181,(R (R Z1336 u92 92) u122 122),(R (R Z2217 u108 108) u123 123),Z3641⟩,⟨Z541,Z1571,Z2437,(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z930 u81 81),Z1797,Z2823,(R Z930 u81 81)⟩,⟨Z1129,(R u101 Z1987 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1141 21),(R u101 Z1998 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z186,Z1341,Z2276,Z3651⟩,⟨Z554,(R Z1579 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3980 u15 15) u79 79)⟩,⟨Z944,Z1808,Z2851,Z944⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2042,Z3351⟩,⟨Z400,(R u21 Z1452 21),(R u14 Z2339 14),Z3773⟩,⟨(R (R Z614 u92 92) u108 108),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4043⟩,⟨Z982,(R (R Z1865 u108 108) u116 116),(R u57 Z2925 57),Z982⟩⟩,⟨⟨(R u65 Z127 65),Z1219,(R u121 Z2093 121),Z3495⟩,⟨(R u65 Z446 65),Z1511,Z2369,Z3900⟩,⟨(R u14 Z792 14),Z1727,(R Z2646 u123 123),Z4077⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1908 37),(R u57 Z3117 57),(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z163,(R u121 Z1274 121),(R (R Z2169 u108 108) u122 122),Z3557⟩,⟨Z512,Z1544,Z2409,Z3929⟩,⟨(R (R Z906 u17 17) u50 50),Z1770,(R u114 Z2797 114),Z4134⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),Z3204,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),Z2016,(R Z3263 u123 123)⟩,⟨Z193,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3666⟩,⟨(R Z564 u79 79),Z1586,(R (R Z2482 u108 108) u128 128),Z4022⟩,⟨Z956,(R Z1813 u97 97),(R (R Z2856 u117 117) u120 120),Z956⟩⟩,⟨⟨Z88,(R u56 Z1191 56),Z2050,Z3372⟩,⟨Z404,(R u85 Z1481 85),Z2343,Z3816⟩,⟨(R (R Z644 u5 5) u15 15),Z1634,Z2606,Z4053⟩,⟨Z990,(R (R Z1869 u108 108) u116 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z990⟩⟩,⟨⟨Z139,(R Z1231 u120 120),(R u121 Z2106 121),Z3501⟩,⟨Z488,Z1515,(R Z2380 u78 78),Z3906⟩,⟨Z796,Z1749,(R u60 Z2655 60),Z4105⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),(R u121 Z3137 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z174,Z1288,Z2188,Z3610⟩,⟨Z521,Z1553,Z2416,Z3938⟩,⟨(R u114 Z922 114),Z1775,Z2806,Z4153⟩,⟨(R u85 Z1106 85),(R u37 Z1971 37),(R Z3209 u122 122),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),Z2022,Z3320⟩,⟨Z289,Z1379,(R u101 Z2316 101),Z3690⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1600 u79 79),(R (R Z2486 u108 108) u128 128),Z4027⟩,⟨Z967,Z1822,(R u56 Z2869 56),Z967⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1197 56),(R Z2062 u120 120),Z3427⟩,⟨(R u1 Z420 1),Z1496,(R u14 Z2347 14),Z3854⟩,⟨(R u14 Z681 14),(R Z1653 u92 92),(R (R Z2616 u59 59) u179 179),Z4058⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1879 37),(R u121 Z2942 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z151,(R u57 Z1242 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3517⟩,⟨Z500,(R u14 Z1519 14),Z2387,Z3911⟩,⟨Z821,Z1753,(R u56 Z2666 56),Z4115⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z3158,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3632⟩,⟨(R Z533 u15 15),Z1560,(R Z2432 u79 79),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u114 Z927 114),(R Z1788 u33 33),(R u56 Z2814 56),(R u114 Z927 114)⟩,⟨(R u85 Z1111 85),(R Z1983 u167 167),Z3227,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1169 85),Z2029,Z3325⟩,⟨Z336,(R (R Z1391 u92 92) u123 123),Z2332,Z3756⟩,⟨Z592,Z1608,(R u121 (R u114 Z2516 114) 121),Z4035⟩,⟨Z971,(R Z1841 u164 164),(R (R (R u56 Z2884 56) u64 64) u184 184),Z971⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1202 56),(R u57 Z2070 57),Z3470⟩,⟨(R u65 Z437 65),Z1504,Z2358,Z3870⟩,⟨(R u14 Z788 14),(R (R Z1657 u92 92) u128 128),(R (R Z2641 u116 116) u123 123),Z4068⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),Z3105,(R Z1036 u92 92)⟩⟩,⟨⟨Z158,(R Z1256 u17 17),(R (R Z2164 u108 108) u122 122),Z3524⟩,⟨(R Z507 u78 78),Z1533,Z2399,Z3922⟩,⟨Z883,(R u114 Z1757 114),(R u56 Z2768 56),Z4124⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨Z182,(R (R Z1337 u92 92) u122 122),(R (R Z2219 u108 108) u123 123),Z3642⟩,⟨Z542,(R Z1574 u15 15),Z2439,(R (R Z3971 u15 15) u79 79)⟩,⟨Z936,Z1798,Z2824,Z936⟩,⟨(R u21 Z1130 21),(R u101 Z1988 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1142 21),(R u101 Z2000 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z187,Z1352,(R u37 Z2278 37),Z3661⟩,⟨Z558,Z1580,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4017⟩,⟨Z945,Z1809,Z2852,Z945⟩⟩,⟨⟨(R u65 Z70 65),Z1187,Z2044,Z3352⟩,⟨Z401,(R u21 Z1458 21),Z2340,Z3774⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1630 u64 64) u160 160),(R (R u114 Z2592 114) u122 122),Z4048⟩,⟨(R Z985 u81 81),(R Z1866 u108 108),(R u57 Z2926 57),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R u121 Z2096 121),Z3496⟩,⟨(R u65 Z447 65),(R u14 Z1512 14),Z2372,Z3901⟩,⟨(R u14 Z793 14),Z1730,(R u60 (R u56 Z2652 56) 60),Z4078⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1910 37),(R u57 Z3118 57),(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z164,(R u121 Z1277 121),Z2170,Z3560⟩,⟨Z515,(R Z1547 u78 78),Z2411,Z3930⟩,⟨(R (R Z908 u17 17) u50 50),Z1771,(R u114 Z2798 114),Z4139⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R (R Z3205 u122 122) u128 128),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1156 85),(R u56 Z2017 56),Z3317⟩,⟨(R Z270 u5 5),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3668⟩,⟨Z565,Z1588,(R Z2483 u108 108),Z4023⟩,⟨(R Z957 u17 17),(R Z1814 u97 97),(R u56 Z2860 56),(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),Z1193,Z2052,Z3375⟩,⟨Z405,(R u85 Z1482 85),(R u14 Z2344 14),Z3817⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1635,Z2610,Z4054⟩,⟨Z992,(R (R Z1870 u108 108) u116 116),(R u121 Z2939 121),Z992⟩⟩,⟨⟨Z141,(R Z1232 u120 120),(R Z2112 u97 97),Z3503⟩,⟨Z489,(R u14 Z1516 14),Z2382,Z3907⟩,⟨Z797,(R u114 Z1750 114),(R u60 Z2656 60),Z4107⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R u121 Z3138 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z175,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3611⟩,⟨Z522,Z1554,Z2420,Z3939⟩,⟨Z923,Z1782,(R u56 Z2811 56),Z4167⟩,⟨(R u85 Z1107 85),(R u37 Z1972 37),(R (R Z3210 u122 122) u128 128),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R u56 Z2023 56),Z3321⟩,⟨(R (R Z297 u69 69) u78 78),Z1384,Z2325,Z3752⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1603 u79 79),(R (R Z2487 u108 108) u128 128),Z4032⟩,⟨Z968,Z1825,(R u56 Z2875 56),Z968⟩⟩,⟨⟨(R u1 Z103 1),Z1199,(R Z2063 u120 120),Z3428⟩,⟨(R u1 Z421 1),Z1500,(R u14 Z2348 14),Z3865⟩,⟨(R u14 Z687 14),(R (R Z1654 u92 92) u128 128),(R (R Z2618 u59 59) u179 179),Z4063⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3519⟩,⟨Z501,(R u14 Z1520 14),Z2388,Z3916⟩,⟨Z822,(R u114 Z1754 114),(R u60 Z2667 60),Z4117⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z3178,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z179,Z1322,Z2207,Z3635⟩,⟨(R Z534 u15 15),Z1562,(R Z2434 u79 79),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u114 Z928 114),(R Z1791 u33 33),(R u56 Z2815 56),(R u114 Z928 114)⟩,⟨(R u85 Z1112 85),(R u101 Z1985 101),Z3231,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1170 85),(R u56 Z2030 56),Z3326⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1392 u92 92) u123 123),(R u14 Z2333 14),Z3757⟩,⟨Z596,Z1609,(R u114 Z2586 114),Z4038⟩,⟨Z972,(R (R Z1842 u44 44) u164 164),(R (R (R u56 Z2885 56) u64 64) u184 184),Z972⟩⟩,⟨⟨(R u65 Z118 65),Z1203,(R u57 Z2074 57),Z3488⟩,⟨(R u65 Z440 65),(R u14 Z1506 14),Z2361,Z3871⟩,⟨(R u14 Z789 14),(R (R Z1658 u92 92) u128 128),(R (R Z2642 u116 116) u123 123),Z4069⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3106 57),(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z159,(R u121 Z1265 121),(R (R Z2166 u108 108) u122 122),Z3525⟩,⟨(R Z508 u78 78),Z1537,(R Z2404 u15 15),Z3924⟩,⟨Z894,(R u114 Z1758 114),(R u56 Z2769 56),Z4126⟩,⟨(R u21 Z1080 21),Z1957,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩⟩,⟨⟨Z183,(R (R Z1338 u92 92) u122 122),(R (R Z2220 u108 108) u123 123),Z3644⟩,⟨Z546,(R Z1576 u15 15),Z2444,(R (R Z3972 u15 15) u79 79)⟩,⟨Z941,Z1799,(R Z2832 u53 53),Z941⟩,⟨(R u21 Z1131 21),(R u101 Z1995 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
