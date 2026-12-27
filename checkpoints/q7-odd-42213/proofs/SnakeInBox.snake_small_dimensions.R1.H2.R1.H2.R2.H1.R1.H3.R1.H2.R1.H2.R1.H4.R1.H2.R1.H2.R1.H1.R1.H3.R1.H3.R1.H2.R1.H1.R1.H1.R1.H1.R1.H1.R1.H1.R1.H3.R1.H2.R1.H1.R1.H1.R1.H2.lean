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
private def s2612076 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 53331750412361) (lf 3260675)) (node (lf 92919001391241) (lf 30239925518358) (lf 16846135515) (lf 3293535)) (node (lf 963870385950048390) (lf 140200686117051) (lf 123709958095056) (lf 109963242962996)) (node (lf 10846928735012546469894) (lf 127007486173319) (lf 130857723101360) (lf 10846928735012546469894))) (node (node (lf 11074117765) (lf 35737416605737) (lf 123709085556881) (lf 3277083)) (node (lf 97317584773257) (lf 16845873339) (lf 68725987057741) (lf 3187075)) (node (lf 14631002258) (lf 35738289143840) (lf 61029808136231) (lf 123158187999296)) (node (lf 26940786663461) (lf 114362699792580) (lf 1728691) (lf 26940786663461))) (node (node (lf 13355786375) (lf 11879653521) (lf 14430134419) (lf 3326251)) (node (lf 99516071190675) (lf 4362575917) (lf 1135028616763703500) (lf 98966247473176)) (node (lf 53330676293649) (lf 46734143692805) (lf 68726792233005) (lf 126458199326806)) (node (lf 483373) (lf 6241755205) (lf 2072701) (lf 483373))) (node (node (lf 40134926016521) (lf 32988906012708) (lf 51682885648406) (lf 3211591)) (node (lf 47830433718279) (lf 1135011022429913260) (lf 140202833862863) (lf 1753174)) (node (lf 99517145063557) (lf 56630151028807) (lf 1648386740299874350) (lf 99517145063557)) (node (lf 12685025453) (lf 7449747535) (lf 69827176546398) (lf 12685025453)))) (node (node (node (lf 1106053) (lf 11879702671) (lf 12396576851988690042896) (lf 3350935)) (node (lf 6198790635083801870468) (lf 104465887019174) (lf 16846119067) (lf 3309923)) (node (lf 17593863946248) (lf 140200551866551) (lf 123709823778976) (lf 139650057355316)) (node (lf 96218610196615) (lf 1035945575865442438) (lf 1007715) (lf 96218610196615))) (node (node (lf 13221798021) (lf 11215908654132681342992) (lf 8265082710607389065360) (lf 3326245)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 6241820749) (lf 1179664)) (node (lf 6241624097) (lf 106115691421857) (lf 495453140528185382) (lf 116561655005256)) (node (lf 216195324652584968) (lf 114362699792520) (lf 8389615707) (lf 216195324652584968))) (node (node (lf 13356032135) (lf 3959857203) (lf 6174711890) (lf 3227955)) (node (lf 117108257235077) (lf 68723570810925) (lf 53332690001999) (lf 116558433779736)) (node (lf 123708011454609) (lf 117111747322053) (lf 1941677) (lf 138553498501216)) (node (lf 1532077) (lf 14832771277) (lf 68727664771132) (lf 1532077))) (node (node (lf 84122371432583) (lf 99517816152213) (lf 122060220809366) (lf 3162443)) (node (lf 10256632912558071889926) (lf 35738356211759) (lf 1144037465621479630) (lf 2080894)) (node (lf 11611185285) (lf 56630687948871) (lf 17114718415) (lf 11611185285)) (node (lf 12684992653) (lf 7449862223) (lf 140203773386943) (lf 12684992653)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 114912858284177) (lf 3211535)) (node (lf 112711552868493) (lf 855784546461073558) (lf 68725987057755) (lf 3342701)) (node (lf 88520954912905) (lf 1144019321196298414) (lf 15839543492) (lf 117659958689846)) (node (lf 127004935774343) (lf 44535120453641) (lf 811059) (lf 127004935774343))) (node (node (lf 2617319431) (lf 12953460911) (lf 5704933395) (lf 3260711)) (node (lf 10134659219) (lf 4362575931) (lf 139103322218715) (lf 109960827043856)) (node (lf 4362346521) (lf 106115624304816) (lf 127008761233574) (lf 138551887888456)) (node (lf 468400752277356552) (lf 1695949) (lf 13946306041455445753914) (lf 468400752277356552))) (node (node (lf 40133852209159) (lf 11289668611578937106450) (lf 120960574963908) (lf 3277119)) (node (lf 954846693886673028) (lf 139101174472891) (lf 69825364418639) (lf 138548666662936)) (node (lf 1351717) (lf 117111478853765) (lf 16980484301) (lf 139654889193596)) (node (lf 3288703013) (lf 13758931085) (lf 139105000063196) (lf 3288703013))) (node (node (lf 110511187370119) (lf 99517749035156) (lf 1794139) (lf 3293515)) (node (lf 118207768879251) (lf 69823216672815) (lf 53332690051105) (lf 109962437656616)) (node (lf 30239724216359) (lf 12027736550504854511622) (lf 140203773452463) (lf 30239724216359)) (node (lf 1433647) (lf 14966989007) (lf 140203706269886) (lf 1433647)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 123709085556937) (lf 3277079)) (node (lf 113261375774854) (lf 8254906427) (lf 8389369947) (lf 3309935)) (node (lf 87971199107208) (lf 35738356162593) (lf 15839297700) (lf 139650191573046)) (node (lf 819750800968704134) (lf 468418346611163144) (lf 2056403) (lf 819750800968704134))) (node (node (lf 4765048839) (lf 106114751766673) (lf 14430150867) (lf 3195179)) (node (lf 10403111059) (lf 8389107771) (lf 139103322218701) (lf 138548129792016)) (node (lf 6510092321) (lf 106115489988768) (lf 7047274537) (lf 126458065109076)) (node (lf 92919873962120) (lf 1679437) (lf 17114816731) (lf 92919873962120))) (node (node (lf 40133852209157) (lf 12550856883) (lf 120960574849172) (lf 3227973)) (node (lf 1237015) (lf 139101174472877) (lf 123710025195735) (lf 1490998)) (node (lf 1315079681447600132) (lf 14295801989) (lf 1957999) (lf 1315079681447600132)) (node (lf 3020201997) (lf 8707854109071898083468) (lf 139104060407996) (lf 3020201997))) (node (node (lf 110510650499205) (lf 30239992635415) (lf 6376087635) (lf 3293521)) (node (lf 118209782145171) (lf 11732696719620923932718) (lf 53332622835744) (lf 138549740404776)) (node (lf 56628540153895) (lf 127008023060679) (lf 16040960209) (lf 56628540153895)) (node (lf 4228243495) (lf 13893165199) (lf 3195139) (lf 4228243495))))) (node (node (node (node (lf 155653) (lf 4058562945784431820814) (lf 53331750395977) (lf 3293443)) (node (lf 110511187435657) (lf 34088551759894) (lf 14832853147) (lf 3318163)) (node (lf 1253401) (lf 106115691372719) (lf 123709958095008) (lf 123157382692916)) (node (lf 10847144907794660253702) (lf 127008023044231) (lf 130857723101360) (lf 10847144907794660253702))) (node (node (lf 13221601413) (lf 35737416605713) (lf 15101206729) (lf 3178789)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 6510321741) (lf 3219847)) (node (lf 14631256219) (lf 35738289045536) (lf 495453140528414790) (lf 126456722931776)) (node (lf 22542605918217) (lf 936859236700815496) (lf 137454121795762) (lf 22542605918217))) (node (node (lf 11208351879) (lf 12953460881) (lf 14698569875) (lf 3178801)) (node (lf 117108257235091) (lf 68723839311917) (lf 1826911) (lf 100065759117336)) (node (lf 106113677861009) (lf 46734412128261) (lf 200118431744044) (lf 138552827412566)) (node (lf 483375) (lf 7315497029) (lf 68726792364093) (lf 483375))) (node (node (lf 40134926082057) (lf 4026966066) (lf 47834259308566) (lf 3227975)) (node (lf 47832447000599) (lf 1564735) (lf 140202699612375) (lf 1835104)) (node (lf 12148088997) (lf 56630687899719) (lf 17114718439) (lf 12148088997)) (node (lf 15906250925) (lf 6375989319) (lf 69827176546366) (lf 15906250925)))) (node (node (node (lf 1204357) (lf 16040468655) (lf 12396644407632502292496) (lf 3211529)) (node (lf 7379382255801213173892) (lf 104465887019158) (lf 9224371956933029675162) (lf 3342691)) (node (lf 2147688456) (lf 140200551833775) (lf 23757373539) (lf 105565330604086)) (node (lf 127005338443943) (lf 1646665) (lf 1007699) (lf 127005338443943))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 1728595) (lf 3162407)) (node (lf 3422740499) (lf 9224227824150620029082) (lf 8389369941) (lf 92368640737296)) (node (lf 32987496529932) (lf 106115691323553) (lf 131407143297191) (lf 117661166649416)) (node (lf 468400752277372964) (lf 114362699776136) (lf 8389615675) (lf 468400752277372964))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 5704925252) (lf 3309875)) (node (lf 117110136316053) (lf 8389107765) (lf 69825498701911) (lf 117657945423896)) (node (lf 105563922038928) (lf 13758963909) (lf 16980484301) (lf 139653010145376)) (node (lf 1532079) (lf 15906513101) (lf 68726725247036) (lf 1532079))) (node (node (lf 92918464454791) (lf 103915996881045) (lf 118211594469526) (lf 3195211)) (node (lf 10256777027746147745798) (lf 69823350956087) (lf 1144036915530088654) (lf 98967321215016)) (node (lf 12148056197) (lf 56630687883271) (lf 17114718383) (lf 12148056197)) (node (lf 15906349229) (lf 7449731087) (lf 140204511707358) (lf 15906349229)))) (node (node (node (lf 4630585349) (lf 12819226767) (lf 15101206735) (lf 3162391)) (node (lf 112161729937549) (lf 4228358203) (lf 6510321755) (lf 3211631)) (node (lf 720660063086346376) (lf 1581121) (lf 15839543460) (lf 123157516910646)) (node (lf 127005875364007) (lf 44535120437257) (lf 679987) (lf 127005875364007))) (node (node (lf 4764803079) (lf 11879702673) (lf 6107619411) (lf 3309863)) (node (lf 10403094675) (lf 68723839311931) (lf 139103053766869) (lf 117657408552976)) (node (lf 6509830169) (lf 106115624304800) (lf 130857387475110) (lf 139651399532616)) (node (lf 97318121824421) (lf 1794253) (lf 17114833147) (lf 97318121824421))) (node (node (lf 40134925950983) (lf 12282405043) (lf 120960574963860) (lf 3326271)) (node (lf 954862087250813074) (lf 139100906021045) (lf 12913153249393756520526) (lf 139648178307096)) (node (lf 29140078370853) (lf 13490495621) (lf 16980484269) (lf 29140078370853)) (node (lf 4094042157) (lf 15906611405) (lf 139105000063164) (lf 4094042157))) (node (node (lf 110512261111943) (lf 846776247694688404) (lf 6376104027) (lf 3342667)) (node (lf 100615582834823) (lf 11732417495893935570990) (lf 53332689952801) (lf 117659019165736)) (node (lf 25841275035655) (lf 118211393167559) (lf 131407143362735) (lf 25841275035655)) (node (lf 3288719399) (lf 16040730831) (lf 1148555359906676926) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 14027432137) (lf 3293463)) (node (lf 44533509398537) (lf 12819341499) (lf 53332555767885) (lf 3342703)) (node (lf 87971199090824) (lf 35738221944865) (lf 1892455) (lf 109964048269376)) (node (lf 1035923583082487942) (lf 468418346611146760) (lf 2056371) (lf 1035923583082487942))) (node (node (lf 9597689991) (lf 12953460909) (lf 14698586323) (lf 3244331)) (node (lf 12013723795) (lf 35738221977645) (lf 139103053717709) (lf 139647641436176)) (node (lf 35736342700049) (lf 1613893) (lf 57731273269289) (lf 138552693194836)) (node (lf 96768366002312) (lf 5436448837) (lf 17114816699) (lf 96768366002312))) (node (node (lf 40134925950981) (lf 12282388627) (lf 1761367) (lf 3293509)) (node (lf 30238247673875) (lf 139100905971885) (lf 140202833862875) (lf 1572928)) (node (lf 99517413531813) (lf 954875284611965060) (lf 69826438291535) (lf 99517413531813)) (node (lf 7315234853) (lf 1695823) (lf 2089087) (lf 7315234853))) (node (node (lf 92919001325701) (lf 34638307581975) (lf 8255168603) (lf 3227987)) (node (lf 118209782145159) (lf 11732696719620923899950) (lf 53332488618016) (lf 139649252048936)) (node (lf 56627600613383) (lf 118210990497927) (lf 15906513073) (lf 56627600613383)) (node (lf 3154436111) (lf 16040845519) (lf 3219847) (lf 3154436111))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 53331750395921) (lf 3318163)) (node (lf 110512261177481) (lf 105015642841239) (lf 14967070931) (lf 3162467)) (node (lf 2147688470) (lf 140200686117047) (lf 1013431976714698912) (lf 126455917625396)) (node (lf 10847144912193109417990) (lf 963883583378350214) (lf 15973613744) (lf 10847144912193109417990))) (node (node (lf 11074183301) (lf 35737416572945) (lf 14027399313) (lf 3227941)) (node (lf 7674638256168252850316) (lf 16845889723) (lf 8389402717) (lf 3309947)) (node (lf 4093911067) (lf 35738154827808) (lf 495453140528414758) (lf 138551351017536)) (node (lf 57727649128487) (lf 936859236700815496) (lf 2056315) (lf 57727649128487))) (node (node (lf 11208417415) (lf 1466419) (lf 1744981) (lf 3244337)) (node (lf 117110136283283) (lf 8389140541) (lf 53332690034775) (lf 105563317338136)) (node (lf 123705863905425) (lf 1459208065542299652) (lf 2072813) (lf 139652339056726)) (node (lf 163831125229612) (lf 7315628109) (lf 68727664902236) (lf 163831125229612))) (node (node (lf 79791760533807327459983364) (lf 3557179428) (lf 51682885550102) (lf 3293511)) (node (lf 47832446984211) (lf 35738356244535) (lf 140202699579599) (lf 1884262)) (node (lf 11342749829) (lf 47833655336967) (lf 16040911055) (lf 11342749829)) (node (lf 12684992677) (lf 7449731143) (lf 69827176415294) (lf 12684992677)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 123709085573321) (lf 3326217)) (node (lf 7379454313395251101828) (lf 100617260679318) (lf 1810525) (lf 3178861)) (node (lf 88520954929301) (lf 864796144299327662) (lf 1892579) (lf 109963377180726)) (node (lf 100616656707719) (lf 40136939708425) (lf 1007667) (lf 100616656707719))) (node (node (lf 1105927) (lf 11879702697) (lf 5839167571) (lf 3211559)) (node (lf 5570224147) (lf 1548349) (lf 8389369933) (lf 100065222246416)) (node (lf 1318945) (lf 106115557105825) (lf 130857387704518) (lf 123158724870216)) (node (lf 468396903785332744) (lf 745551) (lf 8523833435) (lf 468396903785332744))) (node (node (lf 1122313) (lf 3959873587) (lf 6174711876) (lf 3162431)) (node (lf 117110136283269) (lf 8389107757) (lf 69825498701903) (lf 123155503644696)) (node (lf 123156108083344) (lf 112713432342661) (lf 16980484269) (lf 138553901154406)) (node (lf 12483674284) (lf 14832738501) (lf 139105067180253) (lf 12483674284))) (node (node (lf 110510650499207) (lf 103366241173668) (lf 122060220711062) (lf 3244363)) (node (lf 10256777044238822162438) (lf 69823350956079) (lf 1843297) (lf 100066832859176)) (node (lf 810742502202318980) (lf 12027664488512367419398) (lf 16040714415) (lf 810742502202318980)) (node (lf 15906218125) (lf 4058707078566841466894) (lf 140204511707326) (lf 15906218125)))) (node (node (node (lf 4630618117) (lf 16040583343) (lf 123709085573265) (lf 3211543)) (node (lf 112161729912964) (lf 4094124083) (lf 68725718605909) (lf 3244399)) (node (lf 87971199107220) (lf 35738356260913) (lf 15168209060) (lf 126456051843126)) (node (lf 127005338427527) (lf 468418346611163204) (lf 67076786634802) (lf 127005338427527))) (node (node (lf 2617434119) (lf 106114751766697) (lf 5839151123) (lf 3326247)) (node (lf 12013707411) (lf 4094124085) (lf 123709890928845) (lf 123154966773776)) (node (lf 4362346513) (lf 869299194305052832) (lf 1071983720075411622) (lf 117661971955796)) (node (lf 792726454291169416) (lf 1794255) (lf 16980599003) (lf 792726454291169416))) (node (node (lf 13745036271621) (lf 12550840499) (lf 117112082825364) (lf 3350935)) (node (lf 954862087049461892) (lf 106115557138605) (lf 12913288357932669026382) (lf 1376296)) (node (lf 29139809902597) (lf 14295867589) (lf 15906480301) (lf 29139809902597)) (node (lf 7315267629) (lf 14832738445) (lf 139104999932092) (lf 7315267629))) (node (node (lf 84122371432581) (lf 103366241058964) (lf 6241869907) (lf 3178833)) (node (lf 118207768879239) (lf 96114251527134608856891438) (lf 53332622934096) (lf 123156577386536)) (node (lf 56628003282983) (lf 127007486189767) (lf 140203773255855) (lf 56628003282983)) (node (lf 4228259887) (lf 14966972615) (lf 3162371) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 35737416622121) (lf 114912724066449) (lf 3326231)) (node (lf 44533509529617) (lf 12685107379) (lf 68725987057749) (lf 3252619)) (node (lf 1270064576834265106) (lf 292768064666468384) (lf 61029808365639) (lf 116561118134336)) (node (lf 1035927981531652230) (lf 114912455614661) (lf 1859795) (lf 1035927981531652230))) (node (node (lf 10134560903) (lf 106114751733905) (lf 14295916691) (lf 3260715)) (node (lf 14161207443) (lf 4362575925) (lf 1008927827197329612) (lf 1245208)) (node (lf 53328528744465) (lf 46734412161093) (lf 7047028777) (lf 139652204838996)) (node (lf 96768365985928) (lf 6241787981) (lf 16846119099) (lf 96768365985928))) (node (node (lf 22541666230281) (lf 12550824083) (lf 52232641372183) (lf 3342661)) (node (lf 47830433718291) (lf 864795044787683500) (lf 123710025162959) (lf 1638472)) (node (lf 95119098552453) (lf 1630279) (lf 69826438291503) (lf 95119098552453)) (node (lf 7315365933) (lf 5436465223) (lf 69827243532351) (lf 7315365933))) (node (node (lf 110511187370117) (lf 34088551858214) (lf 4501428942933745877018) (lf 3277139)) (node (lf 819738705199775878) (lf 11732696719070832541742) (lf 123710025212065) (lf 100067638165556)) (node (lf 56628540203047) (lf 127007083520135) (lf 15973843152) (lf 56628540203047)) (node (lf 7449468967) (lf 16040714383) (lf 3227907) (lf 7449468967))))) (node (node (node (node (lf 141838207991812) (lf 12819243183) (lf 53331750363153) (lf 3326211)) (node (lf 110512261243017) (lf 105015642742935) (lf 16846151899) (lf 3228003)) (node (lf 1677901832) (lf 140200686117039) (lf 123709957996704) (lf 138550545711156)) (node (lf 100617059377319) (lf 1035941177416278150) (lf 15839396016) (lf 100617059377319))) (node (node (lf 13221666949) (lf 11215841098488869093392) (lf 15101206673) (lf 3309861)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 68725718556749) (lf 83572547584016)) (node (lf 6241624091) (lf 106115691421873) (lf 468430992672604198) (lf 139650862661696)) (node (lf 26940786647049) (lf 110514207752328) (lf 8523849851) (lf 26940786647049))) (node (node (lf 13355901063) (lf 3691421747) (lf 50583239802948) (lf 3309873)) (node (lf 99516071190661) (lf 4094074925) (lf 69825498701915) (lf 109961363914776)) (node (lf 123708011454617) (lf 1459212463857246212) (lf 1941709) (lf 126458870415456)) (node (lf 1433773) (lf 14027432133) (lf 68727664902204) (lf 1433773))) (node (node (lf 79791760605864921497911300) (lf 4026966052) (lf 122060220809414) (lf 3342663)) (node (lf 47832446984199) (lf 69823350956091) (lf 1008928926708973774) (lf 2064508)) (node (lf 12148121765) (lf 56629748359175) (lf 16040911023) (lf 12148121765)) (node (lf 15906218149) (lf 5302181903) (lf 69826371108926) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 11745419407) (lf 14027448521) (lf 3244301)) (node (lf 9887797121270329483268) (lf 104465886920854) (lf 53332555817045) (lf 3309933)) (node (lf 88520954929289) (lf 1144019871287689390) (lf 15906414757) (lf 116560447045686)) (node (lf 127005875314855) (lf 57729796874311) (lf 811091) (lf 127005875314855))) (node (node (lf 1543577607) (lf 106114751783057) (lf 6107603027) (lf 3227943)) (node (lf 369322658980085779) (lf 35738222026805) (lf 123709890978005) (lf 105562780467216)) (node (lf 2214797329) (lf 869299194305052832) (lf 130857387704486) (lf 126457259802696)) (node (lf 468400752277372936) (lf 181425459019852) (lf 8523833403) (lf 468400752277372936))) (node (node (lf 22541666164743) (lf 3691405331) (lf 121510330671253) (lf 3211583)) (node (lf 810731505810817156) (lf 106115557187765) (lf 69825364451415) (lf 126454038577176)) (node (lf 123158188531856) (lf 14295834821) (lf 15906480301) (lf 139653412798566)) (node (lf 1417261) (lf 15906480325) (lf 139104127525053) (lf 1417261))) (node (node (lf 92919001325703) (lf 103366241173652) (lf 999917328870719638) (lf 3260747)) (node (lf 100615582834835) (lf 69823216705591) (lf 53332690051153) (lf 105564391079976)) (node (lf 1368103) (lf 12027736546106405347334) (lf 140203773452495) (lf 1368103)) (node (lf 8707709976289488437388) (lf 14027448519) (lf 140204511576254) (lf 8707709976289488437388)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 14027448465) (lf 3227927)) (node (lf 1216014783430647814) (lf 4228341811) (lf 6241869909) (lf 3285391)) (node (lf 84122707067016) (lf 35738356260897) (lf 129757540286628) (lf 138550679928886)) (node (lf 127005875298439) (lf 468414498119122952) (lf 2056419) (lf 127005875298439))) (node (node (lf 4764917767) (lf 11879686313) (lf 12470404365078758055954) (lf 3162411)) (node (lf 14161191059) (lf 68723570860085) (lf 139103322218709) (lf 126453501706256)) (node (lf 6509830161) (lf 106115624206496) (lf 7047274569) (lf 123159530176596)) (node (lf 96768366002340) (lf 14631420108) (lf 16980598971) (lf 96768366002340))) (node (node (lf 22541666164741) (lf 12148170899) (lf 990909030104334484) (lf 3178821)) (node (lf 954862087250813060) (lf 139101174472885) (lf 12913288357382577635406) (lf 1474612)) (node (lf 1315075283132653572) (lf 13758931077) (lf 139104127393965) (lf 1315075283132653572)) (node (lf 4094009381) (lf 15906480269) (lf 1139548160517701820) (lf 4094009381))) (node (node (lf 92918464454789) (lf 1499191) (lf 8255152219) (lf 3211601)) (node (lf 118209782161559) (lf 11732696719620923932726) (lf 53332622934048) (lf 126455112319016)) (node (lf 30239321546759) (lf 113812943986823) (lf 1144045712428351662) (lf 30239321546759)) (node (lf 7449485359) (lf 16040714439) (lf 3187075) (lf 7449485359)))) (node (node (node (lf 13221568645) (lf 35737416622097) (lf 15101206733) (lf 3244315)) (node (lf 2951623176328392572936) (lf 12685107355) (lf 6510321749) (lf 3162491)) (node (lf 12483518610) (lf 35738289143856) (lf 56631493189671) (lf 117660629778496)) (node (lf 1384489) (lf 110514274869385) (lf 1859763) (lf 1384489))) (node (node (lf 11208302727) (lf 12953460905) (lf 14698602707) (lf 3309867)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 1135030266232520908) (lf 92369177608216)) (node (lf 53330676293657) (lf 42336097181701) (lf 1941613) (lf 123159664394326)) (node (lf 385069) (lf 7315529805) (lf 1144052860663316666) (lf 385069))) (node (node (lf 40133852274697) (lf 1482805) (lf 51682885648454) (lf 3162439)) (node (lf 30238247673863) (lf 1135012671898730668) (lf 140202833862871) (lf 1736788)) (node (lf 11611218085) (lf 47834058006599) (lf 1648378493358686254) (lf 11611218085)) (node (lf 11879686309) (lf 6376005711) (lf 69826438225983) (lf 11879686309))) (node (node (lf 110512261111941) (lf 34088551858198) (lf 14967087323) (lf 3211615)) (node (lf 963853893275631750) (lf 106115691405495) (lf 123709890896033) (lf 105565196386356)) (node (lf 56628540137479) (lf 127008023109831) (lf 15973843120) (lf 56628540137479)) (node (lf 4228243471) (lf 1712209) (lf 3252619) (lf 4228243471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2a3a9c36308bd 0x169c2f2475584a6 0x1d6621684608eaf 0x1d6e2e2858b088d) (w 0xc0618083070399 0x3a3aec58b0bc9 0x98a3afc07100fa 0x13942334761848e)) (q (w 0x149c2c882808ec7 0x1d9e1b184648ecb 0x714178817104f9 0x17fc311863b02ae) (w 0x1c2fa85fd0bee 0x1dae2cf852e8ed3 0x17aa3b6c0e30209 0x15142e8476f8b32))) (q (q (w 0x47a3b9c5b50ee3 0x163413f47758166 0x1de62c984608eef 0x1dee2e8859908a5) (w 0x17423bec24704fd 0x10b4224477f8b66 0x304063800e8f03 0x13741b9846c8f07)) (q (w 0x3341a884548f0b 0x1e2615e82628f0f 0x1a5c318478b8b26 0x1e362a287068c63) (w 0x114a3c7c5b30ba9 0x15143bf47918196 0x1e5639287270f27 0x1e5e37d87930df1)))) (q (q (q (w 0x18443ccc6a30cd5 0x25e0008097075e 0x464308c1470dc5 0x1e7616b878e8f37) (w 0x1e7e2d982db0ba9 0x1b6a3d0c79b0e41 0x4643d087a3828e 0x1e961bd804a8f43)) (q (w 0xc143d3c5630bd9 0x1b9437386e90b66 0x63c29847a98db2 0x1eb61bc846a8f57) (w 0x117c3d7c58b0bc1 0x1ece1a484508f63 0x11b23dac5b30ba5 0xbac2f247b786f6))) (q (q (w 0x1eee30a80e88f73 0x7323dec61501d5 0x7ec13e47bf846a 0xd2422c41fb83fe) (w 0xd26211850883ff 0xbf23e0c24704c9 0x1f0e2c682490bc2 0x186a3e2c5450bb1)) (q (w 0x166c2e946058c0a 0x18fc34186708c37 0x3a3e3c1c5075e 0x15ac0e647c9816a) (w 0x1f360c6828c8f97 0x1f3e062825704dd 0x1ec23e8c0c5001d 0xcc21f3c3e707d6))))) (q (q (q (q (w 0xdec00743eb847e 0x1f4e16b85d48f63 0x19060e286090c81 0x117a3eac43908a5) (w 0x63414747d78eba 0x1f6e2db81cc8fb3 0x187230bc69d0c2d 0x77c0e6461d8c12)) (q (w 0x1f7e2a585d88fbb 0xa3a3f0c25b001d 0xc240e647e3830e 0x1f9e24e86d08fcb) (w 0x1fa638181470dfd 0x1fae39b81470e39 0x112a3f6c23f0379 0x13643db47ef885a))) (q (q (w 0x1fc62d685e48f6f 0xa323f9c5450af9 0x16d424547f58b42 0x1fe625c85008fef) (w 0x112a3fdc5450afd 0x18fc0e247fd8b26 0x1ffe1fb85768c7f 0x63c1be87e10519)) (q (w 0x20063ae84608fc3 0x200e07a80f1001d 0x201607980ef001d 0x1722403c23f0375) (w 0x202e25288098596 0xeda3e8c0cd0fa1 0xf4c1db480d86aa 0x20461a78454901f)))) (q (q (q (w 0x324409c0c3001d 0xffc02683aa902b 0x20e0418118902f 0x172240cc35908a9) (w 0xf2c288481b8b4e 0x151c2c0481d878e 0xc8a410c3ff103f 0xd54228482385d6)) (q (w 0x9f2413c3b7104b 0x814197482985d6 0xafc40d482b841a 0x20be1a78514905b) (w 0x168a418c43b076d 0x164c13145bd8b7a 0x209625d88249067 0x20d61d787990d25))) (q (q (w 0x16cc2f548378abe 0x20ee03086a69073 0x18ec41ec69d0bf9 0xb6c0e6483f800e) (w 0x20f4336484185a6 0x6b241ec3af000e 0x17ec3dd4843802e 0x9822fdc0070bf2)) (q (w 0x94c1384845848e 0x2126265845e908f 0x168a425c5510a21 0x9f2426c25d0b6e) (w 0x83c04c484f848e 0x181e3048606841f 0xd12304c1e50399 0x19a4428c5f70cae)))))) (q (q (q (q (q (w 0x9640e64853875e 0x215e216845e90ab 0x213a42cc5a70b89 0x127c224485b85d6) (w 0x217e2a883b690bb 0x992430c13f09ed 0xafc2e448638b26 0xfbc2a783b690cb)) (q (w 0x15f2433c5850afe 0x732434c58503c6 0x16ec0e6486790ce 0x21b615f832490d7) (w 0x1192437c0e30db1 0x91c140487181c6 0x21c6265887090e7 0x13ea43ac0d90211))) (q (q (w 0xafc3b0487787fe 0x17fc2fe800690f3 0x17fe2c984488bfb 0x21ee29f81510a31) (w 0x21f610682050661 0x1d6a2ffc5ff04c9 0x144c28a853f0676 0x220615685c890ff)) (q (w 0x10b4441c0e308c5 0x221e1e3835a910b 0x5b2444c43f0b79 0x190434d488b8052) (w 0x223e06c8104911b 0x150a448c3c30b89 0x19a42fb88938d1a 0x21541454895875e)))) (q (q (q (w 0x94c13648978326 0x96415285a29133 0x225e0c981cd112e 0x226241fc83f0389) (w 0xf3c1ad489b82ce 0x227e2d285c4913b 0x98a450c40709f5 0x219415f88a38b1a)) (q (w 0x18ee31d81c490cb 0x1712452c59104f9 0xe5a453c4490b16 0x19b41d748a980c6) (w 0x22ae16781cc8cdb 0x111c456c58b0b91 0x22c624f844c915f 0xa2a459c02906b5))) (q (q (w 0x79413748b5861e 0x17dc3118156916f 0x1aaa45cc0070bea 0x144a355c06300be) (w 0xaf419248bb8aa6 0x22fe2c685e4917b 0x17de2fb85f5000d 0x21442fa48c181be)) (q (w 0x127c27b45f5800e 0x230e09984f690a3 0x1e02462c0d908c9 0x130c27b48c7893a) (w 0x232e06f81089193 0x17b2466c64f05e5 0x38c37048cf8b66 0x234e02c810a91a3))))) (q (q (q (q (w 0x12ec46ac4b3076d 0x23660b5800e91af 0x236e23185930501 0x3c46ec3590a29) (w 0x23862c9846291bf 0x3a46dc0e311b5 0x16342e448e38052 0x98a473c26311cb)) (q (w 0x23ae12388e98596 0xeaa476c35908b1 0xd3c22848ef869e 0x1bcc26586fa91e3) (w 0x23d624f878091e7 0x5b247bc88b0a21 0x22342af48f98042 0x23ee21c8468911b))) (q (q (w 0xa9e15482a70b45 0xaa61d787990cfd 0x21c08d44d789ae 0x23f606c84628f33) (w 0x22aa47fc4cb0dd1 0x79416f48ab85aa 0x240e0b582709203 0x24160e381cb05bd)) (q (w 0x241e246812d0a09 0x1152484c15104cd 0x12ac3c0490b8872 0x16141e5857e921b) (w 0x244603181ae921f 0x244e231858f0a45 0xcdc199822f1155 0xce411c8300922b)))) (q (q (q (w 0x77c13649178666 0x24660f185d30b36 0x14c248dc4ab0891 0xc0c0e6491d8a1a) (w 0x2407f491f85fe 0x15c40e649218016 0x249626e84669247 0x249e21f84d908cd)) (q (w 0x24a607c844108d5 0x17ba495c0f9001d 0x1ac2496c30509be 0xa32358c06300ba) (w 0x1f1a497c0470092 0x149a498c55b0aba 0x143429749338b1e 0x24de106819a926b))) (q (q (w 0x46249cc1790a51 0x24bc49b493b807e 0x3dc235828d0516 0x24f61188336926f) (w 0x142249fc4ab0b91 0x250e25c89418832 0x141a4a2c5a70bc1 0x137428349478826)) (q (w 0xd7429a49498826 0x46400d81149297 0x9bc14d8900929b 0x8ec0e6490184e2) (w 0xccc19c82ff0606 0x25460c98288929f 0x206a4a9c93308c5 0x108c2c249558956))))))) (q (q (q (q (q (q (w 0x256617f81cc92af 0x9d24adc3050511 0x1cba4aec01b003a 0x145a4afc53d0a72) (w 0x15142e949618a7e 0x1f7610387dc92c7 0x1f724b2c0410a61 0xce4137827504aa)) (q (w 0x25a6065845492cf 0x9c24b5c59f04d9 0x10e44b4496d8b3e 0x25c610585ec92df) (w 0x1a4b9c3cb0a11 0x137c23646078c0e 0x25de11888aa92eb 0xce419b83031155))) (q (q (w 0x25ee1b1846292f3 0xc3a4bec3630a51 0x158c0cd430f8536 0x25fe2f682890ad6) (w 0x1f924c0c4230b0d 0x84414447e58616 0x16cc18585ed1307 0x1d54106828c930b)) (q (w 0x16dc0e6898784a6 0x12c1ae845e9313 0x1d544c3830e9317 0x22de45b8270861f) (w 0xa3a4c6c4df08d1 0x1f943aa498f840a 0x264e2d285d69323 0xc3e129830f04dd)))) (q (q (q (w 0x25524cac1e70bb1 0xc143aa4955855a 0x94c4c28840932f 0x266643585ec930b) (w 0x3424cdc4230751 0xa224cec00d0012 0x12dc229499f808a 0xb6416881cc9343)) (q (w 0x269628685169347 0x269e0e381cb05c1 0x26a64d1820b119d 0x14b24d5c59b0bd9) (w 0x263c19b49ad8a1a 0x7c22a498f8606 0x26c62d385e2935f 0x21aa4cdc37d1335))) (q (q (w 0x26ce2f885ef0ad6 0x253a4dac2c50e99 0xce24bbc97912ee 0x145a4bcc2d50476) (w 0x26e62e889b78b2e 0x259e16b89670665 0x2462021c043041d 0x13441f3420f85b6)) (q (w 0x1f0e12387c287cf 0x1a301c603000d 0x180400345f98bf2 0x180631b81c4800f) (w 0x71231bc6390389 0x192412841c58c7a 0x94632582508c73 0xeba31ec669075d))))) (q (q (q (q (w 0x19bc1d746498cd6 0x19a633883ae8c97 0x10da1d7c673075d 0x19f421b466b8cf6) (w 0x19be343850a886f 0x142a338c68b0a15 0x1a1428546738d12 0x19ee35285b08a17)) (q (w 0x19322d8c69f0b61 0x1a84309464d8d42 0x18ae350862a8c27 0x180232fc6a10cbd) (w 0x1a8431e46018d42 0x142e350850a8c7b 0x17e22d8c6a10b61 0x1a8c31b45f98d46))) (q (q (w 0x192635186488c6f 0x18ba312c69d0c49 0x1a7432c462f8d3a 0x198e34e86628cb3) (w 0x19aa31cc69d0c71 0x1a74337466b8d3a 0x1e34b80068cdf 0x192a0e2c6970389)) (q (w 0x1a0c32d464b8d2e 0x199634186648cb7 0x1a0233cc6830cf1 0x1a0c301467d8d06) (w 0x19a634186688c07 0x18a2329c6550ca5 0x195431a46298caa 0x183632a860c8c6b)))) (q (q (q (w 0x99232ac3271351 0x25842e546818b22 0x1a16038899a8d07 0x1a1e1258249107d) (w 0x1a26133826302aa 0xeaa345c42311dd 0xb7234bc42306a6 0x17442c385b7046e)) (q (w 0x15f234ec5450bb2 0xeda34fc547083e 0x1752350c4db09c2 0xb7c13746a383d6) (w 0x1a962cd85bb116e 0x24660b1825704e1 0x3a4b0c7e50515 0xd8c382499b8192))) (q (q (w 0x158c2bf49a98e02 0x17bc10a830c9377 0x17f2186c5b31072 0x1184232843506ca) (w 0x26fe079800e937b 0x2706129816104e1 0x14024e1c18d001d 0xc1c19b49c58826)) (q (w 0x256232ac9a30caa 0xce4199822f0472 0x271e181833692b3 0x178a32ac6550665) (w 0x9413649c98ab2 0x10c4217883c9397 0x1ff63fe8262939b 0x17642ea81e30fb5)))))) (q (q (q (q (q (w 0x5d40bd883e83c7 0x273e2d985ee8fb7 0x274611c822f0399 0xcba4e9c0db0bf9) (w 0x131c3f849d585c6 0x27662cc846a93af 0x276e07680070c31 0x9fa4eec3c30899)) (q (w 0x278606d89df849e 0x111a4f1c12d111d 0x131c27b49e5891e 0x27a60c281aa93cf) (w 0xbde17b81c305f5 0xbee36c83050dd1 0x9fa4f5c4e3076d 0x16dc2ea49ed8b26))) (q (q (w 0x279e24989e693df 0x149a4f8c3d10129 0xddc1d149f382f2 0x27de25d87b293eb) (w 0xa024fcc58d04f9 0x123422449fb82ee 0x274e06f89d293fb 0x13ea4ffc0630211)) (q (w 0x7143284a01893a 0xa4c17cc2f91407 0x281e2d585c8940b 0x3ec4954a098572) (w 0x7d40fb85e29257 0x7d40fb85e69417 0x7cc4fc8a0a941b 0x180432149f983ea)))) (q (q (q (w 0x19d2507c2290c87 0x284620486758c7a 0x284e12682ef04f9 0x20e250ac25304dd) (w 0xb544d94a178ac6 0x149a50cc3050662 0x74c2e54a1b8b22 0x287e1598a06943b)) (q (w 0x1d32510c0370a4d 0x15c0854a238ac6 0x289e16b8a14944b 0x1912510c0351441) (w 0xb8c13e46458bfa 0x28ae2b185849453 0x1752516c2d71131 0x1792517c2730b36))) (q (q (w 0x17c2518c2e70b5e 0xde42964a338ac6 0xe6251bc563146b 0xf842f04a3980c6) (w 0xc8251dc4cd09f2 0x18c0854a3d85ce 0x232e02788ca947f 0x2872056c0ad0891)) (q (w 0x10e43d64a1d83aa 0x290e0d182809483 0x1792522c4c30ead 0x16bc2f14a4785c6) (w 0x292e1e684be9493 0x15a441c4a4d88aa 0xb6c2a687b4949f 0x294e0b7829094a3))))) (q (q (q (q (w 0xefc3ad4a5581b2 0x77444a475b8776 0x29662d485c894af 0x18fa51ec2b31479) (w 0xc8a52dc21d0442 0x64c2974a5d85da 0x8ec4d94a5f8ace 0xcc250cc3051432)) (q (w 0x194417e4a618606 0x298e49584688ca3 0x11aa532c0c51021 0x11ba533c37b01f6) (w 0x10bc2234a698872 0x29b62db85d694d7 0x2662537c3011365 0x266611d82310602))) (q (q (w 0x243a538c1790359 0x29ce2b189990ac6 0x29d606c835d08d9 0xea253bc565076d) (w 0x16dc2e94a7986f2 0x29f62a685d294f7 0xe5a53fc1cd1082 0x131c3344a818676)) (q (w 0x10bc4f24a83899a 0x2a162ac85e693cb 0x13da543c3f70be5 0x101427d4a89893a) (w 0x2a2e25284f6880b 0x2a3611d82310399 0x11ba547ca510601 0x1c5a548c0d906ba)))) (q (q (q (w 0xdcc1db4a93893a 0x2a5e21c8786952b 0xea254cc2c30649 0xe8254dc06d084a) (w 0x115254ec3a9003e 0x272c1374a9f818a 0x2a860bc81aa9397 0x2a8e1bd80fb08d9)) (q (w 0x1dfa552c441001d 0x9ca553c54b0976 0x16944404aa9889e 0xd1432d868e9103) (w 0x5f413e4aab8a86 0x5fc1404aad85d2 0x18ec30189d3155f 0xf742914ab18c7e))) (q (q (w 0x88c1924ab387c2 0x2ad60c382888447 0x171a55bc4e308cd 0xfdc1c34ab9857e) (w 0x12d425783b69577 0x224e3008892957b 0x25255fc40709f1 0x25605280a70032)) (q (w 0x141a053c2eb0641 0xfd41c44ac1881a 0x2b16038800e9587 0x2b1e03e80c70235) (w 0x117a564c4fd0ba9 0x12dc22c4acb8986 0x354006808c959b 0x2b3e4a681150232)))))))) (q (q (q (q (q (q (q (w 0x271a32ac3050ca9 0x253c16889a3151a 0x2b462b18998929f 0x11ac26e8041070d) (w 0x14fc28c4ad388d2 0x259601f896495ab 0x45a56bc5470b0d 0x11a256cc28d007e)) (q (w 0x154c2ec4adb81ee 0x3dc3fa846a95bb 0x2b7e1fa83868feb 0x2b8e2358ae188d2) (w 0x25e4572c3010665 0x1bc429b86f695cf 0x45401e811a95d3 0x2bb61f2836e95d7))) (q (q (w 0x144a577c9330ea5 0x115a578c54902ce 0x14342894af38a1e 0x2bde286851095eb) (w 0x240a4c1c2151305 0x10e42354af9819a 0x2bf61a7845895f7 0x267e129899f0ea9)) (q (w 0x64c2b889ab12b5 0x2bfe022819a9357 0x2c0606e80e10c0d 0x26f633683af137a) (w 0x19b21f3c3e707d9 0x10e422843ed8c4a 0x17bc4c1886a9607 0x1be2582c7e50be2)))) (q (q (q (w 0x8140cd4b078f3a 0x1762585c28f1613 0x3ec57d4b0d896e 0xb0c50e8324961f) (w 0x2c4e21185069623 0x2c5623984790891 0x114a58bc50d0b45 0x238a58cc451004e)) (q (w 0x2c6e13a826f04ae 0x17c258ec1330209 0x108c2804b1f8ad6 0x2c8e1ba852c9643) (w 0x58c13a4b258ade 0x2ca62b185ea964f 0x17c2595c413076d 0x2cbe2b48b2d89c2))) (q (q (w 0x5b2598c3530745 0xde41d34b3383ce 0x16cc16c85d2966b 0x14344174b378aa6) (w 0x2cee20a85069673 0x2cf623483f508d5 0x115259fc4b90fbd 0x114a5a0c453079a)) (q (w 0x169c3dc4a4d949a 0x2d1625a84589687 0x2d1e233804708d1 0x11aa5a4c5450a25) (w 0x132c5a14b4b808a 0x2d3e1238788969b 0x2d1a5a8c43913ed 0x25cc2ec4b538b32))))) (q (q (q (q (w 0x2d560a3850292e7 0xe8a5abc1310641 0x2d6e20c8b598696 0x2fa5aec23f0b0d) (w 0x3c406082570882 0x1e143db83b696bf 0x29ee2a28a7a8f6f 0x1a5a5b0c2070b05)) (q (w 0x2d6c3db4b6380fa 0x1ede03880f506f6 0x1fda5adc43d1021 0xbac18f47f789b2) (w 0x136c2dc848a96cb 0xfc41f985f096cf 0x2dae5a3800e96d3 0x2cc25b6c34f0741))) (q (q (w 0x16642e84b3180fa 0xf1c1e5845116df 0x2dce175827e96e3 0x10fc5a34b75848e) (w 0x2de622087ac96ef 0x16125bdc2ad12c5 0x103c5b64b7d881e 0x15b42bf4b6d86e6)) (q (w 0x2e0609c832096ff 0x119a40cc0c91031 0x2da42c14b83870e 0x1f5606587d4970b) (w 0x6ba581c34f1605 0x10fc2344b8782de 0x14425c5c4c31713 0x2ccc2884b8d8b3a)))) (q (q (q (w 0xeaa599c59d0a2a 0x30c5ad4b8f8846 0x2e46038811896b7 0x3cc56c4b9381e6) (w 0x2e56182828e95b3 0x11425cbc0870755 0x12dc3bf4b99896e 0x2e760c7828c9737)) (q (w 0x1fd25cfc0cb04e1 0x13a23fac03f0082 0x3041384ba18766 0x21c08c4ba382c6) (w 0x293e2708a4e974b 0x28da5d3c163108d 0x1de41404a378a1a 0x11a41c18aa49753))) (q (q (w 0x9541364bab88da 0x8ac3df4bad82c6 0xfdc02083888f7f 0x14ca5d7c3a10756) (w 0xbc43e34bb18ac6 0x16dc3044bb385de 0x14440f2888a8c13 0x149c0fe8180976b)) (q (w 0x14343d54bb78a46 0x2eee09f86bc9773 0x1fda5dec49d115d 0xeda3fbc4b1087e) (w 0x233a5dfc40d0832 0xa6c0e64bc18fca 0x2f0e2ea85d103d6 0x6601080190369)))))) (q (q (q (q (q (w 0x2ada010c68704c5 0x169c4054687887e 0x2f1616485c8956f 0x91c12580170bf5) (w 0x24725e3c26304ce 0x3dc2364bc986f2 0x2f362aa85169797 0x172a3d9c4b50f65)) (q (w 0x2f3e164826103b6 0x39c140803908c5 0x2f4e1ee836e97a3 0x200617584cb1001) (w 0x16023ddc6490f75 0xc0c55a4bd5878e 0x2f6619d851897af 0x2f2a3e6c0fb0f99))) (q (q (w 0x58c5164bdb89be 0x63405c80fe97bb 0x24d60c9893497bf 0x118234ac6630d29) (w 0x17408547af8f5e 0x2f8e3fa811897c3 0x22ea5f2c5a104e1 0x10e44084be782ce)) (q (w 0x2fae2b188ce97d3 0x175a5f6c0cb164d 0x143451a4bef855a 0x2fc61e18394946b) (w 0x2fce2ac84c30be1 0x17cc5fac59908dd 0x2fe60a3833697ef 0x11ba5fdc2d50601)))) (q (q (q (w 0x10f45324bfd81b2 0x2ffe1678bac94cb 0x2322600c12f0215 0xc0449e4c03825a) (w 0x24f657389791156 0x2df2573c8350ac1 0x5940de4b7d8ad2 0x301e1a78bae980b)) (q (w 0x2122604c2590511 0x15ac4d14c0b86ba 0x303e1f88508981b 0x2182608c5ad0b29) (w 0x162c42448618996 0x2de2609ca3b07ba 0xfcc2bb4b7981e2 0x161a60ac57f0b0e))) (q (q (w 0x25ca60bc54b083e 0x109c28349738972 0x10e44d04c19828a 0x30762d285ee9837) (w 0x1dca5b8c3c916e1 0x16cc35247738966 0x34c00580d68d4b 0x35e12b8ba281a7)) (q (w 0x1d6a4d5c30b1355 0x56c516475b894e 0x123c24d83ae9747 0x28bc2cc8af2891f) (w 0x2ba2517c5d50bb2 0x20ec3634ae992be 0x19c42ca46b18d62 0x5ec02781ac9077))))) (q (q (q (q (w 0x307e071875895e7 0x1762610c6790d1d 0x31448c4c23879e 0x309e0318106984b) (w 0xf344594c2981c6 0x10d406e84629857 0x19141134c2d86c6 0x229645285248c8b)) (q (w 0x148a617c1f703ea 0x38c0834c3186c6 0x153416d85d89867 0x30de1b4883c986b) (w 0x30e6324867f09a9 0x30ee072824f0501 0x30f62538891088d 0x56261fc1d102b1))) (q (q (w 0x30408a4c418c46 0x51c08d4c4381e2 0x311e4b688dc988b 0x1b82624c0cb02c2) (w 0x58c0da4c4b91fe 0x313e06b800e989b 0x6246274c5180de 0x22ac6248c51189a)) (q (w 0x2fb65f682cf0f7e 0x14d2624c1370d51 0x303c28149239246 0x313626f846e981f) (w 0x88a21bc479086d 0xd407542238276 0x11b223cc27f04fa 0x11b2627c0450092)))) (q (q (q (w 0x249a628c03d0082 0x133c2f0492786f2 0x1ddc2f14c538b5a 0x3156333836e8eef) (w 0xeda62bc24904c5 0x1742210c421082a 0xef427b4c598aa6 0x11fc2744c5b89f2)) (q (w 0x317e3b5828c98bb 0x3186286818f0a5d 0x60631d862f0301 0x15f2631c4d10bcd) (w 0x296a632c54b0836 0x319e190832505ca 0xc02634c1391515 0xbc44274c6b966e))) (q (q (w 0x3e42344c6d82fa 0x15142c34c6f8882 0x308a639c42318e3 0x16d425e43cd879a) (w 0x233a611c5d30bb2 0x166c2e84c0d981a 0x31de0a3850898eb 0x3d46278c510f49)) (q (w 0x168407b828a8f4b 0x31e607b88fa989f 0x31ee268835f08bd 0x72e0e381cb05b9) (w 0x14c2328c1c50ca1 0x13143364c7d8706 0x7dc2af4c7f8992 0x25840c388549903))))))) (q (q (q (q (q (q (w 0x12ac4734c83851e 0x321e0638902990b 0x20f20f6c1ed0125 0x9c08d4c89867a) (w 0x1162645c35b003e 0xe8a646c3510192 0x323e1a884590036 0x324612380e304fd)) (q (w 0xe12649cc4b0ead 0x1242964c958082 0x198c1b74c978a5e 0x19bc33646638cda) (w 0x326e07b828c9933 0x327608c80b10235 0x13ea64fc179109d 0x5e40d74ca1893e))) (q (q (w 0xa2457f828a9947 0x32960648c4495ff 0x99a653c0c90235 0x1422654c853002e) (w 0x5445ec4cab8292 0x31563038c5497b3 0x2316148835d1189 0x32b614085931105)) (q (w 0x165247bc8f70a25 0x3942304caf886a 0x24ee022893a9963 0x32ce07880c3022d) (w 0x3a65ac0f70231 0x20f2059c0270166 0x22fc13e4cb787be 0x38c4f688829973)))) (q (q (q (w 0x32ee21c8b9893db 0x2c6625b84391631 0x32f631681d70c6d 0xc8a65fc45d0505) (w 0x286c4144cc1827e 0x181c3334cc382f2 0x17e43de4cc586da 0xb8c06c82908f7b)) (q (w 0x2bbe1b18aee998f 0x254e1b580e712a5 0x33262d484950b89 0x286e0bc8a1b04f9) (w 0x32e2665c0f7051d 0x18c0d84ccd8986 0x330c65f8cb8999f 0x2d2a65fc17905d6))) (q (q (w 0x1241c34b4b8092 0x334e2d385c699a3 0x112266ac0690231 0x274c31d4cd78856) (w 0x336e012816c99b3 0x9f266ec24904c1 0x284c5074cdf849a 0x13342ad85e09427)) (q (w 0x181c32e834699c3 0x29ae24a8a6a99c7 0x13ea33ac6750815 0x3396201839b0782) (w 0xe6a673c0ad13b5 0x5dc2fe4ce980c6 0x11cc2e241778c76 0xadc2e34ceb8b52))))) (q (q (q (q (w 0x11c1c24ced8b56 0x384009860699df 0x13ea678c10b01ba 0xc46564cf38936) (w 0x18b2656c0e30066 0xb8c1904cf58c6e 0x19e111806699ef 0x18fa67accf50305)) (q (w 0x30f267cc2ed05ce 0xf941d74cfb885a 0xe7e1cf851899fb 0x22f267fc4270b05) (w 0x16242924d01844a 0x34160bc8aee9a07 0x254a202c4a10809 0x804292495382fe))) (q (q (w 0x32408b4d0783f2 0x213c0d082609a13 0x164c42e41a1863e 0x3840834d0b8f12) (w 0xb0467c4d0d809e 0x5c0d84d0f864a 0x344e23b85949a23 0x42a68ac3e51289)) (q (w 0x32045244d178262 0x296268cccf909a2 0x1d5438c4d1b892a 0x1b6c16b82fb0f1e) (w 0x347e14b82509a3b 0x6b40d881f30309 0x28b401280d09a43 0x13c0834a27944e)))) (q (q (q (w 0x118c06c8d1c9a47 0x6b2692c3e309a2 0x7041284d278072 0x34842ca8d2982b2) (w 0x26f4316862708ee 0x180c338806306be 0x38c58085f50bf2 0xf0422f80e101ba)) (q (w 0x34b60988a249a57 0x34aa697c3630bea 0x117c12f8d2f1a5a 0xf0407080dd085a) (w 0x34be2d585c69a5b 0x11242258d2d0db5 0x612696c759085a 0x30fc0ac81af037e))) (q (q (w 0xbf418e4d319a42 0x5640e081bf03ae 0xb5c19c41bf987e 0x6c4096821b05fb) (w 0xc760098017144a 0x38406e83630bea 0x112c1e0845f0eb2 0x34aa699c42d0892)) (q (w 0x1d6412f8d33063a 0xc7621684490896 0x1b9a695c6351a41 0x34b418e8d33921a) (w 0x28e41ef83ae863b 0x117406e8b010bea 0x289409886da9a5b 0x2c5468683c11a5a)))))) (q (q (q (q (q (w 0xc7421684490896 0x34de17e86e69a6b 0x4b410d8d351236 0x4c00b8a250362) (w 0x343418e8b151a5a 0x10b4224844b0782 0x18c02b88529a6b 0x34d4231810707c6)) (q (w 0x11242258b150782 0x178a18ec31d085a 0x178a69ac5af0a42 0x19ec2ca4d3985d6) (w 0x18b43138d308cf7 0x6ba69dc5f90c06 0x17d261fc1ad187e 0x214a69ec013071a))) (q (q (w 0x41c1f18013071a 0xc7436a4d3f88c6 0x1d6458a8d3e863b 0x10b4224844b0782) (w 0x296c68783229a83 0xaf41334d0f9462 0xd7c24b89bc9a87 0x3742fa842d08be)) (q (w 0x112c1e0875901c2 0x99a6a2c42d0892 0x352636b8d478252 0x352e4a283e50f8d) (w 0x35226a6c3690f8d 0x2894224844b002e 0x351618e842d1a8a 0x2c546868d2d1a7d)))) (q (q (q (w 0x10b4224844b0782 0x180c1284d2d9a8a 0xc7618e86d69a7f 0xfa431685231a41) (w 0x6c40f987c70c6e 0x164412481d3035a 0x6c418e826504ce 0x41c1e0801708ba)) (q (w 0x11242258b151866 0x3514696800100ae 0xd7c1d7431d885a 0x38406e8b010bea) (w 0x179c23b8cfc9a5b 0x33f63018cf90bca 0x25143ab82011a95 0xc7618e86d49a8b))) (q (q (w 0x16526a4c4230741 0x11dc629836f0a3a 0x4d40324d4b875a 0x214c1b48d0f1a62) (w 0x197c314860d1a96 0x195c32e865b0c56 0xf042fa83450156 0x34c2687c45f006e)) (q (w 0x18f433686230c5e 0x181c0728d309a9f 0xd8c1d786290c6a 0xeda6a8c35f071a) (w 0x9e461f4d5389b6 0x18d46984d558b2a 0x355e28586710c46 0x2ac1c683630b2a))))) (q (q (q (q (w 0xdc3dc85fb1a1e 0x3946874d5988be 0x117c01b83c10bea 0xf046ac84771aa2) (w 0x1d6436d845f006e 0x94c1464d0f885a 0x14ca6acc16f1aa3 0x9ec0bc8723150a)) (q (w 0x36437f8d590e16 0x5bc216845f06ba 0x6146a58d4c950b 0x18dc316863b0c72) (w 0x32fc57685e6830b 0x296c332818505d6 0x7cc5428a310442 0x4c00b81b1035a))) (q (q (w 0xf0468780030682 0x1d64216845f006e 0xda424b8852830b 0x70c4f446398782) (w 0x89409a85b1037e 0x19cc1d680650b2a 0x10b431c836f1a62 0x17d4072865b0156)) (q (w 0x197c315864d006e 0x197430686290cae 0x353a032c3c1068a 0x2ac6ab859508ee) (w 0x11dc6aa41bf9a76 0xebc306c6710c4e 0x6fc07286070c06 0x1941af838d06c6)))) (q (q (q (w 0xdc1e0842d0db6 0x147c695867080cb 0x18140744639835a 0x1eec1b48d210c66) (w 0x19ca32fc037092e 0x11dc1b785950cca 0x352439947bb875a 0x1e4c6a4873093d3)) (q (w 0x2ec43a349e993d2 0x197c0bc89e90e96 0x4c00b81ad02de 0x1d6403280030682) (w 0xd741e0833b091a 0x1960c2842d08be 0x17d20c2c2b31a5d 0x34f41b181791086))) (q (q (w 0xd041af883c8cbf 0x112c48680649087 0x19618e842d0892 0x1654314851f187d) (w 0xd1405584770cba 0xdc1e085f510a6 0x22ac4c7871693d3 0x2a160a3833905ae)) (q (w 0x1d24576c2d70f89 0x1fa41a44a85950a 0x86c54287030e02 0x27a4381c0170362) (w 0xc4c3ac848d01b2 0x10b422f836906c6 0x165428e8c5293d3 0x34f442980ab08ee))))))))) (q (q (q (q (q (q (q (q (w 0xd8c1b489e90026 0x10b422f80370782 0x18a469844778eb2 0xd1432b865d0c56) (w 0x6fa32ec3130e06 0x10b432e834106be 0xdc1e0848d01b2 0x1b5c3e986e6837f)) (q (w 0x195c28585950b4a 0xe3469e83450156 0x123423b81bf0026 0x10b422f80370782) (w 0xf9463141bf8eb2 0x9ec13c87bb0cc6 0x34f42fa8017035a 0xf0401b80e50cbe))) (q (q (w 0x181c301860c88ef 0x34f421683411086 0xf0401b80e50cbe 0x117c0df84770a17) (w 0x1b5a0dfc759085a 0x123406c86e71a3a 0x51c69b44778626 0x1d243ce874a8c1b)) (q (w 0x6c410d86d70c1a 0x142c69e85f5002e 0x12340df847701ca 0x10b422f80370782) (w 0x2fec19b41bf8eb2 0x24340df44778672 0x112c18e86bd00ca 0x33f2032c42d0892)))) (q (q (q (w 0x5d43e341bf8c0e 0x4c688450b86d2 0x1976182828a8c1b 0x10b4224849f00c9) (w 0x197e0cb853080cb 0x1c0e2d28a470515 0x1c5a3ddc91f0515 0x51435449e99aa2)) (q (w 0x248e2868922948f 0x17ea542c7570dcd 0x1d64216845f006e 0x314e18e86bc9763) (w 0x99a631c14705f9 0x99a67ec1530576 0xeba687c15303a6 0x179c2f283e50b5a))) (q (q (w 0x34760ea81b09a23 0x1da442182ef0fe1 0x3943e081530bea 0x1d6422f8037048e) (w 0x10b4224844b0782 0x34ae15687c48fe3 0x160a697c15504ce 0x5543f84d378a8a)) (q (w 0x34ac13147f18f82 0x11242468bb10496 0x11242468d2f085a 0x3482695c7f1085a) (w 0x1da2697c38d06c6 0x34aa3b4c24702a6 0x3512695c065063a 0x98c3738495056e))))) (q (q (q (q (w 0x112c1e0845f0496 0x142a69dc42d0892 0x18ec3178d21092e 0x924285c1f31a1e) (w 0x4c13281ad0362 0x1d6422f803702aa 0x10b4224844b0782 0x9940a98d3a9a1f)) (q (w 0x1fc46878bb10496 0x1fc618e8d2b00ca 0x178468f83e50cd1 0x17925d8c58d117e) (w 0x1c622d7c5af0526 0x158c4d64d0f8f26 0x34ee69785f49a57 0x5542fa84971085))) (q (q (w 0x18b469d4d458782 0x112422583c10bf2 0x1d64216845f006e 0x6b428581b09a77) (w 0x9941248d3b0026 0x112422583c11a8a 0x1d64216845f006e 0xd7c1b18c988a17)) (q (w 0x3264334867a9933 0x19cc2ca435f86be 0x195c32d83690b62 0xad41af834510a6) (w 0x92c131891b092e 0x112c1e0850b0006 0x194216845f0892 0x1254336435f8fe2)))) (q (q (q (w 0x151428c450b894e 0x19ee15b8cdc8b63 0x1fc63908d490e35 0x3376129898504dd) (w 0xf0442186731a25 0x10b412384490896 0xf042fa4d1386c6 0x1f022fac4490896)) (q (w 0x344c2fa4d3b82aa 0x39c69d8603085a 0xf0c2e54d1381ca 0x9f414c85949a8b) (w 0x352e2c685c48533 0x1d6422f8d1300c9 0x26e2032c42d06be 0x15143e282ad1212))) (q (q (w 0xcf41b2884286bf 0x24260198d269087 0x6b250bca170dc9 0x24242318035005e) (w 0xcec1af86e69213 0x10b4224844b091a 0x349e18289ce9a27 0xe623edc7db0a49)) (q (w 0x2fbc1314d4d80a6 0x54c163826697df 0x2be07280ae9a9f 0x5e464f85df0a51) (w 0x20ee2ee883a9aab 0x355e28685630a5d 0x344a6acc3050bdd 0x34c2689c42d1236)))))) (q (q (q (q (q (w 0x2ac231897b071a 0x118a698c3450c0e 0x185407484d51a6a 0x18cc69086490cfe) (w 0x8a269ac1ad0cd2 0x13c404b8321013e 0x70c14a8d3509de 0x94468f81b10382)) (q (w 0xc00b8013002a 0x18cc32386571a62 0x19a431e83af0c4e 0x112422583c1162a) (w 0x18c46904015885a 0x17ec30c80170026 0x118c29180ab01d2 0x164400a83e307d2))) (q (q (w 0x34a200ac42d0896 0xf7c6a640978c4e 0x196c334834507c6 0x140008909012e) (w 0x112c58a83c1002a 0x19418e842d0892 0xf0461c40059a26 0x1dc44c48718802b)) (q (w 0x1b9c06c8793186a 0x541f184630dae 0x72c3044015891a 0x1e342ec85d11372) (w 0x262469788fc812f 0x30d43b889b902a2 0x123404fc33b0a8a 0xcec24680970db2)))) (q (q (q (w 0x19a431988530626 0x33e452440978782 0x118c1108a5b0a42 0x3a469081b1035a) (w 0x18cc00180170026 0x70c68980968387 0x10b433486490c2a 0xf0418e806509a2)) (q (w 0x2c5468980150dce 0x10b4224844b00ca 0x25e32d8626802b 0xe6461f81c3868a) (w 0xf7c231802f006a 0x118a114c00107c6 0xd940298c3f006a 0x8a433488530c4e))) (q (q (w 0x2bb438542298002 0x18cc42986d7013e 0x12341e082290cd2 0x10b42258b150892) (w 0x16542d287d2813f 0xd7431c87f10dae 0xd0400980e908c6 0xcec04f8003002e)) (q (w 0xf0411486490c2a 0x112c58a8449091a 0x8a400a86e7085a 0x112c58a84490782) (w 0xc740328d13000a 0x34943734005885a 0x8a400a80050dae 0x112c58a848d0782))))) (q (q (q (q (w 0x344c032842d0892 0x20144c8400591ea 0x1d441298903116e 0x5638386d10e2e) (w 0x1c2437e8d270dfd 0x3a62cb8510813f 0x20e2128c5dd0b29 0x1442304c8410ae2)) (q (w 0x1e4c3a7850d0a8a 0x30e41f183e91272 0x18e607289de8c63 0x6c41108d1914b5) (w 0x1a6430380170026 0x13441148669075e 0x18c41758cbf0c72 0x182439146318676))) (q (q (w 0x24e4374879d0f1e 0x130c61c83e307d2 0x93c12886388c13 0xdbc13c846284a3) (w 0x5c1a08013035a 0x19cc12885950c0e 0x6b2128c4d1085a 0x30ec30380170026)) (q (w 0x9442d2877084f3 0xebc330827902f2 0x10b411486690c92 0x1b5c318860909a2) (w 0x112c1e0848d162a 0x8a6373842d0892 0x94659b8301139d 0x17c213cc55302d9)))) (q (q (q (w 0x149c2ac85911452 0xc32304c1791272 0x12c41db430d85a6 0x8a400246318972) (w 0x355a002c0651a26 0x1e7436b406582de 0x67c2e080048453 0xa661268298800b)) (q (w 0x1af2002c8f50009 0x14699463d8c22 0x191e174863e800b 0x1c1e0fe81f91361) (w 0x2c123c6ca190d85 0x2f423f8c2530f3e 0x22ac5724853848e 0x11de23b822b046a))) (q (q (w 0xc0247ec087171d 0x24261998339046a 0x14624c4c0050da9 0x26ca4c8c15f0a92) (w 0x2a3c1f549df8fca 0xc043df83369493 0x242648482d905a2 0x1efa524c2d71491)) (q (w 0x1efa17ec2fd17fe 0x2a3e19c833305fe 0xb444d187bf138d 0x1f2c2f949c7951e) (w 0xa223e5c59b04aa 0x73412c82ab17be 0x28845db4ae59906 0x2c1615f85ca95db))))))) (q (q (q (q (q (q (w 0x60a59bc58d04c1 0xaec31f4bb78a3e 0x2cdc2e44bd1855e 0x30ee2ac85f097bf) (w 0x1af2689c1631131 0x12a461c83e3110a 0x23d43c084730db2 0x1b9c186878e910b)) (q (w 0x1bba68cc147061b 0x1e7436d4b07960e 0x347c23b87249a3f 0xc3223bc005160e) (w 0x1b8c68c84770626 0x1e0424684c30956 0x6ea186c88511ea 0xacc19044778482))) (q (q (w 0x2c1e47a86e2910b 0x1b9a68cc7e51569 0x130c186890d0fe2 0xc3636b8781091a) (w 0x16cc2f7830b1785 0x1f6607987d88fe3 0x347e11682370399 0x1b6a690c0e31a81)) (q (w 0x1b643738d259a4e 0x23c10f88bc9a53 0x47409581d90042 0x5c2fe860f0c3e) (w 0xaf40988c5704ce 0x118c07080dd1a52 0x1af42258c3907c6 0x13b423984c3085a)))) (q (q (q (w 0x12a4255830d160e 0x2ee4391408f8f02 0x183e5d2871a843f 0xcdc4d3823510d5) (w 0x187e1828a8f1ab2 0x130c39287f10e15 0x51c3c084ab091a 0x285a047c08f160e)) (q (w 0x30e41f183e90a46 0x164427684c30dce 0x2c1c239808f0f12 0x1e0425484ab061a) (w 0x1c2c4848716811f 0x1bb469386ee942f 0x187c3924d298df2 0x146948a170fe2))) (q (q (w 0xc3412f848d0986 0x23e04787810956 0x1b9230fcd0f0e2d 0x118c29180d9173a) (w 0x187c61c83e307d2 0x1e2412285911312 0x10b425584a9011e 0xc343c08473091a)) (q (w 0x1652047cb0709da 0x2bc45c4523976e 0x112c00b8127058e 0x214c12387c104c6) (w 0x14216830d011e 0x1d62047c6e90f02 0x8d457240af81b2 0x49e18283310456))))) (q (q (q (q (w 0x139a186cc1f0d79 0x187e4e788cf07f6 0x17d23f8c7e51905 0x82c4204ae5802e) (w 0x106c63285d30b0e 0x1e7c3734bb78a96 0x36425586d90fe2 0x1e042468c530eb2)) (q (w 0x23c18686d7011e 0x261c5e187548f3f 0x1be43ac85b301b2 0x5260fc0050dda) (w 0x26fc38b40158206 0x5466e86d8937f 0x27a200ac79f121a 0x262a4e1c7171386))) (q (q (w 0x1bc0c481b50412 0x1e3c1358841001e 0x5406080c71386 0x10b460f875901b2) (w 0x1e7c4868781091a 0x125c4214015811e 0x21c1d342098dba 0x112c19d82091317)) (q (w 0x39422f835d0daa 0x1421680150eb2 0x563c0808f0f3e 0x125c21688430895) (w 0x5600a86d68413 0x1e7e00b88430be9 0x98c133844b0496 0x9924e1cd1b085a)))) (q (q (q (w 0xa2a4f4c44b15ca 0x2b9606c86db05f6 0x2b94104824513d1 0x10b4224803701ba) (w 0x16cc16c812695cb 0x1fc457286c50da2 0x243406c845b0db2 0x54629808f0eb2)) (q (w 0xc34047842d08be 0xafc4e14127811e 0x2ee43a649c3806e 0x63c29286e495cb) (w 0x2f04148855902de 0x154c2c882450fca 0x2ee437249e993d2 0x1dfc4f48363183f))) (q (q (w 0xd7406c8c530dce 0x123422f89c3006e 0x1d6406e842d0892 0x5409386bd0db2) (w 0x49e047830d011e 0x8d61828235066d 0x1bb437c81470ca9 0x123462c46558dde)) (q (w 0x2bc3f889c38892 0x51c38587250b66 0x2be0028655085a 0x8d439285b31385) (w 0x285c3ac80d90fe2 0x142168655015e 0x5c0eb88b8815f 0x3943e082630896)))))) (q (q (q (q (q (w 0x2bc12388530eb2 0x23c002842d121a 0x2be0938b07002a 0x125c125879f04cd) (w 0x112401b8789057a 0x1cc2093c42d0896 0x2b9438b4235974a 0x1d64093845e8cab)) (q (w 0x54057842d011e 0x263c4d140158dd2 0x94c5ce408f951e 0x2e742cf87aa815f) (w 0x1e7e0fc8182824f 0x1eae24a8c990b29 0x255a4c7c76d0db1 0x263a4e1c23f175e))) (q (q (w 0x4b431e86e717ba 0x27a417e86e693d3 0x1b6c4c488f5121a 0xbc429142fd8dae) (w 0x148e13f82810bba 0xa5c2ca851d0ce5 0x6d2339c5a70bc2 0x111a4f4c18900de)) (q (w 0x19941a1836f0412 0x18b431986490bf2 0x14840fe80390306 0x10b423187770506) (w 0x1dde1a0844a8413 0x112a50bc3411911 0x18b432485f90686 0xf9429081fd0306)))) (q (q (q (w 0x3942f38cb90b5a 0xdc00282eb0f72 0x543ac842d08be 0x26245d386d88687) (w 0x133c00282088c5b 0x54175863909a2 0x4c467881048413 0x1e041e083af0d7a)) (q (w 0x10b422584d1099e 0x6d2547c2fd002a 0x1f640c68841040e 0x3c0b18d1300de) (w 0x1f6606380c10dce 0x1c5c572c1630b61 0x10b4225833b0fb2 0x1b8c47e86dc8fb3))) (q (q (w 0x18b448687d891fb 0x1f66547862d9312 0x18e42168a170895 0x39c17e801505d6) (w 0x112c19d88fc8c73 0x2a3c3ec82090c72 0x10b426584cf09a2 0x8264c4801505fa)) (q (w 0x18e621685a70f55 0x1eae36180af0d9d 0x2c0469f86711821 0x1fbc06e83411086) (w 0x28c44c483630f56 0x10b422f803701b2 0x5417e82090eb2 0x2ac5d846718c5a))))) (q (q (q (q (w 0x1254331851d0b2a 0x251467d83e50f02 0x10b422f80370b4e 0x2102331c0150eb2) (w 0x345c35e47ab8fc6 0x19c68b47d98026 0x6fc2fd860b0582 0x10b422f80370bf2)) (q (w 0x19c31687d880cf 0x1d6433887810782 0x1400a82fd0412 0x2b9436840678fde) (w 0x1d644c4806701ba 0x19c4331833b0c5a 0x8241a187ef0412 0x307a033c6d705fa))) (q (q (w 0x6fe231897b06ba 0xc7a104c1db04c1 0x141217ec5e31902 0x102c1cc43438826) (w 0x118c095802f026a 0x285c421811d03b2 0x99c125824902ae 0x1421682bd0f12)) (q (w 0x192433b84cb00ce 0xebc314864b0c42 0x5426884cf0782 0xaf4654411d8682) (w 0x23c06c81be8257 0x10b408e86db0c22 0x5425586e70996 0x6fe505831e823b)))) (q (q (q (w 0x4745aa812b0db5 0x130c033848d0782 0x1fbc00a84d1099e 0x5426586e30f02) (w 0x210c1258638823b 0x47608e86d88257 0x99c0ed801702ad 0x42a0ecc2bf0b8e)) (q (w 0x2c0400980171a8e 0xf041d780671a82 0x1af400a84d1099e 0x1e0408e840b8fde) (w 0xbca08ec0050daa 0x1894327867303b2 0x125428586490cd2 0x112c10085a719f6))) (q (q (w 0x10b422f894507ca 0x1421687570892 0x76608e8067002a 0x183a179c147011d) (w 0x2f1a11ac235011e 0xdc081850b857a 0x1b6a2fdc42d08be 0x3641b1865505e6)) (q (w 0x262c38d42f386ba 0x17ec1798235028e 0x1d6406c845f06ba 0x76408e8067085a) (w 0x3a211ac7ef0676 0x142a074c7710a8a 0xdc1e084971a5a 0x1d64216845f0682)))))))) (q (q (q (q (q (q (q (w 0x99a179c067023a 0x17d40858017062e 0xf0421680dd1a7a 0x1e2428588bf006e) (w 0x19c00a82f3006e 0x4743ac842d08be 0x23c4de863c8beb 0xd8c32a821f092e)) (q (w 0x13b41e0834118f6 0x10b422f835d01b2 0x42c09786ae843f 0x1c6c1d3804d010a) (w 0x117c1ae833b0d8a 0x8fc6394497885a 0xe9a2fdc6d10d8e 0x1b74096810b009a))) (q (q (w 0x125c2fd86e7011e 0x117c1ae80d90676 0x18dc466408f885a 0x17d410f808e892f) (w 0x76408e80150eb2 0x1b42047c2350fde 0x1f8409341d981d2 0x8d6037800e843f)) (q (w 0x1b8a2fac9a30f89 0x1e0436c808f093e 0x17ee2078576811f 0xbce21682f30895) (w 0x33ec22584950255 0x1be2095c42d0b4e 0x1bbc0a3812b129e 0x314c033801505e6)))) (q (q (q (w 0x23c216845f0dda 0x112a095c11d000a 0xdc18e80670a16 0x4743ac842d08be) (w 0x51c1a4411d811e 0x4ac378811d0dde 0x140478c53091a 0x55a08ec42d0892)) (q (w 0x217437a412b83ae 0x14047842d023a 0x9fc31a883a811f 0x10b422e83630a46) (w 0xef41ca411d848e 0x181c50b83af05e7 0x474231877701ca 0x23c2168853000a))) (q (q (w 0x5426884cf00ce 0x165428f836e823b 0x9fc31985dd0cca 0x134422e85230502) (w 0xf0400b883c863b 0x118c072844b04ca 0x133c268811d063a 0x10b44298247000a)) (q (w 0x160478067002a 0x17f431d82f11a21 0x16bc00b81d70c0e 0x112c1e08bc704ca) (w 0x1442b875901ca 0x10b442982470206 0x160478067002a 0x23c002840b0619))))) (q (q (q (q (w 0x22aa002c42d0892 0x3cc068401597ae 0x52033c0b10012 0x32540dd401584a6) (w 0x3461c483a4811f 0x11da072c15f1175 0x159c297411d810a 0xc762138508861b)) (q (w 0x8b41d2c56d0b05 0x7321dec8410b9e 0x21045d6896b1176 0x102e0dc81bd040a) (w 0x8d223bc1310209 0x1274224423580f6 0x8d40b1840a8a17 0x9c44e40d781ae))) (q (q (w 0x73211ac5150a26 0x7f42f1440b83e2 0x151c1a585188a47 0x17762868b488b5f) (w 0xf4c305c47f0979 0x2c9c4b582348c1f 0xfdc68f808e8c43 0x2e7409382590ed6)) (q (w 0xbb40df408f831e 0xafc4518ab8824f 0x18b60288106837f 0xe12319c5590a65) (w 0x5c3fe46358ade 0x192e24e882c8c73 0x672327c92f001d 0x12543e34655840a)))) (q (q (q (w 0xab44ea4663894e 0x19ce0fc8a048ce3 0x161a33bc41f0a11 0xdac61b46f98836) (w 0x1d660bf883e86d7 0x55a319c35d0c65 0x1dde13182650576 0xeda3ecc3f3076d)) (q (w 0xb9432345578aae 0x1dc42cb8b488c8f 0x20b620f83b68fc3 0x44133483b8826) (w 0x60e65e8182907b 0x117a3b4c1550ed1 0x81c0f148439aaa 0x17ba429c3390666))) (q (q (w 0xb5c36b485798d6 0x22ee09e8be0913b 0xd74466c16f1239 0xa2443e8afe91fb) (w 0x26266a78688925f 0xf324c5c5650b09 0xa4445835b05b2 0x14342a285110a26)) (q (w 0x222e10285328053 0x9e628882790a29 0x27561a9816b0a29 0x258c2bf85b514ed) (w 0xedc2078586951f 0x14442da8a8d0696 0x268c2b387fa95cb 0x2c9e53d8a8c960f)))))) (q (q (q (q (q (w 0x6ec043810f011d 0x1efc0dd4ba7831e 0x29ec2cb8ae4975b 0x233a572c54512c6) (w 0x233e63589a30ae2 0x1ed25d8c1630bb9 0x8fc583460f8c1e 0x2f1e57286c6960f)) (q (w 0xa225ebcae50db9 0x15443da4c11923e 0x30de0968104983f 0x1d82629c4a90891) (w 0x3a2095c7c10256 0x10b43f7833b13fa 0x27f60f889888fdf 0x31662bf85671345))) (q (q (w 0x2a3a310c1630c41 0x14440f281df079a 0x1514286851311ee 0x2a3e0cf85390e46) (w 0x347c14e829b0511 0x212e1a5884a98cb 0x15f24c5c40f1315 0x7341db8567081e)) (q (w 0x15144b18a7b0b6a 0x15fc1ce888a98d7 0x31ac42085670afa 0x14345f385110696) (w 0x14f429c871b0e46 0x15340e6488b8a8a 0x165c2db8a5f0bb2 0x7842bf4be78baa)))) (q (q (q (w 0x15945914c6b8a9a 0x31ee102857e9647 0x31ea640c56d0af9 0x5bc3194c7b8422) (w 0x320e3018bd08c67 0x32262e8859711ed 0x9823e1c7c304c1 0x18c68b4c998ed2)) (q (w 0x32f614d82dc9953 0x24d266ec1e50a2d 0x54c13045718ae2 0x33c602981ae926b) (w 0x7b24f8c02313e1 0x94c64341ed87ae 0x321e29c8ca287af 0x1c0a617c17d185d))) (q (q (w 0x222c54747038b36 0x2a3e0198d3c9117 0xc92642c2cb1909 0xd2c1db4ca38272) (w 0x82e10581cc99f7 0x1132687c1e70ba5 0x58c5a44d118252 0x346e31887929a2f)) (q (w 0x15f2694c05f0215 0x166c1484d2d975e 0x23c1fb8cee9a5f 0x157a047cc611772) (w 0x159c42046958d2a 0xd6c20f83cd0afa 0x143457a851102d6 0x4e427b4bb98a8a))))) (q (q (q (q (w 0x34c60aa826499df 0x29a699c8050231 0x5e41404d358272 0x81c23f85f09a7b) (w 0x15145db857f097a 0x258c420856b0ee2 0x14e43a34bb78b66 0x14e43a74d3f8dea)) (q (w 0x31ac2e94d418df6 0x2fac2b187e50a9a 0xc5c4514c6b8b66 0x32e431985e69147) (w 0xeda6a3c4cb1092 0xe744434b239646 0x21042b5857c873b 0x16cc5db89630846))) (q (q (w 0x31ec18648878a8a 0x35362cf828a976f 0x2ed62868bb515e9 0x179a6aac37d001d) (w 0x167c2ac829105c6 0xd7406c85310a66 0x356e265884908c2 0x2bd46ab81b31375)) (q (w 0x87c04741b38a8a 0x21dc2c3408f900a 0xeda43bc3250436 0x26ee25884b9149e) (w 0x27be42089ef0399 0x992527c5970ba9 0x3740824d5d8496 0x358607081049abf)))) (q (q (q (w 0x19a45e9847508bd 0x1fbc36f44758cca 0x9e40128acc97a7 0x9e6286834f105e) (w 0x358e2a28bb50f89 0x1e3a6b2c4bb076d 0x10942c24d67919e 0x268c2b385849ad3)) (q (w 0x237401284589ad7 0x8bc0f14d6d86b2 0x20e4374422f866a 0x1b7c25984bb14ee) (w 0x123443084f70986 0x69c13348618fde 0x132c38141a7864a 0x69c1568be68e07))) (q (q (w 0x218636b810b10c2 0x42c6b7c2bd034d 0x1dfa430c8610dfa 0x1b52351c5b30d46) (w 0x132c3d4477f90c2 0x1b6c28d85c109ee 0x146c2e087a890c3 0x90c6b58be68f53)) (q (w 0x132c27c83ff0d52 0x123436d88bb0f52 0x1dfe36a877f10c2 0x1ea615689fd1345) (w 0x1dfe099877f0db1 0xa42430cc1309f1 0x98c48f8193048a 0x27f615682d91346))))))) (q (q (q (q (q (q (w 0x1c823bfc77f0d79 0x225a6b5c4b71ade 0x16642cd828d0aa6 0x293c2ea85d9112f) (w 0x35ac36d81a7055a 0x42c06c87ef0dbe 0x35ae2a98b0c834f 0x1b5c3bf81a70da9)) (q (w 0x17520d3c1050db2 0x12dc5868a4f112e 0xc7c10e8020912f 0x9140aa828b05c6) (w 0x225c156826304ce 0x1b7c36d8cfd0dc6 0x3643f78d0d0efe 0x9e436e48978dae))) (q (q (w 0x3152527c0630dc6 0x92c3bc846307c6 0x293c5e944638b26 0x1b5444b81070efe) (w 0x1de4098870a8ef3 0x64c69741a7834e 0x78e19a85d503c6 0x78a3bcc77f0dc5)) (q (w 0x35ac0e641e393fa 0x78c18182ff1346 0x8ba0f1c4b701b2 0x9e4358422f896e) (w 0x225e2a9891e84f3 0xab45868279045e 0x18c02b846304c6 0x343428d81e3020e)))) (q (q (q (w 0x1aa20f1c6d50dae 0x52408586d500ba 0x2f4c3bc81e3025a 0x4b44c741e3834e) (w 0x343425b87a910a6 0x1bb437e870f0e26 0x1dfc3f781a703c6 0x81c0e641a78d7a)) (q (w 0x174c0f381b683c7 0xa3c2cd832b123e 0x8be4e3818f173a 0x4c423b8cc70641) (w 0x9e615e8263048a 0x59446e4463831e 0x118c36b44778a1a 0x14cc3b588c488c7))) (q (q (w 0x1d742f082e30ab2 0x1de62658d5b0b16 0x118e0d384630db5 0xac615882c10c7d) (w 0x133c21985ad08f9 0xad4163863e88fb 0x3644fe822e8eff 0x1b5c4e3812d020a)) (q (w 0x1af436c81a708c6 0x14d42cf8288834f 0x1d741ae855905c6 0x8be23084650f5e) (w 0x1d742ac894b08bd 0xa4c67a44618bce 0x1d840fc8cad03ae 0x1f0464882811866))))) (q (q (q (q (w 0x1eba231c0e3048e 0x18ce4388ba90c66 0x91c3e08a4308c5 0x146c61986d701c6) (w 0x74419241a7834e 0x18ca3d4c2bb04ce 0x1af2319c4cb01c6 0x250c1db41a7834e)) (q (w 0x132c3ae8d468f5f 0xa0401c846490a7 0xfbc1db403981ce 0x231609f832090e3) (w 0x3a4a1c2eb10a5 0xa7c16e494b8cbe 0x10d621a8cb0931f 0x213a4fec59304c1))) (q (q (w 0x2fba521c2f102e2 0x293e2f288bf0b4a 0x1f625d4cb4f0db1 0x39c4fd4bd3878e) (w 0x303c3b9882c93f7 0x2e9a5f7c4b70a12 0x63c5f78be718ca 0x2e9e25b8d63096e)) (q (w 0x2e9a5f3c147129d 0x29a5d3c1a708b6 0x1b643d186e9057a 0x69c5f7812d174e) (w 0x2042053c6d70dc6 0x1e8e2a2834f171a 0x2e36259843b08a1 0x2c725d3c3f10b05)))) (q (q (q (w 0x34f262ac27710de 0x12cc3c74c65848e 0x16cc5bd8760995b 0x187c6068cac96f7) (w 0x176c276845b05f6 0x173c5c284e6995b 0x15ac3c985f10966 0x32b65bd8cac970b)) (q (w 0x20e42e781e1174d 0x187c2b48bc30fca 0x1e52658c5b3076e 0x331e2ed85c10966) (w 0xc2c2a68cb10f69 0x116c663861f0fca 0x32b43858aa709da 0x21c403430b96f6))) (q (q (w 0x2dee2a28bb48c3f 0x160a5dac58f08bd 0x2e12656c6bb082e 0xb444d18301151a) (w 0x2e16276845b05b2 0x32c635484070db9 0x2e162d98b8512c5 0xc42554caa90a2d)) (q (w 0x30320e4c1c70392 0x160a606c2d90602 0xfc4663c54d03c2 0x34f62cb89629a1b) (w 0x1dc407485b51019 0x351e0a38bee81d3 0x160a6adc59908a1 0xd0e209834307f6)))))) (q (q (q (q (q (w 0x336e28b8cdb08ad 0x104c2c1856d1345 0xe926b5c2d1151a 0xb4616889a3151a) (w 0x15a45e08d0d1071 0x2f0626d8b28874b 0x1b4c35d814517dd 0xcec1cb806300c2)) (q (w 0x1d3c399836306be 0x2ba43c987090df6 0x1dc42cc88f11ac6 0x32c13746fb896e) (w 0x1b4c65487329a1b 0x1e4c2e087950f2e 0x23c43c887c505ae 0x358e25b87710b32))) (q (q (w 0x39468f8b7f0399 0x3962a285970b6e 0x2dfe11f8b7f1345 0x3a26b7c3071659) (w 0x35c625b877101ca 0x2d525f9cbf31225 0x2e6c2a884b71aa6 0xab43b086d89aa7)) (q (w 0x349e69384b70f1e 0x1c144d4817911b5 0x1af4375809f1ace 0x136c18985db1a4e) (w 0x354c42f843b11e2 0x27e25b879d1736 0x10ec5b38791131d 0x236a375c4b70f1e)))) (q (q (q (w 0x303a3cec17906c6 0x15d46b748db828e 0x15d625b878f1346 0x2da43b787911979) (w 0x263e270850107e6 0x15cc0ca83810a69 0x244c1718c3a8703 0x14022b9c0e313da)) (q (w 0x263c1db49a9881a 0x2c406746eb8dd6 0x2d9e20c8500931f 0x1ad261dc1871345) (w 0x351c3914cbd80c2 0x2dbc5cc4d278d9e 0x2dbe25b880d10be 0x210a5cccc3513dd))) (q (q (w 0x5e41b1853d1266 0xa65dc80289087 0x38c2b984c308c9 0x24ce11889a28ae7) (w 0x18fa5dcc8690fc9 0x9ec3ae4c3585de 0x9ee57787670ea6 0x319a6a9c1330d9d)) (q (w 0x128c27d4c678562 0x8741914d6f8806 0x319e63382e91ae7 0xebc50880550c0d) (w 0x279c0858d5f1ac2 0x181e26584f918b6 0x1af26afcb850db5 0x1a541b74d618266))))) (q (q (q (q (w 0x212429081fd07ca 0x1d742f388bf04fa 0x132c40082eb01ce 0x1f1c160822281cf) (w 0x316c4f38c131422 0x88e2658a3109f2 0x3222160c2ed1ae5 0x15143e282d905ae)) (q (w 0x1a566af86e886df 0x27ec21a82ef1931 0x312427c4435848e 0x22fe16883ff082e) (w 0x1c6c5778a550ecd 0x10d445f870b0e46 0xd7c5bd834f101a 0x16d42a28c7504be))) (q (q (w 0x179417187c5055a 0x1a5426587710b4a 0x160c20b880c886b 0x1abc065823308ae) (w 0x8ce09981370d8a 0x8cc27c83ff0af9 0x10d41b786ff1732 0x16942da85e10ab2)) (q (w 0x132c2a287710b32 0xb4446b42338d2a 0x15645938582886b 0x10d44b185a50bc2) (w 0x22fe26584358a8a 0x25605281e90129 0x1b6a45fc8bf0db5 0x123427a83ff086a)))) (q (q (q (w 0x8ce34a84cb0466 0x132c27a83ff117d 0x8cc445836f091a 0x34ba119c6d50d2a) (w 0xb8c37680d902de 0x17943dc876715de 0x1e5c47986f70de2 0x10d657485a508b6)) (q (w 0x2bbc3a981a313f9 0x1ccc1b183971896 0x160a34ac45b0e9e 0x13e419283ff0436) (w 0x105e20b86a88def 0x50420b8cc705b9 0x132c2f085590dee 0x203457484350d2a))) (q (q (w 0x2dec1af833b069e 0x1e4c18985c104be 0x16d42db85a50a8a 0xb763e282ad0ee2) (w 0x9ae4dc826b08ad 0xc9410d82251959 0x4e4135880d0ada 0x17043cb87091732)) (q (w 0x16d42cc87930a8a 0x105e3e282ad0ee2 0x17842ac81390ded 0xab416e84170996) (w 0x15143b887c50b4a 0xedc2b486e885bb 0x13ec10d83ff0b06 0x151409c82ad064a)))))))))) (q (q (q (q (q (q (w 0xb7424684bb0966 0x105c3da86e8882f 0x132c67744178a8a 0x8cc16e848d082e) (w 0x1a9a16ec6e30467 0x2e4c0074417826e 0x10d65ad8c8d0286 0x1d8225dc2d70db5)) (q (w 0x10d435e4695855a 0x10d636c86dd0d52 0x1752353c143066d 0xeda37bc34f1ab6) (w 0x33021c0c00f0702 0x88e11182ed141a 0x1e5e12280d90515 0x157a445c4cb10c1))) (q (q (w 0x162c3ae85e10402 0x22fe06586d68abf 0x157a43dc33b10f5 0x1192479c6690d32) (w 0x1d4c1b1858f15da 0x131424984f693f7 0x295629e86dc93fb 0x163c2198ae71861)) (q (w 0x2b9e577875302fa 0xc2e189830b0e9d 0x2bbe2c285670be9 0xc2c3824b99847e) (w 0x10042468ae71732 0x13e427b8c5b07fe 0x1a5419c430b8466 0x1b5c119823f025a)))) (q (q (q (w 0xc2e1198bed0616 0x13dc1ff848d15dd 0x4b419b4ae789f2 0x1b9442982e315ce) (w 0x8cc11f830b04f6 0xc2e5c286e884f7 0x6f4577c1510f81 0x9ec36b86dd010e)) (q (w 0x9ee1198bed047e 0x1b625ccc1290ec1 0x23ca609c12d138e 0x338433648f38866) (w 0x27ec2c584330c5e 0x32744cd49fb8ea6 0x1c2c04387991726 0x4e436d47998e36))) (q (q (w 0x293c178877e9913 0x2d743ca86ff0ec2 0x17042a280d70cd2 0x13e420083ff18b6) (w 0x8cc27b8493091a 0x35c5a786d68927 0x161a3cac2330926 0x9045cc84f507fe)) (q (w 0x35c13d86af0dfe 0x4dc09c82330a8a 0x2d7434e427b8f2a 0x13e427b83ff091a) (w 0x1b6a34ec0d70a8a 0x8cc34e81391826 0xd3c5cb427b84f6 0x15145ae871b0d3b))))) (q (q (q (q (w 0x1a7413d86dc8f2b 0x293e11984f907fe 0x2e5e3c980e70e65 0x1b72646cb990dad) (w 0x326627a83ff0d3a 0x293c6448bed191a 0x1e525f6c27b0466 0x2e5e119869d172e)) (q (w 0x10d63cc81030869 0x4dc21a848d1931 0x2fb45278139025a 0x13ea13dc23304f6) (w 0xffc1f980e9091a 0x151411f8b5d0afe 0x1234156887681d3 0x15142d9879312c6))) (q (q (w 0x3a436d8c4b086b 0x1e6613d823308b6 0xe641ca8013068d 0x293e69286d890ef) (w 0x8cc09c89090db5 0x9ec47f8799025a 0xb8c15e832084f7 0x9ec3b686bc8f33)) (q (w 0x15ce1b1857291ff 0x23fe13d8d6111fd 0x2102484c27b0d79 0x2fb612982db1a32) (w 0x3a436d4c899a26 0x1e2c3a940e98466 0x284402a836a991b 0x1561b489fd0216)))) (q (q (q (w 0x1c641b5c88b0c0d 0x41406e80548c0f 0x242464684f918b6 0x3a436b878b08be) (w 0x15613d81a70dca 0x2c04008868115d9 0x18bc082810b08ba 0x13142648c7f075e)) (q (w 0x130c47f8a4e81bb 0x117602a845b1896 0x8cc0cf84a301b9 0x156484805511fe) (w 0x38404d80110c89 0x42c3d481f50496 0x23141338263020a 0x15427d88bd057a))) (q (q (w 0x242422e8233033e 0x9ec0d386e50dae 0x3224524870a80ab 0x8cc47f8055086a) (w 0x1c644fd82228137 0x26c0748c5b11fe 0x3764848233033e 0xab446282e30f55)) (q (w 0x36406e8d1301c3 0x242411980e9020a 0x23fc36c40dd80aa 0x56c447896081d3) (w 0x88e1298bed1132 0x116c06e809b1895 0x8cc5ee86da8137 0x1c0c2ea40dd80aa)))))) (q (q (w 0x36405780e10e9e 0x13dc2468223020a 0x3a404d890901ba 0x312a04dc23300aa) (w 0x116c074809b0446 0x4cc02a89090466 0x31ec40340559212 0x1b742a289a3010e)) (w 0x15429b823317ae 0x137 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,220453289377796),(10,869298644213735593),(12,792726454290980997),(16,2213848004917117108228),(20,76473081499813826927272104),(28,423386197420032007),(33,13825794191),(42,1139527810693210199),(50,17114652711),(51,954863736451145863),(65,905311496300576913),(71,8523359632990726725764),(74,62871669742819887916654734),(75,2662693),(77,76472417272879543204192343),(79,631425892895628778646432710743),(83,76776124638478873618284631),(86,50583239319571),(89,108312298430598),(104,569517103277397695814928760966),(105,116560313385109),(107,139100369002649),(114,139105066934441),(115,4685909891719669227575),(142,110512261349521),(147,572024227247915055),(149,1315081331319046148),(187,143617668984422448746939432964),(192,17531416839961858464342022),(193,252558206272996199300352745478),(194,68726725025851),(208,19647332235249081842548777),(211,1139537711398584407),(217,140204712976553),(223,68726725025845),(225,1319596477093814276),(226,220455974060076),(228,139650796011693),(229,105565801316527),(236,990899680362594328),(241,105015844151468),(246,15905980557),(253,30239925592079),(255,990909029768831124),(260,490925348289396781),(261,131404123218092),(263,139100369068205),(271,8523301086195570884740),(276,1148557007965921332),(279,69822218338743175975985174),(281,1139527814988177495),(282,1017930077441392789),(296,140204712902849),(309,626468994619286456834972950709),(316,824249995636416537),(332,441397847418920998),(339,124258908332187),(340,192970331111500),(344,222105711386670),(352,571992889958408224),(360,9335115465172194959549),(366,1139533865322610775),(377,3837341644433029382212),(379,1432213955031851062),(380,4648867771589467684908),(381,106115690905654),(382,906210496653136089734894305340),(384,140200686117036),(389,9335011874128991625303),(390,127008761045158),(391,9371810781190369230996),(398,123709823385745),(417,8707876633667238756512),(420,123709823721632),(431,139102986469429),(437,4685909891719668957209),(439,139102986444968),(448,69823804992963032254660740),(462,954878033323925636),(463,1062960026334036105),(466,1148557007093473463),(471,224306412503116),(478,76472712488368409553576105),(486,139101979844796),(491,100617461899397),(499,38387453479846891496267846),(501,106115624304809),(502,161084493905996),(514,563003284902903825),(517,12483657775),(523,684626314707345432),(528,123709689569425),(538,1148556999710482464),(539,14757823148216879308818),(560,69823804758733514997424190),(561,3763527634444456624153),(570,67294236325151776657194310137004228614),(571,127007888580741),(572,84023517582450822507331602),(574,572007736318550042),(583,1837521980522930254),(585,42041155898782514227214957083955224608),(587,2361467000100808409132),(605,139100905971776),(619,4649007398023202455628),(645,68725986992210),(657,572024227046481959),(683,1139541012484047021),(687,13503588675189469765710),(696,140203236188335),(697,77072858387118536748621849),(698,9408979012006950068417),(727,13758963876),(728,16980148388),(734,1017933926403367090),(750,16980435108),(762,139102986444974),(763,213856219611140),(764,216055242866692),(765,9372022476213258363054),(766,218254266122244),(767,50583239565348),(768,213858904293420),(769,222652312633348),(770,3318039),(771,628928549660825848329481224217),(772,77077211823232327721869353),(773,1008928926910283980),(774,468412297619251205),(775,77078356061862833830920380),(776,106113677860960),(777,3186967),(779,3252503),(781,139104060145843),(782,3350807),(783,905329639316308121),(784,954873084783272105),(786,3252517),(788,3350821),(789,3186983),(790,40133852315655),(792,139103322218702),(793,8522967772538641768473),(794,77077839584549018143350918),(795,216057927548972),(796,382838957232398341),(797,217707194990636),(798,106113677393944),(799,222105241501740),(800,224854020571180),(801,167679415926828),(803,1819489987813892140),(804,216060075294796),(805,4686035998007666155573),(806,3187007),(807,896316943107244164),(808,4648863265240792809516),(809,3350847),(810,1035927981732978822),(812,3252549),(813,3318085),(814,1148524020133937302),(815,1040455772025577607),(817,37782363340203724858834988),(818,3318087),(820,222657145061452),(821,14647120165776485146642),(822,217709342736460),(823,26643054691),(824,869291495843684413),(825,4648867771589668995111),(826,3542180230654153293840),(827,123709823754400),(828,3318097),(829,68723436593188),(830,3318111),(833,8338811117012024787004),(834,1040455222470844551),(835,140202431144134),(836,2213848004917117394950),(837,123709353959560),(842,12684025909),(843,123708548120709),(846,959381083329470617),(847,15973753037),(848,140202833862860),(849,140204712886445),(850,1148555906575147156),(851,869299193499558033),(853,756683907134595081),(856,900803498021822473),(885,42374274372413433779157852300279906457),(891,1139531666299625660),(892,129756131041456),(893,76472860084824152550129751),(899,69827377356839),(937,463922444504809545),(938,104465887043734),(939,69827377741886),(940,255033179546521786635035754500),(941,68725181653069),(942,69825297276990),(943,110511187443849),(944,4026982453),(945,1148536116574019782),(946,3837386676579804168214),(947,463922444504735766),(948,314454301432251563378183651334),(949,130857387319462),(950,47832447057945),(951,140203706269907),(952,16980590812),(953,16980336853),(954,12483518613),(955,10773191302162571132932),(956,8523220012053610373207),(957,1139540462862508180),(958,34088551882774),(959,222105442885678),(960,6174728277),(961,99516071190662),(962,1013428127551529110),(963,959382182841196677),(964,4362510386),(966,77077212224095581014245400),(967,140204712886460),(968,990909030104211609),(969,17114833116),(970,76472417340442337063010368),(971,104465885978647),(972,105007722962976),(973,869278850789474400),(974,3800421132487614603289),(975,10847144917140509089798),(976,689133215487361088),(977,139102516748436),(978,8191322753158112985223),(979,140204511649982),(980,35737685041184),(982,1040449725517078678),(983,9335065931073784979616),(984,968384434159108228),(985,1013427028241260745),(986,140204713017532),(987,1013428127148482695),(988,572024229194113079),(989,869295345343234198),(990,3172948079714691497988),(991,106115355779241),(992,3691421732),(993,787363113913812902760973451300),(994,16980345020),(995,3320765255823988736044),(996,98416291004548),(997,9408839381174900383916),(998,968374537145360519),(999,117110606307475),(1000,117110136283270),(1001,1139548159443738805),(1002,990910129817165977),(1003,572008835561603134),(1004,131406270963916),(1005,2231322579063310783879495375011844),(1006,105015844151461),(1007,139102986543292),(1008,16980344996),(1009,855784546259771542),(1010,140200551833772),(1011,9297843613625530097688),(1012,6641553030194527731764),(1013,7822144650911939199040),(1014,106114214822024),(1015,16979255381),(1016,1148518521837527190),(1017,16980492496),(1018,968374535467376775),(1019,1139534415481462938),(1020,1139534415682732237),(1021,16980492464),(1022,46733808074805),(1023,1144045712428294318),(1024,4685909891719199383574),(1025,118207768879236),(1026,100615582834820),(1028,68727664771125),(1029,68727664812085),(1030,119861063303365),(1031,130306960736462),(1032,117112082866324),(1033,959350843269759108),(1034,117108257235078),(1035,110514072592393),(1036,117112082473093),(1037,69827377725500),(1038,15168315597),(1039,130855844028592),(1040,130855642464337),(1041,571992890495336480),(1042,139102516822221),(1043,990911779084845262),(1044,571992890495352870),(1045,869298093920936096),(1046,123709689569486),(1047,124259109773476),(1048,117112150016204),(1049,5570527285),(1050,201766424133708),(1051,4095636601008770613294),(1052,140204713033950),(1053,15101280465),(1054,32988905676805),(1055,2140029502323630850052),(1056,139100905971886),(1057,38387195193896963911622697),(1058,32989040255012),(1059,100617461989524),(1060,572010484829143110),(1061,139103389196489),(1062,1139534964633067667),(1063,34088551882790),(1064,53332622876704),(1065,8522967772538641825847),(1066,100617327853740),(1067,1148557009979424961),(1068,69827377856604),(1069,571992890495377446),(1070,6510256210),(1071,139104127500494),(1072,4685909895568966672416),(1073,5570469924),(1074,68725651284021),(1075,8781632073218403991726),(1076,15973613741),(1077,140204578291884),(1078,562985691106377760),(1079,100061396803607),(1080,119860794851527),(1081,30240126844950),(1082,83015275585544),(1083,97926828689898649003040838),(1084,68723839262773),(1085,7315431461),(1086,106115489980583),(1087,1017903684128571477),(1088,138001393885276),(1089,391858252256043033),(1090,562985691710447648),(1091,1148557007429116085),(1092,1017933926738911410),(1093,572010484829118496),(1094,4095636594410358423596),(1095,10133700633),(1096,563017029805252677),(1097,490934144717930540),(1098,490941842641748012),(1099,1139541010806202551),(1100,103366375415972),(1101,103366375415981),(1102,139101174472756),(1103,137997098778716),(1104,436899746289025041),(1105,553978492522766369),(1106,4058752127206357917734),(1107,68726725247061),(1108,3837251568591855493145),(1109,106115557138606),(1110,68725651431484),(1111,563000536661000252),(1112,6510256196),(1113,954875284611965093),(1114,76773873933023405013319830),(1115,99517749108884),(1116,1623493642813708484612),(1117,53329065615377),(1119,117108257234996),(1120,14351814601070975533060),(1121,53332622934041),(1123,68725987008597),(1124,122602056810528),(1125,247720521641435143),(1126,15503769639),(1127,1148557008704118973),(1128,117651435364375),(1129,40134322102277),(1130,1139532216055480524),(1131,139103053717710),(1132,99516876472454),(1133,1013430876330533017),(1134,124259109470341),(1135,1017930624781140102),(1136,47833453846550),(1137,108312969494662),(1138,68725651243059),(1139,68725651243061),(1140,8389042226),(1141,8389058613),(1142,120960574455941),(1143,117111948648584),(1144,120960574963913),(1145,38387158331941712344760396),(1146,6510272597),(1147,1062973768954380456),(1148,810742502202318989),(1149,122060220833942),(1150,15502729255),(1152,9298023809293577765012),(1153,99517748904069),(1154,138551351550127),(1155,1013431975908450337),(1157,118211795779732),(1158,8389320789),(1159,15973589168),(1160,3837251556495415623705),(1161,4058752127208035762198),(1162,869299193835159697),(1163,1148524020469334161),(1164,99517144924307),(1165,8389304402),(1166,15503769766),(1167,106115691372716),(1168,117657945956485),(1169,9408879917969928716454),(1170,1013428127752904902),(1171,1040455223679312073),(1172,118210789040275),(1173,118209782145156),(1174,9408965501208202059959),(1175,69520355926840925008314536),(1176,38387490413869084560539692),(1177,139101174472881),(1178,270245118056177705),(1179,69521167673649411661299865),(1180,4058752127206894788649),(1181,91819959591047),(1182,140200686035104),(1183,68727664713788),(1184,1013430876196380832),(1185,8522967772538641850423),(1186,69827377872990),(1187,123709957988512),(1188,123709488226464),(1189,8523413684433531846788),(1190,87971199107205),(1191,139101174423712),(1192,1040435979809603759),(1193,468430991934283783),(1194,103912372674645),(1195,130856984846512),(1196,869298094457749649),(1197,1148524020133937318),(1198,103366240837765),(1199,126457259827241),(1200,1148518522240204950),(1201,16980590780),(1202,127008760733831),(1203,1139516820744831124),(1204,959382182505652377),(1205,124807187701924),(1206,124806717800596),(1207,968391031027835033),(1208,1148555356685082799),(1209,1139534414541717664),(1210,1148541614467629206),(1211,106115154485408),(1212,106115020202144),(1213,463918595878494230),(1214,4058752127208035786790),(1215,77078245228254011124416646),(1216,129757473218736),(1217,131403921899695),(1218,1148557005885464757),(1219,100617462079638),(1220,270245117787709446),(1221,127007486189744),(1222,1148541614467727510),(1223,810731505945059460),(1224,13154754729),(1225,1139540462862303355),(1226,1139531664621674661),(1227,1148524020133961878),(1228,140203706032305),(1229,959350843269857414),(1230,116558434312327),(1231,104465887043719),(1232,1139534415078768788),(1233,139101174472878),(1234,129757875830948),(1235,138551150149807),(1236,1013431976714690761),(1237,1148544911525994671),(1238,15973802182),(1239,959382179284066437),(1240,69827377872958),(1241,140202632265900),(1242,1135033556780195901),(1243,138004548583588),(1244,1139540462862368932),(1245,140204712927453),(1246,232759931426677612220204130308),(1247,76167972019532010070442038),(1248,824258248953725061),(1249,569520428044771572128929030313),(1250,123709958095055),(1251,1139516820879122592),(1252,131400163344446),(1253,103366241173637),(1254,3136320334185749331972),(1255,140204712902846),(1256,106115355779217),(1257,1787959290313760772),(1258,124258304303237),(1259,69825498669118),(1260,138003139313814),(1261,3173083187703512612868),(1262,59929558425677),(1263,140202632208556),(1264,34088551653395),(1265,10805764121),(1266,53332421550148),(1267,69825498669088),(1268,6494042136800291659911),(1269,1148540514956067020),(1270,391851654649405465),(1271,1139531664151920812),(1272,13221855373),(1273,3837386691973973729321),(1274,7674777890300112208007),(1275,1139527817807634633),(1276,69822679752751),(1278,53332421566496),(1279,328785314934104086),(1280,563003285440167968),(1281,175375997321260),(1282,4648867771589669011500),(1283,68725651243067),(1284,8389361723),(1285,69827176046639),(1286,69825296998447),(1287,2361444477154332344336),(1289,314456114820962973672685223952),(1290,103366375415956),(1291,27203967239142594794635270),(1292,1148539963723669685),(1293,3837386676580274069545),(1294,68725651152941),(1295,68725651284027),(1296,468430992672219143),(1297,1148556459484610662),(1298,22542136057861),(1299,76472380379407893694447762),(1300,105007051849766),(1301,140203236393136),(1302,1139516820879220900),(1303,9335043410325660934292),(1304,69825297129531),(1305,140203236507838),(1306,130857387614409),(1307,140203236450505),(1308,3837283095438648746009),(1309,572024229395554336),(1310,572025876515348512),(1311,40134926139417),(1312,1040449725718405270),(1313,571987392802971689),(1314,122604070346814),(1315,123705863905296),(1317,1135030266232520901),(1318,9298167939327208341652),(1320,140204712566957),(1321,855784546460942375),(1322,13422633001),(1323,490941842641748029),(1324,68725651497020),(1325,1819489987478298665),(1326,571992890025566240),(1327,127008761110703),(1328,869298094457880751),(1329,999917328870596740),(1330,117111478722707),(1331,968389382095954055),(1332,999917329072046230),(1333,68725584339012),(1334,1139540462862303419),(1335,140202632290476),(1336,3837386668332527419400),(1337,140203236368577),(1338,122060219670551),(1339,131407143452876),(1340,1040449725382860936),(1341,16980082875),(1342,139104999669933),(1343,1139548157161939118),(1344,887266306096152584),(1345,1824027674583752780),(1346,138546988695614),(1347,9408965499558397796542),(1348,563003286044188704),(1349,68725987065888),(1350,12953534641),(1351,342312608973602825),(1352,999917328869679127),(1353,9297978721614351212598),(1354,981902929958609095),(1355,968391031363379333),(1356,562985690770808864),(1357,110514207334535),(1358,114362699792517),(1359,959382182505652371),(1360,3837386668332997222436),(1361,999917328266616967),(1362,118211661054084),(1363,140204712829133),(1364,584376011005927966967250436260),(1365,4021732521227411881988),(1366,463906499438460975),(1367,463901001544548359),(1368,2089231806845254059076751080964100),(1369,468430992672694351),(1370,855784546461147305),(1371,69827377766453),(1372,563017030878896181),(1373,1076486768202145926),(1374,123709890928846),(1375,436900845800652817),(1376,1013431975842226336),(1377,1035950524204638342),(1378,905307647540011140),(1379,905323041642455173),(1380,9335178524913900683425),(1381,122601385640006),(1382,1139534415078654100),(1383,524947029589566527259999912080),(1384,140203236270257),(1385,69521536631063728872407177),(1386,13154680941),(1387,13960323248),(1388,824256598612541575),(1389,999917328870596761),(1390,139102986404013),(1391,1035950523265114246),(1392,69521167673658758919274630),(1393,8486470663288422318214),(1394,139101711376572),(1395,76473081355678840729092128),(1396,126457260343401),(1397,87971199090823),(1399,11073413173),(1400,15168086189),(1401,3837386660635610390535),(1402,15839584420),(1403,15839584452),(1404,117110136520837),(1405,118211795796118),(1406,120960574890132),(1407,8486358058452854882472),(1408,1842020078028251140),(1409,120960709206217),(1410,563009333223759925),(1411,1139537712271302825),(1412,1035925232349929606),(1413,69520245214845237038596230),(1414,1139540463198052540),(1415,968391031162069127),(1416,563000535318634528),(1417,123709957939360),(1418,6376087637),(1419,137454457340082),(1420,1139534415213011077),(1421,887312492832915590),(1422,6509764630),(1423,140202632265903),(1424,123709958095049),(1425,1040455773367926985),(1426,1148544913740783817),(1427,139101174464689),(1428,140204511650014),(1429,123709689569484),(1430,1148548761964372158),(1431,140202833731774),(1432,936859236700463237),(1433,950367285595668612),(1434,1040449724913057928),(1435,67623992074276),(1436,127007888842916),(1437,1013431975841890449),(1438,118211594543254),(1439,139103322087612),(1440,117112082899092),(1441,572025878461554743),(1442,1013427027905642644),(1443,122060220809351),(1444,16980394148),(1445,118211594215559),(1446,4686035998007800373303),(1447,4362526773),(1448,1139528917520589001),(1449,138003609215111),(1450,1013431976714576025),(1451,35738289143833),(1452,936861435925414024),(1453,117111478493331),(1454,129756332302505),(1455,968373436022988947),(1456,1071986467646464175),(1457,123708548259973),(1458,571992890830938160),(1459,1013431976714674377),(1460,140201759989950),(1461,999917328870293636),(1462,118211795869897),(1463,1139534415414337742),(1464,139102516814029),(1465,571992890495352854),(1466,571992890495377430),(1467,122060489285767),(1468,1040449724912705683),(1469,1139537712002793640),(1470,140201625723056),(1471,9335115464621499588777),(1472,53330676531260),(1473,69521425950599287018160262),(1474,9408979005408537223255),(1475,752158315597078536),(1476,122060489285782),(1477,120410952876127),(1478,139102919499972),(1479,123708548612232),(1480,905311496300576903),(1481,905324141154082951),(1482,1148524020133838998),(1483,5131994387724132613697352057290807),(1484,51130982113313),(1485,1148557009039925461),(1486,1040432131183288470),(1487,959366238378950809),(1488,1144037465621381325),(1489,9334921796642577686697),(1490,905316444572688534),(1491,1071986468653228208),(1492,12214345781),(1493,1040453574142902404),(1494,869296994006646920),(1495,8818579612809165349060),(1496,139103724544169),(1497,38386715538020300621275180),(1498,54432134520902),(1499,129757876076719),(1500,1148548760823390391),(1501,83569393803297),(1502,563003285440069692),(1503,123709689569481),(1504,1148555359436939483),(1505,1139548159443722414),(1506,563017029805056045),(1507,9334921799389409771544),(1508,127008023060646),(1509,999917328065290393),(1510,1017926228882333860),(1511,563000534513369133),(1512,1819489987679658030),(1513,131406270963909),(1514,1071986467445186736),(1515,139101174464584),(1516,15838257189),(1517,9408852905718818726041),(1519,563000534983155748),(1520,22542136057873),(1521,7932924198398115102855),(1522,116010624778388),(1523,1139534413736370329),(1524,118211795820692),(1525,140204712976574),(1527,139103322153120),(1528,4021858626415561875526),(1529,631406847849362325410199158806),(1530,1130525566690705558),(1531,77077802650529023699435670),(1532,1013416031782568089),(1533,1148524020670898357),(1534,999917328870719511),(1535,106115422920873),(1536,1677860872),(1537,122606351818844),(1538,96768365756549),(1539,8818579612809500950729),(1540,104466155495590),(1541,896286151345365074),(1542,140204712665277),(1543,123709823770784),(1544,869295345343234214),(1545,1139516819938656289),(1546,1144044063160664238),(1547,139103322087600),(1548,123709957546129),(1549,1139534415213011092),(1550,140202632265851),(1551,140204712763580),(1552,2990417),(1553,9335115473968623616188),(1554,117110136447123),(1555,40134926082070),(1556,391853303446970393),(1557,995412079304810661),(1558,463918595274121235),(1559,468430989786751023),(1560,4058752127208774099017),(1561,47832447000584),(1562,14905541203348301398060),(1563,10804731926),(1564,4649011904371877331020),(1565,9334921799941246754983),(1566,563017029335531597),(1567,88255421988844984502124548),(1568,1747425245675167748),(1569,968373436425642131),(1570,1013416029299310728),(1571,959366237439295621),(1572,9664471073),(1573,139652338819167),(1574,9408852905719624155286),(1575,968389931113570457),(1576,122060220211335),(1577,5704925261),(1578,53332152868889),(1579,4027015221),(1580,9335115477815639122096),(1581,53332622811168),(1582,1144037465621504206),(1583,1071983717189468310),(1584,130857387352233),(1585,9335065917328211706009),(1586,463901001746030614),(1587,1819489987276906528),(1588,68725987065921),(1589,140204712976567),(1590,572013781216305199),(1591,122060220588179),(1592,16980246704),(1593,139103322054832),(1594,139104060407987),(1595,1013430876397641881),(1596,999917329071923353),(1597,15839125671),(1598,1040455773166289031),(1600,129756332417199),(1601,19647295310230786880356356),(1602,8389304373),(1603,463901001410486280),(1605,7822338331541218001049),(1607,8117526773515532419205),(1608,391847256133115929),(1609,9371909829592087273534),(1610,963883583378350217),(1611,130857387704455),(1613,968374537145335961),(1615,463904850171043881),(1616,53332018855968),(1617,53330676514864),(1618,8301994206003068993669),(1619,959354691828908165),(1620,40136536825881),(1621,1013430876397641873),(1623,549493036447842323),(1624,109960827248721),(1625,968391028141875336),(1626,968374535937269896),(1627,28715308994614063085436932),(1628,572008833883758630),(1629,1139534415213011140),(1630,8264789916149677891593),(1631,38387232159450402621153321),(1632,436884902143983641),(1633,38387232159441056772317225),(1634,25994783138088232987705348),(1636,68726725238869),(1637,968378385771577497),(1638,1004372540053184550),(1639,3837251556495415607321),(1640,1035941177416278183),(1641,69827377856572),(1642,720660063086321799),(1643,14160724053),(1644,17531453733450004876681220),(1645,4787208281858330549579496553808040),(1646,1062973770028261549),(1647,34088820334630),(1648,572024229798355023),(1649,3099395315889243996164),(1650,3837359658831538552840),(1651,27808467073952805745115140),(1652,3837283095438514528281),(1653,68726725271643),(1654,68726724976693),(1656,3837251556495415623687),(1657,436895898468458528),(1658,30829748429675369062522886),(1659,105007723020320),(1660,1819524072808636460),(1661,119860593500357),(1662,35737685041193),(1663,1071986468787191953),(1664,292763115588943889),(1665,554003234286264358),(1666,31435871762645741338026025),(1667,468430992672546863),(1668,959350843336884357),(1669,53332018733109),(1670,959370086871089305),(1671,1139548157296091301),(1672,46733808082977),(1673,103366375415977),(1674,572025878461669447),(1675,139103388999849),(1677,140204712927438),(1678,4021858607171692167176),(1679,12483698857),(1680,47834460512281),(1681,22541666271239),(1683,76473044606326222686257176),(1684,40134322102289),(1685,17114652870),(1686,8707899148366908039364),(1688,29140413915141),(1689,824246703007793284),(1690,572010483352567863),(1691,139104194527408),(1692,572024230267854903),(1693,30240126869509),(1694,16980402364),(1695,1035951070872674400),(1696,1144040760464621673),(1697,4362510372),(1698,563000536124137532),(1699,1139534415078629529),(1700,123708548628676),(1701,68726725247027),(1702,124807321936022),(1703,3557138473),(1704,100617462005910),(1705,1035911484024823841),(1706,1040442028197036164),(1707,17114652838),(1708,1148555358832697527),(1710,3557064723),(1711,9408979005402094690368),(1713,9335065928323327918206),(1714,1139532216391082190),(1715,1148557008704340161),(1716,130855374028945),(1717,9335115474518043795645),(1718,124259579633797),(1719,53331481927712),(1720,139103322153129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfc0ec841b11a9 0x2f1c2a2834f16ba 0x14dc2e0809b0d8e 0xeda04dc23300aa) (w 0x103c20d80af971a 0x1b1438d8795069e 0x15429b82330136 0x3760d386ce8137)) (q (w 0x1f143b980e51ac9 0x8cc3728b0712c6 0x35541d340e18136 0x11dc0438b5b069e) (w 0x3a60d9823281cb 0x302a0d9c4cb0925 0x21c34c83a90abe 0xffc0d9871b08ea))) (q (q (w 0xe427c84f718b6 0x3a439384cb10c2 0x1bfc391870b048e 0x8cc04d80dd01c2) (w 0x14dc1b586e88073 0x26e5c2803900aa 0x38638a84630e09 0x69c119819f0136)) (q (w 0xe636d80390206 0x2e5c386409b886a 0x13dc1ff848d0d3a 0x1c62074c23309f2) (w 0xe407484cb169e 0x1c22074c0550a6e 0xe407486fd01ce 0x1b4a074c0550a6e)))) (q (q (q (w 0x14dc07486c301ce 0x3a604d803900aa 0xbac27c838f0fad 0x1c543a784cb01ce) (w 0x91c15e826081cf 0xe3c479845e8367 0x132c44584f918b6 0x5440d987190e1a)) (q (w 0x151407380e515ea 0x26c01c80550466 0x1c1206ec0e901ba 0x37437e87091286) (w 0xe6074809b0072 0x14dc01c876d0c0d 0x69c070809b00aa 0x8cc0cf80390206))) (q (q (w 0x1b1416b896a8073 0x26e06b81631a2e 0x1b1c06ec34f0b61 0x14dc11980d702c6) (w 0xb5c5eb40e180aa 0x58c2d8834f0e36 0x39602a85370466 0xef42b483f11071)) (q (w 0x16cc3c9896311ae 0x200439940e78466 0x38c0b185b1069e 0x39402a85370466) (w 0x38601c80e701c2 0x384386816301b9 0xe402a82330a6e 0xe404d823281bb))))) (q (q (q (q (w 0x18cc185872681c3 0x132c57340e58dca 0x1c2c38c8715047e 0x8cc6af80e101ca) (w 0x35c36740e181ba 0x37401c82331762 0x39c400874e81af 0x3961198bb101c6)) (q (w 0x35c0728bb10e29 0xe411980dd01c2 0x15429b86dc8073 0x2e3420783b681af) (w 0x3761a7869d13ee 0x1b145ae84251891 0xd3c288859d01ba 0x8cc2a286e501ae))) (q (q (w 0xce206bc0390266 0x1bfa06ec23f160e 0x2bd40a880dd0f82 0xe404d812d0a8a) (w 0x1c2a04dc0d70466 0xe4119809b1826 0x40c5d881a68137 0x26e11980d70136)) (q (w 0xe604d81390071 0x26e39185370e35 0x15fc3b98b710fb1 0x35e2a2823f16ba) (w 0x30ec57240dd8136 0x167c36d891f0512 0x3741a789910a22 0xe402a82330a8a)))) (q (q (q (w 0x2ec404781a681bb 0x116c06e808f88ee 0x235a06ec0390466 0x15143c987b5074a) (w 0x1d3c29b873281c3 0x1c1429b870081cb 0x7442ac87c281cf 0x283467c86530b02)) (q (w 0xebc33483ff0436 0x13e462d83250642 0x4e415e89fd1116 0x38407280e98996) (w 0x37401c805501ce 0x350c38440558a8a 0x39c07486d681cf 0xd3c2d880e102a2))) (q (q (w 0x151406e803900aa 0x347c0c381b680ab 0x58c68982d31082 0x23c01c823300aa) (w 0xe601c823308b6 0x302202ac83d0215 0x1c6a047cbad05fe 0x1fa469386ef1086)) (q (w 0xe40818d4717de 0x15142e8859911e2 0x37616e86fb096e 0x1b1c69388430d7d) (w 0x23c406e86fb0d82 0x12dc2a285d10b32 0xdbc37740dd85ba 0x1b743ce86e481c3)))))) (q (q (q (q (q (w 0x166447880dd01c2 0xb7425b85450ba2 0x35ac4068cda81bb 0x37438582d901cf) (w 0x16642da8597161a 0xb7425b85450ba2 0x1c6c3ce86c481bb 0x1e44377870b0e46)) (q (w 0x23c458680dd05ae 0x12dc2a285d10b32 0x20b428240dd85ba 0x1ee410d84c30686) (w 0xbac190812d16ca 0x16d42d28b0d055a 0x3a625b85450ba2 0x1b620d9c33b1151))) (q (q (w 0x37416e86fb01d2 0x86c096834281d3 0x7661758b650642 0x1b0c111c3631151) (w 0x76437687150e1a 0x1e44135833b101a 0x2ba406e80e91ac6 0xab42cc85b511e2)) (q (w 0xb7425b8b0d0ba2 0xe437140dd8a8a 0x16dc08688b481d3 0x1e4c63a877b0396) (w 0x2fbc2a287c50ee2 0x76625b8d470397 0x165c2cc85b501cd 0x15143e2877105b2)))) (q (q (q (w 0x8ce25b86c501cf 0x39a130c4b701c1 0x2a041af40e7896e 0x1c6c37f836300c6) (w 0x764119826101ce 0x2ba407484b701ba 0x2b34287877a83b3 0x94c25b80cb173e)) (q (w 0x9ac1b181b28467 0xb5c2cc871b0d8a 0x15143e2877101c2 0x12dc06e81d90466) (w 0x1c8a070cae901d2 0x39e07480e101ce 0x8c407382d714c1 0x37407087230bea))) (q (q (w 0x72a070c0e9096e 0x1b72073c313096e 0x336a0d9c33b0446 0x6cc37241cb99ba) (w 0x166436a86bd0396 0x15143e287710b2e 0x3a425b80dd01ce 0x1cba073c0e115d2)) (q (w 0x1b5435e81b31952 0x1f143b8859904d6 0x38407382330a8a 0x3a425b80dd15d2) (w 0x15141a78d2c81bb 0x116c07480dd0846 0x27e2ba809e81bb 0x1e3c35185510dd5))))) (q (q (q (q (w 0x26e2070c4b71736 0x1041d040e78676 0x38436241b38756 0xca455a409f813e) (w 0x11920e5c5a11346 0x38c4f689130bbe 0xcfc02c839683b3 0x135461c867f0bf2)) (q (w 0x244c232843307d2 0xd8c07189531106 0x58c36b4233985a 0x3746b880e884c3) (w 0x21044ca89ee81bb 0x9ee469860284d7 0x69c0538103013d 0x28ba04fc0dd0072))) (q (q (w 0x3a404f84b70976 0x154c1c081cc85bb 0x17642db85b50aa2 0x1b6c28682d70fa6) (w 0x12dc16e80c5019a 0x27e06e80e9013e 0xe40d380e1014d 0x15145db403981ba)) (q (w 0xe442080dd0a1a 0x1f14074809f0626 0x3a46b880e9096e 0x27e32182268073) (w 0x14b2053c4df08cd 0x16e42dd8a5f10ce 0x158c56885ed0b2e 0x1f468440dd860a)))) (q (q (q (w 0x3a621c846681c3 0x41a113c44115a5 0x15944d642dd81b2 0xcfe54e800e8617) (w 0x6aa1a1c8330891 0x5c40bb436b8022 0xdbe1e1854282ef 0xe0655983df1769)) (q (w 0x14bc29680490331 0x2e414f811e871f 0x1fbc37040b98baa 0x1fdc05c8468823f) (w 0x12c42da811f087e 0x122c14f87748173 0x12c42da843b1342 0x12c42da85d50dbe))) (q (q (w 0x2a441cc40b98172 0xe436f41098212 0xe9609a8d00853f 0x1aa202ec05d1801) (w 0xa4209dc6db0276 0x136405c43bd8092 0x153416c85d887e3 0x11963f7829e88bb)) (q (w 0x1b8223ac4db1ab1 0x323a23bc46507e2 0x1efc198449387ea 0x247c59383308947) (w 0x12ee51682d702ce 0x23e226ac37308cd 0xf642ec89b905b2 0xf6620c834b0aa2))))))) (q (q (q (q (q (q (w 0x2dba2bac4dd1351 0x10e458c8a6309ba 0xa7c36f84770dc2 0x289c07c87ba8bbf) (w 0x48a303c2531746 0x3e414580bf05fe 0x176205fc25b0882 0x1e1423484fd0aae)) (q (w 0x334426e84688aaf 0x271c23b855708d6 0x155c2cc8a7c8aaf 0xa2c3dd828d0652) (w 0x268a2abc9c7173a 0x11a2317c3290fc6 0x166c2d0862f1592 0x128a2abc9c70aae))) (q (q (w 0x1efa142c259050a 0x174c44b83310556 0x48614284770242 0x3c0ae801903dd) (w 0x247c1438add0b9a 0x4842db87bf0662 0x155c23b80bf01f6 0xfe41fb82188033)) (q (w 0x12e427e8467076e 0xfbc1e583b6817f 0x57623385010243 0x2fc0ae84dd10bd) (w 0x61c14480bf18ea 0xca419689a30396 0x271c30380d30032 0x662ef844508ee)))) (q (q (q (w 0x6405fc11f0bbd 0x34e26e84d48033 0x5760b98a0b035d 0xdcc5518c6f067d) (w 0x1f120e5c4dd081a 0x1bc210cc54505a2 0xa1608586ab0d62 0x39a10cc4130431)) (q (w 0xab413387fd02a2 0x8641db85510bb2 0x12ec36b85df08ee 0x86625d86d681cf) (w 0x41c0d7803513b5 0x1b72143c21b04ee 0xcd414382ab80c6 0x164c2188263055a))) (q (q (w 0xa1e2ff81550892 0x1894168c2c702ad 0x164c217866d04c6 0x11342248341067a) (w 0x1bc419fc3db0bfe 0xaac08343cb876e 0x154c4d286e48557 0x9dc4ed891f1442)) (q (w 0x1124056833b0b1e 0x17fc0a88155089a 0x11dc1e582870556 0x6407384b9091a) (w 0x2b610c85df0fde 0x1b3a143c02915d1 0x6bc0fb85250052 0x19a4029877f02e6))))) (q (q (q (q (w 0x163c21789cd04c6 0x1134224833d0b26 0xedc1ed85ff02aa 0x111414386bf0d8e) (w 0x4b40a482848053 0x8641438029015a 0x11dc073848d0972 0xa62ef8019088a)) (q (w 0x335a056c4b907b1 0xedc2ba80d3091a 0x6423b84bb015a 0x662ef8029017e) (w 0x62014c4dd1581 0x23408d401997ce 0x167423340ad81aa 0x35601280bf8a2a))) (q (q (w 0x35408d801d017d 0xedc26e850707de 0x2b3c07a80f1015a 0x12c425c81471916) (w 0x303c4168c76815b 0x2fe0a3850309b2 0x13741db40ad815a 0x137459d80ac81ab)) (q (w 0x2fc0a384b70c62 0x318c16b8b26815b 0x8543fd40ad815a 0x51c056822b066e) (w 0x51c4d18972815b 0x2b61f880ad076e 0x2b605681471291 0x2fe01483f10f5d)))) (q (q (q (w 0xeda056c147015a 0x31441d440e787e2 0x3c5df83b709ba 0x2d620b9c3f1152a) (w 0x8ae1bd8419007a 0x8ac2a889d90ba1 0x5cc00784b906f6 0xa44f1878482e7)) (q (w 0xa1600480fc8457 0xa1e16282cd1409 0x11b4235848509d1 0x15bc1bf852c8557) (w 0xf661108a988797 0x355a1fcc4df139d 0x24d2206cd2b0092 0x5ac62344858592))) (q (q (w 0x12ee24883ae8947 0x112401780131399 0x1356082810b089a 0x155e38887ef0e1d) (w 0x2a322dbc0050e3d 0x2bfc19b85cd84b2 0x10cc26787528bbf 0x1fbc01c8736899f)) (q (w 0x198414c86368c0f 0x18da14cc36d139a 0x28843498281049a 0xa6600282990ac2) (w 0x9f401980ab1989 0x30bc6838c870506 0xf04179462f82f2 0xaa615484d285e7)))))) (q (q (q (q (q (w 0x11aa319c4df1071 0x10e407b8c7915be 0x19162d989628c87 0x11ba329c4310891) (w 0x12d44a04661870e 0x1a0645684488cff 0x1a6627b848d1605 0x140a34ec4df11f5)) (q (w 0x2162281c4d9095e 0x12ac34046a38a7e 0x1ac624688e48d57 0x1afe19987dd0671) (w 0x115e24687d108ad 0x117e2198ceb08bd 0x2d1a360c4dd168d 0x10b422346c789b2))) (q (q (w 0x1bb62138caa8dd7 0x3a377c0c908a9 0x11a45a380f11032 0x265c022895a8de3) (w 0x128427d46fb84a6 0xdfc18546fd8806 0x77c0f38c148617 0xd3c59941c7838e)) (q (w 0x1bfe2a3851083bf 0x1eea0efc1df1021 0xfd4406470190aa 0x10e45d5846b08fe) (w 0x14b41fd84668e07 0xfdc1fd846c8e0b 0x1dd60318a708e13 0x2492084c0630211)))) (q (q (q (w 0x12d433b477b86fe 0x19dc28183b68cef 0x75419245039292 0xb2c133478b83ba) (w 0x1e7621e8a9e8f2b 0x10223d5c53d199d 0x1ebe27d84f707be 0x1ee609b84a51141)) (q (w 0x2e223e1c3bb068d 0xde46a447d789b2 0x1bbe1a886ee8fb3 0x1fa621e80c508a5) (w 0x74e0e981d104cd 0x13ea3e4c0250f91 0x1be23adc49d0eb6 0x3c423546f98a9e))) (q (q (w 0xec41da84be8ff7 0x201e0588be89003 0x26240cc3551689 0xa6c1884099842e) (w 0x20b610a81cc842f 0x20b241ec009019d 0xa6c2c3858503d6 0x15f41188576905b)) (q (w 0x210e1c18b0e8afb 0x141a42ac1430151 0x1734198485f96d2 0x15f62be85868b9b) (w 0xa9c2d184890b7d 0x122620d8ad6854f 0x2c9a14cc62f0531 0x168a2dfc2311346))))) (q (q (q (q (w 0x2c405a8469090e 0x1c0c05d85a2816b 0x2d422984550902 0x2bda05ac50d0872) (w 0x2c05a40bb8a8e 0x18be4068454816b 0x1c0e3438b77070d 0x17f204cc3fd0131)) (q (w 0xe12430c05900a2 0xa02433cd2b081a 0x222e2c9843102ee 0xfcc1f7876f0ec5) (w 0x21de32c8876912f 0x2b92450ca21155d 0x123446448a99346 0x22f61d88ba0916b))) (q (q (w 0x23162b484e51071 0x10042f083e50729 0xcc1b848d3899a 0x13d2019c3950736) (w 0x11aa1b8c4cd0802 0x3e4146439b8706 0x90c67f48d584b6 0x23e606489ae91e7)) (q (w 0x23fe23484c309f1 0x20f2484c4b5076d 0x2cc245483d801a 0x1f0c1cb40b388a2) (w 0x85441c448b8732 0x1f0e2d985ef1786 0x8e01183d106b5 0x78a1c0c3dd0701)))) (q (q (q (w 0x6d40f1c29b03c2 0x42c00887c087bb 0xe141fa8a869227 0x24d61be865e924b) (w 0x59c28981eb1131 0x110c2de49418a1a 0x16f614d8a148887 0x2dc2de80bd0ea9)) (q (w 0x28540588754816f 0x2dc2d182a1054a 0x73205bc2530a1a 0x16f605b81931282) (w 0x16f412980b10519 0x144c0f582729283 0x260c0e6494382ce 0x16f429789411286))) (q (q (w 0x2de129850d016e 0x5ac4ea82351205 0x16f4327894a8b7b 0x16f605b82530a1a) (w 0x9c11a8935001d 0x14340b389430a2a 0xeda481c0b704a6 0x168c21d880d0dfe)) (q (w 0xe140238291054a 0x2bc40e682530a56 0x15942de850d14be 0x237e46c88de8a57) (w 0x14ac2988197832e 0x14ae2de850d016e 0x2dc28681970a5d 0x275400741978b7a)))))))) (q (q (q (q (q (q (q (w 0x14340cb852b126a 0x2dc46f4197816e 0x14f41cb452b8a1a 0xe0c32f45bd80c6) (w 0x3c1ab8a768cbf 0x237c46c851491bf 0x64c48181cd1112 0x2dc12985310a5a)) (q (w 0x14340cb865f0a56 0x222452f81cc8327 0x5ac28a8357076e 0x2dc1298903001e) (w 0xdfc286865f0a56 0x3a05bc1970326 0xd5c28b419391aa 0x14370419782d6))) (q (q (w 0x14ae0b38bcc8a2f 0x226e48f88ab1135 0x94c45b8961061d 0x1b243f786ca916f) (w 0x237e08f86de91b3 0xdba481cc490dc5 0x1f9460449358d22 0x250e40685109283)) (q (w 0x1b7a4a4c8e90e61 0x20f422a494b800a 0x11cc41b49538876 0x17942f181f707d2) (w 0x169c55c83c5063e 0x1f722f2c2bf1036 0x106c1d547dd84b2 0x7d41df87c6906f)))) (q (q (q (w 0x287c19283210b96 0x30ac2ee49739622 0x20a24c8c54515ee 0xf1441a49958b1a) (w 0x169c40d85c705fa 0xfa42d385c908e6 0xa0217ec9b10eae 0x2b4a3cfc27f0f3e)) (q (w 0x7542e34835954a 0x2fc24d2c2c3063e 0xbce1798859077e 0x1d5c4d6c2011289) (w 0xbac162831e935f 0x2e626d80b89373 0x2d9a3f1c3030fc5 0x33425149cd896a))) (q (q (w 0x11d62dc84748947 0x1fea363c43f0d8d 0x139444b47fb8882 0x226e181889a912f) (w 0x88a382c37f0e09 0x78c41642238a76 0x278e0798be2905b 0x1d323bac53b0ee9)) (q (w 0x28aa4f6c7310a6e 0x14dc38a49ef8846 0x1fbc37349f78e1a 0x26024fec90d13f7) (w 0x51c5894a0d8a92 0x289e29f8af69423 0xe3a517c34b0175 0xe3e2c0852f040a))))) (q (q (q (q (w 0x1b92524c5b91781 0x8142974a4f8a72 0x2112102c59710d6 0x21161648cd303b6) (w 0x33ea52fc49d0b91 0x1f663ec830b124e 0x11ce2d484730b91 0x1982530c40319e5)) (q (w 0x1c7a006c00d01f2 0x2232330c71d13fa 0x13d4498820107c2 0x1452531c757128a) (w 0xa4c13f4a7786a6 0x26dc4b14295852a 0x137c5a34a7d8a8a 0x58c1ce838e9503))) (q (q (w 0x2bd4286852d02d6 0xe439c416395ee 0x2c54154438f8fde 0x119c20c8386873b) (w 0x16641d8850116a6 0xf8e1f18d148833 0x14b61f083df1289 0x14a206bc0d715d1)) (q (w 0x66a543c1f90402 0xd644854a99933a 0x1d960bc8764953f 0x2a9621d84af11e1) (w 0x1b5a43ec9a710f9 0x3bc4df40b7816e 0x12bc3c849bf8e2e 0x745f247918876)))) (q (q (q (w 0x193a065c0cb11f2 0x23e612980c70182 0x11242178431142d 0x3d45c84a17889a) (w 0x2abc621800e955f 0x11044c64ab3958e 0x63c047498d81e2 0x13dc092881a811f)) (q (w 0x496265849108fa 0x20a23ec4cb135d 0x238413f40838286 0x260e4c18afe91c3) (w 0x1674599801d105d 0x1bae24e86ea905f 0x13e249ac6411269 0x150c66449af8802))) (q (q (w 0x334a55ac691075e 0x14f451c4ac18f16 0x10ac56585f29473 0x1a7c1db4ac98b32) (w 0x13ea34fc5631492 0x231446b497392e6 0x7dc2944acb8f86 0x14a6543832303e6)) (q (w 0x128427a83bf0b89 0x2b3e03f8c04959b 0x149a569c6411569 0x10ac2c782811522) (w 0xba43004a918b26 0x164c218847895af 0x330c53a828295bb 0x29d617581790a72)))))) (q (q (q (q (q (w 0x18b256fc03f0339 0x2b9e50b862d81be 0x178416383e11765 0x10bc1dd87610eba) (w 0x13d442e844d0b16 0x3041374ae9893e 0x4841d34aed84ae 0x13844a341218a22)) (q (w 0x2c1e49e86d6928f 0x2c3625784db16a9 0x1d02587c8ab0dad 0x2ffc36b4b2797d6) (w 0x270e21189c29667 0x178a1e0c3c11121 0x22461758179132a 0x2ac24cac0390dcd))) (q (q (w 0x1b041db4b3b81b6 0x143457846c18d8e 0xb5411c833495e3 0x2d560998a3e968b) (w 0x204a5acc49f0e75 0x204e21c89a11632 0x1b5a5aec0f50735 0xdbc22646a58d4a)) (q (w 0x2d9e08f86e696cb 0x6725b8c5b9076d 0x17ec2bf4b7f841a 0x1da43e045fb8b0e) (w 0x319417780db01be 0x80a3b4c179109e 0x7ec2ae817d185e 0x244c4e94b8585e2)))) (q (q (q (w 0x5f44fc82029723 0x5f617881fb0aba 0x2aaa0fdc2b7140d 0x5c55542038786) (w 0xf0e3e088a7089a 0x1df414081f90eb1 0x138c5c44759848e 0x7fe25a81fe940f)) (q (w 0x32da5c4c3770741 0x10bc00983bb01be 0x41427d810b0862 0x127c42e88b110a2) (w 0x2c6c4854b978266 0xb2c25288e49737 0x110449b48e591d2 0x2534007825b16f2))) (q (q (w 0x24de07b8aaf174a 0x2aaa5cec8150229 0x17fc22681550782 0x164c2c58bcf0b8a) (w 0x32ba555c50b093a 0x8fc5674b9f8496 0x2e8626f89de959f 0x1d54147887d0e01)) (q (w 0xa7457f487d923e 0x24ba14ec9a705c2 0xcb44c045cd8b9a 0x2bfe1bc8a9c925f) (w 0x108c0e585770b09 0x15d407484c09747 0x1ffc1d883b509ba 0xc9c0f585830aee))))) (q (q (q (q (w 0x108c00c891f0606 0x8c419685de864f 0x15d449783368aeb 0x166c4c14327864e) (w 0xc1426f892d0be2 0x1a5c00d88468aeb 0xc9c0f5829d02d6 0x2bfc2ba80190b9a)) (q (w 0x2e8a14ecacf0846 0xa7417f8303151a 0x108c57f8acf0aea 0xbfe1658cd2853b) (w 0x1be2193c9fd0dbd 0x5443ca45758476 0x34237cc5af0bbf 0xec4004807f011e))) (q (q (w 0x1be4373408f869a 0x27f436540d18032 0x1f45c747ff8d92 0x2f84359492f869a) (w 0x524359c3270de6 0x34436b8977025a 0x24bc211808f0ffe 0x29cc1c4408f853a)) (q (w 0x273425a8c8f09d6 0x108c1d883b3011e 0xeda047c29d0012 0x3461828475165e) (w 0x12bc22c801b171d 0x3522379c351076e 0xcac585437586ea 0x2844283892112ae)))) (q (q (q (w 0x242118ac307ee 0xd443798375159e 0x1422195c423153a 0x1ffa1a8c50708fe) (w 0x4b40a381490d66 0x1d144fe873c86eb 0x1bce19386e08d67 0x23e14e808f0656)) (q (w 0x1b5c14ecc850dbd 0x1a8e25586a28657 0xc9c11f87351302 0x1acc195897706ea) (w 0x1b5a195c0190dce 0xd3c6a4437592ee 0x1ffe211850707ea 0x248601f803d051d))) (q (q (w 0x1a2c1d083770111 0x5240818423069e 0x255c4c58c0686ef 0xedc2118377047e) (w 0xdde37983b70ffe 0xcca3ffc4ed0c79 0x1d5c17185c9055a 0x2e4c5ce492f8b4e)) (q (w 0x130c49786d1137e 0x1ffc1a48507091a 0x108c00c82770dd2 0x2a9437980d106ee) (w 0xeda068c08f0de6 0x3440e5892b0fae 0x24ac43e40d1811e 0x16ba0e5c0190aea))))))) (q (q (q (q (q (q (w 0x1ce20b6c57502da 0x3fa1bbc74113fa 0x2c44c784eb0df6 0x273433f81ff028e) (w 0x1b5a07fc3b30762 0x3fc37947ff9432 0x15d43f8857681ff 0x8fc10f87e312ae)) (q (w 0x265c0b6421f8762 0x5b607f821f0656 0x265c067843d0f65 0x19fc0ff814709d6) (w 0x72c07f816d139a 0x23c06883b10766 0x29fc36b408f8dba 0x3fe0ed826681a3))) (q (q (w 0x344a0b6c2c919a6 0x30842a141cb802a 0x13ec45d83bf0812 0x1b542e482cd10b2) (w 0x4cc46184cd0396 0x1b9c25285a70dae 0x4945668a628397 0x169c40d82cd0572)) (q (w 0x2de40cd4125894a 0x3dc44d875483ff 0x1d5c338881a843f 0x4b462482430573) (w 0x176c62584a509ee 0x1b9c36b86bd043e 0x7fc00741cb8396 0x23c0e586e283ff)))) (q (q (q (w 0xfac5688b088397 0x1439b421f8662 0x43407b8a4d0e7e 0x16642438d69029a) (w 0x15ac4d5897f1a7e 0x87c4558015065a 0x28644cb86fb12b6 0x94c3a58305127a)) (q (w 0x4b454586e6802b 0x43649e8a190986 0x1a4c32485410c6d 0x149429383e50ac2) (w 0x172450485890b52 0x1d443a784a50b96 0x25440c3810d1a82 0x5bc455891f03e2))) (q (q (w 0xb54156801504a6 0x544ad86e8802b 0x87c4ad401584a6 0x5437483050df6) (w 0x94c36e808f0396 0xb5c57240158dae 0x5636e86d7002a 0x43636e83031151)) (q (w 0x1d020e5c01b001d 0x181c39f421f871e 0x15fc2cf89828487 0x97c2a28b7b11ee) (w 0x8c416c810d002a 0x532086cbd71346 0x271c0c3861f023a 0x23c5eb89a3021a))))) (q (q (q (q (w 0x110c1db410d8dba 0xb5e1618640823b 0xcae2b2837f0a65 0xea2196c8790dcd) (w 0xece1d3853317a6 0x2cb21f2c49d10c9 0x91c0d044098ade 0x110e5cd86d68343)) (q (w 0x13ae48b8bfb1229 0x2a72137c26f0dad 0x1141d94525977e 0x1fbc38f403d807a) (w 0x289441f43b38e3a 0x28f416089e11196 0x37c13d454185d6 0x1a1c1db427b8562))) (q (q (w 0x47612e811c8563 0x171a12ec33d1765 0x1df2104c2c90412 0xb9456b456f81b2) (w 0x12cc05984528b13 0xfdc41c40b38b6a 0x29ba2d4c4e50ec6 0x115c36b461f8a92)) (q (w 0x19c64e586d688af 0x41a33fc59908a9 0x24cc199468780b2 0xab453e46fb866e) (w 0x14923b1c33b02a2 0x295c42c47b3924e 0x169c24e82f314be 0x33e23f1c4cd098e)))) (q (q (q (w 0x107c3fc47f19582 0x15ac5b085ec8ff3 0x1d563aa86d69073 0xed61da84e30e05) (w 0x13da12bc2570dad 0x164c10447038922 0x21f615b8c568413 0x7623efc7df076d)) (q (w 0x1ea20ecc3630a6e 0x74459b47a98262 0xaec3c583251572 0x56e0ad86d68f17) (w 0x1b5a136c26d0dad 0xb3c36b427184e2 0xb5616a86d6859f 0x1b5a139c2730dad))) (q (q (w 0x97c067427584ea 0x30606086d6819f 0x1b5a062c0c50dad 0x33436b40c7818e) (w 0x5860b086d6819b 0xb82129c2530dad 0x9a436b42e184be 0x95612a86d684d3)) (q (w 0x1b5a169c2d30dad 0x5ac36b416782ce 0xb6e16d86d682d7 0x1b5a44cc8990dad) (w 0x25e436b4847908e 0x22ae4ae86d69153 0x1b5a461c9690dad 0x83c36b48f792de)))))) (q (q (q (q (q (w 0x240648086d6841f 0x1b5a420c8410dad 0x261436b430f861e 0x24be4c386d6922f) (w 0x1b5a48ac9150dad 0x25b436b493392d6 0x254612f89a6927b 0x1b5a4adc9c10dad)) (q (w 0x28b436b49199232 0x25a652886d692bb 0x1b5a4b5ca150dad 0x1e1c36b496d94ca) (w 0x1f463e886d68f0f 0x1b5a4b7c99f0dad 0x1f4c36b49779636 0x25e65af86d68fa7))) (q (q (w 0x1b5a3c1c7830dad 0x1f5436b497f952e 0x260e62186d68fab 0x1b5a4c2cc250dad) (w 0xf5c36b4987958e 0x262e6a886d687af 0x1b5a3e5c7cb0dad 0x344c36b478d8f1a)) (q (w 0x259e4b386d6932f 0x1b5a4cfc9d50dad 0x221c36b49a79a1a 0x26ae55486d6910f) (w 0x1b5a135c26b0dad 0x97c0d344a38946 0x263e12f898e834f 0x1b5a3f4c7e90dad)))) (q (q (q (w 0x1f3c36b479d8f3a 0x226e44d86d68f9f 0x1b5a45bc8b70dad 0x14ac36b4197832e) (w 0x254e12f89528a57 0x1b5a41ec25f1079 0x1e4436b49bf95f2 0x58e0b186d68f23)) (q (w 0x1b5a417c25f105d 0x23e436b49c197ca 0x32e06586d691f3 0x1b5a4e3cab30dad) (w 0x2bb436b49cb968a 0x77e12f81de939b 0x1b5a12fcaf10dad 0x188436b44eb89d6))) (q (q (w 0x1b5e431844a8c43 0x348a431c0130022 0x143453b49d581be 0x1d5c1f482a8942b) (w 0x1efa50cc5a70bc6 0xf8c1cc47bf9666 0x274c0834a2d8a5a 0x18e631c8266949b)) (q (w 0x294642c8bc51129 0x336252bc05f1801 0x298e12382811486 0x151c2c383c70a31) (w 0x213c1778a62878f 0x217a531c15502a6 0x48a42fc4e1060a 0x137c58941238906))))) (q (q (q (q (w 0x209e21c88268907 0x2c644d080b116d5 0x268634e84df0872 0x261a16bc2b305ad) (w 0x3244764a65828e 0x10f441e81ca91db 0x29de478868b15fa 0x11aa53fc0b101f9)) (q (w 0x1b0407e87d7152a 0xedc403878481fb 0x201e58184b5095e 0x20441d18c510395) (w 0x2a5426e8439069e 0x12d425783b7177e 0x2a520e5c8071606 0x24a1d1c4b10972))) (q (q (w 0x50c16a81ed032e 0xd4c13a802b127a 0xae0b5898700fa 0x17aa049c143160d) (w 0x119a0cbc5b909c6 0x95c07e41ed873e 0x1f5c40640fd8b42 0xe7e21c8cbb167a)) (q (w 0xf0a258c0f7116d 0x1ef21e1c8a713ba 0x164c21882811142 0x201e0a98d1c8503) (w 0x150a37fc34b0dfd 0x28ec3e34987878a 0x2a5e02781b093bb 0xcc254ec2610a31)))) (q (q (q (w 0x163c14042318462 0x7f4100884e8503 0xdc12780ea9553 0x14e450d88290506) (w 0x18ec446861702f2 0x261c676403785d6 0xfac2e646178382 0x17362c685c687d7)) (q (w 0x23be5ad875f11dd 0x4824c3c3c9097d 0x1d7c21d859d069e 0x27d2090c8ef16b6) (w 0x2b141d544118822 0x23be62484fa8ebf 0x108c1ff848d0dc6 0x2d6c377875f084a))) (q (q (w 0x4861a7812111e2 0x1bbe35c8c010da1 0x1b323afc81b0e95 0x13ea4fac6b51802) (w 0x23943774417882e 0x12cc4fa804d0242 0x108c212840f076e 0xe9c1d0804d0792)) (q (w 0x2c5a377c121069e 0x10ec24088110f92 0xe2459c8a2f097e 0x1bbc22d80391002) (w 0x1f0438b448189da 0x13ec40b810a8f93 0xd3c5a880ae902f 0x4cc40b40af96da))))))))) (q (q (q (q (q (q (q (q (w 0x239405786d1102f 0x27d62468121069e 0x12044fa88170d95 0x12062468121069e) (w 0x2ce240bc4b70485 0x1d2440083890bbe 0x200624088170dde 0x22209dc13b0215)) (q (w 0x20bc0a488110036 0xd3c56189c30a0e 0x205e34584230242 0x4ea4e1c50d1645) (w 0x1612042c04d010a 0x21404485070142 0x108c5d78ac30242 0x12d44e18817069e))) (q (q (w 0x1bbc400868b154a 0x6c4178810810b 0x1af203fc34f00fe 0x2004345807f010a) (w 0x1be425f40858242 0x1fc4c788fb08fe 0x484057874917d2 0x1fe24080850396)) (q (w 0x2265f480b111f5 0x15e40cb82ff0e95 0x3c01285190a7e 0xeac4c3847f0112) (w 0x72c057874900fe 0xd3c240808517d2 0x1bfc34584be804b 0x1e8c0ef859d00e6)))) (q (q (q (w 0x2441e89531022 0x96090834f004a 0x167421e8d6d019d 0xd3c012845108b2) (w 0x103c5c440258242 0x1e74007407f876e 0x6ca042c34f004a 0x1e1a03fc07f0836)) (q (w 0x212044c99f0b3a 0x94044834f00fe 0x21620b86cc80ff 0x23bc35a805d0de9) (w 0x2a9409083ff010a 0x3c0d98425091a 0x94228879d0112 0x17603f843b069e))) (q (q (w 0x28643788d10e21 0x17454e857b0375 0x3c0d980410092 0xd3c012879d0112) (w 0x4bc62486b480bb 0x1341ff80850216 0x2a94090805d074e 0x109421d8451091a)) (q (w 0x22403f800f0366 0x1761a780250f3a 0x165c2dc86ff076d 0x21602383bc80ff) (w 0x1af2044c4a510b1 0x36458e40af8242 0x4ee01c86e0825f 0x1ba20d9c8e50dcd))))) (q (q (q (q (w 0x14fc04441df9926 0xef6062800e8113 0x104220bcc811081 0x24ac3aa406d80da) (w 0x2fa44bf83bc8823 0x4962658124877b 0x277220dc7f10641 0x128424881d5147a)) (q (w 0x2ae409f8127064a 0x7562d382bf1036 0x275a21dc4c70e05 0x22543008a83135a) (w 0x150c1b8868d0d1e 0x140222cc1dd0b86 0xa4c22c4481977e 0x297c24e8859159a))) (q (q (w 0x296222cc5a70eae 0x1a7a25fc7c70cc6 0xf7c55a45078616 0xcec0a886d68af3) (w 0x21c22bdc5110a26 0x166423385010832 0x1f8c1b38a168833 0x170e29b84cd093a)) (q (w 0x7ce50581f31a05 0xfb2331c55d1361 0x5c0ab842f067a 0xfb62ff8449089a) (w 0x1a2e42780350ef9 0x18545cb8bb315b9 0x135236bc42f0c92 0x3a26ac44d0776)))) (q (q (q (w 0x2e424046ef9662 0x14f467840b989be 0x1b8408f829e8903 0x1af409088de8deb) (w 0x166427e84668df3 0x2fa27ec5d30bb2 0x2fe27686f90c7a 0x34a005c00b0509)) (q (w 0x1e1400581730882 0x40c13b855101ce 0x1d8444e40d3817e 0xa427e8173855a) (w 0x1762142c0d306e6 0xa1407384b902e6 0x1bda069c8df01a6 0x5ce06984b7113a))) (q (q (w 0x33a142caa516dd 0x10f45df89a90926 0x23c45528afd050a 0x40c06984b702e6) (w 0x28461b40bf817e 0x412069c277019f 0x4b413b84dd0142 0x11b2050c4b7181e)) (q (w 0x34c58c8173931e 0x236c050850107de 0x33a050c4b7181e 0x303c05084530872) (w 0x5ca050c4b704ee 0x10e4280845307de 0xe436584dd1632 0x28625b88db0142)))))) (q (q (q (q (q (w 0x33e35e80ad0de9 0x178c2f3847b09a5 0x28605086de81a7 0x1754083859917f9) (w 0x98c35482ad00be 0x1374282841507de 0x5cc2468ae682e7 0x47c06783db048e)) (q (w 0x34a435440a18142 0x33c050812d0292 0x1762050c0bf0dba 0x2fe25c854b0d2a) (w 0x2fc0508477076d 0x2fe45f86de8143 0x2b40a3811f12ce 0x4ec36f40cf8142))) (q (q (w 0x1fa4360800e82e7 0x5cc65d8b19079a 0x1b7c25b87d30b32 0x10620b9c0a1113a) (w 0xa162cc84dd0ef6 0xa14050889d0fbd 0xa161f880a10fa6 0xa1425c83f101a9)) (q (w 0x106644e826e81ab 0x2c4234443d84ae 0x3540508441087a 0x3c5a989628163) (w 0x354050889d0162 0x1c242df8d368163 0xedc20980b10016 0x12e41f880cf04ee)))) (q (q (q (w 0x854188400b850a 0x2c08f81728163 0x33e1b186088017 0x3561788523109d) (w 0xa2208fc841132d 0x19d443b417387ba 0x13441f342858cda 0x1b52188c52d0ab6)) (q (w 0x265c36a43dd98c2 0x10f624e88a687cf 0x230223bc2eb0bc9 0xc43cf447b81b6) (w 0x18ac23d8873020e 0x30d2018c12b0c46 0x215a095c2f1108a 0x2a4c387447b8c16))) (q (q (w 0x12e62528b588927 0x1d12268c49f0e1d 0x14c227ec73d0fde 0x2cd2291c52f0c6a) (w 0x27f4388455186a6 0xde405345d38e1e 0xc61238030814f 0x1b522eac48d1011)) (q (w 0x64388462b84c2 0x27242c146358016 0xb5c5058a5c8c7b 0x10ec33483af0836) (w 0x5062d38141080a 0x3c167812312f1 0x22fc47b87d512ee 0x45c0208afa8247))))) (q (q (q (q (w 0x48a1d7c8bf01ea 0x101647b83af06b2 0x6f436a441b8dc2 0x12ac49e8682837b) (w 0x22ac156801f0877 0x46c37386df003a 0x31c371814712ce 0x260c007466d8836)) (q (w 0x246436a4683828e 0x1b064e6800e8d2b 0xab435546f78cda 0x106437386f70df3) (w 0x1cdc00780c104ae 0x106c370866d0d06 0x19b644d84108833 0x1f4a341cc3d15a5))) (q (q (w 0x11b44ec88bd0c16 0x8a41e987b48c17 0x14dc50d43d3913a 0x14f431086d48def) (w 0x1d1644d87128e13 0x1d2a3c2c59f04dd 0x1b9c255881b1246 0xab444e82d5059e)) (q (w 0x1e760a8826c8f0f 0x1b541cd81b10b42 0xe6e07a804d00de 0x32f23cfc93318f9) (w 0x5bc12a81af13a2 0x86c396879f04da 0x23340d5479f8daa 0xe0c36a879f02a2)))) (q (q (q (w 0x1c2419786210436 0x1e1a310caaf0e5a 0xe0c3108b0f032a 0x1aac37341958e6e) (w 0x1e1e156889d0c43 0x1ad44e8825504d9 0x321c0d5806102a2 0x1e7e29b821b02f2)) (q (w 0xcbc3cf87bf0da9 0x1c4c0ca87470f0e 0x2abc39680f50eaa 0x1efc19c41958e6e) (w 0x6b42548a8e8f0f 0x9b40a88a170896 0x9f405582450b26 0x5e437b83610506))) (q (q (w 0x1cb401687870daa 0x2592254c2e3155e 0x1e1607a81130f0a 0x246c246826b0dcd) (w 0xa942d1842b0892 0x9a42868167039a 0x24cc11a42698f0a 0x1d1c134826b84ea)) (q (w 0x2abc39687090952 0x11aa134c737032a 0xe0c29a82a58b3a 0x29c436a44a981ea) (w 0x18aa29ac04d00de 0x14d4025835d0dee 0x914136404b82a2 0x27a436a817904fa))))))) (q (q (q (q (q (q (w 0x81c25487470096 0x9a441582150426 0x1c240ca82e301ea 0x6543a28aaf0e5a) (w 0x1b8420d84190c22 0xc04255875e8097 0xab444e82d50dce 0x1cdc30881950096)) (q (w 0x12e20c841b0dc2 0x65615686ab0dbd 0x1d5c643839b0e9d 0x81e03786d5009a) (w 0x1c6210ac91d12bd 0x86c10a8757040e 0x24ec199833905c6 0x137c0ca86d50082))) (q (q (w 0x278c0378c510986 0x2abc37380f50232 0x10640258147015a 0x1aea020c6e10836) (w 0x13dc27a82b9013a 0x12e10d8069094a 0x27400780750d75 0x86c27b84f50572)) (q (w 0x65424e86de832b 0x81e0658122832b 0x12e4c1804b032a 0x129440d843b0e79) (w 0x74455801f055a 0x3144103800f018e 0x12e4c1804b0986 0x50c35487b90db9)))) (q (q (q (w 0x10e425c404b8096 0x1aa20cac8ff09f6 0x1b742e08195080e 0x2c1c0968143021e) (w 0x2324234404b8096 0x4b4087800f0882 0x1c403e84a5138e 0x12e02086e10096)) (q (w 0x1c40078b790dc9 0x65612b8270821f 0x8560a882078182 0xf7c1df84bf0dbd) (w 0x13dc27d85ab03b6 0x129462485c90b96 0x7c03a82ad11ee 0x85400742699156))) (q (q (w 0x6c40d7817104d2 0x31420d8c6d5009a 0x129462484f70986 0x1b8402581b100d2) (w 0x48c1ad404b8082 0x2bd428a8547003e 0x7e4af850d12ca 0x3a0d8cb79001d)) (q (w 0x7c03e8071040e 0x14e4087401f8daa 0x43e00f801d0daa 0x95c22082a712f1) (w 0x2594046800f0126 0x74087895f0a1a 0x1b54370804b003e 0xab4137401f8b82))))) (q (q (q (q (w 0x30412b87191036 0x23400784930126 0x1ab2025c5c10246 0x12c03a810f8f72) (w 0x226c3aa404b8e1a 0x1c32025c04b01ee 0x1a401f898b021e 0x7fa025c04b01ea)) (q (w 0x3dc4c587550606 0x12c03e80710db2 0x7e02086e1003e 0x1b8440180c70055) (w 0x1ec4464846c8057 0x312406380c1094a 0x1b840158083022e 0x2252015c01f0082))) (q (q (w 0x112421786dd0802 0x13d445383bf03ba 0xac05f86810986 0x142a025c041094a) (w 0x3d447c846f0856 0x1714346836e80e3 0xd042c584310bee 0x1a04166844d0892)) (q (w 0x1c3402084a5005a 0x104370878300e2 0xe0c4f9872e80e3 0x222a041c46f06ba) (w 0x1c30c80eb052a 0xb407a80830682 0x163c215844d0206 0x3c0ee84490862)))) (q (q (q (w 0x11242c585c90dc2 0x2bdc4af4007914e 0x14fc226833b000e 0x3040638071114e) (w 0x12c05f8041094a 0x1b7a003c02b0daa 0xcec56a404b880a 0xab4038c8af0b96)) (q (w 0x3c24e816b04ea 0x12c08980f101ea 0x50c65884fa8107 0x12c24e8083025a) (w 0x1b8400f802b000e 0x3dc30540078082 0x7e44e896b11f2 0x7c1e480b1103d))) (q (q (w 0x29ec3e28c230662 0x13b437085bf0a8a 0x1c373889d0082 0xebc221401f888a) (w 0x227436f802b917e 0x7c00386e70dc2 0x16cc1e9847a803f 0x2274015801f0452)) (q (w 0x13b437080070dce 0x9843f640078082 0x30448c401f800e 0x7c03d806f001e) (w 0x127c3944007800e 0xae07b892e803f 0x3352020cabb0be5 0x1bac4fd404b8286)))))) (q (q (q (q (q (w 0x2c62cd826e8107 0xc040e689710661 0x95413a80b102ce 0x48436e40c784de) (w 0x44e1938006821f 0x9d400e8aeb0d81 0x312c54541238236 0x4b40ffc45b0dc6)) (q (w 0x31e00380c70246 0x2c406389630dcd 0x1afc12a826e8163 0x2c613a80b1028e) (w 0x2994007896d0225 0x252063c14715d6 0x11545a0880d082a 0x245410983270f22))) (q (q (w 0x40405e8b0f13a2 0x2c4167800708b6 0x2560a3811515d6 0x31140658aeb0119) (w 0x31c04a8113028e 0x4044c28326812b 0x2bac08a800708b6 0x10a204ac095028e)) (q (w 0x15ac487858516d2 0xc045878093151a 0x25405882cf05aa 0x139c2dc85ec8127) (w 0x116c587856b163e 0xb541808b7d000e 0x2c41678093151a 0xb8c0ef4093812a)))) (q (q (q (w 0x1c22d89150dc6 0x254058889d0dce 0x1a05ec1430126 0x24c44e86e703fe) (w 0x2c404a80bd1206 0x3bc1eb800e8127 0xb5448f875512de 0x27f405f80930162)) (q (w 0x1bc36a4007800e 0x24e642800680df 0x1ee448f845d0ea1 0x2cf4399828f18ba) (w 0x1d2c63c8a671696 0x3d402587190d76 0x1ee45538716812b 0x1ec438986ad0e1a))) (q (q (w 0x2bec59e83b7172a 0x3c07a8a071696 0xc0c5e18a848163 0x121c36c828f05c6) (w 0x2cf426184e918ba 0x2c404a8b471696 0x3d408c81470096 0x1b5204accb3001e)) (q (w 0x3d423440b18372 0x1b7455f86a8817b 0x464096804b0986 0x1e6a025c0bd01ea) (w 0x12e090804b01ea 0x219c56883ef0b09 0xeda05ecd2b0ac6 0x2ca205fc30b121e))))) (q (q (q (q (w 0x31e27283cb0b2e 0x2fe2b18197017d 0x2cc54a40cb95a2 0x2ce1bd843916a2) (w 0x2232080c23b03dd 0x7d4010411387d2 0xc9401783210f52 0x48e15e810b020a)) (q (w 0x6c420818702e5 0x584129895b0ce2 0x12542538a188287 0x3bc06088b682e7) (w 0x77e09a86a88373 0x1b8a0f7c1310d79 0x1d435441ff9776 0x46c077800f026a))) (q (q (w 0x1d6096811515d6 0x19c08c806903bd 0x4b403a88bf0f06 0xcec535406783de) (w 0x1d605b86e480d3 0x245c3da81e71131 0x2a6209ac3f90fca 0x262c497830f14f2)) (q (w 0x41408580d9009a 0x28fc36e84230396 0x40c0338313026a 0x1b9c36a84650dc2) (w 0x1b7c218885c826b 0x13c02b805d13b6 0x28fc08581050dba 0x119436a806704ee)))) (q (q (q (w 0x13e37381350dc6 0x47a02bc05d0db9 0x50c00780f9125e 0x1194370804f0f9a) (w 0x1cb2027c2530dce 0x119c00780b31632 0x1fca059c439168e 0xe42ab411f8846)) (q (w 0x1a2c50b41358e22 0x77e23987028287 0x8c20f3c0070d79 0x2a244fd41ef860e) (w 0x856003878c8427 0x3042114c05d110d 0x1104006423184a6 0x95e00384b0801b))) (q (q (w 0x7ca130c53b1a09 0x169c09341f383ee 0x9a62e78416824f 0x1b52137c3690621) (w 0x56c36a4237846e 0x8f611e86d482b7 0x1b5211fc23f0da9 0x8b436a42418482)) (q (w 0x20604086d4845b 0x1b52043c0870da9 0x1dc36a407b80f6 0x1ae03586d480ef) (w 0x1b52039c0730da9 0x61c36a416182c2 0x6260c486d4830f 0x1b520c5c18b0da9)))))))) (q (q (q (q (q (q (q (w 0x63c36a41918322 0x57e0af86d4831f 0x1b520b2c1650da9 0x6dc36a418d831a) (w 0x6d60da86d4836f 0x6620ddc1bb0da9 0x67c0cd4199833e 0x2360cf808c8337)) (q (w 0x334a0cfc24d006d 0xe8214ac2c9100e 0x14fc6a542a7977e 0xb3e31585148573) (w 0x14c2181c23f0375 0x21c1d34307831e 0x44608881bc861f 0x66214dc29b05c1))) (q (q (w 0x94c4d342e1841a 0x27e505809e8623 0x13ec1ef847312e5 0x41c00882648667) (w 0x9040c781b486d3 0x7600e81928707 0x48a0c9c07b0325 0x4c402ac2bd00aa)) (q (w 0xe6e32986028247 0xe8611b822d0399 0x3ac311800302ad 0xabc15d86050c02) (w 0x5fc131826517a2 0x5fe123827d04fe 0xea213fc49d1609 0xd5428c42bb810e)))) (q (q (q (w 0x8fc2c343558a8e 0x2921d7c41f0a8e 0x21ca01dc0a90076 0x163c07188830a3e) (w 0xefe47586e68153 0x3292061c0c30229 0x3bc06143cb80f6 0x34cc490800e8187)) (q (w 0x1b4401c86c887a7 0x116c0d3821e880b 0xb8c2cf8460882b 0x8bc06c828f051a) (w 0x1bc007422f831e 0xf2e1e580c31a66 0x2b8a20bc87d0c6d 0x3dc1478c4f1696))) (q (q (w 0x45c06487ea8833 0x32607b807b129a 0x34ca20dc06f0095 0x3dc06489e3106a) (w 0x1b2439b87eb0e1e 0x10ee00c86c28853 0x2404482819b0511 0x1c129831115b2)) (q (w 0x28a42f94311917e 0x24e44f985590b22 0x644299444382f2 0xd6447b437d86fa) (w 0x10c1e880a28893 0xec412081bb0756 0x9143c440a3883a 0xeae19082e30516))))) (q (q (q (q (w 0x2e52120c2410379 0x2bea1d8c0f3031a 0x59446e43d195c2 0x32404a441d8a1a) (w 0x10e422287210e26 0x3261828410812b 0x12e21c87f50095 0x2d1a208cc5d08a5)) (q (w 0xfec5d344558872 0x15142df845509d2 0x106e21c841a88ab 0x326c0dd82590741) (w 0xd2e1a5883688c3 0x29d2236c1fd19e9 0x329c6994473999a 0x121e1fa8cd088f7))) (q (q (w 0x64a1e8c43907a1 0x8340cd4495831e 0x96c07c88d50516 0x4640378814841b) (w 0x19540584115822a 0x1f740dd44a9837a 0x732258c28f051a 0x1f9412c828f030e)) (q (w 0x18ac423428f92c2 0x139e0c781ba897f 0x1f02274c25b0cb9 0x3bc2744515802e) (w 0x296c3238cde89d3 0x63c48e451f8442 0x12c625880b08a63 0x78e14481e3036d)))) (q (q (q (w 0x198a03bc0770481 0x32c3a3424185da 0x308a065c74b0e42 0xa340c6818f0c86) (w 0x1534080861b07aa 0x8fc198891f08ba 0x1140cd42ed81ee 0x2a3411d89410e02)) (q (w 0xc1419881ef047e 0x2c3c0c382308337 0xf2441c423185aa 0x152c60f85d11082) (w 0x15ac0cb43c98b66 0x23141e48841076e 0x11761a1871c87ab 0x1e4c156848d0966))) (q (q (w 0x14ce32283d5181a 0x14cc1db8aa708b9 0x23143c982ad091a 0x117632283d5181a) (w 0x14ce271843f15b5 0x187a29ac15b0601 0x22e229dc3b709c6 0x63418143418682)) (q (w 0x158c1be454b80e6 0x7340ad81bc86fb 0x161201fc189007e 0x9b22abc569112e) (w 0x29bc2cd82d502b6 0x168e2b484e50bd6 0x16ce198853504e9 0x6f22e7c95103dd)))))) (q (q (q (q (q (w 0x72419841e583ca 0x2b944c841c985b2 0xb662a28c590f8a 0x3c494848718dd) (w 0x64e037807b0326 0x268c38081c705d9 0x343a176c0f7030e 0x6d42cd891f0652)) (q (w 0x64c176828d1996 0x4344a780f70716 0x16fc16c42ed847e 0x308c1e68a7c85b3) (w 0xd0c2ff82ad02a2 0xf36222849f0a8a 0x2292186c18b0619 0x1e94377448782f2))) (q (q (w 0x231468d45bf8882 0x2d2460b88b28ba3 0xa842cb83a10a22 0xa862a287c50ee2) (w 0x14460308225190d 0x95a2f6c4dd1389 0x6438a425791f2 0x2c00c870c8be7)) (q (w 0x2c00c870e8c0b 0x225c2df460b8e3a 0x18cc31883fd0b52 0x2e605c83a309be) (w 0xd7c156833b0ff9 0x34f45a4435f8f8a 0xff631582690747 0x16a62a280b702c5)))) (q (q (q (w 0x16fe2a482370b0d 0x2e0a308c62b0a31 0x3a30cc4df1502 0x12a230fcb630f6e) (w 0x238c1a684c10a66 0x21c1bd87b1171e 0xd364c684230576 0x14ce40685470c21)) (q (w 0x28ac31bc8690409 0x6c04546478ac6 0x13ae0a484ea8037 0x26da32ac1491395) (w 0x5a62aa816906ae 0x3a42f883f70c31 0xce21abc4df0872 0xab40804555828e))) (q (q (w 0x146419d80230ffa 0x1976387815f0a92 0x137c5978b710bdd 0x3643b78c4c8cc7) (w 0x121c141835d0ab2 0x1a0626f81790c12 0x6da045c1890115 0x2c341db403f807e)) (q (w 0x141235fc1470cee 0x2caa26dc4af09b6 0x292411f8a2b121e 0x153c2c145058ac6) (w 0x160c1e784508d83 0xedc54684b5083e 0x1e9c20485990b76 0x1b221e7c5631492))))) (q (q (q (q (w 0x3132228c6d1190a 0x5a400780fb010a 0x342cc859b1742 0x2cbc1db84df125a) (w 0xf2a006c475060a 0x34c44de4085828e 0xf2e3a985930866 0xa221e3c3c7076d)) (q (w 0x329412c804d170e 0xcdc1e9821b151a 0x2bd2061c1470186 0x142212cc15f0a92) (w 0xa60148351101e 0x137c53785750a75 0xd4611f8b7d1302 0xf4e3618be10d59))) (q (q (w 0x154c219c15f0a25 0x1bc03d800e88eb 0x2262284c25b096b 0x3ec4c5451382b6) (w 0xb6c28940fb831a 0x144e1f286e685b7 0x1c4229dc5b70e39 0x5fa2a9c70f000a)) (q (w 0x119a0bfc247155a 0x17c42cc8b531576 0xb1419944678bde 0x10d4373849d09ee) (w 0x10d636d86df0272 0x17fc21e887b0899 0x10d43714575893a 0xa2c0968798886b)))) (q (q (q (w 0x2b6c07b85a10232 0x263425a84df0e2e 0x16864fe86e08b07 0xbd22dbc1230da1) (w 0xb1435542f59406 0xf9c15686208dab 0xa2e67b828a8c43 0x137c37389bb0f85)) (q (w 0x18c42ec4435886a 0x1fda2a6c8c50a9a 0x15ac1db81cd0546 0x18cc4628b3f0a9a) (w 0xab437382a387f2 0x18ce31882a08a9b 0x10d416286ab0869 0x10d636f89fd0dc2))) (q (q (w 0x1b6a0c0c1fd0301 0x117437341fd886a 0x7f4355c313086b 0x1bac04981fc8dd7) (w 0x188631086c28127 0xffc23385bf0601 0x4cc5448a010986 0x119e64285c10c42)) (q (w 0xfb40a883db078d 0x8fc1238bcf0f82 0x1aac233849d076a 0xf1a049c1fd0126) (w 0xed411f85a30c56 0x1b8c36e81fd0126 0xf1e21d86d08127 0x1b9a1f6c3f90dcd))))))) (q (q (q (q (q (q (w 0xc0460e443b8016 0x119e15682d50b92 0x198a151cc0d0545 0x29bc32e8305075e) (w 0xefc0fe809309be 0xa8e0fe80930546 0x26745bf801b0369 0x56c27583310b66)) (q (w 0x8fc00387ff05aa 0x137c53782a303fa 0x1bcc36f81fd0126 0x24e15e83aa8037) (w 0xf0a0fec7fb001d 0x1c92151c247179e 0x70c3bb43af88ba 0x10c4329844b0936))) (q (q (w 0x218c01789db0496 0x342c2ba83ae8387 0x2e4408243af8dc6 0x2e464285828787) (w 0x2e600d83af169e 0x76c1a2809702ad 0x18e413387fd094e 0x76e15f8865037e)) (q (w 0x16da275c8c50c61 0x2c84275838b03b6 0x6c1d780b909be 0x13ac1a640b98db6) (w 0x1b7a1a6c4df1642 0x224c0df40b98172 0x2e42d041bf90fa 0x61c42040b98dbe)))) (q (q (q (w 0x1f9449582890ce2 0x1b6412982db12c2 0x135216dc6e70172 0x280454483af87be) (w 0x1b5416d44d5827e 0x12a40b0800e85b7 0x1b6a275c0f501e2 0x8a437342db85b6)) (q (w 0xf7c58a88948b07 0x13dc27d8b11087a 0x13ac08c812d0eb6 0x1af424e8277010e) (w 0x1b8c2c1849d09aa 0x1b6c16d80b90036 0x95e12b8bda85b7 0x14fc28c833b0899))) (q (q (w 0x2e4114801a89ab 0x56c03b800e8453 0x3ec5d08c6f0296 0x22b4285407789be) (w 0x29fc13944eb893a 0x130441686c7140e 0x16fc2d789b301fa 0x137c59084230c56)) (q (w 0x2e41a6848300ee 0x1de16d82290036 0x6f2038c2c500e1 0x1dc2d040b9845a) (w 0x12425440778dbe 0x1e5c08240498162 0x138c53740fd84c6 0x2df41a5815f076e))))) (q (q (q (q (w 0x1b0c04381bd047e 0x8a603b823f0036 0x57c2a481ed0379 0xedc271843f14de) (w 0x7b611f8b7d0912 0x17bc171856f140d 0x12241db84e30b72 0x8a416dc23f16fa)) (q (w 0x8a62d080770036 0x4cc27d83af09ed 0x6721a5c71309a2 0x7bc0de81b700e6) (w 0xb6c1a5419d847e 0x7be11480770036 0x7bc3708d210ba5 0x238c18741ef8452))) (q (q (w 0x152c04384e9037a 0x16fc5374229847e 0x84c50084c307fe 0xe2437382290d9a) (w 0x152c5be81ed0dc2 0x4b40cd8c0d0036 0x7bc11f8305066e 0xab409680fd00ee)) (q (w 0x7bc182819b066e 0x168207ec077047e 0x1dc00d80fd06a2 0x14d40ce40fd8dbe) (w 0xe2c00a823f0662 0x255c212814c8337 0x2c1c587856b0b0a 0x3f411f819b000e)))) (q (q (q (w 0x1b6a00dc01b00ee 0x2d9a03bc6d9169e 0x125425840fd87ca 0x143432f818f01ee) (w 0x1dc00d86bd0337 0x6c0c78278833b 0x67603b819d0db6 0x148c4b280470961)) (q (w 0x6740c7850d123a 0xac2023c01b00ee 0xd4c0d8419d9096 0x2f240c88379061e) (w 0xf940ce86d083db 0x59450a419d8d9a 0x73421f884d001e 0x14344258475076e))) (q (q (w 0x62e5e4818b0322 0xc409f80110215 0x76c38b87490f92 0x2c940f6819d0316) (w 0xde41c5851b0a1a 0xc40c78bc88063 0x2c940c587248063 0xc4390850d0aea)) (q (w 0x1b8a018c01b008e 0x18ea07ec03101fa 0x15d4392418b8786 0xc407e87210766) (w 0x110401e800e8063 0xde405389750a4a 0xc400d85a1124e 0x26443c94031808e)))))) (q (q (q (q (q (w 0x12d41d084e6807b 0x317c14480ef0612 0x11e2b1818f0ed6 0x359c60f84e30979) (w 0xc437388cf04a2 0x32145b38c850036 0x65c06383b6814f 0x141405340c78ac6)) (q (w 0x1b62018c01b0062 0x95413840a7816e 0x18ac1868235039a 0x1b9a07ec50d04be) (w 0x474007419191be 0x28541868b25039a 0x143412f862b145e 0x8fc05f419786fa))) (q (q (w 0x6c0cb80fc817f 0x120200dc6df0062 0x342c371403182f6 0xd745fa85ee832f) (w 0x319430482e301b2 0x2f64226419d993e 0x16ac52f41db84ca 0x212a109c2b703df)) (q (w 0x1c36d42298a1a 0x9e619d8a2684a3 0x246a144c0670db1 0x2222158c1791522) (w 0xdac0d742db84aa 0xc3e1a2844a8613 0x194c225849b0689 0x1b9a1a2c0030862)))) (q (q (q (w 0x2fac398434b964e 0xd3600d853d12be 0x1e3a1a8ca370dc9 0x273c19282ad0c1e) (w 0xb8c37186e70272 0xdf621a86e086d7 0xdae1b5838993f6 0x1c521d7c6e307ca)) (q (w 0x58a1e1c70d146e 0x17bc2d285c50a7e 0x441c98202887f 0x6ac0d789e51992) (w 0x19441ef81f909ae 0x13ec588875b09ee 0x176c50f86d900ce 0xebc22d849d0036))) (q (q (w 0x1d41e143df86d6 0x6c1ef85390a7a 0x293c00d4075875e 0x1b6428b80b707bf) (w 0x1d637183af00ea 0x2b443d388810669 0x37451b871a875f 0x1c2c00386c28883)) (q (w 0x1ffc601837488eb 0x122607b87548903 0x1b9224acc8506d5 0x120436d44418882) (w 0x1d424a849b8db2 0x1d6371836b093a 0xe3427c83e91271 0xd14225848f0726))))) (q (w 0x195c2188653062e 0x162432087bd0042 0x5e401781ab02a6 0xba41728c8718ca) (w 0x219a76 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(3,12953264180),(5,139103321989175),(6,77077507516134643362963639),(10,106115153592372),(12,139103321989303),(13,17114497064),(14,7932924201697455186054),(15,954873078675644488),(16,1159778962777397776594277310751961620452548632),(17,116561655931021),(18,14295834677),(20,8744770119065946103968),(21,968374536943902772),(24,463910897015136263),(25,807168341448901064183173947460),(27,172881887178758619354487655454193138081816),(28,16980287575),(29,7674638256168252833927),(30,1148557008704274632),(31,6862981519123384008744),(32,631424986385772037510161481862),(33,13825794191),(35,1148544910854660136),(36,8486398590298805567528),(37,7933059324530891366535),(39,824226905892225049),(42,35737684934681),(43,1744968),(46,1745097),(50,17114652711),(51,100609676443681),(52,108310284689493),(53,79723788034088),(54,932355636938809479),(55,84121834545192),(56,738659064540209217),(57,110510113611816),(58,77077286096587486241669168),(59,12886392885),(61,84121834528808),(63,140204578554057),(64,84122371432488),(65,53332153114692),(66,8301994206005082398760),(67,110511187370024),(68,130300651741281),(69,495228912380657396922425835560),(70,7379346223155702169641),(71,123708011634760),(73,824241199543394336),(74,4543792129815812099190279763312680),(75,2662693),(76,16040190086),(77,1035937878343753792),(79,38387896039554180803002384),(80,1139534413735321653),(81,923348434261442600),(83,15502590004),(84,3800475183379724541977),(86,1139534415212847257),(87,14295834648),(88,91270472073256),(89,76472749413385050012778568),(90,1040451924875976851),(91,15503646772),(92,96218274398248),(93,15503827140),(94,1148544912935420097),(95,1148544913002471464),(96,84122639949876),(97,557137400099614599704828772393),(98,117107988783156),(99,140203236450508),(100,9408807857626910064692),(101,8265109688217842221120),(102,117107988668468),(103,631416519255919238044610650153),(104,1139548157161881652),(105,105785695184723516353790014),(106,572024226576769071),(107,9335088446322740043881),(110,140203236270263),(112,959377231817392261),(114,1144040762612105321),(115,1139534415212953804),(116,122060220833990),(125,968374534258720808),(126,1040448075577327656),(127,59927410679853),(128,8707732500884695056524),(132,4503227309700006360497964783501337),(134,139101174423624),(135,14295441480),(136,6493992592805605842984),(137,4095636603756207259692),(138,959354691829022760),(142,1017926779175133331),(143,139104194666697),(144,14295834777),(145,4362510361),(146,69827377766487),(147,572025876515356719),(149,14905541237433698803765),(151,10134233113),(154,139102583701558),(157,16980295893),(160,4686035998007196393489),(161,27808430148949908912529461),(173,95118829191208),(174,38387896246718663948828679),(175,11611185192),(176,90718635196456),(177,8781713155605627584564),(178,11074052136),(179,11611185204),(180,138002468020357),(181,11074052148),(182,69827377405997),(185,38388006891179600975142974),(187,17531453724441157293981700),(190,572013781216280623),(191,255041642396266034155741315096),(192,33549831559837081724575750),(193,252558206272996199300352745478),(194,68726725025851),(195,100617059360808),(196,96218475716648),(197,17531453764976303055044633),(198,100616522227752),(199,127005875298344),(200,14363033724),(201,69521167628613413709619240),(202,90169886793780),(203,123151007096885),(204,819750800901324841),(205,1040449723704746024),(206,631416523351100934802643525673),(207,172881887178758619354376956975352371290136),(208,2398355985748178935849),(211,1139537709519003701),(216,8523364146484884848772),(217,16912228405),(218,792724804889280552),(219,96768164659240),(220,864791744037937204),(221,96768164429864),(222,96768030212136),(223,4612028327736753111084),(225,16118633946589588744202783229368000521),(226,220455974060076),(227,139653413183653),(228,9372085506265264292013),(229,123709488275657),(233,3557171245),(234,4686035998006323879961),(236,4685936913317500477465),(237,1062900095299002418),(239,563003285842657312),(241,6973693516461695598632),(242,851277098207215656),(243,12952436760),(246,1040449724912705576),(247,563003285440004155),(249,572014334193311791),(253,68725651234869),(254,968382781804560516),(255,123155503390753),(257,490931946432856068),(258,9408970011955728621740),(259,90170222338100),(260,563017029201076269),(261,131404123218092),(262,8486470648441458442281),(263,139100100599860),(265,563003285439995957),(266,9408839382815643959320),(267,1144019321397625006),(268,139101174423604),(271,139103657705574),(273,3800421132488487018521),(275,69521536631058227958800521),(276,139103724740809),(277,1013428127551528985),(278,11879702568),(279,8523219990610918957096),(280,869298644212678696),(281,311992325771687482215172071449),(282,1017930077441392789),(283,11879686184),(286,106114751537192),(287,12953460776),(288,572025879065534511),(289,139103255052384),(296,10268180532),(297,12282388532),(298,12550823988),(299,9408852905717811847220),(300,15503564840),(302,2576088874563385199977861585756204),(303,15503564852),(304,3800452665382795665449),(308,9335047911177784369204),(309,954873084783132724),(310,103366039732276),(311,572025879065714767),(312,97867541938228),(313,846774597487591476),(314,103365100077108),(316,15503040581),(317,1480776851709827138538265917972498),(319,4612172460519162650677),(320,2109625640422907954463209425141764),(322,2109608310471246862759391677431824),(323,567522276753776686),(324,35737752207393),(325,6752310054179102490656),(327,1148518521837371432),(330,38388006927186405009727496),(332,6327999055121367358839409107570136797442782247758018640134148),(333,1135012122142801973),(334,14228103221),(335,16979255380),(336,9335065932173699252264),(337,4612100396327182458933),(338,124808999780502),(339,1013429776416293060),(340,3542202753600629358668),(341,9371954913972309246102),(344,549710361817667577792539582505),(348,130300517253171),(349,936859236700463144),(352,571992889958408224),(359,124257967702056),(360,10773173287763390537732),(361,139100906020916),(362,106115557072948),(363,1842040971433844782),(364,139103724798145),(365,1017933926738911284),(366,10133643272),(368,860287595594170409),(374,5152358506508902427667935247147048),(377,4686036001855420047430),(378,38083524784860919811653676),(379,1432213955031851062),(380,4648867771589467684908),(381,106115690905654),(382,4686036000755103023164),(383,69827377856565),(384,140200686117036),(385,106114013265960),(387,1040455772025577512),(388,468400752277372933),(389,15503909071),(390,127008761045032),(391,11953873010817193541636),(392,76170813097362880612171817),(398,123709823385745),(403,1736791),(405,127008023109798),(406,138542827626549),(409,37782510959200007860224032),(415,7637366424415616016424),(416,210471872120571476263527661574),(417,50583239622709),(420,123709823721632),(421,9408803352374055583830),(422,9408794350676788346985),(424,140202162593894),(426,14295867556),(427,77077507516134644235436222),(431,139102985560117),(436,238718269719232517),(439,200118431686700),(440,572010485164662857),(442,106115154313268),(443,126458200227942),(446,140196054745152),(448,468430991934496847),(449,8523220010955307024424),(452,140196054736960),(455,139103656788055),(461,1824008432324231172),(462,3542202751401538994252),(463,1139534415213011094),(464,12483698728),(465,16980082852),(466,35737685008401),(469,6752183906659956334624),(471,77077544265493856125952092),(472,9408708772935536533544),(473,1139528367697559616),(474,1148544363515273416),(478,968391031362994228),(479,16911884341),(480,68727664648261),(481,9408807851574159802422),(483,8301904111468586385432),(484,140204712763444),(485,2089320948200522316165638569402393),(486,1139533857537302581),(487,9408879932815147802814),(488,8486470664937689759878),(489,6715299469142098518048),(490,1148557007630344244),(491,100615582687284),(492,562985690569449504),(494,130857387352104),(495,140203169316969),(497,69827377619015),(498,563003285440045109),(499,103366374359080),(501,1035934029919518903),(502,1148541614467563644),(504,139103322202327),(508,1148557008301646014),(510,9335047911177783246888),(514,684615318920396824),(516,1148544913673674942),(517,12483657775),(518,17114652807),(520,76775054691293803459494036),(522,1139494275454263349),(523,1769983376590487596),(524,8486470657790193361049),(525,7933059324528877953064),(526,127007888285736),(528,123709689569425),(532,38219666121828142945260769366979706904),(537,129757540098088),(538,140202161963072),(539,14757823148216879308818),(541,123708011151415),(542,68726725288021),(543,42373970151125263901479319660831408180),(544,9408807852123915616320),(545,631424986090092654239806840873),(548,968391028141760564),(552,1135023664530890776),(554,628950012780187052896496918663),(555,7859258839083149664308),(556,4686035998008270299209),(558,140204712845376),(559,563009333156831302),(560,7932924201696649871400),(561,3763527634444456624153),(562,2072663),(563,77077212224099977249128500),(566,33551454891329966674599942),(569,532352604087808329931418837030),(570,819690320177823768),(571,4686036000755102965813),(572,84023517582450822507331602),(573,959367336682528904),(574,572025878663061551),(576,9408708772931778084916),(577,1148541614467653792),(578,562979093835259945),(579,4058752127206357917737),(580,968378385771470900),(581,97926828689894800309157892),(585,9298113876332685008950),(587,2361467000100808409132),(589,9408276377337556549684),(593,14295277620),(596,8486322019207656554536),(600,824250001341349928),(602,84122438541352),(604,138552692973661),(605,15053106167432971141196),(607,100615246479400),(615,572013783632502857),(618,90167269097557),(621,9408852907918848819360),(628,1148524020133732499),(629,68725986992188),(638,1144053407936053374),(641,123709488275616),(643,140203236532439),(644,824257148368265256),(648,3800358077694784905233),(649,1134960438116098101),(650,37936842579973),(651,14362148949),(655,14905261975772955222054),(660,3837386676580475330592),(661,1017926228882333748),(662,69827377635407),(664,127006882062376),(665,8043739796121449824296),(669,963886881375584320),(672,314474551308673998739841744921),(678,1148541614467022909),(680,1040449724912566405),(681,963886880704495670),(682,1013416031648350361),(683,140202162643120),(687,13503588675189469765710),(696,140203236188335),(697,77072858387118536748621849),(700,123315045714599302488752172),(701,129757539377205),(702,9372008965414309183681),(708,1751935993403334700),(720,1753173),(724,1139541563112325172),(728,16980148388),(729,77076142290418558675877928),(734,328801260268757017),(735,13960060968),(737,38388006922706997993971785),(742,68726724984883),(743,1148556456398020661),(744,140204712927447),(745,117661972742198),(746,121504424476725),(750,16980435108),(751,11073986613),(754,4686036000755103023157),(758,123709823836367),(761,9335088452919339302966),(762,139102986444974),(763,213856219611140),(764,216055242866692),(765,9372008965413839175854),(766,218254266122244),(767,50583239565348),(768,213858904293420),(769,222652312633348),(770,1139534414206214216),(771,139103254085719),(772,77077211823232327721869353),(773,1139534415010627648),(774,468412297619251205),(776,129755525840936),(777,3186967),(779,1639378990081204277),(780,77077507516134644034158792),(781,139104060145843),(782,3350807),(783,1013428127148482706),(786,3252517),(788,3350821),(789,11073388584),(790,40135865606151),(791,981901830849675412),(792,139103322218702),(793,9335065927775250087976),(794,1139534415145738326),(795,9408970011955728875697),(797,217707194990636),(798,8707800048278948495422),(799,222105241501740),(800,224854020571180),(801,69521167687169556727668870),(802,17114833084),(803,140204578758864),(804,216060075294796),(805,4686035998007666155573),(806,3187007),(807,896316943107244164),(808,4648863265240792809516),(809,6174711827),(810,8301904132362596393012),(812,3252549),(813,3318085),(815,1040455773166428295),(816,117661972824128),(818,3318087),(820,222657145061452),(821,14647120165776485146642),(822,968380035038740532),(823,26643054691),(824,103366039478324),(825,4648867771589668995111),(826,3542180230654153293840),(827,123709353992352),(828,3318097),(829,68723436593188),(830,3318111),(831,138003005079700),(832,631417430045465645774994333737),(833,309521885195159145499523924012),(834,1040455222470844551),(835,40133852315653),(836,2213848004917117394950),(837,34088551882759),(842,81373725884456),(843,123708548120709),(844,7933059328923166031904),(846,1148541614467752086),(847,140203236532430),(848,140202833862860),(849,130300651741269),(850,1148555906574876724),(851,869299193499558033),(856,121504423968819),(857,139652339761278),(863,9408852904619844051097),(864,1071971074282225837),(874,8389304385),(875,2576106206026424949663344349339692),(886,123709823656081),(888,999917329072144537),(889,1753300),(890,2072790),(892,12684599381),(893,139101174481056),(894,563003284903239712),(895,15168282825),(896,869295345074798742),(898,1040455773166649551),(899,69827377356839),(937,463922444504809545),(939,69827377741886),(940,255033179546553311831286497284),(941,563003285440143392),(942,69825297276990),(944,4026982453),(945,139092851925029),(946,3837386676579804192790),(947,463922444504735766),(948,4685936895723972141081),(950,47832447057945),(952,16980590812),(953,16980336853),(954,3800358072196287201305),(956,8523220012053610373207),(957,1040455223410835663),(958,34088551882774),(959,222105442885678),(960,6174728277),(965,562985691106353184),(968,1013430326977044532),(969,17114833116),(970,8389042212),(974,103366038814757),(976,689133215487361088),(979,140204511649982),(981,328789163828871193),(982,1040449725517078678),(983,101553347930352102320373776),(984,968384434159108228),(985,8523409190180961697925),(987,1013428127148482695),(988,68725986893841),(989,869295345343234198),(990,3172948079714691497988),(992,3691421732),(995,3320765255823988736044),(997,9408839381174766108724),(999,117110606028852),(1000,117107988676660),(1002,990910129816936500),(1003,123709756727446),(1004,127008694264009),(1005,2231322579063310783879495375011844),(1008,16980344996),(1010,140200551833772),(1011,9297843613625530097688),(1015,16979255381),(1020,139103322226893),(1023,1148539963723669556),(1025,118207768879236),(1026,100615582834820),(1029,68727664812085),(1030,119861063303365),(1033,9335065929424986906758),(1034,117108257235078),(1036,123709353992340),(1037,69827377725500),(1038,15168315597),(1040,130855642464337),(1041,571992890495336480),(1042,139102516822221),(1043,990911779219087566),(1044,571992890495352870),(1048,117112150016204),(1049,5570527285),(1053,15101280465),(1055,2140029502323630850052),(1056,139100905914420),(1057,1040449725718257799),(1058,572025875844210733),(1060,572010484829143110),(1063,34088551882790),(1064,53332622876704),(1065,8522967772538641825847),(1066,62871263855890825760309384),(1068,69827377856604),(1069,571992890495377446),(1070,6510256210),(1071,9408852901320436670624),(1072,1787969185918369801),(1073,46732801024005),(1074,68725651284021),(1075,1148544912935469256),(1077,140204578291884),(1078,562985691106377760),(1081,30240126844950),(1082,83015275585544),(1084,68723839262773),(1086,8389091381),(1087,1017903684128571477),(1090,562985691710447648),(1094,4095636594410358423596),(1095,10133700633),(1096,4685968447310448222249),(1097,490934144717930540),(1098,490941842641748012),(1102,139101174472756),(1103,137997098778716),(1104,3837386691972967055367),(1105,553978492522766369),(1108,106114483224628),(1112,6510256196),(1114,122610378350624),(1115,864791743836618804),(1117,53329065615377),(1119,117108257234996),(1121,959382182505422900),(1122,140204712845519),(1123,68725987008597),(1124,122602056810528),(1125,247720521641435143),(1129,38387896246746154290192452),(1130,118209782268051),(1131,139103053717710),(1132,1139528367697231896),(1136,391851654649405462),(1138,8389402677),(1139,68725651243061),(1140,8389042226),(1141,8389058613),(1142,120960574496901),(1145,1071986468787331217),(1146,6510272597),(1147,968391031027605556),(1149,122060220833942),(1150,15502729255),(1153,15033565217),(1154,138551351550127),(1155,1013431975908450337),(1156,1013431426824708302),(1157,118211795779732),(1158,8389320789),(1160,3837251556495415623705),(1161,247727118711201797),(1165,8389304402),(1167,106115691372716),(1170,77078245336349749439611014),(1171,1040455223679312073),(1172,118210789040275),(1173,118209782145156),(1176,38387490413869084560539692),(1177,124807187562548),(1178,490930296427233324),(1179,968384433085481113),(1181,91819959591047),(1182,124805576818740),(1183,68727664713788),(1185,1062973771504853198),(1186,69827377872990),(1187,140202833731744),(1188,1135017062092415026),(1189,14227931223),(1190,87971199107205),(1191,139101174423712),(1192,138551150108725),(1194,103912372674645),(1196,869298094457749649),(1198,1139516820879081524),(1199,126457259827241),(1201,16980590780),(1204,140204712501300),(1213,463918595878494230),(1214,4058752127208035786790),(1220,270245117787709446),(1222,1148541614467260563),(1224,1139537714150539464),(1225,1139540462862303355),(1226,14295203927),(1228,140203706032305),(1229,959350843269857414),(1232,1148557008301646037),(1233,139101174472878),(1234,563017027993190445),(1237,584376011005927966967048994868),(1239,436900846203641888),(1240,69827377872958),(1241,140202632265900),(1242,1135033556780195901),(1243,138004548583588),(1244,572025876515315760),(1247,117109934825524),(1248,116009483796532),(1255,140204712902846),(1257,1787959290313760772),(1258,30239321432071),(1260,138003139313814),(1261,3173083187703512612868),(1263,140202632208556),(1264,34088551653395),(1265,968374535937269895),(1267,69825498669088),(1269,1148540514956067020),(1270,1135033563357347945),(1271,1148544913673625776),(1272,13221855373),(1275,1035937877672665142),(1276,69822679752751),(1277,8322211925),(1278,712789),(1279,328785314934104086),(1282,4648867771589669011500),(1284,8389361723),(1285,69827176046639),(1286,123708548448429),(1287,2361444477154332344336),(1288,1013431975439507609),(1289,314456114820962973672685223952),(1291,414377900197355526),(1293,3837386676580274069545),(1294,68725651152941),(1295,68725651284027),(1296,468430992672219143),(1297,1148556459484610662),(1298,22542136057861),(1302,4686036001855554265096),(1304,69825297129531),(1305,140203236507838),(1306,130857387614409),(1307,140203236450505),(1308,360328107062009881),(1309,572024229395554336),(1310,572025876515348512),(1311,40134926139417),(1312,1040449725718405270),(1313,571987392802971689),(1314,122604070346814),(1315,123705863905296),(1316,140203236532443),(1317,1135030266232520901),(1318,1787959290313637892),(1319,15435898921),(1320,314474553411769481620194164789),(1321,855784546460942375),(1322,13422633001),(1323,4899151889),(1328,436895898267099168),(1329,38385424153325907137044505),(1332,999917329072046230),(1334,1139540462862303419),(1335,140202632290476),(1337,140203236368577),(1338,67103315660577396190797865),(1339,8302025742198798221365),(1340,1040449725382860936),(1341,16980082875),(1344,1148541614467727495),(1345,1824027674583752780),(1347,468430990793498671),(1354,981902929958609095),(1355,3837138962656105013255),(1357,110514207334535),(1359,118211795386501),(1360,3837386668332997222436),(1361,999917328266616967),(1364,61026586763311),(1365,4612122914325319295017),(1368,2089231806845254059076751080964100),(1370,15053106160834894725164),(1371,69827377766453),(1372,563017030878896181),(1374,123709890928846),(1380,9408911450314413629510),(1381,1148557008100319445),(1389,999917328870596761),(1391,1035927981531652233),(1396,4685909895568832258101),(1399,11073413173),(1401,3837386660635610390535),(1402,15839584420),(1403,15839584452),(1408,1842020078028251140),(1416,563000535318634528),(1420,1139534415213011077),(1422,6509764630),(1428,140204511650014),(1431,140202833731774),(1437,2089231806845254059076751081005060),(1438,118211594543254),(1440,117112082899092),(1441,572025878461554743),(1443,122060220809351),(1444,16980394148),(1446,4686035998007800373303),(1447,4362526773),(1448,1139528917520589001),(1450,53331213230105),(1451,35738289143833),(1454,1040449725516685447),(1457,123708548259973),(1458,1639370193921286188),(1459,14362312789),(1464,140204578554060),(1465,571992890495352854),(1466,571992890495377430),(1467,122060489285767),(1468,1040449724912705683),(1472,53330676531260),(1474,4685941425712012869679),(1477,120410952876127),(1478,139102919499972),(1483,53332018651161),(1484,51130982113313),(1487,549493036447866899),(1492,12214345781),(1493,1040453574142902404),(1500,1148548760823390391),(1502,563003285440069692),(1503,123709689569481),(1508,127008023060646),(1509,999917328065290393),(1512,1819489987679658030),(1514,1071986467445186736),(1519,563000534983155748),(1520,22542136057873),(1525,140204712976574),(1529,631406847849362325410199158806),(1531,77077802650529023699435670),(1532,1013416031782568089),(1536,1677860872),(1544,869295345343234214),(1548,123709957546129),(1549,1139534415213011092),(1555,40134926082070),(1556,391853303446970393),(1558,463918595274121235),(1559,468430989786751023),(1560,4058752127208774099017),(1561,47832447000584),(1564,4649011904371877331020),(1566,563017029335531597),(1567,88255421988844984502124548),(1568,1747425245675167748),(1572,9664471073),(1577,5704925261),(1578,53332152868889),(1586,463901001746030614),(1587,1819489987276906528),(1588,68725987065921),(1589,140204712976567),(1590,572013781216305199),(1591,122060220588179),(1592,16980246704),(1593,139103322054832),(1596,999917329071923353),(1597,15839125671),(1601,19647295310230786880356356),(1602,8389304373),(1603,463901001410486280),(1608,391847256133115929),(1610,963883583378350217),(1611,130857387704455),(1615,463904850171043881),(1616,53332018855968),(1617,53330676514864),(1620,40136536825881),(1625,968391028141875336),(1626,968374535937269896),(1628,572008833883758630),(1631,38387232159450402621153321),(1632,436884902143983641),(1633,38387232159441056772317225),(1636,68726725238869),(1637,968378385771577497),(1639,3837251556495415607321),(1640,1035941177416278183),(1641,69827377856572),(1648,572024229798355023),(1649,3099395315889243996164),(1650,3837359658831538552840),(1651,27808467073952805745115140),(1652,3837283095438514528281),(1653,68726725271643),(1654,68726724976693),(1658,30829748429675369062522886),(1662,35737685041193),(1667,468430992672546863),(1669,53332018733109),(1672,46733808082977),(1685,17114652870),(1688,29140413915141),(1690,572010483352567863),(1692,572024230267854903),(1693,30240126869509),(1698,563000536124137532),(1701,68726725247027),(1702,124807321936022),(1703,3557138473),(1705,1035911484024823841),(1707,17114652838),(1710,3557064723),(1719,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b941a2cbeb0dcd 0xb8c00d802106d7 0x62a1c6c45b00ea 0x6c1c6813f19fa) (w 0x62e03a82e905ca 0x6c29c83510699 0x23141e489ea869b 0xe363738351939e)) (q (w 0x62e171834d0316 0x9fc5de84851269 0x310213fc2bf048e 0xdbc2e5434d8b12) (w 0x13ea1c9c49d177a 0xc5c3ad84f70af2 0x1624320868d0726 0xf2624e82e905ca))) (q (q (w 0x2c42247cd570dc9 0xf2624e83c90272 0x2cea0c5c0750316 0x91c632802102a6) (w 0x6ac00882e905ca 0x86643853902f2 0x841a681d71945 0x321c0bc81ab0022)) (q (w 0xb8c4fd834b0a72 0xf240c580750036 0x62e1c4802180ea 0xbc3de80630545) (w 0xa8a1a6c6531a76 0x21cc1a681af0a7a 0x84c329848502ee 0xa8e24e8d3b048e)))) (q (q (q (w 0xd3624e8b650879 0x6ac0ac86290d22 0x11321e4c4eb0ce6 0xa8c1e444858c1a) (w 0x13aa151c49d090a 0xa8e15182cd859a 0x127421e82030899 0xd32101c2a30a7a)) (q (w 0x6a2151c6010d1a 0x5c422680170026 0x13ac14982030546 0x176c22d82cd093a) (w 0x62c01080750036 0x8647a86e08027 0x129c44940138026 0x1b8a03ac5c90b8e))) (q (q (w 0x294c48840138026 0x1bfc0b487311256 0xedc368859b0b2e 0x277c2cc85b915b6) (w 0xfe426f85ef0e2e 0x4c1718b2f0036 0x17220b4c9fd0dc2 0x6aa0c5c325120e)) (q (w 0xacc32881f90f3a 0x176c0c582ad057e 0x16942cd81690036 0x17bc2dc83b7083e) (w 0x4c1718b2f09be 0x1e9c31b89ee82d3 0x16820d4c4230ac6 0xe2c006416982d2))))) (q (q (q (q (w 0x3638b8725011e 0x150c346864d05ed 0x402101c3b90b8e 0x1bfc4db80238046) (w 0x4062a785970e16 0x85636284510429 0x18c04786ff0e35 0x5440808adb042a)) (q (w 0xbd40fc81ab035e 0x176c10182ad0526 0xedc2d285990b2e 0x3459785ef0b72) (w 0x137c4d985f10ac6 0x27f437082e307f2 0x40600d801302d2 0xafc0b4c16704d9))) (q (q (w 0x1b9c20f818b055a 0x166c2d285b9076e 0xfe426f89b30bde 0x62e17186e1165e) (w 0x5a6391819d02d1 0x153c29581670045 0x8ec19840238dfe 0x6c49f82ad02d2)) (q (w 0x17c42b185a50b36 0x1b8426f89b30bde 0xfe4373816993fa 0x27f4080818b0dc2) (w 0x257a080c2e30026 0x137c28385ef00fe 0x1caa03fcb2f0036 0x14f403f83770352)))) (q (q (q (w 0x26ca03fc01b0a72 0x73c370818b89be 0x4c4fe807f0202 0x4e4191401385c6) (w 0xafc14441018dc6 0x4060098100833b 0x120436c41a98db6 0x6a4371849d190a)) (q (w 0x1b920d4c1010712 0x1b9c5f58351193e 0xc7c162801b0026 0x2fda0fcc1a90026) (w 0xa0c2ac835d01b2 0x80e0bc84871436 0x273c1018a230be1 0x6c64f836a842b))) (q (q (w 0x194c0bb4289871a 0x5de24e884f0426 0x165c2dc8023076d 0x119c2f885ef0ad2) (w 0x10fa011c72314de 0x12140bb80230ac6 0x176c10180cb093a 0x7e4144801b04ee)) (q (w 0xa62011c0130352 0x286c1f0851d0722 0x146438179090e 0x1b941d786da8197) (w 0x13dc27a812d0196 0x4c2ed849d090a 0xedc1dc84c30036 0x8c37184e309ca)))))) (q (q (q (q (q (w 0x4c0d481f90512 0xc7c15686448047 0x1c92065c6e70026 0x11740fcc717060a) (w 0xc7a065c0230196 0x1b6a0cec323033a 0x32c0ce85db05f6 0xb82065c0230026)) (q (w 0x1b940cecd57081a 0x6c21a82770562 0x26641ff86c08407 0x1b6c27a83b70602) (w 0x130c27284e30bd2 0x8c21a849d0406 0x1b8437181010196 0x19143734023800a))) (q (q (w 0x4c18f82ad0586 0xb245ef40cb8046 0x6c0a98389093a 0x40424e849a8203) (w 0x8c06586e30712 0x80e002837c8203 0x7762e481dd0b89 0x9f40b78179091d)) (q (w 0x80c24e81dd0b1a 0x6c06580230026 0xc7a011c6e30202 0xb1401180130a9a) (w 0x32e28b8013063e 0x273c2f885630019 0x362e881f909be 0x95c23a4101990a)))) (q (q (q (w 0x163c3ed41f98206 0x246c50484850ca6 0x73c00687230956 0x17c42b185590316) (w 0x6c00286e109be 0xf4a006c0230196 0xb5432a8335025a 0x7e400687ff0476)) (q (w 0x137c0c5801b0202 0x8c00280cb0dc2 0xbec06586da801b 0x852006c00d0bb6) (w 0x1437084df02d2 0x9dc0ce418b8036 0x6c340818b0dca 0x32c3708013001a))) (q (q (w 0x293c006c023000a 0xf439840238036 0x6c29e80cb946e 0x14e422083c28317) (w 0x520fcc01b0a7a 0x14e438a8723190a 0x1b844fd801b0a7a 0xfd45b8401583f2)) (q (w 0x28cc5398d2b0f4e 0x231c39042158e16 0x8564fd821501ba 0x3760ce80dd0db5) (w 0x7e4370801b042a 0x30f444941f9802a 0x19442742159a96 0x19601181a90026))))) (q (q (q (q (w 0x158c0b18547018d 0x2bdc15c827c818f 0x127419d8d5702de 0x31c37089fb0106) (w 0x9dc371802300ca 0x1a5a009c0130352 0x187c007814b00f2 0x120c0478aa318de)) (q (w 0xddc4af871509be 0x3400d853d0a72 0x2efc5dc40658026 0x141c524819d0e56) (w 0x6c29e80650ac6 0x4c00689fd00fe 0x9dc0ce802280cb 0x4c4fe807f00ca))) (q (q (w 0x1e4a006c01b001a 0xe32009c9cf116a 0xab45c04023832e 0x1b9a032c7170c8a) (w 0xb8c03287e512d2 0x8e0cb86e30046 0x13ec3d784011569 0x1a341c9831b0eb6)) (q (w 0x18fc30086410cf2 0x1b8c032c49d143e 0x6c112821d0442 0x126a011c023001a) (w 0x8c1c4849d190a 0x8e00286e10dc6 0x109463880650e99 0x89410e82210d6e)))) (q (q (q (w 0x14e44af80150e8e 0x3410d801b0046 0xc6400986e6802b 0x6c0068c9f05c6) (w 0xf5432240138dca 0x1b8c28b80130dce 0xbe2009c203002a 0x84c0bb81f504fe)) (q (w 0x8e24e8a1d1a76 0x2874112821d00c9 0x6c0068065893a 0x164c126821480f3) (w 0x28140f7407f8b1a 0x30bc03f827d05f2 0x1b9424e8a1d02f2 0x6c00685db00f2))) (q (q (w 0xf7c00a80130dc6 0x1c5c68580b68027 0x560098a37007a 0x154c01ecc6b0dcd) (w 0xe243718013002a 0x6c0ce8344802b 0x5600a82770026 0xeda03cc19d0695)) (q (w 0xeda03fc5b90176 0x130c27184f51042 0xedc2a48bd48107 0x17bc2dc886b00fe) (w 0xc2c04186d90ae2 0x86c0098563093a 0x19437080dd001a 0x1400d800d002a))))))) (q (q (q (q (q (q (w 0x227c2f7407f8026 0x6740b180830a7e 0x4c2b1821b0616 0x8c3708277093a) (w 0x3400a807f0bb6 0x5637180050036 0x1c42011ca4d0c75 0x1e201ec18b007a)) (q (w 0xf413b80cb0a36 0x5429e801313f6 0xf94053403d8036 0x540fc803d0026) (w 0x213c0fa8a0480f3 0x1fc063802080ff 0x9dc50e806509d6 0x176c01e849d00f2))) (q (q (w 0x3400a81a50026 0x1744009c6e30036 0x564fe86e10dce 0x1ffc36d40218daa) (w 0x1b8408084df0db2 0xf6009802113fa 0x5434082e302d1 0x4c4fe80210dc2)) (q (w 0x5601e86e50036 0x1b8201eca0d14dd 0x1e600989fd0a0e 0x14e44af803d0e45) (w 0x1b8426f8079002a 0x86c00989fd0042 0x3636f801b001a 0x10e40748b470081)))) (q (q (q (w 0xe4443a8a688027 0xcb436c401586ba 0x3463c86bc8037 0x11ac65987b08043) (w 0x10e407b808701c2 0x1f1c17286d8807b 0x77c36e81f50dfa 0xafc436878b0642)) (q (w 0xe1c1ed86e70272 0x3421c80e9168e 0x292a020c00d1596 0x1e647b87d5076a) (w 0xb1463484a50665 0x10403c86bc80ff 0x19fa020c00d1596 0x2054171801306b2))) (q (q (w 0x364078800f0efa 0x1b1403c8469168e 0x3456584390e16 0x4c02086e28027) (w 0x1b9c565800c8027 0x3344022846e8083 0x10409f807e8107 0x3a009c6e30026)) (q (w 0x2634053c815153e 0x31e21c8a810d86 0x1b8a065c449001d 0x5940de40dd91ca) (w 0x15602a870a81c3 0x15203fc13900fd 0x4c36d40558262 0x6ca009c00d00ba))))) (q (q (q (q (w 0x406371800d1596 0x6d20a5c9d310e5 0x17ac03585690106 0x534066859b001e) (w 0x22a43e785b304da 0x8fc53782d502b6 0x17403c84390026 0x4e00681011596)) (q (w 0x1b9c035c07f0db5 0x340098acb017e 0x225467640138dc6 0x152421940798382) (w 0x9c40b0892a8107 0x3ec12987d1116e 0x3400981010ffe 0x16ec1d085568027))) (q (q (w 0x10e430c85690bd6 0x3400985070396 0x29e07880a68027 0x2fe00684390de1) (w 0xef2066c067147d 0x2894671414d968e 0x232c00a80db0b7a 0x111408489ff19ca)) (q (w 0x4c031800d0872 0x79c0358040802b 0x4cc00a41098202 0x4c29e81090db2) (w 0x2d1c07880ca802b 0x32e006843908d2 0x53200ac0150db9 0x26fc06440f18872)))) (q (q (q (w 0x3c400a825300d6 0x1b8c080800d0082 0x1c5c40986c2802b 0xfb2020c4391502) (w 0x364020877d05c6 0x10600680150d3a 0x32600680c70029 0x2fe05f88790d89)) (q (w 0xb8c05f83cf06ad 0x72c02080c90efa 0x3400a869d01b2 0x1a7406c8013184e) (w 0x110a020c00d002a 0x31c06586cf0d4a 0x242c19d85bd0ef6 0x12bc5a083b706ba))) (q (q (w 0x3a454087d108a6 0x5429e80410872 0x1b3a05fc00d0026 0x31c05f80070c12) (w 0xedc19d877b0b7a 0x114c5a0890b095e 0x4c29e80410fa2 0x3a41ae84391502)) (q (w 0x257a020c00d002a 0x540e580130a0e 0x1d9439740bf801a 0x1f442298abd0ef6) (w 0x104386873111d6 0x10e454081cb0026 0x3a41ae869d01b2 0x2fc00680151342)))))) (q (q (q (q (q (w 0x3640098c270042 0x1b7400a800d0d3a 0x4e00680150396 0x10e437388250019) (w 0x139427183b7001a 0x266c08d40158026 0x4b462480811966 0x5647280148043)) (q (w 0x10600984df0dc6 0x2fe21c88bf1681 0x14cc1db40c78d7a 0x3400984e509c6) (w 0x5406340418082 0x139427183b7001a 0x1b8c0208b550026 0x1b7200ac01309be))) (q (q (w 0x10600a800d015e 0x1a6200ac0150db9 0x3400980150986 0x137c37180410266) (w 0x5637480138026 0x1063938d0b0e79 0xd0a057c49f0e79 0x1b9a063c5ff05a2)) (q (w 0x169c52840c9956e 0x31a065c4c7099a 0x32842778a170002 0x133453086690c4e) (w 0x1b7c4288015098e 0x60c3b040c78dba 0xd42f3817f1552 0x2dcc3e0885b05d6)))) (q (q (q (w 0xca074ca31048e 0x4ac2e1833d0cca 0x17e2019c3710196 0x11e430a844d0a2a) (w 0x32e32982470d16 0x3c632983410899 0x332c19781871345 0x1c9c35d82fb047a)) (q (w 0x4e409b87510da6 0x4c38c8c850266 0x228c2f34101825a 0x253c36d41098bc2) (w 0x4e436c812d0192 0x32a080c0c70202 0x10417580e909e2 0x4c22d8313027e))) (q (q (w 0xcba074c101018e 0x1aec15682e3047a 0x10409b87610196 0x4b4009845b015e) (w 0x31c5cc81008083 0x10bc163825c8237 0x21743b08143089a 0x1b9a095c71b06e2)) (q (w 0xcf436b41378df6 0x116c01981368287 0x1b7417184f3025a 0x10408d812b0196) (w 0x116c063810101d2 0x31c080804115d2 0xce36f80c70266 0xc0c32f801d036d))))) (q (q (q (q (w 0x27b200ec50d047e 0x127c64281db0a8a 0x1b9c57785dc8083 0x2adc1238041018f) (w 0x1b7c0198101002a 0x14c0bd81ac8067 0x32141e687508083 0x5743e340cb89da)) (q (w 0x162c19e82b500a6 0x21742268343142e 0x125a029c4c71a9e 0x1d7415a85e10402) (w 0x353c42e83430b16 0x127c685837100a6 0x14e00980330196 0x17fc1a187630e61))) (q (q (w 0x14c00f8c85089a 0x6843458c8280a7 0x1132074ca4305d6 0xdc46a7885d0286) (w 0x4c22d849f0196 0x1132065c03300a6 0x25243b087c10ec6 0x14c12380cb003e)) (q (w 0x196c1a388d2803f 0x19ec3478155112a 0x169c0e08ced0c2e 0xeda029c4910942) (w 0x15fc2cb856d103a 0x7dc44640cb8b0e 0x14342a2857a8203 0xfc42f683b68237)))) (q (q (q (w 0x1274392412b8ff2 0x50e38e81378e42 0x32e3b885450195 0x32a0a6c7e70d91) (w 0x5c1a340cb8b6a 0x136426e882682b7 0x58625586c882bb 0x59615b82c90c75)) (q (w 0x23ca0b4c86319cd 0x7ac01d80a50132 0x256419b891f03d2 0x4aa01dc4270292) (w 0x1eca04cc4b702ba 0xdcc15d412b86f2 0x7cc0d74177881e 0x275450b417582ea))) (q (q (w 0x1374484815c82f7 0x3c07a8b3c82ff 0x62e0bf8c788307 0x1b8a0cbc2bd1a69) (w 0x2b7c0de41a18396 0x5543ca41a5836e 0x2ac20d4cc271602 0x142425841b3973e)) (q (w 0x12d20e0c18f051a 0x20c422940ef81de 0x19dc3508c1883b7 0x12344734145828a) (w 0xeda0efc10314ee 0x1dc2036cb8d00da 0xb9c44940cb8196 0x2cbc2b48bb883d3)))))))) (q (q (q (q (q (q (q (w 0x18ec67a814a83d7 0x27e43458cf48297 0x4fc175885b1046 0x7e00f86de83df) (w 0x1d9a0f9c21f0e99 0x1c7a0fac36317e6 0x36c07441f78c6a 0xb240a540e996ea)) (q (w 0x8a0a5c7610c5a 0x91c698802390fa 0x806305873a83f3 0x1c620fbc1f70e85) (w 0x1b9a101c00b0032 0x295c3564215882a 0x87e52b86b6843b 0x1c2a11dc5cd04c5))) (q (q (w 0x290c0fc405580aa 0x1d5c08989b083f3 0x2a1c4d8423d892e 0xbcc0b689310f8e) (w 0xd8c29b826f099e 0x2c368425790fa 0x24ac1cf425d878e 0x31c372426d9632)) (q (w 0x1cdc0198734818f 0x17c09e810a84ff 0x31e06386d880bf 0x152050c0a10dcd) (w 0x15625b821d0dda 0x7209ec0150dc1 0x87636d801d831e 0x35740a883830d51)))) (q (q (q (w 0x134028805913b6 0x9dc02f810b020a 0x1b9410e86e3027e 0x1b9a02fc6e1018e) (w 0xe2c319428984da 0xa24373818f0656 0x1b84063805f0dca 0x1d3c009874080bf)) (q (w 0xa264c882a0818f 0xa363a880130e85 0x1ae2149c18f0ef1 0xa6611f803b14ae) (w 0x16f202fc21500bd 0x54419d81ad11fa 0x14f42a285dd15ee 0x17c37282a180c6))) (q (q (w 0xeb42af405f8dce 0x52a151c66b086e 0x19bc2ca82a30006 0x1d8415b8165038a) (w 0x211412384170d26 0xe22285a701aa 0x1f0424e862d01e1 0x21141c5800304fe)) (q (w 0xe36c805f0dc6 0x754372821d0dc1 0xe02f80030dc6 0x14f4031829503f1) (w 0x3c6001805f0db2 0x169c5058707035d 0x7ec10980528297 0x52c14a81d5047a))))) (q (q (q (q (w 0x9dc371853d00c6 0xe00180f100be 0x3c636c88eb00bd 0x8fc00e803b043d) (w 0x3c400186e10db6 0xa4443082dc8007 0x98c31d82450496 0x179417182e702da)) (q (w 0xafc09386e5031e 0xe02f80f10006 0x179440d83c503d1 0x8f200ec2bf1572) (w 0x18c0a5829510fa 0xc02f81658a7a 0x52c00e80f104ee 0xc29e8063052a))) (q (q (w 0x1b92001c05f0b4e 0x3c400186e30526 0x63c2ef81b6803b 0x1b6c11f803b043e) (w 0x7602f80f1003a 0x17c00e8c2902c9 0x1c7a001c1230006 0x4f200ec7270026)) (q (w 0x2f436d403b8006 0x116c1c586e50dd2 0xe09180030076 0xfcc46b80cb0aed) (w 0xcc2a2857f0b0e 0x1b6c37086e3047e 0xc28d838b0dce 0xcfc318403b8bb6)))) (q (q (q (w 0x154100835f091a 0xa6438b40198032 0x1b6c01d80a10032 0x1b8c55b8019827a) (w 0x14fc41d863c8077 0x156c269847119d6 0x18fc4d887570cfa 0x15627685a7092e)) (q (w 0x26c4683859111d1 0x5b443e80550aba 0xec475823f0a6e 0x4f436d80190006) (w 0x181c3a440198246 0x15614f86e68077 0x17dc32d80510915 0x602028c6230c4e))) (q (q (w 0x30c4293897b006a 0x55c13285910b26 0x1d6201ac3630a6e 0x1f043b0868703ae) (w 0x17e43e8c2d01c6 0x164461881810a4d 0x5c13382650592 0x14dc0008059072e)) (q (w 0x8ea02cc87d06c6 0xd4050c2c901fe 0x21f402f805900a2 0x30b429b800506c6) (w 0x6429b800500aa 0x74c66740198006 0x16b4269403582a6 0x6bc29080d280a3)))))) (q (q (q (q (q (w 0x1dfc50784970cfa 0xd845aa8a57056a 0x5d401a83670d12 0x15629b876900c6) (w 0x148408480510bc5 0xc5c18d867d1222 0xd84344805517a2 0x5d401a8a3f06ce)) (q (w 0x1465aa853700c6 0x1a2413185911441 0x18341cd815a80ab 0x283c32d87ab0062) (w 0x295c15a877f0252 0x41c01a8055147e 0x28e41dd853700c6 0x14dc03181750b7a))) (q (q (w 0xc09e812300a2 0x300433a40318032 0xf2c03184cf0996 0x28e41c082230776) (w 0x802028c3630a6e 0x1a4201dc03b132a 0xec22f836f0352 0x30e40918035000a)) (q (w 0xeec1e58a3f09e6 0x14dc51c83810446 0x64018805106c6 0x26bc33440038006) (w 0x666b789e71506 0xc63b081d70f81 0x62001c0030d79 0x12cc2fa40198272)))) (q (q (q (w 0x14342a2830d1286 0x1eea01ac2d90616 0xe5201dc0f904b6 0x14620184a11a8a) (w 0x1562d382091091 0x14e29e805303f5 0xcec1f1852d0729 0xf1424c8af7112a)) (q (w 0xb2c17f881b0a7e 0x10240f5819c80b3 0x18fa02fc8670826 0x14f4002847d00a6) (w 0x1840ba87c680a7 0x14f4179828500f2 0x9bc179866900a6 0xd8c29e8005099e))) (q (q (w 0x154030828480a7 0x9bc1798053052a 0xd8c29e8005099e 0x44076810680a7) (w 0x98c0ab824b0002 0xad4131400184ce 0x7dc39f40118492 0x1e6100873680ab)) (q (w 0x15400982030e95 0x223c52040bd851a 0x34e00585f28197 0x1cc2076c12f1481) (w 0x1c72078c71b006a 0x1c3a07cc0350236 0x5a207fc71d021a 0x2c74085802f093e))))) (q (q (q (q (w 0x3b407c402f8266 0x1b9400180f10dce 0x7bc157876081e3 0x4140e1810a8213) (w 0x1b7406586df027e 0xc078813f0212 0x48c38d40cb8dca 0x3c6398872d0c0a)) (q (w 0x42628a8d111225 0x3e607881a101f1 0x10ac08380d90f59 0xcec53c844b009a) (w 0x249c03c82a7177e 0xde407c87490396 0x1b94065812301e2 0x854370813d0006))) (q (q (w 0x3c600186dc8197 0x1b6a07cc0310195 0x63c183859f1822 0x1b941bc81cf0db2) (w 0x3e406580f10246 0x7cc0d386e08197 0x32e37380cb01f3 0x34c08581330e8d)) (q (w 0x3a453187230346 0x116c06387c102aa 0x2f240b78a6281a7 0x3c406580d30f82) (w 0x3b40d040cb802a 0x116c01780fe81a7 0x8a4073402f8006 0x1b6a073c7130456)))) (q (q (q (w 0xbc07380e9821a 0x3c4091800301a6 0x3e437380cb0dca 0x244c41f402f8dce) (w 0x4401880df01b6 0x1b62065cb1d0266 0x5f406540d381d2 0x32e09e802f048e)) (q (w 0x1194065800301a5 0x3427e40cb8246 0x1c6c302872c81b7 0x4240ab40df8342) (w 0x1d84008863b0c4a 0x91c018817d0f82 0x4606980df00f2 0x1544fe80390401))) (q (q (w 0x4600880558486 0x46008876901a5 0x116c00880bd0039 0xc065812300aa) (w 0x1cca008c6e7005e 0x4200ec72b0026 0x3439e402f91ca 0x1e625084ba80ab)) (q (w 0x1a4430986290001 0x334c25685430d1a 0x28416588eb1036 0x1c32000c011027a) (w 0x1b6205ec71b011e 0x1b8c065c6db011e 0x17402a40d388c6 0xbc00180d281bf))))))) (q (q (q (q (q (q (w 0xda40d940d38002 0x2a4636884505de 0x169c1238c9101c6 0x1c7404785d28153) (w 0x1b8c4fe80bd00ba 0x1cb2047c0a908b6 0x27f406f40a9817a 0x34c04788eb0152)) (q (w 0xbc00880030002 0xbe11f85848003 0x1b82000c1230001 0x34374408f8396) (w 0xc04786dc8153 0x28409381be811f 0x1b7c15f8865094e 0x2f400180ca817b))) (q (q (w 0x298a047c011011e 0x3543e080230346 0x169c050808f1a76 0x1b7a011c0110002) (w 0x402e86e31556 0x1b7401180110006 0x2840df40018006 0x1b7402e83268047)) (q (w 0x4f4000c0030002 0x27f40ef805480bb 0x402e80110596 0x4406e80030dba) (w 0x27ec20240018d7a 0x3cc5b183848007 0xfdc37181c1100a 0x41ee85310336)))) (q (q (q (w 0x2fe414d85548023 0x2ca202ac001047e 0x206408e405d8c8e 0x7345ae8815001e) (w 0xc2c20e82590872 0x1552047c50d061a 0x28611f8bf9042e 0xc3405084770db5)) (q (w 0x1c5a05ec0010026 0x2841448725169e 0x4c286830d011e 0x51c281408f8002) (w 0x66c23b86d88197 0x25442aa40d38002 0x66c009823f0142 0x138402e40a18002))) (q (q (w 0x2f4385405d8826 0x170406980a10a1a 0x400881ed011e 0x4c37286e90dc2) (w 0x702008c6e30dc2 0x1ba2047c001100a 0x23a023c001008e 0x11dc373408f883a)) (q (w 0x4401c808f0db2 0x96402a86da811f 0x23c00886e30072 0x17602e869e80ab) (w 0x15637180550dd2 0x1b7a047c1150001 0x1b9400889fd00aa 0x205405a862e8023))))) (q (q (q (q (w 0x10e43828b5d001e 0x420e850d0dc2 0x11e02386d880ab 0x4402382930db1) (w 0xefc023c0550a36 0x28609e80558072 0x11c28d81970021 0x42023c6db0142)) (q (w 0x2842d3851b1016 0x15401a86e08143 0xd605086e7008e 0x642023c1ed0065) (w 0x4023803511d6 0x15601a851b0022 0x1cf427e85130e4d 0x192c38740a1801a))) (q (q (w 0xd402a822f0e16 0x28428d80110996 0x1b8428d8011006a 0x3252050c0350322) (w 0x14c41ee83030aca 0x21c18140bd831e 0x3438c818f017a 0x40508055006a)) (q (w 0x1c3c22c870c817b 0x2f42658055045e 0xd4373851b0022 0x7040778302817b) (w 0x15401a870f031e 0x2f2069c0010142 0xc0a05ec0d30fde 0x34e0008087031e)))) (q (q (q (w 0x2f406988f50e1d 0x15401a851b0022 0xd402386e10142 0x46000851b0022) (w 0xd63708039077d 0x423d80ef011d 0x15600886e4808f 0x14a4328829704c5)) (q (w 0x11c096878b0642 0x1b7415f83630db2 0xa3c6a68082811f 0x2cbc55e88ed100a) (w 0x13fc20981da8107 0x8dc2df83550222 0x11c04187e502be 0x1b8c04789f701ca))) (q (q (w 0x436d805500d6 0xe437380350022 0x1b62023c0010242 0x1ee435b4035806a) (w 0x794380406b8e5e 0xfac27484b5047e 0x20e0008011060a 0x20c06c81f50db9)) (q (w 0xc142e786a700d6 0x1ba411f80010022 0xd404286e30072 0x3a035c001008e) (w 0xec427484b501c2 0xd403580e5047e 0x1b9c00080470022 0x1b8400081210072)))))) (q (q (q (q (q (w 0x15412b86dc806b 0x1b9c0008121006a 0x1b8419386e10072 0x228428a85fc806b) (w 0x194c2c7844d0c76 0x127c42e8031056a 0x2e1401286df0ec2 0xc600886e5048e)) (q (w 0x27c4354808110a9 0x13ec0e483ff080e 0x242c010848d047e 0x205437386dd08a6) (w 0xc401984390836 0x403b80350026 0x17ec63d81ba8043 0x21c3738545047e))) (q (q (w 0x401a80130022 0xcc06b89ec8063 0xd400880210062 0xd400a8ab700ee) (w 0x51c11f83388043 0x2b437140318e92 0xd4023c0010dce 0x1b6403b802111d6)) (q (w 0x28c5c58a948043 0x1b7c0a782ab10a2 0xf407b801302ee 0x40438cb5025a) (w 0xf627680350042 0x4b401e80930f41 0x8407b8087196a 0x12c201ec0350002)))) (q (q (q (w 0xcc3218193031a 0x401080f70022 0x89c25a4055806a 0x401080f70022) (w 0x4b41d5406b806a 0x401080f7196a 0x1543714081806a 0xaf40404083807a)) (q (w 0x3dc041806b0f42 0x15401a80010042 0x71c380403d807a 0x8fc23081bd030e) (w 0x4c02ac0f7010e 0xd401080010022 0x106c3214081807a 0x4400080810066))) (q (q (w 0xce01e8021006a 0x10a41768c850061 0x40c65a80950652 0x15420c831304ee) (w 0xd400080110026 0x1540c9803d0042 0x8400880130066 0x4601e80350002)) (q (w 0x51c65a808700d5 0xf401080350002 0xaf44c440118022 0xb409c80110582) (w 0x9400080f707a2 0x9640a84108043 0x31e400980211086 0x407b8439167a))))) (q (q (q (q (w 0x1b7a010c6db00ee 0x1b8c36d80211a16 0x1f5c0c54021802a 0x1b9c64286df01ee) (w 0x6e00080210036 0xc72016c3a50021 0x9b436f8343091a 0xaf40168a470d52)) (q (w 0x4010801b1752 0x1f40d8401b8db6 0xc609581b08043 0x1b7c69d828110b9) (w 0x44000810302f2 0x116c00081210db2 0x28d2019c6e30dca 0x3d45d582ab07f6))) (q (q (w 0x3a004c3790012 0x240108b790aa2 0xcc00080130013 0x51c2ea83488043) (w 0x169c000801b0042 0x401080ad0dce 0x8622d813d0036 0xe2c08680c90dc5)) (q (w 0x24da019c0210036 0xd600d8001028e 0x1d2c472810d0519 0xe2c009845b0066) (w 0x293c01080350036 0x400980090022 0x15f434280308043 0x284421184dd0052)))) (q (q (q (w 0x4c0008021028e 0x11541e840218036 0x4c0088c6501b2 0x6c3b98001015a) (w 0x7a014c6e50042 0x1b8c01480318042 0x6c00086e7015a 0x2adc06586e28053)) (q (w 0xce014801b0002 0x4f4019829d0051 0x23ea014c6d908b6 0x2d7440a8b3d0822) (w 0x29c00040338872 0xa40098032806b 0x10e45ae80350002 0xce27680010052))) (q (q (w 0x23ec37187d702fd 0x10e45ae80a70066 0xc4014c0010052 0xa414e801b008e) (w 0x12c59e80248053 0x7c07b843918f2 0x6c009800109da 0x7e37180290042)) (q (w 0x10c1db80910149 0xec46a837f0472 0x3c2108929041a 0x253408c89e3011a) (w 0x4400f81470fae 0xa407b801b0042 0x8436e401b8002 0x6e008801b0a7a))))))))) (q (q (q (q (q (q (q (w 0x6c00fc9950dc1 0x9600d86e08043 0x82014c10f0001 0x92018c6d911d6) (w 0xeda018c0311296 0xce4a3867709b6 0x8201ac85f0d7d 0x8a01dc6e311ca)) (q (w 0xb2c40d8127095a 0x1aa2011c0210dd2 0xec0118145005a 0x73c48f40238002) (w 0x1b6c37280c300b2 0x401d80290062 0x8401480530022 0xb601180250022))) (q (q (w 0x9401488330ea5 0xb4374403d8596 0x98c3588500805b 0xe6401e83ff0986) (w 0x1c8c357836300c2 0x94014803b0022 0x51c01a403d8596 0x17c01e40358002)) (q (w 0x8c0168145006a 0xa41c580310036 0x4401080010076 0x1601280050dbe) (w 0x400dc53d021d 0x92000c0050022 0x11ca000c001064e 0x60a002c2eb02f2)))) (q (q (q (w 0x112421c88bf0d2a 0xdfc0fe40118002 0x200c59e402196ba 0x10e43ea844911ae) (w 0x17e2011c0010dce 0xdc30a82210612 0xd9c12680ab01d6 0x330c2ae88290506)) (q (w 0x14f4448855b02f2 0x8c00f402585d6 0xa600082da8047 0xc34167880d039a) (w 0x4286825f0616 0x4144f0827a805b 0x4c4190882313f2 0x654007403185d6))) (q (q (w 0x1cc1d340358fa2 0x41a783bd06f6 0x3ec3e884be806f 0x175c22782728077) (w 0x7fc190403d8002 0xab404c86db05d6 0x165c2cf803d113a 0x18ac2a286111692)) (q (w 0xe601c813d0002 0xe2005c00b0db5 0xea01cc6e70046 0x4ec01c86d90002) (w 0x18ac0f140398dce 0xee00083e704a6 0x1aa2011c0230d79 0xd3c1de806d1176))))) (q (q (q (q (w 0xf636e800116a2 0x1b435a890317c1 0x72c5a8834f077a 0x57405940438002) (w 0x1cb460d84b7018a 0x1b9c011803d0086 0x8a01ec0010072 0x10e01e803916aa)) (q (w 0x186c2ec85971355 0xc4390889d12c6 0x42a2877502a2 0x12e00080cc808f) (w 0x1c4c02582190e41 0xa843a58747008e 0xf401180430132 0x437380130072))) (q (q (w 0x5ac3364013803e 0x1f8200fc00112ba 0x29ea011c0010c56 0x2dda01cc00105a6) (w 0x81c1db800f08fe 0x18ac00887d50892 0x4600080bf0002 0x6940de81490115)) (q (w 0x8fc28184a3036e 0x4401b862b005a 0x11408b40118002 0x784007806f036a) (w 0x230c12a82df06b2 0x9d44e08271040e 0x18ac00985c1117e 0xf635e80378002)))) (q (q (q (w 0xf4021c00103cd 0x130c53a89b4807b 0xbac2e087571036 0x2d4010880c808f) (w 0x23dc21c8b5d001e 0x123402380010892 0x1b8400080130faa 0x4a010c6db007a)) (q (w 0x5441394047824a 0x5c441481ab048a 0xab41598101111a 0x26c465f82fd134a) (w 0x6c00082eb0b4e 0x20643c883b707b6 0x1b8c0008013117e 0xf401086db008e))) (q (q (w 0xda00dc0430d7a 0x142010c001000e 0x1a4c34d864905ae 0x131450d82e90ac2) (w 0x9841b1897d0992 0x1e201bc53d02f2 0x14fc2e385c505ae 0x169410281f10b02)) (q (w 0xf6c1f789250332 0x355c206819d0ac6 0x412f88671a56 0x9dc01b86e50dd2) (w 0x4c09e845b0242 0x19241438050806f 0x286c54385610d26 0xd8c4be84c9098a)))))) (q (q (q (q (q (w 0x10e29e817904c2 0xab422b850f04e5 0x160429f85c70b8a 0x2b243e585a5040a) (w 0xd741fa83ef124a 0x34ac206819d0ac6 0x10c391825f10ce 0x22fc13b80370e4e)) (q (w 0x4f422d8121000e 0x8408780010026 0x412840378036 0x291c01986e88087) (w 0x1b92019c4130a22 0x48401986e900be 0x22fc40c83b708b6 0x1c8a019c0010f22))) (q (q (w 0x1c9c270805f019e 0x116c09080070066 0x1e4445f8819076e 0x1b8c08780010a7a) (w 0x6c010813d006e 0x221404f401b8d7a 0x330409f89a50282 0x4c36d85a705d6)) (q (w 0x62401a40218036 0x8fc25181b7034a 0x431582770042 0x4c2d38ce10043) (w 0x28ea019c6e30a36 0x40c01680211aa6 0xcc00985a70036 0x8401687468043)))) (q (q (q (w 0x22457a40218066 0xcc010873f0e82 0x4f400080130c56 0x6f40268c328043) (w 0xb6000862b047e 0x1b8c00d8c550041 0x2d5c175813c8043 0x6c36d8013058a)) (q (w 0xcc00886e08067 0x11b2008c02104ee 0x2694141824d06ca 0xbac69c8b7311c2) (w 0xce07185a703b2 0x1b9201ac5370465 0xcc01a86e900ba 0xce276801300ae))) (q (q (w 0x216466981290ed9 0x7643918af50a7e 0xd6000862b0026 0x17404d85730e45) (w 0xb401980350e4e 0x6c00880570716 0x74450940118042 0x5e43ba8c8702ea)) (q (w 0xd1a010c0630a7a 0x5c1e08c3f012e 0x321c010809d19d2 0x18c29e81790eea) (w 0x15a00bc0010b4e 0x140c3714021947e 0x8409681330dc2 0x5e00b8a3e8043))))) (q (q (q (q (w 0x8600880210035 0x840088c2900ad 0x63401d40118036 0x1b6200dc4bf0fa2) (w 0x170418840118022 0x4405b86bd0002 0x4e000803d0026 0x28fa00dc0010035)) (q (w 0x1b6c0008375025a 0x4400d80570096 0x132c63440118026 0x6e26a88588027) (w 0x3c06088b10d91 0xb4c013822d007e 0x24cc49e833b1082 0x442a28b490c22))) (q (q (w 0x24ea010c0010c56 0x2c42548a9b029e 0x18ac0f680870092 0x232423740278002) (w 0x95413882350b3a 0x6f402483a10272 0x3f4252806f01ea 0x13b418980270c56)) (q (w 0x12a2016c0010022 0x1cf2019c00f00f6 0xb4019403580e2 0x44103802701fa) (w 0x427683130c56 0x1b4c0a6801a804f 0x18ac00880270d92 0x437080210dce)))) (q (q (q (w 0x4f2010c011001a 0x14e455040278036 0x1ca40128738805b 0x1fc37340378e7a) (w 0x3ac30e86668077 0x14741278a2106da 0x330c41482830ab6 0xbac0bc8891004a)) (q (w 0x4e400c8c66804b 0xf653681cc8033 0x9c0a8802d0dc9 0x1b7c373849d00ca) (w 0x4400684ed0012 0x1ec407a846a804f 0x16c42ce8353001e 0xfe00082071692))) (q (q (w 0x109406087b10751 0x89402686bb022e 0x1401681ad1006 0x1b94000853902f2) (w 0x9c01f815102d6 0x13b4008800d0012 0x4f2004c6d90002 0x151457a895f004a)) (q (w 0x31c00c872e804f 0x662a28af5004e 0x74020805b0735 0x6b428f8025015e) (w 0x3401b8179005a 0xf2012c6e512be 0x26442d485671082 0x640a88167004a))))))) (q (q (q (q (q (q (w 0x24008803b0a8a 0x1b8401086d90002 0x4436f40098d7a 0x1c740a1801a8033) (w 0x10a010c4ed0022 0x2102004c6bd0012 0xcc499806f0172 0x18ac10385dd1692)) (q (w 0x4c01a40258002 0x18ac01286e70972 0x40048011001a 0x9e429838e8027) (w 0x9a016c2eb197e 0x1b9c175802d0a72 0x124c3c04027969a 0x44013870f026a))) (q (q (w 0x36c01d402788b6 0x4422d8013004e 0x2d3400140138012 0x3400986c30da6) (w 0x82001c0090022 0x1c9c22d83b30c56 0x1c38e89fb001a 0x1c8a009c0010022)) (q (w 0x14e4223885904f2 0x34393853b0026 0x1c7409b89fb085a 0x116c00383b309da) (w 0x2435e80010022 0x4405440038006 0xc5cb80188013 0x4413540038db2)))) (q (q (q (w 0x159c2d440138002 0x443738039039a 0xff2010c00104be 0x1b3401186310826) (w 0x960008003004a 0x94a013c00104e1 0x412a402d8002 0xde0008158806b)) (q (w 0x83a01dc00102d5 0x4420403d8002 0x10600080d0807f 0xf5a023c0010ce1) (w 0x405b404b8002 0x1460008162809b 0x9a2029c00104bd 0x431540558002))) (q (q (w 0x1e000800680af 0x19a027c001009d 0x401540598002 0x16e00082068057) (w 0xf9a02fc0010b51 0x433640618002 0x19e00081b880cb 0x3ea035c00107f9)) (q (w 0x4118406d8002 0x1ce00080fc80e3 0xca000c0010911 0x1de02b805b0f6e) (w 0x1b82012c0250dcd 0x9400c89fb000a 0x1b1203cc0070db6 0x1b3446c825d000a))))) (q (q (q (q (w 0x1b9c001801100f2 0x27ec09e4025804a 0x8d2012c0250032 0x1240088077054a) (w 0xcc03780b1008a 0x1b8c2d0805700b6 0x6f41d08035004e 0xc02d803300de)) (q (w 0x6435e80570a36 0xce00186e2804f 0x1602180050029 0x156c41489a5033d) (w 0x169c17588910aba 0x344fe86b30cc2 0x14008800702f2 0x1600c8025004e))) (q (q (w 0x26942c9824d0d05 0xbac414824107c6 0x14e42d381791986 0x1600286bc804b) (w 0x159c2f1803f1325 0x151402f89910ab2 0xa420540278022 0x8601086e4806b)) (q (w 0x1d3c0d2821b1371 0x187c0098073120a 0x1704008805700b6 0xb0c089403f800e) (w 0xbf43ab89b10566 0x17044da82fc8087 0x7c40cc404585d6 0x15642978c970086)))) (q (q (q (w 0xbac022850d1362 0x84008800d007e 0x27f409e80050066 0x1b8400386db0032) (w 0x1f1a003c01913fa 0x6141db84a7006a 0x151c1f488591992 0x1444d28b430a7e)) (q (w 0x4417589b10ab2 0xc2c2d380530a1a 0x26c41788892806b 0x1441ad85590772) (w 0x77429f803b15ee 0x584504885910fe 0x1b4c36585a70fb2 0x1b3c286805d13fa))) (q (q (w 0x640088021000e 0xe72002c033000a 0x104c035400798a6 0x18c2010c0230c62) (w 0x1b9c01183a300aa 0x2d5a011c0570846 0x15c39883a3055a 0xa3417580230062)) (q (w 0xcc010800508b6 0x1b7c0b9801a8047 0x6e17580030022 0x5422d80570046) (w 0x164c00386de8047 0x22442ad8cb91052 0xbac22d80030022 0xf4105400782f2)))))) (q (q (q (q (q (w 0xee01c811f18e6 0x1cc201ec7d90e9a 0xbac37280270062 0x72003c007007a) (w 0x1c146803b1952 0x94372400788b6 0x1c00886df006a 0x5400280330046)) (q (w 0x5661e839c800f 0x6c02b81310a81 0x169c4d286df13fa 0x1acc17586f50dce) (w 0x1c0028011001a 0x69410881b6800f 0x108c36d823f005e 0x4a00dc0570fb2))) (q (q (w 0x6c00c86e70df2 0xcc0108057000e 0x2e00586e68027 0x6e21d803b0e49) (w 0x216429f822b0af9 0x24d200ec4230956 0x1b6a010c44d03ba 0x4400686df003a)) (q (w 0xcc00d813d0fb2 0x36002845b000e 0x2e003800b0065 0x5e00880170e51) (w 0x9f42ad85930029 0x5e42d389b10eae 0x12ac0108858802b 0x5c00a82ef05e2)))) (q (q (q (w 0x3422d80070006 0x2c2d380050026 0x443518050800f 0x2ec03482a8802b) (w 0x73401483b70772 0x542ac8567128a 0x28b4255817a802b 0x5e4af872f00c6)) (q (w 0x5200dc00d0db9 0x14c286845b0006 0x6c0318a2d0616 0x2c0038019002e) (w 0x29540028013001a 0x116c09e8013001a 0xc00886f28007 0x36414540038db2))) (q (q (w 0x184156802d020a 0x3a002c00300b2 0xc02b804b00b6 0x1e001806d0d7a) (w 0x1b6a005c90d0dc1 0x36001806100e2 0x2d9c002c005000d 0x1400540078032)) (q (w 0x1600680070032 0xac32789d90081 0xb4025880500ce 0xc4c35e80390006) (w 0x1e00186e7009e 0x28fc21884a7061d 0x2f2a005c6030736 0xc016804b0c9e))))) (q (q (q (w 0x403382e3148a 0x618986bd0006 0x10a005c00b0009 0x2c5798a97062a) (w 0x189401b86590c7e 0x169c03a8a250c76 0x41608a3d07b2 0x1400180590032)) (q (w 0xc002804d149e 0x637080070012 0x4002c9fd0031 0x255437340018db6) (w 0x400f8065008e 0x64001802d0dc2 0x880a9000a 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),Z2016,Z3323⟩,⟨Z184,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3755⟩,⟨(R Z564 u79 79),Z1583,(R (R Z2482 u108 108) u128 128),Z4038⟩,⟨(R Z957 u17 17),Z1810,(R u120 (R Z2908 u116 116) 120),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),Z1193,Z2052,Z3446⟩,⟨Z396,(R u85 Z1482 85),Z2343,Z3866⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z4070⟩,⟨Z990,(R (R Z1865 u108 108) u116 116),(R u121 Z2944 121),Z990⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1227 120),(R u121 Z2106 121),Z3525⟩,⟨Z488,(R u14 Z1514 14),(R Z2380 u78 78),Z3923⟩,⟨Z797,Z1727,Z2773,Z4126⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z3158,(R u21 Z1046 21)⟩⟩,⟨⟨Z160,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3644⟩,⟨Z521,(R Z1551 u78 78),Z2416,(R (R Z3971 u15 15) u79 79)⟩,⟨Z923,Z1771,(R (R Z2830 u53 53) u56 56),Z923⟩,⟨(R u85 Z1104 85),(R u37 Z1961 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),(R Z2034 u56 56),Z3328⟩,⟨Z188,(R (R Z1389 u92 92) u123 123),(R u101 Z2322 101),Z3773⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1592,(R (R Z2487 u108 108) u128 128),Z4049⟩,⟨Z968,(R Z1817 u97 97),(R u57 Z2923 57),Z968⟩⟩,⟨⟨(R u65 Z71 65),(R Z1206 u56 56),Z2059,Z3496⟩,⟨Z405,(R u85 Z1493 85),(R u14 Z2347 14),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u14 Z687 14),Z1635,(R (R Z2619 u59 59) u179 179),Z4103⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1869 u108 108) u116 116),(R u57 Z3111 57),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3557⟩,⟨Z500,Z1518,Z2387,Z3929⟩,⟨Z823,Z1749,(R u120 (R u114 Z2792 114) 120),Z4139⟩,⟨(R u85 Z1062 85),(R u101 Z1933 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1062 85)⟩⟩,⟨⟨Z172,Z1322,(R (R Z2219 u108 108) u123 123),Z3661⟩,⟨(R Z533 u15 15),Z1558,(R Z2432 u79 79),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u114 Z928 114),Z1782,(R u120 Z2840 120),(R u114 Z928 114)⟩,⟨(R u85 Z1110 85),(R u37 Z1972 37),Z3257,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1168 85),Z2044,Z3384⟩,⟨Z289,(R Z1393 u123 123),Z2332,Z3817⟩,⟨Z602,(R Z1605 u79 79),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4055⟩,⟨Z972,Z1825,(R u57 Z2927 57),Z972⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1217 120),(R u57 Z2074 57),Z3503⟩,⟨(R u65 Z434 65),(R u14 Z1503 14),Z2358,Z3906⟩,⟨(R u14 Z789 14),(R (R Z1654 u92 92) u128 128),(R (R Z2644 u116 116) u123 123),Z4112⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1889 101),(R Z3129 u53 53),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z150,(R Z1256 u17 17),(R (R Z2164 u108 108) u122 122),Z3610⟩,⟨(R Z507 u78 78),Z1530,Z2399,Z3938⟩,⟨Z883,Z1753,(R u114 Z2796 114),Z4167⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),(R (R Z3205 u122 122) u128 128),(R u21 Z1077 21)⟩⟩,⟨⟨Z176,(R (R Z1338 u92 92) u122 122),Z2276,Z3668⟩,⟨Z542,Z1571,Z2439,Z4022⟩,⟨Z941,(R Z1791 u33 33),Z2850,Z941⟩,⟨Z1129,(R u101 Z1986 101),(R (R Z3262 u123 123) u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,Z2048,Z3427⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1462 21),(R u14 Z2339 14),Z3824⟩,⟨(R (R Z616 u92 92) u108 108),Z1614,(R (R (R u114 Z2593 114) u116 116) u122 122),Z4064⟩,⟨(R Z983 u81 81),(R (R Z1843 u44 44) u164 164),(R u121 Z2940 121),(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),Z1222,(R u121 Z2093 121),Z3519⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),Z2369,Z3916⟩,⟨(R u14 Z793 14),(R (R Z1658 u92 92) u128 128),(R u60 Z2656 60),Z4117⟩,⟨(R (R Z1039 u92 92) u116 116),Z1905,(R u121 Z3143 121),(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z156,(R u121 Z1274 121),(R (R Z2169 u108 108) u122 122),Z3635⟩,⟨Z512,Z1541,Z2409,(R (R Z3965 u15 15) u79 79)⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1758 114),Z2806,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1082 21),Z1957,(R (R Z3210 u122 122) u128 128),(R u21 Z1082 21)⟩⟩,⟨⟨Z180,Z1355,(R u37 Z2287 37),Z3694⟩,⟨Z554,(R Z1577 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4032⟩,⟨Z945,Z1799,(R u120 Z2888 120),Z945⟩,⟨(R u21 Z1140 21),(R u101 Z1997 101),Z3319,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1154 u151 151),Z2022,Z3325⟩,⟨Z185,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3756⟩,⟨Z565,Z1584,(R (R Z2484 u108 108) u128 128),Z4041⟩,⟨(R Z959 u17 17),Z1811,(R (R u120 Z2909 120) u128 128),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z68 65),Z1196,(R u120 Z2054 120),Z3488⟩,⟨Z402,(R u85 Z1487 85),(R u14 Z2344 14),Z3868⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4072⟩,⟨Z992,(R Z1866 u108 108),(R (R (R u121 Z2945 121) u122 122) u123 123),Z992⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1228 120),(R u121 Z2109 121),Z3545⟩,⟨Z489,Z1515,Z2382,Z3924⟩,⟨Z820,Z1730,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4131⟩,⟨(R u21 Z1050 21),(R u37 Z1911 37),Z3178,(R u21 Z1050 21)⟩⟩,⟨⟨Z161,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3645⟩,⟨Z522,Z1553,Z2420,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u114 Z924 114),Z1773,(R u120 Z2837 120),(R u114 Z924 114)⟩,⟨(R u85 Z1106 85),(R u37 Z1969 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),(R Z2035 u56 56),Z3352⟩,⟨Z189,(R (R Z1390 u92 92) u123 123),Z2325,Z3774⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1597,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4050⟩,⟨Z969,Z1818,(R u57 Z2924 57),Z969⟩⟩,⟨⟨Z87,Z1213,Z2064,Z3498⟩,⟨(R u1 Z420 1),Z1496,(R u14 Z2348 14),Z3900⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1640,Z2639,Z4104⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1870 u108 108) u116 116),(R u57 Z3112 57),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3560⟩,⟨Z501,(R u14 Z1519 14),Z2388,Z3930⟩,⟨(R (R Z824 u78 78) u79 79),(R u114 Z1750 114),(R u120 Z2793 120),Z4140⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨Z173,Z1331,(R (R Z2220 u108 108) u123 123),Z3663⟩,⟨(R Z534 u15 15),Z1560,(R Z2434 u79 79),Z4017⟩,⟨(R u114 Z929 114),Z1785,(R u120 Z2841 120),(R u114 Z929 114)⟩,⟨(R u85 Z1111 85),(R u37 Z1974 37),(R (R Z3258 u123 123) u128 128),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1169 85),(R u120 Z2045 120),Z3422⟩,⟨(R (R Z297 u69 69) u78 78),(R u21 Z1449 21),(R u14 Z2333 14),Z3820⟩,⟨(R Z612 u92 92),Z1606,(R (R (R u114 Z2589 114) u116 116) u122 122),Z4056⟩,⟨Z980,Z1831,(R u57 Z2928 57),Z980⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),(R u57 Z2076 57),Z3505⟩,⟨(R u65 Z437 65),Z1504,Z2361,Z3908⟩,⟨(R u14 Z790 14),(R (R Z1655 u92 92) u128 128),(R (R Z2645 u116 116) u123 123),Z4113⟩,⟨Z1016,(R u101 Z1891 101),(R u121 Z3132 121),Z1016⟩⟩,⟨⟨Z151,(R u121 Z1265 121),(R (R Z2166 u108 108) u122 122),Z3612⟩,⟨(R Z508 u78 78),Z1533,(R Z2404 u15 15),Z3939⟩,⟨Z894,(R u114 Z1754 114),(R u114 Z2797 114),Z894⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),(R (R Z3206 u122 122) u128 128),(R u21 Z1078 21)⟩⟩,⟨⟨Z177,(R Z1339 u122 122),(R u37 Z2278 37),Z3670⟩,⟨Z546,(R Z1574 u15 15),Z2444,Z4024⟩,⟨Z942,Z1796,Z2851,Z942⟩,⟨(R u21 Z1130 21),(R u101 Z1987 101),(R Z3263 u123 123),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,(R u120 Z2049 120),Z3428⟩,⟨Z372,(R u85 Z1475 85),Z2340,Z3825⟩,⟨(R (R Z617 u92 92) u108 108),Z1620,Z2594,Z4067⟩,⟨(R Z985 u81 81),(R (R Z1844 u44 44) u164 164),(R u121 Z2941 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1223 120),(R u121 Z2096 121),Z3521⟩,⟨(R u65 Z446 65),Z1511,Z2372,Z3917⟩,⟨Z794,Z1712,Z2657,Z4122⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1906 37),(R u121 Z3144 121),(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z157,(R u121 Z1277 121),Z2170,Z3639⟩,⟨Z515,Z1544,Z2411,(R (R Z3966 u15 15) u79 79)⟩,⟨Z920,(R Z1760 u97 97),Z2823,Z920⟩,⟨(R u21 Z1083 21),Z1958,Z3211,(R u21 Z1083 21)⟩⟩,⟨⟨Z181,Z1358,(R u37 Z2290 37),Z3701⟩,⟨Z558,(R Z1578 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4033⟩,⟨Z946,Z1800,(R u120 Z2901 120),Z946⟩,⟨(R u21 Z1141 21),(R u101 Z1998 101),Z3320,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),Z2026,Z3326⟩,⟨Z186,Z1379,(R u101 Z2313 101),Z3765⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1586,(R Z2485 u128 128),Z4043⟩,⟨(R Z962 u17 17),(R Z1813 u97 97),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R u120 Z2056 120),Z3491⟩,⟨Z403,(R u85 Z1488 85),(R u14 Z2345 14),Z3871⟩,⟨(R u14 Z674 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4077⟩,⟨Z996,(R Z1867 u116 116),Z3105,Z996⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2117,Z3547⟩,⟨Z495,(R u14 Z1516 14),Z2383,Z3925⟩,⟨Z821,(R (R Z1735 u33 33) u50 50),(R u120 (R u114 Z2790 114) 120),Z4132⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z163,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3649⟩,⟨Z528,Z1554,Z2425,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u114 Z925 114),Z1774,(R u120 Z2838 120),(R u114 Z925 114)⟩,⟨(R u85 Z1107 85),(R u37 Z1970 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),Z2042,Z3359⟩,⟨Z190,(R (R Z1391 u92 92) u123 123),Z2329,Z3810⟩,⟨Z592,(R Z1600 u79 79),(R u121 (R u114 Z2516 114) 121),Z4053⟩,⟨Z970,Z1822,(R u57 Z2925 57),Z970⟩⟩,⟨⟨Z88,(R u120 Z1215 120),(R u57 Z2067 57),Z3500⟩,⟨(R u1 Z421 1),Z1500,(R u14 Z2349 14),Z3902⟩,⟨Z777,Z1646,(R (R Z2641 u116 116) u123 123),Z4105⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1879 37),(R u57 Z3117 57),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3606⟩,⟨Z505,(R u14 Z1520 14),Z2390,Z3931⟩,⟨(R (R Z825 u78 78) u79 79),Z1751,(R u120 Z2794 120),Z4152⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),Z3192,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z174,(R (R Z1336 u92 92) u122 122),(R (R Z2221 u108 108) u123 123),Z3665⟩,⟨(R Z538 u15 15),Z1562,Z2435,Z4018⟩,⟨(R Z930 u81 81),(R Z1787 u33 33),(R u120 Z2842 120),(R Z930 u81 81)⟩,⟨(R u85 Z1112 85),(R Z1983 u167 167),(R (R Z3259 u123 123) u128 128),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1170 85),Z2046,Z3424⟩,⟨(R (R Z298 u69 69) u78 78),(R u21 Z1452 21),Z2335,Z3821⟩,⟨(R (R Z614 u92 92) u108 108),Z1608,(R (R (R u114 Z2591 114) u116 116) u122 122),Z4058⟩,⟨Z981,(R (R Z1839 u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z981⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R u57 Z2080 57),Z3506⟩,⟨(R u65 Z440 65),(R u14 Z1506 14),Z2366,Z3909⟩,⟨(R u14 Z791 14),(R Z1656 u128 128),(R Z2646 u123 123),Z4114⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),(R u121 Z3137 121),(R Z1036 u92 92)⟩⟩,⟨⟨Z152,(R u121 Z1268 121),(R (R Z2167 u108 108) u122 122),Z3613⟩,⟨(R Z510 u78 78),Z1537,(R Z2406 u15 15),(R (R Z3963 u15 15) u79 79)⟩,⟨Z897,(R u114 Z1755 114),(R u114 Z2798 114),Z897⟩,⟨(R u21 Z1080 21),(R u101 Z1940 101),(R (R Z3207 u122 122) u128 128),(R u21 Z1080 21)⟩⟩,⟨⟨Z178,(R (R Z1340 u92 92) u122 122),(R u37 Z2281 37),Z3689⟩,⟨Z547,Z1575,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4025⟩,⟨Z943,Z1797,Z2852,Z943⟩,⟨(R u21 Z1131 21),(R u101 Z1995 101),Z3317,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1187,Z2050,Z3430⟩,⟨Z373,(R u85 Z1478 85),Z2341,Z3854⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1627 u28 28) u160 160),Z2606,Z4068⟩,⟨(R Z988 u81 81),Z1845,(R u121 Z2942 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),Z1225,(R u121 Z2100 121),Z3522⟩,⟨(R u65 Z447 65),(R u14 Z1512 14),(R Z2377 u78 78),(R (R Z3919 u15 15) u79 79)⟩,⟨Z795,Z1723,(R u60 Z2667 60),Z4123⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),(R u121 Z3150 121),(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z158,(R u121 Z1280 121),Z2188,Z3641⟩,⟨Z516,(R Z1547 u78 78),Z2413,(R (R Z3969 u15 15) u79 79)⟩,⟨Z921,Z1765,Z2824,Z921⟩,⟨(R u21 Z1085 21),(R u37 Z1959 37),Z3227,(R u21 Z1085 21)⟩⟩,⟨⟨Z182,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3703⟩,⟨(R Z559 u79 79),(R Z1579 u15 15),Z2465,Z4034⟩,⟨Z954,Z1801,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z954⟩,⟨(R u21 Z1142 21),(R u101 Z2000 101),Z3321,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1157 85),Z2029,Z3327⟩,⟨Z187,Z1384,(R u101 Z2316 101),Z3769⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1588,(R (R Z2486 u108 108) u128 128),Z4048⟩,⟨Z967,(R Z1814 u97 97),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z967⟩⟩,⟨⟨(R u65 Z70 65),(R Z1205 u56 56),(R u120 Z2057 120),Z3495⟩,⟨Z404,(R u85 Z1490 85),Z2346,Z3895⟩,⟨(R u14 Z681 14),Z1634,(R (R Z2618 u59 59) u179 179),Z4078⟩,⟨Z1001,(R (R Z1868 u108 108) u116 116),(R u57 Z3106 57),Z1001⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3550⟩,⟨Z499,(R u14 Z1517 14),Z2385,Z3928⟩,⟨Z822,(R (R Z1737 u33 33) u50 50),(R u120 (R u114 Z2791 114) 120),Z4134⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1060 85)⟩⟩,⟨⟨Z164,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R Z2217 u108 108) u123 123),Z3651⟩,⟨Z532,Z1557,(R Z2430 u79 79),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u114 Z927 114),Z1775,(R u120 Z2839 120),(R u114 Z927 114)⟩,⟨(R u85 Z1109 85),(R u37 Z1971 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1167 85),(R u120 Z2043 120),Z3375⟩,⟨(R Z270 u5 5),(R (R Z1392 u92 92) u123 123),Z2330,Z3816⟩,⟨Z596,(R Z1603 u79 79),(R u114 Z2586 114),Z4054⟩,⟨Z971,Z1824,(R u57 Z2926 57),Z971⟩⟩,⟨⟨(R u1 Z90 1),Z1216,(R u57 Z2070 57),Z3501⟩,⟨(R (R Z429 u10 10) u137 137),Z1501,Z2356,Z3903⟩,⟨(R u14 Z788 14),(R Z1653 u92 92),(R (R Z2642 u116 116) u123 123),Z4107⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3118 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z149,(R u57 Z1251 57),Z2161,Z3608⟩,⟨(R Z506 u78 78),Z1527,Z2394,Z3933⟩,⟨(R (R Z827 u78 78) u79 79),(R u114 Z1752 114),(R u120 Z2795 120),Z4153⟩,⟨Z1076,(R u101 Z1937 101),Z3204,Z1076⟩⟩,⟨⟨Z175,(R (R Z1337 u92 92) u122 122),(R Z2222 u123 123),Z3666⟩,⟨Z541,Z1566,Z2437,Z4019⟩,⟨Z936,(R Z1788 u33 33),Z2849,Z936⟩,⟨Z1128,(R u101 Z1985 101),(R (R Z3260 u123 123) u128 128),Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u120 Z2047 120),Z3425⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1458 21),(R u14 Z2336 14),Z3823⟩,⟨(R (R Z615 u92 92) u108 108),Z1609,(R (R u114 Z2592 114) u122 122),Z4063⟩,⟨Z982,(R (R Z1842 u44 44) u164 164),(R u121 Z2939 121),Z982⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),(R Z2086 u33 33),Z3517⟩,⟨(R u65 Z441 65),Z1507,Z2367,Z3911⟩,⟨(R u14 Z792 14),(R (R Z1657 u92 92) u128 128),(R u60 Z2655 60),Z4115⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3138 121),(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z155,(R u121 Z1271 121),(R Z2168 u122 122),Z3632⟩,⟨(R Z511 u78 78),Z1539,(R Z2408 u15 15),(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1757 114),Z2799,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1081 21),(R u101 Z1941 101),(R Z3209 u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨Z179,Z1341,(R u37 Z2284 37),Z3690⟩,⟨Z548,(R Z1576 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4027⟩,⟨Z944,Z1798,(R Z2858 u117 117),Z944⟩,⟨(R u21 Z1133 21),(R u101 Z1996 101),Z3318,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1190,(R u120 Z2051 120),Z3445⟩,⟨(R Z375 u136 136),(R u85 Z1481 85),(R u14 Z2342 14),Z3865⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z4069⟩,⟨Z989,Z1848,(R u121 Z2943 121),Z989⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1226 120),(R u121 Z2102 121),Z3524⟩,⟨Z455,Z1513,(R Z2379 u78 78),Z3922⟩,⟨Z796,Z1725,Z2753,Z4124⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R Z3155 u117 117),(R u21 Z1044 21)⟩⟩,⟨⟨Z159,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3642⟩,⟨Z520,(R Z1550 u78 78),Z2414,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u114 Z922 114),Z1770,(R (R Z2829 u53 53) u56 56),(R u114 Z922 114)⟩,⟨(R u85 Z1103 85),(R u37 Z1960 37),Z3231,(R u85 Z1103 85)⟩⟩,⟨⟨Z183,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3752⟩,⟨(R Z560 u79 79),Z1580,Z2476,Z4035⟩,⟨Z956,Z1808,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z956⟩,⟨(R u21 Z1143 21),Z2011,Z3322,(R u21 Z1143 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
