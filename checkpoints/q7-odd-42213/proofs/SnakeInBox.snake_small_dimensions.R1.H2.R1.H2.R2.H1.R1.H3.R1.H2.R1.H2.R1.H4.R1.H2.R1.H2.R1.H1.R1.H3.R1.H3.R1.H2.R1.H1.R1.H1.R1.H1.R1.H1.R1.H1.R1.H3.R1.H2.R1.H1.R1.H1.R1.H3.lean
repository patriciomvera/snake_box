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
private def s2612076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138554572243056) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 6375989319) (lf 132507124760752)) (node (lf 92918464454789) (lf 12550824083) (lf 6174711876) (lf 3227907)) (node (lf 118207768879239) (lf 139100905971885) (lf 139103053717709) (lf 3342667)) (node (lf 56628003282983) (lf 1630279) (lf 7047274569) (lf 1884262))) (node (node (lf 13221568645) (lf 16040452263) (lf 53331750412361) (lf 2056315)) (node (lf 113811198713999) (lf 34638307581975) (lf 15101255893) (lf 3293463)) (node (lf 10268876937) (lf 11732696719620923932726) (lf 140202833862871) (lf 3195245)) (node (lf 127005338427527) (lf 118211393151111) (lf 16175177901) (lf 109963242962996))) (node (node (lf 10134560903) (lf 62125695639569) (lf 132505178595529) (lf 68726792364093)) (node (lf 10134659219) (lf 8254906427) (lf 6376104027) (lf 3162411)) (node (lf 4362346513) (lf 35738356260897) (lf 15101321437) (lf 92368640737296)) (node (lf 97318121824421) (lf 468418346611146760) (lf 69826438291503) (lf 116561118134336))) (node (node (lf 40133852209157) (lf 132504104607913) (lf 6107603027) (lf 69826438225983)) (node (lf 954862087049461892) (lf 35738221977645) (lf 8389369947) (lf 3326271)) (node (lf 29139809902597) (lf 106115624206496) (lf 61029808365639) (lf 109961363914776)) (node (lf 1417261) (lf 7315529805) (lf 1144046262788145326) (lf 126458065109076)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 6375989263) (lf 1007667)) (node (lf 92919001391241) (lf 4026966066) (lf 14832803989) (lf 3318163)) (node (lf 819738705199775878) (lf 1135011022429913260) (lf 69825498701915) (lf 3227987)) (node (lf 56628540203047) (lf 47833655336967) (lf 7584161833) (lf 98967321215016))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 53331750395977) (lf 8523833435)) (node (lf 44533509398537) (lf 34088551759894) (lf 15101255833) (lf 3211553)) (node (lf 120409073868947) (lf 106115691405495) (lf 1008928926708973774) (lf 3244399)) (node (lf 1035927981531652230) (lf 1035941177416278150) (lf 16980484301) (lf 138550545711156))) (node (node (lf 13355835527) (lf 91882494649641645491191824) (lf 123709085556937) (lf 68726725247036)) (node (lf 12013756563) (lf 12819325083) (lf 4501428942933745877018) (lf 3309867)) (node (lf 53328528744465) (lf 35738289143856) (lf 1013431976714698912) (lf 109960827043856)) (node (lf 792726454291169416) (lf 14027399305) (lf 140203907735783) (lf 131954281152576))) (node (node (lf 40134926016521) (lf 1466419) (lf 12470404365078758055954) (lf 69826371108926)) (node (lf 47830433718291) (lf 68723839311917) (lf 68725987057741) (lf 3293509)) (node (lf 95119098552453) (lf 42336097181701) (lf 495453140528414758) (lf 126454038577176)) (node (lf 4094009381) (lf 14027432133) (lf 62129856946225) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 14966989007) (lf 67076786634802)) (node (lf 7379454313395251101828) (lf 103915996881045) (lf 52232641470487) (lf 3293449)) (node (lf 17593863946248) (lf 69823350956091) (lf 69825364451415) (lf 3293535)) (node (lf 10847144912193109417990) (lf 12027664488512367419398) (lf 68727060930637) (lf 117659019165736))) (node (node (lf 1105927) (lf 35737416622097) (lf 62128917192777) (lf 16980599003)) (node (lf 7674638256168252850316) (lf 104465887019174) (lf 14295834777) (lf 3309861)) (node (lf 4093911067) (lf 140200686117039) (lf 53332690051153) (lf 3252619)) (node (lf 26940786663433) (lf 40136939708425) (lf 1957999) (lf 116560447045686))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 132506252353737) (lf 139105000063196)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 16846119067) (lf 3244337)) (node (lf 106113677861009) (lf 106115691421873) (lf 15906660517) (lf 131951059927056)) (node (lf 385069) (lf 745551) (lf 140203907735727) (lf 117661166649416))) (node (node (lf 79791760605864921497911300) (lf 3959873587) (lf 14698602707) (lf 140204511707326)) (node (lf 47832446984211) (lf 8389107765) (lf 6241820749) (lf 3227975)) (node (lf 11342749829) (lf 1459212463857246212) (lf 130857387704518) (lf 1376296)) (node (lf 11879686309) (lf 14832738501) (lf 508967238281003056) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 12819243183) (lf 16040845519) (lf 1859795)) (node (lf 112161729937549) (lf 846776247694688404) (lf 47834259308566) (lf 3211535)) (node (lf 2147688456) (lf 69823216705591) (lf 12913288357382577635406) (lf 3228003)) (node (lf 100616656707719) (lf 113812943986823) (lf 1639371844329504812) (lf 138549740404776))) (node (node (lf 2617434119) (lf 35737416605713) (lf 101553310987325458780586000) (lf 16846119099)) (node (lf 1812127763) (lf 855784546461073558) (lf 117661972889752) (lf 3227943)) (node (lf 1318945) (lf 1144019871287689390) (lf 53332622934096) (lf 3277179)) (node (lf 468400752277372964) (lf 468418346611163204) (lf 69826572574799) (lf 131953610063926))) (node (node (lf 40134925950983) (lf 132503030833321) (lf 8855446076609906933904) (lf 139104060407996)) (node (lf 117110136283269) (lf 68723839311931) (lf 68725987057755) (lf 3162431)) (node (lf 123156108083344) (lf 869299194305052832) (lf 15168209060) (lf 92369177608216)) (node (lf 1433773) (lf 14631420108) (lf 131407143362735) (lf 138551887888456))) (node (node (lf 92919001325703) (lf 12550840499) (lf 1744981) (lf 3162371)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 139103053766869) (lf 3195211)) (node (lf 810742502202318980) (lf 14295867589) (lf 1071983720075411622) (lf 1638472)) (node (lf 15906218149) (lf 1695823) (lf 132507124990160) (lf 139653010145376))))) (node (node (node (node (node (lf 155653) (lf 139654083887216) (lf 155653) (lf 155653)) (lf 1433647) (lf 7449731143) (lf 132506990543024)) (node (lf 92919001325701) (lf 837769598330101906) (lf 14832804051) (lf 3252619)) (node (lf 118209782161559) (lf 864795044787683500) (lf 1008927827197329612) (lf 3178833)) (node (lf 30239321546759) (lf 47834058006599) (lf 7047274537) (lf 1966192))) (node (node (lf 10000375941) (lf 12819226767) (lf 62127843434569) (lf 8523849851)) (node (lf 113261375774854) (lf 34088551858214) (lf 14430150857) (lf 3326231)) (node (lf 10805780617) (lf 11732696719620923932718) (lf 140202833862863) (lf 3309933)) (node (lf 127005875298439) (lf 127007486173319) (lf 139104396091597) (lf 123157382692916))) (node (node (lf 11208302727) (lf 62126769446929) (lf 132506252353743) (lf 68727664902236)) (node (lf 14161191059) (lf 12819341499) (lf 8255152219) (lf 3195179)) (node (lf 6509830161) (lf 35738356162593) (lf 15101321377) (lf 98965710602256)) (node (lf 97318121808009) (lf 114912455614661) (lf 13503521126143398363182) (lf 117660629778496))) (node (node (lf 40134925950981) (lf 132503030800529) (lf 5704933395) (lf 69827176546398)) (node (lf 954862087250813060) (lf 4362575925) (lf 53332555767885) (lf 3350935)) (node (lf 1315075283132653572) (lf 106115489988768) (lf 56631493189671) (lf 116558433779736)) (node (lf 3288703013) (lf 6241755205) (lf 1144045712428351662) (lf 131955623329876)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 7449731087) (lf 811091)) (node (lf 110512261177481) (lf 3557179428) (lf 121510330671253) (lf 3326211)) (node (lf 963853893275631750) (lf 1135012671898681516) (lf 53332690001999) (lf 3277139)) (node (lf 56628540137479) (lf 56629748359175) (lf 62129453998121) (lf 100066832859176))) (node (node (lf 13221666949) (lf 1450033) (lf 62127843418185) (lf 8523833403)) (node (lf 44533509529617) (lf 105015642841239) (lf 14430052505) (lf 3178789)) (node (lf 12483518610) (lf 140200686117051) (lf 1144037465621479638) (lf 3285391)) (node (lf 1384489) (lf 1035945575865442438) (lf 16980484269) (lf 139650057355316))) (node (node (lf 11208417415) (lf 106114751783081) (lf 132505178579145) (lf 139105067180253)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 14967087323) (lf 3326251)) (node (lf 53330676293657) (lf 35738289143840) (lf 1859683) (lf 117657408552976)) (node (lf 92919873962120) (lf 936859236700815496) (lf 132507192058063) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 3691421747) (lf 14430150867) (lf 140204578824383)) (node (lf 30238247673863) (lf 8389140541) (lf 6510321741) (lf 3342661)) (node (lf 11611218085) (lf 46734143692805) (lf 468430992672604198) (lf 131951596797976)) (node (lf 3020201997) (lf 14832771277) (lf 62129856716849) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 16040730831) (lf 2056419)) (node (lf 7379454317793767399558) (lf 103366241173668) (lf 52232641372183) (lf 3326217)) (node (lf 2147688470) (lf 35738356211759) (lf 69825364418639) (lf 3318163)) (node (lf 100617059377319) (lf 12027736546106405347334) (lf 68727060930605) (lf 123156577386536))) (node (node (lf 1543577607) (lf 62126769446959) (lf 53331750363153) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 104465887019158) (lf 15101141145) (lf 3326245)) (node (lf 6241624091) (lf 140200551866551) (lf 53332690051105) (lf 3162491)) (node (lf 57727649128487) (lf 57729796874311) (lf 69826572574823) (lf 117659958689846))) (node (node (lf 1122313) (lf 132503030849681) (lf 132505178546321) (lf 139105000063164)) (node (lf 99516071190661) (lf 1548349) (lf 9224371956933029675162) (lf 3309873)) (node (lf 123705863905425) (lf 106115691421857) (lf 15906414757) (lf 138548129792016)) (node (lf 483373) (lf 181425459019852) (lf 132507191861423) (lf 123158724870216))) (node (node (lf 84122371432583) (lf 3691405331) (lf 14430134419) (lf 140204511576254)) (node (lf 47832446984199) (lf 8389107757) (lf 8389369941) (lf 3293511)) (node (lf 12148121765) (lf 13758963909) (lf 130857387704486) (lf 1474612)) (node (lf 12685025453) (lf 15906480325) (lf 508967238012370992) (lf 126458870415456)))) (node (node (node (lf 9463472261) (lf 11879702671) (lf 16040714383) (lf 1859763)) (node (lf 112161729912964) (lf 103366241058964) (lf 51682885550102) (lf 3211543)) (node (lf 10805780631) (lf 69823216672815) (lf 123710025195735) (lf 3309923)) (node (lf 127005875314855) (lf 127008023060679) (lf 1639378441399271468) (lf 139649252048936))) (node (node (lf 4764917767) (lf 62126769446957) (lf 101553901283135817486237712) (lf 1144052860663316666)) (node (lf 3422740499) (lf 4228358203) (lf 123159665246360) (lf 3260711)) (node (lf 2214797329) (lf 1144019321196298414) (lf 53332622934048) (lf 3309947)) (node (lf 468396903785332744) (lf 3837283095438648967176) (lf 69826572574767) (lf 138550679928886))) (node (node (lf 13745036271621) (lf 106114751766673) (lf 8855446076609772716176) (lf 2089087)) (node (lf 810731505810817156) (lf 4094124085) (lf 6510321755) (lf 3211583)) (node (lf 1351717) (lf 106115624304816) (lf 129757540286628) (lf 98966247473176)) (node (lf 1532077) (lf 1679437) (lf 140203773255855) (lf 139651399532616))) (node (node (lf 110511187370119) (lf 12148170899) (lf 50583239802948) (lf 3187075)) (node (lf 100615582834835) (lf 106115557138605) (lf 123709890928845) (lf 3244363)) (node (lf 1368103) (lf 13758931077) (lf 7584161895) (lf 1736788)) (node (lf 12684992653) (lf 5436465223) (lf 132507124990128) (lf 131956831289446))))) (node (node (node (node (node (lf 155655) (lf 139654889193596) (lf 155655) (lf 155655)) (lf 3288719399) (lf 5302181903) (lf 1007715)) (node (lf 110511187370117) (lf 1482805) (lf 14295916693) (lf 3260675)) (node (lf 118209782145171) (lf 1135012671898730676) (lf 1826911) (lf 3211601)) (node (lf 56628540153895) (lf 56630151028807) (lf 57731273269289) (lf 2064508))) (node (node (lf 11074117765) (lf 16040583343) (lf 62128917192783) (lf 8389615707)) (node (lf 1187857) (lf 34088551858198) (lf 14430150809) (lf 3244315)) (node (lf 720660063086346376) (lf 11732696719620923899950) (lf 140202699612375) (lf 3342701)) (node (lf 819750800968704134) (lf 127008023044231) (lf 139104396091565) (lf 126455917625396))) (node (node (lf 13355786375) (lf 91880723694654925561987088) (lf 123709085573265) (lf 68727664902204)) (node (lf 10403111059) (lf 12685107355) (lf 6376087635) (lf 3244331)) (node (lf 6510092321) (lf 35738221944865) (lf 15101304993) (lf 100065222246416)) (node (lf 792726454291169416) (lf 14027399367) (lf 13503584177088541343790) (lf 123158187999296))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 6107619411) (lf 69827176546366)) (node (lf 1237015) (lf 68723839311925) (lf 68725987057749) (lf 3178821)) (node (lf 1315079681447600132) (lf 1613893) (lf 61029808136231) (lf 117657945423896)) (node (lf 4094042157) (lf 7315497029) (lf 1974385) (lf 138552693194836)))) (node (node (node (lf 1204359) (lf 3154436111) (lf 4058707078566841466894) (lf 811059)) (node (lf 110512261243017) (lf 4026966052) (lf 990909030104334484) (lf 3350935)) (node (lf 1253401) (lf 1564735) (lf 69825498701911) (lf 3211615)) (node (lf 10846928735012546469894) (lf 56630687948871) (lf 7047028777) (lf 105564391079976))) (node (node (lf 13221798021) (lf 35737416622121) (lf 62128917192781) (lf 13946306041455445753914)) (node (lf 2951623176328392572936) (lf 100617327796375) (lf 15101239497) (lf 3195173)) (node (lf 14631002258) (lf 106115691372719) (lf 1144037465621446862) (lf 3309935)) (node (lf 26940786663461) (lf 1646665) (lf 15906480301) (lf 105565330604086))) (node (node (lf 13355901063) (lf 132503030849705) (lf 132506252353741) (lf 139105067180221)) (node (lf 99516071190675) (lf 12550824091) (lf 16846135515) (lf 3178801)) (node (lf 53330676293649) (lf 35738289045536) (lf 23757373539) (lf 123154966773776)) (node (lf 96768366002312) (lf 647245) (lf 132507192058031) (lf 139650862661696))) (node (node (lf 79790579942186610048679940) (lf 3959857203) (lf 14698586323) (lf 140203773386943)) (node (lf 47830433718279) (lf 4094074925) (lf 8389402717) (lf 3162439)) (node (lf 99517145063557) (lf 46734412128261) (lf 495453140528185382) (lf 138548666662936)) (node (lf 7315234853) (lf 15906513101) (lf 62129722499121) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 4058562945784431820814) (lf 14966972615) (lf 2056403)) (node (lf 7379454317793767399556) (lf 103366241173652) (lf 51682885648454) (lf 3178765)) (node (lf 1677901832) (lf 69823350956087) (lf 12913153249393756520526) (lf 3342687)) (node (lf 96218610196615) (lf 12027736550504854511622) (lf 62129722466349) (lf 126455112319016))) (node (node (lf 2617319431) (lf 35737416605737) (lf 62127843385361) (lf 17114816731)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 123159665344712) (lf 3162407)) (node (lf 6241624097) (lf 140200551833775) (lf 53332689952801) (lf 3187075)) (node (lf 26940786647049) (lf 44535120453641) (lf 62129856897103) (lf 123157516910646))) (node (node (lf 22541666164743) (lf 106114751766697) (lf 132506252353681) (lf 139104999932092)) (node (lf 117108257235077) (lf 35738222026805) (lf 1810525) (lf 3227955)) (node (lf 123708011454617) (lf 106115691323553) (lf 15839543492) (lf 139647641436176)) (node (lf 483375) (lf 1695949) (lf 140203773452495) (lf 126457259802696))) (node (node (lf 92918464454791) (lf 11289668611578937106450) (lf 14698569875) (lf 140203706269886)) (node (lf 10256632912558071889926) (lf 106115557187765) (lf 8389369933) (lf 3342663)) (node (lf 11611185285) (lf 14295834821) (lf 127008761233574) (lf 1490998)) (node (lf 15906250925) (lf 13758931085) (lf 508966138500743216) (lf 131956428636256)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 8781650092566125265038) (lf 1728691)) (node (lf 1216014783430647814) (lf 1499191) (lf 118211661586583) (lf 3227927)) (node (lf 10268893321) (lf 11732417495893935570990) (lf 140202833862875) (lf 3342691)) (node (lf 127004935774343) (lf 127007083520135) (lf 16980517101) (lf 100067638165556))) (node (node (lf 4765048839) (lf 35737416572945) (lf 101553901350691461298487312) (lf 2072701)) (node (lf 5570224147) (lf 4094124083) (lf 123159531028632) (lf 3309863)) (node (lf 4362346521) (lf 1581121) (lf 53332622835744) (lf 83572547584016)) (node (lf 468400752277372936) (lf 468414498119122952) (lf 62129856700463) (lf 139650191573046))) (node (node (lf 40133315338245) (lf 132504104607917) (lf 1728595) (lf 69827243663455)) (node (lf 954846693886673028) (lf 68723570860085) (lf 68725718605909) (lf 3277119)) (node (lf 29140078370853) (lf 106115624304800) (lf 15839297700) (lf 100065759117336)) (node (lf 1532079) (lf 5436448837) (lf 1144046262788341966) (lf 117661971955796))) (node (node (lf 110512261111943) (lf 12550856883) (lf 6174711890) (lf 3195139)) (node (lf 118207768879251) (lf 139101174472885) (lf 139103322218709) (lf 3260747)) (node (lf 30239724216359) (lf 14295801989) (lf 62129454243913) (lf 1753174)) (node (lf 15906349229) (lf 6376005711) (lf 1085498367919390896) (lf 138553901154406))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 7449862223) (lf 1007699)) (node (lf 110512261111941) (lf 32988906012708) (lf 117112149942421) (lf 3293443)) (node (lf 118209782145159) (lf 1135012671898730668) (lf 53332690034775) (lf 3293521)) (node (lf 56627600613383) (lf 56630687899719) (lf 7584161865) (lf 2080894))) (node (node (lf 13221601413) (lf 16040452239) (lf 62127843434513) (lf 8389615675)) (node (lf 26940249612297) (lf 30239925518358) (lf 15101255881) (lf 3277083)) (node (lf 1270064576834265106) (lf 11732696719070832541742) (lf 140202699579599) (lf 3211631)) (node (lf 1035923583082487942) (lf 963883583378350214) (lf 132507057627309) (lf 131953475846196))) (node (node (lf 10134610055) (lf 91882494582086001678942224) (lf 132505178595473) (lf 68727664771132)) (node (lf 14161207443) (lf 16845873339) (lf 8255168603) (lf 3260715)) (node (lf 35736342700049) (lf 292768064666468384) (lf 15101206689) (lf 105562780467216)) (node (lf 96768366002340) (lf 13490495625) (lf 13503584176538181550126) (lf 126456722931776))) (node (node (lf 40133852274697) (lf 8855234388183685070992) (lf 5839151123) (lf 69827176415294)) (node (lf 30238247673875) (lf 4362575917) (lf 6510321749) (lf 3227973)) (node (lf 99517413531813) (lf 46734412161093) (lf 495453140528414790) (lf 123155503644696)) (node (lf 7315267629) (lf 7315628109) (lf 62129856946257) (lf 139652204838996)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 14027448519) (lf 679987)) (node (lf 7379382255801213173892) (lf 103915996995733) (lf 1761367) (lf 3211529)) (node (lf 18143619768329) (lf 35738356244535) (lf 69825498701903) (lf 3277151)) (node (lf 10847144907794660253702) (lf 56630687883271) (lf 1941613) (lf 109962437656616))) (node (node (lf 7231862348606289805445) (lf 62125695688745) (lf 53331750395921) (lf 17114833147)) (node (lf 6493974569610265067656) (lf 105015642742935) (lf 15101239449) (lf 3227941)) (node (lf 14631256219) (lf 140200686117047) (lf 1843297) (lf 3342703)) (node (lf 22542605918217) (lf 44535120453701) (lf 1135039063399170220) (lf 109963377180726))) (node (node (lf 13356032135) (lf 106114751783057) (lf 123709085556881) (lf 139104127525053)) (node (lf 117108257235091) (lf 16845856923) (lf 14832853147) (lf 3211569)) (node (lf 10625756967207516176400) (lf 35738154827808) (lf 1892579) (lf 126453501706256)) (node (lf 96768365985928) (lf 745549) (lf 140203907735759) (lf 116561655005256))) (node (node (lf 79791760533807327459983364) (lf 3557187603) (lf 14295916691) (lf 140204511707358)) (node (lf 47832447000599) (lf 68723570810925) (lf 68725718556749) (lf 3211591)) (node (lf 12148088997) (lf 1459208065542299652) (lf 131407143297191) (lf 139648178307096)) (node (lf 7315365933) (lf 14027432077) (lf 508967238281003088) (lf 138552827412566)))) (node (node (node (lf 4630618117) (lf 11879702695) (lf 16040714439) (lf 2056371)) (node (lf 9887797121270329483268) (lf 99517749035156) (lf 51682885648406) (lf 3244301)) (node (lf 17593863946248) (lf 69823350956079) (lf 12913288357932669026382) (lf 3162467)) (node (lf 127005338443943) (lf 127007486189767) (lf 68726792233005) (lf 131952670539816))) (node (node (lf 4764803079) (lf 62125695672361) (lf 62128917192721) (lf 17114816699)) (node (lf 1204243) (lf 104465886920854) (lf 123159665344664) (lf 3211559)) (node (lf 32987496529932) (lf 864796144299327662) (lf 53332555735073) (lf 3219847)) (node (lf 216195324652584968) (lf 44535120437257) (lf 62129856897071) (lf 126456051843126))) (node (node (lf 40133852209159) (lf 97318390276241) (lf 8265082710607389065360) (lf 1139548160517701820)) (node (lf 117110136316053) (lf 4362575931) (lf 53332555817045) (lf 3309875)) (node (lf 123708011454609) (lf 106115557105825) (lf 15839543460) (lf 1245208)) (node (lf 163831125229612) (lf 1794255) (lf 140203773452463) (lf 131954818023496))) (node (node (lf 110510650499207) (lf 12282405043) (lf 981902380739747986) (lf 1148555359906676926)) (node (lf 10256777027746147745798) (lf 139101174472891) (lf 139103322218715) (lf 3162443)) (node (lf 12148056197) (lf 13490495621) (lf 130857387475110) (lf 1572928)) (node (lf 12684992677) (lf 15906611405) (lf 132507057660081) (lf 138553498501216)))) (node (node (node (lf 11074084997) (lf 12819226791) (lf 1712209) (lf 137454121795762)) (node (lf 96216999387271) (lf 30239992635415) (lf 999917328870719638) (lf 3277079)) (node (lf 10805780629) (lf 96114251527134608856891438) (lf 123710025162959) (lf 3178861)) (node (lf 127005875364007) (lf 127008023109831) (lf 16175177933) (lf 105565196386356))) (node (node (lf 9597689991) (lf 62126769446953) (lf 123709085573321) (lf 68727731888189)) (node (lf 369322658980085779) (lf 4228341811) (lf 1794139) (lf 3326247)) (node (lf 6509830169) (lf 35738356260913) (lf 53332488618016) (lf 1179664)) (node (lf 468400752277356552) (lf 468418346611163144) (lf 69826438291535) (lf 109964048269376))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 5839167571) (lf 69827243532351)) (node (lf 954862087250813074) (lf 8389107771) (lf 6241869909) (lf 3309887)) (node (lf 24741763391493) (lf 869299194305052832) (lf 1892455) (lf 105563317338136)) (node (lf 12483674284) (lf 6241787981) (lf 1080995317645164718) (lf 123159530176596))) (node (node (lf 84122371432581) (lf 12282388627) (lf 5704925252) (lf 3219847)) (node (lf 100615582834823) (lf 139101174472877) (lf 139103322218701) (lf 3293515)) (node (lf 25841275035655) (lf 954875284611965060) (lf 62129454243881) (lf 1835104)) (node (lf 15906218125) (lf 7449747535) (lf 1085498367919390896) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252403c3870929 0x1ee2404c38d0a16 0xaca405c7b70af6 0x188c333480d84ee) (w 0x204622f8496901f 0x204e321860708f5 0xcae195833103bd 0xa2240ac6070ccd)) (q (w 0xe1c24d481784d6 0xc6c0be82a29033 0x1aac362816303ae 0x19e4340867b0d06) (w 0x132c1ec481b800e 0x207e30d8572903b 0x1992410c0ef0225 0x5bc14c48238b66))) (q (q (w 0x19ba412c61d090e 0x167432848278c2a 0xa92415c6311053 0x183c24b482d8c12) (w 0x20c613582a4905f 0x11f2419c62f0ca1 0x34c007483588be 0xb8c1444837819a)) (q (w 0x1aea41dc60f1073 0x16743d446bb8e56 0x18bc32a483d8f4e 0x21062ce8832907f) (w 0x210e3e587cd0f92 0x1e5c3cd88410f31 0x211e39b86f8908b 0x404e83d30d32)))) (q (q (q (w 0x1a660aa877e813b 0x1dbc424c2fd107d 0x1952425c75f0eda 0x1fa2426c62f0602) (w 0x1f42427c7d30956 0x213e42784a90966 0xcbc428c5c90ce1 0x1e143c387830c5e)) (q (w 0x1f02429c7750f02 0x15d242ac7bf0962 0x181c33148578336 0x1f1242dc49510b3) (w 0x1fe242ec7bf0966 0x1dfa42fc7db0966 0x194a430c7790966 0xc5433348638c5e))) (q (q (w 0x219e34d80f490cb 0x3da434c16703bd 0x9540ef486b8d36 0x84410682a290db) (w 0x846135828a841b 0x21be26a858f0cad 0x18241368663064d 0x21ce2ce865890e3)) (q (w 0x1f9a344c6890d41 0x1bfa350c7ab01ae 0x75c1e986c90e26 0x21de2e881de90eb) (w 0xa5243cc1990569 0x3a43dc0d104f6 0x102c42d487d81a2 0x9841ad4405880a))))) (q (q (q (q (w 0x21fe18682b28817 0x1b2a440c2fd0ca9 0x1252365c1d70d1a 0x66415b4883902a) (w 0x59c195835a910b 0x18cc0ef488785fa 0x222e186834c9113 0x1a8a34ec7310d39)) (q (w 0x7c40ef46a38d1a 0x223e2d18658911b 0xada448c27f001d 0xccc0ef48938326) (w 0x225e272876c912b 0x11fa44cc261039d 0x18a4333489b88be 0x227e2ce85f8913b))) (q (q (w 0x134a450c61d0569 0x16742fd44d38c62 0x2296307847e9147 0x178a364c6c903ad) (w 0x224415a48a7882e 0xd82454c19b073a 0x205424b48ab84c2 0x3fc07d800e915b)) (q (w 0x22c613081cc915f 0x22ce27682f10c8d 0xf6243ec0d910f9 0x33c00748b586f2) (w 0x8fc1a640cf81aa 0x22de311864681ab 0x22e61f483ed0aa9 0x107c45dc59f0bf9)))) (q (q (q (w 0x22fe18a834c917b 0xd62460c3150545 0x22da461c21f042e 0xdd42ac48c585ca) (w 0x232623683d8918f 0xa2231cc6390c3d 0x211c39348cb8c1e 0x233e2e188cd87a6)) (q (w 0x2346460860910c9 0x1cf2469c62f0cdd 0x1cc434048d580d2 0x236600386c511af) (w 0xdc246dc3650aa9 0xf4c37b867b0dca 0x15640fc85ae91bb 0xc040ef48df8aaa))) (q (q (w 0x235c37d48e185f2 0x6ea46bc3d3000e 0x19fc43348e38032 0xa1a33fc0070cfa) (w 0x9dc14b48e584d6 0x23a6286849491cf 0x155a475c5a90aa9 0x18cc30f48ed8b52)) (q (w 0x9ac15148ef8502 0x23ce0b9829291e3 0x77a345c68d0d15 0x9f430f468d83ee) (w 0x236e46d847a91eb 0x23de33d86e506dd 0x199a47cc3d30dee 0x77a47dc30d0c42)))))) (q (q (q (q (q (w 0x117c24a48fd84fa 0x2406311864291ff 0x11fa481c31511e1 0x18c430f49058c16) (w 0x2426273847c920f 0xf62485c3650ab1 0x52c29d490d8b52 0x2446307828a921f)) (q (w 0x14fa489c2e50c8d 0x169c1ec49158862 0x245e30085fb081e 0x246630081f50bf1) (w 0x77a48dc2e50695 0x18dc0ef4917922e 0x52c172834e923b 0x162c21883be923f))) (q (q (w 0x248e07787749243 0xa9a492c0ef0935 0x1434492492784d6 0x24a62c98644924b) (w 0x6f2495c4310a79 0x17a4322492d8b16 0x24c621b853c925f 0x205a499c41f0a7d)) (q (w 0x1a04003493585ca 0x183c23e46818d06 0x163c0ad855c8d07 0x87c10b835a926f) (w 0x1a0e341828a9273 0x15642c783651025 0xb4c323493b8aae 0x24fe0778498927b)))) (q (q (q (w 0xfa41bf494188be 0x251623886389287 0x1cba4a3c02d02f1 0x39408949498d96) (w 0x25361f286429297 0x19ec4a7c71f0b31 0xaca4a8c3d30dee 0xa4a4a9c19f11fa)) (q (w 0xb2c30f495584ee 0x67c0ef895304fa 0x256613d800e92af 0x19924adc19703bd) (w 0x8ac2f48359061a 0x236646c81d692bb 0xa6c14a817712b1 0x257e0b9895492b3))) (q (q (w 0x190a4b0c3f306fd 0x10cc29f49638c42 0x242e0ad890a92cb 0xb944b3c6090511) (w 0x10c41dc49139226 0x1b1636281d692d3 0x190a4b5c60d0545 0xef24b6c47d0c0e)) (q (w 0x1bec1e9496f80d6 0x25c617a81de8df7 0x11ec4b9c6070c8d 0x25de2d6855692eb) (w 0xdfa4bcc4e70901 0x7dc0bc497b805a 0x25fe0fb829492fb 0x19e433d86ab02c5))))) (q (q (q (q (w 0x52c3bb4981800e 0xa0e06482829307 0x261621884370e91 0x1d0603580670e81) (w 0xd3a4c3c5ab0aad 0x1824333498985c6 0x19ec33c80069317 0x19e24c6c0eb0cf7)) (q (w 0x14ea33cc00711ee 0x4fc29d48f789ce 0x2646072849a931f 0x14ea4c9c4e51069) (w 0x3ac08b49958a0a 0x266636d831c932f 0x12624cdc27d05a1 0x18bc338499d88be))) (q (q (w 0x2686077877c933f 0xf624d1c0610231 0x269e28089a589f2 0x3a4d4c50d0a79) (w 0x183c15349ab82ee 0xdf42ac49ad8932 0x12624d8c00f135f 0x3bc4d649b38c1e)) (q (w 0x26de016800e936b 0xa244dcc6090c8d 0x26f617882889377 0x143429c49bf84d6) (w 0x1e0c21887789383 0x1e44286879a9387 0x271e286853a938b 0x27263d6819b0f19)))) (q (q (q (w 0x15524e5c4e71069 0x7f42d749cd928e 0x25264a485c2939f 0xb3e16782cd0c3d) (w 0x27462c982ef0c89 0x211e1e988470e19 0x39424c45198a32 0x2756218878293a7)) (q (w 0x25c24ebc50d0f0d 0x5dc14b497185f6 0xc140ed830a93b3 0xc2e2dd8662860b) (w 0x276e26a81390a91 0x15644eec15b0519 0x27862c785f093bf 0x20d24f1c13d069d))) (q (q (w 0xfb42fd49e589e6 0x1ac49649e78c02 0x27a603581bc925b 0x12644f5c60b0acd) (w 0x27be2d985f293db 0xd841ae824f12e1 0xd8c12d832a93e3 0x7c414949f386ba)) (q (w 0x27d60fa86530c2e 0x198a4fbc4f308f9 0x153c2ba49f98b66 0xca419681de93f7) (w 0x2c004810a93fb 0x2806082800e93ff 0x280e19785210ce5 0x281603580650e91))))))) (q (q (q (q (q (q (w 0x281e026804f0569 0x21d2504c4170bc1 0x15aa505c5bf0b82 0x153c2b94a0d8c16) (w 0x28460c2856c941f 0x159a509c25106c1 0x13cc3234a158c0a 0x28663118662942f)) (q (w 0x16c450dc3810af1 0x287e21a83c0943b 0x77a510c21706c1 0xd8c194832d04ba) (w 0xe042ba4a2386ba 0x67c1584a2582f6 0x28a65068498944f 0x1802515c4f3116d))) (q (q (w 0xca40ef4a2d88a2 0x28c619782b0945f 0x28ce00e801f0535 0x28d62c685830fa9) (w 0x1f8251bc59d0ca5 0x223251cc7e30b66 0x1142ba488d8432 0xa6c13c888c9477)) (q (w 0x286251ec363052a 0x186c1494a3f8b66 0x290e30d82969483 0x1a522c21d0ce1) (w 0x1a41e0468b8d16 0x29261288970948f 0x28861968a210561 0x25c2525c1a30569)))) (q (q (q (w 0x29361b18361065a 0x15b2527c3870931 0xb0c19c4a51870e 0x294e22886028673) (w 0xac244ac3351129 0xcd43388a558442 0x87c15a4a578c5e 0x77c52cc277101a)) (q (w 0xe0424a4a5b8c66 0x296419c405180a2 0x16743e44339901a 0x25fc14b4a5d8ca2) (w 0x5ec18682b692ff 0x29862d985f094bf 0x2032531c217056d 0x188432b4a65912a))) (q (q (w 0x9dc19c829494cf 0x28ae1698a2a8673 0x29a639e82410ed5 0x2382535c32f1019) (w 0x19c252bc27714ae 0x9043a44a6d923a 0x2406e4a6f8fae 0x10d439e4a71801a)) (q (w 0xbfc17b81de94e7 0x29de2a7855a94eb 0xc260ec81dd0611 0x29e653a821d133d) (w 0x15c253dc6170ce1 0x298c1b04a7d8a9e 0x188c3324a63865a 0x19cc2e8891c94ff))))) (q (q (q (q (w 0xbac3fe4a818cea 0x2a1617587d89507 0x2a1e2c685890fad 0x29265268a491445) (w 0x293617d825d06c5 0x1944544c6130ab5 0xbf451e835c9517 0xa0e1668282947b)) (q (w 0x1012166c30113e9 0x9ac43844058a26 0x1a1e343800690e3 0x1a33ec67d000d) (w 0x1b040eb40078d0a 0x1b0636181d68d0b 0x9d20ebc6c703ad 0x1b5c13a46c38daa))) (q (q (w 0x1b1e37b83d284eb 0xf4a36ac6f907a5 0x1bfc1e946d78dfa 0xf4e38083d28def) (w 0x11a237cc70908d1 0x1c642a644698e16 0x1bfe38e854c8dfb 0x1532380c71b0a99)) (q (w 0x1ce4316454d8e2e 0x1c2e39d862c8e13 0x1b62316c7330c59 0x1cd435a46d98e6a) (w 0x1bb639a86ec8d6b 0x1b1a342c7350d09 0x1cd42a646c78e6a 0x18b639a862c8a9b)))) (q (q (q (w 0x1c82356c7370d59 0x1cdc33e47178e6e 0x1b0639b86c08cfb 0x1aba36ac7370da9) (w 0x1cc435c46af8e62 0x1b9e39886e68d73 0x1b0a378c7310de1 0x1cc437c46c38e62)) (q (w 0x1bf639886fc8df3 0x75a003c72b000d 0x1cac36b41d78e56 0x1a4638986908daf) (w 0x1bca374c7130dd1 0x1c4c38346f38e26 0x1c4638987108e0f 0x1bda343c7130d0d))) (q (q (w 0x1b8c37046f78e26 0x1ace37186b28dc3 0x1a4a35fc6e30d7d 0x254c15b46938dc6) (w 0xd461a88a788dc7 0x2362389c60d0515 0x58438cc26f04da 0xc0a38dc28d0512)) (q (w 0x1944301863304b2 0x17e238ec59d0cb2 0x1952390c59f089a 0x9ec14b472b83fa) (w 0x2254159473182de 0x1e841c387a48e67 0x1cde2e485fa8e6b 0x234c3398225066d)))))) (q (q (q (q (q (w 0xe2434047398c5e 0x1cee24b849b08ce 0x3a4a9c2430699 0x5b414b49f581fe) (w 0x6640074a7984ee 0x16840cb891c951b 0x172439b86710ae6 0xcc41b04a8f8a9e)) (q (w 0x28ba1a8ca7506a2 0xd8c1ae824f04b6 0x2a461968360945f 0x2a4e5178a75049e) (w 0xd7254ac3650919 0x16c4332435186a2 0x2a660a58914952f 0x2be10c8223015d))) (q (q (w 0x235a111c0290525 0xf0254dc46308c2 0x141424f4a9d8862 0x22964528288953f) (w 0x196432a81f51111 0x6040c388d89113 0x2a8e31786729543 0x2a9612d824f03bd)) (q (w 0xd62553c0e70d01 0x142444e4aa9861a 0x109421683d29557 0x14fc43785f4955b) (w 0x45c15081bc90df 0x2ac611f834e955f 0x2ace07c80070d3d 0x2ad637b87230b35)))) (q (q (q (w 0x11f255bc3e50901 0x9cc1524ab988c2 0x252a55ec0e71577 0x135c23d4abf8272) (w 0x2b0e284853a9583 0x6440dc4ac589ae 0xc840ea8324958f 0x1dd419787868643)) (q (w 0x2b2629283d8864b 0x1952565c60f0549 0x136c5614acd8c66 0x2b3e0c2856a9587) (w 0xa9a568c6090545 0x135423e4ad38306 0x2b5e2c785ee95ab 0x2a9a56cc42d0a7d))) (q (q (w 0x1ac08b4aa781d6 0x2b76272853e95b7 0xc8c56fc1d70db9 0x191a571c2bb15c3) (w 0x2b9e16f8ae58c4e 0x2802574c6870d61 0x8243324a01820e 0x8243344aeb840e)) (q (w 0x2b445754aed840e 0x1b32568c207040a 0x2bc61248aef8d0a 0x10ec579c6c70e05) (w 0x9c418c82a295eb 0x2be613b829495ef 0x2a0257dc5c911a5 0x2bf6197835b05f6))))) (q (q (q (q (w 0xa8a57fc60d0ad5 0x7943244b01840e 0x2c1616c8ae49607 0x1ff2583c03b0ad5) (w 0x17c08c4b098b92 0x100420385669617 0x2c3e17e8af8961b 0x1b42583c039160d)) (q (w 0xc3415146d18d02 0x2c4e2e486009623 0x255258ac4210df5 0xc743324b1785fa) (w 0xa6430b86549633 0x2c7631586669637 0x172433a4b1f8622 0x2c8e1cd85709643))) (q (q (w 0xb4c1a54b258b92 0x2ca603583be964f 0x143c29e83ff0cc5 0x2cb6188834a9657) (w 0xae2597c06b0231 0x1544cb4b31833e 0x2cd605e847c9667 0xa9a581c1e71605)) (q (w 0xc343334b37835e 0x2cee027849e9673 0x234a59ec62b0cc9 0x16944314b3f8b9e) (w 0x5ec15c4b418602 0x204a5a2c0e51687 0x25425a3c3dd07c2 0x18943234b4983de)))) (q (q (q (w 0x2cb616c8b2c9697 0x2d3611682350d91 0x15ca5a7c3170699 0x2a025a8c5cd033e) (w 0x2bf61978afd04ba 0xc9a5a9c32d06b5 0x184c33b4b558dba 0x2d6644a867296af)) (q (w 0x195a5adc46108f5 0xcac5404b5d8c66 0x9441958a6c96bf 0x6140dd4a6d84ba) (w 0x29b42e489e696c3 0x172c1ec4b638b92 0x2d9e319865296cb 0x1bda5b4c3650779))) (q (q (w 0x1bea5b5c50f0a12 0x2b025b6c50f0a12 0x16c43344ac188c2 0x2dc626a853a96df) (w 0x14ea5b9c4170ced 0x10bc29f4b7589ca 0x2dde276853a885f 0x2de612e825103bd)) (q (w 0xa5a5bdcb410655 0xe0424f4b7d8c2e 0x1eea5c0c0e516ff 0xba41a74b8389ca) (w 0x88e1118294970b 0x177a5c3c1850371 0x2a8c4698b89844a 0x2e362d987809717)))))))) (q (q (q (q (q (q (q (w 0x2e3e2d185011065 0x14f25c8c3f907b1 0x2e4e21083b90802 0x14f249ec6211279) (w 0xf41c84b0d961a 0xdbc3748722972b 0x14c0e44b978b32 0xc4c0c482a29733)) (q (w 0x2e760c582a69737 0x1b243628687154e 0xffc1fd8566973f 0x3a586cb0d1743) (w 0x2c2040c0750102 0xd3a5d1c0b30036 0x64c15842398472 0x19dc2d88568974b))) (q (q (w 0x2e9e32386210c0a 0x253a5d4c2e50c89 0x10cc29e494f8d0a 0x3cc0c74bab8292) (w 0x2cc00d809a975b 0x51447b4baf8162 0x2ece18a834a9763 0xeaa5dac0e5056d)) (q (w 0x141424a4bb7882a 0x2eee0fa82669773 0x19621a8c32f06a1 0x2a425ddc3631776) (w 0x288c17b8a7516f2 0x2ef62e48a6c9447 0x28ea5dfc58f0ab9 0x167c3014a3b8086)))) (q (q (q (w 0x2f0e2d586529783 0x159a5e2c5ab0cb1 0x19a25e3c5b5070a 0xcac1ae4bc98b66) (w 0x1e525e6ca4d1797 0xe4a5e7c78f0b02 0x28344034bd18806 0x39415b817b17a7)) (q (w 0x155a5eac819061a 0x1e5a5ebc5a102e6 0x154c2464bd98b0e 0x2f762a7855697b7) (w 0x29525efc54f0aa9 0x3644ec4a55844a 0x2f8e0d189fa97c3 0x67c2eb8a7b1461))) (q (q (w 0x2f9602581a694f7 0x1a2a5f3c5b90cc5 0x1cec5f4c0e901da 0x10325f5c6fb07a6) (w 0x16e41c18405880a 0x2fb635786fa881b 0x19d43398a551239 0xbec4794bef912a)) (q (w 0x2fc6424879891e7 0x223250fc067143d 0x85c0d34bf38652 0x2fce5f9895497eb) (w 0x2a4a5fbc4fd0cb1 0x2c0c1a74a9382ae 0x131423e4bf985d2 0x153c30f4bfb8982))))) (q (q (q (q (w 0x2ffe09f853e97fb 0x44a600c13f0225 0x24bc3324c038296 0x30162868bb0925f) (w 0x15c2603c5d10ce9 0x30262ea8397872e 0x19ba605c16f0535 0x148c33a4c0d8b92)) (q (w 0x5e2608c5cf181f 0xbfc3294c1383f2 0x58a60ac5ab0c5e 0x153c4634c178d5e) (w 0x306e1ba855c9833 0x13fc60ec5a90cb1 0x30863118864983f 0x155a611c3151045))) (q (q (w 0x19c08b4c258b3a 0x19bc5c48672984f 0x30a62868c209713 0x1952615c26b1071) (w 0x4f41a542c5858a 0x30be2d98a7e985b 0x17e2618c2610c05 0x11cc0654c33843a)) (q (w 0x30d607e80cd04f6 0x17fa5b3c59d16cd 0x153c2ac4c378432 0x134e28d84d29873) (w 0x19d261dc3150691 0x24a261ec4110826 0xc541524c3f85d2 0x17ca621c26b1883)))) (q (q (q (w 0x17ca622c243086a 0xb4c51b4c47847e 0x312e22086009893 0xd2a626c5d30bf5) (w 0x30f42ff4c4f828a 0x314e0ce81ca98a3 0x155262ac62f1405 0x304e30c85591826)) (q (w 0xada62bc17b0ad5 0x13f44194c59865e 0x31760cd82b498b7 0xa5a62fc0d7052d) (w 0x2cfa630c16f019a 0x1ae40c84b3f8a46 0x31960b788e698c7 0xa9a592c54f1649))) (q (q (w 0x8742f04c67905e 0x5bc13c829298d3 0x21b6125886c98d7 0x21d2636c5c90aed) (w 0x1a32637c3190636 0x7dc4a3468d8c66 0x83c0c64c718aaa 0x215a639c5670ad6)) (q (w 0xf8c1dc4c758a9e 0x31de2c8842b0c86 0x1d5a5e3c57d178d 0x13944ba4c798296) (w 0x31f6172859a98f7 0x134e27b847109a5 0x10fe21f844907b1 0x11262c085870ff5)))))) (q (q (q (q (q (w 0xa9263fc895133d 0x77a640c0ef105e 0x195432881fd0586 0x9400d81c49907) (w 0x9638c82888037 0x191a38cc6231165 0x6433f48b385de 0xa24146826b04de)) (q (w 0x321e1cd89fa990b 0x58a644c5ad0ab5 0x1a1c35780f315a6 0x1922645c6c90d8a) (w 0x106c2ef4c8d83da 0x32341434c8f844e 0xf424c4c8d85de 0xe4a648c0f3054e))) (q (q (w 0x14344564c9387f6 0x1b5443348ad862a 0xfa61f485fc90cf 0x157264ac32d1749) (w 0x135445b4c9786ca 0x21e608388789933 0x42a64dc16f162d 0x283a64ec199018a)) (q (w 0x1bc43944a0f833e 0x216642c84968e53 0xa5a64fc0650231 0x5cc4c34ca18c3a) (w 0x32962e4899e9947 0x195a653c0d71815 0x13542c78ca985a6 0x53429f85f5069e)))) (q (q (q (w 0x2c8a655c243086e 0xf941dc4b238a9e 0x16c42828674995b 0x32c630a849e995f) (w 0xbec1954cb38cee 0x188c2868662996b 0x32e6072849e996f 0x46265dc2f518d5)) (q (w 0x4e44ca4cbd8276 0x25c41958a12997f 0x1712509cbcd149a 0xcbc4554bcd919a) (w 0x15cc20b83a69157 0x330e03c81249983 0x1232662c5b10bdd 0x173c6254cc786ea))) (q (q (w 0x33260778c669897 0x2b62665c27d0561 0xb4c1ad4ad989c6 0x333e2e88a74999b) (w 0x243a668c6290c21 0x181c474490f8a1a 0x267a669cb2b07f6 0x11343014cd5865e)) (q (w 0x18843394cd78b46 0x336e27c882a99b3 0x103263ec1e918f9 0x2404a440d8a26) (w 0xf5422c40938126 0x2c071409588b6 0xf5c296400b81be 0x9ec63040df8a56))))) (q (q (q (q (w 0x116619a8a7a81c7 0x103222dc4ef168d 0x59c58b440d8846 0x135c27183d28a57) (w 0x2c6c30a8bda8a5b 0x2f3a53dc6550cb2 0x23543b04b1b946a 0xaec36248d5940a)) (q (w 0x2d1e37f8610940b 0x2f3e0c380550375 0x1c8a5edc0ef1021 0xfcc32c4c618e0e) (w 0x337e035811499bb 0xfc44bd4ce181de 0x119c074849899c7 0x91a673c38719cb))) (q (q (w 0xaf41514ce98da2 0x25ac2b44ceb8576 0x33b6104820712d7 0x2a52677c3870acd) (w 0x2a5624a83b908ba 0x187a678c0ef0229 0xc0432c4cf38c5e 0x182c23e4cf58b4a)) (q (w 0x33e601a818c99ef 0x72a67dc0e9092d 0x235a67ec0790332 0x1c3428b4cff871a) (w 0x11c424f4d018daa 0x3c413982a69a07 0x13bc4a6847a9a0b 0x171e10785c69a0f)))) (q (q (q (w 0x592684c1e302c9 0x290c4d74d0b8d56 0x343e06b816d1a1b 0x712688c9d70ef9) (w 0x38c0074d1382de 0x345268bc0791a2b 0x343c68b8d13032a 0x329c17a886d12e2)) (q (w 0x343e0a1873e994f 0x344e21b84330fad 0x11f4240836b1535 0x127a68ac6410b22) (w 0x83c2f94d178a42 0x181c5f34d19840a 0x17cc0f38ab497cf 0x13142344d1b8bde))) (q (q (w 0x8e60a3823888d3 0xa94151803901ed 0x18a428886629a3b 0x348641686649a3f) (w 0x21d2691c6f50725 0xa22692c5110a26 0x11141ec4d2784da 0x16ac328444f889e)) (q (w 0x34ae30c848c9a53 0x34b629e83df0a75 0x63a697c4cb0a51 0x1faa698c6870d7a) (w 0x1f42699c7d11832 0x207c15a4d358862 0x153c0cd85729a6f 0x1b1435c818c9a73))))))) (q (q (q (q (q (q (w 0x34f628986689a77 0x2d3269fc4310be5 0x35061a5834f061e 0x350e21083830771) (w 0x15a26a2c14516ed 0x6146a3c2a70c1a 0x352e60a832a9a93 0x11446a6c59d0c05)) (q (w 0x33761f88cdc9a9f 0x194c32c86310a05 0x333e667899e9aa3 0x354e0e6801f038d) (w 0x1d826aac6170ca1 0x17ba539c76b14e6 0x355e2dc866307fa 0x356628983830929))) (q (q (w 0x7760ec81dd0605 0x15d25aac1d716a9 0x141c37d4d5b874a 0x8242e14d5d8a16) (w 0x1ccc0c988fc9abf 0x13cc4dd4d61856e 0x359606989d89ac7 0x235a6b3c8950ced)) (q (w 0x5ec50d4d6986ce 0x9ac07782a49ad7 0x35be688880e9adb 0x15e26b8c045074d) (w 0x1bc41c94d73940e 0x1bf437d46f18df6 0x35de0c288f09aeb 0x50c6bcc4e70a7d)))) (q (q (q (w 0x35f60a1853e9af7 0x33ba6bfc59310e9 0x6140de4d818c1a 0xac45f282b29b07) (w 0x361633082a897cb 0x15da6c3c3870771 0x56c64b4d898702 0x348e3458d22992f)) (q (w 0x264615c83811321 0x362e153860f127d 0x125a4e6c9cd0aad 0xff446b4d8d81e2) (w 0x36464c582a29b1f 0x364e0778acb127d 0x365635b81e90d81 0x201a6cbc4930551))) (q (q (w 0x9bc5504d99902a 0x52c1a64d9b84da 0x61457f88c09b3b 0xe4434586f49b3f) (w 0x21ae33e886a9b43 0x368e18680e50571 0x28a25e9c38717a5 0x190a514c38f01e6)) (q (w 0xa8a6d2c62509ba 0xada57fc18515fe 0x6141544da78206 0x36ae03581be9b53) (w 0x36425dac30d1769 0x61418a8d9f1b2e 0x36b602783a89b2f 0x19126d7c5b710e9))))) (q (q (q (q (w 0xc546174db18c46 0x36d634386bc9b67 0x27026dbc4d91415 0x2a9c36249c18862) (w 0x36ee01481789b73 0xa1a6dec0e70225 0x9c41514dbf84da 0x2bde57b8af09b83)) (q (w 0x370e28785bf0cc5 0x2d6a6e2c51111ad 0x9bc5594b5b89ba 0x2bce579843c9b8f) (w 0x91c03080570da1 0x37261888b3c8da3 0xf026e5cb351565 0x82c0de4dcd80d6))) (q (q (w 0x1b140c186809b9f 0x374e11f83489ba3 0x375631284c10c85 0x14ec29e84d91559) (w 0x189c16e86449baf 0x376e2dd86c49bb3 0xe9a6eec1e510e9 0x8ec1a44ddf809a)) (q (w 0x79c2f74de185d2 0x226a6f2c5f31bc7 0x52c48d4de786ca 0x37a6276898e9237) (w 0x3a407680150d15 0x8cc3644deb8232 0x37be271853e9bdb 0x3bc01b80351b15)))) (q (q (q (w 0x37ce36086b69be3 0x1c26fac30d0695 0xf7c2f74df78472 0x63a6fcc5910c86) (w 0xc443644df39be6 0x28544114dfb862e 0x37f622f8d06942b 0xaa26ffc40307a5)) (q (w 0x11542ff4e0182f6 0x381630285689c07 0x2f4a703c5b313f2 0x13a42174e09830a) (w 0x382e0798680885f 0x28a260bcc170d89 0x84c2b44a298316 0x6b41434e0d8416))) (q (q (w 0x12020d6c34911e2 0x7bc2fa4e0f86d6 0x20e430789089c23 0x38560b182109c27) (w 0x385e02a80ed0229 0x17ca70cc4df0da9 0x37ea70dc40707fa 0x6fa70ec34f05ce)) (q (w 0x130c3084e1f8032 0x388e2018a189c43 0x12de1e58451096d 0x2cf2712c13d0231) (w 0x389e6fd85131abe 0x1ef2714c4dd1695 0xbf4192883f101a 0xafc13a4e2b8eee)))))) (q (q (q (q (q (w 0x6fc10281909c5b 0xa406e4e2f8376 0x45206ecb0f162e 0x3947154e3180aa) (w 0x38ce20085130932 0x9d271ac03d0375 0x184471bc16503a6 0x1adc35884c31c5e)) (q (w 0x1bfc035838317d6 0x2fa433c867d0d0e 0x125407680e901de 0x4f45854e3987c6) (w 0x38f61c386791c77 0xa1471e8e3b1c71 0x3b4074845f092a 0x189c3224e3b87c6))) (q (q (w 0x11fc71d87769c7b 0x38ee408845f08fa 0x5940de81d10321 0xd1a71fce2f1a12) (w 0x74c0e881e9064e 0xd8a193cd0902ca 0x4e4115834785fa 0x5400c8b0b037e)) (q (w 0x3a41c386791c83 0xf8c24a881101da 0x390e22f847d08fe 0xa147218e411c71) (w 0x117c23e847f1022 0x390635f8e2e9c73 0x38e4721c9e50f09 0xff41e94e399c76)))) (q (q (q (w 0x3a45f486791652 0x4f43bb4e3b8926 0x385c1f18e3b1616 0x117c23e847f17f6) (w 0xd1c3c24e459c72 0x8ac72289f71c8f 0x6458581bf0272 0x38e45fd8e3b002a)) (q (w 0x11f423f83e31c2e 0x17c47c4e4588be 0x126408a840100d6 0x11fc5fd83e31c8a) (w 0x38e671c845f08fa 0x391631585650cc9 0x1842724c3150cc9 0x1ac471f470b8e16))) (q (q (w 0x392e33e86870d6e 0x34260dd8d090379 0x19e2662ccc50ce9 0x23e2726c0150762) (w 0x45420080150762 0x5408c4e4f8932 0x38e671c87709ca3 0xf8c4088bfb1c9d)) (q (w 0x394e22f847d08fe 0x395669085650551 0x2c7c5a68e1d0699 0x395e171828c9c3b) (w 0x12541c184df17d5 0x3b4074867908be 0x11f423f83e31022 0x4d41464e5988be))))) (q (q (q (q (w 0x38ba72ec7731cb7 0x100c43a4e5f8aca 0xe3443a4e619432 0x11fc00c8e5c9cc7) (w 0x117c72c8b0b08fa 0x38ec7274e599c72 0x11fc1f18bfb1c2e 0x38ee72c845f08fa)) (q (w 0x1dca727c68704e9 0x159c7174e399c72 0x21d436084070d6e 0x7940dd81bf040a) (w 0xa2c146860d04da 0x6424981bf1c72 0x2fec678811507c6 0x402f847d08fe))) (q (q (w 0x38e622f8e591c76 0xf4c68d86bf1cbd 0xe0c1e94e3b8376 0x3b40748be90cf2) (w 0x19a42618dfe9cb3 0x37fe3438dfb0cce 0xd7c44488c30571 0x203c1098e609187)) (q (w 0x38e43b84e5d9432 0xe4c2b086109c73 0x397e1e884c31a3e 0x387471f814100dd) (w 0x1a4c72f88f9071a 0x1ba435a86ed0d66 0xdbc05d86e50dd6 0x125401d83e30cf2)))) (q (q (q (w 0x1aac35c8e3e9c3b 0x38fa730c6c70df6 0x1acc35f868b01e2 0xe0c1d8838707a6) (w 0x184414f8d089ccb 0x1aac35f8e3e9ccf 0x1844734c54d0dfe 0x387405d83b1070e)) (q (w 0x125401d88650cfe 0x19e40788e1c9cd7 0x399424a803b07c6 0xec1f18e6b0986) (w 0x117c4088777092a 0x399613b82b49c3b 0x2dbc2bb4e6b82f6 0x1eb415081850f8e))) (q (q (w 0xe04072879f1cd6 0x2dbe0bd845f092a 0x1b0c0c88e5f1cc5 0x1b0e36086b70d8a) (w 0xc546cb8bd10cd1 0x8d45a686f30d86 0x6ec1028b6f163e 0xdac00a8019037e)) (q (w 0xec1f18e1d0006 0x1b0e408845f092a 0xf8c1c684df11f1 0xc9c0ea8ac696df) (w 0x184411e81410c5a 0x38fc38083d100de 0x2ec22f8b6f0726 0xec33c80f10dd2))))))))) (q (q (q (q (q (q (q (q (w 0x1b9437686b50db2 0xdbc37586930d66 0x130c730406f87c6 0x392c05d8e690c22) (w 0x1ac42618e66864f 0x1a1c1e986938dfe 0xe1c19380f10d16 0x1ddc03783830762)) (q (w 0x1be01d83e308be 0x6ec2b18e410dfd 0x1af434480f4958f 0x137c433838d1c5e) (w 0x1bcc38048678076 0xf4426183930c22 0x8fc414878296df 0x387625987d897a3))) (q (q (w 0x217c70e862f17a1 0x1fcc63687f497a3 0x219c0c28bd10ff2 0x6ec0bd8777047e) (w 0xdac00a8019037e 0x1354408806f0006 0x117c24a838107c6 0xb6471e406f8d86)) (q (w 0x61447186788d87 0x235a433ce4d070e 0x1ba471c36b0706 0x117c23e847f13ca) (w 0x3422037ce390eae 0x1bac30886b30ac6 0x23e41b780bb0986 0x2f4601d83e30cf2)))) (q (q (q (w 0xbf44b88a630f75 0x21ca636c15506c6 0x1fdc3fa8e4185fa 0x90421c4c6d98da) (w 0x1e8221cc1bf1c76 0x1e8e63687a30966 0x347c36387030872 0x6fc0dd822b0aca)) (q (w 0x13540728bd10032 0xe1c408803b07c6 0x10e622f8495071a 0x130c30885611a3d) (w 0x5472688f90176 0xf8c1c3838d0872 0x204422f84950076 0x1ad43598e3e8873))) (q (q (w 0x130e1b786e50dd6 0x1e8c11b859b0bdd 0x1bcc1c98c930806 0x8ac35b86bd0e2e) (w 0x130c00c81bf1c5e 0xdac1c183268987 0x1354072845f0986 0x1e12193c03b07c6)) (q (w 0x184431087731102 0xdbc05d86e50a9a 0xc9c00a83b11c9a 0xec1f184d50872) (w 0xc9e408845f092a 0x2dbc37884031a79 0x640dd82a1053e 0x3c44338e4d0cf2))))) (q (q (q (q (w 0x1a4a21cc3e30076 0xdac471868b0d0e 0x3c44338e4d08be 0x10e4261c3e30076) (w 0x204422f8495064e 0x1e147158772864f 0x10e619e84d501ca 0x1fe22a6c1551c8d)) (q (w 0x1dcc2a687f71092 0x19e400c81bf0456 0x10e407884c31c9a 0xec1f184d5064e) (w 0xc9e408845f092a 0x10e61b18cb506c1 0x1d5c03789e5064d 0x117c23e847f1c72))) (q (q (w 0xc9e3458dfe80df 0x130e1c6818110e9 0x3d22a6cc630d89 0x14b447c86a30006) (w 0x387a349c4d707c6 0x100c3784703802a 0x1e8e19782b28e2f 0x117c23e84e700dd)) (q (w 0x381c52f8bc880df 0x297e0d1857490cf 0x23ee32a88fb06b9 0x2dbe3108b390565) (w 0x1eea5e8c9fd0565 0x54c39f4c639cca 0xfec20185ee82a7 0x125401d867e98db)))) (q (q (q (w 0x1d5a649c81108be 0xb841464d3d9c72 0xcfc4c54dff82ba 0x64145828d037e) (w 0x37fc1f18327002a 0x7941464e1f88fe 0x18a41e94e2b82ba 0x38ee33486670806)) (q (w 0x23e2723c1e7037d 0xe1c1c685b31a3e 0x9bc41c87769c97 0xc6444e4e5f9926) (w 0x57433c881b11c6 0xec13580f10422 0x11fc1f18811092a 0x397c44ec45f08fa))) (q (q (w 0x1ae44fc8e2e9cbf 0x81443986c50f92 0x182413682d303ca 0xa2c14681bf0376) (w 0x58400a8e1f0422 0x11fc26a8e5f0006 0x117c24a803b08fa 0x387e71c806f1022)) (q (w 0x227610881611139 0x19543dc861717a1 0x397e32c88730b56 0xc2c33386fd1409) (w 0x392c32a86210c22 0xa240ae82d31cbe 0x394649826f0516 0xf8c26a84951022)))))) (q (q (q (q (q (w 0xc2e22f847d08fe 0x397c35b89f90321 0xb4c0f282050d82 0x6fc0dd860904da) (w 0x58400a828b051a 0x125401d80e50616 0x11f426a847f1022 0x38ba185c89d08be)) (q (w 0x206a502c3b1070e 0x195272fc26b02ba 0x38e41854e618c42 0x3972185c06f1c3e) (w 0xa243c284dd05ba 0x11fc1f1849504de 0x130a70fc45f08fa 0x1b1435c8e2f09be))) (q (q (w 0x9b4261c2051c56 0x5414581bb037e 0x204424a803b02c2 0x117c23e847f07c6) (w 0xa2c0ae8e1e9c57 0x22747158c9304de 0xc2e71c830b00de 0x198c71684030ded)) (q (w 0x199a44ec6091316 0x1ee2649c62b0576 0x29f270fc7bd1082 0x281433c4e2b8b92) (w 0x19e426f88e29cbb 0x3972731c3e302c2 0x11fc1f1867d0d6e 0x117c24a803b08fa)))) (q (q (q (w 0x130c0df4e5d9022 0x9b472e80150376 0x11fc1f18e630516 0x117c24a803b08fa) (w 0xe1c6ba44c39022 0x1bdc3854d758706 0x1842385c3831aea 0xe343168e5d8e02)) (q (w 0xdbc47c86e50dd2 0x27dc26f82db0e16 0x130c001826f0512 0x125423e847f07c6) (w 0xc2e185806f08be 0x130e11b822f0d89 0x1bea316c3e70b35 0x1572385c4ef09ba))) (q (q (w 0xb746df4e638b3a 0x1d7c25987be9b7f 0x295c14a4e678f8a 0xb5c1a54e6984ee) (w 0x238c3808e209cd7 0x9ac23e847f07c6 0x19e2710c38708be 0x19e623e847f07c6)) (q (w 0x842736c64f0ab5 0x388433c4e6f82c2 0x3cc737868708be 0xf943244e7181e2) (w 0xa8c16086109ce7 0x39de30486429ceb 0x204424a8e7100dd 0x2a8a037c45f0616))))) (q (q (q (q (w 0x19443dc85ab112a 0x2d32185c62f1052 0x27745454e7184da 0x39e62ce887305a6) (w 0x238e1b3838911c5 0x2a0446982c310ed 0x18bc51b8e6303ee 0x38d601b8e349cf7)) (q (w 0x6ea57dcafb0f01 0x38d424c80390066 0x20e473883489c6b 0x39c637b8dfb05c6) (w 0x39f6400830b1005 0xd943c28e790f05 0x117c23e847f09aa 0x14c473885169cff))) (q (q (w 0x2ad436a85f50e1a 0x11fc5fd8dff07c6 0x117c11f8e1b08fa 0x2a8a738ce7f00de) (w 0x2a842b44e81865e 0xc9455187869d07 0x1bc3c285050eee 0x1641df4e859ce2)) (q (w 0x9bc34588e31d0f 0x19742d986fd0c22 0x218420f836b1a36 0x141422f877f0a92) (w 0x144c28886fb07a6 0x1ddc3ab850d0d32 0x32a665482889d13 0x3a2e0ae82ed0519)))) (q (q (q (w 0x11fc26a83e31d11 0x39c471c845f08fa 0x39c673f8e8500de 0x1c0205fc0f1017d) (w 0x5f430884070ada 0x322c3848e2107a6 0x1a1c33c868b1cbe 0xb6c09980bf000e)) (q (w 0xa245fd8c911cde 0x11f423f83e304d6 0x1c26108815d08be 0x15b2645c0f10931) (w 0x38860c28d770cc2 0x6145a3c65f168d 0x1ba73fc2a7054a 0x15b2384ce710e12))) (q (q (w 0x17242b94e718302 0xcbc3394e858a9e 0x117c4fb87089d13 0x293c1d88e3e8e13) (w 0xdbc34580bb0932 0x145c72284989d1b 0x1b54386869b01ea 0x6ec37b86bd1c5e)) (q (w 0x159468d82489c8b 0x27424c834b015a 0x391434985310a66 0x38bc0e981d5057a) (w 0x9d471681bb037e 0x641b58015002e 0x1b4c3728e8d0006 0x1b1c1e986b10d7a))))))) (q (q (q (q (q (q (w 0x11fc1f18bfb0dee 0x38ba00bc45f08fa 0x1a7c00c80150d76 0x159c05d80f50cfe) (w 0x5c20084070932 0x5e22f847f0c1a 0x3a1a04ec6b11c6d 0x1bdc1b7840107fa)) (q (w 0x471a809d0dd2 0x2fec1f18017000a 0x38e422f847d08fe 0x340200bc70900de) (w 0x296c3de409d87c6 0xc2c73e8cf51052 0x1dcc3c280e5188e 0x10041fe84070932))) (q (q (w 0x27626a8505013a 0x194454581dd0d19 0x274a056c83d0cb2 0x2a2c0ad8a5b140a) (w 0xd942ce8cf51052 0x1dd426a878303ab 0xcf41b284d5015a 0xf8c37b86bd11f2)) (q (w 0x15946fd8b3c815b 0x6ec24c8235169a 0x5407a8e2f037e 0x92635e80030032) (w 0x1a6c12487090159 0x144c22f86f70daa 0x2b61f18e3900de 0x9d632e85b31cb9)))) (q (q (q (w 0xedc55a81ed037d 0x8fc13a8c470be2 0x2b43c2465d8dee 0x1a6c12488f90cba) (w 0x27428986f70daa 0x2fec00b87091c72 0x11f423f83e300de 0x1ba4358409d88be)) (q (w 0x3424124c36f015b 0x12640198039077e 0x1976000840107fa 0x16468480390931) (w 0x1bdc47c86b10712 0x1f2232ec0010cba 0x2fcc1b141d583aa 0xbf406e869906ba))) (q (q (w 0x39043d641d583aa 0x7563b981d50f72 0x74c15d8097026d 0x2e43028665063a) (w 0x12642b3814f0302 0xebc21a8e3f1a12 0x75413a8d1b076e 0x11e434588f9016e)) (q (w 0x1bdc36f86bd0d62 0x145c36386950d52 0x19741e986d50e1a 0x2fec23e84d507c6) (w 0x220205bc45f08fe 0x399c3b986110c42 0x5407a8499158e 0x2dc001801906d6))))) (q (q (q (q (w 0xf8c32e86d50d36 0x11fc5fd847d09aa 0x197404e878508be 0x11fc5fd847d07c6) (w 0x38e40378709002e 0x38cc3c2401788be 0x197404e80170ee6 0x11fc5fd84d507c6)) (q (w 0x1c24037845f08fa 0x22bc53240179396 0x201413b89d912fe 0x2763d4876d0f76) (w 0x1eac3ce8e810f3d 0x2e63098554816f 0x18420a7c1450a7d 0x175c46941d58cbe))) (q (q (w 0x20a43fd868d91c2 0x1552349c62f0caa 0x1ffc401854f0b3a 0x8fc70d46938d26) (w 0x10042038a110d26 0x2aea349cd010a0a 0x389c5a6469581e2 0x540df8235047e)) (q (w 0xf4c396868b0032 0x1a54289865d0dee 0xd9434983151b2e 0x20fc34687c68d27) (w 0x101c50887871092 0x1a362828d010802 0x75613981d50d29 0x1262354c88114b9)))) (q (q (q (w 0x540dd8393053e 0x1844345801906d6 0x144c22f870103aa 0x6400a81ba853f) (w 0x1aa2369cd050d16 0x6400a81bf046e 0x1884315868b1a4a 0x614380829f03aa)) (q (w 0xf4c37786d302fa 0x117c32e86f70daa 0x1dcc349868d0a26 0x11fc1f184d517f6) (w 0x7563c2845f08fa 0xa7e60a832b1545 0x17d232ec5ab02f1 0x2c4433a468d847e))) (q (q (w 0x28442b585b10c1a 0xbe439c4693830a 0x13fc27b83d88d53 0x1c240ea80168da7) (w 0x5ec742401780de 0x756424877280df 0x5e0d5863d002d 0x5a384c2711ce9)) (q (w 0x24043c240179396 0x281634c875693a7 0x9dc1978a2117c9 0x296e11583589443) (w 0x1b2200bc0171c85 0x82c53f4a5d8626 0x2bf43ae4abb841e 0x2c466378d00958f)))))) (q (q (q (q (q (w 0x2fce13b884d17dd 0x2f2a713c26b1921 0x10e4125825512e2 0x2f2e2d0832a8873) (w 0xd741b182550655 0x5ac2d085569c5b 0x38d600b87709c67 0x38de0b585a10ab9)) (q (w 0x21b271cc8951501 0xa6c14a888704f2 0x2dec205488785fa 0xcac436836096f7) (w 0x38fe71682ff05ee 0x21b25bdc2fd16f5 0x21b21a3c3471976 0x39061b1835d0652))) (q (q (w 0xbdc53a886d1521 0x21dc33b4a919c82 0xac2721c61704f2 0x77c13e82d1193a) (w 0x2c1c6394c9d9ac2 0x397617286489c8b 0x63a733c609050d 0xb843644e758ac6)) (q (w 0x399c3234e7d85aa 0x3a362d886749d0f 0x107c2c78c831989 0x20fc2a4865103ba) (w 0x10dc39e41dd8c5e 0x2bec3c14e8f8a7e 0x3a461ee8ab495f7 0x1d5a749c16f12a9)))) (q (q (q (w 0x13c468084011282 0x272c41a84c10eea 0x1e14354883e9283 0x1e3274ac1550d53) (w 0x21243bb4bf197e2 0x3a5c21c87ca9d2f 0x1aa25f8c01717e2 0x1dfc74a8bf1067a)) (q (w 0x20d426a850509e6 0x732354c9411396 0xb641a5494184c6 0x30e60b78c3897e3) (w 0x267274ac9cb0efd 0x22545d2499d81ca 0x27945f98784974b 0x20d426a85050d52))) (q (q (w 0xcd464146a98ee6 0x22125f9c62f0ce6 0x9640ef488581fe 0x3bc7294e97849a) (w 0x3a6e74087769d33 0x262274ec7750f0a 0x7ac01280970462 0x1a5c3528127026e)) (q (w 0x349c14680190d02 0x3a474e82e3027a 0x3404200849901da 0x141422f875708fe) (w 0x1aa474a852f0982 0x25e41a84f109e6 0x2472118cc750f8d 0x3a241b0830904aa))))) (q (q (q (q (w 0x1eb234bc32f1c82 0x135428287cb17e6 0x3a540aa883509e6 0x254c57d46a5812e) (w 0x101c5518567061a 0x1e1468081530802 0x183409c852f0a0a 0x3a5426086a51072)) (q (w 0x13c427986a9012e 0x38fc3dd4097906a 0x3a043c641538f5a 0x1f2a352c7990f16) (w 0x1a940a98bf30d2e 0xa1426a8505002e 0x25c41a84f30d52 0x1eec0ee8e1e8d2f))) (q (q (w 0x31743c041dd867a 0x101c24c856701ca 0x38d40ee8d010802 0x1a5c41c82690c1a) (w 0x117c27984f1012e 0x20d426084d50a0a 0x3a5429786a9050a 0x77673a8610812f)) (q (w 0x4cc17680bf1301 0x844144847f0032 0x1aa404b8e2704d6 0x1e1c41a801708be) (w 0x2fe0728810812f 0xd6c12582551939 0x2f6c3ab4133865e 0x984667835a8d2f)))) (q (q (q (w 0x106429446a5865e 0x3582354caa3133e 0x6433c4afb912a 0x2fce272878497b7) (w 0xdba64ec1f70cb1 0x21343c243cd879a 0x394279877515f6 0x20d426a8d3d1022)) (q (w 0x25c34b8773012e 0x2964641880c909b 0x1e64408862f01ca 0x2726b0c0170f16) (w 0x39a43ba409d821a 0x27642689e5013a 0x2a363dd8a8d18c5 0x6540e2821b00a1))) (q (q (w 0xa44470800f00f2 0x3340698a8d107e 0x358440880e5013a 0x279441a84d508be) (w 0x238a028c097109a 0x11fc259877909be 0x14440880f1092a 0x272c426845f0efe)) (q (w 0x11fa028c835012e 0x27626f845f11c6 0x19e2028c0510ee5 0x9bc10dc01911c6) (w 0x117c144828d08fe 0x2f6c145484d9c52 0xc941594a8d88fe 0x2a325edc0e50eee)))))))) (q (q (q (q (q (q (q (w 0x3a45ed809d04d2 0x2f6e22f847d0076 0x1db431782ff0265 0x1dd457d8bdb0ebe) (w 0x20444f280e5091e 0x12540288d3d012e 0x25c34b809708be 0xec172884c97b7)) (q (w 0x148c28e890c909b 0x358663a87fc98c7 0x5ec0cd85690f01 0x225463f82b90b62) (w 0x2a342d5860d04d2 0x387e63a8780951b 0x20cc5468e69870e 0xe040728d3d0f0a))) (q (q (w 0x135424a884d0076 0x2044074845f08fa 0x1445ed87570eea 0x213604b8697012e) (w 0x2a36197825506c1 0x1e2c3cc815506a1 0x13546944bdb8f1a 0x2fc57d8d2988fa)) (q (w 0x5543d687cb0c5e 0x2fe00b8bdb08be 0x2a343e5862f1a51 0x54c40880e515f6) (w 0x5c22f8bdb017e 0x640f48980817f 0x3c4108828908fe 0x2fc1358e271022)))) (q (q (q (w 0x25c00b845f13ca 0x2fe4268e9500a2 0x137c137821b0519 0x11f401d883905c6) (w 0x1eea0a9c45f08fe 0x54c24a421b9ac2 0x2fc22f80971022 0x29d2028c78700a2)) (q (w 0x317204bce4114c6 0x8cc1a640bf84ee 0x186c42b41538626 0x82c0c7484d98ba) (w 0x13746ba861090af 0x2f6e4108774951b 0x2c3e3da8b0f0fed 0x28143c28c9b17b5))) (q (q (w 0xd1c3c24d298272 0x38d44e589e51a52 0x772694c7730eee 0xa94153865f0636) (w 0x18442b0870083bb 0xafe3118663057e 0x5bc65d886d039d 0x3586008868a8e03)) (q (w 0xdb41c9809d08f5 0x1af436a867d0de6 0x83c01e818f0d6e 0x126469082a90aca) (w 0xdac23f409d88be 0x35a61b58d689aeb 0x1b5433e836d08fd 0x1594107818f0d6e))))) (q (q (q (q (w 0x19a46c886290806 0x5c18a886501e2 0x204422f84950076 0x31943ba436d80a2) (w 0x5c04e4e419c6a 0xc5434a85130a22 0x37ac089409d80a2 0xf8c1e98757027a)) (q (w 0x11fc2898511106a 0x37ae694805108be 0x71273ac5bb0cc9 0x22140cc88e10432) (w 0x3c0b78e9300f2 0x3a5606980cd0f0a 0x15b441183170319 0xe1c63985b30c0a))) (q (q (w 0x398c3dc8c530f6e 0x3c0b7803100f2 0x33400b8e950f76 0x117c23f836501a6) (w 0x1af44f2886118a7 0x20d423f83e30dee 0x1434694845f1c82 0x38d402885130a22)) (q (w 0x35a423f4c739bd6 0x14418a869508be 0x27443080f31a52 0x14442898deb18e6) (w 0x2760288d290a1a 0x2a3622f86231519 0x27946298e190d6d 0x11fc41a83e31ab2)))) (q (q (q (w 0x34a4720805108be 0x30144304c539c6a 0x314e0288d2918a6 0x31ce3ae80bf0ed1) (w 0x2fa472786ff19a1 0x226c074836b11c6 0x2c7c71a838718e6 0x117c24a803b01ca)) (q (w 0x144694809d1022 0x2ec44e4cd198a6 0x137437885610c22 0x28646fe8403106a) (w 0x117c24a803b0c46 0x238244ec0511022 0x38943ab4deb9126 0x37dc7124e19802a))) (q (q (w 0xc9c33f868f05ce 0x117c24a803b0cfa 0xc9c6298e18864f 0x2044668883507c6) (w 0x5c0288d29013a 0x5bc73143279136 0x1db46398e4b0ed6 0x38d4193800301d2)) (q (w 0x204422f849501ca 0x334444e836518a6 0x14441a83e3013a 0x34a404e836d1136) (w 0x282469c409d8ee6 0xe0470f432798ea 0xd221b6c499149e 0x27446fd86650bd2)))))) (q (q (q (q (q (w 0x19fe31182e50c8a 0x22763328d5f0691 0x10f2629c4430a91 0x50433083bf0be2) (w 0x126409b83490066 0x49c0f681e303d6 0x9b40b18d6911c6 0xb8c41c828d04de)) (q (w 0x143404e801708be 0x1b5c35386d50e0a 0x14441f183d30d66 0x49e1b580510a26) (w 0x1a6404b80e506d9 0x143422f81270eee 0x49e02884f30f0a 0x218209bcaeb0691))) (q (q (w 0x226c028850d024e 0x9bc5464127906a 0x49c3ba41eb91c6 0x7b400c8162824f) (w 0xdb61728645051a 0x46221ec5bb0be1 0x2fa400a80191cb6 0xf8c1e9809d1ca6)) (q (w 0x1d5c02885130a22 0x20d409386999136 0xc72093c0170ee2 0x1abc36d82bf06da) (w 0x137438586d50dee 0x11fc10986231bfa 0x117c24a8a190806 0x5c22f880f08fa)))) (q (q (q (w 0xafe093809d00a2 0x21721b6c155012d 0x1a9e2978e1d012e 0x434382c2e31909) (w 0x1c2e22f84950076 0xe1c10d836d0eed 0x21721b6c38101ca 0x1c2c1b686a702aa)) (q (w 0x117c40880e5092a 0x226c15f8127013a 0x167405c436d8a5e 0x396438240b99052) (w 0xdac01d83e309be 0x49c408845f092a 0xd0414646a7813a 0x393433c81190032))) (q (q (w 0xec1f1845f01d2 0xec41c87051316 0x125404e80510d4e 0x1c16093881108be) (w 0x137c04b8beb1409 0x35641c3821b0462 0x39429783e306d6 0x86e22f84950702)) (q (w 0x22c08c813b0e8d 0x1f243df84b700a6 0xd9424784790ebe 0x8c622f84950702) (w 0x1dac3b082611a9d 0x14c25b470b8eda 0x1de43c181390232 0x8c43858785012e))))) (q (q (q (q (w 0x3941b2848f08f2 0x25e22f84950702 0x18ac118c6c11331 0x198c3348aed03ce) (w 0xfec2018c6d0be6 0x137c04b88670de2 0x125401d87050436 0x14422f881101ca)) (q (w 0x226c1f182bf024e 0x2e43b5409786da 0x22a4426421b8eda 0xdb603c800e857f) (w 0x1dfa25bca7510e5 0x20d43ba809709ce 0x117c353847e812f 0x11fc26e81ea8c57))) (q (q (w 0x7ae22f86231bfa 0x288c5318a751775 0x5540f587991526 0x274028862b0f1a) (w 0x1254072878b1a7a 0x5c04b881108be 0x1e3a093c4d5024e 0x25c69e81270966)) (q (w 0x49e22f847d002e 0x1e4a0f5c1e902c5 0x25c22f81271212 0x1afc5a34097802e) (w 0x124c1c381dd054a 0xee2093c26b08be 0x35a41e984b387be 0x12646ba80f10d16)))) (q (q (q (w 0x117c7138017024e 0x144c288809d012e 0x158c1c9412780a2 0x1af432f86f30c22) (w 0x124c0ee82a7054a 0x6446b41dd8a26 0x3c423f828b07c6 0x144c09381dd0932)) (q (w 0x389c13580170a22 0x25c04e805108be 0x1b1418d8e3a802f 0x640f4868b0d02) (w 0xf8c642828b1926 0x23fc40880f108fe 0x389c135810d002e 0x25c04e805108be))) (q (q (w 0x5c34c8696802f 0x5e22f847d012e 0x15ca028ccc10ae9 0x31943b940979412) (w 0x49e64a8970813b 0x49a0eec4e5138d 0x59c4aa412784ee 0x197e6b881cc8c57)) (q (w 0x250234bc16b130d 0x17342b946998116 0x1c162e985fe8d4f 0x1c2e470864f049a) (w 0x31ac520898703bd 0x72c0e7821711c2 0x219e0b7808d10bb 0xdb2454c13d0225))))))) (q (q (q (q (q (q (w 0x139423e48d78106 0xbe417e873891c7 0x5bc42e47398536 0x235e07188d710bb) (w 0x258247fcaeb0879 0x25062ac85570056 0x21a24b0c20303bd 0x21a614a829b04f2)) (q (w 0x35fa4ccc50d101d 0x16c456b49c78b22 0x2a36107866494c7 0x17c256bcd191a61) (w 0x15725a3c5f507fe 0x30925ddc59f06e6 0x132c2814c6b8a9e 0x2502639c3f718db))) (q (q (w 0x38b2642cc0b1482 0x221e17e8887023e 0x207c20b8e970cbd 0x66c62e884d04fa) (w 0x4de18b81368cbf 0x213617289671751 0x45264ac2330879 0x16c42bb4cc180ae)) (q (w 0x34a65e38d6899a3 0x14269ec5d5074d 0x6445240518336 0x231627288c49ab3) (w 0x6a2503ca07001d 0x73c0e58d5f842e 0x13bc26e88749aeb 0x2aa61698aa89aff)))) (q (q (q (w 0x14fa6fbc20b15c5 0x180a6fec149086e 0xe041e54e198896 0x4e41ae4e1d80a6) (w 0xe3c67f4e1f861a 0x389e0c588d899ff 0x254a668c38119a1 0xb840b14e2d829a)) (q (w 0x297271ac2890516 0x184c6124a5d861e 0x11341ec4e3b9052 0xa32725c4431c83) (w 0x27f41ad4e4d8026 0x4ca727c2610b4a 0x394433c41338c5e 0x63a728c45f08fe))) (q (q (w 0x58472f4d959b2a 0x388671084949ca7 0xd8c1ae82191111 0x396e6a586729cb3) (w 0x18bc33884191545 0x3a5617e87729cbf 0x27ea74ec149193d 0x3a861c08e9f82f6)) (q (w 0x2f92751c2d30519 0x1c6a752c2b11272 0x397c40e4ea79d16 0x207660a832b1546) (w 0x251c1bf82ff19b9 0x16742aa8557005a 0x85c2bb402d8a9e 0x155432e8558928f))))) (q (q (q (q (w 0xddc0bb85588cbb 0x3aa666e837e982b 0x18c45b24eab82ee 0x218a756ca370bf6) (w 0x39843314eaf921a 0x138c26b86f10806 0x204401d883509aa 0x204622f850d11d2)) (q (w 0xdcc1ec84410c05 0x39862aa863116f2 0x153c2ce8a3716ce 0x11e41428eb1805a) (w 0x228e2e688a29d67 0x2d9c5bc4eb594ea 0x228e5bc88a29d6f 0x3aee17b8eb994ea))) (q (q (w 0x2a1c3c74eb39d66 0x1e0c2c487709d7b 0x3ace00b8eb31d7f 0x21824efc36513bd) (w 0x732408c7571022 0x2343bc486190da 0xbfc17b895b10c2 0x20463ab8eb31022)) (q (w 0x28dc5b386131cc1 0x24243f94e618b3a 0x398417b8b7914a6 0x1e542c487fb0b3a) (w 0x204640887809d67 0x3b063cd85891005 0x20fc43183f71039 0x3ac67588ec1103b)))) (q (q (q (w 0x352c53a85d7133d 0x3ac475d8ec11d87 0x2a8c26586a89d63 0x1e1c75dcd4b107e) (w 0x3aea762c48f0a5e 0x3b1442f8e3f02aa 0x175c2b9485f891e 0x2342a787db1d8b)) (q (w 0x29d4436895b039a 0x3ac442f82ff05ee 0x20443c0828508f2 0x1e82408c0170eae) (w 0x39842ab85551d56 0x204423c854f0b3a 0x1e9c2c4878890bf 0x5c42f8ebe9d63))) (q (q (w 0xbf475c8eb090bf 0x204400b885f05ee 0x3ac60b78c6a90bf 0x1a5c436895b038d) (w 0x3ae62a78cbb02de 0x217e42f88110ee6 0x3b1e2c48e610ff5 0xbf476388670f29)) (q (w 0x217c3b487d50f4a 0x218a408c811002e 0xbf4755485f98e6 0x167401685570aaa) (w 0x2c6c3cb8c738a9e 0x5c475485549d57 0x3aa62a78c250b3a 0x115a763c78308f2)))))) (q (q (q (q (q (w 0x5540a883eb0826 0x21cc1b186030bf6 0x11243b482610b3a 0x16342c38eab1d8e) (w 0x3ad2763c479075a 0x1e043c18eb584c2 0x16342c38eab1d8e 0x5c23c8811075a)) (q (w 0x1e542c487fa9023 0x1d84730876a9d8f 0x1e3c73087969d93 0x3b3673087789d97) (w 0x21cc6a883eb0c05 0x9841b181550b3a 0x3b24765878308f2 0x204400b85830af6))) (q (q (w 0x218411085fa9d97 0x353c3c948618b3a 0x2344304ecf8f1e 0x2de44e58ecf0ef2) (w 0x1d5c17b8a750f06 0x5c2bd85831d96 0x184c46d48619022 0x16744398a3709aa)) (q (w 0x21842c0801691b7 0x18cc4cd48119022 0x3b2e10e8a0e90c3 0xac204bc0970ae9) (w 0x66c2958ecf93fa 0x16a44314ed184ee 0x3b5629589fc9da7 0x224a76bc60513f1)))) (q (q (q (w 0x1e0a55fca91157e 0x2a1a76cc5891cc2 0x160c0d587d5005a 0x1de476c80169db7) (w 0x3acc45187829db3 0x5c53a82f708be 0x160c76c82fd1db6 0x5c23c81ab0b12)) (q (w 0x3ace278847c9147 0x44c07680e91ca1 0x205a728ca910272 0x1ef20f5c21103d6) (w 0x39443ba481d903a 0x20444518e990ee2 0x394674c88109147 0x226c1b28ad50171))) (q (q (w 0x27f455f4ed988be 0x64c4ee81c6957f 0x3b6e26a8e7893bb 0x29d276ec2031d4d) (w 0x3aa476fc5fb0b9a 0x1e9441e82611dc3 0x3b8241ec63d0f4e 0x3b8613087b70b3a)) (q (w 0x153c1938697157d 0x196c76c84490f72 0x5c2c3858d1d56 0x204474c8479075a) (w 0x5bc6424abf9146 0x3b8409987fe990b 0x4cc4014ea99d52 0x123c7288ea9103a))))) (q (q (q (q (w 0x3aac2c08811021a 0xeb42c3858d157e 0x204623c80171146 0x205c4ee8ee10f71) (w 0xb4c17b8a7510da 0x3aac2c0883d1022 0x228c1d685870b1a 0x3212408c479002e)) (q (w 0x161c755881105fa 0x228c1d680170b1a 0x3374756481188f2 0x27342aa81f703e2) (w 0x1f1c2ce854f0aae 0x6ac2c485830f92 0x20464088776903b 0x20f60ef895b1d89))) (q (q (w 0x17e2451c37311d5 0x77c1ec85cd0882 0x167451b8b670c62 0x17ec1e1894691d7) (w 0x23ac47085cd0bf2 0x153c651855506e6 0x16342c187bf0f8e 0x16940ef48eb8b3a)) (q (w 0x184c3198b510cb2 0x7cc2fd49478caa 0x172c1cb49dd8b4a 0x2afe10b85fa872f) (w 0x2afa642c5d30bf1 0x7c42ab4abf8442 0x5ec6684e51939a 0x3aae2ef899e9d53)))) (q (q (q (w 0x3ab603281470231 0x2732762c6871cf9 0x2ad2770c6510c26 0x21c41434ee3884a) (w 0x3b9e72982869dcb 0x3892774c3e11569 0x397c7554e2580d6 0x16ac64e89869d57)) (q (w 0x113e2278ba2930f 0x34fa5d1c1f70ab5 0x10ac1dc4c9d8b16 0x3bb61198e7c9dd7) (w 0x36ba777c5d7141d 0x5741434daf8b6a 0x3bce02c81bc9de3 0x3592681c5251a05))) (q (q (w 0x15ec5304d6584ee 0x360e2c18d8294c3 0x2dba676c18919d9 0x23ac40e4b6f8c2e) (w 0x23ae1788d62903b 0xd3a6b1c13d1041 0x8740ef4ef5828a 0x3be620785709def)) (q (w 0x17ca77dc1350901 0x8fc3c14ee99dd2 0x3bfe1cc83ca9dfb 0x2102780c16f1849) (w 0x19c08c4f038da6 0x3c1e30b82b89e0b 0x377a784c6130cad 0x34e463a865f082e)))))))))) (q (q (q (q (q (w 0x377e0268afa8cbf 0x3c2e2dc85b31a45 0x170a786c1ef0be1 0x173447047298e52) (w 0xdfc2268cdd0bf2 0x153c5ee855502ee 0x51429d4f0f8b3a 0x18ae470862a9e23)) (q (w 0x2eca789c1610515 0x6141534f15828a 0x45c02983ca9e2f 0x1a046ae853a9e33) (w 0x3c760c287809e37 0x1fca434c8e110d1 0x1da23c9c7930b06 0x1e5a78fc7590b06))) (q (q (w 0x1ffa790c57b0b06 0x3af2791c79b0b06 0x194a5ecca8717b2 0x172444a85a513ba) (w 0x259a4eec62f194a 0x3aa43344ebd8682 0x3c9628688e91b22 0x16742a78de70aa9)) (q (w 0xf0e1e189429e4f 0x226e17189df1135 0x1a9a4a1cebf002d 0x236c47089df957e) (w 0x210275fc59d0a9e 0x117c7938f2315aa 0x186c1594ad5802e 0x3c9c60287929e53)))) (q (q (q (w 0x1e4e4088ad5002e 0x30162a78c7117b9 0x186c1868be50ee9 0x394410e83491876) (w 0x11446a785f90456 0xb4c2ce8c051636 0x11446198d4e98e3 0x31c475f88e11636)) (q (w 0x16743c98ad511b6 0x250c00b881108be 0xe044ce86e28f27 0x67c5078575044a) (w 0xc3433448db8a9e 0x15dc30d85b10572 0x125c1c080e50aea 0x1cda4a1c50d11d2))) (q (q (w 0x16745ee8e850382 0x22bc15f865e8383 0x8ac4998602857f 0x2cfc1ec465f869e) (w 0x77a499c4f709fe 0x19524cec8e1159a 0x9f441e4acd8c26 0x66c44a82b10c36)) (q (w 0x2cfe112832695ab 0x1e02619ced90f05 0x1e92619cc330af6 0xc9a638c7a70af6) (w 0x153c34b88db15aa 0x5c61987931db2 0x236e16a8288864f 0x1dcc408854f1135))))) (q (q (q (q (w 0x2b562bd87829137 0x226c6388c2b1015 0x20441938ed9002e 0x20446f38c389023) (w 0x219c3b5489b8f26 0x3b643c987d71d32 0x219c3b44c339022 0x30cc2bd87d51d32)) (q (w 0x1e4c40883271016 0x3b6400b889b0892 0x1f5c2bd87d4864f 0x2046137828a8f27) (w 0x44a433cdfb0699 0x3b4089489b81d2 0x31c601a81909867 0x21ca6f3c3270ef5))) (q (q (w 0xf62728c59d180a 0xcbc72f4ebf8a02 0x3c9e761883e9db3 0x1802795c4530c01) (w 0x2222796ca750b9a 0x1e1a797c35f049e 0x14043c18b6511a6 0x14ec282877b09f2)) (q (w 0x243e19384d5121e 0x6d61a781b50519 0x200a5b2c50d16dd 0x19543178b65128e) (w 0x39448781b505a6 0x243e3b981190226 0x1b8c15986171785 0x3674089830d01ca)))) (q (q (q (w 0x243c11f834f05a6 0x2dbe17181b4921f 0x243e487879d0232 0x1cae317872b1065) (w 0x214a487c90f0ee1 0x157c31e853b0a1a 0x3a42168f1a9787 0x464089853f00be)) (q (w 0x2f0e3bb8bc31c2e 0x214e2af863d10a5 0x1cfc1328f2d128d 0x143429e841f0f06) (w 0x2ab2429ce9d10a6 0x348c47484650d16 0x251e286853d084a 0x3a44a38f270f0d))) (q (q (w 0x385c08c811300be 0x1ddc597855f10a6 0x1dc44878bc309aa 0xb4c76e8a7490a7) (w 0x4fc4298774921f 0x251e669853c90a7 0x27f40cf82690571 0xb4c17f8a750512)) (q (w 0x3b760cf81de9787 0x1f12429c8530ead 0x255a5b7c4fd16de 0x185430b82b50b56) (w 0x2b3432a86591e37 0x2dbc3bb81b505a6 0x46407283270ef6 0x36b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,116560313385109),(11,6980034645),(13,792726454290980997),(18,2213848004917117108228),(22,626470506182384835645664559272),(40,69823804974946435258982534),(55,140203907670055),(64,92918531629193),(73,900812294652559497),(74,1080987069898621072),(75,9372026980363782176934),(78,100616656551988),(86,2662693),(87,7047444454062500708488),(91,76472749255711228795732020),(92,139104395952324),(95,1040432131384615062),(103,117108257235078),(106,508942496181854240),(110,76472380379407893694447762),(111,139653010940118),(113,99517144965267),(147,869298644213735593),(153,631425892489710327135999434904),(155,572024227247915055),(167,53332488618049),(169,508942495712141344),(214,19647332235249081842548777),(218,344404140677043773443694013661548392947735),(224,1148557009375518889),(234,1148557007965921332),(235,220455974060076),(238,4686035998007800537120),(245,1315081331319046148),(262,30239925592079),(264,3691421732),(269,8117450181530373455896),(273,103366241173637),(280,2361467000100808409132),(284,292766964148019217),(292,1319596477093814276),(314,122106193763040056035655730),(321,100067639189659),(335,140204712902849),(351,72846303991414398502772868),(354,1139548159443689627),(358,139100369068205),(359,124258908332187),(386,138551351550132),(388,138551150149807),(389,9408979010358151610422),(400,1432213955031851062),(402,106115690905654),(403,16979255381),(405,140200686117036),(412,9371810781190369230996),(419,1139516820744904864),(424,1148557006153900192),(438,761192459464155268),(459,1085494518957596873),(481,954878033323925636),(486,1459209714809741316),(489,224306412503116),(500,8892402629995449065648),(514,38387453479846891496267846),(517,1085473625820594345),(518,572019280922140745),(535,563003284902903825),(540,1148524019999645856),(542,4685981960860726591535),(543,123709689569481),(548,131956831232073),(551,68010120926460533521105029),(556,1148544911525994671),(557,68725181653069),(564,14757823148216879308818),(601,3837341644433029382212),(603,1139543211641413806),(609,1783487578738401321),(617,1139534415481462938),(652,4649007398023202455628),(661,9334921796642577686697),(662,1837521980522930254),(678,30829748465705265861550086),(739,13503584176538181550119),(789,9334876759546322591913),(790,1639378441399410732),(796,1017933926403367090),(814,9335070422577039343748),(815,72846487931883944436793376),(828,3136315827283694764036),(829,213856219611140),(830,216055242866692),(831,14905541237437054328885),(832,218254266122244),(833,50583239565348),(834,213858904293420),(835,222652312633348),(836,3318039),(837,224851335888900),(838,4169450606598088564777),(840,3318025),(841,77077211823232327721869353),(842,47832917008403),(843,139103388934313),(844,1085478022457639057),(846,3252503),(848,9371635122109512581172),(849,3350807),(850,9408979020801700716713),(851,1085494518957334694),(852,9408979011457529856190),(854,3219749),(855,3252517),(857,3350821),(858,3186983),(860,3252519),(861,3285287),(863,3350823),(864,216057927548972),(865,68726725025851),(866,217707194990636),(867,213861052039244),(868,222105241501740),(869,224854020571180),(872,18610672678221916912980718385530798089),(873,139103322218702),(874,216060075294796),(875,220458121805900),(876,3187007),(880,3350847),(881,1040435979809554582),(883,3252549),(884,3318085),(886,3187015),(888,30830929165428868883472390),(889,3318087),(891,222657145061452),(892,14647120165776485146642),(893,217709342736460),(894,26643054691),(895,27381252195),(896,106115020169352),(897,468412297619251205),(898,8892393607403165581487),(899,3318097),(900,441397847418920998),(901,626470505813431943620986314921),(904,3318111),(905,6644211748),(907,33551455035462749084246022),(908,69827377766453),(909,2213848004917117394950),(910,76473450412175103421218985),(912,132507124900045),(916,12064675088394053337134),(917,140204712886445),(920,99517144924307),(921,1148518522240204950),(922,8486403092793753395252),(923,1148550411970207920),(924,77078356052833091903062164),(925,14647138180724011745284),(928,756683907134595081),(969,1080990367828746312),(977,1148524020133937302),(1027,463922444504809545),(1028,463924093772251215),(1029,1080990366620786742),(1030,104465887043734),(1031,69827377741886),(1032,3557064723),(1033,563009333223923780),(1034,69825297276990),(1035,4026982453),(1036,463922444504735766),(1037,2576009637332894140240437096529924),(1038,9335137974367392628777),(1039,130857387319462),(1040,47832447057945),(1041,572024230469492798),(1042,7859263343236157448361),(1043,140203706269907),(1044,139105000104156),(1045,139104395952347),(1046,67624126308374),(1047,51682885394454),(1048,34088551882774),(1049,140204713017564),(1050,6174728277),(1051,99516071190662),(1052,4362510386),(1053,5570568245),(1054,9408879933363091505321),(1055,140204712886460),(1056,140204713058524),(1057,8117432152838212812864),(1058,8117324066447155920936),(1059,192970331111500),(1060,1148557007965921461),(1061,66497598484775708381413400),(1062,68726725025845),(1063,84119082680392),(1064,1148555360108077246),(1065,626467481986069718776026947638),(1066,864775246732394560),(1067,10847144917140509089798),(1068,572017632124526614),(1069,572017632124526662),(1070,139100369002632),(1071,77078356061862833830920380),(1072,9334908288592877379738),(1073,140204713017532),(1074,572024229194113079),(1075,14905541204447343247392),(1076,1139510223205376148),(1077,3172948079714691497988),(1078,106115355779241),(1079,5132068656567198261872026636910624),(1080,96113661366432238636785710),(1081,139104395952316),(1082,3320765255823988736044),(1083,1148550412171165868),(1084,968374537145360519),(1085,117110606307475),(1086,117110136283270),(1087,100617260548159),(1088,1139548159443738805),(1089,572008835561603134),(1090,855784545856987271),(1091,9408978994412616229017),(1092,1139531664621707438),(1093,105007722922016),(1094,105015844151461),(1095,1139543211641512124),(1096,100617327526020),(1097,855784546259771542),(1098,140200551833772),(1099,9297843613625530097688),(1100,1085473624411111560),(1101,47830903496723),(1102,7423676388582859890083266424193084),(1103,139104396099792),(1104,116010759012502),(1105,139103389196489),(1106,46733808074805),(1107,1144045712428294318),(1108,4362280982),(1109,9408924951217222000800),(1110,4685909891719199383574),(1111,100615582834820),(1112,1085473624411127944),(1113,563017029805056045),(1114,119861063303365),(1115,69827377725500),(1116,15168315597),(1117,1085498366040318128),(1118,1085498365838753873),(1119,571992890495336480),(1120,571992890495352870),(1121,5131994381678839590510824705491094),(1122,4686035998007666155573),(1123,124259109773476),(1124,117112150016204),(1125,5570527285),(1126,201766424133708),(1127,33854018585810625662386222),(1128,572008834085085222),(1129,140204713033950),(1130,900803498021822473),(1131,139100369002649),(1132,2140029502323630850052),(1133,35738087759922),(1134,3320792278522472734724),(1135,1135039062660972740),(1136,139100905971886),(1137,68725986992210),(1138,32989040255012),(1139,100617461989524),(1140,572010484829143110),(1141,8389304373),(1142,139103389196452),(1143,1139534964633067667),(1144,34088551882790),(1145,106115020243117),(1146,1126024165750956215),(1147,53332622876704),(1148,3320765255824928448516),(1149,76472675527315820416852062),(1150,100617327853740),(1151,4686022496006420889647),(1152,69827377856604),(1153,571992890495377446),(1154,6644473924),(1155,1139534965237235890),(1156,6510256210),(1157,15167168549),(1158,139104127500494),(1159,9334921799932521553926),(1160,5570469924),(1161,68725651284021),(1162,508960090381426720),(1163,72846562263854626180038830),(1164,132507124760749),(1165,4612122903329531928601),(1166,140204578291884),(1167,4612122903328927907865),(1168,4169401049959085973512),(1169,100061396803607),(1170,4685909891719534927897),(1171,30240126844950),(1172,563017031214399533),(1173,508960090515644448),(1174,4169292949822187552793),(1175,38388007008284184792236081),(1176,508960090515308561),(1177,1148557009375469789),(1178,68723839262773),(1179,13154230309),(1180,106115489980583),(1181,1017903684128571477),(1182,138001393885276),(1183,391858252256043033),(1184,1017930077441392789),(1185,69822218338743176177311826),(1186,1017933926738911410),(1187,4685909895568966672416),(1188,33854018585804027250196524),(1189,10133700633),(1190,563017029805252677),(1191,4132561606655657492524),(1192,4132561614353581309996),(1193,508942496181780497),(1194,103366375415972),(1195,69823804956922690162450582),(1196,103366240927878),(1197,1040433780048076967),(1198,477901680581208801499799199793),(1199,103366375415981),(1200,12483657775),(1201,137997098778716),(1202,436899746289025041),(1203,8254881845),(1204,4169432588350818664516),(1205,4058752127206357917734),(1206,68726725247061),(1207,3837251568591855493145),(1208,106115557138606),(1209,68725651431484),(1210,563000536661000252),(1211,124258572673188),(1212,6510256196),(1213,954875284611965093),(1214,851279296895164548),(1215,99517749108884),(1216,1623493642813708484612),(1217,105559626096665),(1218,900799097895395409),(1219,139103389319341),(1220,35737685065760),(1221,69825297104947),(1222,14351814601070975533060),(1223,53332622934041),(1224,60151070112832410555760727),(1225,68725987008597),(1226,122602056810528),(1227,247715573369208839),(1228,572025878663061566),(1229,9224227824150620070042),(1230,1139531664151920812),(1231,140204713033918),(1232,117651435364375),(1233,40134322102277),(1234,1139532216055480524),(1235,139103053717710),(1236,572010484829126688),(1237,99516876472454),(1238,391851654179504150),(1239,124259109470341),(1240,1017930624781140102),(1241,47833453846550),(1242,391851654179504153),(1243,108312969494662),(1244,68725651243059),(1245,68725651243061),(1246,8389042226),(1247,8389058613),(1248,4685981954812607651913),(1249,131954817900625),(1250,9371909852130196578344),(1251,37783101318059662709833774),(1252,8523260544995784310824),(1253,6510272597),(1254,1062973768954380456),(1255,1135039063399170237),(1256,563017031214342189),(1257,138546988810332),(1258,131947905556553),(1259,139644487065687),(1260,99517748904069),(1261,1013431975908450337),(1262,1148557009375518903),(1263,1085497268072366255),(1264,1067415241476603952),(1265,35738154827801),(1266,8389320789),(1267,132507124736176),(1268,3837251556495415623705),(1269,495453140528291910),(1270,4058752127208035762198),(1271,4685981958661636489264),(1272,869299193835159697),(1273,1148524020469334161),(1274,824242854582960260),(1275,8389304402),(1276,572024230469492830),(1277,15503769766),(1278,106115691372716),(1279,117657945956485),(1280,118209782145156),(1281,9408965501208202059959),(1282,106113677393944),(1283,896316943107244164),(1284,1144046262788087982),(1285,38387490413869084560539692),(1286,468430991665971238),(1287,130857387352239),(1288,4058752127206894788649),(1289,1148550409084117152),(1290,38387564232378275183771710),(1291,68727664713788),(1292,69827377872990),(1293,1071983720075149383),(1294,1040455769877504071),(1295,4169432575156343218193),(1296,77077507372001861825790112),(1297,1139543209829392544),(1298,127008760193063),(1299,1040435979809603759),(1300,468430991934283783),(1301,103912372674645),(1302,1085498367181136048),(1303,869298094457749649),(1304,1148524020133937318),(1305,103366240837765),(1306,126457259827241),(1307,139105000104124),(1308,8855473099851636269140),(1309,127008760733831),(1310,1139516820744831124),(1311,572025879736934494),(1312,124807187701924),(1313,124806717800596),(1314,1148555356685082799),(1315,3837283095438514528273),(1316,1085473625350774944),(1317,1040432131183132807),(1318,1085473625216491680),(1319,463918595878494230),(1320,4058752127208035786790),(1321,1085497267669508272),(1322,131403921899695),(1323,1148557005885464757),(1324,100617462079638),(1325,869299194304921649),(1326,1819489987813892140),(1327,1040455772025577607),(1328,572019282331623472),(1329,1076490610653593680),(1330,1148518522441531542),(1331,1139540462862303355),(1332,8855121781692070961176),(1333,1148524020133961878),(1334,1148550412104114353),(1335,8855337954475728314409),(1336,116558434312327),(1337,8855337958878606925848),(1338,139101174472878),(1339,129757875830948),(1340,824258248953725061),(1341,9335043410325660934292),(1342,15973802182),(1343,69827377872958),(1344,1148550411030347948),(1345,1135033556780195901),(1346,1135017062092513341),(1347,131954817966121),(1348,138004548583588),(1349,1139540462862368932),(1350,572024227046481959),(1351,9408924972108412747945),(1352,1139516820879122592),(1353,1139534413736370321),(1354,4462657519994195737160312458649670),(1355,131400163344446),(1356,4169401060404647960601),(1357,3136320334185749331972),(1358,4169432588350818648072),(1359,968389381894357087),(1360,31131979875570177766735876),(1361,140204712902846),(1362,106115355779217),(1363,1787959290313760772),(1364,869291495843684413),(1365,69825498669118),(1366,1837530776884428881),(1367,257510570782376071020819980296),(1368,508942496047636512),(1369,3173083187703512612868),(1370,4575283472122610548780),(1371,59929558425677),(1372,6174761045),(1373,69827377356839),(1374,34088551653395),(1375,132506990272679),(1376,53332421550148),(1377,69825498669088),(1378,572010485097603104),(1379,631422266007399384577456128024),(1380,1148540514956067020),(1381,45633893752854),(1382,139103456428220),(1383,3837386691973973729321),(1384,69822679752751),(1385,247725470047715335),(1386,16106987623),(1387,2292169807571370176393482675994628),(1388,508960089911697440),(1389,328785314934104086),(1390,563003285440167968),(1391,175375997321260),(1392,4648867771589467684908),(1393,4648867771589669011500),(1394,68725651243067),(1395,8389361723),(1396,161079661477892),(1397,69827176046639),(1398,69825296998447),(1399,167679415926828),(1400,33852284393686771224117264),(1401,33853465129440271045066768),(1402,33853243727977340482420752),(1403,2576143337577404545406726624821264),(1404,103366375415956),(1405,1148518521837527190),(1406,9408924967160811806901),(1407,3837386676580274069545),(1408,247725470584791078),(1409,68725651152941),(1410,68725651284027),(1411,468430992672219143),(1412,9408974517205159870566),(1413,22542136057861),(1414,3837386691975785865248),(1415,67706967156864590407270454),(1416,237713202851774116047855476780),(1417,1148550411634475184),(1418,14610258205025279508553),(1419,1139516820879220900),(1420,787368252881775604444546121774),(1421,126457260343401),(1422,69825297104955),(1423,69825297129531),(1424,1148550411634589886),(1425,130857387614409),(1426,1148550411634532553),(1427,103908211408928),(1428,3837283095438648746009),(1429,572024229395554336),(1430,572025876515348512),(1431,40134926139417),(1432,8523251546600273993878),(1433,247720521641435143),(1434,50583239319571),(1435,2029367050631890780169),(1436,105011884277854),(1437,8191322758106854899847),(1438,69826370846779),(1439,76775645059171650532466857),(1440,1148557009375109293),(1441,855784546460942375),(1442,855784546460033047),(1443,508966138500735024),(1444,4132561614353581310013),(1445,68725651497020),(1446,1819489987478298665),(1447,571992890025566240),(1448,1085494518957400239),(1449,869298094457880751),(1450,4648863265240792809516),(1451,1148548762098712766),(1452,1148555358832615596),(1453,68725584339012),(1454,1139540462862303419),(1455,1148550411030372524),(1456,3837386668332527419400),(1457,1148550411634450625),(1458,9261089766205899415639),(1459,139104395690171),(1460,887266306096152584),(1461,1824027674583752780),(1462,1783495277937418316),(1464,121502545199136),(1465,9408965499558397796542),(1466,563003286044188704),(1467,68725987065888),(1468,132504104681649),(1469,9408979020801700700329),(1470,138000857333908),(1471,999917328870326343),(1472,999917328869679127),(1473,9297978721614351212598),(1474,562985690770808864),(1475,3837386668332997222436),(1476,9408965509455546138830),(1477,9408979020254428250318),(1478,126452360945775),(1479,1148557009375371469),(1480,14631403599),(1481,3837359659931050475552),(1482,12027664488512367419431),(1483,33853944681730844303654916),(1484,792726454291169289),(1485,463906499438460975),(1486,463901001544548359),(1487,2089231806845254059076751080964100),(1488,468430992672694351),(1489,1062973770028261549),(1490,9408663734191960457385),(1491,5172564151737207253092909745405990),(1492,563017030878896181),(1493,436900845800595473),(1494,727939573918184966781059522583),(1495,62871669684270893737582734),(1496,53332622876737),(1497,571992890830938144),(1498,100616454529047),(1499,1035950524204638342),(1500,122601385640006),(1501,132504910110884),(1502,1148550411634352305),(1503,13154680941),(1504,132505111470256),(1505,76473081355685993326493749),(1506,139102986404013),(1507,508963389319012425),(1508,572019281996005438),(1509,1148550412037005503),(1510,38085295888482371839295534),(1511,3837386660635610390535),(1512,869295345343234198),(1513,3837386689776091471910),(1514,453117490250211826354417614911),(1515,132506319233197),(1516,131954818482281),(1517,100061396860953),(1518,15839584420),(1519,15839584452),(1520,117110136520837),(1521,127006882062471),(1522,8486358058452854882472),(1523,572019281391935567),(1524,1842020078028251140),(1525,232759931426677612220204130308),(1526,161084493905996),(1527,1148539963052540076),(1528,562985691710447648),(1529,138544975421525),(1530,1035925232349929606),(1531,1139540463198052540),(1532,563000535318634528),(1533,6376087637),(1534,137454457340082),(1535,53332488618009),(1536,6509764630),(1537,53330676228118),(1538,1062976518337495208),(1539,1148550411030347951),(1540,1148544913740783817),(1541,103366241099924),(1542,1148555360108077278),(1543,1148548761964372158),(1544,1148550411231813822),(1545,950367285595668612),(1546,124258304303237),(1547,2140029502325107499012),(1548,127007888842916),(1549,129756667912356),(1550,139102986543292),(1551,139103322087612),(1552,572025878461554743),(1553,4686022496006085025847),(1554,139104396001444),(1555,328780366661992465),(1556,4686035998007800373303),(1557,4362526773),(1558,35738289143833),(1559,572025879736934462),(1560,1085497266528592041),(1561,47830903496711),(1562,968373436022988947),(1563,8892402629995650343087),(1564,127006747828393),(1565,571992890830938160),(1566,140201759989950),(1567,563017031214440493),(1568,571992890495352854),(1569,571992890495377430),(1570,4169459613796873543697),(1571,4169459613797343305769),(1572,139105000103997),(1573,1148550410023805104),(1574,1085497266461343919),(1575,53330676531260),(1576,77077913403062605470744752),(1577,8892344075504718569632),(1578,9408979012007084171447),(1579,752158319288533062),(1580,1148524020133838998),(1581,1148557009039925461),(1582,1040432131183288470),(1583,959366238378950809),(1584,2990417),(1585,1148557009107034335),(1586,100617462030484),(1587,423386197419933718),(1588,1144046262788145329),(1589,139104396042404),(1590,1008928926910283980),(1591,38386715538020300621275180),(1592,10847144912193109417993),(1593,76473450461716898882527400),(1594,127006882062505),(1595,37783433377475084505653318),(1596,83569393803297),(1597,563003285440069692),(1598,110016271317448633482649637),(1599,1148557009173799084),(1600,423386197889835033),(1601,1139548159443722414),(1602,1085497266528706735),(1603,127008023060646),(1604,1017926228882333860),(1605,391858252256043027),(1606,563000534513369133),(1607,131957436235919),(1608,391858251249369095),(1609,69825297096763),(1610,4685981960860726730799),(1611,15838257189),(1612,121504558719036),(1613,1139516820879220905),(1614,4169459609948582707241),(1615,22542136057873),(1616,116010624778388),(1617,139103388999853),(1618,1148557009375518910),(1619,959372835650085017),(1620,9335178530961012203570),(1621,76473781971626089083576337),(1622,4021858626415561875526),(1623,140200484135007),(1624,1130525566690705558),(1625,77077802650529023699435670),(1626,1148524020670898357),(1627,572025879535558743),(1628,999917328870719511),(1629,106115422920873),(1630,1677860872),(1631,122606351818844),(1632,40133852315655),(1633,6235720156976914792583),(1634,77077212210547395784409168),(1635,990909030104375444),(1636,423386197419933721),(1637,104466155495590),(1638,106115624206397),(1639,9408979020801700774077),(1640,127004733988935),(1641,4685909891720273322016),(1642,1148557009173881015),(1643,1139543211977056432),(1644,140202632265851),(1645,139104395944149),(1646,139101979844796),(1647,40134926082070),(1648,391853303446970393),(1649,995412079304810661),(1650,47833453633555),(1651,463918595274121235),(1652,2271751207637107473949635981131780),(1653,33539064520742),(1654,468430989786751023),(1655,4058752127208774099017),(1656,47832447000584),(1657,1148557008368713906),(1658,1139543211641315501),(1659,6644531285),(1660,10846928735012546469897),(1661,423386199231766547),(1662,824251651548455047),(1663,31133160660864922755940356),(1664,4649011904371877331020),(1665,1148538315932745878),(1666,47832447107091),(1667,563017029335531597),(1668,88255421988844984502124548),(1669,1747425245675167748),(1670,959366237439295621),(1671,9664471073),(1672,139652338819167),(1673,1080973868241920017),(1674,309519165997522238921828179974),(1675,9408852905719624155286),(1676,508963937866604583),(1677,307043285955930541509908742220),(1678,84023517582450822507331602),(1679,69826371084375),(1680,572017629976780822),(1681,30830486416546749686530052),(1682,38386900045993434027507756),(1683,4027015221),(1684,2292167330482734923580456246067206),(1685,1022438075987951764),(1686,53332622811168),(1687,1008928926910300366),(1688,30829305680793252013326340),(1689,7896165820435117293640),(1690,7896107245602079424593),(1691,1071983717189468310),(1692,130857387352233),(1693,17531416839961858464342022),(1694,77077839584549018143350918),(1695,4169459613798484222000),(1696,14905261978522136944672),(1697,3837359664329499680836),(1698,68725987065921),(1699,4058752127205888016406),(1700,4058752127205888040982),(1701,140204712665279),(1702,139104395854000),(1703,1139543211977023664),(1704,9335115473968623616188),(1705,96768366002309),(1706,139104060407987),(1707,4686022496006420889679),(1708,382838957232398341),(1709,1040455773166289031),(1710,1783478785128718412),(1711,1035927981732978822),(1712,224859053506566),(1713,47833118335001),(1714,100617461899397),(1715,9408965508355497320620),(1716,27203967239142594794635270),(1717,1071983720074371111),(1718,391847256133115929),(1719,9371909829592087273534),(1720,963883583378350217),(1721,71939609680746622754275463),(1722,8486322021958314688646),(1723,463904850171043881),(1724,53332018855968),(1725,53332018855953),(1726,53332488618001),(1727,37782363340203724858834988),(1728,4058752127208035786803),(1729,463901001410486280),(1730,4685972946511357853718),(1731,3837386685927331012676),(1732,130857387212871),(1733,3210048751038498021398),(1734,423386199232012307),(1735,28715308994614063085436932),(1736,572008833883758630),(1737,391851654649405465),(1738,252558206272996199300352745478),(1739,38387232159450402621153321),(1740,4685936917166730846270),(1741,31131795439656287464644612),(1742,436884902143983641),(1743,38387232159441056772317225),(1744,25994783138088232987705348),(1745,824256599484260375),(1746,68726725238869),(1747,968378385771577497),(1748,463904850170945558),(1749,3837251556495415607321),(1750,1035941177416278183),(1751,34156250045217882449068076),(1752,69827377856572),(1753,4686036006804967137335),(1754,162179173105668),(1755,2576175538225075449395465706487852),(1756,17531453733450004876681220),(1757,810742502202318997),(1758,30238717452307),(1759,68723436593188),(1760,34088820334630),(1761,572024229798355023),(1762,314465485176787228646323568644),(1763,25993897608793307228454916),(1764,69826370871355),(1765,27808467073952805745115140),(1766,3837283095438514528281),(1767,3837206520499544596488),(1768,143617668984422448746939432964),(1769,508942496182009897),(1770,68726725271643),(1771,15053106176229332729888),(1772,68726724976693),(1773,14610393325660497461292),(1774,27203708975711765798461486),(1775,9408735794534576103559),(1776,563012080190865453),(1777,4169459613797343174701),(1778,508967238012370989),(1779,16980279383),(1780,68725987065881),(1781,76471568704654251964833942),(1782,14905478154053231190060),(1783,436895898468458528),(1784,391843405828792327),(1785,30829748429675369062522886),(1786,105007723020320),(1787,4648867771589668995111),(1788,4612235519711716900941),(1789,1819524072808636460),(1790,508960090381033489),(1791,35737685041193),(1792,91813382119446),(1793,8892402629996791070865),(1794,554003234286264358),(1795,4685981958661636603942),(1796,31435871762645741338026025),(1797,14647106637931078631428),(1798,468430992672546863),(1799,50583239729157),(1800,4169432579004164341805),(1801,53332018733109),(1802,10773146266165894774788),(1803,47831507476487),(1804,1085497266327330992),(1805,508963938873499696),(1806,936859236565573641),(1807,106115489062945),(1808,2576123542324983460817662684602409),(1809,572025878461669447),(1810,40136536825881),(1811,255033179546521786635035754500),(1812,68725584339004),(1813,140203907670214),(1814,508960088569397265),(1815,727940178934492589958258294790),(1816,22541666271239),(1817,132506319167657),(1818,10773191302162571132932),(1819,132504305901737),(1820,1148550411030290604),(1821,139104395952292),(1822,68726724984891),(1823,1148557006153785504),(1824,1085491219885859022),(1825,77077913330979720920457388),(1826,727940178971584252433408524311),(1827,4021858607171692167176),(1828,572024230267854903),(1829,132506252427473),(1830,32988905676805),(1831,76473450488728050480898217),(1832,9335137995815587840168),(1833,314454301432251563378183651334),(1834,4685936904520669257750),(1835,4362510372),(1836,1139531664957341856),(1837,1148557009979424961),(1838,563009333223759925),(1839,140204712779966),(1840,1139543210366345404),(1841,139104395755684),(1842,100617462005910),(1843,67623992074276),(1844,7305734904835362857031),(1845,35738289135648),(1846,9335070436322008604836),(1847,30240126869509),(1848,4058752127206894723113),(1849,563000536124137532),(1850,572024230469156911),(1851,68726725247027),(1852,1139543211641438261),(1853,1148557009375445188),(1854,1819489987679658030),(1855,1010197458956893768208167018518),(1856,1148557008100139191),(1857,2231322579063310783879495375011844),(1858,140203907670182),(1859,563000534983155748),(1860,1148555358832697527),(1861,3557138473),(1862,140202632265839),(1863,45944494316609227370790936),(1864,37480722203630075017469996),(1865,103366375415977),(1866,139101174472756),(1867,132503634845865),(1868,47834460512281),(1869,1148557008100057152),(1870,53329065615377),(1871,15503769639),(1872,15502729255),(1873,12684009508),(1874,69520355926840925008314536),(1875,270245117787709446),(1876,127001042673703),(1877,9408979020254427988142),(1878,35736879570961),(1879,1148557007831810236),(1880,1139543212379513001),(1881,5704925261),(1882,9335137995813775974569),(1883,1139543209829433521),(1884,1139537712271237289),(1885,9408979011457261248700),(1886,553978492522766369),(1887,1139532216391082190),(1888,1144046258022760553),(1889,1148557008704118973),(1890,19647295310230786880356356),(1891,1080990365681262694),(1892,76471679380598047533236248),(1893,127005875380399),(1894,1139543209829433416),(1895,869295345343234214),(1896,9335092938926110187689),(1897,140204712763580),(1898,9334921801040758481065),(1899,572019281996046430),(1900,1148557007093506231),(1901,1139543210029981749),(1902,1040433780786299047),(1903,76473450484245341910048944),(1904,9335115471767452614824),(1905,307043285919005528165165137964),(1906,787363113913812902760973451300),(1907,2576014589999930154452790685089798),(1908,2515298598551167526545801852878892),(1909,4169432577355702386756),(1910,14905478154053432549425),(1911,140203236188335),(1912,270245118056177705),(1913,3837251556495415623687),(1914,53330676514864),(1915,131404123218092),(1916,1071983720075501775),(1917,46733808082977),(1918,131945757810729),(1919,7674777890300112208007),(1920,1139543212043968681),(1921,1148557009375469774),(1922,40134322102289),(1923,1130507972356915350),(1924,1139540463332327612),(1925,314470926228392185669124931588),(1926,4169459613796068098093),(1927,76473450461724046513471669),(1928,53332622934081),(1929,29140413915141),(1930,572010483352567863),(1931,463901001544704022),(1932,62871559102898828831039510),(1933,76473819423630417942995094),(1934,126447528517671),(1935,1035920283473354776),(1936,131952670482535),(1937,1144040760464621673),(1938,69820151992636555179573303),(1939,1148557008704340161),(1940,124807321936022),(1941,1085498365570318481),(1943,76472675527316921807798417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc25b7c5ab17ed 0x3bb41a641b5836a 0x3cb66fd8eed8696 0x1dd43b988530369) (w 0x3c6c32a41b58226 0x2b3627e8bf7159a 0xc341a4822d0049 0xa3413481610566)) (q (w 0x1dfc56682d30512 0x214c3bd87771bfe 0x1dcc07283271c2e 0x3c6e2568778959b) (w 0x348a798c06b0efe 0x9bc41784990802 0x3cc46f34d238c1e 0x1dc4566811510a6))) (q (q (w 0x2b3409e87ac959b 0xde42ad41b5836a 0x67c7834acd8b52 0x22261af86551112) (w 0x2222798c8530efd 0x2dbc0ef48899786 0x2224196832914ea 0x3cba444c4fd01ca)) (q (w 0x12b446a4b6f89fa 0x3cd62d589fc9e67 0xb4c5fb8f3316de 0x1ac02f8d230512) (w 0x385c2af8889022a 0x78c2fa48898ee6 0x22243b84d2383da 0x1dc4032873e9113)))) (q (q (q (w 0x4e40ab80658232 0x6d46f38f311112 0x396409c8bda9113 0x1ed470b84fd121e) (w 0x22243c5879d0f62 0x1d5c4298327036a 0x86610c81de836b 0x27f432981f9038d)) (q (w 0x317415b861706aa 0xd2a429ca910336 0x222609e88a91b46 0x243e171828904d2) (w 0xd3c08c822b1731 0x317611d8dfa9733 0x26ba6d1c19b121d 0x1dca6f3c54f02e2))) (q (q (w 0x207c4c84da39b46 0x198c18685b10aee 0x14344a18607102a 0x264659f8d389287) (w 0x2cfe0da8da30eed 0xb5c1738ded0699 0x4f415c8889061a 0x1b22444c8a901ca)) (q (w 0xd3a6d1c2d705ce 0x132262ec34b18ba 0x132628884650c52 0x37b616d82ed0d91) (w 0x44c0728bc310a5 0x2cfc3b98a910272 0x74473e41b5836a 0x1dd2429cf2d18ba))))) (q (q (q (q (w 0xac20dac757036a 0x16c418685790c36 0x126c42c88150702 0x286c24a4b3f892e) (w 0x286e33488150b62 0x34842d88d891b25 0x2f0e0778e0101de 0x37c40f482bb1be5)) (q (w 0xa9c67888170416 0x3bc13582111ada 0x362675488589a43 0x34826f8c92518ce) (w 0x3bc1358211166e 0x6d42af8cf10ee6 0xa340f1834e836b 0x3bc6f84b3785c2))) (q (q (w 0x6d43ab4df18a1a 0x380668c8214836b 0x3aa628688151e49 0xf624c3c9871dc1) (w 0x161c2f74f25881e 0x15cc20b83d89e5b 0x12344ad83790aea 0x153c30a86330c62)) (q (w 0xe042d8885a86f3 0xd2a42dcc751a72 0xc547544f318296 0x3cde51d800e9e67) (w 0x317411f82e710cd 0x3ce652f800e90cf 0x125a4f0c21313c1 0x3cf62888f3b88ca)))) (q (q (q (w 0x17d42f985951bb5 0x130e37d84c30856 0x2c526c6c4671b19 0x2c56696853d1586) (w 0x23a26edc60f050d 0x2054334817b19a2 0x334618a850d1182 0x3cfe18d817d11e1)) (q (w 0x6d47a0c4af0efd 0x3d164c882b09e87 0x199c4c586211951 0x39fc10586ca9953) (w 0x3c468286951b1a 0x7a41358e5308ce 0x2b4a73fc211102e 0x9ac73f8ad381e6))) (q (q (w 0x124434382749cff 0x324c15286950306 0x39fc18c8ceb167a 0x9d6135821102c2) (w 0x397a248cf330f71 0xbb457146959a96 0x39fe20885fe9cbf 0x3d1e14e89231801)) (q (w 0x20fa78bc26b1e2d 0x312440b4f4989f2 0x333c7a44c498c5e 0x14bc24783250d52) (w 0x31442944f498cb6 0x210433a84f90c9e 0x31247a44c518ba2 0x193c0f98e7e9e93)))))) (q (q (q (q (q (w 0x173c641889511a6 0x39fe31783d90d52 0x196c31e84f91085 0x169473f88629e97) (w 0x3d2c3548895066a 0x2e3c2f2852f091e 0xcd66248f490f5a 0x3012624c08d1161)) (q (w 0x182c24a4c058b3a 0x3d260768ea69cff 0x3d2e3aa84470bfd 0x31427a6cf490225) (w 0xbdc53a832b16f2 0x3146297848f05fe 0x3d3e39f84330ef1 0x29d4101813f1e99))) (q (q (w 0x314451b4f5185a6 0x59c1494c518c5e 0x3d5606b8a3c9ea7 0x333e17f832b199d) (w 0x3d5e2d281f30bfd 0x183c4744f598822 0x3d763098a369eb7 0x20a405c86311169)) (q (w 0x3a9e70b8ea68173 0x110c62984190bfd 0x156c6dd848c9ebf 0x17fc2e98a749b77) (w 0x3d8617b8b790886 0xbdc53a8b790e09 0x31fc7ac88d28e0b 0x14746064f598b9e)))) (q (q (q (w 0x1ac257876e9ec7 0xe1c73c8365077a 0x1eac3cd87ff0fb6 0x12b47288b1b1082) (w 0x35c14a4f6589fa 0x1dbc71287da9ecf 0x179431e8843108a 0x12bc43982fd1082)) (q (w 0x77a7b4c4fd095a 0x18cc34b8e97189a 0x29d27b5c59d0c26 0x303a626c261189a) (w 0x4ec6134f6d8662 0x20a47b580b8984f 0x32bc4f64f6f89fa 0xb4c40b87749ee3))) (q (q (w 0x3a0427e883f1ee7 0x1cd40c289b49eeb 0x1e2405b8f270f4a 0xcf432d8f750eae) (w 0x12bc48684ad0a3a 0x3dd627e884918b6 0x26d60c283871369 0x29d43d582031d4d)) (q (w 0x13f432a888105a6 0x29d42ed8f6c9d4f 0x230a7b6c4fd107e 0x46408a813901ca) (w 0x6841d185789187 0x3d2408a41a18bb2 0xbf453a87ab0406 0x387c08b43a385a6))))) (q (q (q (q (w 0x230a70fc0ef1ada 0x1eac70f87bd13fa 0xe8c5fb85ab0c2e 0x3a9c25687db00d6) (w 0xe8e3cd876f09fa 0x1cd433a85b113d9 0x205c793832b0f4a 0x1cd6424872b01de)) (q (w 0x19d414485b11b01 0x1ebc793832b0f6e 0x196c19e8735016e 0x1cd674088490e56) (w 0x3c9c3c9c4490f25 0x147425687570e6a 0x20fc16984af121a 0xa4a39ac4fd18b6))) (q (q (w 0xbf4440816f0c2e 0x27b41868e8c8f37 0x29d2461c0ef1b26 0x12bc3b44d818326) (w 0x267667a899c9c3f 0xe1c2c68a0d1c41 0x3c3c0164a0d830a 0x230c282849a805b)) (q (w 0x94453a48c381de 0x388648c889499eb 0x32ba746c3190d91 0xa8440a4ea7861a) (w 0x3c3e5e98819100e 0x1da27a4c1511445 0x368c6a04f77827e 0x3de6275853e9a83)))) (q (q (q (w 0x8b41a64f7b8852 0x35066a083131efb 0x1a2a735c3111cd5 0x30cc1e98af500b6) (w 0x34b456181191136 0x1dda345c50d0a7a 0x4fc3ab489b98a2 0x100c39483929867)) (q (w 0xa8c4748565041e 0x3cc40a86691316 0x1ca628688ad062a 0x2bd443a82e70471) (w 0x14f46968ac319a6 0x3df211cc50d163e 0xbf47704f7d862e 0x3dfe2ce887305fe))) (q (q (w 0x3b9a7c0c89b0f0d 0x9ac5698d8d0632 0x111c687853c9dcf 0x20627c1c705083e) (w 0x1f1c3df8bd3168a 0x22d47738f830f5a 0xa1473c8c0506ea 0xb4c318859d1aaa)) (q (w 0x1884333830d10e6 0x2d167c0850d1052 0x12342ff84471169 0x1d7c3a380d704a6) (w 0x17e2129c13f0286 0x2674129853d083e 0x16c45a28f7f0f3e 0x185431086310cc6))))))) (q (q (q (q (q (q (w 0x3e04286859d1052 0x2b4c58e8e5284a7 0x9ac6c68ee7050e 0x2c7638289a695a7) (w 0x198c2d88eb70bfd 0x167458e8a370c42 0x2d163bb850d163b 0x14e420f8b1d0eed)) (q (w 0x3e04286825309aa 0x14e420f8b4484a7 0x20747bf84d50a1a 0x94e3b88f8104a6) (w 0x1e2c072817b1e0d 0x219440c8bd3061a 0x27143ca878f0cce 0x2c6c310848f108a))) (q (q (w 0x201c0d78dda903b 0xe1c1de8d1117a6 0x271624787ff0fb6 0xd3c20f822b0bfd) (w 0x111c39f4b1d8a7a 0x111c7ab8302888f 0x198c2d88b1d029a 0x2c6c40e89c50a1a)) (q (w 0x39e41b28375116a 0x179431e8285180a 0x18842ce8841067a 0xb4c41486310c66) (w 0xa44246430390e6 0x8f47a544479516 0x22d42e9834f0456 0x1eac4ce8145088e)))) (q (q (q (w 0x16742f2863d108a 0x20a431886151082 0x2c7240ec87305a6 0x143433185b1028a) (w 0x18841698303103a 0xc0e2ce882910e6 0x17fc1ec85cf0f0d 0xd3c29f822b083e)) (q (w 0x13e42ce814505a6 0x207618184d50a02 0x167440e88630f0d 0x20742868f10903b) (w 0x1dfc129830309aa 0xc0e63881b884a7 0x28655280a1175d 0x29d419585db0ce9))) (q (q (w 0x28453a481d85fe 0x3cba050c2ff05ee 0x4fc3b5484582a2 0x26760da8f770b66) (w 0x1bda4e2c1430e79 0xd3c62e85eb1a3e 0x219c56186f6963b 0x94c3c148679a5a)) (q (w 0x1eb4195899e968b 0x17c42d88c7f102e 0x20cc2c7872b05a6 0x12c43d74baf8b12) (w 0xb4c693887498bb 0x34b45d7822f046e 0x14ec26d853d084a 0x295c3d64baf8ee6))))) (q (q (q (q (w 0x1efc258884b1042 0x24ac31e8baf05fa 0x3d44258876e975f 0x1f343ed82fd0f56) (w 0x3dca5d7c92b175e 0x1dcc282862f16b2 0x31c617e877696b3 0x123c688872b16b2)) (q (w 0x1cae3b88b45175e 0x2d663bb881d07b1 0x14ec688853b0a0a 0x135427c8501091e) (w 0xb4c40b472b8e56 0x1c6c01d8494975f 0x3a2c104860f105e 0x14dc2f785f50512))) (q (q (w 0x355662e875c8a6f 0x14dc29c843106a2 0x20cc2c78139027e 0xc94662453785a6) (w 0x163c29b85050a6a 0x16245d787771066 0x14dc74a87768a6f 0x28439f45378f0e)) (q (w 0x140420f881d1a5e 0x2d642828539134e 0x135409c848f0286 0x1e1c3bb850109f2) (w 0x1dc45a2872b0a6e 0x2842478eba8143 0x1d5a050c7870eee 0x1cae3bc85378962)))) (q (q (q (w 0x2f244fc82c10639 0x24ac7a6872a8583 0x29d416982030a1a 0x5441b0431d8f06) (w 0x1dc418e87728e57 0x93c395431d85fa 0xbfc687877513fa 0x259c331481d94ea)) (q (w 0xb4c286881d133a 0xb4c2868ad305fa 0xc7417e87710ee6 0xc763bb82530142) (w 0x20764fc8607100d 0x21143a884b11a25 0x19543108667061a 0x267629d853d09aa))) (q (q (w 0x2d663b58b2f0fad 0x334c5ac83ad0d15 0x26743b5850d0a7a 0x28418e87710a1a) (w 0x9d4569499d84a6 0x21143a442758a1a 0x2a940ac48458962 0xc3442288fb06b6)) (q (w 0x195431086330cce 0x24ac29d893109aa 0xc74050850d133a 0x4e45178d0e908b) (w 0x9d63b882750eea 0x9d409c8f550ee5 0x3c0d083d884eb 0x23ee0c28e068343)))))) (q (q (q (q (q (w 0x94c3c182751865 0x1ddc422831d0142 0x28455887708143 0x2840a28b4505a6) (w 0x17c4657853a84eb 0x218c32a858f09aa 0x84c5aa431d8c5e 0xc3418e8786908b)) (q (w 0x1dc40a2823f069a 0xc765a282750142 0x19542a78c09134d 0x3c845ec862f1d8e) (w 0x9d4129831d1d82 0x14f4212886684a7 0x94c3b881450a1a 0x2863bf80a1168a))) (q (q (w 0xd3c1a5823b14b9 0xc5c5768d9c84a7 0x278432b42398472 0xd3c6ce82d31b46) (w 0x10b44374275828a 0xd3c13a82d30dee 0x3941594275828a 0x10b47bc431d84d2)) (q (w 0x24c602f8be890cf 0x267621684eb0a71 0xd3a4a3c50d128d 0x9d24f0c2e7046a) (w 0xb02569c4d509b6 0xb067038bc90416 0x170e33182130b85 0x14f25a2c607102a)))) (q (q (q (w 0x35c3b949d593aa 0x24de1b2893696b3 0x1a452385f5037e 0x1cb45a24a478482) (w 0x391424d472d8dee 0x32be40383870c16 0x331628384db0a75 0x3c62669c92b0ef1)) (q (w 0x1de26edc3810926 0x14bc0504ebb8b1a 0x11945e68cee9d83 0x2f4c40381890c16) (w 0xcf419a87fe979b 0x18042e684b697a7 0x1e92773c2611d8f 0x13545e68ee717a6))) (q (q (w 0x14ec696841f0842 0x2f362f28ec10a7a 0x98409c8baf06c5 0x329c5e687731d82) (w 0x13547634bcd9d82 0x2f4e29e853b083e 0xc345e9813906c1 0x2f3478787811d52)) (q (w 0x1e1a5e6cec104c2 0x56c1084ec798a2 0x1de404681cf1dcf 0x329c1308bcd0ee6) (w 0x4d440b4bcd9d82 0x24ac21885391e1f 0x14ec26d8aac9e23 0x2a443ba4f198a7a))))) (q (q (q (q (w 0xec07a4f218272 0x9bc417869f092a 0x136c14486d70c1e 0x1cb207ac99d026a) (w 0x370c37d46d788ca 0x32bc30384650d72 0x54c6d1472d900e 0x1dda4cec6f704a6)) (q (w 0xc6c6f64f2f828a 0x210c3cf88171952 0x167446b86f71862 0x107c4958d2d0c7a) (w 0x136c26a853d0842 0x24ac3c188438a76 0x30ac3b94ca99d82 0x32a67608ca911ae))) (q (q (w 0x3c3c29c841f0c05 0x2f343a3879f04c6 0x514760859d11ae 0x1e0a5e6cca90286) (w 0x3b0465387731e22 0x32a40a28777179a 0x302e6058772979b 0x107c26a8c310e39)) (q (w 0x235c2ce853d0a76 0x51479087768e3b 0x1c765e68ec10e3a 0x14434b8ddf1005) (w 0x1fec2a7885b18ea 0x1ee41e986bf195e 0x34b4495842109b6 0x6ac247853d0a76)))) (q (q (q (w 0xe0c07a4051875a 0x4d4144860f092a 0x1dca07ac4310a72 0x216e76084db994e) (w 0x1eb43cf80d718c9 0x5143c180f510b6 0x434760871d00a2 0x30c442a4051979a)) (q (w 0x12c43eb40f58b3a 0x12c402887788e3b 0x210439487da80a3 0x12c43bc485b8bca) (w 0xc9c42d80f4979b 0x1e7a07acec10962 0x14fa42dc8d709b6 0x107c20980b909aa))) (q (q (w 0x16741308c310bf6 0x3c60788e0a994f 0x35e3b980d710d1 0x1bdc434cda304a5) (w 0x1e0c06b82031ef6 0x1354169865e81af 0x16743178841146e 0x329c3bb8d110cbf)) (q (w 0x32a60288ec1091e 0xefc1dc801506e1 0xe1c2e382a6995f 0x1c9c68d8caf0926) (w 0x14346ae86d50dce 0x171e21885070a16 0xe1c1538e9f0f01 0xf8c1dc83810926)))))))) (q (q (q (q (q (q (q (w 0x1e0c2e384310a7e 0x9ac65483270c7a 0x197c3d545c780a2 0x1dda42dc8d710b6) (w 0x171c26d885b01ae 0x141c285850d1d82 0x3a6c3ba40d780a2 0x32bc3738d5c8b8f)) (q (w 0x39a242dc3b907c6 0x10c429f885b0702 0x1dd42e3865f0f06 0x1442828ec1064e) (w 0x35e02889d701ae 0x216e0a28e3f0eed 0x3b02645c4671915 0x35e06b813910b6))) (q (q (w 0x1b43478c8b0cf9 0x28a41dc83bf002a 0x184c2bc406d870e 0x14406b89d690b7) (w 0x219c4ce4051979a 0x275e171834a81af 0x322e02888210ead 0x322a461c3871185)) (q (w 0x1d5a645c0511866 0x3bc6014ca980a2 0x382e06d8cc69bbf 0x238271fc3750795) (w 0x2e9613b8301174a 0x66c7a24e699d26 0xcd619a87829d37 0x1ddc19288931d55)))) (q (q (q (w 0x2f6c089865b01ca 0x322c76083350bca 0xcd602881b51952 0x27fc13f8e0b0f41) (w 0x224c52a846d1256 0x3aac35487a71a5e 0xcbc76c86a5133e 0xcd43ce879f016e)) (q (w 0x3b04297848f0cb6 0x2de02881b51916 0x1e0c7608ca70eed 0x1b6c68f86d4866b) (w 0x10943c382c10b66 0x322c29e8d2d066a 0x6d43c080b70583 0x20ec40340b780a2))) (q (q (w 0x2bd402d8cfe866b 0x1a961c68cc50232 0x1a2a354c08b1c7d 0x2bd63de868b928e) (w 0x34b408980e90d49 0xcd665483350a7a 0x3cc414486e110e1 0xb8c78c85eb0466)) (q (w 0x125419a853d1312 0x2dc3b98ca91076 0x2de02881b50f02 0x2fa400987131c89) (w 0x1ae408981190926 0x141c2858d5d07a6 0x171a352c867066b 0x123c68885051916))))) (q (q (q (q (w 0x13ac19a45c7816e 0x2dc6458ec10356 0x4c67443359952 0x81c13780ed0152) (w 0xa240898119166e 0x26241718f31051a 0x3b040d583350a7e 0x2dc3528ca90b8e)) (q (w 0x3b040d58c8b1952 0x1440da87810ee6 0x1eb45bd87b88153 0x2a432f80b79cd2) (w 0xcd63c18ec11916 0x2122275ce690f59 0x15b22e3c0a916e2 0x8cc71f818d0702))) (q (q (w 0x3c6456986bf0bd6 0x109420f853b0356 0x32ac3a2808b0a7a 0xcd4317892b0f5e) (w 0x171c275811301da 0x32a476080a91916 0x29643158a64866b 0x2a408980e5066a)) (q (w 0x102a19acca91d82 0xb02275c2fd1daa 0x1cb411c42c1866a 0xb046968c8b0f7a) (w 0x32a476081ab066a 0x171e1868dea8473 0x3a4c2f5c2d31e62 0xcfc31082748c57)))) (q (q (q (w 0x2c744fc8bc91a3e 0x1ef411c89470b66 0x44c26a80e50c56 0xb0429e853b1a5a) (w 0x32a46458ec1066a 0x322c3ba42398152 0x59c4a5873284eb 0xb0613b8ba512aa)) (q (w 0x32a476080a904ea 0x8e624782391a22 0x2fc19ac4eb0ff5 0x1f1a275c0e50eee) (w 0x2cfc3e64335866a 0x13ac19a819b1da2 0x3b0411c8c8b016e 0x225415840b78152))) (q (q (w 0x25543e389c902ce 0x9dc0d58ba50266 0x8e464d87c68267 0x4cc74d8ec10152) (w 0x14424780b70bca 0x9dc76082391916 0x2d9432a40518152 0x39405f85eb0ffe)) (q (w 0x14ec26a82c10226 0x9d411c8ca900a2 0x3442028cec10152 0x123c13a80510582) (w 0x4fc0548ca91d82 0x2afc45840519952 0x1de42ce8a75011a 0x1442c08ec11d9a)))))) (q (q (q (q (q (w 0x86c22589a48153 0x16741ba8c31189a 0x18f405487611d92 0x3b0402885810af6) (w 0x15ec38e876a8153 0x21543af40b78b02 0x160419380b70152 0x6d43b440a980a2)) (q (w 0x336c7b58ebe8267 0x1e0475a8a3710e6 0x86e05487831d82 0x86c02885871799) (w 0x1f6a10dc0a90266 0x70476042398b0e 0x161c25887be8383 0x14344218ec084eb))) (q (q (w 0x1f240e087cd10aa 0x86c3e387ad04ea 0x14419380a90266 0x3144410880a8153) (w 0x2a408681b500a2 0x15ec34587868383 0x70405480510b02 0x1edc69087a48383)) (q (w 0x3b040d581c10437 0x1ddc054810d036a 0x1e0c0e0c65f0153 0x1e4a13ac0510af6) (w 0x1eba160c0510962 0x1de219ac7b90b0e 0x1e0c02884eb8b0e 0x161c3d045eb8962)))) (q (q (q (w 0x17aa315c7a70962 0x9d613a81330382 0x135425880f50f5d 0x3d629e853b083e) (w 0x3d42868c2b0f79 0x3d602885810152 0x3d43ce87290f55 0x1442c0857b0152)) (q (w 0x1d74394876e81eb 0x17ac07a80b68bd7 0x2a4028857b0b02 0xecc44140b784ea) (w 0x143439483150a7a 0xa1a07ac7b70ffe 0x12522f5c26b05c6 0x14f469683b30dae))) (q (q (w 0x1ef43d7850d128e 0x12c45ee815b0bd6 0x2a4028859d01ea 0x179405b813304ea) (w 0x1eac79987a481eb 0x9d405480f50f3a 0x124440140f5816e 0x124625887da8767)) (q (w 0x161c62e826b19a2 0x9d405480510766 0x2dc09980f50582 0x2dc09980f50c56) (w 0x208457a40b780a2 0x1442c085e5016e 0x377c3dc40f58382 0x6d410d857b01ea))))) (q (q (q (q (w 0x6ac05480b7021a 0x2902054c0511d82 0x5bc780875f05fa 0xdd473140b791ae) (w 0x235c0b7876101eb 0x4ce02885811d82 0xdd43df82fd1d99 0x1604760816f1cc6)) (q (w 0x104446941c180a2 0x28dc4d3870b0b9e 0x86e760862f1082 0x398c1ba88ad0fb5) (w 0x160476080ef02de 0x86c09981c100a2 0x5bc07a41338152 0x3b042c081330f5e))) (q (q (w 0x3b0207ac0a900a2 0x1f32099c0a9016e 0x7063c08df11d8e 0x1edc130850d17a5) (w 0x4cc0e087ad0f7a 0x4ce07a8ec11136 0x3b0475888d70ed1 0x1ffa0e0c0f50152)) (q (w 0x3ac4077821b115a 0x3ac43db421b9d82 0x3d409981c10436 0x231a07ac0a91d82) (w 0x4ce0b782fd1482 0x157c2bd87930f92 0x1f1c09987928383 0x3ae43e441338382)))) (q (q (q (w 0x161c75c87be8383 0x4cc0b78c190382 0x1da42bd876a8267 0x1e0456a80508383) (w 0x38c1b6885c8437 0x1d8213ac76b01c7 0x38e13a858701c6 0xbe413c88250c3d)) (q (w 0x200c160c62f107a 0x161c16087da86db 0x328c0718df106da 0x30e42a78de71832) (w 0x144760816f0436 0x161c1ba87ae86db 0xdb440587b91872 0x14476080a901ea))) (q (q (w 0x1442c087788153 0x30c42298d0e81eb 0x1e0407a84b10ebe 0x2a409f8ec10b3a) (w 0x98475a836281eb 0xdb4108879e86db 0x4e42ce8bdd02b6 0x3d476080a9016e)) (q (w 0x2dc79087ac816f 0x6d205bc0a91d82 0x3d405b810d1d62 0x51405440b79d82) (w 0x4fc0e040b7816e 0x2a402887930962 0x8e440140f5816e 0xdb627587828473))))))) (q (q (q (q (q (q (w 0x4cc0da83b38962 0x2dc0288ec101ea 0x1e4c25881c081eb 0x14405b83b28267) (w 0x379c60c80e28767 0x4cc1d981b502de 0x2a405b80f50296 0x115a054c0511d82)) (q (w 0x17ec20980b90a02 0x16741308c311e92 0x1f1c2c087be816f 0x14bc25880b70173) (w 0x2de05480511d82 0x27f41588d811cc1 0x38dc2aa861b0eee 0x2dc2ce84bb06ea))) (q (q (w 0x2a4760852f091e 0x3ac415f81b4816f 0x123c05b80f59bce 0x269a05bc0a91d82) (w 0x167442088631eb2 0x1ffc2c087da8267 0x1e942c087a0857f 0x78c2d88ee48767)) (q (w 0x2bb46fd86e10bfa 0xf4c37b841f0456 0x14f4696834f0696 0x5141718cc5128e) (w 0x16043b044118a1a 0x104415f44eb8ed2 0x2a402883b30266 0x1eaa028c59d016e)))) (q (q (q (w 0x10443b943b39cae 0x195a1d9c15b0766 0xeca208c6131d46 0x1441ba8e630266) (w 0x1462ce80b70152 0x238474b8193038d 0x1440b78e9305f2 0x123c07a80a91d82)) (q (w 0x1f1a028c0a91d82 0x260205bc7c90af6 0x2cdc146826f01da 0x3d617182890226) (w 0x3d4099ce4d0231 0x14410d40f585c6 0xece44a89908437 0x3064258816f0369))) (q (q (w 0x6d41d988848bd7 0x17ac1d3804d017e 0x31d42a784170d2e 0x2a4028821b1a72) (w 0x282028c48f1d82 0x28343ac40a9895e 0x3d943ad87611c3e 0x2a605084ad0152)) (q (w 0x1e0210dcf7f0f19 0x86c3bc83b3936a 0x28427e84ad0152 0x3d8445a8dba8153) (w 0x2a43d682ff0bd7 0x1854318861317ee 0x28427e859d0ca2 0x1efc4da875e8153))))) (q (q (q (q (w 0x12bc3c687ad0f8e 0x12b45fb80a905fa 0x1522054c0a10b3a 0x8ac2828f5f1c82) (w 0xd2c09c8c3b10ca 0x18845fb82d3062a 0x13f42ce86510c62 0x1a2e1b2896e8c57)) (q (w 0x2847b2862b0ee9 0x4e47af462b8152 0xc5461d834b0456 0x1afe1c3896e8d4b) (w 0x1e2c3db87af0eba 0x111c1b288b50d4a 0x2a43158f69095e 0x185431884ad1636))) (q (q (w 0x13f45fb865105a6 0x1dfa050c59d0142 0x18c42f540a980a2 0x20a417f86130c2a) (w 0x1d7c2f5c59d10e6 0x13f410d462b89fa 0x17ae27e85ea8d4b 0xe1c0358b691cf1)) (q (w 0x1a942f587bf0f3e 0x2a427e84af0c56 0xe1c345462b9636 0x18543df875f088e) (w 0x21cc414821b05fa 0x13f431584af0b3a 0x1f1a10dcb1b0152 0x17ae054821b0bd6)))) (q (q (q (w 0x9442f582fd16a5 0x28410d87c7096e 0x1de2050c0a909fa 0x36ea10dc3650d7e) (w 0x86c3c045eb9746 0x18543b887570bd6 0x167443988290c26 0x2c6c05484fd095e)) (q (w 0x86c71287d48bd7 0x185422387710eae 0x12bc2ce88731052 0x13f458d80a10bd6) (w 0x28605484ad0152 0x107c4c3858f1e59 0x3dd210dc5490a96 0x281410d44479eda))) (q (q (w 0x20742d9850519de 0x144257876b0746 0x1d8210dc44709fa 0x86e5ec821b095e) (w 0x61c1e98d610cb9 0x1034677856d0a96 0x339c594836507ba 0x16cc68f83870d7e)) (q (w 0x4341d187830ef2 0x1ddc5ec84470436 0x1dc405480a10f02 0xc340ab835e8437) (w 0x2984332822b14d2 0x39621d1c84b0b66 0x111e17e8b2f0272 0x29bc186815716dd)))))) (q (q (q (q (q (w 0x1f6c2d98a610cca 0x1e0c3b883a3088e 0x163c31088490c7a 0x220425782fd17ee) (w 0x284054821b09fa 0x3944fe880c8747 0x16ac67081150f6e 0x1e543ea876900d6)) (q (w 0xbf45fb84af0746 0x86e3bb821b0152 0x1baa1d1c4af0ead 0x2c2c08b837117d2) (w 0x1afc59483dd027a 0xe1c1d1877100d6 0x2845ec8779064e 0x2863c0821b0152))) (q (q (w 0x383210dc3651515 0x12b405444478c1a 0x1dba050c0a10bd7 0x2b2c527462b8d42) (w 0xc5472a8d928cbb 0x4f44eb468b81de 0x119e2338cfa8d43 0x27b207ac13d01e9)) (q (w 0x1cd21c7c0ed071e 0xa842b646a59eda 0xe8c05446d793da 0x1b542ca8a608dc3) (w 0x63469d86b70476 0x3dbc35287768b2b 0x27b2352c0a90f0e 0x3bc6b688190cc2)))) (q (q (q (w 0x1841df46eb870e 0x1adc36a867d0856 0x1814332820b031a 0xe3c68f8cef0ada) (w 0x1bac3c185b3081a 0x6ac1c38ce70d4a 0x2a478d80a91ede 0x27b4330849a831b)) (q (w 0x1dca352c0ef1b26 0x13f43bb86eb8f36 0x284370818d0152 0x1c2e2568792831b) (w 0x2840548f6f031a 0x316c631830a831b 0x236a185c4fd1006 0x1aec67c471384da))) (q (q (w 0x145c215870f077e 0x182c232856b1a02 0x1aee1c38819149e 0xda61b480610779) (w 0x7441198ee91929 0x3d60d580f48e1f 0x28238ec3170b29 0x3d6370818d01ea)) (q (w 0x340438683690cf9 0x126c23284070a2e 0x3bc514893f13da 0x1aea1b4cce7070e) (w 0xe1c4f685b70b6a 0xb4c2e3834a8d77 0x39409e89231d26 0xda418587730d76))))) (q (q (q (q (w 0x2a47b781ab00a2 0x171e0b787728617 0xc2e054830b1e35 0x1c3c7038b1f0b29) (w 0x16cc68f838d0926 0x144c188871c8b2b 0x159c3028ed71046 0x347c45485950ada)) (q (w 0x1a2c3c185b3071e 0x6ac31e80f50616 0x63405080a91ede 0x2a47b7870b0dc2) (w 0xa92050c7810142 0x2f0a07ac8c1175a 0x3bf41a7418d862a 0x1a1a185c2d3027a))) (q (q (w 0x68c444438f9346 0x3a43c5838f04ee 0xc409e88a91042 0x165643e878f0f2e) (w 0xe3a07ac31501e9 0x1a2e4548da301d2 0x2fc3d7838f0d91 0x3b407482e70466)) (q (w 0x39ac1a5834d01ca 0xa62074c13d1152 0x3d0a35dc6570aa6 0x29ea028c0a100a2) (w 0x2a402884fd18e2 0x16ac0d081de8e17 0x196431986310b52 0x1ddc2a782fd1102)))) (q (q (q (w 0x13f438580d101b2 0x68605080a900a2 0x1c2e2a7859d13bd 0x1c2c3b8830b0dc1) (w 0x68402888e10142 0x1ac77e81be8617 0x2f640ad87710eae 0x13f418588730536)) (q (w 0x2a40d08051095e 0x1c2e6b187568617 0x1c3605481a1095e 0x3c0cf8a551ae5) (w 0x23843b88e250eba 0x344050854f051e 0x1652147c05101b2 0xa3c43986e11c4a))) (q (q (w 0x12bc27e830b0e1a 0x28405481a100a2 0x8740e441a18ef2 0x256c0ef8a3b103e) (w 0xa3e13d8279001e 0x14427e879b0eed 0x2e62185c0a90342 0x256c385875d027a)) (q (w 0x153c34b82d305f2 0x31941bc86bb02de 0x2a418584af09fa 0x1440b78c39051e) (w 0x153c0d08de70d2e 0x193430f43798142 0x1a5c0b7828f0aae 0x1d40e4428f8a9e))))))))) (q (q (q (q (q (q (q (q (w 0xd240a0822b0e7a 0x3bac69241418696 0x63c4c582a90926 0xb5c36086b701ea) (w 0xc5464a814105ce 0xc9c07182750c56 0xc40b782850356 0x30e41b2855f1ac6)) (q (w 0x1a2c5cc40e3833a 0x1ef409e80e9062e 0x3a4c071875d0f72 0x3c018819d051e) (w 0xb041bc80d1090e 0x30e434b8de71ede 0x153c0b785570b1e 0x2a40d08051095e))) (q (q (w 0x17ac3bc830b0142 0x286577824680a3 0x177a054c1b10781 0x127c110856f082e) (w 0x19cc33a86151e0e 0x2d4448b857081c7 0x19c430986350c6e 0x3a619785c9177a)) (q (w 0x45207ac5830acd 0x172c53e414181ca 0x686465847c831f 0x1dda0d8c4d505a6) (w 0x4c0dc427585c6 0xb060be8dd0851f 0x163c5d4430b8546 0x13f645b878686f3)))) (q (q (q (w 0x39fa2cac3e50b31 0x6922f5cba107fa 0x18ae2b98571009e 0x1df2345c6310ca9) (w 0x1443e146b7864e 0x2e041df46bb8f82 0x9ac6e346e1822e 0x464144803300c2)) (q (w 0x1443bd470b8226 0x1dac2d98f2c8e1b 0x1c3e3b0876f0ed2 0x1c763bb81470e7d) (w 0x4aa394c04f0571 0x77a095c631058a 0x1952162c9fd1662 0x127c1d482c505fe))) (q (q (w 0x3406281290192 0x134c27b83d70256 0x146c25384710c62 0x326193870c818b) (w 0x1df2094c51d1d11 0xd6a062c0c9018a 0x24e4158412b90da 0x27f41ad8eb704ce)) (q (w 0x2c5c13b82fd02e6 0x147c62942679526 0x146e250877c858b 0x2f4228ec70d0ef6) (w 0x9dc29580dd020a 0x32c194812e81bb 0x9fc23981050566 0x2a442a28bc48197))))) (q (q (q (q (w 0x2a441598bd106a6 0xd4c4498a74825f 0xca42a286548653 0x2a4409783298c2e) (w 0x9f4155812a825f 0xd6c168886c8257 0x31409686531e6a 0x6c100412b8256)) (q (w 0x2f14325800f02d2 0x21b41ad89fd055e 0x32c083812b0c66 0x1d0a095c12f018a) (w 0xa243d042ab8512 0x129c08882ab00ce 0x29d40c982b104d2 0x39409582d306a6))) (q (q (w 0x4e406e800b025e 0x147423c8a911526 0x21b41ab88608257 0x16ac100412f86aa) (w 0x199200dc1690036 0x7040b4c5b31c0a 0x6c0bd819b0ed2 0x1dac1ad830d13fa)) (q (w 0x41c19488788037 0x6c3b741c19522 0x393c2a286588037 0x4bc62a801b1522) (w 0x7040078a91025a 0x11e406e800b0196 0x6e062812b0a3a 0x6c53a81931aa5)))) (q (q (q (w 0x3c548812d025e 0x37400580cb0382 0x6e062851d08f2 0x6c065c6b70a39) (w 0x5fc57581bc8037 0x44c09d873e81bb 0x3b742bc412b8e1e 0x394095412d8a9e)) (q (w 0x56c0178c13093e 0x163c452828d06ca 0xbfc04c812d1dc2 0x24c72c82d305ee) (w 0x107c2228413081e 0x2c62a82c50a92 0x147400d826708f2 0x2e065851f07aa))) (q (q (w 0x1dac5348a7313dd 0x1c1443940938ede 0x1d643b480930b3a 0x23543c740939636) (w 0x4ae08c80998e82 0x55c09c85470126 0x1dac5398a468127 0x1d64096c7610e7a)) (q (w 0x24c7288bd90256 0x3154005813902ae 0x2e00d82670196 0xa34452815b0435) (w 0xf642d4865905a6 0x1dcc28e80c50016 0x1dca005c01b04ce 0x2aca049c01b04ce)))))) (q (q (q (q (q (w 0xa7408a81bd0072 0x1ac3bc412f8456 0xb4c1af812f0383 0x11f430784630512) (w 0x58a097c68302c2 0xa24357821b85da 0xd9c30784610df6 0x1a0c240847d06d6)) (q (w 0x1e3c155c3f904cf 0x70408a42af87b2 0x16ac53b87808383 0xa7455989fd160e) (w 0x11f459a83650c16 0x1a0c0ad81610902 0x314157812f0382 0x6c00584ff09aa))) (q (q (w 0x4be049851d064e 0x7065ec802d1635 0x1dac2b4802d0ed1 0x5fc0de822f0412) (w 0xa2437b80591bda 0x183c30584611536 0x584240847d06ce 0x1d841ec83f90d06)) (q (w 0xb623c81c10eb2 0x4bc09c81570255 0x13fc04981c1005a 0x11e4062800b09aa) (w 0x32a005c51d0036 0x2e005801b894e 0x2c016c4a90195 0x24e16d881a8017)))) (q (q (q (w 0x31617582f315c5 0x4ae28785b90cd1 0x15c2097c57d1b0d 0x2e120bfc5d5073e) (w 0x148455141c1846a 0x38ac0278e84855f 0xb461778ef0858b 0xf4a17bc1771a19)) (q (w 0x5454d432989b2 0x464240847d0066 0xc9c3d843538226 0x5c3e143558f66) (w 0x151e21a8a468a57 0x15f636587250b35 0xd222cdc27d16f1 0x36bc2f7463385ca))) (q (q (w 0x1c16060810a8c97 0x1c3e2328511100d 0x56c30483790ab9 0xde6172828d0512) (w 0x1cb619380510fbd 0x27f239ac2e5050d 0x203413b81271ea6 0x1d0e2938ac88e83)) (q (w 0x2a6c37787090d81 0x9c436047098722 0x17145838727054e 0x3682384c0170e12) (w 0xaa415180370176 0x6146768e0d1b06 0x12ce1f184b28eb7 0x234a3c5c8470a29))))) (q (q (q (q (w 0x18bc51b478d8a42 0x62c1c5856c8f1f 0x1e5e231847c8f2b 0x27b23cdc3a9093d) (w 0x1e762d98c2f176a 0x198a3d0c97308f9 0x1e962b484010c0a 0x2cf23d5caef0489)) (q (w 0x1644409480b8632 0x42424f481386ce 0x15a45ca85669037 0x182431f8288903b) (w 0x20962c789008c7f 0xd3a41dc4f30f41 0x30ea121c243028e 0x210e3118315125e))) (q (q (w 0x23ea409c4ef1025 0x22341b1457f8afe 0x139429c484786ba 0x135443e848c9093) (w 0x217613b861e9097 0x1252430c2f11375 0x14e2432c4651baa 0x1262438c4310a0e)) (q (w 0x117c23d44998c0e 0x221600f83ca9107 0x222670d85b91431 0x1b2c4e382f30c89) (w 0x29ac0258a309137 0x139440248ad84ee 0x13d443a48b1864e 0x232e16f82f309c2)))) (q (q (q (w 0x10a446bc4e90a7d 0x63e1cf818e91b7 0x18ca47dc59f0aa9 0x23f45e84633847e) (w 0x245e0358b6091fb 0x248e282806b0dc1 0x24be0f781e7069d 0xa3249cc057132d)) (q (w 0x1004378494785e2 0xbcc2c986488de3 0x1cd6135873492b7 0x10ea4b7c58d1b55) (w 0x261e29f853b07fa 0x25960a184ed12c9 0x3b6a4c4c3dd06e1 0x264623f847d06ca))) (q (q (w 0xa324cbc2fd139d 0x14fa4d1c1e503c6 0x38624ddc4e508b6 0x289424d49c98b4e) (w 0x28a4efc0ef1992 0x34c467540a3844e 0x36e00480da844f 0x15224f7cb270ca5)) (q (w 0x9c41604a0d9932 0x166e2cd835a944b 0x28a62c582370be9 0xb3c30f84d10c75) (w 0x112e2258bc0859f 0x3ada268c75b0e11 0x2f7a31dc25114ea 0x106c05147098b3e))))))) (q (q (q (q (q (q (w 0x18402b86808147 0x38ac16283a68837 0x118c16082a68eb7 0x16cc50a4a478c1e) (w 0x53e218814e942b 0x3982532cb071739 0x13544ca4a6994ea 0x153c110857494ef)) (q (w 0x17762ee85e10736 0x2e2a2f0c82d1c91 0x149c469482d8a42 0x199a53ec5cf14f7) (w 0x100c1dc45c38b86 0x2a2e28784210cc6 0xee41e080370729 0x143c21085389527))) (q (q (w 0x2afe0a58bb29537 0x2b2e13f81050569 0x2b4e03e83991c7d 0x36a577c2651c05) (w 0x7941a640db801a 0x2c565b68b1495eb 0x26261df89890779 0x234a58dc6351711)) (q (w 0x18bc3398c83044a 0x21de43b8d6691a7 0xdfa34bc54f0d2d 0xac2013c02707ea) (w 0x17aa1fac6770c2e 0x7cc10c45eb87f6 0x8660e281f38586 0x2c7661f860905a1)))) (q (q (q (w 0x464598c0130421 0x26604c8114966b 0x2d4e1d3841516e5 0x25525b0c39d14bd) (w 0x153c0b9855703fa 0x11d623a863896cb 0x67c50782250571 0xb0e1618af88c73)) (q (w 0x30c16180c71019 0x2be4060880c8187 0x30c30f82c70596 0x77a061c2770a9e) (w 0x31e061819f16ca 0x31c13b80c10569 0x155c0fe82988183 0x344450c42c382e6))) (q (q (w 0xb0c52a81de941f 0x30c06385730182 0x2762060c2770a9e 0x30e0bb8c151282) (w 0x153c0618a071e71 0x3a061c0c104ee 0x1564015894116c2 0x9dc2a781730586)) (q (w 0x23ec1ec40c78182 0xb2c30f846d116a 0x15bc1d3804d0572 0x2d445eb81df04ee) (w 0xb2e2e580c30a9e 0x68c2b7c9ab1361 0x30416585751363 0x15ca165c0c30a9e))))) (q (q (q (q (w 0x30c060854f1362 0xb0c24385589363 0x19ac44a861f02e6 0x13431c82b91412) (w 0x153c2b781a30aea 0x26c406180c104ee 0x2d8460a800e8187 0x153c4d880c30596)) (q (w 0x3042b740c38182 0x16341de42cb8a9e 0xe9452f448780d6 0xbe42e585ae8c73) (w 0xdec14c855707b2 0x153c007802b136e 0x26c44d585589363 0x67c06381df128a))) (q (q (w 0x30413b85750ae2 0x153c06186390596 0x1a9c32685ae9357 0x11c40ef861f033e) (w 0xdec14c83d9128a 0x5dc2ac85571282 0x30413b80c7001e 0xe6c2a786390596)) (q (w 0x30606189ab073e 0x3a061c471120d 0x8fc4f140c79596 0xb2e00b877c833f) (w 0x3222280c5010cad 0x25c44af490782e6 0x1ccc19c495f93fa 0x1dea19cc27712fe)))) (q (q (q (w 0x25f473649ab8d6e 0x19b4469865307e2 0x14024d8c5a90c5e 0xe9423b8acd12fa) (w 0x225434b89b10af2 0x3042a78cf30572 0x11de2d4862f0346 0x20f2280c5a917b9)) (q (w 0x1404431897d03ee 0x9f42d480c10a9e 0x15d223bc3d908ee 0x68c2a78477009a) (w 0x9d613a828688ef 0x1e24280c2eb1561 0x9d43d4879f0f4e 0x292c15b8269065e))) (q (q (w 0x1dfa13ac1a30272 0x2f8c00745799a1e 0x1e2639285948d2f 0x15523cfc8951995) (w 0x36c24647a7916a 0x12e445a84fb1142 0xe941ce804d0182 0x1f6206dc1a307b2)) (q (w 0x36c34b448d937a 0xe741d284bb001e 0x155206dc00f0d2e 0x3042a781790b5a) (w 0x1b8a25cc8b507b2 0x12e42ad85ad112a 0x1341ec854f116a 0x152225cc00f0d2e)))))) (q (q (q (q (q (w 0xf0c1f8815b04ea 0x19b42d685550aae 0x13406082b7112a 0x15cc1d2839d096a) (w 0x11dc1ec854f0346 0x68e00786970972 0x68c57d816b19f9 0x3c34b804d01b6)) (q (w 0x101c26088ce81b7 0x199c33282090bd2 0x188c5d483e70692 0x22320d1c2e5116e) (w 0xf8443a427584fa 0xd3c1a58649040e 0x26b21f8cbf9160a 0x31aa23bc037006a))) (q (q (w 0x12e62ce8bdf19c6 0x233225dc6091181 0x22dc322889d07ce 0x188c32384c10c46) (w 0x13ee53f880f080e 0x1a5e1528857054d 0x19123d4c57d0bdd 0x20f6174834903ce)) (q (w 0x12cc48083e11959 0x22361098a188967 0x36417b489d901e 0x4a631a812885ef) (w 0x1afa450c32d12bd 0xb8c72f46bf8b0a 0x257e2c18a10919b 0x26248bc585122d)))) (q (q (q (w 0x162c2614099821a 0x162e0a280d68987 0x25f63ec85810ff9 0x1eda4d6c4511625) (w 0x1c024d8c7af0b02 0x15ec3fe4701811a 0x276656a8780936f 0x1e124dbc9b71001)) (q (w 0x28264f289e3864e 0x2f7a525c5a114a5 0xdcc3844a5f8b1e 0x15cc10b862a959b) (w 0x18d47b14ad58bfa 0x2d462c1878095f7 0x85c2b94b658ee2 0x20025b4c613123a))) (q (q (w 0x1e0a5b6c7d90b0e 0xdb400b4b6f8b0e 0x36c40f688e496e3 0x188c44d48e585de) (w 0x1394323489b87a6 0x1894260864696e7 0x2e162148dee96f7 0x1e6e00681050f35)) (q (w 0x2e263e08a090f85 0x2522580cb010371 0x282c10985e707fe 0x2e564078a190a72) (w 0xa925ccc3770ab1 0x28da15ec2bd0576 0x2b525cec59d1512 0x15c40bb816f0786))))) (q (q (q (q (w 0x5be5ef8bdd0a9e 0x3bc49f86f1092d 0xc9c02887e08787 0x2b565fd878a8de3) (w 0x28625d1c4011c45 0x77a5d6c3ff07fa 0x9f479488931c66 0x84c2b648938566)) (q (w 0x175c48e4bb38416 0x2f060a48752976b 0x98439b8bcb151d 0x30606087728e6f) (w 0x366223bc03308ed 0x2a3e1c3850d17aa 0x9dc06980cd140d 0x11842318d68940f))) (q (q (w 0x1a1a5e2c48108fa 0x4f45858d411b7a 0x91c095858a9797 0x1a1c366811900b6) (w 0x2aac5688da30d0a 0xb9c07580e7117e 0x52c55f8c0305ae 0x300c0758bcb062a)) (q (w 0x91e274864280b7 0xf4c63786a31a39 0x162e307846108c6 0x24c608989310231) (w 0x141c1e98aad11ad 0x22da46bcdd70a16 0x1364264853b0262 0x143444e41318a1a)))) (q (q (q (w 0x26ce4d982a48993 0x1bda52aca5517c9 0x13944414aad89d2 0x1e2636587889107) (w 0x19da55fc4210a79 0x36925e5c5df123a 0x2f4639283d30b32 0x2ca25e9c92f1b61)) (q (w 0x2ee433b4bd58b1a 0x2ffa5dcc61508ba 0x2f8e2188bdb89da 0x172457d872107b1) (w 0x77c48e88f48e43 0xfc61f8853e91eb 0x2f964698a7d134d 0x2fde10282090ad9))) (q (q (w 0xd325ffc3fd1a01 0x190a61ccbb317ee 0x3136274853907c2 0x2f42354c4530d51) (w 0x21b46664c518d96 0x3a2431086370c8e 0x2e042b54c53865e 0x183c22e860b054e)) (q (w 0x315618986849703 0x316e30784631a39 0x271a62ec5931451 0x10c0d44c638a12) (w 0x31c603083c098cb 0x2f1463ac0eb1981 0x2c6e1eb8b1a9907 0x1a5a644c5211cb5)))))))) (q (q (q (q (q (q (q (w 0x79c3d54c8b84e6 0x33223d5c5ef0be6 0x31ba64cc0ef1b0a 0x205433182ed07fe) (w 0x181c23083dd102e 0x139c29c89090902 0x2cc1f7809a9937 0x26e0ec824f015e)) (q (w 0x1dca057c17d1601 0x153c31540b39426 0x25c43b9424f8b92 0x18ae65287ea87df) (w 0x1dca580c4010acd 0xf8c4a64ca39976 0x61425d8664929b 0x1443c244bb862a))) (q (q (w 0x32a60738b9e994f 0x2f5a261c6810985 0x96c1af4cad8a9e 0x18d4339425b85f6) (w 0x330609f8b2e9977 0xd3a662c4e70fc9 0x39d44a84ccb8296 0x203c332840710ea)) (q (w 0x20545f38c6e999b 0xee450e85f297cf 0x28961398a24943b 0xd8a668c27718bd) (w 0x2c6a66dc2fd0c76 0x16542404b1b8a4a 0x33a635b878499c7 0x6a2679c63507b1)))) (q (q (q (w 0x394c1084cf9843e 0x3c5c18c80e701d6 0x85267dc18511e2 0x8342e0818919da) (w 0x2cd45534cfd8636 0x624568821499ff 0x83618d820d0b82 0x85602883270fc5)) (q (w 0x1b7c19182dd102d 0x11941c68c4d0dee 0x35b424b849b0c0e 0x9ac07782a70312) (w 0x1b7e16e8ae48647 0x19da572c3e5172d 0x645cb485b90b6 0x2e5e108896d0902))) (q (q (w 0x20c4153820b1c4d 0x3ac6c74d0d84d6 0x118c230801507ba 0x23dc089853f0232) (w 0x4fc273890912f2 0x34be1fe853e9a5b 0x26e2698c50511ed 0x26e64de82f109da)) (q (w 0x3a926a9c5211c71 0xbc46d8459b8b36 0x3586504877a9abb 0x251a4e4c25d1391) (w 0x28243f34d6382b6 0x35843be4d6d8fe2 0x360625384ad1ae7 0x1dca412c4f31049))))) (q (q (q (q (w 0x28243f04a499492 0x2bf43b94d858fd6 0x36066c087789b0f 0x36c46c7c1ed0519) (w 0x32fc6294d9985de 0x49c74948ab9156 0x10ec6308598824f 0x240429f8e9d07c2)) (q (w 0x49c3b8864705e6 0x1dcc09f898f0a1e 0x49e3c284ed0c46 0x4c44808c4d1729) (w 0x188c45b82f305be 0x2284406413189da 0x2aa445b443b8206 0x343c1328aa9901e))) (q (q (w 0x3444276853b0272 0x1dcc3ab843b0cb6 0x1dfc09387850f06 0x2ef45fa41279b02) (w 0x56221dc35b0816 0xd5c2e88f2b0236 0x22b4518843b12e2 0x1fe41978a1314d6)) (q (w 0x2ddc3c2435784ee 0x284c57e85050272 0x1b542cb86c09427 0x15ac20185c50e4e) (w 0x2b9c30286250ad2 0x1ffc27686490c8e 0x64c5098f23100a 0x25c44fe8203144e)))) (q (q (q (w 0xb4c1ab827702f6 0x28c43c3435785f6 0x28c21abc27706ae 0x1e1c19788ad0876) (w 0x36043c1812706ae 0x49e3b982770ef2 0x1dcc09382fd1cc1 0x29a2093c7790f06)) (q (w 0xbf63c18779065a 0x1fa21abc6f10fd5 0x3b343c144038e5a 0x17ec30d8a548877) (w 0xa142ce8c05139a 0x94417f82fd024e 0xbf63c1843b14ea 0x64c624869902b1))) (q (q (w 0x10ec53a82fd1522 0xbf63c187791b02 0xf6217fc4e91b6d 0x32dc3be443b88ea) (w 0x165e77788f488eb 0x1b2a34ccb6b10a5 0x24c446b497185d2 0x172c1cf857691af)) (q (w 0x116e22d88749263 0x273613d80d10531 0x1402509c5071e75 0xe2424d4a55827a) (w 0x139448940f381e6 0xa9451282a894d3 0x29ae2ea8c0e944b 0xeea0d6c26b0359)))))) (q (q (q (q (q (w 0x32d44f84395872a 0xa543b943bb93e6 0x90612081be852b 0x1f0a4f9c6290f15) (w 0x2362548c7c1064e 0x3df455e8b331616 0x29ea57ec315165a 0x344c3a84a7b8baa)) (q (w 0x368c075838e8ea3 0x2e562dc89c69667 0x10ea5fac9a71e4d 0xd9c637443b8502) (w 0x17d41ef8dae980b 0x3944184c0f8be2 0x314e1878c549893 0x14e262ac591195d))) (q (q (w 0x2d7a630c4250a16 0x212c3b94cb58b42 0x88e11187729097 0xd72689c0610229) (w 0x2e721aec36119ea 0x33d61b2815b05a6 0x37e4289831b1135 0x347c50c8a7f1016)) (q (w 0x2bb42f94d1f8c46 0x2d244804aed8b76 0x188c27284b316e6 0x37ea5a4c50f0a12) (w 0x2dec28b4bd397a6 0x1a4634880708a2f 0x19c22f0c3150bc1 0x1dca61bc5d1186e)))) (q (q (q (w 0x9ec3b9480d901a 0x368626c853a84f7 0x12cc24d8ce51b89 0x16ec57585f29b6f) (w 0x371616e8d269b77 0x1b14340826f1379 0x36dc1da8dbb1b8a 0x103402b862313a2)) (q (w 0x30741ec4db78b0e 0xe1c2c086a49b8f 0x37460f68a608d4b 0x399a6ebc13d166d) (w 0x24bc1a78ba903c6 0x10ac1e0492f85c2 0x59c3b94ddf929a 0xa4e149877282cf))) (q (q (w 0x1dca14bc2970ee5 0xbec3b942f585ea 0xa6614c877285f7 0x38214dc29b0ee5) (w 0x3343b940e1850a 0x3460688772819b 0x1dca069c0d30ee5 0x5b43b940d981b2)) (q (w 0x9de13b877282db 0x1dca13cc2790ee5 0x5cc3b942f985f2 0x5de0bb877282e7) (w 0xc120bcc28502f1 0xa443b94305850a 0xc0618087728523 0x1dca4aac9550ee5))))) (q (q (q (q (w 0xa1414148e791ce 0x293652687728507 0x1dca519ca330ee5 0x25fc3b942cd859a) (w 0x2386470877292ff 0x1dca52bca570ee5 0x27c43b94a5994b2 0x2906520877293e3)) (q (w 0xc22521ca430ee5 0x29e43b94309850a 0x1cc6398877294f3 0x1dca58bcb170ee5) (w 0x2be43b94b419682 0x21f643e877295f3 0x1dca440c8810ee5 0x20dc3b94c35986a))) (q (q (w 0x317e62f8772906f 0x1dca609c2851825 0x39943b94d659aca 0x2c3e58787729bcf) (w 0x1dca6f5ce430ee5 0x28843b94ac7958e 0x2fe05f87729443 0x1dca6f7ce930ee5)) (q (w 0xd1c3b944398872 0x28f651e8772868f 0x1dca443c8870ee5 0x30543b947398e72) (w 0x37c67b38772982b 0x1dca5d2cba50ee5 0x1d043b942f785ee 0x6d614281b48e83)))) (q (q (q (w 0x1dca142c85d0ee5 0x21ec3b9485d932e 0x22b6456877290f7 0x1dca450c8a10ee5) (w 0x15bc3b943398672 0x241e48387728adf 0x1dca161c2c30ee5 0x25643b9499797ae)) (q (w 0x2f5e5f0877292b3 0x1dca0b7c16f0ee5 0x32843b94b7d96fa 0x281e503877297c3) (w 0x1dca650ccd10ee5 0x96c3b94cd199b6 0x27364e6877284b7 0x1dca380c7010ee5))) (q (q (w 0xeec3b94cad995a 0x1dce47987728777 0x4c479c91108fd 0x16241204911802a) (w 0x336e0758e308483 0x1e2a5ccc54f1731 0x188c332880f080e 0x21b6651886c9c07)) (q (w 0x381e5d68ba3077d 0xa32705caa70229 0x161c2a34d599ab2 0x6f46b583be9c33) (w 0x240445989509ad7 0x387e0338cbc9167 0x9ac1538f3f1b71 0x5840ae88f10632))))))) (q (q (q (q (q (q (w 0xaec5758ddc9c47 0x36c46ab85f11baa 0x188c6fc8a1914fe 0x38c613c81de9c4f) (w 0x1a1a4b8c2d912e1 0x37ea719c2c11de6 0x51437b8c4f13c2 0x319c6c4849a9c7f)) (q (w 0x326664c8d469b13 0x3bc5e186611b11 0x351e0a880b29787 0x362631a85250cdd) (w 0x39063ba800b0eed 0x1dd2721c7850efe 0xc6c7214e458016 0x17745914e43862e))) (q (q (w 0x25b455b8b968bbb 0x2e5e0ae8e46956f 0x162a47dc37311f5 0x162e23e848107ca) (w 0x391e2c685470fd9 0x2ea4726c3e70b31 0x21d2727c2e50c8e 0x1540df4e519656)) (q (w 0x39562e3855c9ca7 0x23c2128c25106b5 0x17cc72cc20f0426 0x14fa72fc589045e) (w 0x5cc2ad4d359a6a 0xec13980f69ccb 0x160c57f88c10552 0x1b144a4869d030a)))) (q (q (q (w 0x39346ec4e67862a 0x102c2cd4e4d83a6 0x156c0ff802e8b37 0xb8c3e1402f82ea) (w 0x156e304864483ff 0x35f2734c4ed0c91 0x343c29f4437886e 0x39ae4dc87ee9afb)) (q (w 0xeaa736c2110f75 0x2b4a73fc3d5159a 0xf64609800f0882 0x1cfa220c37508de) (w 0x114c25887570292 0x2b4c032875695a7 0x171a032c4b108a6 0xde2569c0650e32))) (q (q (w 0xcac205437986ea 0xde414682d30eee 0x171c0ad83751c6e 0x102e569878700ca) (w 0x102c2ae85f7039d 0xf261ba80650792 0x1d2a205cbc10ed9 0x102c02887650292)) (q (w 0x15540ad84108817 0xdd42ce8e631caa 0x107c29f84d50f0a 0x114c1e4840b00ca) (w 0x12b43bf84b10946 0xf26256877e80cb 0x35d2205c07d1dfd 0x102c1e584151ace))))) (q (q (q (q (w 0x984225440b8b9e 0x2b4e2828b5e8bef 0xf2c02180410571 0x18d447d83d89783) (w 0x1343944c138c26 0x16840b9855c8e53 0x2e8c2b288ce9aeb 0x1364664892510b2)) (q (w 0x2664480831b09d2 0x17943c280ef0a1a 0x24024ccc59d0b1e 0x26643b68e8989da) (w 0x12c42ce858f0792 0x266474487ee9333 0x16742c783c90946 0x7fe61881fe9333))) (q (q (w 0x15740ad82111ca9 0x1db272ac3751332 0x38742b54e938262 0x160c70ec1850376) (w 0x326274bc7910fd6 0x32660778583030a 0x284c42c81830e2d 0x188c6338c4d124a)) (q (w 0x3bc2868c990ffa 0x3a4c02883ad0ee2 0x395474b80510a1a 0x2f7c2ae854b02b6) (w 0x12c41ba89990aaa 0x1c5e1e480650946 0x1941ba8e1d0f01 0x1ff242ccb650ee2)))) (q (q (q (w 0x284c2b183c3048e 0x1834077893f054e 0x3772123c60b0c0a 0x6e427484d919d6) (w 0x202405786430c8a 0x1da478f876d030a 0x15542c782470eb2 0x1814305854b1922)) (q (w 0xdd41d688590c1a 0x2be02884b10792 0x14c0de822b0c01 0x15a41c085b10796) (w 0x1da478f8185159e 0x14cc6ed42478eb2 0xa9c3078e77127e 0x1dc21e1c0ef1992))) (q (q (w 0x1e142c783c31e3a 0x231c2ae854b048e 0x12c41ba80af02b6 0x2be02883c900ca) (w 0x93c74282171625 0x1c5c03280af0f0e 0x10644d240af853a 0x2e3c73d88410bf2)) (q (w 0x1df210bc3750b3a 0x171a057c4a3015e 0x1df2123c15b0e6a 0x26843ab45638946) (w 0x14c13081c88eb3 0x5ec08a8c030eee 0x1d643ab87850786 0x144032855d0b1e)))))) (w 0x128c1e480af0ac6 0xe4c3750962 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,139103321989303),(11,6980034645),(13,16980385993),(18,2213848004917117108228),(19,116561655931021),(22,16980385945),(23,8338811121961370976389),(40,16980287575),(45,572010483352526873),(50,132505447047369),(54,2109625640724954896890133483814928),(55,140203907670055),(64,92918531629193),(73,21102731796260786667618108036480024580),(74,1080987069898621072),(75,9372026980363782176934),(76,900812294114713622),(77,477902587829124466117000102020),(78,100616656551988),(80,33852062992223840661471248),(81,16040190086),(84,31435023117832311552679975),(86,2662693),(87,1085484621674905655),(89,1148550409083945012),(91,1080990367291875392),(92,1035937878343753792),(95,1040432130579152948),(96,15503646772),(97,1139534965237276850),(98,567522276753776686),(99,968374536339767428),(100,2072663),(101,16980386006),(102,84122639949876),(103,117108257235078),(104,117107988783156),(105,84122639835188),(106,508942496181854240),(107,34155733477830425617817632),(108,117107988668468),(109,631421964108098477983595118724),(110,38387896246718663948828679),(111,139653010940118),(112,954845044417790005),(113,77077876437505318000713878),(116,1148550411634352311),(120,1787976884513071108),(121,423386198628032519),(122,495452590436827177),(147,869295340913229876),(148,1148541614736023735),(149,572019281593229374),(150,72542928559133549480189976),(151,4169428079254102941764),(152,572025878663118935),(153,270245116848054277),(155,572024227247915055),(160,10133643272),(167,508960090381426753),(169,508942495712141344),(179,95119098552372),(180,4685981958661636341798),(182,92919806599220),(183,72846562344937013403631668),(185,11611185204),(187,11074052148),(188,774711505958502453),(191,1148544913740849359),(198,8522967767039607234585),(199,132506655056079),(207,508942496047636505),(208,50583239622709),(209,4686036000755103023157),(214,2398355985748178935849),(216,121508719140917),(218,1139537709519003701),(224,562985690569449504),(228,1085484621674872887),(234,1148557007965921332),(235,220455974060076),(238,4686035998007800537120),(245,1315081331319046148),(249,12819341489),(255,596758433455053860807371104309),(262,572013781216280623),(264,3691421732),(266,139104327958615),(267,9408979020803043098825),(268,7047507509406495703176),(269,10773173287763390537732),(273,103366039478324),(275,2068956826090948387987620001529860),(280,2361467000100808409132),(284,1144046260170244201),(288,508929300297293832),(289,508942496047505425),(291,761199055124045879),(292,1319596477093814276),(295,9408924972107875860648),(296,1085473625820594351),(297,14905478154053365456928),(301,7121298991499581726772),(307,3394583758416736854056),(314,860288146155643045),(315,12282388532),(316,12550823988),(317,12013690932),(321,100067571884085),(322,1126024165750923316),(327,3837138962656239099909),(328,103914923008052),(329,103366039732276),(330,103366039601204),(331,97867541938228),(332,846774597487591476),(333,103365100077108),(335,140204712902849),(341,7637366424415616016424),(343,1148557008301646014),(350,33539064520726),(351,1144040762612105321),(352,17531453724441157293981700),(353,1017911383931650100),(354,140203907670151),(357,14362148949),(358,139100100599860),(359,9372081020809457844379),(360,562979093835259945),(378,106115557187636),(379,14295277620),(380,139100906020916),(381,106115557072948),(382,1139516820878655560),(383,314474553005990655443782287404),(384,139100905906228),(385,5963285945831363328468749115490313),(386,138551351550005),(388,138551150108725),(389,153522096325138618491951267844),(398,104465885978647),(400,1432213955031851062),(401,20937876489857849469331680205572841497),(402,106115690905654),(403,16979255381),(404,15053106167432971141196),(405,140200686117036),(410,1080973873946370102),(412,864791743836618804),(419,1139516819939524660),(424,1148557006153900192),(425,3394583758416938008601),(426,1139528367697477686),(427,139103657705574),(430,1139543209829449888),(436,311992325771687482215172071449),(438,16107765865),(444,959377229937647669),(455,14942191480071398768646),(458,54168150451399864465723891528436350982),(459,1085494518957596873),(465,15101239320),(473,8485894127209840713753),(477,1148524018590162996),(484,14295834720),(486,1459209714809741316),(489,224306412503116),(500,8892402629995449065648),(503,106115557081140),(504,309514329667076999896604573728),(506,9408911456361728368806),(513,139103255052384),(514,38387453479846891496267846),(517,2843685335227234231284323680151962564338942088),(518,572019280922140745),(520,9335115475618426691620),(525,1787969185918369801),(535,563003284902903825),(539,62128917282833),(540,1148524019194265652),(541,1017926779175133331),(542,4685981960860726591535),(543,123709689569481),(544,596752993251985636876719521845),(547,468430990323638319),(548,131956831232073),(549,132504910110896),(551,68010120926460533521105029),(556,1148544911525994671),(557,309512213788597724866498904108),(563,51682885181459),(564,14757823148216879308818),(570,963840147635159137),(571,47832446869511),(579,328801260268757017),(582,1135017062092415026),(584,1144031413609152584),(588,67625804152854),(601,4686036001855420047430),(603,1139543211641413806),(604,9335137995815655211208),(605,4685968447310448222249),(609,21103786568223535939442643953273323524),(612,572025878663061551),(616,51839018519278748386994819051248711785115019085895743742255874052),(617,1139534415481462938),(621,959372834844647476),(629,1035937875659399192),(637,38388006963242141405921340),(638,139646366089276),(640,563012080190693408),(651,105785658358789363949223996),(652,4649007398023202455628),(653,15101239382),(654,16980385876),(661,963875880353570880),(662,1837521980522930254),(667,14295834648),(675,508963937396793361),(678,30829748465705265861550086),(685,68726724984883),(689,14295834710),(695,1017930623573082164),(700,15033565217),(702,4575283464424686731308),(703,4685981958111276490793),(709,2576135918400793430707230954848280),(714,1639371844329447468),(715,9408879933364702208172),(717,8892366577557923397815),(737,110621398517234025747955790),(739,11342749748),(750,9372026980363044241609),(752,572017630178107414),(757,468430991934496847),(763,1085480223628599465),(789,77078356138419077612617814),(790,1639378441399410732),(793,4612194960923569856553),(796,1040455773166428295),(797,139104395731121),(799,68727731888181),(805,2292179711696996144672912345350188),(814,3800421132488084480022),(815,9408979020795257298976),(828,3136315827283694764036),(829,213856219611140),(830,216055242866692),(831,14905541237437054328885),(832,218254266122244),(833,50583239565348),(834,213858904293420),(835,222652312633348),(836,3318039),(837,139102986657980),(838,4169450606598088564777),(840,122406395747280599906304004),(841,77077211823232327721869353),(842,140204712779969),(843,88859811125191751070040070),(844,314470925711986937148620578848),(846,3252503),(848,35738289086489),(849,3350807),(850,4685936913317500477465),(851,1085494518957334694),(852,8892290020762841325713),(854,3219749),(855,3252517),(857,3350821),(858,3186983),(859,16980295765),(860,3252519),(861,1139528366354497600),(863,3800421132488487018521),(864,216057927548972),(865,68726725025851),(866,217707194990636),(867,213861052039244),(868,222105241501740),(869,224854020571180),(872,18610672678221916912980718385530798089),(873,139103322218702),(874,216060075294796),(875,33249297426088228964261943),(876,3187007),(879,68725651234869),(880,4503227309700006360497964179464200),(881,1040435979809554582),(883,3252549),(884,3318085),(885,1139531664957186100),(886,3187015),(888,139103656788055),(889,3318087),(891,222657145061452),(892,14647120165776485146642),(893,217709342736460),(894,26643054691),(895,27381252195),(896,905329639316201524),(897,468412297619251205),(898,963853893275656326),(899,3318097),(900,132506654974148),(901,3173168776439746789401),(902,16979255380),(903,572013783632502857),(904,3318111),(905,4362559541),(907,1085484621674569783),(908,69827377766453),(909,2213848004917117394950),(910,105562780213273),(912,1148550411634614478),(916,896320791733747847),(917,869299193499558033),(918,139103254085719),(920,92918665863220),(921,1148518522240204950),(922,562985691240636452),(923,1148550411634352297),(924,77078356052833090762080308),(925,14647138180724011745284),(928,869295344739074100),(929,140202699579596),(936,8855337954478413062225),(941,9408924972110023606472),(953,106114818875444),(964,4132561602807366795308),(965,3542202753600629358668),(966,1148557009174143191),(967,140204713058492),(969,131956832010345),(970,4058752127207096115207),(971,6174711827),(973,569519521387309359252769267859),(974,3712091991949305401580456589844550),(975,1148520721599004838),(976,68725651447868),(977,1148524020133937302),(978,38387453524891683795820582),(979,1062973771504853198),(980,2515298598550982951010975776882732),(981,2292184663456304618860934349520912),(1027,463922444504809545),(1029,69826370822199),(1030,104465886789684),(1031,69827377741886),(1032,3557064723),(1033,563012081533165641),(1034,69825297276990),(1035,4026982453),(1036,463922444504735766),(1037,549710364954037452123342520454),(1038,807170154911494033511581073480),(1039,130857387319462),(1040,47832447057945),(1041,572024230469492798),(1042,130300651741269),(1043,140203706269907),(1044,139105000104156),(1045,139104395952347),(1046,77078356133924276428005582),(1047,51682885394454),(1048,34088551882774),(1049,140204713017564),(1050,6174728277),(1051,84122639843380),(1052,4362510386),(1053,8389304380),(1054,563017027993190445),(1055,140204712886460),(1056,140204713058524),(1057,4686036006802416959543),(1058,4649079440771954163756),(1059,869298094659117216),(1060,563003286044188752),(1061,7859258839083149664308),(1062,68726725025845),(1063,84119082680392),(1064,1148555360108077246),(1065,14905541230836763238432),(1066,864775246732394560),(1067,10847144917140509089798),(1069,77077802691065268636467366),(1070,8855504620655411175476),(1071,77078356061862833830920380),(1072,8389361717),(1073,140204713017532),(1074,563009333156831302),(1075,62128917159968),(1076,14905478154053029838880),(1077,3172948079714691497988),(1078,106114751733812),(1079,5132068656567198261872026636910624),(1080,4169401060405856100425),(1081,139104395952316),(1082,3320765255823988736044),(1083,77078245457959033134047404),(1084,968374537145360519),(1085,117110606028852),(1086,117107988676660),(1087,100617260548159),(1088,1139548159443738676),(1089,563003285574426692),(1090,7674750867053080780933),(1091,9408978994411810791476),(1092,4686036006805034360880),(1093,105007722922016),(1094,572025878461538351),(1095,1139543211641512124),(1096,100617327526020),(1097,1085471976083234966),(1098,140200551833772),(1099,9297843613625530097688),(1100,1085473624411111560),(1101,314474553079719074496963362862),(1102,69827377741871),(1103,139104396099792),(1104,106115691372596),(1105,139103389196489),(1106,46733808074805),(1107,1144045712428294318),(1108,4362280982),(1109,631422264937443185707147075676),(1110,1148524020133584948),(1111,100615582834820),(1112,9371513496330056687701),(1113,2576175541549953472209375438929973),(1114,119861063303365),(1115,69827377725500),(1116,15168315597),(1117,1085498366040318128),(1118,1085498365838753873),(1119,571992890495336480),(1120,571992890495352870),(1121,77072858387118536748621849),(1122,4686035998007666155573),(1123,124259109773476),(1124,117112150016204),(1125,563001085946994734),(1126,567488191759032366),(1127,33854018585810625662386222),(1128,572008834085085222),(1129,140204712902876),(1130,900803498021822473),(1131,37783101264014815430705177),(1132,2140029502323630850052),(1133,563003284903239712),(1134,3320792278522472734724),(1135,1135039062660972740),(1136,139100905914420),(1137,68725986992210),(1138,572025875844210733),(1139,100616321007668),(1140,572010484829143110),(1141,8389304373),(1142,139103389196452),(1143,1139534964633067667),(1144,34088551882790),(1145,46733808017444),(1146,9408857406568660320428),(1147,53332622876704),(1148,3320765255824928448516),(1149,132506319429833),(1150,869295345074798742),(1151,4686022496006420889647),(1152,69827377856604),(1153,571992890495377446),(1154,6644473924),(1155,1017926228882333748),(1156,6510256210),(1157,15167168549),(1158,139104127500494),(1159,824249995636416537),(1160,46732801024005),(1161,68725651284021),(1162,508960090381426720),(1163,3800358072196287201305),(1164,132507124760749),(1165,4612122903329531928601),(1166,140204578291884),(1167,4612122903328927907865),(1168,4169401049959085973512),(1169,4361238031037185552546585131614233),(1171,30240126844950),(1172,563017031214399533),(1173,508960090515644448),(1174,4169292949822187552793),(1175,562985691106353184),(1176,1085494518219399334),(1177,1148557009375469789),(1178,68723839262773),(1179,7315431461),(1180,328793011515498503),(1181,1017903684128571477),(1182,138001393885276),(1184,1017930077441392789),(1185,8523220012053610373207),(1186,1017933926738911410),(1187,8389042212),(1188,33854018585804027250196524),(1189,10133700633),(1190,68727664648261),(1191,4132561606655657492524),(1192,4132561614353581309996),(1193,508942496181780497),(1194,103366375276596),(1195,69823804956922690162450582),(1196,103364026220596),(1197,68727060791341),(1198,477901680581208801499799199793),(1199,495452588557656105),(1200,12483657775),(1201,137997098778716),(1202,68725986893841),(1203,8254881845),(1204,4169432588350818664516),(1205,4058752127206357917734),(1206,68726725247061),(1207,328789163828871193),(1208,1842040971433844782),(1209,68725651431484),(1210,563000536661000252),(1211,124258572673188),(1212,6510256196),(1213,954875284611965093),(1214,1135033563357347945),(1215,97868145918004),(1216,1623493642813708484612),(1217,105559626096665),(1218,900799097895395409),(1219,831929559901807477600748306448),(1220,97926828689894800309157892),(1221,69825297104947),(1222,14351814601070975533060),(1223,53332622934041),(1224,1139543202580807733),(1225,68725987008597),(1226,122602056810528),(1227,132506319167540),(1229,9224227824150620070042),(1230,34155475169369098644021280),(1231,140204713033918),(1233,3557171245),(1235,139103053717710),(1236,572010484829126688),(1237,16980295892),(1238,9408924972110761762992),(1239,124259109470341),(1240,1035937877672665142),(1241,391851654649405462),(1242,3800421132487614603289),(1243,1135039062928752745),(1244,8389402677),(1245,563003285440143392),(1246,8389042226),(1247,8389058613),(1248,4685981954812607651913),(1249,131954817900625),(1250,684626314707345432),(1251,37783101318059662709833774),(1252,1085480223628599469),(1253,6510272597),(1254,959370085729984564),(1255,1135039063399170237),(1256,563017031214342189),(1257,138546988810332),(1258,1080917243191697440),(1259,35738289086496),(1260,16108011625),(1261,1013431975908450337),(1262,1148557009375518903),(1263,8523413627252484005913),(1264,35737148137504),(1265,8322211925),(1266,8389320789),(1267,132507124736176),(1268,3837251556495415623705),(1269,495453140528291910),(1270,4058752127208035762198),(1271,9335178530950610403360),(1272,869299192425750580),(1273,38387933104204405648506956),(1274,824242854582960260),(1275,8389304402),(1276,572024230469492830),(1277,15503769766),(1278,106115691372716),(1279,117657945956485),(1280,118209782145156),(1281,9408965501208202059959),(1282,106113677393944),(1283,896316941429547060),(1284,712789),(1285,38387490413869084560539692),(1286,68010268644528310065274940),(1287,9371909829592087380065),(1288,4058752127206894788649),(1290,4685981958661636407358),(1291,68727664713788),(1292,69827377872990),(1293,69823804758733514997424190),(1294,4685796217515883806402185171337264),(1295,4169432575156343218193),(1296,77077507372001860953309236),(1297,1139543209829392544),(1298,2287643987311497232388),(1299,1040435979809603759),(1300,4169450593403479105577),(1301,103912372674645),(1302,1085498367181136048),(1303,869298094457749649),(1304,1148524020133937318),(1305,103363288014900),(1306,126457259827241),(1307,139105000104124),(1308,8855473099851636269140),(1309,127008760733831),(1310,1139516819335446580),(1311,572025879736934494),(1312,124807187562548),(1313,124805576818740),(1314,1148555356685082799),(1315,210474894029341685010047090692),(1316,1085473625350602804),(1317,1085491218744737965),(1318,1085473624679514164),(1319,463918595878494230),(1320,4058752127208035786790),(1321,1085497267669508272),(1322,563012080190693401),(1323,1148557005885464628),(1324,100617059221556),(1325,869299194304921649),(1326,1819489987813892140),(1327,15503753325),(1328,572019282331623472),(1329,1076490610653593680),(1330,3837386691972967055367),(1331,1139540462862303355),(1332,563003285440045109),(1333,1148544913673674942),(1334,1148550412104114353),(1335,8855337954475728314409),(1336,116558434312327),(1337,8855337958878606925848),(1338,139101174472878),(1339,122610378350624),(1340,824251650474549300),(1341,1148557008704299215),(1342,1148557009375387855),(1343,69827377872958),(1344,1148550411030347948),(1345,1135033556780195901),(1346,1135017062092513341),(1347,131954817966121),(1348,138004548583588),(1349,38387896246746154290192452),(1350,572024227046481959),(1351,55313042188794999574552649),(1352,1139528367697559616),(1353,807168341448901064183173947460),(1354,4462657519994195737160312458649670),(1355,131400163344446),(1356,4169401060404647960601),(1357,572010485164662857),(1358,4169432588350818648072),(1359,968389381894357087),(1360,31131979875570177766735876),(1361,140204712902846),(1362,106115355779217),(1363,1787959290313760772),(1364,58337164770965571198763100),(1365,69825498669118),(1366,14942425702990713929806),(1367,257510570782376071020819980296),(1368,508942496047636512),(1369,3173083187703512612868),(1370,4575283472122610548780),(1371,309518863138878033458666840108),(1372,6174761045),(1373,69827377356839),(1374,34088551653395),(1375,436900846203641888),(1376,53332421550148),(1377,69825498669088),(1378,572010485097603104),(1379,631422266007399368627960840216),(1380,1148540514956067020),(1381,118209782268051),(1382,132506654974153),(1383,3837386691973973729321),(1384,69822679752751),(1385,1148550409084043359),(1386,3542202751401538994252),(1387,2292169807571370176393482675994628),(1388,508960089911697440),(1389,328785314934104086),(1390,563003285440167968),(1391,175375997321260),(1392,4648867771589467684908),(1393,4648867771589669011500),(1394,4132561604457372418052),(1395,8389361723),(1396,161079661477892),(1397,69827176046639),(1398,4685981958661032509487),(1399,8892402629996791210129),(1400,33852284393686771224117264),(1401,33853465129440271045066768),(1402,292768064733552672),(1403,2576143337577404545406726624821264),(1404,103366375145524),(1405,1148550411634614491),(1406,314474551308673998739841744921),(1407,3837386676580274069545),(1408,4058752127208774164559),(1409,68725651152941),(1410,68725651284027),(1411,468430992672219143),(1412,9408974517205159870566),(1413,22542136057861),(1414,3837386691975785865248),(1415,67706967008232606685118516),(1416,237713202851774116047855476780),(1417,1148550411634475184),(1418,14610393316862055751712),(1419,1139516820879081524),(1420,787368252881775604444546121774),(1421,1148549861811642583),(1422,4612194960922965811241),(1423,69825297129531),(1424,1148550411634589886),(1425,130857387614409),(1426,1148550411634532553),(1427,103908211408928),(1428,3837283095438648746009),(1429,572024229395554336),(1430,572025876515348512),(1431,40134926139417),(1432,30240126607365),(1433,1480776851709827138538265917972498),(1434,247727118711201797),(1435,35737685041184),(1436,105011884277854),(1437,8191322758106854899847),(1438,69826370846779),(1439,69822218338743175975985174),(1440,1148557009375043636),(1441,855784546460942375),(1442,110621398472192531379150926),(1443,508966138500735024),(1444,2576175538527343797788370534998086),(1445,68725651497020),(1446,1819489987478298665),(1447,571992890025566240),(1448,15435898921),(1449,77078245336349749439611014),(1450,4648863265240792809516),(1451,1148548762098712766),(1452,117108257234996),(1453,68725584339012),(1454,1139540462862303419),(1455,1148550411030372524),(1456,1040455772226904199),(1457,1148550411634450625),(1459,139104395690171),(1460,9408970011955728621740),(1461,1824027674583752780),(1462,1135039060915486825),(1463,16106987593),(1464,131954817818709),(1465,563017030140862524),(1466,563003286044188704),(1467,68725987065888),(1468,132504104681649),(1469,68725852823612),(1470,137999716352052),(1471,999917328870326343),(1472,67103315556994605969236006),(1473,9297978721614351212598),(1474,436895898267099168),(1475,3837386668332997222436),(1476,117661972824128),(1477,9408979020254428250318),(1478,126452360945775),(1479,1148557009375371469),(1480,14631403599),(1481,3837359659931050475552),(1482,314474553079813667132507897902),(1483,4021858611570007154696),(1484,127007083233413),(1485,463906499438460975),(1486,1139543210030760100),(1487,2089231806845254059076751080964100),(1488,468430992672694351),(1489,69827377619015),(1490,9408978992213727191092),(1491,5172564151737207253092909745405990),(1492,563017030878896181),(1493,436900845800595473),(1494,69827377635407),(1495,12684025909),(1496,53332622876737),(1497,468430990793498671),(1498,1148555909729673388),(1499,1035950524204638342),(1500,9408911450314413629510),(1501,132504910110884),(1502,1148550411634352305),(1503,13154680941),(1504,515043812170947292655898738823),(1505,8522967780235223162905),(1506,414377900197355526),(1507,508963389319012425),(1508,572019281996005438),(1509,631421964071223004235155488940),(1510,14295441480),(1511,3837386660635610390535),(1512,123315045791160495952724012),(1513,122106193817057960648998944),(1514,360328107062009881),(1515,117109934825524),(1516,131954818482281),(1517,68725986951193),(1518,15839584420),(1519,15839584452),(1520,116009483796532),(1521,563012082338439193),(1522,9408979020803647135957),(1523,314470925601283958557255327788),(1524,1842020078028251140),(1525,232759931426677612220204130308),(1526,161084493905996),(1527,1148539963052540076),(1528,562985691710447648),(1529,138544975421525),(1530,9408979015305484943553),(1531,468430990793383983),(1532,563000535318634528),(1533,6376087637),(1534,137454457340082),(1535,4649011904371877355596),(1536,6509764630),(1537,53330676228118),(1538,2576088874563385199977861585756204),(1539,1148550411030347951),(1540,1148544913740783817),(1541,103365435621428),(1542,1148555360108077278),(1543,2292179711696996158189207577559084),(1544,1148550411231813822),(1545,1148555909863686345),(1546,124258303909940),(1547,2140029502325107499012),(1548,127007888842916),(1549,129756667912356),(1550,139102986543292),(1551,139103322087612),(1552,572025878461554743),(1553,4686022496006085025847),(1554,139104396001444),(1555,40133852315665),(1556,4686035998007800373303),(1557,4362526773),(1558,35738289143833),(1559,572025879736934462),(1560,1085497266528592041),(1561,10201341985),(1562,968358592548855860),(1563,9408965510005704491183),(1564,3837386676580475330592),(1565,571992890830938160),(1566,140201759989950),(1567,563017031214440493),(1568,571992890495352854),(1569,571992890495377430),(1570,4169459613796873543697),(1571,4169459613797343305769),(1572,83017289097269),(1573,1148550410023805104),(1574,563017030140936269),(1575,53330676531260),(1576,309518862880592093428566048812),(1577,1751935993403334700),(1578,6571810230749138825169523169632326),(1579,752158319288533062),(1580,1148524020133838998),(1581,84023517686049007905202200),(1582,4612194969170645196841),(1583,959364588171894836),(1584,508960090381541455),(1585,2576175538829759720132764454305838),(1586,1035927981531652233),(1587,423386197419933718),(1588,1144046262788145329),(1589,139104396042404),(1590,1008928926910283980),(1591,38386715538020300621275180),(1592,3837283095438514397189),(1593,76473450461716898882527400),(1594,40135865606151),(1595,37783433377475084505653318),(1596,83569393803297),(1597,563003285440069692),(1598,110016271317448633482649637),(1599,1148557009173799084),(1600,423386197889835033),(1601,3394583758416736870425),(1602,1085497266528706735),(1603,127008023060646),(1604,9408979025751650787521),(1605,88859811125186252303917062),(1606,563000534513369133),(1607,131957436235919),(1609,69825297096763),(1610,4685981960860726730799),(1611,15838257189),(1612,4685936913316292403225),(1613,4685909895568832258101),(1614,4169459609948582707241),(1615,22542136057873),(1616,959367336950964276),(1617,106115422822452),(1618,1148557009375518910),(1619,14295203927),(1620,2089231806845254059076751081005060),(1621,76473781971626089083576337),(1622,132506654711860),(1623,97926828689898649003040838),(1624,1130525566690705558),(1625,77077802650529023699435670),(1626,1148550412037243073),(1627,572025879535558743),(1628,999917328870719511),(1629,140202632503486),(1630,1677860872),(1631,122606351818844),(1632,53331213230105),(1633,6235720156976914792583),(1634,1135023662652203101),(1635,990909030104375444),(1636,423386197419933721),(1637,436884902009765913),(1638,2576175541549842782730036271595564),(1639,1148557009375207613),(1640,1139543209829204020),(1641,900782054391398432),(1642,1148557009173881015),(1643,1139543211977056432),(1644,140202632265851),(1645,30239321432071),(1646,139101979844796),(1647,40134926082070),(1648,391853303446970393),(1649,13429734148748377497644),(1650,47833453633555),(1651,463918595274121235),(1652,14362312789),(1654,468430989786751023),(1655,4058752127208774099017),(1656,47832447000584),(1657,140204578554060),(1658,1139543201506893861),(1659,6644531285),(1660,1035932929870848134),(1661,4685936895723972141081),(1662,4685941425712012869679),(1663,14646962521644095184919),(1664,4649011904371877331020),(1665,1148538315932745878),(1666,47832447107091),(1667,563017029335531597),(1668,88255421988844984502124548),(1669,1747425245675167748),(1670,255033179546553311831286497284),(1671,9664471073),(1672,139652338819167),(1673,40133852315653),(1674,309519165997522238921828179974),(1675,9408852905719624155286),(1676,508963937866604583),(1677,307043285955930541509908742220),(1678,84023517582450822507331602),(1679,38388006967750141697253431),(1680,3763527634444456624153),(1681,508963937866588197),(1682,38386900045993434027507756),(1683,4027015221),(1684,2292167330482734923580456246067206),(1685,1022438075987951764),(1686,53332018651161),(1687,436901396831920160),(1688,122602056753184),(1689,7896165820435117293640),(1690,64684910555972235048960032),(1691,1071983717189468310),(1692,130857387352233),(1693,17531416839961858464342022),(1694,77077839584549018143350918),(1695,4169459613798484222000),(1696,1819489987276906528),(1697,3837359664329499680836),(1698,68725987065921),(1699,9408924951215208538164),(1700,4058752127205888040982),(1701,140204712665279),(1702,139104395854000),(1703,1139543211977023664),(1704,9335115473968623616188),(1705,9408924968811555643564),(1706,959366781020323864),(1707,4686022496006420889679),(1708,46733271146501),(1709,1040455773166289031),(1710,69827377856565),(1711,1035927981732978822),(1712,1736791),(1713,11073986613),(1714,100615582687284),(1715,9408965508355497320620),(1716,27203967239142594794635270),(1717,4827785482275393497908434744713224),(1718,139652339761278),(1719,9371909829592087273534),(1720,963883583378350217),(1721,1753300),(1722,132504305901620),(1723,463904850171043881),(1724,53332018855968),(1725,53332018855953),(1726,79171347513424),(1727,37782363340203724858834988),(1728,1843272),(1729,463901001410486280),(1730,126458200227942),(1731,9408924967160811806772),(1732,140203706245335),(1733,3210048751038498021398),(1734,51682885427219),(1735,59927410679853),(1736,572008833883758630),(1737,391851654649405465),(1738,252558206272996199300352745478),(1739,38387232159450402621153321),(1740,69827377405997),(1741,31131795439656287464644612),(1742,436884902143983641),(1743,38387232159441056772317225),(1744,563003286044237856),(1745,222105711386670),(1746,68726725238869),(1747,968378385771577497),(1748,463904850170945558),(1749,3837251556495415607321),(1750,1035941177416278183),(1751,34156250045217882449068076),(1752,69827377856572),(1753,4686036006804967137335),(1754,162179173105668),(1755,21104030014086741649686830087330144260),(1756,17531453733450004876681220),(1757,4686022496006152257583),(1758,30238717452307),(1759,68723436593188),(1760,34088820334630),(1761,572024229798355023),(1762,8389091381),(1763,1139531666635210940),(1764,69826370871355),(1765,27808467073952805745115140),(1766,3837283095438514528281),(1767,3837206520499544596488),(1768,4685981958108189401125),(1769,508942496182009897),(1770,68726725271643),(1771,35737685041177),(1772,68726724976693),(1775,37783433377475084505653256),(1776,563012080190865453),(1777,4169459613797343174701),(1778,508967238012370989),(1779,100616455241780),(1780,68725987065881),(1781,77077913330979720786182196),(1782,222105442885678),(1783,103366375317556),(1784,959370086669557812),(1785,30829748429675369062522886),(1786,105007723020320),(1787,4648867771589668995111),(1788,4612235519711716900941),(1789,1819524072808636460),(1790,508960090381033489),(1791,35737685041193),(1792,279807698175818433819364941838),(1793,38388006891177951707627582),(1794,554003234286264358),(1795,4686036001855554265096),(1796,31435871762645741338026025),(1797,1787959290313637892),(1798,468430992672546863),(1799,50583239729157),(1800,4169432579004164341805),(1801,53332018733109),(1802,10773146266165894774788),(1803,47831507476487),(1804,62127306252305),(1805,508963938873499696),(1807,4899151889),(1808,9408924975957911527607),(1809,38385424153325907137044505),(1810,40136536825881),(1811,4686036006805437251688),(1812,68725584339004),(1813,140203907670214),(1814,508960088569397265),(1815,727940178934492589958258294790),(1816,98417969037364),(1817,67294276837966923028887300281303449604),(1818,10773191302162571132932),(1819,132504305901737),(1820,1148550411030290604),(1821,139104395952292),(1822,68726724984891),(1823,314466089750377500406322790441),(1824,139103320932406),(1825,572025328839942191),(1826,139103321989174),(1827,8855400972984741339153),(1828,572024230267854903),(1829,132506252427473),(1830,13429792697192867651637),(1831,110016861820450413839032364),(1832,2576168106353119658521862110281760),(1833,3837138962656105013255),(1835,4362510372),(1836,61026586763311),(1837,1148557009979424961),(1838,563009333223759925),(1839,4169324478868675223593),(1840,1139543210366345404),(1841,139104395755684),(1842,1062973770028130356),(1843,1416249785051858071799064795492179242675150872),(1844,68726725287996),(1845,1135024760351801397),(1846,1135007169977425956),(1847,30240126869509),(1848,4058752127206894723113),(1849,563000536124137532),(1850,572024230469156911),(1851,68726725247027),(1852,1139543211641438261),(1854,1819489987679658030),(1855,8892294526561693524102),(1856,1148557008100139191),(1857,2231322579063310783879495375011844),(1858,140203907670182),(1859,563000534983155748),(1860,69827377856609),(1861,3557138473),(1862,14905541203348301398060),(1863,45944494316609227370790936),(1864,37480722203630075017469996),(1866,139101174472756),(1868,47834460512281),(1872,15502729255),(1875,140195182403647),(1876,8522967772538641825847),(1877,9408979020254427988142),(1878,35736879570961),(1879,1148557007831810236),(1881,5704925261),(1885,13422633001),(1886,553978492522766369),(1889,1148557008704118973),(1890,19647295310230786880356356),(1893,127005875380399),(1895,869295345343234214),(1897,140204712763580),(1900,1148557007093506231),(1903,76473450484245341910048944),(1905,307043285919005528165165137964),(1907,11073413173),(1910,14905478154053499658272),(1911,140203236188335),(1913,3837251556495415623687),(1914,53330676514864),(1915,131404123218092),(1916,1071983720075501775),(1917,46733808082977),(1921,1148557009375469774),(1922,40134322102289),(1924,1139540463332327612),(1925,314470926228392185669124931588),(1926,4169459613796068098093),(1927,51130982113313),(1929,29140413915141),(1930,572010483352567863),(1931,463901001746030614),(1932,1837530776884461600),(1933,15101239368),(1938,119860794851527),(1939,1148557008704340161),(1940,124807321936022),(1942,508967238280806473),(1943,12885696545),(1944,436884902144081945),(1947,1040455768535539844),(1950,69825095983126),(1951,571987392802971689),(1952,14295441504),(1955,53332152868889),(1959,109960827248721),(1965,572010484829044787),(1966,139104396009660),(1976,631406847849362325410199158806),(1979,1035911484024823841),(1981,53331481927712),(1982,571992889958408224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c3bb8ad30645 0x171c2a787850f02 0xf2425881c90eae 0x2bc1ba8e370e2e) (w 0x1e1a0e4c56300a2 0x11020e4c1c90e2e 0x3b9c2e3424788da 0x2be0e480af118e)) (q (w 0x2d7c43b83051335 0x225431a84cb099e 0x17f42d884748393 0x1e1413089010b1e) (w 0xf2403284a30f0e 0xc8e4558774860b 0xc8c3dd81c907b1 0xf2418285f71896))) (q (q (w 0xdd471b84d5015e 0x1674618430584c2 0xa32182c065060a 0x398c028815b03fe) (w 0x19425183750b3a 0x93445383ca83ff 0x70e30185f90386 0xc8e3dd83790f59)) (q (w 0x225479480e51801 0x2f7c2ae81c30646 0x38dc05780650aaa 0xf240ff853706ea) (w 0x190c3c241c3860a 0xde626a83238c42 0x154430f82690515 0x163c241815b06f2)))) (q (q (q (w 0x14ea1bcc1ff0386 0x22c6b385050e3a 0x7241ec840b0b9e 0x14ea1e1c61309aa) (w 0x128c1e18d111306 0x39743d643c389aa 0x306446383c30f76 0x70c2c7859f06f2)) (q (w 0x38dc29b830503fe 0x2bc1e4806506ea 0x173c33841c389aa 0x184c44a81c907b2) (w 0x1e1426a89010f0e 0x15742c785a10eea 0xdd45dd8e63118e 0x163c4e941ff815e))) (q (q (w 0x7c1e584170bf2 0x70c032837502f2 0xc160ff878709aa 0x250c5fe82ad12ad) (w 0xeac2668e6b0a9e 0xf243c3830507b2 0x7c1e58e7f0906 0x24251806506ea)) (q (w 0xab60e181ff02f2 0x19dc30b89ff0565 0x7241ec8417082a 0xf2c73f82ad112a) (w 0xdd40bc8009003e 0x7fc25880650946 0x7c430141c38386 0x1940e185a10393))))) (q (q (q (q (w 0x395c35d41c383fe 0x11e41d681c305fa 0x7fc0ad84a30bca 0x283a0e1c0af0eea) (w 0x24042c785f90b62 0x7c63c3878509aa 0x7c40ffc0510ef9 0x7c61e480650946)) (q (w 0x120c26a83230509 0x1940f882170386 0x19243c242858b1e 0xa142a8829b05a6) (w 0x7c403282170912 0xa162c784d50386 0x135432482eb0eed 0xf842838950855b))) (q (q (w 0x14fc29d8bf9161a 0x1dc43c08c790b06 0xab43bb84d50a96 0xa142aa87850bca) (w 0x128c06083750efa 0x49c2588489013a 0xf240e183ad0bca 0x1dd403281f1042e)) (q (w 0x2bc3ba41c3815e 0x2edc2e78b56815f 0x16840e4855c83e3 0x2f020e4c06506ea) (w 0x1241e542178e52 0x9340c9807d0452 0x231c0ef81790ba2 0xdd410b861b04fa)))) (q (q (q (w 0x2bc0e4889500ca 0x225444981788093 0x12438280af0392 0xeaa114c4b10946) (w 0x3ca446341f183e2 0x12c402487050452 0x2bc0e488950946 0x231c0f883ca8093)) (q (w 0x1240048029003a 0x225403284a306ea 0x165a024c0af0392 0x2bc0e480490a9e) (w 0x2ddc3b64049890a 0xe047ad828a8393 0x4640e441f19cd6 0xf2c35480531a1e))) (q (q (w 0x12c4735850d03e2 0x16740ad84a300ca 0x5e41e480490f0e 0xa41ba85550b42) (w 0x10447354029918e 0x70c0ad84a30792 0x3ca20bcc0290aa2 0x199c417830d01ca)) (q (w 0xa2c30481790a1a 0x1e1c0ad8029015e 0x1e12014c3c90092 0xa473180499372) (w 0x1b2a014c3c906ea 0xbbc1e982ff1ce2 0x36c42c184d909d2 0x1fac3c88dd91202)))))) (q (q (q (q (q (w 0x359c3c388e90fde 0xf2c1c08bb7082e 0xfe41cb8009003e 0x5c42c7859d0b42) (w 0x185422e88c9048e 0x331c463855511f6 0x128c1ba80291a56 0x2bc0e183c900ca)) (q (w 0x1f2c75687528053 0x16c453f876d0f32 0x37c03b803f083a 0xc3444a83cb0f0e) (w 0x167400782170732 0x23ec60a846f1192 0x34ac663809d0aaa 0x70c03284ad0962))) (q (q (w 0x179409383751aea 0x2bc0148277075a 0xa4478440778946 0xdd42ce8e630aaa) (w 0x27603b80290386 0x225406fcd6f0f0d 0x163c7444179861a 0x5e410b887c8387)) (q (w 0x9dc1ba8d7500ca 0xa41e480770946 0xa604e8785015e 0x2032032cc8511c1) (w 0x27ac24a40779402 0x27628585b5071a 0xa2a057cbed02c5 0x4c20bcc1af1b36)))) (q (q (q (w 0x2f4c1a541318a1a 0x79c5968e508393 0x4dc1a784e909b2 0xb9445b8ba90296) (w 0x14246d041e78c46 0x2dac4468aaa83e3 0x1c7c39189510d0a 0x7bc32085991536)) (q (w 0xa1c0f685f0842f 0x34ea114c2e10476 0x7bc1a44247807a 0x85a11dc23b0be2) (w 0x13944808c4d0576 0x85e311880f16e6 0xa1643a8d7f1695 0x1c82143cdb10b26))) (q (q (w 0x10c44244291831e 0xbfe1fe8bd0855b 0x17ba182c4311e59 0x56c47943238846) (w 0xde62aa855706ca 0x16cc6dd8d191c09 0xe6657a834a872f 0xeae41c860f1321)) (q (w 0x13945a4838b1789 0x20721e1c5810a1e 0x199436086050dde 0x81470243c9967a) (w 0x378c70d43cb95d6 0x170453f440b87fa 0x11cc082849e8823 0x11841b38bec8883))))) (q (q (q (q (w 0x11f4240801902c6 0xe4418446f8d06 0xd9c240447591e2 0x34b46378c5a8907) (w 0x121623086d50d36 0x125624083dd06a5 0x13fc27b8b911789 0x3c9424f44cb89aa)) (q (w 0x152430a863107da 0x11f426a88810cb2 0xaa415180e50c1e 0xfb674a800b0eba) (w 0x223a266c58d1de5 0x1adc38644cf89fe 0xb43ab45378efa 0x19a42638514805b))) (q (q (w 0x185465c44c78cca 0xb4c0338655022a 0x111420782890e7e 0x320a2a5c51f0a92) (w 0xfe4135854b09aa 0x152e28e86b7005a 0x4e40ab8f050e7d 0x6c3bc802d0a96)) (q (w 0x152e3178c88805b 0x30a2a8c4f71055 0x1962141c4d30506 0x165e27f85a3175e) (w 0x165c016855107b1 0x165e5d78c1e8aa3 0x165c1ec84f70d15 0x1dea016c02d175e)))) (q (q (q (w 0x1adc51e859796b2 0x17de01684a902aa 0x371a2fcc4131df1 0x3a5414a461f9d2a) (w 0xa6a345c27b0ccf 0x46409646a982da 0x151437546b791aa 0x10721a3c02d068e)) (q (w 0x38cc364441d8b62 0x896112833a8d77 0x13545e281830999 0xd1c3b8851d07f2) (w 0x2f140c183ec8dd7 0x13542fb802d1906 0x1dc428e85410a8a 0x8ac1af830d068e))) (q (q (w 0xfe474a85450dd6 0xf6400d8779005a 0x1ada1f6c4ff09ee 0x18c430f44f782ae) (w 0x13fe01683ed1102 0x17dc00d813909ed 0x26227bc3470ee2 0x1114207812d1972)) (q (w 0x6c2fb84f70a92 0xb41f688810c2a 0x147c1a387710b1a 0x3a541f6887309fe) (w 0x29bc2fa4099805a 0x147c2a4841f088a 0xf645ec878309ee 0x163c04c859d0b52))))))) (q (q (q (q (q (q (w 0xfb444086590c62 0x3a5400d83470ee2 0x3aaa00dc0cb005a 0x31fc44a85db0baa) (w 0xc6c54688f0805b 0x20604087708133 0x1dac3fa891f1001 0x280439940cb8f92)) (q (w 0x2e944aa822302ce 0x23846f7412d84ee 0x86610c82b0868f 0x2eb42df85130809) (w 0x101669c877087db 0x25b2222cdef0ee1 0x127415c44f789ca 0x3924303847e893b))) (q (q (w 0x1476073898c89ff 0x249c08a80350d2d 0x7ac35586b50a3a 0xc6c4728e8c806b) (w 0x15166368e5a8a83 0x33122edcb830f61 0x139c3d845f789da 0x1f9c19387f08c3f)) (q (w 0x15cc69e85748d2f 0x1ec450487b28d6b 0xd613580348d6f 0x3dec0308aa71629) (w 0x1dc2375c1190226 0xf5c28146ef8b8e 0x2c3d943d587aa 0x2a5c2ff43d78036)))) (q (q (q (w 0x25c45758b4e8e0b 0x7c437b83d30392 0x536311814d085e 0x1dc20e4c4a50ef9) (w 0x5dc14d41cf839e 0x12a43bf41f181a6 0x1dc238bc77d085f 0xb4c41d471d8e62)) (q (w 0x1e4645080768eb3 0x218a3cccd0718a1 0xfde74a81d507ee 0xa4a404c15b0525) (w 0x29044a0481d84f2 0x13943bd482b8536 0x1f6c4b28754905f 0xb4c27688b71073))) (q (q (w 0xa52424ca3300fe 0x3c3f3827b0eb2 0x22dc169836290b3 0x48442c882f0456) (w 0xa52424c4a51092 0xb4c282849f0c3a 0x20e441788b71552 0x4744248073008a)) (q (w 0x47611584a50242 0x54439f89650ef1 0xb4c3d0411d823a 0x129406687cf12b2) (w 0x29bc039807f001e 0x2a7a417c0b309da 0x14e41c080fd08e6 0x20e62188921001e))))) (q (q (q (q (w 0x182432382d30525 0x6ec151815b04d2 0x21260298205040e 0x1fc41c8ae715e1) (w 0x14c19e80a500e6 0x259457840a59606 0x2166581833d15ce 0x29442c89851af9)) (q (w 0x296091882f1092 0x18f405284a50bed 0x1df42558771023a 0x9ec14b40a58e2e) (w 0x56c417c0cd023b 0xf84142877a9093 0x14fc31381ed07fa 0x343c32386490a76))) (q (q (w 0x1fc16984a509da 0x212400742859466 0x6fc0de817d050a 0x2f82142c77100a6) (w 0x14ec282849f0242 0x13b468780450202 0x6fc0ad828500e6 0x1df405280530ee2)) (q (w 0x12941bf40a58e2e 0x2f742ac859f0042 0x16243c18a350a9e 0x1ec417800e8043) (w 0x863b88021010a 0x9ec23982cf1869 0x28ec048800f1a8e 0x7c2558a350a9e)))) (q (q (q (w 0x2942c487830042 0x8631e87710efa 0x16242c681270f5d 0x22dc169829480f7) (w 0x351c066827b0f7a 0x1294048800f0bb6 0x25943a240858c7a 0x1ee203fc07f0123)) (q (w 0x129404285db1072 0x14c31e87af00fe 0x2284406407f8ee2 0x1fe03f8103010b) (w 0x10c6f380910f5d 0x12ac03f810100e6 0x8638b877d0042 0x254203fc4ab0ef9))) (q (q (w 0x11843bc82ad0842 0x25b41f081ef08fa 0x165c3d085050a72 0x24638b84ed00fe) (w 0x281c24f845d11c5 0x8bc70040a58202 0x102420385950642 0x14e438f86dd0d92)) (q (w 0x19ec00386870c86 0x181c2318a9b0842 0x120423e8bc506d6 0xc43d082f305be) (w 0x1ebc38b84ed067a 0x1df403d8837014a 0x2b3c3ea407b8e2e 0x29624f8381074a)))))) (q (q (q (q (q (w 0x1a7c07b82bd148d 0x404052836b000e 0x1174240810d0062 0x7bc23e84630c16) (w 0x181c323877d001e 0x28d2003c96d08fa 0x12041b2800717be 0x34c03d896d0b1e)) (q (w 0x165c38b84ed019a 0x1e03f87710122 0x2efa03dc4a50ef5 0x2464ba864906ca) (w 0x13940bb829b05a6 0x49407e8101001e 0x26143a840a580f6 0x5447a7853e81fb))) (q (q (w 0x1ec27280a50272 0x1df4010807f000e 0x47c57c40078e2e 0x35ec3a440219d2a) (w 0x1414273853880ff 0x4040928045093e 0x187413d8177001e 0x3f474a86670536)) (q (w 0x50c54d8754814b 0x1fc273853f178a 0x334007803101fa 0x35e2018c71701a6) (w 0x3f401880a50272 0x1df438b80070f0a 0xfac11288ba8063 0x21cc6a8835b0042)))) (q (q (q (w 0x18ec2ce8cd116ce 0x3a5438b852f0062 0x8623c80070f0a 0x121415183670151) (w 0xc142fa8a290cc2 0x2872018c60f0a1e 0x5ec0c1854f1ad2 0x19842d982a30f02)) (q (w 0x118c018895d193a 0x143c284860f0c0e 0x1de43c1877508fa 0x1dc44e185390f0e) (w 0x840a88cd11d2a 0x8638b80070f0a 0x82018c0cd0d15 0x404042871709ce))) (q (q (w 0x3a543be81f1001e 0x8600387850062 0x1cc19d809f0135 0x1df2004c1510012) (w 0x31cc51a407380f6 0x1cc2558021150e 0x1c3c284a50ee2 0xfdc2a240218efa)) (q (w 0x129401081d50c5e 0x14bc3be80070f0a 0x343c29d40078e2e 0x1ce07e853e8043) (w 0x10e40a887010272 0x1ee443878509da 0x1c03d85c71131 0x48c059407f8e2e))))) (q (q (q (q (w 0x1c38b807b00fe 0x171c44c800680f7 0x334398407f800e 0x1fc0418079001e) (w 0x404661407f800e 0xc474a86a9001e 0x27e273877a8137 0x27a052c4e70f9d)) (q (w 0x544039409f89b6 0x12ac04f80a98272 0x1ce687807281fb 0x97c1ac8ca30011) (w 0x34c0078e9500e6 0x28e469f40098062 0x22039c7e70fc6 0x34c00781010e82))) (q (q (w 0xc425580fd0136 0x2a41b14009813e 0xc416984fc8063 0x243c2809f10da) (w 0x1c03d807f0e02 0x82003c7170efa 0x220c4f140098bee 0xc630b82948043)) (q (w 0xcac0ef8a4506b5 0x9e414d803102e6 0x12c43e9407b852a 0x5c12087df00d2) (w 0x1a6003815b0b12 0x2631e80090fbd 0x24687892b1799 0x1d3203fc589002e)))) (q (q (q (w 0x324003406980d2 0x143403f409b8f0a 0x211c0a8878700d2 0x302c14a877104f2) (w 0xa6c003809b0f06 0x3584003406980f6 0x1a6034807f895e 0xc343bf848f1add)) (q (w 0x1e1c13c8b7906b2 0x1ec24784b51be2 0x1c0348cd10f0a 0x1dfc6888b768137) (w 0x26c09c809f891e 0x1e1204dc00700f6 0xc404d80a9946e 0x4e45ba409b80d2))) (q (q (w 0x47e1328d0e81fb 0x77408f8b3906b1 0x3f6311800701fa 0x344407e84b10ef5) (w 0x1ec034809b0efe 0x1ec3c38007091e 0xc603480310152 0x55442382790529)) (q (w 0x12d2018c29b0062 0x11e4003848f00fe 0x1ee2c4801680d3 0x1c3c187010ee2) (w 0x14a431a86708137 0x123c1f785d1180e 0xbec1958c4b000e 0xbd4034809b16f2)))))))) (q (q (q (q (q (q (q (w 0x22034c07f0062 0x141461e84570052 0x174460389e70c02 0xbec1f7832b1a8e) (w 0x1fc0188e950f0a 0xc417a8b7900d2 0x1a65bb877e8013 0x1dfc39f84ed086d)) (q (w 0x54474a87850f06 0x2417d832b06c2 0x1a2004c07f0062 0x1fc74a87850af2) (w 0x19d428282f5154a 0xcac1f78009043a 0x37a004c03105f6 0x123c4f8877f061a))) (q (q (w 0xc474a8785000e 0x1a60a8800900fe 0x3a543c2809f000d 0x1fc03485790012) (w 0x2eb454a40098062 0x10e451040318a26 0x262cb800880d3 0x2203fc57b002d)) (q (w 0x1dc2003c0071412 0x23ac003400980f2 0x26e1788e6880f3 0x180204fc1cb0ee1) (w 0x17243ad8bbd081e 0x279c1ec40a99c56 0x184c60640df831e 0x37a07ec52702fe)))) (q (q (q (w 0x2ef406fc5c91b12 0xcbc39b824e823f 0x302460941218662 0x19c4309811f0152) (w 0x362a090c5c90242 0x15c42b9838102f6 0xaec59e412381de 0x55612e820082a3)) (q (w 0x39d20e5c4071291 0xc0c0df41d59c86 0x375c103802483bb 0x44c1a780330696) (w 0x8620f8c2e30232 0x88c00e88e10326 0x8060b6827714f2 0x86626e84ef1c05))) (q (q (w 0x87607d80cd0671 0x1dfa112c13d0ead 0x12a46b9424198f2 0x8940a2877f095e) (w 0x9961b28b5a849f 0x29fa018c3830061 0x13541a089010bce 0x4e420f8549141a)) (q (w 0xa5606087f2850b 0x2552167c0c10f01 0x225452b886303f2 0x2fc3b842f5855e) (w 0x5a41a68781047e 0x379c406817b061a 0xbd43c3824f1296 0x2fc253836c817f))))) (q (q (q (q (w 0xb3a05fc5e50f0a 0xc340b442f58af6 0x28046f3880d02f6 0x4b609682010f0e) (w 0x3674111830d00ed 0x1dc4558823f05a6 0xbd40608781025a 0x2fc3bf824f04ee)) (q (w 0x1de3c285370f0a 0x2cbc05fc4a70ef1 0x1dc4064877d049e 0x118c484412d8f0a) (w 0x17c0148ab30ef6 0x464089877900aa 0x1dc4127829d165e 0x1e0c096877f0192))) (q (q (w 0x1de203bc78500ee 0x29641a3412d8052 0x21e4100800f020a 0x1e14064877d00ee) (w 0x114444f407784ee 0x1ecc0288354820b 0xbd60308db68403 0x2f1420d8b070229)) (q (w 0x2f1c23183670df6 0x33dc23e848117f6 0x8cc3d443038b0e 0x146416a8e1b080e) (w 0x14f459b870b0d32 0x161c00b84310296 0xd1e54486568677 0x36821aac4751789)))) (q (q (q (w 0x1c3ab436396f6 0x94619882508813 0x2b1a198cb7513c5 0x9dc7674437800e) (w 0x115e239879a8873 0xf2a239c5851c11 0x16ec5ca42098412 0x4de31181368797)) (q (w 0xfb2032c64f00c9 0x9543b8438d871a 0x95e12b877084ab 0x1dc212cc2590ee1) (w 0x92c3b8416782ce 0x97e12f87708497 0x1dc2130c2610ee1 0x9343b8426384c6))) (q (q (w 0x2260448770849b 0x1dc2045c08b0ee1 0x20c3b8408d811a 0x1d603a87708107) (w 0x1dc203ec07d0ee1 0x64c3b8416d82da 0x6560ca87708327 0x1dc20cbc1970ee1)) (q (w 0x66c3b8419d833a 0x5ae0b587708337 0x1dc20b8c1710ee1 0x6643b84087810e) (w 0x71e0e387708333 0x1dc20e2c1c50ee1 0x6ac0d241cd839a 0x69e0d581a6834b)))))) (q (q (q (q (q (w 0x6ae1778b971b61 0x15621f6c58f1ced 0x9840e644b58dde 0x13f60cd857489b7) (w 0x692289c199001d 0x9dc6f8421f843e 0x28657580a08a53 0x14fc1fe8b7b07e1)) (q (w 0x25bc11b85c28a8b 0xe1c637885702be 0x126c640873b0c0e 0x1ae424b80f318ce) (w 0x3cf436a87270df6 0x66c0e240f381de 0x5ac0e2415f84c6 0x7e00f80c684c7))) (q (q (w 0x38d2063c083018d 0x126e356867d04de 0x44c2bac1350f2d 0x15e663a851d0cf6) (w 0x4ce171813303e1 0x1e5c34341f1827a 0x16166dd887485c7 0x165e12c824d03bd)) (q (w 0x3dc355800302c5 0xb5417086890d0a 0x62c144828b1cfa 0x62e13582a3054a) (w 0x28c2152c4e51cb9 0x13437145c38336 0xe9e27e89fd074e 0x11342cf82610c05)))) (q (q (q (w 0xc8e2da83228b8f 0xfe05a803f0161 0x193e33a8bb50ce5 0x8c2333c9bf0f09) (w 0x274444e880f1b8a 0x124c17a468b8c46 0xbd631184b31bbe 0x188c4e88dc51a49)) (q (w 0x1d5c064878505ea 0x124e3bc85e506da 0x1cfc0ab825f06c1 0xc341058435125a) (w 0x124c5758e751b76 0x1dfc37b867f0eee 0x123c2888d1105ea 0x1d5c2f2836d0cb6))) (q (q (w 0x103406487850c46 0x371443a42f58ef2 0x3572249c62313a2 0x227420684930b22) (w 0x179c00c83c08927 0x1a041728ba9051a 0x274436282310836 0xf0458f868a8783)) (q (w 0xf3c79e80f301da 0x227440784670926 0x188c20682f51432 0xdb43ab87850ef2) (w 0x1d8a076c5e50192 0xd5a079c76d00a2 0x286a17ac48f036a 0xadc15a830d0c36))))) (q (q (q (q (w 0xf060cd8b3f01ca 0x1e1425787190efd 0x2dc407680c90ef6 0x371436040ed8bca) (w 0x10360b881c6879f 0x452233c00b0eb9 0xd8201bc0370076 0x1f4007403b865e)) (q (w 0x6742bb4493810e 0x66462c439d873a 0x5c44d740ff81fe 0x83c6f945778a9e) (w 0x1a06215857c8cff 0x1a2e069816d0535 0x27a063c19b018d 0x73234fc1cf1abe))) (q (q (w 0x9d615b82b504ea 0x9f415b819303bd 0x340215bc733112a 0x1bbc47343df87be) (w 0x1ab60cd81cc8d53 0x84236ec27f0f45 0x3ec36e46e38032 0x2d3452e8dc08dbb)) (q (w 0x66c4fd4701846a 0x140612785008e2f 0x71a13ac275013d 0x10420f9c2b103e6) (w 0x140124317862e 0x1f1408f87f2800b 0x69a08fc7f50ff2 0x9743cf88fd0096)))) (q (q (q (w 0xd6c128826116f2 0x64c21c41a7865e 0x30da208c2fb07de 0x3b4c32888e107d6) (w 0x36221f5c62f0b46 0xfac47083d90ba2 0x6843e0443994fa 0xb4c26a84f90b47)) (q (w 0x1e3c21c8ccf1082 0xf645c785a28ca3 0x210416984d50ca2 0x1e3c21c8ccf14fa) (w 0xf161e28d028b47 0x32d2328c1670655 0x2602398c3d90a4a 0x17241ce473786d6))) (q (q (w 0x77c0b381ce873b 0xa6a021c1950086 0x94239dc35b0ca2 0x46c15b43098612) (w 0x1d060fb81ce8237 0x3b7c4398e610971 0x2e7231dc63b0b3a 0xb4c0ad8d5119ba)) (q (w 0x139c2ce81a10d06 0xa43ed474d88f2 0x185c24486548ea3 0x122674a829b0526) (w 0x20ca32ac1970d4d 0xa7c4d38525121a 0x29ec5fa46a78d2a 0x13543ca8bc48ee3))))))) (q (q (q (q (q (q (w 0x6144b5479b91a6 0x1e8653e8f028f3f 0x15546128cd712f5 0x20a416386130b2e) (w 0x1eda163c59d10e6 0x182c58347a38016 0x11f45e28cdf0f53 0x20ce0d082ed08de)) (q (w 0x20de00d800b0f5d 0x1f0400d800b0f61 0x29ec36988d29073 0xd9445248478a42) (w 0x21264398e7905a6 0x3092419c5811065 0x1bbc03288579eba 0x11f43d48bc490b3))) (q (q (w 0x1674060816e8f53 0x168412c860290c7 0x21b6377855c84b3 0x2da2439c8b50b3e) (w 0x172458988779232 0x7600e808e90f3 0x25da047c1570775 0xf642eb81df02d6)) (q (w 0x19cc65d86750c6e 0x55c12d43bb8a9e 0x5d41bd8a8884b7 0x150c1b041758b5a) (w 0x9f40ef867304aa 0xcbc2e184590c2e 0x2294169815484fb 0x16842ae8365004e)))) (q (q (q (w 0x19ca1bdc7b102d6 0x11662908c1119e6 0x16c407288271a2d 0x1a4c3cf82a90702) (w 0x71a2a1c521030a 0x169c2ff40438086 0x1db447587628b5b 0x41c3948d168bff)) (q (w 0x185c6a98175001e 0x148450184570c2a 0x4a41978c1107b2 0x11947898bea8253) (w 0x111222bc8070c1e 0x2f5c50046158822 0x2d7c4e487308e53 0x9846258a530a42))) (q (q (w 0x1d7464f87448e63 0x1ee430f814e900f 0x209e3da87ad0f5e 0x22062d5816b0aad) (w 0x220e0048083001d 0x7e60fa81f9039d 0x2552443c27f1105 0x34c289488d82ce)) (q (w 0x34e10e83391bce 0x1d5a19cc6871dd9 0xcea289cc790226 0x2e143c1892b17f6) (w 0x1f5c65580708677 0xcc24d868f0676 0x144c3ab81191222 0x1dec63c862f0c7a))))) (q (q (q (q (w 0x379a038c7770f26 0x2232083c199020e 0x5144eb43018602 0x764755830d0eee) (w 0x1dfc3ba8103056e 0x2fcc29f433b9356 0x126e3bc87830862 0x1dec289ca690f09)) (q (w 0xcee3bf833b0eee 0x1112295c52b0f81 0xcec413868f94ae 0x1dd408180d2904f) (w 0x5c3d940d38676 0x34d43f6433b8f62 0x1dfc3bd801709ca 0x1e14069852b049e))) (q (q (w 0x126a069c793104e 0x1c43bb877b18f2 0x2232038c0d30efe 0x14142a28bef05a6) (w 0x9dc3c284e50a76 0x1ddc347877b049e 0x1fdc3ac844481a7 0x1c434780d30fbe)) (q (w 0x2e6c0c540718eea 0x79470840d384d6 0x126e37781c48317 0x15f432c830f164d) (w 0x101c20585ef0b1e 0x14fc26084d50a32 0x5c5c2892b02a6 0x196c205c1450862)))) (q (q (q (w 0x209e3c187850f26 0x209c3c184e5029d 0x1ddc038877b0ef2 0x2af419c40718efe) (w 0x7ac2bc86aa829f 0x37941f3857c83d7 0xc4c33b85b10bde 0xce6282830d061e)) (q (w 0x139429d82eb0a89 0x514038865f0f0a 0x15e659b8ca880e3 0x1c63bb80710ef5) (w 0x1a0c27b89370901 0x1c43bf465f89ca 0x2824254877c80e3 0x1df2446c071104f))) (q (q (w 0xc34350488f9412 0x224e3dd875d055e 0xc3411285ab13dd 0x18bc41682af005a) (w 0xb40f8876c805b 0x30ac038888d1126 0xb40f88764805b 0x393a016c88d1412)) (q (w 0x1acc3638725178e 0x7b430681630d56 0x18fc144828d09de 0x38a46ac8913109a) (w 0x16f42f945ab85ca 0x1b1c34284230466 0xa340f681630d56 0x1fec4098713109a)))))) (q (q (q (q (q (w 0x35642d582e51c52 0xb63c9802d05ca 0xfe441984d511a5 0x16ae3e38521105a) (w 0x18344e88bc7015d 0x38a4144828d0c12 0xc7a057c8131ab2 0x190467b431f95be)) (q (w 0x15a22decbc70646 0x8145fb83af120a 0x35fc6d78c0f0bde 0x16f423784dd0c82) (w 0x204c6e280af05de 0x1f243af85ab0f96 0x22340168b890f8e 0x1f42016c79300e2))) (q (q (w 0x1d82057ca090952 0xc343df80af0d42 0x28243e887d9055e 0xb6038802d11d6) (w 0xfe42d8879b0eb9 0x1db4416878d0d1e 0xc3461640af8a42 0x1e4c0578785055e)) (q (w 0x4f424a85ee840b 0x16c432984d50b1e 0x20b43c6883f07f2 0x11143dd43af8c5e) (w 0x1e5426543af875e 0x16ae3c6883f0b62 0xb4c05783af0f0a 0x2be3c984a9040a)))) (q (q (q (w 0x200434785ab0f71 0x12a410282d3015e 0x28243be87810f26 0x20ea016c02d00e2) (w 0xb601680af85d6 0x13cc63a85bd1789 0x1de40168776840b 0xebe6fa82b2805b)) (q (w 0x2942016c02d0ef5 0x24cc46945ab82f6 0x1c401685210f0a 0x16943698658805b) (w 0xb24269407194fa 0x1c42e883d903be 0xabc3c68a7d099e 0xb26169878500e3))) (q (q (w 0xb2163c6d3058d 0x1df401682eb1076 0x34ea016c77b1412 0xb43bb44cf841e) (w 0x177c1108da6805b 0x1dd476c8cd5065e 0x34a2269c02d0f0a 0x118c230848114ca)) (q (w 0x1e0c48484e70c16 0x1c3c9826b0efe 0x1e0401684d30ef2 0x34c2269c02d00f2) (w 0x1d5c3c28e81027e 0xb43ba877f0b4b 0x34b43bf463f89a6 0x18fe269863f0eae))))) (q (q (q (q (w 0x1e0c27283030559 0x1e043ab877f0ef2 0x20ea156c63f09a6 0x168c3c24205840a) (w 0xb4156833d0607 0xab403c802c855b 0x119c3b64079897a 0x119e2a587ba855b)) (q (w 0x196c19282af0f09 0x185423344d391d6 0x4442de87a888cf 0x19c41d84f30276) (w 0x1edc3ae87b90e8a 0x134c04784670c2a 0x205a088c4a90f26 0x3c3c24041eb83d6))) (q (q (w 0x134e00d878488cf 0xbec323832b19b1 0x1bbc415854b85a6 0x44426989bf09e6) (w 0x1de401680790a42 0x1c666780708223 0xdec19785c708b1 0x1e4088852116be)) (q (w 0x4440388667005a 0x712038c02d00f2 0x1cec5388cf9003a 0xbec0b3808f06b6) (w 0xb413080071b0e 0x14840888b5f00e2 0x763bd802d00f2 0xb63718b311539)))) (q (q (q (w 0x136427486410c95 0x7600e8d7280e3 0x323455b40798956 0x168c3e5411184d6) (w 0x17cc1fd88f886f7 0xfee5aa833f1872 0xfec71686911dd9 0xa2423f84d71b5e)) (q (w 0x2acc13784630f2e 0x2cdc56c89110066 0x1e0c38981130232 0x196c12087810eae) (w 0x743bb848f075a 0x38d21fdc77f00f2 0x1e5c23f84e30492 0xcc559826f08c6))) (q (q (w 0x197c1bd44599222 0xfec3bf8e1306f7 0x29a41d5876c87f7 0x134e0a581328757) (w 0x2da1d5c9d90756 0xfec3bf83ab06f6 0x9ac71a40b780f2 0x2cd4089851d0d56)) (q (w 0xdee3bb87570296 0x1dfa1d5ccff0225 0x2de03c80b706f6 0x7b41b780ad02c5) (w 0x356414688a509de 0x7b61728913109a 0x2da1bdc8eb0ed9 0x223c3bd801d094e))))))))) (q (q (q (q (q (q (q (q (w 0x111c5aa40b78ef6 0x23821fdcdc50512 0x280415882230326 0x9dc1808733112a) (w 0x1e1405b87750603 0x111e1fe8494816f 0x2de3bb80af016d 0x2dc03c8d2d0ead)) (q (w 0x12ac3ab40b78efe 0x135e253801c892b 0x36945a3845b0be9 0x15741b2848088b7) (w 0x7e42d745a38b1e 0x12d42ab8373078e 0x25cc47143738dde 0x135c05b45bd89ca))) (q (q (w 0xd5c2bd87ec816f 0xbac04844d7864e 0x18fe12681ce8b8f 0x2de3bd80b7111d) (w 0x13e04f804f0d3d 0x19c412582210399 0x19063178d4b1d56 0x1e0c03f80790ef9)) (q (w 0x19044dc87fc80f3 0x7403c87f3011a 0x3aba03cc827016e 0x2ba2325c6951636) (w 0x1b8c305816314ca 0x17dc240847d0f2e 0x84416981e90c96 0x15ec3ba826b102e)))) (q (q (q (w 0x1eda329c0b70f06 0x1e432987691a5a 0xb4c32587f680f3 0x1e43da881711d6) (w 0x194e1658079816e 0x135c4db89930fd5 0x1e43c186530af6 0x1fcc03f87e889af)) (q (w 0x1e63c1807909ae 0x135e50484a70ef9 0x56203cc01d00f2 0x12ac1a886410116) (w 0x163c27b878486a3 0x56c24083650aba 0x1fda320c5f70d06 0x1e41a8864111d6))) (q (q (w 0x74253801d016e 0x3a543254079911e 0x97c04581ce86a3 0x19064e28e8e8117) (w 0x19046fe8d2d0e89 0x168c4b646418bee 0x22c32087f709e6 0x743c186ef06a2)) (q (w 0x185405b8079000e 0x7425380b700f2 0x44a03cc77b111e 0x219a045c289063a) (w 0x12ac3ae431d827e 0xf1c2ae4641803a 0x2d7c0b585a1039e 0x312c22583d90a4a))))) (q (q (q (q (w 0x31241e243c784c2 0x2d7c3398259061a 0x112c1ec85250c6a 0x19041e2c2611896) (w 0x223c05b8079003a 0x14fc223853a8897 0x111e3da861f027e 0x73c0e3807d0351)) (q (w 0x111a03ec26104a2 0x2dc03c801d078a 0x3a6435b41a98896 0x6a622581a90efa) (w 0x2340e781f70235 0x46e130832f06c2 0x141420f825916bd 0x46c3b3833115ba))) (q (q (w 0x741e3877d0f0a 0xd8409c81a7199e 0x6a403c8261065e 0xb4c09c808b016e) (w 0x6a419781a706c2 0x22e05b807904c2 0x740458731111d 0x22e3bd80b700f2)) (q (w 0x9841ad865100f9 0x1f61d685e5024e 0x1804516845302b1 0x1c05983ef0ba2) (w 0x1e4045826100fa 0x1dda00ec01d016e 0x33a203cc7751856 0x31c13a407d94d2)))) (q (q (q (w 0x153c31c819b0206 0x1e400e87570117 0x740cd890e8167 0x23d430e849c816f) (w 0x3bbc2a78881112a 0x1dda063c19b13f6 0x2ce03c80b3016e 0x1ad451d804d04e9)) (q (w 0x1360cd854f13f6 0x1e600e80790166 0x9a407282a70eb9 0xf640618d030956) (w 0x1d9c534876d1146 0x3c0b88b988167 0xf640ef847111de 0x6742a788a31102))) (q (q (w 0x46205bcc87032e 0x39b401a814b0026 0x2dc0f687bb0fee 0x30240bd84ab0166) (w 0xeb42af854f190e 0x66c64340b38736 0x2dc3e540b38166 0x1f142a7865f1812)) (q (w 0x2ce00e80790166 0x1f6059807d0efd 0x1f2a061c3ab0d89 0x1f43e28a910cbe) (w 0x1e603c84d70166 0x1ab203ec4b91081 0x3ec19988830b2e 0x66c40f8d370562)))))) (q (q (q (q (q (w 0x10c456b40b38b92 0x1494281411b805a 0x3b0c14f8f271da6 0x7403c8785034f) (w 0x6a64758ce911d6 0x17246c480fd07b1 0x5fc19283ba81fb 0x223c290865b0a9e)) (q (w 0x7b600e80790352 0x7ac00c84671669 0x7ae3b682110fb2 0x129c0f6801b11d6) (w 0x1e40d4888f0952 0x1dac2c3876080f3 0x153c60480b68353 0xfcc4e7829a816f))) (q (q (w 0x1bbc2ab85591282 0x3043ba41ed8a9e 0x94603c801d03ef 0x9662a786ef1275) (w 0x29f41f58d8907b1 0x77c13c8296853f 0x32b437786551282 0x2b2439c42b18a9e)) (q (w 0x1bbc0bf894111da 0x7425587850a9e 0x12f4128829d00f2 0x2ec4697899c8663) (w 0xcc2199cad909ce 0x2de3c2801d016e 0x32ea198c4e504b1 0x7640ed8525066e)))) (q (q (q (w 0x5fc1f985af07b2 0x153c3778557096a 0x18f414e8079003a 0x1e12128c251016e) (w 0x1e419885c9053e 0x33a43bf801d04a2 0x1dfc03c801d0662 0xa7e4d5878484a3)) (q (w 0x30240ef843b001d 0x1bbc5668b990caa 0xcc61ce854f195a 0x153c06081230f69) (w 0xe7613b85c2866f 0x25041f9885d0535 0x153c37785570ab2 0x7403c82510757))) (q (q (w 0x18f42a78372878b 0x37a05bc3c5016e 0x94405b80df84c2 0x80205bc01d00f2) (w 0xdce3c284091a5a 0x1dcc0fc827b0925 0x155c2ac83f30b5e 0x18f40fcc54f0dde)) (q (w 0x9441ce83c506e6 0xdce05b801d00f2 0xdcc20181f90755 0x2dc1288079003a) (w 0x2de00e82510242 0x2dc42384a703d9 0x2de447801d00f2 0x7405b83310561))))) (q (q (q (q (w 0x273a00ec77b00f2 0x1a042f8407987e6 0x4860c384cc816f 0x19ca0fcce130efd) (w 0xc3407283811962 0x9466bb8f170d26 0xcc61458c970901 0x3aac1108da70b49)) (q (w 0x1ddc3ba832519aa 0x88631e81f90cb6 0x16c42b4860b1211 0x6146bb830d133e) (w 0x1df411087810b12 0x8863c1801d064e 0x1dfc11088eb0f09 0xd321b9c4a90443))) (q (q (w 0x1e14157830d044a 0x8843bb801d047e 0xfec319422586e6 0x1ddc32d82e5163a) (w 0x89600e8583044a 0x4543b08e190e79 0x2a94227439d91aa 0x129c1ce43c582ae)) (q (w 0x3945008c8f078a 0xcbc31b80e30cea 0x88458d85211406 0x1dd400e8373044a) (w 0x160c110852104a2 0x223c3c08783003a 0x69e0d3877681c7 0xb0472f88cd11e1)))) (q (q (q (w 0x2b8a110c2db0862 0x189c5b942258316 0x1e121cec2dd06e7 0x197c0718e13034e) (w 0x108c6b443c58efe 0xf1e2c48b29090e 0x27a466f80e70581 0xf1442380e287df)) (q (w 0x1ec3be88eb0f0a 0x1ec3be40e3803a 0x38e0718782878b 0x93c081888b0565) (w 0x102c3bc42b384ee 0xacc3ba85890cb6 0x38c3c2801d047e 0x1de2159c77f0956))) (q (q (w 0xdac18543fb8956 0x11f424087970c1e 0x374c16b82e7026a 0x1c15987768617) (w 0x80c2be42b381c6 0x163c32b83d50bbe 0xc3433b85b10be2 0x27841a682d305ae)) (q (w 0x8fc0a288671562 0xf56317801d0b12 0x11f45508b811565 0x163c32b84d50f2e) (w 0x15433b85b10be2 0x46416982d7061a 0x2c2c55889e1069a 0x1fcc3b3813d1152))))))) (q (q (q (q (q (q (w 0x8fc159848f07aa 0x156317801d0b12 0xb4c29d84d51839 0x9043bf83d59562) (w 0xacc02a85050e86 0x1dda02ac785003a 0x1e1402a80e306a2 0xd465fd851880ab)) (q (w 0x163c32b84d50a76 0x19d421285b10be2 0xd34169830d10de 0x123c32d8ab115b2) (w 0x18bc00e8589047e 0x1540d382b30482 0x1ddc12083d480ab 0x154282874307ee))) (q (q (w 0x1dfc15980e3003a 0xff41a840558f0a 0x196c4dd853b0a7e 0x1540a284e5091e) (w 0xace0038776834f 0x1d5a0d3c1a701c6 0x14fc216842506a6 0x1540d38c3309ca)) (q (w 0x69e1b28a5e80ab 0x1dda02ac0550efd 0x12a402a4351815e 0xf56195864e86a7) (w 0x1ddc3ab80af00ed 0x1dd41a980e300d2 0x360a1fbc0e303ee 0x10263fe87d900d6)))) (q (q (q (w 0x1e14157830d0a85 0x16243b4875f015e 0x1f1c18580d48817 0xabc18685430faa) (w 0x2bc20440d58b12 0x8143df430b847e 0x35418587cb0f8e 0x27da06ac5890816)) (q (w 0x1484102c1851702 0x35400d87850f02 0x1542c483f706a6 0x35602a84a7003a) (w 0x1f2a185c2791289 0x1d5c42383511c4a 0x741a9805501aa 0x1f6405787be86a3))) (q (q (w 0x15406a884706a2 0x3945bf83c686a3 0x4543cb845d08c2 0x1e1427989f719b6) (w 0x39921e3c52100d6 0x12042c783650a9e 0xf1c3ec84f312da 0x14843ab835107aa)) (q (w 0x211c00e83f706a6 0x129c071805501aa 0x2cbc3bc40d580aa 0xd4c06a87570272) (w 0x1e0c02a84a7003a 0x35600e83c500ab 0x15406a8a090fd9 0xb5442240558ef6))))) (q (q (q (q (w 0xa9c1388ae081ab 0xf7c24b40e38552 0x18943468b470c92 0xba461f85930c0e) (w 0xa3c0de4351847e 0xd4e70d8516851f 0x2aba1e2c05f19e1 0xd4c1c9834100d6)) (q (w 0xb046c68ce51c36 0xc3c11f81850306 0xd4452e87110de6 0x11dc343418381de) (w 0x29740c18d05037a 0x8fc1e280ef06a2 0xd441e28a250b12 0xd320c1c0ef0b12))) (q (q (w 0xdbc23f4351849e 0x11fc271836e86a7 0xdbe00184630f2e 0x1f621c9c62b0f09) (w 0x163402a8a35194a 0x2c943c043c7803a 0xb4c42f883e87ab 0x1e140a28aa3069e)) (q (w 0x1df21efc30d0efe 0xfde02a89e30606 0x1dfc53483df87be 0x1ebc59287b68813) (w 0x190c2c7816e8817 0x2b92212c6730c42 0x2b046d28013076e 0x82c28c81b9037a)))) (q (q (q (w 0x26ec29d8b5507fa 0x2c14127853f17f2 0x7402a85e50cb6 0xff61ef848f09ca) (w 0x160c2c682cf0815 0x102400e805507fa 0xff65a8801c859f 0xb3c3ba82cb0182)) (q (w 0x160c14a42cf8812 0xb3e167877e852b 0x2ef4428893d06bd 0x3a459287be8813) (w 0x361c65f8a48885b 0x40c406443b80aa 0x112e47583de888f 0x1dda216c42d0f01))) (q (q (w 0x112c227c7750876 0x1dfc1ef84e5059e 0x14f42038a10859f 0x11fc29683b70762) (w 0x118c3cb834106de 0x1b2c43580250dca 0xcc0dc815d18a6 0xc3c6c18f17030a)) (q (w 0x1e12012ce6f0626 0xec63c0836f994a 0xc3402a801d004a 0x30a1dbc48f059e) (w 0x741db814b1bfe 0x30e1678313061e 0x742c183d5078d 0xfac56443b780aa)))))) (q (q (q (q (q (w 0x1e141e3caa314fa 0x1541db80c307ab 0xb443c440c3861a 0xb9413582a518f6) (w 0xede6298d0a854b 0x139463d85950c91 0x14ec17f853e87bf 0x1c7c1ef83411376)) (q (w 0xc4c1878c530d96 0x3a143c042ff89ca 0xbfc0a28bf887d7 0x179406182ff89ca) (w 0x32a2061c2cf00aa 0x9ac78b802502ba 0x6e40098313061e 0x966c18583030a))) (q (q (w 0x941db81e91de9 0x360c0c281b90026 0x1544f183930b06 0x30c167801d061a) (w 0xb3c02a85e505fe 0x442012c3f70027 0x39bc019886b00d6 0x163408840c38f2e)) (q (w 0xb0449380c3037a 0x9ac1ce879705a2 0x13da061c4e51cde 0x1c94088c4e519c6) (w 0x37dc0dc81650d66 0x1c0c24042d18b7a 0xbfc06182d085ff 0xbcc2de40c389ca)))) (q (q (q (w 0x1202061c0c305a3 0x163427284f715ca 0x1c7c08840c38186 0x540db41118d0a) (w 0x4440be84810032 0x13942de82bb0186 0x179432d848f05a2 0x4c167801d00aa)) (q (w 0x272c3be4013804a 0x253a009c013004b 0x30e323864509de 0x27a2009c0130efd) (w 0x5d43ec8a011686 0x1db430b861311f6 0x38e431a84a907b2 0xabc29086730f76))) (q (q (w 0xc3402a8c11003a 0x446504877d0026 0x5d61a789db0c8d 0x2d5410588090371) (w 0x5d416982e505b2 0x185c088801d0cb6 0x18d41ec844d0c42 0xc3460885210ce6)) (q (w 0x26b2088c0550026 0x11442e4885110ee 0x446088888e82fb 0x1f2c6c083ad0251) (w 0xc82094c0550f76 0x19142cc871f0db2 0x5520dbc3db0bca 0x17fc21b4027804e))))) (q (q (q (q (w 0x36020aac0550ebe 0x6f4254815500d6 0x6dc15d831f0416 0x18d41ec86210cb6) (w 0x17240948c110ce6 0xc3415785210cea 0x44450480550efa 0xa4a088c01d0026)) (q (w 0xb4c172815582e6 0xf643c2844d02ea 0x19cc30b86210c6a 0x304415785211502) (w 0x5d6186877d00aa 0x5563e3825102a9 0x169c4838173004d 0x9741ad402791f6))) (q (q (w 0x7450b82d302aa 0x19d42e486210c2e 0x1df42908a810ce6 0x1e140aac0551412) (w 0x4440ba877d055e 0x44618680131412 0xa443398c131469 0x154608801d0a42)) (q (w 0x36140be87d082eb 0x742c1858d02ea 0x1484540417580aa 0x4440f0877d02fb) (w 0xc340098a0902ea 0x5141a6401380aa 0x6de009877f0223 0x10ec3ba42518eee)))) (q (q (q (w 0x9443bf84e511d6 0x1e02128c1b707ee 0x1e1465283c71aee 0xbac00e801300aa) (w 0xabe12880130692 0x16c41c080e51965 0x6143cf8aff0552 0xaec58486748577)) (q (w 0x35dc1d842cf9546 0x1541ea8055003a 0xe743cb82c085a3 0xf62160c4e511e2) (w 0x173c3098635004e 0x2d7c2a586750ce6 0x1092013c0550f8e 0xbfc16080270b92))) (q (q (w 0x196c15d811f09ca 0x7414e80550bca 0x4c12882af05a2 0x15841da84d0804f) (w 0x6143cf8aff07fe 0x1dda08fc0171b06 0x4e408f87810812 0x139417f853b0a72)) (q (w 0x4c02a85e50cb6 0xf641ed8505003a 0x9c3bf85250a4e 0x4c12882af05a2) (w 0x47e3c78054804f 0xabe3dd832f0f95 0xd4432d83250eed 0x87a15dc0270026)))))))) (q (q (q (q (q (q (w 0x1e0410fce85058a 0xbce181805485a3 0xa7402a820505a1 0x16b2102c01d05e6) (w 0xf641958a6d083e 0x149433687770a72 0x139410285050a4e 0xaec013805505e6)) (q (w 0x5c3be877f036e 0xba408f8784804f 0x9c009834905a6 0x13941778e86823f) (w 0x6de00e815d07ee 0xfdc0db84e5089d 0x6de013811f0efe 0x81600b82f30ef9))) (q (q (w 0x7be32381ef0c85 0x5ec0c283eb00a9 0x13940f786090546 0x47c0138013040a) (w 0x9e3bf81b7003a 0x4c02a82c90691 0x4c1a482eb004e 0x1724094411f8596)) (q (w 0x148402a8aa30cea 0x4a602a87a1055e 0x182c74141b791d6 0x27dc57382ff0f2e) (w 0x78409487c709e6 0x19d42e485b102fa 0x15400b877d0a42 0x4a6013811f003a)))) (q (q (q (w 0x96c1af8139100d 0x4a46c3825d05f6 0x5f400e81b70952 0x5c08f877d0a42) (w 0x1dda094c055004e 0x4a432d8325023e 0x14840aa82ce8253 0x15400e80170efa)) (q (w 0x1e0414e821e82fb 0x4a400e854302fa 0x5c08f877d0026 0x2d44013c055004e) (w 0x1f43ec411f803a 0x163402a8129964a 0x10b4205417d803a 0x742c6858300aa))) (q (q (w 0x1f1c475812684b7 0x742c685830f6e 0x179412d877d13c6 0x1054679425d80aa) (w 0x2c845b18e2b10a2 0x264c3e242af8f5a 0xabe4f182af01d2 0x3a610f80e90eed)) (q (w 0x96c3be801d055e 0x253a12dc25d00aa 0x23c2157ce771a0e 0x47c128801300de) (w 0x167c07e406f80aa 0x3f602a85c902de 0x5ec5ef83ed0545 0x8427283651d0a))))) (q (q (q (q (w 0x1bc07e877d13c6 0x94414e877f023e 0x3882009c01300aa 0x2bec10f87d1087e) (w 0x163408f85c90522 0x28240ba8055003a 0x2102009c013004e 0xf52010caa314ee)) (q (w 0x313a013c05503f2 0x1be3dd878f05a6 0x1bc44a8b410f09 0x1543bf8027061a) (w 0x10845e8402783f2 0xd144dd853f130e 0x1b2c383871f07be 0x139458286c90d0a))) (q (q (w 0x8b411a877f00df 0x7411e80550bca 0x113a013c0270026 0x9c1fb84e511d6) (w 0x9e00b877d0efe 0x114c6a6806f0ff9 0x8f411682350e9e 0x160c51a825d0fe6)) (q (w 0x1542f2801d004e 0x1e12013c0130456 0x35dc18683430042 0x1e0400e801300aa) (w 0x1e1421c878e8043 0x1dfc16580550042 0x2b82010c205004e 0xe741608207054a)))) (q (q (q (w 0x47e2728b031cde 0x2c0c11e822d00dd 0x1794009806f89ca 0xaba0bac01d00aa) (w 0x7e6304860f04e2 0xa8c5708ae306e5 0x2c0c0c28ced03f2 0x196c0ba878109ca)) (q (w 0x7400980550bca 0xff401380210efe 0x1eec70980c08043 0x8402a8b2500fa) (w 0x1f64ee8784804f 0x8402a80270676 0xdba013c3f70efe 0x154010801d043e))) (q (q (w 0xe4a013c027053a 0x1c241ec4175843e 0x22f41ec41f98c6a 0x81628285250a72) (w 0x7e41ec85a107d1 0x3bbc3398635123a 0x13940c782050eea 0x4c11580210b92)) (q (w 0x1bc3be80e900aa 0x179400e8013004e 0x3a602a8021002e 0x8142c789630ce5) (w 0x8ac0c7821f02de 0xa7427280210b92 0x3a432d811f0efa 0x179400e8013004e)))))) (q (q (q (q (q (w 0x9e3bf801700aa 0x1eca074ce0b0d89 0x1f602a817d00fa 0xa74094855f02e9) (w 0x8402a89e300fa 0x1f600e80270b1a 0x1f40108a6903ed 0x2b8a08fc02704b6)) (q (w 0x92094c8f1040e 0x1bc2de812901fa 0x139408f829d1606 0x1542f2865b00fa) (w 0x4c01381b30042 0x152010c77f003a 0x1df43c280210f42 0x9e05780259412))) (q (q (w 0x14843ba8d870eed 0x9c504877d036e 0x552037c0550042 0x1df40128543061a) (w 0x740108a09004e 0x2d7a012c06f0f02 0xa443be406f9496 0x1f60108a0900aa)) (q (w 0x160c51a806f0f8d 0x1df4290807d004a 0x8ac0108a09004e 0x1dec02a801d0026) (w 0x300a00ec4a50027 0x52c1358b9b0af2 0x163c19180d68043 0xce41a582d30cb2)))) (q (q (q (w 0x24ac29f84d50982 0x96218862f0c7a 0x1a1c35c8aa71915 0x16c46f28a5d0d8a) (w 0xc3418783130cee 0x8cc11386c8804f 0x3cc46ce83990d0e 0x15c0308027157a)) (q (w 0x11ac21880250dc2 0x960a5862f0026 0x1d5a037c0670da1 0x14343407d803a) (w 0x34fc114833f14ba 0x54c18686750b62 0x24ac282826b029e 0xe1465740d78296))) (q (q (w 0xf9c52e85190dd2 0x19d42d885ef1bca 0x1414260865b061a 0x1a1c119886881fb) (w 0x15c0a58abd1b3a 0x1ba4657411f80c2 0x30fc28c8a5d0802 0x19cc3fe862111b6)) (q (w 0x9408f830d01fa 0x130428286e10eea 0x196c54c84311256 0x4c235848f08f2) (w 0x9603e814b0f26 0x1e0a07ecced1b45 0x1ddc3bf8779004a 0x1d5a012c0130946))))) (q (q (q (q (w 0x134c180411f894a 0x1c2a094c07d004a 0x52c247878505ca 0x21f44bf41538ef2) (w 0x54c13b810717de 0x1f401281290026 0x52c2828cd2804b 0x1dfc03e80250f06)) (q (w 0x9600984a30eee 0xbac6a284ed0a89 0x54002806e8253 0x162108b930dc2) (w 0x2cd440b82d50041 0x2f9400940218296 0x127a037c0250f0a 0x4a20a9cdad0096))) (q (q (w 0x1dfc03e806f0296 0x4c250802480df 0x205c6e28070804b 0x92c1958bca80e3) (w 0x11424d415584aa 0x126a022c3a91b5a 0x11424f81530082 0x34fc04a841c82eb)) (q (w 0x10424d822b04be 0xe8424f804b008e 0x1063c9801308d6 0x1dd2023cb8b0f09) (w 0x26e43da404b937e 0x5f61128288812b 0x249c105826b0862 0x12c02341b38f26)))) (w 0x8f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,11149450785362777418041341289312734157996205374633678525956121),(3,12953264180),(4,84121834545192),(5,139103321989303),(9,2089172),(11,6980034645),(13,139103321989175),(14,17114521753),(15,7932924201697455186054),(16,3800466164085841895449),(18,9408920467960707416104),(19,190836492208542522307550406304431749454777333196046340),(20,16174981321),(22,34155991763769905492959237),(23,8338811121961370976389),(24,4462657519995044427008637865156681),(26,3763383518155996602372),(27,4764934151),(29,1148524020133920928),(31,7674638256168252833927),(32,1563325062015985879176536742589478491714471596705091846184),(33,6862981519123384008744),(34,69520835587228884573519912),(35,77077876473537964384108597),(36,16912228405),(38,9408879926766961352744),(39,8486398590298805567528),(40,16980287575),(42,17114726612),(45,572010483352526873),(50,76473450416678704055296052),(52,9408875411621320851508),(54,2109625640724954896890133483814928),(55,631418941535313043725639753768),(56,20771479603947184743181294285697228844),(57,5152326320067437785970676999987248),(58,79723788034088),(59,824226905892225049),(60,1135039063399112893),(61,62128246136873),(62,17114521624),(63,62129319895125),(64,80274080735272),(65,84121834528808),(66,106115154231348),(67,110510113595432),(68,84122371432488),(69,1040449723704746024),(70,110511187370024),(71,1148541612990799924),(72,738659064540209212),(73,21102731796260786667618108036480024580),(74,1008906380478169141),(75,9372026980363782176934),(76,572024226576769071),(77,68726725287989),(78,4169432591650964299855),(79,91270472073256),(80,314473646348316744244521140240),(81,16040190086),(82,954873078675644488),(84,9408924972110023557313),(86,2662693),(87,8389304385),(89,9408924972107942797352),(91,20605326119329652371561890912894566444),(92,1035937878343753792),(95,15101255752),(96,15503646772),(97,309521886191296826383117172780),(98,567522276753776686),(99,9408979015305618972712),(100,2072663),(101,623994323614014656020375576624),(102,84122639949876),(103,117108257235078),(104,117107988783156),(105,255041642396266034155741315096),(106,311994439989770625131672412204),(107,347106791714408475882036486142657520779268),(108,117107988668468),(109,631421964108098477983595118724),(110,38387896246718663948828679),(111,9408924972110090608680),(112,954845044417790005),(113,38083524748825525051768854),(116,17531453733450004876558340),(118,900789752046477365),(120,1787976884513071108),(121,684615318920396824),(122,495452590436827177),(126,122105345167751378073215025),(127,9408708772935536533544),(130,1139543212849635529),(131,968374534258720808),(136,53330676531248),(141,153824911881255351396810407594756526981126),(142,90169886793780),(143,14430150680),(144,463910897015136263),(145,8781690634850322014233),(147,869295340913229876),(148,68725986828320),(149,572019281593229374),(150,16174981192),(151,4169428079254102941764),(152,69827377766487),(153,35737684934681),(155,572025876515356719),(160,10133643272),(166,4686035998007196393489),(167,2292073236158125441925010654543876),(168,69826370838587),(169,569519521387309359252769136775),(170,631421964071223004235356839976),(175,72846303851792363083071528),(179,95118829191208),(180,4685981958661636341798),(181,11611185192),(182,90718635196456),(183,72846562344937013403631668),(184,11074052136),(185,11611185204),(186,38219808106126035116021230571033624616),(187,11074052148),(188,31131795408129440671145988),(190,2555863415944012046656647259897902),(191,1148544913740849359),(193,2555893129225628389310410262913049),(197,508963937866719277),(198,8522967767039607234585),(199,132506655056079),(201,100617059360808),(202,96218475716648),(203,127005338427432),(204,100616522227752),(205,127005875298344),(206,127004801294376),(207,508942496047636505),(208,50583239622709),(209,4686036000755103023157),(210,819750800901324841),(211,15503040581),(212,1080973871933104152),(213,38388006927186405009727496),(214,2398355985748178935849),(216,121508719140917),(217,2676402516834497798407397453559731128885485590),(218,1139537709519003701),(224,562985690569449504),(225,130300651741281),(226,792724804889280552),(227,96768164659240),(228,14295441494),(229,33854018585813373099032620),(230,96768164429864),(231,96768030212136),(234,4686031508153813434415),(235,220455974060076),(238,727940178934492593807220351012),(243,4686035998006323879961),(245,623982231699181081502327152680),(246,76171182113325094168592424),(247,68727664771117),(248,4362510361),(249,6973693516461695598632),(255,16980295893),(256,139102583701558),(260,572014334193311791),(262,572013781216280623),(264,3691421732),(266,139104327958615),(267,38388006963239394573197385),(268,38388006891179600975142974),(269,10773173287763390537732),(270,864791744037937204),(271,9408924972108479905833),(272,171521090241167936760341394749531508326404),(273,103366039478324),(280,2361467000100808409132),(284,1144046260170244201),(285,4169459613796336648237),(288,123155503390753),(289,508942496047505425),(291,21460573363691889757585447),(292,1319596477093814276),(293,106114751782952),(294,132503030849576),(295,532513),(297,14905478154053365456928),(298,106114751766568),(299,97318390079528),(300,8522958762590473715752),(303,106114751537192),(304,132504104607784),(305,792728653314195496),(306,108310284689493),(307,3394583758416736854056),(314,824250001341349928),(315,12282388532),(316,12550823988),(317,12013690932),(318,9408879932813805543464),(321,76472897032376939128995893),(322,557140117747445742427292835873),(323,2576175538828874190838386907365422),(327,468400752277372933),(329,103366039732276),(330,8264965561484491259945),(331,97867541938228),(332,846774597487591476),(333,103365100077108),(335,14363033724),(341,7637366424415616016424),(342,8301904111468586385432),(344,8892371091603581206568),(345,10268180532),(347,1148518521837371432),(350,33539064520726),(351,1144040762612105321),(353,1017911383931650100),(354,140203907670151),(355,76473450434695301521014824),(358,139100100599860),(369,1824008432324231172),(378,1139494275454263349),(379,14295277620),(380,139100906020916),(381,106115557072948),(382,1139516820878655560),(386,508967238280945737),(388,9408974517202073280565),(389,1017933926738911284),(395,572025879065534511),(398,62128917159961),(402,106115690905654),(403,16979255381),(404,15053106167432971141196),(405,140200686117036),(408,1062900095299002418),(409,34155733477834273908514848),(410,1080973873946370102),(411,71939609671691588635885593),(419,9335115471768526487716),(424,4362584112),(425,11953873010817193541636),(426,27808430148949908912529461),(427,139103657705574),(430,1139543209829449888),(433,563003285842657312),(436,311992325771687482215172071449),(438,16107765865),(444,129757539377205),(445,1134990674685763608),(454,572025879065714767),(455,14942191480071398768646),(458,54168150451399864465723891528436350982),(459,4685981958661636489263),(462,563003285439995957),(465,15101239320),(467,4685796232026425168583139261775912),(469,72544072527512889412976680),(471,6752310054179102490656),(473,8485894127209840713753),(477,9408879931165410574376),(480,8523219990610918957096),(481,314474553042884143591335829577),(482,391843406902665221),(484,21103725755664602350500046195415957548),(485,38388006967750691788636218),(486,1459209714809741316),(487,1769983376590487596),(489,224306412503116),(491,1139534415145738326),(503,2109551355556963132067854611062788),(504,309514329667076999896604573728),(506,9408911456361728368806),(509,14429659208),(513,139103255052384),(514,130857387352104),(518,96768164405288),(520,869298644212678696),(525,1787969185918369801),(535,14429659232),(542,4685981960860726591535),(544,999917328065290387),(546,103366374359080),(547,968378385771470900),(548,131956831232073),(555,2089320948200522316165638569402393),(556,16118633946589588744202783229368000521),(557,2535581007550171734135710301929516),(564,14757823148216879308818),(567,27808430148949908308459560),(569,3800452665382795665449),(570,34088551882759),(577,50583239761993),(578,2576106206026424949663344349339692),(579,328801260268757017),(580,1139527816666447924),(582,1135017062092415026),(584,1144031413609152584),(586,14430052376),(588,67625804152854),(601,4686036001855420047430),(602,124257967702056),(603,1139543211641413806),(604,9335137995815655211208),(605,4685968447310448222249),(609,21103786568223535939442643953273323524),(611,105785695184723516353790014),(612,572025878663061551),(613,9335065932714931200006),(615,33549831559837081724575750),(621,1085473624209555496),(629,1035937875659399192),(637,38388006963242141405921340),(638,1040455772025577512),(639,4685968437415044980791),(640,68727060570153),(649,1134960438116098101),(653,15101239382),(654,1751930493294796804),(660,959370087005102132),(661,963886881375584320),(667,2072790),(672,14905541237433698803765),(675,508963937396793361),(678,30829748465705265861550086),(680,9335137992515239993397),(685,68726724984883),(689,14295834710),(695,1017930623573082164),(698,46733338091539),(699,127007888285736),(702,4575283464424686731308),(703,4685981958111276490793),(706,21103969166863069256719845256314961964),(709,2576135918400793430707230954848280),(714,1639371844329447468),(715,132503634845736),(717,8892366577557923397815),(721,90167269097557),(725,6161707973759518564425),(739,738659064540209217),(749,9298113876332685008950),(750,9372026980363044241609),(752,572017630178107414),(757,468430991934496847),(763,138552692973661),(764,127008761323727),(778,106115153428520),(790,1639378441399410732),(796,1040455773166428295),(797,1139543212379766977),(799,1085463728470687784),(810,1085494518957334568),(814,3800421132488084480022),(819,16911884341),(828,3136315827283694764036),(829,213856219611140),(830,216055242866692),(831,33551454891329966674599942),(833,50583239565348),(834,213858904293420),(835,222652312633348),(836,3318039),(837,846760851511083048),(838,4169450606598088564777),(842,140204712779969),(843,1144053407936053374),(844,314470925711986937148620578848),(846,3252503),(847,8486322019207656554536),(849,3350807),(850,4685936913317500477465),(851,1148557007630540993),(852,100615246479400),(855,3252517),(858,77077544414125840653402246),(861,17281444704722641977908873823422398468),(863,3800421132488487018521),(864,216057927548972),(865,68726725025851),(866,217707194990636),(867,213861052039244),(868,222105241501740),(869,224854020571180),(873,139103322218702),(874,216060075294796),(875,33249297426088228964261943),(878,1148524020133732499),(879,68725651234869),(880,4503227309700006360497964179464200),(881,37936842579973),(883,3252549),(884,3318085),(885,4685909884021946712089),(886,3187015),(887,11073388584),(888,139103656788055),(889,3318087),(891,222657145061452),(892,14647120165776485146642),(893,217709342736460),(894,26643054691),(895,27381252195),(896,14905261975772955222054),(897,468412297619251205),(898,72846488431829686724542526),(900,132506654974148),(901,3173168776439746789401),(902,16979255380),(903,572013783632502857),(904,3318111),(905,4362559541),(907,127006882062376),(908,69827377766453),(909,2213848004917117394950),(910,81373725884456),(912,1148550411634614478),(916,7933059319032997666868),(917,869299193499558033),(918,139103254085719),(921,1148518522240204950),(922,562985691240636452),(923,210471872120571476263527661574),(925,77076142290418558675877928),(928,851277098207215656),(934,9335137991959041974325),(936,1144046810798473288),(940,12684599381),(941,9408924972110023606472),(952,9408979015305619218625),(953,106114818875444),(964,4132561602807366795308),(965,3542202753600629358668),(968,968380035038740532),(969,131956832010345),(970,4058752127207096115207),(971,6174711827),(972,2535603291679103700820683603165228),(974,3712091991949305401580456589844550),(977,9335088452919339302966),(978,38387453524891683795820582),(979,1062973771504853198),(981,2292184663456304618860934349520912),(1029,69826370822199),(1031,69827377741886),(1032,3557064723),(1033,563012081533165641),(1034,69825297276990),(1035,4026982453),(1036,463922444504735766),(1037,549710364954037452123342520454),(1038,103366643712052),(1040,47832447057945),(1041,572024230469492798),(1042,130300651741269),(1043,15100747861),(1044,139105000104156),(1045,954873084783132724),(1047,90170222338100),(1048,34088551882774),(1050,6174728277),(1051,1139534414206214216),(1052,1139534415010627648),(1054,563017027993190445),(1057,4686036006802416959543),(1060,1139543211640528949),(1061,7859258839083149664308),(1063,84119082680392),(1065,14905541230836763238432),(1066,864775246732394560),(1067,139104395690148),(1068,76473450416678704054173736),(1069,77077802691065268636467366),(1072,8389361717),(1073,9335137999664616996916),(1074,563009333156831302),(1075,62128917159968),(1078,129755525840936),(1080,4169401060405856100425),(1081,72845824371577529225871400),(1082,3320765255823988736044),(1084,1148555909863891152),(1085,117110606028852),(1086,117107988676660),(1087,100617260548159),(1089,84122438541352),(1090,7674750867053080780933),(1091,824257148368265256),(1092,4686036006805034360880),(1096,100617327526020),(1099,9297843613625530097688),(1101,314474553079719074496963362862),(1102,69827377741871),(1104,106115691372596),(1106,46733808074805),(1110,1148524020133584948),(1111,100615582834820),(1112,9371513496330056687701),(1113,2576175541549953472209375438929973),(1114,119861063303365),(1115,69827377725500),(1116,15168315597),(1119,571992890495336480),(1120,571992890495352870),(1121,77072858387118536748621849),(1122,4686035998007666155573),(1125,563001085946994734),(1127,33854018585810625662386222),(1128,572008834085085222),(1131,37783101264014815430705177),(1132,2140029502323630850052),(1133,563003284903239712),(1134,3320792278522472734724),(1135,1135039062660972740),(1136,139100905914420),(1138,572025875844210733),(1141,8389304373),(1144,34088551882790),(1146,9408857406568660320428),(1147,53332622876704),(1148,3320765255824928448516),(1150,869295345074798742),(1151,4686022496006420889647),(1152,69827377856604),(1153,571992890495377446),(1156,6510256210),(1157,15167168549),(1160,46732801024005),(1162,508960090381426720),(1163,3800358072196287201305),(1165,4612122903329531928601),(1169,4361238031037185552546585131614233),(1171,30240126844950),(1172,563017031214399533),(1173,508960090515644448),(1174,4169292949822187552793),(1175,562985691106353184),(1176,1085494518219399334),(1178,68723839262773),(1180,328793011515498503),(1184,1017930077441392789),(1185,8523220012053610373207),(1187,8389042212),(1190,68727664648261),(1191,4132561606655657492524),(1192,4132561614353581309996),(1193,508942496181780497),(1194,103366375276596),(1197,68727060791341),(1199,495452588557656105),(1200,12483657775),(1202,68725986893841),(1203,8254881845),(1204,4169432588350818664516),(1206,68726725247061),(1207,328789163828871193),(1208,1842040971433844782),(1212,6510256196),(1214,1135033563357347945),(1220,97926828689894800309157892),(1221,69825297104947),(1223,53332622934041),(1226,122602056810528),(1227,132506319167540),(1230,34155475169369098644021280),(1233,3557171245),(1235,139103053717710),(1236,572010484829126688),(1240,1035937877672665142),(1241,391851654649405462),(1242,3800421132487614603289),(1244,8389402677),(1245,563003285440143392),(1246,8389042226),(1247,8389058613),(1248,4685981954812607651913),(1251,37783101318059662709833774),(1253,6510272597),(1254,959370085729984564),(1255,1135039063399170237),(1256,563017031214342189),(1258,1080917243191697440),(1263,8523413627252484005913),(1265,8322211925),(1266,8389320789),(1268,3837251556495415623705),(1270,4058752127208035762198),(1273,38387933104204405648506956),(1274,824242854582960260),(1275,8389304402),(1276,572024230469492830),(1278,106115691372716),(1280,118209782145156),(1282,106113677393944),(1284,712789),(1285,38387490413869084560539692),(1290,4685981958661636407358),(1292,69827377872990),(1295,4169432575156343218193),(1297,1139543209829392544),(1298,2287643987311497232388),(1299,1040435979809603759),(1301,103912372674645),(1303,869298094457749649),(1304,1148524020133937318),(1306,126457259827241),(1307,139105000104124),(1311,572025879736934494),(1312,124807187562548),(1313,124805576818740),(1316,1085473625350602804),(1318,1085473624679514164),(1319,463918595878494230),(1320,4058752127208035786790),(1322,563012080190693401),(1325,869299194304921649),(1326,1819489987813892140),(1328,572019282331623472),(1329,1076490610653593680),(1331,1139540462862303355),(1333,1148544913673674942),(1337,8855337958878606925848),(1338,139101174472878),(1343,69827377872958),(1345,1135033556780195901),(1346,1135017062092513341),(1349,38387896246746154290192452),(1351,55313042188794999574552649),(1352,1139528367697559616),(1353,807168341448901064183173947460),(1354,4462657519994195737160312458649670),(1356,4169401060404647960601),(1357,572010485164662857),(1358,4169432588350818648072),(1363,1787959290313760772),(1365,69825498669118),(1366,14942425702990713929806),(1369,3173083187703512612868),(1370,4575283472122610548780),(1372,6174761045),(1373,69827377356839),(1374,34088551653395),(1375,436900846203641888),(1376,53332421550148),(1377,69825498669088),(1378,572010485097603104),(1381,118209782268051),(1384,69822679752751),(1386,3542202751401538994252),(1389,328785314934104086),(1395,8389361723),(1397,69827176046639),(1398,4685981958661032509487),(1399,8892402629996791210129),(1400,33852284393686771224117264),(1401,33853465129440271045066768),(1403,2576143337577404545406726624821264),(1406,314474551308673998739841744921),(1407,3837386676580274069545),(1408,4058752127208774164559),(1411,468430992672219143),(1413,22542136057861),(1415,67706967008232606685118516),(1416,237713202851774116047855476780),(1419,1139516820879081524),(1420,787368252881775604444546121774),(1423,69825297129531),(1425,130857387614409),(1429,572024229395554336),(1430,572025876515348512),(1431,40134926139417),(1433,1480776851709827138538265917972498),(1434,247727118711201797),(1437,8191322758106854899847),(1442,110621398472192531379150926),(1448,15435898921),(1449,77078245336349749439611014),(1450,4648863265240792809516),(1452,117108257234996),(1454,1139540462862303419),(1455,1148550411030372524),(1456,1040455772226904199),(1459,139104395690171),(1460,9408970011955728621740),(1461,1824027674583752780),(1462,1135039060915486825),(1463,16106987593),(1466,563003286044188704),(1469,68725852823612),(1470,137999716352052),(1474,436895898267099168),(1475,3837386668332997222436),(1478,126452360945775),(1479,1148557009375371469),(1484,127007083233413),(1486,1139543210030760100),(1487,2089231806845254059076751080964100),(1488,468430992672694351),(1489,69827377619015),(1491,5172564151737207253092909745405990),(1492,563017030878896181),(1493,436900845800595473),(1497,468430990793498671),(1500,9408911450314413629510),(1505,8522967780235223162905),(1506,414377900197355526),(1507,508963389319012425),(1508,572019281996005438),(1510,14295441480),(1511,3837386660635610390535),(1514,360328107062009881),(1517,68725986951193),(1518,15839584420),(1519,15839584452),(1521,563012082338439193),(1522,9408979020803647135957),(1523,314470925601283958557255327788),(1524,1842020078028251140),(1528,562985691710447648),(1533,6376087637),(1534,137454457340082),(1535,4649011904371877355596),(1536,6509764630),(1538,2576088874563385199977861585756204),(1542,1148555360108077278),(1544,1148550411231813822),(1547,2140029502325107499012),(1549,129756667912356),(1552,572025878461554743),(1553,4686022496006085025847),(1554,139104396001444),(1555,40133852315665),(1556,4686035998007800373303),(1557,4362526773),(1558,35738289143833),(1559,572025879736934462),(1565,571992890830938160),(1568,571992890495352854),(1569,571992890495377430),(1570,4169459613796873543697),(1571,4169459613797343305769),(1574,563017030140936269),(1578,6571810230749138825169523169632326),(1579,752158319288533062),(1582,4612194969170645196841),(1583,959364588171894836),(1584,508960090381541455),(1585,2576175538829759720132764454305838),(1586,1035927981531652233),(1588,1144046262788145329),(1589,139104396042404),(1591,38386715538020300621275180),(1592,3837283095438514397189),(1594,40135865606151),(1595,37783433377475084505653318),(1598,110016271317448633482649637),(1603,127008023060646),(1609,69825297096763),(1610,4685981960860726730799),(1612,4685936913316292403225),(1613,4685909895568832258101),(1616,959367336950964276),(1619,14295203927),(1622,132506654711860),(1627,572025879535558743),(1630,1677860872),(1632,53331213230105),(1636,423386197419933721),(1637,436884902009765913),(1638,2576175541549842782730036271595564),(1645,30239321432071),(1647,40134926082070),(1648,391853303446970393),(1651,463918595274121235),(1652,14362312789),(1654,468430989786751023),(1655,4058752127208774099017),(1656,47832447000584),(1658,1139543201506893861),(1661,4685936895723972141081),(1662,4685941425712012869679),(1664,4649011904371877331020),(1667,563017029335531597),(1668,88255421988844984502124548),(1670,255033179546553311831286497284),(1671,9664471073),(1673,40133852315653),(1674,309519165997522238921828179974),(1677,307043285955930541509908742220),(1678,84023517582450822507331602),(1679,38388006967750141697253431),(1680,3763527634444456624153),(1681,508963937866588197),(1683,4027015221),(1686,53332018651161),(1689,7896165820435117293640),(1693,17531416839961858464342022),(1695,4169459613798484222000),(1696,1819489987276906528),(1697,3837359664329499680836),(1698,68725987065921),(1700,4058752127205888040982),(1703,1139543211977023664),(1706,959366781020323864),(1707,4686022496006420889679),(1708,46733271146501),(1709,1040455773166289031),(1710,69827377856565),(1712,1736791),(1713,11073986613),(1714,100615582687284),(1717,4827785482275393497908434744713224),(1718,139652339761278),(1720,963883583378350217),(1721,1753300),(1724,53332018855968),(1728,1843272),(1729,463901001410486280),(1735,59927410679853),(1736,572008833883758630),(1737,391851654649405465),(1738,252558206272996199300352745478),(1739,38387232159450402621153321),(1740,69827377405997),(1742,436884902143983641),(1743,38387232159441056772317225),(1745,222105711386670),(1746,68726725238869),(1747,968378385771577497),(1748,463904850170945558),(1749,3837251556495415607321),(1752,69827377856572),(1753,4686036006804967137335),(1754,162179173105668),(1756,17531453733450004876681220),(1757,4686022496006152257583),(1758,30238717452307),(1759,68723436593188),(1761,572024229798355023),(1762,8389091381),(1764,69826370871355),(1765,27808467073952805745115140),(1766,3837283095438514528281),(1767,3837206520499544596488),(1768,4685981958108189401125),(1769,508942496182009897),(1770,68726725271643),(1772,68726724976693),(1775,37783433377475084505653256),(1776,563012080190865453),(1778,508967238012370989),(1780,68725987065881),(1781,77077913330979720786182196),(1782,222105442885678),(1785,30829748429675369062522886),(1788,4612235519711716900941),(1789,1819524072808636460),(1793,38388006891177951707627582),(1794,554003234286264358),(1795,4686036001855554265096),(1798,468430992672546863),(1799,50583239729157),(1801,53332018733109),(1802,10773146266165894774788),(1803,47831507476487),(1805,508963938873499696),(1807,4899151889),(1808,9408924975957911527607),(1809,38385424153325907137044505),(1810,40136536825881),(1811,4686036006805437251688),(1813,140203907670214),(1815,727940178934492589958258294790),(1816,98417969037364),(1821,139104395952292),(1822,68726724984891),(1823,314466089750377500406322790441),(1824,139103320932406),(1825,572025328839942191),(1826,139103321989174),(1827,8855400972984741339153),(1828,572024230267854903),(1829,132506252427473),(1830,13429792697192867651637),(1833,3837138962656105013255),(1836,61026586763311),(1843,1416249785051858071799064795492179242675150872),(1847,30240126869509),(1849,563000536124137532),(1850,572024230469156911),(1854,1819489987679658030),(1856,1148557008100139191),(1858,140203907670182),(1861,3557138473),(1864,37480722203630075017469996),(1866,139101174472756),(1872,15502729255),(1875,140195182403647),(1876,8522967772538641825847),(1881,5704925261),(1885,13422633001),(1886,553978492522766369),(1890,19647295310230786880356356),(1893,127005875380399),(1895,869295345343234214),(1905,307043285919005528165165137964),(1907,11073413173),(1911,140203236188335),(1915,131404123218092),(1917,46733808082977),(1922,40134322102289),(1925,314470926228392185669124931588),(1926,4169459613796068098093),(1927,51130982113313),(1929,29140413915141),(1930,572010483352567863),(1932,1837530776884461600),(1933,15101239368),(1940,124807321936022),(1943,12885696545),(1947,1040455768535539844),(1950,69825095983126),(1951,571987392802971689),(1952,14295441504),(1955,53332152868889),(1976,631406847849362325410199158806),(1979,1035911484024823841),(1981,53331481927712),(1982,571992889958408224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9402386950f09 0x268c0388914808f 0x31541df85f5021e 0x147424f86e50702) (w 0x4c235847901ca 0x20c2025c02d0862 0x196c3c0804b0366 0x943c9807d067a)) (q (w 0x1e0c02387750efe 0x11e00984a10ef2 0x1dfa025ce810f09 0x94023804b1372) (w 0x1c72023c0130942 0x5d440d404b81a2 0x4c2358155008a 0xbec1958676808b))) (q (q (w 0x127c14d8b7d082e 0x3c08480d902da 0x11ac02580450082 0x11c250807d021a) (w 0x12843bf8013004a 0x11c30a87830026 0x4c2518779004a 0x1060b881ce804b)) (q (w 0x9c0a74045810e 0xb4218814b1272 0x18bc2af87750eee 0x1e0c00984a30ef2) (w 0x4c2528757004a 0x51409440278efe 0x8cc3898b54808f 0xb940a58ccb125e)))) (q (q (q (w 0x1ee43dd87ad1236 0x9c00e87570cb6 0x52c49c80d68097 0x11d408d4071805a) (w 0x1dda043cabd11e2 0x1443a407180e2 0x78c1b188db061e 0x1cd448d82e5040e)) (q (w 0x1f2440080cb0296 0x16009846b00e2 0x143ec89350f7d 0x4c25187570096) (w 0x163bf8027003a 0x5ac2ab81f5038d 0x3c5fe828103be 0x15cc1d285d70cd6))) (q (q (w 0x23c4072817b093e 0x4c2bb846b1062 0x5fc1dd830d0a9e 0x128c00283350a9e) (w 0x1562002c013004a 0x184c31a88b51dce 0xc340bd885a804f 0x127c0728831124e)) (q (w 0x4c23585d5073e 0x17cc103817c8097 0xcf432d86770b62 0x21c186843104d6) (w 0x157c0258013004e 0x4c2518779004a 0x143ba87570f06 0x2db200ec77f003a))))) (q (q (q (q (w 0xcd40028771137e 0x4c01284a3003a 0x2242002c0130942 0x280424f82b9074a) (w 0x31c002401d8336 0x106c1de4027804a 0x9e01387848097 0xc3400ec5770039)) (q (w 0x1f4012846b1236 0x1dfc3bb80050026 0xcbc00e4027804e 0x14012846b004e) (w 0x1600984a10026 0x3c00ec19d1ab5 0x22d431a8bfd04f6 0x1bbc2a7817f0ab2))) (q (q (w 0x11ac01280050aee 0x1bc3bb40058026 0x4c5f28048804b 0x249a013c77f000a) (w 0x54c0e24049954e 0x3c33780750b9e 0xa4c0ac80d90c2e 0x59c526887b0e76)) (q (w 0x941308b5f05f6 0x1401484a508d6 0x1dda012c013004e 0x37c3c28027808e) (w 0x4c002802517ca 0x36f41c740058efe 0x4c2508004804b 0x1de403e813f165e)))) (q (q (q (w 0x163bf80130946 0x12037c9390049 0x1e12002c0130942 0x9044ea40718d4e) (w 0x14143bb810d0efe 0x1e1203ac0050a42 0x14941ec8075171e 0x4c002807d0a4e)) (q (w 0x1dfc4dc801300e2 0x24aa038c0050a42 0x141403e8783027e 0x14941ec8873000a) (w 0x1c400980050a4e 0x1c600285210efe 0x1dfc0388cc100f9 0x128c3bc80050a42))) (q (q (w 0x2dac49540058026 0x1d6002878680e3 0x1f63e68e130fcd 0x492063c4e70fcd) (w 0x86c0d040cb8206 0x1c643c240d18d06 0x143c31188b281af 0x406840df8a12)) (q (w 0x1ac46bc8531178a 0x14242878b850dee 0x1de43bd88f700ea 0x39646ca881681a3) (w 0xc5401c866901a6 0x9ac62082111206 0x296c2f940d3963e 0x29c1b38a9c8213)))))) (q (q (q (q (q (w 0x37942f987ab18de 0x2a4a053c3190636 0x15041e183670de6 0x42206fca9b01be) (w 0x19f2084c30d0cc2 0x347434d84810dc6 0x43e3cb826b08ea 0x120208dcc931a4d)) (q (w 0x73a092c7970e6e 0x16cc043412982d6 0x29d20a7c80b0632 0x97c6d383590326) (w 0x1dbc3e68755064a 0x4fc0a28143100a 0x4e400287bd11d6 0x198c75e866882a7))) (q (q (w 0x346c0458b8c82ab 0x288c240878306ce 0x1d5c06b877711d6 0x1dd4284850f0272) (w 0x54c0a285330a6a 0x21fa06bc77901a2 0x11f4070881504fe 0x22406580b50046)) (q (w 0x288c3b540238206 0x3cbc12f802306f6 0x14e420f81391a1e 0x1dd427385390862) (w 0x226068815301ae 0x50c3a4825f0045 0x107c04487610f7e 0x35c3ba84e70a72)))) (q (q (q (w 0x3440a281530272 0x43a011c0d1027e 0x1f418a80d30a66 0x14247833d0296) (w 0xd62044c02301a2 0x1d54169830d04be 0x1f40a18817021e 0x4e4002848f018e)) (q (w 0x344787802280fb 0x11841768c04816b 0x242440b83550902 0x1e0a065c7bf1536) (w 0x1212069c78506ba 0x37c06940d786ce 0x14d409c848f014e 0x198418685090a1e))) (q (q (w 0x2d4065810f0ef2 0x344011808900fa 0x8c03e8c9b091e 0x1dec068813f01a2) (w 0x1dd404587808047 0x1d5c01187790b02 0x18e400f81c680fb 0x7e2a7826109b6)) (q (w 0x1e4c47e82610251 0x1ddc13a819b0326 0x44c08c80e500a6 0x1eb431d87ba8113) (w 0x22e19a89b1012a 0x1f4045813f0111 0x1f6011852f1c26 0x139c240890b0421))))) (q (q (q (q (w 0x25f2044c7930a9e 0x139c47583310b3a 0x1e147738c6a8117 0x9ac044808b012b) (w 0x8c03e80750e32 0xb6c2c240238ef6 0x68430384610906 0x139c74589091536)) (q (w 0x1401187870862 0x3d203ec7790f06 0x370c2df83850c0a 0x1640c381ba8113) (w 0x23ac3a688048117 0x37443a40a78a5e 0x181c1b382db00b2 0x242424081a1178a))) (q (q (w 0x8c202cc5091d16 0x205416d86630426 0x3a2c48481a10c0e 0x139c7098a9b00b2) (w 0x14011807d014e 0x68467a87d880b3 0x29447584810d06 0x3b1202cc07d00b2)) (q (w 0x3cfc18a81ad08ea 0x205c110880280fb 0x29e73780a71d16 0x3a2c48480d70901) (w 0x139c3cb80a71536 0x8c02c8005091e 0x2e742f787d6814f 0x56c1b2858b07ba)))) (q (q (q (w 0xb4c287866116d6 0x37b41088481021e 0x3a2c69688171936 0x1f6c052848d1e7e) (w 0x123c02c826b014e 0x2a2a02cc023000a 0x5844a886e906e2 0x37647268dbf0e46)) (q (w 0x1364274862303a6 0x174c45c83d8814b 0x29e30185fb0c26 0x2d62a7859d06f1) (w 0x1f2a065ce1b0f15 0x1f04068c7c509ca 0x20a42ce80a681a7 0x35e44b8762814f))) (q (q (w 0xdc2053c631014d 0x31a420640dd8032 0x2b2c2b9839f001e 0x153c0cd84fd0c72) (w 0x3861b58c7081bf 0x1d8a07ac3850a29 0xbbc362410389e6 0x24446e5410f85ba)) (q (w 0x2c40518aee8253 0x27f40fd81fd007e 0x11540ab8a2f06c2 0x60410481bc807f) (w 0x2c666d8bc48147 0x54e0e38c65039d 0xe1c2d985ab0f39 0x9bc06e804a82b3))))))) (q (q (q (q (q (q (w 0x1bec37389bd128e 0x17641d3404b89ea 0x66c04b857303b2 0x5844a341678a9e) (w 0xf4c0b5ccdf17d2 0x22420b6c4e109ea 0xcb41258a27008a 0x66c2a78b61012e)) (q (w 0x203c44e8230808b 0x221c13a41718a22 0x28920bac19b056a 0x3ec44140f181e2) (w 0x155c12a85ae81f7 0x8bc21e417d839e 0x52c4d4417f956a 0x29c41441938862))) (q (q (w 0x676188894e814f 0x68660885cf1c41 0xb40a7831b182d 0x1baa043c783010e) (w 0xdb404341ad827e 0x9ac1d6828b03d2 0x122043c77f0f0e 0x1c2024c6c51be6)) (q (w 0x21c3ab40719ef6 0x11d46f94087902e 0xc5448188bf15a2 0x387c3d541b38296) (w 0x33f4218814f0b66 0x53e3c1826b0b02 0x160472c8ced1a7d 0x840a78786836f)))) (q (q (q (w 0x1eac12280b68043 0x33f434286cd1c3e 0x16cc405826b0b02 0x79478640b7937e) (w 0x53c61580b6829f 0x1fd43fc85b3102e 0x8604385810042 0x1b14357802d1c29)) (q (w 0x6dc40584311bca 0x1dac3b3876f0b66 0x8604385810042 0x4541df803701f1) (w 0x9bc4c5841b0a1a 0x8c434e84310512 0xf043fe402d8d8a 0x21e17a850d0f76))) (q (q (w 0x198a016cd270059 0x36ea0dbc5b90a1e 0x74e218802d12ce 0x10c40e98d230519) (w 0x1b2409f807083a7 0x18400c8a9c80e3 0x15c01b83be83cb 0x62c16d8070806f)) (q (w 0x7de2dd843103a6 0xf9435586ed1525 0xa2c0f28ab502c6 0x36ec284850f0c12) (w 0x62c043807115da 0x21e0a883050862 0x188c53f8dbb0461 0x62c0fb8151010e))))) (q (q (q (q (w 0x843c1843103a6 0x37e06f8166810f 0x161c3c983350f92 0x21e0108087075a) (w 0x143c37983e31525 0x64c49588530d32 0x59e0a584311532 0x62e5d585050dc1)) (q (w 0x21c5b781670f05 0xe5c01640878f0e 0x160421885b31bca 0xb40a88070805b) (w 0x10c42d983971bca 0x1a62016c7830b02 0x2a64495830507ce 0xb43c1814b0b66))) (q (q (w 0x1dfc01080870f0e 0x248c49540218eae 0x1dea016c4310b1a 0x3304010405980b2) (w 0x3ac78980928043 0x9ac40b821101ce 0x15d455940719d16 0xdc57680e10e36)) (q (w 0x1ac08a80711d16 0x3bec45240378b1a 0x86010877e810f 0x3334118822f1b9d) (w 0x35746e2819f09c2 0x274417889bf10c2 0x163403586231bbe 0x8bc6e78e748127)))) (q (q (q (w 0x86010875681c3 0x1e1402a800503fd 0x143be40218042 0x864dc802082cf) (w 0x1dfa0c9c3570ff9 0x108c5ea40218042 0x5b4430419f8706 0xe1c7b8881882db)) (q (w 0x2184270804a83a7 0x79626c88708097 0xefc00ac01511b9 0x1ff406f87ba83ef) (w 0x7e6250802081bf 0x820fdcb350069 0x7ec3bb80df1c8a 0x21a0fdc133075a))) (q (q (w 0x7f641c80350dc6 0xeb40fe81eb0fc9 0x17e41ec41eb8042 0x7f62a782831172) (w 0x147c2a484d504cd 0xa0c2d483d907f2 0x1edc2a781fd06f2 0x37c09c88390016)) (q (w 0x841d681eb0eee 0x37e0fc81fb027a 0x153c2028a630aa9 0x37e06f877c83d7) (w 0x337c00d80710f99 0x1f0a038c0211c82 0x1c406f41f987ae 0xb4c1b2834680e3)))))) (q (q (q (q (q (w 0x17c46e9847f0b1e 0x2acc107820b08c6 0xe41f784cb0a9a 0x27a43bd8cdf0e26) (w 0x25bc0b0815d02b6 0x1f20fdc587047e 0x7ea03ecc4301ce 0x8406f80710a36)) (q (w 0xdc2008ad480e3 0x2cbc043836717aa 0x37e0bf8874806f 0x46c06f84df1571) (w 0xd9c01b842315aa 0x2cbc2c38e8b010e 0x1c60388784806f 0x32a06fc2f10e15))) (q (q (w 0xf2c1188a1915d6 0x37142c884e11c06 0x32e3118d5d10c2 0x26fc2c3862313a2) (w 0x12208dc7870a5e 0x12640b8c7505de 0x8406f813d0235 0x3714074407180e2)) (q (w 0x2f2206fc26b1e26 0x754211842b13e6 0x3a62c383971c86 0x1eac69d83b50ad9) (w 0xb6c6f68133004a 0x161c3858f050b66 0x1c2c0a7811900ae 0x16cc2c3852f01d2)))) (q (q (q (w 0x268c6e8828c8237 0x16cc2c38133829e 0x1c408d8020829f 0x5fe41c87e48237) (w 0x7ee6938c170519 0x54423784230f55 0x21c1b581fb026a 0x387c09e84a102fe)) (q (w 0x14bc07485b30b0e 0x285431480f483f7 0x3d62d983151c92 0x7f62b382470ad1) (w 0x181414483411045 0x3d607a81fd0c1a 0x5520a7c14f03f5 0x1b24388858701ea))) (q (q (w 0x1df207ac5b31b92 0x46c0388021029e 0x53e0fc87ee8237 0x2e00d800b0f79) (w 0x2eca08dc11b0f0d 0x2dc1188397076a 0x371408c870b05ca 0x188c4e88c2f0b0e)) (q (w 0x274405b80ca83f3 0x3d205bc5870c46 0x7e431189d1062e 0x46c2978787016e) (w 0x15b205bc0710042 0x5fa065c38b030e 0x53c29784a1006e 0x3d62d98132806f))))) (q (q (q (q (w 0x311c530842b18f9 0x3e44088037047e 0x1b2436586890e4a 0x45407a871b02a2) (w 0x16cc0658cfb00d6 0x1e1c29780e90b0e 0xde05b80710042 0x2dc01b80930f0d)) (q (w 0xbd43c2403782ce 0xeb4076878680e3 0x2de0cf816c8127 0x152049c093006d) (w 0x32e01b8093194e 0x31144a982e101a9 0x3562c381470486 0x1d3a074ce1f0e89))) (q (q (w 0x3a413e80f99c3e 0x287c1b281ea81d3 0x98a08dc747086a 0x36c23688f504ae) (w 0x3bbc2ea8d71001a 0x15dc20287170d6a 0xa22006c19b0a9e 0x348407440db8ab6)) (q (w 0x4ce690877481d3 0x3a40ab825f0076 0x1eb406a87448077 0x1d3c06a87c681d3) (w 0x46e2c3811a828f 0x51c08d80d50e7d 0x196c01d8d2101d2 0x4cc00687808077)))) (q (q (q (w 0x123c01083ad0076 0x2dc01b809300aa 0x12a006c0cb006e 0x5c4de860d178e) (w 0x32c01b83870b0e 0x37a006c783001a 0x72c53f40219e7e 0x29fa01bc231101e)) (q (w 0x366450588751766 0x16041c6870f0966 0x1db201dcdc5070e 0x1d5a025c2ad0036) (w 0x10cc0c5400d801a 0x2543c040938292 0x8c3ee4095801a 0x52408c40b78fbe))) (q (q (w 0x2543ba40cb80ce 0x3562a88784812b 0x7a06fc0750ef9 0x3a63bb801f8336) (w 0x20440ad815f0e7d 0x14c02b80611566 0xa7406581190226 0x1e04074877f0296)) (q (w 0x32e3be8095001a 0x66c49883ad058d 0x1e042508785001a 0x2563be80950196) (w 0x32e3ff80050fd5 0x46e40280050fdd 0x1d4a099c19b1285 0x51e130803f1c3e)))))))) (q (q (q (q (q (q (q (w 0x121a04ac0710129 0x56c1b281bb1d42 0x16342ce8c6b17be 0x254006878100d6) (w 0xf445a240958f0a 0x1220a4c6f908d2 0x1bf430881490006 0x205c16e810f03ae)) (q (w 0x239413583cf0e4e 0xe23c86230132 0x8442728c750249 0x23941d68003016e) (w 0x342f280950efe 0x3a43be40038eea 0xc3bf81e70f02 0x82001c095001a))) (q (q (w 0x1dd42c6806b0356 0x6f2010c003012a 0x1263118aeb1576 0xdc36f839d0149) (w 0x1ac02481ab03ce 0x25414e877f0b1a 0xc010800d0bca 0x1dd44df80948007)) (q (w 0x7c01f80f88043 0x343be877704c2 0x502001c0210006 0x9a413782b90836) (w 0xc446cc82890d8a 0x1e040cd81a3061a 0x8400182e5026e 0xf9c0ce4003812a)))) (q (q (q (w 0xb945d481a3116e 0x6ac6e28036803f 0xde2c6806b0092 0xc04a800d0bca) (w 0x12400f8021053a 0xc2c6806b0356 0x254311800d0bca 0x1dfc09987808007)) (q (w 0x71a00fc0210006 0xfc07c819b1ac6 0x8400f877704c2 0xda00fc00d012a) (w 0xc04a801f19c2 0xe0f8800d0bca 0x7e3e680050f85 0x37a010c0670125))) (q (q (w 0x143fc40378006 0x2a43bb403f8fd2 0x123c1d687810f0e 0x7c40068003006e) (w 0x269c05385e28007 0x16742fd86030826 0x1df43bf82610046 0x341d687850eee)) (q (w 0xde32d80030abe 0x212426a82ab0da5 0x12600684a102fe 0x35402481470f75) (w 0x1ddc01b877d001a 0x1dfc38c803781be 0x163c72587048093 0x16fc28a84bf1baa))))) (q (q (q (q (w 0x1b2453f880f0e22 0x19e29786230462 0x29fc706860d1379 0x36646e280670b82) (w 0x1244df82610b02 0x1ddc01b8003001a 0x1fda01bc1f101be 0x1c343c240498e5a)) (q (w 0x1ba402b898880cf 0x15e35586b10cf6 0x15ac5278039099d 0xa2c306860f19de) (w 0xe61c3858102c6 0x205c68981e91a19 0x371467380ef0422 0x33bc267856a8127))) (q (q (w 0xa3414582ef0c1a 0x403083bd0032 0x1866e283870b02 0xe41778d8f01b5) (w 0x3714049806100ae 0x339c2c08017070e 0xdc2c0801700ce 0x268c6d540378006)) (q (w 0x18a428a403982ba 0x6f42b284c680af 0x37b457882310e22 0xe146608e1f05b6) (w 0x28c01c838b0e36 0x1862c08cfb00d6 0x15940aa80570cc9 0xd041a2871113d2)))) (q (q (q (w 0xe1438d80611cfa 0x28c01c8b2f0716 0x15e660858100d6 0x1c6c144860d160d) (w 0x1c0c17180dc80c3 0x2bc4374896f0242 0x387c16d8ded026a 0x45401c8061165e)) (q (w 0x2f541ee858100d6 0x160403580a3090e 0x179406f81f100ae 0x15e01b8003001a) (w 0x1c3c2868cbd15e5 0xf7422b806b0bca 0x16045ea85eb0d7e 0x329c0bf4061870e))) (q (q (w 0x5ac39240498092 0x179402488650b2a 0x34040f88039002e 0xf7422b8b2f0a6a) (w 0x16045ea85eb0d7e 0xdc02b8061070e 0x1bda001c00d0006 0x3dec5618b6b157e)) (q (w 0x205c0f48210801b 0xe0018756806f 0x12da01cc1450019 0x167432a87a709f2) (w 0x12631d818f0a9e 0x10a42748e730771 0x29ac0d0821e80af 0x2c62030c75b0886)))))) (q (q (q (q (q (w 0x91421388750c52 0x1b3c2be85ef0be2 0x1dd2033c6c10db6 0xb6c14440938e2e) (w 0x2dac78c409584da 0xc7404a86cb0d92 0xcc08c4099827e 0x53c3f440a58226)) (q (w 0x2de0bf87de814f 0x29c002800b0ff1 0x128c3bc400b8236 0x1fb4002880281ab) (w 0x138c2998be681b7 0x2cd4560847f0902 0x1e8a074c0350dc6 0x3a43bd40f98036))) (q (q (w 0xe6c04940e98946 0x1f62049c77901d2 0x1f02074c7bf0092 0x1ec2024c049016a) (w 0x4a2087c7c105fa 0x300408c803309ce 0x128c0244121827e 0x1e0c07487850f06)) (q (w 0x1263c080030126 0x24e0d982d5102d 0x52c08984590231 0x24c3bc84a30ef6) (w 0x1efa024c0030092 0x1f643e9883703e2 0x1b8c77d8b348127 0x2dc40b803501d3)))) (q (q (q (w 0x13c412440358946 0x2f43cb816308fe 0xcc4888ab31022 0x1ed2019c1130232) (w 0xd438b8125894e 0x1240f880930736 0x1df406f80030f02 0xc3bc403580e2)) (q (w 0x1c601b80348093 0x13f430d8ecf0eed 0xe6c0f087750336 0xd402481f10f02) (w 0x6d43be403580e2 0x1e1401a80718326 0x46409f87f2806b 0x388c3e381af01f2))) (q (q (w 0x32c108816100fa 0x5ec711407d891e 0xd403e8211190e 0x17ca03ec0750092) (w 0x8bc2dd843d1dc6 0x4fc04c88671586 0x123c090810f0b12 0x22145cc40938006)) (q (w 0x1064220800f06ee 0x2c8c2ee8b610826 0x1417e85e50a9e 0x24c09287770736) (w 0xd40f880030946 0x1d403e87810092 0x394c02f8db48127 0x8dc2c481bf03ba))))) (q (q (q (q (w 0x43a02fc15d03a2 0x128c02f8783016a 0x1240f8815d1022 0x1f401a80030f02) (w 0x1e1403887850126 0x39c59a88d8806b 0x4fc04a803701d6 0x3b8c21e40499802)) (q (w 0x3d404c83970412 0x15ec09f88671586 0xbf43bb405f806a 0x83402440718eea) (w 0x12606f803504d6 0x124001805f00e1 0x1260f880c901be 0x1f4a02fc0130d2d))) (q (q (w 0x1f625187bf106e 0x1b1435780e902c5 0x8341088817012a 0x1f405b826b006e) (w 0xa240f48032806f 0x44c559826f1022 0xce08c8911014a 0x356400c81350d05)) (q (w 0x19c1ee87aa8127 0x3a42033c5b301ea 0x10f430286291742 0x19c10481d5072e) (w 0x21c09d807101ea 0x25401b848f0066 0x20a2019c07d016e 0xde43098a370362)))) (q (q (q (w 0xcc2bd87830b3a 0x5fa019c07d016e 0x100c0538a0900a2 0x15b2019c033006f) (w 0x13c450588f90f4a 0x2f43cb847f09be 0x1b242e0856880cf 0x19c33c86870c16)) (q (w 0x4640528b0b02f2 0x160c04a8e8b0226 0x1ba41e683c880cf 0x75204cc6c90462) (w 0x16cc04c81811c0a 0x19c04380710126 0x2547458cfb091e 0x160c01b807d016e))) (q (q (w 0x2c00f40338066 0xdc24780330017 0x19a43028b008067 0xde18a8e490792) (w 0xc02481f10065 0x128c3f34033806a 0x1e1201ac0050fb6 0x143ed40338066)) (q (w 0x26e401940498fa2 0x19e27483288067 0x1c628585eb0a79 0x1de203ec12d0f05) (w 0x36043bf40878ac6 0x1e1a001c0330006 0xc3ab40338026 0x24e4f180f28007))))))) (q (q (q (q (q (q (w 0xa04ac8791819 0x181c0ea40998952 0x110c2918094814b 0x1dfc04c877c812b) (w 0xc05987868133 0x35c476581cc814f 0x101438b8097082e 0x1c82059c54f0336)) (q (w 0x1340594095812a 0x1dec7a08002809b 0xa04cc0991412 0x29c02640b38392) (w 0x136059848f0eea 0x26402681330ee9 0x199c00184b10166 0xc252877d00a2))) (q (q (w 0x29e2558022809b 0x29c02689bf053d 0x2ce02680990006 0x1f9c34b85130f99) (w 0x23143d840b58026 0x13405983c10f5a 0x13405a80990a1a 0x13414f877d0132)) (q (w 0x136c2e58d70816b 0x66c11c8717080a 0x11626d8044816f 0x5c0cd80b7011a) (w 0x4c3f387f10f7a 0xc05a80b3009a 0x176c4e08216802f 0x2cc1e087b10f5e)))) (q (q (q (w 0x1e1404c80170a1a 0x3ec26d40b7809a 0x66c07687e302ea 0x2d4059804d0f62) (w 0x2da00bc0170006 0x11200bc017064e 0x23402680130336 0x272c3d840458006)) (q (w 0x13404c8017008a 0x29c3be80b50166 0x5e0018099009a 0x1163be80510ccd) (w 0x3d02026c0170f01 0x1443c28003004e 0x1160228774804f 0x2363ea89650e9d))) (q (q (w 0x220c130874111f9 0x5c197859b0dba 0x74c3bc40998006 0x1cac046809901ca) (w 0xc00b832f0612 0x1dfc028878704c2 0xc0138045095e 0x16c462b83f4811b)) (q (w 0x293c4f685050c16 0x3943bc83871032 0xba04cc04d065e 0x26415b8f2906fa) (w 0xcbc0678883001e 0xbe00180ff0dba 0x25a40fb85910135 0xe1c0f28431013a))))) (q (q (q (q (w 0xbc3ff87db1006 0x1dfc23c8017011a 0xc0138045095e 0x220c020800e805f) (w 0xafc13080ff0dba 0x5c022802f0f26 0x1443c28003004e 0x5e3be80030962)) (q (w 0x5c026803b0ef1 0x1443c280030962 0x360a1800c802f 0x5e6b080170ef9) (w 0x1df2013c581151d 0x12940114017802e 0x5c25580028047 0x5c0118002805f))) (q (q (w 0x5c001802f085e 0x12942558058802f 0xc254877f0006 0x16341fd80028047) (w 0x1df200bc0170046 0xbe00b8023994e 0xba00bc0170ef9 0xc257877f1372)) (q (w 0xc6b080168007 0x5e6d18e3e8007 0x1a6c11a828f0cf9 0x9c405d80f71cce) (w 0x170446082a90716 0x12ec2df81851b3e 0x8a017c3150b1a 0xc185403b894a)))) (q (q (q (w 0x12d445a81df0083 0x153c656818f0caa 0x2af459940458006 0xd2c45f8ad10226) (w 0x3c2a026c315027a 0x16e415e803d0986 0x3cf46c98abd0552 0x3bc18a85e11876)) (q (w 0x3a01ec23f078a 0x3cda02cc87d023a 0xfcc4e7817d10f6 0x153c5ee8577096a) (w 0x212046c0030dde 0x3f41a640998e52 0xc5412080391e2a 0x26c244875e8137))) (q (q (w 0x1143b384eb0ed2 0x143b786ef0942 0x1443b284a30ec2 0x3dec4ce409b8006) (w 0x1d9c0958aab0482 0x1dbc3af83150ed6 0x12840288765000a 0x1eaa053c0510eca)) (q (w 0x202c6f286c9001a 0x3621885b3072e 0x21f4006801d0ed1 0x3a543b3829b1482) (w 0x6a4053833d0096 0x1dbc377809b0ed6 0x1d942518761000a 0xc01d878500a2)))))) (q (q (q (q (q (w 0x41c43e86a8801b 0x1d94006875d0097 0xc3c280510076 0x26e2458298801b) (w 0x9ec4e6864d17f9 0xc04d8656814f 0xc54120834a8137 0x3a5416984a10eee)) (q (w 0x3094309861b0136 0xc377859d10da 0x29a04dc05101be 0x742b740a78006) (w 0x11242a78bdd014e 0x76001846b0dde 0x1e14028804d01bd 0x1dda053c00d01aa))) (q (q (w 0x2d63bf80b38036 0x3406a8785035a 0x2cec0e240b7814e 0x97c040850501ca) (w 0x1d54007892b0226 0xa6c01080d9027e 0x36c0058e95139a 0x7405380b7003e)) (q (w 0x14401d80d50136 0x11ac00686ef0f0a 0x12a002c003000a 0x12fc3c5400b8006) (w 0x2c3ba400d8856 0x163c281ff000a 0x111413b86ef03e5 0xec3ab401d8006)))) (q (q (q (w 0xee25087d28043 0x82025c0d90f21 0x20606a80051982 0x2d2016c13f0059) (w 0x3540108785009a 0x12843e2409b8102 0x12c58740a79c4a 0x29c25080030f6a)) (q (w 0x35401080810136 0x128401f4005800a 0x1e140288081000a 0x5dc3c840058046) (w 0x38ea010c003162e 0x2d9a011c0030dde 0x1df201fc00305f2 0x265c183404b823e))) (q (q (w 0x4c400240518006 0x2063ab81c91e82 0x1562018c031119d 0x1431e8bdd00f2) (w 0x1e0a03cc0030dde 0x18f462f827900a2 0x2d643778a430536 0x26e0018005000e)) (q (w 0x15c1df805d11b9 0xe1c04e812f00da 0x26c0f287810862 0x12c423c8793179a) (w 0x12bc3bf82d30efa 0x9e40288079094a 0x1431e800718be 0x2d643778a430536))))) (q (q (q (q (w 0x25c402b405d8006 0x1714393872f0daa 0x142c2838aff0626 0x614239838714a2) (w 0x25c4033406d8b1a 0x17f42c786450c86 0x6943108b690406 0x17241fc840f16a6)) (q (w 0x38ac74282c5043e 0x1e1c0018cad0eb6 0x12c414e806d0f02 0x179400280df091e) (w 0x1b54062805680cf 0x2bfc5d985c50e4e 0xe1c528850b0a0e 0x1b62c6818508e6))) (q (q (w 0xb4c42585530531 0x17f42c786450c86 0x2ee46f5862116d2 0xe0420a840f16a6) (w 0x38ac162821f0b92 0x1b43e38cad0eb6 0xa742f280670f9a 0x123c258800716b2)) (q (w 0x19e001800501be 0x1bdc0318a5d01e1 0x1b66a18a9d0df6 0x31841c184d51529) (w 0x1b438188dd0a16 0x79462e868d0b22 0x11e43c1823f0862 0x2f342c6806716b2)))) (q (q (q (w 0x14040805d01be 0xc159405d8006 0x1d5c7a0805d00cf 0x1b6001808e80bb) (w 0x20f40a68bf10141 0x188c18a8d9d0296 0x1fb425187d68103 0x318a050c12d0137)) (q (w 0x188c3e98e27036e 0x306c2c78e26814f 0x28fc18c831b014e 0x1bbc0028c2f0b66) (w 0x2343df40a78006 0x128c3e987d500b6 0x29c69980050c7a 0xc05085e50dde))) (q (q (w 0x34cc251836c814f 0x179437780a70af6 0x28606f80030142 0x17400280810eed) (w 0x54c0ca80588103 0x20413082f7038e 0x16600186ef053a 0x143118dc30f06)) (q (w 0x2caa040c77f0abe 0x43402280591eee 0x204002862300ba 0x16c04687c880b3) (w 0x1431e80590ff6 0x1fd202cc08100ba 0x20402c87f3008a 0x1fac0e18bdc808b))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc04080450fd2 0x11606f8003000a 0x2843bf8be30009 0x33c2022c05d008a) (w 0x1bbc13081cf00a6 0x3d1c02240538006 0x37a022c77f00ba 0x141758c2d062a)) (q (w 0x16e28d804480b3 0x20609684ad0fad 0xaa413883890cfd 0x392462089b3107a) (w 0x3bc31186a5062a 0x2862c08368811b 0x29e3c380950f01 0x14040808d0142))) (q (q (w 0x4d4410408d8a5e 0x2f742c789011b62 0x1bbc00286a50f8e 0x230c3e340a18006) (w 0x2843e680950172 0x2041d68053011a 0x11402e805b0f06 0x163c5ee8a8280a7)) (q (w 0x16e438a85151baa 0x39246178e7512e2 0x188c18a88431842 0xc00286ef0c7a) (w 0x1be037825280b7 0x16e297805b01bd 0xa4c12582551c61 0x2c445bd82d306b2)))) (q (q (q (w 0x4e409d82451112 0x1b2436080250d9e 0xc641868e270b26 0x161c3118df90636) (w 0x1e543bb80258006 0x1bbc61785b3147e 0x3c6c2c3852f000a 0x232a02dc00300b6)) (q (w 0x24046d888ff1aae 0x16c3c08bdd0b1e 0x3c6c2c380050c46 0x16e06f80030dde) (w 0x1de4175813d00dd 0x347a037c005095a 0x1a94040c7811786 0x1402d8f1b0b0e))) (q (q (w 0x1d2409d8820811b 0xc3ed87bf011e 0x76c0fa8042812b 0xfcc4e685af0ade) (w 0x153c5ee8079096a 0x179437780050c7a 0x16d468040a18006 0x1b5c24c8c7708ca)) (q (w 0xe1c40c865d149e 0x1d3a05ac58701de 0x2d43ff87c7011e 0x23404a80a1184e) (w 0x12b402d80ef00de 0x14022852f00a6 0x172022c00300ba 0xf40c1405380b2))))) (q (q (q (q (w 0x140968783007b 0xcda02cc8210296 0x16e00187f90b92 0x52c1d9818d014e) (w 0x1e0c02c89b51042 0x14c410814b007a 0xf6022805d000a 0x360c05181e315ed)) (q (w 0x1ac2c68185122e 0x3424056837080a7 0x2ac6e68019129a 0x61448b8d8300a6) (w 0xc311806b0b1a 0x14e597807c8033 0x1df402cc4a10efd 0x2cba029c053027e))) (q (q (w 0x11e401a40198032 0x11ac0168058806b 0x114043877d00a6 0x25346e6402d80ba) (w 0x24040f7895107c2 0x1f2029c58d0c46 0x1624040405999c2 0x1660028c9900b2)) (q (w 0x1be2c884f51201 0x17401680590089 0x35247538cc880b3 0x28d43ea81851b52) (w 0xa43a887bf0152 0x206077848f0f06 0x204035813f022d 0x3bc022803d00b2)))) (q (q (q (w 0x1e1a043c05d005a 0x1e0c247805b00c2 0x2044da8781075a 0xb401e8045010e) (w 0xb202dc05900ba 0x38a030c05d1e8e 0x16dc30480c51252 0x6146a482a9054e)) (q (w 0x17ba040c58901de 0x163c2d88dd517fe 0x237c2aa812307b6 0x18f43e9837513be) (w 0x3c6c2a785e5000a 0xf403080810f02 0x164002805d005a 0x186022805b0b12))) (q (q (w 0x1740168f470efd 0x1e1c036873e805b 0x151c02c802d0eee 0xf402d80610b12) (w 0x17b46e6402d808a 0x2c252875c807b 0x21f40cc801c8017 0xc6aa801d8d52)) (q (w 0x4bc02b8014808b 0x2740f28387077e 0x1ee419a87b70862 0x9e4169805100f2) (w 0x317c14d8a430efe 0x2d6400384af1942 0x1bbc002863d08f2 0x1143ab8003075a)))))) (q (q (q (q (q (w 0x1dd2005c00b0efa 0x2ab41f84015805a 0xd8c1a584911bf6 0x1ccc16981c100e2) (w 0x1f5451a8173049e 0x21546b288af0a52 0x11e400384b11942 0xc00282770182)) (q (w 0xc2022c00b0eae 0x1f1c26a84d90a02 0x143401388b7189a 0x16343118cb70992) (w 0x14a4169800716b2 0x8744fa40278006 0x5cc01387870e66 0x140038ca11aca))) (q (q (w 0x1d5c00182770182 0x54005877f008a 0x2e1d1804b005a 0x381c4c7850900a5) (w 0x235a013c58d00d6 0x2b9c1184031827e 0x389c3c5859309c2 0x188c61785b313f2)) (q (w 0x37401e404580de 0x385c0c88e2f125a 0x1af437282df1c7a 0x67c37b86c71136) (w 0x1ac31180e100de 0x76001801c807b 0x12e0028a550135 0x82c0dc815b12a9)))) (q (q (q (w 0x179c2f68a7f0462 0x2b9c45b890105a6 0xc00284ed12b6 0x21ec1698ba680a3) (w 0x22b4518810b02f6 0x22843b987f10e66 0x144065801f006a 0x7413b80c1021a)) (q (w 0x37a42828bdb09da 0x12c3c18003000a 0x1fa201ac12d003a 0x1f42025c4a3095a) (w 0xd601a804b0076 0x9c0728085003d 0xc276813f15b6 0x128404c87c4803f))) (q (q (w 0x1df4013c00304ee 0xee00285e5003e 0x11200fcbe3003d 0x1b43f88e070146) (w 0x391c3f487c30e96 0x7c01387eb0fda 0xd40358e250076 0x5400e80c1000a)) (q (w 0x7e001802d0016 0x1400e8a5500f9 0xa409387be804f 0x7201ac0030bca) (w 0xd43c180050062 0x5400f877f004e 0x9e3bc84ad0016 0xc5248139165d))))) (q (q (q (q (w 0x5c2018c7830eee 0xf42708ae712b6 0x11e4712803102b2 0xb400e801f004e) (w 0x16002800b002a 0x2cbc09c80690f0d 0x143bb80030182 0x5400e80271c4a)) (q (w 0xa43fd40058016 0x142c48583146a 0xc00a80c1003a 0x2e2868d44800b) (w 0x1d8a00ac5a31201 0x10c00780cd12f2 0x238417c802b049a 0x21b45208a4306ca))) (q (q (w 0x1bbc002859d184a 0x2a14048401d8006 0x127a00fc0050f9e 0xa5c4a08619132a) (w 0x13c2cb814504f2 0x13b40048101039e 0x1425586ef0562 0x20c34f40278006)) (q (w 0x171c3f34029801e 0xac401380288057 0x1bbc002882f0956 0x35c00a40278006) (w 0x1401387630ede 0x1df400e87850dde 0x7600280130006 0x654470881d03bd)))) (q (q (q (w 0x240e7809f059a 0x65c47040278006 0xa4041868b013e 0xc4178027001e) (w 0x1f5c0a28332804f 0x1bbc0138784805b 0x2bc03940318006 0x13b400f80050f26)) (q (w 0xa400481cf0456 0x18f40f686ef105e 0x12ac0188003000a 0x15200fc77d003a) (w 0x1d5c00e801f000a 0x7e2c18b86803b 0x1f9c3e7802f0fc1 0xee0238784806b))) (q (q (w 0xe4407b86a30de9 0x16fc2b08273160e 0xbc6cf88c10552 0xbe18a81850976) (w 0xf60a280391a81 0x5a021cb5d03bd 0xe47bd8ac31efa 0xbc06f4017828a)) (q (w 0x17942ce8bdd146a 0x32c01e87d48073 0xe62ce8bdd0072 0x124045806305c5) (w 0x6ec380802f018e 0x4c01a8185003e 0x10a00fc781146a 0x12e443185cd11c2))))))) (q (q (q (q (q (q (w 0xe40ad8173003e 0x142f2803b0b3a 0x5a00fc0030956 0x7c3ba40178112) (w 0x7e3ab877d003a 0x1dea017c4950ef9 0xf40164035800a 0xbc18a8aab006a)) (q (w 0x1dd406f801f003a 0x1f040698014803b 0x19a00fc52f000a 0x238200ec757003a) (w 0xa452080090c7e 0x1bbc4178c6b184a 0x2c01540098006 0x1bbc00487850bee))) (q (q (w 0xc00e80050026 0xa675486f08013 0xa2015c3151b2e 0x1e1418a802b0b06) (w 0x176c41a40299852 0x1401487b10402 0x17c01d4029891e 0x1424780090052)) (q (w 0x2c0184009803a 0x1fc12c87fe8017 0x1f9c40188b10f0a 0x4c247800b00be) (w 0x442005c003000a 0xc543c28215047e 0x1ec3dc40299852 0x1ec401402b8f62)))) (q (q (q (w 0x2c01580290fce 0x14009801d0012 0x1dbc61480928013 0x1400980090eba) (w 0x1bbc00f4009803a 0x4c3e6848f1522 0x1400387c113c6 0x69c3e3400b8006)) (q (w 0x2c2c1847b1202 0x117c00987cd0a56 0x14bc3e080d113c6 0x1424780071522) (w 0x2400e87570006 0x2e00280328013 0x1dd40048d2d0069 0xc002882a8013))) (q (q (w 0x7e0018298803b 0x592014c00304ed 0xc166402b8006 0xbe00188e0805b) (w 0x3592018c0030445 0xc16140398006 0xf600180c08077 0x32b2021c00302dd)) (q (w 0xc03240458006 0x12e00184b4808f 0x1a027c0030ddd 0xc03b40078006) (w 0x14e001882e80a3 0x111202ac00310c5 0xc3c840578006 0x16e001885880b3))))) (q (q (q (q (w 0x104202ec003020d 0xc0f6405f8006 0x19600183aa80c3 0x111a034c0030529) (w 0x4d41a640038006 0x1dfa036c3151876 0xd43ab8009104e 0x1c6004877e80df)) (q (w 0x20f430782710f31 0xc5446083171746 0x160c31181851b3e 0x19940178a6680e7) (w 0x15425c85b10b9a 0x258202ac0050b3a 0xba40e540778082 0x13ec4078a7f05b2))) (q (q (w 0x13bc03b887480f3 0x24046d286c307b2 0x30842c7859f080e 0x29fc2d88043107a) (w 0x1142a78005062a 0x9a03bc18f0c46 0x3acc56a4027809e 0x1b4c221805a80f7)) (q (w 0x11c369405b8046 0x11443c2802310ae 0xb4c6164023809e 0x13402787d910ae) (w 0x123c08d83150046 0x8e038805b00de 0x143bd82190029 0x8c00ac3150012)))) (q (q (q (w 0x8e03a848f009e 0x2304307807b0ef5 0x1425d85bf1b22 0x61418a848f0012) (w 0x353c0168ef6808f 0x1f62016c03f020a 0xc543c08055009a 0x12201fc047094e)) (q (w 0xfc08d802d1c4a 0x1cc3c0402d891e 0xb4002877b00ee 0x1d403780710046) (w 0xb66838ad48047 0x54027813d15f9 0x188c41e877b1412 0x35b418a85370f0a))) (q (q (w 0x8c03780050026 0x1e143ac801c8027 0x16c02784a7006a 0x2cc3c2401d80e2) (w 0x12040f787888047 0x11e2538070807f 0x4c024c02300e1 0x1400c87ce809b)) (q (w 0x16fc307802c8033 0x188c53f880f0546 0xfc480402d830a 0xb418c831b09e6) (w 0x123c00980090032 0x188c037801d008e 0x20940214013809a 0x9943c54019800a)))))) (q (q (q (q (q (w 0x1041ec83db0e12 0x16c42e68a1903be 0x13cc05840198032 0x28d43ea806b1c0e) (w 0xfe0238778805b 0x153c24780090031 0x1ac703818f008a 0x4c01a802d007e)) (q (w 0x1bc00e8047009a 0x37c00e80471d76 0x146b94013891e 0x1dd43c180130033) (w 0x182c759878a8027 0x257c2b48bfb0802 0x6142c485b30afe 0x25b466d8d14803b))) (q (q (w 0xdac5cf402d89e6 0x12044ad860f08c6 0x1c2020c4f313ee 0x9c3b140438952) (w 0x1d82022c785000a 0x11ea026c48f109e 0xd9c38f85ef0c5a 0x62443a86850856)) (q (w 0x5a43038629070a 0xc5411d8823142a 0x8c02ac5b31016 0x11c3c98071009a) (w 0x2402280130bca 0x9a400f404d8f02 0x5ec0cb88c1005e 0x1d7c27f85b10ae6)))) (q (q (q (w 0x12c4a0802706ca 0x14026854f094e 0x1c43c2801b009e 0x97c539401b808a) (w 0x22dc16983590212 0x30bc1868a050206 0x16cc6d98a190ebe 0x143c980430ed2)) (q (w 0x4c00d85e50012 0x129c030401f892a 0x1400d863d003e 0x6e03880130bca) (w 0x1dec0c48055006d 0xc546d981690476 0x7e00985b3000a 0x4c2f287930092))) (q (q (w 0x92013c48f008e 0x243e087cf0f2a 0x30bc2d98a19009e 0x1de2012c013000a) (w 0xc6c2d9880b0082 0x7c0138025185e 0x4c2f28793091e 0x7e3c0801b008e)) (q (w 0xee41ec800d11a1 0x15cc1c0839f02f6 0x123c2d885b90ae2 0x17844058db8801b) (w 0xc5464a800d0476 0x243bc85870046 0x441b2858f0036 0x13c2ab83f306fe))))) (q (q (q (q (w 0x4c03884a7000a 0x3600f854f0096 0x161c6ab8c6f0545 0x1f043df84ef09ba) (w 0x188c00280151202 0x25c134817b0026 0x16bc0ec81e10076 0x163c1f9800d0c7a)) (q (w 0x250403285570096 0x13c00f854f094e 0x196c00985e5000a 0x1aea006c48f00e2) (w 0x383c3cb847d014a 0x374c03682d705ce 0xc5400480050ef6 0x340098589047e))) (q (q (w 0xe52008c049007e 0x1aec00080630e06 0x13143088273017e 0x1bd437f868d0796) (w 0xd3416c8971050a 0x16ec2828dd31bc2 0x162453f880f1112 0x8fc18a8071091e)) (q (w 0x44311800d1846 0x743c040018026 0x123c00480050ef6 0xa1a00ac013001a) (w 0x17a46b5401b805a 0x380c2d88dd50bce 0x188c6ef8a7f101e 0x374549401d8b12)))) (q (q (q (w 0x6ec37486f30bda 0x256c15086c9125a 0x226c27081150c86 0x377c703801d0632) (w 0x1c3b1806b01c2 0x123c00480050f82 0x442c480010c46 0x542a7855f001a)) (q (w 0x1d5a003c03f0026 0x204c00d401f80ce 0x1ac703862301c2 0x1ac00e83190b12) (w 0x153c01f8007003e 0x342478009002a 0x6400080130022 0xeba000c7750016))) (q (q (w 0xb4c014811301ca 0x1e000824f00ae 0x13c01c8053001d 0x402e87570002) (w 0x364f2877c8013 0x402b805f0eed 0x1e0038008801f 0x32004c03519d2)) (q (w 0x3c0048035000e 0x1dfc00b8778800f 0xf43c08495000e 0x2c00080510002) (w 0x3625487568013 0x26004800100a2 0x70431182eb0185 0x93c01a8f7d165a)))))))) (q (q (q (w 0x2b143b3400f800e 0x116c18689c70006 0x8fc2c483511112 0x3df459681c1001e) (w 0x1c000824f006a 0x118c27783528007 0x3e34382e3165e 0xf43f98069179e)) (q (w 0x2dd2008c0070002 0xac00889bb16d6 0x1abc37380031616 0x2cb47be86c50d92) (w 0x1c01a824f0382 0x3c0034003801a 0x394c19f8078801b 0x1b9c364800d179e))) (q (q (w 0x2c2c36286af0056 0x2cb40e086230186 0x93c01a80031efa 0x1c01e8b51000e) (w 0x394c006400f8002 0xac007823f0b12 0x1b1436486af0dce 0x7045968f7d1616)) (q (w 0x1c01a824f0006 0xe3be80090016 0xc003ca090069 0x28ac3c240038eee) (w 0xc01080590062 0xd400080290efa 0x28033000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h108 h114 h116 h122 h123 h128 h188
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4163,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,(R u37 Z1969 37),(R (R Z2910 u116 116) u128 128)⟩,⟨Z179,(R u121 Z1280 121),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3321⟩,⟨Z547,Z1544,Z2372,Z3670⟩,⟨Z943,Z1765,(R u60 Z2655 60),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),Z2016,Z3105⟩,⟨Z336,Z1358,(R u108 Z2250 108),Z3428⟩,⟨(R u108 Z606 108),(R Z1576 u15 15),Z2414,Z3811⟩,⟨Z981,Z1809,(R u114 Z2792 114),Z4038⟩⟩,⟨⟨(R u65 Z116 65),Z1201,Z2043,Z3178⟩,⟨(R u65 Z434 65),(R u21 Z1462 21),(R u37 Z2278 37),Z3517⟩,⟨(R u14 Z791 14),Z1609,(R u108 Z2462 108),Z3900⟩,⟨Z1016,(R (R Z1844 u44 44) u164 164),Z2824,Z4068⟩⟩,⟨⟨Z156,Z1226,(R u57 Z2070 57),Z3231⟩,⟨(R Z510 u78 78),Z1511,(R u14 Z2339 14),Z3612⟩,⟨Z897,(R (R Z1657 u92 92) u128 128),Z2606,Z3928⟩,⟨Z1076,(R u37 Z1908 37),(R Z2856 u117 117),Z4117⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R u37 Z1973 37),(R u57 Z2925 57)⟩,⟨Z184,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u108 Z2156 108),Z3326⟩,⟨(R Z559 u79 79),(R Z1551 u78 78),Z2385,Z3701⟩,⟨Z954,Z1774,(R u60 Z2665 60),Z4017⟩⟩,⟨⟨(R u65 Z69 65),Z1180,Z2022,(R u57 Z3117 57)⟩,⟨Z372,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 Z2256 108),Z3470⟩,⟨Z663,Z1580,(R Z2430 u79 79),Z3821⟩,⟨(R Z988 u81 81),(R Z1814 u97 97),(R u114 Z2796 114),Z4048⟩⟩,⟨⟨(R u65 Z127 65),Z1206,Z2048,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),(R Z2299 u173 173),Z3524⟩,⟨Z795,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2485 u128 128),Z3906⟩,⟨(R Z1038 u116 116),(R u108 Z1862 108),Z2837,Z4075⟩⟩,⟨⟨Z160,Z1235,(R Z2086 u33 33),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1515,Z2343,Z3639⟩,⟨Z921,Z1725,(R (R Z2616 u59 59) u179 179),Z3933⟩,⟨(R u21 Z1081 21),(R u101 Z1932 101),Z2863,Z4124⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z190,Z1331,Z2183,Z3357⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1557,Z2394,Z3755⟩,⟨(R Z962 u17 17),(R Z1787 u33 33),Z2767,Z4024⟩⟩,⟨⟨Z88,Z1190,Z2028,(R u121 Z3137 121)⟩,⟨Z403,(R (R Z1389 u92 92) u123 123),(R u108 Z2264 108),Z3495⟩,⟨(R u14 Z674 14),Z1588,Z2437,Z3854⟩,⟨Z995,Z1822,Z2806,Z4054⟩⟩,⟨⟨Z139,Z1217,Z2054,(R (R Z3205 u122 122) u128 128)⟩,⟨Z495,Z1496,(R u101 Z2322 101),Z3547⟩,⟨Z820,Z1634,(R u114 Z2574 114),Z3914⟩,⟨(R u21 Z1044 21),(R u37 Z1879 37),Z2841,Z4104⟩⟩,⟨⟨Z164,(R u57 Z1248 57),(R u121 Z2102 121),(R (R Z3259 u123 123) u128 128)⟩,⟨Z528,(R u14 Z1519 14),(R u14 Z2347 14),Z3645⟩,⟨(R u114 Z925 114),(R (R Z1737 u33 33) u50 50),(R (R Z2641 u116 116) u123 123),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u85 Z1103 85),(R u101 Z1936 101),(R (R Z2881 u64 64) u184 184),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨(R (R Z297 u69 69) u78 78),(R Z1339 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3384⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1566,(R Z2408 u15 15),Z3769⟩,⟨Z970,Z1798,(R (R Z2776 u50 50) u53 53),Z4032⟩⟩,⟨⟨(R u1 Z102 1),Z1196,Z2033,(R u121 Z3150 121)⟩,⟨(R u1 Z417 1),(R Z1393 u123 123),(R (R u108 Z2273 108) u124 124),Z3501⟩,⟨Z777,(R Z1603 u79 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3870⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2814,Z4061⟩⟩,⟨⟨Z151,Z1221,Z2062,(R (R Z3210 u122 122) u128 128)⟩,⟨Z505,Z1504,Z2332,Z3606⟩,⟨(R (R Z825 u78 78) u79 79),(R Z1653 u92 92),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3922⟩,⟨(R u85 Z1060 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2851,Z4112⟩⟩,⟨⟨Z175,(R u121 Z1268 121),Z2117,Z3317⟩,⟨(R Z538 u15 15),Z1533,Z2361,Z3663⟩,⟨(R Z930 u81 81),(R u114 Z1755 114),(R Z2646 u123 123),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u85 Z1109 85),Z1958,(R (R Z2906 u116 116) u128 128),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u37 Z1970 37),(R (R Z2911 u116 116) u128 128)⟩,⟨Z181,(R Z1282 u81 81),(R u108 Z2144 108),Z3322⟩,⟨Z548,(R Z1547 u78 78),(R Z2377 u78 78),Z3689⟩,⟨Z944,Z1770,(R u60 Z2656 60),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1169 85),Z2017,(R u57 Z3106 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 Z2251 108),Z3430⟩,⟨(R u108 Z609 108),(R Z1577 u15 15),Z2416,Z3816⟩,⟨Z982,Z1810,Z2793,Z4041⟩⟩,⟨⟨(R u65 Z117 65),Z1202,Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),(R u37 Z2284 37),Z3519⟩,⟨(R u14 Z792 14),Z1614,(R u108 Z2468 108),Z3901⟩,⟨Z1027,Z1845,(R Z2829 u53 53),Z4069⟩⟩,⟨⟨Z157,Z1227,(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z511 u78 78),(R u14 Z1512 14),Z2340,Z3613⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z1658 u92 92) u128 128),Z2610,Z3929⟩,⟨(R u21 Z1077 21),(R u37 Z1910 37),(R Z2858 u117 117),Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨Z186,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2161,Z3327⟩,⟨(R Z560 u79 79),(R Z1552 u78 78),Z2387,Z3703⟩,⟨Z956,Z1775,Z2666,Z4018⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2023,(R u57 Z3118 57)⟩,⟨Z373,Z1379,(R u108 Z2258 108),Z3488⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1583,(R Z2431 u79 79),Z3823⟩,⟨Z989,(R Z1817 u97 97),(R u114 Z2797 114),Z4049⟩⟩,⟨⟨(R u65 Z128 65),Z1213,Z2049,Z3192⟩,⟨Z455,(R u85 Z1488 85),(R u101 Z2304 101),Z3525⟩,⟨Z796,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3908⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z1867 u116 116),Z2838,Z4077⟩⟩,⟨⟨Z161,(R u57 Z1239 57),(R u121 Z2093 121),Z3252⟩,⟨Z520,(R u14 Z1516 14),(R u14 Z2344 14),Z3641⟩,⟨(R u114 Z922 114),Z1727,(R (R Z2618 u59 59) u179 179),Z3936⟩,⟨(R u21 Z1082 21),(R u101 Z1933 101),Z2869,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨Z192,(R (R Z1336 u92 92) u122 122),Z2188,Z3359⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1558,Z2399,Z3756⟩,⟨Z967,(R Z1788 u33 33),Z2768,Z4025⟩⟩,⟨⟨(R u1 Z90 1),Z1191,Z2029,(R u121 Z3138 121)⟩,⟨Z404,(R (R Z1390 u92 92) u123 123),(R u108 Z2267 108),Z3496⟩,⟨(R u14 Z681 14),Z1592,Z2439,Z3865⟩,⟨Z996,Z1824,Z2811,Z4055⟩⟩,⟨⟨Z141,Z1218,Z2056,(R (R Z3206 u122 122) u128 128)⟩,⟨Z499,Z1500,Z2325,Z3550⟩,⟨Z821,Z1635,(R u114 Z2586 114),Z3916⟩,⟨(R u21 Z1046 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4105⟩⟩,⟨⟨Z172,(R u57 Z1251 57),(R u121 Z2106 121),(R (R Z3260 u123 123) u128 128)⟩,⟨Z532,(R u14 Z1520 14),(R u14 Z2348 14),Z3649⟩,⟨(R u114 Z927 114),(R u114 Z1750 114),(R (R Z2642 u116 116) u123 123),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u85 Z1104 85),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1158 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1340 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424⟩,⟨(R u108 Z598 108),Z1571,Z2409,Z3773⟩,⟨Z971,Z1799,(R (R Z2778 u50 50) u53 53),Z4033⟩⟩,⟨⟨(R u1 Z103 1),Z1197,Z2034,(R Z3155 u117 117)⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),(R (R u108 Z2274 108) u124 124),Z3503⟩,⟨(R u14 Z788 14),(R Z1605 u79 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3871⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1841 u164 164),Z2815,Z4063⟩⟩,⟨⟨Z152,Z1222,Z2063,Z3211⟩,⟨(R Z506 u78 78),(R u14 Z1506 14),(R u14 Z2333 14),Z3608⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),(R (R u114 Z2592 114) u122 122),Z3923⟩,⟨(R u85 Z1062 85),Z1905,Z2852,Z4113⟩⟩,⟨⟨Z176,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨Z541,Z1537,Z2366,Z3665⟩,⟨Z936,(R u114 Z1757 114),(R u60 Z2652 60),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u85 Z1110 85),(R u37 Z1959 37),(R (R Z2907 u116 116) u128 128),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4167,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨Z182,Z1288,(R u108 Z2147 108),Z3323⟩,⟨Z554,(R Z1549 u78 78),Z2382,Z3690⟩,⟨Z945,Z1771,Z2657,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2019,(R u57 Z3111 57)⟩,⟨Z353,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 Z2253 108),Z3445⟩,⟨(R Z612 u92 92),(R Z1578 u15 15),Z2420,Z3817⟩,⟨(R Z983 u81 81),Z1811,Z2794,Z4043⟩⟩,⟨⟨(R u65 Z118 65),Z1203,Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),(R u37 Z2287 37),Z3521⟩,⟨(R u14 Z793 14),Z1620,(R u108 Z2474 108),Z3902⟩,⟨(R Z1036 u92 92),(R u108 Z1849 108),(R Z2830 u53 53),Z4070⟩⟩,⟨⟨Z158,Z1228,(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1513,Z2341,Z3632⟩,⟨(R (R Z908 u17 17) u50 50),Z1712,Z2613,Z3930⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),Z2859,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1141 21),(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨Z187,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3328⟩,⟨Z565,Z1553,Z2388,Z3752⟩,⟨(R Z957 u17 17),Z1782,(R u60 Z2667 60),Z4019⟩⟩,⟨⟨(R u65 Z71 65),Z1187,Z2025,(R Z3129 u53 53)⟩,⟨(R Z375 u136 136),Z1381,(R u108 Z2260 108),Z3489⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1584,(R Z2433 u79 79),Z3824⟩,⟨Z990,Z1818,(R u114 Z2798 114),Z4050⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2051,Z3193⟩,⟨Z488,(R u85 Z1490 85),(R u101 Z2310 101),Z3545⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3909⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1873 37),Z2839,Z4078⟩⟩,⟨⟨Z162,(R u57 Z1242 57),(R u121 Z2096 121),Z3257⟩,⟨Z521,(R u14 Z1517 14),(R u14 Z2345 14),Z3642⟩,⟨Z923,Z1730,(R (R Z2619 u59 59) u179 179),Z3938⟩,⟨(R u21 Z1083 21),(R u101 Z1934 101),Z2875,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1154 u151 151),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨Z193,(R (R Z1337 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3372⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1560,(R Z2404 u15 15),Z3757⟩,⟨Z968,(R Z1791 u33 33),Z2769,Z4027⟩⟩,⟨⟨(R u1 Z91 1),Z1193,Z2030,(R u121 Z3143 121)⟩,⟨Z405,(R (R Z1391 u92 92) u123 123),(R (R u108 Z2270 108) u124 124),Z3498⟩,⟨(R u14 Z687 14),Z1597,Z2444,Z3866⟩,⟨Z1001,Z1825,Z2812,Z4056⟩⟩,⟨⟨Z149,Z1219,Z2057,(R (R Z3207 u122 122) u128 128)⟩,⟨Z500,Z1501,Z2329,Z3557⟩,⟨Z822,Z1640,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3917⟩,⟨(R u21 Z1050 21),(R u101 Z1889 101),Z2849,Z4107⟩⟩,⟨⟨Z173,(R Z1256 u17 17),(R u121 Z2109 121),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z533 u15 15),Z1527,(R u14 Z2349 14),Z3651⟩,⟨(R u114 Z928 114),(R u114 Z1752 114),(R (R Z2644 u116 116) u123 123),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u85 Z1106 85),(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1159 85),Z2009,(R u121 Z2944 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1341,Z2211,Z3425⟩,⟨(R u108 Z600 108),(R Z1574 u15 15),Z2411,Z3774⟩,⟨Z972,Z1801,(R u114 Z2790 114),Z4034⟩⟩,⟨⟨(R u1 Z104 1),Z1199,Z2035,Z3158⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),(R (R u108 Z2275 108) u124 124),Z3505⟩,⟨(R u14 Z789 14),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3895⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2816,Z4064⟩⟩,⟨⟨Z154,Z1223,Z2064,Z3225⟩,⟨(R Z507 u78 78),Z1507,Z2335,Z3610⟩,⟨Z894,(R (R Z1655 u92 92) u128 128),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3924⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R Z2853 u117 117),Z4114⟩⟩,⟨⟨Z177,(R u121 Z1274 121),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3319⟩,⟨Z542,Z1539,Z2367,Z3666⟩,⟨Z941,(R u114 Z1758 114),Z2653,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u85 Z1111 85),(R u37 Z1960 37),(R Z2908 u116 116),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨Z183,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2152,Z3325⟩,⟨Z558,(R Z1550 u78 78),Z2383,Z3694⟩,⟨Z946,Z1773,(R u60 Z2664 60),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),Z2021,(R u57 Z3112 57)⟩,⟨Z370,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2254 108),Z3446⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1579 u15 15),Z2425,Z3820⟩,⟨(R Z985 u81 81),(R Z1813 u97 97),Z2795,Z4046⟩⟩,⟨⟨(R u65 Z125 65),Z1205,Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u85 Z1482 85),(R u37 Z2290 37),Z3522⟩,⟨Z794,(R (R Z1627 u28 28) u160 160),(R u108 Z2479 108),Z3903⟩,⟨(R (R Z1037 u92 92) u116 116),(R u108 Z1859 108),(R Z2832 u53 53),Z4072⟩⟩,⟨⟨Z159,Z1231,(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z515,(R u14 Z1514 14),(R u14 Z2342 14),Z3635⟩,⟨Z920,Z1723,(R (R Z2615 u59 59) u179 179),Z3931⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),Z2862,Z4123⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨Z189,Z1320,Z2170,Z3352⟩,⟨Z570,Z1554,Z2390,Z3754⟩,⟨(R Z959 u17 17),Z1785,Z2753,Z4022⟩⟩,⟨⟨Z87,Z1189,Z2026,(R u121 Z3132 121)⟩,⟨Z400,Z1384,(R u108 Z2262 108),Z3491⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1586,Z2435,Z3825⟩,⟨Z992,Z1819,(R Z2803 u117 117),Z4053⟩⟩,⟨⟨(R u65 Z130 65),Z1216,Z2052,Z3204⟩,⟨Z489,(R u85 Z1493 85),(R u101 Z2311 101),Z3546⟩,⟨(R Z802 u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3911⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1875 37),Z2840,Z4103⟩⟩,⟨⟨Z163,(R u57 Z1245 57),(R u121 Z2100 121),(R (R Z3258 u123 123) u128 128)⟩,⟨Z522,Z1518,Z2346,Z3644⟩,⟨(R u114 Z924 114),(R (R Z1735 u33 33) u50 50),Z2639,Z3939⟩,⟨(R u21 Z1085 21),(R u101 Z1935 101),(R (R Z2880 u64 64) u184 184),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨(R Z270 u5 5),(R (R Z1338 u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1562,(R Z2406 u15 15),Z3765⟩,⟨Z969,Z1797,Z2773,Z4030⟩⟩,⟨⟨(R u1 Z92 1),Z1195,Z2031,(R u121 Z3144 121)⟩,⟨Z406,(R (R Z1392 u92 92) u123 123),(R (R u108 Z2272 108) u124 124),Z3500⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R Z1600 u79 79),Z2450,Z3868⟩,⟨(R (R Z1010 u28 28) u148 148),Z1831,Z2813,Z4058⟩⟩,⟨⟨Z150,Z1220,Z2059,(R Z3209 u122 122)⟩,⟨Z501,(R u14 Z1503 14),Z2330,Z3560⟩,⟨Z823,Z1646,(R (R (R u114 Z2589 114) u116 116) u122 122),(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1895 101),Z2850,Z4110⟩⟩,⟨⟨Z174,(R u121 Z1265 121),(R Z2112 u97 97),(R Z3263 u123 123)⟩,⟨(R Z534 u15 15),Z1530,Z2358,Z3661⟩,⟨(R u114 Z929 114),(R u114 Z1754 114),(R (R Z2645 u116 116) u123 123),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u85 Z1107 85),(R u101 Z1939 101),Z2901,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1166 85),Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z332,Z1355,(R Z2222 u123 123),Z3427⟩,⟨(R u108 Z604 108),Z1575,Z2413,Z3810⟩,⟨Z980,Z1808,(R u114 Z2791 114),Z4035⟩⟩,⟨⟨(R u65 Z115 65),Z1200,Z2042,Z3168⟩,⟨(R (R Z429 u10 10) u137 137),(R u21 Z1458 21),Z2276,Z3506⟩,⟨(R u14 Z790 14),Z1608,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2823,Z4067⟩⟩,⟨⟨Z155,Z1225,(R u57 Z2067 57),Z3227⟩,⟨(R Z508 u78 78),(R u14 Z1510 14),(R u14 Z2336 14),Z3611⟩,⟨Z895,(R Z1656 u128 128),Z2594,Z3925⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1907 37),(R Z2855 u117 117),Z4115⟩⟩,⟨⟨Z178,(R u121 Z1277 121),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3320⟩,⟨Z546,Z1541,Z2369,Z3668⟩,⟨Z942,(R Z1760 u97 97),Z2654,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u85 Z1112 85),(R u37 Z1961 37),(R Z2909 u128 128),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
