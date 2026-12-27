import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564839) (lf 1585320401457348640) (lf 3195211)) (node (lf 10182981059645083369476) (lf 1581121) (lf 69826438291535) (lf 3383707)) (node (lf 11342749829) (lf 15906513101) (lf 17114833147) (lf 16912769148)) (node (lf 16040452263) (lf 1540282755446358086) (lf 3293443) (lf 139652204838996))) (node (node (lf 13221568645) (lf 12819325107) (lf 15839543460) (lf 3473751)) (node (lf 12684845197) (lf 811075) (lf 1974385) (lf 126453501706256)) (node (lf 26940786647049) (lf 14966972615) (lf 139104127525053) (lf 139649252048936)) (node (lf 62125695639569) (lf 1810525) (lf 3277077) (lf 16644882534))) (node (node (lf 22541666230281) (lf 16980091067) (lf 1071983720075411622) (lf 3539297)) (node (lf 1318945) (lf 1630279) (lf 141303419347121) (lf 15435874328)) (node (lf 483375) (lf 132505178595473) (lf 1153061708313116862) (lf 116561118134336)) (node (lf 132503030800529) (lf 16980353243) (lf 3457321) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 12953575611) (lf 16175177933) (lf 3482023)) (node (lf 319523) (lf 12175328519692063703106) (lf 2056371) (lf 14227767331)) (node (lf 15906250925) (lf 6107619411) (lf 141304224686273) (lf 15436636262)) (node (lf 33538661720085) (lf 69825364451415) (lf 3277119) (lf 33538661720085)))) (node (node (node (lf 9518817198302440767492) (lf 16711622837) (lf 141302345474257) (lf 3342667)) (node (lf 117110136283269) (lf 1441187619047604256) (lf 132507192058063) (lf 3506559)) (node (lf 12148056197) (lf 15906480269) (lf 17114816699) (lf 105564391079976)) (node (lf 1450033) (lf 1794139) (lf 3416479) (lf 1925206))) (node (node (lf 11074183301) (lf 35738222026805) (lf 1892455) (lf 3391835)) (node (lf 990895282853200020) (lf 1859779) (lf 62129856716849) (lf 138548129792016)) (node (lf 10920940892388331929636) (lf 16040714383) (lf 1139548160517701820) (lf 116560312827956)) (node (lf 132503030849705) (lf 53332555767885) (lf 3473689) (lf 2031723))) (node (node (lf 9731907717) (lf 139101174472877) (lf 876643) (lf 3424615)) (node (lf 53330676293649) (lf 12027664488512300269574) (lf 9445818464107209818288) (lf 2031640)) (node (lf 1417379) (lf 132506252353741) (lf 141304359002337) (lf 12885778496)) (node (lf 8855234388183685070992) (lf 139103322218701) (lf 3244331) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850312) (lf 1581247) (lf 132507057627309) (lf 3252619)) (node (lf 1368227) (lf 1695939) (lf 137454121795762) (lf 15033172003)) (node (lf 15906349229) (lf 1744981) (lf 141303956119745) (lf 16912449603)) (node (lf 1387141674136010772) (lf 15101321435) (lf 3375425) (lf 1387141674136010772)))) (node (node (node (lf 1089541) (lf 106115288703145) (lf 9445746397716005126304) (lf 3391829)) (node (lf 153933775577108) (lf 7121298999747529801888) (lf 132507191861423) (lf 92368640737296)) (node (lf 56627600613383) (lf 6376005711) (lf 1711436586065690716) (lf 11274993704)) (node (lf 35737416622097) (lf 6376087635) (lf 3547567) (lf 17046683734))) (node (node (lf 2617319431) (lf 68723839311925) (lf 13208364209916567142438) (lf 3211615)) (node (lf 1319067) (lf 1679557) (lf 13577312605488510992464) (lf 11274616856)) (node (lf 101716168319113) (lf 62128917192721) (lf 1720444884832075838) (lf 12080472116)) (node (lf 106114751766697) (lf 12839366271999406669900) (lf 3195163) (lf 17046683755))) (node (node (lf 9731940485) (lf 16980091061) (lf 1925347) (lf 3309933)) (node (lf 1843361) (lf 14027382981) (lf 1007699) (lf 11275624488)) (node (lf 1053944579064430754) (lf 15101206673) (lf 141304358969537) (lf 138551351017536)) (node (lf 1466419) (lf 16980353237) (lf 3375413) (lf 1466419))) (node (node (lf 29138736029715) (lf 17114341567) (lf 139104127393965) (lf 3375485)) (node (lf 29140078370853) (lf 1679437) (lf 2039992) (lf 876579)) (node (lf 4228259887) (lf 1531270608053633044) (lf 9482770506746634698944) (lf 14227783764)) (node (lf 846777897163571348) (lf 17114587355) (lf 3506497) (lf 846777897163571348)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 13060772241828601151522) (lf 3539285)) (node (lf 155035032051730) (lf 9445602263833815416992) (lf 140203773255855) (lf 13087408144)) (node (lf 15503581351) (lf 7449862223) (lf 141304224768237) (lf 15771959336)) (node (lf 35737416605713) (lf 14967070931) (lf 3326217) (lf 131956428636256))) (node (node (lf 1122313) (lf 12953559227) (lf 130857387704518) (lf 3440993)) (node (lf 1826971) (lf 1613957) (lf 13577312604388730732592) (lf 1597464)) (node (lf 828755251310133384) (lf 16174948559) (lf 141304358985967) (lf 138550545711156)) (node (lf 132504104607917) (lf 139103322218715) (lf 3326241) (lf 139654083887216))) (node (node (lf 11745239183) (lf 69823350956091) (lf 68727060930605) (lf 3285391)) (node (lf 12953329809) (lf 114362498449544) (lf 679987) (lf 12886237248)) (node (lf 7315365933) (lf 1728595) (lf 141304224751857) (lf 704579)) (node (lf 12550840499) (lf 69825498701915) (lf 3506485) (lf 12550840499))) (node (node (lf 46730922074117) (lf 1564847) (lf 62129856897103) (lf 3473789)) (node (lf 99517413531813) (lf 6241755205) (lf 8389615707) (lf 16107462768)) (node (lf 7449600047) (lf 120960574963860) (lf 3187075) (lf 15772319828)) (node (lf 12416606375) (lf 53332690051153) (lf 3211591) (lf 12416606375))))) (node (node (node (node (lf 286725) (lf 104465954128038) (lf 1585320401457250336) (lf 3244363)) (node (lf 12147925125) (lf 35738356260897) (lf 69826438291503) (lf 3408255)) (node (lf 99517413499013) (lf 15906480325) (lf 16980599003) (lf 17046683683)) (node (lf 16040583343) (lf 188022797295698) (lf 3318163) (lf 15033172054))) (node (node (lf 10000375941) (lf 16845889723) (lf 15168209060) (lf 3490135)) (node (lf 14832328845) (lf 1614019) (lf 62129856946257) (lf 9664552976)) (node (lf 57727649128485) (lf 16040714439) (lf 1153060609606910172) (lf 105565196386356)) (node (lf 62126769446929) (lf 53332555817045) (lf 3375385) (lf 138553901154406))) (node (node (lf 9739988966106397196292) (lf 12953559221) (lf 62129454243881) (lf 3228003)) (node (lf 35736342700049) (lf 56630687948871) (lf 1153054011731837136) (lf 876568)) (node (lf 876591) (lf 15101206733) (lf 1148555359906676926) (lf 12885606464)) (node (lf 132504104607889) (lf 123709890928845) (lf 3522857) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 12953575611) (lf 16175177901) (lf 3539313)) (node (lf 417827) (lf 1695949) (lf 1859795) (lf 14228414548)) (node (lf 12684992677) (lf 5839151123) (lf 141304224555201) (lf 16107724912)) (node (lf 1387141674136125476) (lf 69825364418639) (lf 3309887) (lf 1387141674136125476)))) (node (node (node (lf 1335429) (lf 12953526441) (lf 1153045214564942032) (lf 3178833)) (node (lf 116560313360516) (lf 1441187618913386528) (lf 132507192058031) (lf 3539327)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 9372081034554964132026) (lf 11274838056)) (node (lf 35737416622121) (lf 6376104027) (lf 3449251) (lf 16107044950))) (node (node (lf 13221666949) (lf 68723839311931) (lf 13208364209916567371846) (lf 3178845)) (node (lf 990895282853200012) (lf 1613893) (lf 62129722695761) (lf 139647641436176)) (node (lf 10920940888539839889416) (lf 1712209) (lf 1153060608667254972) (lf 12080300084)) (node (lf 106114751783057) (lf 68725987057749) (lf 3490073) (lf 2031851))) (node (node (lf 11342520453) (lf 16980123837) (lf 1007723) (lf 3457383)) (node (lf 1297089473536073744) (lf 12027736546106338197510) (lf 1153054011731607728) (lf 16912449560)) (node (lf 1925293) (lf 123709085556881) (lf 141304359002305) (lf 15772155968)) (node (lf 8855301943827497320592) (lf 15101305037) (lf 3260715) (lf 8855301943827497320592))) (node (node (lf 7674638256168252833928) (lf 17114341567) (lf 16980484301) (lf 3449251)) (node (lf 1466531) (lf 1794255) (lf 2097401) (lf 15033720928)) (node (lf 15906218125) (lf 51132995510293) (lf 141303419248833) (lf 16913031292)) (node (lf 101716973740197) (lf 140202833862863) (lf 3408193) (lf 101716973740197)))) (node (node (node (lf 1409359877) (lf 136901614280873) (lf 1153045214564843680) (lf 3424597)) (node (lf 153933305774088) (lf 9445602264933595545760) (lf 140203773452495) (lf 98965710602256)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 1711436586065690684) (lf 123156577386536)) (node (lf 62126769446959) (lf 104576584825608357357961242) (lf 3383707) (lf 126458870415456))) (node (node (lf 4764803079) (lf 68723839311917) (lf 13208364209366475784230) (lf 3318163)) (node (lf 1826977) (lf 13758931077) (lf 13577312605488510992432) (lf 12080021528)) (node (lf 6789194545579406164104) (lf 12396644407632502292496) (lf 1720444884831944766) (lf 15772057652)) (node (lf 97318390276241) (lf 12839492374438441861196) (lf 3244315) (lf 17047576702))) (node (node (lf 11611021453) (lf 16980091053) (lf 2056427) (lf 3342701)) (node (lf 12953329809) (lf 13356277897) (lf 1007667) (lf 12080021539)) (node (lf 1417261) (lf 16174948497) (lf 141304358904033) (lf 139650862661696)) (node (lf 3959857203) (lf 16980353229) (lf 3391797) (lf 3959857203))) (node (node (lf 46730922074131) (lf 1564859) (lf 9298240007368015970476) (lf 3391869)) (node (lf 29139809902597) (lf 5436448837) (lf 17181909176) (lf 1335403)) (node (lf 7449485359) (lf 1531274456545656852) (lf 9482770504547611443392) (lf 123159530176596)) (node (lf 828761849185206420) (lf 17114587343) (lf 3522881) (lf 828761849185206420)))) (node (node (node (lf 4630814725) (lf 4094124059) (lf 1892579) (lf 3359063)) (node (lf 155037179789339) (lf 565315) (lf 8855513644349823500462) (lf 116557896908816)) (node (lf 1035923583082487970) (lf 14027448519) (lf 141304224768221) (lf 131952670539816)) (node (lf 62126769446957) (lf 14967070875) (lf 3391763) (lf 16644833376))) (node (node (lf 13745036271623) (lf 139101174472891) (lf 130857387704486) (lf 3473761)) (node (lf 12819062927) (lf 14295867589) (lf 141303419363565) (lf 14227767320)) (node (lf 828759099802173576) (lf 14027448465) (lf 141304358887647) (lf 139650057355316)) (node (lf 132503030833297) (lf 15101305051) (lf 3309861) (lf 16913465468))) (node (node (lf 13892722831) (lf 69823350956079) (lf 13429734148749316948012) (lf 3375473)) (node (lf 15100813457) (lf 13289160840) (lf 1666398938913718322) (lf 548899)) (node (lf 11879686309) (lf 5839167571) (lf 141304224751841) (lf 1597526)) (node (lf 1532083) (lf 53332690001999) (lf 3522869) (lf 1532083))) (node (node (lf 46732801155093) (lf 17114325167) (lf 62129856897071) (lf 3506557)) (node (lf 11611218085) (lf 7315497029) (lf 8389615675) (lf 2031651)) (node (lf 11879702695) (lf 117112082825364) (lf 3227907) (lf 131955623329876)) (node (lf 12819308711) (lf 53332689952801) (lf 3227975) (lf 12819308711))))) (node (node (node (node (lf 155655) (lf 12953526453) (lf 1585320401323032608) (lf 3260747)) (node (lf 14295408773) (lf 1441187619047702576) (lf 110620845065368920025317422) (lf 3441023)) (node (lf 12148121765) (lf 15906611405) (lf 16980598971) (lf 17046986878)) (node (lf 16040452239) (lf 188022327492678) (lf 3326211) (lf 15435874390))) (node (node (lf 11074117765) (lf 9224227824150620029082) (lf 129757540286628) (lf 3539287)) (node (lf 846764701211852940) (lf 1630403) (lf 62129856946225) (lf 131951059927056)) (node (lf 57727112224777) (lf 13893165199) (lf 1153060609606910140) (lf 12080144436)) (node (lf 106114751783081) (lf 68725987057755) (lf 3408153) (lf 16107044971))) (node (node (lf 9740061023700435124228) (lf 139101174472885) (lf 893035) (lf 3359079)) (node (lf 53328528744465) (lf 56630151012359) (lf 1153054011731837104) (lf 1925144)) (node (lf 10994736881380318609442) (lf 16174948557) (lf 141304359002361) (lf 123158187999296)) (node (lf 7084346957107568115856) (lf 139103322218709) (lf 3162411) (lf 7084346957107568115856))) (node (node (lf 7674638247921714299016) (lf 140200686117051) (lf 139104396091597) (lf 3359091)) (node (lf 811043) (lf 1679555) (lf 1859763) (lf 704547)) (node (lf 11611185293) (lf 14698586323) (lf 141303956250849) (lf 2031683)) (node (lf 1387141674136125460) (lf 12913288357932669026382) (lf 3326271) (lf 1387141674136125460)))) (node (node (node (lf 1597573) (lf 16711688377) (lf 1013431976714698912) (lf 3211601)) (node (lf 18143619751945) (lf 106115557171377) (lf 140203907735759) (lf 9663873040)) (node (lf 1368103) (lf 1695823) (lf 2072701) (lf 13087604776)) (node (lf 26941189333009) (lf 6241869907) (lf 3482023) (lf 2031702))) (node (node (lf 13221798021) (lf 68723570860085) (lf 13208364209916567371814) (lf 3277149)) (node (lf 990895282450497676) (lf 1459208065340948484) (lf 62129722695729) (lf 286744)) (node (lf 10920940892388331929608) (lf 62128917192783) (lf 2089087) (lf 123157382692916)) (node (lf 132504104607919) (lf 68725987057741) (lf 3522841) (lf 16912449643))) (node (node (lf 11342585993) (lf 12685058221) (lf 1941739) (lf 3506535)) (node (lf 1319057) (lf 15503843527) (lf 1153054011597390000) (lf 17046683672)) (node (lf 1433763) (lf 132505178579089) (lf 141304358969585) (lf 131954281152576)) (node (lf 8855301943827497287824) (lf 16980386013) (lf 3309867) (lf 8855301943827497287824))) (node (node (lf 10109185075051814354963) (lf 12953575599) (lf 16980484269) (lf 3187075)) (node (lf 1859747) (lf 1794243) (lf 17181909176) (lf 15435874339)) (node (lf 1433647) (lf 1531274456545771588) (lf 9482770506747171700960) (lf 17046683715)) (node (lf 103916265447589) (lf 15101321423) (lf 3440961) (lf 103916265447589)))) (node (node (node (lf 4630585349) (lf 136902151184553) (lf 1153045214430625952) (lf 3473749)) (node (lf 153933775577096) (lf 9445602264933595480224) (lf 140203773452463) (lf 105562780467216)) (node (lf 11745435815) (lf 6375989319) (lf 1711436586065559612) (lf 126455112319016)) (node (lf 35737416605737) (lf 14967087323) (lf 3408135) (lf 15033262176))) (node (node (lf 4765048839) (lf 68723570810925) (lf 127008828350631) (lf 3375457)) (node (lf 1269903) (lf 1745093) (lf 13577312605488510795824) (lf 12885426200)) (node (lf 828759099802173604) (lf 12396716465226540220432) (lf 1720444884026638398) (lf 131953475846196)) (node (lf 132503030833321) (lf 12839492372788973043788) (lf 3293467) (lf 16644964464))) (node (node (lf 13758505101) (lf 9298023808194401697964) (lf 1941613) (lf 3162479)) (node (lf 15100813457) (lf 13960265924) (lf 811091) (lf 12080930868)) (node (lf 3288703013) (lf 132506252353681) (lf 141304358904001) (lf 14227767363)) (node (lf 3557187603) (lf 1826911) (lf 3424565) (lf 3557187603))) (node (node (lf 46732801122323) (lf 17114325179) (lf 1957999) (lf 3416479)) (node (lf 29140078338053) (lf 6241787981) (lf 2056315) (lf 1925283)) (node (lf 4228243495) (lf 117112149942421) (lf 9482761497348356702400) (lf 126458065109076)) (node (lf 846776247694688404) (lf 1144037465621479630) (lf 3547567) (lf 846776247694688404)))) (node (node (node (lf 10000343173) (lf 4228341787) (lf 15906414757) (lf 3408215)) (node (lf 1532059) (lf 581699) (lf 9372026984762365821102) (lf 9664380944)) (node (lf 1384489) (lf 14966989007) (lf 141304224653533) (lf 16644374568)) (node (lf 35737416572945) (lf 14698569883) (lf 3522835) (lf 138553498501216))) (node (node (lf 22541666164743) (lf 12685107381) (lf 127008761233574) (lf 3490145)) (node (lf 14966546575) (lf 13758931077) (lf 141303419363537) (lf 704536)) (node (lf 828759099802157192) (lf 132506252353743) (lf 1153061709118554302) (lf 12885450816)) (node (lf 106114751733905) (lf 139103053766869) (lf 3227943) (lf 17047683198))) (node (node (lf 13892968591) (lf 1432179870104240174) (lf 13429788191944845393964) (lf 3408241)) (node (lf 15101075617) (lf 13960265864) (lf 2056419) (lf 1335363)) (node (lf 12685025453) (lf 6107603027) (lf 141304224751809) (lf 15033172035)) (node (lf 1482805) (lf 69825498701911) (lf 3178813) (lf 1482805))) (node (node (lf 46732801122309) (lf 2089151) (lf 69826572574799) (lf 3539325)) (node (lf 99517145063557) (lf 7315628109) (lf 8523833435) (lf 2031779)) (node (lf 12819243183) (lf 990909030104334484) (lf 3252619) (lf 16644735060)) (node (lf 1564857) (lf 53332555735073) (lf 3342663) (lf 1564857))))) (node (node (node (node (lf 286727) (lf 12416622761) (lf 141302345490653) (lf 3293515)) (node (lf 14295670933) (lf 1441187619047702560) (lf 140203907735783) (lf 3473791)) (node (lf 11611185285) (lf 14832738445) (lf 17114816731) (lf 98967321215016)) (node (lf 8781505959783715618958) (lf 188022797295686) (lf 3350935) (lf 876630))) (node (node (lf 13221601413) (lf 1548349) (lf 15839297700) (lf 3359067)) (node (lf 990879889287708812) (lf 1728707) (lf 62129856913489) (lf 16644177936)) (node (lf 10920688686960707141640) (lf 16040845519) (lf 1153060609606779068) (lf 13087703092)) (node (lf 97318524493969) (lf 68725718605909) (lf 3424537) (lf 16108052592))) (node (node (lf 92918464454789) (lf 12953559213) (lf 909419) (lf 3408231)) (node (lf 53330676293657) (lf 56630687883271) (lf 1085498367919390896) (lf 16107044888)) (node (lf 1433773) (lf 14027432081) (lf 141304359002353) (lf 126456722931776)) (node (lf 8855301943827497320616) (lf 15101305045) (lf 3195179) (lf 8855301943827497320616))) (node (node (lf 7674638256168252850316) (lf 12953575599) (lf 139104396091565) (lf 3391859)) (node (lf 1351843) (lf 1794253) (lf 1728691) (lf 1335382)) (node (lf 15906218149) (lf 119860996235458) (lf 141303956250817) (lf 2031811)) (node (lf 1387137825643986964) (lf 140202833862875) (lf 3350935) (lf 1387137825643986964)))) (node (node (node (lf 13020446852) (lf 16711622825) (lf 1153045214564941984) (lf 3375445)) (node (lf 1261025489527668744) (lf 141300197728433) (lf 140203907735727) (lf 10939924496)) (node (lf 56628003282983) (lf 5436465223) (lf 68726792364093) (lf 116559507521576)) (node (lf 62125695688745) (lf 6241869851) (lf 3514795) (lf 16912449622))) (node (node (lf 7231862348606289805445) (lf 35738221977645) (lf 13208337187768711561254) (lf 3293533)) (node (lf 990895282853150860) (lf 14295867589) (lf 62129454063665) (lf 1335320)) (node (lf 10920940892388331913224) (lf 62128917192781) (lf 1720444884832075870) (lf 126455917625396)) (node (lf 132503030849681) (lf 68725718556749) (lf 3162395) (lf 16913358972))) (node (node (lf 92368641532036) (lf 139100905971885) (lf 1958123) (lf 3178861)) (node (lf 1581217) (lf 126457663250626) (lf 1007715) (lf 11274616867)) (node (lf 1532079) (lf 16175079633) (lf 141304358969569) (lf 16644571200)) (node (lf 8855301943827363070096) (lf 14832804045) (lf 3326251) (lf 8855301943827363070096))) (node (node (lf 1220629) (lf 140200686117039) (lf 15906480301) (lf 3219847)) (node (lf 1351717) (lf 1053962173398220994) (lf 17181909176) (lf 15436374118)) (node (lf 3288719399) (lf 1531274456545771540) (lf 9482770506747171700928) (lf 17047249022)) (node (lf 846777897163571364) (lf 17114603743) (lf 3473729) (lf 846777897163571364)))) (node (node (node (lf 2483200005) (lf 1116998273120764072) (lf 1859683) (lf 3490133)) (node (lf 1261025489527668744) (lf 9445602264933327044768) (lf 131407143362735) (lf 9664225296)) (node (lf 15503532199) (lf 7449731143) (lf 1711436585126035516) (lf 11275165736)) (node (lf 26941055115281) (lf 14832853203) (lf 3178761) (lf 15772418144))) (node (node (lf 9666409167489381498887) (lf 11658630518499585720364) (lf 131407143297191) (lf 3408225)) (node (lf 1564827) (lf 14295801989) (lf 13577312605488242360368) (lf 548888)) (node (lf 792726454291169416) (lf 15101206735) (lf 14093884496544365527102) (lf 16644472884)) (node (lf 106114751766673) (lf 123709890978005) (lf 3277089) (lf 138554572243056))) (node (node (lf 13758472325) (lf 1564735) (lf 68727060930637) (lf 3211631)) (node (lf 15101075617) (lf 114362498449544) (lf 811059) (lf 12885426211)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 141304358772929) (lf 14228676692)) (node (lf 1482931) (lf 53332690034775) (lf 3473717) (lf 1482931))) (node (node (lf 29138736029701) (lf 17114325179) (lf 69826572574823) (lf 3441021)) (node (lf 10773096719422698307588) (lf 7315529805) (lf 8523849851) (lf 16107044899)) (node (lf 4228243471) (lf 120960574963908) (lf 3162371) (lf 14227955796)) (node (lf 846777897163456660) (lf 1843297) (lf 3178821) (lf 846777897163456660)))) (node (node (node (lf 11074084997) (lf 12685107355) (lf 15839543492) (lf 3424599)) (node (lf 1794203) (lf 680003) (lf 9372022478413690945710) (lf 123154966773776)) (node (lf 26940786663461) (lf 16040730831) (lf 141304224653501) (lf 138549740404776)) (node (lf 62126769446953) (lf 9224371956933029675162) (lf 3178773) (lf 139653010145376))) (node (node (lf 22541666164741) (lf 139100906021045) (lf 130857387475110) (lf 3514795)) (node (lf 999903581619568782) (lf 14295801989) (lf 141303419347153) (lf 15033171992)) (node (lf 385069) (lf 123709085573265) (lf 1153061709118423230) (lf 13087801408)) (node (lf 132504104607913) (lf 14832853205) (lf 3408169) (lf 139654889193596))) (node (node (lf 44532435656713) (lf 1432213954964701230) (lf 16980517101) (lf 3457393)) (node (lf 303139) (lf 13960249480) (lf 2056403) (lf 1597603)) (node (lf 11879686285) (lf 5704933395) (lf 141304224686305) (lf 15033983072)) (node (lf 33538661834789) (lf 69825498701903) (lf 3211583) (lf 33538661834789))) (node (node (lf 10182981044251920580612) (lf 17114325167) (lf 69826572574767) (lf 3359103)) (node (lf 12148088997) (lf 14832771277) (lf 8523833403) (lf 16912449571)) (node (lf 16040468655) (lf 120960574849172) (lf 3260675) (lf 138552693194836)) (node (lf 1515687) (lf 1585320401457348688) (lf 3162443) (lf 1515687))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0616183db0701 0x18e23e1c3d10a51 0x14ca31cc5a70cd6 0xd6c1c147c589ee) (w 0x99413781508f8f 0x1f26268853284cb 0x1f2e2c9861b070d 0x7923e6c0950b46)) (q (w 0x1a0430d47cf80f6 0x1f4e33a86728fa3 0xfc00447d58c6e 0xe5417747d7807a) (w 0xc1e05280a9060e 0x148a3ecc4770a61 0x1f7628187db88be 0xe0c3efc7d10b45))) (q (q (w 0xfb41f482ee8fc3 0x1f9626c83828fc7 0xddc1bc802b001d 0x1fa626f83788fcf) (w 0xdba3f5c5010a45 0x1a0433f47ed86b6 0x1fae2a287ea8fdf 0x1d123f8c21309e1)) (q (w 0x1d423f9c55d0ab6 0x1fd63f9879d0ad2 0x9b6131826d02a1 0x1fde280854b0a4d) (w 0x186c3fcc6810c1d 0x1e6c06b874e8ff7 0x1ffe33a85ea8ffb 0x20062a885450ea1)))) (q (q (q (w 0x20043df855d0ea5 0x201633786009007 0x18d2403c5010a4d 0x202e33f88098d02) (w 0x19962c9866509b5 0x1d3a406c54509d5 0x200c3dd87bd0a96 0x204633a8610901f)) (q (w 0x202430d48138c6e 0x18f240ac3811013 0x20662f888178c7e 0x1b2240dc7ff0ba5) (w 0x207635886b5042a 0x14ba40fc66b0c25 0x19b42ee482189a2 0x208e15783768bbb))) (q (q (w 0x17a2412c5010a49 0x19bc2d848278d02 0x20a60d881508b63 0x1052415c2af06fd) (w 0x14bc12f482d869e 0x196a417c4d303a6 0x20ce32288318d02 0x181a41ac45f0a55)) (q (w 0x51417085cd0c66 0x5142c385ce906f 0x20e612885268b9f 0xbba41dc3d106f1) (w 0x54241ec3bf079e 0x19d42e9483f82b6 0x1bf43b3800e9083 0x210e31f85d88ecf))))) (q (q (q (q (w 0x204c20248458c2e 0x212612881f0908f 0x19fa425c27502a1 0x206c1454827904e) (w 0x211e42383729037 0x13b2426c63f0c2d 0x1a04322484f8a8a 0x214627e85328c8b)) (q (w 0xdc2429c3c105dd 0x17340a2485589b2 0x20c6418867e90af 0x1f6242cc3cd1071) (w 0x1f241c1485b904e 0x21762c9861b0cfe 0x108a424c1d71091 0x1f9a42fc02b0052))) (q (q (w 0x2141bf47e7907a 0x3c1e782af107b 0x1f9e3f3836505de 0xdea415c3cf1055) (w 0x11542104861856a 0x2196180841e90c7 0x1e02433c2090d65 0x19ca434c7410aa2)) (q (w 0x21ae14387ff8ffe 0x21b62e986750b7d 0xbba437c2b50845 0x214007487186ca) (w 0x792439c3cf06fe 0xb343f3487589b2 0x1b1443bc0e9054a 0xb84402865690f3)))) (q (q (q (w 0x187a32bc25b090a 0xe0434288058cd6 0x21f6334857a90f7 0x107a43fc0090b92) (w 0x11ca440c4550556 0x220e20f842302ce 0x11cc0b081670279 0x8fc1278150910b)) (q (w 0x2443e8602847f 0x1f5428a424f85c2 0x221e15f888290fb 0xe02444c1d703e5) (w 0x115420f488b87ba 0xdb44408510911b 0xe7e04f839e9103 0x1082447c46b083d))) (q (q (w 0x94c0a8489188d6 0xf4c42942418482 0x11c4015830a90a7 0x2741778151001e) (w 0x90405780ab013e 0x144007447190a6 0x224e066885388e2 0x3a2c2c5870b09)) (q (w 0x219c0eb81f10106 0x161e11382310d66 0xffa44ac1db09d1 0x14ba44bc689102e) (w 0x1a141ff85110946 0x164c2c586350ce2 0xeac1c0861b0c3e 0x1b3436583dd09ee)))))) (q (q (q (q (q (w 0x22661ad85510aba 0x145a44dc63f0c45 0xaac44685878b0e 0xa94307867106da) (w 0xe0244ec3ab06b6 0x227644e85930c36 0xb0444c86b506b6 0x15e42fb82ac913f)) (q (w 0x228e17085ff1143 0x150c28382ef05e2 0x1adc36186c504fa 0x184c1b6836f0032) (w 0x10dc15286770b16 0x1b2c1d5835b059a 0xf5c1ed88790d76 0x3a42c348a58d7a))) (q (q (w 0x2234016800e8b0f 0x22942c3886390c6 0x1b2c2b883ab113e 0x10d407483f7054a) (w 0x1af436388990d6a 0x161e16088790d76 0x304346811910a5 0xffc200832b0662)) (q (w 0xf7436280e9054a 0x107a429c6bd0d9a 0xe74274489f8a32 0x9428c82ef015a) (w 0xae4211841f08d6 0x1b1415281f910be 0x2296041884890bf 0x904007885f09e1)))) (q (q (q (w 0x18d442983a10232 0xf741c0861b0b26 0x1b1c2c385450d9a 0x1b1421a80e9054a) (w 0x1aec35e835b059a 0x1f122c3c2c110f2 0x1a1420085150506 0x164c2c586350ce2)) (q (w 0x214e1c0861b0c3e 0x1b2c1ee84f70756 0x15342ac86b50d9a 0x1af41ad85870ace) (w 0x161e43c86bb0582 0xeac27b835b10a5 0x1b3436586bd10a7 0x159c2a685590d6a))) (q (q (w 0xf5443c86bb0582 0x464120485f8b0e 0x100403780c1060e 0x164c307863506de) (w 0xfd41cd83810c36 0x3a41fb82a50a8a 0x161c19083d50d8a 0x21e435d86bd06b6)) (q (w 0x3bc21143078582 0xc1c44e86ca8737 0x161c1ea843501d2 0x1af444c86b506b6) (w 0x21e435d885f0d8e 0x7e427843078582 0xfd41cc850309d2 0xc1c1d586cb0a8a))))) (q (q (q (q (w 0x10d41fb85870642 0x1442183c8790d76 0xc1c27543f5911a 0x161e1558422860f) (w 0x101242fc4f70a29 0x98414947d58faa 0x100440c828690f3 0x205640a8400911b)) (q (w 0x184c2c586770a21 0x1ec3f6489986de 0x21f643e8400913b 0x542453c8090801) (w 0x1ffc28948a98a12 0x22b6118828b1157 0x1a5a457c4590a25 0x62414548b1819a))) (q (q (w 0x16442d648b38996 0xa5c123826c8b5b 0x22de06788b58532 0x19da45cc3310805) (w 0x14441b988bb903e 0x108421184550556 0x1454268836e917b 0x162c2c786770c2e)) (q (w 0x222eac5d50bb2 0xdba45fc57d0af6 0x19dc26c858b0c26 0x23062ea851503ca) (w 0x109a461c20d09d9 0x222a462c45501de 0xd6c1b788c78ff6 0x79c26c836e9193)))) (q (q (q (w 0x252465c5d30c22 0x8c446048cd8082 0x115426348cf80f6 0xbec28848d18656) (w 0x15e4327845a91a7 0x3a46ac2e10bfe 0x1bc1b948d78052 0x236e0eb81ee91b3)) (q (w 0x4b42e1c5910b85 0xa4412b853091bb 0x2aa252c189094a 0x16442ed48df813a) (w 0x176e43f81448b23 0x222243fc4550a21 0x1ec46548e18412 0xdcc07785869197))) (q (q (w 0xdce03d86111196 0x161e26985d503c9 0x1756467823100f6 0x512465c7090e0e) (w 0x136444c45c98b92 0x180c17048cf89a6 0x93411e815091c7 0x9363ff8516847b)) (q (w 0x19cc1b684d10a29 0x197a3ffc5890c22 0x239631d865f8cc2 0x150a473c4050972) (w 0x15343db48e987aa 0x15643dc48eb8a8a 0x7d23dcc8eb0f7e 0xe7a41cc83909c2))))))) (q (q (q (q (q (q (w 0x1692475c50707e2 0x7c2476c5d30cea 0x58c0f848ef8052 0x23ce03d81e691e3) (w 0x236a47ac21509d9 0x11b421048f78412 0x23ee155837091f3 0x169247ec4d30a65)) (q (w 0x15dc00448ff9022 0x9a414845798af2 0x23dc46b81f09203 0x75c104823d11af) (w 0x241610484f09207 0x16a4483c6610b81 0x1f5c04b81271213 0xb84301857d0af6))) (q (q (w 0x243616083849217 0x15de00488a10aed 0x164c450c5a30121 0x1d44063890d0c36) (w 0x243603d835b041a 0x1ce2487c7df0709 0xc1c3c78905121a 0x24461068750921b)) (q (w 0x7a40a8822711bd 0x220c077816700aa 0x2282489c423083e 0x13c2450c0c700f6) (w 0xf74429490d921a 0x75c10488d690a7 0x24562d2809091af 0x245e1b786110b12)))) (q (q (q (w 0xd9a454c4531151 0x22a427485430732 0x1bc47081630402 0x3a40eb88d7122e) (w 0x13d4474420186d2 0x19cc31e85150802 0x17ac2f885890b1e 0xeac40a43998516)) (q (w 0x19cc440463d86b6 0xac41fa48158c22 0x243eb803687eb 0x184c1b7807300f2) (w 0x5dc1fa86770b16 0x16242ca85eb0512 0x15ec2e68145102a 0x180c303857d0b06))) (q (q (w 0x141c17782f105c2 0xf6c1eb854309ea 0x8cc115863d07aa 0x67c13e82cd0732) (w 0x1b4c39987350e0e 0x46410087250e62 0x434152854d022e 0xeac1ad8435086e)) (q (w 0x240a01bc0c70582 0x1ecc39d81778232 0xde07482a5006e 0x8063d989030e75) (w 0x1c8a1fac8ff06dd 0x8042a8874b1206 0xa9401b80e90232 0x8dc2ee8654806f))))) (q (q (q (q (w 0x5e418984a3090a 0x14bc0ac8219088a 0xffc28a85110f8a 0x162c31a86710d0a) (w 0x222c30d861f0b26 0xdc27b83dd10a6 0xd6c1d584290582 0x37c07188f2806f)) (q (w 0x141c1f8854282b3 0x7ec17787530403 0x42c278814b041a 0x108415c82b1059a) (w 0x3a41528455083e 0x17540ee8435086e 0x3a10cc1170756 0xa9421182378572))) (q (q (w 0x23cc077843501d2 0x163c2ec8219119e 0x1ec464836f0c2e 0xeac160835b006e) (w 0x86610684f0806f 0xdc1d585d50e86 0x5da242c30709d6 0x1cac3c480e9054a)) (q (w 0x24342758037090a 0x3a40bb4037860e 0x1216069829082ef 0x19bc2bdc5df04b9) (w 0x11f423f82e10c02 0x134c0e9852f0a66 0xdc4155839b11e6 0xe8c0bb872300f6)))) (q (q (q (w 0x1cf421a82a50752 0x17441ee874b0e92 0x1a1430d85930c1e 0xd6c445861f0b16) (w 0x1ec464457d8582 0x1d342be81770e46 0xa943a188030e96 0x1574183850d0582)) (q (w 0x1a722bec0370ab2 0x1014020832b1126 0x16242d28637012e 0x46438882cd06e6) (w 0x10d407482a5022e 0x23243c4807b018e 0x1aaa1b9c07b0582 0x10419582cd1126))) (q (q (w 0x169431b8097080a 0x45c08c85890e42 0x1ecc1ad836f0c22 0x3a415283730f22) (w 0xdce03d80c70a8a 0x242a2c1c0c71229 0x23cc0ea838107b6 0x18441b882ab0736)) (q (w 0x186c2c185890ba6 0x1c840cf88a10b26 0x1ec4381876d022e 0x143421a810d0f72) (w 0xdcc1d183a90a8a 0xb0403d80c706b6 0x186c2c988a08737 0xb041ad839b1116)))))) (q (q (q (q (q (w 0xd1c04f82ee8737 0x90406684710156 0x160e33585a688e3 0x1656048858f8bda) (w 0x1e24007805108e1 0x11c615280410d3a 0x54404f81db0449 0x224447c851905de)) (q (w 0x49c12b80ef0842 0x16342f685c10512 0x25c2d385a90b16 0x9040cf82cd08e2) (w 0x1e2c08b81190e22 0xdcc1d0839b0f12 0x43407482a500f6 0xdce0638559086a))) (q (q (w 0xcc416688930d25 0x164c31a84030656 0xf74445861b0232 0x1cec399873506b6) (w 0x3a416082a50e56 0x2294007439b818e 0xe6c07482a50412 0x15142ac857d06e6)) (q (w 0x222a01bc307006e 0x14f21b9c3dd114e 0xd6c445439b8a02 0x15f6269852e88e3) (w 0x13a201bc03709d5 0x186c4458359113e 0xb4420186350b26 0x1e041ee82c10656)))) (q (q (q (w 0xac420f458b8a8a 0x140c28c82ef0b1b 0x186c445835909d2 0xb0415286350b26) (w 0x169e2a287810ef2 0x1a6c3bc82a51125 0x162c2d384030662 0x7e4166877107ba)) (q (w 0x1e0421a80e90232 0x31c2ac877b0a8a 0xdc275855d0e82 0xbba2c5c4f1060e) (w 0x13a4281851b1046 0x113420f451b90e2 0xb3415a88730a36 0x3a415284f103f2))) (q (q (w 0x146e275858b086a 0x2522c5c2bf0845 0xa9443145a78b1e 0x1d022e0c43501d2) (w 0x1dfc28982310432 0xdc48287290a36 0xf741c345cd8b82 0xb04275828110d2)) (q (w 0x67c45645dd806e 0x186c2ee8741018e 0x1c3c2e686710b26 0x1ca428d877f022e) (w 0x17041838037120a 0x173613e85428b83 0x164c30d838107aa 0x8c40cf828b0bd2))))) (q (q (q (q (w 0x13dc3c08869018e 0x10dc2e084d109ea 0x1dfc27581170e1e 0x241439482c10a36) (w 0x23422c9c307006e 0xa2c20185130312 0x1f2c2f486350ce2 0x31c11884f707ba)) (q (w 0x159c2a687410f02 0x10dc16085930ef6 0x13ac4828729060e 0x1dc428d80370efe) (w 0x164e43b8037806e 0x170607482a50fcd 0x17760f284d30a29 0x16262c485d30ce6))) (q (q (w 0x7922d7c66d0b5d 0x164a2e9c5ab1086 0x202420146038e96 0x6ec0334613870e) (w 0x180e10c86028c2f 0x164a30dc2bf06fd 0xdda28dc51b0f5e 0xf74390461f856a)) (q (w 0x1ccc2e0463d8e22 0x195601b82cd120a 0x177633d85d90bb9 0x15341cc819f0f4d) (w 0x20f21b9c3730f66 0xd6415b83730742 0x1e2438c84e9001e 0x31c118859308a6)))) (q (q (q (w 0xb0407486550c06 0xc1c21b8435054a 0x7ec0fc820f09d6 0xde28d803709e2) (w 0x7ee22c82350a25 0x150a10fc21f04a9 0xa2a12ac50904ea 0x4240f94275833a)) (q (w 0xdce41884b2860f 0x82427643998a5e 0x7c237810a8a13 0xac416f841f0846) (w 0x8dc441451b8686 0x10d415280e90a36 0x156c0ee85650f66 0x45c27580370f3e))) (q (q (w 0x108c1818420846f 0x8dc482873a8607 0xbbc237858c846f 0x9542a181510a0e) (w 0x10dc21a82a501d2 0x13ac11b854f0f2e 0x95608c82cd006e 0x10de03d85c10ee5)) (q (w 0x10da28dc27d046d 0xa2a21bc0370f2e 0x136447d45938b2a 0x176430881e51226) (w 0x16ac2d2863f0cea 0xbbc1f882548c07 0x153c3cb82a50562 0xb3401b84eb046e)))))))) (q (q (q (q (q (q (q (w 0x11bc0e3806a84ab 0x220c20f8055068e 0x180c049803904aa 0x17043b985d50742) (w 0x164c06080c30d3e 0x10d40748231086e 0x4742a2879d0f2e 0x1d142a68799033e)) (q (w 0x8dc2a786bf0aa2 0x464166803709d6 0x5dc39642558a36 0x153c3cb82a504aa) (w 0x5de01b84eb046e 0xdc0bb81170e25 0x5de27582370a9e 0x8de21584cf0a6d))) (q (q (w 0xe1412ac4d50855 0x10de02e80be886b 0x12da28dc4770a5d 0x170629785379062) (w 0x13b2301c66b0d09 0x106c21e46118aca 0x5fc0ae81c88cab 0x23da339c2970526)) (q (w 0xdba38cc1d711de 0x19323cbc7c70ff6 0x188e31184310c7e 0x1ebe11c824702a1) (w 0x12723d9c3ef0a7d 0x120c41b47cb8646 0x20cc21547d78902 0x106c21d47e78966)))) (q (q (q (w 0x5443d788788ff7 0x205645a81b9035a 0x188e23b86230701 0x1052411c4cf0855) (w 0x1922418c3c90686 0x1fe433f46038c06 0x170627b85c08cff 0x1cce39387330fc5)) (q (w 0x1102325c6610c95 0xa5a220c4750582 0x6dc136466182f6 0x80a3f1c2930532) (w 0x27411247f98232 0x7400f81f69067 0x210e22f8524907b 0x218e3bd84770ee9))) (q (q (w 0x7dc0ec817d107d 0x7ba41fc29903e2 0x161400441ef89ca 0x21c60b084248b0b) (w 0x198613386610405 0x80a425c27b1095 0x209c29a48738302 0x21e647881f290ef)) (q (w 0x17ca440c4770965 0xd5403545f38bea 0x224e01280ae9123 0x227e34681a10d8d) (w 0x228634d81a10ef5 0x1632324c66b0c91 0x8ec0a8458d88c2 0x106c21c466b8492))))) (q (q (q (q (w 0x1e5e1ad8796914f 0x150429f848f1151 0x233e22b88a29193 0x14fa468c4dd0849) (w 0x235e454815104ee 0x20fc270844d0a49 0x20fe122829303e2 0x127a229c4530a15)) (q (w 0xa94167449f889e 0x126e227849a859f 0x46a1b3c2a706cd 0x113c24e411b81d2) (w 0x11ce2268472893b 0x1f2a085c0e70215 0x111422e444f889e 0x116e222845a88bb))) (q (q (w 0xab2089c0e10225 0xa7416442ad8536 0xb2e14e82ca8593 0x3da20cc4490831) (w 0x82438c40f781be 0x142e10784f08893 0x1f8a38cc44d1109 0x111446747cb81a6)) (q (w 0x1f5e22387d6910b 0x222c0c5810011 0x166c03640098afe 0x1b62ce806c8aff) (w 0x5122cdc5c50289 0x172c0a2459d8b8e 0x17162ff82e0828b 0xb822e3c60105c1)))) (q (q (q (w 0x181c17045cb8c0a 0xb8630482e08bff 0xe4a300c6270725 0x190c20c43938c52) (w 0x136e33384da8833 0x15fa300c6810c01 0x19d41c9457f8cea 0x136e33a84da8727)) (q (w 0x1b22d5c63f0b55 0x19b42cd406d8bea 0x171633685c48b37 0x171a2cec66f0b39) (w 0x19a42de45c78cde 0x17d633485fa8b7b 0x2220cc6690831 0x19640a240098cb2))) (q (q (w 0x172e32c85ca828b 0x18ba2dac6330b69 0x18cc2c045fb8c66 0x17fe31985fe8b03) (w 0x16622f2c5e70bc9 0x179c2dc45998bce 0xba6174800e8b73 0x3a153c2a7001d)) (q (w 0xa9400742a38546 0xaa6154800e854b 0x3a172c2e5001d 0x1c3400742ed85da) (w 0x18163ab800e8bcf 0x3a303c73f001d 0x1dbc00746098ed6 0x18a63b1800e8c4f)))))) (q (q (q (q (q (w 0x3a317c75b001d 0x1ae400746338ec2 0x190e3af800e8c7f 0x3a32cc727001d) (w 0x1b7c177400f8d32 0x3600682ee8ccf 0xaa2177c6f50ccd 0x39420c42a981da)) (q (w 0x179e36885e68833 0x181a302c6e30c09 0x1c0430446078db2 0x189e38286268c13) (w 0x18ba314c6f90c51 0x1bbc319462f8dce 0x18fe357863e8c67 0x1962321c6eb0c85))) (q (q (w 0x1a3c00746598daa 0x199e14d8884801f 0x3cc0ea81d30bb5 0x1d9a334c1e903ca) (w 0x17aa336c7ab001a 0x45c21e466f8b12 0x1cd423b872e8ceb 0x3f607e81f28d03)) (q (w 0x121c347c1170875 0x99e13382968d33 0x93e1af835d049d 0x2104408885503c9) (w 0x161e2c388c086bf 0x176e08781110bb5 0x54235cc5010a7d 0xa4236ac1b70356)))) (q (q (q (w 0xf6442846df84ae 0xcb419782e08deb 0x7660ec88328e1b 0x4a2393c19f0515) (w 0x1a9a39fc0e101be 0x1d5e37e87ab0daa 0x19462ff865108b9 0x1d6e1d183d90801)) (q (w 0x1a52004c0090b41 0x21c1bc45a1819a 0x1d8618285268ebf 0x1aa3b1c00d0c0d) (w 0xa423b5c0510092 0x10123b7c269040a 0x48404b4851865e 0x21561d584048243))) (q (q (w 0xa64148826b0ad9 0x23062258510910b 0x1d9a467c4fb0a29 0x5cc29848e98ed6) (w 0x75c0fa417382e2 0xcd42e2860a91df 0x75c10281f091e3 0x240e13e86b891ff)) (q (w 0x233a460c4451181 0x24040490b8456 0xfc03c80968013 0x23fe12288fe8103) (w 0x916102824511b5 0x22fc31680730769 0x14ba486c8e30b96 0x14ba489c44b088e))))) (q (q (q (q (w 0xc4e1ef84030626 0xa8a48cc259050d 0x121c2ba491b805a 0x4ba48ec53f0a86) (w 0x246a484c0971212 0x1d2c3b1491b81ce 0x1d8e27f85308e97 0xd0602d834100cd)) (q (w 0x246248fc5f511c5 0x65442b49198456 0x46421d49218316 0x3431749238916) (w 0x33447447898f12 0x24962f0825e91d3 0x150a493c22710bd 0x17b4143492989ba))) (q (q (w 0x21dc144492b8b06 0x24b6281866c90ef 0x19b2497c4750a5d 0xd1433644898912) (w 0x14403349318672 0x21ae435885e9267 0x232249ac4f710f9 0xf642ff48c984fe)) (q (w 0x20441b8493787be 0x206640c84009273 0x100249dc5451049 0x6b40a8493d8756) (w 0x18e420141ad8372 0x24fe0d780668373 0x8cc22c824d0515 0xb7401082d4849b)))) (q (q (q (w 0x1004409836e9283 0x1d863b0893a9287 0x124159834705ad 0x13dc42d8288928b) (w 0x1004405852e90b7 0x251e27b852e9017 0x22a40a882770a79 0x19a4a4c1bb035e)) (q (w 0x1fe24a5c1af00b2 0x8f40f847f984f2 0x2524265494d810e 0x253e2a684ea9293) (w 0x12724a8c2c105b9 0x5dc21d4953863e 0x144a0bbc52d0872 0x88c22949558462))) (q (q (w 0x114e2b384f28447 0xfb44abc3370825 0x11dc27b839892b3 0x256e19082ce8733) (w 0x14d24aec3c506fd 0x1184266495f8d12 0x13be2a884ee92c3 0x202620088090705)) (q (w 0x14d24b1c54b0735 0x2394202496588ee 0x13444044967896e 0x1f5428b496990fa) (w 0x25ae20e837c8fab 0x10ea453c475114d 0x257a01bc439006e 0x106c210495f9136))))))) (q (q (q (q (q (q (w 0x25be2a684ec92db 0x1824b8c41b083d 0x21ca4b9c05902f6 0x22418341838306) (w 0x25d615a837e90e7 0x22da4bbc55909d9 0x1fda4bcc2390daa 0xda4bdc24b07a2)) (q (w 0x1ec1b7497d8836 0x260623e852e92ff 0x1eba3e5c9790f95 0x9c4149854102fe) (w 0xc1a4bcc8b7019e 0x1b5414849838106 0x154429f498581a6 0x1f443228434930f))) (q (q (w 0x2cc05c80a6886b 0xf5c1b088088167 0xd3c20940b9874a 0xe2c1c8836e8827) (w 0x26262b4840e8723 0x25f24c5c24b0a4d 0x123c2a0498d88ea 0x26461a7840a931f)) (q (w 0xdf230dc0850c35 0xd542084993856a 0x265e08481f4932b 0x266624982cd0871) (w 0x1f6a4cdc0ff03ed 0xfac2a0499d8a02 0x42a4d0c48d133f 0x152c4c549a382ce)))) (q (q (q (w 0x269e1f78540934b 0x150624683f30a81 0x11b428082490a49 0x265e04189968493) (w 0x79249dc46d1275 0x1ae24d4c6650ba2 0x153c27549ab8a8a 0x180e301842a935b)) (q (w 0x10824d7c56509d5 0x34420749b188be 0xa7c03d83709367 0x7b421049b58536) (w 0x26e606288b8936f 0x10424ddc3c712e9 0x5f426449bd87de 0x13260b5847282fb))) (q (q (w 0x10324dfc41b0845 0x21040f249c187da 0x271615a82d49387 0x11ca457c233115d) (w 0x156c27549c782d2 0x272e0cf84b69393 0x78a4e6c65f0969 0x268c20f49cf8462)) (q (w 0x274627189a38846 0x42a4e9c34f05bd 0x3fc44449d582ca 0x12c09c4889840e) (w 0x2766118828693af 0x18124edc04905ad 0x7623bcc779001a 0x22a411e827784ee))))) (q (q (q (q (w 0x6be0dd81af02a2 0xb3a414c1a51051 0x42a4eec2d50646 0x107c0b189df805a) (w 0x20d429184dd0842 0x13ca4f0c55908be 0x106c33a49e3841e 0x279e27b880a93cb)) (q (w 0x18fa4f4c3ab0ffd 0xe6a362c6c5001a 0x3431449eb9096 0x7409947a78f4e) (w 0xca424d41338052 0x138433049ed830a 0x37c07189ce8cc3 0x24ae4958090939f))) (q (q (w 0x1fea4f7c9050df5 0x20841c147fb8232 0x27c602080969043 0xe6a4f9c4e310dd) (w 0x263437649f5890e 0x14ba4fbc52f0a36 0x1fb24fcc4f707ba 0x11d425847ed8756)) (q (w 0x27bc4e786d293f7 0x27fe10686fa93fb 0xd640f3806f10c1 0x39406f80e309b6) (w 0x210437089ef0da6 0x28062a884ea89b7 0x1b5a4fec84113f9 0x13dc38189fd1402)))) (q (q (q (w 0x1ba226dc4db0df6 0x31c4fec4eb0a9e 0x1bda500c19f0516 0x187a500ca01129e) (w 0x217c33283a106b2 0x38c500870309ee 0x174411885eb01ca 0x1bec4e785910cfa)) (q (w 0x1b844f786d309b6 0x1b5c37d820f0d9e 0xb7a26dc6ad13fe 0x136c27846cf8602) (w 0x17440ac44db8df6 0x27f24e7c9ef0da6 0x1764426836f0756 0x199427b870302b2))) (q (q (w 0xd6c07280e3139e 0x1ab44f786d300f6 0x1f6a26dc6fb09b6 0xea442849cf8abe) (w 0x27f627586fa90a3 0x27bc36981590d59 0x1ec47d82d882b3 0x195408c86ad12a6)) (q (w 0x110c01c86ed12fa 0x11c439f81270582 0x17643e88907109a 0x67c0ac85d10bae) (w 0x1b4c1ad80df01c2 0x38637b870313de 0x100c02285990e19 0x205c27e80971172)))))) (q (q (q (q (q (w 0x17442ec86650b56 0x1ab403d80c703ce 0x37c003800301c6 0xd6c37886db01ca) (w 0xf7437b89ef0da6 0x157436b80e10e06 0x15142ac855b0dd2 0x1bec4fe84db0dfe)) (q (w 0x136c4e486fe8007 0x1162ae88c2800f 0xe0a06fc4db0dfe 0x1f443f789f709a2) (w 0xf742ac86f70c6a 0x1bfc27585450e06 0x38600386e909b6 0xb7c285801d13a1))) (q (q (w 0xe8415a837f06ee 0x38420184010656 0xf7400186e113de 0x1bfc27585450e06) (w 0x37c36b80c709b6 0xe35680070dd2 0x20ca003c31d0829 0xc37d40df83b6)) (q (w 0xe1c22088208007 0xe00186e481c3 0x161a071c56709d5 0x56611880e58756) (w 0x1314266831f093d 0xa8615084188883 0x1ada20cc3090991 0x152c1244471936a)))) (q (q (q (w 0x13262a389f48493 0x1d821dec3bd0fb9 0x111432844db8a02 0x9360cd824c8acf) (w 0x7360e68147039d 0x1a9a0e7c54509b5 0xb8226dc71d009a 0x25aa2ccc3a30752)) (q (w 0x149c295883909be 0x1946043825107a2 0x1ab6088803d0255 0x26522bbc0030aed) (w 0x21140f446d38aa6 0x1b6e2ac84ea8daf 0x14fa370c3510829 0x1f7c3e346e584fa))) (q (q (w 0x18c41f246e98122 0x22415243e58b8e 0xb841d3836c8c63 0x1bb600185850aee) (w 0x20441d788d306d9 0x14e427446f18fa6 0x1bee24a85428def 0x1042003c007081d)) (q (w 0x260237fc3490796 0x9c43d9470389a2 0x12dc0ab85668e7f 0x9fc21b41578962) (w 0x14de29b8534886f 0x14ba3b0c2b713b5 0xb2a3eec4fd07c2 0xf8c41b45fd8bfa))))) (q (q (q (q (w 0x1f3a41cc00307c2 0xcfc00647cf83a6 0x1524481434b8696 0x234e271837c908b) (w 0x23ee20182f50801 0x19a23ebc0030fad 0xc2ed46698006 0x15e600185788bb7)) (q (w 0x1612127c003049d 0xc45f45858006 0x16060018580917f 0x173a42bc00310ad) (w 0xc2e445cf8006 0x166e001859a8b93 0x5122cec0030b39 0xc41b41458006))) (q (q (w 0x24860018920906f 0x22486c0031219 0x15643bd40038006 0x15644f140098efe) (w 0x26062e5862c92d7 0x6664788199106d 0x131a347c41b0d1d 0x165a263c16702b6)) (q (w 0x16042dd45978af2 0x16f408940f781ee 0xf8c29a41138b92 0xf5c1d189428b77) (w 0x26561ee85348b7b 0x1b124dac58505c1 0x10b24f7c3d30782 0x7c09a49f589ae)))) (q (q (q (w 0x5a405749f78276 0x18ac1d8416b82d6 0x5c07b43b18b8a 0x109a07bc1e303ca) (w 0x514492462b820e 0x236e10388da828b 0x24961ed83d711c5 0x10324fec84b0a85)) (q (w 0xb2a4ffc3050602 0x1f62500c8e30bea 0x16b40494a0389ee 0x281e22c8836940b) (w 0x792504c11b0405 0x16142fe4a0b8afa 0x283616083868bfb 0x277e21089df083d))) (q (q (w 0x52e228844d0296 0x113605580230151 0x1752228c50b0f55 0x8240a54a0f8756) (w 0x52e3d5845109e2 0xa22021c5970085 0x9f43d94451818e 0x1eae23d88368b2f)) (q (w 0xa2a3d9c1e10515 0x21ec28d48199032 0x280c41382849423 0x28560e981e29427) (w 0x285e1ef84810a5d 0xb8250cc59b0c9d 0x9643b14a1b87c6 0x287603985768ec7))))))))) (q (q (q (q (q (q (q (q (w 0x1c3250fc3510819 0x28862008403074a 0x288e27d822d0a25 0x13dc28d4a25906e) (w 0x8cc0cd8284944f 0x28ae38684029453 0xeca4ecc0c713b1 0xbe4316c5cb0c5a)) (q (w 0x82c1348296945b 0x28c61a88410945f 0x28ce12d825910ad 0x10b2378c35b0de1) (w 0x28d623b851b099e 0x24a51bc07d117d 0xd40964a39807a 0x12da51dc2cb0066))) (q (q (w 0x2112188c3190622 0xb1c1c2484587de 0x28cc2dd4a3d8b0a 0x21662af88588b77) (w 0xf8c1c08317128d 0x1b4e1f786d2947f 0x4aa520c041025d 0x13ec2894a43806a)) (q (w 0x291e14d8576948b 0x228a2bbc2f90aed 0xe140498315002a 0xdc417c87c70722) (w 0x1d221c8c35b06de 0x112e222844b12aa 0x2692522c22b1489 0x5c09749a58a02)))) (q (q (q (w 0x36c36940178026 0xc3c18b84b08da7 0x6360c685c8861f 0x12c6078822f03d1) (w 0xdc2524c2690525 0x11722bbc36f0aee 0xe9c4714a4b85fa 0x65c0c64a4d875e)) (q (w 0x5bc021812a831b 0x1adc45f85c9031a 0x4ae1168a148087 0x1adc2ed80430251) (w 0x1d444ce874c8087 0xe140198a4282df 0x65e01289d4831b 0x172607580e90405))) (q (q (w 0x107a4cec26b0a7d 0x11b408549d589ba 0x290e0cf84b8942b 0x542132c14b04c9) (w 0x52c13641518296 0x221e0a5888684db 0x90245bc14b116d 0x52c11e42418296)) (q (w 0x220e0a58882847b 0x22d23d7c14b0f5d 0x52c42548b58296 0x19ae0a5866a9097) (w 0x235a11fc14b047d 0x52c00648d78296 0x1f8e0a587e2801b 0x253236ac14b0da9))))) (q (q (q (q (w 0x52c0d6494d8296 0x25260a58948835b 0x261240ac14b1029 0x52c3e549858296) (w 0x25e60a589788f97 0x20a24f5c14b13d5 0x52c0d748298296 0xd2e0a5834a835f)) (q (w 0x19620a5c14b13f9 0xc541f249fd801a 0x52e0c1814a949f 0x228a2d0c0cf0b41) (w 0x37a528c29b10a2 0x6940d888291152 0x22160678271110a 0xa4c14c81b104c9))) (q (q (w 0x9b4414829094a7 0x295e32f84b294ab 0xa5a52cc00d0bcd 0x20a252dc2651052) (w 0x98614c829304c2 0x8ec335882904cd 0x9444cd423b84c2 0x9fc4c7426780de)) (q (w 0x263e028802e8533 0xe124cdc2310a2d 0x134c0f14a5d8066 0x2986006860894bf) (w 0x298e114822f10ad 0x299635f807b0e59 0x52a52fca5f0a29 0x1ec39a414b8a02)))) (q (q (q (w 0xb3416c4a678d8e 0x9fc37d4a698676 0xeac1d783e48df7 0x91c52d438b8716) (w 0x8e62ab8a530472 0x2d412081a700c1 0x91e02880a7015e 0x6a60d481b502a1)) (q (w 0x54211cc0d10471 0x1d2a139c27904e6 0x6c2bb4a538782 0xfc41f9874a94b7) (w 0x29b63e887c094d7 0x902537c0c91171 0x15403580af034e 0xc0416c4a71868e))) (q (q (w 0x29d6041863e94e7 0x13121c9c4f90725 0x7a20dac487036a 0x11ec25b4a5b94b6) (w 0x29e6424875094ef 0x2a452ac09d14a9 0x161253dc2910362 0x228a53ec07300f2)) (q (w 0x11fc298429b8536 0x146c27e862c94ff 0xcf4208462d8586 0x15ac40a433d8abe) (w 0x2a0623f84b2902b 0x15ea541c45f13a9 0xfa4362457b8b3a 0x22d40d287ae950b)))))) (q (q (q (q (q (w 0x13c439b426184c2 0x2a26227843a950f 0x2a2e2138419005d 0x12da546c2b90202) (w 0x15744f148e591ca 0x22240418766951f 0x15944f1488989e2 0x22264448a869523)) (q (w 0x201a543c9ed017d 0x1a2451a48078a8a 0x28d6310889b0c96 0x1cda07dc0fb11f1) (w 0x2224549c20f040e 0x2a561dd866c9113 0x9de0a888a904ed 0x19b254bc3550829))) (q (q (w 0xfb419e4a9987da 0x2a6e1f8866c867b 0x54254ec4771045 0xac1514a9f88da) (w 0x7dc0f78aa18846 0x198a07fc0ff0dfa 0x5cc54041ef8be6 0x281650286249503)) (q (w 0x184a551c09b00d9 0x2a961ed832d0586 0x261a503c457140d 0x12642a1498784e2) (w 0x23ac33683f3154f 0x26b439d48eb89ce 0x2aae1e689b29553 0x8da464c8c911ad)))) (q (q (q (w 0x188444d864b0d12 0xb0c1f184810702 0x98606e8260846f 0x109a54ac3cb1529) (w 0x2a6a556c4610562 0xf244fe4a9b87e6 0xcc50043c98772 0x24c3e3838507c6)) (q (w 0x2abe1ad85a50c3a 0xe143e3830f0715 0x17442eb87d10cbe 0xc3c1f2438b83ca) (w 0x1f4432f83850f8e 0xc3e1ad86710cf2 0xc3c4aa84d30715 0xebc03d823106b6))) (q (q (w 0xc3e44485d5074e 0x2abc3e38a3d1435 0xc6c167438b86b6 0xe2a18dc2db05be) (w 0x1304213438b8fa2 0x12c08082b9027a 0xa04296856f0ece 0x40415c84268983)) (q (w 0x1154557c7671437 0x1b24187c765061e 0x13043de85530f6a 0x274a260c7bb07ee) (w 0x19b41588aad0262 0x34420683e907da 0x274e140856f069e 0x1ed2558c7e503c9))))) (q (q (q (q (w 0x274c2968553061e 0x130436485d50742 0xc3e44487bb07ee 0x13061c28a4f0f8d) (w 0x1f442d5884d0721 0x220a4e9c5d10bb2 0x142c1874a4f89c6 0x1e6c50786c8861f)) (q (w 0xc3e18788890f76 0xc3a559c8ed0121 0x2dc054430f8a16 0x12c54640b794f6) (w 0x29540554a7b8ece 0x1eba546c1b1051e 0x4ce0998291022a 0x2a5405f832505ad))) (q (q (w 0x2a3452a84070812 0x8c09981b1051e 0x1d9c0258a7b0056 0x1ff42b586fd04d2) (w 0x20da015c30f0e9e 0xaa099c3af074e 0x82c3a7402b89e2 0xae187802b041e)) (q (w 0xa3c3d7811513ed 0xa440118a8c94ab 0x33c1d08a55016e 0x190c13486eb1132) (w 0x2de22a8a1a8047 0x1e7c27b86430046 0x1d1453282150aa2 0x7741ad802b0f36)))) (q (q (q (w 0x1eea011c30f1112 0x8e18780230fea 0x14543e282270dbd 0x1ec3e98689103a) (w 0x6fc060861d1136 0x15b440487c70f2e 0xd6c29684f707ba 0xeac3a783f7023a)) (q (w 0x89c442402b8f76 0x145a2b6c20b0dfa 0x1d9c33d856d016e 0x1b2403d836f109a) (w 0x1eec1d583f706b6 0x8c01587bd0aaa 0x8e187874f1112 0x8a015ca1908b5))) (q (q (w 0x128c44c40238a16 0xeac1ad84f713f2 0x20443f7863707fe 0xeac1ad836f0c1e) (w 0xcc420240b787ba 0xcb4451430f818a 0x19c43e9838a8adb 0x79422a81d512aa)) (q (w 0x1d9c00889d31436 0x13dc03d82310eca 0x22242ea83a7075e 0x141c2cb438b8f7a) (w 0x104419b83430cda 0x17541d083ef01a2 0x1eec011879b0716 0x283c444874f0d92))))))) (q (q (q (q (q (q (w 0x1eec444874f0d92 0xdbc40983fe8717 0x33c0df8a2e8dbf 0x20761a284cc9027) (w 0x204e1c580231025 0x8c37e820b04c1 0x34c51742618716 0x18dc18786a7037a)) (q (w 0x1e6c1d5836f1022 0x1ec40987b504c2 0x22241ad838b0d92 0x8c4f187bb0046) (w 0x9861f789b28047 0x4d607380e90269 0xe2e16382c31369 0x542409c05b00d1))) (q (q (w 0x28aa0d3c1b3034e 0x8bc14185cf0b7a 0xf743cd41b386b6 0x14343a7880f0ac6) (w 0x187452e8092910b 0xae43b348a38b4a 0xb04353835105b2 0x24c1c280c30072)) (q (w 0x183c2d687d10122 0x28b41b749b58c32 0x26d64da8a1986e2 0x1ec3b2850d06b6) (w 0xf8c44486c9110a 0x1e6c2a487bd07c2 0x16045194a1b8046 0x29564088a18945f)))) (q (q (q (w 0x197c0ab84750b99 0x245c2d483a907f2 0x1d94286835b0122 0xf6c44483d500f6) (w 0x221436480c707ae 0x1ef42a387b50a02 0x55e0118a1b07ba 0xecc23e85fb0b75)) (q (w 0x8bc50545bb945a 0xbe451685bb08fa 0x226c408868906e2 0x1f1c3cb89d30c3a) (w 0x14342ddc07b06b6 0x1d3c2af87b51112 0x1e6c2a487bd0ac6 0x1d9436481570046))) (q (q (w 0x11d434787a09437 0x13f627e87dd0a36 0x16b440888050721 0x13f434586830d0a) (w 0x157c3de87b51436 0x1d94011879b0a92 0x55c44486c900f6 0x13f606386e88723)) (q (w 0x6f4480454980f6 0x1a3e06080c50d4e 0x23c20180150ad9 0x23c105868e811f) (w 0x16b4408863506e2 0xe8c312861d0fa2 0x1e5c3da87c70752 0x15243a785610496))))) (q (q (q (q (w 0x23e1ad807b0eca 0x222436481570722 0xf4c53841578046 0x273c1a4892c8723) (w 0x14140d44349867a 0x117c1a489cf099a 0x6a606883cd0dfa 0xfa4336846b155d)) (q (w 0x8c0ab8aab07da 0x296c1af43498f36 0x16ca2b6c8411022 0x275429145b3917e) (w 0x1ef2347c46b0562 0x24061ea83dd1206 0x8c1a485498a92 0xd2644486c902ae))) (q (q (w 0xcdc33685031315 0x8ea496c4110686 0x8ee37e820b019e 0x8c0ab83490e9e) (w 0x169451689388047 0x8a0abc091122e 0x239453740238a16 0x25c21a4c3310346)) (q (w 0x1b1404f80a90a3e 0x27bc06686af0722 0x1f72054c04d14d2 0x1f1c2dd889b0d12) (w 0x11b41f988d68723 0x904293852513de 0x1a3a49cc6af0a02 0xfc41f986c513de)))) (q (q (q (w 0x1a3e49c827f1356 0xda362c3d314a5 0x1f441c1492f925e 0x262e26b842a9273) (w 0x1ae24d5c8c30d69 0xc9e280853d064e 0xe5c29f822109d1 0x11b43a58151072a)) (q (w 0x1b6441281cf0a4e 0x1ad20e7c2410a02 0x2332110c9ab0aba 0x3144f8474b818a) (w 0x31445c8639119b 0x26ae50287c69173 0x86c04dc5af0135 0x75403685f703ca))) (q (q (w 0x20441b88577055a 0x189430e803f007a 0x26ac4e983a90746 0xf741ad87970706) (w 0x1cf438485af80f6 0x1140118221139f 0x90413d832693ab 0x1d340b788430d8a)) (q (w 0x5be28086d90a1a 0x25f42498495039d 0x148a0e7c6d90836 0xfcc535846b0d8a) (w 0x200c3a985011206 0x9ee022850d13aa 0x9ec291c7f309d5 0x14bc4c6874684f7)))))) (q (q (q (q (q (w 0x1f1c44d86890a36 0xcb448646c587ba 0x100c428875b007a 0x1e41ad80951012) (w 0x1f4431a86250b5a 0x29e23adc3dd0f8e 0x2436286806f0412 0x13fc036809b0bed)) (q (w 0x1b142bb82ad09a6 0x1e5c1b883a90746 0x1b6c3a6873d06b6 0x204401e803f0c4a) (w 0x1c244d587c70c3a 0x200c1ee8023121a 0x13ac3f982210a1a 0x8e022827b0e46))) (q (q (w 0x8c036c0450e91 0x26e28589ce8047 0x26a056c0b10159 0x225204dc221008a) (w 0x544175850506ce 0x106c4be8105093a 0x75c3fc823f11ee 0x14b436c83690412)) (q (w 0x1d1c04d87230db6 0x1fc438440b1808a 0x1b6c3a680b10886 0x114011809b0e46) (w 0x1c24221816e8137 0x1d4c0e7874713c6 0x1434022809b1006 0x8e03685230046)))) (q (q (q (w 0x1fdc18283950cd9 0xc9c24a866b104a 0x92413286b912c6 0x8c364406d8dfa) (w 0x107c50a84228137 0xae408484228163 0x108448d841e82df 0x73e22f884309ba)) (q (w 0x88615c8101137d 0x1fea11fc63707fd 0x2a2421e417f82fe 0x1c74011823a8493) (w 0x1bc067883e8477 0x84407f42658dfa 0x1ea42d740ff8e3a 0x143440787370eca))) (q (q (w 0x9ee03788fe8423 0x1a9c06987570edd 0x141413181d8855b 0x9ec0ecc8b9055a) (w 0x158c047879a84c7 0xa5213dc71d0f52 0x11b4282826d0eae 0x1041d0852b0a4e)) (q (w 0x1ec37e89ab0f2e 0x8c04d80cf0e6e 0x1e6c1e6892c855b 0x33c15683d51202) (w 0x1ff414942ad8046 0x4143da826d03b2 0x99412286fd039e 0x73e10280230136))))) (q (q (q (q (w 0x73c48087fd1491 0x8ec1568023040a 0x84404d41cf8046 0x8c0e785630f36) (w 0x221404d873704f6 0x3fa0ecc023039e 0x221404d81d904c6 0x158c3cd85610f6a)) (q (w 0x26e1258023039e 0xfd207fc8ed03d1 0x119c0da41cf8742 0x766158888e836b) (w 0x8e011809b0e9d 0x14ac04dc46702a1 0x149c26e85051246 0x8ee47e81e68423))) (q (q (w 0x130a06fc0df02a1 0x56c26642458922 0x137449889df0842 0x117c29585250782) (w 0x277c0ad842084c7 0x24c4122866c84cb 0x13743ed83d30782 0x98c129824113be)) (q (w 0x91636d86fd08be 0x98e1ee84fd0d91 0x1e6c01185470f7a 0x1ec364427b8abe) (w 0x91439b827b055b 0x9643eb42458db6 0x19a213dc5330a5e 0xcec03142eb8962)))) (q (q (q (w 0x137427a892e87eb 0xe6e24d839a88cf 0x126e02080c31211 0x6362df861d0319) (w 0x2a7a266c35b122d 0x13f401144ff8a0a 0x1082299c79f0a47 0x151429945639236)) (q (w 0x9cc06f45338ab6 0x12d206fc52908da 0x197c22884b582f2 0xdc430c86150be6) (w 0x137428c841f0556 0x173c2b3816d01be 0x16641d083a907f2 0x8a429983db099a))) (q (q (w 0x16f42c98227045e 0x156c3cf835b018e 0x67c3d8876d0e0a 0x1514011850d0f72) (w 0x14ce27585450d9a 0x1ec27585450d99 0xfc452c45338a66 0x14cc40687208b33)) (q (w 0xa7446384708a67 0x25f4360447186b6 0x28ba2dfc47508ee 0x17cc0cf82890102) (w 0x229c3c940818b5a 0x20414189650a6a 0x1f443f783810582 0x1d741ad86190c1e)))))))) (q (q (q (q (q (q (q (w 0xf44d540818f2a 0xe3c2bf861c8bef 0x7543cb85bb0706 0x2c420d8792871f) (w 0xaac17c80110c5a 0x21341b783710aee 0xe0412d82eb0bb2 0x17ac30e8683050a)) (q (w 0xd6c3ae87950ada 0x15b6011819f0a1a 0xa14258825b0cd1 0x44416386228aff) (w 0x28cc4af41118886 0x1f41ad85810706 0xf7403d86b700ea 0xa1441781e28b77))) (q (q (w 0x226c2f985910d12 0x178c09f80f10c4a 0xd6c2c085bb0706 0x1ec35b807500fa) (w 0xae431f45bb87ba 0x134c0f180ef0846 0x226c2c886890a5e 0x1b0420d83830c4a)) (q (w 0x1b0c2df85bb0222 0x67c1ee807b06b6 0x16bc36341e38046 0x13f22d7c7a508e2) (w 0x20143e345bb87ba 0xf7429a85e38d0a 0x292c4e646238b7e 0x250c327870d0c76)))) (q (q (q (w 0x166c2e781b30b7a 0x14341ad825b0506 0x8a4117847107ba 0x1a2450541b38046) (w 0xe0c312889b0b22 0x1b0c2df86230366 0x16ec0cf83dd06b6 0x28aa0d9c0230b5e)) (q (w 0xf7429144718b9e 0x6ce0d986b10a47 0x8c286835b071d 0x16be0088642871f) (w 0xd6c11780810aee 0xe3c01187130bee 0xe3c2b6875d0f2a 0x1e543ae86bf0bee))) (q (q (w 0x75455140818e26 0xfc2fc85fd0b62 0x10a41c280930596 0x159a165c5ad0452) (w 0xe3e4e584b305ee 0xb2c3c9844308ee 0x20443e8865f1146 0x286430c860f0c2a)) (q (w 0x1d74286835b045e 0xb2e011819f0f2a 0xb2c1428a550bd5 0x1e543ae850d06b6) (w 0x55a165c023033e 0x8c286835b0506 0x164445182ea82af 0x55c50c86191022))))) (q (q (q (q (w 0xd6c35f82cb04b6 0x8c3ca875d0a1a 0x1c4c04083e307c2 0x2062ad81b30f32) (w 0x1f7412d828308e1 0x226c31a86890a6a 0x8bc11483830fa2 0xd6c0f186c30b7e)) (q (w 0x8c1ee807b0d6e 0x20403d8a670d62 0x13ac2ad808114ca 0x252040c2450a66) (w 0x31c3ad4157807a 0x1cca0d9c0230a1a 0x25641e4840f1062 0x156c291872c83c7))) (q (q (w 0x13c2141c5450e76 0xa0e14182cb90ce 0x1cc414181b30595 0x156c39687350e4a) (w 0x1c1c27585450e76 0x24ea040c2450102 0x74c41b41b384a6 0x149c27f852a8507)) (q (w 0xc9c1cd42eb8482 0x197c258838e8737 0x67c30c86150b22 0xf8c1f08a19071f) (w 0x13fe3ee8a188793 0xbaa299c19314c5 0x12543fd42eb879a 0x133606384cc8acf)))) (q (q (q (w 0x52a2b6c4790f55 0x51c2358a9b11d6 0x89c06f827d0a52 0x13342c982170742) (w 0x1ed40cf86fd0502 0x8c12285010e3a 0x52e04086c90102 0xf4c1a380550615)) (q (w 0x1b22235c46b0562 0x204011814b018e 0x1336422879a8297 0xab404087bd0296) (w 0x8a0a5c0810e6e 0x13840c1426384c6 0xf3417585270ff6 0x59404580ae85d7))) (q (q (w 0x23ca045c8f9020e 0x1fec0c180ef03a2 0x274c15c80df0846 0x22c4ef87670a32) (w 0xda4364821705d6 0x1bf43b287a90502 0x3441e682270836 0x8c0a582630f36)) (q (w 0x22a0b2c0810e6e 0x5fc0e3408b84a6 0xd4404587670ed6 0x30406186a7079a) (w 0xa041b486c90b26 0x98c3cd87b5033e 0x91438e80230296 0x22e0b280810836)))))) (q (q (q (q (q (w 0x8c286835b0791 0x1f74161838e82cb 0x183c3e887ef0702 0x1f72175c4770886) (w 0x193c1d9845d06e6 0x96c519859b0bf6 0x166c087812c86e7 0x117416b864f0072)) (q (w 0x197c1c084b30582 0x1a1c19585c3100a 0x259429b868b0d0a 0xdbc15582f906e6) (w 0x8a40b282eb06e2 0x67c286835b045e 0xb5e23b84430046 0x1f443f7862d0701))) (q (q (w 0x17a42e8857e86e7 0xdc41b782f906e6 0xd6c0b2811105d6 0x110c011819f0a1a) (w 0x22c3d082d708ee 0x1c743b287a904c6 0x2043da814b0e6e 0x20439b82ad048a)) (q (w 0x4461ce83668117 0x1fbc42088fd03c9 0x52e14285e90bd6 0x76c44a81110449) (w 0x5961f984368223 0x104a112c5570e7d 0xa7c12742458aca 0x98e14e85fc849f)))) (q (q (q (w 0x205213bc23d04ed 0xa7450042d781ba 0xbe62228a0685d7 0x15b21b9c29d0715) (w 0xd842de438b888e 0x91e0058246871f 0x1a3a127c24f0dd9 0x90406f439d8a8a)) (q (w 0x91e066824681bf 0x824452884f0c4d 0xb0416a43b38102 0x82453a88488793) (w 0x229432144138a46 0x156c28444378412 0xecc0408413086e 0x204414d83708767))) (q (q (w 0x104e2d283a90022 0x26a1d9c50b0765 0x904293852b0a0a 0xce424884ca8137) (w 0x141407d8150886f 0x1a3207dc0df09ba 0x18d40148a6f0152 0x18fc3e889d7005a)) (q (w 0xf7401181170f8e 0x1b32054c96b0d8e 0x20c45424447935a 0xf340688aab000e) (w 0x8c1d985488923 0x138611087668997 0x1d9c0488413122d 0xe3c1ad808f07b6))))) (q (q (q (q (w 0x8c3d484cb018e 0xecc364879b0766 0x23c2af81a8811f 0x6a61d987370116) (w 0x104e1d984e10115 0xe42265c3e91531 0x11dc3d483f70eca 0xe461d980230a1a)) (q (w 0xe441f083e31369 0x1d941ad850d0f7a 0x1ed43d4802307ee 0x104c3d084cd0766) (w 0x1b24045808f07ee 0x22e1d981a90e6e 0x2542047c2990135 0x265c3b341a98072))) (q (q (w 0xecc04581d704a2 0x1fbc420823a8117 0x255a11dc5e90bd6 0x824424429987d6) (w 0x206040808b00de 0x94447781090ecd 0x1b2403d87370723 0x206040808b00de)) (q (w 0xe46045806f0721 0x9fe1f9827f154d 0x5da1d9c05b07e9 0x10420bbc41b0926) (w 0xcfc20843eb81a2 0x104e23f887687eb 0x204045807b1111 0x14661ee87c6899b)))) (q (q (q (w 0x80c09d81db034d 0xe8419783fe834f 0x45421980fb06e6 0x95c02681a7021a) (w 0x25943ee868d099e 0x18d43448a6f0a5e 0x18843e8889b0c96 0x299c36085bf0a32)) (q (w 0x83c4f1896b0152 0x1d403e86cd07ba 0x1abc36186b3073a 0x204011808b099a) (w 0x78a011c08b14ca 0x156c045807b01a2 0x156c24840a98046 0x22a011c0230152))) (q (q (w 0x204011821304ce 0x22c15687368047 0x8c1c840818046 0x64c2e740238102) (w 0xcdc4e040818336 0x13240da884a8117 0x3b434c40a98a8e 0xf7449c40a98152)) (q (w 0x69e26e852681f7 0x1f2429783130cad 0x190434588fb1226 0x2420dac29f09a2) (w 0x8ec22841e38fc2 0x75455981e68427 0x298c40d84b08477 0x84c2c0825b1466))))))) (q (q (q (q (q (q (w 0xf41ee80c70476 0x104c42b4213807e 0xd8c0f142679466 0x99c114814a853f) (w 0x84c07885811466 0xa7c0cf803d007e 0x99a109c0c707ba 0x99e2998229045e)) (q (w 0xab62ff838d0705 0x1df4189c9c90ee5 0x14740148974871b 0x21bc275841f0162) (w 0xfc44814391856a 0x8c0bb85450ef2 0x11c21cec41b03b2 0x1fbc32084b10fba))) (q (q (w 0x16942d185ad1082 0x21dc04b825904b6 0x1e04109c3dd0426 0x1ddc3bd819f073a) (w 0x8c36d83910eaa 0x25f423a80c70836 0x67c0638212873b 0x106c1c8838c8427)) (q (w 0xe76011839d0827 0x10ce44a83650cd9 0x10e40a882cd0a0a 0x59c0ec86fd0ff6) (w 0x106c15a841f10de 0x2664219815088e3 0x84c3de85010ace 0x117c3da847108ea)))) (q (q (q (w 0xad4437841f02ce 0x1d943d4841b03b2 0x10ce011877d0dfa 0x21bc058802912b9) (w 0x1032248c41b056a 0x12443cd433f867e 0xe74011877d0866 0x1c741c8870e873b)) (q (w 0xe7620d8023073a 0xe7439b83910e51 0x1aea1cec41b0046 0x106c1ce86c90722) (w 0x1143a0439d8046 0x132647284028867 0x16443f7857d03cd 0x10ca266c6410c6a))) (q (q (w 0xe74011841b0722 0xef415d84888a33 0x117c20f8265098a 0x8c3be87b50836) (w 0x18c0c2844e84cb 0x1334201832b05b2 0x11d4077801f004a 0xad4238886f0162)) (q (w 0x34c3de841b0e6e 0x1b445c86a70577 0x1b2438e80230efa 0x1b613284a11202) (w 0x149c14a85050ead 0x31413483d10496 0x8c3be806d0182 0xaec3be406d8d92))))) (q (q (q (q (w 0x22e4353854b0046 0x15843da871d110a 0x1b241ce874f00da 0xa4449406d8a32) (w 0xf4415a886f0162 0xa41bf42658836 0x99215dc2bf0b16 0x1df403680c10496)) (q (w 0x14641ce874f0046 0x8c248877c80db 0x1b628c806d0f36 0xa22125c31704c5) (w 0x99651982870a66 0xc5e0288085015d 0x27c05a834b00c5 0xd2e20d886e816b))) (q (q (w 0x79423f82ad14c5 0x2084381840111f6 0x1fbc07d86410fca 0x168c2d688410fa2) (w 0x1e041ee80910b4a 0x83c063884f0ef6 0x1df43b9874112d6 0xab601187550eee)) (q (w 0x3821cec9e31201 0x2442d187d10fde 0x278c3a787bd018e 0x69c293839d0a02) (w 0xd840da40e1822e 0x15cc1ee83830942 0x91a0d3c74f0f7a 0x91e19886a7009a)))) (q (q (q (w 0x100c1ea86fb01bd 0x140437e8085048e 0x19043b380a90f6a 0x69c06380910b5a) (w 0x2442d185ad0fa2 0x384285874f018e 0x1b4156842907a2 0x79426c81e28153)) (q (w 0xe744f1874f018e 0x38428f896c81c3 0x2a411381e901de 0x31c04840a980da) (w 0x16ac285874f01c3 0x2a603680a90bb2 0x1b4054850b0f35 0x2a428587368153))) (q (q (w 0x156c4f140a980da 0x2a603680a909c2 0x1d9c0ed882913ed 0x45c10582690406) (w 0x1b40548a8f0dfa 0x69e0cd8a328153 0x10fa0f1c1010b15 0x13442978475141a)) (q (w 0x1fbc3e883dd01f6 0x14406880b481f7 0xa1c0d3828a816b 0x69c09f8a62834f) (w 0x91e2c081a784ca 0x1b22132c1d303c9 0x1b603680a90a16 0xa2a054c271064d)))))) (q (q (q (q (q (w 0x55611781e902aa 0x91a156c80d0f01 0x1c403b808d007a 0x17a42d18095011b) (w 0x139c3fc80de848f 0x98e0198262873b 0xe1c410803d0495 0xd941cf424b812a)) (q (w 0x25d21cfc3d10a06 0x1bc011877d07a2 0x10fe28583bd80da 0x241c2f887b3025d) (w 0x11c604a85a90b56 0x10fc1de80230825 0x2340cf84708827 0x16ac2d685f1036a))) (q (q (w 0x1c403b80c70496 0xe1c14e87ef1226 0x1f441ee838306c2 0x4641e880de811b) (w 0x1fbc07d846701d2 0xbbc15241b587ba 0xb3415b82af06ca 0xa7616e82df06f2)) (q (w 0x100c01c83a10656 0x1bc06380950802 0xa9a16ec6350b46 0xf441bc837f056e) (w 0x1bc16e86d908cf 0xa9a0dac1b507ba 0xb4c271843d01d2 0xa741bc837f0042)))) (q (q (q (w 0xef40da806c853b 0x6d61de80450826 0x6e2169c0230625 0x2341258821094e) (w 0x31c1ee807100ee 0x31c12387ef0fa2 0x1ddc3aa842905a6 0x236011877b0e1e)) (q (w 0x3ea0dcc0230719 0x3ee1de897703fe 0x84424582271165 0x100419583a10136) (w 0x3ec2f486350806 0x15640dc83dd018e 0x6d43718433011a 0x10fc03683bd0046))) (q (q (w 0xdc18f89fc811b 0xa742718365055e 0x2724396883b06fe 0x1bc011872907a2) (w 0x23604683bd00da 0xa2c14382591241 0x3ee04687bc8137 0xe0c1c283db04c5)) (q (w 0x90405680ae836b 0xa94336849500ae 0xd9433a89990876 0xf4408b883b09c6) (w 0xe741be40ad8dfa 0xf442808767056e 0x1bc05682170dfa 0x1df407d806d12f6))))) (q (q (q (q (w 0x1c1423340ad8046 0x2034046806d00de 0x23401182ad015a 0x84031408d815a) (w 0xd841c14021804e 0x15e42cf807e804f 0x1abc233407f8d6e 0x1b403780230d76)) (q (w 0x68c348406d811a 0x21b40f440ad833e 0xd6441d40fb825e 0x174c048412f80de) (w 0x21043e88ab08373 0x84604885a50b46 0x13a2120c4e70405 0x3ac07682ef06ca))) (q (q (w 0x3fe07f8096848f 0x92e24c826f133d 0x20d44f084dd136d 0x98e22f87db12ee) (w 0xa22137c2ef054d 0x24e20c5c25b0316 0xed214ec51b09a2 0x11dc3ee42ad9302)) (q (w 0x1dc0388584855f 0xb4e19d8812856f 0xb62047c547011d 0x1fbc14e42d9856a) (w 0xb7600682a6853b 0xc4e07380ed10dd 0xa7a1bec0d50821 0xd14006429f80e2)))) (q (q (w 0xb1c1c3438d8672 0xd8e1b18382873b 0x10d21dac0db143d 0x68452043bd858e) (w 0x107620e81f48827 0xf601e82c70f99 0x1d22219c87506dd 0x110c3f344358432)) (q (w 0x1ec048443f833e 0x11fe22a895488cf 0x1adc45f8a4d00fd 0x1e742b287b680ff) (w 0xcfe1f6833e8913 0x10b407784170841 0x4a6483864b0252 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389877416323669033009156),(3,1153045214430617760),(4,9482747966750479745108),(6,119860593524869),(7,9664757776),(11,10920940892388331790341),(16,7674732831760427630725),(17,16979255381),(19,188022797328471),(21,33853944816841031409844268),(27,1121527164602957921),(30,31133308234798268361678855),(33,3300654586388159879863221498903696558469988356),(34,16980582593),(54,139103724535895),(63,2535563671855190409825249164050436),(64,15089945617330784911409),(69,123709823770784),(70,1139537711398051865),(71,9408979020803647176866),(77,1000352270494106844473351020576),(84,1153061709319626945),(86,756683909819277361),(88,9335070422577039343748),(89,122610311659660),(90,1013395138041413765),(91,38388006967742993730805780),(92,563003285842878496),(111,1139548159443583138),(112,1261061226339966996),(113,16712081601),(114,4612122914324513988628),(123,6247145584145743035067464222392326),(125,257509664014224383754369138696),(126,6789217068525546537093),(127,18135842811238431282331656),(133,810742502202318980),(136,9224389966931546308795),(137,32038674249289998237229062),(141,126455515512999),(144,84626615338611193600483348),(148,1052320364074682623990981533734),(149,1387177408666705956),(151,139102515781653),(153,2535563671855448907461402672087084),(154,101166882300067),(162,4649056922773817245740),(165,314465182133603519358027825172),(168,102266259734690),(170,96725429056282854917668884),(171,1261030437799796743),(172,4612122914324849532948),(178,1148531716178313370),(181,1067474069577007252),(183,15168086149),(185,1720444884831576111),(187,140204444541135),(190,77380144857966262831538351),(191,15503597743),(193,131403989008559),(197,11806488200064071442464),(198,125732122554547016065908743),(203,98967322140813),(204,152464114477142015958780054190553332850734),(211,1000352270494138392211066626080),(212,13959225353),(214,1085473625552068770),(215,9408924944619749523601),(217,140204713124013),(218,846781818058660489623374995460),(220,2213848007115335213076),(230,1080969475564830864),(231,1265632997030903828),(236,16980394189),(241,124259109511301),(247,3023169),(253,14020088513050473570349),(256,140203706245310),(264,28412966764657727915630612),(265,1416251146015577951320248078331387962582048788),(268,2040001),(271,9298023808193998979227),(272,15503532165),(273,1144052860663316671),(274,140204511600833),(283,38387232159450403762200638),(284,9408852893623251181730),(285,1955517018993661739027),(286,103915996954786),(287,1873550777609060432),(288,116011228922022),(290,1121528813467713696),(291,1126017018657079459),(292,9372026980363782176934),(293,9445881507353221144751),(294,4612194975767178092576),(295,56494725384528361937416607972364173316),(298,13208364209916567248966),(304,140754602959068),(305,9445872513350387859624),(306,1387141674538803220),(307,8194407950801318875095517702299680),(310,106115691282594),(311,981900731069595780),(313,12819202210),(314,11806208974137992675345),(315,1148517422460141730),(317,63473212966837899587181743815665393708),(319,140204511453359),(321,2150158270771006118239079124811820),(332,1153061707440578720),(333,3911115110478942609412),(334,15237582624166085640279),(335,3468379728164182761491),(336,26643054691),(337,13221773444),(338,13355991172),(339,14161297540),(340,1859716),(342,307041169708493863709275947074),(343,14093884491596093415511),(347,15089733919008555704326),(349,124259579633797),(356,1468220762757849094),(357,16710533144),(359,15436726471),(361,932341890627543176),(363,1085491218207932578),(364,117111948624008),(366,981900731069595810),(368,15053020595190753755202),(370,13758644356),(372,13892862084),(373,32040297760945562395926534),(374,14698168452),(375,119860593524899),(380,309519165997544756919495245870),(385,15168282788),(387,828761849185075333),(391,12987016787981905371153),(392,13577312602189103489072),(393,1745059),(395,8117526762517664243845),(397,15436644488),(403,1153061709319626942),(414,9335137992517053178016),(415,1013430876330262673),(416,8892262985418631422092),(420,34156213156237184156049425),(421,15503892644),(431,15384967400829514850324),(433,188022797295635),(435,14631469267),(441,262474421489161483201370275844),(446,9445746397716005126289),(453,279808000370424893023302664236),(454,132505782591621),(455,3579078225700204052500),(456,9335174021863357972648),(457,126035128804232467466305562),(460,314474553079800153585719427120),(461,77380661434356521609183406),(462,1540287703718486023),(463,139103120875733),(472,262472305979671137239970709570),(473,932333093527847048),(474,123709958094993),(478,15237506058024617959431),(484,13960249415),(498,311992929976338370547801489474),(501,1153045214564942032),(506,77379554490089513927573649),(521,89464680084040120937947153),(524,138554573168781),(526,8744644003431160627348),(537,102770058275970783923052564),(538,16710983744),(539,1153054009650970799),(543,279807698323495988993156718633),(544,77380624486822979638263982),(547,136904298184728),(548,136901815607429),(549,1711473419906539573),(550,990895282853200005),(551,1144046262788087982),(552,11806353092076257017881),(553,136905372475576),(557,1639371844329504812),(558,1639378441399271468),(563,1261054628464951321),(565,16980222097),(568,2109531547004919005516342287835144),(569,1135039063399170220),(575,14020592917858610585653),(578,7121298999747529801873),(580,9482761497890326970464),(589,257511174986999933356833144849),(590,1144046262788145326),(591,1144045712428351662),(594,63474551769304308966083993069517905969),(600,11363487112520941248532),(602,111225344855139286881009711),(608,56827052665887519546088331729502306370),(611,1085498366040055973),(612,279807698175895012607363776544),(613,136354543165644),(621,136348636086288),(631,140204444229816),(638,29319919505400516070023188),(639,34897142890843105039145970796073951223969451884564),(644,17181909173),(645,2039977),(653,14093884496544566927454),(672,1153061708514320574),(689,15839543493),(691,17114652847),(701,3910998008641085620268),(704,1823994134176776196),(705,3449113),(706,1842008532686258180),(707,4612100396326377136148),(708,15385147558008749203476),(709,124259109470341),(710,16175087821),(711,2629913),(712,3547445),(713,2398346971950310694932),(714,176473763946516),(715,140754603163873),(716,9408843893572164190248),(717,1751958533056086060),(718,1769972931565568044),(720,10805051408),(723,176473763946504),(725,3514649),(726,3547417),(727,15033171973),(728,3219739),(729,1274554979637575684),(730,3318043),(732,3350817),(733,38386973832974677137629204),(736,314474553079809160784370073648),(737,3547433),(738,14352044320389790793794),(739,14499618272979467206722),(740,12752191651),(741,14794766178158820032578),(742,140204511707358),(743,1842030525603495980),(746,4612100396326712680473),(749,2150190453584585897409895756611588),(750,15790975927630359339028),(753,210562785665109),(754,3350847),(755,11275370536),(761,3547457),(762,3252551),(767,14942340130748496445506),(768,124826092304153396034289690),(769,14130701413602044952646),(770,14228160596),(771,12885983296),(772,16912515196),(776,136905372737720),(777,3579091736498750930976),(779,72845455256526777146785932),(781,14765695109),(783,14765695186),(788,16107208816),(789,129755526832261),(791,1081430),(792,959376134184910997),(793,15436120166),(796,2892057),(798,1144006670839177256),(799,1081368),(801,15033466976),(802,3383655),(804,3449191),(805,3481959),(808,140754468642997),(810,15503769766),(812,12080676916),(815,3481969),(816,9445863475360981967008),(818,1860053722890649650),(819,37783101318059662709923844),(820,51177427936563469212387987541813526534),(822,136354073264332),(823,11843372695856515293204),(825,5192891141994123632034088530215056),(831,3137877),(832,8855473082259450224692),(854,89464348038143194538647559),(871,130305886814344),(873,1148550411231920273),(874,869296994543485073),(875,1535760461839237140),(877,16980582641),(879,29319919527918515348176916),(880,1153045214430232721),(882,140754603163870),(884,3468379745756368805908),(888,15385147574503235821645),(890,1720444883154198590),(891,9482775003198496850098),(893,1148555359436914863),(895,9445818456959444689056),(902,123314603042287727034376258),(908,76171182140342292813521032),(915,11806425149670160670752),(933,1261061224729354257),(943,120960574963893),(944,959381083127947397),(945,1720444884026400827),(947,2031748),(956,981901280825409620),(964,119860593524822),(971,423388948346871828),(979,1080983771162443888),(983,106115557081250),(988,1157562001888608368),(992,12618036870511105556559),(993,1139548160517644476),(994,1720444885033271358),(995,188022797295701),(997,1153027619828285585),(999,11363577188362718978073),(1000,3383639),(1001,3416445),(1002,37782916796576829731733536),(1004,14093884496544566927422),(1005,1153060609606951132),(1006,1720444884026613847),(1007,2810137),(1009,77378373745326614956474513),(1011,279807698323500495343442247728),(1012,138003474981012),(1013,1148557009912430812),(1014,12544348973408069525524),(1015,3383679),(1018,1157562001754161216),(1022,136350247157824),(1023,15385147558010427047996),(1024,1157565308677881920),(1026,3449175),(1027,1148557009912299708),(1028,3579091739247999860768),(1029,38387896273767753061204000),(1030,17114833145),(1032,3416405),(1035,3514721),(1036,29319919527907518755242016),(1038,1153054011597365424),(1039,3449173),(1040,14094852773213029253207),(1041,13208422760010325221446),(1042,1153061709319864508),(1043,3137857),(1045,14295867540),(1046,1153054010859290784),(1049,1126004373065261234),(1051,262470492037476332793191841836),(1052,2576128491667288936085707345477676),(1053,139102516822164),(1054,846777897163235461),(1056,3416373),(1057,1153060609606951100),(1059,29319845709414273399390228),(1061,140200551743650),(1062,3514709),(1064,12987016787981436035104),(1065,38388006895679902000398401),(1066,12987070831176964505632),(1067,1819512527466643500),(1068,1139548160853287093),(1069,314474553079777614144353992736),(1070,1860056471401324606),(1071,1711437685778513980),(1072,14295908500),(1073,8855473099851636269140),(1074,124258841370820),(1076,9482747966750613733440),(1077,38388006873149807692054560),(1079,15168348324),(1080,1017921279804940452),(1081,959367887847833733),(1083,38387453479834795660148768),(1084,828761849185280148),(1085,1724930340168548422),(1086,37783433305411993916112928),(1087,1711498158918287452),(1088,111225861386506744800010288),(1089,1135039062660972740),(1091,9298240001319292731525),(1093,12618144956902162448454),(1094,29319919527907518889558048),(1096,72846082459336082153635976),(1098,137454121795771),(1099,1724931989905834064),(1100,37783433354950489835978772),(1101,3514711),(1102,12544200349122673680409),(1103,1080943078694789144),(1104,8855391997672062066729),(1108,1148555905367113890),(1109,1445724208050831420),(1110,37783433354935644281241632),(1111,14020088513050473668653),(1112,10805075984),(1114,9445602261634255175840),(1115,1153027619828400290),(1116,34155733495824480477544465),(1117,3121493),(1118,68310359903299754909147156),(1119,1787965337157812228),(1120,208915598762076),(1121,17181909185),(1122,13154230309),(1124,9445881516150320627874),(1125,475423382946137693177195593753),(1126,10330613552982870097937),(1127,1711436584052031547),(1128,138004548583588),(1129,1022438075987951764),(1130,277331515939624790701357154348),(1131,9445881505701738938530),(1132,1531305793096949828),(1133,103366241099940),(1134,15975348768584749072392),(1135,990895284665188492),(1136,136901345706132),(1137,14610298737421724516418),(1139,279807093712985204193264795680),(1140,136353401929873),(1143,103366241058964),(1144,277330608654923736974124138512),(1146,140754200043689),(1149,1585320401457225760),(1154,2039989),(1155,3481897),(1156,257506036793989633953746812936),(1157,1711436584052072507),(1159,154487222845510),(1160,1135044007711178816),(1162,228700566265876),(1163,3394583760613008416788),(1164,11806488233050628382752),(1165,1613989),(1166,5172638446277990141194655717916862),(1167,12064648055249806393410),(1168,14905446628855839596585),(1170,119687567288493311217205314),(1171,1711471770773463132),(1172,1148548762098712766),(1173,2398355985746635202580),(1176,136355616866513),(1177,7674638256168252850309),(1178,38388006895683750760775712),(1179,122408425186410819356295234),(1182,12987070831177568526368),(1183,72845455265533976401526924),(1184,13960265861),(1185,29319919527918515347783700),(1186,112713230590085),(1187,1720444885033402462),(1188,77380661380312225092485265),(1189,8892267488468502978700),(1190,7859141737249454276770),(1191,17114800369),(1193,1144046262788169902),(1194,14020088513050138124341),(1196,140752589545632),(1197,15436865735),(1200,1153054009718317232),(1203,279807698175895011507852148768),(1204,37782510954696409709248544),(1207,140204444623032),(1208,15839584452),(1209,6457112614906776092808),(1210,14765695124),(1212,9445881505703014105250),(1213,140204712829121),(1214,136905171460193),(1215,12544200348022960726041),(1217,101167217918085),(1218,58337681405932864185581713),(1219,1148555360644874433),(1220,9187491980684071280800),(1221,13208364209916567142451),(1223,7231862348606625349765),(1224,1153054010859307228),(1225,120960574963860),(1226,14093884489946423287870),(1229,14020088505352482988085),(1230,1153061709118423233),(1231,9445881514501254799550),(1232,9445881516150522241214),(1233,1017921280006226052),(1234,140204712886465),(1235,1153061708313141438),(1236,36875853429412795251048468),(1237,3468379745755899002888),(1238,17114800353),(1239,16712081633),(1240,139104396001444),(1241,140752589668572),(1244,12987016787982039588881),(1245,15101239444),(1246,9445881507354093682848),(1247,15503753380),(1249,1878034033519509524),(1250,14295892166),(1251,1135039063399170237),(1252,16980582625),(1253,111225344864159681416273961),(1256,950367285595668612),(1260,96718677692073663508422681),(1261,936857587298738309),(1262,131407076262084),(1263,1062973768954380456),(1266,15503769769),(1267,38388006954232195318513696),(1268,15385147560759206117436),(1269,9445881522748464136354),(1270,131957436235919),(1272,10330361346455935025169),(1273,14295916708),(1274,13208364209916566986790),(1276,14093884498193632993367),(1277,13577880060690827116624),(1278,981897982156111924),(1279,1067476821644779680),(1281,14093884498193834369086),(1284,8486358059002610696360),(1287,4612122914324849532953),(1288,314473646385412919117069566022),(1289,314474553079777614144354091056),(1291,14093884496543895789647),(1294,210472778815035258179799793668),(1296,8276094665860639745236720700375072),(1297,1711436585125765173),(1298,517249969098023311461261407400700556984364),(1299,14093884498193834369118),(1300,11806479219254303899693),(1304,9445746397716004733073),(1305,14905541226988472623148),(1306,103670075013913113367658534),(1307,119989023840511190087385094),(1308,1261030437329993735),(1309,807226369962101599172454383657),(1310,1012738319093439253098075930628),(1311,115465033918169381509677135),(1313,111225344855152482161532969),(1314,1711436585125814331),(1315,342311506039324676),(1318,119688268305299409180672066),(1319,1135039061654339780),(1320,58488323989294119146948471849461481476),(1323,15680241429891399876656),(1324,981897982156013608),(1327,114859316620739711664037924),(1328,1135026966690889852),(1329,14905446628856040955950),(1330,1008905279020638229),(1334,15237474528977861886031),(1337,1067465824917815432),(1338,12147925016),(1339,111225344837137533896097839),(1341,1135043461646721172),(1342,15089819494548301324294),(1343,14093884496544566591535),(1344,945897415875457571913424764975),(1345,139105067212996),(1347,72544367756494956485935258),(1349,76171181955672715442585733),(1352,136905372737705),(1353,12416524340),(1354,136354543149262),(1355,9445818456959310102673),(1357,140204377366732),(1358,108203546882508916916019270),(1360,124255821119637),(1362,4169428084752130891808),(1364,1121520014354006068),(1366,16174915748),(1367,16644931753),(1369,169876694179860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ca245c1bb02a1 0x35451843b98772 0x129e011872a8923 0xf9c4ce44c58e52) (w 0x1e240118778899b 0xf7c23e853489c3 0x25400980908a0b 0x8cc11588388027)) (q (w 0x6440c988f08a33 0x173c329845c8323 0x147e3d780ae88bb 0x284a291c2310509) (w 0x30c13a4527833e 0x134c23f84268a53 0x8c40f481e501de 0xbbe1dd82ee88ff))) (q (q (w 0xbba299c5450735 0x1d451b42ef8796 0x3b407383028a6b 0x39c0a4842108e6) (w 0x247c16440ed81da 0x1d9a164c6f30dba 0x1340e543038016 0xc0a09ac139026a)) (q (w 0x12840764139920a 0x39c0a481348397 0x242209ac14d01d2 0x1b9a29bc0c7033e) (w 0x114076454780da 0x152e18184a10a93 0x68c09b804d001d 0x3a4073800b0312)))) (q (q (q (w 0x151a09bc19f0da2 0x203418141398272 0xcbc01a82c88a8f 0x265425b842b085a) (w 0x14143ec8477099e 0x18cc2a387050dea 0x1fbc32281cb0272 0x11442f7865f0bd2)) (q (w 0x152c0058607026e 0x16c26f8246806b 0x1ac034883b00aa 0x3c1958039019a) (w 0xd24264806f08e2 0x8c1ee82130c0a 0x179c0e384770dce 0x82410787050cb2))) (q (q (w 0xd412b85c90a66 0x72c09b81390c66 0x12842a58607018e 0x1b740a6800b0292) (w 0xd635783030de6 0xc0c140820f0269 0x4e407640698942 0x1a42f384430dde)) (q (w 0xd601a84a10016 0xc0c01a85490db1 0x26b422740358942 0x72a034c6550876) (w 0xd601a86eb1392 0x3b60d180c30515 0x1d9a09ac0c313e1 0x26f201ac00b006a))))) (q (q (q (q (w 0x145209bc55701ae 0x115c2884139874e 0x1cc03c85808293 0x71e1e38376829b) (w 0x12720e5c2f90a21 0x84e21e84390302 0xa8c15484a11105 0x143401a82e5048f)) (q (w 0xb2405886088593 0x4740ee82a30552 0xa8c1bb40b1806a 0xd5a181c035054e) (w 0x128416a82db009a 0xb9417482a50546 0xf1c05885e7006a 0x138412340b18606))) (q (q (w 0xba417282ed0162 0x21c1bd40b1806a 0xa8c164860909c2 0xb9417482ed054e) (w 0x2c60588659006a 0xe12123c15b10e1 0x219444142c989a2 0x9862a782608607)) (q (w 0xd263d3800d0161 0x10541f384718686 0x1e2a7840f000e 0x297a13ac0c904e9) (w 0x1012207c8410fa6 0x59c2204505875a 0x187a220c14702b6 0x25d401482b513a2)))) (q (q (q (w 0x151e15a89d08a67 0x21822a4c1ab0f5d 0x87c05745478a8e 0x1f4c23f421f814e) (w 0x12fc275447f8b22 0x15861df83788a97 0xad443084e30845 0x15ce1e3840c8adb)) (q (w 0x207225ac4b50e69 0xf7449a457788d2 0x15f628587068af3 0x1ce22bfc6730a79) (w 0xf441bb44a7894e 0x1ce415a839109c6 0xe4628584a70e52 0x1cda14ac7af0529))) (q (q (w 0x129e39b84f1041a 0x1f8a2cfc09f017d 0x25822a4c8b50a92 0x2a1c2a145bd868a) (w 0x174e19b89fc8b7f 0xbfc2e983bb0e59 0xefc39445d38e5a 0x1cda2fbc3dd0f8e)) (q (w 0x1f0441b45f989d6 0x5c11985da8bf7 0x14a40208363025a 0xf7448c819d026a) (w 0x253c1a9873b0d26 0x16b42f987310e4a 0x18d43e886410b86 0x31c19583a1080a)))))) (q (q (q (q (q (w 0x1c8c39b83910ba6 0x11ec0a24017894e 0x14b422882330456 0x15c40cf87271396) (w 0x143439880170e6a 0x1c1c31d865f07ee 0x101432085f30a16 0x31c1c8832b0742)) (q (w 0x1cdc25387230ba6 0x17dc4fe40178bf2 0x1cd44a783390e76 0x18d43e880170886) (w 0x101417f850b0e0e 0x174c063832b0742 0x5e25387230e6e 0x16b41a9874b0d25))) (q (q (w 0xcac1d084050c82 0x129c39185d3018e 0x10f40fc86f68673 0x220c4fe82d1072e) (w 0x13c44be841b02ee 0xfdc253857105fe 0x1cdc1c8850d0ba6 0x5c39783390bf2)) (q (w 0xb2c39b850b0e0e 0xad452740178e6e 0x5c39541f990c2 0x6600c829a802f) (w 0xd6c1eb836d06de 0xbfe1e3861a85a3 0x196219cc4fb106d 0x252c2454397810a)))) (q (q (q (w 0x237a245c0511266 0x13ee0d586d50f5e 0x17fa030c0cd00c1 0x14541f18a3305fa) (w 0x1f744a385310a26 0x17442c887ef0cfa 0xf1c37045d189ee 0x5a40fa45d381b6)) (q (w 0x18ba0b4c1050842 0x18222edc6050046 0x176a2fbc41b02de 0xa922edc41b02de) (w 0x10e407485f982de 0x220a074c41b0876 0xd9c17384730ac6 0x75c20d88a909d2))) (q (q (w 0x176e07484870bb6 0x106c0828aa102d1 0x14243b3416983ae 0x84c2fec41f0976) (w 0x106c15282e90546 0x5bc0b485db01d2 0x17e421e41698836 0x46620d81690232)) (q (w 0x108425d85090df9 0x46407380350df2 0xa8a08cc41b01d2 0x18a20b4c4230b16) (w 0x5a4084843d8162 0x464189841b02d3 0x5bc15a85fc8b17 0x106c08c80e90b16))))) (q (q (q (q (w 0xd601a86f881d3 0x51208cc5a70e4d 0x10f20a2c1930336 0x8c35e419b8106) (w 0x8c388458b8d76 0x8c3c645a78e1e 0xe9c1c945db8efa 0x55c45f435d86ba)) (q (w 0x7dc08480b08bf3 0xdf61aa837c83ef 0x5e63e28179128d 0x19b22fec6d706e1) (w 0x2fa1e1c3b70786 0x13ec0354607813a 0x92e2ab824a80d7 0x1332043c087072d))) (q (q (w 0x111422e43978a0e 0x1a620d806888bb 0x126a223c4470d91 0x1c411d419d833a) (w 0x6640a181908477 0x1b2c03d87388287 0xd415289e48323 0x266c462840e8333)) (q (w 0x8c43e982ab06d6 0x87c0b180ae86d7 0x5ac10f4163832e 0x230400c416b8832) (w 0xfaa00cc36d06de 0x6210fc3bb07d2 0x159454b40198de2 0x125c4a982d487d7)))) (q (q (q (w 0x2ba166c037059a 0x108a20cc3cd04a2 0xf1c13044978572 0xfc03c80928937) (w 0x13ee1aa893e899b 0x40415f88d30845 0x189e285871e8c47 0x1082314c30512e1)) (q (w 0x1fd4461462d89c6 0x122427546338ea2 0x110c440448987ee 0x71c30d89d08ca7) (w 0x4740e3c2b5078e 0xd9a32bc1dd0c4e 0xb9e271888305ce 0xb5400f89bf059d))) (q (q (w 0xd9e171834305be 0x4d422a8a570b51 0x12400f86a9084e 0x1e8c18d844308ee) (w 0x12841b388830836 0x12241fb8633033e 0x1b2c4d687bf0c4e 0x20443f784fe86cf)) (q (w 0x10fc32e865b0586 0x67c3b487ad0966 0x13fe23b844306b6 0x19c16a8325059d) (w 0x674354835101b6 0x3bc0cb810b02b6 0x110c27f8455084e 0x47420b841b0f46))))))) (q (q (q (q (q (q (w 0x18cc0ee84890c4e 0x1e3c4d687bf07ee 0xd9c32b877f0d96 0x189c08e83671346) (w 0xae4304406783ba 0x24141c8406780ce 0x1dfa033c067033b 0x1bc48281911376)) (q (w 0x81c07e406780ce 0xedc30f40fd83ae 0x1c41b9420786ca 0xd9e1ea86e4864b) (w 0x119a1dbc0670f75 0x220a244c5ed0b06 0xdc4155897108de 0x54423385a51022))) (q (q (w 0x122439382270222 0x31c20d835b06d2 0x9f439c81910d96 0x1c044c3875101d2) (w 0x121c3db84950e3e 0xedc3ce87bb12fa 0x11bc15889708223 0x1c04454850714c2)) (q (w 0x14ec275417782ee 0x25f424a81770222 0x4463dd83b70f3a 0x1e8c221894f0f6d) (w 0x5de38f87bb0222 0xedc3ce81910b75 0xc1c30444878d96 0x8240eb86e900de)))) (q (q (q (w 0x38c3a880c7090e 0x1c7c22187b70d96 0x1e740bb87bf07ba 0x13f2244c7bb076e) (w 0xedc3ce86cb0322 0xf743d180e9092b 0xedc3ce81770f7e 0x114c3db44fd8912)) (q (w 0x220c010860889ff 0x254c06082e30652 0xf740c186e9093a 0x8341db879d0f7e) (w 0x61403240218f76 0x220c0cb81510602 0x125c024810712e2 0x76c30486d50572))) (q (q (w 0x1aa44be841b0042 0xf7438084a11172 0xedc3ce81770f7e 0x12243d185f70322) (w 0x1c7c27e87510d96 0x1d4410684ff0f76 0x1efa010c7bb09fa 0x152c16a40658222)) (q (w 0x141c04f85be8223 0x15fc33081c8813f 0x9ac14b829302ba 0x83440084ec82bb) (w 0x1aa20bbc7bb0ea2 0x1f4431a80d91372 0x1efc1ee87510f8e 0xedc3ce87b702ee))))) (q (q (q (q (w 0x90c224860881b3 0x220a0e4c7bb0722 0x1ac3d183470836 0x18240868051146a) (w 0x1edc10687010406 0x89c4c2406b84d2 0x1ac0e881db03ca 0x24c1b880390556)) (q (w 0xe842d685911022 0x1f1c3cb86250c3a 0x834010835b0e02 0x1ec45c86a90f76) (w 0x1c7c3db81c907ba 0x3641db879d04d2 0x1b2c0bb87bf0ea2 0x1d443dd820d08a6))) (q (q (w 0x1ae0ce87ba8073 0x36628383f10a7d 0xe403581dd0929 0xacc1d0830a821b) (w 0x11a4304815f122e 0x298406383450aee 0x36436581910a82 0x1efc3dc827d1192)) (q (w 0x1c0408683d507ba 0x1eec1db879d06b6 0xe403581dd0942 0x57e0798584821b) (w 0x14b42b88509090d 0xedc3dd80390502 0x1f045284177821a 0x20443e8864106e2)))) (q (q (q (w 0x3cc2d285a30b5a 0xe3c1ad8537012e 0x16b42334097818e 0x2a9414d419d8c32) (w 0x6741b8836f0752 0x31c1c78097007e 0x1eb43d186cb0322 0xedc3ce802106b6)) (q (w 0x1ac0ee810d0f6e 0x192010c71f0072 0x1eea010c02102ee 0x107a010c0210a16) (w 0x1b9201cc2b114e6 0x1cec288854d09ea 0xf7417b87350e6e 0x24f442a885107aa))) (q (q (w 0x204442686370cf6 0x253c25a4065818e 0x1cec42b892108a2 0x55c27b814d0e6e) (w 0x17cc2d686f10cbe 0x18dc31d82330456 0xbcc42a87d50c82 0x1941b7836d05f6)) (q (w 0xd6c06387250e62 0x1ca439584c50042 0x16b40ab8a1c80cb 0xdb403280c70e4a) (w 0x1ca41ad836f00f2 0xf6c168406b8e56 0x1cc40358641127a 0x13140108065018e)))))) (q (q (q (q (q (w 0x242035c7290e56 0xf6c1eb82e114fa 0x16b431b8157127a 0x19403586191022) (w 0x1cc439484c50042 0x19639580c70e4a 0xf5c170870d0a09 0x71a035ca2107b6)) (q (w 0x19204bc7370a16 0x2152032c3690756 0x43c216410d818e 0x43c2ce417788f6) (w 0xccc22a860d0252 0x1bc432f84b70966 0x8ac11986830d0e 0x284c50182370186))) (q (q (w 0x1cc4397868110b6 0x67c1ad84a107ee 0xe4427b84a70e46 0x25c39489ad0e76) (w 0xf544ff41298d66 0x51c1c089df08e6 0x106c32a80690582 0x51e402806983fe)) (q (w 0x13c408e83910a1a 0x4cc0a4419181a2 0x1f14115851908fa 0x28a41428a7f0a62) (w 0x13dc2f686770d0a 0x12840c881288293 0x26b439d814906b6 0x1c8c04b8729033e)))) (q (q (q (w 0x1cc43928391094e 0xe0416082128253 0x110c034872e8323 0x3440a488050252) (w 0x67c27889ad0e76 0x14343928731023a 0xe4425084a70e46 0x15f404b872906b6)) (q (w 0x1bc428c851280d3 0xbe4259865d0fa6 0x60c504412987c2 0x13dc1f181288293) (w 0x20440a6836e8253 0xb1c1618a330266 0x146c50884590d06 0x1ca41ad81290732))) (q (q (w 0x96c12c8681012e 0x1acc392873109ee 0x67c03483910942 0x1cbc22184a70e46) (w 0x4a6554850b0e0e 0x11d40a6c1ff0875 0x4cc0e5419d8836 0x6743ee894707c6)) (q (w 0x1cc433b8685115e 0x96412d84f70e4a 0x26b439d80970e52 0xe4427884a70e46) (w 0x3440a380690252 0x143404b872906b6 0x4a427883910942 0x26bc39a40698a16))))) (q (q (q (q (w 0x27ca034c72b00d2 0x21ba04bc3770a66 0x4a627189d1003e 0x4a40a3c08706f5) (w 0x47404b801705be 0x129c39180650e52 0x5e034872d0722 0x19400b82b50e51)) (q (w 0x1cb425387230722 0xdb200bc57d00d2 0xb2a032c3ab06b6 0x20b200bc737002e) (w 0x185a034c56b01ae 0x155c1cb40d780a6 0x5444548894833b 0x7260688572838f))) (q (q (w 0x155c11c854902b9 0x7261f781c882bb 0x252a0e5c5070a7d 0x16406680bf0142) (w 0x20dc53f88d48143 0x7463e285310632 0x226440884a3047d 0x181a109c3ab06de)) (q (w 0x6de36a81b704da 0x146a115c0e9002d 0x15a44614233953a 0x8e6042843c846f) (w 0x2022072c07b01c9 0x8fe1d5835b07ba 0x1ed2102c205002d 0x8a43e742438432)))) (q (q (q (w 0x62c531809a8453 0x107c20d85628137 0x106c01b84eb0976 0x221c15f86288317) (w 0x71a142c41b0576 0x125c173897102ce 0xd420d82850572 0x62c27585710ace)) (q (w 0x3da15fc28107ee 0x10f207bc1e500e2 0x10f215fc18b057e 0xdac3ff4285850a) (w 0xb9c08381c68597 0xd420d82b9092e 0x1dea0e3c43d0ace 0xb4636387b7141e))) (q (q (w 0xd5c0bf818500c1 0xb7c16d844f059a 0x76401b83f7101a 0x65c00f841b057e) (w 0x3a420d82b9092e 0x8840cc4061887a 0x18615f86db00c2 0xa120bfc07b0fd9)) (q (w 0x1d4a0c2c0e900da 0x183c3f789f9038e 0x1d440c2874102fe 0x11d4074801700da) (w 0x1d0c35a841b006e 0x27e201bc0610316 0x86401b40618fde 0x17ac26989c2806f)))))))) (q (q (q (q (q (q (q (w 0x134c4aa4185915a 0x195415c82a48317 0x65e278803503fe 0x7c20d86cf1105) (w 0x3a44b881670216 0x156c3c14199937e 0x65c0cc41c780da 0x65e07484eb038e)) (q (w 0x65a0ccc3e70395 0x12ec0a64197806e 0x3a6074841b13be 0x107c210802d0c85) (w 0x13ac27880e908c6 0xdc0cb89af0836 0xc5c05840378a16 0x53649b81a681d3))) (q (q (w 0x1ad2058c61b0161 0x62c0f24197841a 0x21342c8867b0317 0x5720d3c2310c32) (w 0x1f1c001415d81ba 0x19042d680130122 0x100431a87d106c6 0x8f40f84003818e)) (q (w 0xa2c51180808027 0x205c2f5867d00d6 0x31c2ec88410b22 0x84c03041c78462) (w 0xd6c0bf807b0c1e 0x4a030c4f707ba 0xeec006401380de 0x19fc4fc41cb8796)))) (q (q (q (w 0x1ec3a987430fda 0xf4c3bc41d9941e 0x209c3e242138782 0x1fb4010422193b2) (w 0xf5c01342858046 0xafe0fd8a24804f 0xeac11882cb0b0d 0xb36249899e8597)) (q (w 0xb72173c3650ac1 0x9ba16ec343066e 0xdd420e426f801a 0xeec1a442f389ce) (w 0xf4c1a443198796 0x283c3b843298782 0x233431c830e8667 0x1c14c831886af))) (q (q (w 0xbd41c540078a9e 0x22b214cc4b30972 0x156c1dc42f589ee 0x10341d085d486cb) (w 0x1c4c4d6872086d7 0xdd61e8861a86db 0x27120b0c1610c55 0x225c513437b8642)) (q (w 0xe3e268880a8717 0xe4619683db07fd 0xd6c3e988110031 0xe5e1f985988033) (w 0x1c521dbc2190e39 0xdc25584a3077a 0xe1c1fc871d0a22 0x168c3e987d10592))))) (q (q (q (q (w 0x218438743b98b4a 0x1c3451e835906b6 0xeee037870b0e2e 0x128c2288a4504bd) (w 0x10c423d84770952 0x18842f987d30c96 0x1c342f286250c3a 0x24401880050776)) (q (w 0x1c2c38b80330772 0xdc38e4005818e 0x1600280318e2a 0x1bc113820903ed) (w 0xb2428941f7802e 0x17a42f587d10fa6 0x8c40fb425f8516 0x31c1dc809104be))) (q (q (w 0x1c6c25584af0e3a 0x1404a40338066 0x31c16380b90772 0xc2000c0310002) (w 0xcc04a83b9058e 0x606384a10002 0xddc27182bb0bcd 0xac41e44005856a)) (q (w 0xfa427b8a591422 0xfdc206808b06da 0x1c2411880868067 0x123c0be853c83ef) (w 0x97e482801682fb 0x13640e981710bf5 0x5541d289d90516 0x16243e885f103ca)))) (q (q (q (w 0x16942d185ab1082 0x179a15dc0c70462 0xcd21dcc82b010a 0x254086803b0002) (w 0x1f4430685ad0c6a 0x22fc1c285c70c4a 0x1cc1b983db124a 0x245c05c880900f2)) (q (w 0x1c5c38586b1018e 0x1c5417882190e12 0x1c7c1d5835b006e 0x638883b90e1e) (w 0xa1430c85ad01c1 0xee38882190e12 0x1622039c2310b0d 0x1e62d282bb075a))) (q (q (w 0x1c5438b870b010e 0x7dc3888709006e 0x864037803b0e1e 0x1c24063806f0122) (w 0x25638f86b10432 0x38619784570fa9 0xe5452c831d06f5 0xa0c0f2410d8002)) (q (w 0xa1c145817102aa 0x13e41d2887c82ab 0x43608680048507 0x8643848a0f0d61) (w 0xb1c00186b0850b 0x1c2c1cb872110a6 0xdc38a82190e12 0x1c3c14283ab07aa)))))) (q (q (q (q (q (w 0x1c44000871f021a 0xe8404a89748007 0x43638f83ab0e1e 0x86438480c70d61) (w 0x18f42838542850b 0x4c40482790306 0xec465820903ae 0x1ac410c86d106b6)) (q (w 0xb9c38740138e22 0x179a009ca590026 0xee10481d71306 0x43435882191196) (w 0x15342a041838e3e 0xaec0fc870e8577 0x8c42bc872104fa 0x4c0c182190e12))) (q (q (w 0x1c4404a80030002 0x638f810d050a 0x6000803b002d 0x1fbc51388390e21) (w 0xa2c22c84570bd2 0x82400b8231115a 0x13dc38b870b09e2 0x1c5442d825b04b2)) (q (w 0x4e13e80d88007 0xee08989f501ed 0x5a04ac103002d 0x7cc00b40f781f2) (w 0x40e0f8801681f3 0x5a086c209002d 0x20c00b411383ea 0x22604480168107)))) (q (q (q (w 0x5a0c1c1d7002d 0x41400b41d783d6 0x4260848016820b 0x42a0f5c1dd042d) (w 0x7b400b410b83ba 0x7c6128801683db 0x5a0f9c23d002d 0x20f400b41f591c2)) (q (w 0x85e43c80168413 0x5a11ec307002d 0x253400b425191de 0xbc64c18016850b) (w 0x5a183c1dd13a1 0x194400b41af835e 0xdee3188016863b 0x5a1cac8db002d))) (q (q (w 0x774532439790b2 0xeee53a80168773 0x5a13bc277002d 0x774046416f82de) (w 0x1b60ee806c811b 0x5a0b1c1dd02c5 0x66c00b416982d2 0xef643980168337)) (q (w 0x5a0b5c1dd02d5 0x77404b43c18832 0x4a60ee8128812f 0x151a07ec0fd002d) (w 0xbcc00b41dd83ba 0x5e3af801685e7 0xf263be80370ee9 0xc2a1e9ca81057d))))) (q (q (q (q (w 0x7a2185c0550562 0xf3c1a443e781e2 0x234c21243f3877e 0x107654188428833) (w 0x1e12212c5f30299 0x1d9a216c3c90046 0x19bc39344318ec2 0xcde19b84708877)) (q (w 0x3b2224c04900c5 0x8c406181a3030a 0x5a42718860830b 0x62a0b4c2d506f6) (w 0x1d320c5c8410fa6 0x34437f42438486 0x86011802086f7 0x10ce42088110865))) (q (q (w 0x113e11883d10f1d 0x1a741a989dd098d 0x17ac39385290f16 0x3bc08581e91082) (w 0x48c21744518e22 0x27140f482c1023e 0x19f425f828b0b22 0x266c3c585eb0c8e)) (q (w 0x14743c7843b0b12 0x21bc213841708aa 0xe8415a80370f0a 0x114208fc771089e) (w 0xdc037811f0052 0x25c22784eb0e22 0xc6a014c771056a 0xa40ee856d003e)))) (q (q (q (w 0xa63b882b5006e 0x1e4204bc38d05bd 0x63c53b411f92de 0x7409488608247) (w 0xa9a00ec2b50096 0xad418983770c36 0x4c427987668253 0x107c1a984bf009e)) (q (w 0xaa416d82d510de 0x13e15a8313054a 0xefc027801d012d 0xba200ec2b50252) (w 0xb9c271826f02de 0xc4c043882b10c2 0x1234494401d803a 0x14f2027c2cf12b6))) (q (q (w 0x11ac2b740979096 0x174c19f81c90692 0x1a9c10383c7066e 0x1d3c06380c30f36) (w 0x4a606086c9003a 0x4c63cd82ff0ecd 0x23a40db83210861 0x2c20dbc33b00b6)) (q (w 0x1ed418981b707e6 0x1a9c09480c1003a 0x2c63648131018a 0x4a63e887ef1041) (w 0x293a0dbc0850ecd 0x6dc1bf886107a2 0x72600e82b505c6 0x234c437801f0ecd))))))) (q (q (q (q (q (q (w 0x740e483f3056a 0x138c30f41b7836e 0xad4043837e8393 0x60c1de876683bb) (w 0x44c0448766840f 0x21c08940898a42 0xc1400e8089138e 0x4141e884728113)) (q (w 0x226182801d0112 0x41627281d710dd 0x22421381090879 0x81c00e82b5020a) (w 0xf7423b89e68113 0x22604481dc820b 0x145c28a84a31045 0x82c38c8aae83af))) (q (q (w 0xa0c0c9833883bb 0x9341b3881910fa 0x13740ee874f0aea 0x1ea43b282b51106) (w 0x1eec07083f7036e 0x2c4098801d0f6a 0x24942c185f88327 0x206403b80710bda)) (q (w 0x3840cf843b0e4e 0x12ac51e8a3a83bb 0x145420284d10592 0x1f4448386410a2e) (w 0x168c2d485ad0fa6 0x1c445f81570b4a 0x242103c5f500ee 0x1a9a126c5dd0b56)))) (q (q (q (w 0x81c0c481a105a6 0x249417080cf049a 0x1d3c070830d07ae 0x25a43b287a903ba) (w 0xc343c681930e3a 0x2c436483f3079e 0x4c400e87b5036e 0x3861d080890f76)) (q (w 0x64e0488157056d 0x24a4191831f05b1 0xad444182711536 0xfcc1e7801d036e) (w 0x7407082310e9e 0x1e32070c0890f76 0x220c20d87a1020a 0x4c405887b5056a))) (q (q (w 0x3843de83a10f76 0x3a2070c3cf003a 0x147a074c6a70b42 0x2cc48e86fb019e) (w 0x1aa059c3f71096 0x16b431a81058326 0x1ef444586250fa2 0x1c7426f83590166)) (q (w 0x10f404286231326 0x59c01c83090582 0x106c1a58883083e 0x1ea43b282b50626) (w 0x743da81b70162 0x3843c680890f76 0x28f201cc6c90262 0x18d2059c1930fbe))))) (q (q (q (q (w 0x2cc03582e114da 0xe94042899306b2 0x2c43d48765075a 0x1e3400e87b50f76) (w 0x1e84364813101c2 0x44044871d0072 0x16a448386ac8167 0x3a20d0c1930b0a)) (q (w 0x103c20982270462 0x1ac32086370b86 0x1d9400880b30342 0x1ed438e84430f52) (w 0x8ec01c87a1003a 0x1e343dd86c90262 0x2ce058808901c2 0x1f4432282550701))) (q (q (w 0x3a61ed84790586 0x2ce00e80b30879 0x145c47381e10241 0x1c3417083ad08ae) (w 0x86c2d980988243 0xf5c1c9851506c6 0x4841b083a509f2 0x1f440ab819301d2)) (q (w 0x18dc31a85ad0fa6 0x3a607984430c82 0x8c42d083170ecd 0x1622090c6a7044e) (w 0xcbc09081d7064a 0x2e43d08405061e 0x2e63e987b50f52 0x79422a806f0831)))) (q (q (q (w 0xe0a090c1d31446 0x5dc09184d507f2 0x8b409041578886 0x197c05c81570b9e) (w 0x21043e987d10c8a 0x64c2d285a30b52 0x3c407980e900d6 0x1c7422180b301de)) (q (w 0x2c43d48765056a 0x743da87bb0112 0xe43d086c90262 0x722035c0e10f1a) (w 0x2ce077886f01c2 0xb8c18082cf05b1 0x82c557801d0e32 0xe60358039036e))) (q (q (w 0x29ea05ccaaf00d5 0x8c40e381e900de 0x743da80390e9e 0x2243d486c90eca) (w 0x1ac3c687bb0262 0xe605c84550166 0x2082035c0110ecd 0xe2059c3dd08ee)) (q (w 0x25ec01c40b987a2 0x78c0f540e18f7a 0x6044c988d30482 0x37c13e85cd010a) (w 0x22415a83130ece 0x21601c85010172 0x1fbc05980e10f7a 0x2c404885a30fa2)))))) (q (q (q (q (q (w 0x1e8400e87b50262 0xe4044878d011a 0x1f7415640b38d92 0x18d444d88fb0d12) (w 0x11dc09483831012 0x21206fcaa507ba 0xd6406f87bd12f6 0x1e8405c806f1326)) (q (w 0x4c4286878d011a 0x1ed43b287a90162 0x1b240598369003a 0xa72042c0390112) (w 0x4bc04840b387ba 0x100c32085ad0706 0x1ed405887a90e1a 0x1ac1b18585003a))) (q (q (w 0x2343d0839d0eca 0x1e3404283d50072 0x9c36480890262 0x9e098878d0fa2) (w 0x11ac15683890691 0xc84286801d06d2 0x1a9c195832d05b2 0x100447d89b90806)) (q (w 0x2141ea80270c6a 0x2c40db81310072 0x1ed43b286c90f52 0x154c4d04027803a) (w 0x21604a811280d7 0xa2c0f284ad1315 0x17cc2c8818b0c92 0x146c34586830d0a)))) (q (q (q (w 0x11dc27b83e30586 0x96c163803a8113 0xa1c14584ad0856 0x1a142f9818b0c92) (w 0x135c23b868b0d06 0x2b201dc1e503a6 0x86438488ad076a 0x2361e384f70e3a)) (q (w 0x115c01d82af0761 0x1c2c38b808d08b2 0x1c4404483f706d2 0xdc38a82190e12) (w 0x19f40fd403b8e3a 0x2b627b85910ba2 0x96c04682af05f1 0x162443581d30d06))) (q (q (w 0x2b4044803b03ca 0x1c4401b871508ee 0x1c2c38e82190e12 0x58c316403b8e2e) (w 0x143410c837902d6 0x22638e83c70942 0xec06183b50d21 0x1c2412f808900de)) (q (w 0x1c741e380d10432 0x15944c8403b8d62 0x1c6c1e380898e3a 0xb74206403b8076) (w 0xb9c1e380d1002e 0x1b4401d81f70462 0x5e38e82190e12 0x1c7400b849b0e41))))) (q (q (q (q (w 0x22419b840a802f 0x19c2ad83c506ca 0x98a00bc71d002e 0xc1c1bb403b8ab2) (w 0xf441ba82b504be 0x5c38980010113 0x22438e40178e3a 0x236275871c8113)) (q (w 0x1c4c04684070009 0x5c38e80890002 0x1c441ad8032800b 0x3b434880d506a2) (w 0xeac389868b0be6 0x289c34187d310be 0x5e35880050e1e 0x1c7400b823104bd))) (q (q (w 0x1c4200bc3b70e12 0x5c002870f0042 0x44d78712802f 0x5c38d871d0076) (w 0x1c742d38000802f 0x26b438e4033800a 0x1c8401dc0330e26 0x20c0574017802e)) (q (w 0x5c018408980a2 0x68c0618002802f 0x9141da871b0d22 0x1ac410c8709006e) (w 0x344387802107aa 0x169c38e80010e26 0x1c4401d8721000a 0x4240894001802e)))) (q (q (q (w 0x5e46c81128007 0xdc38a85e30a35 0xcc38e836d09ee 0xc6002870f0042) (w 0x97a00cc0190041 0xbe444c86b100f6 0x1a0c3ec876304b6 0x41d0870b0032)) (q (w 0x13dc10c870906b6 0xdc38a84770042 0xdb401883e307c2 0xcc002870f0e3a) (w 0x44d7871a8003 0x1c4401987130e3a 0x157c0f8852a8003 0x661f683f4800b))) (q (q (w 0xe6a018c1ef1395 0x27ac42584990926 0x402387668067 0x11e27c81388077) (w 0xdc3dd83ab0791 0x8c3c8408d8852 0x8c34e40b18f02 0x137429240b98d36)) (q (w 0x37e22f85590842 0x38603b803f01fd 0x3a60638ab303d1 0x272c26484250cc5) (w 0x3c407440ef833e 0x17fc43b8a3304ce 0xe8c077832d07f2 0x31c0cf84430752))))))))) (q (q (q (q (q (q (q (q (w 0x250a074c07b08ee 0x16540a640ef871e 0xa4063807b01de 0x1d643c38967065e) (w 0x31c000819f0886 0x11dc02287430d7a 0xdc3c286db0f16 0x3a4063802881ff)) (q (w 0xdc3c286bd0002 0x1d0c07f87870eb2 0x3a636d878b008a 0x1143a180290d79) (w 0x1143a186bd018e 0xca2014c4f1021a 0x89c12b8807064e 0x198c2f987270512))) (q (q (w 0x1b6c3c58001033e 0x1143a186bd018e 0x10cc2f540ff8a8a 0x1fac11383a10e4e) (w 0x25a090c545104a 0x1154259847508da 0xa403d80ff0242 0x3a43c885010a8a)) (q (w 0x1b9c06384f1021a 0x67c01b87850886 0x1143a186db0f16 0x1e0a014c0010d7a) (w 0xa628580291392 0x82022c13d0001 0x9c3be406580ca 0x42a888f4812f)))) (q (q (q (w 0x15a42a8879e81d3 0x80c08a81f281ff 0x48654981830b92 0x9dc028801f12e5) (w 0xeec0fa82170c7e 0x9f40c1810d0406 0x4be178863e8253 0x32434681290d91)) (q (w 0x2d2094c6af0182 0x5244d341318092 0x1b24086854f01fa 0x18fc13e81830106) (w 0xbc207ec1290d7e 0x4a6321818303fe 0x21613b81f30109 0x4a4101810d0f35))) (q (q (w 0xe52094c27d0306 0x80c08a827701ee 0x60c54981210b92 0x43447440f784fa) (w 0x269c1778149035e 0x154c03586d306aa 0x9f40c1800f087a 0x364006412181ee)) (q (w 0xfbc2a9806b06f6 0x72c1a184108273 0x1264042413d801a 0x2c1f789a7027a) (w 0x20c00140858106 0x59409881cc8007 0xc0f9805d030e 0x942001c00b0a72))))) (q (q (q (q (w 0x9fc13b81f3012a 0xa04041800b0006 0xfbc09c809f010a 0x12435340038182) (w 0x2bc0f682b3005e 0xc00681cb00ae 0x3dc0c1810d03fe 0x48409c809f0106)) (q (w 0x30c063812907de 0xbc413e80c101fa 0x31c09481830242 0xe11580fd0186) (w 0x14410480b50149 0x1a34063869e805f 0x30c06486be80af 0x7c4b9820280bb))) (q (q (w 0x3e4028827303e6 0x18fc042c2170206 0x2560c186af0776 0x1bac32180830109) (w 0x17402b8095018e 0x24ca02bc0c10306 0x10f202ec05906a2 0x5ec02e87670c22)) (q (w 0x1760c182790406 0x2822017c083005d 0x2a4427484e10446 0xb9417482a9006e) (w 0x1d9c176843d054e 0x60c14281f3005e 0xd430886fc805f 0xc060805d005e)))) (q (q (q (w 0x60c097402f80ae 0x30c178800e80af 0x3e0c1802f00ae 0xbe007810d0d91) (w 0x10f202bc3b50d4d 0x66c1e08251004a 0xc74270402583e2 0x157c19e850308ca)) (q (w 0x3040128397000a 0x2a540554005879a 0x6ec06b83410176 0x9e413981f300a6) (w 0x2243b3402586aa 0x13ec02a84ca80a7 0xd540f980a100b2 0x1d9c303848a80b3))) (q (q (w 0xf2c54a84cb00b6 0x9402c805306aa 0x7f405f40258d4e 0xbc061802480a7) (w 0x1bf4060800f021a 0xba2012c00f021a 0x14c05180630092 0xd441f6805b0032)) (q (w 0x2f422482e480a7 0x104402a819b014e 0x87c02983190692 0x15bc01a80c106a2) (w 0x14007810d004a 0x43435382810006 0x1e6c01780c3001e 0x3c086802f018e)))))) (q (q (q (q (q (w 0x161e882128007 0x10f2007c3130545 0x9615186fd135e 0x1bc03d810d01f1) (w 0xa8c07586af117a 0x190c30283ab09ee 0x246c4d88609004a 0x3c3b3843d0552)) (q (w 0x3c4a78704801f 0x3e15186fd087a 0x82012c34f066d 0x156420e402f82fe) (w 0x6606a8018806b 0x7e2029c93d0041 0x1840104059803a 0xae222802a80b7))) (q (q (w 0x62a02ec4430245 0xfc404f40618462 0x21611f802080c7 0x2044c1b10001) (w 0x6f40004095834a 0x2860df8000813f 0x2051c20f0001 0x82c00040a5842a)) (q (w 0x2ae0e08000814f 0x2026c04d0001 0x45400040af9526 0x2ee08b8000816b) (w 0x205ec1010001 0x4ec000404b8096 0x2fe08e811a8003 0x712064c11d0215)))) (q (q (q (w 0x8c403c40d5823a 0x35e22281d080f3 0xaa43b38111083d 0x3ae152843d001e) (w 0x107c21181670191 0x3ac073842281ef 0x1eba007c2a9001e 0x29c14b40b5816a)) (q (w 0x2242075c0a101cf 0x2ae02880ab01b6 0x1b0206dc4350f51 0xeac4cd40f9806e) (w 0x2f415c8a8a81fb 0x1c40ea81e68203 0x39e13580e68207 0x3da051c0a309e1))) (q (q (w 0x11dc056410b89c6 0x4461168264815b 0x4561c283150705 0x115c095815f05c1) (w 0x243c51c411785f2 0x3cc07d411b858e 0x42c1bb40fb807e 0x34007410b856a)) (q (w 0xb601680c8801b 0x11bc08382bd11a1 0xb340cc8348820f 0x48606e8294823b) (w 0x10aa040c08105c1 0x3640064123858a 0x3a035c55300d6 0x29c0ae400b8016))))) (q (q (q (q (w 0x444015806081b3 0x4ae15c898e8253 0x108415584e5002d 0x115c28b4017884e) (w 0x4be526804711c6 0x133c52384790245 0x145c28a84570cce 0x1f4c1d589e9008e)) (q (w 0x4c604f84848247 0x13409880b50001 0x4aa026c0a7013e 0x251205ac1090092) (w 0x1441d98349059e 0x126031843d0092 0x1aa015c2fb0055 0x242c015405186f6))) (q (q (w 0x1f4c1d580fd13d2 0x8b4467402b8462 0x154c13e805080d7 0x12c05e804480a3) (w 0x39e2aa80e6808b 0xa6a095c0bd084d 0x21041af81e90036 0x21042f881548037)) (q (w 0x107a098c5a50b56 0x1f6c26e89b1005a 0x1dca016c55908be 0x163c2944139935e) (w 0x127c2614135826a 0xd3402a84611296 0x2f424b4055819a 0x4ae15c812a8277)))) (q (q (q (w 0xf9a09ec0a509e5 0x2c06c4149846a 0x218c45085c081b3 0x1f9a0a6c7810ef6) (w 0x109c2118455082e 0x250416f82c1003e 0x2044127401f8572 0x109c0b0847282ab)) (q (w 0x2f615c80bd008a 0x542025c04b0201 0x2c13641018016 0x55e00588b682a3) (w 0x1eba0aec00b1151 0x2c46b415f8016 0x59600581ac82c7 0x26120b3c00b1291))) (q (q (w 0x2c4bc416b8016 0x5ee00589ea82ef 0x1f2a0bfc00b05ad 0x2c46441818016) (w 0x5a60058168830f 0xca047c00b011d 0x2c02640338016 0x2e0058120809b)) (q (w 0x1172090c1510525 0x2240904151845e 0x4aa090c157019e 0x8dc3a3412b88aa) (w 0x64e4d787448317 0x6663ba8a0f0f45 0x176a0d0c89b0f81 0x25a0d1c7bb004e))))))) (q (q (q (q (q (q (w 0x1ed43c687bd00b6 0x1fbc32f83d2834b 0x16942d185a90fa6 0x97450141ad89ee) (w 0x19c42c887ef0222 0x178427b82bf0cfa 0x27422641af8b96 0xa4404481010ece)) (q (w 0x6c613480a702be 0x6c404a80450ecd 0x3741d081b1814e 0xb0c1f18a10836f) (w 0x6940db879a837b 0x23720d2c6c90e9e 0xa6406586630082 0x4fc0c7810f0122))) (q (q (w 0x110c0d781ad0282 0x104a09fc5cb0b6e 0xdc4065829b01e6 0x241c2d5884d0122) (w 0xd6c03d85d70bb2 0x22fa0a0c5cb0b6e 0x7940f481d501e6 0x110c09f850f0282)) (q (w 0xd6c03d811b00b6 0x4fe1d783a711c6 0xe43be835b037a 0x14343c687a90eca) (w 0x1ed43d087bd09ee 0x4440a488388283 0x13dc15f867d0b22 0x58404e8100835b)))) (q (q (q (w 0x1d9c14882b9089a 0x106c0af824903fe 0x26a20b0c26901ba 0x6b428782f903a6) (w 0xe843da816102da 0x1e341ad87bd09ee 0x238c150808d0f36 0xebc3b287a9074e)) (q (w 0x10a428680390efa 0x5240bc813282c3 0x226c2c886890222 0x1d940b083830c4a) (w 0xd6c03d87bd0f52 0x143401c877d0f1a 0x1a1440281908223 0xc3423e83e3128e))) (q (q (w 0x106c3be835b0222 0x1ef4286878d0072 0x68c0d281410f6a 0xe2088c6c90e9e) (w 0x187451e41418a1a 0x284c519801b01ea 0x7940f4808103aa 0x1ec11880ad0452)) (q (w 0x6e17085ff06b6 0x187424883d50705 0x1ec0c280610d4e 0x283c3cd878d06b6) (w 0x148a07ac6c90efa 0x74c04080d7104e 0x11641508a331352 0x29342ff801b01ea))))) (q (q (q (q (w 0x1ec1ad83af074e 0x1ea43b281410efa 0x14342b784f70742 0x1e343de82310502) (w 0x1ed408881a30d92 0xe43e3877c8103 0xf8c4a38685100a 0x68c286808108fa)) (q (w 0x2063c687bd0f6a 0x3442b9839f0049 0x3d61ea83dd0f36 0x1612088c89d0ef9) (w 0x2ec51c8127007e 0x19940ea81df0492 0x5b40b982a102ea 0x20dc47182e101ae))) (q (q (w 0x106c51f806b0a2a 0x170c3e887ef0cf6 0x1864307884d0b5a 0xd6c44c836f08b2) (w 0x1d940a0877d00f6 0x2043c686c90f52 0x1ef40d184f70f6a 0xd6c44c403f8f42)) (q (w 0x115c013877d00f6 0x204364878d007e 0x1ef40d184f70f6a 0x177c2d88098807f) (w 0x1f140bc821d04ba 0x1f443f7860106c6 0xd841f084f70ce2 0x5e42bd40d78f1a)))) (q (q (q (w 0x49e1f087ef0f8a 0x14520b0c97f0ef9 0x35e3de84f701ae 0x1ec1b781270c1d) (w 0x8b411a81410efa 0x1ea401f836101ae 0x68c040878d0d92 0x504088403f8f7a)) (q (w 0x35e3c68677103e 0x6c41e580bd0ecd 0x17c06540bd814e 0x17402fc091025a) (w 0x5d42db80bd0886 0x280c17c85cb02e6 0x1f443f7865f147e 0x183c30a85ad0b86))) (q (q (w 0xdbc3cd87fd0c32 0x1df403d805b06b6 0x1ac28884570072 0x1b243d4876501ae) (w 0xfc3a784f70a1a 0x1ef43c680810346 0xe40b040bd8f6a 0xd8415786831022)) (q (w 0x1e34364803f017a 0x1ef40d1850d0102 0x35c42f403f8f6a 0x2040d1803f0462) (w 0xe201fc6c90f7a 0xe63c687a100da 0x29c26d809f0001 0x27ea000c6a70176)))))) (q (q (q (q (q (w 0xb04175843908ae 0x20620d835b070a 0x20409281030369 0x16441ad84cd0126) (w 0x185432f860f0fa2 0xf5c03d8a390722 0x18642d6810507f6 0x1d9401788110c6e)) (q (w 0x2063c687a10f52 0xcac1c381a90125 0xc3c00080810dbe 0x20442d687d10c6e) (w 0xd6c01786190c1e 0xe43be808d00f6 0x1b43dd87b50d92 0x63a7878d0f42))) (q (q (w 0x8940ae810701ed 0x36420d85670562 0x43cd8557023a 0x1d3c01f87a104d6) (w 0x27b42cf80248003 0x155c1f789a7026e 0xeac3cd827101ba 0xe840d180270efa)) (q (w 0xfc00084290e9e 0x1a9c06980488073 0x421487b5061e 0x18dc3a7803f04d6) (w 0x1b2403d836f1022 0x9c3be835b0072 0xae412340018f1a 0x92c3b381630016)))) (q (q (q (w 0x165c09b84dd0632 0x942ab826b07de 0x1d3c000879b033a 0x283c04b4001807e) (w 0x9636480010346 0x51201cc0790121 0x6e4495859303a6 0x5408a829a80db)) (q (w 0xdc42d2861d0126 0xd6c03d81a700c2 0x842ea83a7075e 0x1b40618056802b) (w 0x1ec29687b50f52 0x17541f783a10462 0xfc3cd878d0042 0x1df400086c9004a))) (q (q (w 0x743be4001804e 0x9e00e8000804b 0x39c14889270f79 0xbc426867b019e) (w 0x9c3be80210756 0x1b243c680a1014e 0xfe3a782690002 0x1a9c1a981c311d1)) (q (w 0xbc30c85ad119a 0xfc013877d00f6 0x1e34364874f0002 0x1a44ac83c2804f) (w 0x10dc336402f8ad6 0x2e2b5800b0b7a 0x1d9c04981cf0899 0xa34353809d0082))))) (q (q (q (q (w 0x87c00581c302ca 0x15ac075834f02fe 0x1df41ad807b04d2 0x1b243c68001005e) (w 0x1d3c013879b0ffa 0x9e06380388017 0xbe3b3803b0155 0x52417e81790251)) (q (w 0x21042c480610fde 0xe611885a50b46 0x1ef201dc01d0bb5 0x176c1e880f5011e) (w 0xfe1ea878d0f76 0x1ec04882310261 0x1df202bc5d5075e 0xf54068857306d6))) (q (q (w 0xfc1ee879b069e 0x2c364878d0002 0x1b6507802480d3 0x2c000803f0d92) (w 0x41ea8050807f 0xfc3cd80690f7a 0x401d87ba807f 0xec036800a8077)) (q (w 0x1e32034c0010d92 0xec11886c90422 0x1a9a036c00b007e 0xbfc007402f805e) (w 0x16440a4866880f3 0x52c3e3825b0c4a 0x23a403c81890efa 0x1d9401780391472)))) (q (q (q (w 0xd3c11884a10f52 0x1e3400080690f36 0x1a9c01d87bd007e 0x2c364806d0186) (w 0x41f780508017 0x2e00580690f36 0x1b24005807b0049 0x2540af40018002)) (q (w 0x402005c1570242 0xe4409740259066 0x27a442686370cf6 0x14ba017c3ab00ca) (w 0x12f4100403990f6 0x654015403b8026 0x223440c863702e2 0x8411883ab00a6))) (q (q (w 0xebc1d384c08057 0xd6c03080730c3a 0x1154030403f8042 0x14e07980e080a3) (w 0x412030c86909d9 0x17b42f88583102e 0xf8c17c40698e4e 0x1fbc41c823280db)) (q (w 0x17a422c84570c8a 0x13dc0cf8727115a 0x1e6293825b04b2 0x1d0a040c5690279) (w 0x62a046c001046e 0xa43c7408f806e 0x24605180008053 0x24e1e883750215)))))))) (q (q (q (q (q (q (w 0x244049891109e1 0x26e405c409d8002 0x83414e81810c6a 0xdc216855d07ba) (w 0x26940548004813f 0x1aec2ae809f0162 0x2743bf87730e82 0x90c00080290042)) (q (w 0xf3c11c8058813b 0x1c9c0a8865280b3 0x196c197825b04b2 0x2cc26488770bd2) (w 0x31c0cf847707ba 0x24c048409f8886 0x28e30d810a8143 0x12613e80cd0091))) (q (q (w 0x24405080590145 0x17bc23a8a5680b3 0x94c22a872702f6 0x67c40387eb044e) (w 0x6cc01940a18a8a 0x2c42a280a1000a 0x24422180c7013e 0x1dfc01b842d0ee6)) (q (w 0xa40108059013a 0x1643bf858b0002 0x1600080290042 0x843bd80930f6d) (w 0x401480050122 0x144e48066800b 0x15440bb40058002 0xe1a033c20d0067)))) (q (q (q (w 0xff402e81170586 0xd8c1ce8105074a 0x197c40b85130a2a 0x16b42c887d3100a) (w 0x1a0c34286870d12 0x24e27b8a270d16 0x1ad204ec0bf0405 0x65c27840338066)) (q (w 0xbe43f782ae813f 0x1e417a85e90586 0x110c0cf80c301da 0x8c4293825904b6) (w 0x286199878280f3 0x199a051c1990f25 0x1f4c288862f0022 0x211c31b83df07b2))) (q (q (w 0x314198830f01de 0x11dc134804d0d3a 0x1e42008c3ab09ee 0x1e14002801109de) (w 0x1643b8807b006e 0x272008c001041a 0x5ac0a7804d83b6 0x1a74113809d84d2)) (q (w 0x834008835701ca 0x1dc43a1807b0756 0x1400080370f06 0x27434d401180b2) (w 0xa7411386351372 0x1d543bb83dd0126 0x1d0410680610eea 0x6ac0264061806e))))) (q (q (q (q (w 0xa442a886ab02d6 0x33c134820d0526 0x12434a404d806e 0xd5c113804d0ea6) (w 0x16c03d83ab01ca 0x401b809100c2 0x1260088059000a 0x4cc41c82c31421)) (q (w 0x13627b835b075e 0x25414780890049 0x4ec02284dd09ca 0x9a432180a50016) (w 0x962dc805e8017 0x49c25b810f05c2 0xa7432f84a51072 0x8b42d685c30fde))) (q (q (w 0x185422c8457044e 0x22642c386190c1e 0x33c0de813f06de 0x110c1ad84f708ee) (w 0x19c1ea89aa808b 0x3fc0c0869f0082 0x2c10680450f3e 0x1e543b987450772)) (q (w 0x4402487930eba 0x1640028001006e 0xcbc16381548017 0x1f41c58a110d06) (w 0xf740de89f900ea 0xd6c27b8477016e 0x3a435a40118756 0x1b0c07c80110d9a)))) (q (q (q (w 0x1adc35e80590d76 0x10a022c001000a 0x186411681e10b86 0x115c5238065005e) (w 0x1f403a844308b2 0xca017c6b70a6a 0xb1c017403387aa 0x1f4432f83810972)) (q (w 0x1b7c1ff86350c76 0x227c34683310066 0xd6c2a881970302 0x1b0c00886cd0756) (w 0x1adc35e80590d76 0x407c8443000a 0x2c35f80450d6a 0x1d543bb80268017))) (q (q (w 0x460028059141e 0x1bc017c04b001d 0xdc28680a30022 0x400580590142) (w 0x1ddc3aa8069000a 0x2841188a0f018e 0x4600280590016 0x1d74321812b007d)) (q (w 0x6f400d40338f2a 0xe9c1d7835b09ee 0xac423f401b8baa 0x34331865d007f) (w 0x10e1f2830d0622 0x22fc1af861d06c5 0xe9c1d78a4d0536 0x1874028830a808b)))))) (q (q (q (q (q (w 0xb0c0068381068e 0x18c0218045061a 0x46c07d869f019a 0xcc0cf8443026a) (w 0xe9c00d879f04fa 0xd6c2ea83a1075e 0x1d743ca87730772 0xdc05080a30022)) (q (w 0x8c402c850d0002 0x1aea008c0050016 0x2c0ac803380b2 0x10e00280110d7e) (w 0x10c037850d005d 0x22ec035402f800a 0x17433382f900ca 0xe0c1eb83fb1486))) (q (q (w 0x187432e87270f82 0x1adc1ad82310bd6 0xeac039807d0886 0x19340d086668087) (w 0x48c4f480fd008e 0x10c1ad82310fa6 0x110c039807500fa 0xcc1d580f9005e)) (q (w 0x2c00886bf0d7a 0x90c005c0050002 0x1434005879905a2 0x2005c059000a) (w 0x532008c00b0102 0x10541ea832b06a2 0xbe2b480371312 0x1c01789590631)))) (q (q (q (w 0x3742b480110886 0x401b87750e82 0x1e0058059000a 0x172008c08d0015) (w 0x197c087818f004a 0xbe417085ad0b86 0x18643078615024e 0xdbc116823508ae)) (q (w 0x6f409f85871132 0x110c03d835b09ee 0x944d68752804b 0x23c11b873d0e92) (w 0x24400383f7000a 0x27c008800b0002 0x26b43c040078002 0xcac01880ec8023))) (q (q (w 0x961da840d0d3a 0x34345803f0d05 0x941ea83e9144e 0x34423b84430116) (w 0x7c31740258462 0x1ec27580250812 0x1e143b8844308ee 0x140058091033e)) (q (w 0x401b8059000e 0xac44ad82d4804b 0xd441da83e9001a 0x4d404586a1005f) (w 0x175403d80d10742 0x8c402c80370eea 0x1c048800b0002 0x11541854031800a))))) (q (q (w 0xf541f48399001a 0xd44068808b076a 0xd4400f800e8067 0x1ddc3aa80790d36) (w 0x7e0cf84770886 0x1a8a01fc0330d2d 0x4d401f801b0066 0x7c2ea807b0742)) (w 0x16401280310886 0x14048819f0462 0xdc00b000e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031669),(1,4362502177),(2,16107143221),(3,131948979159093),(4,9482747966750479745108),(5,16107962421),(6,14631420108),(7,132),(8,1121520016501489748),(9,17181958363),(10,32644908231198515329933337),(11,102767402377213166832230452),(12,1153045214430617745),(13,1080933737141018649),(14,1974485),(16,8322211925),(17,16979255381),(19,20771337624602265345131657250776227860),(20,16711123030),(21,2271870064389575328509739653210144),(22,76473745654662470675374121),(23,1035951624118976657),(26,1139547611097235644),(27,2040039),(28,38387896273766103323918406),(29,1148550410829177022),(30,31133308234798268361678855),(38,1416267480067650669642932407658787813928058924),(39,9408924971561140150462),(41,2213848002167532888069),(42,77380624486819679493005457),(43,20771337592412197214211532889103007769),(44,16107872309),(54,21104030014093391553518117065037660206),(63,2535563671855190409825249164050436),(65,10000310324),(66,572010484829167648),(67,14295408692),(69,123709823770784),(72,434216),(75,2031700),(77,1000352270494106844472881258528),(80,67707667880903723417247769),(81,623991301299555663949041410073),(86,420610109544294033325885302574594197520437),(87,12415565864),(90,81373592330292),(100,774709854475821097),(106,7084346957107567919145),(109,876608),(111,1139547611097170084),(113,16712081601),(114,4612122914324513988633),(124,16710942744),(132,11074052148),(134,16711622708),(137,846774597487591476),(140,34154552751081376205447176),(143,1121528810715463766),(154,2398346968101550194705),(156,1121528812594266196),(161,18611342099260499994968268333807779889),(163,117112082825268),(179,9445881516151394664593),(180,1080981022517526580),(183,15167692852),(190,77380661420846272885686447),(193,1466420),(195,1153061708514443436),(198,125732122554547016065908743),(201,1121528811252088896),(205,16107348020),(222,38387896287281850008354895),(236,628931573008496149567558295577),(248,16980090932),(258,12953526324),(268,2040001),(272,314474552489441271389002047513),(277,1892404),(286,828760197904244788),(289,16107044928),(304,140204444491996),(314,11806353092076122742801),(317,63473212966837899587181743815665393708),(321,4612122919274396745760),(333,3911115110478942609412),(335,3468379728164182761491),(343,14093884491596093415511),(349,1148554810352066750),(357,15385147560759206092853),(359,15436726471),(376,101167016222772),(377,8744716073670656098356),(385,1135039062661013700),(430,15385147559110341468186),(441,262474421489161483201370275844),(446,9445818456959444811921),(501,9187564039927376380049),(543,279807698323495988993156718633),(544,9445877012551230136485),(547,15100526616),(549,1711473419906539573),(557,1639371844329504812),(600,11363487112520941248532),(660,11806208974137992618001),(700,38388006895682650913603616),(704,1823994134176776196),(707,4612100396326377136148),(710,16175087821),(717,1751958533056086060),(727,15033171973),(730,3318043),(734,140753663271088),(738,14352044320389790793794),(746,4612100396326712680473),(761,3547457),(766,25692699239116721896062996),(769,14130701413602044952646),(777,3579091736498750930976),(791,1081430),(809,111225861386506744732450857),(815,3481969),(820,51177427936563469212387987541813526534),(879,29319919527918515348176916),(947,2031748),(993,1139548160517644476),(1001,3416445),(1012,138003474981012),(1015,3383679),(1032,3416405),(1036,29319919527907518755242016),(1046,1153054010859290784),(1052,2576128491667288936085707345477676),(1053,139102516822164),(1070,1860056471401324606),(1071,1711437685778513980),(1087,1711498158918287452),(1100,37783433354950489835978772),(1101,3514711),(1109,1445724208050831420),(1111,14020088513050473668653),(1112,10805075984),(1162,228700566265876),(1168,14905446628855839596585),(1171,1711471770773463132),(1176,136355616866513),(1184,13960265861),(1191,17114800369),(1239,16712081633),(1261,936857587298738309),(1287,4612122914324849532953),(1289,314474553079777614144354091056),(1291,14093884496543895789647),(1299,14093884498193834369118),(1305,14905541226988472623148),(1366,16174915748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x984045802f0d55 0xe8409a803701a2 0x6c00885d500f6 0x14048823100b2) (w 0x460058001000e 0x9ec07983730c05 0x7a426b81d51072 0x13dc05681e50962)) (q (w 0x96412d84770886 0x6e118819f1426 0x191c00d883906b9 0x10fc215809908ae) (w 0x19a451982c70b6a 0x79425884d703aa 0x96412d84770886 0x8c4056819f1426))) (q (q (w 0x22bc3e9818c8037 0x6f4026807f01e2 0x110c1ad84f70d6e 0x67c509825904b6) (w 0x7e03e80750462 0x289c157806d0ca5 0x19c433c87ef0cbe 0x112c00f801a804b)) (q (w 0x96c12c802510be 0xa0435d80f91426 0x111c35b819f0462 0x1c04880110d7a) (w 0x2c02c80050002 0x1a94045802e800f 0xe840688091026a 0x8c403d80370b0e)))) (q (q (q (w 0x1c02c877b0486 0x1b1c00080050016 0x38c3a14005800e 0x12003c001000a) (w 0x463b8800b803a 0x641f480550019 0x26bc050401986fa 0xa40088369000e)) (q (w 0x1e02003c0050002 0x285c0a14011803a 0x226c2f986890516 0xdcc30983870c4a) (w 0x13dc013807700e2 0x8c42bc83ad0506 0x31c1ee822104b2 0x8d42cd860a8037))) (q (q (w 0x39417b8335045a 0x1b7c06284830902 0xeac0ec84f71132 0x841ad807b010a) (w 0xdc06d87470e82 0x1c1ee800b0a5a 0x400284a10432 0x20641d0802c803f)) (q (w 0x1dfc519892102a6 0x1dd43bb87550036 0xac0058001006e 0xf7400284a1018e) (w 0x7c12c80070122 0x9442e85e8804b 0x1ddc02985810136 0x1dd401e829f0eaa))))) (q (q (q (q (w 0xdc00284a10056 0x7c063800b0002 0x96003809107ba 0x37c15c84410191) (w 0x14b40128227006a 0x1d5400d877f0012 0x2c01b87750eee 0x1425080c70056)) (q (w 0x1c00f809107ba 0x8640c940098002 0x6e0048001000a 0x28c35085650031) (w 0x14b40028001006e 0xe8409a80230016 0x1ec00d82310b0e 0x4e400240198042))) (q (q (w 0x7e004800b0002 0x7a011c0d107d5 0x6604880070032 0xf8c24082c30071) (w 0x54078845a804b 0x193c1ad829b0bfa 0x161c1d383af0b8a 0x16bc010807b0462)) (q (w 0xd6c27b80250942 0x159441640158042 0x402b80c1002a 0xe9c1d08009000a) (w 0x24403d82310b0e 0x13dc00d8019004a 0x1c00f835b0042 0x1e5401186a2802b)))) (q (q (q (w 0x1a5c45883ea8033 0xe8400c80150eba 0x1400081350b0e 0x8c403d80090122) (w 0x6c003801f0042 0x8644a787528013 0x560048001000a 0x6ec16789db0191)) (q (w 0x342de8aad0562 0xdc13e82bb0026 0xd4c000854d0122 0x240084019800a) (w 0x5f406a4011800a 0x1634230815b09ba 0x24400c85bd155a 0x341a280150502))) (q (q (w 0x1534009827d0576 0x4400cc0050002 0x144d7879e8023 0x8450780090002) (w 0x640088015000e 0x2600586bb000f 0xf74165861d0705 0x2401086cd06b6)) (q (w 0x410c86b50d7a 0x26bc000400b800e 0x6ec2de4011800a 0xf542468187001a) (w 0xe0c1a981670026 0x18742a682750d1a 0x1afc165800b0bd6 0x8c41ad80910022)))))) (q (q (q (q (w 0x400282190d6a 0x1c35e80090042 0x40f887c28003 0x14179837e800b) (w 0xf4404381f11076 0xf4404387e90002 0x138c0a340058002 0x415a81690606)) (q (w 0x5a002c005003a 0x440887d310fe 0x2600080b4800f 0x2e000819b001e) (w 0x44a006c0010409 0x40c140118002 0x5600081088027 0xbc200bc0010479))) (q (q (w 0x40b740198002 0x76000822a8037 0x20a00fc0010219 0x400140238002) (w 0x600080ae8007 0x13dc3e98927000d 0x4c00c800e800f 0x7c27840018002)) (q (w 0x540118010801f 0x7c08f878a8023 0x1c0378914804b 0xeac3178015002e) (w 0x9427685650f06 0x1e2c3c6801f0052 0x4c00286bd0ee2 0x4c00840058006)))) (q (q (w 0x11544558528800f 0x1c21386a7044e 0x5415c80230012 0x1b2427b87670002) (w 0x1600280970042 0x2613e803b1261 0x1d9c00d804f1281 0x9f43da801d0012)) (q (w 0x1600780050f7a 0x1d9c08c8227000d 0xc00586a70082 0x400286c90942) (w 0x1d9a000c74f001e 0x4c000800d0032 0x1e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h64 h75 h78 h79 h91 h100 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 (R u75 Z1384 75) 91),(R (R Z2458 u44 44) u64 64),Z3663⟩,⟨(R Z484 u14 14),Z1606,Z2823,Z3881⟩,⟨(R u114 Z925 114),(R u101 Z1934 101),(R u121 Z3132 121),Z4014⟩,⟨(R u85 Z1168 85),(R (R Z2191 u44 44) u59 59),Z3325,Z4123⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1484 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3721⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1678 1) 37),Z2859,Z3911⟩,⟨Z1001,(R u101 Z1995 101),Z3204,Z4033⟩,⟨Z1201,Z2329,Z3417,(R Z4151 u60 60)⟩⟩,⟨⟨Z158,(R u78 Z1536 78),(R Z2646 u123 123),Z3764⟩,⟨Z777,Z1765,Z2900,(R Z3933 u76 76)⟩,⟨(R u21 Z1050 21),Z2047,(R Z3262 u123 123),Z4068⟩,⟨Z1227,(R u78 Z2365 78),Z3512,Z1227⟩⟩,⟨⟨Z400,(R u91 Z1580 91),(R u114 Z2791 114),Z3830⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3995⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),Z3305,Z4090⟩,⟨Z1305,Z2394,Z3610,Z1305⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1424 91),Z2475,Z3670⟩,⟨Z505,(R (R Z1631 u28 28) u64 64),Z2838,Z3885⟩,⟨(R u114 Z929 114),(R u101 Z1941 101),(R u121 Z3144 121),Z4019⟩,⟨Z1182,Z2276,Z3331,(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1501,Z2594,Z3735⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1704 65) 101),Z2869,Z3916⟩,⟨(R Z1011 u28 28),(R u101 Z2000 101),(R Z3209 u122 122),Z4039⟩,⟨Z1215,Z2340,Z3436,(R Z4156 u60 60)⟩⟩,⟨⟨(R u100 Z180 100),Z1541,(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨Z797,(R Z1787 u36 36),Z2909,(R (R Z3937 u60 60) u76 76)⟩,⟨(R u85 Z1061 85),Z2051,Z3293,Z4073⟩,⟨Z1231,Z2369,Z3521,Z1231⟩⟩,⟨⟨Z404,(R u91 (R u79 Z1585 79) 91),Z2795,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3999⟩,⟨(R u85 Z1111 85),Z2117,Z3309,Z4099⟩,⟨(R (R Z1314 u28 28) u58 58),(R u79 Z2412 79),Z3614,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1431,Z2485,Z3708⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1653,Z2842,Z3900⟩,⟨Z946,(R u37 Z1960 37),(R (R Z3179 u58 58) u64 64),(R Z4024 u107 107)⟩,⟨Z1190,(R u37 Z2287 37),Z3339,(R Z4132 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1513,(R Z2619 u59 59),Z3752⟩,⟨(R u79 (R u75 Z751 75) 79),(R u114 (R u100 Z1750 100) 114),(R Z2880 u64 64),(R Z3922 u76 76)⟩,⟨Z1029,Z2031,(R (R Z3233 u59 59) u64 64),Z4044⟩,⟨Z1219,(R Z2351 u14 14),Z3443,Z4160⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1545 78),(R u101 (R u85 Z2745 85) 101),Z3816⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1845 100),(R u57 Z2924 57),Z3982⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2055 100),Z3297,Z4077⟩,⟨Z1235,(R u78 Z2374 78),Z3563,Z1235⟩⟩,⟨⟨Z462,(R u79 Z1589 79),Z2799,Z3873⟩,⟨Z894,Z1905,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4005⟩,⟨(R u21 Z1131 21),(R (R Z2141 u44 44) u58 58),Z3314,(R Z4114 u107 107)⟩,⟨(R Z1337 u122 122),(R u79 Z2424 79),Z3618,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),(R Z2511 u50 50),Z3715⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1658,Z2852,Z3905⟩,⟨(R u91 Z980 91),(R u37 Z1972 37),Z3186,Z4029⟩,⟨Z1196,(R u101 Z2313 101),Z3359,Z4137⟩⟩,⟨⟨Z141,(R u78 Z1529 78),(R (R Z2641 u116 116) u123 123),Z3760⟩,⟨(R u79 (R u75 Z763 75) 79),(R u114 (R u100 Z1754 100) 114),(R Z2885 u64 64),(R Z3927 u76 76)⟩,⟨(R Z1039 u116 116),(R u100 Z2043 100),Z3239,Z4048⟩,⟨Z1223,Z2358,Z3475,Z4164⟩⟩,⟨⟨(R u79 Z334 79),Z1557,Z2768,Z3823⟩,⟨(R u78 Z817 78),(R (R u100 Z1867 100) u116 116),(R u57 Z2928 57),Z3988⟩,⟨(R u21 Z1085 21),Z2064,Z3301,(R Z4083 u107 107)⟩,⟨(R u121 Z1268 121),Z2385,Z3569,(R u121 Z1268 121)⟩⟩,⟨⟨Z474,(R u91 (R u79 Z1596 79) 91),Z2812,Z3877⟩,⟨Z920,(R u37 Z1910 37),(R u57 Z3111 57),Z4010⟩,⟨(R u21 Z1144 21),(R (R Z2166 u108 108) u122 122),Z3318,Z4119⟩,⟨(R u91 Z1369 91),Z2437,Z3644,(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R u91 Z1389 91) u123 123),(R (R Z2460 u44 44) u64 64),Z3665⟩,⟨(R u78 Z502 78),Z1609,Z2824,Z3882⟩,⟨Z926,(R u101 Z1937 101),(R u121 Z3137 121),Z4015⟩,⟨(R u85 Z1170 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3326,(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1488 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3722⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1692 65) 101),Z2862,Z3912⟩,⟨Z1002,(R u101 Z1996 101),(R Z3205 u122 122),Z4035⟩,⟨Z1202,Z2330,Z3432,Z4152⟩⟩,⟨⟨(R Z163 u36 36),(R u78 Z1538 78),Z2654,Z3769⟩,⟨Z794,Z1782,(R Z2906 u116 116),(R Z3934 u76 76)⟩,⟨(R u21 Z1052 21),(R u100 Z2048 100),(R Z3263 u123 123),(R Z4069 u107 107)⟩,⟨Z1228,Z2366,Z3515,Z1228⟩⟩,⟨⟨Z401,(R u79 Z1582 79),(R u114 Z2792 114),Z3832⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u121 Z2942 121),Z3996⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),Z3306,Z4096⟩,⟨(R (R Z1310 u28 28) u58 58),Z2399,Z3611,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1425 91),(R Z2482 u108 108),Z3689⟩,⟨(R (R Z509 u73 73) u76 76),(R (R Z1632 u28 28) u64 64),Z2839,Z3886⟩,⟨Z930,Z1957,Z3155,Z4020⟩,⟨Z1187,(R u37 Z2278 37),Z3333,(R Z4129 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),Z1504,(R Z2615 u59 59),Z3742⟩,⟨(R u78 Z721 78),Z1712,Z2871,Z3917⟩,⟨(R Z1013 u28 28),Z2011,(R Z3210 u122 122),(R Z4040 u107 107)⟩,⟨Z1216,Z2341,Z3437,(R Z4157 u60 60)⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1542 78),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1788 u36 36),(R Z2910 u116 116),(R Z3938 u76 76)⟩,⟨(R u85 Z1064 85),Z2052,Z3294,Z4074⟩,⟨Z1232,(R u78 Z2370 78),Z3522,Z1232⟩⟩,⟨⟨Z405,(R u91 Z1586 91),(R u114 Z2796 114),Z3861⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4000⟩,⟨(R u85 Z1112 85),Z2135,Z3310,Z4100⟩,⟨Z1316,Z2416,Z3615,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1435,(R Z2486 u108 108),Z3710⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1655,Z2849,Z3901⟩,⟨(R Z957 u27 27),(R u37 Z1961 37),(R (R Z3180 u58 58) u64 64),Z4025⟩,⟨Z1191,Z2299,Z3341,Z4134⟩⟩,⟨⟨(R u1 Z92 1),Z1515,(R Z2620 u59 59),Z3756⟩,⟨(R u79 (R u75 Z757 75) 79),(R u100 Z1751 100),(R Z2881 u64 64),(R Z3923 u76 76)⟩,⟨Z1036,(R Z2033 u36 36),(R (R Z3234 u59 59) u64 64),Z4045⟩,⟨Z1220,(R Z2353 u14 14),Z3445,Z4161⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1546 78),(R u101 (R u85 Z2746 85) 101),Z3817⟩,⟨(R u79 Z811 79),(R u100 Z1848 100),(R u57 Z2925 57),Z3983⟩,⟨Z1076,(R u100 Z2056 100),Z3298,Z4078⟩,⟨(R u57 Z1242 57),(R u78 Z2375 78),Z3564,(R u57 Z1242 57)⟩⟩,⟨⟨Z463,(R u91 (R u79 Z1591 79) 91),Z2803,Z3874⟩,⟨Z897,(R u37 Z1906 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4007⟩,⟨(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),Z3315,Z4115⟩,⟨(R Z1338 u122 122),(R u79 Z2428 79),Z3619,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1455 21),(R u121 (R u114 Z2516 114) 121),Z3716⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 (R u1 Z1666 1) 37),Z2855,Z3907⟩,⟨(R Z985 u67 67),(R u101 Z1985 101),Z3187,Z4030⟩,⟨Z1197,(R u101 Z2317 101),Z3403,(R Z4138 u60 60)⟩⟩,⟨⟨Z146,Z1530,(R (R Z2642 u116 116) u123 123),Z3761⟩,⟨(R u79 Z764 79),(R u114 Z1755 114),Z2887,(R Z3929 u76 76)⟩,⟨(R Z1040 u116 116),(R u100 Z2044 100),Z3245,Z4049⟩,⟨Z1224,(R u78 Z2359 78),Z3495,(R Z4165 u60 60)⟩⟩,⟨⟨(R u79 Z335 79),Z1562,(R Z2776 u50 50),Z3826⟩,⟨(R u78 Z818 78),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3989⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),Z3302,(R Z4084 u107 107)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2387,Z3570,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z475,(R u91 Z1597 91),Z2813,Z3878⟩,⟨(R u114 Z922 114),(R u37 Z1911 37),(R u57 Z3112 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1156 85),(R (R Z2167 u108 108) u122 122),Z3321,Z4120⟩,⟨(R u91 Z1372 91),Z2444,Z3645,(R u91 Z1372 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1421 91),(R (R Z2461 u44 44) u64 64),Z3666⟩,⟨(R u78 Z503 78),(R (R Z1628 u28 28) u64 64),Z2829,Z3883⟩,⟨(R u114 Z927 114),(R u101 Z1939 101),(R u121 Z3138 121),Z4016⟩,⟨(R u85 Z1171 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3327,(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),Z1496,(R (R u114 Z2592 114) u122 122),Z3724⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1698 65) 101),Z2863,Z3914⟩,⟨Z1005,(R u101 Z1997 101),(R Z3206 u122 122),Z4036⟩,⟨Z1213,Z2332,Z3433,Z4154⟩⟩,⟨⟨(R Z164 u36 36),Z1539,(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨Z795,Z1784,(R Z2907 u116 116),(R Z3935 u76 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2049 100),Z3291,Z4070⟩,⟨Z1229,Z2367,Z3517,Z1229⟩⟩,⟨⟨Z402,Z1583,Z2793,Z3833⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u121 Z2943 121),(R Z3997 u107 107)⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3307,(R Z4097 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2406 u15 15),Z3612,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1427 91),(R Z2483 u108 108),Z3690⟩,⟨Z576,Z1643,Z2840,(R Z3895 u76 76)⟩,⟨Z936,Z1958,Z3158,Z4021⟩,⟨Z1188,(R u37 Z2281 37),Z3335,(R (R Z4130 u60 60) u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1507,(R Z2616 u59 59),Z3746⟩,⟨(R u78 Z722 78),(R (R Z1735 u36 36) u50 50),Z2872,(R Z3920 u76 76)⟩,⟨(R Z1014 u28 28),Z2019,Z3211,Z4041⟩,⟨Z1217,Z2343,Z3439,Z4158⟩⟩,⟨⟨(R u100 Z186 100),(R u78 Z1543 78),(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1797 100),(R Z2911 u116 116),(R Z3939 u76 76)⟩,⟨(R u85 Z1065 85),Z2053,Z3295,Z4075⟩,⟨Z1233,(R u78 Z2371 78),Z3524,Z1233⟩⟩,⟨⟨(R Z429 u11 11),(R u79 Z1587 79),(R u114 Z2797 114),Z3866⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4003⟩,⟨Z1129,(R (R Z2138 u44 44) u58 58),Z3311,Z4101⟩,⟨Z1325,(R u79 Z2417 79),Z3616,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1438,(R Z2487 u108 108),Z3712⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1656,Z2850,Z3903⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R (R Z3181 u58 58) u64 64),Z4027⟩,⟨Z1193,(R u101 Z2304 101),Z3342,Z4135⟩⟩,⟨⟨(R u1 Z104 1),Z1518,Z2636,Z3758⟩,⟨(R u79 (R u75 Z761 75) 79),(R u114 (R u100 Z1752 100) 114),(R Z2883 u64 64),(R Z3925 u76 76)⟩,⟨(R Z1037 u116 116),(R Z2034 u36 36),(R (R Z3236 u59 59) u64 64),Z4046⟩,⟨Z1221,(R Z2354 u14 14),Z3447,(R Z4162 u60 60)⟩⟩,⟨⟨(R u78 Z288 78),Z1548,Z2753,Z3818⟩,⟨(R u79 Z812 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2926 57),Z3984⟩,⟨(R u21 Z1077 21),Z2057,Z3299,Z4081⟩,⟨(R u57 Z1245 57),Z2382,Z3566,(R u57 Z1245 57)⟩⟩,⟨⟨Z469,(R u91 Z1592 91),Z2806,Z3875⟩,⟨Z900,(R u37 Z1907 37),Z3105,Z4008⟩,⟨(R u21 Z1140 21),Z2152,Z3316,Z4117⟩,⟨(R Z1339 u122 122),(R Z2429 u107 107),Z3620,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1461 21),(R u114 Z2586 114),Z3718⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R u1 Z1672 1) 37),Z2856,(R Z3908 u107 107)⟩,⟨Z989,(R u101 Z1986 101),Z3198,(R Z4031 u60 60)⟩,⟨Z1199,(R u101 Z2320 101),Z3410,Z4139⟩⟩,⟨⟨Z149,(R u78 Z1532 78),(R (R Z2644 u116 116) u123 123),Z3762⟩,⟨(R u79 Z765 79),(R u114 Z1757 114),Z2893,(R (R Z3930 u76 76) u107 107)⟩,⟨(R Z1041 u116 116),Z2045,(R Z3259 u123 123),Z4065⟩,⟨Z1225,Z2361,Z3501,(R Z4166 u60 60)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1574 u15 15) u27 27),(R Z2778 u50 50),Z3827⟩,⟨(R u78 Z819 78),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2939 121),Z3991⟩,⟨(R u85 Z1104 85),(R u57 Z2070 57),Z3303,Z4085⟩,⟨Z1288,Z2388,Z3598,Z1288⟩⟩,⟨⟨Z479,(R u91 (R u79 Z1598 79) 91),Z2814,Z3879⟩,⟨Z923,(R u37 Z1913 37),(R u57 Z3117 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1157 85),(R Z2168 u122 122),Z3322,(R Z4121 u60 60)⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2450,Z3651,(R u91 (R u75 Z1373 75) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u91 Z1422 91),Z2464,Z3668⟩,⟨(R u78 Z504 78),(R (R Z1629 u28 28) u64 64),Z2837,Z3884⟩,⟨(R u114 Z928 114),(R u101 Z1940 101),(R u121 Z3143 121),Z4017⟩,⟨Z1180,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3328,(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),Z1500,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3733⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1703 65) 101),Z2865,(R Z3915 u60 60)⟩,⟨(R Z1010 u28 28),(R u101 Z1998 101),(R Z3207 u122 122),Z4037⟩,⟨Z1214,Z2335,Z3434,Z4155⟩⟩,⟨⟨Z179,(R u78 Z1540 78),(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨Z796,Z1785,(R Z2908 u116 116),(R Z3936 u76 76)⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),Z3292,Z4072⟩,⟨Z1230,(R u78 Z2368 78),Z3519,Z1230⟩⟩,⟨⟨Z403,(R u91 Z1584 91),Z2794,Z3835⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u121 Z2944 121),(R Z3998 u107 107)⟩,⟨(R u85 Z1109 85),(R (R Z2112 u73 73) u107 107),Z3308,(R Z4098 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2411,Z3613,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1429 91),(R Z2484 u108 108),Z3707⟩,⟨(R (R Z587 u11 11) u44 44),Z1647,Z2841,Z3899⟩,⟨Z943,(R u37 Z1959 37),Z3178,Z4023⟩,⟨Z1189,(R u37 Z2285 37),Z3337,(R Z4131 u107 107)⟩⟩,⟨⟨Z87,Z1511,(R Z2618 u59 59),Z3747⟩,⟨(R u78 Z723 78),(R u100 Z1749 100),Z2878,(R Z3921 u76 76)⟩,⟨(R Z1015 u28 28),Z2025,(R (R Z3232 u59 59) u64 64),Z4043⟩,⟨Z1218,Z2346,Z3441,Z4159⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1544,(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1817 u67 67) u107 107),(R u57 Z2923 57),Z3981⟩,⟨(R u85 Z1066 85),(R u100 Z2054 100),Z3296,(R Z4076 u60 60)⟩,⟨Z1234,(R u78 Z2373 78),Z3525,Z1234⟩⟩,⟨⟨Z459,Z1588,(R u114 Z2798 114),Z3868⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4004⟩,⟨(R u21 Z1130 21),(R (R Z2140 u44 44) u58 58),Z3312,Z4102⟩,⟨(R Z1336 u122 122),(R u79 Z2418 79),Z3617,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1446 u76 76),Z2488,Z3713⟩,⟨(R (R Z591 u28 28) u44 44),Z1657,Z2851,Z3904⟩,⟨(R u91 Z971 91),(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64),Z4028⟩,⟨Z1194,(R u101 Z2307 101),Z3351,Z4136⟩⟩,⟨⟨(R Z113 u11 11),(R Z1521 u14 14),Z2639,Z3759⟩,⟨(R u79 (R u75 Z762 75) 79),(R u100 Z1753 100),(R Z2884 u64 64),(R Z3926 u76 76)⟩,⟨(R Z1038 u116 116),(R u100 Z2042 100),(R Z3237 u59 59),(R Z4047 u60 60)⟩,⟨Z1222,Z2356,Z3472,Z4163⟩⟩,⟨⟨(R u78 Z291 78),Z1553,Z2767,Z3820⟩,⟨(R u79 Z813 79),(R (R u100 Z1866 100) u108 108),(R u57 Z2927 57),Z3987⟩,⟨(R u21 Z1080 21),Z2061,Z3300,Z4082⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2383,Z3568,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z473,(R u79 Z1595 79),Z2811,Z3876⟩,⟨(R Z906 u50 50),(R u37 Z1908 37),(R u57 Z3106 57),Z4009⟩,⟨(R u21 Z1143 21),(R (R Z2164 u108 108) u122 122),Z3317,Z4118⟩,⟨(R Z1340 u122 122),Z2435,Z3632,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1481 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3719⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 (R u1 Z1677 1) 37),Z2858,Z3909⟩,⟨Z990,(R u101 Z1987 101),Z3199,Z4032⟩,⟨Z1200,Z2325,Z3412,Z4140⟩⟩,⟨⟨Z155,Z1533,(R (R Z2645 u116 116) u123 123),Z3763⟩,⟨(R u79 Z774 79),(R u114 Z1758 114),Z2899,(R Z3931 u76 76)⟩,⟨(R u21 Z1044 21),Z2046,(R Z3260 u123 123),Z4066⟩,⟨Z1226,(R u78 Z2362 78),Z3509,Z4167⟩⟩,⟨⟨Z371,(R (R Z1579 u15 15) u27 27),(R u114 Z2790 114),Z3829⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2940 121),Z3992⟩,⟨(R u85 Z1105 85),(R u57 Z2074 57),Z3304,Z4086⟩,⟨Z1293,Z2390,Z3608,Z1293⟩⟩,⟨⟨(R Z481 u14 14),(R u79 Z1599 79),Z2815,Z3880⟩,⟨(R u114 Z924 114),(R u101 Z1933 101),(R u57 Z3118 57),Z4013⟩,⟨(R u85 Z1159 85),(R (R Z2169 u108 108) u122 122),Z3323,Z4122⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z2456 u44 44) u64 64),Z3661,(R u91 (R u75 Z1375 75) 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
