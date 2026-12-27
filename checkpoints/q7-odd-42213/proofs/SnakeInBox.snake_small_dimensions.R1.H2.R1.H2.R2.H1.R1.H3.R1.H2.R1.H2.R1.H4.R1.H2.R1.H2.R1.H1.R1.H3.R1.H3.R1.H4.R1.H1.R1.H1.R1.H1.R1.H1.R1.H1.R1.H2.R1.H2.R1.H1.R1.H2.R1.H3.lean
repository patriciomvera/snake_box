import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2689646 : Store4 := (node (node (node (node (node (lf 155653) (lf 101716705222823) (lf 53331750363153) (lf 8389492796)) (node (lf 84122371432581) (lf 132503030800529) (lf 1826911) (lf 3211601)) (node (lf 47830836387863) (lf 103915996946589) (lf 8781695141208057757862) (lf 1597470)) (node (lf 53328528744465) (lf 43985364615176) (lf 132507192058063) (lf 16913031292))) (node (node (lf 2483134469) (lf 1532079) (lf 132506252353681) (lf 3162371)) (node (lf 1187857) (lf 32988906012692) (lf 123710025195735) (lf 3187075)) (node (lf 1253401) (lf 680003) (lf 132506789388457) (lf 14362001443)) (node (lf 1351717) (lf 1695939) (lf 141303419363537) (lf 136353804124246))) (node (node (lf 4764803079) (lf 11611185293) (lf 1761367) (lf 3293463)) (node (lf 15944596496403) (lf 3355754518) (lf 6913040483) (lf 10939990040)) (node (lf 828746454143238280) (lf 125907571875973) (lf 1925347) (lf 123156577386536)) (node (lf 125905692565637) (lf 1941709) (lf 679987) (lf 138553901154406))) (node (node (lf 40133852209159) (lf 7583703087) (lf 1827035) (lf 3350935)) (node (lf 99516339658901) (lf 4094124085) (lf 1062975421309026468) (lf 98966515908636)) (node (lf 18144022470673) (lf 113812943986823) (lf 132507057823917) (lf 13422362691)) (node (lf 127005338427527) (lf 14966972615) (lf 1153058410315186360) (lf 127005338427527)))) (node (node (node (lf 1335429) (lf 101716168319113) (lf 101553901350691461298487312) (lf 16980484285)) (node (lf 110512261111941) (lf 1466419) (lf 53332690001999) (lf 3293535)) (node (lf 2080563219) (lf 1135011022429847708) (lf 132506789404901) (lf 15301640222)) (node (lf 123705863938201) (lf 1044949476249747652) (lf 1080995317913796814) (lf 126457259802696))) (node (node (lf 10000343173) (lf 1053944579064430754) (lf 6107619411) (lf 3252619)) (node (lf 7674566190327676371080) (lf 101716973740197) (lf 123160269340878) (lf 9663922192)) (node (lf 144128933447761928) (lf 1728707) (lf 136905372803273) (lf 15302156388)) (node (lf 55528894308389) (lf 1925339) (lf 132506789224625) (lf 15033262176))) (node (node (lf 10134560903) (lf 1433647) (lf 51682885648406) (lf 3309863)) (node (lf 29139004497941) (lf 136901614280857) (lf 1876069) (lf 109961363914776)) (node (lf 120407060603027) (lf 1630279) (lf 62129722662989) (lf 131952670539816)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 2023603) (lf 16913358972))) (node (node (lf 22541666230281) (lf 7583703085) (lf 16846151899) (lf 3293509)) (node (lf 12147957909) (lf 4094074925) (lf 56631493189671) (lf 117658213859356)) (node (lf 2214846489) (lf 127008023109831) (lf 130307497500845) (lf 15033172035)) (node (lf 1384489) (lf 14966972559) (lf 1024123) (lf 1384489)))) (node (node (node (lf 1597575) (lf 8560081976655523119240) (lf 114912858284177) (lf 999518)) (node (lf 110512261243017) (lf 483379) (lf 53332689936415) (lf 3342691)) (node (lf 5838659591) (lf 4094042145) (lf 136905372803303) (lf 16107044894)) (node (lf 303139) (lf 1044949476249747592) (lf 62129856946257) (lf 136352864600136))) (node (node (lf 11074117765) (lf 4094009381) (lf 1794259) (lf 3326211)) (node (lf 7674638256168252833928) (lf 846777897163571364) (lf 53332622835744) (lf 109960827043856)) (node (lf 17593863929864) (lf 55530236715013) (lf 9150634525732254580904) (lf 16107044899)) (node (lf 55528894275589) (lf 7315529805) (lf 9445818464107209818288) (lf 126459138850916))) (node (node (lf 11208351879) (lf 11879702695) (lf 1108007568553951430) (lf 3244331)) (node (lf 10182836931262867980292) (lf 136351858360472) (lf 486444291670442020) (lf 126454038577176)) (node (lf 33537319477269) (lf 47833655336967) (lf 62129722466349) (lf 117659824472116)) (node (lf 2751782919) (lf 7449731143) (lf 1126035161941164210) (lf 2751782919))) (node (node (lf 79790579942186610048679940) (lf 7583703057) (lf 1843405) (lf 3293511)) (node (lf 12147925125) (lf 8389107757) (lf 56631426072614) (lf 10469859356)) (node (lf 6509830175) (lf 7896134315035445444742) (lf 7584211047) (lf 15436636262)) (node (lf 26940786647049) (lf 53331750412361) (lf 1007675) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 1433773) (lf 132505178579145) (lf 141304224686305)) (node (lf 7379454317793297612932) (lf 837768498751226002) (lf 6376054863) (lf 3285391)) (node (lf 83573018345606) (lf 4026925088) (lf 136904835915945) (lf 548899)) (node (lf 1351843) (lf 1695949) (lf 62129789829168) (lf 126458199326806))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 1728709) (lf 3293449)) (node (lf 12013707411) (lf 846777897163456660) (lf 17248821457) (lf 131951059927056)) (node (lf 101715631349909) (lf 125907840344261) (lf 876643) (lf 98967321215016)) (node (lf 99517145063557) (lf 1712333) (lf 1007699) (lf 138553766936676))) (node (node (lf 13356032135) (lf 1450033) (lf 1108007568553853078) (lf 3178801)) (node (lf 99516339626131) (lf 12685107355) (lf 130307497435301) (lf 138548666662936)) (node (lf 6936696433977169445004) (lf 98531217785703672605851654) (lf 110016382146554406048989228) (lf 12080472116)) (node (lf 6912532487) (lf 4058707078566841466894) (lf 2039929) (lf 6912532487))) (node (node (lf 110510650499207) (lf 132503030849681) (lf 2072781) (lf 3244363)) (node (lf 1677910035) (lf 68723570810909) (lf 127008828350631) (lf 1335326)) (node (lf 2214830097) (lf 1646665) (lf 7584210991) (lf 16107044931)) (node (lf 26391030841352) (lf 62127843418185) (lf 2072701) (lf 26391030841352))))) (node (node (node (node (lf 9518817198302440767492) (lf 128104984289447) (lf 62127843385361) (lf 17249050875)) (node (lf 110510650499205) (lf 797232803100295312) (lf 53332690034775) (lf 3293521)) (node (lf 1677910023) (lf 139100905971885) (lf 9076843046387410583718) (lf 13422362654)) (node (lf 6509830169) (lf 128106595147973) (lf 132507192058031) (lf 117661166649416))) (node (node (lf 2483200005) (lf 1925295) (lf 8265082710607389065360) (lf 3187075)) (node (lf 97317584773257) (lf 29140413874196) (lf 123710025162959) (lf 3219847)) (node (lf 18143619768341) (lf 811075) (lf 136904835899593) (lf 14362632278)) (node (lf 29140078370853) (lf 1794255) (lf 141303419347121) (lf 138552827412566))) (node (node (lf 2617434119) (lf 15906218149) (lf 52232641470535) (lf 3326235)) (node (lf 29138736029715) (lf 311318) (lf 106993846205060452603936802) (lf 92369177608216)) (node (lf 828750302635278472) (lf 15369609413) (lf 2056427) (lf 125355600674856)) (node (lf 125906229436549) (lf 1679501) (lf 67076786634802) (lf 16107044971))) (node (node (lf 13745036271621) (lf 3288703017) (lf 1794259) (lf 3178821)) (node (lf 10537345173) (lf 4094124061) (lf 1062977070777794724) (lf 10469531676)) (node (lf 2214846493) (lf 127008023060679) (lf 139104396091565) (lf 13423370312)) (node (lf 783718705347707014) (lf 16040714439) (lf 140754200477880) (lf 783718705347707014)))) (node (node (node (lf 1597573) (lf 128105521225897) (lf 101553901350691461298454544) (lf 1153060609606910140)) (node (lf 92919001391241) (lf 434227) (lf 6510338135) (lf 3318163)) (node (lf 5838659603) (lf 1135011022027194524) (lf 136904835916005) (lf 15435874334)) (node (lf 123705863905425) (lf 936859236700815496) (lf 1080995317913600174) (lf 13422649416))) (node (node (lf 11074084997) (lf 3288703013) (lf 5839151123) (lf 3260675)) (node (lf 7674638247921714299016) (lf 103915996995749) (lf 1843297) (lf 10939924496)) (node (lf 17593863946260) (lf 1859779) (lf 136905372803241) (lf 15436374118)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 15772418144))) (node (node (lf 11208302727) (lf 3288719399) (lf 47834259308566) (lf 3326247)) (node (lf 29138736029701) (lf 136901614182553) (lf 59930162274341) (lf 117657945423896)) (node (lf 119859250954395) (lf 47834058006599) (lf 62129722662957) (lf 138549740404776)) (node (lf 1368103) (lf 6376005711) (lf 1859795) (lf 138554572243056))) (node (node (lf 40133852274697) (lf 3288670225) (lf 1843419) (lf 3342661)) (node (lf 99516339626117) (lf 4094074909) (lf 61029808136231) (lf 123155772080156)) (node (lf 53328528793625) (lf 118211393151111) (lf 9298240007368015970476) (lf 15033983072)) (node (lf 26940786663461) (lf 16040714383) (lf 8389615707) (lf 26940786663461)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 132506252353743) (lf 901214)) (node (lf 6198790635083801870468) (lf 417811) (lf 6510338079) (lf 3178861)) (node (lf 84023517438318590189256710) (lf 491568) (lf 132506789404873) (lf 16912449566)) (node (lf 319523) (lf 1044949476249731208) (lf 62129856946225) (lf 138551887888456))) (node (node (lf 13221601413) (lf 7315234853) (lf 1728659) (lf 3350935)) (node (lf 1543675923) (lf 846777897163571348) (lf 53332622835744) (lf 117657408552976)) (node (lf 88520954929289) (lf 11953832472922519257092) (lf 1925227) (lf 16107462768)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 9445818464106941382832) (lf 15301697636))) (node (node (lf 13355835527) (lf 11879702671) (lf 999917328870719638) (lf 3260715)) (node (lf 86321931657363) (lf 4094124083) (lf 55531914428452) (lf 10201423896)) (node (lf 10805813389) (lf 56629748359175) (lf 68726792429645) (lf 123157382692916)) (node (lf 6912548903) (lf 5302181903) (lf 16712130791) (lf 6912548903))) (node (node (lf 79791760533807327459983364) (lf 91882494582086001678942224) (lf 2072801) (lf 3342663)) (node (lf 6641530511650192507012) (lf 8389107741) (lf 60480052314150) (lf 15771861020)) (node (lf 18143888220177) (lf 8486430125394151096454) (lf 62129856897103) (lf 1925187)) (node (lf 216195324652584968) (lf 62127843434569) (lf 16980599003) (lf 216195324652584968)))) (node (node (node (lf 1409359877) (lf 1417379) (lf 114912724066449) (lf 141303956250849)) (node (lf 918828892453707908) (lf 1482805) (lf 6376054815) (lf 3309935)) (node (lf 117657945956498) (lf 1597507) (lf 128108608430249) (lf 1335363)) (node (lf 1368227) (lf 1679555) (lf 62129789599792) (lf 14362173526))) (node (node (lf 1105927) (lf 11879686285) (lf 1728661) (lf 3178773)) (node (lf 12013723795) (lf 3422871575) (lf 17248821409) (lf 138548129792016)) (node (lf 6789122479188201341064) (lf 112713432342661) (lf 1007723) (lf 13087604776)) (node (lf 125906229469349) (lf 15906513101) (lf 1007667) (lf 15435915366))) (node (node (lf 7305658333200028598407) (lf 3288719401) (lf 9076798001593970114710) (lf 3211569)) (node (lf 10537312403) (lf 16845873339) (lf 1062977070778040516) (lf 10469228572)) (node (lf 52229017165847) (lf 98531217821735768159698950) (lf 110016824881924623630434348) (lf 15772057652)) (node (lf 88859811084653856798556166) (lf 14027448519) (lf 141303956299961) (lf 88859811084653856798556166))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 1679517) (lf 3293515)) (node (lf 47830433718291) (lf 95509714816837451367415836) (lf 131407143297191) (lf 11274616862)) (node (lf 53328528777233) (lf 43985364631620) (lf 7449927759) (lf 16107724912)) (node (lf 26391030824968) (lf 62128917192781) (lf 8389607532) (lf 26391030824968))))) (node (node (node (node (lf 1106053) (lf 101716168335497) (lf 62128917192721) (lf 17249050861)) (node (lf 92919001325701) (lf 1080961229026328744) (lf 6510338139) (lf 3277139)) (node (lf 47830433718279) (lf 851282596235411612) (lf 9076870068535266164902) (lf 14362001438)) (node (lf 6509830161) (lf 110514274869385) (lf 132507191861423) (lf 123158724870216))) (node (node (lf 4630683653) (lf 1532067) (lf 8855446076609906966672) (lf 3195139)) (node (lf 114910844690577) (lf 32988905898004) (lf 123160269373654) (lf 83572547584016)) (node (lf 13745439023113) (lf 1614019) (lf 136904835899561) (lf 15033720928)) (node (lf 55528357437477) (lf 1925327) (lf 132507057660081) (lf 125359358771296))) (node (node (lf 4764917767) (lf 15906349229) (lf 52232641372183) (lf 3178789)) (node (lf 29139004465171) (lf 101716973658265) (lf 15504023779) (lf 98966247473176)) (node (lf 828750302635262088) (lf 15369543813) (lf 1941613) (lf 126455112319016)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 2023651) (lf 16108052592))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 2056411) (lf 3195205)) (node (lf 99516071190661) (lf 8389107771) (lf 1892455) (lf 13087506460)) (node (lf 53328528793629) (lf 118210990497927) (lf 139104127590605) (lf 14362001475)) (node (lf 1035923583082487970) (lf 13893165199) (lf 136905708339384) (lf 1035923583082487970)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 123709085573321) (lf 8188182622)) (node (lf 110511187435657) (lf 3959857203) (lf 53332690001951) (lf 3342687)) (node (lf 2080563207) (lf 1564858) (lf 128108608659657) (lf 876574)) (node (lf 123156108116120) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 15772221512))) (node (node (lf 13221568645) (lf 4094042157) (lf 12470404365078690807826) (lf 3293443)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 6510329936) (lf 92368640737296)) (node (lf 13745371906056) (lf 1613893) (lf 132506789159081) (lf 1335403)) (node (lf 55528894341157) (lf 1679437) (lf 9445818464107210014896) (lf 131956428636256))) (node (node (lf 13355786375) (lf 7449485359) (lf 51682885550102) (lf 3162411)) (node (lf 29139004465157) (lf 101716906541208) (lf 59380406698052) (lf 123155503644696)) (node (lf 119859250946194) (lf 56630151028807) (lf 68727060930637) (lf 13087703092)) (node (lf 3154452519) (lf 7449747535) (lf 1859763) (lf 3154452519))) (node (node (lf 40134926016521) (lf 7583703081) (lf 2072795) (lf 3211591)) (node (lf 10537312389) (lf 8389107765) (lf 60480052543558) (lf 125354795368476)) (node (lf 2214846481) (lf 127007486173319) (lf 9298226494919463764140) (lf 15301640259)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 8389615675) (lf 22542605918217)))) (node (node (node (lf 1597587) (lf 8560118009301034107016) (lf 132505178595473) (lf 141304224751857)) (node (lf 7379382255801213173892) (lf 12550840499) (lf 6376087639) (lf 3195245)) (node (lf 118207768879251) (lf 491552) (lf 132506789404841) (lf 11275624488)) (node (lf 417827) (lf 745549) (lf 62129856716849) (lf 123159664394326))) (node (node (lf 11074183301) (lf 7315365933) (lf 14698602707) (lf 3178761)) (node (lf 1812127763) (lf 828761849185206420) (lf 6510215200) (lf 123154966773776)) (node (lf 101715631349911) (lf 11953940561512599404548) (lf 893035) (lf 16644333688)) (node (lf 99517413531813) (lf 486432745389064204) (lf 9445818463007429755056) (lf 15772450916))) (node (node (lf 11208417415) (lf 11745419407) (lf 1108007568553951382) (lf 3309867)) (node (lf 99516071190675) (lf 8254890043) (lf 59380406452260) (lf 15771828248)) (node (lf 12684894365) (lf 56630687883271) (lf 68726792429613) (lf 125356405981236)) (node (lf 56627600613383) (lf 7449862223) (lf 16712130775) (lf 56627600613383))) (node (node (lf 79791760605864921497911300) (lf 97318524493969) (lf 1843357) (lf 3162443)) (node (lf 1237015) (lf 33538661785629) (lf 128108608643271) (lf 131951865233436)) (node (lf 2214830105) (lf 8486466154191170060422) (lf 62129856897071) (lf 1597547)) (node (lf 26391030841380) (lf 62128917192783) (lf 16846119099) (lf 26391030841380)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 132506252353737) (lf 141304157634784)) (node (lf 113809185431687) (lf 33538661720085) (lf 6375989279) (lf 3342703)) (node (lf 117657945956486) (lf 565315) (lf 136905372803301) (lf 1597603)) (node (lf 1466531) (lf 1794253) (lf 62129655382064) (lf 15772336214))) (node (node (lf 1543577607) (lf 15906250925) (lf 1613973) (lf 3277077)) (node (lf 7748434236364146507923) (lf 409638) (lf 1153045214564843680) (lf 85772107743256)) (node (lf 720660063086346376) (lf 15369576645) (lf 1941739) (lf 109962437656616)) (node (lf 125905424130181) (lf 1679557) (lf 811091) (lf 15772467302))) (node (node (lf 1122313) (lf 26941189333009) (lf 6376087635) (lf 3244337)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 10940022812)) (node (lf 1318945) (lf 118211393167559) (lf 139104396091621) (lf 131953475846196)) (node (lf 127005338443943) (lf 14966989007) (lf 141303956185273) (lf 127005338443943))) (node (node (lf 110511187370119) (lf 132503030833321) (lf 2072733) (lf 3342667)) (node (lf 17044108140551) (lf 103916399665309) (lf 9076870068535266394310) (lf 12080021534)) (node (lf 6509830173) (lf 40136872591368) (lf 7449927727) (lf 16644595832)) (node (lf 97318121824421) (lf 53331750395921) (lf 68727664902204) (lf 97318121824421))))) (node (node (node (node (lf 1204357) (lf 128104984289445) (lf 101553901283135817486237712) (lf 17249050813)) (node (lf 110511187370117) (lf 1080961229026328720) (lf 53332690034719) (lf 3211615)) (node (lf 5838675991) (lf 1135011022429913244) (lf 9076870067985174806694) (lf 15033171998)) (node (lf 88521223381137) (lf 128106595131529) (lf 131407143362735) (lf 125357748158536))) (node (node (lf 4630814725) (lf 1925307) (lf 1728595) (lf 3227907)) (node (lf 6493974569610265067656) (lf 103916265447603) (lf 123160269373646) (lf 85771570872336)) (node (lf 18143619751945) (lf 1630403) (lf 128108474212521) (lf 15301640227)) (node (lf 29139809902597) (lf 1794243) (lf 141303419314353) (lf 126458870415456))) (node (node (lf 4765048839) (lf 15906218125) (lf 51682885648454) (lf 3211559)) (node (lf 15944596496389) (lf 136901614280873) (lf 8634112179769926238370) (lf 13087473688)) (node (lf 10404368998033204142098) (lf 8412634141899923931268) (lf 68727060930661) (lf 15771959336)) (node (lf 8412490009117514285188) (lf 1695823) (lf 2023635) (lf 16912449643))) (node (node (lf 40133852209157) (lf 62125695672361) (lf 1794203) (lf 3227973)) (node (lf 10268876933) (lf 68723570860085) (lf 61029808365607) (lf 109961632350236)) (node (lf 18144022437905) (lf 127007083520135) (lf 139104127590573) (lf 14362894422)) (node (lf 1035923583015338118) (lf 16040845519) (lf 140754200363192) (lf 1035923583015338118)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 132505178595529) (lf 999534)) (node (lf 110512261177481) (lf 3557187603) (lf 6510338127) (lf 3309923)) (node (lf 5838725143) (lf 1564846) (lf 128108608659625) (lf 1925150)) (node (lf 123156108116112) (lf 1044945627757707400) (lf 1974385) (lf 131954818023496))) (node (node (lf 10000375941) (lf 7315267629) (lf 1761491) (lf 3318163)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 6510329888) (lf 13087408144)) (node (lf 17593863946248) (lf 55530505183301) (lf 136904835670185) (lf 1925283)) (node (lf 55528357404677) (lf 5436448837) (lf 8892402629997261095088) (lf 138553498501216))) (node (node (lf 10134610055) (lf 7449468967) (lf 423386199232135190) (lf 3195179)) (node (lf 10182728842672787832836) (lf 136351858458792) (lf 59380406698020) (lf 125354526933016)) (node (lf 1286173) (lf 56630687899719) (lf 68727060930605) (lf 109963242962996)) (node (lf 56628003282983) (lf 6375989319) (lf 1728691) (lf 56628003282983))) (node (node (lf 40134926082057) (lf 62125695639569) (lf 1794205) (lf 3227975)) (node (lf 12147990677) (lf 4094009373) (lf 60480052543526) (lf 126454307012636)) (node (lf 53328528793617) (lf 127008023044231) (lf 1957999) (lf 15302418532)) (node (lf 26940786663433) (lf 1712209) (lf 1007707) (lf 26940786663433)))) (node (node (node (lf 873787397950718084) (lf 10994736881380318609442) (lf 123709085556937) (lf 141304224751841)) (node (lf 7379454313395251101828) (lf 12148170899) (lf 6376087583) (lf 3211631)) (node (lf 118207768879239) (lf 393248) (lf 136904835915977) (lf 12080930868)) (node (lf 811043) (lf 12175328519692063703106) (lf 62129789829200) (lf 125358687682646))) (node (node (lf 13221798021) (lf 11879686309) (lf 14430134419) (lf 3211529)) (node (lf 10134659219) (lf 846776247694688404) (lf 17248821471) (lf 15771762704)) (node (lf 101715094462601) (lf 13758963909) (lf 909419) (lf 16912769148)) (node (lf 125905692598437) (lf 14027432133) (lf 1007715) (lf 131956697071716))) (node (node (lf 13355901063) (lf 16040452263) (lf 1108003719927611542) (lf 3326251)) (node (lf 10268876947) (lf 549472143847866394) (lf 128108474179749) (lf 131951596797976)) (node (lf 10537312397) (lf 98530627489893313900199942) (lf 110016824881924623630630956) (lf 126455917625396)) (node (lf 6912598055) (lf 7449731087) (lf 16577781975) (lf 6912598055))) (node (node (lf 84122371432583) (lf 132503030849705) (lf 16980385949) (lf 3195211)) (node (lf 17044108140563) (lf 68723570810925) (lf 128108608413863) (lf 138548935098396)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 7584211023) (lf 1925315)) (node (lf 22542538801160) (lf 53331750395977) (lf 1135045110511911098) (lf 22542538801160)))) (node (node (node (lf 4630585349) (lf 1925293) (lf 132505178546321) (lf 141304157569248)) (node (lf 113811198713999) (lf 32988906012708) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 117657878806662) (lf 581699) (lf 132506789388489) (lf 13423108168)) (node (lf 1859747) (lf 1925325) (lf 141303419363565) (lf 131955757547606))) (node (node (lf 2617319431) (lf 12684992677) (lf 14094467220) (lf 3277079)) (node (lf 1220629) (lf 409622) (lf 1859683) (lf 10200793112)) (node (lf 828750302635278484) (lf 13490495621) (lf 1958123) (lf 117659019165736)) (node (lf 125906229502117) (lf 15906480325) (lf 811059) (lf 131956831289446))) (node (node (lf 22541666164743) (lf 62125695688745) (lf 8255168603) (lf 3277117)) (node (lf 86321931657349) (lf 1548349) (lf 1044961022799544484) (lf 92369446043676)) (node (lf 18144022470681) (lf 127007486189767) (lf 132507057823949) (lf 138550545711156)) (node (lf 127004935774343) (lf 16040730831) (lf 140754200477928) (lf 127004935774343))) (node (node (lf 110512261111943) (lf 132503030833297) (lf 1135030266031079580) (lf 3178833)) (node (lf 2080579607) (lf 139100906021045) (lf 9076870068535266394278) (lf 548894)) (node (lf 2214797329) (lf 43985364631560) (lf 110620845065368920025317422) (lf 16912449603)) (node (lf 101716168335525) (lf 62128917192777) (lf 8389607484) (lf 101716168335525))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a3e6c1630629 0x6e415c47cf869e 0x17a430840eb81d6 0x1f4e2dc86108fa3) (w 0x1f423eac34f0899 0x173427f47d78926 0x15c430747d98b92 0x26c04e80aa8fb7)) (q (w 0x16ec15f409d8756 0x11223efc6110fbb 0xa2c15f47e18b82 0x17fa3f2c10f0fc7) (w 0x82415947e78bd2 0x171c22c4209856e 0x128c1ae845388a6 0x1fa619f843e88b3))) (q (q (w 0x130427647eb81e2 0x1fbe35186768fdb 0x16a3f8c5d30bc9 0x14bc2f3405b86ca) (w 0x1fd629384da8fe7 0x18323fbc36308ad 0x1fee22387f98b72 0x6d40dd87b50451)) (q (w 0xb1c3f941b58332 0x1ffe29485e68ffb 0xaca400c0e90dc1 0xa2c15148038b92) (w 0x18be3178640900b 0x19ea320c0e90ebd 0x85c1cb86550d16 0x20262ea85e2900f)))) (q (q (q (w 0x202e06e82970565 0x1fea406c0dd002d 0x17921e9c3d307ae 0x18cc32b43d78a5e) (w 0x38c4004657842e 0x11bc23d83aa8ff7 0xe3c1db83909003 0x1cd43be8016901f)) (q (w 0x1df624584b28e6b 0x85a408c5ef0c21 0x15c430946558caa 0x11841de83aa9027) (w 0x205e3e98448902b 0x1c0637c8701002d 0x1c1440cc117022a 0x207617582a09037))) (q (q (w 0xbe42ff481f8516 0x208e14582a09043 0x207a406c0f11019 0xac15b48258192) (w 0x11e41dc83090726 0x10cc1d58017066e 0x1742413c5cf0862 0x5c1d5829708ca)) (q (w 0x209c21f833f066e 0x16bc30f4827901a 0x35c00b48298ada 0x9b418b482b81ce) (w 0xe4a417c79f105b 0x1152418c3ef00ba 0x205421f4833885e 0x1afa415c82b102b))))) (q (q (q (q (w 0x20d635e82f30f9a 0x20de11186d91002 0x20ae217882b08a9 0xa6441cc6030ba1) (w 0x20ae217882b022a 0xa7a41dc28b0579 0xcf426f483d8352 0x21062fa85d0907f)) (q (w 0x8641108801104d 0x72c41d482783c6 0x17fa422c6c51087 0xb1c41348478b76) (w 0x111a413c5e50336 0xffc25948498916 0x5c435f484b8916 0x213e1938800909b))) (q (q (w 0xc5a428c2cd0bc9 0x1b5442786bd02fa 0x21562dd861090a7 0x21662458857857a) (w 0x9b436b8615106d 0x2164365836910a6 0x211416386c303c6 0x174c19385e50bbe)) (q (w 0x13dc02c81cb0336 0x21160b88316906f 0x214e36b826d0d7e 0x1a9242dc7d70d7d) (w 0x1a7c313406d80da 0x217e001865110bb 0x136c26f82430ad5 0xc0e181822890c3)))) (q (q (q (w 0xc0a431c1a903e9 0x217433c430385fe 0x218242ec3970006 0xffc1bd4865868a) (w 0x21a6145829e90cf 0x1672435c5b7099d 0x159426d486d84da 0x21be0d484d28acb)) (q (w 0x2f2318c6330c61 0x20c1c94633852e 0x21ce1ff84b490e3 0x21d62d9823d0b55) (w 0x13dc43bc5d30bbd 0x16ac43a856c90f3 0x94410081e290eb 0x21ee17683188403))) (q (q (w 0x1bc43ec26d03f1 0x2206037837e90ff 0x220e24581070899 0x4ba442c54f0bf9) (w 0x9b443d48878202 0x222607a812e90f7 0x189e31486270005 0xdf2314c4351081)) (q (w 0xecc2fd484180de 0x217e42f82169117 0x7ca446c1810969 0x1bc43e86b904d6) (w 0x9b403481f290fb 0x7ce43e878f0d62 0xaf2328c651042d 0x16dc266487d8b7e)))))) (q (q (q (q (q (w 0x19e633c8396911f 0x8a2448c7d70e05 0x218a180c30105fa 0xac04c489384da) (w 0x225611f82b28133 0x1ab244bc1830965 0x137244cc06f00d6 0x3fc161489b8ace)) (q (w 0x188c3108002913b 0x188e083844a8c43 0x4ba44fc481095d 0x66c10048a18206) (w 0x221e44387108403 0x4c2451c0cb0261 0x122c38248a580ce 0x89c1d548a78926))) (q (q (w 0x2ec23688a98532 0x20e621f8839077a 0x11e423688a90ba1 0x115441c80b70c06) (w 0x174c1938369085e 0x120445384f90336 0x21fe43f87829073 0x221a454c79f0e7e)) (q (w 0x20e442b48878306 0x209a41cc8790396 0x1642e9832706be 0xeaa413c4f909ee) (w 0x10bc21f83bd08da 0x12ba455c32706e2 0x22be24588ad8306 0xda40e581e91152)))) (q (q (q (w 0x203430a88271156 0x20e4193819b00b2 0x78a458c83710f2 0x66c0f488b10446) (w 0x1df445448b180b2 0x1cf445583ff06d2 0x1d1c3a48183104e 0x66c02c880d0396)) (q (w 0xb1c2f248a9864e 0x20e445888a91157 0x13dc2e988790c2a 0x174c4554839906e) (w 0x1704160487989ee 0x1cfc454c1070896 0xa2415e48ab8692 0xef41d584650ba2))) (q (q (w 0xc9c1b4842f087e 0x22ac3a384f90396 0x203441b81cb0ba6 0x21e4193819b00b2) (w 0xe8c41c85f69157 0x22c602c832706e2 0x177a459c34509bd 0x22cc2b685af0c3e)) (q (w 0x22c42e88433002e 0x13dc2e982a7055a 0x20e40cd84f909f6 0x94411082190956) (w 0xc9c1b883db0732 0xa9e02c8223104e 0xa5c00b88b31051 0x203425582b5055b))))) (q (q (q (q (w 0xc9c1b883db0732 0x70c41448b18bc2 0x10cc45ac0171053 0xdc41ed83990ba2) (w 0x22c415585e1064e 0x88c1288827054e 0x13e441c84ab0432 0x66c02c84f709f6)) (q (w 0x170422542a78ba6 0x20e42fb82a68557 0xc9c1b883a30442 0xa9e02c8223104e) (w 0xa9c1b488010611 0x88410c8839064e 0xa5c08c42a78446 0xef41d584650ba2))) (q (q (w 0x10bc40a843f08aa 0x203427c85d306d2 0x88c193819b00b2 0xae414b88b49003) (w 0xab240ac5e10566 0x54c05542ad8552 0x13642d781f3015e 0x5c0e38433087e)) (q (w 0xadc0d080991052 0x11fc40a85df055a 0x13ec27b81cb0ba6 0x66c406883709f2) (w 0x22ac255883910f2 0xa9c12882550432 0xdc41ed83a30732 0x88c41383271002)))) (q (q (q (w 0x1bc097415380b2 0x21e40a981e283e7 0x7da0a9c0590336 0x16ec15e42a78352) (w 0x136642382a0855b 0x13ee06482ed0541 0x12b2400c2ed108e 0x17a441048158916)) (q (w 0x209e06481309043 0x4c2414c26d0631 0x1bc153487980de 0x113424686fc9157) (w 0xd244218751020e 0x20de1b48153106e 0x1d7c458c2f30fcd 0x1d6c42788b58dc2))) (q (q (w 0x20dc0a988391086 0x1d441b4882a82a7 0x1d6c0f1822110b2 0x177c16482cb0ebe) (w 0x174c0cd81cb0bca 0x13e427b8059064e 0xb2c2f244f982a6 0x20ae30a85b28ea3)) (q (w 0x179a27cc84309f1 0x151c2fd48378596 0x213e24586109073 0x1fbc34348b78bd2) (w 0x2440a24687872e 0xb242f247ef8596 0x22e43eb86fc9173 0x13e40a984f70ba6))))))) (q (q (q (q (q (q (w 0x87418541539086 0x1bc0fc4307860e 0x13de0b483168617 0xc6227cc42f087d) (w 0x1842421c2f302ea 0x126c22648bb8936 0x15c4306444d869e 0x22fe30d85e0917b)) (q (w 0x174c28584c50a05 0x230e25184509183 0x231621a84a108a1 0x1ac2463c42f08ad) (w 0x13ba358c06f00d2 0x1a8c33248c98982 0x232e29185e48ccb 0x87414a81c70561))) (q (q (w 0x233e1f1858a919b 0x23462bd857d100d 0x20322dec5bd09e1 0x145c2f2480d864e) (w 0x51401582b491a7 0x126c3e848d581ca 0x23662db84ec91af 0x1f1246dc0e90569)) (q (w 0x183246ec78d0a52 0x128c25e48df8bd2 0x151c2fe48e18826 0x1e8c24d871291c7) (w 0x50c014813e91cb 0x23a6016843e91cf 0x23ae2e9850b0bc9 0x112a476c0e90565)))) (q (q (q (w 0xd2427848ef8b7a 0x23ce026850291e3 0xad247ac0e9087d 0x175c28348f78b9a) (w 0x23ee21788f491f3 0xa47ec3c50135 0x17a42fd46318c62 0x14242eb850291ff)) (q (w 0x8f42704901898a 0x240e1a7844a847b 0xc22279c34f09e5 0x70c15a49058442) (w 0x24262b8859a920f 0xad2485c3670721 0x1408f4895912a 0x15c42cc490d800e))) (q (q (w 0x9b413586b8921f 0x244625d81448d73 0x13c2201c4030b39 0x24561a789138982) (w 0xad421f833d038d 0x474006811a922f 0x47626284fc8237 0x1bba48cc5e90c1d)) (q (w 0x1b9a48dc7c105e6 0x47a48ec79305e6 0x9040e3411f852e 0x792018c1990062) (w 0x67414c41e58336 0x17de2a185f68533 0x16222c6c53f0b19 0xc9c1bb45898a7e))))) (q (q (q (q (w 0xdce193837286ef 0xdc2263c32b098d 0xc941a34371864e 0x78e0cd81e2868f) (w 0xdd20f3c19b03cd 0x14fc2c54375864e 0x15ae29e856a8b17 0x71a2b6c53d0ad9)) (q (w 0x6640e241c78332 0x7260cc81c8838b 0x179248fc5d50bbd 0x14fc46749218baa) (w 0x1ffe30d87fe919f 0x15622adc5350ab5 0x14d42ab45598a6a 0x76e0c981da8aaf))) (q (q (w 0xcd2216c3210859 0xc7c1ab4335863a 0xd6e18f835a86af 0xcca1acc31f06b1) (w 0x14dc2bf4333863a 0x130e29c84c28aff 0x234a0d9c1910365 0x40422648d38ba6)) (q (w 0x233611288cc889b 0x23421e9c49907a5 0x4404e48d18a6e 0x18b63168002813b) (w 0xa312c6250005 0x193410b40038c56 0x193632782168c57 0xe5a10bc653042d)))) (q (q (q (w 0x19dc1cb464f8cea 0x19d633d83968ca7 0x10b21cbc67d072d 0x1a44261442d8d0a) (w 0x130e34784c28cef 0x193a315c6a10c55 0x1a8c34a464f8d42 0x189635186248cf7)) (q (w 0x194a326c6a30c99 0x1a7c33346538d46 0x19be34f866e8ccf 0x85a001c6990005) (w 0x1a2c31c42178d32 0x19a634586688c73 0x1a0a338c68b0ce1 0x1a2c344467d8d16))) (q (q (w 0x18b6345862c8d07 0x190a33ac68b0ce9 0x198432546438cc2 0x19863bb80168c97) (w 0x5a1d0c3a1002d 0xc9400b43298652 0x1a163ba8016864b 0x5a18dc31b002d)) (q (w 0xcac00b4327864e 0xe6e1cd80168657 0x5a1d3c3a7002d 0x1dbc00b46898e76) (w 0x1a3e3b180168d17 0x5a348c781002d 0x1d9c00b46958ef6 0x1a7e3b880168d33)))))) (q (q (q (q (q (w 0x5a350c6c7002d 0x1d3400b46a38ed6 0x1abe35780168d8f 0xeaa00bc6e5002d) (w 0x1c741d54015802a 0x2e00583aa8dcb 0x1b92008c0110755 0x1cbc33043ab8e5e)) (q (w 0x131e0cf84c68cc3 0xc6a342c72d0d09 0x67c195431b8e36 0x19de0cb86768657) (w 0x1a22261c1970985 0x1ca434546898e2a 0x1a3e38f868e8d17 0x1a52348c7370d21))) (q (q (w 0x1c8c34c46958e66 0x1a7e395869e8d33 0x1a8a350c6c10d41 0x1c5c36346a38e4a) (w 0x1aae35586ae8d8f 0x27200bc6dd002d 0xbb437b409d800a 0xa3442f46af85d6)) (q (w 0xa840d386e5851e 0xcf41c94715854a 0xafa38ec41d0a3e 0xa5c15a472d821e) (w 0xc623a6c1bb0e77 0x151c201476385d6 0x14b41c8440384e2 0x6e415a4767883a)))) (q (q (q (w 0xbb417986e08ed7 0x1dc617987cc8edf 0x20f23bac2eb0f99 0x183a3bbc8e30b76) (w 0x60c439477b8ade 0x248e01a82b08f03 0xcca466c8cd052a 0x133432781ab0cc6)) (q (w 0x16dc2fd4663899e 0xffc1c04925899e 0x24a61fd84b4924f 0x7560e781d510bd) (w 0x217e14a88cd0565 0x13ba466c0f90c4d 0x24ae260857103a6 0xe5a408c4851021))) (q (q (w 0x51a496c3f507f6 0x31c09840b5816a 0x24be0e988c8828f 0x24c629a85370b31) (w 0x24ce032805f0c61 0x18c414880f9057d 0x6940e881cd0cae 0x24d60fd81f90356)) (q (w 0x3e449bc293057d 0x24e449989349273 0x24d624284ae9267 0x197a49dc5c1057d) (w 0x1b6a17dc2fb042e 0x5dc0b5865f88fa 0x18f6001863c927b 0x133426781ab0665))))) (q (q (q (q (w 0x24f649e8316927f 0x184a4a0c4810c21 0xd841c549438926 0x251e07a87de928b) (w 0x114422b89498902 0x2536060862c9297 0x13044a7c57109d9 0x7ec265859c92a3)) (q (w 0x1bc1ff838112a7 0x255e07e812e92ab 0x6440cb84cf0e4d 0x65e08188cc8323) (w 0x24f2466c0ff057d 0x151c266493d84da 0xc74191876d0efe 0x256e2f488e292b3))) (q (q (w 0x198e2db85eb0cc5 0x1f024aec16b0e25 0x257e1a483630fda 0x25862eb892b0f81) (w 0x1c224b1c53b0bf5 0x7b4267496582d6 0x164409784c109e2 0xd8c4af80f50f82)) (q (w 0x258422884550692 0x1e4c4ae84b5113e 0x257621787b912aa 0xfd41fd86630bf5) (w 0x24c42a389550b3a 0xfee14885c287eb 0xc5a331c5ed0bfd 0x9b44ae83f512ca)))) (q (q (q (w 0xfd24aac93d12b2 0x25543cb87a304da 0x11421fac93d12b2 0x73c277493d8bae) (w 0x93430741cf8aea 0x256605f813092ab 0x156a4aec2d10571 0xec44afc64f0d26)) (q (w 0x257a4b0c535045e 0xab44aa495f8a6a 0x9426a42ad8496 0x193e327867e92cb) (w 0x19943298323127d 0xaf233fc4070d02 0x133426a85bf03d6 0x175c1b1845092cf))) (q (q (w 0x25ae117855a92d3 0x18ac0f582910579 0xc74191869309a6 0x14d44af855b0e32) (w 0xccc318866a8ab7 0x2172199c31d004a 0x135429c83230356 0x156c0c88333099a)) (q (w 0xcce24280b30206 0x25ac33f8539127d 0x101c34086650cf6 0xebc1d88966880f) (w 0x4ba2adc379080e 0x9741fe81310666 0x12142ad806904ca 0xb0212ec3790796)))))))) (q (q (q (q (q (q (q (w 0x9720f7c12f03de 0x60c25784b507ea 0xc7c18e884084bb 0x25841d7896684cb) (w 0x133a18ec761080e 0x6841cb83338a72 0xb7c198895d0c62 0x40c0c8831512ce)) (q (w 0x4bc4b080bf0166 0x1bc1fb82650262 0xfd40f48121063a 0x97413584850796) (w 0x6460c184b5095e 0x13c212ec4930e25 0x3fc38942658b7e 0x156e12582c2863b))) (q (q (w 0x201a332c53512c5 0x15bc2d887790e62 0x964172861d0c1e 0x8b42f489550bf2) (w 0x12142fd85450aa6 0xfd425585e90fce 0x12d41e583ef0cca 0x198e17286628cf7)) (q (w 0x34233fc35b1081 0x60c33d40d18c7a 0x13c20c8c8ad0322 0x1304267463d808a) (w 0x4bc05986308d03 0x1c660f881ab0262 0x134a31ec0430c79 0x1332398c1ab004a)))) (q (q (q (w 0x6ac4b247798982 0x217616f83148357 0x13f249fc5f10c21 0x130431e496386c6) (w 0x259620f838c8c7b 0x17f2199c5350665 0x17f24b3c555045a 0xdc192488f911e)) (q (w 0x25b6172831492d7 0x21ae2aa886b12cd 0x22824b3c0ff0e11 0x8c0fb496f80be) (w 0x1ec409881d312e3 0x20cc31685d700ca 0x1db439380f501f2 0x194316497392de))) (q (q (w 0x25cc0f7812f0526 0x1db439387b30caa 0x259c0f7472792de 0x96c0c187270522) (w 0x60c257848104c6 0x54008868a83df 0x6440f747278016 0x12043e84191862e)) (q (w 0x6460c1819083df 0x114a3b6c19912d5 0x12bc07a89678902 0x259e1a4896692d7) (w 0x183a4b9c48f0c21 0xef423f49758be2 0x541934977887e 0x25ee0c1831692f3))))) (q (q (q (q (w 0x19524bec69d0afd 0xc5a4bfc25b04c6 0x6443cb84af0cf6 0x25d431e857e8cf7) (w 0x2cc06386270d36 0x4c433c8675100e 0x96c03783f7025e 0x181c2da469b84c6)) (q (w 0x2fc289895d0c12 0x7c426081310f32 0xebc26a84cd0342 0x258434d8783080e) (w 0x7a4090825904d6 0x1e6c3b287210f3e 0x121425a83ef0796 0x1e8c23e86e9095e))) (q (q (w 0x1e5c1fa867b062e 0x4434c41f18322 0xfd63ce80150016 0x6440f8816b0e09) (w 0x7c61f884b28323 0x17ea203c06f1111 0x96c13188070aa6 0x17a42478485062e)) (q (w 0x245a33dc6110cc6 0x1fac14b80dd112a 0x2226198837c8d37 0x7da48bc4c109a5) (w 0x10bc4b4496183a6 0x17dc16d885e92d3 0x10fc1de834685b7 0x260600380dd10bf)))) (q (q (q (w 0x115422880570232 0x260e09085d5085e 0x17924c2c1d30585 0x260c0c849878a22) (w 0x262624984ae9307 0xef44c5c00b068d 0xbcc2ff498d887e 0x123c2428674931f)) (q (w 0x25bc38c81f69323 0x96c18b47199266 0x123c242867884b7 0xfc440886789267) (w 0xcbc0cb8933112e 0xe0244bc2c30662 0x225e44b899387ee 0x121444b8719072d))) (q (q (w 0x4ba38cc857091e 0x7c433c4897832e 0xcbc44b89331022 0x19bc33f48978662) (w 0x74c4c9848f1266 0x19fe38c81d1112e 0x16cc44bc56f0c25 0x260a4c9c31704b2)) (q (w 0x12042594983913e 0xff61fe84b4932b 0x116e22d85cb0a05 0x5a4cbc5cf0565) (w 0x1b6a4ccc0ef01e2 0x60c4c1499b81de 0x19ee2f4867a9307 0x25e61ae836512f1)))))) (q (q (q (q (q (w 0x11bc4bc894108a1 0x1fac077843f077a 0x1b6c37c870f085e 0x175430a87130bd2) (w 0x267641687109283 0x22c438949419282 0x25044ce8615133f 0x267641686f49283)) (q (w 0x1f7a4d0c2f30629 0x25044d1c0ff0926 0x1faa4a0c1911306 0xcec1c949a5885e) (w 0x17ac2fd433b8836 0x269e17883188837 0x26624d4c0790721 0x95c0f1499981ba))) (q (q (w 0xcea4d5c50309fa 0x203c21240838106 0xf741c8433b8722 0x1504263433b8676) (w 0xe440168388898f 0x26be06e843e935b 0xaca4d8c4050b39 0x74c0fa49239246)) (q (w 0xe0c4d783269367 0xe0e4d2842f06ca 0x114c4dac0f50585 0x1ccc1c1894a936f) (w 0x177c294882d085e 0x6444c185d51282 0x17de23285f68707 0xe0a4a0c4370651)))) (q (q (q (w 0x60c33d43838306 0x19ee3cd87650e42 0x264a4a5c3830f2e 0x1c8433f84b307de) (w 0x1e5c037879b0eca 0x252c3d186150306 0x19fe1c187830322 0x14443cc81d30e31)) (q (w 0x1d9439081910cfe 0x1e0c03781830f36 0x60c41783830f2e 0x187c2f1467f8706) (w 0x1e5c33d87a28e33 0x10f415b467b8706 0x18241f181c70712 0x17242da882b0ac6))) (q (q (w 0x18542ef85c70fd6 0x96418b4563881e 0x11e423683f50ac6 0xe0c0c1819103d2) (w 0x60c417867b0cfe 0x24ac3cc45638706 0x158c29485170f3e 0xe0c3cb81910cfe)) (q (w 0xe0e07f87048323 0xc5a2b1c3df0b15 0x154c266455b8ab6 0x11742e1467b865e) (w 0x1c861a6837a8cff 0xaf2415c04706ad 0x764160482f83ae 0x1954328862d032e))))) (q (q (q (q (w 0xf341e484ec9297 0x124624884b29307 0x17fa4c9c4ab0c39 0xbb42fe49b98b72) (w 0x26f624684ae9377 0x178a4dfc33d038d 0x88418749c18c2e 0x55c04d430d861a)) (q (w 0x2bc11d802f0786 0xf841bb402f8152 0xc3e2a3859882af 0x166604380e50289) (w 0xb44e1c5cf11e9 0x12c47948d591aa 0x2716040814491e7 0xdca4e3c07d0651))) (q (q (w 0x272622b845507c2 0x13b24e5c5d5086e 0x204a2b9c573069a 0x135c0e349cd8926) (w 0x1240a249cf806e 0xcfc4df49d1827e 0x274e44a81c6937f 0xb7c3f349d5856a)) (q (w 0x15840df84dc93af 0x27662a388fe8ac3 0x54e27e815309fd 0x136a4edc4c509b9) (w 0x54a4eec50b098a 0x277e2e9850b098a 0x15dc1a583d307b1 0xf661b1838887a7)))) (q (q (q (w 0x12f244ac895139d 0x65415e49cf883a 0x13142e841938326 0x27861768776832b) (w 0xae415982970ed9 0x27960c1812a93c7 0x1bfa4f3c17d095d 0xc524f4c44b021e)) (q (w 0xc7c4f449eb82fa 0xd7c27e43218642 0xb140dd82b893d3 0x124c0b884ae93db) (w 0x27c63b486ff13df 0x1bfa0fec1fd09fd 0x1dfc37182f30f9a 0x1bfe4f8847308ea))) (q (q (w 0x7124f8c5d708ad 0x175c3fb49f38486 0x27d619e843e8fef 0x20fa4fbc363071d) (w 0x11f437149f9898a 0x27ee16583d68dc7 0x115a4fec2c91245 0x11524ffc45507c2)) (q (w 0xa2c4664a018baa 0x280e28b8876919b 0xa7a1dec3bd087d 0x9ac18b4a0585da) (w 0x28260e9883a940f 0x282e1b18517101d 0x28362e985110bbd 0x1142507c50b10ed))))))) (q (q (q (q (q (q (w 0x15c22a4a11885e 0xdac2294a1388a2 0x17542178a1286d7 0xf7421a8010942b) (w 0xe44407845708a6 0x203e02580550baa 0x175450bc61b0bbd 0x286e2ae84dc9433)) (q (w 0x71250ec05508ad 0x17a43ed45698ad2 0x288614485d0943f 0x207a511c367071d) (w 0x5d418a481f817e 0x289e0f78452944b 0x2f2514c1690629 0x45406a8297086e))) (q (q (w 0x28b621787f69457 0x27d21b5c11706d5 0x131426f4a2f8866 0x10bc251893c9463) (w 0xbc4442493d86d2 0x28ce08387e2910b 0x284a51ac2450ad5 0x14642f24a37886a)) (q (w 0x28ee16488089473 0x1fda51ec26d0b35 0x203c2814a3f886e 0x145c1b185d51356) (w 0x21660e98858901f 0x208a520c3ef0969 0x20c425a4a43817e 0xcf41c448318262)))) (q (q (q (w 0xd74207851f148b 0x1d8e0be8762948f 0xe42298c1e90a61 0xf741c54a4986be) (w 0x292e08b845300fa 0x136a526c37308a1 0x27cc26d4a4f8b96 0x29462e589f389be)) (q (w 0x1782529c0d7145d 0x35415a45e18c2a 0x2440a14a558376 0x2f60a480bc94af) (w 0xb020a4c2ed0629 0xdbc4a047e18fc2 0x25062eb845308aa 0xe4c1f1804d06ed))) (q (q (w 0xdc0e24a598712 0x6140b886a894b7 0x21360c1884c94bb 0x2c00880150d41) (w 0x3743194a5f8daa 0x105c00846338866 0x1b941504a61881a 0x205e24d88168dcb)) (q (w 0x4aa3b5c0f10ed5 0x40440b4a6382c6 0x1fe63fc844894cb 0xad2533c0690261) (w 0x10bc4fa4a698b9e 0x258e262896294d7 0x178a1d9c3b306f5 0x172446d4a6d8592))))) (q (q (q (q (w 0x122c3064a6f8bca 0x10cc34d4a718bd2 0x29ce0b981308d37 0x26f253ac3e306e1) (w 0xeec26d49bd82d6 0x261e2e9898694ef 0xa7a53cc1070fc1 0x122c2574a7b85d6)) (q (w 0x29fe042814494fb 0x1fa251fc115147d 0xc8c2614a81885e 0x19de19186768987) (w 0x54a500c42f1401 0x174c0ca41538ba6 0x29561628a549507 0x1a6a537c2c914dd))) (q (q (w 0x344e5469b8026 0x2a160bf8a069397 0xf4a435c22b10d5 0xe8c25443d38932) (w 0x171428244a5894a 0xa5c52a44a98a02 0x141621989808a03 0x20121e9c3f307a5)) (q (w 0x31c4a643f38352 0x1b4364494d8326 0x6c4151406d8d62 0x24560e989149303) (w 0x172447a889511b5 0xb2407485e30b8e 0x10ac07d844a912b 0xaf2543c34f14ab)))) (q (q (q (w 0x21f42774a8985a6 0xd1a545c24d10fb 0x13b226bc03709ae 0x4b2546c4c1069e) (w 0x1ed4393412d820e 0x42c14982c08e4f 0x6ce11581b2951f 0x4fa4e2c0e51389)) (q (w 0x236a548c11501aa 0x12d24e9c0e913a6 0x2a562008a9382f6 0x205a54bc8a7095d) (w 0x5ec36d4817821e 0x5bc3534a998d52 0x166a0b7ca9902ca 0x10b254cc24b049e))) (q (q (w 0xbc42ff442d88ba 0xaf402181129537 0x1d342824113857e 0x134229474d81ba) (w 0xd8c4624a9d8092 0x1f7430748c58bae 0x2a863398358953f 0x64c24a8499100d)) (q (w 0x4040b4812e9547 0x23460c988d0954b 0x75238ac1930e29 0x64c31041d58326) (w 0xe0c980028c43 0x18c2312c1930c49 0x64c31346318326 0x18b60c9862c8c4f)))))) (q (q (q (q (q (w 0x195a32ac1930ca9 0x64c32846578326 0x18ae0c9862a8ca3 0x85a326c1930c99) (w 0x64c40342178326 0x25fe0c9897e900f 0x34217dc19305f5 0x64c0cb40d18326)) (q (w 0x252e0c9894a832f 0x1bba0c9c1930dc9 0xcbc26646e588fa 0xcfc1c7432f900e) (w 0x18b432481da899b 0x2a9e23084a68c93 0x1e0c3cb89f90f31 0x258e286896293f3))) (q (q (w 0x1952554c1710629 0x8dc2d74aab8c5a 0x188431a4aad8486 0x1264309407580ea) (w 0x2abe1ff859a8c6b 0x5400580110d45 0x5cc36d4ab18f56 0x2a7409e416782ce)) (q (w 0xdcc2294173822e 0x6b414f4ab39282 0x77c1b78502956b 0x120c33c4ab78bae) (w 0x9342bf4ab98912 0x2af60d481fa9577 0x182e29e85430c15 0x270a55fc0bf1009)))) (q (q (q (w 0x3a44e882b313c6 0x14fc10381fc9387 0x16427e41fd8a82 0x150429f8ac189fe) (w 0x2b1630587c89587 0x2272563c4dd0f69 0x124c3874ac983a6 0xc3e2b8830e9597)) (q (w 0x2342566c1d303f1 0x2b3e30787d1092e 0x175450a842f1499 0x153e2a78806949b) (w 0x218a568c0f51309 0x22542f3486383a6 0x274e3f589d2912b 0x12a2569c8170e1d))) (q (q (w 0x122c53c4ad58692 0x13f40e585d70f3a 0x29e62a0853f0952 0x2a8256bc49b0e1d) (w 0x2b4c3ce4aa18c62 0x2b6623e86f295a7 0x6a43ad4adb8f92 0x2b7e0d084dc95bb)) (q (w 0x296e26e8a5b09b5 0x2b862a0853d043e 0x1982571c34509c1 0x78a572c0d501ca) (w 0x58c18b4ae780aa 0x2bae46b870e95d3 0x2b0e27f8ac303c5 0xbcc576c4750de5))))) (q (q (q (q (w 0x18643e482590626 0x14fc29e84210b56 0x88c10f8283050a 0x2bc60b8870e95df) (w 0x2bce245810f0fbd 0x96457ac8450e1d 0x2bbc57cc7ab15ef 0x2bee0b1870e95df)) (q (w 0x96457ec4f70e1d 0xb7c1768ac495ff 0x2c0612c8312958b 0x1bcc23a8af50f55) (w 0xb7c30587c905e6 0xa1457785a71602 0x2bbe12c8223043e 0x88c3da81b509b9))) (q (q (w 0x6d62a0853d044e 0xc5c161815b0e1d 0x2bd612c81cb10ae 0x188e083893b0c45) (w 0x2bd427f85d715a5 0x1bca49dc5410a7e 0xbac3e48ad388ee 0xbac56d4af585da)) (q (w 0x188c3ce4adb85da 0x38419386d506de 0xd2439780eb01b2 0x36457d86f281b3) (w 0x141c56d875b0572 0x80c2a0853f03fa 0xc4c16f83170416 0x36612c8aef1276)))) (q (q (q (w 0x17241588af50eb5 0xc4c16f80d9040e 0x2bbc12c893b0416 0x20bc40340d995f2) (w 0x17bc1d882351306 0x166c4ba85bb0b6e 0x14cc2b887db121e 0x3643de82590ee6)) (q (w 0x7f622282c281d7 0x80e1188235099d 0xa0435b816d0e1d 0x96418b80eb0f8a) (w 0x1982103c2590626 0xc12105c07b1522 0xbb4189472f88fa 0xb8417486569277))) (q (q (w 0x2bd607f870e95df 0xe4257cc42f0f39 0x189c4994afb811a 0x1ed447d8adc9603) (w 0xdf40d0832d09c6 0x26ca56ec53d03f6 0x2c0e06c87bd04b2 0x6840f68913158d)) (q (w 0x150429e8add1606 0x1e3406c87bd04b2 0x7b41a48a2683db 0x1ef457f86d515a2) (w 0x22ec38741ed81b2 0x1f242f481ed0f3a 0x14f421085ab0c32 0xa0c14287ab0a7e))))))))) (q (q (q (q (q (q (q (q (w 0x81c3a38223043e 0x74c13282bc83db 0xd5c318867284cb 0x74149844507a2) (w 0x7d4161860f007a 0x1f4456682bd04ca 0x7b41bc85e903a6 0x10842d586190f92)) (q (w 0xa1429f853d0506 0x1d1c3d58223043e 0x96406c87bd040e 0x2b320f6caf70ee6) (w 0x444477420780de 0xbcc379428386aa 0x22ee0b4870e8ce7 0x215a158c5c90561))) (q (q (w 0x74c42b48ef8902 0xa0425e87470902 0x1f1435b85a70b52 0x3ac0ae816d0f56) (w 0x9641898317108a 0x1c3c06c87bd03da 0x3ae03781fa81b3 0x1b540f6ca650e1d)) (q (w 0x9940fe88568b4f 0x16450e41fd83a6 0x244e32b869c8b53 0x137250ec1a1053d) (w 0x2b0a513c5410a7a 0x54c3d54ac38ba6 0xc1450484770f7a 0xb2c16487470eb6)))) (q (q (q (w 0x1504113853f043e 0x1f2442e860a860b 0x5d456987aa958f 0xc1436a8ad38306) (w 0xc163e4860b158e 0x2b0a563c1a90d01 0x88e2a082230a7e 0x2b843da8547158d)) (q (w 0x28cc48f879c9587 0xb1c3ad82cb0daa 0x1d1c561875a958f 0x2b1c41687469587) (w 0x14fc06c85ad0f8a 0xb2436a88bb0a7a 0x2b1c11187bd1586 0x3642d687c5060a))) (q (q (w 0x17f2182c53d0a7e 0xc142f34ac38bd2 0x2b1e40987bc860b 0x1f142a0853f02a6) (w 0x1e7456ec48b0c2a 0xc1430b87ab1242 0x9b443187b495ef 0xb243a38ae10eb6)) (q (w 0x18543e28af70596 0x185c3d581530f7a 0x218e2a0853f060a 0xc1430b8add0f55) (w 0x1d1c513819095bb 0x185c3d582c70552 0x10bc2e888630daa 0x15042a18add0f3a))))) (q (q (q (q (w 0x218e1828af70bb6 0x2b6c56ecaa90e1d 0x185c3d588630eb6 0x1f443e44863860a) (w 0x24843ce848b10c6 0x1d1c504875a95ef 0x1ef457b82cb0592 0x2bde2a0853f02a6)) (q (w 0x174c57fca1f0f79 0x2bdc3d5861b0f8a 0x2c0e43187c9060a 0x1d6c582c2ed12b5) (w 0x186c3e28b031172 0x218c3e48af70f56 0x1d445704af7860a 0x2c0c45c8af70f6a))) (q (q (w 0x26ce13689b295ef 0x1eac30d87db0f89 0x17543de879d109e 0xc142f485e50ba6) (w 0x21a2581c8630f92 0x642583c75b05da 0x1b541638747109e 0x1f242f48b0315ee)) (q (w 0xbb456e4af790c6 0x1f242648af70eb6 0x213c57c4af790c6 0x176c2a182a90ba2) (w 0x1f242f483051606 0x1ed4513854110c6 0x289c0d08b0715ee 0x218c3e48af70f6a)))) (q (q (q (w 0x1ef4136830e909f 0x1f2416382230e8e 0x186c3e28b0310c6 0xc3e182884f0f56) (w 0xc3c3ad82ed11c5 0x1f1443187c90bd2 0xc1442787ab0c36 0xb1c1118afe861f)) (q (w 0x1f1458188630f92 0xc1442787ab0c36 0x7fc27f8afe8447 0x1ed4513822315c2) (w 0x1eac30d87c5061e 0x1f2458185db109e 0x150429f830510c6 0x88e1a7895083ff))) (q (q (w 0x2932182c4811499 0x20243ce430f894e 0x1f14297878d0446 0x1ef429287b50a56) (w 0x2932111c1ff0a32 0x129e1ff83a5132a 0x176e21f80e308fd 0x2bc442584a70f39)) (q (w 0x1f1411186170f56 0x1464297878d0a56 0x1f22111c1ff0e8e 0x1ef43e28223143e) (w 0x7fc3a385190a56 0x88c48a879c8447 0x1ed428887bd11ba 0x20243e281ff0a3a)))))) (q (q (q (q (q (w 0x1ef442c8222894f 0x129c30d87ab0a22 0x1e72425c1ff0f8a 0x129c30d884b061e) (w 0xe943e285110a52 0xc62187c1ff0752 0x145c56343a98306 0x129e56581ff061e)) (q (w 0x1e341ff8acb0965 0x201a253c30f094e 0x129a2a5c54b0a92 0x20b418744a795e2) (w 0x1f22425c8bb0446 0x129c3d589c115d6 0x27140b98660909f 0x2a4437986b701c2))) (q (q (w 0xc5c0ae816302da 0x9b43e884810e1e 0x27843ad884b0daa 0x1e74111830f0f6a) (w 0x1eac4e087c9109e 0x24ac3de46f3894e 0x1ed4111830f0ba6 0x2b5c45e46f38de6)) (q (w 0xc3a387c5e90f7a 0x7fc28587bd117a 0x27043e485e90de6 0xe9418284a70f56) (w 0x7fc379850b0a46 0x7fc285870e860b 0x27043e483050f3a 0x1bcc18784a70f56)))) (q (q (q (w 0x1e740e984f2860b 0x1e342b883050baa 0x1bcc28585230f7a 0x88e111830f03fe) (w 0x6443ad8ac515b9 0x16c41f781830efa 0x14f411185dd0a7e 0x1d1c28e86d501b2)) (q (w 0xc160ff87c50a56 0xc3e2108a850d6d 0x16c43a383050f56 0x14f429f87c50a56) (w 0x7fc11185dd01b2 0x5dc43943058daa 0x87c163872e894f 0x88c2ee860b044e))) (q (q (w 0xea436a421f83fe 0x88c2ee860b05be 0x87c3a3826d03fe 0x11cc3d5421f860a) (w 0x146457f421f843e 0x87c3e4830503fe 0x9b457e86d4843f 0x87e182821f0e8e)) (q (w 0x1d1c2888a090f79 0xb243ad81ff0596 0xc4a113c223043e 0x89c3e2830584da) (w 0xb243a3875b158a 0x88c2ee821f0596 0x3e409541ff83fe 0x123c2bd860c843f))))) (q (q (q (q (w 0x7fc2fc89928447 0xea657a812e844f 0x108435b806b02fe 0x36429e853f0b5e) (w 0x15f44358aaa89e7 0x14cc48c83171272 0x184305c96d0ee6 0x22ec1d4c3a900ce)) (q (w 0x10a424a84468de7 0x1bcc3da4447869e 0x13cc28a85210f7a 0xdf2279c7c50f56) (w 0x754012891909d6 0x1d6c4ae81a103ee 0x1f9c16f82ed05e2 0x4bc09880b3017e))) (q (q (w 0x7fc3b9853312da 0x22ec36a874700de 0x18b44bf46f38daa 0xa9c45183190086) (w 0x2cc3b9853305da 0x1c3e0378131025e 0x18b4179897f0631 0x114198872f81a2)) (q (w 0x1dcc29988810702 0xc2a3bec0b300de 0x141c33881cb12fe 0x14fc22085d706b6) (w 0xd243de85410a66 0x69413181fa86b7 0x1844222879c834b 0xd6e02283c906b6)))) (q (q (q (w 0x13e43ce81050e5d 0xd6c420832d0662 0x2cc05f870f0efa 0x14cc4b6812f0262) (w 0x14243da85e90ee6 0x36418785af0f7a 0x1bc29e853f0f8a 0xf26327840886b7)) (q (w 0x1d1c37988bb06b5 0x1b5411387ab09e6 0x16bc20e861c86b7 0x36429e853f0a5a) (w 0x7fe3c681ff0bf2 0x18b40ea897f03f1 0x2cc39887730a66 0x4bc09881a50c7a))) (q (q (w 0x19430541d58982 0x1d1c4b681d500be 0x1b5445d86d50f7a 0x16bc28f85130f6a) (w 0x7fc11387ab083a 0x14f429f835b0f1a 0x1ada0eac7c501b2 0x60c0bf87ab0842)) (q (w 0x14fc18785b083ff 0x1eaa113c0d90a7a 0xfbc113830f896a 0x14f429f85b103fe) (w 0x7fc1d4422781b2 0x14543de852d0f1a 0x89c3a385210f6a 0x14fc06c85ad0b62))))))) (q (q (q (q (q (q (w 0x1b540ea87c50a7a 0x1d6c56d831483ab 0x147c0f68191044f 0x36429e853f0b5e) (w 0x1eac3c681830e8e 0x1f140ea87c90c32 0x1eac0c18a410daa 0x1f140ea87c90c32)) (q (w 0xb8c56c41ed8daa 0xfdc25a435b862a 0x26444bf82068753 0xd6c25787730a66) (w 0x60c0f687470752 0x1f2430c87ab0daa 0xa9a103c7c503aa 0x6ac3ad86270086))) (q (q (w 0x122c499895f0322 0x1dcc2998485091e 0x6ae3da80b300de 0x17bc33a897f062d) (w 0x24fc25983f10c22 0x14243da81a50356 0x1dcc29982070f7a 0x1bc1d48131025e)) (q (w 0x1b540c181ed0e8e 0x7543e486190f56 0x9458041ab8f8a 0x22041c084b3008a) (w 0xea40d585af07de 0x1bc09781310166 0x18643d5818303da 0x1dcc29e85330a7e)))) (q (q (q (w 0x1f2436a87c501b2 0x1ada022c74703aa 0x7fc3a38421140e 0x14f429f80450b62) (w 0xc3c36a87c501b2 0x1142d883ef03fe 0x1f1406c853d0a7e 0x29042d740458daa)) (q (w 0x14f429f878d0a5a 0x8c26941ab81b2 0x18f405986270662 0x13043b9812f0262) (w 0x7b63b981968167 0x7b409580c115b1 0x2cc03380610c4e 0x12bc3b985331266))) (q (q (w 0x2ce0c187c90752 0x1ed429081b5044d 0x184312865a8183 0x8b41bf827300ce) (w 0xc5449c8349055a 0x108c53c80a1062e 0x1ef428a85af07de 0x6ac1bc80c10166)) (q (w 0x14f41d2839f0a7e 0x60c0f480d90ee6 0x1f143e486190f56 0x7fc239830e8167) (w 0x11405985b107de 0x14fc3e281d50f92 0x11636a80d90a7a 0x2bb2059c5911231))))) (q (q (q (q (w 0x9b418b86d502ea 0x30602287470f56 0x36632881d10c4d 0x6ae56588ad0da9) (w 0x41431840c18182 0x2b4c18b40fb81f6 0x7562bc8650836b 0x6d63e481b50da9)) (q (w 0x215c3ee804303b5 0x24fc2b8864d0c8e 0x7a429986110c26 0x11413082690182) (w 0xafa060c7d1036a 0x10bc41980f51442 0xc4a0dac5410a86 0x60c0a441ed84d2))) (q (q (w 0x81e130865483ff 0x1eac113c4730f91 0x191a0d5c1ab061f 0x169c3ce43318c9a) (w 0x6d42eb87bc86b7 0x3042408a1f036b 0x1161ad80450356 0x1f6a060c33103b5)) (q (w 0x2bac11341ab91b2 0xd2413281b48663 0x1e743e8848108a6 0x82a0dac2270662) (w 0x1d1c162814311ce 0x114198879d036a 0x1944442857e836b 0x74431886270d3a)))) (q (q (q (w 0x17a43b9853315a2 0x93c15f82930522 0x198400c80f50586 0x82e0228117022a) (w 0x82c3a382c514fd 0x45c08a8ae50cc2 0x183c3e883d5036a 0xcc43ce82270bd2)) (q (w 0x19cc18a41b5808a 0x1140da815d0312 0xb40a24045844e 0x6d62f887da8313) (w 0xc3c105c2ed0fcd 0x1163d580450eb6 0xb0a113c5d71065 0x444313430f8396))) (q (q (w 0x188431d80ce8223 0xa0e0ec8282819f 0xc4c41d81eb053d 0x44c001863e83d7) (w 0x11457884ae8007 0xd6e1ff84ac8663 0x1121cfc185140d 0x4aa022c3311596)) (q (w 0xc4a198c1690202 0x237a0a8c31702a2 0x15542fe43a587a2 0x10862cb87c287a3) (w 0x6ce0fb81b303f1 0x12a21e8c2f107a1 0x9b449844d3912e 0x14ce00d897089e7)))))) (q (q (q (q (q (w 0x14f600d802303f5 0x130a29fc5790c25 0xd2e1a5834f0cea 0x99e133825f0ca1) (w 0xbd60d182f50549 0x136a261c10b0895 0x42c49b45418a12 0x15562b381c48a87)) (q (w 0x15021acc1d306b1 0x1141144541898a 0x276022809c8453 0xc022b3c04510c9) (w 0x1144304301808a 0x165e02288748b23 0x2a181c0450605 0x114008400b808a))) (q (q (w 0x5602280148023 0x262a2d3c0451319 0x1144bc45ad808a 0x1866022880e8c17) (w 0xfea022c04514c1 0x5434843fb8bda 0x18c628d83888bdb 0x18ee00580150d11)) (q (w 0xa7a31fc2ed0c01 0x143c51846478b76 0x2c00885ec8c9f 0xb8417486548bdb) (w 0x198617986de8cb7 0x1aa2323c6470bfd 0x512338c6db030e 0x6ec32746738116)))) (q (q (q (w 0x1ade0808a628c9f 0x2c00a8011002d 0x1bce1748ab48dab 0xc5a31dc0110c75) (w 0x15e4307470f84c2 0x1cc6119829e8e5f 0x17f430785930625 0x17f62f482ed0b27)) (q (w 0x13fa3a3c8cf09fd 0x186c2f3475b8b06 0x1a423bec52b0ee7 0x22fa3c6c08500f6) (w 0x18542f3479d8a56 0x174c51c47ab8a56 0xefc3ce856a8f6b 0x137c26e85c9048a))) (q (q (w 0x149447b82b50572 0x75c27743bf8376 0x15342a745758aea 0x1e7630b87f28a9f) (w 0x1ef62af833909c5 0x137a3e2c56f0951 0x14bc3c447c98b8a 0x72c160480f8a32)) (q (w 0x213e29285e49097 0x1f1242cc2cb0ef9 0x9d411447c58692 0x9c44d8427584f6) (w 0x218653a89aa84f7 0x177a431c18114cd 0x160425448658a46 0x136c2aa84de90d7))))) (q (q (q (q (w 0xd040e184de8aab 0x21ce02a85028683 0x1a3a034c06914e5 0x21d600a800b0022) (w 0x1592435c35f10d5 0x16044f445658672 0x225e2c285aa9103 0x1baa039c18500e5)) (q (w 0x72c3e248ad82ea 0x22ee28489da8f8b 0x2c405482530509 0x22fe316865a84a7) (w 0x20ea467c1cd1125 0x17c09748d9839a 0x2376130865a80bf 0x1ef248ac5d712c5))) (q (q (w 0x144c43547bd8a3e 0x24c61658a5690d7 0x220249bc61b139d 0x175c22d48818a26) (w 0xc7e18f8aa088b7 0xd2a1dfc2c7077d 0x14d42a743238646 0x152e29a854a8697)) (q (w 0xc8a2a7c1d71515 0x185c50143238a72 0x5fc035813092a3 0x257603e839080d7) (w 0xc7e2bb8571063d 0xa8a4afc1750255 0x60c35e4963834e 0x1854506497182fa)))) (q (q (q (w 0x215c3e2861292f3 0xc9a4bfc48b1092 0x2c195498b86ce 0xa8a4c6c011002a) (w 0x9b44bd428f851e 0x237646e83168547 0xcf42ef860509b5 0x1b7623e86dc9327)) (q (w 0x1bf246ec8dd0629 0x143441f43318662 0x11e436a49b1898a 0x22ca4e0c47d08da) (w 0xc5a0dec4c5037a 0x81e17182ef040e 0x273e17182ef0ca9 0xa8246ec62d11b9))) (q (q (w 0x2b54311428d851a 0xc3c0838a9f0ade 0x1f143fc49db820e 0xcc23e2c8830fc2) (w 0x8ac18c43319466 0x1f123f0c2e9054a 0x1afa3e2c48b020e 0xcc4362828b0e5a)) (q (w 0x122c3e9897e8663 0x4400a83248fa7 0x1fe61a283430756 0x17a4bfc1830629) (w 0x8c268405f820a 0x19243aa854b004a 0x125428785bf0522 0xafc16185430e5e)))))))) (q (q (q (q (q (q (q (w 0x1f7c4ed83d306a2 0x1f7437f84e50c46 0x1d4a011c1e9020e 0x146c3e9810588e6) (w 0x342011c0230e9e 0xb0c2a1853d03a2 0x8c39c826d02a2 0x8e37f81070eba)) (q (w 0x1932068c51513b5 0x15fc0378697034a 0xa440e6874f0eaa 0x2a7c24c85130a12) (w 0x1f7c4ed82bf0586 0x8c2c780d10e72 0xcc42728a330eb2 0x205c3834023820e))) (q (q (w 0x5460b486da81a3 0x69624a84290891 0x1b12067c6ff019d 0x15440ea43318fca) (w 0x99c1fc859d0b36 0x8c19841d58cf2 0x1afa133c0230d7e 0x9b43b14331902e)) (q (w 0x9b413886ac87a7 0x9c435c874884e3 0xedc1ef801087f3 0x10a632b897c876f) (w 0xbac268c47d0dd5 0x1546145883c8a37 0x15fe2e385c913a5 0xcf428f8a4f13e9)))) (q (q (q (w 0x35c34a459b8aba 0x43c08386be8cf3 0x1ab629485de8d2f 0x2252362c2cb0f55) (w 0x11e455847398592 0xd3c454474f88da 0xdb4283475583a6 0x3ca0f0c58703c2)) (q (w 0x5d44134587816e 0x1d76083812e8eb3 0x1c223b1c3ab0651 0x273c18a47d395e6) (w 0x1b6a413c25b0fbb 0x2bcc53e889582fa 0x5c444a497d88fa 0x9e613c8228912b))) (q (q (w 0x5ee35e817b0d49 0x274e18a81710df5 0x16e645e85b90f9d 0x51a09dc0770275) (w 0x13cc3e1414780ca 0x22f628683928f9f 0x1c4233cc0e70cf1 0x81c18a49e995e6)) (q (w 0xe4a510c675040f 0x289e19e80910a4e 0x1082085c10b0221 0xcd2088c5350a6e) (w 0x10861bf837b003e 0x18dc312842b0985 0xdec1bf801f00e2 0x1c637f834f0506))))) (q (q (q (q (w 0x28821bdc4111491 0xcf41c644c39252 0x7c26a438d8a4e 0x262c1c7401f803a) (w 0x6f40488a53067a 0x4226ac9b10332 0xe3c1ed837708f2 0xcf40488a2708da)) (q (w 0x18de00583288c4b 0x1c92494c34f0c45 0x58c35f498b88e6 0xe4c026838882c7) (w 0x25f64be80d09463 0x25f2038c59500e1 0x205c384459588e6 0x16dc22284ec92fb))) (q (q (w 0x103c20c800a888b 0x222603388889473 0x5d44af894d0fb9 0x1f6c22288128fbb) (w 0x1cc448744458ae2 0x4ba398c26905d2 0x26aa080c10102be 0x18b20afc5c90b9a)) (q (w 0x2892452c94d114a 0x289436f490f939e 0x29260e18ae29483 0x1962527c7550f09) (w 0xc5252bc2730c56 0x181c4014a618cb6 0x298e07482c91172 0xffc1368953124d)))) (q (q (q (w 0x254e17589d2924f 0x254e4a9847d0dbd 0xcce3d981a90665 0x1ece3e183ff0221) (w 0x13b20b5c16b0255 0x1e2a29cc5390a6e 0x160408e47b38f66 0x14dc29d860e823b)) (q (w 0x274e0b481488a77 0x1c4a53ac51709f9 0xb2445a4a798fca 0x3660e680d8916b) (w 0xc1253ec5451375 0x2a1645a8a7f8d5e 0x2a2e3d7861b0f95 0x22d43578a850fce))) (q (q (w 0xa7c2628ade950b 0x26ec47185450e86 0x1d2450f87450bd2 0x2a143a587410c36) (w 0xa2c35785dd0596 0x1f343894745916a 0x1ee438e8792916b 0x75c46448e38f5e)) (q (w 0x13f402c81e29193 0x5a43544a8589fe 0x92c0fd4aa182fe 0xa9e0d4806f054e) (w 0x11442e884f5098d 0x13d60028118898f 0x123e24785770c25 0x6e097801b0255)))))) (q (q (q (q (q (w 0xd560ec83551151 0x269a0d7c1af099d 0xb9455144cf84c6 0x142c27e48a985e2) (w 0x13c24d3c5d3098a 0x18f4097803f0082 0xa4401f8aaa8083 0xafc161801b025e)) (q (w 0x114201fc9390ab6 0x1142278c5c90b9e 0x16d231ec3270652 0x2aa438045b58c3a) (w 0x1fec1594aa385be 0x2ad614d82df05e6 0x137a562c2eb1551 0xbb45544ac78a16))) (q (q (w 0x16ec53e84e29597 0xbb415282a10342 0x2b4e0c8873e94fb 0x2b560cd819f0a05) (w 0x27ca56bc61b1419 0xbb441e49f38a3a 0x19bc3284ad98516 0x66c47c435786ae)) (q (w 0x17a43bd419b833e 0x142c3a388c08ef7 0x23e62ae88ba8e8f 0xada56dc76f0fcd) (w 0xbb417987170ff6 0x1f9c0cc819d05be 0x1a1e343849e95bb 0x13720cdc3630335)))) (q (q (q (w 0x180256fc19f0332 0x260c39044cb8996 0xbac3e686f88e43 0x2b7439b847d002e) (w 0x260e00780130012 0x1c9423984750611 0x1c5c07482b71546 0x6640ce821b1306)) (q (w 0x3c0048013044a 0x20fa360c6c1044b 0x1c960cf81990a3e 0xdca4c1c2f9002d) (w 0x266415b437387b6 0x124c37c4aa38e2e 0x1b040c183ff0966 0x249e03789268967))) (q (q (w 0x66e0cd83e712d1 0x66c34f84811025 0x2400984b30e3e 0x464229419b801e) (w 0xd7436081210336 0x165434c84b30e3e 0x66e00780130012 0x11e40cd846d0755)) (q (w 0x13bc41584ec8337 0x13be4bf86c08757 0x1c5c27782df056d 0x13be05f8199033a) (w 0x249414e84cb111d 0x66c39b854709de 0x13841e0856a853b 0x66410d84ef867a))))) (q (q (q (q (w 0x163c14e8729033e 0xa760cd84b30e3e 0x66410d858f09dd 0x66c259871f033e) (w 0x13842a2863e833f 0x67e0cf87288437 0x2436082a30d11 0x1d2151c00f0026)) (q (w 0xf400f827b01f2 0x1c6c0c1812b0262 0xa740cf85470d82 0x7a4259819b0e6e) (w 0xbcc551403d8546 0x1d1a03ac2df05da 0x11cc39b419b8ba6 0x9ee2518a10833f))) (q (q (w 0x664007819d00e9 0xf601e898a80eb 0x5d401e89a10e6d 0x4c00780170d82) (w 0x28a437c403d8012 0x3bc15b82df053b 0xf43608199033a 0x6662f48592807b)) (q (w 0xf436388cd0e01 0x3c00980090d82 0x6762ea8450807b 0x11442eb8a1f0d3d) (w 0x1a4401e8329064e 0x11cc34881ef08e6 0xca419384568547 0x11f434844b3807a)))) (q (q (q (w 0x175c34f85711232 0x297c36a881b0966 0x2ac40c1817102fa 0xe6c1d083a70546) (w 0x1b1a151c441007a 0x11f447d801705d6 0x13be240863c8967 0x9a401f80ff0e01)) (q (w 0xa8c18d8685062e 0xc9c4a384568b27 0x18fe240803d0652 0x1a7a259c4b30629) (w 0x120431f85d71026 0x246425986908c7f 0x297c15183250ae2 0xe9c1d0839b0b26))) (q (q (w 0x18f42eb869f007a 0x26aa151c03d0c7e 0xbe426c44b38a2e 0x2fc071801709b3) (w 0x2784345459393ea 0x164e01e83290b26 0x27d231ec5230b21 0xf4194847501e6)) (q (w 0xbe423a86d48c7f 0x164c31f868b0eee 0xe841d3839b0536 0x11cc348463f807a) (w 0x164c348463f8c7e 0xe8415183f50b2a 0x164e01e83a70736 0x1a8438bc9bd0e01))))))) (q (q (q (q (q (q (w 0x2ac415183f50b26 0xe9c1cd83a10c7e 0xe841d38875007a 0x2ac22c9c03d0736) (w 0xe8415183f5115e 0x18fe01e83a70736 0x1a8238dc2f912b5 0x11fc071863f8c7e)) (q (w 0xe9c15183f50b2a 0x1c7e01e839b0742 0xe3c293871b0d15 0x1a4400b80f30122) (w 0x10fc38f847308ea 0x21d41948327064a 0xe842c986890536 0x164e01e83a70736))) (q (q (w 0x2fc4cc86b70e01 0xc9447a843f0d42 0xfd42c986c70652 0xe9c1cd83a10546) (w 0x174c2594593807a 0x1ade16387b48967 0x1a4211bc2370479 0x11d423980171042)) (q (w 0x11d44008016847b 0xa8c1fa85950d22 0xf41d3839b0742 0x164a38dc63f0d42) (w 0xe8415183f51252 0x1c7e01e83a70736 0x1a7c32788390d15 0x1a4419285e90e3e)))) (q (q (q (w 0xe8415183f50b2a 0x1a2401e83a70736 0x193e350871b0d8e 0x11d400b81010e01) (w 0x1a84327806f0c7e 0xe6c1d082a307ea 0x4062c9803d074e 0x23d423a89830d8d)) (q (w 0xffc24184ac8c7f 0x17ac2ff863f1562 0x16543488329064a 0xe6c1d082a307ea) (w 0x4042c9803d074e 0x97c54c81f48907 0x143c16986890696 0x110c191869f0b86))) (q (q (w 0x199c0d08421069e 0x122455c859109c2 0x12b439385450a9a 0x163c41c85ff0bf6) (w 0xc9418d86850656 0xa8c1fa85950d22 0xf41d3839b0742 0x97e2c983ff0906)) (q (w 0x1b1c23a89830bfd 0xc9412f8ab111ea 0xfd42ca86910652 0xe9c1cd83a10546) (w 0x138212fc101007a 0x15142a38727143a 0xcac00b82f90c02 0xfd42ca8691064a))))) (q (q (q (q (w 0xe9c1cd83a10546 0x97e12f85bb007a 0xffc256848d0e01 0xe8415183f50b26) (w 0xc8e01e83a70736 0x97c19184751561 0xf41d3839b0742 0x97c47a86c684bf)) (q (w 0xf40808329064a 0x97e2518a128203 0x1642191c4a11425 0x39c21f442194ee) (w 0x35407286988887 0x20403b86988907 0x1ec042869880ef 0x153617986008103))) (q (q (w 0x135e1de84d7087d 0x211c41e45938572 0x9ac0b683188c03 0x1ff42978a628c7f) (w 0x129625283ec8c9f 0x199e037875d0321 0x2aba08ec3690239 0xbe415246c784da)) (q (w 0xcf4528471b8192 0xac488471f93ea 0x9b449d472981ce 0xdc01a843e8e8f) (w 0xf843fc475d885e 0x10bc4a0845708c2 0x1bc4b043e18bae 0x189c03089568eef)))) (q (q (q (w 0x20e643989aa9057 0x21ce23d846f0015 0x21d62eb83691185 0x8be11a822f0631) (w 0x26ba11ac0611141 0xebc19a488f8866 0x186c28e85e6866b 0x230e2628ac69143)) (q (w 0x137a221c33f0885 0xcf429189f50b96 0x21c45e8376924b 0x16f422748bd800a) (w 0x43c24d874b03a6 0x12ec0c4410f869e 0x204c3e04189887e 0x19043578a42889f))) (q (q (w 0x1d2a24dc47301c6 0x28343be87c11412 0x11cc25587cb1516 0x24ee53c87a28b7b) (w 0x251e23985251242 0xd1a4abc47314f1 0x17541de818913f6 0x1e8c404842f09f2)) (q (w 0x126c239894712ae 0x16f453f874a8937 0x126e239849b08ea 0x27ec3a6878d1221) (w 0x126c320875f0bc6 0x12ec3fe45bd88e6 0x23d43b583470fde 0x16f42e385c9077a)))))) (q (q (q (q (q (w 0x126c320875f077e 0xb7c189434788e6 0x2a2c13686411006 0x12ac24d875f0e72) (w 0xefe23983470e96 0xe1c05d84d711b5 0x4fc4e88145064a 0x27421c3c8f50976)) (q (w 0xe1c21983290976 0x1ca45348188870f 0xefc2f28189870e 0x1d7c32083470e72) (w 0xd1e23987370936 0x115a1c3c16d140d 0xe8c23f43bf822a 0x148c522449b8732))) (q (q (w 0x19062408ab28b7b 0x182e305835d0015 0x18f2394c37308a5 0x18f62e28471067a) (w 0x13da3a6c5d51421 0x1854356478d84da 0x244624986fc8d5b 0x1b82079c00501e5)) (q (w 0x1d7c23e891113ce 0x12f2082c75f020a 0x128c12f819d06e6 0x14ac50c43738baa) (w 0x36614880d8928f 0x13f427f80590401 0x25860b6831692af 0x17423fdc14f0ff5)))) (q (q (q (w 0x2dc05c845508d2 0xf8405d85d08173 0x10bc05c843f08ca 0x47205cc4c50bae) (w 0x157c2a040bb8bae 0x2e21f0c7f9023b 0x1843134469800e 0x175c508406180ce)) (q (w 0x1dbe3b787cc8ba3 0x2932258c4930961 0x6aa250c3a30942 0x59425741ab8ae2) (w 0x1d4c3af847d0dc2 0x5963e8875f08e6 0x131428682570a05 0x16242c585d706c6))) (q (q (w 0x21e04389c68b13 0x59648881650df9 0x2ada05dc5090175 0x27c2488c4c50a1e) (w 0xd841c6498386de 0x1dbc370438d80fe 0x1b86239875f08ea 0x1bf2474c0e711d1)) (q (w 0x265422a46e18dc2 0x594370875288ab 0x1b86243880682cb 0x1bf60d589671025) (w 0xc9a3a9c9ff154d 0x1d3450a8a01016e 0x262e0ba89a092cf 0xc5a079c00d01e5))))) (q (q (q (q (w 0xfc4bf8995845a 0x24cc25749998306 0x26be116803e9267 0x21f21f8c3f10921) (w 0x61c04d44918ae2 0x1b624dec0ab015e 0x20124e3c74b0596 0x7645180cb003a)) (q (w 0x279e36580c90dd1 0x155e31586930aad 0x27d24f8c8e30f95 0x16f42e38361101a) (w 0x16543bf45bd90ca 0x284e06e82b690cb 0x6fc26e8245056d 0x137c4598324848b))) (q (q (w 0x1a5608086949167 0x1cca459c8b30386 0x1ae40fc403d807a 0x5b4383406d80da) (w 0x136a0b6c16f0d6a 0x2ac0c741f98ff2 0x10fc23780f28e67 0x15a44614a1d8862)) (q (w 0x142c26287f903f2 0x35c07383a08ad3 0x1a54289838e9487 0x29ca289c327064a) (w 0x48c18a4a458192 0x2aec156891294c7 0x23fc1d883b29227 0x14412a81e28763)))) (q (q (q (w 0xf2028c4a907da 0x11cc3a742558e4a 0x6f628781bc8767 0x1352392c5d51171) (w 0x174c53a44d58a4e 0xc8e21a83228e9f 0x155a1dfc437077d 0x14dc21444378a6a)) (q (w 0x135626a86248853 0xa3a0cdc4c50335 0x5f4261428f8186 0x47619c811c8987) (w 0x16bc27f82511509 0x1896178803e8aaf 0x1a52209c41307d9 0x8644824a738016))) (q (q (w 0x29d62f585fe920b 0x1fc453bc7d70e15 0x3a43f187568fe3 0x1fbe49887ef01ea) (w 0xb2c32787f10f81 0x1bbc23e87c08c9f 0x1d5c18a82eb05da 0x235c385464f8c9e)) (q (w 0x193c3d383470eaf 0x17543cc82cb02ba 0x203c36887ef13f6 0x9a401f464f8f12) (w 0x45c351403f862e 0xb4c15f47ef822a 0x1e5452787a685a7 0x3c427c88c3124a)))))))))) (q (q (q (q (q (w 0x28623f8c1c3068a 0xf3c1d2480f8a3a 0xf341e588de874b 0xf362ca874a8797) (w 0xdf2039c18300e5 0x1c4a19ac37f066a 0x113c3e548c3919a 0x113e240877d0f6a)) (q (w 0x286246fc2050721 0x74c44949258a52 0x145c3dc874b0f82 0x1b62449c5230a5e) (w 0x24c63d18347020e 0x1f043d188e50b71 0x11d437b45b98f6a 0x15d43bf87c70fba))) (q (q (w 0x18f43dc84c106aa 0x1f042dc879307ae 0x1df43da86d90f96 0x24c43d1874b068e) (w 0x6741a487ec86ab 0x1df43e58571089e 0x1ee43da87c1085e 0xd542ea85e50a4a)) (q (w 0x62c339419d8e96 0xb1c461875e86ab 0x6763a5819d138e 0x1c4a1ebc28b107a) (w 0xb241a3444f94ca 0x16e622786d88aeb 0x43c38945758aea 0xf5c3dc8a0f0f82)))) (q (q (q (w 0x7a425586af0e8a 0x11d4164875f033a 0x28cc3af410f8b72 0x43c1a385750db2) (w 0xb2449d875e821f 0x224c3e543d7868e 0x4d44ff4575924a 0x11c42f6887506e6)) (q (w 0x10bc48f857508d6 0x17541a382c90ebe 0x74c248437387ae 0xd1c23a874487af) (w 0xc5a1b9c4ab06e6 0x9b423a86f702ea 0x15d61b986d9033a 0x1b622dcc9850f81))) (q (q (w 0x17b2339c373063a 0x11c447089250942 0x12ac54587cb141a 0x16f41f385968943) (w 0x107449b846b0bda 0x1e8c08787930a52 0x1f2c54584710942 0xb3425587370aea)) (q (w 0x16f60ce81e906e6 0x24bc3dc863d1195 0x234c3e587c10ae2 0xb6a31ec19d0ffe) (w 0x41414484c708d6 0x1f7c3f182bf0902 0xc2c0e987c111d6 0x1284490867304da))))) (q (q (q (w 0x43c3d185d5085e 0x7a42de863d0f26 0x4161b986d9033a 0x15d43e58a0d0b71) (w 0x67408286730976 0x43e196886e820b 0x6760378aa50e25 0x26aa16dc34509f1)) (q (w 0xa24476437186e2 0xdce3e6872d05be 0x12863b585cf0fd5 0x1c4c37b82c506e5) (w 0x131e40b871286e7 0x1bdc4e182df1169 0x45c08a86908aeb 0x16f626387a28b73))) (q (q (w 0x74c1328349136d 0x21d425187c10c7b 0x1d2c26387a3085e 0x11ac23885ed058a) (w 0x11d42ba44c78f5e 0x1aea2bac4c70f5e 0x1d2c2ba818b070e 0xc522bac7130f5e)) (q (w 0x1bdc1aa86bb02c2 0x128c1b589e305be 0x15d41b987a311f6 0x17b423a84c70e26) (w 0x3a43d7846b08e2 0x2c3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,212945635877918577219155836932),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,17593863946245),(14,29139205824517),(15,59380405968901),(17,9335092931777203462169),(23,7674566192526900969608),(24,125355601207437),(30,1966243),(31,4169441578504891342870),(32,3800484196624749502471),(34,1013429776953188487),(40,589329584920774334878307631272),(45,64987179143083960426365063),(47,391835709717291015),(48,14647043593583743614985),(52,184663529318678545),(53,40133852299281),(54,8855337958878606598182),(56,2292187139034410029662307229040656),(57,79792683087193140900184068),(58,10939768893),(59,7895895594564756512854),(64,7895967656007152246870),(65,1044947826981871749),(67,7785431311701242953865),(76,7379454324941129851014),(78,4422080338314117699579800034803847),(89,68727060930641),(90,10404368998033204142103),(92,69823915677937120580886660),(93,1085494519158989007),(94,66196437058138960729112723),(96,262474118076930293647676858374),(103,1033125766064871882756),(104,15033172055),(108,262463237486290336104581316612),(117,328789163828871193),(121,810733705035423879),(125,15089828501747556081668),(128,80273342496881),(130,138555177050236),(133,1787976885251268612),(135,887264658506293289),(136,16107003984),(137,10256777042040268718098),(141,14362542231),(142,1085494519158907081),(143,963869838073323654),(150,47830433693704),(157,55616491349509745386070151),(163,184665178854596613),(164,8389042208),(168,85764121788441),(169,9187550532977523703905),(171,1035950524204638342),(175,8560329690578819547270),(176,1135006622168350816),(177,83565098541080),(178,1474612),(179,85764121763857),(181,436866207963070484),(182,123155772473377),(183,85771571437601),(185,8191322730618124664967),(189,5756068777312087449624),(196,636371608423541608464986087572),(200,8412530502476195242009),(201,2150098844208105591415719610859524),(202,9224480049372071608498),(203,1787965337627713540),(204,8389533756),(205,9187559539626887987366),(206,9297717507337063047193),(207,15100829820),(210,6107619350),(213,7584145478),(215,486444291670253573),(217,88255274414892394825711620),(218,7584145467),(222,127008962322565),(226,810742502202318980),(227,1026915284316102788),(228,1026919682631049348),(231,508963389318750249),(234,8032114009534794968867087099314217),(237,10847144907794660253702),(240,9076838540037728886919),(241,95668787273862),(242,126455515512999),(243,126455515504774),(245,32988906012713),(246,7583793197),(247,1826941),(248,436900846203641888),(249,328785314934104086),(252,8707908163813708087502),(254,6912925737),(255,68725986730009),(256,101716705206406),(257,55531914371117),(259,1819516378978451485),(260,6936791021115222950025),(261,1024053),(267,1806001728584532012),(269,8449626707037906772021),(271,17593863929875),(273,67077122302031),(274,1335449),(275,127008492937366),(276,102266259734690),(279,7315234848),(282,40134322102279),(283,1031448572636569773),(286,1013390189500858421),(290,70126147164347284642439316),(297,594274089346039146732810502280),(298,15369576611),(301,3154452512),(302,138546787393631),(303,9076811512392852299911),(306,6912786473),(307,1139537711398584407),(312,92368641335345),(314,837766848812695697),(316,8892168410377017901201),(317,1108009217821368518),(321,6912925703),(326,32989308690452),(327,29139474259987),(332,102266662445202),(334,10939236377),(337,968354193227153521),(339,3726571094802340061209),(341,47833453846550),(342,401455),(344,1112492474403037348),(361,4094124054),(365,125908510998661),(378,238715522013962260),(381,307041168527758110209454997532),(384,851279847053607069),(385,1139514621721690274),(386,7583793193),(387,138551150149788),(389,328789163828887577),(390,191),(391,1368086),(397,80273342496835),(398,138546786803735),(399,34156249905595844747378692),(400,712771),(401,1108009218089869447),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,147019596829555599771721415410340885545004),(408,10201260056),(409,125351506649129),(410,11953940559863398596612),(413,594281344819665938696702656648),(416,8560320698774204096645),(419,1121520014622662780),(421,309519165997544756919495245870),(426,8301863588419735814289),(427,2150148367250544283765036835766278),(428,98530332314965985013850118),(429,62128917299273),(437,999917328669024391),(440,4990047236500344315688311944708230),(442,1035945575462789254),(443,1035945575865442438),(445,8560329695528098078856),(449,117653515739159),(451,2751717393),(454,8449545648294411444359),(459,15053020595190753755202),(461,923326993851793540),(463,6509895697),(464,932334193106534532),(466,8389255239),(467,986377388634980484),(468,53331481927712),(469,98531513046213137300832328),(472,68724644716614),(473,16980230240),(475,1076480171736342663),(478,14094540948),(479,1108003719121936531),(484,2271892347914856037619194541916176),(485,8389271631),(486,92367298945064),(488,68727664844845),(489,508960087763918877),(491,7584145449),(492,8560329699926614810820),(496,8892371100950639263949),(504,436892599463444511),(505,55528894308372),(506,981902380337037398),(508,131952670801969),(509,68726054076475),(510,53331481591825),(513,563012082606874641),(515,680083678659084313),(521,72846562295392469364818062),(525,8389492827),(528,76171182117838041390915780),(532,33854018585804027250196524),(534,1801492083522560018),(539,37480832969673354212917292),(545,115462211051653),(546,62129319895063),(547,56630956449865),(550,463918595274170393),(551,138546787311641),(553,122060220711062),(554,74356870952089780981727264),(556,1013428127551529110),(557,70126220933327874010955926),(564,8523427206779433664659),(577,7896021699202881994838),(583,7584096335),(584,7584145446),(589,138553499181212),(592,905324692319314053),(594,71939351372300141133873294),(595,508960089105997849),(596,1071984270166769830),(600,53331682918431),(601,75264155684696749931561094),(609,34156065550755547723612189),(613,563005483389517861),(614,1044945627757215877),(615,68722496970784),(616,139103254085660),(617,1044962120431878238),(618,76473118411317472434397337),(619,1049454175321366676),(620,68723033743380),(631,74356870735914802328141919),(632,122060220711091),(633,7584178217),(634,83573018345605),(635,3221479449),(636,14430011540),(637,562979093835128857),(640,1031423831812808851),(642,125357748822163),(649,69822882403525879189782660),(653,1139533857469997109),(664,9150634525732254580777),(665,22542538678277),(668,7181492294),(669,107),(670,26391030702085),(671,7584071727),(672,1085497268072390852),(673,712723),(677,279807395833728110513388732462),(678,8389492765),(679,6912614447),(680,55529364168745),(682,626467786025566774630070681732),(683,4990069521537040652818874308886696),(684,13429734148748914294828),(685,3154378774),(688,8892375604550803300525),(689,131957436063918),(690,9335097462319832735945),(691,76171182117838041390874757),(692,5050891988826462662457761843183748),(693,1135039063399170220),(694,1135037413527748780),(697,508963389319012425),(703,74659581981825655412949145),(707,6641530511650326749316),(708,8855513641600037798089),(709,131957436039342),(710,131407076245678),(712,76171182117838041390874820),(713,70427677525886399354937492),(714,2072663),(715,633901471333153050184327495884),(716,7416419879479216906373),(717,1139543212245459092),(723,8412697197792869286036),(724,1108003719927357575),(726,8412697195593711812805),(730,623996742093041386156436619440),(732,9298127371192272715900),(734,16913186940),(744,127008492937414),(749,76170591758966841065111705),(752,9335174032860353724600),(758,1135026966690889852),(763,16913490106),(766,8389533749),(768,563005482785480745),(773,8043748802220925706402),(780,9187519004480523280552),(784,1751936540138848260),(785,5839044633),(786,37782842869971900793298966),(787,1787965337157812228),(788,9076816018191838306482),(789,1751958533056086060),(790,1823994134176776196),(791,3318039),(792,8523332621290513662121),(793,99516138307731),(794,7382687823),(795,65894242622850079749456006),(796,3318025),(797,981897982156013608),(798,122060219932713),(799,32988100550673),(800,532376483951850966704941203551),(801,3350811),(803,68723503702052),(804,252559716987521837668862312452),(805,3350823),(806,1769972931565568044),(807,9187514469537230159896),(808,1783483730447679532),(809,14499618272979467206722),(810,1819512527466643500),(811,1842030525603495980),(813,1819512527668027438),(815,16978788380),(816,756690507694317608),(817,1024059),(818,1024107),(819,68915449876277844597014553),(820,3318085),(823,3252551),(824,725163654659670032),(826,14942340130748496445506),(827,224307217989731),(828,1080948033208762480),(829,563005485335814217),(830,3318097),(831,549493036985049138),(832,59380540940324),(833,3318111),(834,80273342496875),(835,2150173131189928875084353894891550),(836,756685010740740136),(837,1026900988382969956),(839,900800198816596040),(840,1134987379439861884),(842,131951194325124),(843,10201260055),(844,963850593599782998),(845,905324692319305875),(847,1035908187637710950),(848,684627416702812184),(849,1008886589873487968),(853,657604719426961424),(854,1139547611433148617),(855,138548934582325),(856,900799093062967305),(859,136904701288617),(860,131951059410985),(864,1335320),(866,1139547611097014425),(867,508967237542551593),(874,981897982155915292),(878,16979877916),(880,17614238573113873849913672600012554271),(881,16979091484),(882,139103656787996),(889,55528894382125),(894,118207567241319),(895,67),(896,80273342496798),(903,7583686688),(906,2150098844208105591415721020260358),(907,5387052824447534424089),(908,9298280544712867446968),(909,562979092895604761),(910,1085493419378811016),(911,70126147051756743531069572),(912,463924642991120452),(914,1121523864993964185),(915,1026940575633997924),(916,69521425950598736859283590),(919,8188207151),(920,508963386298875949),(921,554660008236449403129098764424),(922,1116972980930379896),(924,1153058405952585881),(925,828761848245551251),(931,68727060471849),(934,136904097587398),(935,9187550532427432140998),(936,1121531562716111001),(937,9076807013191607009430),(938,463918595274252313),(939,126452226637911),(940,29139004497928),(941,74357830281905344559308966),(942,14429757573),(945,65894242622850078675615876),(947,8892344063958369771656),(950,108312969494662),(951,810733703222517789),(952,8388861981),(953,1121528813937500344),(954,3557023773),(955,463910896545333273),(956,59380540940356),(957,1958013),(958,1121528813467402409),(960,62128917127193),(966,62125158686745),(974,9335174021312796885161),(981,1139547611097137321),(985,131954817982561),(986,136904701313193),(990,1085493418036633764),(994,1044962113653235737),(996,1112516666678870180),(998,4026785821),(999,16107003945),(1000,1024094),(1001,125351037247575),(1002,463922444504735766),(1003,8389402655),(1004,1071984270166614182),(1005,8188207207),(1007,770070),(1008,29140078297108),(1009,434198),(1010,5838905375),(1011,1024060),(1012,115462211010693),(1013,115462211281029),(1015,8265109703064537825376),(1016,616563358832248884098415009817),(1017,1153058407294894249),(1018,8707894651363880632489),(1019,1040449725517078678),(1020,125908712800453),(1021,86321931657268),(1022,1153058407294869673),(1024,68723033743385),(1025,1112492474403037332),(1026,3557064724),(1027,262470492037476332793191841836),(1028,140754200223928),(1029,103366442524819),(1030,896315842521899142),(1031,1121528813736173783),(1032,794715),(1033,7584145502),(1034,6510272592),(1035,712735),(1036,968358042658701342),(1037,689133764974657566),(1038,29140413816852),(1039,9999654941),(1040,8389042205),(1041,4026966036),(1042,3557007385),(1043,1819512526325678109),(1044,62126433837088),(1045,982946456523914255214187790340),(1046,7583637536),(1047,6912622639),(1048,70125114011524978798960660),(1049,135254830145686),(1050,85772108537880),(1051,1153058409375146137),(1052,74357498236005667501834391),(1053,434214),(1054,454896551270432809),(1055,1044961022799585444),(1056,328801260268757017),(1057,68722698199065),(1058,6509953055),(1059,8389099571),(1060,53332153090118),(1061,11207589910),(1062,10201341985),(1063,1121531562514907305),(1064,9187586561771119640728),(1065,1080947479962525720),(1066,770099),(1067,770086),(1068,1121528813467279513),(1069,83571273113624),(1070,1548320),(1071,1026936177184374916),(1072,4990064567963310287404148496597126),(1073,436871705521192977),(1074,8322211907),(1075,508960089106333764),(1076,4026966052),(1077,1085494517682479270),(1078,62129655382057),(1080,8560226109437798129797),(1081,13825712261),(1082,1040455223410835663),(1083,140754200363239),(1084,328785314934104084),(1085,563012079385387040),(1086,7382818854),(1087,64684910555966184312061977),(1088,9076883578784056991945),(1089,53332152991769),(1090,68727664943149),(1091,8854941611871002894344),(1092,454903699236659205),(1093,68727664648261),(1094,53331682861073),(1095,13154820243),(1096,109959552180296),(1098,10469777441),(1099,77380144848956864553672879),(1100,756683907134595081),(1101,9335097462319832473764),(1102,2550390809),(1103,14966071328),(1104,1121528813736173752),(1105,238708374114467845),(1106,1002753497152480338513062150150),(1107,14362091615),(1108,309517049860838085356178350126),(1109,3726571094801937383449),(1110,1008892084880678937),(1111,6510272537),(1112,1024029),(1113,594281345004146879235148103814),(1115,8389402711),(1116,1121531562716209305),(1117,1085497268072390820),(1118,4645201700444790253693602452676741),(1119,262463237855265752722788368388),(1120,1121523316177813670),(1121,138546787033113),(1122,1040455223679312073),(1123,135254360244374),(1124,60480052568111),(1125,1121531562515046584),(1126,3557023769),(1127,508962286787223593),(1128,33551491928950896100589612),(1129,136904701452472),(1130,6789217058628868055173),(1131,8389320735),(1132,3557154857),(1133,828761849185206425),(1134,279806487847924655903637291012),(1135,70125372288515544475574439),(1137,76171218578922891765350472),(1139,828750302635278469),(1140,115458989695109),(1141,136904701681848),(1142,846777897163571353),(1143,1826854),(1144,109408319979558),(1145,9076843046387410083975),(1146,115461875736729),(1147,1022418282630906004),(1148,1139543212379906212),(1149,118210654806169),(1150,1067447680156934276),(1151,1024108),(1152,8892371100950437871782),(1153,463918595878494230),(1154,138551150108828),(1155,8449437547608159715461),(1156,62129319837744),(1157,8560329696077853819015),(1158,14362534021),(1159,1819512526661197849),(1160,1040457422433755271),(1161,277332120402588641210264854572),(1162,1071983720276877513),(1163,56631627382820),(1164,1024110),(1165,1135033560404377661),(1166,1135017067729715261),(1167,140754200363223),(1168,136904768676024),(1169,846777897163571333),(1171,4169419077551936315417),(1172,56630687899673),(1173,62129320009769),(1174,123314603042287727034376258),(1175,60480052568105),(1177,14610298741269880913952),(1178,6510305312),(1179,9187564039927510933664),(1180,204819),(1182,127008694264015),(1183,770107),(1184,8523395679379461947524),(1185,7382769695),(1186,7674777890300112208007),(1187,1121528813467656361),(1188,1826967),(1189,17614360195764927892965315670062546948),(1190,14942159953224739758086),(1191,62129319985222),(1192,1139547610426384585),(1193,1139503071211462696),(1194,8187682863),(1195,74357719601440902302081201),(1196,81915763957768),(1197,68727060865084),(1198,8560226109437932413063),(1199,15944596504596),(1200,3221479441),(1201,238718270792957957),(1202,72846340826363998915141768),(1203,9187478466033005797508),(1204,127008492937417),(1205,968382778045628439),(1206,8389091360),(1207,22542136057863),(1208,85772108308513),(1209,8188076111),(1210,901179),(1211,9298167939327006572692),(1212,139104932995303),(1213,6509953049),(1214,15301640279),(1215,6510051353),(1216,454892702778163205),(1217,1040449725516660871),(1219,136905372786872),(1220,6509821983),(1221,8388845593),(1222,124809201172684),(1223,8389607453),(1224,14942340134597927993410),(1225,76473745677187069708615881),(1226,4094009376),(1227,950362887817699476),(1228,477434891244609558),(1229,99515801780252),(1230,1080949675227611164),(1231,16911679517),(1232,8388870173),(1233,6509813785),(1234,118210990350469),(1235,1121527164602982598),(1236,8560226109437932347527),(1237,74357498236005667501834374),(1238,1044949476249747589),(1239,32038969464751920242696214),(1240,127008962584740),(1241,62129319518244),(1242,1237030),(1244,8389287996),(1245,68727664902197),(1246,4219246330294658315468693994274948),(1247,905331838540906661),(1248,16980230172),(1249,846777897163423897),(1250,6789217058628868120709),(1251,9298280511169976664088),(1252,74357424376962982666748038),(1253,9187514494832574906515),(1254,62129319976991),(1255,1819512527667970077),(1256,828750302635262087),(1257,68723033759769),(1258,68915560935102388437680260),(1259,1548413),(1260,8389533797),(1261,127558851682329),(1262,1121526065091354820),(1263,1121527164602982497),(1264,563012082606710825),(1265,7268863942938726662278),(1266,53327991848980),(1267,7895909108658213396501),(1268,131948912320599),(1269,6510051357),(1270,8449455562006065258644),(1271,794655),(1272,76167344708617620161298504),(1273,616566985794377865346520776836),(1274,125908175888532),(1275,8560329699926145007752),(1276,70125593482758460514418760),(1278,9187325324955051303045),(1279,1108003719927685270),(1280,136904097587350),(1281,140754200355017),(1282,68723033915428),(1283,2751725585),(1284,6912647209),(1285,9187518998432538239112),(1286,140754200436967),(1287,140754200355045),(1288,135254830145734),(1289,846776247694688403),(1290,136904097587335),(1291,1121531563320606945),(1293,9335137996365948010660),(1294,986396082614501511),(1295,8389533799),(1296,279806488733480985624857280541),(1297,8560329692229227577479),(1298,4026769433),(1299,1031438677367398553),(1300,4026785817),(1301,968373436022988947),(1302,127008023060630),(1303,125907571474579),(1304,1044949476249731207),(1305,5838905369),(1306,1135039063399170237),(1307,1108007568822427783),(1308,1085487370991116421),(1309,1153058408234393753),(1310,62129789599785),(1311,1040449724912705683),(1312,756690503332069401),(1313,932334193576419462),(1314,238706724847099912),(1315,1085493418707771593),(1316,1062975421308903557),(1317,64987400661665223802036359),(1318,9187514498681872695496),(1320,70126147096801536703266948),(1321,125907571515539),(1322,47833453633555),(1323,277330607474187983474303238160),(1324,72241878047169870420320452),(1325,71335183677961894102401192),(1326,9664471073),(1327,981897982155882520),(1328,1819512527131099168),(1329,32987026743317),(1331,184665178586120209),(1332,950360688592978068),(1333,125908511432852),(1334,1153058410314768537),(1335,1121523862712123545),(1336,68726859505751),(1337,8855419053362740609158),(1338,8389353532),(1339,126452226637921),(1341,29140413874205),(1342,8560320682276428357652),(1344,118210990080133),(1345,9224493560170953719986),(1346,74357719601440902301991080),(1347,463918595274121235),(1348,4094124070),(1350,495452590638293065),(1351,5838782483),(1352,7932928713543084351635),(1353,53331682893841),(1354,53331213131793),(1355,14362091552),(1357,8389607469),(1358,122060220211335),(1359,901142),(1360,9663946777),(1363,15034212558),(1364,6510051359),(1365,262463237744553761983627837444),(1366,8892402627796626940069),(1367,508967237542551600),(1368,1008926177124515936),(1370,6789217068524472606781),(1373,13503521126143398363185),(1374,454892702644117512),(1375,9999654948),(1376,9076870068535266394247),(1377,8389492796),(1378,53329870970909),(1380,56627600547865),(1381,68725986730015),(1382,56628070391816),(1383,309521885859214903958233776159),(1384,10134282281),(1385,68916667739741308687400985),(1386,1108013067185733795),(1387,136905372786913),(1388,68726255165481),(1389,12080873597),(1391,129757943210147),(1395,95668787273879),(1396,3221479453),(1399,1842030525804879918),(1405,8560226109437932413073),(1410,68727060865077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689646,get4 s2689646 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689646 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5840b8825d095d 0xac53441618e26 0x87a12ec0e911d2 0x51c413862d129a) (w 0x123c261414782ea 0x1964098806304e6 0x273c315862d129a 0x3e418b8811055a)) (q (w 0x266417182ef0206 0x22fa031c18312fe 0x18a10fc6ff003a 0xc744cc4063828e) (w 0x18a0a3c6ff0f8e 0x18e37f89990206 0x12d218eca2d0dcd 0x192c34e8abb125a))) (q (q (w 0x2a244ba897303b6 0x8b440882fb05aa 0x1bfc4cc8103043e 0x25fc49c8317055a) (w 0x76e27280630306 0x25cc489834b0bf5 0x76c2f4891905ca 0x204415686ff09ca)) (q (w 0x25fc0c18317045a 0x266407f870a83b7 0x15b20edc1db0dfe 0x26a210fc247078a) (w 0x145c1ec42d586ce 0xf162888a1686e7 0x9e2155c2ab057d 0x2241c9427984fe)))) (q (q (q (w 0xf6601484f884ff 0x172c528802b107d 0x131e179895a8987 0x15d62e989870e31) (w 0x23f22fdc47515b5 0x5a4312464b848e 0x79a312ca2901fe 0x41c16146598096)) (q (w 0x3fc0b4803e8ce7 0x1c6656487988d3b 0x1ca276c3cf09d9 0x21b40e8801f07fe) (w 0x6a418b81f503f6 0xa2c41e865b0c72 0x7e467879b04da 0x2abc2bb88110a95))) (q (q (w 0x196c31c82e100e6 0x7ec467828b107a 0x6a413681f503a2 0x1cc000811280e7) (w 0x196c317876502e2 0x233c3cd828b107a 0x61368317003e 0x4200fc0f91295)) (q (w 0x24ca039c32304be 0x189c0ea41138752 0x1314284856083ab 0x17c414882d683f7) (w 0x31c0cb81f284bf 0x31e0bb811310f2 0x260a089c3dd0e4d 0x4cc46a4197822e))))) (q (q (q (q (w 0x36614980d88267 0x1fa2149c73902c9 0xd44f940ed81da 0x14a419e89f5107e) (w 0xc8e466870a85af 0x1e240e9889d0e05 0x18be07f816a8be3 0x1e7c31cc8d70e21)) (q (w 0x19e454086948e5b 0xe2233cc117022a 0x278c27c473986c2 0x1d7e1e0856c8e8b) (w 0x1dae1ae84a307d9 0x9ea3eec2f91585 0x8642b6427b86ba 0x1f762a287dc8adb))) (q (q (w 0xbdc56182330549 0xbde0b086d88467 0x1e623f6c0290741 0x16543ca47ff8b2a) (w 0x20fe2ca8796907b 0x260a436c61f141d 0x296a1b7c36f1072 0x298241cc58b0432)) (q (w 0x1c12437c62d04b6 0x2b2c35f48939596 0xd141e089dc916b 0x159e28584c50ace) (w 0x1db2467c4ab10d9 0x16ec4dd48d58172 0x239646b86be91c3 0x2a0a474c1050f5d)))) (q (q (q (w 0x402231c5f508c6 0x45c09b838f067e 0x145c5168363147e 0x115c09b833a8203) (w 0x18641b185cb08a2 0x3a40c4433b8ba6 0x195e17886568beb 0x592203c40708a9)) (q (w 0x249c37344558322 0x1fda47ec5470a9a 0xcfc43849138b96 0x16ba438c2d50d46) (w 0x8040f1856d8ada 0x16041b484a88b5f 0xe442d08562924b 0x230425982570096))) (q (q (w 0xee43184257898a 0xa5c5094563866e 0x249e1e981648c63 0x169a496c2ed1045) (w 0x199a498c46b10ea 0x212c25446678306 0x24ee439885e9267 0x1afa1dbc3b70721)) (q (w 0x11f435e494d9552 0x25360b2894d05d6 0xb2c4a688b5138d 0x22d60f482c702ca) (w 0x23a44a6c20b02c9 0x22d436685df0c2e 0x14642e982cb058e 0x72c22d47b58f6a)))))) (q (q (q (q (q (w 0x116e3f1883b01ea 0x1af245ac1170d29 0x1b6418982f308ea 0x2b5c36b826d08e6) (w 0xb0a4c2c7b50d86 0x36637f82bf01b2 0xa4a4c2c9850d99 0x187c3da898505da)) (q (w 0x177a4c3c5f90b1e 0x261c4ad87a50a16 0x17e42e9858f0c3e 0x7ae14581ea92b7) (w 0x26142e988b902ca 0x1eb428887b50e82 0xb242ba495b92b6 0x17e44ad82ed02ca))) (q (q (w 0x146c0b24575930a 0xa244fe451b9172 0x1fbc3f182bf02ca 0x80c19747ef81ea) (w 0x17bc2bc85770a96 0x24fc30886130b6e 0x1e143d28a010902 0x1ea437f85170a16)) (q (w 0x1e5428d82df0fde 0x25e43d685d30b2a 0x25e43d6826d0626 0x1ed42ba88e90e82) (w 0xbb40f54203930a 0x80c23988e9065f 0x146c1e287488a37 0xf163da82030ba6)))) (q (q (q (w 0x29b228dc8b51281 0xb242bac8b90bea 0x80c2e983c502ca 0x15d21e2c6c1130a) (w 0x261410186c10ba6 0x2c143a387428aeb 0xf14475857502ca 0x1ed4101847311d2)) (q (w 0x23a4164894c878b 0x26141018473078a 0xf163a281648407 0x146e28d81151281) (w 0x282c2e5813708ad 0x4de2e9861906c6 0xd7c435895d0b5d 0x80a2bac581081e))) (q (q (w 0x1b2a258c6bf0962 0xf8452f45af8662 0x17d6479890a87c3 0x16bc3a2c5d31171) (w 0xcbc37d47478a16 0x1d1c3f7c1651596 0x22d64be82030f6a 0x1d1e45a87470f2d)) (q (w 0x1cfc3a3832f02c9 0x1cfa3a3c7b5116a 0x80c0b887b5105a 0x1d162888744916b) (w 0x1e7c3a28ad902c9 0x1cfc3a385af116a 0x5922d7c7050f6a 0x5240b2474581d2))))) (q (q (q (q (w 0x16bc45b82028293 0x27144e882a28b5f 0x3861648a9101c2 0x5944f0886d0e11) (w 0x1bec36d8a5d01c2 0x12ac3da86bf0e22 0x5f40ae85af0bf2 0x21ec37d40e18406)) (q (w 0x187c51d42a38f6a 0x1c4415181650e8f 0x16bc2fc82030956 0xc3a070c6bf01c2) (w 0xa8e22b84a901ea 0x80c07081710291 0x17e43a385ae8293 0x5243a3c2030956))) (q (q (w 0x52441686c28293 0x38410181710f6a 0x526489861881c3 0x21ee10185f9119d) (w 0x1edc56c874702c9 0x38436b874910f6 0x15b457340e18f6a 0x10544ff85a90402)) (q (w 0x11bc52f8581124a 0x1af435280ef077a 0x10bc2f4898f073e 0x174c39286c30bca) (w 0x16bc10185f90f6a 0x1fbc26480e10a22 0x1fba100c2030f6a 0x16bc10187b50e4a)))) (q (q (q (w 0xf822b6c0e10a22 0x160c11482950c52 0x277c05d81650ac2 0x1b0c367832f098a) (w 0x1ed436085d30ada 0x38428885af0406 0x185442940e18402 0x1b0c36786d9141e)) (q (w 0x80607087b50406 0x1c0c2b786c70405 0xcbe101826d108a 0x1ed419789430df5) (w 0x226a197c56f0406 0x1ae405589bd0482 0x2114388424184b2 0x26ac02580050482))) (q (q (w 0x1edc262850b1182 0xf7c19787cb0e92 0x174c2c083eb07c6 0x80410180e10f6a) (w 0x211438442418732 0x25e43db826d04b3 0x9044ef87b90e86 0x90610180e10f6a)) (q (w 0x3843dc84790e4d 0xf042ed432f8482 0x1fe40fc842f0c0a 0x142c26282030956) (w 0x25e441c43e1941e 0x9041f0820087d7 0x22e42b443e1865e 0xf841b880050022))))))) (q (q (q (q (q (q (w 0x90410087b50ba6 0x906197850b098a 0x13142e988b907d5 0x264c2f6432f8a16) (w 0x159408e861e87c3 0x283c12b83e307c2 0x1ed42e984c513be 0x145c07082030956)) (q (w 0xf843e9820287c3 0x44c22843e38482 0x4dc19d85cb15f6 0xf8c3cb861906c6) (w 0xf843dc897911a6 0x1ed42e982410a2e 0x80407082030956 0x9b412c82028227))) (q (q (w 0x3843dc89790f6e 0x164209bc7b50e86 0xcf4218899305ae 0x1ed42e988b9073a) (w 0x142c26281130402 0xa645414241826e 0x17cc2c584310442 0x22e42de83a312f2)) (q (w 0x80c4ef820101c2 0x142c1208371001a 0x44c1d18137098a 0xcba006c5d30f6a) (w 0x277c08983a30c0a 0x80450787b50406 0xdc46a4201826e 0x187c2cf84dd13ba)))) (q (q (q (w 0x10d4507836f0402 0x131428589df001a 0x1ed42e98113026e 0x3636082030956) (w 0x80c2b789430e25 0x34c05e411381c2 0x260c4ff86910bda 0x43c27c40bd8b72)) (q (w 0x172c25f80bd01be 0x174c08981530b9a 0xa2c53d86f70a22 0x340b081650352) (w 0x38410187b50e96 0x1324217893a817b 0x6a41458a7b0dee 0x3843da874b001a))) (q (q (w 0x1bdc07180bd0732 0x5940d4828b14f6 0x384006874b02c2 0x2f607085bd0f6a) (w 0x1f2c13688450e25 0x1ed4070874b017a 0x25243a640bd8406 0x11b42d6836913fe)) (q (w 0x174c21784f908f2 0x34e05e800d0992 0x39c06b81970d29 0x2f44bc80d3085e) (w 0x1e7c49386e881a7 0x165407180e90e7e 0x2f44bc82030f6a 0x11f437440d781a6))))) (q (q (q (q (w 0x164c2e788ec81bf 0x59416f88b90592 0x1e7c13680010626 0x34c06b85950e7e) (w 0x80c2e980bd12f2 0x27fa05ec00d0f6a 0x11f44b840d38232 0x25c425840d7905a)) (q (w 0x25e436b83ff08fa 0x1b2410180e10db2 0x35c36b40bd817a 0x1ab43da82030d86) (w 0x1e7a06bc0bd0ba6 0x2702000c73f0002 0x80c0b7808d06f6 0x11f406b80bd0a2e))) (q (q (w 0x59410183d3105a 0x2f428b80d71172 0x1ed410189530ba6 0x145c06b88b902ca) (w 0x80c4f485d3017a 0x2362e980bd0d5a 0x40a481010cf1 0x35c45c8165011a)) (q (w 0x3410187b50d5a 0x2f42e985170bca 0x11ec2ba85ec8003 0x132453d86f708de) (w 0x2f42e985170bca 0x5840b281a90516 0x43a5800d0db2 0x430f80e10f6a)))) (q (q (q (w 0x2f410184ab1406 0x145c12b89a68003 0x2360838382801b 0x4205ec3f9062d) (w 0x5206bc47108d6 0x2b5c06b869508d6 0x35e0b287eb08e2 0x12a41f6809f03c5)) (q (w 0x48404984b70ef6 0x41450186b70002 0x145c206839112a2 0x1dec25440e186be) (w 0xd7c1c880e10096 0x4143f580d7081a 0x12e0b2851712a2 0x105c20680450c6d))) (q (q (w 0x11c41af800a81af 0x35c2fa83290966 0x12c2e584310866 0x1adc2e98ad7007a) (w 0xc62025c51702ca 0x221c3cf40e184e2 0xb7c55080e10f5a 0xe4c02e802b056e)) (q (w 0xd7c00580830772 0x1adc00083290966 0x10c42e585cf0a2e 0x10e421d8433085e) (w 0x23cc1c74083807a 0x2c3b140e186ce 0x40c18a9681d3 0x23a445886ea8203)))))) (q (q (q (q (q (w 0x11ec080c101021f 0x20c1af897901d2 0x10cc21c80e10966 0x1adc2e58431085e) (w 0x1a62041c5d30a2e 0x223c070c6a31106 0xd2407041138692 0x4090811a81c3)) (q (w 0x38400a84670c66 0xd8c1b38113066e 0x20c3f5800106be 0x11b4237810e8227) (w 0x5d441687ac8237 0x424d86eb0d5a 0x1adc3a0811b002a 0x4de44783370ba6))) (q (q (w 0x16043188aad137d 0x1f9c30f82df081e 0x23a435b85171406 0x5409b847d111e) (w 0x4de44783370236 0x118400a83e70545 0x40c8873f12d2 0xcdc2e985170d6e)) (q (w 0x1d2a0a9c88f067a 0xbcc4ce41e38cc2 0x4dc3e281528403 0x44c04185170002) (w 0x145c3e28000826f 0x12a41db89f682a7 0x25a42d4804908c2 0x64439f86890292)))) (q (q (q (w 0x280c35b8001001a 0x54c28b85d30fd6 0x12c09b81130106 0x1044558400d82ca) (w 0x1ad4237847b10e2 0x44e0ba817f0dd6 0x44208840f0179 0x281c35a41498772)) (q (w 0x1d0428b814905aa 0x3435181130236 0x404187eb026e 0x12c0b285170d6e) (w 0x12e0c18000801b 0x1d2a041c94912d1 0x1d0c3a486df098e 0x217c2e789d48227))) (q (q (w 0x4de06887948237 0x141a05ec09d0179 0x17a4307856f061e 0x22a20a4c10706da) (w 0x1bd43788579075a 0x524179860f0022 0x5262f486ff0fa2 0x5240a9c2f30dd1)) (q (w 0x80e0f18a408293 0x90621c843d0b25 0x54c17988d70db5 0xf4078896704af) (w 0x9c625588e904b3 0x9041388997087d 0x11cc23a84b70bba 0x1a9a120c2df15ae))))) (q (q (q (q (w 0x24741f280a900d6 0x3a44d5809905e6 0x10ec15b80310292 0x4842e785cb085e) (w 0x11d4238846b08e6 0x212c3ec414985be 0xadc3bd82718512 0x10fc0a98037020e)) (q (w 0x52412c893110be 0x12ec25c85d30482 0x12ac4748505096e 0x435b847308ea) (w 0xada0a4c2df15ae 0x278c3b685dd04e2 0x2ac0e5806c8483 0xc404c895709fe))) (q (q (w 0x172c49182b70bba 0xf94120843f0b9e 0x2c35b81210ba6 0x41c56b85050d2a) (w 0x177402840318002 0xada028c5cf1246 0x278c3b685dd02be 0x1dec0188051087e)) (q (w 0x80c25b84b902a6 0x11cc23a84ab11d2 0x2fc16f80010d6e 0x141434a800b0292) (w 0xc6235847115ae 0x2b02028c42f1261 0x217c2ee85cb0ef6 0x14401880050236)))) (q (q (q (w 0x1adc2e98149017e 0x1f9c255847311d2 0xc6255847311d2 0x2a1454182210bed) (w 0x174c34a8861052e 0x2f2028c50b098a 0xa1404d82531542 0x142c26288f30002)) (q (w 0x234160406d8ba6 0x72c03682450512 0x21d402881e10336 0x164421c843d0ff2) (w 0xc4262850b0ace 0x42e984b90976 0x11c42358ad70d6e 0x26a018c47308ea))) (q (q (w 0x14605780a90476 0x12ac47482570fcd 0x29ca036c47308ea 0x24f4036408d8022) (w 0xc45078505011a 0xc6238846b15ae 0x4a2036cad30f29 0x6340178aa11132)) (q (w 0x1a541ee83e90092 0x2fc078896701ea 0x1b4046859313fe 0x165423684790c0e) (w 0x401881210c3e 0x178c47585050d6e 0x174c2f28511007a 0x1654217806c8133)))))))) (q (q (q (q (q (q (q (w 0x1adc000861f0132 0x178c475800d0062 0x174c0b285e50a22 0x23f42ca87928133) (w 0x1e1c39e878f0322 0x179428880990f0a 0x1adc00085d311d6 0x2660b2800d0062)) (q (w 0x1cf43c788fd0f25 0x23a2054c7850f0e 0x1eb43d286eb098e 0x44c00080a90cce) (w 0x2ae4af86de8153 0x2a8405586b10251 0x12442f802f017e 0xfa40c68119000a))) (q (q (w 0x27fc3a680f507ba 0x1b4046842f06d2 0x2a42ca846d08f2 0xc409085d30a0a) (w 0x652054c6b70002 0x277426e84390552 0x13142e986030c0a 0xc430f40ab8a16)) (q (w 0x2a60548a0f0156 0x7e411482a908c5 0x160c2cf8adf1176 0x2ae0fd84c50a22) (w 0x126c05589df021d 0x1d2c0f187e6815f 0x43c3e28191017b 0x14444bc8a0d015e)))) (q (q (q (w 0x3401880990152 0x2660b286b70002 0xda425784810e99 0x1f1403681910c76) (w 0x144435b80010306 0x8643af85568153 0x160427e8a8507b6 0x217c01b843e815f)) (q (w 0x2bc2e685cb056e 0x23a455887e705be 0x144435b80310152 0x17dc54140a98ba6) (w 0x1a8c11082970866 0x2ac42c08ac1150a 0x42e987410fe2 0x2aa057c4c50a22))) (q (q (w 0x2a405789df0b02 0x174c2888a0d0bca 0x23a2054c0310d6e 0x22bc3d687a513b2) (w 0x217a036c00100da 0x1b421789ff09ea 0x2a44368505011a 0x11f4077846f08f6)) (q (w 0x4842e980310132 0x340b286b70002 0xc600a808c801b 0x3a2036c0ef02c9) (w 0x22c4374408d8022 0x2a63e287a30133 0x1c12055c5770695 0x93c55740af919a))))) (q (q (q (q (w 0x19c45140e98496 0x24e4081864881df 0xb32074c0e90fc6 0x174c43b85e30a32) (w 0x3414d80010242 0x11b423c80308227 0x52641286e88253 0x3bc41d840701d1)) (q (w 0xc72074c6ff07fe 0x1bd407486e70106 0x12c2e984e5104a 0x25e423e8149085e) (w 0x34090829b0046 0x209426840238002 0x401181130c2e 0x20940064023801a))) (q (q (w 0x2a4087404b8002 0xd8c011800108de 0x16841c840838a2e 0x20c3a78503040a) (w 0xa6c0008121059a 0x174c2f28a03001a 0x13ec37440838a2e 0x13ec37540a98f46)) (q (w 0x2a445788e901d3 0x43e011861e81df 0x20e00a8a030106 0x10c407680230201) (w 0xd8c1b380e10016 0x144a070c0010106 0x140c0ef8205099a 0x20c16680e115aa)))) (q (q (q (w 0x3414d80010242 0x20e28b85d30bca 0x280c04188810c3d 0x24ca041c0230ba6) (w 0x145c006828b07ce 0xd8c22887f701ea 0x11844c640e18ba6 0x174c1b1845101c2)) (q (w 0x11bc07740ed8b96 0x8c000800d0516 0x2a445780e881df 0x8c000800d0516) (w 0x3b4077898c8153 0x43c50140e98106 0x103c46f40ef8b1e 0x1e7a080c35f10d6))) (q (q (w 0xb3408087ad115e 0x3414d80010242 0x3b428b85d30bca 0x20e07780e90106) (w 0x158c1b188af0f45 0x20c01188e90002 0x409085d310a2 0x3a628b800d0536)) (q (w 0x3b619b83b906e5 0x20c076847b0151 0x1f8c006408381d2 0x28cc37440a9820e) (w 0x34041882508ea 0x2b5c01840e98002 0x2314076842f01c2 0xc2041c0e90106)))))) (q (q (q (q (q (w 0x2e40fc40e1882e 0x2ec48886910b3e 0x1cdc26281bd13be 0xa6c1668a0d0046) (w 0x174c28885e5001a 0x21ca05cc0010242 0x174c003800501a6 0x34e21780010242)) (q (w 0x260c38980f502d5 0x217c05f80db0d22 0x10bc00080230106 0x2e430f408381a6) (w 0x12ac0118083141e 0x2041c0230dee 0x34025808303fe 0x8c10588e88107))) (q (q (w 0x1ba2041c083001a 0x12e041804b08ea 0x1e8c00081ff0019 0x20c02587950046) (w 0x340548000801b 0x3616381648003 0x8e23981ef0209 0x11cc3c78a1f0209)) (q (w 0x12e000878910b2 0x1e3c4a38a330f05 0x5940008789143e 0x11cc4744083858e) (w 0x20e25580830153 0x1e243be87db0f1d 0x11cc08285e90002 0x12c36440838106)))) (q (q (q (w 0x287c327404b8106 0x20e25580a90002 0x216429789210e59 0x12c165879d020a) (w 0x4144d086bc8173 0x24dc0ae847308ea 0x8c04180b90dae 0x37439d40238096)) (q (w 0x287c3db4083858e 0x79c14382128173 0xe14482823f00a2 0xe8421f89e30106) (w 0x17ec16384a1101a 0xf42fc852f0002 0x12c1b0840d08ea 0x11c4235803107ca))) (q (q (w 0x12ec3fe894c80a3 0x202a028c04b00a2 0x82c0b282c713ae 0xe444d6807f0742) (w 0x1a52041c03d0a5e 0x144219843904fe 0xc4206808306c2 0x12c297847108d6)) (q (w 0x186c3fe85fa80a3 0x12ac054804b00a2 0x14600384f48097 0x592041c5d504f5) (w 0xd7452540a99386 0x11cc23a80bc81a7 0x15743fc8540817b 0x3b6294861e81d3))))) (q (q (q (q (w 0x1f1a077c29702c9 0xbcc2f641018b2a 0xabc10941058daa 0xb240b2410f8422) (w 0x52615a81648227 0x5920afc2b302c9 0xae40b2416b856e 0x35606a8164831b)) (q (w 0x59206ec0dd02c9 0x3c40b240e581ca 0x646157816481e3 0x5920cac2c502c9) (w 0x8240b2419b8372 0x6f614a81648373 0x5920efc2fd02c9 0x6ec0b241e185fe))) (q (q (w 0x6fe0df81648377 0xb320e1c1c302c9 0xa6c16741e38536 0x71614d81c483cf) (w 0xc1a0e4c29b0391 0xc040b241ef8536 0x81647a81648407 0x592104c8fb02c9)) (q (w 0x241c0b242218606 0x8fe47b81648477 0x59208fc11f02c9 0x1a6c0b242418a0a) (w 0x92e3f58164848b 0x592129c59902c9 0x27b40b242579336 0x9c64f1816484b3)))) (q (q (q (w 0x59213dca2b02c9 0x236c0b2427f9476 0xa1e14d8a50850b 0x59214ac9a502c9) (w 0x29bc0b242978a02 0xa8e40681648533 0x592154c2b102c9 0xa6c2aa42af9006)) (q (w 0xace1a081648563 0x59215ac57f02c9 0x2ad40b242b79492 0x99e14d82668573) (w 0x592160c29b0b0d 0x164c0b242c58e4a 0xb264478164858f 0x592166c80b02c9))) (q (q (w 0x22cc0b241898312 0xb5614d8a1c859f 0x1dba079c29b01e5 0x5840b242d78536) (w 0xbf614d84c282c3 0x59217fca6902c9 0xbdc0b2425d84ba 0xc06241816485ef)) (q (w 0x592181c63102c9 0xa6c38f41338266 0x7ee0fd81648537 0x592183ca6d02c9) (w 0x43c0b2411b8236 0xc5c156890e821f 0x6840b5416582ea 0x50c03e8300861f))))))) (q (q (q (q (q (q (w 0x15c41d54301827e 0xf54343431d8982 0xcbe2f4860f0fa2 0xcde1e583a506fd) (w 0xa8219dc0cb12c5 0x75c32a434193ce 0x1cc422f849f0d06 0x15cc30789751026)) (q (w 0x1e6c41d8a9f01fe 0x6aa1afc5710516 0x6ae1af883b09d2 0x3821afc0010e31) (w 0x77c0b540e1881a 0x119c0a541df837a 0xb3c2e589f48297 0xe241c9804d0546))) (q (q (w 0xb9432b42a38592 0x1dac2b78a9e859f 0x19b418e4367809e 0x1de429a85490ca6) (w 0x2a7a18ec49d092e 0x17a4567436d8ae2 0xbda1b8c29106df 0x2a8418a43738fce)) (q (w 0x23c0dc82df06e6 0x3d43f184f10ece 0x116405b860b0946 0x11c4009846b002a) (w 0xb4412241b988e6 0x3d408a87e30372 0x11ac00a84590106 0x68448b408388e2)))) (q (q (q (w 0x1efa0dcc32d0606 0x9163e087b113b2 0x17fc16f87e30371 0x204a05cc0b90bd2) (w 0x1ee438987cb063a 0x91419686ff0172 0x2dc535843f0106 0x5422c887501ea)) (q (w 0x11cc21783790882 0x1fb2041c47108d6 0x2e621e838b153a 0x1a520dcc9190f71) (w 0x2e421f833f06ce 0x182c22c84a301ea 0x10bc01e803101c2 0x916041847108d6))) (q (q (w 0x1a7c027877b0ed5 0x1cac05c843f067e 0x107404184730f82 0x128c43a8459048a) (w 0x1d2a18ec42f06ba 0x1d9c0dc8919125e 0x20c23981190092 0xd7422c8245148e)) (q (w 0x1fa41d041b9863a 0x2e61ae842f0172 0x15bc209804f0231 0x128c22c80830372) (w 0x2e2027c24506ba 0x13c090836b0d82 0x91420e80830946 0x17a408285fe809f))))) (q (q (q (q (w 0x11c423a804f0bda 0x1562027c47308d6 0x106c349862d1112 0xec4468862b0caa) (w 0xafc27581d90522 0x24e448c857d0586 0x2e60e986728107 0x1c4a08cc123095d)) (q (w 0x17240a441b98b2a 0x157c28f84da83b3 0x45c09e42458672 0x37c3d1431d80fa) (w 0x138a19cc2ed05d6 0x19d219fc5270376 0x12d425783f7090e 0x147c51c839286cf))) (q (q (w 0x44c0ec830686e7 0x9ac4b0870486f7 0x21403b86b30e7e 0x47c0a04007800e) (w 0xd5420186b280ef 0x39c4868140823f 0xe1c359426b8596 0x5140c5870506ab)) (q (w 0x1e8a1c1c26b0e7e 0xbac17686e908ee 0xe0c08982eb8aa2 0x1cfa1c1c26b0e7e) (w 0x43cc826b1412 0x44c03b823a84d7 0xe0c3cb826b000a 0x1cfa003c00701ce)))) (q (q (q (w 0x1e7a03bc79705d6 0x43cc8859143e 0x1e8403b82cb068e 0xd1c3a2811e80ef) (w 0x48401188590f3e 0x1792011c1130f2e 0x1d140c4811b056a 0x1c8c01181130526)) (q (w 0x1e3d08077000e 0x74c45084910f3d 0x44a011c0010f32 0x1e640e980231076) (w 0x1e84003873f0002 0x185c50f87a28047 0xb2c292879f0bce 0x1e64003802310b2))) (q (q (w 0x1d42003c7a10002 0x1f9a011c7a10a56 0x8c2e482cb0572 0x1e842fc80070c3e) (w 0x8e00387951126 0x287c3cf852b106d 0x1de3d080010f32 0x39e1bd85c709ad)) (q (w 0x1c12011c02300ed 0x1c3ca8077939a 0x1e643d186c50f3e 0x8e01187a10002) (w 0x1e5208dc90d11cd 0x8c39f8007073e 0x62630a8292823f 0x1ba44098ac50f3e)))))) (q (q (q (q (q (w 0x1e6408f86b3030e 0x124c01187a10002 0x47e3d180070f2a 0x1c3ca88a70fa1) (w 0x15c451e411f823e 0x47e08f87048477 0x1e840008a090f31 0x1e8a135c0230e7e)) (q (w 0x1e8413580230312 0x161425241898f3e 0xdd41fa8415013e 0x80c23d8133012e) (w 0x11bc09f814513a2 0x1c00087230152 0x1e84089811f0046 0xde43cf826b0ff6))) (q (q (w 0x206a04bc1890132 0x1e0c18082530fae 0x1c3ca8189012e 0x1e841358113023e) (w 0x27e422881a812f 0x1fec18b817d0dd1 0x9ac089811f027e 0x25c13680070f2a)) (q (w 0x2a601187a10e7e 0x47c054811b013d 0x1c3ca826b0226 0x1e8439f809704da) (w 0x2040a240078046 0x1e52011c745052e 0x1ba2040c47513de 0x4ea04bc0810f9a)))) (q (q (q (w 0xe1c15f86b301ea 0xb340e182890d32 0x25c16f818d02be 0x8e3a280230e7e) (w 0x96204bc6090ad5 0x8c0ae874510ba 0x18fc359409f8e0a 0x8c55487950316)) (q (w 0x2a604f873f0e0a 0xf1c1b3411b85be 0x11cc23687950ff2 0x1ba40a989cf0f46) (w 0xd5208fc7650f36 0x47c1024133830e 0x4cc3a289f50f06 0x6f411482490152))) (q (q (w 0x6340af81bf0b9e 0x57404f873f0236 0x1c8c3a287050046 0x27e4d187048047) (w 0xe2054c0e313e9 0xe60e084e1048e 0x46e39f820b0799 0x27c43e085bf129d)) (q (w 0x13840d08647053e 0x13242ca88490ad6 0x47c182879e823f 0x1abc23a87ae823f) (w 0xce42ca884905da 0x109c1bc811b023e 0xe41cc83490a3e 0xd8452183270b96))))) (q (q (q (q (w 0xcf41c583930a1a 0x10bc5298087144e 0x25c0b5411b84aa 0xe408d81c3056e) (w 0xe641b08a43064e 0x147c1c585cb0b9e 0x294c12a80870726 0x268436f4039867a)) (q (w 0x122453a8674812f 0x1bd4257882705e6 0x46e332879f0f5a 0x46c4d9891b1051) (w 0x13840ae81a1012e 0x11e41e0813d02c2 0x1bfc3a2847108f6 0xeb428f8a270b96))) (q (q (w 0xddc02b8431011a 0xe4c286842f0072 0x954043833d0716 0x8dc399409794a6) (w 0xf0409e84e1038a 0x22f421d847b08e2 0x10bc1bb805300ae 0xcf41c583930a1a)) (q (w 0x25c1e18255010e 0x294c2188039011a 0x11fa01cca270b96 0x9bc48440978772) (w 0x1d043d387ad0d6a 0x1c542df81ce8237 0x1ea417c82f50542 0x1d043d387ad0dd6)))) (q (q (q (w 0x16fc0e78192823f 0xa9415081a3034e 0xeec1ed808c8267 0xcf429387f5071e) (w 0x95404384310b96 0x46a09dc03914a6 0x1e7a08dc3ef102a 0x46c39f879907ae)) (q (w 0x10441ed838f0a1a 0x4ec1dc808d081e 0x10bc043803901ae 0x294c19e82550862) (w 0x1e7c19c81328073 0x126c2ca87ff0e7e 0xfbc1dc8111084a 0x35e49687a2810f))) (q (q (w 0x1aec37b84051525 0x1eba088c92d0f96 0x4a4088811b823e 0xec043838b06c2) (w 0x1144a28030810f 0x1f419e846b08e2 0xe42218a530d2a 0x11620889448063)) (q (w 0x446246892d0e25 0xba08fc15d095e 0x12b2017c38b00a6 0x47c01783ef0222) (w 0x11409480d70236 0xec05f86ff010e 0x1434511402f80fa 0x4a423080968077))))))))) (q (q (q (q (q (q (q (q (w 0xd9406984530716 0xbc043c07d022e 0x50c0528212805f 0x29c0db809a814b) (w 0xc3416e82750422 0x17340f780a50272 0x10942c8846708ca 0x25c02b805900a6)) (q (w 0x289c1c7849b0772 0x954017852709aa 0x1f401d89f5040a 0x294c34a8031010e) (w 0xcf401c80a90886 0xe2403e8326805f 0x5bc25a40318726 0x238c26c86ea8077))) (q (q (w 0x1f4008846d0076 0x2fc05483790992 0x10741dc83ef13ea 0x147c018840f083e) (w 0xbc12a8a530886 0x14e19e8039040a 0xe3c23f80910561 0x14c19383a70656)) (q (w 0x147c01883b9083a 0x8140548443005e 0xcf412a8a530072 0x26342ae81f8805f) (w 0x2234353403188fe 0x291436c40398d7a 0x291436640538d76 0x12d202bc6eb0d6a)))) (q (q (q (w 0xbc400808782f6 0xe402e802f00a6 0x103c018846d00ae 0xfbc1dc841d083e) (w 0xcf41c7838900ba 0x27d201cc51f005e 0x68423f8431157e 0x126c1bb89b1023a)) (q (w 0x12ac01c84410b2a 0x270453e86f680a7 0x2fc523851f067a 0x2fc496405794d6) (w 0x11e423680308137 0x20c2052ca470a3e 0x29436c80a782ee 0x29ac05f80570136))) (q (q (w 0x12ac28f802f067a 0x1ba405386ca80af 0xcf4029805713ce 0x20f2029c51f005e) (w 0x68438d405788e6 0x126c1bb89b10137 0xbc3d786eb0d9a 0x29e02980570072)) (q (w 0x2a60478aa10261 0xac12180bf038a 0x171c3e484db13ea 0x17428f833d0b8a) (w 0x5419340d38e3a 0x13144d888810056 0x684402402b84aa 0x2a602e80a881af))))) (q (q (q (q (w 0x28e25e80a30b65 0x28c2d184bb0159 0x138c32580a90126 0xc9c51780bf01ae) (w 0x29640ab802f04aa 0xf9419e851f083a 0x11c4069802b06ee 0xe4053871d08d6)) (q (w 0xa417e89f48057 0x29f2014c33d0112 0xac51786d9017e 0x29c38e8029064e) (w 0xbc19e825500ae 0xae02980390a3e 0x20cc2e287dd09b5 0x26c3de4039867a))) (q (q (w 0xb0401c846108fe 0x1ebc535851f0052 0xbc36686eb014a 0x226029802b009e) (w 0xe653580b70071 0xe9c01a87dd09c5 0xe4c04b84610072 0x2943d786eb0112)) (q (w 0x14c0158a6b009e 0xae28f833d04aa 0x1fc122871d08fd 0x27d42cd829b0b96) (w 0xac00280f305aa 0xae28f802f067a 0xa1c194840f0719 0xcf412a8433011a)))) (q (q (q (w 0x103c39c40358a3e 0x60441840398022 0x1a8c1c4841f0d56 0x2fc06d83270d42) (w 0xbc12a803513ea 0x11ec237803908ea 0xd619e851f0056 0x11bc01a802906e5)) (q (w 0xa628f833d0056 0x23401c82b30741 0x11ec4fa846f0b96 0xb2428f825500da) (w 0xc2015c33d0052 0xe6c1d08389083a 0xb2428f8255064e 0xc6015833d0052))) (q (q (w 0xd601c84191461 0xe615985cb0495 0xe419e80350061 0x1b32018c51f0052) (w 0x1a43a04035810e 0xd401d86eb0d6a 0x11ac015802f07de 0x28c420f89f5017e)) (q (w 0x95428f8039074e 0x10c419e80290592 0x1694087403b8062 0x13402c803b067e) (w 0x95401c83a71462 0xc421889f50592 0xee19e851f0052 0x4c40b3816f0d69)))))) (q (q (q (q (q (w 0xe3c02e83ef006a 0x11ac015802f0076 0x107c21889f5017e 0xe401883a71462) (w 0x147c01482c904aa 0x27bc3824029867a 0x181c44b82208057 0xd603c80448063)) (q (w 0x29ac14a80dd0d29 0x124c49f40398052 0x2f44f787408077 0xb8414640458df6) (w 0x166115886880a7 0x1a60ba88a502c9 0xe5a03cc9950629 0xeaa043c497093a))) (q (q (w 0x183c32685b70cda 0x10c3f1408992ea 0x24e403440439076 0x9ca034c175046a) (w 0x33c32e817900e2 0xc5418985430216 0xa0c1a78a8d0556 0x1b82038c6ff105e)) (q (w 0x1882046c4af07e2 0x37a049c0f90206 0x11543c1806f0eb2 0x11cc3ca851d0a52) (w 0x25e2ec80070d96 0x1c30a81e30bcd 0x26e0f480970bb2 0x157426e85c50bbd)))) (q (q (q (w 0x176400386cb08aa 0x185404d84730f2a 0xa422a4097812e 0x1e542ec80070d96) (w 0x1e0a04dc09b08e6 0x25c0d0809b0eee 0x1c36580010f32 0xce41a040978bb2)) (q (w 0x1c3d5800d0516 0x25c022847d0bb2 0x1b2c1af8704812f 0x26e02285d9000e) (w 0x1e5437484a70f05 0x1b2c239847d0fe6 0x25c3cf85d9000e 0x1e7a051c09b001a))) (q (q (w 0x1de000879900ee 0x28c04b86170f2a 0x60c19c83148147 0x1c365804b0f2a) (w 0x12e04d80a30bb2 0x12c0d5809700ed 0x1b2c04b879f0146 0x42ec8799000e)) (q (w 0xb3c4aa83168097 0xff449a8397062a 0x11203bc5e9030a 0x6ec0224097842a) (w 0x28e2e7815e8137 0x29606a80ef0291 0x50402680a308ad 0x9b4422404d822e))))) (q (q (q (q (w 0x29e42780448147 0x272a03dc07b0089 0x1a2a054c001022a 0xf5421440ad8aa2) (w 0x215405ec60f016f 0x43cc40cf8b76 0x3560ba816281a7 0x35606a81510d79)) (q (w 0x213438381690d99 0x25c445686cc81af 0x37e2ca86e881b7 0x1de2079c395093d) (w 0x23fa081c5531116 0xa438140b38166 0x1b0403a829c8217 0x1d6192819f064a))) (q (q (w 0x1a8c19289ef0df1 0x165434c407580ea 0x1a8c03186dc821f 0x1a44360868508e6) (w 0x13e440f80168223 0x43c348807508fa 0xca403a82050d22 0x1c5c1d9410f8222)) (q (w 0xe84348810f0d42 0x25ac4f2411b8222 0x60c19384f9017e 0x1a8c088810f0d42) (w 0x1a64348807508e6 0x14b4022410f8236 0x38620e80e08223 0x146a08dc0011499)))) (q (q (q (w 0x15f4464403d807a 0x47e0a782d6823b 0xc2055c5790155 0x130402040318c12) (w 0x4a616580448083 0x112099c52b0089 0x1494022413984fa 0x53e29780448277)) (q (w 0x1120a8c5210089 0x149c02241538a1e 0x57628a804482af 0x1120afc2810089) (w 0x22c022416384ee 0x23e04780448117 0x112048c0910089 0x1fc0224085810a))) (q (q (w 0x5960cd804480ff 0x1120b3c1dd0089 0x34022416f832a 0x5de1078044801b) (w 0x1120bcc20d0089 0x7a40f240458422 0x6160f481c682f7 0xb420c4c1e90389)) (q (w 0x7a40f3418b83d2 0x13dc4d78a288327 0xc520cac0ff02d2 0x19020cdc317135e) (w 0x43c16187d101ea 0x1a7c0e9851f0742 0x67e34a81510a12 0x137a0d1c0e10711))))))) (q (q (q (q (q (q (w 0x27bc38041ab8136 0x2b0c23a8104836f 0x43c2fc81b70d46 0x15141d083a70736) (w 0x67c195807509b6 0x137c1218188820b 0x2441c7418989b6 0x1d44ac84f8833f)) (q (w 0x4440478964836f 0xe3c02e81b6811f 0x1a8404786ab0302 0x4440d18ab1033e) (w 0xc9c34a80750d1e 0x1761d083a70736 0x82423a811f002d 0x23e380810f00ea))) (q (q (w 0x2a5400b80e30b4d 0xe6c194808f1562 0x1741bc83a1074e 0xde40508095020a) (w 0x15f4307405d80ba 0x244088838e811f 0x2860a884de812b 0x1aac02e80710d31)) (q (w 0x114048808b0d1e 0x21a40d882bd0396 0x28434588230de6 0x894090832b00ea) (w 0xa2c08782ed0d2a 0x2384502404582de 0xbb408740718a8a 0x201c265872081c7)))) (q (q (q (w 0xc6c2e183fb0bd6 0x43c260867b0d0a 0xa2c43489b9035a 0x6840384105821e) (w 0x1a540a880a109b6 0x1c6087832b00ea 0x2862eb88150d31 0x29c430684ef0d31)) (q (w 0xcac05084fd0ade 0x28608785e9064e 0x724022805d012d 0x2a3410c81630d32) (w 0x1a2c34a856f0b1a 0x165a022c69f0742 0x1a5405080450c3a 0x1c408785d90bf2))) (q (q (w 0xe84255839b0846 0x116355840106f2 0x17a404780e30209 0x1c4345810f0d3e) (w 0x2c410f85b480bb 0x5c0c380a107de 0x1140af808b1042 0x17e434a805d02ba)) (q (w 0x43c25580710bb2 0x5c11e86a2802f 0x1d419380950d1e 0x43a00bc695044a) (w 0x68410d40458c02 0xbb4022868b0c8e 0x5c087832b00ea 0x1b04194843e802f))))) (q (q (q (q (w 0x1d400b87450242 0x1160a881aa802f 0x176c09481330ee5 0x43c2fc80750d2a) (w 0x1b041d3839b0652 0x17609080170e6a 0x44c0c482ed0159 0x1cd41958075021e)) (q (w 0x176a038c05d002e 0x1a5403885e70c36 0xca408785f900ea 0x1cd436083a70736) (w 0x812038c121002e 0x484360832900ea 0x1c428e80ac80eb 0x1d408782ed0d2a))) (q (q (w 0x5e00b873500ba 0x1c0202ec95514ad 0x43c342831b0c4a 0x33a00bc0170d42) (w 0xafc1618291049e 0x1c62f4860f07a2 0x1d609c81630451 0x23e04881110721)) (q (w 0x2462af834309c5 0x1c4a04ac66b0669 0x2863f285950416 0x5a056c2e903d9) (w 0x16241ef85f5135a 0x175c48a850d098a 0xb7c0c640b186c6 0x38e0a785e4819f)))) (q (q (q (w 0x50409f808b031d 0xd9402488c68117 0xa8c2e284208093 0x41619e85231196) (w 0x392087c3450411 0x44609e81430326 0x18f208fc24f0181 0x13443d7412991de)) (q (w 0x1d1407385e68273 0x632073c113060e 0x2722072c0e502ca 0xb41ec413d885e) (w 0x3bc04d8148805b 0x512077c16f0482 0xebc1e44085810a 0x9c01288048287))) (q (q (w 0x9e173828c804b 0x53e22583cf0891 0x24620afc1330bc1 0x59c3ad41638afa) (w 0x5400b415d82ba 0x1d2005c00b0022 0x462d585b10a62 0x560a8809b09c5)) (q (w 0x1d637f80ff0335 0x1d207fc7e1003d 0x5bc011407582d2 0x1eec03a870a8047) (w 0xea4178808c82cf 0x5c4554870f12da 0x1b6403a8712811b 0x6060de862882e3)))))) (q (q (q (q (q (w 0x24c09286450365 0x14f409640938a66 0x1341e2406580ca 0x2792026c7450c0e) (w 0x60c145882f01fe 0x1b5c03a871081ff 0x61e03a8706825b 0x273a046c08d0d7d)) (q (w 0x3dc46e41898a9e 0x4c407e80670256 0x11b400540678256 0x208c17080fe81ef) (w 0x5a07ec183003a 0x260098009001e 0x3e3c986250e05 0x3a009c7a9030d))) (q (q (w 0x1abc3e6400f8dfe 0x21ba07fc7130dee 0x60c0f9896f01f2 0x5c2095c28b0676) (w 0x1d141de41878f8e 0x1f0c0964193885e 0x25b403b805c825b 0x1de1ff823a80bb)) (q (w 0x23640f58043117d 0x67e12684288337 0x68e30a8133123d 0x5ea0d5c15309b9) (w 0x11bc00541ad84a2 0x2411441b188f6 0x6de00482208367 0x182a0ddc0090741)))) (q (q (q (w 0x2423441bf8012 0x70e00482788383 0xc20e2c0090545 0x2408240318012) (w 0x260048010820b 0xa2c06280cd0005 0x103c1ae808e8007 0x43408486268023)) (q (w 0x1b444e686be811f 0x33636b8001018b 0x27fa084c8450e05 0x25a0ddc1bb022e) (w 0xc2a04bc1770cb2 0x13140d54177839a 0x71e00386ca8357 0x2a0e4c04b0f45))) (q (q (w 0x1c2a01ac46d006a 0xbc38441cf8146 0x25607d809483bb 0x1b3a07dc6970fc5) (w 0xa820f1c6c90052 0x196c4bf41e594c6 0x32c06182350c5a 0x27bc38841e78306)) (q (w 0x19420f5c78103d3 0x98406580c31056 0xc5c03380ad05c2 0x1da43d48707062a) (w 0x19e06b81eb0f5a 0x1b34056c9ef0d7d 0x1342033c06701af 0x1f020f5c8790192))))) (q (q (q (q (w 0x37c37b41ed8ffe 0x5c6239817081bf 0x3e40cd406780ce 0x14ec03340f98fc6) (w 0x49404a40678bfa 0x19e033812c812b 0xec411988d11231 0x9e013834f088e)) (q (w 0x1c1a092c20b0db1 0x1e8a0cdc8cd03b6 0x5c40cd41ef88e6 0x66e4f7870a82e3) (w 0x24020b8c53b02e1 0x7dc42081cb0692 0x23e42a081a1065a 0x4aa0fbc06f0aba))) (q (q (w 0x2aaa095c3330dfe 0x32c09182d3045a 0x154455e81d1051e 0x22ac0d483f3054e) (w 0x1bfc09581eb0f4a 0x7dc0b8833300de 0x2bc191817100ce 0x672095c8c308e6)) (q (w 0x82c0b8812b0b2a 0x102407986128257 0xe041be834d09d6 0x19f43418061004a) (w 0x196c07e86511296 0x1bfc49c823105c2 0x233440288231076 0x1ac29d828b105e)))) (q (q (q (w 0x3ce2a7897a80d7 0x4ac033858f00d5 0x3ce07981e680d7 0x1841a980410669) (w 0x10632886690c5a 0x1dfa030c53b01e5 0x18606480610dc6 0xafc02188bf03c9)) (q (w 0x30c065828b105e 0x10602086548187 0xb84020854f062d 0x1ac29d80c28083) (w 0x11cc3bf40f38256 0x1ac03080f30ed2 0x7a030c20b0256 0x1f5200fc28b105e))) (q (q (w 0x6e2035c48b0232 0xc52013c44d004e 0x25448140418082 0x8ac14f86810b82) (w 0x104174822f0632 0xd3c29c80cb150e 0xdfc24c81428083 0x48c09387d506fa)) (q (w 0x9c035804102fe 0xd3c29c858f088e 0x4ac03380610642 0x26440f88674804f) (w 0x5a020c3a9126a 0x5f4020406180e6 0x9c23980d68083 0xc4a013c027024a)))))))) (q (q (q (q (q (q (w 0x3a202cc2e900b2 0x11e407b40678176 0x7b453587b080d7 0x13c3c740738f12) (w 0x72c24084d2812b 0x1b92065c83b08b6 0x113c3d140c98192 0x20140d380f881af)) (q (w 0x32637f87bb0192 0x3e2074c9a30e05 0x3ce37f828b0676 0x3de01381710f16) (w 0x32c079850d0665 0x3dc0b880c906c6 0x99c05740c99186 0x32406b80c903da))) (q (q (w 0xc54170801e815f 0x1bfc29d87e300b2 0x7e0578183003a 0x1842064c1010f35) (w 0xed41cb85ef0cfe 0xa2c2bd84e70816 0x16dc27640cb9076 0x14ec30780890c26)) (q (w 0x32c0bf801c8113 0x840448571086e 0x18b433e80251302 0x10c029865b15de) (w 0x2014411882f1272 0x14ec14580590186 0x9c057801f0882 0x1d9200ec01f00ae)))) (q (q (q (w 0x21943b08769009e 0x76013801f003a 0x1ebc3c9804f01ad 0x7600e801f004e) (w 0x13c382401f83fe 0x7401389d30e06 0x274c38340219466 0x7600f801d0042)) (q (w 0x9c00e804f0d91 0x7c4f786cc803f 0x7436586bf003a 0x7bc09b401d81f6) (w 0x11cc23a80fe803f 0x1dd4001881c8043 0xa2c00e81210dfe 0x82c01040038086))) (q (q (w 0x82c0018138803b 0x1c1200ec0a1003a 0x11d43ca40218142 0x37c0408020804b) (w 0x86050820b0006 0x27bc001865f0e25 0x7410580210882 0x175c3a982268007)) (q (w 0x774381401d885e 0x5bc11f8a1a8043 0x9e001809b02a2 0x4a2021c4810c79) (w 0x15e377805383a6 0x74c010849310ad 0x86001874500e6 0x14ec02089cf13d5))))) (q (q (q (q (w 0x15c0be802104b6 0xc0b0847d0dfe 0x132403380270043 0xc0b0846d0e8a) (w 0x3bc0ec81ba804f 0xbc3a2809b02de 0x15e001810f085e 0x19c01380530f4d)) (q (w 0x1ac02b846d08e6 0x5a013c00302c2 0x175c0cb8369077e 0x1eb41eb87a680b3) (w 0x11cc26480270042 0x584035805900ae 0x86001842f021e 0x9e001861504fd))) (q (q (w 0x9fc08985d50099 0xac00f40678006 0x840b08595003f 0xc0c040218006) (w 0x57402287f90366 0x175c26281fb0176 0x6d417d40458006 0xc031897f03b6)) (q (w 0x1bdc034879280e7 0x28601081868103 0xb4c02381d5063d 0x188c49c82c30aee) (w 0x41c54f8313034a 0x712032c26d00ca 0x131419e850d0842 0x1fc1c740af8006)))) (q (q (q (w 0xcf401c815706ca 0x62418b407f8006 0x1af406d804113d6 0x11436686d108fa) (w 0x1b2436986ff08e6 0x2ee2ca86cb00fe 0x15c454f80f50df9 0x36c1d48a208187)) (q (w 0x123c408847d0d7a 0x1b5c36986ff0d9a 0x1fc36480bb08e6 0x8405085950d96) (w 0x32e21e816a8177 0x1e1423e80630dcd 0x284239807f0f16 0xc06540d78176))) (q (q (w 0x11cc06d83148197 0x173406582df08fa 0x157400a81511436 0x1bd200ac0030136) (w 0x1e42a7847d00e6 0x14ec0c181db12f6 0x1e623a86da80e7 0x1a403a807309a2)) (q (w 0x8400a86ff0a76 0x5605d80d70142 0x165406480750e09 0x5605080150176) (w 0x1b3406e80b10189 0x78c0278a6b0dae 0xc01084c90d92 0xd443186a880e7)))))) (q (q (q (q (q (w 0x11e419e8039017e 0x18ba03ac00314d6 0x3a45358075017e 0x1ad40b68a6680eb) (w 0xe405f806d006a 0x13c5358479067a 0x11cc3c240358006 0x2840398075006a)) (q (w 0x840564035802a 0x1cc23986cc80e7 0x1bba039c0a10042 0x31c23e809303a6) (w 0x60c29d887903e6 0x7dc26480030dfe 0x28400a803500e6 0x268c063865e80eb))) (q (q (w 0x1d41bc87b30dfe 0x5401a80730142 0x1bfc03484d0802b 0x1cc050853b08e6) (w 0x1b2a00ac015006a 0x2842ca8015013e 0x11cc3ca40218042 0x2842ca80150042)) (q (w 0xc00680a6802b 0x148c024838e8043 0x175419e803906ca 0x175401040358006) (w 0x1e440d1878e8073 0x1ce07882da8093 0x28da03ac8af0f09 0x294005801708c2)))) (q (q (q (w 0x15c04fc10f03b2 0x2b4050c74502de 0xc04d81510122 0x1b2404686d6814f) (w 0x1fc00a86ff0da6 0x15c0c9809e811b 0x29c046874502de 0x1b2a02bc0030136)) (q (w 0x282011c0030046 0x20d2046c0030136 0x23404fc6cd08ea 0x26c00a81510122) (w 0x232048c0030046 0x662046c0030326 0x1b5c23a86bd05e6 0x23402b80910d9a))) (q (q (w 0x52011c0150046 0x2360118057916e 0x1ec0bc80550281 0xc241a28239002e) (w 0x11d40528205037a 0x5bc0c682ff0292 0x26c00a85f90e8a 0x23409b83310006)) (q (w 0x712011c0230882 0xcf40ab846b01c2 0xc0c00b40558006 0x124c16f867102e6) (w 0x1f443f3839f0902 0xc2f4898f0e8a 0x16ac113872880f7 0x19c426b81731032))))) (q (q (q (q (w 0x1204249856f0a8a 0x246447f839f00f6 0x1d142f4898f0fa2 0x54217810f005e) (w 0x2ac3df402f8006 0x1214172803d0c7a 0x246447f87e70902 0x5408786ff0fa2)) (q (w 0x8c015802f0006 0x542fc84ab0c3a 0x1e9c23a891a805f 0x1f443f384810c7a) (w 0x1643fc403d8bf2 0x10bc0cb80170382 0xf4001810f0412 0x11d404c403d802a))) (q (q (w 0x8c00a803d0f2a 0xa24187402f805e 0x10a40e682bd03ea 0x2a6c16f82e5033e) (w 0x17a448c81fd0fce 0xd2c2ce403d8006 0x9b418980b305ca 0x246401e84950af2)) (q (w 0x2c1e386ff0fa2 0x3443a2847108d6 0xbc001801500ae 0x216c04f400b8046) (w 0x172005c00b002a 0x1bfc4bd81831536 0x22443c240238bd2 0x1e3a017c0150052)))) (q (q (q (w 0xbe017879f00fe 0x1e1201eca1f0029 0x15e03f878b03b6 0x15c3c1815713f1) (w 0xbc04d84c9007a 0x8c00a402f8006 0x17a4111800b0a76 0x4c0054023802a)) (q (w 0x1eec0ed40238046 0xf6011800b008a 0x2c01e87c303b5 0x1143d6403d8046) (w 0xf6011803d0f4e 0xf43cd81db0f29 0x25ea011c00b0046 0x60c54d897300ba))) (q (w 0x76a01ec5e90dfe 0xde400a87b3143e 0x8c01780130b1e 0x22dc38340238016) (w 0x8e0118015102e 0x11d4373891d1449 0xbe00a85f90052 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,53),(3,117658012811350),(4,42540326499458052276906483848052277434),(5,16644874264),(6,136901613223976),(7,1135017064374272025),(8,8892299031260832145448),(9,15033171993),(10,1876092),(11,9798992004),(13,17593863946245),(14,127008627155094),(15,14362312790),(16,136905708314664),(17,136354811609128),(18,117658281050198),(19,1139547611097391257),(20,16175112393),(21,14362091606),(22,14429528197),(23,1085493419377754137),(24,76473450466218299956371508),(26,136904567349449),(28,136904567349288),(29,6510043167),(30,4612190479866279559193),(31,4169441578504891342870),(32,14942340134596451516445),(33,118204412977193),(36,76472491091362894095908904),(37,139104932773974),(38,77682819070744939690401844),(39,15101255881),(40,10201784453),(41,14429249577),(42,1080989819751440424),(44,8523364151436311208068),(45,64987179143083960426365063),(47,391835709717291015),(48,74357239909522245839634564),(49,58280626069529),(50,4169441590052045266969),(51,139104932782233),(52,477421697105109017),(53,2072782),(54,10537312308),(56,563011532918398998),(57,125908510875700),(58,1008916273532829721),(59,508963389251854377),(60,15099740188),(64,76169706035980840531935257),(65,2535578531065593306040900746682390),(66,6789122479188067000360),(67,15053020597939398524959),(68,4058747614261552726060),(69,67706635002884023475404840),(71,1787965338030366724),(73,247607957051745748504121892885),(74,1080987620056367176),(75,70126183868681498664402984),(76,117658214178902),(77,125905154768936),(78,4422080338314117699579800034803847),(81,62128916865055),(84,1121514518138265747),(86,10201341976),(87,1135039062996721865),(90,10404368998033204142103),(91,33854018585813373099032620),(92,56630687637529),(94,36876370028338093454901292),(96,262474118076930293647676858374),(97,14429331559),(102,1121528258811928600),(103,828752501322260532),(104,15033172055),(105,136903559790678),(106,10470228001),(108,477405752508727300),(113,1121531560635858984),(114,6936804518167793008680),(115,1153058407227531316),(117,328789163828871193),(118,9482761497897642754249),(120,10000310324),(128,8322375767),(129,563017030543646797),(130,76171514195260163503882292),(132,109957672927280),(133,132506519666718),(136,74959304463343811375964201),(137,136901614051380),(141,1121518367436030152),(142,6913040431),(143,274854729018971232707811794950),(150,16107372656),(153,136905372803112),(155,15034138720),(157,136904835899432),(158,9076834030390317596806),(163,138546787393561),(165,12483526811),(167,47834259382294),(168,132506789388328),(169,128108608659496),(175,9335174032860353331240),(176,138548733771828),(177,8389451823),(178,90718635196456),(179,15435874329),(181,846774597487591476),(183,101715093651496),(187,328789164231565337),(189,126455515504681),(194,1026915284114505769),(197,136351858229289),(198,846777896022474804),(200,101715899752500),(201,118211258556468),(202,58278545711129),(203,1040449725516685447),(204,8389533756),(205,15435874401),(207,33854018585804027250221100),(210,6107619350),(213,1062976521021718568),(214,126455716831273),(215,486444291670253573),(216,1687709),(219,139100905914420),(223,981902929958609095),(225,132503634845841),(226,72544109497566629081940020),(227,117655797940248),(228,136903559970902),(231,1035890043548082217),(236,1112490274037334068),(237,477437642104176665),(239,842263300809064500),(240,139100906020916),(244,16107044961),(256,8855139785646025285664),(259,1819516378978451485),(260,118210654576692),(267,1806001728584532012),(275,127008492937366),(299,81917106176028),(301,3154452512),(302,828746453270700084),(303,4027015194),(306,6912786473),(312,7268863942936511954996),(317,968358592548855860),(322,828760198978150452),(330,118210989957172),(332,1121523861571182644),(340,1112492474402897972),(341,5839044630),(342,401455),(343,1112492474402766900),(354,1121523864993734708),(355,70427677525886399354667060),(358,103366442246196),(359,1842040974185308206),(379,138546787024920),(385,103365100068916),(387,1153058410314539060),(398,7933005263191407755399),(407,309517049897745089800708833310),(411,68724778934280),(427,2150148367250544283765036835766278),(428,98530332314965985013850118),(429,62128917299273),(437,999917328669024391),(438,7584145430),(439,37782732234546205333749791),(440,37782732234546204863987743),(459,15053020595190753755202),(466,8389255239),(472,68724644716614),(473,16980230240),(478,14094540948),(479,1108003719121936531),(482,7932946729590055813172),(488,68727664844845),(491,7584145449),(525,8389492827),(528,76171182117838041390915780),(532,33854018585804027250196524),(534,1801492083522560018),(546,62129319895063),(553,122060220711062),(554,8412152194057900466201),(589,138553499181212),(615,68722496970784),(633,7584178217),(664,9150634525732254580777),(669,107),(671,7584071727),(673,712723),(677,279807395833728110513388732462),(678,8389492765),(685,3154378774),(714,2072663),(744,127008492937414),(760,1035937870290165785),(785,5839044633),(786,563008231967023129),(787,1787965337157812228),(794,7382687823),(796,131949784858711),(801,3350811),(804,252559716987521837668862312452),(808,1783483730447679532),(815,16978788380),(817,1024059),(823,3252551),(827,224307217989731),(846,508965036438577177),(854,1139547611433148617),(894,118207567241319),(895,67),(919,8188207151),(930,10268876852),(934,136904097587398),(938,463918595274252313),(939,126452226637911),(942,14429757573),(950,108312969494662),(952,8388861981),(966,62125158686745),(996,1112516666678870180),(998,4026785821),(999,16107003945),(1000,1024094),(1005,8188207207),(1007,770070),(1011,1024060),(1027,262470492037476332793191841836),(1028,140754200223928),(1031,1121528813736173783),(1035,712735),(1046,7583637536),(1049,135254830145686),(1050,85772108537880),(1055,139103523487844),(1057,68722698199065),(1058,6509953055),(1059,8389099571),(1067,770086),(1069,83571273113624),(1071,1026936177184374916),(1074,8322211907),(1075,508960089106333764),(1084,328785314934104084),(1086,7382818854),(1087,64684910555966184312061977),(1090,68727664943149),(1098,10469777441),(1102,2550390809),(1103,14966071328),(1111,6510272537),(1112,1024029),(1115,8389402711),(1138,83571273031704),(1144,109408319979558),(1151,1024108),(1154,138551150108828),(1164,1024110),(1165,1135033560404377661),(1168,136904768676024),(1172,56630687899673),(1173,62129320009769),(1176,69823878811470574147666068),(1180,204819),(1181,8412661166796424061076),(1188,1826967),(1194,8187682863),(1206,8389091360),(1207,22542136057863),(1208,85772108308513),(1211,9298167939327006572692),(1220,6509821983),(1221,8388845593),(1231,16911679517),(1233,6509813785),(1242,1237030),(1254,62129319976991),(1259,1548413),(1260,8389533797),(1261,127558851682329),(1271,794655),(1274,125908175888532),(1279,1108003719927685270),(1288,135254830145734),(1290,136904097587335),(1295,8389533799),(1306,1135039063399170237),(1322,47833453633555),(1333,125908511432852),(1339,126452226637921),(1351,5838782483),(1357,8389607469),(1359,901142),(1363,15034212558),(1382,56628070391816),(1384,10134282281),(1396,3221479453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689646 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbe01780950f3d 0xec42a2841b065d 0x114c2e2834909ba 0x3d423a86e91066) (w 0x1f4454d84810106 0x1bfc2f4853b032a 0x5401784ab0136 0x5aa022c00302a2)) (q (w 0x93c15e828904ae 0x1f9c16f82e50852 0x14ec0ca809b008a 0x183c1ea8a9b0dfe) (w 0xc00a87d10bd2 0x1bd2022c0151316 0x1143e1847500d2 0x2c011802f0dfe))) (q (q (w 0x1160018072805f 0xaac16184eb0f11 0x41c2f4860f13b6 0x3e3c5800e80af) (w 0x17600a85f90052 0x17602e80550f1d 0x14dc1488351023d 0xafc1558a9b0586)) (q (w 0x41c2f489290c1e 0xbc00a805d00d3 0x246a017c0230016 0x15140b581ab00da) (w 0x127c2e1841b0512 0x85c3468677085a 0xb7c17282cf0aee 0x1a7450f89390e5e)))) (q (q (q (w 0x6643e8860f110a 0x17e426485e90a76 0xc00a809b0dfe 0x54c3c4405d8956) (w 0x41c034836d00ae 0x17400a858f00aa 0x8e0058023005e 0x96c4b683a506ad)) (q (w 0xbe3c5878904ca 0x24644b683370851 0x4bc04981d3039a 0x133c017806f10f2) (w 0xbe00186ff12de 0x96c4b680bd0fa1 0x139426780558bd2 0x542648029005e))) (q (q (w 0x29ac272802e80af 0xbcc37a806d00aa 0x15c3cf831505e2 0xbe00180150992) (w 0x2b3418888470579 0x1bba02ac06f03a6 0x3c02a87a708ea 0x1560ba81830bf2)) (q (w 0xb9418881770851 0x1f9c30783371536 0x1394007806f0bd2 0x542fc802900aa) (w 0x1eb423a86f4801f 0xbc0c18175001e 0x1c2a017c82d001f 0x15600a85e90fb6))))) (q (q (q (q (w 0x15e00a85f9015d 0x17637384750f09 0x1bac189806d019d 0x3ac0d080790006) (w 0x60c02a805700ba 0x9b43c68843005e 0x62c00a800f0b1e 0x3e00581210046)) (q (w 0x2a3c52a814f06b1 0x1bfc33786270856 0xa43c5402f820e 0x1bc01786510f9e) (w 0x25b400d805f099e 0x54083812f0ab6 0x6c0b4810a8037 0x4b43e780648037))) (q (q (w 0x6e09086ff0036 0x276a017c75502cd 0x4b400d802f0a12 0x13cc032401b8242) (w 0x2c37f800f0036 0x24c098400b8046 0x1bc37f81d30586 0x216a007c0030306)) (q (w 0xb143668003058a 0x2c00a880f0a3a 0x1f6c36b401b8006 0x18430f40238da2) (w 0x8c18380a90326 0x542fc85e90036 0x175421780450002 0x71c001800b006a)))) (q (q (q (w 0x66a00dc00b0bb2 0x22743834023801e 0x8c022c7a703a6 0xd400084c90be2) (w 0x1f9a011c00b0072 0x203c23a80d50402 0xe409080150046 0x168c04b40238016)) (q (w 0x1b41a18905146a 0x17140ec87c909ba 0x4ec01082a90bce 0x542fc809b001a) (w 0x86001800b0002 0x262c374800f0049 0x5426480290f06 0x3e00580010f32))) (q (q (w 0x1ba427185450a99 0x172c4fa806d0322 0x148c08281c50842 0x2c00a85f9067a) (w 0x3c3cf887f0006 0x8c3cc802103a6 0x3e00580010036 0x4dc30d80e711c9)) (q (w 0x6e0018441116e 0xbc014847500e9 0x84014801b0002 0x8e00780150016) (w 0x25b41ea8263033d 0x5d430783190fa2 0x8c05c86ef1236 0x400785f90036)))))) (q (q (q (q (q (w 0x163c00a85e90042 0x18e200dc00b0052 0x542f4800f0fb6 0x400a87570036) (w 0x1f42005c00f0016 0xc0b5400f8086 0x6e001818c802b 0x3c2010c00300d9)) (q (w 0xc0f040238006 0xa60018208804b 0x1152017c003036d 0xc12b40358006) (w 0x10e00182708073 0xa1202ac00304f5 0xc14a40578006 0x186001829880bf))) (q (q (w 0xb12034c003055d 0xc163406d8006 0x1ce00182cc80df 0x97203ac00302c1) (w 0xc1e2407b8006 0x23600182f680ff 0x1d12048c0030605 0xc08940938006)) (q (w 0x25e00181de812b 0x32018c0030061 0xc0b7400d8006 0x27e00181648137) (w 0x132050c00301c9 0xc0c9404d8006 0xb9417880b68007 0x2963f387d11232)))) (q (q (q (w 0xafa047c08f01b1 0xb9412f8643016a 0x29e40383970522 0x272054c0d30f41) (w 0x63c0bd81ad0432 0x16e18e807d00b6 0x87416c81850121 0x15600580550296)) (q (w 0x45c1b583e900b5 0x17c2078055002e 0xc2001c0030126 0x17240c78015082a) (w 0x14298813d0222 0x217c0168029006e 0x10bc236806b0006 0x26a002c00b0126))) (q (q (w 0x1054004401580a6 0x181c304818f0b0a 0x2840a2802f004a 0x10bc008885f00f6) (w 0x26005806b0126 0xc40a28415031d 0x217c298807f00f6 0x240028003022e)) (q (w 0x10bc049846d00d6 0x3c53b40038016 0x5344eb8158800b 0x1db40198135012e) (w 0x1641b489ff077e 0x23400285d7032e 0x10bc23e846f0362 0x2604d80290126))))) (q (q (q (q (w 0x3e44a89890e15 0x175c1b4889f1421 0x540358895001e 0x27bc0388708801f) (w 0x139411380f50016 0x2344bb800508c2 0x24c04d8009001e 0x512004c0ad085e)) (q (w 0x1ec050800f82aa 0x24c217801110be 0x1b6a00ac00b0362 0x3a017c9ef1162) (w 0x65c02c807f00f6 0x10bc0d88015000a 0x3e046802f0126 0xf742d881c3031d))) (q (q (w 0x17440128609028a 0xda4026807f00f6 0x175c0cb80590b02 0x3c23e806b0006) (w 0x24056842f0126 0x1742001c02b03d2 0xdbc0d887a706d2 0x2a6c24085530dd6)) (q (w 0x1f4447f87710cc6 0x2600587a50bd2 0x23c3d3801900b1 0x217a007c7a900a6) (w 0x3c04d80110142 0xbbc17182ad0ca2 0x1bac3e68ae905be 0x24046847d0766)))) (q (q (q (w 0x1c1c3d4842f0126 0xc3ca87ad0d9a 0xf2001c00b0dfe 0x18c32f40098a76) (w 0x240a389a30e1a 0x4c001800b006a 0x26c04540038006 0x15c14482be8013)) (q (w 0x3d408b81150eda 0x26c01480930012 0x27fc0aa80688013 0x554042400f827e) (w 0x45c08a8043002e 0x24c21781b1001e 0x26004809b0052 0x23423e8895062d))) (q (q (w 0x2400e826d000a 0x422002c003015a 0x45c08a801700be 0x2b4004826d000a) (w 0x174438540058006 0xd6c03b83490902 0xcb400280a310ce 0xc05680290012)) (q (w 0x1c3437e81da800b 0x2600589a3006a 0x3d437f870d007d 0x144d181830012) (w 0x10410340058006 0x43406040098306 0x273442b853f04d2 0x28c42287df0076))))))) (q (q (q (q (q (q (w 0x143cd87050926 0x12042e840058006 0xecc07a83690fbe 0x27643d3808d003a) (w 0x4c00587a50186 0xe00180050f2a 0x5c011809f0035 0x34490400580e6)) (q (w 0x1a2007c0030266 0x3401085e513ae 0x3c00181330392 0x3c04c81c88023) (w 0x2022007c0030022 0x287c0544011801a 0x443cf81c90bb2 0x3e001800f0c3e))) (q (q (w 0x75c18a82ef0111 0x1e24373857110fa 0x25c42ec80010092 0x175423e806701c6) (w 0x332008c00d0096 0x1754006806702be 0x1c3400487108027 0x181c4d1806f0072)) (q (w 0x2484404842f02be 0x4c2ea800d01c6 0x285430380048013 0x42002c00d1012) (w 0xc02586ff0012 0x252437e4009801e 0x1eb400087a7000a 0x2400685d502be)))) (q (q (q (w 0x16001800f0096 0x217a004c49b0235 0x36005842f0042 0x232007c49b154d) (w 0x4600580350fa2 0x4e40480ed1241 0x6fc3a684810021 0xef4237847d000a)) (q (w 0x46001842f0042 0x2540a2815500dd 0x1d7401686c900c2 0x84008800d006a) (w 0x2c001842f000a 0xd441a808c8023 0x14009800b012a 0xd436b40138006))) (q (q (w 0x1400980670d5a 0x2c00180110baa 0x19c45880748027 0x4c37380350d92) (w 0x2c00280030022 0xc04a80508023 0xd43f3808c8027 0x4c490806f05be)) (q (w 0x11f4006893b13fe 0x10bc2ea80050042 0x2c00883790006 0x260078008801b) (w 0x26d44ff400f8006 0xd436881d300d6 0x19c21785d50002 0x14006800f0016))))) (q (q (q (q (w 0x3600883790006 0x10bc0d88ad113fd 0x400687a70baa 0x22007c0050006) (w 0x1eb403680270a52 0x26006800f0006 0x1b3400180010089 0x26002800d0012)) (q (w 0x2400083d7039d 0x12006c003000a 0x1e9c3d280091256 0x2c0018001001a) (w 0x1c01a86ca8003 0x43ca80050bb2 0x1654000c00b0006 0x22dc0004003811a))) (q (q (w 0xe00088af0006 0x16005883f0f71 0x600180d10001 0x2c3dc800388e6) (w 0x13c0498930800f 0x2004c00b085e 0x1dc4376400d809e 0x2c00084750e12)) (q (w 0xb3c3f34007800e 0x246429b87d1010e 0x3c4588078801f 0x1bfc000811d0206) (w 0x24374400f8bd2 0x11d445886bd0dde 0x1c239808d001e 0x40c40340098002)))) (q (q (q (w 0x25541ea8497014a 0x25b418b89190fa2 0x3e00385e907a2 0x1c415f810306e1) (w 0x17a41e8800f02b6 0x232007c0070fa2 0x1bfc04040038006 0x34000847508e6)) (q (w 0x23c2006c0090a76 0x3d42e184530576 0x174053808308ba 0x130445881630206) (w 0x1f441ea84810956 0x1bfc48c8537001e 0x13c00385e91536 0x89a008c0010012))) (q (q (w 0x1f9c038891b01ea 0x1f4424084750022 0x342fc80070002 0x1c12009c01f0023) (w 0x4c3cd8765001e 0x11d4000400f8022 0x16544cf86da8023 0x3e008800f102e)) (q (w 0x127c20d85470e11 0x1f9c167868d0c4a 0x246429b85790aee 0x3c00084ab0fa2) (w 0x2c00686ff0012 0x3c4ec801f0003 0x600580010f2e 0x15c40008445153d)))))) (q (q (w 0x15dc31a4009801e 0x6ba005c001001e 0xa4406086490a96 0xb0c02385790b7e) (w 0x188c0d28a9f057e 0x4044328003020e 0x3c00585430012 0x160008441000a)) (w 0x219400280650005 0x600780010202 0x1c00089d9001d 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h110 h122 h127 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689646 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1020,Z2029,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z178,Z1227,Z2382,Z3690⟩,⟨Z519,Z1543,Z2643,(R Z3968 u79 79)⟩,⟨Z795,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2838,Z4100⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1066 85),Z2057,Z3317⟩,⟨Z353,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2409,Z3866⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),Z2686,Z3997⟩,⟨Z883,(R u101 Z1894 101),Z2893,Z4130⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),Z2170,Z3428⟩,⟨Z460,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3921⟩,⟨(R Z615 u108 108),Z1754,(R u101 (R u85 Z2745 85) 101),Z4025⟩,⟨Z928,(R u110 (R u101 Z1939 101) 110),(R u57 Z2928 57),Z4152⟩⟩,⟨⟨Z150,(R u32 Z1191 32),(R u110 (R u101 Z2304 101) 110),Z3613⟩,⟨Z497,(R u32 Z1501 32),(R Z2592 u122 122),Z3944⟩,⟨Z779,Z1798,Z2792,Z4079⟩,⟨Z981,(R u101 Z1995 101),(R Z3100 u122 122),Z981⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1029,Z2035,(R u110 Z3204 110)⟩,⟨Z183,Z1235,Z2387,Z3755⟩,⟨(R u27 Z524 27),(R Z1550 u96 96),Z2674,(R Z3973 u79 79)⟩,⟨Z816,(R Z1865 u108 108),(R Z2853 u127 127),Z4107⟩⟩,⟨⟨(R u65 Z63 65),(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),Z3322⟩,⟨Z401,Z1316,(R (R Z2433 u79 79) u127 127),(R Z3897 u79 79)⟩,⟨(R (R Z586 u28 28) u140 140),(R u101 (R u65 Z1703 65) 101),Z2690,Z4002⟩,⟨Z898,(R u101 Z1901 101),Z2904,Z4135⟩⟩,⟨⟨(R u65 Z116 65),Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3505⟩,⟨Z471,Z1436,Z2541,Z3928⟩,⟨Z651,Z1765,Z2765,Z4030⟩,⟨Z934,(R u37 Z1959 37),(R u121 Z2938 121),Z4159⟩⟩,⟨⟨Z158,(R u32 Z1197 32),(R u101 Z2316 101),Z3639⟩,⟨(R u106 Z501 106),(R u32 Z1511 32),Z2610,Z3951⟩,⟨(R u32 Z783 32),Z1808,Z2798,Z4085⟩,⟨Z989,(R u101 Z1999 101),(R u63 (R u57 Z3106 57) 63),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1038,Z2044,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z187,(R u57 (R u27 Z1248 27) 57),Z2391,Z3774⟩,⟨(R u27 Z532 27),(R u32 Z1620 32),Z2678,(R Z3977 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1869 u108 108),Z2862,Z4111⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1081 21),(R u121 (R u106 Z2096 106) 121),Z3327⟩,⟨Z405,(R Z1336 u122 122),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3906⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1728,Z2697,Z4009⟩,⟨Z903,(R u37 Z1908 37),Z2909,Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R Z2217 u108 108),Z3521⟩,⟨(R Z484 u42 42),(R (R Z1445 u91 91) u96 96),(R (R Z2564 u52 52) u178 178),Z3933⟩,⟨Z683,Z1774,Z2769,Z4040⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),(R u27 Z944 27)⟩⟩,⟨⟨Z162,(R u32 Z1202 32),(R u110 (R u106 Z2366 106) 110),Z3649⟩,⟨(R u106 Z505 106),(R u32 Z1515 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3955⟩,⟨(R u32 Z787 32),Z1813,(R u63 Z2811 63),Z4090⟩,⟨Z1001,Z2016,(R u63 (R u57 Z3118 57) 63),Z1001⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1060 85),Z2049,Z3304⟩,⟨Z191,(R Z1282 u91 91),(R u63 Z2399 63),Z3823⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2682,Z3989⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u110 (R u106 Z2148 106) 110),Z3357⟩,⟨(R u65 Z440 65),(R Z1340 u122 122),(R u110 Z2475 110),Z3914⟩,⟨Z603,Z1750,(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨Z923,(R u110 (R u101 Z1933 101) 110),(R u57 Z2924 57),Z4146⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R Z2221 u108 108),Z3545⟩,⟨Z491,(R u85 Z1481 85),Z2586,Z3938⟩,⟨Z718,Z1788,Z2776,Z4044⟩,⟨(R u27 Z956 27),(R Z1983 u167 167),Z3052,(R u27 Z956 27)⟩⟩,⟨⟨Z174,Z1218,(R u110 (R u106 Z2372 106) 110),Z3665⟩,⟨(R u27 Z515 27),Z1519,Z2636,(R Z3962 u79 79)⟩,⟨(R u32 Z791 32),Z1818,(R u63 Z2815 63),Z4095⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2023,Z3158,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1022,Z2030,(R u110 Z3187 110)⟩,⟨Z180,(R Z1229 u96 96),Z2383,Z3694⟩,⟨(R u27 Z520 27),Z1544,Z2644,(R Z3969 u79 79)⟩,⟨(R u32 Z796 32),Z1847,Z2839,Z4104⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1068 85),Z2059,Z3318⟩,⟨Z396,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2413,Z3868⟩,⟨Z566,(R u37 (R u1 Z1678 1) 37),Z2687,Z3998⟩,⟨Z894,(R u101 Z1895 101),Z2900,Z4131⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),Z2181,Z3449⟩,⟨Z462,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2511,Z3922⟩,⟨(R Z616 u108 108),(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨Z929,(R u110 (R u101 Z1940 101) 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4154⟩⟩,⟨⟨Z152,(R u32 Z1193 32),(R u110 (R u101 Z2307 101) 110),Z3632⟩,⟨(R u106 Z498 106),(R u32 Z1503 32),(R Z2593 u122 122),Z3947⟩,⟨(R u32 Z780 32),Z1799,Z2794,Z4080⟩,⟨(R Z983 u91 91),(R u101 Z1996 101),(R (R Z3101 u108 108) u122 122),(R Z983 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1033,Z2036,(R Z3206 u122 122)⟩,⟨Z184,(R u57 (R u27 Z1239 27) 57),(R u63 Z2388 63),Z3756⟩,⟨(R u27 Z528 27),(R Z1552 u96 96),Z2675,(R Z3974 u79 79)⟩,⟨Z821,(R Z1866 u108 108),(R Z2856 u127 127),Z4108⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),(R u57 Z2080 57),Z3323⟩,⟨Z402,Z1319,Z2435,Z3899⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2691,Z4004⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z2906,Z4136⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3506⟩,⟨Z473,Z1440,Z2560,Z3930⟩,⟨(R (R Z668 u69 69) u79 79),Z1770,Z2766,Z4032⟩,⟨Z936,(R u37 Z1960 37),(R u121 Z2942 121),Z4163⟩⟩,⟨⟨Z159,(R u32 Z1199 32),(R u110 (R u106 Z2356 106) 110),Z3641⟩,⟨Z502,(R u32 Z1512 32),Z2613,Z3952⟩,⟨Z784,Z1809,Z2803,Z4086⟩,⟨Z990,(R u101 Z2000 101),(R u57 Z3111 57),Z990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1040,Z2045,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z188,(R u57 (R u27 Z1251 27) 57),(R u63 Z2392 63),Z3810⟩,⟨Z534,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2679,(R Z3979 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1870 u108 108),Z2863,Z4112⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1083 21),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨Z596,(R Z1734 u42 42),Z2700,Z4010⟩,⟨Z908,(R u37 Z1911 37),Z2910,Z4142⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1158 85),(R Z2218 u108 108),Z3522⟩,⟨Z486,(R u21 Z1452 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3934⟩,⟨(R u110 Z712 110),Z1775,Z2770,Z4041⟩,⟨(R u27 Z945 27),(R u37 Z1971 37),(R u121 Z3027 121),(R u27 Z945 27)⟩⟩,⟨⟨Z163,Z1205,(R u110 (R u106 Z2367 106) 110),Z3651⟩,⟨Z506,(R u32 Z1516 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3956⟩,⟨Z788,Z1814,Z2812,Z4092⟩,⟨(R (R Z1010 u28 28) u148 148),Z2017,(R u121 Z3137 121),(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1061 85),Z2050,Z3307⟩,⟨(R Z298 u69 69),Z1288,(R u63 Z2401 63),Z3824⟩,⟨(R (R Z561 u79 79) u91 91),Z1659,Z2683,Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4127⟩⟩,⟨⟨Z88,(R u85 Z1105 85),(R u110 (R u106 Z2150 106) 110),Z3412⟩,⟨(R u65 Z446 65),(R u27 Z1355 27),(R u110 Z2477 110),Z3916⟩,⟨Z612,Z1751,(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨Z924,(R u101 Z1934 101),(R u57 Z2925 57),Z4148⟩⟩,⟨⟨Z139,(R u32 Z1187 32),Z2222,Z3546⟩,⟨(R u106 Z492 106),(R u85 Z1482 85),(R Z2588 u122 122),(R Z3940 u79 79)⟩,⟨Z731,Z1791,Z2777,Z4045⟩,⟨Z959,(R u101 Z1985 101),Z3085,Z959⟩⟩,⟨⟨Z175,Z1220,(R u110 (R u106 Z2373 106) 110),Z3668⟩,⟨Z516,Z1525,Z2639,(R Z3963 u79 79)⟩,⟨Z792,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u63 Z2823 63),Z4096⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2025,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1023,Z2031,(R u110 Z3198 110)⟩,⟨Z181,(R Z1230 u96 96),(R u63 Z2385 63),Z3703⟩,⟨Z521,(R Z1547 u96 96),Z2645,(R Z3971 u79 79)⟩,⟨(R u32 Z797 32),Z1848,Z2842,Z4105⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1069 85),Z2061,Z3319⟩,⟨Z399,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2431 u79 79) u127 127),Z3895⟩,⟨Z567,(R u101 (R u65 Z1692 65) 101),Z2688,Z4000⟩,⟨Z896,(R u101 Z1896 101),Z2901,Z4133⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1111 85),Z2188,Z3488⟩,⟨Z465,Z1434,(R u121 Z2516 121),Z3923⟩,⟨(R Z617 u108 108),(R u106 Z1758 106),Z2753,Z4027⟩,⟨Z930,(R u101 Z1941 101),(R u121 Z2936 121),Z4155⟩⟩,⟨⟨Z155,Z1194,(R u110 (R u101 Z2310 101) 110),Z3633⟩,⟨Z499,(R u32 Z1504 32),Z2594,Z3948⟩,⟨Z781,Z1800,Z2796,Z4083⟩,⟨(R Z984 u91 91),(R u101 Z1997 101),(R (R Z3102 u108 108) u122 122),(R Z984 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1036,Z2042,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z185,(R u57 Z1242 57),Z2389,Z3757⟩,⟨(R u27 Z529 27),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z2676,(R Z3975 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),Z1867,(R Z2858 u127 127),Z4109⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1078 21),(R Z2086 u42 42),Z3325⟩,⟨Z403,Z1325,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3900⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1712,Z2692,Z4007⟩,⟨Z901,Z1905,Z2907,Z4137⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517⟩,⟨Z476,(R (R Z1441 u91 91) u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨(R (R Z670 u69 69) u79 79),Z1771,Z2767,Z4037⟩,⟨(R u27 Z941 27),(R u37 Z1961 37),(R u121 Z2943 121),(R u27 Z941 27)⟩⟩,⟨⟨Z160,(R u32 Z1200 32),(R u110 (R u106 Z2361 106) 110),Z3644⟩,⟨(R u106 Z503 106),(R u32 Z1513 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3953⟩,⟨(R u32 Z785 32),Z1810,Z2804,Z4087⟩,⟨Z992,Z2009,(R u57 Z3112 57),Z992⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1041,Z2047,Z3301⟩,⟨Z189,(R u121 Z1268 121),(R u63 Z2394 63),Z3811⟩,⟨Z542,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2680,Z3982⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),Z2869,Z4124⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),(R u121 Z2102 121),Z3351⟩,⟨(R u1 Z417 1),(R Z1338 u122 122),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3909⟩,⟨Z597,(R Z1737 u42 42),(R u37 (R u21 Z2710 21) 37),Z4012⟩,⟨Z920,(R (R Z1931 u46 46) u166 166),Z2911,Z4143⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),(R Z2219 u108 108),Z3524⟩,⟨Z488,(R u21 Z1456 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3935⟩,⟨(R u110 Z713 110),Z1785,Z2771,Z4042⟩,⟨Z946,(R u37 Z1972 37),(R u121 Z3028 121),Z946⟩⟩,⟨⟨Z164,Z1214,(R u110 (R u106 Z2368 106) 110),Z3661⟩,⟨Z512,Z1517,Z2623,Z3957⟩,⟨(R u32 Z789 32),Z1815,Z2813,Z4093⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,(R u121 Z3150 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),Z2054,(R (R Z3313 u96 96) u127 127)⟩,⟨Z333,Z1305,(R u63 Z2402 63),Z3825⟩,⟨(R (R Z563 u79 79) u91 91),(R u37 (R u1 Z1666 1) 37),Z2684,Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),(R u110 (R u106 Z2161 106) 110),Z3417⟩,⟨Z455,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2486 u108 108),Z3918⟩,⟨(R Z613 u108 108),(R u106 Z1752 106),(R u101 (R u85 Z2736 85) 101),Z4022⟩,⟨Z925,(R u110 (R u101 Z1936 101) 110),(R u57 Z2926 57),Z4149⟩⟩,⟨⟨Z141,Z1188,(R u37 Z2287 37),Z3547⟩,⟨(R u106 Z495 106),Z1496,(R Z2589 u122 122),Z3942⟩,⟨Z777,Z1796,Z2790,Z4046⟩,⟨Z969,(R u101 Z1986 101),Z3096,Z969⟩⟩,⟨⟨Z176,Z1221,(R u110 (R u106 Z2374 106) 110),Z3670⟩,⟨Z517,Z1532,Z2641,(R Z3964 u79 79)⟩,⟨(R u32 Z793 32),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u63 Z2824 63),Z4098⟩,⟨Z1016,Z2026,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1028,Z2034,(R u110 Z3200 110)⟩,⟨Z182,(R Z1232 u96 96),Z2386,Z3752⟩,⟨(R u27 Z522 27),(R Z1549 u96 96),Z2646,(R Z3972 u79 79)⟩,⟨Z814,Z1860,Z2851,Z4106⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1073 85),Z2064,Z3321⟩,⟨Z400,Z1315,(R (R Z2432 u79 79) u127 127),Z3896⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),Z2689,Z4001⟩,⟨Z897,(R u101 Z1898 101),Z2903,Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨Z470,Z1435,Z2537,Z3927⟩,⟨(R Z640 u5 5),Z1761,Z2764,Z4029⟩,⟨Z932,Z1958,(R u121 Z2937 121),Z4158⟩⟩,⟨⟨Z156,Z1195,(R u110 (R u101 Z2311 101) 110),Z3635⟩,⟨(R u106 Z500 106),Z1507,Z2607,Z3949⟩,⟨Z782,Z1801,Z2797,Z4084⟩,⟨(R Z988 u91 91),(R u101 Z1998 101),(R (R Z3104 u108 108) u122 122),(R Z988 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1037,Z2043,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z186,(R u57 Z1245 57),(R u63 Z2390 63),Z3773⟩,⟨(R u27 Z531 27),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z2677,(R Z3976 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1868 u108 108),Z2859,Z4110⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1080 21),(R u121 (R u106 Z2093 106) 121),Z3326⟩,⟨Z404,Z1328,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3905⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1724,Z2693,Z4008⟩,⟨Z902,(R u37 Z1906 37),Z2908,Z4139⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1142 21),(R (R Z2196 u59 59) u171 171),Z3519⟩,⟨(R Z481 u42 42),(R (R Z1442 u91 91) u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3932⟩,⟨Z671,Z1773,Z2768,Z4038⟩,⟨Z943,(R u37 Z1969 37),(R u121 Z2944 121),Z943⟩⟩,⟨⟨Z161,Z1201,(R u110 (R u106 Z2362 106) 110),Z3645⟩,⟨(R u106 Z504 106),(R u32 Z1514 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3954⟩,⟨Z786,Z1811,Z2806,Z4088⟩,⟨Z995,Z2011,(R u63 (R u57 Z3117 57) 63),Z995⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 (R Z1059 u5 5) 21),Z2048,Z3302⟩,⟨Z190,(R u121 Z1271 121),(R u63 Z2398 63),Z3820⟩,⟨Z547,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2681,Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u121 Z2106 121),Z3352⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),(R u110 Z2464 110),Z3913⟩,⟨Z599,(R u106 Z1749 106),(R u37 (R u21 Z2716 21) 37),Z4014⟩,⟨Z922,(R u101 Z1932 101),(R u57 Z2923 57),Z4144⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),(R Z2220 u108 108),Z3525⟩,⟨(R u106 Z489 106),(R (R Z1470 u31 31) u157 157),Z2583,Z3936⟩,⟨(R u110 Z715 110),Z1787,Z2775,Z4043⟩,⟨(R u27 Z954 27),(R u37 Z1974 37),(R u121 Z3039 121),(R u27 Z954 27)⟩⟩,⟨⟨Z172,Z1215,(R u110 Z2371 110),Z3663⟩,⟨Z513,Z1518,Z2630,Z3959⟩,⟨Z790,Z1817,(R u63 Z2814 63),Z4094⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2022,(R Z3155 u127 127),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1064 85),Z2056,(R (R Z3314 u96 96) u127 127)⟩,⟨Z336,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2404,Z3854⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 (R u1 Z1672 1) 37),Z2685,Z3994⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z2887,Z4129⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3427⟩,⟨Z459,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2488,(R Z3919 u79 79)⟩,⟨(R Z614 u108 108),(R u106 Z1753 106),(R u101 (R u85 Z2742 85) 101),Z4024⟩,⟨Z927,(R u101 Z1937 101),(R u57 Z2927 57),Z4150⟩⟩,⟨⟨Z149,Z1189,(R u37 Z2290 37),Z3602⟩,⟨Z496,Z1500,(R Z2591 u122 122),Z3943⟩,⟨Z778,Z1797,Z2791,Z4048⟩,⟨Z972,(R u101 Z1987 101),(R (R Z3099 u108 108) u122 122),Z972⟩⟩,⟨⟨Z177,Z1224,(R u110 Z2379 110),Z3689⟩,⟨(R u27 Z518 27),Z1533,Z2642,(R Z3967 u79 79)⟩,⟨(R u32 Z794 32),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2829,Z4099⟩,⟨Z1017,Z2028,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z1017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
