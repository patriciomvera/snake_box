import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9076653869361651826838) (lf 14967038159) (lf 123157516910646)) (node (lf 99516339626117) (lf 140200686117051) (lf 17114783959) (lf 99516339626117)) (node (lf 999903581619568782) (lf 15906611405) (lf 3522857) (lf 999903581619568782)) (node (lf 15906218149) (lf 15101272279) (lf 3408225) (lf 15906218149))) (node (node (lf 11208302727) (lf 1548349) (lf 1013431976714764496) (lf 139653010145376)) (node (lf 10268893319) (lf 1441187619047702576) (lf 1711436586065690684) (lf 10268893319)) (node (lf 12953329817) (lf 6510223377) (lf 3408183) (lf 12953329817)) (node (lf 1450033) (lf 68725718605909) (lf 3482023) (lf 1450033))) (node (node (lf 83572078723204) (lf 95509714816837451367415836) (lf 16980484269) (lf 83572078723204)) (node (lf 1261025489527685128) (lf 5704884293) (lf 1148555360443678942) (lf 1261025489527685128)) (node (lf 3557072901) (lf 14698586323) (lf 3211591) (lf 3557072901)) (node (lf 3557187603) (lf 139103053766813) (lf 3539327) (lf 3557187603))) (node (node (lf 7674638256168252850316) (lf 139100905906333) (lf 1007699) (lf 7674638256168252850316)) (node (lf 10478164998020239958028) (lf 1794255) (lf 3383707) (lf 10478164998020239958028)) (node (lf 162730942447624) (lf 1761367) (lf 3375445) (lf 162730942447624)) (node (lf 846777897163571348) (lf 69825498701911) (lf 98966515908636) (lf 846777897163571348)))) (node (node (node (lf 9798992004) (lf 12416639157) (lf 1843297) (lf 116561118134336)) (node (lf 6641530511650192507012) (lf 12953575599) (lf 2056315) (lf 6641530511650192507012)) (node (lf 53328528777241) (lf 7449862223) (lf 3260715) (lf 53328528777241)) (node (lf 4228259887) (lf 123709622493337) (lf 3539297) (lf 4228259887))) (node (node (lf 11208417415) (lf 68723570860061) (lf 1013430876934635680) (lf 11208417415)) (node (lf 118209782161559) (lf 106115691421873) (lf 139104127525053) (lf 118209782161559)) (node (lf 15101075617) (lf 14027448465) (lf 3178813) (lf 15101075617)) (node (lf 11215908654132681342992) (lf 53332555767837) (lf 3187075) (lf 11215908654132681342992))) (node (node (lf 95117487743109) (lf 103916399665309) (lf 17114718415) (lf 95117487743109)) (node (lf 119309428007049) (lf 5839118407) (lf 1148553160883421374) (lf 119309428007049)) (node (lf 1368103) (lf 1531274456545771588) (lf 3375433) (lf 1368103)) (node (lf 12550840499) (lf 139103322218701) (lf 105562780467216) (lf 12550840499))) (node (node (lf 10134659219) (lf 35738356244535) (lf 679987) (lf 10134659219)) (node (lf 12819112087) (lf 6241787981) (lf 3375385) (lf 12819112087)) (node (lf 1433773) (lf 1540282755446259734) (lf 3490133) (lf 1433773)) (node (lf 1499191) (lf 12913288357932669026382) (lf 117658213859356) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 12953526453) (lf 53332555735073) (lf 117661971955796)) (node (lf 47830433718291) (lf 140200551866551) (lf 8523833403) (lf 47830433718291)) (node (lf 53328528744465) (lf 16040730831) (lf 3211569) (lf 53328528744465)) (node (lf 11879702695) (lf 6376104027) (lf 3539301) (lf 11879702695))) (node (node (lf 1677795335) (lf 35738221912093) (lf 195720318304292) (lf 1677795335)) (node (lf 14429642887) (lf 869299194305118368) (lf 139104060407996) (lf 14429642887)) (node (lf 106113677893777) (lf 15101206673) (lf 3350935) (lf 106113677893777)) (node (lf 106114751766673) (lf 68725718556749) (lf 3441021) (lf 106114751766673))) (node (node (lf 96216999387271) (lf 106115557138589) (lf 1958125) (lf 96216999387271)) (node (lf 7969822186296669536392) (lf 4765294601) (lf 3293443) (lf 7969822186296669536392)) (node (lf 100617059360903) (lf 186923151433796) (lf 3539273) (lf 100617059360903)) (node (lf 1482805) (lf 121510330736797) (lf 139647641436176) (lf 1482805))) (node (node (lf 99516339626131) (lf 69823350956079) (lf 2023603) (lf 99516339626131)) (node (lf 10403111055) (lf 7315497029) (lf 3490073) (lf 10403111055)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 3424599) (lf 4094042157)) (node (lf 1396149973036711958) (lf 140202833862871) (lf 139648446742556) (lf 1396149973036711958)))) (node (node (node (lf 11074183301) (lf 4228358203) (lf 1585320401323032608) (lf 139652204838996)) (node (lf 47832446984211) (lf 17114325175) (lf 17114816731) (lf 47832446984211)) (node (lf 10805813393) (lf 16040845519) (lf 3473717) (lf 10805813393)) (node (lf 11745419407) (lf 1810525) (lf 3244399) (lf 11745419407))) (node (node (lf 139273) (lf 68723570810925) (lf 8389501005) (lf 139273)) (node (lf 18143619768329) (lf 1613893) (lf 1720444884831944766) (lf 18143619768329)) (node (lf 123708011454617) (lf 5704933395) (lf 3473729) (lf 123708011454617)) (node (lf 864788446912544912) (lf 123709890978005) (lf 3359103) (lf 864788446912544912))) (node (node (lf 13892706439) (lf 139101174472861) (lf 1941713) (lf 13892706439)) (node (lf 12550643867) (lf 180325276221448) (lf 3449251) (lf 12550643867)) (node (lf 3288653833) (lf 990910679573217428) (lf 3260747) (lf 3288653833)) (node (lf 1387141674136125476) (lf 1826911) (lf 116558433779736) (lf 1387141674136125476))) (node (node (lf 117108525703317) (lf 11732696719620923932718) (lf 137455463973042) (lf 117108525703317)) (node (lf 14966841495) (lf 15906513101) (lf 3227943) (lf 14966841495)) (node (lf 12685025453) (lf 9076798001593970114710) (lf 3277149) (lf 12685025453)) (node (lf 7010591510958326464662) (lf 17114603743) (lf 1474612) (lf 7010591510958326464662))))) (node (node (node (node (lf 1106053) (lf 9076653868811560468630) (lf 17114587351) (lf 1490998)) (node (lf 117108525670533) (lf 106115691372719) (lf 17114783927) (lf 117108525670533)) (node (lf 999903581619536014) (lf 5436465223) (lf 3162411) (lf 999903581619536014)) (node (lf 15906349229) (lf 123709622509721) (lf 3440993) (lf 15906349229))) (node (node (lf 13355786375) (lf 35738222026805) (lf 1013431976714764448) (lf 2064508)) (node (lf 12282175639) (lf 1441187619047702560) (lf 1711436586065559612) (lf 12282175639)) (node (lf 15100813465) (lf 12396644407632502292496) (lf 3424567) (lf 15100813465)) (node (lf 4362477615) (lf 68725718605853) (lf 3391859) (lf 4362477615))) (node (node (lf 1155085) (lf 106115557187765) (lf 15906480301) (lf 1155085)) (node (lf 153933775577096) (lf 5704818693) (lf 1148555360443678910) (lf 153933775577096)) (node (lf 434213) (lf 14295916691) (lf 3227975) (lf 434213)) (node (lf 3959873587) (lf 123709890928845) (lf 83572547584016) (lf 3959873587))) (node (node (lf 7674638256168252850312) (lf 7084401006900703232156) (lf 1007667) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 14631420108) (lf 3326221) (lf 6936696433977169445004)) (node (lf 162730942431240) (lf 1540282755446358086) (lf 3391829) (lf 162730942431240)) (node (lf 828761849185206420) (lf 69825498701903) (lf 100066027552796) (lf 828761849185206420)))) (node (node (node (lf 1089541) (lf 12953526455) (lf 53332690051153) (lf 1572928)) (node (lf 7822122132367603810436) (lf 140200686117039) (lf 8523849851) (lf 7822122132367603810436)) (node (lf 35736342732817) (lf 7449731087) (lf 3309867) (lf 35736342732817)) (node (lf 4228243495) (lf 14564368537) (lf 3391845) (lf 4228243495))) (node (node (lf 13355901063) (lf 35738221977645) (lf 6644342821) (lf 13355901063)) (node (lf 12282159251) (lf 106115557171361) (lf 139105000063196) (lf 12282159251)) (node (lf 88521223381137) (lf 15101206733) (lf 3277117) (lf 88521223381137)) (node (lf 106114751783057) (lf 68725987057741) (lf 3219847) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 17114718383) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 5839052807) (lf 3195139) (lf 6789122479188201341064)) (node (lf 3691372583) (lf 186923151433810) (lf 3408201) (lf 3691372583)) (node (lf 12148170899) (lf 123709890863261) (lf 116557896908816) (lf 12148170899))) (node (node (lf 7748434236364146507923) (lf 69823350956091) (lf 1666398938913718322) (lf 7748434236364146507923)) (node (lf 14966595735) (lf 7315529805) (lf 3408153) (lf 14966595735)) (node (lf 1532077) (lf 122610110882003) (lf 3539285) (lf 1532077)) (node (lf 30239992635415) (lf 123710025195735) (lf 123155772080156) (lf 30239992635415)))) (node (node (node (lf 11074084997) (lf 12416622745) (lf 12986944728738600452128) (lf 123159530176596)) (node (lf 30238247673863) (lf 17114325179) (lf 17114833147) (lf 30238247673863)) (node (lf 53330676293657) (lf 14966972615) (lf 3375413) (lf 53330676293657)) (node (lf 12819243183) (lf 104576584825608357357961242) (lf 3178861) (lf 12819243183))) (node (node (lf 1677795333) (lf 68723839311917) (lf 195719646969892) (lf 1677795333)) (node (lf 14429905047) (lf 869299194305052832) (lf 2089087) (lf 14429905047)) (node (lf 123705863938193) (lf 1728595) (lf 3375425) (lf 123705863938193)) (node (lf 12953460909) (lf 68725718556701) (lf 3473789) (lf 12953460909))) (node (node (lf 11745239183) (lf 139101174472885) (lf 16040960177) (lf 11745239183)) (node (lf 7969822190145161576584) (lf 180325276237892) (lf 3326211) (lf 7969822190145161576584)) (node (lf 11678310534) (lf 119311307530389) (lf 3162443) (lf 11678310534)) (node (lf 1387141674136125476) (lf 139103053717661) (lf 85772107743256) (lf 1387141674136125476))) (node (node (lf 117108525670547) (lf 69823216705591) (lf 2056403) (lf 117108525670547)) (node (lf 12819062935) (lf 7315628109) (lf 3522841) (lf 12819062935)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 3490135) (lf 7315267629)) (node (lf 1396146124410372118) (lf 15101321431) (lf 100067638165556) (lf 1396146124410372118)))) (node (node (node (lf 13221666949) (lf 12819341499) (lf 123710025179297) (lf 123159664394326)) (node (lf 47832446984199) (lf 17114325167) (lf 17114816699) (lf 47832446984199)) (node (lf 12953329821) (lf 1712209) (lf 3506485) (lf 12953329821)) (node (lf 16040452263) (lf 53332555817045) (lf 3285391) (lf 16040452263))) (node (node (lf 204809) (lf 68723570810909) (lf 8389500973) (lf 204809)) (node (lf 1261025489527685128) (lf 630853) (lf 1720444884026638398) (lf 1261025489527685128)) (node (lf 1351717) (lf 6107619411) (lf 3506497) (lf 1351717)) (node (lf 1466419) (lf 139103322218715) (lf 3383707) (lf 1466419))) (node (node (lf 82209907429036952849072136) (lf 103915996946589) (lf 1941681) (lf 82209907429036952849072136)) (node (lf 14698127515) (lf 181425459019852) (lf 3457285) (lf 14698127515)) (node (lf 3288637449) (lf 972894631594852500) (lf 3293515) (lf 3288637449)) (node (lf 169328817643556) (lf 53332690034775) (lf 117657945423896) (lf 169328817643556))) (node (node (lf 99516071190661) (lf 11732696719070832541742) (lf 2089207) (lf 99516071190661)) (node (lf 855771900466610318) (lf 14832738501) (lf 3408169) (lf 855771900466610318)) (node (lf 15906250925) (lf 123709622509781) (lf 3211615) (lf 15906250925)) (node (lf 9076653869361651925158) (lf 14967070935) (lf 139650057355316) (lf 9076653869361651925158))))) (node (node (node (node (lf 1204357) (lf 106115288719541) (lf 17114587343) (lf 138550679928886)) (node (lf 117110136348821) (lf 12953575607) (lf 16577650871) (lf 117110136348821)) (node (lf 1318945) (lf 7449747535) (lf 3195179) (lf 1318945)) (node (lf 1433647) (lf 14564384921) (lf 3490145) (lf 1433647))) (node (node (lf 11208351879) (lf 68723839311931) (lf 1013431976714698912) (lf 2080894)) (node (lf 14429659287) (lf 1441187619047604256) (lf 14020088513050138345532) (lf 14429659287)) (node (lf 12953329809) (lf 15101206735) (lf 3506487) (lf 12953329809)) (node (lf 4362477613) (lf 53332555767885) (lf 3252619) (lf 4362477613))) (node (node (lf 9887797121271134814221) (lf 106115557187741) (lf 1957999) (lf 9887797121271134814221)) (node (lf 101715631349909) (lf 13691822212) (lf 1148555360443547838) (lf 101715631349909)) (node (lf 303109) (lf 14698602707) (lf 3293511) (lf 303109)) (node (lf 3691405331) (lf 139103322218709) (lf 85771570872336) (lf 3691405331))) (node (node (lf 7674638256168252833928) (lf 9298023808194401632412) (lf 811091) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 1679437) (lf 3457297) (lf 8117288054694580748428)) (node (lf 483373) (lf 1540282755446358038) (lf 3424597) (lf 483373)) (node (lf 846776247694688404) (lf 69825364451415) (lf 105563585773596) (lf 846776247694688404)))) (node (node (node (lf 9592613182895642705925) (lf 12416639129) (lf 53332690051105) (lf 138551351017536)) (node (lf 1237015) (lf 17114341567) (lf 8389615675) (lf 1237015)) (node (lf 53330676293661) (lf 14027448519) (lf 3326251) (lf 53330676293661)) (node (lf 7449468967) (lf 15101272217) (lf 3424613) (lf 7449468967))) (node (node (lf 13356032135) (lf 35738221977629) (lf 7315431461) (lf 13356032135)) (node (lf 118209782145171) (lf 106115557105825) (lf 139105000063164) (lf 118209782145171)) (node (lf 106113677893785) (lf 123709085556881) (lf 3211583) (lf 106113677893785)) (node (lf 12953460911) (lf 53332555702301) (lf 3391869) (lf 12953460911))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 16040714415) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 1468220762757849094) (lf 3227907) (lf 7969714099905612644488)) (node (lf 3691307015) (lf 186922681647172) (lf 3424585) (lf 3691307015)) (node (lf 12550856883) (lf 139103322218653) (lf 123154966773776) (lf 12550856883))) (node (node (lf 99516071190675) (lf 35738356211759) (lf 2056439) (lf 99516071190675)) (node (lf 14966595727) (lf 5436448781) (lf 3424537) (lf 14966595727)) (node (lf 1532079) (lf 122610110881943) (lf 3359063) (lf 1532079)) (node (lf 34638307581975) (lf 15101321435) (lf 1277980) (lf 34638307581975)))) (node (node (node (lf 13221568645) (lf 12953526425) (lf 1585320401457348640) (lf 1736788)) (node (lf 47830433718279) (lf 12819292335) (lf 16980599003) (lf 47830433718279)) (node (lf 53330676293649) (lf 16040714439) (lf 3391797) (lf 53330676293649)) (node (lf 16040468655) (lf 14967087323) (lf 3342701) (lf 16040468655))) (node (node (lf 1677795333) (lf 68723839311901) (lf 195720318058532) (lf 1677795333)) (node (lf 118209782145159) (lf 869299194036617376) (lf 1720444884832075870) (lf 118209782145159)) (node (lf 123708011454621) (lf 5839167571) (lf 3408193) (lf 123708011454621)) (node (lf 11879686289) (lf 68725718491165) (lf 3506557) (lf 11879686289))) (node (node (lf 13892722831) (lf 106115557073053) (lf 1958097) (lf 13892722831)) (node (lf 7969822190145161560200) (lf 180324605132808) (lf 3350935) (lf 7969822190145161560200)) (node (lf 3288653861) (lf 121510599237781) (lf 3195211) (lf 3288653861)) (node (lf 169328817643570) (lf 139103053652125) (lf 98966247473176) (lf 169328817643570))) (node (node (lf 117110136283283) (lf 69823216672815) (lf 2056371) (lf 117110136283283)) (node (lf 14966546583) (lf 14027432133) (lf 3490077) (lf 14966546583)) (node (lf 7315365933) (lf 9076770979996205891734) (lf 3539287) (lf 7315365933)) (node (lf 1396149973036613654) (lf 140202833862863) (lf 105565196386356) (lf 1396149973036613654)))) (node (node (node (lf 13221798021) (lf 12819325083) (lf 123710025113761) (lf 1753174)) (node (lf 10256632912558071889926) (lf 1581121) (lf 2072701) (lf 10256632912558071889926)) (node (lf 15100813469) (lf 6510223439) (lf 3522869) (lf 15100813469)) (node (lf 16040583343) (lf 68725987057755) (lf 3309935) (lf 16040583343))) (node (node (lf 84122371432583) (lf 68723570745373) (lf 1639378441399271468) (lf 84122371432583)) (node (lf 153933775577110) (lf 696389) (lf 14093884496544365527102) (lf 153933775577110)) (node (lf 3557138469) (lf 5839151123) (lf 3522881) (lf 3557138469)) (node (lf 3691421747) (lf 139103053766869) (lf 3408255) (lf 3691421747))) (node (node (lf 6493974569610265067656) (lf 139100905971885) (lf 130857723101360) (lf 6493974569610265067656)) (node (lf 981886983818403986) (lf 1695949) (lf 3514795) (lf 981886983818403986)) (node (lf 162730942447652) (lf 990909030104334484) (lf 3342667) (lf 162730942447652)) (node (lf 103916265447573) (lf 69825498701915) (lf 123155503644696) (lf 103916265447573))) (node (node (lf 117108257235077) (lf 106115691405495) (lf 2023639) (lf 117108257235077)) (node (lf 999887088542466190) (lf 15906480325) (lf 3424553) (lf 999887088542466190)) (node (lf 12684992677) (lf 14564384981) (lf 3318163) (lf 12684992677)) (node (lf 9076653869361651925142) (lf 17114587355) (lf 105565330604086) (lf 9076653869361651925142))))) (node (node (node (node (lf 1204359) (lf 101717107974297) (lf 9371954918371161194702) (lf 139650191573046)) (node (lf 117110136283269) (lf 140200686117047) (lf 16510550200) (lf 117110136283269)) (node (lf 35736342732825) (lf 6375989319) (lf 3244331) (lf 35736342732825)) (node (lf 3288719399) (lf 15101272277) (lf 3514795) (lf 3288719399))) (node (node (lf 13355835527) (lf 68723570860085) (lf 1013431976446263456) (lf 139654889193596)) (node (lf 100615582834823) (lf 1441187618913386528) (lf 1711436585126035516) (lf 100615582834823)) (node (lf 15100813457) (lf 123709085573265) (lf 3522871) (lf 15100813457)) (node (lf 4362477585) (lf 68725987057749) (lf 3449251) (lf 4362477585))) (node (node (lf 86321394720901) (lf 139101174472891) (lf 201218077605934) (lf 86321394720901)) (node (lf 119307817394325) (lf 1630279) (lf 1148555359906676926) (lf 119307817394325)) (node (lf 11544076420) (lf 1744981) (lf 3342663) (lf 11544076420)) (node (lf 12282405043) (lf 123709890928797) (lf 100065222246416) (lf 12282405043))) (node (node (lf 1812127763) (lf 1564735) (lf 811059) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 5436448837) (lf 3162391) (lf 8117414157133615939732)) (node (lf 163831125229612) (lf 1540278906820018198) (lf 3473749) (lf 163831125229612)) (node (lf 846777897163456660) (lf 69825364418639) (lf 116558702215196) (lf 846777897163456660)))) (node (node (node (lf 9463472261) (lf 106115288703129) (lf 53332689952801) (lf 139650862661696)) (node (lf 30238247673875) (lf 12819325111) (lf 8523833435) (lf 30238247673875)) (node (lf 35736342700049) (lf 14966989007) (lf 3178801) (lf 35736342700049)) (node (lf 7449600047) (lf 1008925627905638552) (lf 3457381) (lf 7449600047))) (node (node (lf 1677795335) (lf 68723839311925) (lf 195720318304324) (lf 1677795335)) (node (lf 12282159239) (lf 869299194305118384) (lf 139104999932092) (lf 12282159239)) (node (lf 123705863938201) (lf 14027432081) (lf 3277119) (lf 123705863938201)) (node (lf 11879702673) (lf 68725987057693) (lf 3416479) (lf 11879702673))) (node (node (lf 9731956871) (lf 106115557138605) (lf 139654017433774) (lf 9731956871)) (node (lf 7969822190145161576596) (lf 13826056326) (lf 3252619) (lf 7969822190145161576596)) (node (lf 1324087980348203014) (lf 1531274456545771588) (lf 3457353) (lf 1324087980348203014)) (node (lf 12282388627) (lf 139103053717709) (lf 1179664) (lf 12282388627))) (node (node (lf 117108257235091) (lf 69823350956087) (lf 2023635) (lf 117108257235091)) (node (lf 14966841505) (lf 6241755205) (lf 3473689) (lf 14966841505)) (node (lf 12483674284) (lf 9076798002144061571270) (lf 3408215) (lf 12483674284)) (node (lf 1396149973036711974) (lf 123710025162959) (lf 138548935098396) (lf 1396149973036711974)))) (node (node (node (lf 11074117765) (lf 864792845495992472) (lf 1585320401457250336) (lf 138552693194836)) (node (lf 47832447000599) (lf 140200551833775) (lf 16980598971) (lf 47832447000599)) (node (lf 10805813401) (lf 13893165199) (lf 3424565) (lf 10805813401)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 3211631) (lf 12819226791))) (node (node (lf 1677860873) (lf 33538661785629) (lf 1941613) (lf 1677860873)) (node (lf 1253401) (lf 869298094524989600) (lf 1720444884832075838) (lf 1253401)) (node (lf 123705863905425) (lf 6107603027) (lf 3440961) (lf 123705863905425)) (node (lf 12953460881) (lf 105181121517887267174711324) (lf 3539325) (lf 12953460881))) (node (node (lf 11745222791) (lf 139101174472877) (lf 1958065) (lf 11745222791)) (node (lf 10537361555) (lf 180325276237832) (lf 3416479) (lf 10537361555)) (node (lf 2617548809) (lf 990910679573217476) (lf 3244363) (lf 2617548809)) (node (lf 169328347856932) (lf 8265136760400524181660) (lf 100065759117336) (lf 169328347856932))) (node (node (lf 99516339658901) (lf 11732417495893935570990) (lf 1728691) (lf 99516339658901)) (node (lf 12819030159) (lf 14832771277) (lf 3211559) (lf 12819030159)) (node (lf 11879686309) (lf 9076798002144061472918) (lf 3359067) (lf 11879686309)) (node (lf 101717107859607) (lf 15101321423) (lf 123157382692916) (lf 101717107859607)))) (node (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 123709890961569) (lf 1835104)) (node (lf 10268893331) (lf 11806208975238779502624) (lf 1711436586065690716) (lf 10268893331)) (node (lf 10805780625) (lf 6510223437) (lf 3359031) (lf 10805780625)) (node (lf 8781505959783715618958) (lf 53332555816989) (lf 3342703) (lf 8781505959783715618958))) (node (node (lf 84122371432581) (lf 95507501207548606221221916) (lf 16980484301) (lf 84122371432581)) (node (lf 153933305790472) (lf 565253) (lf 140204578693311) (lf 153933305790472)) (node (lf 368677) (lf 14430150867) (lf 3547567) (lf 368677)) (node (lf 3959857203) (lf 121510733455517) (lf 3441023) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 139100905971869) (lf 1007715) (lf 7674566190327676371080)) (node (lf 1286173) (lf 1794253) (lf 3547567) (lf 1286173)) (node (lf 162730271342600) (lf 990910679573102740) (lf 3178833) (lf 162730271342600)) (node (lf 846777897163571364) (lf 53332690001999) (lf 1245208) (lf 846777897163571364))) (node (node (lf 117110136316053) (lf 12953575611) (lf 2023607) (lf 117110136316053)) (node (lf 999903581619568790) (lf 13758931085) (lf 3457321) (lf 999903581619568790)) (node (lf 11611185293) (lf 119311441764505) (lf 3375457) (lf 11611185293)) (node (lf 9076626847213796245654) (lf 140202699579599) (lf 116560447045686) (lf 9076626847213796245654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7e60fc84710401 0x13b4100c5a70b05 0x7f2315c4150c53 0x122c25c462d838e) (w 0x18c619a83648c5f 0x18ce140828b02dd 0x162a31ac4610971 0x15b41b446378b5e)) (q (w 0x18e606084e909c2 0xdba31dc1bd03a9 0x15b231ec48107fe 0x16ec28f463f8b76) (w 0x16b2321c4e90c83 0x191e2c086458b5e 0x10e41d58415093e 0x9d40a581ee8c93))) (q (q (w 0x1334267850702ce 0x25c05e464b8002 0x11bc23984c08c9b 0xd6400d82c48c9f) (w 0x194e1a083570ca3 0xd9432ac63f09d1 0x12e423181f08caf 0x136426e85bf0a4a)) (q (w 0xb8a32cc5710ae6 0x19761fb865b87da 0xd6232fc46906c9 0x12aa330c4ab08e6) (w 0xcd41a546638926 0x29424083728ccb 0x19a62dd85b88ccf 0xdc61b8846f06ed)))) (q (q (q (w 0x9fe13f828902dd 0x1582144c493095d 0x14d21bbc56d0b76 0x16ac2aa466b8b5e) (w 0x19be12982888cdb 0x16e4338c5bb0afd 0x19d62d385168ce7 0x7f233bc4650865)) (q (w 0x158a33cc4830532 0x19f62c0867b8b5e 0x16122b6c6710ad9 0x19c629d85858b0e) (w 0x159233fc66b0a29 0xfcc1b946818b4e 0x1a1623084b48d07 0x12e2343c4930959))) (q (q (w 0x16ec299468984de 0x1a3632085328d17 0x75a347c47103c1 0x137427a4691837a) (w 0x142c2be855a89eb 0x121a349c16705b6 0x11fc243469588fa 0x1d40e581e08d2f)) (q (w 0x1a6e12984ae8d33 0x14360b384d50a19 0x199a34ec25f095d 0x45c06646678806) (w 0x1a861e983588d3f 0x1452351c17702dd 0x10fc25846a58b5e 0x146a1eac3d50d4f))))) (q (q (q (q (w 0x75c354c5690b0e 0x16842b346ab869a 0x10cc356c34d0b1e 0x1ac612f81e08d5f) (w 0x16e2148c29102dd 0x11a41a7468b8d16 0x161c2b4434f83b2 0x1ad621b84b08d67)) (q (w 0x12e21b8c3f306e1 0x11dc0ff46b7891e 0xf2421046b988de 0x142e28581668d77) (w 0x1a7235ec47b090d 0x18d41b246bf879a 0x1ac60e386b08d83 0x1b0e0968259056d))) (q (q (w 0x16c2346c68d0545 0x169c2d846758cea 0x1b1e33a84a28d8b 0xebc25146c983b6) (w 0x175410485d68d97 0x83410985f28baf 0x9bc0f745d78bae 0x9bc34681ee8d9b)) (q (w 0x19ae33585ac8d1b 0x16bc27d46cf8546 0x169c29b46d18a2a 0x1b1c0e946d389fa) (w 0x165a36ac23b075e 0x165e22382db0cda 0x15322b8c5a70ae1 0x19b62c1854d8b4e)))) (q (q (q (w 0x1b6620b86d785ae 0x148a36dc4930981 0x7bc291c5bf0b4e 0x169426646dd8972) (w 0x1b8600085070dbf 0x13f2371c25d02dd 0x92c37146e58b4e 0x436f85568dc7)) (q (w 0x16b425146df85b6 0x191c25146e789ae 0x74a374c4190c8f 0x117c21846eb837a) (w 0x1bbe0e381e28ddb 0x152a378c3e106c5 0xe5a379c5630b5e 0x7ba1cbc0db0782))) (q (q (w 0x9840b746f5837a 0x50c219424d849a 0x134e26a84d28def 0x162c1a48465085d) (w 0x152c217c4d70ac6 0xa3c0be816e89ab 0x71c31681e303c2 0x15ce2c385728b17)) (q (w 0xea41a546f98a4a 0x1bf624584a28df7 0x19c620a86710545 0xa8a37fc6cf0945) (w 0x1052380c1d50cfe 0x126c0b746478c8e 0x1c0e33584a08937 0x13ca37cc6f903e5)))))) (q (q (q (q (q (w 0x1c1606184f389be 0xadc15a825504fd 0xaf41a447078236 0x1a0634085b08e13) (w 0x128c385c4610695 0x136426e85b10ad2 0x226ec5170a36 0xd2a266c4cf099a)) (q (w 0x16c423484d90aca 0x133e26e84a303aa 0x30a26cc4eb0185 0xa140fe45178c56) (w 0x3fe06c80fe8acb 0xb522d8c0370181 0x8bc267462b8076 0x1c360e381de899f))) (q (q (w 0x1402100c20109f9 0x137c29344fd89be 0x137e26f851c8a03 0x1bba28ec6e102cd) (w 0x19b420c45278412 0x118c26e81d48dc3 0x59a267c4cf045e 0x1a041a544dd8a0e)) (q (w 0x155e2ab82da8a0f 0x5ba121c24302dd 0x1794124c25b0492 0x14542d784ea84b7) (w 0x1c3e00c81e08ddf 0x153a388c17d03c1 0x1c4e277854f8b42 0x118c34447158186)))) (q (q (q (w 0x147c2dc86cd0e2f 0x44c20b857f09c2 0x135c2b1835089c3 0x158e104870c8a3f) (w 0x10622dcc5370549 0x18b238cc0c30c52 0x4242f2471b8412 0x118c25c471d8226)) (q (w 0x190c060471f8d9a 0x1c8633d84ea8c87 0x168427f4723869a 0x1052392c4ef09ff) (w 0x42420a47278752 0x1cae26f81d68e53 0x1cb61a587210179 0x302397c7210695))) (q (q (w 0x169c27647318126 0x130a2d3c53709db 0x1bbc0eb47338926 0x30a39bc0c30e6b) (w 0xec0604035806a 0x122c13786fe8e73 0x1cee0a1815e8dff 0x1cf60ea84630945)) (q (w 0x135e26b85150b5a 0xda61b4856d082d 0x1aa28ac7130181 0x35e039806b81ae) (w 0x1cf22d6c7050b11 0xdca389c5b50a36 0x69c153473d867e 0x90e12782428e7f))))) (q (q (q (q (w 0x7f20bec17d04c9 0x10c23a0c20d0146 0x128a3a1c1d708ce 0x8ec1d986650d02) (w 0xac40d582428d03 0xe0434a4745856a 0x11d40bb81de8e8f 0xad20bbc17b095a)) (q (w 0x14c031417b835a 0x1d2e1d9834a8e93 0xb623a6c387090d 0x1b142c646f38de6) (w 0x71c38785628b1b 0xd141f5836e8d8b 0x19de33b834c8e1f 0xdde31883770695))) (q (q (w 0x916122825502dd 0x5ba12ac3f90989 0x6cc15b474f8366 0x2ee39780ba8ea3) (w 0x128a397c2bd0699 0x77a3a9c3b30a0e 0x5ae0b581c9028e 0x1d56015802d03fd)) (q (w 0x1ae40fe819702a5 0xecc1a746b988ee 0xa0c122434f8476 0x90a3abc2b5056e) (w 0x93c3a84759835a 0x1d6e21b84ac8ea3 0xac415b81b304fd 0x1d7e19284268ebb)))) (q (q (q (w 0x109a3b0c3f3084d 0x10a23b1c32507de 0x163425247658796 0x14641a744a5886a) (w 0x16842c7434f8ace 0x34c00880ce8b1b 0x78410d817c8ecf 0x64415a417d83c6)) (q (w 0x1da6127824304fe 0xac415b81b104fd 0x6ac029819e8ed7 0x93c121876904fe) (w 0x11d40f047698ed6 0x11d43ad84348edb 0x1d6e0f381e10276 0xadc13e82830e9d))) (q (q (w 0x146c0ec474f8562 0x15a437b858708ce 0xecc2d083490b1e 0xd3e0a182bd069e) (w 0x87a2b4c27d02dd 0xdec39e421f81b2 0x4400981e68b1f 0x36606c80e68e7b)) (q (w 0x39e30a83350c39 0x724351c1930d45 0x1dbe15b81e103ce 0x5ea3b8c07f06b5) (w 0x134c00047738c66 0x1dd601c82d889a7 0xadc15a82830485 0x1de602981028eef))))))) (q (q (q (q (q (q (w 0x992148c2970521 0x66c0fd477b82da 0x120c24982970986 0x18b40cb81fe8efb) (w 0x1c440f14197838e 0x14f629f853c8e23 0x117229fc33100c9 0x65c2c544a98952)) (q (w 0x71c3be86e28b17 0x1dfe24d84c28efb 0x96010802500b9 0x1e06094827f0569) (w 0x1e0e00380030115 0x5ea3c2c02903f5 0x95c123816f0506 0x1e1e0ca849a82f7))) (q (q (w 0x1e2612b824702dd 0x6563c481950e65 0xd6a1bbc33506ed 0x1f406a878b802a) (w 0x28c06740d588de 0x181411a85e28f1b 0x1314225849a8f1f 0x8d42f647918992)) (q (w 0x28c33c47938c46 0x1d643a74795838e 0xa4c26247778eee 0xac23cbc49b02de) (w 0x13223b7c2530ede 0x51a263c4c708da 0x1c6a0bfc01702fe 0x81c3ca44c988fe)))) (q (q (q (w 0x1b1610486c48e37 0x5da3a0c47f0e81 0x4943b5417784ba 0x1ae623786b88ed7) (w 0x23b4c1250ed1 0x132c00044d189a2 0x3626d800c8003 0x59a265c50302cd)) (q (w 0x14240b344db8a0a 0x140e2a982da82cf 0xb6a282c55505b5 0x156c16d45098ab2) (w 0xb6e2ae82da8aa7 0x11aa1c9c5770725 0x16ec1c9446b8b46 0x11ae2d7846a8727))) (q (q (w 0x32272c5a109c9 0x161c278400d8b42 0x139e2d484e689e3 0x140a265c5a90995) (w 0x16ac00045038b52 0x136e2d584da8003 0x13e2282c5ab0a09 0x16942a144f98b4a)) (q (w 0x59e2cd81668a87 0x1512284c59b0a11 0x15f426845458afa 0x154e2be855289a3) (w 0x194a271c53109c5 0xaa40ca453185be 0xaa611d834e832b 0x10d21a7c1430e85))))) (q (q (q (q (w 0x8bc2f745558286 0x4c0a34559845a 0x7c22adc1e30e22 0x1a4a2aec5c10a02) (w 0x10c4219817305e2 0x8bc11a85e085e3 0x15de19284208863 0x1e1a2bec6590c61)) (q (w 0xac426284c702f2 0x1204201828d056a 0x166e14582b48b0f 0x15a20cac789032a) (w 0xadc15881ab0362 0x6560ca82b08ad3 0x7242d0c01903bd 0x64c0b7816b82d6))) (q (q (w 0x1dbc15b82b102ee 0xce419b86de82ef 0x30c39083508673 0xb622d2c3a90b47) (w 0xdf424345a98dc2 0x124c26245ab88fa 0x5de12981768b5f 0x78400c8181028d)) (q (w 0x12c4257847503be 0x7240b581e08033 0x6c40d5816e82d7 0x16ee04784cc8363) (w 0x2fa329c3dd0d6d 0x7d235bc16103da 0x87a0acc0bf02b2 0x70c28e41c98392)))) (q (q (q (w 0x7be0af81ef028a 0x12541fd8345072d 0x171c09885e2843f 0x1476206834a872f) (w 0x10b40a683390691 0xce60b18161028a 0x134a370c08f0179 0x30c3a1c033005e)) (q (w 0x19cc20a46e18dc2 0xe6c1ee86530f0f 0x70c04781f08f2b 0x5340a5850d09a6) (w 0x58c0b08145027e 0x7160e281f08f33 0x1d0c3cc479b811e 0x2cc2b247438f36))) (q (q (w 0x1e6624281c7040a 0x10523cec39b0691 0x12042d7479f87ba 0x7ac215846a8f43) (w 0x7ae060816302c2 0x19ec33486350695 0x10ae20a85810afe 0x59c295446b8732)) (q (w 0x13b406142418482 0x18d61cf879e8a57 0x223cfc01d0589 0x1d0c16d47a3810e) (w 0x140427e87428f4b 0xec15e82d88f4f 0x1eae0a681f28f53 0x178a3d6c28d0565)))))) (q (q (q (q (q (w 0x1ebe084871d0f32 0x51401982c30019 0x16ee04985ba8f63 0x8642658529047d) (w 0x5660ac870b0946 0x86413c81670a5d 0x9e624684a2847f 0x1a1c22086330f41)) (q (w 0x14a608d87ac891b 0x1c2e28185930879 0x4ec0af47b382e6 0x6a4265850e8f6b) (w 0x140e281855e8997 0x782287c1730879 0x181a2afc1c7040a 0x93c3c8448d891a))) (q (q (w 0x1ede1028287055e 0x5640c4818703e9 0x14440c381a882b3 0xb0c216800102be) (w 0x2e4047809306a2 0x129a05cc17302b2 0xb04217415982e2 0x89413c41a98872)) (q (w 0xb0601d80c284f3 0x17ba0adc15b0185 0x157a1a8c25304a2 0xffc171442d84a6) (w 0x1a1c24683950602 0x17f430382530512 0x11d4257448d8c0a 0xbcc3d941e583ca)))) (q (q (q (w 0x143c28685948a23 0x9ac24884b88f67 0x105c18284b48f73 0x9ac15147bb87c6) (w 0x1efe20186068f7b 0x223e0c31d05ad 0x11040a347c3803a 0x1cc601787308f8b)) (q (w 0x2f20acc17302b1 0x1e8c30447c789e2 0x30c39281628f47 0x1e663cc85fe8f93) (w 0x12da2e8c1b70ba1 0x110434347cb8922 0x167c22347cd84ba 0x1ef611287bc8b3f))) (q (q (w 0x1f3e0d181a50a15 0xa1c3db81b30f21 0x19b416c47b78906 0x14ac29b466d882e) (w 0x14cc33484b88a57 0x162427982c08fa3 0x9ee297827a8fa7 0x1ef2297c7d30829)) (q (w 0x5823dec2790cd6 0x168a3e9c2a50da6 0x9b43e947d5857a 0xcc00647d78296) (w 0x133417382ed028a 0x16143cd87310832 0x16cc2da850109e6 0x1a4c21c849f0b6e))))) (q (q (q (q (w 0x360d181a509ba 0x127c3a1843905b5 0x14dc32086450dca 0x3415285330a6a) (w 0x9bc24583e307ba 0x1b5c20c400d8f7a 0xbb63e882a285cf 0x1a4a2d6c5ad082d)) (q (w 0x1c543d445b38f72 0x170427986e08daf 0x6940d185b305b6 0x190437287a48dc3) (w 0x19a438b81f08e87 0x18cc3c847178c82 0x6b4319877e8f23 0x2142af477f8366))) (q (q (w 0x1cc4166455f84a2 0x16242ab84f30a86 0xb9c2d484190576 0xb9e1ee83e30076) (w 0xce20fac64303e9 0x19ec0d4842f0172 0x8242d540b98c8a 0x60423584b08353)) (q (w 0x82438686c5028e 0xd6c17d82c48673 0x1403a842f86b2 0x11ae36786fc800b) (w 0x1e5a2d4c7870c5d 0x1f343d086db033a 0x112c05a81528c87 0x71c263862d03f6)))) (q (q (q (w 0x1ea420585a28d9f 0x23406084ef0a9e 0x1cc615e82090c5a 0x51a3c3c3a70b45) (w 0x1e6e104870d0d8a 0x158a295c52b0549 0x57c151813b0442 0x13bc27684ff0a6e)) (q (w 0x52426482670186 0x1e960e3820903fe 0x30c3dcc72502bd 0x92438687bd8276) (w 0x7fc0a481970bde 0x110425647d1838e 0x1e923ecc16f0dc6 0x1f6e23e87a58166))) (q (q (w 0x153c1ad82b905a9 0x30400484ef010e 0xdbc04680b1058e 0xcfc1be800506e6) (w 0x1e1c30247dd88fa 0x4fc21a47df8c86 0x12c43498591086e 0x168c1cc839b0e0a)) (q (w 0x1f7e23e87de8fc3 0x1c140b285c10b65 0x1b5c205831d0fc2 0x125c220816f030a) (w 0xe6c1d2869d0962 0x18142d1825f0732 0x1f7c30381858f0e 0x17fc15e85a50bc6)))))))) (q (q (q (q (q (q (q (w 0x102e01d87db0fba 0x20427f87b50a4d 0x524060800909de 0x7ec04680b5015a) (w 0x8240e3847d0c5a 0x1b5e2458646815b 0x7fc38681490f79 0x2b414a80b304b6)) (q (w 0x182415e85a50bca 0x17f40d481c70412 0x2b601d847d0816 0xdb426484bf08f1) (w 0x71c23e848706d6 0x1e94304425b8412 0xf520d4c1a908fa 0xdae2f882e30492))) (q (q (w 0x1f441b586e30671 0x65c15e87870b4a 0x100426482670412 0xf6423e80b307f6) (w 0x145a0d4c25b0352 0x191a12dc3570732 0xce62f1878f075e 0xe64042878f0c8d)) (q (w 0xdae302835706b6 0xd6219cc3390c09 0xce4171808505f6 0xce6302848b06d6) (w 0xd641ad82fb05c5 0xb8c1e786a686d7 0xce42d5836b03ba 0xdf41fd84010f7e)))) (q (q (q (w 0xce62fe83d9067e 0x16942f181850f7d 0x17f419c85ff057a 0x2b601d80ad0352) (w 0xa8a0c2c4f10581 0xf742a941a98e06 0x56c0af42c187c6 0x56e27984fd0f4e)) (q (w 0x155a19cc1a30fad 0x7aa1b6c3e307ba 0x70c27984fd0f9e 0x1b742e085bd08d2) (w 0xc742ab848f0ca6 0x16ec268836d09c2 0x24c04782bf0576 0x12da0f5c26f03ea))) (q (q (w 0x16740ad84470b82 0xf741f182c105b6 0x10cc09f81ee82b7 0x119c28084fd0c6e) (w 0x12e436e85c10b7a 0x19a43e587ce83df 0x18ac2a885490f4e 0x16742a18447059a)) (q (w 0x9bc160836d05b6 0x18521b6c3dd07c6 0x32205c03b0fba 0x904346400d874e) (w 0x3421542418922 0x1e1a006c26f074e 0x1e84311442b857a 0x9bc133842b0c4a))))) (q (q (q (q (w 0x154c19b879c891f 0x1ea43e7831d063e 0x19ec27f854f02c2 0xcde15e84eb09de) (w 0x12fe23e86430c45 0xb9a270c42b0c4a 0x7bc0ad83a5063e 0x7d4049808f057a)) (q (w 0x56c231824082b7 0x3419c87d3034a 0xaf42d281d109c2 0x4fc0b1400d891e) (w 0x15042a284db0f9e 0x1ea416a831d059a 0x30427784ff0a9e 0x52c15e826903da))) (q (q (w 0xc74370415b829a 0xaf41d2836d0cda 0x14dc18e874283db 0xdb4152866d0a66) (w 0x1e542d183a503da 0x10ac25f8625057a 0x340ad814d0296 0x7b63dc80c0801b)) (q (w 0x182a0f7c7870c19 0x2b401d840b001a 0xcfc1be825a801b 0x96e20186188483) (w 0xae41ec824103d6 0x153c16382d483d7 0x30c05884ef06ea 0xdac043800905ab)))) (q (q (q (w 0xdf400283fb0802 0x11f4137825b067e 0xdb638a862a8673 0xcfc1be8375058e) (w 0x1c7a1d2c47d04b6 0xd62205c6410cd2 0x30a247c33f06fa 0x2341d2840b09d2)) (q (w 0x7ac1ec833903ea 0x90415c833883d7 0xce6137825b07b2 0x1004004808706d5) (w 0x141d280b107f6 0x90415c833f06fa 0x12ea1d2c61507b2 0x30427984470b82))) (q (q (w 0xdd42a1808d0b32 0xc741b682c7059a 0xdf412082b90cda 0x18541ec847d067e) (w 0xce40a5814d074a 0xb543d141eb83d6 0xae41fd840106d6 0x141ec847d0482)) (q (w 0x7ac304833f06fa 0x7ae00680ad0076 0x18aa120c3370185 0xb34287839b09aa) (w 0xaf42a3859505b6 0x1143d884ee859b 0xb3427180c309a6 0x1f4c04780930856)))))) (q (q (q (q (q (w 0x9040b2826903ea 0xc7418f82bd0b4a 0xf6415e866d0642 0xe6c2888434808b) (w 0x160c152841502aa 0x13ac27686370a6e 0x19b418e842b0186 0x1141ec82bd02b6)) (q (w 0x7bc12f83d4808b 0x17941fd840105c6 0x1004171408f8b4a 0x23a0adc3fb0127) (w 0x340f58045057a 0x302006c03b015a 0x2340b080458e4a 0x71c0fd862d0292))) (q (q (w 0x1d140ce8242811f 0x2b6092876b0ed2 0x93c0d9828d055d 0x1edc30c41618f22) (w 0x94415741658bfe 0x1b3c26385e308ae 0xe5c19087a883d7 0xe9c28f87510a96)) (q (w 0xa2c140848d02de 0xaf42d281eb050e 0x594312803b053a 0x7ae1d7841482cb) (w 0x7be10885ab0f31 0x8841a883a70dad 0x23c39881a1055e 0x84401d82bd0b4a)))) (q (q (q (w 0x19ec31b8676811f 0x1c3409d80c309d6 0x7d4127816e83eb 0xaf4047828304fa) (w 0x5ba047c2110076 0x1c1c0fac1b3035a 0x23c2f1825102d6 0x84401d82bd0b4a)) (q (w 0x16ac0b2808f83de 0x18620b2c47d0422 0x46c2f8416182c2 0x7d415782b7051a) (w 0x16ac0b081ef8b4a 0x8440b5821108fa 0x93c3c885f08483 0xaf42d2824104a2))) (q (q (w 0x8442d5803b02c2 0x46c2f6416188fa 0xadc01d82bd0b4a 0x9060b5861503ea) (w 0xb9c05683210b95 0x179c24583af0c8e 0xd42140c2110c2e 0xaf42d282cd8f0e)) (q (w 0x94c12882810076 0x584120c2410442 0x3410885ab02ca 0x5963e6863282c3) (w 0x1694166816b03dd 0x16ac12d803b057a 0x5860b0800d0422 0x584120847d011d))))) (q (q (q (q (w 0x3600682110b56 0x5402a830d00bd 0xb14171836f008e 0x123c17d83bf02b6) (w 0xcfc1be808506b6 0x13f405c405588fa 0x15442a5850109e6 0x42420783e305b2)) (q (w 0xe9c01d81110226 0x10ec0b884a4811f 0x9d435b84cb027e 0x13ec2de84b904e6) (w 0x172205cc48b09d6 0x16ac108871d00aa 0x1560888113020a 0x2e20adc1130c15))) (q (q (w 0x44c1d3808f0a3e 0x23e01d82bd0222 0x1742056c0ad0b95 0x1e4205cc2b70b0e) (w 0x2e412885f10806 0x23c3d740b98ea2 0x2e43ae825106a2 0x444084810503a2)) (q (w 0x1540ad8211015a 0x3623e800d0222 0x156299864103e1 0xa9a03ac0750011) (w 0x9bc38b408f8cd6 0x2e627685b8815b 0x10540adc67d0695 0x7be2d081e082c3)))) (q (q (q (w 0x90620a86730969 0x198a12dc48b0969 0x130a140c43f079e 0x1872166c44b0536) (w 0x1df43cd400d801a 0x9240f042d58412 0x6042b142e7810a 0x124c3be82d5095a)) (q (w 0x77a19bc20905ab 0x11c425681ef0f8a 0xb1c1b741df88da 0xd4617e82c48673) (w 0x3e031800f00c1 0xb3a1b5c22f0941 0xe142434315862a 0xc8420b436d88fa))) (q (q (w 0x43439343978222 0xe9604681f88737 0x1a5a1f1c4830e65 0x120c0ca4401871a) (w 0x5ec3a74195850e 0x102e22c84aa82f7 0x12b2215c38d090d 0x342223c2b708b6)) (q (w 0xd9222cc1ff0042 0x1a1a246c4150ada 0x112c3c482af08a6 0x1b9c2de44538e66) (w 0x8ec31784a58916 0xc4c16744bb875e 0x130e1ba84bf86e6 0xf408f80a101a5))))))) (q (q (q (q (q (q (w 0x1d4431982b089ab 0x138e1cc848c89c3 0x19200ec01d028d 0x114426044fd8096) (w 0x14c0c8805c88a3 0x143e19f83748983 0x71c23f87850991 0x145e01481528a23)) (q (w 0x7228fc47b0b5d 0x6b415745418e22 0x15160c881528a87 0xdc22a3c3c50961) (w 0x71c3aa8381016a 0x3d4072454988fe 0xcec24640e581d6 0xa9a07ac39d07b6))) (q (q (w 0xd9a0acc23302b2 0x1f1c28d448d812e 0xd5c00d83588a97 0xf8413786588037) (w 0xe6e1f0839a8adb 0x131a2c1c6a903a9 0xdfc33345878896 0xfd4263437f867e)) (q (w 0x96425845958892 0x112420284c68b33 0x168624986be8b3b 0x16422d2c4930599) (w 0xc4c1ba459189be 0xdf41b9431386e6 0xe0434145b988fa 0x172610881e08b77)))) (q (q (q (w 0xd6a2e8c21506d9 0xa8a306c35905f6 0x69c152405580aa 0x18b624586888c57) (w 0xdca329c215090d 0xdf4015c36f0056 0x10a2331c47d067e 0x47421146678656)) (q (w 0x19b61f0862c8cd7 0x752339c0790d41 0x11cc01546778476 0xd0c1ac467d88da) (w 0xd5c23984aa8d07 0x7c217ac2f505f2 0x13403242f984de 0x2fa346c32f00cb))) (q (q (w 0x43415146a18e42 0x1afe1a283728d6f 0x33a053c0a708b1 0x1214101412f825e) (w 0x1b3e1c5848688b3 0x78a36ec3c506ad 0x83436746e180fe 0x13e40a746e788fe)) (q (w 0x1c0e11782a289f3 0x722382c65f03e5 0x5bc24d82490526 0xa4e0da81af0393) (w 0x126e179839105b5 0x1c3613982750d25 0x71c104808503c5 0x87610e80dc8e2b))))) (q (q (q (q (w 0x7c21f1c29107c5 0x18fc32080970cbe 0x60c10d816e8e2f 0x1a7a0c1c4af0956) (w 0x87407e469f8142 0xe2c037835a81fb 0x8ec365406f88de 0x14342cf421d8916)) (q (w 0x1b2e11c84a28b3f 0x1b0238fc09b0f55 0x191a392c26f07c2 0x14aa393c3af046a) (w 0x1002295c037034e 0x1a141b247318412 0x1d0e21f86868d0b 0x78a1b6c21306d9))) (q (q (w 0x1be41b2474588ee 0x1d443b982428df3 0x7340fd44e189c2 0x1d5626f81d28e9f) (w 0x100235ac2210d69 0x112c3c44401841a 0x1dce18784288ed3 0x1bc21dbc2e9076d)) (q (w 0xc0e3dd830308c2 0x109a230c3310ec1 0xf5209bc1370662 0x82428843d584b2) (w 0x16e619f85b88a23 0x16ea17ac2f705e9 0x11ec26245bb88fa 0x14c61de85308efb)))) (q (q (q (w 0x14aa3bbc2050eed 0xd0c002452b821e 0x190e2408642800b 0xd722a4c2090a91) (w 0x12c42398181003a 0x21412f869d03ca 0x5d42cf401d87a6 0x128c164821904ea)) (q (w 0xd8c31784b5093e 0x1acc31f86690b6a 0xcd415e83490ac2 0x79637983488303) (w 0x8841a586a903b5 0xd2625584ad0732 0x1b821aec2090d2d 0x11bc23887710a82))) (q (q (w 0xe2c109807f090e 0x190431f870486c7 0x75c2c884328a83 0x2f432a86308b23) (w 0x195604b80be8b3f 0x976220825d0961 0xfa234ec09106c9 0x1d21f4c5050af6)) (q (w 0x1dcc2114075810e 0xcac1e584248a0b 0x95614682548797 0x15ee1f283e70d25) (w 0xc9e196832705c5 0xcb620b82e90829 0x176a379c31d0d25 0x1762382c37d0716)))))) (q (q (q (q (q (w 0x15e23b9c611070a 0x1dca1dbc3b70a12 0x11ec36d45098e0a 0x1c1623d86248af3) (w 0x1f3a3b9c0970b3d 0x1e1615182a704d2 0x1e1e18e82c905a5 0xb8a0f5c10d03d5)) (q (w 0x1e4439983950632 0x94c343866f0602 0x11ec0b2c7cd02ca 0x12c424a83d68603) (w 0x50c0eb4319895a 0x1cca3c8c1bd0cdf 0x11d425547338ed2 0x1e5610381968ed3))) (q (q (w 0x98e0b4816d04c5 0x7c20b3c16704f5 0x58a13dc1bd012e 0xf840c047998286) (w 0x13cc05f479d8916 0x7ec28b81fc8f43 0x60624581808f47 0x58a3d2c03b017d)) (q (w 0x2641b247a78076 0x88c115850c8f57 0x19fe33f82a08f5f 0x146a016c02d059d) (w 0x197c2ae4185830a 0x25c316855d8cb2 0x141c24f465984de 0x141e0a181d2893f)))) (q (q (q (w 0x1b4e15386d302c5 0x74a013c027059d 0x6940b147b1837e 0x140c19147b5827e) (w 0x73c05580d68647 0xb0c21940d78686 0xbbc20c4145828a 0x134a177c31f05b2)) (q (w 0x1c0a219c091012a 0xebc39444d38226 0x9c4135850a8a07 0x5600a835e8e07) (w 0x79234fc03d0d3d 0x55437a41e58636 0x73c03541558542 0xc6e08a862a80d7))) (q (q (w 0x189209fc13f0a15 0x187c2f686230b42 0x18ae21d84a08b43 0x57c0b18187029d) (w 0x1ca61298018829f 0xd341b382d1017d 0x8cc31542d1866a 0x1dc10386b08c57)) (q (w 0x13e627c84dc8d63 0x7f413e828302dd 0x53e27b814e83fb 0x9f609e817103b5) (w 0xa0e0de813d0c95 0x86624882190971 0x12e62f182590bf9 0x16ba27bc2270f61))))) (q (q (q (q (w 0x17d4325c483050e 0x7122fac5fb0be6 0x9b428540998132 0xc1c38683e8838b) (w 0x4fe268813e860f 0xfa608d81290bd5 0x161a067c08d019d 0x3f4081470d8536)) (q (w 0x142a02cc0a100b2 0x171207ec2230456 0xb2c1b34103821e 0xa3c0b7409b8136) (w 0x204004422b852a 0x1a6a1b3c5d300e2 0x22285c2530eda 0x76234dc0ab015e))) (q (q (w 0x10d4233870b046e 0x16342b584df0d5e 0x109211bc34d0ace 0x3fc0b74435864a) (w 0x4742f240ff8456 0x17b4096817a8bcb 0x1db60fa82b28e17 0x56a3d8c0ab0011)) (q (w 0x56e19a839b0752 0xe6e24582350ea5 0x1d4e0f086e302f9 0x10a2350c6a10699) (w 0xfdc21a47b98662 0x13c42b982d08f77 0x149629085250cf6 0x1e7204fc09f0011)))) (q (q (q (w 0x9240f34573874e 0x1ab43ad41e780ee 0x1d6e3d085748d5b 0x1df61ec828d0ef9) (w 0x3020c6c18d096d 0x6740c140b98172 0x11ec249851f0db6 0x1e861e6866a8f3b)) (q (w 0x1cb23dec44104fd 0xb8a3dfc5e10752 0x1b7a3e2c3bb0792 0x1acc16846df8596) (w 0x144c28d863f09e2 0x27a3e3c63b05a3 0xe84349409f8142 0x62c11f40a18762))) (q (q (w 0x8ec2c1418b83e6 0x88431d45838e96 0x1f1e04b87c68e97 0x19aa3e5c6ef0c75) (w 0xa643a0466b87f2 0x4b412282b68fa3 0x1abc23381d8856f 0x1aa61a686a903b3)) (q (w 0x5ba17cc1bd05f1 0x9a40e247d38882 0xea4084872c838b 0x180c200861e8faf) (w 0x1f761c684268fb7 0x12ba3efc4e90179 0x46402e47e1849a 0x12bc26f874a8fc7))))))))) (q (q (q (q (q (q (q (q (w 0xddc1b283990aea 0x504141474b866a 0xaf4355428383ae 0x6f419a86ab8286) (w 0x80610081628fcb 0x1c2a3f3c4370aa9 0x1dd2385c603042a 0x139c04e47758642)) (q (w 0x10f41c9859300ce 0x37c18c82e5046e 0x88425883990e16 0x76421b817508be) (w 0xd1c0a185550dee 0x15ac26f8409093a 0xd342b3858d0ac2 0xd943c382cb057a))) (q (q (w 0x159c31f854f0de2 0xcd415e834d0ac2 0x1f942ef87db07c2 0x115c3bf40678c16) (w 0x5d622d86c2813b 0xa241eb839508a1 0x76624986870e86 0x8de15e81430d51)) (q (w 0x10ac343817503b1 0xcd411b4175842a 0x18941a381750442 0x5d603385df0e0a) (w 0x11ec22484050db5 0x16343f3868683b3 0x1cbc11b85670442 0x19c0ba860f057a)))) (q (q (q (w 0x107c1c74067866a 0x1dbc285868f090e 0x5d62ea821104a6 0x8de2fc82bd0d59) (w 0x17e2172c215066a 0x5d4172831984a6 0x620bac361068e 0xb961298177083e)) (q (w 0x8441b08487071e 0x1754108825303be 0x31c0bb85f8869b 0x17e2063c2150ca6) (w 0xc64063821503be 0x19c1a38175069a 0x4442d840678c16 0x2fc0ab8690818f))) (q (q (w 0x1be42ba84f309be 0xcd404b81bd0c62 0x9640d882b282af 0x125c13385ed0b9e) (w 0x15f43eb81050222 0xcd404b87730e96 0x5d6033860307c2 0x82c159c38f090d)) (q (w 0xd841a381750633 0x5d62048067016e 0x17e4159c2110565 0x102405b8361068e) (w 0x54c03481fe869b 0x19c0ba834c8727 0x1aac23386ae82eb 0x107e3ad8630869b))))) (q (q (q (q (w 0xcd40a182bd0699 0x15a411081da869b 0x15d408285cd09be 0x107c318859f006e) (w 0xad412381b0887b 0xa1614281250ad2 0x121a228c2b30bed 0x17e4172c21105ca)) (q (w 0x2dc1b0834708a2 0x5d60338175069a 0x1146108825303bd 0x5d423f87e50c05) (w 0x5d422885f888af 0x1474326417588ae 0x1a4428d84f10d66 0x55e19a81570286))) (q (q (w 0x159c26f858d069d 0x12e414444578ad6 0x115c37d834b0732 0x124c0a18349086e) (w 0x1f5c2f843498c0e 0x55c18c834888b7 0x2dc19a8361068e 0xc66033840902ea)) (q (w 0x1a440a5813d047d 0xb440f981f10f8e 0x8fe04b81bd0a4a 0x8440bb811b08b5) (w 0x1df41bb41778bf6 0x124c144839905a3 0x17841d482d08693 0x124c1a4825904a6)))) (q (q (q (w 0xc640ba833502ee 0xf5a0bbc067012e 0x82c0ca83950236 0x17cc2fa87430512) (w 0xd841a382b30bf6 0x1efa159c409016e 0x82c1f1819b074a 0x17cc08487890522)) (q (w 0x96412985e10bf6 0x5dc19a82b304ae 0x5de18c817500ce 0x181c11f84510bf5) (w 0x19c0bb847b08fe 0x5d411f417782ea 0x115c1a5423f80ce 0x1a1c14484370732))) (q (q (w 0x95430042b3866a 0x10f2168c4930416 0x106c0fc808d0286 0xf643c481950336) (w 0x180c325828707c6 0xacc12b82d1090e 0x5d4033823f0c4a 0xb942fd406782ee)) (q (w 0x9542fb41958c42 0x5d40ca81650926 0x5d4382806702ee 0x76c35a834e80cf) (w 0x19e033860a82cb 0x2fa0bac4410c65 0x1ef415740bf8dde 0x5d43434177895a)))))) (q (q (q (q (q (w 0x65613f876c82eb 0x1a820cdc6ef03b5 0x25c01d8335057a 0x9561e084ae847f) (w 0xf8a159c1af0e91 0x98612682610896 0x17e2168c1070bd5 0x1f6c2ef42e5869a)) (q (w 0x11fc10684868633 0xd2e08e84288693 0x34a1a6c3f70841 0xdde10680d38146) (w 0x1dca1cac20d0f19 0xbc06043a58226 0xea61fe82e2805f 0x190a1e0c13d03a5))) (q (q (w 0x5cc3d943d78806 0x166003805882e7 0xf8e1ab82fd0ca1 0xf14255838708de) (w 0x16220dc74d08da 0xe64396405985c2 0xec32a443d8306 0x116e046819688af)) (q (w 0x12e617283370c49 0x15e42d7819d0879 0x187c1d2811307b2 0x124c23d8067066a) (w 0xe6405d43a5812e 0x16bc083819d0306 0x10241ec85a10af2 0xec04b83a5083e)))) (q (q (q (w 0x124c23d8335093a 0x1f6205dc0670c06 0x124c16686e302d6 0x2ec23d85df0426) (w 0x2ee17284b90c4a 0x67612f83cd0031 0x22c0b480070725 0x82436281e10f36)) (q (w 0x17b2045c1c708fe 0x1cba0adc61f02b6 0x30c166c4eb0cf6 0x18021c9c3350226) (w 0xd1c1c7839306ba 0xe4e05b806706c2 0xaf4371845b0d41 0x674045820908fe))) (q (q (w 0x2dc19a83470412 0x22e01d83930c06 0xcd404582cd08ad 0xe3c358815a8117) (w 0xd1c03383610d2e 0x22c0e885d70c06 0x10240458318833b 0x1dc11b419d833a)) (q (w 0x84c0e8833504be 0x22c03385df02b6 0x1abc0a5813e82b7 0x117c24886cd028a) (w 0xa84033413f88c6 0xcc425487b8828b 0x12f42e784450246 0xf6409b85ce8297))))) (q (q (q (q (w 0x5140d081a70296 0x163404c809b027e 0x14f4280863f0cd2 0x1cbc2b585610ace) (w 0x19c1378335057a 0x10ac1c681df0442 0x6740ad85df0426 0x19e17280bb0116)) (q (w 0x12bc25884970fa5 0x11d4101408b849a 0x1de407f409988da 0xcd40b0409b8456) (w 0x43408985d28177 0xdc08780b881ff 0x1b6c22587968173 0x5aa09fc3d908f6))) (q (q (w 0xfc06641458496 0xbbc11181728297 0x153c2c481db069e 0x13cc0d186a50c6e) (w 0x30c3e484eb09de 0xec0a1873682b7 0xec089815a82c3 0x18dc0b2415b8286)) (q (w 0x2f20b2c1430d4a 0x152c0eb416b8cae 0x5aa0b9c1c10122 0x121a0b5c33d0122) (w 0x59426c419d8416 0x70631480bc8343 0x17a0ebc3d30b31 0x3c606d80f1064e)))) (q (q (q (w 0xb8a0c9c19302dd 0x3c20efc3bd079e 0xa0a078c047023a 0xf841398365067a) (w 0x5360de81f3029a 0x58a0f9c3d30fc1 0xaec36f4203834e 0x18e2111c2d905ae)) (q (w 0x53a018c0310596 0x25401740018002 0xc604a8030805f 0xbe42b685230d81) (w 0x1f3a0a7c3e104de 0x8de15382a304d6 0x1eaa125c33b06c9 0x13c02f424d867a))) (q (q (w 0x97e19582e2809f 0x9ce21485050a62 0xa0e0918389078a 0x12c424b84410329) (w 0xb1436e4195895e 0xaee36881da8543 0xd5a165c67f0a0d 0x1f2c05e42cd8682)) (q (w 0x18fc32f81d485b3 0x75627584e90d4a 0xe7c11142e5817a 0xb5c20982bf0592) (w 0x88e01c83210eea 0x13bc279854f0b12 0xbe619085ce857f 0x194a193c097018d))))))) (q (q (q (q (q (q (w 0x18cc399433b8716 0x5d623d817504ae 0xd3e220817908b9 0xe4e28f859d0751) (w 0x169414084930306 0x764171418388f6 0xa040c183bd03b3 0xe961f184aa8307)) (q (w 0x9fc3c4805701f5 0x91c06e809f0012 0xb14037844704ae 0xe941e7812101aa) (w 0x11b423785310ce6 0x15e1c582150676 0x17b4084854b0cdd 0x18fc0a68716813f))) (q (q (w 0x13ac27486a50c82 0x177c04b809e81bb 0x9640ca409f837a 0x27c0a6c3d30236) (w 0x6160c281da813f 0x88c0df81870995 0x1624337827d02be 0x13cc35284ff0a9e)) (q (w 0x30c3e484eb09de 0x5cc30383e10076 0xafa0afc1430212 0x173c31280c307c2) (w 0x57c10582850076 0x177c14e810902e6 0x53404f85ed0286 0x66c061409f80ae)))) (q (q (q (w 0x1f7a0afc22d029b 0x145416b41958a82 0xf8406e84568337 0x4fc38b40dd812e) (w 0x304274839304ce 0x1c743e682810076 0x4fe1808097003a 0x6fe1088451090d)) (q (w 0xd542e4847502ed 0x6fc0a2801903ea 0x6630582530422 0x9ca0a2c3c502c9) (w 0x16720bbc3c50556 0x25c16c41bf851a 0x198421f82e28447 0x6c15042538a62))) (q (q (w 0x1a40444273878a 0xa1639a845684fb 0x57e083814302bd 0x9ca0cec47f0339) (w 0x151c257843f08e6 0x5de1e2817704e7 0x12bc1a884730db9 0xa860ee80870a8e)) (q (w 0x106c0f48283042d 0x1ee42e74283853a 0x17b40b181a7023a 0x50c0a2815f09f6) (w 0x5161c383c50076 0xf1412983250699 0xa861e282a084a7 0xafe2f681090bbd))))) (q (q (q (q (w 0x9b4152c1a30549 0x80e01c820284db 0x5ba152c2710549 0xcc21942d7835e) (w 0x18fc181841685b3 0x69415343018cd2 0x81c2c542318462 0x4340f985ec8607)) (q (w 0x4742f641f38c16 0xcf619e869c8677 0xd3623d86530c15 0xd3404fc09f0c15) (w 0xd362fc861f0716 0xe2c298828103b1 0x1634376868883b3 0x19bc28985190cd2))) (q (q (w 0xa060a181bd086e 0x88413181f30ce1 0x12ac256839907a6 0x8b43aa41f3853a) (w 0x19cc34485ed0b82 0xa040f984730912 0x18940a1826f07c2 0xe2c2fc861f037a)) (q (w 0xd2430181d9069a 0x27c30f41d98716 0x5d60ba8452813f 0x27e2fc8183013d) (w 0x177a0f9c097029d 0x27c30f849d02b6 0xc6204fc5f903b2 0x5dc3058283028a)))) (q (q (q (w 0x27c20483870836 0x19a4392409f8bf2 0x30431284e90ada 0x7415f8097027e) (w 0x16ca09fc3630bbe 0x1ed41528635063a 0x19a427f853b0b12 0x13bc27884f3063e)) (q (w 0xf8406185ad09d2 0x4fc30183370c4a 0x17b430f82bf0032 0xd8c2ef803b003a) (w 0xa841294019813e 0x6404f83870836 0xe410084168033 0x7608a81a70642))) (q (q (w 0x27e08681150b89 0xaf42c884690d5d 0xb40fc413f8286 0x56e059858e828b) (w 0x5de23f820b0ac9 0x7661d7823b0c8d 0x1d443ae87590f01 0x12541dd840a8403)) (q (w 0xe04129c3bb0842 0x61c0b1428187d6 0xa0e0a1803b0e76 0x1872150c2ab0961) (w 0xc3417142ab80ce 0xcde1f582528633 0x44c0d282330da5 0x8e611c83c08693)))))) (q (q (q (q (q (w 0xdba1a6c12708c1 0x1c343d14393862a 0x43c39f43a587f2 0x4fc232872e8753) (w 0xef610984868777 0xce21e0c6750439 0xb3c1bc433987b2 0x131426384730892)) (q (w 0xf1c1af43cf8902 0x102e17b842287c7 0xdc2209c3b90845 0x1d1a1b8c383014a) (w 0xe1c35e43838422 0xf8e1c483e2883f 0x1661fb812300b1 0x992015c3eb0055))) (q (q (w 0xfae10d81690516 0x10ae306879f06b5 0x58a21bc1150e7d 0xb2431c4163808a) (w 0x6f4142443d87be 0x6ae0d58244850b 0xda61ef831d06d1 0x7360fe81cd02dd)) (q (w 0x11601d80450e75 0x7f61e883bf05c5 0x76a1dfc3c30ccd 0x62c0f843d18476) (w 0x8d408582a68317 0xf8e03c83e28883 0x111613781bd0e01 0x105a223c3e10dad)))) (q (q (q (w 0xee417141c18382 0x19743ee8423064a 0x1126091838d077e 0x10c621884a50c59) (w 0x222194c32905c5 0xd440eb44518006 0xcfc1e983570036 0xc9412f41d786fa)) (q (w 0x56e242815a88a7 0x2ea092c1250569 0x166c15b40bb874e 0x1574317412d825a) (w 0x1d740d68244856f 0x15a222dc7070236 0x19920d5c7570356 0x1afa22bc4570e42))) (q (q (w 0x193c31e445f814a 0x117a186c311061a 0xdba188c47d070a 0xdbe23e837d067e) (w 0x1e2a22fc03d009d 0x1f400a446180fa 0xb1c1ec86d8802b 0x2203ec37506e6)) (q (w 0x1a633185b900d2 0x1821b9c00708a1 0x1a42474061865e 0x1a619f837d0036) (w 0x76218dc26f0635 0xf8418041d98916 0x86c0bc81928603 0x64e086872682f3))))) (q (q (q (q (w 0x86e2ec80670bb5 0x1a4a1bac1a70881 0xa8c253818905d6 0x5660ac8279054e) (w 0x62616e82df080d 0xb7601a802f0999 0x105420b839d0de5 0x63c12d42df865a)) (q (w 0xfcc0ad425b8c5e 0xbae1fd831082b7 0xc32015c3450055 0x46404d430d87fe) (w 0xc4616483688137 0x65205cc1a70171 0xba41db4195812e 0xa46148874e85d3))) (q (q (w 0x19aa196c1690ef5 0x1a0a1a2c3c7070e 0xc1c1b2407380e6 0x190431f848d04f6) (w 0x102c3b0427b812e 0x196c211430787e6 0x18541c383cd0a0a 0xb8a1b2c61d00ce)) (q (w 0xd9420e8253064a 0x19c30a838705ea 0xe1c1e6834b0c3a 0x94e30e80670c2a) (w 0xb8a192c3ef0aed 0x87c1e6832b086a 0xfcc1e6842504a6 0x17e210fc253023a)))) (q (q (q (w 0xfb42094253877a 0xc3407484268697 0xee418a82e3098e 0xdbc2dc86630786) (w 0x3a61f8838100d2 0xc361cc803b0fa9 0xbde21182f7084d 0x108a18ac3350e5d)) (q (w 0xc643b04365878e 0xe341b882eb060e 0x119c39543198246 0x50c1dd813f0ad6) (w 0xd761ae85f8827f 0x556280853d02a9 0xc020e7c1cf0e81 0xda627484f30b12))) (q (q (w 0x13121b7c2150eb9 0x1d121b8c49907fa 0xede03f84610026 0x30a1ddc3f705c5) (w 0x96a05ec0bd05b2 0xec424f42d987c2 0xb243e043bd8872 0xf361f08658878f)) (q (w 0x15611281c300a9 0x1d920dac1b505ad 0xfcc21041c3823a 0x170429e831a85af) (w 0x694047862a8637 0x1a2c152408f8466 0x14ec2c283008467 0xc6c33643018a66)))))))) (q (q (q (q (q (q (q (w 0xfb613786b68637 0xb2618e82c90db1 0xebc11a81590831 0x56608681eb07b6) (w 0xad2013c317004d 0x1d7a158c2b10eb2 0x90c2fc42b587ea 0xc0e23783028487)) (q (w 0x55626f81550dd5 0xc5e0e382070dc1 0xfbe11c86750d95 0xf4205dc3e10175) (w 0x4d41b243c18782 0xd9610285f8826b 0x7e21e8c7770bf1 0x17e20fcc021003e))) (q (q (w 0x157c2fc43f58f6e 0x816102872887f7 0x1460a88051033d 0x36213bc52d04ed) (w 0x46c0d681f5048a 0x6b626d827681b3 0x3f615280fd046d 0xb7211bc0670c35)) (q (w 0xe1c0ce4277867a 0xcf61f987a085bb 0xffe2f380670bd1 0x76a203c13f0c11) (w 0x168a205c1430d4a 0xbc2209c3b3020e 0xf1c14187a708ce 0x1b9427b8507073a)))) (q (q (q (w 0x1a9431b84d70a9a 0xec0a185350a6e 0x70419c819a85e3 0x1f601d807d011a) (w 0x7b2006c00d0bf1 0x132c3d3419b8076 0xb7c17782c083db 0x44c1a480fd054a)) (q (w 0xa0c26981670076 0x153c29d858909ee 0x13c427986a509fe 0xec1a484eb09de) (w 0xa0e35284f682cf 0x4f41d883a104f5 0x1e94142845709d2 0x25c0338623066a))) (q (q (w 0x92e1ed824a827b 0x9ee19f837d06ad 0x152142c22f0c75 0x8dc309405584d2) (w 0x165c0d182ca846f 0x12dc1c882f30612 0x170437e84a10c5a 0x6f424581550b6e)) (q (w 0x47c22f4155845e 0x55613781548347 0x7c2134c6ed06d5 0xa6c08041f1838a) (w 0x12c0e4429b80a6 0x13a2160c29b01c6 0x44c0b040ad815a 0x16dc13442df837a))))) (q (q (q (q (w 0x74c28c84df0b1a 0x2fc33b41d3845e 0xb361dc82cc84d3 0x1c3a081c1070205) (w 0x6d400742f388fa 0xce61eb85f88613 0x1382128c2510bf1 0x8442fc43498422)) (q (w 0xd8e1b185f88423 0x19609881b700c9 0x1020f7c1ef0bf1 0x17e2007c063001e) (w 0xcac35d4041810a 0x1de03b85f880c7 0x52a042c4c90bf1 0x72c2fc411f823e))) (q (q (w 0x29e10680a68297 0x406080817900b9 0x17e20e5c20f0bf1 0x78c2fc420f8426) (w 0x7860f085f883c7 0x17e2104c2090bf1 0x1fc2fc4213849e 0x2260e8808880ff)) (q (w 0x17e2040c0810bf1 0x1b42fc407180e2 0x1ee03d85f880db 0x17e20eec1dd0bf1) (w 0x81c2fc4087810e 0x71e0e385f8840f 0x17e210bc1d1042d 0x162c2fc424f8ac6)))) (q (q (q (w 0x92612485f886d7 0x17e21c8c5270bf1 0x1c6c2fc43a18e7a 0xee63b885f88763) (w 0x17e21e3c7110bf1 0x1b8c2fc417d82fa 0x65e0cb85f887af 0x17e220ac55b0bf1)) (q (w 0x142fc4417885a 0xb9e17385f8800b 0x17e220cc5110bf1 0xdb42fc441d8a92) (w 0x109638a85f886db 0x17e2149c2930bf1 0x1d42fc425d84ba 0x10b63ca85f880eb))) (q (q (w 0x17e2131c1d104c5 0x7242fc436786ce 0x10d63a985f88393 0x17e20f3c1e70bf1) (w 0xb542fc42018402 0x110639885f885ab 0x10c213ec1d104f9 0xe0c2fc443183a2)) (q (w 0x114634c85f88707 0x17e20e8c1d106e5 0xc5c2fc4373876e 0xac615885f8862f) (w 0x17e2181c3030bf1 0xb042fc4205840a 0xd261a485f88583 0x67a155c2ab0c29)))))) (q (q (q (q (q (w 0x5b413283eb055a 0xb0414d8248833f 0x18fc276827684cb 0x1c0a14dc5330a6e) (w 0x155c14d86b70462 0xe7c1f0810d0aa6 0x5ac266429b875a 0xd413584dd005e)) (q (w 0xda435b8231054a 0xf84086829b0602 0x8c608e83ca82d7 0x78a14dc0670c45) (w 0xecc2d142ad88e2 0x3e198800e8583 0xe7e10782ad04a5 0xe7e1cf846f0855))) (q (q (w 0xac21d6c343085d 0x4a410042b184fe 0xd061a082e28403 0x88e084823b0445) (w 0x1a1205ec4ed0179 0x8ee334863f07c2 0xb3a16ac20905a9 0x11f41c082f30056)) (q (w 0x8b4222402b85c2 0xb8633d8314859f 0x1eea179c3c90d4d 0x185218ac129078a) (w 0xc5618a83b7827e 0x187400c80670c29 0x19e18a82e28033 0xf2421f82a10851)))) (q (q (q (w 0x1d1c140825f00ce 0x19e18a80190702 0x1bd212fc3c504e5 0x9d43208669031a) (w 0x9ce2b9829a831b 0x2d40a8829508b1 0xce019814c816b 0x4920a6c1430309)) (q (w 0x13f40e441258362 0xdba0a8c2b30526 0x72c15841858242 0x48609081850426) (w 0x61609083350551 0x17b4096847b0139 0x116a096c215030a 0x6c62f68185842a))) (q (q (w 0x72e31084010c0d 0x4b40e5848b0d01 0x18920e5c1b10242 0x4b435985b5043a) (w 0xcd409081b10df6 0x160c2f6412d8396 0x48419a812d037a 0x174430e412d830a)) (q (w 0x612096c12d030b 0x188a096c12d0536 0x15e096861500ae 0x22096c12d0c29) (w 0xb3403782e300b2 0xefc06a82c507c6 0xe2c10a86cf0272 0x116c2f64059825a))))) (q (q (q (q (w 0x50c02c861f0daa 0x4840ce8603037a 0x122c096838b042a 0xaec3cc405780ae) (w 0x15c31240598286 0x854096838b0d7a 0x9ac0d2850c80af 0xa943d782a3054e)) (q (w 0x11c00984c080df 0xe441e380090392 0x2140fd83670156 0x120c0e382090832) (w 0x7f407240d58532 0x35407f40e5880a 0x43408a83b10b86 0x8241d240d5820a))) (q (q (w 0x48614c8483038e 0x71c0f7832d0f45 0x35409085dc825b 0xa6404240d58762) (w 0x14c20a805c8243 0x71c0fb854502a6 0x1a6c0238081015e 0x17410481fa80bb)) (q (w 0x173414c8483038e 0xdc4171405d8bd6 0xfe42ca82310273 0x1740c2c4830532) (w 0x43c08981070242 0x41c2f6810501aa 0xb442ee405d81aa 0xcd41cd40d581fe)))) (q (q (q (w 0x7e41e3822a81ff 0x42c2f54121838e 0x10b40f3809f0b9a 0x32c01f8013055a) (w 0x1104103810500f6 0x1ac004407b8146 0x1dc06583030242 0x11fc1b5406b840e)) (q (w 0x32e0518207013f 0x8dc30d80ff0c45 0x2426a83850c26 0x1734065807f00da) (w 0x188403585eb0216 0x1104103805d020a 0x17b202ec07b0146 0x17404f810d00ee))) (q (q (w 0x38a02ec0a3040e 0x1ae02383a101e2 0x1732010c021009d 0x1772027c5c30226) (w 0x92036c10f022a 0x12c004824f0d46 0xa3c04080710492 0x27c0ff81970456)) (q (w 0x4140e3847f010a 0x9602e806d009e 0x92400984c103f5 0x7840f180470456) (w 0x1a6c23f8081078e 0x71c036804f004a 0x3a012c05d020a 0x3e02980af0322))))))) (q (q (q (q (q (q (w 0xa54007847f03f5 0x204035400f838e 0x2ac05782490012 0x41402e8025001e) (w 0x11e02e85de801f 0x11c025c10f0b9d 0xb8427d400f801e 0x69c20e85db02ba)) (q (w 0x92430a824f0276 0x65c02083670292 0x170c23f809f03fe 0x37c02e81c70096) (w 0x82023c00f004a 0x93c198815302fe 0x11fc0ff81970492 0x3c0128105038e))) (q (q (w 0x1d343c1400f808e 0x2bc06a847f013e 0x16ea010c05d001e 0x54a012c0b30d72) (w 0x11e0e381ff032e 0x5f4096404b88fe 0x11fc0e380750836 0x1240088100809f)) (q (w 0x10d407c80f301ee 0x86c096832d0456 0x2ac00481ef009e 0x42c2e180250096) (w 0x41414e81c70ba6 0x3c23f802101aa 0x4429f402580ba 0x8ac21a81790092)))) (q (q (q (w 0x71c0f7812d065a 0xffa008c47f053a 0x443d840498836 0x46024847f008e) (w 0x40c00880b3008d 0x8423f8025020e 0x174082800f01aa 0xf4c044400f8412)) (q (w 0xa6a008c35b06ae 0xe3412940218176 0x11e1978064804b 0x5d2024c28b0a85) (w 0x4c40d5404b88f6 0x17623f80a6809f 0xb22032c1810535 0x20c072406b87be))) (q (q (w 0x1c608c826480db 0x94a03dc169033d 0x96412a408188f6 0x15c3054083892a) (w 0xb8a044c5df010b 0xe0417b87630056 0x29e1c08324813f 0x22055c3f30c21)) (q (w 0x512057c0d303f2 0x121419f850f0626 0x17400440a98152 0x143a05dc4770686) (w 0x84435e40cb897e 0x94c03f839e81a7 0xc5c05d842a81ab 0x85c34a40bb80fe))))) (q (q (q (q (w 0x22c3b480b481c7 0xb1417d82fd03a2 0x1c0018011085e 0xcfc0654003867e) (w 0x46011850e800f 0x8e23e833f0986 0xa42008c01f0021 0x2fc0ed401f8906)) (q (w 0x7c28b81cc816b 0xabc02481f50366 0x6e422e401f850e 0x185a024c44f069e) (w 0x110c22e40bf827e 0x1d8c17140cb8656 0x4a4072c3070696 0xdec07240f186f6))) (q (q (w 0x3ce1a583ba81cb 0x131c239867d0725 0x4e207bc481098a 0x100c07b40f98b2a) (w 0x1d9c05740f7851a 0xff406d8070815f 0x3fe0de823880e3 0xa6016802906f1)) (q (w 0xc7c207806f05b5 0xc842d6402d87ba 0x406201879c80df 0x40e13e81d1000d) (w 0x41e11781130299 0xf3c23980290131 0xa64059859d098a 0x1e42ef402988fa)))) (q (q (q (w 0x185424780998bda 0xe641d383af020e 0x8340018006820f 0x122434486030166) (w 0xd440b284ab0b7a 0xdf400d85ab07b2 0x11f419f806904f6 0x188c1db81010c4a)) (q (w 0x40a083c1070732 0xcfc1be848f0036 0x100c014410388fa 0x87c30f4029842e) (w 0x173a087c1070217 0x39427f81330406 0x50c0ed861f0a32 0xcac0e140e5845e))) (q (q (w 0xe04053802b05c6 0x43c31180e50c26 0x39609f81070732 0xb8c19580ab0841) (w 0xe041b080a70056 0x32a055c1030c26 0x125c0b7844f036a 0xbcc25582630092)) (q (w 0x29c171843f0656 0x2aa065c2810202 0x3940838399027e 0xb8c19582d68157) (w 0xe14015c0a70056 0x41c1cc80ab0c3e 0xcdc19282e2814f 0x674305406380c6)))))) (q (q (q (q (q (w 0x22417c807c8157 0x137c337407d88fa 0x1f420882d30aa2 0xb1c30f8603037a) (w 0xb1402380b10a1e 0x2400880ab0c16 0x6c08180730572 0x11f41cc833f04f6)) (q (w 0x4609f80a70c2a 0x6e1ea80830125 0x179c01d81090341 0xdf400d813f0a12) (w 0x184a00dc39906c2 0x101c00d8047827e 0x6e008837d014e 0x2fa039c37d0c29))) (q (q (w 0x11c1be8073074e 0x46008837d0036 0xe6400880690c29 0xe9c30a4011827e) (w 0x444037401b8c46 0xe04015406f806e 0x29c04283990022 0xae363863a8023)) (q (w 0x16dc18e853d0059 0x122c37e86e90c8e 0x4341674073845e 0xb62d3802c80fb) (w 0xae117848b0055 0x7b2041c2bf02c1 0x444113818d09fe 0x58436485130a32)))) (q (q (q (w 0x122c1f781430f22 0x20c0eb8623037a 0x440de80890c4a 0x6743014093876e) (w 0xedc049837d014f 0xedc078861e8127 0x3da049c60b0126 0x182c1db809306fa)) (q (w 0x189403986228127 0x14bc01680c280e7 0x1c6418e803b0226 0x1a016c03b0226) (w 0x11f407180030166 0xe049837d053a 0xc089801100e5 0x4401640038126))) (q (q (w 0x4fc30c40ab8126 0xe00180ab0163 0x2ae085815f0bd9 0xac30f815b0c05) (w 0x4401d80ab0c46 0xae31280030126 0x172a059c33d0bcd 0x1f140d38763024e)) (q (w 0x37c11680cb00b2 0x11c1c0813f0166 0x172a02cc29d0076 0x11c1c084cf069a) (w 0x1bf42db853d0752 0x2c402c8623045e 0x24c00880030056 0xa42d540038bbe))))) (q (q (q (q (w 0x24c00183b7053a 0xddc07780a88007 0x17c0244029841a 0xd5c25882ff04c6) (w 0x77c21f82f5018a 0x183403c8057090e 0x181403e85ee8057 0x10c0d140478c4e)) (q (w 0x171c08680e1065e 0x10c431240438bc6 0x14d427a84370086 0x156402384d70e26) (w 0x183403c802b0052 0xc4c1ec802705c6 0x16e428780070046 0x2141c2847d067e))) (q (q (w 0x1e1db82eb014a 0x8e30181550c45 0xdfc00383190c3d 0xe0088003076e) (w 0x19a4317825b0359 0x8b4172400787ca 0x18a41cb40118226 0xb642cb4027818e)) (q (w 0x13a41b486690476 0xae174852e8053 0x31a021c2610511 0x362023c3a90b4e) (w 0x1263d681bf03fa 0x1e1429a86a50509 0xf4c0214059845e 0x22404b86028087)))) (q (q (q (w 0x1e6373861480bf 0x2162ef82230c45 0x185a019c1410065 0x24e30e829b0556) (w 0xe52052c63f0495 0xc30e40a9822e 0x182c16e86028163 0x2c406e86028167)) (q (w 0x187c033860a817f 0xefc079813480cf 0x18541f485ed070e 0x17c0de813d04d2) (w 0xec30f860b0c06 0x2fc033c0670c46 0x1d7c17140bf8162 0xe1c1df834b01e6))) (q (q (w 0x180a063c105018b 0x2ac01140cb83e6 0x2c405f80cb0076 0x3fc0c5863a8157) (w 0x13ac27486a50c82 0x6f405580b100be 0x13403040bf8c06 0xdc412282e300a6)) (q (w 0x6dc29481bf051a 0xc9c39c85cf020a 0x188c04285ed017e 0x17c0ab86150306) (w 0x182c31287050c06 0x19c05880ab016e 0xb7c301404d8162 0x1d341db405f809a)))))))))) (q (q (q (q (q (w 0x85c02f87050c3e 0x2ac05b804d053a 0x19a410c84f8809b 0x61c27481d502e2) (w 0xec022873902c6 0x1161f080310286 0x116c0bb81bb0105 0x13410580b7011a)) (q (w 0x5ec082804480bf 0x13410581e90162 0x13c2e7404580be 0x188c1e0806f0bda) (w 0x187c1f08143008a 0x7a430580b30416 0xaa022c0b1009a 0x1ce40e084e9014a))) (q (q (w 0x4608980110622 0xae116816b0059 0x113418480510011 0x62406d82e3061e) (w 0x6bc029809b01f6 0x50c00e85cf0232 0x5a40b6822b01ae 0xf4c008808b011a)) (q (w 0x12cc0268003093a 0x17b41f08409068e 0x4605880450056 0xb6c268830101f9) (w 0xcc17284330122 0x1cc11783ab073a 0xf8401880110c46 0x11405884b30226)))) (q (q (q (w 0x7608e80c48023 0x4430f815f0bda 0x312008c03b008a 0x441db402b824e) (w 0x8840a180b48023 0x182c105805f003e 0x44026847f0c4a 0x2cc30f401f8076)) (q (w 0x1340f48615003e 0xa0c3e7401f827e 0x415384d109f6 0x59c01982f1005e) (w 0x17b40218623045e 0x18540a1815f02e6 0x1340f480b10c4a 0x7c089803b0022))) (q (q (w 0xb60c285ec8003 0x134312861f02be 0x401d801f0022 0x460448001827e) (w 0x99c08281cf015d 0x7e05184bb03b2 0xd42017c0010bbd 0x334330835f002a)) (q (w 0x17b404c83d3022e 0x180c0a7807d011a 0x430e801100f2 0x56017838b0006) (w 0x7c2f680990151 0x540118623041a 0x430e83e10022 0x1854017838b0006))))) (q (q (w 0x60c31140158c4a 0x1f3a00ac0150c2a 0x71420682cb04f2 0xf6c1ef855300b2) (w 0x10e421d80030c3a 0x16dc0a181bd03a6 0x54117863b09be 0x177c03c86030022)) (w 0x1f8002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,434201),(1,1761333),(2,118761551192116),(3,8376949640860407933906971852718124),(6,53332085735449),(7,100609676443681),(8,524341),(10,68176231170101),(12,2072790),(13,138552692973661),(14,15101239453),(15,53332689977397),(16,572010484829167648),(18,135255030964276),(19,436900842579345425),(20,5699671573178608812398263671193622),(21,15101239441),(22,140202833535004),(23,1245237),(26,153933775577093),(32,117108525670452),(35,3578961117262458830865),(36,77076880182706103070728340),(37,140204712665272),(42,4611978784842451255318),(43,1581209),(46,7969817696441138839687),(49,9335065933273747882199),(50,4685896383670572982327),(52,122060556394709),(53,436896997912608776),(54,77077249207642526774820997),(56,9408825852231861542964),(58,117107988676660),(59,86321931657268),(60,12282175572),(61,5172638442649035714316601402818702),(63,117108257234996),(64,140202229309492),(67,117107988668468),(68,524312),(71,563017027993051168),(73,14363033724),(76,117107987808280),(78,140204242903217),(79,123709958054048),(80,37782363340203724858834988),(83,14497095734),(86,10367642178258853093398),(92,292768062317445137),(93,7969952807178738892852),(94,1896240299089592345),(98,15101239456),(99,15101239329),(103,7969822190145161560087),(105,140202229637172),(106,118761551241268),(115,14363033683),(116,140202833797333),(122,4612122917624860639254),(124,1148553160010858686),(143,7969682573058819367045),(146,869299194170900625),(151,68010047175511386971357332),(155,1013431976445812881),(159,696373),(165,12013690932),(168,77076695566629534834950196),(172,7708187255893969360899243682308125),(193,17114833109),(201,4612235510914549817373),(202,3468379729264097099801),(205,171156579197067286),(206,14497095863),(212,37783433354935644885319712),(224,3579091732647238639638),(227,12282388532),(233,4612172442924828999716),(238,103916265185332),(240,846777896961998900),(241,828760198978109492),(242,7711153400711058325512),(245,12987070831177568362525),(247,846777896961876020),(248,122112945055167462271975446),(256,123708011642932),(258,1139531664957300788),(260,12416639028),(263,12416393268),(264,12953526324),(281,1724948480633724960),(287,47834460512281),(288,38387896273767753061204000),(289,106115557081140),(294,1540282755446136851),(295,103366375276596),(296,106115556941876),(301,1720444885033271343),(302,139102986281012),(303,1139534415280119996),(310,1441187618577834016),(313,572010484829167671),(315,119998506430757941471871001),(319,12953575596),(329,1148515222295814196),(333,8322211925),(346,1148541614534811808),(347,38388006882169101574660118),(351,85772108308513),(352,37782068115712061126942728),(362,140204712583220),(365,224306412503116),(371,7859141735599918260276),(374,38387896201692564689485856),(375,12987985061900783452168),(390,121501739384857),(395,959367336950964276),(396,15101255833),(397,38388006895679900658098193),(401,3542180230654153293840),(404,119860794851473),(406,1135012671898640540),(412,140204712845364),(413,15100813340),(416,117112150016204),(418,140202833780893),(420,140200685862964),(421,1013430327178862752),(430,14497013812),(433,14295441460),(434,106115288719412),(437,9076626847211917049908),(438,14429659188),(441,65289853400911828973822004),(442,1441220604597608465),(449,123709488111668),(456,100616321007668),(470,972894627433701508),(476,7969952822025031721012),(478,563017029335531597),(479,1013428677710028960),(483,828760199582089268),(486,38388006895679900658098201),(488,106115154313268),(491,139100905914420),(502,96718751479049958212427805),(506,1148539963723669556),(509,959372835784204340),(512,15100993689),(517,27984887861),(521,37782068115730203068801032),(523,1139516820878950452),(524,104465886666804),(525,139103322153144),(527,140202833780920),(530,959367336950997044),(539,1441205211435073553),(542,29319661214925547374821384),(547,38388006895682650913603616),(548,15101239449),(552,959370087072161844),(553,15101280465),(557,12953518237),(565,38388006873149807692054560),(589,1837528577726980174),(611,140203706269886),(616,222652312633348),(622,217707194990636),(625,66796730625444760787353622),(626,3481873),(632,3514649),(633,3547417),(639,3481897),(641,12987070831177568067609),(646,224854020571180),(661,35738288857105),(664,139102919524565),(670,3547457),(679,3481929),(696,3449175),(701,38386900045993434027507756),(707,140202632265903),(715,499949041896489006),(719,3468379745756368805910),(724,38388006895683750760792096),(747,101708449873944),(754,1013415480079679516),(791,1720444885033271358),(802,3416445),(804,4612235510914549915680),(816,9335115471769868869780),(820,3383679),(822,115457101809195093984813111),(828,1148519072331612310),(829,3416405),(838,7563957791726800871560),(841,3320765255823988736044),(847,7969700589106596290695),(857,3514709),(895,38388006873149807557795872),(897,1819524072808636460),(898,2023550),(900,186923151433810),(902,17114579119),(911,1396163716932059143),(913,154487088627780),(918,3394583760613008416790),(924,153933775577110),(934,135255031455928),(949,106115490054289),(954,180326417072145),(963,1477234009930588228),(967,9297978754048064987190),(969,138548934615101),(980,180325611864089),(986,162732083355656),(993,108312969494662),(1000,140200014921881),(1002,414377897109954568),(1009,6493961058811382956168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7c2011c3ad0011 0x2c08f84d1011a 0x17b404c869f0046 0x173c00f824d03d6) (w 0x15bc2c084370e3e 0x102c21d85350a42 0x50c00a822f03a6 0xe2c03c8603037a)) (q (w 0x430e85df0c2a 0xba000c0110006 0x1854000861f0892 0x9fc0924001827e) (w 0xe3b5824704ae 0x2e1bd83c500c5 0xd2c1df82b505c5 0xdb2008c3890246))) (q (q (w 0x41b140158002 0x8e0568738803f 0x802017c0010401 0xada018c00106ca) (w 0x173c107812b019e 0xc6c13780410bbe 0xfb2019c00107c2 0x14f401985ed0f26)) (q (w 0xce24e866d0b82 0x1ce40e0831f0051 0x542014c3e101ea 0x1872021c0010232) (w 0x40f140458536 0x13e00081e0809b 0x102028c0010421 0x40ee40418002)))) (q (q (q (w 0x166000808680a7 0x71a02fc0010295 0x412740618002 0x1be000836a80cf) (w 0xe42039c0010bad 0x412140798002 0x20e00083b880fb 0xf1a042c00107a1)) (q (w 0x41eb40878002 0x26600084168117 0x1204dc0010671 0x41fa40058002) (w 0x36000800c8147 0x1062052c00105cd 0x40f740a98002 0x2b600084248157))) (q (q (w 0x972057c0010525 0x403a40b18002 0x2ce00082d480eb 0xe0a05ac00106b9) (w 0x422840b78002 0x32e0008372817f 0x812066c001062d 0x41fd40cf8002)) (q (w 0x366000820881af 0xd22012c0010049 0x410740db8002 0x1de000807681bb) (w 0x94203fc00100fd 0x400740df8002 0x34e00080d2801f 0x20205dc0010175))))) (q (q (q (q (w 0x406a40818002 0x6000807081ab 0xba012c47b0049 0x2dc304402f80a2) (w 0x38605b860a80e3 0x54a02fc05f0011 0x2ac00440e3865a 0x342ef4009817e)) (q (w 0x15c2ef4015802a 0x5600a861e8157 0x23427140bf8c3a 0xd7c04180d10666) (w 0x346119825a8107 0x177a072c087028d 0x25c011401f803e 0x8e08980bf07c2))) (q (q (w 0xa540fd81490335 0x13c09d808d0116 0x184089807900de 0x19a03cc0d908fe) (w 0x12240a382ed0442 0x2a423c80b104ce 0x16403a835306aa 0x18423f8079016a)) (q (w 0x188c08983e10c06 0x182c05f801f0046 0xcc1c585de8047 0x32c0414033817e) (w 0x33402e80bb0f86 0x143018061001e 0x1cc2ef838b00fe 0x8c05f83e10066)))) (q (q (q (w 0xce1e68602800b 0x122c1f081930bd9 0x6643f185ce80b3 0x11c13381fb0322) (w 0x23417680170026 0x21c0378221028e 0x10405680a5009e 0x18423f80d900b2)) (q (w 0xf8400281130066 0x182c011848b017e 0x180c0078020800b 0x1405f861504e6) (w 0xc2e740058c16 0x1441f08623004e 0x1405f80ab012e 0xa422d82be8007))) (q (q (w 0x2ac04b805100ae 0xe05f80050006 0x188c06783550131 0xd840498603033a) (w 0x4e00180bf000a 0x165c11e8229000d 0x904223857f031e 0x17b41d785030b52)) (q (w 0x35c082864900d6 0xa741f08603010a 0x1e055803b0916 0xd8402b838f014d) (w 0x140018013000e 0xc64001c61f017e 0x1e03b812e800b 0x1630e80050bbd)))))) (q (q (q (q (q (w 0x27c03181050619 0xfcc00586150702 0x18740018623000a 0x12743c986fe8017) (w 0x414034839901c2 0x17b2009c003013e 0xec30a82bd0826 0x1c41d987d48043)) (q (w 0xec00980210bca 0xfcc04f8105023a 0x2c0028003016e 0xecc03485fe800b) (w 0x14d432284a30732 0x1e3c2f185c706ea 0x2d408e81270bfa 0xfcc05b8381013e))) (q (q (w 0x122c24e8003000a 0x132002c61d0016 0xc2c02d400b81ca 0xb6c2bd84b5060a) (w 0x139425183a3076a 0x14d429c86690c8a 0xdc0d383750a66 0x4e28682350916)) (q (w 0xf9c29b80bd0935 0xbb40d4846b0546 0x8611a848b000a 0x13cc2b8827709b9) (w 0xbb42e085bf044a 0xa6c24580d10c5e 0xb0c39180348047 0xcd404a809109a2)))) (q (q (q (w 0xf9c050872c804f 0x9ac38180270b3e 0x122c047833504e2 0x177a013c0050536) (w 0xa6001838701aa 0x17b41c680dd000d 0x19404683b30bbe 0x792003c003056e)) (q (w 0x108c21380390732 0xe3409b81230b9e 0xaf400383d90bbe 0x141378615066a) (w 0x6431186030006 0x22400283610052 0x10fc1fb8340800f 0x14c210866106b2))) (q (q (w 0xf14298825f08a6 0x173a014c3870836 0x25c13780b90056 0x9ac009402b8006) (w 0x178c2e3802104e2 0x23c062801d024e 0x188c245802b018e 0x1c00180050052)) (q (w 0x1c11f86148027 0x1e30180050026 0x1c001802f0c15 0xc8c2a787a8800f) (w 0x14ac1f383e509de 0xef401380230186 0x3c04785df0076 0x122c19a84010812))))) (q (q (q (q (w 0x3643a686150536 0x14003847f0006 0x14018860a800b 0x22001c003000e) (w 0x18405481fb01c6 0x122002c47f01b2 0x1e06f80410236 0x2bc021868d0651)) (q (w 0x5c03640098232 0x2c03782970b0e 0x11ec0568041014a 0x12007c0d900c2) (w 0x4e059800f0532 0x2a00bc0030c49 0x32401f803d00be 0xbbc13686928017))) (q (q (w 0x153c29d85890f6a 0x13bc27884f309fe 0x1ce421e805501ea 0x44c006803b012e) (w 0x187c3118603003b 0x4c00f80170306 0x224009c017053a 0x5240ca8602803f)) (q (w 0x1c341ec80ed00f6 0x274157807d0896 0x1441468007020a 0x60c23d860b01b6) (w 0x5c00f861f001a 0x3ac06d40078026 0xa6433c80050146 0x2cc00780d900c2)))) (q (q (q (w 0x1630a8017000e 0x177a003c0250bb1 0x1400b80070022 0x3e028841e800f) (w 0x1872008c3870169 0xf0c210401381d2 0x99c26380f908aa 0x13c40d3853b053e)) (q (w 0x41409380c10b9e 0x11ec1c380c50f26 0x25c00c83f9068a 0x3a400986030076) (w 0x1400b80070c2a 0x1c0088004800f 0x1443a640078c2a 0x1430c860f0e0a))) (q (q (w 0x182a008c003000e 0x140088615001e 0x1e1a38005800e 0x3e00281590535) (w 0xcea008c3610029 0x177c15e803b0826 0xfc404f8025000a 0x5c008809b0c46)) (q (w 0x400440118c16 0x173c2f680770016 0x2043c38775001e 0x14f42a785810b6a) (w 0x159c33d86b30bbe 0xaf4384801d0ad6 0x187c30e80e70036 0x5c0088045093a))))))) (q (q (q (w 0xe3a000c007000a 0x180c03080b50fa2 0x1c00880170002 0x4430e40018c16) (w 0x9411f85de8013 0x1400480010c4a 0x104c01640098006 0x942ef82bd0076)) (q (w 0x11400486250c06 0xc00280010022 0xe14e80018c16 0x222004c0570001) (w 0x46c06d40038006 0x17aa005c001002e 0x188c15e800b0582 0xd84082800d0076))) (w 0x34c1c780db0096 0x14001801700a2 0xbc00380010012 0x2)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h36 h44 h51 h58 h59 h64 h79 h116 h120 h122 h124 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u50 := (R (R (R Z4141 u51 51) u114 114) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1392,(R u79 Z2426 79),Z4056⟩,⟨Z502,Z1583,(R u121 Z3037 121),Z502⟩,⟨(R u79 Z774 79),(R u101 Z1939 101),Z3515,(R u79 Z774 79)⟩,⟨(R u85 Z1109 85),(R u124 Z2255 124),Z3759,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R Z2482 u128 128),Z4140⟩,⟨(R u79 Z543 79),(R (R Z1628 u28 28) u64 64),(R (R Z3180 u58 58) u64 64),(R u79 Z543 79)⟩,⟨(R u79 Z809 79),(R u36 Z2029 36),Z3574,(R u79 Z809 79)⟩,⟨Z1182,Z2335,Z3830,Z1182⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1525,(R u120 Z2794 120),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z590 u28 28) u44 44),(R u50 Z1729 50),(R Z3258 u128 128),(R (R Z590 u28 28) u44 44)⟩,⟨(R u20 Z897 20),(R u121 Z2096 121),Z3644,(R u20 Z897 20)⟩,⟨(R u57 Z1245 57),Z2365,Z3886,(R u57 Z1245 57)⟩⟩,⟨⟨Z403,Z1546,(R u57 Z2924 57),Z403⟩,⟨(R Z697 u10 10),(R u101 Z1895 101),Z3341,(R Z697 u10 10)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2170,Z3707,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R Z1337 u122 122),Z2388,Z3944,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u124 Z1424 124),Z2435,Z4068⟩,⟨Z506,(R u79 Z1587 79),Z3105,Z506⟩,⟨Z790,(R u37 Z1972 37),Z3522,Z790⟩,⟨(R u21 Z1131 21),Z2262,Z3764,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1510,(R Z2487 u128 128),(R u65 Z128 65)⟩,⟨Z548,Z1634,Z3204,Z548⟩,⟨(R u79 Z813 79),(R u120 Z2047 120),Z3598,(R u79 Z813 79)⟩,⟨(R Z1206 u56 56),Z2342,Z3866,(R Z1206 u56 56)⟩⟩,⟨⟨Z285,Z1532,(R u120 Z2840 120),Z285⟩,⟨Z611,(R u36 Z1770 36),(R Z3262 u128 128),Z611⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),Z3652,Z936⟩,⟨(R u121 Z1268 121),Z2369,Z3903,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1554,(R u57 Z2928 57),(R u65 Z434 65)⟩,⟨(R u79 Z756 79),(R u37 Z1907 37),Z3432,(R u79 Z756 79)⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3713,(R u85 Z1060 85)⟩,⟨Z1341,(R Z2406 u15 15),Z3951,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z1433 124),Z2450,Z4114⟩,⟨Z516,Z1592,(R u57 Z3118 57),Z516⟩,⟨Z795,(R u101 Z1987 101),Z3546,Z795⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3783,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1514,(R (R (R u50 Z2563 50) u52 52) u58 58),(R u36 Z150 36)⟩,⟨(R u79 Z556 79),(R Z1655 u128 128),(R (R Z3210 u122 122) u128 128),(R u79 Z556 79)⟩,⟨Z817,(R u120 Z2057 120),Z3613,Z817⟩,⟨Z1222,Z2346,Z3876,Z1222⟩⟩,⟨⟨Z332,Z1538,(R u120 (R u116 Z2886 116) 120),Z332⟩,⟨Z615,(R u36 Z1822 36),Z3325,Z615⟩,⟨Z979,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3660,Z979⟩,⟨Z1288,Z2373,Z3917,Z1288⟩⟩,⟨⟨Z491,Z1562,(R u121 Z2938 121),Z491⟩,⟨(R u79 Z761 79),(R u37 Z1911 37),Z3437,(R u79 Z761 79)⟩,⟨(R u21 Z1078 21),Z2218,Z3719,(R u21 Z1078 21)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2414,Z3960,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R (R Z2461 u44 44) u64 64),Z4123⟩,⟨Z528,(R u79 Z1598 79),(R u121 Z3143 121),Z528⟩,⟨(R u79 Z805 79),(R u101 Z1998 101),Z3568,(R u79 Z805 79)⟩,⟨(R u85 Z1167 85),Z2329,Z3821,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1518,(R u50 Z2770 50),(R u36 (R u20 Z160 20) 36)⟩,⟨Z570,Z1712,(R (R Z3234 u59 59) u64 64),Z570⟩,⟨Z822,(R u57 Z2074 57),Z3617,Z822⟩,⟨(R Z1229 u84 84),Z2356,Z3880,(R Z1229 u84 84)⟩⟩,⟨⟨(R u79 Z344 79),Z1542,(R u120 (R u116 Z2897 116) 120),(R u79 Z344 79)⟩,⟨(R u79 Z647 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3333,(R u79 Z647 79)⟩,⟨(R u20 Z995 20),(R Z2166 u122 122),Z3666,(R u20 Z995 20)⟩,⟨(R (R Z1313 u10 10) u58 58),Z2382,Z3929,(R (R Z1313 u10 10) u58 58)⟩⟩,⟨⟨Z498,(R Z1577 u15 15),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z498⟩,⟨(R u79 Z769 79),(R u101 Z1934 101),Z3501,(R u79 Z769 79)⟩,⟨(R u85 Z1104 85),Z2222,Z3746,(R u85 Z1104 85)⟩,⟨Z1388,(R u79 Z2418 79),(R (R Z4043 u51 51) u115 115),Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1393,(R u79 Z2427 79),(R (R Z4058 u51 51) u115 115)⟩,⟨Z503,Z1584,(R u121 Z3038 121),Z503⟩,⟨(R u79 Z775 79),(R u37 Z1959 37),Z3517,(R u79 Z775 79)⟩,⟨(R u85 Z1111 85),Z2256,Z3760,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1501,(R Z2484 u128 128),(R (R Z4152 u51 51) u115 115)⟩,⟨(R u79 Z544 79),(R (R Z1629 u28 28) u64 64),(R (R Z3181 u58 58) u64 64),(R u79 Z544 79)⟩,⟨(R u79 Z810 79),(R Z2035 u56 56),Z3575,(R u79 Z810 79)⟩,⟨(R u20 Z1187 20),Z2339,Z3835,(R u20 Z1187 20)⟩⟩,⟨⟨Z247,Z1527,(R u120 Z2795 120),Z247⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R u50 Z1732 50),(R Z3259 u128 128),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,⟨(R u50 (R u20 Z898 20) 50),(R u121 Z2100 121),Z3645,(R u50 (R u20 Z898 20) 50)⟩,⟨(R u57 Z1248 57),Z2366,Z3895,(R u57 Z1248 57)⟩⟩,⟨⟨Z404,Z1547,(R u57 Z2925 57),Z404⟩,⟨Z718,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3380,Z718⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3708,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R Z1338 u122 122),Z2390,Z3945,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z1427 124),Z2437,(R (R Z4072 u51 51) u115 115)⟩,⟨Z507,Z1588,(R u57 Z3106 57),Z507⟩,⟨Z791,(R u37 Z1974 37),Z3524,Z791⟩,⟨(R u21 Z1140 21),(R u124 Z2265 124),Z3776,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1511,(R u50 Z2551 50),(R u65 Z129 65)⟩,⟨(R u79 Z550 79),Z1644,(R (R Z3205 u122 122) u128 128),(R u79 Z550 79)⟩,⟨Z814,(R u120 Z2051 120),Z3602,Z814⟩,⟨Z1216,Z2343,Z3868,Z1216⟩⟩,⟨⟨Z287,Z1533,(R u120 Z2841 120),Z287⟩,⟨Z612,(R u36 Z1774 36),Z3319,Z612⟩,⟨(R u20 Z941 20),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3653,(R u20 Z941 20)⟩,⟨(R u121 Z1271 121),Z2370,Z3907,(R u121 Z1271 121)⟩⟩,⟨⟨Z455,Z1557,(R (R (R u57 Z2929 57) u58 58) u59 59),Z455⟩,⟨(R u79 Z757 79),(R u37 Z1908 37),Z3433,(R u79 Z757 79)⟩,⟨(R u85 Z1062 85),Z2197,Z3715,(R u85 Z1062 85)⟩,⟨Z1355,Z2409,Z3952,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z1436 124),(R Z2457 u44 44),Z4115⟩,⟨Z520,(R u79 Z1595 79),(R u121 Z3132 121),Z520⟩,⟨Z796,(R u101 Z1995 101),Z3563,Z796⟩,⟨(R u85 Z1157 85),Z2299,Z3810,(R u85 Z1157 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1515,(R (R (R u50 Z2565 50) u52 52) u58 58),(R u20 Z155 20)⟩,⟨(R u79 Z557 79),(R Z1656 u128 128),Z3211,(R u79 Z557 79)⟩,⟨Z818,Z2064,Z3614,Z818⟩,⟨(R u120 Z1223 120),Z2348,Z3877,(R u120 Z1223 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1539,(R u120 Z2889 120),(R u79 Z334 79)⟩,⟨Z616,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3327,Z616⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2147,Z3661,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2374,Z3918,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z492,Z1566,(R u121 Z2940 121),Z492⟩,⟨(R u79 Z762 79),(R u37 Z1913 37),Z3439,(R u79 Z762 79)⟩,⟨(R u21 Z1080 21),Z2219,Z3722,(R u21 Z1080 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u79 Z2415 79),Z4034,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1475 85),Z2468,Z4124⟩,⟨Z532,(R u79 Z1599 79),(R u121 Z3144 121),Z532⟩,⟨(R u79 Z806 79),Z2011,Z3569,(R u79 Z806 79)⟩,⟨(R u85 Z1168 85),Z2330,Z3823,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1519,(R u50 Z2771 50),(R u36 (R u20 Z161 20) 36)⟩,⟨(R (R Z587 u10 10) u44 44),(R u50 (R u36 Z1724 36) 50),(R (R Z3236 u59 59) u64 64),(R (R Z587 u10 10) u44 44)⟩,⟨Z883,(R u57 Z2076 57),Z3618,Z883⟩,⟨Z1235,Z2358,Z3881,Z1235⟩⟩,⟨⟨Z378,Z1543,(R u120 (R u116 Z2898 116) 120),Z378⟩,⟨(R u79 Z648 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3334,(R u79 Z648 79)⟩,⟨(R u20 Z1001 20),(R Z2167 u122 122),Z3668,(R u20 Z1001 20)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2383,Z3930,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩,⟨⟨Z499,(R Z1579 u15 15),(R u124 (R u121 Z3026 121) 124),Z499⟩,⟨(R u79 Z771 79),(R u101 Z1936 101),Z3509,(R u79 Z771 79)⟩,⟨(R u85 Z1106 85),Z2250,Z3752,(R u85 Z1106 85)⟩,⟨Z1389,(R u79 Z2421 79),Z4049,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1421,(R u79 Z2428 79),Z4063⟩,⟨Z504,(R u79 Z1585 79),(R u121 Z3041 121),Z504⟩,⟨Z777,(R u37 Z1961 37),Z3519,Z777⟩,⟨Z1129,(R u124 Z2259 124),Z3762,Z1129⟩⟩,⟨⟨(R u65 Z126 65),Z1504,(R Z2485 u128 128),(R (R Z4153 u51 51) u115 115)⟩,⟨(R u79 Z545 79),(R (R Z1631 u28 28) u64 64),(R Z3183 u58 58),(R u79 Z545 79)⟩,⟨(R u79 Z811 79),(R u120 Z2045 120),Z3578,(R u79 Z811 79)⟩,⟨(R u20 Z1193 20),Z2340,Z3854,(R u20 Z1193 20)⟩⟩,⟨⟨(R Z271 u5 5),Z1529,Z2806,(R Z271 u5 5)⟩,⟨Z603,(R (R (R Z1761 u97 97) u100 100) u114 114),(R Z3260 u128 128),Z603⟩,⟨(R u50 (R u20 Z899 20) 50),(R u121 Z2102 121),Z3649,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u57 Z1251 57),Z2367,Z3896,(R u57 Z1251 57)⟩⟩,⟨⟨Z405,Z1550,(R u57 Z2926 57),Z405⟩,⟨Z719,Z1905,Z3395,Z719⟩,⟨(R u21 Z1046 21),(R (R Z2193 u44 44) u59 59),Z3710,(R u21 Z1046 21)⟩,⟨(R Z1339 u122 122),Z2394,Z3946,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),(R u124 Z1430 124),Z2439,Z4077⟩,⟨Z512,(R u79 Z1589 79),(R u57 Z3112 57),Z512⟩,⟨Z793,(R u101 Z1985 101),Z3525,Z793⟩,⟨(R u21 Z1142 21),(R u124 Z2268 124),Z3778,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1512,(R u50 Z2560 50),(R u65 Z130 65)⟩,⟨Z554,Z1646,(R (R Z3206 u122 122) u128 128),Z554⟩,⟨Z815,Z2052,Z3608,Z815⟩,⟨(R u120 Z1217 120),Z2344,Z3874,(R u120 Z1217 120)⟩⟩,⟨⟨Z288,Z1536,(R u120 Z2842 120),Z288⟩,⟨Z613,(R (R Z1791 u33 33) u51 51),Z3321,Z613⟩,⟨(R u20 Z944 20),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3654,(R u20 Z944 20)⟩,⟨(R u121 Z1274 121),Z2371,Z3909,(R u121 Z1274 121)⟩⟩,⟨⟨Z488,Z1558,(R u121 Z2935 121),Z488⟩,⟨(R u79 Z759 79),(R u37 Z1909 37),Z3434,(R u79 Z759 79)⟩,⟨(R u85 Z1066 85),Z2203,Z3716,(R u85 Z1066 85)⟩,⟨Z1358,(R u79 Z2412 79),(R (R Z3954 u51 51) u115 115),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z1439 124),(R (R Z2458 u44 44) u64 64),(R (R Z4117 u51 51) u115 115)⟩,⟨Z521,(R u79 Z1596 79),(R u121 Z3137 121),Z521⟩,⟨Z797,(R u101 Z1996 101),Z3564,Z797⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3817,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1516,(R (R (R u50 Z2567 50) u52 52) u58 58),(R u36 Z156 36)⟩,⟨Z558,(R Z1657 u128 128),(R (R Z3232 u59 59) u64 64),Z558⟩,⟨Z819,(R u57 Z2067 57),Z3615,Z819⟩,⟨(R u120 Z1224 120),Z2349,Z3878,(R u120 Z1224 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1540,(R u120 (R u116 Z2891 116) 120),(R u79 Z335 79)⟩,⟨Z617,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3328,Z617⟩,⟨(R u20 Z990 20),Z2156,Z3663,(R u20 Z990 20)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2375,Z3923,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩,⟨⟨Z495,Z1571,(R u121 Z2941 121),Z495⟩,⟨(R u79 Z763 79),(R u101 Z1932 101),Z3456,(R u79 Z763 79)⟩,⟨(R u21 Z1085 21),Z2220,Z3724,(R u21 Z1085 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2416,Z4035,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u85 Z1487 85),Z2470,(R (R Z4126 u51 51) u115 115)⟩,⟨(R Z533 u15 15),Z1606,Z3158,(R Z533 u15 15)⟩,⟨(R u79 Z807 79),(R u36 Z2016 36),Z3570,(R u79 Z807 79)⟩,⟨(R u85 Z1170 85),Z2332,Z3824,(R u85 Z1170 85)⟩⟩,⟨⟨Z172,Z1520,(R (R Z2777 u53 53) u56 56),Z172⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u50 (R u36 Z1726 36) 50),(R Z3237 u59 59),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,⟨(R u20 Z894 20),(R u57 Z2080 57),Z3619,(R u20 Z894 20)⟩,⟨(R u57 Z1239 57),Z2361,Z3882,(R u57 Z1239 57)⟩⟩,⟨⟨Z400,Z1544,(R (R u120 Z2909 120) u128 128),Z400⟩,⟨(R Z669 u69 69),(R u101 Z1889 101),Z3337,(R Z669 u69 69)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2168 u122 122),Z3670,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨Z1326,Z2385,Z3931,Z1326⟩⟩,⟨⟨Z500,Z1580,(R u124 (R u121 Z3028 121) 124),Z500⟩,⟨(R u79 Z772 79),(R u101 Z1937 101),Z3510,(R u79 Z772 79)⟩,⟨(R u85 Z1107 85),(R u124 Z2252 124),Z3756,(R u85 Z1107 85)⟩,⟨Z1390,(R u79 Z2424 79),Z4050,Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1423,Z2429,Z4064⟩,⟨Z505,Z1586,(R (R u124 (R Z3101 u122 122) 124) u128 128),Z505⟩,⟨Z789,(R u37 Z1969 37),Z3521,Z789⟩,⟨(R u21 Z1130 21),(R u124 Z2261 124),Z3763,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,(R Z2486 u128 128),Z4167⟩,⟨Z546,(R (R Z1632 u28 28) u64 64),(R (R Z3184 u58 58) u64 64),Z546⟩,⟨(R u79 Z812 79),Z2046,Z3579,(R u79 Z812 79)⟩,⟨(R u20 Z1199 20),Z2341,Z3861,(R u20 Z1199 20)⟩⟩,⟨⟨Z284,Z1530,(R (R (R Z2829 u51 51) u53 53) u56 56),Z284⟩,⟨Z604,Z1765,(R Z3261 u128 128),Z604⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2117,Z3651,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u121 Z1265 121),Z2368,Z3902,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z417 1),Z1553,(R u57 Z2927 57),(R u1 Z417 1)⟩,⟨Z720,(R u37 Z1906 37),Z3422,Z720⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2194 u44 44) u59 59),Z3712,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1340 u122 122),Z2399,Z3950,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1432,Z2444,Z4078⟩,⟨Z515,(R u79 Z1591 79),(R u57 Z3117 57),Z515⟩,⟨Z794,(R u101 Z1986 101),Z3545,Z794⟩,⟨(R u21 Z1144 21),(R Z2271 u100 100),Z3780,(R u21 Z1144 21)⟩⟩,⟨⟨(R u20 Z149 20),Z1513,(R (R (R u50 Z2562 50) u52 52) u58 58),(R u20 Z149 20)⟩,⟨(R u79 Z555 79),(R Z1654 u128 128),(R (R Z3207 u122 122) u128 128),(R u79 Z555 79)⟩,⟨Z816,(R u120 Z2053 120),Z3610,Z816⟩,⟨(R u120 Z1218 120),Z2345,Z3875,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1537,(R (R Z2858 u115 115) u117 117),(R u79 Z331 79)⟩,⟨Z614,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3322,Z614⟩,⟨(R (R Z962 u17 17) u51 51),(R (R Z2142 u10 10) u58 58),Z3656,(R (R Z962 u17 17) u51 51)⟩,⟨(R u121 Z1277 121),Z2372,(R (R Z3911 u51 51) u115 115),(R u121 Z1277 121)⟩⟩,⟨⟨Z489,Z1560,(R u121 Z2937 121),Z489⟩,⟨(R u79 Z760 79),(R u37 Z1910 37),Z3436,(R u79 Z760 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2217,Z3718,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2413,Z3959,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1441 u84 84),(R (R Z2460 u44 44) u64 64),Z4122⟩,⟨Z522,Z1597,(R u121 Z3138 121),Z522⟩,⟨(R u79 Z804 79),(R u101 Z1997 101),Z3566,(R u79 Z804 79)⟩,⟨(R u85 Z1166 85),Z2325,Z3820,(R u85 Z1166 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1517,Z2753,(R u20 Z158 20)⟩,⟨Z565,(R Z1658 u128 128),(R (R Z3233 u59 59) u64 64),Z565⟩,⟨Z821,(R u57 Z2070 57),Z3616,Z821⟩,⟨(R u120 Z1228 120),Z2354,Z3879,(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z343 79),Z1541,(R u120 (R u116 Z2892 116) 120),(R u79 Z343 79)⟩,⟨(R u79 Z645 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3331,(R u79 Z645 79)⟩,⟨(R u20 Z992 20),(R Z2164 u122 122),Z3665,(R u20 Z992 20)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2377,Z3924,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩,⟨⟨Z497,(R Z1574 u15 15),(R u121 Z2944 121),Z497⟩,⟨(R u79 Z767 79),(R u101 Z1933 101),Z3500,(R u79 Z767 79)⟩,⟨(R u85 Z1103 85),Z2221,Z3733,(R u85 Z1103 85)⟩,⟨Z1375,(R u79 Z2417 79),Z4041,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1496,Z2474,(R (R Z4134 u51 51) u115 115)⟩,⟨(R u79 Z539 79),(R Z1627 u28 28),(R (R Z3179 u58 58) u64 64),(R u79 Z539 79)⟩,⟨(R u79 Z808 79),(R u36 Z2022 36),Z3572,(R u79 Z808 79)⟩,⟨Z1180,Z2333,Z3825,Z1180⟩⟩,⟨⟨Z178,Z1521,(R u120 Z2793 120),Z178⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u50 (R u36 Z1728 36) 50),Z3253,(R (R (R Z589 u10 10) u28 28) u44 44)⟩,⟨(R u50 (R u20 Z896 20) 50),(R u121 Z2093 121),Z3620,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u57 Z1242 57),Z2362,Z3883,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,Z1545,(R u57 Z2923 57),Z401⟩,⟨Z671,(R u101 Z1891 101),Z3339,Z671⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2169 u122 122),Z3689,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R Z1336 u122 122),Z2387,(R (R Z3933 u51 51) u115 115),(R Z1336 u122 122)⟩⟩,⟨⟨Z501,(R u79 Z1582 79),(R u124 (R u121 Z3029 121) 124),Z501⟩,⟨(R u79 Z773 79),(R u101 Z1938 101),Z3512,(R u79 Z773 79)⟩,⟨(R u85 Z1108 85),Z2253,Z3758,(R u85 Z1108 85)⟩,⟨Z1391,Z2425,Z4054,Z1391⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
