import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2756142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650191573046) (lf 57349) (lf 57349)) (lf 3959873587) (lf 121510599237843) (lf 3522833)) (node (lf 7674638256168252833928) (lf 35738221912093) (lf 123709890928797) (lf 3506497)) (node (lf 999903581619568790) (lf 1441187619047702576) (lf 1603340847750594628) (lf 3244397)) (node (lf 1333088032240467976) (lf 1794243) (lf 17114783959) (lf 327715))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (lf 101167217918116) (lf 119311441649815) (lf 3211559)) (node (lf 696373) (lf 139101174472885) (lf 69825498701911) (lf 3195211)) (node (lf 12953329821) (lf 1597507) (lf 1007723) (lf 3375485)) (node (lf 4094042157) (lf 15906611405) (lf 17114816731) (lf 819235))) (node (node (node (lf 13356032135) (lf 14227914836) (lf 13356032135) (lf 13356032135)) (lf 9076653869361651925158) (lf 6376087635) (lf 3178801)) (node (lf 14429642887) (lf 69823350956091) (lf 14967070935) (lf 3424599)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 69826438291503) (lf 9664004112)) (node (lf 4228243495) (lf 16040714439) (lf 1139548160517701820) (lf 14362001448))) (node (node (node (lf 112711552868493) (lf 138553498501216) (lf 112711552868493) (lf 112711552868493)) (lf 12819341499) (lf 68725987057741) (lf 3522871)) (node (lf 121506572230797) (lf 140200686117039) (lf 1585320401457250336) (lf 3490145)) (node (lf 56628003282983) (lf 4765294601) (lf 1007699) (lf 10940022812)) (node (lf 35737416605713) (lf 1008921229322190992) (lf 3162371) (lf 12080431156)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 12550840499) (lf 120960574963908) (lf 3408153)) (node (lf 1812127763) (lf 68723570810909) (lf 139103053717709) (lf 3342661)) (node (lf 1318945) (lf 106115691421881) (lf 61029808365639) (lf 3244399)) (node (lf 483373) (lf 5436448837) (lf 16577667257) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 835651) (lf 13221601413) (lf 13221601413)) (lf 34638307680295) (lf 9076798002144061571222) (lf 3375401)) (node (lf 3691175955) (lf 103915996946589) (lf 12913153249393756520526) (lf 3342667)) (node (lf 15101075617) (lf 811075) (lf 2056427) (lf 3473789)) (node (lf 11879686309) (lf 5436465223) (lf 68726792364093) (lf 1925155))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 9076653868811560468630) (lf 14832853147) (lf 3277107)) (node (lf 188425) (lf 69823216705591) (lf 17114587351) (lf 3359067)) (node (lf 55528894308389) (lf 1630279) (lf 17114718383) (lf 9664225296)) (node (lf 12819243183) (lf 8781650092566125265038) (lf 1720444884832075870) (lf 876584))) (node (node (node (lf 9731956871) (lf 1925220) (lf 9731956871) (lf 9731956871)) (lf 12550824091) (lf 68725718556701) (lf 3195197)) (node (lf 990895282853224588) (lf 17114325179) (lf 123709890961569) (lf 3391845)) (node (lf 56628540203047) (lf 180325276221448) (lf 679987) (lf 105563585773596)) (node (lf 106114751783057) (lf 5704933395) (lf 3252619) (lf 139650057355316)))) (node (node (node (node (lf 1335443) (lf 12885778496) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 52232641470487) (lf 3522841)) (node (lf 237587) (lf 106115557187765) (lf 9298167940976811344076) (lf 3342663)) (node (lf 35736342732817) (lf 106115557171377) (lf 1612349146651181094) (lf 3482023)) (node (lf 1433773) (lf 7315497029) (lf 8523849851) (lf 1335363))) (node (node (node (lf 2617434119) (lf 1925315) (lf 2617434119) (lf 2617434119)) (lf 1396149973036711958) (lf 123709622509781) (lf 3506473)) (node (lf 5838921751) (lf 7084401006900703232156) (lf 15101321435) (lf 3375445)) (node (lf 303139) (lf 1859779) (lf 68726792233005) (lf 3383707)) (node (lf 11611185293) (lf 7449731143) (lf 14020088513050138345532) (lf 17046683683))) (node (node (node (lf 139273) (lf 14362173526) (lf 139273) (lf 139273)) (lf 12953526453) (lf 53332555817045) (lf 3473717)) (node (lf 10537361555) (lf 11732696719070832541742) (lf 53332690051153) (lf 3277149)) (node (lf 88255274414894044026257412) (lf 5839052807) (lf 16040960177) (lf 123154966773776)) (node (lf 16040452263) (lf 53331750395921) (lf 140204578824415) (lf 100067638165556))) (node (node (node (lf 44533509398537) (lf 1925222) (lf 44533509398537) (lf 44533509398537)) (lf 35738222026805) (lf 123709890978005) (lf 3211583)) (node (lf 14966595727) (lf 17114325167) (lf 1013431976714764448) (lf 3539301)) (node (lf 100617059360903) (lf 12175328519692063703106) (lf 2023603) (lf 117658213859356)) (node (lf 12953460909) (lf 14698586323) (lf 3350935) (lf 116560447045686)))) (node (node (node (node (lf 73733) (lf 14227767363) (lf 73733) (lf 73733)) (lf 103916265447603) (lf 1540278906820018198) (lf 3326235)) (node (lf 434205) (lf 139100906021045) (lf 1826911) (lf 3457353)) (node (lf 6509830161) (lf 869299194305118368) (lf 1925227) (lf 3252619)) (node (lf 1925295) (lf 15906513101) (lf 8523833403) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 101717107957911) (lf 123159866687700) (lf 3244331)) (node (lf 12282159251) (lf 9298010295745849426076) (lf 140202833862863) (lf 3490133)) (node (lf 1351843) (lf 6778691653) (lf 16980484269) (lf 3506559)) (node (lf 1433647) (lf 14966989007) (lf 139105067049149) (lf 12885426216))) (node (node (node (lf 86321394720901) (lf 15033204832) (lf 86321394720901) (lf 86321394720901)) (lf 4094124083) (lf 68725718605853) (lf 3408183)) (node (lf 981886983818403986) (lf 106115691372719) (lf 1585320401457348688) (lf 3375457)) (node (lf 98967120789636) (lf 98531217821735768159698950) (lf 1941681) (lf 15771762704)) (node (lf 35737416622121) (lf 14027448465) (lf 1148555360443547838) (lf 116560312827956))) (node (node (node (lf 7674566190327676371080) (lf 16913358972) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570860061) (lf 121510733455517) (lf 3375425)) (node (lf 14966546575) (lf 35738356260897) (lf 6913040483) (lf 3457383)) (node (lf 26940786663461) (lf 1925325) (lf 1126035161941164210) (lf 10469859356)) (node (lf 1466419) (lf 8043744303020015894674) (lf 3514795) (lf 12214648886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691405331) (lf 990910679573217476) (lf 3277077)) (node (lf 188435) (lf 68723839311917) (lf 139103322218701) (lf 3522881)) (node (lf 999903581619568782) (lf 1441187619047702560) (lf 1603340847750594596) (lf 3309933)) (node (lf 1333091880732508168) (lf 1925339) (lf 17114783927) (lf 1335336))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 103366241173668) (lf 118211661586583) (lf 3227943)) (node (lf 5704687645) (lf 106115557073053) (lf 69825498701903) (lf 3244363)) (node (lf 15100813469) (lf 565315) (lf 1941739) (lf 3391869)) (node (lf 7315267629) (lf 14832738445) (lf 17114816699) (lf 1335396))) (node (node (node (lf 7305658333200028598407) (lf 14227955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9076653869361651925142) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 14429905047) (lf 35738356211759) (lf 17114587355) (lf 3473751)) (node (lf 29140078370853) (lf 117111747289221) (lf 13503516619794991923246) (lf 98965710602256)) (node (lf 7449468967) (lf 13893165199) (lf 139104060407996) (lf 15033172008))) (node (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 12685107379) (lf 53332555702301) (lf 3359035)) (node (lf 846764701413228684) (lf 17114341567) (lf 1585320401323032608) (lf 3514795)) (node (lf 30239321546759) (lf 180325276237892) (lf 1007667) (lf 10469310492)) (node (lf 35737416572945) (lf 1728595) (lf 3187075) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 12148170899) (lf 120960776315076) (lf 3424537)) (node (lf 14161207443) (lf 68723570745373) (lf 121510330736797) (lf 3211591)) (node (lf 2214830097) (lf 106115691421873) (lf 61029808365607) (lf 3285391)) (node (lf 483375) (lf 6241787981) (lf 1777849) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 1597542) (lf 13221798021) (lf 13221798021)) (lf 30239992635415) (lf 9076770979996205891734) (lf 3408169)) (node (lf 5838659603) (lf 139100905971885) (lf 12913288357382577635406) (lf 3178833)) (node (lf 106113677893777) (lf 1614019) (lf 1941613) (lf 3506557)) (node (lf 12685025453) (lf 6376005711) (lf 1711436586065690716) (lf 1335403))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (lf 106115288719541) (lf 14967070931) (lf 3375413)) (node (lf 153933775552520) (lf 69823216672815) (lf 17114587343) (lf 3391835)) (node (lf 55528088969221) (lf 5839118407) (lf 16040714415) (lf 13087408144)) (node (lf 16040468655) (lf 1712209) (lf 1720444884832075838) (lf 1925160))) (node (node (node (lf 96216999387271) (lf 16912449636) (lf 96216999387271) (lf 96216999387271)) (lf 16845856923) (lf 68725718491165) (lf 3244349)) (node (lf 10805797015) (lf 12819292335) (lf 123709890896033) (lf 3424613)) (node (lf 56628540137479) (lf 745549) (lf 1666398938913718322) (lf 10469531676)) (node (lf 12953460911) (lf 6107619411) (lf 3260675) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 15772155968) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 52232641372183) (lf 3244315)) (node (lf 434195) (lf 106115557187741) (lf 8265136760400524181660) (lf 3375433)) (node (lf 53328528777233) (lf 106115557171361) (lf 13208364209366475784230) (lf 3359091)) (node (lf 1532077) (lf 7315628109) (lf 8389615707) (lf 1597603))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 1396146124410372118) (lf 14564384981) (lf 3522857)) (node (lf 47832446984211) (lf 9298023808194401697964) (lf 123710025162959) (lf 3391829)) (node (lf 319523) (lf 1613893) (lf 13429720636300764741676) (lf 3408255)) (node (lf 15906218149) (lf 7449862223) (lf 1711436585126035516) (lf 17046986878))) (node (node (node (lf 2751602697) (lf 15772336214) (lf 2751602697) (lf 2751602697)) (lf 105565532897460) (lf 68725987057755) (lf 3506485)) (node (lf 12550643867) (lf 106115691405495) (lf 53332690051105) (lf 3342685)) (node (lf 99517413499013) (lf 6912794631) (lf 1958097) (lf 9664495632)) (node (lf 16040583343) (lf 6510223377) (lf 140204578693311) (lf 105565196386356))) (node (node (node (lf 82209907429036952849072136) (lf 16912449638) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35738222026781) (lf 139103322218715) (lf 3277119)) (node (lf 12819062935) (lf 9371810785588751548590) (lf 1013431976714698912) (lf 3359079)) (node (lf 100067236438178) (lf 1695949) (lf 2056403) (lf 123155772080156)) (node (lf 11879686289) (lf 14295916691) (lf 3416479) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 103916265447589) (lf 1540282755446259734) (lf 3178789)) (node (lf 696349) (lf 139100906021021) (lf 53332690034775) (lf 3490121)) (node (lf 6510092321) (lf 869299194305052832) (lf 893035) (lf 3449251)) (node (lf 1053944579064430754) (lf 14832738501) (lf 17114833147) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 117661971955796) (lf 13355835527) (lf 13355835527)) (lf 105015777091735) (lf 1794139) (lf 3260715)) (node (lf 14429642899) (lf 9298023808193998979228) (lf 15101321423) (lf 3539285)) (node (lf 1368227) (lf 6778560517) (lf 15906480301) (lf 3539327)) (node (lf 3288719399) (lf 16040730831) (lf 139105000063196) (lf 548904))) (node (node (node (lf 112709673787525) (lf 15033221216) (lf 112709673787525) (lf 112709673787525)) (lf 4228341811) (lf 53332555767885) (lf 3424567)) (node (lf 1286173) (lf 12953575607) (lf 12986944728738600452128) (lf 3408225)) (node (lf 1368103) (lf 113263053914246) (lf 1712305) (lf 138548129792016)) (node (lf 26941189333009) (lf 15101206733) (lf 1148555359906676926) (lf 117659824472116))) (node (node (node (lf 7674638247921714299016) (lf 17046683755) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35738221977645) (lf 139103053766813) (lf 3408193)) (node (lf 14966513807) (lf 35738356162593) (lf 128658095751330) (lf 3506535)) (node (lf 22542605918217) (lf 1695939) (lf 2089207) (lf 15771861020)) (node (lf 3691421747) (lf 1744981) (lf 3547567) (lf 12214689846))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 92484965266054652776169490) (lf 120960776315090) (lf 3277079)) (node (lf 221203) (lf 68723839311901) (lf 123709890863261) (lf 3547567)) (node (lf 999903581619536014) (lf 1441187619047604256) (lf 1603336999258325028) (lf 3342701)) (node (lf 1333091880732491784) (lf 1053962173398220994) (lf 16577650871) (lf 12080021539))) (node (node (node (lf 13221568645) (lf 819267) (lf 13221568645) (lf 13221568645)) (lf 103366442524836) (lf 9076798002144061571270) (lf 3309863)) (node (lf 10182981059645553131524) (lf 139101174472877) (lf 69825364451415) (lf 3260747)) (node (lf 12953329809) (lf 581699) (lf 1958123) (lf 3416479)) (node (lf 7315234853) (lf 8707854109071898083468) (lf 9372081034554964132026) (lf 835619))) (node (node (node (lf 1122313) (lf 15772319828) (lf 1122313) (lf 1122313)) (lf 9076626847213796245654) (lf 14967087323) (lf 3309873)) (node (lf 118209782145159) (lf 69823350956087) (lf 140202699579599) (lf 3490135)) (node (lf 24741763391493) (lf 112163408068740) (lf 13503584176538449985582) (lf 100065222246416)) (node (lf 7449600047) (lf 16040845519) (lf 2089087) (lf 819240))) (node (node (node (lf 112711552966797) (lf 835684) (lf 112711552966797) (lf 112711552966797)) (lf 12685107355) (lf 68725987057693) (lf 3522875)) (node (lf 990879889489084556) (lf 12819325111) (lf 123710025212065) (lf 3539297)) (node (lf 56628540153895) (lf 180324605132808) (lf 811091) (lf 98966515908636)) (node (lf 11215841098488869093392) (lf 5839167571) (lf 3195139) (lf 15772057652)))) (node (node (node (node (lf 1335431) (lf 12885721152) (lf 1335431) (lf 1335431)) (lf 12550856883) (lf 1761367) (lf 3473689)) (node (lf 12013756563) (lf 95507501207548606221221916) (lf 139103053717661) (lf 3227975)) (node (lf 4362346525) (lf 106115691421857) (lf 61029808136231) (lf 3309935)) (node (lf 876603) (lf 7315529805) (lf 16510550200) (lf 12885426211))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 34638307581975) (lf 9076798002144061472918) (lf 3424553)) (node (lf 3691175943) (lf 139100905971869) (lf 123710025195735) (lf 3211601)) (node (lf 123708011454621) (lf 1630403) (lf 68726792429645) (lf 3539325)) (node (lf 15906250925) (lf 7449747535) (lf 1711436586065690684) (lf 1925283))) (node (node (node (lf 73733) (lf 14362116182) (lf 73733) (lf 73733)) (lf 12416639157) (lf 9224371956933029675162) (lf 3391797)) (node (lf 1270046982634954770) (lf 11732417495893935570990) (lf 9371954918371161194702) (lf 3490139)) (node (lf 55528894341157) (lf 6912860231) (lf 1958125) (lf 116557896908816)) (node (lf 12819226791) (lf 6510223439) (lf 1720444884831944766) (lf 16912449576))) (node (node (node (lf 11745239183) (lf 17046683748) (lf 11745239183) (lf 11745239183)) (lf 9224227824150620029082) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 12819112087) (lf 140200551833775) (lf 123709622460577) (lf 3457381)) (node (lf 88858040197222780681601030) (lf 745551) (lf 2056439) (lf 13087506460)) (node (lf 11879702673) (lf 5839151123) (lf 3293443) (lf 12214362166)))) (node (node (node (node (lf 873787397950718084) (lf 138551351017536) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094074917) (lf 1540282755446358086) (lf 3277083)) (node (lf 696339) (lf 139101174472891) (lf 9298167940976811278492) (lf 3408201)) (node (lf 53330676293661) (lf 106115557105825) (lf 1612345298024710182) (lf 3391859)) (node (lf 1925293) (lf 14027432133) (lf 8389615675) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 1396149973036613654) (lf 15101272279) (lf 3162411)) (node (lf 47832446984199) (lf 9298023808194401697948) (lf 140202833862871) (lf 3424597)) (node (lf 417827) (lf 5704884293) (lf 13429788191944845393964) (lf 3441023)) (node (lf 15906349229) (lf 7449731087) (lf 139105067180253) (lf 12080021544))) (node (node (node (lf 335881) (lf 138552827412566) (lf 335881) (lf 335881)) (lf 1531963) (lf 53332555816989) (lf 3522869)) (node (lf 14698127515) (lf 12953575611) (lf 53332689952801) (lf 3211615)) (node (lf 98967590576290) (lf 56630687948871) (lf 1958065) (lf 9664512016)) (node (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 1148555360443678942) (lf 12080144436))) (node (node (node (lf 114909770817679) (lf 17046683750) (lf 114909770817679) (lf 114909770817679)) (lf 68723839311931) (lf 123709890977949) (lf 3309887)) (node (lf 14966546583) (lf 1581121) (lf 1013431976446263456) (lf 3408231)) (node (lf 95668720124038) (lf 1679555) (lf 2056371) (lf 10469802012)) (node (lf 12953460881) (lf 14698602707) (lf 3449251) (lf 123157516910646)))) (node (node (node (node (lf 303109) (lf 14362001475) (lf 303109) (lf 303109)) (lf 846777897163571364) (lf 122610110882003) (lf 3227941)) (node (lf 434181) (lf 106115557138605) (lf 69825498701915) (lf 3539273)) (node (lf 53330676293649) (lf 869299194036617376) (lf 909419) (lf 3187075)) (node (lf 1417261) (lf 15906480325) (lf 16980599003) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 123159530176596) (lf 11208417415) (lf 11208417415)) (lf 105015642742935) (lf 6376104027) (lf 3309867)) (node (lf 118209782145171) (lf 1564735) (lf 17114603743) (lf 3359063)) (node (lf 1466531) (lf 55531042086981) (lf 1957999) (lf 85771570872336)) (node (lf 4228259887) (lf 14027448463) (lf 139105000063164) (lf 1597480))) (node (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 8254906427) (lf 68725987057749) (lf 3473719)) (node (lf 6241624093) (lf 140200686117047) (lf 1585320401457348640) (lf 3440993)) (node (lf 30239724216359) (lf 117661100425350) (lf 130857723101360) (lf 139647641436176)) (node (lf 35737416622097) (lf 14027432081) (lf 1148553160883421374) (lf 123157382692916))) (node (node (node (lf 7674638256168252850316) (lf 17047576702) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738221977629) (lf 123709890928845) (lf 3440961)) (node (lf 855771900466610318) (lf 35738221944865) (lf 55531981545509) (lf 3539303)) (node (lf 26940786647049) (lf 1794255) (lf 2023639) (lf 138548935098396)) (node (lf 3959857203) (lf 6241820741) (lf 3383707) (lf 15772074038))))) (node (node (node (node (node (lf 1335429) (lf 116561118134336) (lf 1335429) (lf 1335429)) (lf 12282405043) (lf 118761551708356) (lf 3375385)) (node (lf 417811) (lf 68723570810925) (lf 139103322218653) (lf 3293509)) (node (lf 999903581216882830) (lf 1441187618913386528) (lf 1603340847750348836) (lf 3211631)) (node (lf 385069) (lf 1679437) (lf 2023609) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 1597540) (lf 11074117765) (lf 11074117765)) (lf 1499191) (lf 8191327264458147414166) (lf 3326247)) (node (lf 1237015) (lf 139101174472861) (lf 69825364418639) (lf 3293515)) (node (lf 15100813457) (lf 680003) (lf 1925347) (lf 3441021)) (node (lf 7315365933) (lf 1695823) (lf 2072701) (lf 1335398))) (node (node (node (lf 2751537159) (lf 138552693194836) (lf 2751537159) (lf 2751537159)) (lf 9076653869361651826838) (lf 16846135515) (lf 3227955)) (node (lf 270359) (lf 69823350956079) (lf 14967038159) (lf 3539287)) (node (lf 55528357437477) (lf 116561454579844) (lf 17114718415) (lf 105562780467216)) (node (lf 11879702695) (lf 14966972559) (lf 69826438225983) (lf 835624))) (node (node (node (lf 1171471) (lf 876644) (lf 1171471) (lf 1171471)) (lf 12819325083) (lf 68725718556749) (lf 3178813)) (node (lf 990895282853224602) (lf 140200551866551) (lf 123710025113761) (lf 3375461)) (node (lf 56627600613383) (lf 180325276237832) (lf 811059) (lf 100066027552796)) (node (lf 11215908654132681342992) (lf 6107603027) (lf 3227907) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 12885737536) (lf 1597575) (lf 1597575)) (lf 12282388627) (lf 52232641470535) (lf 3490073)) (node (lf 945853788618670227) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3293511)) (node (lf 6509830173) (lf 106115691389105) (lf 1612349146651181126) (lf 3342703)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 2056315) (lf 12886237248))) (node (node (node (lf 2617319431) (lf 1597547) (lf 2617319431) (lf 2617319431)) (lf 1396149973036711974) (lf 9076798001593970114710) (lf 3457321)) (node (lf 5838659591) (lf 139100905906333) (lf 140202833862875) (lf 3342673)) (node (lf 1335331) (lf 1728707) (lf 68726792429613) (lf 3359103)) (node (lf 12684992677) (lf 6375989319) (lf 1711436586065559612) (lf 16912769148))) (node (node (node (lf 2751602697) (lf 14362132566) (lf 2751602697) (lf 2751602697)) (lf 12953526455) (lf 1810525) (lf 3424565)) (node (lf 1270064574820999186) (lf 11732696719620923932718) (lf 1843297) (lf 3178845)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 16040960209) (lf 117657408552976)) (node (lf 11745419407) (lf 6510223437) (lf 1720444884026638398) (lf 17046683688))) (node (node (node (lf 13892722831) (lf 876646) (lf 13892722831) (lf 13892722831)) (lf 1548349) (lf 105181121517887267174711324) (lf 3326269)) (node (lf 14966595735) (lf 17114325175) (lf 1013431976714764496) (lf 3506533)) (node (lf 88859811120685952352403462) (lf 876623) (lf 2023635) (lf 116558702215196)) (node (lf 106114751766673) (lf 14430150867) (lf 3326211) (lf 13087719478)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 3293467)) (node (lf 237573) (lf 103916399665309) (lf 9298154428528259072156) (lf 3424585)) (node (lf 4362346513) (lf 869299194305118384) (lf 1612349146650951718) (lf 3506547)) (node (lf 1532079) (lf 14832771277) (lf 8523833435) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 17046683715) (lf 9597689991) (lf 9597689991)) (lf 11437260579116744491030) (lf 15101272277) (lf 3195179)) (node (lf 10256777044238822162438) (lf 9298023808194401632412) (lf 15101321431) (lf 3473749)) (node (lf 811043) (lf 6778626117) (lf 16980484301) (lf 3473791)) (node (lf 8707709976289488437388) (lf 14027448519) (lf 139105067180221) (lf 12214255656))) (node (node (node (lf 9195012228) (lf 139652339056726) (lf 9195012228) (lf 9195012228)) (lf 4228358203) (lf 68725718605909) (lf 3359031)) (node (lf 14698373275) (lf 140200686117051) (lf 53332555735073) (lf 3318163)) (node (lf 94569074278532) (lf 56630687883271) (lf 1941713) (lf 9664552976)) (node (lf 1450033) (lf 15101206735) (lf 1148555360443678910) (lf 13087703092))) (node (node (node (lf 6493974569610265067656) (lf 16912449643) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570860085) (lf 139103053766869) (lf 3350935)) (node (lf 12819062927) (lf 35738356260913) (lf 1013430876934635680) (lf 3424615)) (node (lf 100066766635142) (lf 1794253) (lf 1728691) (lf 10469818396)) (node (lf 864788446912544912) (lf 14430134419) (lf 3482023) (lf 12214632502)))) (node (node (node (node (lf 565253) (lf 14362894422) (lf 565253) (lf 565253)) (lf 103366442524850) (lf 122610110881943) (lf 3326245)) (node (lf 696325) (lf 106115557138589) (lf 53332690001999) (lf 3162443)) (node (lf 10805813393) (lf 869298094524989600) (lf 876643) (lf 3219847)) (node (lf 3288703013) (lf 13758931085) (lf 16980598971) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 14227898452) (lf 13355901063) (lf 13355901063)) (lf 7010591510958326464662) (lf 6241869907) (lf 3326251)) (node (lf 12282159239) (lf 35738356244535) (lf 140202699612375) (lf 3408215)) (node (lf 1859747) (lf 55531042021381) (lf 69826438291535) (lf 10939924496)) (node (lf 7449485359) (lf 14966972615) (lf 139104999932092) (lf 14227767336))) (node (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 3506487)) (node (lf 103914386186381) (lf 12953575599) (lf 12986944728738600452128) (lf 3473761)) (node (lf 25841275035655) (lf 5436399685) (lf 1007715) (lf 10469269532)) (node (lf 35737416605737) (lf 15101206673) (lf 9408965512754617893054) (lf 12080414772))) (node (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311925) (lf 139103322218709) (lf 3473729)) (node (lf 999887088542466190) (lf 11806208975238779502624) (lf 59930162274341) (lf 3178861)) (node (lf 1333091880732508196) (lf 1925327) (lf 2023607) (lf 139648446742556)) (node (lf 3557187603) (lf 1531274456545771588) (lf 3457297) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1052440c34f0829 0x91a441c355093e 0x1b7211fc23f0ae2 0x221630582478e36) (w 0x221e0a982a90449 0x1732444c2070485 0xf9420b488b8b22 0xb5c170819a911b)) (q (w 0x223e2b085cc85af 0x106a448c7250dd1 0x32c30385fd0d7a 0x160426284249127) (w 0x225e39886bc912b 0x226e20d88998d26 0x8ca44ec34f06ca 0x1be432f85150ace))) (q (q (w 0x1b0c36285f70bf2 0x17de1a781650836 0x181c44fc7310cad 0x228e39287229143) (w 0x229e2d588a58db6 0x14b423088a989ba 0x11c02580029157 0x15bc2b985d4915b)) (q (w 0x22c61f88404915f 0x8c2459c8970c0d 0x1cd432f85cd0ac6 0x1b0436285f50bf2) (w 0x12ec2588384916b 0x22e62b48416916f 0x16ec45dc5730809 0x22fe2cd85ba917b)))) (q (q (q (w 0x1cba460c5810851 0x15bc21648c38e62 0x22fc3f44427884e 0x4a440a442d8fce) (w 0xb7c0cd48c590c2 0x13e428742df85aa 0x23262cd85be918f 0x232e35e87310d61)) (q (w 0x752466c7250cf5 0x1c7c35048cf8a92 0x234e39886d891a3 0x235e27088d58e5e) (w 0x1c4e2fe87130ad5 0x1b0a327c71b0c9d 0x8fa46cc6f90e22 0x159428248db85de))) (q (q (w 0x160c177824291bb 0x238639286b291bf 0x234c35e48e38db6 0x1b82472c41511a7) (w 0x239e34086e18dc6 0x1faa474c8cd0c99 0x1ad2475c81711be 0x12dc21448ed8e36)) (q (w 0x23c62b085c891df 0x1732479c59b0b79 0x1cc433c48f5858a 0x23e6398872091ef) (w 0x87a47dc89f0cf1 0x195c11748fd8ae2 0x15ec2be885691ff 0x240e47d83049203))))) (q (q (q (q (w 0xdc431e86d70d4d 0x15f42c64905831e 0x24262bf858c920f 0x18fe0c785f10c7d) (w 0x1052485c3ef0809 0x159c282490d911e 0x244615685be921f 0x1012489c59f0335)) (q (w 0x6a40cd4915891a 0x1936392864c922f 0x246624785370b85 0x246e37687110d6d) (w 0x66a48ec2ad043d 0x23dc39742e785ce 0x247e2ba891091ef 0x13c235cc6e30d71))) (q (q (w 0x12dc213492188fe 0x249639886f29247 0x165c2e649278dce 0x24ae24184ee9253) (w 0x163231ec63d031d 0x121c488492d8af6 0x24c606a80fe925f 0x912499c88f082d)) (q (w 0x4ec09e878b0b0a 0x2476103891c926b 0x8ca47dc8fb0605 0x1c9a49bc5fd0cae) (w 0x1c6c393464f8c9e 0x24ee32785ae9273 0x16bc117889f0e41 0x8ba49ec591058a)))) (q (q (q (w 0x19e4181493f858a 0xb1447d822e9283 0x233646687229287 0x1c6c33e49458606) (w 0x24ec10b49478c5a 0xdc446887069277 0x1b1448649498a86 0x197c2fa85f90e6a)) (q (w 0xb14250822f0cb6 0x243638d86c08bf3 0x253620a894b8e6a 0x17e42b1856911ea) (w 0x1c6c34b45f98942 0xd9c4a7c6dd0d2f 0x17524a9c4e112a3 0x1c6c32d49558b36))) (q (q (w 0x1734117865b8e6a 0x256638c85e692af 0x66a4adc0030c72 0x1c6c316495d8556) (w 0x2586227840892bf 0x1a8a4aec29912b9 0x25661b8800312b2 0x177a453c8a709b1)) (q (w 0x22942d749638aea 0x85a4b2c4e3114b 0x157c281496783f6 0x25ae103822092d3) (w 0x1a524b6c4a10829 0x11324b7c6b30e4a 0xc124b8c0d508f6 0x7ec1174973858a)))))) (q (q (q (q (q (w 0xa6c157819a92eb 0x25de0a485048537 0xbca4bcc8d50b99 0x99e08280ff04ce) (w 0x1402179c5f10bdd 0x1acc37483ff0aca 0x17c634a85ef8be6 0x87c17281af0335)) (q (w 0x1ba610388890442 0x197c4bdc6e30d89 0x25fe0a4817e92fb 0x13742d782f91115) (w 0x17d436c87210e6a 0x105435e86c10bfa 0xbe622e859107ca 0x16ba042c0850199))) (q (q (w 0xb4c18c46c18b22 0x137447383029303 0x239647284dc9307 0x20324c2c56907fd) (w 0x9bc18d49878672 0x262e1f284149313 0xc0a4c6c9450b5d 0x229426e498f91d2)) (q (w 0x264646984dc914b 0x16b24c9c5a30335 0x9fc1838995919a 0x26664be8232932f) (w 0x266e05881fb0836 0x1a6a4cec8a30c11 0x2686318899f8dc6 0x18424d1c11f0201)))) (q (q (q (w 0xa8c16f46118bf6 0x2696090831f063a 0xffa4d3c0a70195 0x26c3b249a98672) (w 0x26b647687269357 0x26be2f485e70005 0xc5a47fc5fd11fd 0x90a4d8c1cd038e)) (q (w 0x34c08049b385b6 0x26de02780ca936b 0x195c35a8985045d 0x1c8439385fd0bea) (w 0x1ad605382348beb 0x1f7a4c2c05506c9 0xce43fb49b98672 0x26f61c885aa9377))) (q (q (w 0x1d0a4dfc2070439 0x91c31649c187a6 0x18b62fd8632848f 0x1952319c5fb0cc1) (w 0x256c0c745fb8bf6 0x198629585aa8cab 0x138a4adc24d12d5 0x2843da496b929e)) (q (w 0x18e631c818e9387 0xdc24e2c567045d 0xa440cd46a38d46 0xaa414b819a938f) (w 0xffc2b085ae852f 0x17ce2f986b30e46 0x1c8e271894f06c5 0xab448885750445))))) (q (q (q (q (w 0x272e06a844c9393 0x1a524e6c5a10986 0x18b40c049cf9122 0x274e08f808093a3) (w 0x15a4eac8910c55 0x6bc10f49d78046 0xb14481893e93b3 0x1a6638886989207)) (q (w 0x2844d549db8c1a 0x236046821093bb 0x24fc4efc56311e9 0x1b642fe86570e5e) (w 0x3a22fec11b09c2 0x9344df49e180b2 0x279633e830493c7 0x279e02a80510e81))) (q (q (w 0x27a62f485e71159 0x1da24f5c24d1111 0x17324f6c11b021e 0x27c649f89ef8ac6) (w 0x18224f9c8a10195 0x116c1ff49f591c2 0x178c2f0800293ef 0x178e388862e8bc3)) (q (w 0x43c26e462f8c1a 0x26664cc841893f3 0x264a17cc4a105f1 0x2b406549938a52) (w 0x179c456800313f7 0x1c6c30545e78bd2 0x25b2305c67d0bd3 0x175a456c4a11322)))) (q (q (q (w 0xf944b649fd8b36 0x280615e823493ff 0x280e404824f0fe5 0x3a2502c44f0809) (w 0x282602e8a07823e 0x32a505c5690831 0xb144c64a0d80aa 0x5240c04a0f8b22)) (q (w 0x284e47d89749423 0x16ba50ac0d101cd 0x234c2704a178ac6 0x276c0654a198836) (w 0x286e0f9807c93b7 0x1f3a50ec0551421 0x23a50fc7c10942 0x239c2714a2181a2))) (q (q (w 0x289639886289447 0x263c10b46578cae 0x289e1f78428931f 0x9ae13582690af1) (w 0x1b561b888d10da9 0x99415944ab8956 0xace0f1830684cb 0x8de11b897d0831)) (q (w 0xada468c29d138d 0x22c1fc497d835e 0xad40c982ba8117 0xaee25e85d4856b) (w 0xce40c189a106c9 0xccc20549c780aa 0x28ae1f784069453 0x28b6142810d060d))))))) (q (q (q (q (q (q (w 0x140a517c7310dcd 0x1540c14a318ace 0x20c404585789467 0x22e29483830a4e) (w 0x20c620c85650a1d 0xc7418c81e911a1 0x28de04d8766946b 0xc6418f81ef05ad)) (q (w 0x28ee21a89069473 0xc7251ec44f09e5 0x1b403f4a3f83d6 0x1cbe517872e9483) (w 0x1632521c71b0e69 0x25bc1b44a45886e 0x24e649c86ea92df 0x81c10f4a478b5a))) (q (q (w 0xfd425684249493 0x293651286bc9497 0x293e14982a30335 0x66a528c4bd0bb1) (w 0x7c418f4a5383e2 0x23e647c86f294ab 0x23aa52bc8d90831 0x1c9437a48eb814e)) (q (w 0x23e647c850e94b3 0x296e01f80410489 0x241252ec9cf06c9 0x145252fc53f0a82) (w 0x22641b24a618aca 0x1b8c37d851494c7 0x293a362c6c50ace 0x299618e831f05b2)))) (q (q (q (w 0x7ac0cd8a4f1301 0x23424c0ca6503e2 0x1b1411b4a6783d6 0xa7452a42378832) (w 0x1bae38d86ea8d8b 0x51c2d889390a05 0x246c2804a558a5e 0x29ae29585bc94d3)) (q (w 0x22da521ca430ded 0xb7a45bc7d70fca 0x29b618c831f03e2 0x1aca37cc7110df1) (w 0xf5c27a46b394b2 0x29be25b84f494b3 0x13d2538c28b14a9 0x13da539c3d70966))) (q (q (w 0x28943794a75890a 0x289615e888a8de7 0x29de28389390b61 0x29e60ad80a70489) (w 0x25f2376c7110dd9 0x25f6110821f04c2 0xb7c53dc1c70639 0xb7a53ec29d11a2)) (q (w 0x29fe18c831f03de 0x7a4540c06d03a9 0xa744688a7d05be 0x15d410f4a7d94fe) (w 0xffc2278a838b7e 0x15d45358506950b 0x29ae112821f0282 0xc7c16982d914a5))))) (q (q (q (q (w 0xb4c0cd4a538632 0x9b6069826c950f 0x2a262c182dd0481 0x1412513c431144d) (w 0x34c0734a8b8666 0x2a3e2de8878951b 0x2a4642083e5109d 0x141435eca2f0d79)) (q (w 0x13e41a783390832 0x245e0e48916945f 0xc7c10f82250412 0x1b8c34d83669527) (w 0x2a5616b8a3e8d37 0x109a179c2f30005 0x14c1b44a97896a 0xb6453d82409533))) (q (q (w 0xc7416c88d094f7 0x1b40824a9b863e 0xb9e17682e6953b 0x90254fc197056d) (w 0xbb42eb8aa183a2 0x912551c5830b36 0x2a961038889039a 0x882553c4f90a21)) (q (w 0x12d446049d993b2 0x1a0e34286829183 0x1452554c2e71111 0x1ba2555c34f09f2) (w 0x160c55446e9954a 0xb742c188889553 0x81c551895c955b 0x2ac64c985d6955f)))) (q (q (q (w 0x2ace09482df0639 0x1bda55ac03d0481 0x11fc20246f78e36 0x66c16c8a3e8e37) (w 0x264a51fc2a5052a 0xa540cd4ab78396 0x65c15c4ab9854a 0x72c4fe42b98322)) (q (w 0xb6c11f41cb9572 0x2af62c885ca9577 0x2afe3ff82850ecd 0x17742ec85491325) (w 0x21cc14287769583 0x2b1615e85d89587 0x299e54d8a6714a5 0x264c0cd82e90bb1))) (q (q (w 0x15d429185bc958f 0xa8418c821f1526 0x176c2b685dc9527 0x177619c886a8bb7) (w 0x4e401381b102ad 0x5de09d81769593 0x8420b9c13b02e5 0x14a42d24211827a)) (q (w 0xd6e196835a8b4b 0xfe227dc33109f5 0xcac1a243f9865e 0xd1e1958346868b) (w 0xd720bac13b02e9 0x4e40ab435d865a 0x56609c815882af 0x27aa0aac13902a9)))))) (q (q (q (q (q (w 0x9a404649eb8afe 0x9a61258aac811b 0x14d248bc139122d 0x146c29945358a36) (w 0x5b6099816c8a67 0x8120b7c13302dd 0xc8c1a04205826a 0xd6619283588683)) (q (w 0x15120a7c131029d 0x14742a145458a3a 0x54609881508a87 0x23aa524c24d1491) (w 0x49453f48eb8162 0x297e28e8a5e94ff 0xa53ec12514f9 0x179400145ed8bda))) (q (q (w 0xe2f580028bcb 0x63a2f5c635031d 0x18ec0c746358c6e 0x18de3238204831f) (w 0x97a102c6490409 0x199412f463b8cc6 0x191e34f837084bf 0xdc2324c6a106e1)) (q (w 0x1a9c1b846638d4a 0xdc635483708ccb 0x110a34fc6c90885 0x1b3422146a18d96) (w 0x1a9638a856a8887 0x18ea2b5c7170ad5 0x1cc434f463b8e62 0x1a8639286a08d3f)))) (q (q (q (w 0x17fa352c7250d49 0x1b8c30745ff8e22 0x110e37184428c1f 0x97a300c6850c01) (w 0x1c742f5425f8d0a 0x191e38e86468bd7 0x1792334c71f0cd1 0x1c7c31a45e58e3e)) (q (w 0x192638f86488c6b 0x188a30ec7190c39 0x1c6434646238e32 0x18de38c86368d0b) (w 0x63a001c70b0005 0x1c2c331418f8e16 0x185e36b86168cc7 0x1a3a343c6d70d0d))) (q (q (w 0x1b5c2f6468d8dae 0x199636b86648bdb 0x186230fc6770c3d 0x19dc31346198cee) (w 0x19be33b866e8c4f 0x521bdc37b0029 0xcac00a432f865e 0x19de41780148657)) (q (w 0x52190c3210029 0xcc400a432d865a 0xdd61ba80148663 0x521c0c3810029) (w 0x209c00a468f8f7a 0x1aa640d80148d4f 0x52364c8050029 0x20e400a46cb906a))))) (q (q (q (q (w 0x1b5e40f80148d9b 0x52371c7ef0029 0x208c00a470b9056 0x1c563eb80148e23) (w 0x5238bc74b0029 0x4c1c240158eda 0x1c663c983848027 0xe12004c0090709)) (q (w 0x1eb438c400f801e 0x13ee09f84fa870b 0x19da046c13d0119 0x1e4419046778f56) (w 0xcc609f83308643 0x1a9a347c7830d1d 0x1e5c35446a78f46 0x1b263c786c88d53))) (q (q (w 0x1b32365c7af0d95 0x1e6c36b46cd8f66 0x1b8e3c586e28daf 0x1c42385c7a70e15) (w 0x1e1c38a47118f3e 0x1c5e39f87168e2b 0x72a00ac7610029 0x2419741cb8616)) (q (w 0xfcc4578547001e 0x1c760a485068e33 0x22440a4890f042d 0x18cc118471f8c9a) (w 0x6d42df47258e76 0x276415b821e8e63 0x24122d1c5750b46 0x141428d81a30722)))) (q (q (q (w 0xd3c3f0473f8a06 0xfb41a889ae8e97 0x21b23b6c4170836 0xa143b247918672) (w 0xf5c277479384fe 0x6ae0d58ab68f5b 0xc7418c85d90bb6 0x1ebe2c084c905c6)) (q (w 0x1ef632886ed0a05 0x2ae40e582e10639 0x7a40f78a868397 0x10223ebc31f0632) (w 0x72c18c47ef8666 0xfa41f389588397 0x206e4b58368900b 0x159411281410a09))) (q (q (w 0x207e470889107fe 0x244a411c499085d 0x6b62e185bf035a 0x209e2be84330b19) (w 0x20ae0b081670ca9 0x2222417c59b0bb1 0x82410f48358186 0x7bc0f4819a9073)) (q (w 0x7be05489ae83d3 0x33a487c49d1251 0x15cc21540898112 0x24a60b28aa69227) (w 0x60a136c20904d9 0x17524acc0cb045a 0x19524b5c53d0932 0x8bc0a58a878402)))))))) (q (q (q (q (q (q (q (w 0x4c40bf4aad8302 0x25432a4ab78266 0x51c0a581631597 0x25c2566c1850306) (w 0x25c62ce84c107ea 0x82c1fb80bb011d 0x18444ac408f81a2 0x4943a940d18c5a)) (q (w 0x2dc00186048417 0x27c04a8031016f 0x2adc30880cb0306 0x4ac3b346058c5a) (w 0x20141ff49598e8a 0x52c27f8163159f 0xbca568c1850306 0x32c04f8095015a))) (q (q (w 0x12c02382f295a7 0x2b5604a8ad30097 0x243c56bc8d509b9 0x8c256cc451093a) (w 0x18fc17982010152 0x52c0a3816302ba 0x8c256dc1850306 0x2b7e0548add8406)) (q (w 0x12e56f804b15b5 0x81c12580c31365 0x11441ff4adb8b0a 0x2b8e24e84dc95c3) (w 0x13244174ae588a2 0x16044174ae78b02 0x8ac27e86a495d3 0x8ae06581850306)))) (q (q (q (w 0x13f616d82e31001 0x16fa575c1410445 0x63c3364aed8b3e 0xc301466d851e) (w 0x7405280ad0c07 0x344065818515be 0x2bbe31686110c66 0x1da2571c45515c5)) (q (w 0xd12578c747023e 0x27a431c4af38056 0xc1415f82c301a2 0x2adc34183070502) (w 0x14524f4c0910c5a 0x2bd627c8ab782ca 0x12a57bc04b06e1 0x17b257cc6330c5a))) (q (q (w 0x4c3644afb8122 0xda257ec009001e 0x2a1a57fc0550672 0x8d4118809f02c6) (w 0x3c3664a8795be 0xc6a580c87d0012 0x2b6c3b34b0385c6 0x7ba582c10f13da)) (q (w 0x117427141ef815a 0x14842d68876960f 0x199c1464b098a36 0x26ba585c5eb0ccf) (w 0x18e40b1809f012a 0x2c362b185950466 0x2c342d782571615 0x63c3394a87950e))))) (q (q (q (q (w 0xd12167c257059e 0x3a4204839f0052 0x2c3629085aa9617 0x172a587c5950b5d) (w 0xffa588c1bd037e 0x2ba2589c3270646 0x2c56479853905ae 0x11c06580310301)) (q (w 0x2c0a58bc62d0c22 0x30c2154b198242 0x191c37f85349637 0x2c7e0d18b1d8a36) (w 0x2c860f385eb0c81 0x1aaa591c01f0a0d 0x68c29a46ab8c8e 0x81c125821e964b))) (q (q (w 0x2a061758a80964f 0x2c52594c2ef105d 0x2c5640087fd0f16 0x2cae19283231309) (w 0x18e2596c51f0a05 0x2b0231bc25b0c6e 0x92c16e8317053a 0x6f40dd8234965f)) (q (w 0x2c4c0d180c7150e 0x2cc60a58180950f 0x1a92586c51b1619 0x4c40c04b3389f2) (w 0x6842d94b358266 0x14b419e85ee966f 0x2c3e13a8b0e9673 0x205a052c6030149)))) (q (q (q (w 0xcc28a46038992 0x6fc0dd8aa69677 0xebc1d9850e967b 0x32c04182f2967f) (w 0x1df20bec17d0296 0x2c9a5a0c2a1053e 0xc459d4b438542 0x2d1600f85049677)) (q (w 0x21fa5a3c38d1649 0x13e42804b498992 0x2d3602a81809697 0x1b8a591c14b1645) (w 0x1314004800f0026 0x23cc58a84450742 0x20043fe82a11192 0x11ba1d0c7ff0fd6))) (q (q (w 0x26bc36880950122 0x179258ac6a30cc6 0x16fa5a7c0ad0152 0x2c7a5a8c2230aea) (w 0x18fc3824b1f8726 0x17225a9c51b164a 0x17325aac5210a3a 0x8ca5abc2c10b32)) (q (w 0x79c1008643169e 0xe4c2804b4f9642 0x2d6e27c8b3a96b3 0xd9a5aec52b0b75) (w 0xeb42e44b5f80aa 0x2cb25b0c4a309c2 0xb041814b2d8a36 0x2c24334828c96c7)))))) (q (q (q (q (q (w 0x79c5a78643031a 0x19a626488008c87 0x2925b2c3cd06cd 0x2bac58b4b678106) (w 0x27ee02389fa95d7 0x24009800f0d4d 0x2da629985aa962f 0x2d8259bc1a3166d)) (q (w 0x4840744b6b8abe 0x2bf64098afc96db 0x1fc25b7c1410a0d 0x7d43a24adb95b6) (w 0x2dce384854296e3 0x14025bac1f50eb9 0x172a5bbc51b0a3e 0xe6c24a4b798b32))) (q (q (w 0x151c4aa4b7b880e 0x2dfe29c88f296fb 0x20e40cd4b818556 0x3fc070807c9707) (w 0x1a400784c707b2 0xf6403e40e18182 0x7c418d40ff80de 0x2e1617181211582)) (q (w 0x2e1e33287030a65 0x32a5c4c70f0a85 0x29c26e8b8b910a 0x9d45b14b8d8932) (w 0x7640ef863c96c7 0x2cbc0f88ac0971f 0x1b5a597c58305ba 0x214c0098009001e)))) (q (q (q (w 0xa36164828c9723 0x13844a7c94f06d1 0x2e563418b629727 0x2e5e33c88c30b99) (w 0x32a168c67305a1 0x23345b14673816e 0x251c0c14b99961e 0x25c2f64b9b860a)) (q (w 0x27ec0488b0f171e 0x1b9436d86111146 0x18e459889ae973b 0x32c15f80a9045a) (w 0x1844316830313f6 0x2cc62d7872d0d06 0x2e7e0ae82c31735 0x17a406580a9019d))) (q (q (w 0xc0c33c867d0c76 0x9d42ca82bf0402 0x2e845c78af89743 0xdc41b486190d3a) (w 0xb1425184d10cca 0x154229846108ca 0x19945b18b8e8c33 0x1cec1e6868315de)) (q (w 0x26ba5d0c8f51726 0x1bac56f89fb1646 0x1cb439386330c22 0x18e4482852d0b56) (w 0xdc2591c1d903be 0x257c2d5804b0a5a 0x19ec33e889f1146 0x127459183050cf2))))) (q (q (q (q (w 0x2e6416285910946 0x25464a884e28097 0x9cc591cb970605 0x1b3c160859908de) (w 0x6025cbc647120a 0x27c58a4ba382b6 0x2d5c4824b1595d6 0x2e961f383fe96af)) (q (w 0x179a5c1c95d1705 0x18cc30886a315be 0x206c372833b066e 0x2b522f3c05509c6) (w 0xdc45cb873b0c22 0x2e9e0ef81d916ae 0x2bde44f895f15ed 0x173a5d4c8c30b9d))) (q (q (w 0x2e3a5d5c30511ee 0x277c1184bad8bda 0x32a4efc89f1186 0xb5c5604baf8c22) (w 0x2ece37981829763 0x2ed6306869906d1 0x16c25dbc0cb07a6 0x67c0d085030abe)) (q (w 0x16c645188910346 0x7c40f582d71561 0x2ee619d83649563 0x2b421789af0692) (w 0x6025ddc0a70152 0x5942828bbd93aa 0xd941ac8bbf89f2 0x2f0e14f8b269783)))) (q (q (q (w 0x24a434289fb06b1 0x171c3518611124a 0x179c19b86e50db2 0x1544a8881b09c6) (w 0x6022f3c49d0946 0x27cc11a4bc582ca 0x2f1e164863c93e7 0x249411a85c71251)) (q (w 0x5940658607113e 0x24a41d885149793 0x109a5e5c16509f2 0x2f3e0538bcd8692) (w 0x52c55685ed178d 0x18b40c1818103b6 0x2a1c56841db8c66 0x228c4708b390bde))) (q (q (w 0x2f1e126882695a3 0x1014203839b0689 0x125408f807897a3 0x2f4e1be806f07b2) (w 0x222a4a2c9450d81 0xb140258ad795ae 0x25540e98ac697ab 0x2b7a5ebcb8115d2)) (q (w 0x26bc56a88a19142 0x2eb256ac6a306e2 0x18cc5b1830515be 0xb14445873b0d06) (w 0x6040a0895a975b 0x32c30685e317b3 0x2f6e12080a702b6 0x2f7612682071112))))))) (q (q (q (q (q (q (w 0x9bc18185f30cf5 0x1ba25efc45d043e 0x6025f0c24d108a 0x21e43744be38c5e) (w 0x2f9e29c85bc97cb 0x1dea5f4c19b12ba 0x10bc2b98be9123a 0x2f7c5f2817514b6)) (q (w 0x91455283390136 0xb9415e8207049a 0x30c5e38be113d6 0x21a43744beb8afa) (w 0x30c49a8beb17db 0xd925f5c57d049a 0x183434c84070666 0x109405383490196))) (q (q (w 0x15f41f784330852 0xa0c2978a7697df 0xdc3714bf1828e 0x6a408f808100fa) (w 0x88c3a28ac902a6 0x117440d83cb07a6 0x17643ff82a90aea 0x1e2c3fe8bd71582)) (q (w 0xde04d8767011e 0x2b94066869f0db1 0x241430b849d07ce 0x2541e683cf0c7a) (w 0x11742c8881b17e2 0x116c58a41538136 0x2fce57f881b0d3a 0x1bc446ec8dd07fd)))) (q (q (q (w 0x77c0a386050d76 0x2fd626883cf120a 0x206c5f9844f123d 0x54c251849d17ea) (w 0x51c283491f855a 0x170c48286f10a56 0x2fd62278451162a 0x1b943088aeb0ce5)) (q (w 0x2fd426e8095013e 0x13742f786da8ce7 0x24442de844f0a56 0xf341e786730aea) (w 0x1ffc156891f1726 0x200416082c702a6 0x1e242be82bd006e 0x1d9c3fb87fb0fda))) (q (q (w 0x3dc03e491f8136 0x47c0f9805d01c6 0x206c1e583d30e8a 0xbc422e8297158e) (w 0x15f45eb80370ffe 0x26c3b3878b0ffa 0x20140af8182806f 0x1aec33e83ff12be)) (q (w 0xf3c0ec8605060a 0x206c04f8153079a 0x2fca07bc45d1732 0x2d5a0afcb930946) (w 0x19cc58a81890e76 0x6e40af84d1079a 0x15d42cf85390336 0x114422d89110b86))))) (q (q (q (q (w 0x271a302c2ad089e 0x1f41a9816703ae 0x123c004806f0ff2 0xb4371805901d2) (w 0x19ce08f89710ffa 0x201406589f507fd 0xf3c3a28673016e 0x27c1e583d3079a)) (q (w 0xab4302881b012a 0xdc40080f70ffe 0x26c3b3808f123e 0x1fec5f787f11376) (w 0x1e243fe878b0fda 0xde02a8beb0fee 0x1ba248fc5911149 0x1fac1268aeb8186))) (q (q (w 0x15f401b878f1026 0x27ac2e98578806f 0x163420e841f09f6 0x174e12682070afa) (w 0x15f43cb80c317c1 0x10742bc4b15978e 0x174c2c685290a4e 0x107612682070afa)) (q (w 0x29244ae82ad0ef5 0xce45ef809b17ca 0xaf4103824d154a 0x30c49a8bed13d6) (w 0x174e58a824d0afa 0x2bae3c7881315d5 0x174e2be824d0ba6 0x2bca58ac0090689)))) (q (q (q (w 0x2f1e20282230736 0x101c58a839b0809 0x130426387fd17bf 0x54a5f0c3ef0866) (w 0x117407b8b99058e 0x19cc05b8bae81ef 0x137404a809f0dca 0x3dc3ff8605055a)) (q (w 0x2e4c1e583d30e8a 0x26c3b38669011e 0x1fec5f087f11376 0x1e243fe878b0fda) (w 0x12642e987f70fd6 0x32a01bc055006e 0x1bec308899f1776 0x210431c89290dfa))) (q (q (w 0x2b0429e8573033a 0xafc16185db0bb2 0x210c3ca8797057a 0x18cc37e40f79032) (w 0x2a9c2e9c22f02a7 0x17542bc853d03f2 0x2b7c4fd80a48c0b 0x18a4318889f0c1e)) (q (w 0x2b02339c8190f2a 0xaa414b8b9985e2 0x2eee0a08223175f 0x84c06d86730302) (w 0x2632339c8450f2e 0x19ca4c6c465050a 0x2efa339c76f0676 0x26343b786731776)))))) (q (q (q (q (q (w 0x211c30285750b1e 0x3dc3cb884517ae 0x764556467382ca 0x18b41828adf13f6) (w 0x67434186330c22 0x15245538ac70dfa 0x59433988af0a7a 0x1e5c07b884109f6)) (q (w 0x206442188450f2a 0xc0a07bc57d107e 0x12743324673932a 0x186402549958946) (w 0x27ec0be81808c33 0x5f6308862d15f2 0x1a8a5cfc1d9173d 0x8aa5ddc4a3093a))) (q (q (w 0x804308862d171e 0x255c39d87330ad2 0xf343518597121e 0x7bc2f68bbb0bfa) (w 0x2b4054833b066e 0x172a115c2c513e6 0x1c340be85430e76 0x1274251899506e2)) (q (w 0x18b40ef8aac97c3 0x118c34e8aef0c66 0x2e7c1e785e706d2 0xb144f980ad0152) (w 0x1a745e04aef8456 0x1a140f7817d0296 0x12745778bbb06e2 0xb144f980ad0946)))) (q (q (q (w 0x51c556417d8456 0x18cc31688910a0a 0x255c39d87330ace 0x6844824aad8b9a) (w 0x16642cb89431206 0xf341e78aad0ac6 0x2b4115817d0bfa 0x2e7c16289f30152)) (q (w 0x26bc45080ca82fb 0x2de45c748a183de 0x1a743498af91186 0x1a142a18359130a) (w 0x26545dd83710e1a 0x240e24e84a3058a 0x21240be81651081 0x1e54421881901ee))) (q (q (w 0x3de1098bef107e 0x15407b8bef100d 0x117402540f7806e 0x166433689428097) (w 0x12c04f8bac95df 0xdc42c98bf08097 0x27c2f682f30c7a 0x206c1e683cf012a)) (q (w 0x32a57cc33908ba 0x18e43088b7983de 0x2a9c0a581470dfa 0x176c439853d177e) (w 0x51c5654bad95d2 0x2eb443a8bbf0296 0xb1415e833915f2 0x2b82565c2c3057e))))) (q (q (q (q (w 0xf3c3328ae187ce 0x60c57f8b8f079a 0x183447085e30d32 0x2b2a5d6c3390c12) (w 0x2b2e15f8bad13f6 0x34439482f71611 0x21ec37886ed15d2 0x34616282bd16ee)) (q (w 0x2ba60988bbf0f49 0x2494414853d0a25 0x2cac41b86930bb6 0x2ba456583250652) (w 0xce415e82c501a2 0x9d42ca8b3081a3 0x144e5cf845d15f2 0x21cc43887a717ad))) (q (q (w 0x14045a38afe9597 0x196432e88910d32 0x1c0431c8201045e 0x13e45df814b1142) (w 0x2ba64f980ad0672 0x21d4565c57d1595 0x2e6c0ef851315d2 0x2d1e4f980ad173e)) (q (w 0x80447fc8ff0c51 0x51c57486390306 0xce45df814b1142 0xbfa574c9f3015a) (w 0x7641478183128e 0x22843358ae90316 0xce45df814b028e 0x179a0c5c9f3015a)))) (q (q (q (w 0x2ab45f0845b079e 0x27cc05680a90672 0xa3c2b18aee851f 0x2e7c5cd818b03be) (w 0x26c1098b470096 0x12e06889f3015a 0x113c22e89c91065 0x23840c08b130282)) (q (w 0x1dac34e86950c5a 0xd62147c09b1656 0x2b4c1b28691154e 0x1bbc3088925133e) (w 0x14745bb86f10dce 0x2b419c804b06de 0x12e14780d113e6 0x4dc59a89d50a09))) (q (q (w 0x51c0c240d18262 0x1a2c3468635171e 0x2bfc1b283cd06b2 0x32c30685e30d32) (w 0xce406882bf045a 0x8b60b1815d02ca 0x34457c81890a25 0xf345d3436f8672)) (q (w 0x34422d89031726 0x2b52335c36f0672 0x206c1e683cf013e 0xf3457b468b95b2) (w 0xc145c986790cfa 0x1a2c22d866b1206 0x19ae19c80d115b2 0x1a3643e80131601))))))))) (q (q (q (q (q (q (q (q (w 0x240e35b86991309 0xdbc565866b10e9 0x8b40b1815d02ca 0x272619c80d10096) (w 0x224418281790a09 0x2cac34e86950d06 0x8b44e48acb8652 0x21bc19c80d10096)) (q (w 0xce4068804b02ca 0x27265f180ca8097 0x27c30e81ef02a2 0x21b4560819d0c72) (w 0x15f415e82c5057e 0x20943d088670f46 0x2bde47f818095df 0x186c31c81510402))) (q (q (w 0x1e8443385e103de 0x27c05680a9104a 0x2bbc4f98b9b03be 0x1b622f0c213173e) (w 0x594432461b9752 0x88a025c04b0bc2 0x176456085750552 0x178604d87690f1e)) (q (w 0x164c0fc87130d61 0x201456a822307fe 0x117440d83cd079e 0x2b45eb8baf102a) (w 0x52c2f082bd13e6 0x203c27c8bbf0282 0x2044401878d0afa 0x26c3b488130f1e)))) (q (q (q (w 0x1ac4066869e8bc3 0xffc30a83711776 0x201400182f3135e 0x1a7e5a781828c2b) (w 0x17bc44f85e30a5e 0x27ec30486070c1a 0xf3c04a809f0c2a 0x164440d83d3079a)) (q (w 0xb2c164809b08ba 0x178c1e9869e8c2b 0x181c3068b93113e 0x18e40f780cb1792) (w 0x203c5df814b028e 0x200c3c682c90596 0x6e4556469f9022 0x167c0af819b09a2))) (q (q (w 0x244429c85750b1e 0x117440a82ad0b86 0x2a4056868b089e 0x205c34f89f315b2) (w 0x2044401878d0bc2 0x26c3b488130f1e 0x594407415f901a 0x3dc025898702be)) (q (w 0x101a025c03700aa 0x57e1f780f78866 0x2f7a2f0c4c91091 0x21f4345c4c1098e) (w 0x1a7e1f784330992 0x2f7a556c2c50bc2 0x21f4577c3bf0982 0xfbc21984c90856))))) (q (q (q (q (w 0x27c257cc57d0bc2 0x10124f8c89f1186 0x5f2580c3ef0866 0x2cac58087951086) (w 0x1a4c36c84dd089e 0x27cc0538af913e2 0x2be624c8213155a 0xb14589c4c910d9)) (q (w 0x29c577842a9657 0xfbc2198b2b13e6 0x15f457c8869107e 0x1a7e34f884095df) (w 0x13740ef8833172d 0xc14487888b16aa 0x1a6434188c30dbe 0x173a57cc69d0d26))) (q (q (w 0x18442a18b2b8e76 0x1a1405387090196 0x1a161a483590856 0x77c2cc80dd0cd9) (w 0xc0c2e68b5509ba 0x230c36f85a7060a 0x1a4c34c8af90d06 0xf3c34289850d3a)) (q (w 0x57c1998b93079a 0x15f410983ef0866 0x58c34f88410932 0x594556813302ba) (w 0x204c34540dd95de 0x37440383ef0866 0x376025803700aa 0x1a54336c89116ed)))) (q (q (q (w 0xd644e38985171e 0x27c56985ed0d22 0xce406889fb012a 0x18243368bac8d0b) (w 0x19b619c80d10d0a 0x2c9422885f11309 0x1a44382837106b2 0x27c17945f18672)) (q (w 0x2a405685130be2 0x63415f89f31736 0xce4068866d0312 0x636264887a8313) (w 0x3445d68b790c71 0x2b41b745138672 0x144c15f89f30316 0x2efc0a58147031a))) (q (q (w 0x3441e683cf0312 0xa3c04d8b93173e 0x62624c82130672 0xc140c5c8e709b9) (w 0x2b4c56a85f108a2 0x2e4c1e783cd06de 0x20da2f8c09f0672 0x4cc2f8466d8992)) (q (w 0x8b40b1815d02ca 0x114458f85068be3 0x1b7418284dd02f2 0x18242f488910cfa) (w 0xf34336836f0be2 0x63419c822d1726 0x6240b1815d0932 0x2ddc56a41899626)))))) (q (q (q (q (q (w 0x27cc056828f01a2 0x1e844128ad4831b 0x116c1e6818d10ce 0x1b9c04f84dd07fa) (w 0x27cc4f880ad0db2 0x12641628ad90bfa 0x2ddc3978b54831b 0xb1419c8acb0cd6)) (q (w 0x58c0ae81650932 0x6240c6816510ca 0x63615689188313 0x184447089fb159d) (w 0x137437286db013e 0x2bf40c6881508ba 0xf341e784c1098e 0x200c3c684991726))) (q (q (w 0x8b604d87691022 0xa3e26084c715f9 0x3740c489870459 0xde02a80370096) (w 0x13e40b28bb30a29 0x37606188de8097 0x60c0c4c62f0195 0x22240ad80a7045b)) (q (w 0x372283c2070482 0x13722f8c207049a 0x74c46845fd889e 0x49453f8a7d146a) (w 0x19ae22e84dc8c5f 0x7c4336c2e3062d 0x138a342cbb1053a 0xf4c57f43d187a2)))) (q (q (q (w 0x2b6a345c69512b2 0x2f7234fc251104e 0x1d840cd488980aa 0x2c9c14f829d0ef6) (w 0x26c44482d905a6 0x7c40f5819a9113 0xa7c41c89a511cf 0x22243fe878b0ece)) (q (w 0x15f434f82510136 0x211434288488d3f 0x4843bf46858f2e 0x175443e488985c6) (w 0x4e410e49598a52 0x504112421d827a 0xc5c444831e938f 0x1a14444c09b11ce))) (q (q (w 0x94410e857d104e 0x2566292895893e3 0x2564128883913e1 0x2ec43bf49f18afa) (w 0x27c414f829d0ec2 0x94441386850136 0x136a342c57d12b2 0x22845dd86a308aa)) (q (w 0xda45e5833b066e 0xf4c34e86e50dfa 0x1d343b7819d03b6 0x48416f80a9015a) (w 0xc7c15e89f30c5e 0x21044738165062e 0x1e5442288431032 0x76a450c055107e))))) (q (q (q (q (w 0x27cc34e80a9015a 0x6741e9816515fe 0x1cf43bb87790ed6 0x26c317812105be) (w 0xaf402a833901a2 0x76e4738317063e 0x76c43889c7177d 0x76e10e80550672)) (q (w 0x4844e3c09b0ee9 0x76c43488e7063e 0x76e41c821d1142 0x179c31783d30e99) (w 0x1dbc2c88465114a 0x21144218819108e 0x9443cb883f0f2a 0x16bc30a85f49143))) (q (q (w 0x1dac22e859102ca 0x3445a087770ef2 0x15417a83390136 0x22844e3829f04de) (w 0x76c13782a1053e 0x209c34f868503b7 0x21222fac03704a2 0x1a2a30ac7f1083a)) (q (w 0x239c22e831f103e 0x20e459387fd0742 0xe8619c809b05ea 0x1d9c3bf877b1551) (w 0x26c1d0829f053a 0x107443643a1926a 0x209c30a83a10fee 0x9442be858d083e)))) (q (q (q (w 0x10765c082d68743 0x87444484c910f9 0x15d411046159072 0x2efc2a485d70282) (w 0x1dec3b0819b05ae 0xa4414e877f0eee 0xce404d8615053e 0x1c3c2a2461580aa)) (q (w 0x178430a8b128d0b 0xdc12888270742 0xc5a1d0c5f50afa 0x76c34f45f591ce) (w 0xdc12888270742 0x16442f388a6806f 0xe8622e87fe83b7 0x1856452858f0bad))) (q (q (w 0x9403783b700f1 0xd1457e842500b2 0x2c041cd8479051e 0x15f41f78433080e) (w 0x18cc3168ad08d17 0x128c1b4869d0d2a 0x15408d810f09aa 0x253c26c469f88ba)) (q (w 0x14bc0d08a769113 0xb2c5668b21028e 0x18ac39985cd0592 0xa344ab48a18b22) (w 0x20141b881630cde 0x14bc04f856907ce 0x17cc2f783cd07fe 0x27b43458746851b))))))) (q (q (q (q (q (q (w 0x46c084882704a2 0x2a1c0c1466f8232 0x18b447088a30bde 0x17be34e86950c66) (w 0x60c49481bf0c85 0x18cc31689250e4e 0xffc35d86b111da 0xf341e78353100a)) (q (w 0x43c2f78aff130a 0x59422e81190236 0x1545df81470296 0x6fc5a745ef8672) (w 0x18b449281831252 0x190e34e86930c66 0x20542f785f10fd5 0x205c3018bd7101e))) (q (q (w 0x200c3c6857d0426 0x46c409878f1022 0x238459c828c8bdf 0x164434f88a11112) (w 0x46408d810f08ba 0x1402146c0550672 0x2bfc58e86951122 0xce426b845108b6)) (q (w 0x180e0b286428be3 0x14f41ff86b31251 0xd241a983c9100a 0x180c57f8985079e) (w 0x2efc0a581470be2 0x1bc1ec880f09f2 0x6341478afd074e 0x84c146881512e2)))) (q (q (q (w 0x2044401878d13da 0xce408c811b0e8e 0x93457543c980aa 0xf242f745f18afa) (w 0x203440385f10fd6 0x1d321e4c66f0236 0x17be3cb88450c5e 0x87418f87af16e9)) (q (w 0x1d842648bb08be3 0x17c414f877f0ef6 0x7d418f45f18d8a 0x29b40fa87588c07) (w 0xa32321c21d063e 0x1dd402a833901a2 0x2d0458287790ed6 0x84c2f88643053e))) (q (q (w 0x17bc08c810f0212 0x46433783c904a2 0x8c201bc57d006e 0xc1a146c679113e) (w 0x11e41c243c9919a 0x277a2f7c015065a 0x17a44f245f1858a 0x13ee29384fa8cdf)) (q (w 0x172a345c1651735 0x24443b3469f9186 0x1692359c44f08be 0x184437e47af888e) (w 0x137446a85c89143 0x23362c885c8914f 0x37246ac2510b19 0x15242eb4935840e))))) (q (q (q (q (w 0x18165628604929f 0x277e5cf8a551661 0x27963728b9d13d1 0x138c1e683cf0955) (w 0x277c2c989e509ba 0x15408d828508ca 0x14dc24488be93bf 0xbbc5ed88de93cb)) (q (w 0x15408d8207049a 0x27a601b88090af6 0x87c2ba85770c09 0x1b403e49f1975e) (w 0xa5c08f8a5583da 0xf4c1128a778e9e 0xe545df8b930282 0x1e6c4298333073e))) (q (q (w 0x152417885d694fb 0x15dc10f8297150f 0x122c53e84090ae6 0x126426584c31722) (w 0x133c21c858b13e2 0x5942bd879b10a6 0x15d45e349f1909e 0x2efa302c605080e)) (q (w 0x5042058a7d8666 0xfc438c82230916 0x5945d786050aee 0xf4c53b82228c0b) (w 0xe545df8b930282 0x15dc2058333073e 0x130c5c88bdf0916 0x214c30284990996)))) (q (q (q (w 0x27ca1cfc84d0f36 0x2b40a38513057e 0xce41b78bbf0002 0x1dc44f8839f1076) (w 0x1fcc5cf816513be 0x20743cc885513d2 0x171402a811b10a2 0x13e427d88090af6)) (q (w 0x601b884d109e 0xdbe1268aaf1491 0xba4479854d0bad 0x166c5438be912ba) (w 0x15ec3cd88530002 0xa5c10f4001806e 0x27ac30889a6873f 0x263436082bd0e5a))) (q (q (w 0x164408d828508ca 0x32c0ad8be28a27 0xbac05381410482 0x18161cf86e912b6) (w 0x263402a86191741 0x118422e8591058a 0x186608d8bd508a6 0x214c28986050ee1)) (q (w 0x154404811b0f36 0x81c2bf800110ae 0x144e01b87f3049a 0x183412085e31745) (w 0x5045c180cb05d6 0x1ba44ad89d9014e 0x215412682070afe 0x1e6c42987f30a26)))))) (q (q (q (q (q (w 0xdc02a88090236 0x1864574817c8a27 0x2e7c16281650456 0x1e64109884f0a26) (w 0x15408d8851103a 0x20240008857109a 0x26742d74001806e 0x5f6053826f0196)) (q (w 0x8ae56485770445 0x76c27f89d10dc9 0x76e2f3881b09ba 0x144e5978b8d04d1) (w 0x9444f5817d062d 0x164416d850703ae 0x4242bf851310ae 0x214c3cd825114ce))) (q (q (w 0x1545e1877108ca 0x10220bec0370002 0x8942bb814114fa 0x20ec3b8829f043e) (w 0x141e227845d08ca 0x2ec42a484990c29 0xc5c137829d11a2 0x144c2aa8ab08a27)) (q (w 0x1e6c429857b05c6 0x18bc3a7451384a2 0x144c42b81db07a6 0x20743cc879b10a6) (w 0x154283816510a2 0x190a0edc251109e 0x43c08c8771053e 0x20e42fa45078212)))) (q (q (q (w 0x5f40ed87f28a27 0x41288507109a 0x195c0c0417d806e 0x7e40a08af683b7) (w 0x1540b2821f044a 0xaf45a187f3109e 0x5f442a82a10a26 0x94401b879b10a6)) (q (w 0x1a441ac40378002 0xd8c1d784e082fb 0x2cf41824359879a 0xcdc2968500875f) (w 0x144e1a484248a0f 0x13822f3c39d0689 0x151428745f5967e 0xb0c0b4822e8c0b))) (q (q (w 0x7bc0b582328c2b 0x186631e86390bda 0x190e1d683a90a1d 0x1c1c2a245f58bea) (w 0x1fc010807c8caf 0x1a460f083068043 0x53a38cc4bf0849 0x9fc2d649a7834a)) (q (w 0x277e1e0835a93a3 0x27a608c83d309c1 0x102a4f8c58313f9 0x160c0e54a7788fe) (w 0x28fc52941cb85ba 0x155e2ab85ba947f 0x254a529c9df0ba9 0x158420b4a7d869e))))) (q (q (q (q (w 0x137446984169553 0x13e4295850091a7 0xc5c2a888f2955b 0x15464fe85491572) (w 0x2292565c5390b85 0xd244a94acd8ac2 0xefc1ad4acf8856 0x2b4e2158ad18852)) (q (w 0xc621fbc57d07ee 0x55a56ac6c505ae 0x15844694adb8056 0x27640ab4ae9914a) (w 0x1740404aeb8442 0x2986530888095df 0x232e44088cb1351 0x2bde3e7834f05f1))) (q (q (w 0x2be603681c700ed 0x1a3a550c1d31541 0x10aa582c0b9017e 0x2ad44f54b1387de) (w 0x154255ac2070afe 0xf2c2ae441d883a 0x5d2592c52b163f 0x12344644b27807a)) (q (w 0x137259ac2a71663 0x156418b497992f2 0x2d060d28b1c967f 0x1db405580af05e5) (w 0x143a5a3c6a306e2 0x1a8a5a7c41b11b2 0x53e0a7861d8c3a 0x2c7a5bac8d90a29)))) (q (q (q (w 0x15ec4174b1f8a7a 0x1764550899296ef 0xc5a5bcc2e70bb6 0x5d45444b8383d6) (w 0x17642ed85751542 0x10c44854a898afe 0x225c49288309217 0x2e3616989169063)) (q (w 0x26fa5c9c1c702e9 0x11fc2e149bf971a 0x2e5e52185ca971b 0x392062c0c51625) (w 0x234a5cec0ef01ea 0x2e7e229849b07d6 0x2cde1418b37060d 0x14525d0c0b10831))) (q (q (w 0x22d25d1c65d0df2 0x176a5d3c4a1058a 0xf7c2794ba98a92 0x151c25c85da975b) (w 0x13d41de81049767 0x2f1e15385c29783 0x2f261948325156d 0x176a5e5c2a70b7d)) (q (w 0x132c2ed4bd5897a 0x12342e04bdb8a8e 0xca4191897697bb 0x2f8e2cd8a8697c3) (w 0x10aa5f2c251043d 0x10a25f5c429077e 0x23ba5f6c57d0866 0x10dc38d48ef886a)))))))) (q (q (q (q (q (q (q (w 0x10141cd840697df 0x2dee5bd84048737 0x176a5f9c4c517d9 0xa341814bf58a8e) (w 0x2fde29e850e851b 0x143a5fcc59111e9 0x267c4c24bfb9486 0x49c27a4bfd8df6)) (q (w 0x109401f842897ff 0x24945e488289803 0x2f2602a83650d26 0x15f41f784331801) (w 0x30161ed84f69807 0x32a603c12309e1 0x18cc49f4c0980a2 0x5942fc4c0b8dfa))) (q (q (w 0x15b42b98c008bf3 0x303e0868302981b 0x1132608c4bb09e9 0x16ea609c4af0b42) (w 0xe541cc84030ae6 0xe661628230872b 0x300260ac4bd17fd 0x249428a4c1787ea)) (q (w 0x2cae3198b2a9833 0x306e2b88589043d 0x2061ee805f0101 0x1fb419183251791) (w 0x16045f147ed8f76 0x307608a83029793 0x10a260fc35b0849 0x56c46d4c2187ea)))) (q (q (q (w 0x15dc12148db814e 0x309623f84029847 0x2df2594c5831651 0xbbc1244b7d8972) (w 0x29c55d4c278b06 0x14f44b18c269577 0x258e28a850f02b6 0x1aa2613c27f0605)) (q (w 0x211400780090026 0x9b6174826c9853 0x7b40cd8993052e 0x134c4ab4c2b83e6) (w 0xb142c88943127a 0xd3c0bd836489a7 0x10f41b8417b9556 0xb2c4824c2d8726))) (q (q (w 0x16444544c2f8592 0xab43b44c3188ba 0x14540e1816c9867 0x16444534c358a1e) (w 0x11742f94c3788ba 0x27c617389f09873 0x227c05888b90461 0x9840cd4c3b912e)) (q (w 0x6d62df85bb036a 0x1c662c083f50e31 0x24ca61ec2870b5d 0x1ba261fc2c50942) (w 0x31062bf87a9025e 0xdc621ca3b0f39 0x311612687990f02 0x1e54517c3e5145d))))) (q (q (q (q (w 0x106a623c131148a 0x31261a78aab11b2 0x4cc623879d0942 0x32c0538c40988f) (w 0x1540c086310c1e 0x93409881330f02 0x119414288a48c63 0x1e7408d86309883)) (q (w 0x1d7c08686309897 0x9345a1891d0f1a 0xd3c52b85148c63 0x1e643ca83e50f4a) (w 0x4dc0998a3b148a 0x29c625824d0afe 0x2a240778a9a8ebf 0x15fc3d08c470f62))) (q (q (w 0xf411e80a7049a 0x1ea446887a5038e 0x1d7c3c68c45025e 0x8f61268207043e) (w 0x8f452bc2db0481 0x1e34126857f040e 0xa5c4be423d8ebe 0x18c43d4812f11a2)) (q (w 0x9342bf8207154a 0x81c10f823d13d6 0xd3c28a412f849a 0x2d3211ec1370266) (w 0x1412318c1310266 0x14ac281475f8672 0x23c647884168f53 0x882544c53711e5)))) (q (q (q (w 0x2c41194a9b8aee 0x1be411e87a4988b 0xaf4573423d8cba 0x1ec41a48a96988f) (w 0x8cc49f8515014e 0x4d4099889f124a 0x18a45a64137826e 0x4cc21a87a5026e)) (q (w 0x1e0409787890262 0x2098c2510f1a 0x944098879d081a 0x196c2e540018f02) (w 0x4de21a892c8263 0x1e023c6c1d71649 0xd24411479d806e 0x310c206879c8f63))) (q (q (w 0x4cc62240018002 0x1e640978789026a 0x43cc823d0002 0x164425085c88003) (w 0x4d61e984e2825f 0x2b543628a9511a1 0x1e261068240847b 0x16fa3cec5fb042d)) (q (w 0xd3c4cd4823890e 0x15cc204499b8942 0x18c43798aaa952b 0x1e0409987a10f4a) (w 0x18c62a48ab88267 0x11ba3d2c3b909ed 0x15844b64ad58716 0x1382592cb610752)))))) (q (q (q (q (q (w 0x2843c24b4d8796 0x1cb42d740018002 0xccc20347858b22 0x10cc3d0805501a2) (w 0x1e04000879507de 0x29ba000c1330f32 0x2f3428a40d187be 0xfbc218871a8267)) (q (w 0x1e5615389188f03 0x23406a85a50af1 0x93455a408d84d6 0x1e661f78bec84d7) (w 0xe523d0c3ef17e5 0x15f44774395872e 0x24662bd85d891df 0x30b2062c5850189))) (q (q (w 0x11dc4584ab58a36 0x168e2cd85a29163 0xfda59cc4671671 0x92c53343f78016) (w 0x263608a898c94cf 0x2de25e6c37317a5 0x47c0704b798b06 0x2f4e2c08bd681c3)) (q (w 0x2f5e228845b06e1 0x2bea5f6c4f912ed 0x102257dc001012e 0x170c2b981b315b6) (w 0x1234156891116a2 0x30b606187ea97e7 0x95c0418b3b0ca9 0x8cc0bf8217037a)))) (q (q (q (w 0x18cc31685fb12ea 0x1956000816503f6 0x19540bf81a1042d 0x5940fd862d0bf6) (w 0x71447f817e8343 0x19564948165167a 0x7c59d80830bd9 0x224444f85050466)) (q (w 0x1fb40fd862b0c52 0x5940a484f9044e 0x640d040838002 0x14120d0c2270fda) (w 0x6860d086f106c2 0x145431e80830302 0x7ec32a84f902ca 0x4494851d0292))) (q (q (w 0x24a428e81a086c3 0x13e40b285150302 0x23fe4b783fe8343 0x25be0b380470301) (w 0x15ec5c08be3158d 0x1e3c24c84a1102e 0x48c0744c439026 0x11ec4884c459592)) (q (w 0x5045a849118b3a 0x1544068987177e 0x9343dc87eb101e 0xab45f988071506) (w 0x59455580369897 0x247440687b90fd6 0x20344c3881f0dea 0x15e24c3c2ad101e))))) (q (q (q (q (w 0x2c42fb4c4d89f6 0x203c01b8c43189f 0x261c12687b90fd6 0x121c246880b100e) (w 0x14124c3cc4b089e 0x1a643768c4b82f6 0x26a435886b7124a 0x23ba628c4f907ca)) (q (w 0x26c40348ef814e 0x202a629c9870ed2 0x20241f7803717de 0x13bc1e5836698ab) (w 0x17dc37d8499133e 0xd3c0b280b11556 0x9344844c5780aa 0x11fc62b87eb1213))) (q (q (w 0x15fc3744c57886e 0x29c05887eb049a 0x202c4f68c431126 0x261c409878f18ae) (w 0x314c62a834f101a 0x261e3dc8055101e 0x310e1f680ab0831 0x1e342814c53869e)) (q (w 0x1a64376818506ce 0xbbc2ec478d8bc6 0x22ce459888c98ab 0x96612b8259045d) (w 0x143a4e2c9c50a21 0x316627c8c57869e 0x15e258bc869162d 0x170a62dc59b0b06)))) (q (q (q (w 0x5b2155c5390556 0x2ac20b416d805e 0x317e1a7841898bb 0x318655581530465) (w 0x238423389bd07fd 0x67c0a84c639146 0x67e0538c4882a3 0x134e0fd827f09a5)) (q (w 0x3c00480130e2d 0x1e942784c658eb2 0xf6c24284f28f4b 0x10fc22084d898cf) (w 0x30962188c24887f 0x16ba634c2e314a1 0x45c3484c6b8506 0x165c25285c88d23))) (q (q (w 0x1294253890498db 0xe2c26e4c6f8002 0x452f438b89c2 0x20ae000882a94bf) (w 0xa39fc0010e7d 0x42f240038002 0x201600088048bcb 0x26ba179c00105e5)) (q (w 0x42f649af8002 0x18f6000863c8bdb 0x18e231fc0010c7d 0x42f546398002) (w 0x18d600086348bd7 0x1db20c7c001031d 0x405b476d8002 0x2d5e0008b56816f))))))) (q (q (q (q (q (q (w 0x18da482c0011209 0x45c746378002 0x2c860008b20971f 0x2d9a052c0010149) (w 0x45a94b678002 0xb3e00082ce96a7 0x18620f7c00103dd 0x45a346198002)) (q (w 0x60008c2e968f 0x1b42617c3cd1209 0x1b4656a86638cc6 0x1c2256ac5ed0c79) (w 0xec41a88543135e 0x1f02638c88112da 0x14d2639c84d0292 0x13e45f685030722))) (q (q (w 0x15ec4aa43918292 0x31d62bd88748a6b 0x4c004800f0e21 0xbcc1b84c7790be) (w 0xc1c15f8b8e98f3 0x4ac18d4c7b8606 0x8cc2b3851098fb 0x4c44ba4c7f924a)) (q (w 0x4c60b485410596 0x16ea318c63113f9 0x2643b74c818aea 0x1402642c0a11907) (w 0x1b3c2364a5d94ba 0x63c16846478c8e 0x127c24d86a2831f 0x7ec058823085a3)))) (q (q (q (w 0x321e16d87fc8d9f 0x322629185290b79 0x21f2645c1490309 0x5944ba4c8d85c6) (w 0x324652f85ca991f 0x323c0fc8be50fc9 0x60c314889f045e 0xaf464387cb02ca)) (q (w 0x7d463287cb009e 0xde41bf838303ae 0x15e2632c30b10e2 0xfbc60f4c878422) (w 0x315a649c57d1806 0x15ec2eb4c958ace 0x14a42928c65192f 0x326e0ba82409933))) (q (q (w 0x19540d382770c79 0x249410b85030106 0x18ac314864d1122 0x7ec43c814902fe) (w 0x1ff464487e502ca 0x75c127831104a2 0x1f2c43484f90a32 0xb240d383608107)) (q (w 0x19340fd8c8f042e 0x140c3148925113e 0x13e40a4862b1122 0x209c05088448623) (w 0x90459382428cab 0xe0c32a8b90993b 0x1956041837906fe 0x2e4451d803718ed))))) (q (q (q (q (w 0xde61bc837f0706 0x1f2c1bc86550fc9 0x81c64d43798106 0x314232ac57f04d6) (w 0x1540254c9b8672 0x1ff41bc834f193f 0x1f2c0cc8c650caa 0x1dea1bcc86903ae)) (q (w 0x322432ac2a70132 0x328e02a81849943 0x1dea652c6510bc6 0x9bc14483190242) (w 0x328443c8ca5042e 0x15fc64e81f90292 0x1f94632819903ae 0x319643487cb06f2))) (q (q (w 0x5940bfc31102fd 0x1f940a48c650ffa 0x1f2c43481d706f2 0x20e0418c9910fa) (w 0x14a41f785850af1 0x20c43843798a4e 0x3196058841a8107 0x1dea5c4c63f1711)) (q (w 0x1a925eec87917ba 0x2cc20b4c9987da 0x12845d3841a9943 0x329e25b8bfe994b) (w 0x1022612c3ef1849 0x9fc5ee4a8b9516 0x148c294826f04fa 0x32a6161890497bb)))) (q (q (q (w 0x15fc103808b0489 0x9c413d863e8117 0x230c44788809957 0x23a41804cad912e) (w 0x5940a4817e91d3 0x7f40ff882a82ff 0x46c02a8b9a995f 0x32ce2508a7c9963)) (q (w 0x18e265ac2831209 0xce45f64cb78a82 0x29861a78a609973 0x59453084c910a5) (w 0x225c43884990ffa 0xc1433c82ef124a 0x20c40981d70236 0x15ec2eb85d5057a))) (q (q (w 0xc1265dc5250a52 0x32ec3e54cbd8236 0x32fe1778a509977 0x32e25eac2bd17a9) (w 0xf943f284150d7a 0xd3c52288450116 0x15ec15d46bd90a6 0x14a465d885f0577)) (q (w 0x14fc5a34cbb8a4a 0x31641f5833b066e 0x224449284150a0a 0x1e3431586290d86) (w 0x1f9402a8149030a 0x20b428c8525049a 0x1f2c65d887d03ae 0x21c41a7886909f2)))))) (q (q (q (q (q (w 0x21c40eb8c9e8a33 0x146424c8bfe8f1b 0x1f2c2c5878d0ffa 0xd3c434855b03ee) (w 0x21c40cc8083032a 0x49c51e8c508f1b 0x291424c88450672 0x1af6206857f0d7a)) (q (w 0x1e3435e8c9f0ff9 0x156c0fb87cb03ae 0x20c0ca834f10d2 0x1cea0cac8710332) (w 0x21144478bdd0f3a 0x7de25089ff12da 0x32e42adcbdd1089 0x1afc34188910602))) (q (q (w 0x1f940a481f70d8e 0x91415e81f9040e 0x17e43fe81d7047e 0x21c465d887d069e) (w 0x28320fbc0831026 0x106c36386110236 0xd3c25081f7014e 0x204c4388cbb10fa)) (q (w 0x1ff42bf88690106 0xd3c0ca885f0bf2 0x21c465d887d0f96 0x1ff428c80831026) (w 0x65442f84a10bf2 0x21f44388813069e 0x65604187cb1976 0x19fc65c855b060d)))) (q (q (q (w 0x61431585e31122 0x1f9408d80550292 0x20c40981d7049a 0x2843f241f790e2) (w 0x209c4228519806e 0x214c43487cb03ee 0xb1465841f7832a 0x75c0fb87fd02ca)) (q (w 0x20c40987cb10e2 0x85a0fbccbb10fa 0x21145ee837903f2 0x18ac32688911972) (w 0x5fc0a487fd030a 0x32ec43e887103ae 0x204c0ca885310d2 0xde604187cb00aa))) (q (q (w 0x8d42adc0a71245 0x60c1a48629113e 0x1ff40b282c50096 0xde43f2858d049a) (w 0x7dc42f843500aa 0x21a40ca88530afa 0x20c40981d70f96 0x65665d887d10e2)) (q (w 0x14a4137827f151d 0x10406241f78a46 0x29821bcc17502e6 0xd6a35ec897124a) (w 0x85418340418082 0x32e44ea897e8f1b 0x56c43881d710d2 0x217a3cec7cb032a))))) (q (q (q (q (w 0x204c0eb8a3b1962 0x93404187cb02b6 0x15e41fc826b057a 0x15fc2938529040e) (w 0x2c3ce87e502e6 0xe0c0ca819902ea 0x10cc1bc408387f6 0x1bf43168a3286f3)) (q (w 0x21a41bc88531556 0x21c40eb8083108a 0x6540cc87cb02b6 0x65647d86ce8107) (w 0x66629285290575 0x2e9c45c87250b9d 0xaee25080b1058a 0xde661a85ed0c49))) (q (q (w 0x329445c850d12ad 0xb1415d84a1174e 0x19543f242bb8162 0x325a1c1cc890542) (w 0x1494294887d191a 0x230c512831c8a4f 0x15465986930212 0xd3c3e583cb16be)) (q (w 0x20c29185250aba 0x149e29386558942 0x1a543f288911971 0x1f2c1e58aff006e) (w 0x214c21988450aba 0x148c292858d0a4e 0x21c41c188790106 0x1c7c14f87e48a4f)))) (q (q (w 0x11a434a826f0ef6 0x13b46288985063e 0x148c292855d0f96 0x291442283390106) (w 0xe0c43c8871069e 0x217c2c68a3b10a6 0x195443c44ed8a4e 0x15f442988710706)) (w 0xe0e276857b10fa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,7674638256168252850309),(27,99512312578089),(32,13826056359),(37,31133566412661804285370376),(64,7563957791726800871560),(65,1925297),(66,155035032059931),(68,1270064574820999191),(69,71032288063687300056785062),(70,5152356035464600899818151333830811),(71,118209647976595),(82,25389877416327517323706372),(91,25994340335139282386731012),(98,7969961830873688367239),(104,1013428677843878033),(110,1148536114828992690),(112,4746631082646245205065238886621319),(123,118211795894468),(127,932341890627543180),(151,14093884498193632993367),(152,4686022490505305563183),(153,886432171481282684979665190950),(154,1585320401322639377),(155,140202833797304),(167,17614096554156082120610028742137651204),(168,10773348927599706152964),(169,2941239),(170,12081004709),(171,11544076420),(172,12080947332),(175,14430150852),(182,10846928735012546469897),(183,10847144912193109417990),(185,12215238823),(186,11678310534),(187,12215181446),(189,886464203846024866999950450725),(190,15053002578593220976646),(191,38387195256937462955900969),(196,163279624388616),(197,1445708813008863264),(198,139101979713693),(199,38085074311363111413989420),(202,26296534932603932728795168),(204,17114685665),(207,5571380636553549897766),(208,886454532439467932373360123940),(213,9408970012502665863330),(214,76473192157747075364536482),(218,76473782516625421978943650),(229,631425893227580087885358186656),(237,1400642026651025416),(244,8633945523490613641361),(247,1787965339640979460),(251,129196978839605),(258,14757656497436332810258),(261,106113677426704),(264,837769598330101906),(270,103366442524835),(277,116011094679693),(278,1771072099553707737096),(283,255041945254946268964603609110),(286,77077654945955001257967776),(287,855785096552431766),(291,2892073),(300,1396149423549374502),(303,130870721258093759498174490),(306,9298023808193998979227),(307,628940642424331266672850813070),(308,1148524020133961878),(309,104465887043719),(310,9408965480865357799581),(326,19647332235249081641074710),(327,1004420928095387712),(331,8633927506343123763357),(333,9335106447525364908189),(341,139102986346669),(345,11806208974137992675345),(346,1135012671898681500),(348,1135011022027219100),(349,38387896242242555199627319),(359,38085074315869460290191404),(360,119687567288493311217205314),(363,9408893426020367302818),(367,1053948428495978658),(371,9408893424920318804130),(377,1842008532686258180),(380,38388006895679902000398401),(392,89767428043307229095829545),(400,80273342496835),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(416,11953940565911115702276),(418,13691822212),(419,14228693124),(428,12987985061900917964832),(429,13826056326),(430,14362927238),(432,886396201694690895436865437737),(439,9408979016952738914466),(440,15053020595190753755202),(442,923326993851793540),(444,59485042142221567771490256506192969732),(445,932334193106534532),(448,986377388634980484),(449,1058452027653005409),(450,119860593524899),(453,1585320401457225760),(456,901327947572958998693593579561),(458,1139529467276435661),(460,11437553318590417354774),(461,118761551708365),(463,70728949664524332602507421),(464,9297978721614351212598),(471,886461785994385625646570528800),(484,1715907196182986784),(488,12986944727638081798161),(507,118761685434515),(508,981902380739747986),(526,631425893670486598186979205282),(531,999917878962077846),(534,8707854093673433104436),(543,1585320401255948368),(545,129661795582611912733114394),(597,311992929939422362203222278210),(617,38388006895667805359087654),(630,1108014713902923877),(637,227),(638,106115690905654),(643,1603350193599430733),(649,9076798002144061571143),(652,1058399244518072361),(665,1639370194458083372),(666,140204713033950),(673,1648378493358686254),(674,1648386740299874350),(680,631425893670486598187381883042),(683,139104999932113),(685,1013428677844189207),(693,1927607717301207090),(721,9408969986663807099036),(722,1144052860663316666),(728,15385147562958698979373),(745,1616826354777866278),(749,140203706269886),(750,138546787295301),(752,1004420928631717972),(753,3481897),(754,1769950938648330244),(755,15906414724),(756,3449113),(757,1751958533056086060),(758,1823994134176776196),(759,4482939947130961613721524744781852),(760,15237582613718174720022),(761,15385147558010427047996),(762,108211847827261846859669536),(763,3800452665381587591190),(764,314467903397401868480129982505),(765,3547445),(766,1585388571379613728),(767,3481873),(768,3547409),(769,869298094524858513),(770,906280312266797301755026128942),(773,2629913),(775,3514649),(776,3547417),(778,11437445232199360462895),(779,3318043),(780,421967749342159459622661963987299036446724),(781,1589840494832894014),(782,10810269458237556883522),(783,3350821),(785,3252519),(787,3350823),(790,3547433),(791,8633945522391370449041),(792,631425893670486598187381924002),(793,3547447),(794,1769972931565568044),(795,262462330902642123870004674578),(796,1783483730447679532),(797,124826092160020613624643610),(798,1819512527466643500),(799,1842030525603495980),(801,1612345298024800335),(803,2150173130585465956269840052797468),(804,14499618272979467206722),(806,3416373),(807,3121461),(811,1765480330611507246),(813,3137847),(816,1711498158918287452),(817,12876304794493026664514),(818,14942340130748496445506),(819,117268165960611931365933084),(820,1004420926618452022),(821,12987070831177568526368),(822,1148524020469530800),(823,1265547233580154912),(825,37783433354935644885319712),(827,80273342496875),(833,3547457),(834,1837537924649435182),(835,3318085),(837,255035295425001063863829135368),(838,1144034165945630846),(839,80273342496808),(840,1441187618913361937),(843,3449161),(844,3481929),(845,235850613440520),(847,1860056473280561214),(848,126035018123768025208995866),(849,14610298737421724516418),(850,1878068121400131634),(851,80273342496868),(852,954843394345042004),(853,12433582936723997425730),(857,626473224457558381117762609206),(858,1396198901773951014),(860,3514709),(862,1860043277261791270),(864,1711437685778513980),(866,869295895300382880),(868,864771401797632064),(869,1134987379439861884),(870,1143994578694602878),(871,1396163717401862197),(872,20605184100368234344513846969725632540),(874,12950091770787864870978),(875,963850593599782998),(880,3514721),(881,819735405523927094),(884,74357571811289139212730518),(885,3449189),(886,3481957),(889,2941225),(891,3449191),(892,3481959),(901,80273342496870),(904,1008886589873487968),(905,1860053722890649650),(906,810728206269186100),(907,657604719426961424),(908,1148538315999994054),(909,1139534415280120018),(910,13134568224770857803817),(911,15385039458423552778281),(913,3579082725450534387744),(914,1724912745834758166),(919,3137893),(920,1139548160584810669),(927,59152694578462176571797440854736879652),(933,98961885552692),(943,1603336999258464292),(950,119998505593084561080893444),(960,139103322169557),(962,1945624866401779772),(964,9076653871010986516646),(966,11806208970290171781152),(968,139646433140805),(969,810733703222796349),(970,139101979811997),(972,122060220833942),(976,1148536116775346326),(978,1013430876934627488),(980,1603411766250586148),(982,1013431976714764495),(983,1144052860663341242),(984,9076766473643772076103),(990,1391671665264181284),(1003,579414275993158909172884177041),(1014,1491011),(1015,120960574963781),(1026,262468981064678267941168398340),(1037,3579082725450399875080),(1039,1032498819066746063026261762116),(1041,1139548159779242141),(1043,14430150840),(1045,2150190453584585897409895756611588),(1047,1148557009710989502),(1048,15237506057473788264470),(1050,9076766462650938220725),(1052,103366643876021),(1088,1540287703718486098),(1089,12618036870511105556559),(1090,2892057),(1091,828761848849604741),(1092,3579091739247529984008),(1093,1720444885033271358),(1094,1540282755446382614),(1095,1720444882952806462),(1096,3416421),(1097,3468379737510031573000),(1098,9408812373322977894598),(1099,3383639),(1100,2810185),(1101,1481735960290443286),(1102,3800452665382459850760),(1103,3383607),(1104,2941209),(1105,3416445),(1106,37783433305411993916112928),(1107,38387896273767753061204000),(1108,37783433354953239219109920),(1109,37783433323428041827393568),(1110,38386973855493775927328800),(1111,140203706269907),(1112,139102919524565),(1113,1265563178176782358),(1114,12655038443398636167190),(1115,1013432525396541492),(1116,1540282755446104086),(1117,138003475005653),(1118,1139540462862532821),(1119,140204713017564),(1120,9408852906269715611798),(1121,3383679),(1122,1134995625105686592),(1123,1612349146651205702),(1124,140204712886460),(1125,31133566520768538924982354),(1126,1720444885033402462),(1127,9408695258289840373902),(1128,8633945525140149616802),(1129,29319919527919614859411478),(1130,135254427312309),(1131,1724931989905735712),(1132,2941271),(1133,1148519072330473495),(1134,107606942186586264648056868),(1135,1148519072331612310),(1136,3416405),(1137,2892117),(1138,29319919527919614859722784),(1139,1053948428160475298),(1140,1391648023146627120),(1141,58035228545031334244384791),(1142,3449173),(1143,123709488250903),(1144,115465033918161135642271766),(1145,140204713017532),(1146,14093884496543291547703),(1147,3137857),(1148,1715931938080702534),(1150,135802304004277),(1151,3394583760616229994504),(1152,16576921686),(1153,187471430713385),(1154,262470492037476332793191841836),(1155,14497276088),(1156,14497013941),(1157,123709823836373),(1158,3449175),(1159,1720444883154198590),(1160,139102919237789),(1161,9261373529272213880982),(1162,1139529467276443805),(1163,1053947328648847525),(1164,140204511576254),(1165,2924885),(1166,1139511873076895901),(1167,38388006895683750760775712),(1168,9335065933273479422112),(1170,3383655),(1171,2941285),(1172,13208364209366676987945),(1173,9335065933273479381197),(1174,17114529976),(1175,1139548159779184797),(1176,8191340745016902598798),(1177,115465033918152339079282710),(1178,1148536114828992693),(1179,1860016886029533206),(1180,3121509),(1181,37783433282875301464260644),(1182,314474552304843223513463930918),(1183,11437553318590417354790),(1184,1855518784765788192),(1185,38385793119740276106379296),(1186,38388006873149807692054560),(1187,2629929),(1188,274854729019115366590001463342),(1189,3137879),(1190,1724930340168548422),(1191,1148555360443285679),(1192,3579082725450534092808),(1193,3579091732649788833800),(1194,1148557009711120606),(1195,38387896201690914952200230),(1196,135255702618238),(1197,12282405028),(1198,9335106447525834768546),(1199,3449129),(1200,117112082825309),(1201,59488125434957518210386168877912178758),(1202,37783433305410893599178784),(1203,1387141674270367780),(1204,1603349094557589540),(1205,1148555360442638431),(1206,12618144956902162448454),(1207,1333122117302255623),(1208,139102919516317),(1209,11806488200064608370720),(1210,1396149973036736550),(1211,13134536697924198768681),(1212,38387896215219308503482400),(1213,3514711),(1214,76169411045734638519992476),(1216,70729281719431206230294685),(1217,29319919527907518889558048),(1218,180324605132841),(1219,139101107298368),(1220,869299193499615293),(1221,1540282755446382662),(1222,4612235510912603635741),(1223,19647332235247982129479712),(1224,1544788004811014176),(1225,1148555905367113890),(1226,122408425186410819356295234),(1227,37783433354935644281241632),(1228,26297162157928486757777430),(1229,38387195238940656766722086),(1230,3121433),(1231,3514697),(1232,2695465),(1233,8191210138978240086161),(1234,8633945522391034904733),(1235,10773389459995748507652),(1236,1531279404817883218),(1237,98966516178996),(1238,3121493),(1239,1787965337157812228),(1240,869298094524981415),(1241,9076667380160534036630),(1242,8191210155471317213334),(1243,1261030437799772177),(1244,98961751318580),(1245,100061262946358),(1246,14020088513049064480837),(1247,579414276103857388564816240817),(1248,810727104274112564),(1249,12080291880),(1250,108210298332287599078989862),(1251,10469802069),(1252,1512804170623380275208),(1253,9224371956933029675165),(1254,1148538865957093533),(1255,2924873),(1256,14020088513050138124341),(1257,7674638254518985392264),(1259,11074084998),(1260,101167217918125),(1261,180871810433032),(1262,12080873557),(1263,16040648838),(1264,8117414157133615865989),(1265,103366375415972),(1266,140204712829133),(1267,1179657),(1268,193520556818449),(1269,104465887043734),(1270,105563586043937),(1271,1720444882952634419),(1272,77078356124919273377595554),(1273,2287643984012358369288),(1274,2793753),(1275,12544222866021097775172),(1276,1585320401457348637),(1277,1261038134985228295),(1278,1148557009711120574),(1280,1396220891536605206),(1281,963872030854742070),(1282,118761551708253),(1283,990895282651799692),(1284,990895283725639825),(1285,1540278906014556182),(1286,153934379614230),(1287,38388006873149807557795872),(1288,10920927384338228887560),(1289,19647332235249081842450464),(1290,990895282853224595),(1291,1711436584052031539),(1292,29319919505397767626555414),(1293,7674624745369370738828),(1294,1333121018595975206),(1295,1144031959606616104),(1296,945853788819996819),(1297,1445708812874547232),(1299,9076811516241478590614),(1300,120960776314949),(1301,118761685950660),(1302,1441220604597764125),(1303,3800484190580992409622),(1304,1603340847750209572),(1305,162730942472230),(1306,579414276066945884368210755729),(1307,100066027806774),(1308,631420149317281386353048944785),(1309,15101255864),(1311,76473192036147686804832416),(1312,7674638264415596716168),(1313,3137895),(1314,135255031455928),(1315,1607853794636169276),(1316,12617965749),(1317,9076811514592278274246),(1318,2810153),(1319,8633945525139679756445),(1320,1148555360443572414),(1321,9408965512753543962758),(1322,936844940499099788),(1323,9076667380160534036646),(1324,1013431976446255264),(1325,9076694401758298259591),(1326,3984951637364395507720),(1327,314470321470415540720478142508),(1329,188570942341128),(1330,579414275845580449135289696413),(1331,8633945521841614635168),(1332,1535786853340037188),(1333,107603732844981190744907844),(1334,8633945524590595031200),(1335,1013428677844271264),(1336,309521885785527021147976441885),(1337,1013428677844263072),(1338,8302007725051778171037),(1339,1139534415280120004),(1340,9076626847213795205143),(1341,74356059178275094828277920),(1342,31133418946813199999303688),(1343,8633945524590595031185),(1344,8781474434586324025489),(1345,1139531664621764789),(1346,841875698208953745784439455812),(1347,140204511772847),(1348,140204712763580),(1349,107602515472476604881190948),(1350,990895284665188509),(1352,117661972086867),(1353,9334921797192333410464),(1354,138003474981060),(1355,9408852906269715513494),(1356,1477224662806372369),(1357,116010826244260),(1358,8191210148874247389329),(1359,9298023808193663434908),(1360,9076874545743393079471),(1361,9408978989464948195503),(1362,9076626847213997645974),(1363,1612349146651205670),(1364,1540298698834763798),(1365,1612345298226176038),(1366,1603411766384828484),(1367,631425893227562073486848860322),(1368,77078097870502242115002530),(1369,70730462351584870983368866),(1370,15053034108739421585474),(1371,13208332681418425950249),(1372,9335106449725394895010),(1373,869295895434543127),(1374,1720444885033402430),(1375,9297978754048064987190),(1376,9408947485158747242658),(1377,1134992874849968189),(1378,1148555360443547711),(1379,77078097852481245260644514),(1380,1351821),(1381,139102986404013),(1382,37782510954696409440813088),(1383,40878142403238242885307048907329765384),(1384,74356907868128918732193926),(1385,9076770979996205498502),(1386,262463237744553761983627837444),(1387,38388006895683750760792096),(1388,4685909893919564873760),(1389,13221855397),(1390,1396149973036482579),(1391,170428463505427),(1392,1531277205727518788),(1393,12987079838376621506589),(1394,12987079838376621940768),(1395,140204712845502),(1396,309514329740872988338164072470),(1397,101167217918084),(1398,139102986404027),(1399,62870636653085369849487496),(1400,864779643436367888),(1401,13691822245),(1402,13208332683067693391913),(1403,628911322689302312992947839016),(1404,6457112614906776092808),(1405,222655534047238),(1406,981897982156210240),(1407,1477236208819634217),(1408,14765711573),(1409,1148524020469465248),(1410,100615448461352),(1411,12987070831176964505632),(1412,208924121587772),(1413,8117526774614171320477),(1414,208915598762076),(1415,1711436584052072507),(1416,1720444884831576111),(1417,9076770979996407218326),(1418,1053962173398220997),(1419,119860593524836),(1420,1148524020469465245),(1421,9076770979996205891767),(1422,37480722203628425615786028),(1423,129754184147025),(1424,32038895664264827462058000),(1425,38387896201692564689485856),(1426,7748752081750438496603893685411872),(1427,11678310551),(1428,140204712902839),(1429,1400689310483333182),(1430,195720251220004),(1431,9408839382824302059682),(1432,1148557007496118429),(1433,15385134053259932745778),(1434,1148557007496159389),(1435,114859759342597481028755488),(1436,1878069770868924493),(1437,1612345298024325127),(1438,1612345298225864751),(1439,1067459227311112376),(1440,37480722203628425615786021),(1441,139101174423733),(1442,1603336999258062853),(1443,6936846556150277352341345514569732),(1444,1135029716073300092),(1445,1603340847884836932),(1446,1585381974309847072),(1447,33249260510085932839911446),(1448,1139531664621740196),(1449,37480722140567033904218156),(1450,210015244607582),(1451,519972560299795235629690440237428496515116),(1452,13134536697925876686916),(1453,1612345298225651719),(1454,139104999932013),(1455,180325276237865),(1456,115465402853049207104331808),(1457,11806488233050628382752),(1458,1477234009393643528),(1459,25389877416327517659250692),(1460,940944446718709452741915803692),(1461,115465402853036562720612384),(1462,990898033511342220),(1463,1603372184301772868),(1464,869294795519344656),(1465,1783486482179801134),(1466,1544791303614152742),(1467,140204712902846),(1468,631420150387174527681011482786),(1469,76170591758970140204089500),(1470,1148557009711014095),(1471,140204712624301),(1472,140204712566957),(1473,869299194305118383),(1474,77078097798422107753037981),(1475,269902968788186869195566759980),(1476,33551602663459632861003820),(1477,194065949966344),(1478,1139540463198052540),(1479,14905446628855839596585),(1480,981902380337037398),(1481,11879637126),(1482,15975452393708987047968),(1483,1616862093402554430),(1484,9408947485157740609698),(1485,19647332181198188725927944),(1486,1004423673720004748),(1487,4612122917624860639254),(1488,1540278906820018231),(1489,1400676115538296870),(1490,1531274456948449348),(1491,103670074941846170930438166),(1492,140202632265903),(1493,38387453479834795660148768),(1494,1013431976714305681),(1495,631423777607526369422141046941),(1496,77078097852481246535712930),(1497,140202833731774),(1498,154486752968712),(1499,3578974612667976785928),(1500,1477236207812411397),(1501,119688342092277903713206338),(1502,1607807609510068232),(1503,31133566403654604560826376),(1504,68010268680582949835636886),(1505,106115154485405),(1506,10920936392636995239944),(1507,1139540462862344349),(1508,140204712845487),(1509,1139548159443738781),(1510,76170591772475986719899784),(1511,999917878961037335),(1512,118761551708292),(1513,77078356106898279945904290),(1514,140203706294335),(1515,123314344747336099095494722),(1516,10921296749876417445896),(1517,17114456254),(1519,8634058129976388632782),(1520,1603336997177827369),(1521,140204713099439),(1522,106115490029746),(1523,139104999669933),(1524,76473782516606729610182818),(1525,9076770979996205965462),(1526,13134545706772720951337),(1527,139103322153170),(1528,309521885785499986357414895657),(1529,139102516584605),(1530,140202632405182),(1531,1612420065151172678),(1532,14093884498192558989367),(1533,1724939137335443526),(1534,197367035363369),(1536,9076798002144061571207),(1537,122060220833927),(1538,1013430876934611104),(1539,1013431976714764445),(1540,153933775552529),(1541,13245334237813953413158),(1542,1130525566757953671),(1543,1441187619047702557),(1544,1013428677374501024),(1545,9408852908469007302810),(1546,1148541614534819985),(1547,9076798003793396162695),(1548,1860043277530087462),(1549,135804250194101),(1550,11806353092076257116189),(1551,74357129233564152391909510),(1552,9076798003793396162710),(1553,9076748448252428738710),(1554,1139534415213011140),(1555,11806479192865823432736),(1556,981901280825409620),(1557,77077654891907956163715217),(1558,968379483134885942),(1559,2150175605558518084890695901233196),(1560,38388006945224996063715360),(1561,9334917296341484306460),(1562,886453927976544622506294968326),(1563,38388006954232195318456352),(1564,15385147560759206117436),(1565,1860038328989499447),(1566,14020088513049064284205),(1567,945889557857517472536567668758),(1568,37783433305411992103944221),(1569,188022327394323),(1570,1013430875055235229),(1571,140204712845375),(1572,3800484194429417340950),(1573,7261984150550986895125064903589929),(1574,137455463973042),(1575,463922444504588329),(1576,31133566511758590756814889),(1577,188023401275411),(1578,1148555360443547831),(1579,1612349146651181143),(1580,1612349146651205719),(1581,9408979012556504359090),(1582,1540282755446358035),(1583,1540287703248683030),(1584,31133566489222998084861974),(1585,15385147574503101579341),(1586,1540282755446259767),(1587,1013431975707672733),(1588,1148555360443572417),(1589,14020088513049064382509),(1590,1720444884026613847),(1591,2576128491667288936085707345477676),(1592,465527381693864558343302455479283669417988),(1593,117653515968549),(1594,16576921702),(1595,1008926177124515936),(1596,262470492037476332790507159556),(1597,1000352269719158943043713048608),(1598,7121298999746992775313),(1599,124833028351988749761298454),(1600,139104060407987),(1601,116558702215221),(1602,14228357173),(1603,619044376919470616649068347538),(1605,10920927384338698674184),(1607,11437445230550093045801),(1608,63473212966837899439544735333379162156),(1609,999917878962200782),(1610,1612349146651090995),(1611,140204511707326),(1612,15385134050510213890067),(1613,3800484193329906098217),(1614,9076653869361651925166),(1616,12617996332616565317651),(1617,162730942472228),(1618,38386973832966430800666646),(1619,1013428677844271249),(1620,17614096554156082120668585983862038572),(1621,15089914069593136472110),(1622,15237582618667923464254),(1623,2150190453584401461496005454520324),(1625,38387195238940658444271624),(1626,20771337592410081520240230993746149422),(1627,119688342114800850189107244),(1628,13134545706773861802025),(1630,1441205211435089968),(1631,1148555360443572407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756142,get4 s2756142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1454029869b0df5 0xf2c1ef81650eb2 0x14942ae834f0f96 0x217c27c80830a46) (w 0x21c43fe88530706 0xe0e276857f0afa 0x1bdc440856518ad 0x12840978735121a)) (q (w 0xe0e1c18868825f 0xd8a276c3e507fd 0x2202293c501139e 0x18cc4bd822f0ad2) (w 0x59455586fd0df6 0xaf424c82ef0ffa 0x14a42bd85d70baa 0x214c43487cb0a4a))) (q (q (w 0x1a5c5af465590e2 0x138234dc7cb0dba 0x21f4250869b0236 0xf2c1c188130caa) (w 0x20c29185250aba 0x19564388853069e 0x32e40ad808b0fc9 0x1a5431688910306)) (q (w 0x211419c83630d3a 0x12c3fe857f148a 0xf7c3ac805303c6 0x214c1a7865510be) (w 0x21c43e583831026 0x14942ae83cb10d2 0x1462045c0830a46 0x209c42287cb081a)))) (q (q (q (w 0x28ec42f43838116 0xc1a045c08b0706 0x22e4392418b8316 0x2c45fc8383916a) (w 0x26b44d44519858a 0x76a34dc5ab0cab 0x76e0a4805502ca 0x1f943fe8725991e)) (q (w 0xaf40458251049e 0x1dee43488710f96 0x1a0c3f281f70605 0x13841a786e5006e) (w 0x256424c811b12a6 0x15741e58871057a 0x1dec40980830a46 0x22c2c3887d0bae))) (q (q (w 0x1f2c02a85250a52 0x14a40cc885e8a53 0x52410b419990fa 0x5941888a108a53) (w 0x94412787e50ffa 0x1264567477b8116 0x2844228c9307de 0xdc3f282530186)) (q (w 0xdfc08d8cb310a6 0x15741e585870b16 0x20c291808b0a4a 0x21a402a877b1026) (w 0xdfe0cc87cb10e2 0x612345c2c50d15 0x20b6183879d928e 0x9343f281f70292))))) (q (q (q (q (w 0x78c08b868b0ffa 0xdfc42f83df0eb2 0x21a402a877b1026 0x14942ae87cb10e2) (w 0x66404580830a46 0xee01d835a8107 0xc72045c0930c31 0x1284632419985b6)) (q (w 0x14144d3850083ef 0x14060498c7886ff 0x8ba291c1fd042d 0x14fc2e445258402) (w 0x7c5b347598946 0xf2c1a48b5e8ef7 0x53e297814e8f97 0x1f9619c84571749))) (q (q (w 0xd3c1f584a50829 0x1bfe2f586fe8ffb 0x204e0a381df0309 0x2882355c6ab07a9) (w 0x21161f9820f0172 0x214e0a5833f0a09 0xf3c1b4838f09c5 0xcdc5ac84e290bf)) (q (w 0x1541b44869879e 0x18e40b189ae86d3 0x21e61f689ae90e3 0x21f605580af05e5) (w 0x27e245ac11b184d 0x116c27148b988ca 0xb1c160863c91f7 0x25661f28c629247)))) (q (q (q (w 0xf422afc55f0a21 0x2d44d743d188c2 0xc040bc897492ff 0x7040e28510934f) (w 0x26b625e8b288a23 0x106205ac0b505e5 0x275643e82f306ae 0x27e619e8b5907fd)) (q (w 0x129c20a83b11199 0x288629785ac93ff 0x5ba512c2a11865 0x5be0c081850376) (w 0x28f623a848515f9 0x60a530c2c50b95 0x1fa20a8c18102a2 0x2042547c7d111be))) (q (q (w 0x2b3e28d852113a2 0x1f9c3ee89ad0fd1 0xa8c56049ad8fa2 0x204c4914b59970a) (w 0x28861418a20970b 0x66a5d2c2010c79 0x91416982d90276 0x2dba5eec0830486)) (q (w 0x2dbe2e18b510a56 0xdc2310c62102dd 0x173c2e683b10b2e 0x2ffe0d181848b9f) (w 0x30ce2cc82570b99 0x20c16e878f05cd 0x119c22b86a298cb 0x216424387749913)))))) (q (q (q (q (q (w 0x148e13b8522991b 0x976117825d0e25 0x1c4e2c182dd105d 0x323e09e813b0481) (w 0x1fa43e887130fa5 0x2b760598adc8e27 0x66a16bc08305ad 0x20c16f419b8106)) (q (w 0x1ba604186e885bf 0xa6a4d2c0831349 0x20c14b429b8106 0x234604188d0852f) (w 0x2992527c083149d 0x20c5364a658106 0x299e0418a6694db 0xb9a48bc083122d))) (q (q (w 0x20c53f42e78106 0x2ace0418ab294ff 0x257255cc0831571 0x20c563495d8106) (w 0x2abe0418aae958f 0x2251ac0831469 0x20c3eb40098106 0x28e60418a388faf)) (q (w 0x7a20d6c0830359 0x20c00741e98106 0x4e0418012801f 0x2ac25e9c08317a5) (w 0x20c5f44ab18106 0x38604180e097d3 0x2ec25efc08317bd 0x20c5d74bb18106)))) (q (q (q (w 0x2c560418b14975f 0x10721cfc083073d 0x20c2a8441d8106 0x18be041862e8aa3) (w 0xdba473c08311cd 0x20c11e436f8106 0x28fe0418a3e847b 0x26020e5c0830395)) (q (w 0x20c5bc49818106 0x26fe04189be96f3 0x27c20dac0830369 0x20c61549f18106) (w 0x20e04186309857 0x14ca12ec20104b9 0x2438a4631834e 0x327e161863c8e2b))) (q (q (w 0x1b8a333c5eb0ccd 0x1b2a658c0090026 0x3c3854cb38026 0x1cf265dc0090026) (w 0x2bc657881250242 0xb5a660c8e11351 0x4a43b94cc3853a 0xa7c3bf4cc58242)) (q (w 0x1c560078714998f 0x31945604cc98026 0x4c3474c658b06 0x2a1c5634ccb8012) (w 0x333e1788ba8999b 0x13e42814cd192ba 0x3356178819a99a7 0x85a61acb3b1869))))) (q (q (q (q (w 0x3c6594cd78ac6 0x9ec31e4cb38012 0xa143b14cd984e2 0x337605087dc99b7) (w 0x294266bccd70b5d 0x45c39e4a019402 0x33860fc86a499bf 0x338e09e81390441)) (q (w 0x26b2672c4f90a09 0x334446449ad8b4e 0x339e09189dc99a3 0x66a674c06d00ed) (w 0xb940cd4ceb81a6 0x15d44974ced85d6 0x23ae13488ea99df 0x33c626184cb15f9))) (q (q (w 0x24009800f0029 0x29c10388ea99e7 0x1a862c986a091d7 0x33d613d814d042d) (w 0x32c2665c00f1995 0xb4c0cd4cb1801e 0x21f41d4837085a7 0x27c2708ae50716)) (q (w 0x33de19284a1018e 0x1fd2677ccef043d 0x2d0c4304cf98252 0xb641694cfb8fea) (w 0x2e405f871085a7 0x25404f82f299fb 0xdc404f887c99ff 0x13e44fc4d0188ae)))) (q (q (q (w 0x33ba4fcc89111c2 0x69410b4cef855a 0x340e1eb84f2834b 0x26d667689b50335) (w 0x1da2682cb110601 0x48c4c04d078246 0xd3c53184149a13 0x3436473831a9a17)) (q (w 0x343e09c895b0f0d 0x344662f88d91555 0x1dfa689c09b0ee5 0x33dc20a4d158136) (w 0xf944bd86e1111a 0x345e04d876899ef 0x31ba031c06301c5 0x264c1364d198402))) (q (q (w 0x47409a426d8336 0x264e5ba8ba0826b 0x13da5bac1691209 0x12ec6814d1b87be) (w 0x12845d3888c9a3b 0x7260e481049a3f 0x342a32ac6550b5d 0x26bc1684d218932)) (q (w 0x29ac48d8a849a47 0x236646c8c589237 0x1dda535ccff06e1 0x2a1604d891b055a) (w 0x33be04d8cef0ee9 0x317a648c0011921 0x34963f0874b14c6 0x349e23a84850025))))))) (q (q (q (q (q (q (w 0x2462534ca6907fd 0x34ae24c8d2985c6 0x34b63b282a70fa5 0x2e82337c66f0195) (w 0x48c27a4a6394c6 0x2ed65da80ca9a5f 0x2ddc4aa81d30369 0x15ec698c59b03a7)) (q (w 0x34d62438c069a67 0x2dfa5cccb99158d 0x14e416f4b7f8536 0x11d469387149a6f) (w 0x1be464a82308e2b 0x317c36386c30c66 0x349e24c8ccc992b 0x255415e853d1929))) (q (q (w 0x332264ac57b16ee 0x262a69cc4730906 0x129c1a58bf91296 0x262e1638d049297) (w 0x34162538355169d 0x22025cbcb97154d 0x296c19648d991b2 0x232e1f288ca94b7)) (q (w 0xb3a209c4130a29 0x14ca0e0c2330382 0x12f460342cf8dfe 0xd5c1aa8c788dff) (w 0x6e00d8364980f 0x2b5269dc06f00fd 0xe6269ec2bf0586 0x14e40cd439983f6)))) (q (q (q (w 0x327e15f8c9e9a7f 0xd9a4c4c2bd1311 0x132c6584d4187a6 0xa6c2df4d438986) (w 0x351e08f80769a8b 0x208a6a4c9250341 0x91c0c24d4b854e 0x2a661e98a98848f)) (q (w 0x1bc4373862d1a91 0x352627c81490a06 0x972558c5551561 0x132c4aa425d913e) (w 0x20ba6a6c57b0a8e 0x20be2cd85d7078a 0x312a48dc3391235 0x1b0c44886990df2))) (q (q (w 0x26e44b684f90d7e 0xf943da87dd0fbe 0x26e46284c4b869e 0x13a45414c518fbe) (w 0x1f4a274c2a11526 0x4644db4d4f930e 0x354621c858c936f 0x9446a84d53849e)) (q (w 0x1f4462787b49aab 0x10341fd8d550fc2 0x354c2508c4f899e 0x10341fd84cf0142) (w 0xc7414a81e89aaf 0x1f5e16d81250fae 0x16326accd550fb9 0x2c468844e989d2))))) (q (q (q (q (w 0x356e3f087d102ca 0x356c12882a11235 0x874274491b87ca 0x246c3ef82510542) (w 0x28420683fb1ab2 0x13a612884e89237 0x246c3da87830f86 0x29ec0d6491b8142)) (q (w 0x121c0968a650aea 0x343c3b282a71046 0x354c127809b1686 0xfec6ab80a11236) (w 0xa8447e41ad881a 0xa845f2482384a2 0x208c6ad87de91fb 0x2840d6857f07ca))) (q (q (w 0x246c41187b49237 0x32720d6c1ad0142 0x1fa248dc2411362 0x23f62ba859b11fa) (w 0x9443f48d2b189d 0x6b405088fd044e 0x133c20683fb1aa2 0xa9c15089dc91fb)) (q (w 0x111409084929363 0x2a24464824f0396 0x1fa43c387d10e26 0x133c20683fb1aaa) (w 0x2840d688fd1362 0x28441187e88397 0x72e0d681cb0af6 0x1ecc43184e90fd1)))) (q (q (q (w 0x166c63487dc8927 0xa8410e841c89d3 0x124c274841d84a2 0x124e05081cb035a) (w 0x13a6128824f0fa1 0x15ec4318d4b1a29 0x72c0d684930ada 0x72e2528370835b)) (q (w 0x6b60d680a11a9d 0xc5a249c53905ad 0x23ca389c5bd1a6e 0xb7c68644938926) (w 0x26c60588cf891fb 0x2f02532c2db191d 0x78c3ce4a7b8976 0x2a26174819a8f3b))) (q (q (w 0x1c92520c1ed1481 0x2e142e74bc1858a 0x3242f6862d1186 0x1b6404a80af10fa) (w 0x22b419f833d0dca 0x113c53484dd11a6 0xf942de85bf0a56 0xcfe0d6811b0942)) (q (w 0xc2e7825b0409 0x21f44fc86a51186 0x1b6404a809f015e 0x137446988ad0db6) (w 0xe25084f907ca 0xa6c157854913e1 0xc0c47b89ee840b 0x27c212dc2c51286)))))) (q (q (q (q (q (w 0x4343b945cf8a9a 0x167423d85c09287 0x173e29c85ce8b83 0x4f42bc844b07f1) (w 0x15342e789550022 0x297a1fcc59b0afe 0x112e2e685c90582 0x1fa422783f90859)) (q (w 0x2843f08c4b18a2 0x169c20683fb09f6 0xba466a43f9899e 0x17e61a785f893df) (w 0x2843ef83e51ab5 0x33fc55a43f987f2 0x342c52e80af094e 0x1d2c6928c5109f2))) (q (q (w 0x89c02a89ad0fc2 0x1f7c4dc87d507ca 0xfe405087df1ab6 0x33b408243f987ca) (w 0xfe61fc89c2935b 0x9bc29587bd042d 0x27c609184f68f7b 0x2cb2534c4bb09dd)) (q (w 0x3362397cb550e5e 0x130c6654b858bda 0x313e02380ca9897 0x85a628c4c31975) (w 0xc9c4024c698286 0x2f4e2648bd2900b 0x26fa5a9c1a316a5 0x10cc649430b8616)))) (q (q (q (w 0x9b614b826c937f 0x23aa649cce30dd1 0xc9460348eb8b8a 0x2d661718b58980f) (w 0x10120d0c1490341 0x291423f84370ade 0xc2e125830a99ab 0x93455182ef1939)) (q (w 0x3332551c2070afe 0x14f429a4ccd9a86 0x56c35e4ce38932 0x170c2cf8d3e9a17) (w 0x349614d8d0d8b7e 0x34ae49285e30341 0x34fe2b685750491 0x26d66768a9d1369))) (q (q (w 0x347a49bc9370c0d 0x1a346588a9d8162 0xc2c7833e9963 0x1fdc3fc8bd709f2) (w 0x21f440087fb0f6e 0x46c04f87ed0162 0xff45b74003835a 0x33dc46986ef089e)) (q (w 0x20043fd87f70942 0xcfe0d6811b07ca 0x26c3b38a9d0efd 0x301c252841687fb) (w 0x196432f89f912f6 0x8de0b28237046a 0x2c44c985671331 0x13c08b866e9327))))) (q (q (q (q (w 0x2a760b28d108cdf 0x347c3e7886d10ea 0x32c41d38003067e 0xab41f2818d1222) (w 0x24240d6821307fa 0xe20683fb0872 0xf9442c8a9d10b5 0xc3e187f50162)) (q (w 0x10341fc84391212 0x326c3fc400387f6 0x10e448487f70d66 0xcfe2cd83fb081a) (w 0x151c2a48385158d 0xe121fec57b12aa 0x2f8c1fe826d0996 0x6344888b810af6))) (q (q (w 0x2dbe24c83fc8d67 0x1dda5ebc09b0ec1 0x26c0588775153a 0xfe41f2833f0d66) (w 0xa6441c433f8006 0x26c35987628533 0xcfe19f800307f2 0xfe419f86b31a25)) (q (w 0xce454240038006 0x3444677433f90ca 0x33b4120815b067e 0x343c37489d9014e) (w 0xf942bf824d040e 0xcfe1fc82130006 0x121c1568c4516a1 0x1acc19f8a368d67)))) (q (q (q (w 0x1d8a19fc00307f2 0x8dc3bb4a858136 0x25405887790eea 0x2a141f2809f0136) (w 0x1acc19f8d15058a 0x6b61fc81ad0006 0x25ec4948ce3082d 0x280432e865f0df2)) (q (w 0x2c43ba877702ca 0x15ec2cd83e50136 0x2f5c542836f146e 0xfe40d6859b125e) (w 0x72413340038006 0x15045958614835b 0x26c3bb41c9858a 0x99e0938d1a846f))) (q (q (w 0xcfe4ae8aed0335 0x332a1fcc27116a5 0x1632500c4770912 0x354c3f84a9d849e) (w 0x2cae1278cd495db 0x22fa5a9c48d178d 0x1aa2398c59b0e62 0x1c0068761091a)) (q (w 0x4ec12248bf8022 0x1bc082413b827a 0x11cc2418c2897af 0x11dc2448cf2988b) (w 0x9cc140863c9963 0x754675810299c7 0x3512675c3bb0772 0xcbc2044cef891a)))))))) (q (q (q (q (q (q (q (w 0x3c0048b150026 0xc9c20a4b15870a 0xec45b94cf3864a 0x1db620d88f10eda) (w 0x2dce02483511125 0x31b448782c718e1 0x12841e68b4707d6 0x18862f28620921f)) (q (w 0x313a636c6010dc9 0x2bc5b94c4f815e 0x105c0e2888e98e3 0x272a3b6c76d11e2) (w 0x223e246859d07e2 0x178c340878d0309 0x1e36065860d0c1e 0x1b8442f890f09c1))) (q (q (w 0x272e2508b55133e 0x3446192832712d9 0x24ca0b7c14902dd 0xb141cc8ba70cb6) (w 0x230c3b643998942 0x45c604465b912e 0x196c30380ca8edb 0xc0c1608b8e9267)) (q (w 0x12246644d15860e 0x9403c4d1f88ee 0x352e1a28d458052 0x328220bc3eb082d) (w 0x5744ba4ca187da 0x1a403c49758596 0x3546137871e80f3 0x28c60a48a310a51)))) (q (q (q (w 0x1c7a3f7c7ef0e3d 0x14e447e471f9452 0x14e62df85c30b3e 0x14a2474c8e90a51) (w 0x24941b048fd83f6 0x68637c81a086c3 0xac2467c06d119d 0x113439885bf01ae)) (q (w 0x176457e856f08ee 0x33c46678cef17b6 0x35e3c7859b13ca 0x14e2158c0990ecd) (w 0x902514c48d0242 0x105257ec56f0aee 0x15945454cef8aca 0x2c44db4a8b87c6))) (q (q (w 0x354e1f5837099e3 0x20e15282d70105 0xe146aac3f10af1 0x124a09fc13d027e) (w 0x15e2041c57b0106 0x2643b1426384c6 0x66c19782628927 0xe140098009001e)) (q (w 0x2ddc5ed84c309f6 0x98e2bd8be30b36 0x4fc1be84cb07f9 0x1cc42df8263036a) (w 0x15ec5f189e50b36 0x192c4928c5684c7 0x2c5c29e84f90a52 0xcc413e857903f2))))) (q (q (q (q (w 0x32c465d8ccb065e 0xe140098009001e 0x166c5ed89fd01ae 0x11dc24689e50af6) (w 0x151c29a40d784c6 0xba4177821087fb 0xe14197857901ae 0x2400783310af6)) (q (w 0x11dc6a680130b36 0x6d206bc9e504c6 0x16f2174c59b05e2 0x15a44b64731967e) (w 0x1b9c2fd88970a52 0x56c0cf4b3f8de2 0x6820cfc2410486 0x1dfc3ba865d0622))) (q (q (w 0x7ec0b280990466 0x2643bb41a18162 0x68624981a11aaf 0x1e0c3d18d490f4d) (w 0xa9c5e385390a56 0x6860d0848d0242 0x14a25e3c57f0561 0xd9c137869d0bf6)) (q (w 0x7e42ba83d30e62 0xd3c02a819f0e7a 0x128412782db0fae 0x2643bf87670ec2) (w 0x1dd2398c493178e 0x68439887618132 0x2f1e2bf87f88e63 0x2992398c7311aad)))) (q (q (q (w 0x16fc3c5856d049e 0x123409082a70a72 0x16fa0d0c1a10e62 0x34fc0fc8c810f7a) (w 0x1bcc50845398492 0xbac29c47319556 0x29c3bf848d1a4a 0x13e40a488930132)) (q (w 0x56c1a7811b0f66 0x1da23dec0550e62 0x2c46304c818132 0x2f2a6acc80103f6) (w 0x266c4364bcb891a 0xafc045499b8fee 0x18cc2fd86cf19ea 0x106c44986c7009a))) (q (q (w 0xd3c058811b03f6 0x276e4ed83668117 0x266411985651745 0x12642b48c949333) (w 0xd3c0b285f71332 0x10762bd841c8bef 0xe9c0fc8d551995 0x1c3415e85450462)) (q (w 0x70c57d863313fa 0x2d3c62486c70a7a 0x2c42cd8b730836 0x13ec1a782270fda) (w 0x349a386c7c509f2 0x17dc3b1870d0f06 0x2e044f2857b0b36 0x10740588bf313da)))))) (q (q (q (q (q (w 0x2ddc4178c508bef 0x31325b9c57b0e1b 0x8c45b781f907e2 0x227c5b982bd1876) (w 0x1f1c02a80cb0c0e 0x2e044f2857b0b36 0x10740588bf313da 0x33322fbc5f7083b)) (q (w 0x15ec2cd8aa30f16 0x17de4f285f71702 0x264e4c985691331 0x208e12888230b19) (w 0x239c5f285750e25 0xa84128821d0532 0xccc38e421d930e 0xa662b9852b0812))) (q (q (w 0x15cc2b387a90b75 0x224423f87ef0a52 0xa642df47138292 0x11fc389826f171a) (w 0xf6c58a42999122 0xc4c27b87a51162 0x29c69f471388fe 0xa6632682988e3b)) (q (w 0x333a4c3c1651555 0x52c5a249998996 0x2a8e55c8d0c93db 0x2aaa514c2a71451) (w 0x225c492841b14f2 0xfac4404ab9869e 0x2dbe1718bda968b 0x22c445e85371629)))) (q (q (q (w 0x2dce1008ad4962b 0x5944c9c0b11325 0x5941a7899296ef 0x2e8e1f58c78971b) (w 0xa9c64ac0990ee5 0x64412782d3062e 0x33363cf8aa303d6 0x2d7c62c81d7163d)) (q (w 0x18ac34a86f5030a 0x15413785b70fde 0x16de2b9834f0292 0x16e610f85b90af1) (w 0x1c6a54ec57f1539 0x1c4c38dc5bf0ae6 0x1ec3a0471388fe 0x9401483c700a2))) (q (q (w 0xccc2f384ef14ba 0x29dc1eb852b0ab2 0xd3c23f8b15117a 0x1d5c415405189f2) (w 0x7f40ff81e30e92 0x85c40981850302 0x1bc403d85fb00aa 0x94014826f078e)) (q (w 0x16fc2778cd3002e 0xf5c29585590bce 0x2c5445e8a770ae6 0x52421b847f17de) (w 0x10dc02882990c56 0x48c68d875480a3 0x18ac3bb818503c6 0x1540a482990132))))) (q (q (q (q (w 0x10dc23f80510f8e 0xccc69084ee80a3 0x2c5453b83e307ae 0xa6621b847f17de) (w 0x2c541e3c3d714d1 0x15414c4a6988fe 0x2c561c2832e8533 0xcfa58fc3d71821)) (q (w 0x12bc0e9433f8556 0x31142dd85371852 0x1e5c2cd857b16fa 0x2f6c4cc8a8883a7) (w 0x2a262658c509333 0x2fbe26e83cf05a1 0x138a608c10f0eed 0xc12622c3cf08c6))) (q (q (w 0xb0e1618c5183b2 0x16ea67ac52b19a5 0x43c3b24d0d952a 0x1d9a514c7871452) (w 0x132c594c77f1652 0x32c62468cb10efe 0x66a628c2c718a1 0x28946964d1b83da)) (q (w 0x28c42b98b5c944b 0x31623f7c8910fde 0x8ac0744a318a7a 0x198c237422b9616) (w 0x33cc65080b488df 0x225c59284e0816b 0x24344b646639186 0x2c2e5b083a90e6a)))) (q (q (q (w 0x2c9614081df060d 0x106a5aec1610a89 0x22041a78565186a 0x14543878b5c96c3) (w 0xfb420782f30a1e 0x2d76084831c881f 0x1a8a650c3cf06e1 0x15841f586230eb2)) (q (w 0x249444b888116c2 0x25fa5b0c8c316aa 0xbc4d740b38166 0x147462c886e92ff) (w 0x19240e186569a43 0x70e6908c591556 0x195e04e809305e5 0x2612690c4771991))) (q (q (w 0x48c3bb4d27869e 0x355609487b89a5b 0x27326adcafb19c5 0x160c09f49cd87e2) (w 0x1e2c3d9859b13ca 0x2ee60268bb8827f 0xde262ec3ed18b9 0x315a1bcc34f18a6)) (q (w 0x12644404a439486 0x35762588cba98af 0x6843dc8b350925 0x355a6afc7c30f72) (w 0x2cd65c6880f166a 0x358642d81a1101d 0x2cd66af8b35171a 0x1f846afcb8d0f69))))))) (q (q (q (q (q (q (w 0x154259acb351ac7 0x15fc0d080838106 0x1e0c3dc87b7049e 0x93c6a14d658f86) (w 0x2464417813f0aa2 0x15ec2cd85c509fa 0x4fe59a80d713ca 0xccc4488cf51a19)) (q (w 0x29c20d889d0d7e 0x123469282eb0a72 0x12843988c8102b6 0x13e40a4857f00aa) (w 0x20343c787eb102e 0x2cd46b2834f0342 0x123464a41a1827e 0x68440587f5199a))) (q (q (w 0x4fe09f8d61166a 0x1fa41e984a112a5 0x1f5c2a887431452 0x154274857f05b6) (w 0x1ed43e9874b0fa2 0x2cd409f87dd0f0e 0x4fc17a80d6827f 0x1f3c0e4808a81af)) (q (w 0x1f1c3e487c5143e 0x7ec11387ed081a 0x17e46ac899a8117 0xe620d0c22702ca) (w 0x68443a81c98162 0x2e343e1408b8116 0x4fc06b808b10b6 0x24941bc408b9ac6)))) (q (q (q (w 0x13436c81a1912e 0xd3c4a984e10092 0x7942f586408733 0xc1c0a682c1058e) (w 0x14ac13785030606 0x2d122a8c5bb0b7e 0x9f439a846f121a 0x67c15e83030b9a)) (q (w 0x15d42c784050b16 0x137422785510ae6 0x2d8433c86d90dce 0xe641e683cf07a6) (w 0x1f3c27c811b0afe 0x1f143dd87b7143e 0x10342d387c70f92 0x18b440945518006))) (q (q (w 0x2cfc4b683910d8e 0x1c043518cd907d6 0x26bc2f683cd079e 0x2740b3816112a6) (w 0x200439884a10126 0xd3c3f687f70ff6 0x334a2f5c0550236 0x1b9c1818cbd07f2)) (q (w 0x5840a48cad0cf2 0xd3c4a983cf0e62 0x2e8a1fcc0550236 0x113c24688ad0ed6) (w 0x1cbc1fc82bd0a72 0xf341e780a70f7a 0x46c1a789531126 0x24c04c814909f2))))) (q (q (q (q (w 0x59c0ad85a7013a 0x276a2fcc0550e62 0x1a8c29c83cf014e 0x32c469289af05d6) (w 0x2ca43d9883710f6 0x1264250849f0936 0x2740ad81670bf2 0x52404c87310126)) (q (w 0x15408d834f09f2 0x5c469f85be8bf3 0x295407e805701be 0x1b40f68a410042) (w 0x123408f8d2505d6 0x1d4c04c87750c83 0x224c1e583d3014e 0x1e8c43684a112a6))) (q (q (w 0x1542f5857f0bf2 0x17ae2d3834f0236 0x5bc315864d0fdd 0x6e42f6862519b2) (w 0x24cc2468d25015e 0x264049809d0eee 0x21d4250811b00aa 0x20a443787a710ca)) (q (w 0x317a0b7c5510bd6 0x181c44888971516 0x153c2dd45518c12 0x27840ea80210b6e) (w 0x45c3a8806d03da 0x33f42a880cb0212 0x34941758539014e 0x15fc0a484f90f3e)))) (q (q (q (w 0x1dcc246873102b6 0x1f0c3fa80550132 0x35c0b7885b10b2 0xe4206bc08b027e) (w 0x32c0ef86091122 0x3534690416f8f1a 0x2392131c9e504c6 0x21f41b883eb08aa)) (q (w 0x19043b28391812e 0xf3c1e980a70e86 0x254c44983cb079a 0x1f8c13187e90942) (w 0x15408d87d50f0e 0x1f743a587d10f6a 0x22e09f808b01ae 0x335402887130f71))) (q (q (w 0x22c14c87c5086e 0x1c4c028880e81af 0x35c432843719aa 0xa643da40518116) (w 0x14604580510fc2 0x67c55c82bd1281 0x230c4f6890e8117 0x17dc3e740d7912e)) (q (w 0x98e0588ca4827f 0x9bc36c85fd1505 0x81c2bf8ab90116 0x128413187b7049a) (w 0x1f0c3e2811b027e 0x2aaa045c21d069e 0x29c0ad80cb1142 0xcfc6768aa50482)))))) (q (q (q (q (q (w 0x16e209fc2070556 0x81c2bf813f0802 0x1ecc09fc24d1212 0x2ddc02a85f71002) (w 0xe443b34263869e 0x224c5bb87ed0ff6 0x12844a983cf079a 0xa6602a811b069e)) (q (w 0xaae126857f1925 0x128444980a70532 0xd3c27d811b04c6 0x98e02a805117e6) (w 0x1dcc3fa810d027d 0x2fcc27d82630f3e 0x22c1a78b7700aa 0x1ba209fc051043a))) (q (q (w 0x21b42508893014e 0x46c126857f06de 0x4fc42c87a30fee 0x874045805516ee) (w 0x30fa045c34f00a2 0x21d43038ba71186 0x3044058841d0196 0x29c499413f97e6)) (q (w 0x21d425080970dd2 0x2f1c3fc824d06de 0x1e9c414821d027e 0x2fcc3bb885b1822) (w 0x22c02887c700aa 0xaec5d38aa880a3 0x2412045c4a10162 0x10dc534413f8582)))) (q (q (q (w 0x1382028c051043b 0x78c1e98053048e 0x7f44c74247823a 0x7f60ef8b8f1246) (w 0x98e3e782c50f6d 0xa662cc82c90b99 0x2400780130bdd 0x10141cd84bf0856)) (q (w 0x1e643d083ef0866 0xdbe05080991086 0x2cb4376872913a1 0x1006290851b0292) (w 0x209c20ec0a11085 0x2abc2e788f28a43 0x148449a87e28a9f 0x148643d88510ff6))) (q (q (w 0x13ec62d823906dd 0x8e612687e30b0a 0x219c11c840110ed 0x2044050884307de) (w 0x93412787c90fc6 0x1fec428887b0a42 0xfbc21884248473 0x1006611842886df)) (q (w 0x1ba2290c0c3144d 0x30c2c287ab049a 0x10cc58d455190a2 0x26ca2ccc58507de) (w 0x166420e45b7849e 0x10743f145998fc6 0x107624c80c30f32 0x147c28e8bfb16a9))))) (q (q (q (q (w 0x16641a4841d10de 0x231c4938b2c883b 0x10722ccc51d0292 0x1fec42882390aa2) (w 0x15462bf85b68473 0x43c23282891149 0x16de0ae88708513 0x16e632183ab19dd)) (q (w 0x173e1658169172d 0x29b4559829111cd 0x11cc2ab42918d8a 0x11ce23984ef0b3a) (w 0x1f6a2abc2a51595 0x28fa2cec7d90006 0x2cac3cb45eb849e 0x17bc09485ea8bdf))) (q (q (w 0x28440dd81848bd7 0x170a2f7c14900aa 0x93c51d43138626 0x17e619c8b4a8bef) (w 0xc0508b430fb5 0x30a22f5c5f70bd6 0xd6a2fbcb910006 0x3322312c3b7001e)) (q (w 0x12b4239464187b6 0x16ec2b689128d8b 0x1545c545bb8a6e 0x1ca623c89cc8e03) (w 0x32a1aec42106b9 0xd5c4c940198032 0xa0c416472f82d6 0x13823c6c11b03be)))) (q (q (q (w 0x181c36c80cb00e2 0x32a038c0b11876 0x2b7c11a801912fe 0xf4437286330c22) (w 0x18fc038849f06e2 0xa0c13a81dd0c72 0x2c45cf8303060a 0xf440178c7880e3)) (q (w 0x8d424f80190196 0x30ec2f486e115be 0x19e433e8681113e 0x1c60588b9f00e2) (w 0x77659b8b0f0c71 0x32d21e8c28718d1 0x1e3e45185f3161e 0x1092017c02f15a9))) (q (q (w 0x3422b8c5710aee 0x277c21247a3824e 0x1fc23d5c4350f4f 0x21223dec7f30006) (w 0x2f6c44b88c31396 0x14a4614864b0ca6 0x14e40fc848f08f6 0x33640b780a70492)) (q (w 0x27417985ed0e0a 0x59c0b0876f0126 0x154398809902b6 0x169c42188190292) (w 0x20fc27c811b0afe 0x201c3df816f9082 0x89c41e840d15da 0x83447345398afe))))))))) (q (q (q (q (q (q (q (q (w 0x1f5e64e831d0ca7 0x204c29489ed195d 0x13e4314864b0dce 0x20c44b5841a8fdf) (w 0x274207482d912e 0x20c420d8c5f0766 0x59c3f78897124a 0x9fc3df80550e62)) (q (w 0x13e42e288431032 0x20fc0e98847069e 0x93c6848c8283a7 0x74e3cb81d3100e) (w 0x141c62f84410385 0xeac4488897124a 0x32c4ed86090c0e 0x103e1a784f91126))) (q (q (w 0xbbc25e8ccf1939 0x74c3ec8207049a 0x15439841d38afe 0x27ac0ad87d90f7e) (w 0x29c1778a511a7e 0x210441f857f03a6 0x249451885d683a7 0x9fc05387ef1a7e)) (q (w 0x46c29c8847081e 0x56c1778a9d100e 0x1f643df80550e62 0x20f421c88411212) (w 0x210c40c85c503a6 0x74e206883f0afe 0x13e43f78b3f01ad 0x224c0558953079e)))) (q (q (q (w 0x46c250834f00aa 0x9fc0b7884681af 0x29c4f587d901ae 0x210c40c80551126) (w 0x21241a784a1107e 0x1f64398811b03a6 0x224c053883f13d6 0xd3c02a84a10236)) (q (w 0x212454e88070f7e 0x1034267843903a6 0x29445a83f881af 0x1a4c6938391003e) (w 0x35c15e8cad0cf2 0xf341e780ab015e 0x201c08d89531126 0x20643df8055153a))) (q (q (w 0x133c21c84a11086 0x21241a7883f081a 0xaca00fc84103a6 0x4a453340d7822e) (w 0x1e5c3b780990fb2 0x93c684801f107a 0x5be00f883d0f2e 0xbcc29f87fd06e1)) (q (w 0x27b46298c59066e 0x224444b892517da 0xfe627c862b0c52 0x14a4220cc531709) (w 0x1b9c65785fb112e 0x2974669833b0de2 0x59c0a4834f09f2 0x14e602a873102c2))))) (q (q (q (q (w 0x25ec3f789ed0881 0x1bd437d89251122 0x14ac2ae853d18b2 0x78c3a683df0a72) (w 0xfe4409818503ae 0x524398816702c2 0x13e402a88431032 0x2e444386a887f3)) (q (w 0x9041228ced017e 0x2f6205cc2070f2e 0x93405c815b00aa 0x2aac37e862d0afe) (w 0x9342bf80b902b6 0x32c0538c928173 0x31642e383028883 0x183c4928ab90d02))) (q (q (w 0x9bc08684410c0e 0x93405c8a490ede 0x201c1fc87d9040e 0x15fc02a884102de) (w 0x20f40e98849107e 0x2ee200fc7bf003e 0x2e661a86fb133e 0x1ed20b7c0370f81)) (q (w 0x74e3ec89b906d2 0xfe626284bf1991 0x12a229cc3930c8d 0x113c2d944a98daa) (w 0x13fe19984ff0816 0xd8e321834d06c5 0x144a321c53f0951 0xd6c21745138932)))) (q (q (q (w 0x17642ed85730a8e 0xedc1ad46478b02 0x4f411087868dab 0x34ac32841398272) (w 0x1204205413d8c96 0x1fbe25a8a268f2f 0x13c2438c12914dd 0x12dc0994887872e)) (q (w 0x13c2099c0a70ace 0x120448548a188e2 0x23ce06189b4915b 0x242e2be84350849) (w 0x2d32487c283193d 0x9fc14649138932 0x27c2f6492783f6 0x23445f24933812a))) (q (q (w 0x94451d4935840e 0x25b625a890a92d7 0x176c18e81ab0631 0x25fe21b892c8357) (w 0x159420880b10731 0x10462568c008733 0x32a4cdc5610831 0xb8415b477b8ef6)) (q (w 0x1792130c2610322 0x1b3c05245e58126 0x26ce11387ed15ba 0xebe27c8511075d) (w 0x144633d88a30b65 0x272e63a8b8d1001 0x101a4e6c57f1202 0x335a513c39b15e6)))))) (q (q (q (q (q (w 0x285c2944a299146 0xaca50bc64d1146 0x193451442b3823a 0x28c627c85f49453) (w 0x2372534c45d10fd 0xde246ec8e11122 0x24944cf8ba11772 0x13e437386ef112e)) (q (w 0x24940e14379869e 0xf3c303849b1517 0x276c0658893079a 0x1240d04aa9869e) (w 0x331c40b41a1809a 0x101a557c11b021e 0x10dc2c6856f15b6 0x6bc55788631567))) (q (q (w 0x2aa44364aaf8436 0x1ba40538055106e 0x21d41a78b771002 0x209c42b89cd0f66) (w 0x86c5578ab310c6 0x263210dc7cf035e 0x292440046e98b1e 0x10cc42b834f16ee)) (q (w 0x6124e6c8750f9e 0xd2c44941858312 0x11842714aa9893e 0x2e3443a4aaf879e) (w 0x2002565c7cf1567 0x1f3c01b8acb1212 0x21243f4821b139a 0x2b6e54e881695ab)))) (q (q (q (w 0x215a56ecb8d18e9 0x209c52289091396 0x2acc42b49cb8f9e 0x9344008a2707de) (w 0x24024e5c7cf1396 0x272c431490195ba 0x1fa410d89cd15aa 0xac0ac421b9092)) (q (w 0x273604c877e9397 0x84c4e5840b0902 0xefc34649cb886e 0x11e4245842b0f32) (w 0x264065877f014e 0x182456d83ef0236 0x15e21dfc57f00aa 0x9fc514468d8f5e))) (q (q (w 0x2643bf848d10fe 0x5041df8adb0f5f 0x272c43187cf089e 0x2b6c22787ae877f) (w 0x2fbc27147af8282 0x27404980af135e 0x2a7440b811b0196 0x215c3d786090db6)) (q (w 0x113c41b887b077e 0x272c43187cf00aa 0x215c1f78a26877f 0xefe1df88011596) (w 0x5643d7c02b0815 0x35a1dfc213077e 0x2f34004479d8f3a 0x1d7450384790916))))) (q (q (q (q (w 0x6bc011827f0f3a 0x1440aa815910fe 0x205c04c877f1592 0x215c4e582130282) (w 0x6be3e780550866 0x6a43d9858b1349 0x6bc1098155139a 0x9fc4c74155877e)) (q (w 0xf4c51182b2835f 0x127c1e68a188567 0x5ac49b80ca877f 0xac07b479d8092) (w 0x55410d402b87de 0x8340cd41559092 0x11f4312419b97ba 0x86e27884f508e2))) (q (q (w 0x2f121e2c3c50849 0x62450847b380aa 0x11e4004418980aa 0x11f4602487b8916) (w 0x39413280e8926f 0x3a60e0823081cb 0x7060b281db0465 0xe241a0426583f6)) (q (w 0xa140888306931f 0x272e2568c208223 0x14a2511c4790809 0x176a513c1fb027a) (w 0x3034460823b0f56 0x12d421a857f0ae6 0x1eae2bf8cbf026e 0x1252564c8830fc1)))) (q (q (q (w 0x247a565c37306fa 0xe5c664491f8942 0x138256ac4450772 0x326c3f047018e02) (w 0x109c44f86b495b7 0x10b235ac3490c52 0x347c4fe85c50a9a 0x10b63f3857b105e)) (q (w 0x347a174c78705d1 0x10b43f382e91a9a 0x10b63d5825285d3 0x11ec1fc83fd1991) (w 0x1e1c0da89ab091e 0xba42ce87d90b36 0xba42ce8bc90fce 0xba42ce8ae70fce))) (q (q (w 0x1b8437741b58fce 0x1034028859c85d3 0xf7452a43fd8fce 0x20be5f58bde8b37) (w 0x27f61f784330afa 0x14540b280c30fa1 0x1f843ef84f90692 0x29c5068607124a)) (q (w 0x1d9408788b113fa 0x1ed44ee87d90866 0x29563f383fd0fb6 0xfbc21985fd0809) (w 0x109424c83fd0fb6 0x283430886e514aa 0xfbc45889fd014e 0x43c4ee87d90866))))))) (q (q (q (q (q (q (w 0xff43ed857d0fce 0x24522fec7650f6a 0x27124fec43307de 0x94a4e2c6330dee) (w 0x4ac3014a558186 0x167c47389a48c07 0x22442fc852b0b7a 0x180c3a18a990d2a)) (q (w 0x1e1c3e98a250b16 0x1ed43f085fd01b6 0x10cc3ec89b90fce 0x2b763ef83fd0fb6) (w 0x17e451888691639 0x249436f881315c2 0x1a6431688e11122 0x13e434e86950d26))) (q (q (w 0x2b944718ae08dbf 0xf341e7835314d6 0x1b7e36f81d3130a 0x26e402a8add0236) (w 0x1f8c3ea84330fb2 0x6d43f483fd0fb6 0x238e3ef87b50fc2 0x1f541fd89b90dbd)) (q (w 0x1ed402a87df0fc6 0x27f43ec46df8236 0x17f40da87e90dbe 0x1f9c1fe87db0fc2) (w 0x332424785ba836b 0x16ee4b88427098e 0x1b7e27c8bfd0a29 0x191405389b703cd)))) (q (q (q (w 0x60c59e89330b76 0x1a4c308862d124a 0x2efc0a387d50d3a 0x1b7c1a9834900aa) (w 0x1e1c69b41e782ca 0x15cc1e28cc88b77 0x16ec2de85c10aba 0x1d0c09581f50636)) (q (w 0x79c0e98a990796 0x5944dc86df0692 0x27f43ca84e90fb2 0x16340da87d3144a) (w 0x36c3f087df11c6 0x1f6c2be87b50bfa 0x33220dac7e707fa 0x1b145398d39180a))) (q (q (w 0xf161eb864083cf 0x167421a8ce703cd 0x6d43ee87e707f6 0x1443c087da83cf) (w 0x6d43ee81e70fb2 0x12dc27841b58fce 0xff62428cc883cf 0x29cc633871509e1)) (q (w 0x170625b81230b77 0x11a42fecb010fb1 0x19063b281b5089e 0x78c1e28ca70e85) (w 0x30c51687b51396 0x283c39687d10d06 0x1e4c08686410d82 0x10b43f485c10eca))))) (q (q (q (q (w 0x10b62be81b50fa6 0x272c2e0c3c510e1 0x3443a146418afa 0x29c06581090216) (w 0x12b41fe410b8c82 0x4b453985bb03ce 0x242c3e584f483cf 0x4a42e084ad07ea)) (q (w 0x1d94085860d0d32 0x10b43da805503ce 0x30344ef896c8217 0x42c49641e78ae6) (w 0x42c51d43fd886a 0x11a456d442d886a 0x342452287650fb2 0x2e343e884e90afe))) (q (q (w 0x6d43c387b50fbe 0x16ee21687db0fc2 0xd92290c5850a41 0x1a7c35845c186a6) (w 0x1a7e092831c8c83 0x1f6a38ac2dd03ea 0x15d45ee819f083e 0x31942eb8499125a)) (q (w 0x1e1c52782a30a92 0x1f843ef857b05ea 0x342c36c42a385ba 0x3bc26d87db047e) (w 0x15d42ec84990992 0x1d9415c8465193a 0x15ec18e83170546 0x1d0c08c82dd0fc2)))) (q (q (q (w 0x1f740da85a70e2a 0x6660fa81988547 0x15ec3c38ab11349 0x107e10085b68573) (w 0x13a226dcb8d0fc1 0x1f6c15c87959ac6 0x1f2e2648b588573 0x1f2a471c653062d)) (q (w 0xae43c387cb8af6 0x26ae3ec89ab0573 0x1c642d08c1714a5 0x169c1cd8b7b07f2) (w 0xfbc219857b036a 0x1f621fcc3fd0572 0xae43b283f90136 0xa8c38a89c08573))) (q (q (w 0x1f843da8b8d0fa2 0x10dc3ee858b1562 0x1f6c2bd87871356 0x357c27442a38572) (w 0x1f6c15187e1125a 0xb2c33342a38572 0x107c11842b98592 0x222c39d8633046a)) (q (w 0x16ac2d7852f0572 0xfe62c887e30faa 0x14bc46182b90b99 0x19ac61888a50db2) (w 0xcf400042b98b22 0x15a406683ff0886 0x16dc31e82330c2e 0x334c3f0433d8596)))))) (q (q (q (q (q (w 0xeb419e81470a5e 0x23342e6829909b2 0x230c47686eb0dc2 0x1c84393872b0c66) (w 0xae406383f90e5a 0x164417a87e30faa 0xa8c3f484e90f6a 0x27c04a809b036a)) (q (w 0x3ec6a242998fbe 0x1d0c5698425024a 0x1b7c1e583d30692 0x15400281651112) (w 0xccc3ef8bd10fc2 0xa643ec83ef02be 0x1f6c2be84e90f6a 0x11742fe40fb8f2a))) (q (q (w 0x3242092c1b5089e 0x16bc297852d04b2 0x18cc45187370b56 0x164437e86f50df2) (w 0x8d466086588533 0xf8c1f780a70fb2 0x171c1a48425084e 0x13e414c89290a2a)) (q (w 0x15f40da87e30faa 0x127425187e102ca 0x1f6c09280fb0932 0x1fa427487b50f2a) (w 0x271439a40fb8546 0x1f7a15cc5cb0e76 0x1d6414c40fb81f6 0x238439b845d0fca)))) (q (q (q (w 0x209c37a86f90fb2 0x4bc3ef87db154e 0x6d42c887e30faa 0x59415187e901f6) (w 0x220405a8d528533 0x1b9c4bd89ed0a0e 0x261c35e8c490df6 0x13e448387db0942)) (q (w 0x59414c853f0fbe 0x3ec0da87e30faa 0x2d63f082a30fd2 0x3ee16d80c30801) (w 0x1f4214cc33302bd 0x2d63da80b5153a 0x1194087826f123d 0x1e1c4d28765062e))) (q (q (w 0x1f6c15187e9036a 0x67c32980b50866 0x1f442bf82db0fbe 0x1ed43c387e1171a) (w 0x2d421987db0942 0x222a151c2a30fd2 0x162c15142db8706 0x162c05a42a3816a)) (q (w 0x29b40f58a4e816b 0x1d9419ec9a50242 0xa8c3ec87870136 0x2c416d40b5816a) (w 0x16ec3ee42a38942 0x34c07140b5816a 0x1c6460b835a8707 0xff6312842687f3))))) (q (q (q (q (w 0x10060618585085d 0x107e0268049135d 0x1f62221c8af1129 0x13a6238847513ba) (w 0x1f722ddc2ef0fa1 0x2c42dd44e989d2 0x1f7427483c48b77 0xeec1db844289d3)) (q (w 0x15ec2a985d48777 0x1c608d80708887 0x110e2238ad50885 0x138c36e869703a5) (w 0x46c22783cb0866 0x74e05a87d309d2 0x32c2e581bf005d 0x230c1828adf046a))) (q (q (w 0x1b6434186330c22 0x11e43ec8b070dca 0x5c3c9828304ea 0x1f441c082c5141e) (w 0x308405380c30176 0x1f542be81d3182e 0x113c1e587870fc6 0x110c3f4859115aa)) (q (w 0x1f4c274811b036a 0x11e43c94017816a 0x113c44687d90d82 0x1d41f0402f8942) (w 0xbc0538101020e 0x225c461888b057a 0x137c36d86d91146 0x46c00b87db0942)))) (q (q (q (w 0xe5c56a844f0796 0x2d43e984e9099e 0x110c3f4844906fa 0xfbc2124017836a) (w 0xda2017c57d0866 0x1d602a8c4f0ef6 0x36c1fd87d50f6a 0x1a5c3728611092a)) (q (w 0xbc3ed84e30dba 0x5c2488cc9076e 0x2b542d38397099e 0x13a408d83cb089e) (w 0x5e05a87d3036a 0xdf41db802f0921 0x12b44df41d3872e 0x131c66443b786fa))) (q (q (w 0x7d463e43e18982 0x17e44fc8b408887 0x27da223c8910ebe 0x47c4794335866a) (w 0x13d400b84f08893 0x27c40283fe802f 0x83c05e82448923 0x21e435144df8b0a)) (q (w 0x13a6250853f1102 0x10a41a4849912a5 0x14bc5ba442b8856 0x2d2c2838b0f0a2a) (w 0x1b6444888a3124a 0x12a2fec4f90db6 0x42c413465383c6 0x209c52a87988217)))))))) (q (q (q (q (q (q (q (w 0x114c2254667816a 0x178c372881309ba 0x181c30686111186 0x2f7a38cc5911156) (w 0x29c5f58405088a 0x1f7c02a8719141a 0xfbc3ea87e10f6a 0x1f7408d857d036a)) (q (w 0x126405a87d30216 0xa0c166410b8cce 0x23340e28c33120a 0x199433a85910b9a) (w 0x19d608c8c088b9b 0x42a03ec3dd00f9 0x338c368410b8866 0x53a368c6650506))) (q (q (w 0x14144c28bb906b2 0x224434c86e51696 0x13e4304860d0c22 0xd6620f86a2829f) (w 0x16e22f2c09d0bc9 0x128433145b98752 0x1c6604c87708cc7 0x13a23bdc1151881)) (q (w 0x106c19d83eb16b6 0x1bdc28385051102 0x1ccc39a8891121a 0x4bc1a784f90942) (w 0x13a419d801a8f2b 0x106c283803107d6 0x1e54555888118b2 0x1ccc44884a1069e)))) (q (q (q (w 0x1cd437b8697121a 0x16c1d2401b89f2 0x251c651405b8686 0x1efc00187c08687) (w 0xf9c22b86a089d3 0x11c423e8cca8f2b 0x4460f1811090f3 0x2412444c64d0a51)) (q (w 0xc0c2d981bd071a 0x6f659b8b0f060e 0x13322d9c1291525 0x26ba1bbc37306ee) (w 0x1fba04bc097189e 0x114c61744cd8b02 0xe2e1c584dd09c2 0xa0c18081a30b59))) (q (q (w 0x222c0e288cc8fdf 0xd7601f835c91db 0x1042290c4b70a41 0x13141dd441187ea) (w 0x74e1dc81d28777 0x3412479c51d1711 0x47c4da49478a7e 0xefe1a583be934b)) (q (w 0x19ba46ec33911b9 0xef4675466f83c6 0x1e76056879c877b 0xaca0d0c0550341) (w 0x2c340ee411d823a 0xace193839883bb 0xe42193cb550b99 0x2c340de4391821e))))) (q (q (q (q (w 0xe661738ac0837b 0x1a42173c2e70f11 0x160c1cc45cd8506 0x1a460c88a9e8733) (w 0x1e262c9843d0b5d 0x26ae1ed83d7162d 0x26d64268003107d 0x11742c887ef16d1)) (q (w 0x1ccc451873b0d06 0x32c0568cfe9383 0x23ee1e788fa938b 0x27164e2804919fd) (w 0xe96032853b0749 0x11741f280b111a5 0x120421b86fe93ef 0x4f609e89668dff))) (q (q (w 0xc624c0c24f1301 0xc1218cc251053e 0x24cc5c78c7b121e 0x243e3088683189e) (w 0x158c11487ef0b6d 0x29ba101c2030402 0x13c2114c4b7110e 0x10dc24387a51aba)) (q (w 0x1e9642780031082 0x139c23983d71975 0x210421b83950f4a 0x121c4f8884f0006) (w 0x213c0018841086e 0x139e25987ac872b 0x15b41b98c0d183d 0x340c65d47a58ae6)))) (q (q (q (w 0xe544b8848707b6 0x48c25b848709e6 0x80c11a4395872a 0x89c3f682c50462) (w 0xd9c4c783648407 0x228625888a0910f 0x13d24c7c14910d5 0x32cc2ed83bb01da)) (q (w 0x300c23e847113be 0x10d4580802f0f32 0x3ac60949f1896a 0x15f46598c2107ea) (w 0x10d425a84ef0776 0x15cc07685d881d7 0x10d42be842712da 0x26c3be43f5896a))) (q (q (w 0x211c2a984ef090a 0x175421a89df1806 0x25b61fa84b50afa 0x23044ef80ed0bb5) (w 0xfd44b68573181a 0x34ba1fac4b5086a 0x10d423a8cb30776 0x27c424b43bb896a)) (q (w 0x26c42344978776 0xeec3be849708e2 0xeec07584f08777 0x13d2075c4b5086a) (w 0xfd41cbc4f1072e 0x3ae21a84b501d6 0x1a8c402841f0b81 0xeee1f383e906c6)))))) (q (q (q (q (q (w 0x13c21facb8d10e5 0xfd43e644718902 0x18ac448875e892f 0x8042db8813028e) (w 0x170611882350ace 0x24dc53983b71965 0x125c42a43b7886e 0xfd442a43b7876e)) (q (w 0x10121fac87f01d6 0x14541a4802f09ca 0x13e411a865d0df2 0x23bc439886b02ca) (w 0xb1424b885507de 0xfd43e683b7086e 0x45c11643b78f9a 0x29c4f943f5809e))) (q (q (w 0x29bc25b8109084e 0xda436f83cb0692 0x21cc43585dd02ca 0xb1421a87cd00aa) (w 0x125c42a80eb10fe 0xda64cf83b7108e 0x59411a8133045d 0xda432f86fb10e6)) (q (w 0x10d4075887f058a 0x3ae3e6849710aa 0x12dc438822907f9 0x133c05389cb118a) (w 0x263c3d94133902a 0x4cc119865d0bc6 0x10d44b587e703f6 0x20545c688550afa)))) (q (q (q (w 0x3ae3e6816501d6 0x21ca099c8d50369 0x245c11240eb81d6 0x8be18c831f1072) (w 0x324c0538a2f10e5 0x15fc18cc95b0282 0x21ac0da824d10aa 0x1ffc21b8847086a)) (q (w 0x10dc42380a101d6 0x28448481b4863f 0xda618f80eb0ffe 0xccc4bb89cf1a4d) (w 0x1204580840b10aa 0x1f9c27c80990efa 0x1ffc3e6890910e6 0x211c435831f01d6))) (q (q (w 0x93464940eb86d2 0xda60538550863f 0xede06a84750899 0xff63198683134d) (w 0x181c30886e50cc5 0x11d60f18b9a889b 0x9342bf831910d5 0xc6624b87ff036a)) (q (w 0x1afc29f8451088d 0x13e444088d91936 0xf94419887310d6 0x3ac43084a10f9a) (w 0x168426185d8888f 0x249444181c2892f 0x1b9c228845b112e 0x21cc4358cb91936))))) (q (q (q (q (w 0xf944198319088e 0xc663e680eb10c2 0x2012223c0eb10c1 0x119c355445190a6) (w 0x944117445b88ae 0xdc425812d053e 0x26c3b880a10fb6 0x2ef4672422f9012)) (q (w 0x33b4120884f02b6 0x15fc4ad89d90282 0x13963cd824d040e 0x15465c785b71465) (w 0x17022eec3d511fd 0x27c04a8055018e 0x115c1f385dc8b83 0x32c044836d06d6))) (q (q (w 0x18cc19c81e30b82 0x33fc357809b0c22 0x27c04a89af0c26 0x1543168813193e) (w 0x80412f83011266 0x214464f85510b2a 0x1a0c05087db006e 0x25402a862d1026)) (q (w 0x22640e8933013e 0x22412fc4e50fe5 0x2843ed80550672 0x9d42a8825e8113) (w 0x214440e89330112 0x204c05087db0672 0x27c04a80550c5a 0x8d417d8a328113)))) (q (q (q (w 0x1fcc05689fb02c6 0x15419c808909ca 0x184431980a10fb6 0x1acc3b840898c5a) (w 0x212c04488550136 0x22605087db006e 0x1dc401b86b31095 0x2154050809b0fb6)) (q (w 0x1594283845084bf 0x26bc64489a885f7 0x26141d4803305f6 0x1a7435d86f115fe) (w 0x25404f822f0112 0x97c19c8851103a 0xd4c2838a6a8067 0x33fc0be42fb89f2))) (q (q (w 0x119c2b289a882fb 0x78c116436b8a0e 0x192435683d5022e 0xbec0be803506d6) (w 0x2bfc4c287e50752 0xdc34e86bb0de2 0x97c11780330112 0x207402a80a10fb6)) (q (w 0x3152019c33910a2 0x16ac2bd87d10b1e 0x12841c6890f0fd2 0x19ac5838b0f0932) (w 0x238435c86db0e56 0x46c3ea87e30d76 0x167418c83e5066a 0x1a8a044c7d90fb6))))))) (q (q (q (q (q (w 0x33444b86a11592 0xb4426e86db0db2 0x184462789af0c26 0x22408d87d50fc6) (w 0xf9404f80950136 0x16743ec8319161e 0x27543f0417d8fb6 0x19ac24f849b06e2)) (q (w 0x1f8c0be86c70dca 0x254044811b0faa 0xf942ce8319013e 0x19aa0bec7d90fb6) (w 0x18443708c4f1a46 0x27c0be872d0e56 0x46c3ea87e3012a 0x1f643ed859d0632))) (q (q (w 0x144418340898112 0x5f60ef82830a5e 0x222117c4a111d9 0x24ca044c3fb08ba) (w 0x46c583425f815e 0x261427f8ca2866b 0x19f4451869712be 0x1d0c08881e30cf6)) (q (w 0x48c09387650f26 0xea649b88b686d7 0x1a6a1eac4b71215 0x1f82228c52d08ce) (w 0x2d92272c53d18b2 0x136c3e844ff8696 0x1446250851889b7 0x80613a82010519)))) (q (q (q (w 0x227c44b8a0b0461 0x16765508c9c8acb 0x346a2e0c3331a4d 0x19c49845dd83e6) (w 0x29c4ee8ce7116e 0x78c30089db00e6 0x2d7c3a1869d022e 0xf2c1ef83db078a)) (q (w 0x13ca1e2c74b00aa 0x1a4c673889718ae 0x2b6c4dc844f1a4e 0x2d43e983e5078a) (w 0xf163ef87e10f6a 0x1f4c0da836b0751 0x1f7c3a587b5016a 0xea61e287d9086e))) (q (q (w 0x2d43e9836b0369 0x5c3ef874b0f6a 0xf143ec84370752 0xdae2a984ee802f) (w 0x13ba1d4c12314e9 0x10b43ed43c5896e 0x24cc31e4017802e 0x5c09287dc885b)) (q (w 0x13ce1f78bd0824b 0x3343ca844b0fc1 0x185c1f08387012a 0x1a0c4618c510c7a) (w 0x9d437286db0db2 0x30c445284dd034e 0x1f543f1877b0236 0x2d43e980170fba))))) (w 0x164424c87b5024a 0x6d43f4810b0fb2 0xcd8992 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,15100969012),(12,153933775552517),(13,7768477352751411295588703221243970),(15,116560514179156),(16,7674638256168252850309),(21,118211795525765),(23,122060220833990),(25,963825851366547497),(27,99512312578089),(29,13826056335),(32,13826056359),(37,31133566412661804285370376),(40,16980287575),(45,71334740884036637108084869),(49,6936754982421794078853),(56,2535563673064448460008581669249041),(58,54504027117297530486419187705959415836),(60,7674566190327542120583),(62,7563957791725995540620),(64,7563957791726800871560),(65,9408979023550479794338),(66,155035032059931),(68,529892743088148330294536470569),(69,4685936918815998222391),(70,5152356035464600899818151333830811),(71,118209647976595),(75,983009019209995691255138590738),(82,25389877416327517323706372),(89,14647106643980540108804),(90,12953485364),(91,25994340335139282386731012),(92,5963283469650676715366618245554181),(98,7969961830873688367239),(102,122609976377396),(104,1013428677843878033),(107,1441187618913329169),(110,1148536114828992690),(112,547235391754325861582085693575),(114,623988277804270929959900651660),(116,6287858970060813425031847625457686),(117,16913277052),(123,118211795894468),(125,74357129233564151250878647),(127,932341890627543180),(133,968391029953650740),(136,11806479192864413949969),(142,3579082717203525869585),(146,118209580343348),(151,4686036005155699957847),(152,4686022490505305563183),(153,1108004268541968436),(154,1585320401322909713),(155,140202833797304),(156,12349366324),(157,1107986675685154966),(158,31133566367625808347209764),(159,21103644591356310488466182758950354988),(167,25669016446495730098585757697381469431997103767584),(168,732948758531360015135107252228),(169,2941239),(170,139649050722388),(171,11544076420),(172,12080947332),(175,14430150852),(182,10846928735012546469897),(183,117659891671126),(185,12215238823),(186,11678310534),(187,12215181446),(189,886464203846024866999950450725),(190,37782658519626953905217568),(191,38387195256937462955900969),(194,1771072098454196109320),(196,3726481016212118831126),(197,29319919527907518755242016),(198,139101979713693),(199,38085074311363111413989420),(202,26296534932603932728795168),(204,869295895434494097),(205,609124836788429574634028155030),(207,4989943235330579381096770515484759),(208,124825391345890243123789833),(210,11363685274753373192237),(213,631425288321948426100343586976),(214,628940642424331268322118254734),(215,37781330218939061262123040),(218,12080611380),(222,517282369375186869726752533728843304239136),(224,31133566345106710497402902),(225,7261414630130764430353781572075586),(228,4685909891719199383605),(229,1010197459362780702218998349890),(233,9298167940976609992911),(237,11474338740137988890665),(238,980563370873363775201135149088),(243,77078282342441632982040791),(244,869296994543485073),(247,1787965339640979460),(251,12618144956902162350135),(254,67128589915620850930703460413957505056),(256,37781330218942360132517910),(257,517282373127519312784084739057174406414340),(258,9408978992213727133853),(261,106113677426704),(264,837769598330101906),(269,8302034751048126095520),(270,16980386005),(276,1013428677844246688),(277,8117526762519073652893),(278,1771072099553707737096),(279,14093884498192760496175),(283,10469818453),(284,7181353014),(286,9408708773487171616928),(287,855785096552431766),(291,3579091724401505501201),(300,1396149423549374502),(301,38386863053417298511839264),(302,15237452002731508555814),(303,1824005683545653271),(304,9408974489714014150812),(305,1144014365272825896),(306,3800484172986658922518),(307,123709823844497),(308,1148524020133961878),(309,104465887043719),(310,9408654724793481052317),(324,4612235510914549719069),(326,19647332235249081641074710),(327,1004420928095387712),(328,8301904129064598519968),(331,851279847053607069),(332,14430150725),(333,1139514621251829917),(337,4686035998007800348727),(341,12282405014),(344,100066027552821),(345,255044967754021302964389675031),(346,1135012671898681500),(348,38387896273771049448300582),(349,38387896242242555199627319),(353,11806208971389616332832),(359,32947139744644019507281964),(360,119687567288493311217205314),(361,869299743725289634),(363,1148524020670759074),(365,38388006882169101574660118),(367,106115691282594),(371,631423775873361286408464285858),(372,2924897),(377,1842008532686258180),(380,38388006895679902000398401),(381,59153181376103634698025776159021129794),(389,869299743725363377),(392,89767428043307229095829545),(393,9335115471768325136545),(396,138546787311701),(399,135252212621462),(400,80273342496835),(403,63473212974262819592171896764212158518),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(410,12987070831176964505665),(414,106115221438621),(415,1139531664151920802),(416,11953940565911115702276),(417,176474837819428),(418,13691822212),(419,14228693124),(428,32039854985043497655091209),(429,13826056326),(430,14564253847),(432,1022569606016082725675769102377),(433,13209345994085242626116),(436,106115154460695),(437,1076484020899643608),(439,9076811516241478590662),(440,15053020595190753755202),(442,923326993851793540),(443,1144037465621446861),(444,883920321616250754120540291078),(445,932334193106534532),(447,881501563282706316697627066372),(448,986377388634980484),(449,846779545021554828),(450,119860593524899),(453,58488567378209363114481932416573603872),(456,17614238570640713928269063855381127191),(458,139103321694310),(459,1013431976446238880),(460,1148539963052490914),(461,118761551708365),(463,6789217068525882196125),(464,9297978721614351212598),(466,8117504253867792375965),(468,1013428677374484637),(471,108210667235642776568061984),(475,9224385468831423414429),(477,487338849928801524487330248098301910466564),(478,4239536171769933726358021562695837),(479,436896997912608790),(482,1013430876934693072),(483,123709823844559),(484,1715907196182986784),(488,11363757328498919055401),(490,123709488251078),(506,2398292924906894180369),(507,118761685434515),(508,77078097798436403283681486),(510,1072075721353374567144484053029),(512,999917328870719671),(519,2555893126203498307715122633818120),(520,9076811514592278274183),(521,108202661326193491427246103),(523,1540282755714834454),(526,968374537279234155),(527,218257487446025),(531,999917878962077846),(533,4990007617582793320960332178653192),(534,32039670463549668084514822),(543,1585320401255948368),(544,84633883999871256225906696),(545,869299194304897169),(547,16912449632),(548,67103315912816914985099409),(549,63473212966837899587181743815665393708),(550,10367642179909597126688),(552,4612235513112969232461),(557,2535563672762438451610998977085456),(567,2515281262251981731506388558430236),(568,8302034751048125776029),(569,1139534415682822360),(570,19647332149671341664116744),(584,841831266642862133021472489478),(585,10469417000),(587,140204243116222),(596,262472306053458114634320543810),(597,311992929939422362203222278210),(614,1148541614467752086),(617,38388006895667805359087654),(621,819754094066827305),(623,968375087236694163),(626,13208945216049805713460),(627,1013430876934693071),(628,139102583947304),(630,1531274456680013892),(633,118761685950596),(637,227),(638,106115690905654),(639,1477234009930588168),(640,262470492037476332792855969796),(643,1603350193599430733),(648,4686035998007800373303),(649,9076770979996205047879),(652,4686035996358532931639),(656,123709488275639),(657,1387177408666705956),(658,1396149973305188390),(659,3984951637365066612804),(660,11363649245956354228265),(665,1639370194458083372),(666,140204713033950),(668,2211045119104011747347490360803356),(673,1648378493358686254),(674,1648386740299874350),(679,9408978989464948220066),(680,549945488530179444563558180378109032939524),(683,139102986444973),(685,1013428677844189207),(687,1612356293946564646),(690,15237402456538739040278),(693,1927607717301207090),(696,999917878962077875),(716,3948067158065498464297),(717,923334141616988300),(718,9076874549041995112626),(721,9408969986663807099036),(722,1144052860663316666),(728,15385147562958698979373),(729,9335065917328413073570),(731,2150098843603716459575852614696964),(732,13209409044479287631951),(733,9408699764082584485911),(736,1477288986585784361),(742,1441220604597739537),(743,38387896273771052065546287),(745,1616826354777866278),(749,140203706269886),(750,102266460979345),(752,1004420928631717972),(753,3481897),(754,216058464477190),(755,15906414724),(756,3449113),(757,139103321989303),(758,1823994134176776196),(759,1333121018596024361),(760,15237582613718174720022),(761,15385147558010427047996),(762,108211847827261846859669536),(763,9335034403677772824780),(764,1603340847884836949),(765,3547445),(766,32245773814484793230489960044285676193994647281719),(767,3481873),(769,869298094524833937),(770,906280312266797301755026128942),(773,2629913),(775,3514649),(776,3547417),(778,11437445232199360462895),(779,3318043),(780,421967749342159459622661963987299036446724),(781,1589840494832894014),(782,10810269458237556883522),(783,3350821),(784,49183504813245866964854251157456994308),(785,3252519),(786,119860794851527),(787,3350823),(790,3547433),(791,869295895300292753),(792,1639370194458083389),(793,3547447),(794,1769972931565568044),(795,262462330902642123870004674578),(796,1783483730447679532),(797,124826092160020613624643610),(798,1819512527466643500),(799,1842030525603495980),(800,1535797300109885502),(801,21103746043025966528323443807335579714),(803,9408839394919399473286),(806,3416373),(807,3121461),(809,255046176052570540550318596104),(810,37783433323425292444385340),(811,224854557499398),(813,1022576859608056048777880059908),(816,1711498158918287452),(817,124834577955048838641868832),(818,14942340130748496445506),(819,999917329071898676),(820,1004420926618452022),(821,12987070831177568526368),(822,1148524020469530800),(823,292768063391186961),(825,37783433354935644885319712),(826,153938137628689),(827,80273342496875),(833,3547457),(834,1837537924649435182),(835,3318085),(837,314467902216666120478404116488),(838,628949711360424920577775976626),(839,80273342496808),(840,1135012671898640540),(843,3449161),(844,3481929),(847,869299194036617361),(849,14610298737421724516418),(850,1878068121400131634),(851,80273342496868),(852,954843394345042004),(853,262472305868950137102397882384),(858,735403486688466248008510922790),(860,3514709),(862,1860043277261791270),(864,1711437685778513980),(866,1139534415481471191),(868,864771401797632064),(869,1134987379439861884),(870,1143994578694602878),(871,1396163717401862197),(872,1182066095518136491166674976204231094898638893),(874,14027382918),(875,963850593599782998),(879,3800484181234002763814),(880,3514721),(881,819735405523927094),(884,9260828528286292754461),(885,3449189),(886,3481957),(889,2941225),(891,3449191),(892,3481959),(895,140202833780893),(896,3579091732647842676758),(901,80273342496870),(902,9408979023551218040934),(904,1008886589873487968),(905,9335065929974743048377),(906,1148524020201087121),(907,657604719426961424),(908,117658213859381),(909,9335065932173967794364),(910,1130507972356915223),(911,1032508491654038715962998825001),(913,3579082725450534387744),(914,3800484176835083935785),(916,140202431127709),(919,56630687752199),(920,31133566489221897969254408),(927,59152694578462176571797440854736879652),(933,98961885552692),(940,14093884496543895789647),(943,1603336999258464292),(944,10469802037),(950,153935990145041),(957,4612235510914549817373),(960,139103322169557),(962,1945624866401779772),(964,1711436584253612092),(966,37782510824066178905047048),(967,4649875532691232542930499839874992763935662126),(968,139646433140805),(970,15385147559110341468186),(971,1013428677709955229),(972,122060220833942),(974,463901001544630279),(976,1148536116775346326),(977,123709555400849),(978,1130525566757953741),(979,74357756449884806372278406),(980,1603411766250586148),(981,140202833797303),(982,1013431976714764495),(983,990910679572848773),(984,9076766473643772076103),(985,1333122118241820708),(990,1139528367697477686),(997,1148536115432800413),(1003,609124837009795012066106687648),(1010,1531292599561445461),(1014,1491011),(1015,114859759342613973703311405),(1022,1540300898462031959),(1026,32039670540121858879045636),(1033,10920927390935567114248),(1037,3579082725450399875080),(1039,1032498819066746063026261762116),(1041,139102718009525),(1043,14430150840),(1045,2150190453584585897409895756611588),(1046,1022615550695204518670360952854),(1047,74356981659611562916855958),(1048,15237506057473788264470),(1050,9076766462650938220725),(1058,117110270566547),(1065,13134536697925339521029),(1071,12987985061900783452168),(1076,107607384908447333017559072),(1084,1013431426489106472),(1085,995412629462950021),(1086,1842020080779714564),(1088,1540287703718486098),(1089,12618036870511105556559),(1090,2892057),(1091,99143871148965503038455812),(1092,15385039454025036480553),(1093,1720444885033271358),(1094,1540282755446382614),(1095,1139532766214004893),(1096,3416421),(1097,3468379737510031573000),(1098,9408812373322977894598),(1099,3383639),(1100,2810185),(1101,1481735960290443286),(1102,3800452665382459850760),(1103,3383607),(1104,1013430327178862752),(1105,3416445),(1106,37783433305411993916112928),(1107,38387896273767753061204000),(1108,37783433354953239219109920),(1109,37783433323428041827393568),(1110,123709488275613),(1111,140203706269907),(1112,139102919524565),(1113,1265563178176782358),(1114,11806479210458210877493),(1116,1585335794821480477),(1117,138003475005653),(1118,1139540462862532821),(1119,1139532212699037724),(1120,9408852906269715611798),(1121,3383679),(1123,1612349146651205702),(1124,140204712886460),(1125,3800484194429753286741),(1126,1720444885033402462),(1127,9408695258289840373905),(1128,869298644079460514),(1129,29319919527919614859411478),(1131,1724931989905735712),(1133,1148519072330473495),(1134,1878056576125411364),(1135,1148519072331612310),(1136,3416405),(1137,58337681405931764606984354),(1138,29319919527919614859722784),(1139,106115355779234),(1140,250083535267882063511752671273),(1141,77075810226509978452623383),(1142,1720444885033271343),(1144,115465033918161135642271766),(1145,4095636594410358423596),(1146,14093884496543291547703),(1147,3137857),(1148,1715931938080702534),(1149,1585320400853245984),(1150,11363649245956488470569),(1152,135798142197801),(1153,187471430713385),(1154,262470492037476332793191841836),(1155,14497276088),(1156,14497013941),(1157,1013431976379171014),(1158,3449175),(1159,589389830844650403275100592957845437489184),(1160,139102919237789),(1161,1585389678407458848),(1162,1139529467276443805),(1164,140204511576254),(1165,74356059205299441774289074),(1166,1139511873076895901),(1167,38388006895682650913603616),(1168,9335065933273479422112),(1169,14905541226988472623148),(1170,3383655),(1171,37781330218940160975044630),(1172,13208364209366676987945),(1173,9335065933273479381197),(1174,17114529976),(1175,1139548159779184797),(1177,222656809418758),(1178,869295345544577186),(1179,1013428677710028960),(1180,3121509),(1181,37783433282875301464260644),(1182,314474552304843223513463930918),(1183,11437553318590417354790),(1184,1855518784765788192),(1185,1008892084880941089),(1186,38388006873149807692054560),(1187,4685936919365754150934),(1188,274854729019115366590001463342),(1189,38388006850642805812371511),(1190,1724930340168548422),(1191,1148555360443285679),(1192,3579082725450534092808),(1193,3579091732649788833800),(1194,1148557009711120606),(1195,38387896201690914952200230),(1196,15385147574503235821645),(1197,12282405028),(1198,1139514621721690274),(1199,3449129),(1200,117112082825309),(1201,59488125434957518210386168877912178758),(1202,37783433305410893599178784),(1203,1387141674270367780),(1204,1603349094557589540),(1205,123709488111797),(1207,1333122117302255623),(1208,139102919516317),(1209,11806488200064608370720),(1210,11437553313092724973609),(1211,13134536697924198768681),(1212,38387896215219308503482400),(1213,3514711),(1214,76169411045734638519992476),(1215,140202833780920),(1216,869295344269394077),(1217,29319919527907518889558048),(1218,180324605132841),(1219,13208332683068834242601),(1220,869291495843684413),(1221,115464222261428487545389103),(1222,4612235510912603635741),(1224,1544788004811014176),(1225,463918595073040422),(1226,122408425186410819356295234),(1227,37783433354935644281241632),(1228,140201625485474),(1229,1540298698364862486),(1230,3121433),(1231,3514697),(1232,2695465),(1233,8191210138978240086161),(1234,67102135271651103778979985),(1236,1531279404817883218),(1237,123709689569380),(1238,67102135271651103980306574),(1239,1787965337157812228),(1240,7121262956101197553687),(1241,767549121592844646420557381636),(1242,139102583947364),(1243,1261061224729329681),(1244,98961751318580),(1245,100061262946358),(1246,14020088513049064480837),(1247,122060220833998),(1248,63644173409773129223439337436586975294),(1249,12080291880),(1250,15090697706923750776864),(1251,10469802069),(1252,1512804170623380275208),(1254,139648446742581),(1256,14020088513050138124341),(1257,7674638254518985392264),(1258,1012738319093439253098075930628),(1259,11074084998),(1260,101167217918125),(1261,360326455244275720),(1263,16040648838),(1264,8117414157133615865989),(1265,103366375415972),(1266,140204712829133),(1267,1179657),(1268,193520556818449),(1269,104465887043734),(1270,1603336999258103813),(1271,140200551743650),(1273,2287643984012358369288),(1274,2793753),(1275,37782510954693660795920416),(1278,139102651064477),(1279,115465033918169381509677135),(1280,1139532216055480360),(1281,963872030854742070),(1282,118761551708253),(1283,990895282651799692),(1284,990895283725639825),(1286,153934379614230),(1287,38388006873149807557795872),(1288,10920927384338228887560),(1289,19647332235249081842450464),(1290,990895282853224595),(1291,126035128835757662777286697),(1292,29319919505397767626555414),(1293,7674624745369370738828),(1294,1333121018595975206),(1295,1144031959606616104),(1296,14020088513049668362285),(1297,986407079945846941),(1299,3800484175735572308009),(1300,15385147558008749203492),(1301,118761685950660),(1302,1441220604597764125),(1303,3800484190580992409622),(1305,162730942472230),(1306,58337681387915715420618897),(1307,100066027806774),(1308,77076142290422957662797969),(1309,15101255864),(1310,8302030241949530955840),(1311,9334921797192467628192),(1312,936844940499099784),(1313,1724939137335443543),(1314,135255031455928),(1315,1607853794636169276),(1316,12617965749),(1317,9076811514592278274246),(1318,2810153),(1319,869298643609600157),(1320,1148555360443572414),(1321,9408965512753543962758),(1323,9076667380160534036646),(1324,1013431976446255264),(1325,609126650177158998776142250116),(1326,3984951637364395507720),(1327,314470321470415540720478142508),(1328,14093884496544365289527),(1329,3210102802482377187336),(1330,1107991623554752675),(1331,869295345544478880),(1332,9372080965826292457557),(1333,32039855016569795229794310),(1335,1013428677844271264),(1336,309521885785527021147976441885),(1337,1013428677844263072),(1339,1139534415280120004),(1340,9076626847213795205143),(1341,8302007724501015724182),(1342,31133418946813199999303688),(1343,869298094524874897),(1344,8781474434586324025489),(1345,1139531664621764789),(1346,10469679144),(1347,140204511772847),(1348,140202699489382),(1349,8376947158331606303670880392806466),(1350,990895284665188509),(1351,55617229331862682975256628),(1352,117661972086867),(1354,138003474981060),(1355,9408852906269715513494),(1356,1477234008655208465),(1357,116010826244260),(1358,14497095863),(1360,9076874545743393079471),(1361,1139531664957227170),(1362,9076626847213997645974),(1363,1612349146651205670),(1364,3579060206900091207688),(1365,1612345298226176038),(1366,1603411766384828484),(1367,1585335794821341216),(1368,1148553157863153826),(1369,1143983580423577641),(1370,15053034108739421585474),(1371,13208332681418425950249),(1372,8377244288424808304486750182162519),(1373,869295895434543127),(1374,1720444885033402430),(1375,9297978754048064987190),(1376,9408947485158747242658),(1377,1134992874849968189),(1378,1148555360443547711),(1379,9408947485157673500834),(1381,1135030266232430748),(1382,37782510954696409440813088),(1383,1711473419906539573),(1384,74356907868128918732193926),(1385,9076770979996205498502),(1387,38388006895683750760792096),(1388,4685909893919564873760),(1391,170428463505427),(1392,1531277205727518788),(1393,12987079838376621506589),(1396,309514329740872988338164072470),(1397,101167217918084),(1399,62870636653085369849487496),(1400,88514981232656),(1402,13208332683067693391913),(1403,628911322689302312992947839016),(1404,6457112614906776092808),(1405,222655534047238),(1406,950363987329343654),(1407,1477236208819634217),(1408,14765711573),(1409,1148524020469465248),(1410,100615448461352),(1411,12987070831176964505632),(1412,208924121587772),(1413,7139722654131183034273999306219552),(1415,1711436584052072507),(1416,1720444884831576111),(1417,9076770979996407218326),(1418,65894242622850078675615876),(1420,1148524020469465245),(1423,123709555335328),(1424,32038895664264827462058000),(1425,38387896201692564689485856),(1426,11806208965891655467037),(1427,11678310551),(1431,9408839382824302059682),(1432,1148557007496118429),(1433,15385134053259932745778),(1436,1878069770868924493),(1437,1612345298024325127),(1441,139101174423733),(1443,6936846556150277352341345514569732),(1444,1135029716073300092),(1445,1603340847884836932),(1447,33249260510085932839911446),(1448,1139531664621740196),(1449,1139540462392582301),(1450,210015244607582),(1451,519972560299795235629690440237428496515116),(1452,9408947485158948487325),(1454,869299194036617249),(1455,180325276237865),(1457,11806488233050628382752),(1459,25389877416327517659250692),(1461,115465402853036562720612384),(1462,990898033511342220),(1463,17114456257),(1464,869294795519344656),(1465,2150098842696874529921138170052612),(1468,77077212183564285625335970),(1470,1148557009711014095),(1471,9408978983966718836893),(1472,140204712566957),(1473,869299194305118383),(1475,269902968788186869195566759980),(1478,56630687752233),(1479,14905446628855839596585),(1480,981902380337037398),(1481,11879637126),(1482,15975452393708987047968),(1484,1148553159809269922),(1485,19647332181198188725927944),(1486,1004423673720004748),(1487,4612122917624860639254),(1488,1540278906820018231),(1490,14905446623357811671084),(1492,140202632265903),(1493,38387453479834795660148768),(1494,1013431976714305681),(1495,77078097798419908260020381),(1496,9408947485158948569250),(1497,140202833731774),(1498,360325355732647944),(1499,3578974612667976785928),(1500,180326685523973),(1501,119688342092277903713206338),(1503,31133566403654604560826376),(1504,38387195256942960648298537),(1505,106115154485405),(1508,140204712845487),(1509,1139548158973976733),(1510,76170591772475986719899784),(1511,999917878961037335),(1512,118761551708292),(1513,1148557007630278818),(1514,140203706294335),(1515,8191286718314249896081),(1517,17114456254),(1519,981903480318476494),(1520,1603336997177827369),(1521,140204713099439),(1523,139104999669933),(1524,9335178503470605254818),(1525,9076770979996205965462),(1526,13134545706772720951337),(1528,309521885785499986357414895657),(1529,139102516584605),(1530,140202632405182),(1531,1612420065151172678),(1532,14093884498192558989367),(1535,10920963408737201324040),(1536,9076798002144061571207),(1537,122060220833927),(1539,262474421489161483201370275844),(1541,13245334237813953413158),(1542,1130525566757953671),(1543,1441187619047702557),(1544,85768752865313),(1546,1148541614534819985),(1548,1860043277530087462),(1549,135804250194101),(1550,11806353092076257116189),(1554,1139534415213011140),(1555,11806479192865823432736),(1556,981901280825409620),(1557,9408654726442077364369),(1558,968379483134885942),(1563,38388006954232195318456352),(1564,15385147560759206117436),(1566,14020088513049064284205),(1569,188022327394323),(1570,1585320400316006429),(1571,140204712845375),(1572,3800484194429417340950),(1573,1148540514352070696),(1574,137455463973042),(1575,1261055727171272711),(1576,11806488200064071442464),(1577,188023401275411),(1580,1612349146651205719),(1582,188022797295635),(1583,1540287703248683030),(1584,31133566489222998084861974),(1585,15385147574503101579341),(1587,1013431975707672733),(1589,14020088513049064382509),(1590,2892049),(1591,2576128491667288936085707345477676),(1592,51682885238791),(1593,117653515968549),(1594,16576921702),(1595,1008926177124515936),(1599,124833028351988749761298454),(1600,105563585773621),(1601,116558702215221),(1602,14228357173),(1603,619044376919470616649068347538),(1604,119688268305299409180672066),(1605,10920927384338698674184),(1606,1139532208471277596),(1607,1107989974287311011),(1609,1107986675685302422),(1611,140204511707326),(1612,15385134050510213890067),(1613,3800484193329906098217),(1614,9076653869361651925166),(1615,14905446628856175190060),(1616,123314344747334449559617602),(1617,162730942472228),(1620,17614096554156082120668585983862038572),(1621,15089914069593136472110),(1622,15237582618667923464254),(1623,2150190453584401461496005454520324),(1627,119688342114800850189107244),(1633,9408708777335999340706),(1634,106113677393948),(1636,981897982156111924),(1637,119860593524776),(1639,17114579119),(1640,9408979010358152175778),(1641,1603340847884836900),(1642,139103322153144),(1644,14905446628856040955950),(1645,702630265709109288),(1646,123157382692949),(1647,702640711069343772),(1648,1878099459092267090),(1649,14905446628856040898589),(1650,1603338098971279396),(1652,6494042131851214160008),(1654,105015642783906),(1656,10330613578273650974737),(1657,188022797295683),(1659,129661980104098594337513557),(1660,869294794445946934),(1661,8265010639264086229046),(1662,1008906931979452512),(1663,224855832674310),(1664,2535563671855522725969493179777047),(1665,1013431976714690720),(1667,1013415480079679516),(1671,12282257460),(1672,1540300898059345987),(1673,123155772080213),(1674,1000352270494106844473351020576),(1675,105563585945664),(1676,21103644603738430964414112925221240876),(1678,123709823770784),(1682,1139531663682060445),(1683,1477237308465381417),(1684,140204511576257),(1686,123705863487516),(1688,9408979023552426246306),(1689,1148557008100360354),(1690,1139534415682797725),(1693,7674777876553801015432),(1694,2150098845719631841347876782391300),(1695,1130507972356915350),(1696,1477234008789229576),(1699,6493961058811382956168),(1700,3984960646211910934569),(1701,7674764377299790995598),(1702,17114833103),(1703,139101106339892),(1704,15385435793333240111145),(1706,123705863176232),(1707,10469818421),(1709,32038969482772916761501702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297c30b80850f29 0x1b6c13a82831246 0x22943bd8979186e 0x26a2042c59109ba) (w 0x109c1f183491206 0xbdc11641a78852 0x18240b289f30be6 0x29c06180cb0fa2)) (q (w 0x199c3ec89b9034e 0x1f4c0da811b00aa 0x1ed4092857d016a 0x1f7c00b87dd019a) (w 0x2bec5c740cd8fc2 0x1a5c03a8b0f145a 0x1b7434186111146 0xd7c27186e50db6))) (q (q (w 0x6d43ea87e306a2 0x1f4c00b87dd0236 0x25c1684075816a 0x28345b383910156) (w 0x46c3ea87e3189e 0x2d43e980170fba 0x314c4158aaa834f 0x228c44b8925161e)) (q (w 0xcec0d386090c0e 0xf343ef87e102fa 0x1f8c03a8951079e 0x2243ed811b0faa) (w 0x6d406680b50fa6 0x1d602a80170fba 0xccc03a844f0815 0x3340da80890fb2)))) (q (q (q (w 0x2d43e980170fba 0x18dc59940758f6a 0x2ac36d83b111e6 0x13744728275058e) (w 0x5f448f897911a6 0x12842c8811b114e 0x28844ff8b56834f 0x228c44b88c318a2)) (q (w 0x1b9436d86d90d06 0x2e5439d435f8b22 0x13821c8cb57120a 0x28821f0c4a11616) (w 0xf2614181df0792 0x222c205c8f718a1 0xf8433289230722 0x1f8c0d3845306be))) (q (q (w 0x22ac26d82270faa 0x46c2c883c90942 0x2d43e980170fba 0x23dc11741a7836a) (w 0x1b84331435f98a2 0x33221f0c6790d02 0xe9c202839b08f2 0xf8c1f5835f0722)) (q (w 0x1dec3b283c9034e 0x1f8c2c884a11156 0x1f643ed811b0faa 0x2d43e987b50112) (w 0x6d400b87dd019a 0x34fc27285d68113 0x56c05385bb124a 0x261436f840f0d26))))) (q (q (q (q (w 0x1fa43f0874b00aa 0x1d408d87d50112 0x1ed43ed84db0afe 0x6d406680b50fa6) (w 0x1e3203ac0170fba 0x1d43ef4089828a 0x33622e84ec80eb 0x318c0a2c6db11f5)) (q (w 0xd7e4e28370834f 0x1cec39986111672 0x1f543f187d114c2 0x1f4c00b87dd0236) (w 0xe460da8591016a 0x27044518c6b1245 0x139638185910e66 0x13b61e6834b12a5))) (q (q (w 0x6fc307868112e5 0x1f543e88391138a 0x1f4c00b87dd0236 0xdf40204391816a) (w 0x10062b985a50802 0x69c4d48a5f0c81 0x15e20d3c45d0b22 0x9d420081a707c6)) (q (w 0x33b41728945033a 0x30c1218245057a 0x69e22e85c50b4e 0x27120a2cb390289) (w 0xe443e8878f0c12 0x128c24e8371034e 0x10e40a280850932 0x1e1c1fd845d1372)))) (q (q (q (w 0x46c03a87d50fc6 0x2d43e980170fba 0x1f840da84fb0fbe 0x222c15e819e834f) (w 0x1444250801b0fa2 0x69c3ec810b0fb6 0x5c3ee87d50fc6 0x1f8405a87d3036a)) (q (w 0x42e03a858b0fbe 0x1c8a0d3c58b00e9 0x33fa172c3cd069a 0x2a2c349439186a6) (w 0xdfc1f683788803 0xd945dc8049083e 0x1f8c35184011a4e 0x46c17284f90faa))) (q (q (w 0x5c3ee80b50fa6 0xf3c296852686f3 0x126c1f588e487db 0xdc430f83788a4f) (w 0x1f543f182e507da 0x6d408d852709f2 0x5c3ee80b50fa6 0x25440d086d886f3)) (q (w 0xefc1e684dd0162 0x70a0d0c4f9093e 0x103a2ddc6c30df2 0x21f42dd8c53083e) (w 0xcec0d083710d46 0x1f8c2938379066e 0x1f7408d81b50faa 0xcee05a87d3002e)))))) (q (q (q (q (q (w 0x31c4300c4d113b5 0x185e43e82f3083e 0x46c30b85bb18a5 0xdc435180b50fa6) (w 0x114c3ea87e308c2 0x6d400b87dd0676 0x16ec2008bb88b77 0xcec23084530faa)) (q (w 0x100600b87dd036a 0x16ee05380b1151d 0x1d2c2dd83bf0801 0x1f4c00b87dd0236) (w 0x1242200c7e1016a 0x206c36d804911c2 0x26a2024c11b066a 0x238449286990776))) (q (q (w 0x1824303860d013e 0x154219ac4f9141a 0x1aec358825d0c5a 0x27c24888051266) (w 0xcd40b280a9015a 0x1ed40be80dd0fa2 0x1f644dc814505ca 0x10043ed8433024a)) (q (w 0x1f8c08587e9034e 0x1f7408d80750faa 0x6d405a87d3002e 0x3763f087df09f2) (w 0x1b6c4c287b109b9 0x42e35b88e10d32 0x12441a980310dbd 0xb9419a80a70216)))) (q (q (q (w 0x26e40a287b50236 0x1f8c21981250fb2 0x1f7408d80750faa 0x6d405a87d3002e) (w 0x3742bb87e10fbe 0x128400d83268063 0x42e2c8891f0576 0x1f8c0d0852706f2)) (q (w 0x2d43e9811b0faa 0x5c3ee84f907da 0x24e45a54125836a 0x6c225852f1442) (w 0x283200dc5910942 0x1ed426d86df11b6 0x53c00d87e9034e 0x1f8c1f6812508a6))) (q (q (w 0x1f7408d81b50faa 0x13e405a87d3002e 0xc43ed874b0fbe 0x15dc4b0401b8fc2) (w 0x5c018843901ba 0x1d600d833300ea 0x149c19d811b0215 0x1f543f180750342)) (q (w 0x5c3ee811b036a 0x1f6c3a580b50fa6 0x6c19b87e10062 0x164415d401b8fbe) (w 0x1f443f487e10fb6 0x6c2bf857b0afa 0x1f7405a87d3036a 0x17450d4017802e))))) (q (q (q (q (w 0xc61e684e08037 0x119414281bd09c5 0x2d62c1896280eb 0x37620d8019180d) (w 0x118426c838d0b55 0x1d608a80748217 0x5a01dc3c30075 0x2a545e5412591a2)) (q (w 0x5f61508016829f 0x20ea0d0c38f1379 0x117c42341a78066 0x9761a28408836b) (w 0x259a150c141036d 0x20fa15dc5fb07fa 0x293c3bb43358142 0x152400b83170132))) (q (q (w 0x1674103820d11ce 0xcee2c182dd191e 0xd9c04c83d315e1 0x1f5c349871513ce) (w 0xbd40ad81d10d7a 0x81c00b834f191e 0x7462c182dd0b3a 0x181c33a87150ea5)) (q (w 0x29c5a7882d09f2 0xcec1a781d1047e 0x174429e849905ba 0x13c59041d18b06) (w 0xd16049882a8677 0x68c4ba82590675 0x76c51381810a36 0x5246a4817f0622)))) (q (q (q (w 0x1324694417f82ca 0x76e0f78bba8303 0x9661e8864f1879 0x7ec05881c11081) (w 0x1ef43df883b107e 0xc4625883b68383 0x33a219dc12d08e1 0x5a1bcc1751726)) (q (w 0x7fc64c424b8496 0xe3625a839883ff 0x5a1c7c8e31235 0x2cbc00b43b794ce) (w 0xfb65e180168787 0x1ae0b8806b03a9 0x2a320b8c6710599 0x4840f588e7149e))) (q (q (w 0x1174232876e859b 0x5c631a817087fb 0x3452200c09d0a01 0x1b12204cc5119b2) (w 0x264420d445f886a 0x12c662e809688e3 0x2a7226cc2830c7d 0x12dc69a44db886e)) (q (w 0x1dbc00187708a03 0x16ee050883a8aa3 0x285a2e8c0a1100d 0x29230bc71f089e) (w 0x6444685610ef6 0x3174372861111a6 0x46c26e86d9112e 0x328c2b3873e8033))))))) (q (q (q (q (q (q (w 0x14a422984ff0bde 0x285c34b895f0a46 0x19ec33e864d1122 0x1a8a052c0550292) (w 0x24c064841f077e 0x1c0428989da8acf 0x10ae02a842b014e 0x2a1201bc037002d)) (q (w 0x1544e44513873e 0x7e00f883a8c6b 0x19061c5885f1329 0x46c3c6840918a2) (w 0x123c614464980aa 0x19240c7447b88f6 0x1b9429185ef116a 0x19342f186990d02))) (q (q (w 0x1824306860f0c22 0x148a0c7c0550f1a 0x21ec202448f8c9a 0x22d447b888a8c93) (w 0x19761a88a6a8c9f 0x100a20bc49b082d 0x2f4232fc3ef0866 0x182c3b646638c92)) (q (w 0xafc10045cd8b9a 0x33c2ca863a8403 0xa3400e80b2819f 0x7ec11387ed035e) (w 0x23a429940b384fe 0x2524381818703b2 0x10f41c983b30cca 0x2c242d68bf90b96)))) (q (q (q (w 0xaec396873b0d82 0x7ec11387ed0b22 0x330c51a418784fe 0xfc451142bf9472) (w 0x61e16281868c77 0x199e0fd8149035d 0x61a338c96913a1 0x9bc61c41878b4e)) (q (w 0x1efa34dc45d103e 0xbc408146a18672 0x17413642f180da 0x327a071c2f101c6) (w 0x27c10146ad9266 0x1b1c33c87210c66 0xb140588ba10aca 0x2458a420387ca))) (q (q (w 0x1ac666d87cc8d5f 0xefc5cf8ca900e1 0x1ee43e687410402 0x2c411387ed0f92) (w 0x10143d78a9a8d67 0x1ac635887b88d7b 0x1b7640482850ee1 0x181a0b7c16f1095)) (q (w 0x27d406545f18be2 0x69c42647039352 0x12a61d984a8834f 0x127c1a5889b09fd) (w 0x1abe00786ae8e2b 0x62230dc61b09b9 0x1a8a0b1c0ad02c6 0x1cfe4d78723866e))))) (q (q (q (q (w 0x1efa3a1c4c118ed 0x2d243cc474b8142 0x24c3c68d3c8ecb 0x1540a4866702c6) (w 0x46c04e82270fda 0x1bb4396867082c7 0x9fc10b86510bf6 0x10fe21f8904842f)) (q (w 0x1da2333c41f0195 0x6942d646718902 0x79c2ed41a5850e 0x12d421a857b0bb2) (w 0x1db62c8899683cf 0x337a3c3c2c5124d 0x292a3c7ca0f021a 0x12f45bc47938afa))) (q (q (w 0x5c126820713b2 0x9023cac7830142 0x33b44eb805906f2 0x324c4ec80bf160a) (w 0x81c2bf878312b6 0x3b40104379823e 0x156409a81d50e82 0x2fa42df85bd089e)) (q (w 0x1e0c62682090432 0x82104c57d0b1a 0x279c6a042198bba 0x75419f45598e82) (w 0x8642ae80ed0b6a 0x8242cf85590bba 0x1e0c36a803b13be 0x1a7421084230692)))) (q (q (q (w 0xfc05d868f0dca 0xcfe5e980168413 0x26fc5ac8a850f7d 0x15f43c184c916de) (w 0x1d044f38bb68843 0xccc24584028847 0xdc41d383631996 0x1a940ff83eb05e6)) (q (w 0x325c2b9858f0b42 0x1b3c04c82bd0ec6 0x24b4128801703f6 0x1f1c39787c90f76) (w 0x8c40ce8b7283ff 0x1a7c15e82d715be 0x10dc2c587c30ab2 0x1be42838bb903fe))) (q (q (w 0x1b0c31988910d32 0x106c29e86c70d7e 0x1f345a7872f02d2 0x1f040288c49069e) (w 0x13e43e487bb0842 0x1e0c55887c70f8a 0x325a0ffc4990af6 0x1f040cf81d10aea)) (q (w 0x93c16e87c30866 0x7fc3db84db153a 0x15ec3e287c70932 0x12642ba819e83a3) (w 0x93c2bd85db192e 0x124c00b41ff85ba 0x16742a48207149e 0xb741c787c703fe)))))) (q (q (q (q (q (w 0x7fe2bd8783049e 0x1efc16bc0a1002d 0xa7e14f80168807 0x1e0c20d849916b1) (w 0x110c4678a4e8b3b 0x1b3c11982bd02b6 0x8ce0fa80b103f6 0x8cc00b8251057d)) (q (w 0x184433a87410256 0x1e0c2ce86c70c66 0x2c43e3834f0af6 0x19b2119c7c30f82) (w 0x2ac40e88bb1053a 0x2c42bd878304a2 0x5a14ec09b0f7e 0x1d8c14e82bf8132))) (q (q (w 0x1efa119c7c10466 0x944522829d8136 0x8cc2bd8099002e 0x8f6128823c8b3b) (w 0x1d2c21b81d10675 0x1d8c096823d002e 0x1e0c05882330b3a 0x7fc3e2412d8f82)) (q (w 0x10843e0812d0f6e 0x74619e8a84825b 0x94400b41ff8f06 0x10863c1833c8467) (w 0x22943df8b01143d 0x16763e785910142 0xf4c232811312c9 0x7d414987410ec6)))) (q (q (q (w 0x9bc2c8878311ce 0x297a089c12d0f9e 0x22ac293852f04f2 0x4bc08788a9114a) (w 0x1eec3e08a1f069e 0x119409687cf0b22 0x94415f42938f8e 0xa4c3e242bf904e)) (q (w 0x1d8c3e1829d057e 0xafe12882d68527 0x10cc3b180990265 0x1443e0857d13fa) (w 0x94420141338f9a 0x4ce09987bf03fe 0x75434c806d0ab1 0x7dc29e815b0d86))) (q (q (w 0xd3c09780b118c2 0x464502896483ff 0xb5e1f7874107a6 0x1a3a201c03d02ed) (w 0x131c06080bb0c92 0xb5c036810301fa 0x7fc3e083ef011a 0xc24527858b0b0e)) (q (w 0x169c3c1826f0226 0x1f1427d87c70b22 0x94400b812103f6 0x1f3c3e1824f0f6e) (w 0x2360998293025a 0x2ec58082110d19 0xa8c3e0857d07de 0x1edc2d382bd05aa))))) (q (q (q (q (w 0x69421f41038f9e 0x193445186a50dca 0x18243088337069a 0x19d45da825513b6) (w 0x279c47383d30232 0x40c221831b0e82 0x1e0c3e487bb014e 0x7ec3e284fb09f2)) (q (w 0x4842c887c70262 0x93c3db8251002e 0xa4c09687cf0f86 0x27a2081c08d0266) (w 0x19c24c807318da 0x3f408083d30232 0xc3c069874113ce 0x1e0c0eb88e703ea))) (q (q (w 0x169464340678242 0x10cc3cc84c107ee 0xa8c3e0857d07de 0x19c18d82bd05aa) (w 0x1edc090808d0206 0x1f3c2d3824f04a2 0x4cc14987c3025a 0xa4c3c1833d09f6)) (q (w 0x108414940678266 0x19c3df82bf0266 0x23621b871280cf 0x270a069ca731995) (w 0x2c7c665410184a2 0xbd46aa88a1126e 0x4043df8103886e 0x40c033410180ce)))) (q (q (q (w 0x19c0e887be80cf 0xba033c1010f06 0x2552080c4350436 0x160426288950782) (w 0x44e2658c4a8207 0x2f5a096c21f002d 0x15cc20341338996 0x13dc25c887883a3)) (q (w 0x12bc27841ff89ea 0x7fc1eb88791996 0x5ac21641ff926e 0x4193416b82d2) (w 0x8402b40019116 0xec36a805780fe 0x278450a868e8423 0x1fc48981048437))) (q (q (w 0xfe0348039007e 0xc1a034c7890379 0x4161c581e504ea 0x75c08f803f0421) (w 0x1b441818307057a 0x19c3dc811b020a 0x1d04232876308ba 0xf34332864507a6)) (q (w 0x114c3e484610f76 0x103c09389e6807f 0x1f3408487bb0162 0x21e41b541058f8e) (w 0x12f41778bdb0bb6 0x7961ed892a837b 0x1952108c6150c71 0x27141dd83710b26)))))))) (q (q (q (q (q (q (q (w 0x30e430486950dea 0x87e22e82e509f2 0xebc4e28685154d 0x94633d86090dea) (w 0x26a424885690f39 0x9d40b5825111c2 0x27c172821f0506 0x24243db87c50d42)) (q (w 0x17143e387c90f76 0x1d2c00b811b08ba 0x95603387b90f7e 0x1f9404f861d06fd) (w 0x1d7a149c8e11122 0x1954376826f0542 0x1840f9853b0d6e 0x2b1c570859307ce))) (q (q (w 0x19ac24c84ab199e 0xf4c3a082930db6 0x1a8427c82e50092 0x1f1c3c187c90f76) (w 0x11742e2857d081a 0xe1c3df874b0236 0x2e62024c0670f72 0x1243e240618992)) (q (w 0x12426489be8093 0xfbc1cd404986e6 0xafe3a5843303e7 0x14544e283af02d9) (w 0x182434a86f506ca 0x1a8414983910cf6 0x1f243dd87c509f2 0x19c3dc811b0f8e)))) (q (q (q (w 0x128c1b886230f7e 0x1174042849d1776 0x1f1c3e487bb0f7e 0x7cc03387b90236) (w 0x5b602487cf070e 0x224437b82fb118d 0x172c399873509ca 0x2514141827514be)) (q (w 0x7ce22e811b0b22 0xaf4131824d1069 0x1274251899503e6 0x10cc3df845d010a) (w 0xafc00b811b02da 0x1f243dd80490f9e 0x19c3dc87c70f9a 0x274a024c57d070e))) (q (q (w 0x1f3c44980451856 0x1f1c3c180b10116 0x19c3dc811b002e 0x9341bc416d8ec6) (w 0x17c0b687b70527 0xf2c1a789e90e82 0x1f1c45c84e10ec6 0x19c3dc811b002e)) (q (w 0xaac3db416d8f82 0x372155c0a70162 0x1b64308889718ba 0x2e7c3e4816d0dca) (w 0x1f1c00b83870556 0x1f0403387b90236 0x168c562830281bb 0x15ec03387b90d62))))) (q (q (q (q (w 0x103c08f89e682db 0x122c5d787c50456 0x15ec250878302da 0x46c3e382ab0f76) (w 0x126450f80670f72 0x1f0400b87cd01ba 0x281c359416d8092 0x2ebc136819d00ca)) (q (w 0x1f041c38783199e 0x19c3dc811b0092 0x287c24c848b0af6 0x5b412687b701ba) (w 0x19602480170f9a 0xaf464f819d1581 0x1943b186b1181e 0x19940b6824d0f6e))) (q (q (w 0x126450f849f0af6 0x46c1558b9f01ba 0x1ee43c187c90f76 0x12400b87c100ce) (w 0xd62032c7cd070e 0x2e7c06583bf18a6 0x225c2f4811b0556 0x5c03286790cfa)) (q (w 0x1ee43e687c90f76 0x1243e0838700ce 0x107c30040658f8e 0x106c4cd86a30b5e) (w 0xe1c3e487bb077e 0x21f206ecc53069e 0x1eec0b6c371013a 0xaca115c3870f92)))) (q (q (q (w 0x3741158883079a 0x19c3dc811b04fe 0x114c29340dd8f8e 0xafe24f80308567) (w 0xafc351816d0ccd 0x1cb439586110dc2 0x1f243dd8c5301ba 0x46c1a782b3070e)) (q (w 0x3763e380670f72 0xafc11585670195 0x1b1c44b86110db2 0x1eec1a782b301ba) (w 0x46c3e383870f92 0x1f3403280670f72 0x199a032c0490f82 0xb4420c86c70c22))) (q (q (w 0x234c04f8095180e 0x46c4e182ab173e 0x19c3dc87c90f76 0x11741f287c7070e) (w 0x1f0403287bf0f9a 0x27ac00b40498092 0x3760a287c480cb 0x1f320a2c1d712e5)) (q (w 0x46c3dc40dd81ba 0x27641cc416d80ce 0xc7a115c24d040e 0x332a15fc57d0186) (w 0x95216acbdb092e 0x26540f942558b16 0x98c56c80850946 0x1f1c22e87bb0f9e)))))) (q (q (q (q (q (w 0x21603387b90f92 0xb94128827502d5 0x1a8434d809f043e 0x954030819d0f8a) (w 0xafc3db80850b8a 0x1e0c3e487bb1386 0x15f403387b90f8e 0x5b406e87cd08ba)) (q (w 0x12fc1fc40858f7e 0x131c66540dd86fa 0x108a0f9c44502d7 0x1a3c0128029179a) (w 0x300c4df80a70176 0x5b426781f30f32 0x2c040af83330092 0x247c3e74085810a))) (q (q (w 0x87e56688e483e7 0x1f1c1a782ab08e1 0x95608d8251802e 0x126413f811b043d) (w 0x1f34227834f04aa 0x2143e080670f72 0x2baa12ac4990f8e 0xafe20285770d7a)) (q (w 0x1edc04584cb0f9d 0xfc466582bf049a 0x1f1c03387b9080a 0xaf416a42bf802e) (w 0x1edc04589b30f9e 0x1ee43e38589049a 0x10a16bc01700ce 0x86c01f80f501f2)))) (q (q (q (w 0x5cc14b861501ce 0x47c1bc8a410f6e 0x19c3dc87c70f06 0xf2c23287630932) (w 0x1a0c31986d905ae 0x279c3638897010e 0x1a8c022804d083e 0x118450c88930836)) (q (w 0xd3c63883bf08ca 0xaac5cf82bf04a2 0x1f243dd801702da 0xfe1fd84990f8e) (w 0xdc2021c5671125 0x31c404e82f309da 0x87c23080430156 0x9fc1a7811b0566))) (q (q (w 0x118402180c9009b 0xd3c08d82b3043e 0x12643e387c90f76 0xfc03387b904fe) (w 0x1f0402487cd04aa 0x44c57b403f810a 0x1efc03387b90f8e 0x1f0402487cd007e)) (q (w 0xd5c00c403f810a 0x2cc3db401988e2 0x151c2ed82bd05de 0x1ca466583a70d46) (w 0x19c3dc87c90f76 0x11743df846108a6 0x2502043c4650ec6 0x15a40d240c9995a))))) (q (q (q (q (w 0x225c32688a31102 0x2c12073c6790cf6 0x1bc1ec89a50042 0x75c0f08741023e) (w 0x248c0ce80e7060e 0x1f243dd83a70cca 0x1d8c23084530f06 0x1ee4064859108ca)) (q (w 0x268a073c7c700ce 0x13402189e7014e 0x98c0738ccb01aa 0x1f3c50f80c9057a) (w 0x1ee43e487bb010e 0x1d8c230845300ce 0x1f043e3834f08ca 0x1edc14989e68087))) (q (q (w 0x1f3c50f85191126 0x1f1c1a780670f72 0x30ac69d404d8f82 0x1144f383cb023e) (w 0xd3c3c188931432 0xef45828402810f 0x1dc03f805900ba 0xc1c15e81d70266)) (q (w 0x314c36386830606 0x1e0c3dd8045083e 0x1bc03387b90f8e 0x1de3e3834f13b6) (w 0x1734359822b0f6d 0x1ee43e687830e82 0x2143e0803f00ce 0x1fc08f807680ff)))) (q (q (q (w 0x1ca4665808709a2 0xaac1df86a3009a 0x1f243dd8043002e 0x1f0401f80490f8e) (w 0x1d8c2308453010a 0x1f3422e87bf08ca 0x9b4504807e8087 0x1341df89050372)) (q (w 0xa0c13a80170556 0x1eec021826f04fe 0x19c3dc87830f92 0x114c22780850f82) (w 0x1f34232876308c2 0x1a842fe404382da 0x127c1a781350f8a 0x1ee43e487bb13ee))) (q (q (w 0x1efc21d87c700ce 0x2ebc08f80e2809b 0x1efc4e1804d0e82 0x22c3e7857b0e52) (w 0x1f1c03387b90f06 0x177a026c7c101aa 0xbac5508a1f0b42 0x81c155851311a6)) (q (w 0x1e0c1f289c3049a 0x1efa03bc57f0f82 0x1343db80770c76 0x94413f859c809b) (w 0x1ee43948479143e 0x13421c87c100ce 0x2f6a026c4cf1996 0x247c3e78195057a))))))) (q (q (q (q (q (q (w 0x13403387b904fe 0x2143e0803f0092 0x1de0b687cd0086 0x1dc3db82ef17b5) (w 0x1ee413f891f0f9e 0x5b4024804d00ce 0x1f043e6803f0086 0x47c07f4077810a)) (q (w 0x88c3a081a90362 0x27bc3db857500e2 0x8ac2ea8baf057a 0x1eec2bd854717b6) (w 0x19c3dc87830f92 0x1c450f801880e3 0x13403b80170556 0x12403387b90f76))) (q (q (w 0x2143e0803f0f8e 0x660b680430f9a 0x2f6c2ea82bd0dd1 0x2ba450f857b0a8e) (w 0x1363e080670f72 0xd3c60e85650cf1 0x8ac2ec87b7057a 0x1f1c3c1857b0b42)) (q (w 0x332c0f980670f72 0x5c3e082ab009a 0x2cc44f8210809b 0x67433c85630b2a) (w 0x27bc60e898d0f6e 0x15ec16a82bd05de 0x1ee43e387830f92 0x1f0402681f300ce)))) (q (q (q (w 0x5b400c86b10ec6 0x124042803f0086 0x5a00cc0670f9a 0xbbc24b403f9492) (w 0x12615480168087 0x5a026c221002d 0x88c00b4071849a 0x1fe112801680ef)) (q (w 0x94a043c207002d 0x84c0ac408b8426 0x32610982b48167 0x5a073c2ad002d) (w 0x278c00b40f5923a 0x44e649801681f3 0x5a099c297002d 0x9a400b415992b6))) (q (q (w 0x5ce4ec801682db 0x5a0d2c97d002d 0x2a9400b41a992ba 0x23e04780168363) (w 0x5a0dcc81f002d 0x2e0400b41e19686 0x6360c6801683e7 0x5a103cbaf002d)) (q (w 0xe7c00b421196a2 0x87e49780168437 0x5a110c62f002d 0xc2c00b422384d6) (w 0x8ae60d8016844b 0x5a126cc2b002d 0x2fcc00b42519222 0x95667d801684a7))))) (q (q (q (q (w 0x5a134c21319b9 0x23ac00b426b99a2 0x9b613680168527 0x5a14bc823002d) (w 0xa4400b42a98882 0xaae2a780168523 0x1072156c909002d 0x84c07242b58426)) (q (w 0x84e4b5801681cb 0x5a15fc935002d 0x2a0c00b42d58b66 0x38e071801685af) (w 0x5a0b7c16f002d 0x8f400b42098412 0x172c254888a802f 0x3524426423d8b22))) (q (q (w 0x1c6441d8b530a56 0xbd450182330142 0x1eca172c84f0f82 0x213c3e086510bc6) (w 0x8cc63982f51406 0x148c1b0862885f7 0x5944268c73143a 0x213c3e081fb07a2)) (q (w 0x215417a8a0305f6 0x1c62172c23305ca 0xbee172879b067a 0xc264208003109d) (w 0xadc130831503a9 0x9d426c41d5832e 0x38c178813284c3 0x225c2f484b081c7)))) (q (q (q (w 0x248a15bc6790cfa 0x1a8c15b8c1d164a 0x115425081150cca 0x313c57d42b788c6) (w 0x113460e8b251246 0xade08a82b707c2 0x1a2a178c5610ef5 0x1164321430b83c6)) (q (w 0xc560918c66861f 0x1d642308453170d 0xc6e2c885af0b5a 0x15a18cc0030631) (w 0x50c5ff405787be 0x7ec13e828c863f 0x25bc4d0888684fb 0x15434385ed06a6))) (q (q (w 0x10240fe8342851b 0x7f604e8093051a 0x19ec46188a30635 0xe4c299428d8cf2) (w 0xc6e13f85af13a2 0x1cac34b86e10c81 0x18fc382831b0e4e 0xa34628840916c6)) (q (w 0x46c02a81fd0286 0x134a0fec27f0b22 0x302c2af428d82ca 0xc6e16282b90ac6) (w 0xc9e0b282c50571 0x4fa19bc27f1425 0x45460e8c51164a 0x291417d816e827f)))))) (q (q (q (q (q (w 0xb942bd87c1034e 0x29140d343439012 0x5be3e082e502de 0x5ba148c1290521) (w 0xfc4357416f85f6 0x24404b42e587e6 0x313c32b43578bd2 0x18342f1896e86b3)) (q (w 0x23c21b0c35905e6 0xdae46188970942 0xaaa1b9c0190f85 0x24dc66542ab80e2) (w 0x13040b543799142 0x131c500840482d7 0xdfe21983ef005e 0x10cc1f7839b02d5))) (q (q (w 0x1a0c0a2807a82d7 0xa401282090846 0x46c3e7815f0666 0x1a3c3db808b0f86) (w 0x100c23f88270206 0x1b5405380bb0186 0x300421489bf1602 0x1ee41bf803b02d6)) (q (w 0x15f421983ef00ce 0x79c076810080f7 0x1f3c05dc4b5099a 0x40603d80850f86) (w 0x43450785210f6d 0x113c08087cd0f72 0x2c0424086b10ec6 0x1ec03380850f86)))) (q (q (q (w 0xf6c172840480f7 0x21621b87ad09de 0x264156878f0f6d 0xf5c3b184f5024e) (w 0x21422788790902 0x40621b80670f72 0x40435884810109 0x1f12080c5a700ce)) (q (w 0x1f040de87b7020a 0x1f3c21b85a700f6 0x10dc08087cf03fe 0x3ac23f80848203) (w 0x1443e040858202 0x1f0c00c810180f6 0x14643e74085810a 0x21424c80670f72))) (q (q (w 0x1f3403d87c10f6e 0x1f0c04284bd0202 0x124a03dc1010032 0xab425d83790246) (w 0x1f0c21b808500f6 0xd6a03dc1010032 0x15f421a87930822 0x13bc3d28624810b)) (q (w 0x157a080c573084a 0x212081cb110376 0x9fc034408586fa 0x2dfc03040698756) (w 0x1e0c00c85811792 0x51603d874a820b 0xfc47d835f0f6d 0x2b840a280e70236))))) (q (q (q (q (w 0x249435c86e106c6 0x1bc437386ef0c22 0x1a843dd87c90a0a 0x1ee400c807b0f7e) (w 0x1f1c3e284f900ce 0x271447d8370828b 0x1bc437786110dc2 0x16f42ba807682d7)) (q (w 0x2b640b585f90a56 0xe9c3db82630236 0x39c1288ccb01f2 0x1efc3dd87c9031a) (w 0x19c3dc801900f6 0x4143e787c70f8a 0x51400cc0a10282 0x3392033c07b0f7e))) (q (q (w 0x19c34a88910032 0x1ec35087bf0f8e 0xc5406940198f8a 0x10d404284b70246) (w 0x322200cc0190f86 0xd941b18095083e 0x238434c86f907fe 0xf9418c86bf0d86)) (q (w 0x2752033c34f09f2 0x11441b886270172 0x1f3c2c884a5094e 0x317c62187b70f2a) (w 0xd3c0338ba1082a 0xc643dd87c90d42 0x1efc3e384f907ca 0x1f1400c87c100f6)))) (q (q (q (w 0x1ec00c84e906e6 0x1d8c03d829c8033 0x11fc68e40198032 0x2f3c28b40678252) (w 0x2e6033833480f7 0x29ea069c0a11081 0x1c9421a80a7057a 0x89c00c81c104ca)) (q (w 0x2e405088410252 0x2e34420406780ce 0xbec00c80510006 0x4160508c288173) (w 0x19c082414587b6 0x14dc18984f6820b 0x2340a281050906 0x2e421a8a3b08be))) (q (q (w 0x2e3400c406780ce 0x84c41d8841011b 0x8cc16b40b980ce 0x2e423f806702fa) (w 0x41603382128173 0x4143cd823305a9 0xe03380b90006 0x2e4205cc47f0e35)) (q (w 0x29dc45e839d078e 0x11fc02884371162 0x69c5c68308820b 0x182082c019020a) (w 0x17b420440618b02 0x14c23a4145813a 0x6ee1d087f082d7 0x6d61fe81b50ef9))))))))) (q (q (q (q (q (q (q (q (w 0x322c0f182670e9d 0x2e4137871f0c56 0x335421b847f00e2 0x202442681a700aa) (w 0x4143f985eb0032 0x25bc3798b3a8173 0x13e440e8227016e 0x24c04e884d109e)) (q (w 0x2e4425803718e6 0xdc639813d0fe6 0x213c42680b91096 0x18246578888827b) (w 0x6240c28a0d03be 0x2074428809d027a 0x31cc426811b109e 0x2e44258055006e))) (q (q (w 0x2741a28a10827b 0x14ac28186f10c5a 0x9bc138827b0b86 0x2643b8848d027a) (w 0x13e42dd8c7300aa 0x2074428884d006e 0x2e605c884b109e 0x1a0c316896f0289)) (q (w 0x2e605c8018827b 0x20242df856d02dd 0xa9c38c41858172 0x2e4404818502fa) (w 0x202438c817c830b 0x8ac0b7417d8172 0x20240be8719052e 0x12340d340b98172)))) (q (q (q (w 0x2e60c280190172 0x215a0b7c1e90d3d 0x54c55b417d8686 0x336066831882a7) (w 0x29041268aef04d9 0x6260d58918830b 0x6ae3718a270d4d 0x18fa0dec4c70e85)) (q (w 0xc0c18382c103be 0xe3a0e0cc511956 0x2e720f3c55705a6 0x25fa0f4c4cb10f6) (w 0x1a4464e41ff80e2 0x250a104c087025a 0x15fc089422b8236 0x99e08d875084c7))) (q (q (w 0x4cc0118af90481 0x4b4026805919da 0x1e7c67e857f02e6 0x45c13382630236) (w 0x15a099c109010e 0x15e03680bf038e 0xbac02b857f0481 0x21c10d4057810e)) (q (w 0x42409980571a1e 0x2914517801e80af 0x1d540ac87530282 0x45c061857f0e9e) (w 0x98c09980a700ae 0x1e602f807880af 0x5d205fc0bf04c5 0x4ce04382450362))))) (q (q (q (q (w 0xbd404381a50411 0x33542a841a58afe 0x30c09941a5834a 0x2fc2bf810d034a) (w 0x26ba02bc0570456 0x1c402b40bf98ba 0x4ce246847a80af 0x69625684b30709)) (q (w 0x13ca0d8c6951a4d 0x82636b83470866 0x1e2c4488bed1a1d 0x1c2c6938b8d0d2a) (w 0x824353832b0666 0x22fc32f42098032 0x1c4401b83fb0132 0x64104840d184a))) (q (q (w 0x98c02886d684c7 0x6340d2810084c7 0x26c00a8487043e 0x1c442be843508be) (w 0xc6436b80a1006e 0x1b2c00c82630d52 0x53e246814e8203 0x1b5a028c0510d95)) (q (w 0x404197805101ee 0x28435440518412 0x1c420d2c05101ef 0xf54388421f806e) (w 0xcbc1968019006e 0xdd436583810bee 0x1aa418c810106f6 0x10a028c1a500a2)))) (q (q (q (w 0x12dc0de40438b06 0x69608b82668203 0x3720dec2f90631 0xb845c140dd8b02) (w 0x99e170894e84c7 0x20a136c9590631 0x4ec0cd40838af6 0x86600382188337)) (q (w 0x173a138c51b059d 0x14744a4427b8a82 0xa7624f84ec852f 0x40a167c94b0631) (w 0x128467b4103837e 0xb562c38a52837f 0x262a16bc45d08b5 0x47c07142e18b22))) (q (q (w 0x7560c881d481c7 0x62172c1a3170d 0x1b0c37c869902f6 0x317c35f889119ca) (w 0x20bdc33907ca 0x9fc507400196aa 0xc4e104815e85f3 0x52195c0a10d52)) (q (w 0x10dc10487970132 0x2604127813a865b 0x1b8c05381210afe 0x1c2c1a781f70836) (w 0x93c0d5413b8942 0x110c18e826f0032 0x1c5c15e81f50256 0x1b6439c89e91116)))))) (q (q (q (q (q (w 0x5409d889712f6 0x1442c884a10512 0x4ae19586d70e16 0xdd419e849504b9) (w 0x10c0ad8c8f15fa 0x1b8c27e8731049e 0x6402a8b8d0d4e 0x1c2c09586cd0af6)) (q (w 0x1b5c02885a70d92 0x4ae19687110656 0xdc4657852d042d 0xacc3c68731053a) (w 0x24c1b0834f00aa 0x1a9c08d8149013a 0xcac36b86770642 0x144095832d0e22))) (q (q (w 0x3de07b80190e16 0x5ec095ca790dbd 0x15fc03886a70672 0x3dc5c686e3010e) (w 0x4ee00c870b069e 0x2e845838389180d 0x1aec36386e5019a 0x8044878095013e)) (q (w 0x46c0588b9f07ca 0x6ae046870a819b 0x249455c84a10385 0xaa44a88607079e) (w 0xacc14e832f12c2 0x824190811b0272 0x2914388808700a2 0x1c2c1a7857f0d4e)))) (q (q (q (w 0x4ec354807100aa 0x3dc0d586e30032 0x2b5c12b8a5e8273 0x4bc48f82b31156) (w 0xf0a0fbc34f0942 0x7dc366816d01de 0x11942bc858f14e2 0x5419783b7021e)) (q (w 0x4e436483ed14ca 0xc8400c86a709f2 0x21c385833100a2 0x3dc0388a450e22) (w 0x1aa40d586e30afe 0x28ec10f40158276 0x5407b86d700e2 0xc4c36b41398032))) (q (q (w 0x34438b413b802a 0x1b2421a8109022e 0x6401b87110426 0x34607b80150dae) (w 0x1b7c1a484350ab5 0x1c4409d86a90672 0x3dc00a86d7006e 0x4e437181650d4e)) (q (w 0x17ca0b6c0190e16 0x182417b81e305ae 0x32c5da822d13e6 0x1b7c1a680d102da) (w 0x15409d86a90672 0x59438882130d92 0x1a9c09c86e3006e 0x1c2c00a86d70032))))) (q (q (q (q (w 0x3dc02886770642 0x3cc0248062802b 0x231a024c0ed13de 0x2400a40518a7e) (w 0x214004c013001e 0x4e21a839714e6 0x20ea031c43509cd 0x2f040bf40d1896e)) (q (w 0x142c28680b481db 0x3ce2648798816b 0x1fd442c82650031 0x3cc053885b0186) (w 0x2f440248bda81ef 0x122c63b80f30f3e 0x3741f780f7080a 0x3ce5688b128093))) (q (q (w 0x5207bc2331259 0x562062ca5b018a 0x22c483402b8056 0x1e61ee80788273) (w 0x4ee1f7800517a1 0x2c4a079c3ef01e5 0x15f41f78ad30072 0x960128a2a8073)) (q (w 0x137c12181cd02e9 0x1aaa05ec20f017a 0x160c173416d8712 0x2e3c64f85248357) (w 0x150455e41cd83be 0x53428141f7858e 0xa1c2978a470a5e 0x6ac593819a829b)))) (q (q (q (w 0xc5c13188e703e2 0xa45b6419b85ba 0x2d4c246814f0bce 0x2643bf814f854e) (w 0x7c605088468357 0x8264398b8d0ffd 0x22107c3d70011 0x29cc0044217926e)) (q (w 0x4a410fc2291142 0x10c410f42298862 0xfac04e8b46843f 0x12ec004422d9102) (w 0x95e49b82439142 0x97649b824309e9 0x176c2b98c0d0f4d 0x21da131c5810bb2))) (q (q (w 0x3240db42d7959e 0x6de0f280088193 0xb765d984970011 0x44003800d0029) (w 0xb8c2648262800f 0x461ed8008801b 0x38e26180d501c5 0x1fac3348b590ecd)) (q (w 0xf42173c5810b8a 0x11cc0db42f783f6 0x6de25a858116fa 0x2f52189c27f1275) (w 0x9fc15d431d8a7a 0x15427f822c8577 0xc8623b8008845b 0xf6020803d085d))))))) (q (q (q (q (q (q (w 0xd6c083800b01b1 0x2f7a01dc03b06ba 0xf6400440418b42 0x37c2cd800881b3) (w 0x1b422480fd098e 0x30c14d82af05d6 0x37e0038971023e 0x1bc00d84c71359)) (q (w 0x1c08f80c307b2 0x13540e083708037 0x9c2083c49d079e 0x17d20e0c3d10a52) (w 0x1b9437e873b16d6 0x1c2648d328537 0x193c04e81da855f 0x76e08d82c50f0e))) (q (q (w 0x7bc30c8613019d 0x2a400e8169113e 0x249c0d783370cf2 0x7613f81fb184e) (w 0x34fa054c1430f19 0x17643238573007a 0x15f417780c317b6 0x6ec0b1883e807b)) (q (w 0x210c42485e1007a 0x113c58085a708ba 0x4f437e8b3a819f 0x2745068093016e) (w 0x5240d7c4f9031e 0x206406781db03fa 0x103458088411086 0x113c00c845d08c2)))) (q (q (q (w 0x1a0c0a240cf8236 0x113c58080d283b7 0x211c15788488657 0x37c3a642af9602) (w 0x14ac24e85c313d2 0xa6c4348cd308de 0x4f43f886e50de2 0x113c08d809301da)) (q (w 0x211c40c884301b6 0x2c0415784f90292 0x113c580883f089e 0x33e00c80cf0656) (w 0x33c2278b011905 0xf6264803c819f 0x216a067c0a1019d 0xf6c1d440db872a))) (q (q (w 0x10d403180850012 0x42195cb01107a 0x2c05e4011810a 0x344277400b8afa) (w 0x18c042800907b6 0x2c0441e8435081a 0x13bc3d68010817b 0x2f2008c435096a)) (q (w 0x2f6067844f0142 0x21400483db0789 0x340c004406380c6 0x33e25b8123062a) (w 0x79436284e70011 0x7964fe880681a3 0x2052196c44f1601 0x9a2197c80b08ba))))) (q (q (q (q (w 0x1fc2134c1f108ba 0xcc6420883f0e4a 0x201a19bc0a11079 0xa9c6424343865e) (w 0x1fc412782d9062e 0x7ac420883f02fe 0xa9c12781e685b3 0x28416c41e7800e)) (q (w 0x2f42e88aa30032 0xa9e003844f1602 0x5fc0dd824f0679 0x210441e81b5107e) (w 0x6413480070686 0x2f42278b01054e 0x169c05082ae84d3 0x2c041a142a7889e))) (q (q (w 0x29a442442af889e 0xb643e581b485b3 0xd4c20041b5800e 0xcb40da42d9869a) (w 0x9a405e82a7055e 0x2f45808336817b 0x235c3ac40bd889e 0x1c3e541b5879a)) (q (w 0x2f421a806284d3 0x11e40044063889e 0xa1c31c40bd8916 0xf3c5dd427784ee) (w 0x26bc13b88a512ca 0x16440fd81310f3a 0x137403484e28263 0x184445186810dca)))) (q (q (q (w 0x41a034c6090c1e 0x229439683cd0d06 0x9fc2c886c112ca 0x9de2628bf4820f) (w 0xf4c4d7803506cd 0x28742d88b210c72 0x1a6429185ef1916 0x1824306864d0bc6)) (q (w 0x3ea01ac14900aa 0xb7a07dc585096e 0x1c0924287800e 0xa9e0038a4e824b) (w 0x29fa157c007076d 0x1c0d442df800e 0xcb6003833e8353 0x81a19fc0070785))) (q (q (w 0x1c10d4207800e 0xd1600388e68437 0x9321a3c007147d 0x1c135424d800e) (w 0xb4e00382d284d7 0x34921a6c00719d9 0x1c4d2435b800e 0x816003820486bb)) (q (w 0xaaa041c0070105 0x1c15f42ab800e 0xd7e0038ab0857f 0x26021b0c0071a61) (w 0x1c19e4363800e 0xb3600382cc867b 0x1821b2c0070719 0x1c00b4061800e)))))) (q (q (q (q (q (w 0x8860038220802f 0x622148c0070521 0x1c0b74189800e 0x616003818482df) (w 0x66a1b3c0071331 0x1c062419b800e 0x38e00380e2818b 0x60a003c00705cd)) (q (w 0x1e12081c1610206 0x60e162827f0576 0xaee40a824f0ffd 0x21ac13280a70ec9) (w 0x1dd2173c7ff10e6 0x352c0af4373867a 0x26fc58081d300de 0x26dc3aa41d3851e))) (q (q (w 0x9401480a7179a 0x57c580803517d6 0x274049866317a2 0x21946ab89fd10e6) (w 0x1fb4267857d10de 0xa3e21983ef044e 0xdd643589fd0ec1 0x89c0bf81ab05cd)) (q (w 0x1d4a173c01906ea 0x940148119179a 0x2f440af8b010262 0x2743ba80930cc6) (w 0x133c433886d0132 0x10cc1f782270fda 0xa645df41318b4e 0xb9c098814900aa)))) (q (q (q (w 0x4c600c8063051e 0xcd405080ed1091 0x64098828f81a6 0x2a744fe82b08263) (w 0x26dc3a242998866 0x9401480a7179a 0x57c580803517d6 0x274049866317a2)) (q (w 0xa6415d80990ece 0x2a7441387ed0fee 0x15f403183ef0866 0x4c411c84cf0032) (w 0xcf46424025881a 0x9405087f1049e 0x5fc43140258262 0x8a442d87f510b2))) (q (q (w 0x3ea014c433153a 0x28421a87f1049e 0x94014828f066e 0xe403c40258032) (w 0x30b43a38ad303a6 0x133c2be81090232 0x1d1a014c43307de 0x10ac1e986630036)) (q (w 0x1fac64081e50052 0x205c2be880d01da 0xfec0128019101e 0x942e8843307de) (w 0x2643388b008053 0x94014880b0ba2 0x94219800c804b 0x168401d842e8053))))) (q (q (q (q (w 0x60417181930ae6 0x1842648b6f001a 0x36053857d04d2 0x3600682650669) (w 0xf400380a30fe1 0xd605087f0800f 0xa4069800d000d 0x1e82003c0250032)) (q (w 0x2f7c41382770476 0x10cc41380dd0116 0x1c2e8800d87de 0x41c4394007804a) (w 0x23e2012c82910ea 0xc9419488a50b8e 0x41c2c889450d82 0x46c06981f104fe))) (q (q (w 0x46c17c81f08053 0x4ec06180f28073 0xbd42be81390077 0xcc203cc0070866) (w 0x28e01a82c50142 0x37c00d81330b85 0x4d4669874d0a56 0x52409e86e50de2)) (q (w 0x2846428093107e 0x28440c401b8236 0x28c15a80d30036 0x1c03c80630032) (w 0xe411c80288037 0x1c00c840d0036 0x212200dc07900c6 0x1e400d80298142)))) (q (q (q (w 0xe606d8d568037 0x2643c089fd0ee5 0x216c29087f880f3 0x22c52287f48147) (w 0x376290885881b7 0x24c4f68be11055 0x13e450e88130a46 0x28c06d80dd0292)) (q (w 0x8e431685fb0dd6 0x1b040c1872d0e4e 0x15403c844704fe 0xbd42be8063081a) (w 0x1e600d80070032 0x27341fd84810655 0x1e600d807910c6 0x28404c85010edd))) (q (q (w 0x1d32051c337086a 0xcdc21a80a10f46 0x1b04396868301ae 0xa4051844704fe) (w 0x18c00c801b00f2 0xbd4006401b800e 0x19ec4518788801b 0x327c45a8983003a)) (q (w 0x9fc04c80930bda 0x1e744218847013a 0x18200ec11b03f6 0xd4050801d033a) (w 0x311c198401d8fda 0x6c00c800d0142 0xa600d803d000e 0xa4069803d0039)))))))) (q (q (q (q (q (q (w 0x18c003801b001a 0x12141d180c8803b 0x1554002800f0166 0x22bc16a854d0a8e) (w 0x8ec4608a970ae6 0x16340db808b06ca 0x21400884b504c6 0x3400e8337086a)) (q (w 0x6c00382f50afa 0x1fe40c38872800f 0x3e67086be801b 0x230c44588ed02e1) (w 0x854651401b894a 0xefc200401d8c5a 0x22144f4402998e2 0x42c11640638cea))) (q (q (w 0x228c44b86990dca 0x1824303860d0c22 0xdac117829680f3 0x28e303844d1186) (w 0x1002059c5231055 0x76c36340c9879e 0x254c05580c90ffa 0xd3c2508c711126)) (q (w 0x37608d8055053a 0x1a206fc2051191 0x46c50689db09a2 0x68c31f40ed80aa) (w 0x7dc5b18307156a 0x230c34086c10b5a 0x1824303860f1146 0xc5416e40f38b22)))) (q (q (q (w 0x16b207dc58305de 0x41e2c886c10a72 0x2334693836d0a85 0x1a5c1a08a2908da) (w 0xf240a185311186 0x1db433c867b0cfa 0x1b4c5c784091246 0x195c2f687070d12)) (q (w 0x28404e80930bca 0x31c459182c70582 0x26da098c59104fe 0x70209ac0d70c16) (w 0x192c36c85ad0216 0x118412c410b8e42 0x106c1d8829711e6 0x42c44b836b082e))) (q (q (w 0x164416d82cb0592 0x25342e4410b83f6 0x2dbc05e82cc8273 0xf4c53e413b9606) (w 0xbc4472405380a6 0x37a0a1c11508ca 0x12f407d40df891a 0x5c605887f881f7)) (q (w 0x105a0bfc0b910a9 0xf3c4a84181912e 0xd64650418388c2 0x61e02a8a7d0566) (w 0x64e00382fb1011 0x67640784db0ff1 0x6d20d1c8a3020d 0x20740fe41b58946))))) (q (q (q (q (w 0x5fc00c884f10a2 0x6ba0dbc193000e 0xa3408d8851103a 0x6442781b70292) (w 0x6be0c9800702fe 0x5fc42881631099 0x6de00381930032 0x59c4b78c190c51)) (q (w 0x13e40c78a0d016e 0x114c16c884d0292 0x6dc08d809d08c2 0x213c40e88510126) (w 0x1c0bf80190326 0x16c29d80e48383 0xb41ee805f0dae 0x47c05b8009017a))) (q (q (w 0x10c177884517b6 0x1c3f980b9103a 0x1a408e8a0d0e9e 0x1dc40db80930382) (w 0x6bc42b809d0132 0x6441d881d0236 0x5fc0c9827f05ea 0x49c12e402d800e)) (q (w 0x19ec06b874f07be 0x9fc21b884d0c2e 0x212c00c819302fe 0xb6003883b005a) (w 0x1c02dc1a70031 0x13c2016c02d07f6 0x1da4683848104ae 0x2de15e870c80d3)))) (q (q (q (w 0x6543bb826f1661 0x46c4f280b704fa 0x21cc184887518ea 0xb4058800710b6) (w 0x2f8c099835a816f 0xc8206bc57b1a9a 0x15ec29a83610a8e 0xf1c10b411d93ca)) (q (w 0xac424081230622 0x27432d86068267 0x1fb400c8171141a 0xac20c9c02d0942) (w 0x2e343f587f1029e 0x6418c82090326 0x1e40c34195805a 0x2e341a781b50ff6))) (q (q (w 0x640ca85910326 0x64e01684a10fda 0xc24407814f1821 0x1ef40a78766832b) (w 0x43c0ca8b8d0fd6 0x42c0fa8988829f 0x1fe40b887550546 0x42425087ed101e)) (q (w 0x64c0a782090232 0x42e00c802d000e 0xf2c26b86610ab9 0x1b0c451869916be) (w 0x135c2d741958d7e 0x654063841a834f 0x4bc3f58b710a7a 0x16440858b8d069e)))))) (q (q (q (q (w 0x64c08c814f0412 0xb42508019000e 0x203c03387f88217 0x1c4c66a406790b6) (w 0x1fac3fa87bd086e 0xb40038067171a 0x90c19d40678032 0x33143bb8437126e)) (q (w 0x203c05080991082 0x6be085819390b6 0xf2c21b8cf909e9 0x224c4ed87f10932) (w 0x1fd41a780550142 0x296400441b7971a 0x10dc49b88a10486 0x6dc4d880350383))) (q (q (w 0xb400c8b8d0fea 0x74e08481c0836f 0x1fac3fa81b7006a 0xb400c81af171a) (w 0x1fec06e410b8216 0x6be3f681c90ff2 0x42c0d780390019 0x4ca006c02d0032)) (q (w 0x10dc522856d0ade 0x6bc0068b8d0fea 0x6408582f50116 0x345c68035005a) (w 0x472006c02d0032 0x219201cc9e51512 0x227c17b80e911fa 0x6430486070c9a)))) (q (q (q (w 0x34016817110de 0x1f2074c7f903f6 0xa9c004806d00be 0x2c645b782e3092e) (w 0x28343aa810903ea 0x2643bb80e919e2 0x28442080390412 0x21d463a87f902e2)) (q (w 0xb40068019101e 0x2a1c2c588ba8073 0x48405e813b054e 0x2dbc2bd80990ece) (w 0x640068b8d1002 0x25ec116407d805a 0x1d9a074c6fb133e 0x1f404c810b867a))) (w 0xd40168019171a 0xb401c8b8d0fd6 0x1f60c980398032 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,63473212974262819592171896764212158508),(1,139103321989175),(3,1761333),(4,14631420108),(5,118209849516179),(6,12214853685),(7,1544833086666850386),(8,140202833838295),(9,123709958054048),(10,9798992004),(11,140200685862964),(12,40),(13,68623971457932995414067006956781355052),(14,1950092177313234985),(15,117661972750420),(16,7674638256168252850309),(18,42208100295865318701626217396850466848),(20,17614238570641620954675165954138439702),(21,968391030155026484),(22,704565),(23,122060220833990),(24,1585320401457242144),(25,963825851366547497),(26,116560446799925),(27,53332085735465),(28,100062068211765),(29,1108004270019092663),(30,17114521783),(31,12617965620),(32,9408969999859893027022),(33,17114554551),(36,77077286114673363074130016),(37,31133566412661804285370376),(38,101167016476724),(40,13208440770560342483014),(41,31133418946813197382058001),(43,100609676443681),(45,14363033686),(48,17114521772),(49,53332622360593),(50,104465886789684),(51,1139510767725838389),(52,8302007727799684038684),(53,71938096854073946101915783),(56,12416639028),(58,63145470000283397004500115044417675293),(59,103366039732276),(60,382498152081285418310598419891666681241641),(61,886432171481282662989432143895),(62,100062403756085),(63,103366442385460),(64,7563957791726800871560),(65,140204712665272),(66,15101288663),(67,12282388532),(68,37782510824066178904817669),(69,105565532897333),(70,6912925751),(71,118208037281844),(75,983009019209995691255138590738),(81,382498484449121688016560358702853910691862),(82,6510962998310963556624934250127401),(84,37782510824070577220034568),(89,3434484919371536628791648815598911308928532484),(90,7261734054629727131314445970366503),(91,67704495036428241840037941),(92,16980295766),(93,140202833797333),(94,121510330744989),(95,119998505593084561080762372),(98,4990007617582904154594447344156804),(100,262472608100405040759020363782),(102,20771337624602265345217226194257633321),(103,1013430877068910749),(104,9335065933273747882199),(105,14227914805),(107,140204712370260),(108,119860794851473),(109,74356797084066284969574453),(110,2576128494085509559736036256817193),(111,1148557007496077469),(112,547235391754325861582085693575),(113,1148538312039997492),(114,623988277804234894565610455093),(115,139100905775156),(116,59651256501311054885917012436271407145),(117,16913277052),(118,2535541389538651224057812168810518),(121,382498484449131593350447798069839689908256),(122,1139511873076699188),(123,140202229637172),(124,103366375276596),(125,140202833535133),(127,932341890627543180),(128,122609976574048),(129,945894399795930544750801002504),(130,139103322161207),(131,517250301749823222766139517874676651491356),(133,869295895366516764),(136,11806479192864413949969),(137,1107986675685048372),(146,106115557081140),(149,40877493286893090377056286243213877271),(150,103366442500148),(151,4686036005155699957847),(152,1416267478904373326950359631444120035408478236),(154,3578961117263532572689),(155,140202833797304),(156,38387896273766103323918406),(157,9408798850427991097501),(158,589390163151688957842891360368228628168722),(159,3568292112821534100119627774984186879459794973),(161,37782510954693659789369373),(162,53171695959879536681135826276752441350),(166,4612235513113841410093),(167,626462344124803541586986475553),(168,732948758531360015135107252228),(169,11474338738489728098345),(170,139649050722388),(171,11544076420),(172,12282265652),(175,14430150852),(177,309517050082244044188914458665),(181,2398355975301677449233),(182,262472305868950137101928120336),(183,869299194170900625),(185,101167016550452),(186,11678310534),(187,12215181446),(189,463926292795531286),(190,117656200593472),(191,14362312790),(192,1860039978525581334),(193,4612122909927138394120),(194,77076695566629534834950196),(195,25577672594162548585060960433873730030052781137952),(196,9408839382824771846304),(197,29319919527907518755242016),(198,139101979516980),(199,382498151756754483437246281128715907047460),(202,6957455806708571094979355800313889),(204,869295895434494097),(205,9408947469215694520503),(206,1013427020992348214),(207,4989943235330579381096770515484759),(208,1711436586065436741),(209,567612092054122115358718959774578346786844),(210,123154966519841),(211,114852565098900685274447905),(212,139100905914420),(213,9372085517261118357557),(214,628940642424331268322118254734),(216,1873554075673985065),(218,4686022490508124348448),(220,1032498819066385770107799896116),(221,9298113876332685008950),(222,4685909891720541683777),(223,15827878430676097884245),(224,15101239456),(225,7261414630130764430353781572075586),(229,1010197459362780702218998349890),(230,1000349247404609903721594560550),(232,138003206545604),(233,15101239329),(234,5172638442649035714316601402818702),(238,980563370873363775201135149088),(240,139101174423604),(243,9335160507764598825117),(244,77077249207642526774820997),(247,1787965339640979460),(249,140204712501300),(255,1148541614333288500),(256,4611978784842451255318),(257,2576175536713327825010979882065961),(259,9408947485158680010804),(260,1135007169977704489),(261,106113677426704),(263,123709689569484),(264,1139531664621600820),(265,123709488111668),(268,7674683292164526555269),(269,828760199649271860),(270,16980386005),(271,123709488275616),(272,106115221299252),(273,104465886666804),(274,869299743725330484),(277,123155771826209),(281,12953526324),(283,10469818453),(286,63473212974266446591045718230008610878),(287,855785096552431766),(291,3579091724401505501201),(293,106115288719412),(294,1148515222295814196),(296,139102919041076),(297,139102516387892),(298,8265010607926125445172),(301,38386863053417298511839264),(303,1824005683545653271),(304,15089999660526313381934),(305,1148539965267435710),(307,1148555360443310255),(309,1148557008100360244),(310,1878068120661958733),(312,4021840609816753848364),(317,4686022490508392587311),(323,12953575596),(324,4612235510914549719069),(328,123708011642932),(329,77075810226458299862515735),(331,33551455035463848864268334),(333,15938558893469087686688),(334,436896997912608776),(335,106115556941876),(336,8707709976289488240677),(340,84633883999871247568863240),(341,140204712583220),(342,14497013812),(343,106115154313268),(345,4612122917624860950560),(347,21103644608692004916113431088352010269),(348,38387896273771049448300582),(351,106115154427956),(353,11806208971389616332832),(359,4685864854624353656887),(360,119687567288493311217205314),(361,106115691372716),(363,1711506409751666741),(366,1148553160010858686),(367,106115490054289),(368,115464222261430136812830767),(370,269902968788186869195566759985),(372,2924897),(377,1842008532686258180),(389,314467902216666116629509316616),(391,1416267479735343670697610428981491993435193373),(393,37783433282878050243330084),(396,8322211925),(397,4685968447310448222246),(398,140202832945215),(399,10920963413135516311560),(400,1139532216055480524),(403,38387896273771049649627177),(406,140204712845364),(407,9298167925025503092800),(414,12953518237),(415,1148539963723669556),(417,9298167936027263213632),(418,12953534641),(419,1139516820946346144),(422,12819292332),(427,127254089621083700238483485),(429,139102986289309),(430,8191178622027387027601),(431,140204242903217),(433,106115154313373),(435,17114456236),(436,106115154460695),(439,9076811516241478590662),(440,15053020595190753755202),(441,106115220930588),(443,1144037465621446861),(449,846779545021554828),(466,8117504253867792375965),(479,436896997912608790),(484,37783433323410446352719904),(496,11843381705806361255968),(506,2398292924906894180369),(516,1000352270494106844472881258528),(517,14130777953351474946080),(519,2555893126203498307715122633818120),(521,108202661326193491427246103),(531,999917878962077846),(534,32039670463549668084514822),(547,16912449632),(549,63473212966837899587181743815665393708),(552,4612235513112969232461),(583,1878069768050090020),(584,841831266642862133021472489478),(621,123709353894071),(638,106115690905654),(639,1477234009930588168),(643,1603350193599430733),(648,4686035998007800373303),(652,4686035996358532931639),(660,11363649245956354228265),(674,1648386740299874350),(687,1612356293946564646),(690,15237402456538739040278),(693,1927607717301207090),(696,999917878962077875),(716,3948067158065498464297),(731,2150098843603716459575852614696964),(732,13209409044479287631951),(736,1477288986585784361),(745,1616826354777866278),(749,140203706269886),(753,3481897),(754,216058464477190),(757,139103321989303),(758,1823994134176776196),(760,10367642178258853093398),(761,15385147558010427047996),(765,3547445),(767,3481873),(769,869298094524833937),(770,906280312266797301755026128942),(775,3514649),(776,3547417),(781,38387453493361539474243616),(783,3350821),(784,49183504813245866964854251157456994308),(790,3547433),(792,1639370194458083389),(793,3547447),(794,184668477859299350),(795,262462330902642123870004674578),(796,1783483730447679532),(798,1819512527466643500),(799,1842030525603495980),(809,255046176052570540550318596104),(810,37783433323425292444385340),(814,262470492369558265114888036418),(818,14942340130748496445506),(823,292768063391186961),(825,37783433354935644885319712),(833,3547457),(840,1135012671898640540),(843,3449161),(844,3481929),(849,14610298737421724516418),(853,262472305868950137102397882384),(854,262468980437430415492324360198),(858,735403486688466248008510922790),(874,14027382918),(878,7896071240446439505981),(879,3800484181234002763814),(880,3514721),(891,3449191),(892,3481959),(895,140202833780893),(896,3579091732647842676758),(897,30528771529029999669723144),(906,436896997912526856),(910,1130507972356915223),(913,119687567306504960343580738),(919,56630687752199),(920,31133566489221897969254408),(927,2150185509078721655943252760641540),(944,10469802037),(957,4612235510914549817373),(960,139103322169557),(968,139646433140805),(980,1603411766250586148),(981,140202833797303),(990,1139528367697477686),(1010,1531292599561445461),(1014,1491011),(1015,114859759342613973703311405),(1022,1540300898462031959),(1033,10920927390935567114248),(1043,14430150840),(1047,74356981659611562916855958),(1048,15237506057473788264470),(1058,117110270566547),(1065,13134536697925339521029),(1071,12987985061900783452168),(1086,1842020080779714564),(1091,99143871148965503038455812),(1093,1720444885033271358),(1095,1139532766214004893),(1096,3416421),(1097,3468379737510031573000),(1099,3383639),(1100,2810185),(1102,3800452665382459850760),(1103,3383607),(1105,3416445),(1106,37783433305411993916112928),(1107,38387896273767753061204000),(1109,37783433323428041827393568),(1110,123709488275613),(1111,140203706269907),(1112,139102919524565),(1113,1265563178176782358),(1116,1585335794821480477),(1121,3383679),(1125,3800484194429753286741),(1129,29319919527919614859411478),(1134,1878056576125411364),(1135,1148519072331612310),(1136,3416405),(1142,1720444885033271343),(1146,14093884496543291547703),(1152,135798142197801),(1154,262470492037476332793191841836),(1157,1013431976379171014),(1158,3449175),(1162,1139529467276443805),(1167,38388006895682650913603616),(1168,9335065933273479422112),(1169,14905541226988472623148),(1170,3383655),(1172,13208364209366676987945),(1177,222656809418758),(1182,314474552304843223513463930918),(1183,11437553318590417354790),(1184,1855518784765788192),(1187,4685936919365754150934),(1195,38387896201690914952200230),(1208,139102919516317),(1211,13134536697924198768681),(1213,3514711),(1215,140202833780920),(1217,29319919527907518889558048),(1218,180324605132841),(1219,13208332683068834242601),(1225,463918595073040422),(1226,122408425186410819356295234),(1230,3121433),(1231,3514697),(1237,123709689569380),(1239,1787965337157812228),(1240,7121262956101197553687),(1242,139102583947364),(1245,100061262946358),(1247,122060220833998),(1251,10469802069),(1256,14020088513050138124341),(1258,1012738319093439253098075930628),(1261,360326455244275720),(1266,140204712829133),(1270,1603336999258103813),(1273,2287643984012358369288),(1279,115465033918169381509677135),(1286,153934379614230),(1287,38388006873149807557795872),(1305,162730942472230),(1307,100066027806774),(1309,15101255864),(1310,8302030241949530955840),(1313,1724939137335443543),(1314,135255031455928),(1318,2810153),(1320,1148555360443572414),(1323,9076667380160534036646),(1326,3984951637364395507720),(1327,314470321470415540720478142508),(1329,3210102802482377187336),(1335,1013428677844271264),(1342,31133418946813199999303688),(1344,8781474434586324025489),(1352,117661972086867),(1356,1477234008655208465),(1360,9076874545743393079471),(1364,3579060206900091207688),(1365,1612345298226176038),(1366,1603411766384828484),(1367,1585335794821341216),(1369,1143983580423577641),(1373,869295895434543127),(1375,9297978754048064987190),(1377,1134992874849968189),(1381,1135030266232430748),(1387,38388006895683750760792096),(1393,12987079838376621506589),(1402,13208332683067693391913),(1405,222655534047238),(1407,1477236208819634217),(1408,14765711573),(1415,1711436584052072507),(1425,38387896201692564689485856),(1436,1878069770868924493),(1447,33249260510085932839911446),(1450,210015244607582),(1454,869299194036617249),(1455,180325276237865),(1457,11806488233050628382752),(1478,56630687752233),(1479,14905446628855839596585),(1485,19647332181198188725927944),(1487,4612122917624860639254),(1490,14905446623357811671084),(1492,140202632265903),(1493,38387453479834795660148768),(1494,1013431976714305681),(1500,180326685523973),(1503,31133566403654604560826376),(1511,999917878961037335),(1517,17114456254),(1523,139104999669933),(1525,9076770979996205965462),(1528,309521885785499986357414895657),(1531,1612420065151172678),(1532,14093884498192558989367),(1537,122060220833927),(1544,85768752865313),(1546,1148541614534819985),(1563,38388006954232195318456352),(1570,1585320400316006429),(1575,1261055727171272711),(1576,11806488200064071442464),(1577,188023401275411),(1580,1612349146651205719),(1591,2576128491667288936085707345477676),(1592,51682885238791),(1594,16576921702),(1599,124833028351988749761298454),(1600,105563585773621),(1604,119688268305299409180672066),(1606,1139532208471277596),(1613,3800484193329906098217),(1615,14905446628856175190060),(1622,15237582618667923464254),(1623,2150190453584401461496005454520324),(1627,119688342114800850189107244),(1639,17114579119),(1642,139103322153144),(1644,14905446628856040955950),(1649,14905446628856040898589),(1650,1603338098971279396),(1657,188022797295683),(1662,1008906931979452512),(1664,2535563671855522725969493179777047),(1667,1013415480079679516),(1672,1540300898059345987),(1673,123155772080213),(1675,105563585945664),(1676,21103644603738430964414112925221240876),(1683,1477237308465381417),(1686,123705863487516),(1695,1130507972356915350),(1699,6493961058811382956168),(1703,139101106339892),(1704,15385435793333240111145),(1707,10469818421),(1709,32038969482772916761501702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fdc20789b10381 0xd43fa87ed03a6 0x82403e8b8d0fd6 0x34016803900ce) (w 0x219201cc01900aa 0x21bc3fc80b702c6 0x133c00c8039001a 0x1654230831280cf)) (q (w 0xacc31e8caf06e2 0x35c10480a9053a 0x5840b382f30bda 0x1cc4049809d0ece) (w 0x1fdc1fd81490132 0xd3c3fd8801006a 0x1fb408d8067171a 0xe402a802d001a))) (q (q (w 0x291406940678032 0xd203ecc7510b6 0x2e34400857b01b6 0xbd4045806700fa) (w 0x3400c802d0072 0x93c19e8d56801b 0x32201ac80f001a 0x283438086070302)) (q (w 0xe608d8c71077e 0x152c10c806b0029 0xddc06a80090772 0x7b4036835d01fa) (w 0x5241238755023e 0x65c1a6884510ca 0xe41ad80a70322 0x17140068007091a)))) (q (q (q (w 0x2643bb84a1099e 0x64414886f006a 0xf842044039805a 0x21f405583710bda) (w 0x1184229809d0052 0x31c401c8873004a 0x171400c811b0942 0xd4016886f1052)) (q (w 0xa609181c0804b 0x9442d80990eee 0xb4c1868be6804b 0x56c122823f0aea) (w 0x14c053820b0e62 0x93c1a381091126 0xd3c02a800d0afe 0x3a01cc02d0032))) (q (q (w 0x9241f587fd0b2e 0x224c53e80a70192 0x12841a78055053a 0x14f40638b4e801f) (w 0x1d1c033c1ed1502 0xd6c175800f0232 0x1cc4246815b02ce 0x20444068c8109f2)) (q (w 0x342bf80391006 0x64250834f00aa 0x1dd2007c025005a 0x21ac19e85910512) (w 0x128455d88928073 0x154398815b069e 0xd8c0cc873c80d7 0x1ac0848119021e))))) (q (q (q (q (w 0x1284006824f0072 0x69a01cc02d0032 0x1a640eb8b5f003a 0x1afc36181951146) (w 0x61a00ec41b0d8e 0x1e4097853f018e 0x74250834f0b22 0x4bc29f81870a7a)) (q (w 0x12841a7859100f2 0x5342fd80b2803b 0x1b1c0a484f90e62 0x7440a406b8126) (w 0x3c01c88031022 0x3e012802d0032 0x2643b9848d03cd 0x76006857f0bd6))) (q (q (w 0x1dcc01cc12106c5 0x3426d800d0132 0x2640344079801e 0x1e4034c80b086e) (w 0x2264693400f801e 0x2d5203cc3231a22 0x37428e851f1486 0x199203cc4a100f2)) (q (w 0x1a0469384090712 0x32c306860f0d32 0x12941a7805513b6 0xa43ba407d894e) (w 0x3c03c809910b2 0x22e0168019004a 0x349c3fe80510e45 0x1a7436386fd135e)))) (q (q (q (w 0x24c09e8167013a 0x15404581490e62 0x94016834f0032 0x32345d6408b801e) (w 0x22054c75310b2 0x33f42a5802107ba 0x7b4036835d1502 0x223c246835b0322)) (q (w 0x860848773034a 0x56c01084371241 0x3401680a90e62 0x45c084801900aa) (w 0x70442c4021821a 0x1234033835a80db 0x13e40868773034a 0x1b4398815b0382))) (q (q (w 0x22c08480210932 0x1e402a834f001a 0xb400c8025001e 0x2640d1867a8043) (w 0x1f405580af028a 0x9fc03c84a5094e 0x19c04c813080cf 0x5b45af406780f2)) (q (w 0x41c39386971a4e 0x1b61a784a5094e 0x222c18f82c104e1 0x1ce44e881a105c2) (w 0x25ec341862d1146 0x227420d86c70d7e 0x1f62c8827f069e 0x106c03e809d00d5)))))) (q (q (q (q (q (w 0x43408b806d018e 0x111c13f859100ce 0xd3c02a83fb0042 0x64012800f00f2) (w 0x25dc412400f805a 0xca469386951122 0x8600c802d0646 0x3c033c59910cd)) (q (w 0xb400c834f0042 0x49c0e0400f804a 0x34050801e804b 0x4e2007c00f000e) (w 0x1ae253853f06aa 0x205c40a80d70ed1 0x21b4041886a80db 0x1514418864a80f3))) (q (q (w 0x7e438387150a52 0x8fc12085e5014e 0x1cc40ad816102ce 0x1b412784fd00f2) (w 0x342bf82270132 0xd41a78055001e 0x21fa03cc02d0032 0x1b4127819b0356)) (q (w 0x15fc03c826f0132 0x1c006801f001e 0x2034127837280db 0x103c1a28b5c80f3) (w 0x8fc12080a7041a 0x15fc113824f09fa 0x175c38e871480fb 0x3a462c853d0a8a)))) (q (q (q (w 0x2f6c004838705a2 0x1f440b804305de 0x59c2f289af0e0e 0x1e4398815b02c2) (w 0x15fc04c809d0126 0xd40068055001e 0x19c036802d0032 0x640168035069e)) (q (w 0x66c6a88824806b 0x20dc693824f0d2a 0xb419188291006 0x3c006857f0032) (w 0x1b60ce885a80cf 0x1e640684db10b1 0x3400e807d088d 0x154398815b001e))) (q (q (w 0x1e4034802d0032 0x7c033803500da 0x2840068227000e 0x18ac2478b8e803b) (w 0x313c31083070bda 0x9fc0c7809d014a 0x24c3bb80df10e6 0x210443281490132)) (q (w 0xb4414886f10ea 0x154007800d044e 0xd600e811b0032 0x46c02a80ed1125) (w 0x1a6007886c80cf 0x3443580df0ee9 0x228c16b837080db 0x1a2444386950306))))) (q (q (q (q (w 0x19c04e829d10fa 0x15417a85a70566 0x26403640678236 0x7401a834f00ce) (w 0x7c034802d0032 0x14a2033c00d000e 0x18b42fd8813195e 0x1bf427f860480d3)) (q (w 0x1c3c66c80690d3a 0x59c04e82f30bda 0x1cc42cc809302c2 0x154007806709f2) (w 0xd41a78019003a 0x126405a4067805a 0x33cc2878515014e 0x184444b8925141a))) (q (q (w 0x349c177869d0d26 0x19c1918329106e 0xb408d8035069e 0x74007800d0032) (w 0x19e07d8776806b 0x3443a885b0132 0x1d82036c035001e 0x3c436885901f6)) (q (w 0x1dfa03cc035001a 0x175a03ec8630052 0x1a469f86fd17ee 0x13e4207809d014e) (w 0x1cc40ad834f0b32 0x1702045c27f00aa 0x39403483a50d3a 0x15439882f5013a)))) (q (q (q (w 0x17c05e834f0b32 0x7043a8877307ba 0x9fc0458109022e 0x2f6c00489e5088e) (w 0x1f42bf82ef0086 0x2640068007003e 0x7401a806d00f2 0x840168019001e)) (q (w 0x5ba003c0a100da 0xb7c14a82a5050e 0x3e4b880ce801b 0x76218847f01a1) (w 0x1992010c3db041d 0x311457189950062 0x1224190402d822a 0x127c2dc84e08063))) (q (q (w 0x121c0074035920a 0x17e0b08aaa8087 0x31140168ce3027d 0x1b9414d810315c6) (w 0x249446185e30d02 0x181c306860f0c22 0x1a62f88a0c805b 0x2e92036c0070521)) (q (w 0x1e611a823102ba 0x19ca03ec5651281 0xecc235843d05ca 0xc9c507825b1736) (w 0x1fb4142810d058a 0x22e2c88165044e 0x24e003824b0521 0x2294461828b0001))))))) (q (q (q (q (q (q (w 0xacc0c188b90db2 0xd3c2c884a1036a 0x202a000c465021e 0x266003886301ee) (w 0x248a04ec89f18fd 0x21f41308b230112 0x224c2a0866506e2 0x4bc0da82b30306)) (q (w 0xd3c02a811b0942 0xf3c05140898b22 0x12845cf8a0d0e02 0x1c08f81848143) (w 0x16ac31885ae8147 0xb1c31b856a814b 0x2540df82830a12 0x247c0de8ad7186e))) (q (q (w 0xf9408d85910942 0xc640bf40a9800e 0x1c110875a8167 0x136003804c816b) (w 0x8ca05bc0070259 0x1c03b40c9800e 0x1fe003807e80ef 0x39a043c007010d)) (q (w 0x1c07a40cf800e 0x34e00380f881a3 0x44a032c00700c9 0x1c0ac40d5800e) (w 0xfe003803e81af 0xaba06dc0070249 0x1c0b940dd800e 0x39600381a881bf)))) (q (q (q (w 0x6e2047c007011d 0x1c0f040e7800e 0x3b600381f281d3 0x63207ac0070659) (w 0x1c19f40f9800e 0x40e003820681fb 0xda083c0070421 0x1c10d4037800e)) (q (w 0x44e0038222821f 0x93208bc0070449 0x1c1284119800e 0x4960038252823b) (w 0x542096c0071a9d 0x1c12a4131800e 0x4e6003826a8267 0xaa209ec0070525))) (q (q (w 0x1c155413f800e 0x52600382ac828b 0xafa0a6c0070425 0x1c0384151800e) (w 0x5e003801680e3 0x15a0acc007053d 0x1c0ff4057800e 0x3de00380f682bb)) (q (w 0x38a015c0070055 0x228c5874007800e 0x38e0e68b8f0cb2 0xc02036c0c900d9) (w 0x1cec3418633039a 0x19941b88261047a 0xb140b285410a7e 0x24ca0b0c46708ae))))) (q (q (q (q (w 0x2e6c4f980e3015a 0x20ea056c055058a 0x59c09840e3971a 0x292098c61f05e6) (w 0x296382837108ae 0x4c604f80950261 0x58e13681a10361 0xf940988a4d13a9)) (q (w 0x292098c095013e 0x1b43f540a582c6 0x158c2e9855e82c7 0x1ec04e416d8572) (w 0x2760a6880680f7 0x1ea0b7c14d101d 0x4a40c4407b924a 0x4a625e80c905c6))) (q (q (w 0x5c6452826f016d 0x5d20b9c45d0151 0x2ce411e41758d22 0x39a0c0c8e10fca) (w 0x16dc4ab418384de 0x2c3c0a5856907d2 0x238445188dd07fe 0xce41628bf90e66)) (q (w 0x29c06a414b8b22 0x141c1748aae830b 0x21c2c88170830f 0x606461818082e3) (w 0x26fa0c1c1830be5 0x3120c4cb011596 0x10cc2be80870056 0xd240a982348057)))) (q (q (q (w 0x5942148425014e 0x1641c18218818b 0x6200ac11f002a 0x1cec47a4059806e) (w 0x8d406286330932 0x1fd20a9c2c502ca 0x164405381530076 0x245405e844717d6)) (q (w 0x15f41f78433080a 0x16442d885909f2 0x6940b5403b8032 0x15c403b40bd8ea2) (w 0x15a432a41538b16 0x54a0c6c591127a 0xd2424c818d04de 0x2fc436f81410296))) (q (q (w 0x58402a8339177e 0x2174410859102da 0xb1442c803b107a 0x1c43fa81651016) (w 0x52e00c805910b6 0x1da083c0cf020d 0xfd4053842f0aee 0x38203bc75103c6)) (q (w 0x1bc00a80c1035a 0x41c03b811f07b2 0x50404781010692 0x15419c8bbf0dbe) (w 0x33c08e80f90012 0x1fd40b2814b10c2 0x216c2be85c500e2 0x202c42c803b107a)))))) (q (q (q (q (q (w 0x28ca00ac01900b2 0x6340c182fd0c56 0x5b40b08339015a 0x20f442c885d1042) (w 0x216c0b282c50076 0x1fa037c01900b2 0x15419c8bbf0282 0x216c0378861019e)) (q (w 0x16442c803b107a 0xaf40c0406f8032 0x4fc03286090c0e 0x2174410857d0186) (w 0x216400c805500ae 0x1dc068886080ef 0x20f400a806f0fea 0x5602c880b0076))) (q (q (w 0x5b412d852d061d 0x16441428673141e 0x20ba01dc165058a 0x15f41f784331162) (w 0x27cc0538d13107a 0x59401d886100aa 0x21744108859058a 0x54115877310b6)) (q (w 0x1be00c80591016 0x2c0158d131079 0x5403787f500e2 0x32419e400b80b2) (w 0x209c41e8d130016 0x2e02c800b0192 0x212a00ac1650635 0x43a005c00b00b2)))) (q (q (q (w 0x6ec054402b85d6 0x169c3fd87f10ff2 0x21940b9883e80df 0x614469407790ce) (w 0x1fe25083e508ba 0x77c14082b70315 0x32da047c11b0942 0x2a64c1861b04e6)) (q (w 0x297c31c81d91755 0x118c15b845504e6 0x1284054811b0942 0x23b2054c08f0236) (w 0x37c0ab40c18816 0x128405880688187 0x181a034c11b0016 0x67c09f82bd195a))) (q (q (w 0x21c2bf807100aa 0x128443588730ffe 0x248c05440cf8236 0x23c0168afb012e) (w 0x1d9c02a8c710122 0x12843f687fb0ff2 0x56c31a402d8236 0x29c07282eb0482)) (q (w 0x35c06a80b70282 0x1c42bf80870236 0x1a40678125005a 0x2052016c0190016) (w 0x1fe2016c02d025a 0x14443f687fb0112 0x1ddc3bc808880d3 0x1644250877b0ed6))))) (q (q (q (q (w 0x1d543a48088811f 0x71c0e78d470eae 0x8c09a82bd0482 0x55c0538b23004e) (w 0x2dc06f80d504de 0x1c404780d7021e 0x46c03480870afe 0x164400c800b0942)) (q (w 0xac0cf4023805a 0x1da4043857f00e2 0x1545c680010fd6 0x8c4068803101e) (w 0x6400584a1005a 0x7c5c687f08047 0xae20680b31082 0x1bdc3708b630069))) (q (q (w 0x1cd439c8683121a 0x5c4229844b0e76 0x1fc42188191082 0xf24060857f00e2) (w 0x46c03780771156 0x164400584a10a22 0x8c00c800b0056 0xd0c465880e8057)) (q (w 0xac406812d100e 0x8e00584a10046 0x2e34031800d0ea9 0x32425080190412) (w 0x8c00580b1044e 0x28419e8c108057 0x2c40648019171a 0x8c01582270fda)))) (q (q (q (w 0x343a2402b8016 0x1ffc3fc814f00a6 0x3617a84a1081a 0x128443980530169) (w 0x3406e80e90212 0x2c01180190192 0x43ba400d8056 0x209443287f70072)) (q (w 0x4085402d80aa 0x15406487ed0ff2 0x34c0d9855c8003 0x45c18682d30796) (w 0x4bc0cf8a7d0a7a 0x15fc04380c90942 0x6a01ac0dd0212 0x71414b828b04f2))) (q (q (w 0x2b5c453891f0db2 0x21bc3bb84651172 0x22ac14e80351052 0x406e80390212) (w 0x1542c882f50942 0xac0068019005a 0x356a000c00b0046 0x264c03e872f02d2)) (q (w 0x208416280b1069e 0x8ac3b9885b10ba 0x4430800b024a 0x2ee40b3873e801b) (w 0x1ff455580511a4e 0x225c492869918a6 0xd3c09f86070c1a 0x1c400c857f00aa)))))))) (q (q (q (q (q (q (q (w 0x2164115800d0fea 0x49442d885d1042 0x3600088610016 0x202c00c8b8d0265) (w 0x4005885b001a 0x216c046800a801b 0x104c445401b8002 0x19412282bd02b6)) (q (w 0x15fc0388087014e 0x3ca011c8c3124a 0x106c065803f04de 0x208444b8023128e) (w 0x15c42c84f910ba 0x442d800b069e 0xac303813e8057 0x15c2bf801900aa))) (q (q (w 0x202c00d87f500e2 0x295a006c001001a 0x21644928aab02b6 0xae043800b0002) (w 0x1572016c08706d1 0x7ac55081410f52 0x2d7c1e5815101ae 0x6401586930dce)) (q (w 0x6c3fa80870afe 0x32442d84f9069e 0x442c800b001a 0x13e4011817a801b) (w 0x20f418c801b0fea 0x216442d800b001a 0x313c216402b8002 0x19e43038b6318a2)))) (q (q (q (w 0x15c00c83c90056 0x216442e88211016 0x3441e83190b22 0x400d87f50016) (w 0xac016817a8057 0x2c00d87f510b6 0x4006883d10b2 0x323400787748003)) (q (w 0x1e0441f809b099e 0x28ea005c001109a 0x21aa006c7f700e2 0x2e343fb400b8016) (w 0x335443280710032 0x21ac005840d136a 0x424537400b8002 0x22b441f8161015a))) (q (q (w 0x15400a808b0eea 0x6440689ab02ca 0x53421a8865010a 0x219c4128001099e) (w 0x2134006884d0016 0x234432400d8002 0x267409f400f801a 0x154098806b014a)) (q (w 0x291400c883f07ca 0x1fdc2bf805700e2 0x16444338825001e 0x2c00688650002) (w 0x2c036880c8017 0x1ad4025400b8002 0x49c3a681e31466 0x10d4009816500aa))))) (q (q (q (q (w 0x1b7a006c4b71082 0x8dc0b289f3179e 0x4c08480550672 0x12dc00e800d086a) (w 0x2c16280190086 0x4b400084cf088e 0x426784470006 0x52451b87f08007)) (q (w 0x12dc021801d086a 0xc00084cf088e 0x426784470172 0x238459c84908007) (w 0x2b0c27c80c4801f 0x562d382c5141e 0x75c4488aad0ab9 0x5bc57a804b0dea))) (q (q (w 0x113c0af8333002a 0x26fc1a483c10daa 0xfbc1b78b011806 0x42421a80190afa) (w 0x1cf200ac0010026 0x3404d87770616 0x6e02a8001058a 0x6c683809b0139)) (q (w 0x48c0938055002a 0x6425b80130212 0xc0058001029a 0x11a458087f0802b) (w 0x19ec45185af089e 0x2afc3b387450222 0x52409181270fd6 0x53421a80190026)))) (q (q (q (w 0x169c0008015096e 0x16a00ac0030b22 0x6e2bf8071148a 0xa441d80330031) (w 0x7600080150016 0x4267810d0075 0xac03688088057 0xc00e87710032)) (q (w 0x213c428881d0016 0x54000801b0fe6 0x56061804c8007 0x17241d683b500e5) (w 0x1164235837118de 0x230c45185ff0b5e 0x44433c867b0cfe 0xa142c8804f03c6))) (q (q (w 0xd5c351401b8c7e 0x129c252852d0cfa 0xc59186730606 0x76142800b0b22) (w 0x9b444589ff0395 0x19ec17988971186 0x27c04a80af0cf2 0xf940f1866f060a)) (q (w 0x2fa015c3190b22 0x243431c809f189e 0x1cec39a82750c22 0x1644060888b1646) (w 0x22cc065402d8632 0xd40238932806b 0x18246278932806b 0x97c01a8c6f04da)))))) (q (q (q (q (q (w 0xf2416382c11246 0x2c00183190b22 0xe608287bc806b 0x24fc2838d1917f1) (w 0x224445187370fde 0x1bd437c86830c66 0x261c0b2827b0dfa 0xc420884309f2)) (q (w 0xee162800b0b22 0x1d5201fc0b102f5 0xb145c6866f004a 0x6a012c0010162) (w 0x1d1400e82c70582 0x70401481270ece 0x943fd81d30792 0x2c10e80eb0b22))) (q (q (w 0x1fb400c80010006 0x7601c80ea8037 0x129410184510cb9 0xb3c28c886f1522) (w 0x640058b8d0076 0x6c00e85910fda 0x960008003081a 0x326c228806b1a01)) (q (w 0x1fec3fc83e502f6 0x742c880250fe2 0x103400580010036 0x6e3f680190006) (w 0x45c6806d101d 0x64000800302c6 0x8c349401b8036 0xc6427c817b1a4e)))) (q (q (q (w 0x7600583390006 0x1834355869915fd 0x4fc01584a7094a 0x21bc4148035005a) (w 0xf2402a8451003a 0x6400584cf00ae 0x7c18c859107ca 0x15fc0008071148a)) (q (w 0x2e001801b081a 0x2c00e8093101d 0x15fc0388a45003e 0x103400080190036) (w 0x5d405b40018006 0x1c404381130482 0x130c09c40038afe 0x3b41b380310012))) (q (q (w 0xd540a1400b93ca 0x1b8403a401b893e 0x1bd437d86831146 0x126c0c381c30dfa) (w 0x13e40a181150036 0x66a00dc001069e 0x48409d401d8b06 0x20406c402382b2)) (q (w 0x9608f81190146 0xbb45d4802703d1 0x35c087801501aa 0x9e03880870af6) (w 0xda014c2c30031 0x440088631566 0x55406b802b8032 0x13240c4402d8002))))) (q (q (q (q (w 0x217c01489048063 0x1a6434086e51026 0x183430786110bc6 0x8045cf886f10ca) (w 0x2c45c68a0d1552 0x6408d803700aa 0x1bd444889ec806b 0x2bc35181c3135e)) (q (w 0xa740c382b30156 0x1fe427c834f081e 0x82401a87fb0fee 0x1fb402a80370236) (w 0xe60008019024a 0x2e3442584330091 0xb401c87f510b6 0x6c3fc40398032))) (q (q (w 0x82401a87f70ece 0x6e00c87ed006e 0xc442d8b8d1095 0xe4005801b0fea) (w 0xa00dc019005a 0x6c0a282ef004e 0x203a00dc02d05ea 0xc600c87eb171a)) (q (w 0x7540bb80050029 0x99c667857501e2 0xd7c18b80db0a92 0x5c06482e30046) (w 0x164005857b0062 0x10cc5c6817c800b 0x143fa809910b6 0x64000801b005a)))) (q (q (q (w 0x3f40778016800b 0x21c17788df0006 0x140a2802700e2 0x2e3401b4003805a) (w 0xda002c8410032 0x1fc400f800b881a 0x64001883d000a 0x16064897e8007)) (q (w 0xbc3ae83490ca5 0x215c10f84b7024e 0x15440088751566 0x56000801910da) (w 0x212400a84370291 0xbfa00ac0010006 0x19fc494801b863a 0x28cc31485e3124a))) (q (q (w 0x424093874f03c6 0x59437f81c10dba 0x1fcc427884d02fe 0x8e00c80bb05ea) (w 0xb742a9847d09dd 0x1a0417f82bd0bb6 0x32c3aa860f03c6 0x7045618109024e)) (q (w 0x12f437f857b086e 0x1540588b8d020a 0xe9c02040278032 0x14f42a285d5115e) (w 0x640008c5900be 0xccc0e88a50805b 0x267c17f8d27057a 0xb437e86fb0d06))))))) (q (q (q (q (q (q (w 0x78c25e80970e12 0x6c62c402d8032 0x181c30789250d02 0x49c3a281e3005a) (w 0x1bfc0e08abf0ece 0x74c3fc840f0156 0x15ec10e843701d6 0x2ec01180270fee)) (q (w 0x400c87ed00aa 0x98c15e800c8037 0x1fc40718435096a 0x5400d8841107e) (w 0x52006c0190006 0x6e006800302ba 0x3400d87ab003d 0x2912006c003002a))) (q (q (w 0x205c40089010192 0x6400680031092 0x1401840158002 0x1600080bb02fa) (w 0x21043f8809d01c5 0x340018015000a 0x136c40b40058032 0x1400680031092)) (q (w 0x27400f40158002 0x34002801502ba 0x161fd80038006 0x1c0a006c00b0031) (w 0x42422783e3014e 0x4c277890b084e 0x1540428021086a 0xd2425b80190006)))) (q (q (q (w 0x52440081650dbe 0x3443184350f22 0x64000887510da 0xa845df400d8006) (w 0x9400480450a76 0x47c08c805d01fe 0x18408180070032 0x1c35680bc800f)) (q (w 0x1b7c3b9814706a6 0xce40b2809b177e 0x216442e885b0fea 0x1fb42be803700aa) (w 0x132400c8003081a 0x312003c00d007a 0x642ed88af057a 0x1c005880a8013))) (q (q (w 0x30543a940078032 0x1fdc432816502d6 0x7bc11a400b8032 0x18cc01481dd10a6) (w 0x1bf433c87210dce 0x2429e892900f6 0x113c25a84f902ca 0x34b200ac0030032)) (q (w 0x1d9a00dc0030136 0x6c00a809b0246 0x1c43f6857d0016 0x4c2758109026e) (w 0x12d413182bd0022 0x3d40758003086a 0x345a005c00d000e 0x240088547147a))))) (q (q (q (q (w 0x12d42be880d09f2 0x3409b80710fd6 0x1c21a800b101e 0x33443240078006) (w 0x2cc4338859109a 0x260018019000e 0x1c0048b8d0065 0xc00c82270fda)) (q (w 0x2401a885a8013 0x1c05982270fda 0x6ec64d40098006 0x5243fb87f50fe6) (w 0x1c05985a70872 0x1400c80030012 0x1fe421c81488017 0x1400380090016))) (q (q (w 0x169c1978c9a8013 0x2024407880d0166 0x640018009000e 0x1c019884c8013) (w 0x2192005c0030032 0x3600c800b171a 0x34008c03f0005 0x327c03c40138016)) (q (w 0x3c32c862b1026 0xd442f689af1912 0x298c04a809f0696 0xf94059833900aa) (w 0x3411387ed000e 0x2c00980b110de 0x271a006c0030032 0x243fb886d01f6)))) (q (q (q (w 0x3e0008003001a 0x1c40bd834f0255 0x20043c880870afe 0x4e00080030032) (w 0x2244183817919c9 0x1a5406385a90d06 0x261436f8a5d0d3a 0x326c1a7833900aa)) (q (w 0x3c27c80070166 0x5ec00180190016 0x2e001800b001e 0x21d43fc809b00cd) (w 0xc004800d0016 0x4440640098002 0x1c0048809101e 0x1c409e817a8017))) (q (q (w 0x203c404800b0fd6 0x1c0048817101a 0xbd4003c0010006 0xdc0a688628013) (w 0x64003800110ae 0x36113802a8017 0x1c0068121002d 0x10e420680371a26)) (q (w 0x64001800d01ee 0x2a006c005000e 0x4a400080191566 0x1a006c007001a) (w 0x39c34a400f8192 0x1fdc4dd81bb1532 0x180c00e87450fea 0xc007808302b2)))))) (q (q (w 0x1c00680050032 0x3c01e8a36801f 0xc006817d0016 0x21d2001c0010012) (w 0x10e407b886d0026 0x40068003081a 0x1a000c005000e 0x100da)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h28 h36 h44 h58 h59 h64 h76 h79 h116 h120 h122 h124 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1248 57),Z2144,Z3399⟩,⟨Z405,Z1514,Z2368,Z3618⟩,⟨(R u79 Z773 79),(R (R Z1628 u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3813⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1898 101),(R u121 Z3037 121),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4085,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1338 u74 74) u122 122),Z2205,Z3500⟩,⟨(R u12 (R u10 Z475 10) 12),Z1539,Z2388,Z3663⟩,⟨(R u79 Z806 79),Z1659,(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),(R u121 Z3143 121),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4117 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1389,(R u37 Z2287 37),Z3545⟩,⟨(R u79 Z556 79),Z1557,(R u79 Z2421 79),Z3719⟩,⟨Z883,Z1737,Z2824,(R Z3900 u84 84)⟩,⟨(R u21 Z1140 21),(R u101 Z1996 101),(R Z3209 u122 122),(R Z4024 u84 84)⟩⟩,⟨⟨⟨Z289,Z4139,Z289,Z289⟩,(R u85 Z1475 85),Z2343,Z3579⟩,⟨Z706,Z1588,(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨Z943,(R u36 Z1822 36),(R u57 Z2924 57),Z3942⟩,⟨Z1196,(R Z2059 u100 100),Z3317,(R Z4043 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1268 121),(R (R Z2168 u74 74) u122 122),Z3433⟩,⟨(R u1 Z417 1),Z1519,Z2372,Z3641⟩,⟨Z777,Z1633,Z2606,Z3821⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),(R u124 Z3088 124),Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4089 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1352,Z2219,Z3508⟩,⟨(R u12 Z515 12),Z1543,(R Z2404 u15 15),Z3670⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3877⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),Z3178,Z4006⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4123,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1393,(R u101 Z2311 101),Z3559⟩,⟨(R u12 (R u10 Z567 10) 12),Z1566,(R u79 Z2427 79),Z3733⟩,⟨Z898,Z1765,(R u120 Z2841 120),Z3904⟩,⟨(R u85 Z1157 85),Z2009,(R (R Z3232 u59 59) u64 64),(R Z4028 u84 84)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4143 u114 114),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1490 85),Z2348,Z3599⟩,⟨(R Z723 u74 74),(R u79 Z1595 79),Z2474,Z3776⟩,⟨Z954,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2928 57),Z3946⟩,⟨Z1216,(R u57 Z2074 57),Z3322,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1282,Z2183,Z3439⟩,⟨(R u12 (R u10 Z460 10) 12),Z1527,Z2376,Z3651⟩,⟨Z791,Z1643,(R (R Z2616 u52 52) u59 59),Z3830⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R u57 Z3106 57),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1364 u28 28) u59 59),Z2250,Z3514⟩,⟨(R u12 Z522 12),Z1547,(R u79 Z2412 79),Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2773,Z3881⟩,⟨(R u85 Z1108 85),(R u37 Z1970 37),(R Z3183 u58 58),Z4015⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4127,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u124 Z1433 124),Z2330,Z3568⟩,⟨(R u79 Z645 79),(R Z1579 u15 15),Z2437,Z3746⟩,⟨Z908,(R u36 Z1774 36),(R u120 Z2889 120),Z3909⟩,⟨(R u85 Z1168 85),Z2026,Z3251,Z4034⟩⟩,⟨⟨⟨Z372,(R Z4149 u115 115),Z372,Z372⟩,Z1501,Z2356,Z3608⟩,⟨(R u79 Z759 79),(R u79 Z1599 79),(R Z2484 u128 128),Z3783⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3951⟩,⟨(R u120 Z1223 120),(R u121 Z2096 121),Z3328,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4081,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1315,(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨(R u12 (R u10 Z471 10) 12),Z1533,Z2382,Z3656⟩,⟨(R u12 Z795 12),(R Z1655 u128 128),Z2700,Z3854⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),(R u57 Z3118 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1370,(R (R Z2271 u76 76) u100 100),Z3521⟩,⟨(R u79 Z550 79),Z1551,Z2416,Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1726 36),(R u120 Z2794 120),Z3885⟩,⟨Z1129,(R u101 Z1986 101),Z3194,(R Z4019 u84 84)⟩⟩,⟨⟨⟨Z284,(R Z4133 u114 114),Z284,Z284⟩,(R u21 Z1452 21),Z2339,Z3574⟩,⟨(R Z669 u69 69),Z1584,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R (R Z933 u84 84) u114 114),Z1791,(R u120 (R u116 Z2898 116) 120),Z3913⟩,⟨Z1187,(R u120 Z2047 120),(R Z3260 u128 128),Z4039⟩⟩,⟨⟨⟨Z401,Z4159,Z401,Z401⟩,Z1510,Z2362,Z3614⟩,⟨(R u79 Z765 79),Z1609,(R u57 Z2490 57),Z3789⟩,⟨Z990,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),Z3955⟩,⟨Z1235,Z2112,Z3337,(R Z4058 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1251 57),(R Z2164 u122 122),Z3417⟩,⟨(R u10 (R u1 Z408 1) 10),Z1515,Z2369,Z3619⟩,⟨(R u79 Z774 79),(R (R Z1629 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3816⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1901 101),(R u121 Z3038 121),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1339 u74 74) u122 122),Z2211,Z3501⟩,⟨(R u10 Z478 10),Z1540,Z2390,Z3665⟩,⟨(R u79 Z807 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨(R u21 Z1080 21),(R u101 Z1940 101),(R u121 Z3144 121),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,Z1390,Z2299,Z3546⟩,⟨(R u79 Z557 79),Z1558,(R u79 Z2424 79),Z3721⟩,⟨Z894,Z1756,(R Z2829 u56 56),Z3901⟩,⟨(R u21 Z1142 21),(R u101 Z1997 101),(R (R Z3210 u122 122) u128 128),(R Z4025 u84 84)⟩⟩,⟨⟨⟨Z290,Z4140,Z290,Z290⟩,(R u85 Z1478 85),Z2344,Z3589⟩,⟨(R Z718 u74 74),(R u79 Z1589 79),(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨Z944,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2925 57),(R Z3943 u84 84)⟩,⟨Z1199,Z2064,Z3318,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1271 121),(R (R Z2169 u74 74) u122 122),Z3434⟩,⟨(R u65 Z447 65),Z1520,Z2373,Z3644⟩,⟨(R u12 Z788 12),Z1634,Z2607,Z3823⟩,⟨(R u21 Z1050 21),(R u37 Z1907 37),(R u124 (R u116 Z3098 116) 124),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4090 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1355,Z2220,Z3509⟩,⟨(R u12 Z516 12),Z1544,(R Z2408 u15 15),Z3689⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),Z2753,Z3878⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),(R (R Z3179 u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4124,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1421,(R u101 Z2313 101),Z3563⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1571,(R u79 Z2428 79),Z3735⟩,⟨Z899,(R u36 Z1770 36),(R u120 Z2842 120),Z3905⟩,⟨(R u85 Z1159 85),Z2011,(R (R Z3233 u59 59) u64 64),(R Z4029 u84 84)⟩⟩,⟨⟨⟨Z332,(R Z4146 u114 114),Z332,Z332⟩,(R u85 Z1493 85),Z2349,Z3601⟩,⟨(R u79 Z751 79),(R u79 Z1596 79),Z2476,Z3778⟩,⟨Z956,(R u37 Z1875 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3947⟩,⟨(R u120 Z1217 120),(R u57 Z2076 57),Z3323,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,Z2188,Z3445⟩,⟨(R u12 (R u10 Z462 10) 12),Z1529,Z2377,Z3652⟩,⟨Z792,Z1644,(R Z2617 u52 52),Z3833⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u57 Z3111 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1365 u28 28) u59 59),(R u124 Z2252 124),Z3515⟩,⟨Z528,Z1548,Z2413,Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R Z2776 u56 56),Z3882⟩,⟨(R u85 Z1109 85),(R u37 Z1972 37),(R (R Z3184 u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4128,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1441 u76 76) u84 84),Z2332,Z3569⟩,⟨(R u79 Z647 79),Z1580,Z2439,Z3749⟩,⟨Z926,(R u36 Z1775 36),(R u120 (R u116 Z2891 116) 120),(R Z3910 u114 114)⟩,⟨(R u85 Z1170 85),(R u36 Z2029 36),Z3253,Z4035⟩⟩,⟨⟨⟨Z378,(R Z4152 u115 115),Z378,Z378⟩,Z1503,Z2358,Z3610⟩,⟨(R u79 Z762 79),Z1601,(R Z2485 u128 128),Z3784⟩,⟨(R (R Z984 u84 84) u115 115),(R u101 Z1889 101),(R u121 Z2940 121),Z3952⟩,⟨(R u120 Z1224 120),(R u121 Z2100 121),Z3331,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1325,(R (R Z2195 u44 44) u59 59),Z3488⟩,⟨(R u12 (R u10 Z472 10) 12),Z1536,Z2383,Z3658⟩,⟨(R u12 Z796 12),(R Z1656 u128 128),(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u121 Z3132 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1373,Z2276,Z3522⟩,⟨(R u79 Z551 79),Z1552,(R u79 Z2417 79),Z3715⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1728 36),(R u120 Z2795 120),Z3886⟩,⟨(R u21 Z1130 21),(R u101 Z1987 101),(R (R Z3205 u122 122) u128 128),(R Z4020 u84 84)⟩⟩,⟨⟨⟨Z286,(R Z4134 u115 115),Z286,Z286⟩,(R u21 Z1458 21),Z2340,Z3575⟩,⟨Z671,(R u79 Z1585 79),(R Z2457 u44 44),Z3759⟩,⟨Z936,(R (R Z1814 u100 100) u115 115),(R u120 (R u116 Z2904 116) 120),Z3916⟩,⟨Z1188,(R u120 Z2051 120),(R Z3261 u128 128),Z4040⟩⟩,⟨⟨⟨Z402,Z4160,Z402,Z402⟩,Z1511,Z2365,Z3615⟩,⟨(R u79 Z768 79),Z1614,(R (R Z2537 u114 114) u115 115),Z3791⟩,⟨Z992,(R u101 Z1894 101),(R u124 (R u121 Z3026 121) 124),Z3956⟩,⟨(R u57 Z1239 57),Z2117,Z3339,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1256,(R (R Z2166 u74 74) u122 122),Z3427⟩,⟨(R u10 (R u1 Z411 1) 10),Z1516,Z2370,Z3620⟩,⟨(R u79 Z775 79),(R (R Z1631 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3817⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u121 Z3041 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4087 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1340 u74 74) u122 122),Z2217,Z3505⟩,⟨(R u10 Z484 10),Z1541,Z2394,Z3666⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨(R u21 Z1083 21),Z1957,Z3155,(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,Z1391,(R u101 Z2304 101),Z3550⟩,⟨Z558,Z1560,Z2425,Z3722⟩,⟨Z895,(R (R Z1761 u100 100) u114 114),(R Z2830 u56 56),Z3902⟩,⟨(R u21 Z1144 21),(R u101 Z1998 101),Z3211,(R (R Z4026 u84 84) u114 114)⟩⟩,⟨⟨⟨Z293,(R (R Z4141 u114 114) u115 115),Z293,Z293⟩,(R u85 Z1481 85),Z2345,Z3596⟩,⟨(R Z719 u74 74),(R u79 Z1591 79),Z2465,Z3764⟩,⟨Z945,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2926 57),Z3944⟩,⟨(R Z1205 u56 56),(R u57 Z2067 57),Z3319,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4071 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1274 121),Z2170,Z3436⟩,⟨(R u65 Z449 65),Z1521,Z2374,Z3645⟩,⟨(R u12 Z789 12),Z1635,Z2613,Z3824⟩,⟨(R u21 Z1057 21),(R u37 Z1908 37),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z3987⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1358,Z2221,Z3510⟩,⟨(R u12 Z520 12),Z1545,Z2409,Z3690⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),Z2770,Z3879⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),(R (R Z3180 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4125 u114 114),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u124 Z1424 124),Z2325,Z3564⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1574 u15 15),Z2429,Z3739⟩,⟨Z901,(R u36 Z1771 36),(R u120 (R u116 Z2886 116) 120),Z3907⟩,⟨(R u85 Z1166 85),(R u36 Z2016 36),(R (R Z3234 u59 59) u64 64),(R Z4032 u84 84)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4147 u114 114),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1496,Z2351,Z3602⟩,⟨(R u79 Z756 79),Z1597,Z2479,Z3780⟩,⟨Z957,(R u37 Z1879 37),(R u121 Z2935 121),Z3948⟩,⟨(R u120 Z1218 120),(R u57 Z2080 57),Z3325,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4077,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u10 Z1305 10),(R (R Z2191 u44 44) u59 59),Z3446⟩,⟨(R u12 (R u10 Z463 10) 12),Z1530,Z2379,Z3653⟩,⟨Z793,Z1646,(R (R Z2618 u52 52) u59 59),Z3835⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R u57 Z3112 57),Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1366 u28 28) u59 59),(R u124 Z2255 124),Z3517⟩,⟨Z532,Z1549,Z2414,Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1723 36),(R Z2777 u56 56),Z3883⟩,⟨(R u85 Z1111 85),(R u37 Z1974 37),Z3192,(R Z4017 u84 84)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4131,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1447,Z2333,Z3570⟩,⟨(R u79 Z648 79),(R u79 Z1582 79),Z2444,Z3752⟩,⟨(R (R Z931 u84 84) u114 114),Z1782,(R u120 (R u116 Z2892 116) 120),(R Z3911 u115 115)⟩,⟨Z1180,(R Z2035 u56 56),(R Z3258 u128 128),Z4036⟩⟩,⟨⟨⟨Z388,(R Z4153 u115 115),Z388,Z388⟩,Z1504,Z2359,Z3611⟩,⟨(R u79 Z763 79),Z1606,(R Z2486 u128 128),Z3786⟩,⟨(R (R Z985 u84 84) u115 115),(R u101 Z1890 101),(R u121 Z2941 121),(R Z3953 u114 114)⟩,⟨(R u120 Z1228 120),(R u121 Z2102 121),Z3333,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4083,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1336 u122 122),Z2197,Z3491⟩,⟨(R u12 (R u10 Z473 10) 12),Z1537,Z2385,Z3660⟩,⟨Z797,(R Z1657 u128 128),(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z1076,(R u101 Z1937 101),(R u121 Z3137 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1384,(R u37 Z2278 37),Z3524⟩,⟨Z554,Z1553,(R u79 Z2418 79),Z3716⟩,⟨(R u85 (R u65 Z873 65) 85),Z1729,Z2806,Z3896⟩,⟨(R u21 Z1131 21),(R u101 Z1988 101),(R (R Z3206 u122 122) u128 128),(R Z4021 u84 84)⟩⟩,⟨⟨⟨Z287,Z4135,Z287,Z287⟩,(R u21 Z1462 21),Z2341,Z3577⟩,⟨(R u10 Z690 10),Z1586,(R (R Z2458 u44 44) u64 64),Z3760⟩,⟨Z941,(R (R Z1815 u100 100) u115 115),(R (R u120 Z2909 120) u128 128),Z3917⟩,⟨Z1190,(R u120 Z2053 120),(R Z3262 u128 128),Z4041⟩⟩,⟨⟨⟨Z403,Z4161,Z403,Z403⟩,Z1512,Z2366,Z3616⟩,⟨(R u79 Z771 79),Z1620,Z2551,Z3792⟩,⟨Z1001,(R u101 Z1895 101),(R u124 (R u121 Z3028 121) 124),Z3959⟩,⟨(R u57 Z1242 57),(R u10 Z2135 10),Z3341,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1265 121),(R (R Z2167 u74 74) u122 122),Z3432⟩,⟨(R u10 (R u1 Z414 1) 10),Z1518,Z2371,Z3639⟩,⟨(R u79 Z776 79),(R (R Z1632 u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3820⟩,⟨(R u21 Z1044 21),Z1905,(R u124 (R u116 Z3087 116) 124),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4088 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1341,Z2218,Z3506⟩,⟨Z512,Z1542,Z2399,Z3668⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3876⟩,⟨(R u21 Z1085 21),Z1958,Z3158,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4122,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1392,(R u101 Z2310 101),Z3557⟩,⟨(R u12 (R u10 Z566 10) 12),Z1562,(R u79 Z2426 79),Z3724⟩,⟨Z896,(R (R Z1762 u100 100) u114 114),(R u120 Z2840 120),Z3903⟩,⟨(R u85 Z1156 85),(R u101 Z1999 101),Z3231,(R (R Z4027 u84 84) u115 115)⟩⟩,⟨⟨⟨Z300,(R Z4142 u114 114),Z300,Z300⟩,(R u85 Z1487 85),Z2346,Z3598⟩,⟨(R Z720 u74 74),Z1592,Z2470,Z3775⟩,⟨Z946,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2927 57),Z3945⟩,⟨(R Z1206 u56 56),(R u57 Z2070 57),Z3321,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4072 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1277 121),Z2181,Z3437⟩,⟨(R Z455 u74 74),Z1525,Z2375,Z3649⟩,⟨(R u12 Z790 12),Z1637,(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z3105,Z3988⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4093,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1363 u28 28) u59 59),Z2222,Z3512⟩,⟨(R u12 Z521 12),Z1546,Z2411,Z3696⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),Z2771,Z3880⟩,⟨(R u85 Z1107 85),(R u37 Z1969 37),(R (R Z3181 u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4126 u115 115),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u124 Z1427 124),Z2329,Z3566⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1577 u15 15),Z2435,Z3742⟩,⟨Z904,(R u36 Z1773 36),(R u120 Z2888 120),Z3908⟩,⟨(R u85 Z1167 85),(R u36 Z2022 36),(R (R Z3236 u59 59) u64 64),(R Z4033 u84 84)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4148 u115 115),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1500,Z2354,Z3604⟩,⟨(R u79 Z757 79),(R u79 Z1598 79),(R Z2482 u128 128),Z3782⟩,⟨Z962,(R u37 Z1880 37),(R u121 Z2937 121),Z3950⟩,⟨Z1222,(R u121 Z2093 121),Z3327,Z4052⟩⟩⟩,⟨⟨⟨⟨Z35,Z4078,Z35,Z35⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3447⟩,⟨(R u12 (R u10 Z470 10) 12),Z1532,Z2380,Z3654⟩,⟨(R u12 Z794 12),(R Z1654 u128 128),(R (R Z2619 u52 52) u59 59),Z3840⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),(R u57 Z3117 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1367 u59 59),(R u124 Z2261 124),Z3519⟩,⟨(R Z538 u15 15),Z1550,(R u79 Z2415 79),Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1724 36),(R u120 Z2793 120),Z3884⟩,⟨Z1128,(R u101 Z1985 101),Z3193,(R Z4018 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4132,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u21 Z1449 21),Z2335,Z3572⟩,⟨(R u79 Z660 79),Z1583,Z2450,Z3756⟩,⟨(R (R Z932 u84 84) u114 114),Z1785,(R u120 (R u116 Z2897 116) 120),Z3912⟩,⟨Z1182,(R u120 Z2045 120),(R Z3259 u128 128),Z4037⟩⟩,⟨⟨⟨Z400,Z4158,Z400,Z400⟩,Z1507,Z2361,Z3613⟩,⟨(R u79 Z764 79),Z1608,(R Z2487 u128 128),Z3787⟩,⟨(R (R Z986 u84 84) u115 115),(R u101 Z1891 101),(R u121 Z2944 121),(R Z3954 u115 115)⟩,⟨(R Z1229 u84 84),(R u121 Z2106 121),Z3335,(R Z4057 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4084,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R (R Z1337 u74 74) u122 122),Z2203,Z3496⟩,⟨(R u12 (R u10 Z474 10) 12),Z1538,Z2387,Z3661⟩,⟨(R u79 Z805 79),(R Z1658 u128 128),(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),(R u121 Z3138 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4116 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1388,(R u37 Z2281 37),Z3525⟩,⟨(R u79 Z555 79),Z1554,Z2420,Z3718⟩,⟨(R u85 (R u65 Z875 65) 85),Z1732,Z2823,Z3899⟩,⟨(R u21 Z1133 21),(R u101 Z1995 101),(R (R Z3207 u122 122) u128 128),(R Z4023 u84 84)⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,Z1470,Z2342,Z3578⟩,⟨Z705,(R u79 Z1587 79),(R Z2459 u64 64),Z3761⟩,⟨Z942,(R u36 Z1819 36),(R u57 Z2923 57),Z3941⟩,⟨Z1193,(R u120 Z2057 120),Z3263,(R Z4042 u114 114)⟩⟩,⟨⟨⟨Z404,Z4167,Z404,Z404⟩,Z1513,Z2367,Z3617⟩,⟨(R u79 Z772 79),(R Z1627 u28 28),Z2560,Z3810⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1896 101),(R u124 (R u121 Z3029 121) 124),Z3960⟩,⟨(R u57 Z1245 57),(R (R Z2138 u44 44) u58 58),Z3395,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
