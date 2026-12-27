import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 127008023109831) (lf 62129722466349)) (node (node (lf 756688309476966532) (lf 116560447045686) (lf 756688309476966532) (lf 756688309476966532)) (lf 8707709976289488437388) (lf 123709085573265) (lf 67076786634802)) (node (lf 10182981059645083369476) (lf 12282388627) (lf 136903762043033) (lf 141303419248833)) (node (lf 10403094669) (lf 1548349) (lf 1013431976446263456) (lf 3326251))) (node (node (node (lf 2508919334607006007301) (lf 100065222246416) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 96218610196615) (lf 5436448837) (lf 1080994217999302828)) (node (node (lf 113809185431687) (lf 138551351017536) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 5839151123) (lf 16577781943)) (node (lf 47830433718291) (lf 846776247694688404) (lf 4501428942933745877018) (lf 3211529)) (node (lf 122056529363094) (lf 12953559221) (lf 55531914428452) (lf 3244351))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (lf 22542538801160) (lf 5436465223) (lf 131407143362735)) (node (node (lf 97316511015053) (lf 123159664394326) (lf 97316511015053) (lf 97316511015053)) (lf 91880723694654925561987088) (lf 50583239688212) (lf 138555311210682)) (node (lf 118207768879239) (lf 16711688375) (lf 12839492374438441861196) (lf 3326229)) (node (lf 10805780625) (lf 450607) (lf 56631426072614) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 126455112319016) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 13893165199) (lf 141303419363561)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 119311441748167) (lf 140754468946108)) (node (lf 17593863946248) (lf 1116992775226982552) (lf 15101321423) (lf 3178789)) (node (lf 29140078370853) (lf 55531042021381) (lf 132506789404841) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 126458200178887) (lf 13429788193594314162220)) (node (node (lf 1207006484530044932) (lf 126456051843126) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449485359) (lf 132505178579089) (lf 2023603)) (node (lf 14295408787) (lf 33538661834789) (lf 136904298930329) (lf 1157561459784024256)) (node (lf 87971266199692) (lf 35738221977645) (lf 1153045214162190496) (lf 3260721))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 100617059360903) (lf 7315497029) (lf 7584211047)) (node (node (lf 11745222791) (lf 1867876) (lf 11745222791) (lf 11745222791)) (lf 35737416622097) (lf 14295916691) (lf 17249018089)) (node (lf 47832446984211) (lf 30239992635415) (lf 14698569883) (lf 3178765)) (node (lf 1318945) (lf 16980123837) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 4765048839) (lf 126454038577176) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 7449731143) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 118761551708308) (lf 68726792364093)) (node (lf 118209782145171) (lf 12953493673) (lf 53332690034775) (lf 3293463)) (node (lf 15100813457) (lf 4362575905) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 3020201997) (lf 8781650092566125265038) (lf 9445818464107210014928)) (node (lf 14161240211) (lf 1466419) (lf 122609976631495) (lf 1007711)) (node (lf 14563877013) (lf 499771) (lf 1843297) (lf 3326245)) (node (lf 55528088969221) (lf 117111747289221) (lf 136904835899561) (lf 3293533)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 745549) (lf 132507057823917)) (node (node (lf 112711552868493) (lf 1572928) (lf 112711552868493) (lf 112711552868493)) (lf 909359) (lf 1080978823360118928) (lf 1859795)) (node (lf 117108257235077) (lf 32988906012708) (lf 1117015867454570648) (lf 3227907)) (node (lf 103364831641740) (lf 11658630518499585720364) (lf 15504023779) (lf 3309875))) (node (node (node (lf 11074183301) (lf 131951059927056) (lf 11074183301) (lf 11074183301)) (lf 819750800968704134) (lf 14027432133) (lf 7584210991)) (node (node (lf 26940249612301) (lf 2064508) (lf 26940249612301) (lf 26940249612301)) (lf 26941055115281) (lf 981902380739747986) (lf 1024123)) (node (lf 10256777044238822162438) (lf 12282290327) (lf 68725987057755) (lf 3211535)) (node (lf 53330676293649) (lf 16980091053) (lf 1062975421309026468) (lf 3260741))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 7449731087) (lf 62129789829168)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 1761367) (lf 563017030879117372)) (node (lf 118209782145159) (lf 16711590057) (lf 6510338127) (lf 3244315)) (node (lf 15100813465) (lf 12953559217) (lf 8781695141208057757862) (lf 3244369))) (node (node (node (lf 9740061028098481635332) (lf 123157382692916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11879686309) (lf 62127843434513) (lf 9445818464106941382832)) (node (lf 46730922074131) (lf 3959873587) (lf 9076770979996205891734) (lf 141304224751841)) (node (lf 1269907) (lf 483379) (lf 53332555735073) (lf 3260711)) (node (lf 10773348923201055662084) (lf 125358017388676) (lf 1117024664621465768) (lf 3342687)))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 56628540137479) (lf 1794253) (lf 139104127590605)) (node (node (lf 918828891648401540) (lf 125357211287616) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 5839167571) (lf 16712130791)) (node (lf 14295670933) (lf 12148170917) (lf 8255152219) (lf 3318163)) (node (lf 14966546583) (lf 139101174472891) (lf 55531981545509) (lf 3277117))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 13758931085) (lf 13503521126143398363182)) (node (node (lf 1771031555610981269512) (lf 126458065109076) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 35737416572945) (lf 51132995510293) (lf 1007675)) (node (lf 10268893319) (lf 12282405017) (lf 68725987057741) (lf 3195157)) (node (lf 1319065) (lf 4362526767) (lf 56631493189671) (lf 3211591))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 16040730831) (lf 62129655382064)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 51682885648454) (lf 139105067180221)) (node (lf 18143619768329) (lf 16711688345) (lf 123710025195735) (lf 3178785)) (node (lf 106113677861009) (lf 17248559265) (lf 132506789404901) (lf 3162451))) (node (node (node (lf 84122371432581) (lf 136351522422836) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 62128917192721) (lf 1007667)) (node (lf 46732801155093) (lf 12282405043) (lf 136903762043093) (lf 141304224555201)) (node (lf 14698111123) (lf 16845873339) (lf 53332622835744) (lf 3195179)) (node (lf 125906229469349) (lf 56630687883271) (lf 62129722662989) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (lf 810742502202318980) (lf 118211393151111) (lf 68726792429645)) (node (node (lf 756688309946753158) (lf 117659958689846) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433647) (lf 132505178595473) (lf 2056439)) (node (lf 10268876947) (lf 12550824083) (lf 136904298930389) (lf 1157563659344281824)) (node (lf 12684845205) (lf 35738222026805) (lf 1153045214564909216) (lf 3178801))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 6241787981) (lf 1135039063399170220)) (node (node (lf 11745239183) (lf 1736788) (lf 11745239183) (lf 11745239183)) (lf 35737416622121) (lf 12470404365078758055954) (lf 16577650871)) (node (lf 30238247673863) (lf 1499191) (lf 14967070931) (lf 3227913)) (node (lf 122056529363086) (lf 139101174472885) (lf 59380406452260) (lf 3277119))) (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 26391030841352) (lf 6376005711) (lf 131957436039342)) (node (node (lf 114910844559503) (lf 125358687682646) (lf 114910844559503) (lf 114910844559503)) (lf 91882494649641645491191848) (lf 119311307530437) (lf 2072701)) (node (lf 118209782161559) (lf 12282306713) (lf 12839492372788973043788) (lf 3162391)) (node (lf 12953329817) (lf 1432179869768663086) (lf 60480052314150) (lf 3195211))) (node (node (node (lf 22541129293831) (lf 131952670539816) (lf 22541129293831) (lf 22541129293831)) (lf 4094042157) (lf 16040845519) (lf 132507191877809)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 122610110881991) (lf 139105000063164)) (node (lf 17593863929864) (lf 1116998272919339160) (lf 14967070935) (lf 3195173)) (node (lf 55528357437477) (lf 1459212463857246212) (lf 136904835915945) (lf 3195229)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 117661570228358) (lf 13429788191944442740780)) (node (node (lf 9731940485) (lf 131953610063926) (lf 9731940485) (lf 9731940485)) (lf 385063) (lf 132506252353681) (lf 2056419)) (node (lf 117110136283283) (lf 33538661834773) (lf 1117015867454570708) (lf 3162371)) (node (lf 103364831690900) (lf 68723839311925) (lf 1859683) (lf 3326257))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 127005875364007) (lf 7315628109) (lf 62129856897103)) (node (node (lf 13892706439) (lf 1884262) (lf 13892706439) (lf 13892706439)) (lf 62126769446959) (lf 14698602707) (lf 17249018073)) (node (lf 47832446984199) (lf 3691307031) (lf 16846119067) (lf 3244301)) (node (lf 35736342700049) (lf 12685058221) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 2582715319200744800263) (lf 131951596797976) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15637749927) (lf 5302181903) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 972894631594852500) (lf 68727664902236)) (node (lf 12282159239) (lf 12953493657) (lf 6510338139) (lf 3326231)) (node (lf 15101075617) (lf 4362477601) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 1474612) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 1712209) (lf 9445818464107210014896)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 9076798002144061571270) (lf 909407)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 53332690051153) (lf 3162407)) (node (lf 29140078338053) (lf 125907840311429) (lf 136905372803241) (lf 3342685)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 745551) (lf 139104396091597)) (node (node (lf 11610988677) (lf 116561118134336) (lf 11610988677) (lf 11610988677)) (lf 11879702695) (lf 1080987069898670224) (lf 1859763)) (node (lf 117110136316053) (lf 32988906012692) (lf 1117015867454554264) (lf 3252619)) (node (lf 14966595739) (lf 11658900736126696767532) (lf 1876069) (lf 3326259))) (node (node (node (lf 13221666949) (lf 136349106503696) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487942) (lf 15906513101) (lf 7449927759)) (node (node (lf 26940249612297) (lf 117661971955796) (lf 26940249612297) (lf 26940249612297)) (lf 62125695672361) (lf 1744981) (lf 8389615707)) (node (lf 10268893331) (lf 1107986125593821334) (lf 68725718605909) (lf 3244303)) (node (lf 1297071879269580816) (lf 9298023808194401697964) (lf 1062977070777794724) (lf 3293509))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 483375) (lf 4058707078566841466894) (lf 508967238280806448)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 52232641470535) (lf 563017030879117372)) (node (lf 1253401) (lf 16711590041) (lf 6376087639) (lf 3277083)) (node (lf 12953329809) (lf 12953559201) (lf 9076843046387410583718) (lf 3260753))) (node (node (node (lf 84122371432583) (lf 125356405981236) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 46732801122323) (lf 3691405331) (lf 9076798002144061472918) (lf 141304224751809)) (node (lf 1532059) (lf 483355) (lf 53332622934096) (lf 3309863)) (node (lf 10773348927599370608644) (lf 125358554259588) (lf 1117024664621449384) (lf 3162467)))) (node (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (lf 10846928735012546469894) (lf 1794255) (lf 139104127590573)) (node (node (lf 1216014783430647814) (lf 126456722931776) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452263) (lf 6107603027) (lf 16712130775)) (node (lf 117110136283269) (lf 12685058213) (lf 6241869851) (lf 3326211)) (node (lf 14966546575) (lf 12685107381) (lf 59930162274341) (lf 3309885))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 26940786663433) (lf 15906480269) (lf 132507192058063)) (node (node (lf 2951623176328392572936) (lf 131955623329876) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 62126769446953) (lf 50583239802948) (lf 16980599003)) (node (lf 12282175639) (lf 16711606453) (lf 68725718556749) (lf 3227925)) (node (lf 1319057) (lf 532535) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 14027448463) (lf 141303419363565)) (node (node (lf 3422740499) (lf 136354743648356) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 51682885648406) (lf 141304224653501)) (node (lf 18143619751945) (lf 864791196094234776) (lf 15101321435) (lf 3244321)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 136904835916005) (lf 3227987))) (node (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 12396644407632502292496) (lf 811091)) (node (lf 46732801122309) (lf 12550840499) (lf 119311441764505) (lf 141303956250849)) (node (lf 14698373275) (lf 12550824091) (lf 53332488618016) (lf 3244331)) (node (lf 125905424130181) (lf 1468229559387799623) (lf 62129722662957) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (lf 1026919682631073957) (lf 127007486173319) (lf 68726792429613)) (node (node (lf 756688309946753156) (lf 123157516910646) (lf 756688309946753156) (lf 756688309946753156)) (lf 3288719399) (lf 132506252353741) (lf 2023651)) (node (lf 117108257235091) (lf 837769598330101906) (lf 123709622493337) (lf 1157563659344281792)) (node (lf 12684845197) (lf 68723839311931) (lf 1153045214564843680) (lf 3211569))) (node (node (node (lf 10000343173) (lf 1179664) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 7315529805) (lf 1135037413527748780)) (node (node (lf 13892722831) (lf 1753174) (lf 13892722831) (lf 13892722831)) (lf 26941189333009) (lf 14430150867) (lf 2039929)) (node (lf 47830433718279) (lf 3691405351) (lf 16846151899) (lf 3293449)) (node (lf 122056529330318) (lf 12953559213) (lf 130307766132933) (lf 3309887))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 26391030824968) (lf 7449747535) (lf 131407076245678)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494649641645491191824) (lf 119311307415701) (lf 68727732019293)) (node (lf 12282159251) (lf 16711606441) (lf 12839492374438441812044) (lf 3211543)) (node (lf 15100813465) (lf 1581121) (lf 131407277777063) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 138549740404776) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 14966972559) (lf 141303419347177)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 119311441649815) (lf 140754468831420)) (node (lf 14563877015) (lf 1116998272785121432) (lf 14967038159) (lf 3227941)) (node (lf 29139809902597) (lf 1459221259950268420) (lf 136905372803301) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 126457663250566) (lf 139104396091621)) (node (node (lf 11611021453) (lf 136351656640566) (lf 11611021453) (lf 11611021453)) (lf 7449468967) (lf 1080987069898670284) (lf 2056403)) (node (lf 10268876933) (lf 29140480991253) (lf 1008925627905638552) (lf 3187075)) (node (lf 103364831690892) (lf 68723839311917) (lf 6913040483) (lf 3162419))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 127005338427527) (lf 6241755149) (lf 62129856897071)) (node (node (lf 13892968591) (lf 1966192) (lf 13892968591) (lf 13892968591)) (lf 62125695688721) (lf 14430134419) (lf 1153058410315186392)) (node (lf 10256632912558071889926) (lf 30239925518358) (lf 1126021967331868826) (lf 3260685)) (node (lf 53328528744465) (lf 139100905971885) (lf 1062977070778040484) (lf 3195205))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 7449862223) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 117112082825364) (lf 68727664902204)) (node (lf 14429642887) (lf 16711688373) (lf 53332690001999) (lf 3162395)) (node (lf 10805780625) (lf 35738221944865) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 116560312827956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009357) (lf 62128917192783) (lf 8892402629997261095088)) (node (lf 1220629) (lf 3959857203) (lf 8191327264458147414166) (lf 8188182622)) (node (lf 155035032051730) (lf 4094124059) (lf 53332690051105) (lf 3211559)) (node (lf 55528894341157) (lf 125908377182341) (lf 1080992019110461608) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 181425459019852) (lf 139104396091565)) (node (node (lf 13758472325) (lf 117660629778496) (lf 13758472325) (lf 13758472325)) (lf 11879702671) (lf 1080987069898653840) (lf 1728691)) (node (lf 12147925125) (lf 29140413874196) (lf 6376104027) (lf 3260675)) (node (lf 14966595735) (lf 11658900734477227950124) (lf 59930162520133) (lf 3178813))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 14027432077) (lf 7449927727)) (node (node (lf 44532435656713) (lf 123159530176596) (lf 44532435656713) (lf 44532435656713)) (lf 35737416605713) (lf 51132995625029) (lf 8389615675)) (node (lf 100615582834835) (lf 12953510069) (lf 53332555767885) (lf 3293455)) (node (lf 1297089473536073752) (lf 4362559543) (lf 1892455) (lf 3342661))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (lf 163831125229612) (lf 14027448519) (lf 508967238280806448)) (node (node (lf 3422724115) (lf 138553498501216) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 47834326425623) (lf 68726725247036)) (node (lf 18143619768341) (lf 12953395353) (lf 6376054863) (lf 3293467)) (node (lf 15100813457) (lf 17248559293) (lf 9076870068535266164902) (lf 3293521))) (node (node (node (lf 92918464454791) (lf 126455917625396) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 53331750395921) (lf 1007715)) (node (lf 29138736029701) (lf 3959840787) (lf 9076798001593970114710) (lf 141304224686305)) (node (lf 1794203) (lf 3959840795) (lf 436900847076114464) (lf 3326247)) (node (lf 95119098552453) (lf 1630279) (lf 1941613) (lf 3195235)))) (node (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (lf 10847144907794660253702) (lf 14631420108) (lf 130307497500845)) (node (node (lf 9731956871) (lf 131954281152576) (lf 9731956871) (lf 9731956871)) (lf 16040452239) (lf 5704933395) (lf 16712130743)) (node (lf 1237015) (lf 12685058197) (lf 6376087635) (lf 3350935)) (node (lf 87971266216078) (lf 139100906021045) (lf 59380406698052) (lf 3326269))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 26940786647049) (lf 1062963875027648652) (lf 132507192058031)) (node (node (lf 2951695233922430500872) (lf 136353669906516) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695639569) (lf 50583239802900) (lf 16980598971)) (node (lf 14429659287) (lf 12953510057) (lf 12839366271999406669900) (lf 3277077)) (node (lf 1581217) (lf 532527) (lf 60480052543558) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12483674284) (lf 14966972615) (lf 132507192107217)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 47834259308566) (lf 140754468946156)) (node (lf 17593863946260) (lf 1116998272919437480) (lf 123710025162959) (lf 3293473)) (node (lf 123708011454609) (lf 1613893) (lf 128108608659625) (lf 3277139))) (node (node (node (lf 92919001391241) (lf 105565330604086) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 12396716465226540220432) (lf 811059)) (node (lf 10182836929063844724740) (lf 12148170899) (lf 136904298930391) (lf 141303956250817)) (node (lf 10805797013) (lf 16845856923) (lf 141302345490649) (lf 3260715)) (node (lf 99517413499013) (lf 1468220762757849094) (lf 68727060930637) (lf 3178861))))) (node (node (node (node (node (lf 141838207991812) (lf 3342701) (lf 141838207991812) (lf 141838207991812)) (lf 1026915284316102788) (lf 127008023044231) (lf 13429734148748914294828)) (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 401455) (lf 123709085556881) (lf 2023635)) (node (lf 12147925139) (lf 1482805) (lf 136903762026649) (lf 1157563658807279808)) (node (lf 12684894357) (lf 68723570860085) (lf 9445746397715736690848) (lf 3244337))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 6241755205) (lf 1957999)) (node (node (lf 113811198713999) (lf 1835104) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688745) (lf 14698586323) (lf 16712130777)) (node (lf 47832447000599) (lf 3691405335) (lf 14967070875) (lf 3326217)) (node (lf 122056126677134) (lf 139101174472877) (lf 128108474179749) (lf 3326271))) (node (node (node (lf 4764917767) (lf 125354526933016) (lf 4764917767) (lf 4764917767)) (lf 11342766245) (lf 6375989319) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 118761551708356) (lf 68727731888189)) (node (lf 14429642899) (lf 16711606425) (lf 1826911) (lf 3277079)) (node (lf 12953329809) (lf 4362575921) (lf 128108608413863) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 100067638165556) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 16040714383) (lf 132507057660081)) (node (lf 12013756563) (lf 8855301943827497320616) (lf 135804250415255) (lf 1007727)) (node (lf 10805780629) (lf 1531963) (lf 1008928926708973774) (lf 3309861)) (node (lf 55528894308389) (lf 125908377247941) (lf 132506789388457) (lf 3277149)))) (node (node (node (node (lf 9798992004) (lf 3285391) (lf 9798992004) (lf 9798992004)) (lf 25841275035655) (lf 647245) (lf 132507057823949)) (node (node (lf 13758505101) (lf 138550679928886) (lf 13758505101) (lf 13758505101)) (lf 385039) (lf 1008921229322190992) (lf 2056371)) (node (lf 14295441557) (lf 33538661720085) (lf 1117012018962530456) (lf 3195139)) (node (lf 103364428988556) (lf 68723570810925) (lf 194620404039779) (lf 3227955))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 127005875298439) (lf 3984911095072614285324) (lf 7584211023)) (node (node (lf 927837190414786694) (lf 2031736) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 14698569875) (lf 2056315)) (node (lf 10256777027746147745798) (lf 12282388647) (lf 53332555817045) (lf 3293453)) (node (lf 53330676293657) (lf 16980091061) (lf 1044961022799544484) (lf 3227973))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 6375989263) (lf 62129789829200)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 118761551593620) (lf 68727664771132)) (node (lf 14429905047) (lf 12148088985) (lf 6510338135) (lf 3195163)) (node (lf 12953329817) (lf 35738154827808) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 117659824472116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315365933) (lf 53331750412305) (lf 9445818464107209818288)) (node (lf 29138736029715) (lf 3557187603) (lf 9076798002144061571222) (lf 141304224751857)) (node (lf 155037179789339) (lf 8254890043) (lf 53332689952801) (lf 3227943)) (node (lf 55528894275589) (lf 116561924366468) (lf 1117020816129425576) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 1695949) (lf 132507057627309)) (node (node (lf 13758734477) (lf 123158187999296) (lf 13758734477) (lf 13758734477)) (lf 16040468655) (lf 1728595) (lf 1126035161941164210)) (node (lf 14295408773) (lf 32988905898004) (lf 6241869907) (lf 3293443)) (node (lf 10403111055) (lf 12953559227) (lf 59930162520101) (lf 3244349))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 15906480325) (lf 7449731119)) (node (node (lf 44533509529617) (lf 125358553464916) (lf 44533509529617) (lf 44533509529617)) (lf 62126769446957) (lf 51132995624981) (lf 1007707)) (node (lf 118207768879251) (lf 12282405033) (lf 68725987057749) (lf 3178773)) (node (lf 1297089473536073744) (lf 532539) (lf 61029808365639) (lf 3162439))) (node (node (node (lf 11208417415) (lf 1376296) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 14966989007) (lf 62129789599792)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 52232641372183) (lf 141304224768237)) (node (lf 13745439023113) (lf 16711688361) (lf 12913153249393756520526) (lf 3326235)) (node (lf 15101075617) (lf 17248559281) (lf 9076870067985174806694) (lf 3342673))) (node (node (node (lf 92919001325703) (lf 131953475846196) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 62127843418129) (lf 1007699)) (node (lf 46730922074117) (lf 11289668611578937106450) (lf 123709622509781) (lf 141304224686273)) (node (lf 12550627475) (lf 12685107355) (lf 53332622934048) (lf 3162411)) (node (lf 125905692598437) (lf 56630687948871) (lf 68727060930661) (lf 3228003)))) (node (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 10847144912193109417990) (lf 1679437) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 136352327729216) (lf 96216999387271) (lf 96216999387271)) (lf 1071953480082833550) (lf 6107619411) (lf 16577781975)) (node (lf 30238247673875) (lf 12148056213) (lf 8255168603) (lf 3178761)) (node (lf 999887088542466190) (lf 16980091067) (lf 59380406698020) (lf 3211583))) (node (node (node (lf 4764803079) (lf 1245208) (lf 4764803079) (lf 4764803079)) (lf 26391030841380) (lf 1695823) (lf 132507191861423)) (node (node (lf 2951695242168969052172) (lf 138552693194836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 62126769446929) (lf 46734747664404) (lf 16846119099)) (node (lf 100615582834823) (lf 12953510041) (lf 12839492374438441861204) (lf 3293461)) (node (lf 1843361) (lf 483383) (lf 60480052543526) (lf 3342663))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 16040714439) (lf 132507192107185)) (node (node (lf 3025491222364862709779) (lf 131956831289446) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751733905) (lf 51682885550102) (lf 1153060609606910140)) (node (lf 13745371906056) (lf 1116998272919437464) (lf 15101321431) (lf 3326241)) (node (lf 1351717) (lf 55531042086981) (lf 136905372803303) (lf 3293523))) (node (node (node (lf 756683911430455428) (lf 1490998) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218125) (lf 132506252353743) (lf 679987)) (node (lf 10182981044251920580612) (lf 12550856883) (lf 123709622509721) (lf 141303956119745)) (node (lf 12684894363) (lf 1126003273486450842) (lf 1153045214564909264) (lf 3309867)) (node (lf 125906229502117) (lf 1468229558850871302) (lf 68727060930605) (lf 3195245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239e1fb854d09b1 0x23a60398079001d 0x136a475c0f902b9 0x19dc25d48ed8932) (w 0x10e404c48ef8d96 0x23ce07c831291e3 0x1a400348f585d6 0xf0412a48f780ca)) (q (w 0x1c4438988f98ef6 0x1a4c2e748fb800e 0xcc1f848fd8d12 0x1b7426384c90c1a) (w 0x107247fc4a70d76 0x240e2b089018ab6 0x3a482c67f09b5 0x132401989078212))) (q (q (w 0x1a342644909898e 0x126425e490b8dba 0x13bc34f840c921b 0x4e4007490f89da) (w 0x13ca099c1331223 0x1dc2276c4ed0d0e 0x183443944f3901e 0x22da3b8c87710f6)) (q (w 0x244e45d88bf0c1a 0x215248ac6830db9 0x16f21a7c34f0696 0x141c45149178b1a) (w 0x229a48cc83f115e 0x142641f88af0a12 0x227a48dc1130991 0x1f0a48ec8d30396)))) (q (q (q (w 0x203c401491f9032 0x24860e2816a9007 0x248e45385051145 0x249645384ff1149) (w 0x249e42a834310f9 0x249c19f835510a5 0x20dc19e883c924f 0x1bb2493c9271076)) (q (w 0x24ae22889298d62 0x13ba496c0130629 0x19dc376492f8abe 0x20f2499c4d91263) (w 0xd3e1a788370692 0x1d3a49ac499097d 0x6e40ce474f9032 0x4be3a2812e926f))) (q (q (w 0xc52169c2d304b9 0x44c435493985d6 0x44c45e493b9146 0x1834372493d90f2) (w 0x1c6638c8748927f 0x10543bf87ef0f91 0x42c007474984aa 0x112c22889329283)) (q (w 0x25161d186e09287 0x1e0612a871d0f01 0x16824a3c4a50991 0xebc37049498cfa) (w 0x253635e825c9297 0x1d2a4a7c1b902d5 0x2546096874b8e3a 0x22924a9c6130dc9))))) (q (q (q (q (w 0x13c24aac8af0a02 0x73c44b49578d2a 0x17d4372495983a2 0x25762af84ec92b7) (w 0x12fa4afc103001d 0x1dfc12a49618cfe 0x12bc0bc852c8eff 0x185416b867282f3)) (q (w 0x4fc09a800e92c7 0x4fe20088a4826b 0xd34118825b0609 0x46c4a0496586ae) (w 0x259e0f383169283 0x3a4b4c2eb0625 0x257a4b5c111020a 0x1ac4367495f821a))) (q (q (w 0x25be35886cc92db 0x149436049718bea 0x25ce25289088a4b 0x25d641c833b1075) (w 0x25d41a3835310cd 0x25de293856692eb 0x25e60d2819d08ba 0x13624bdc6bf0d2d)) (q (w 0x19fc189497d8a9e 0x2606070800e92ff 0x18e420a891f1015 0x102a4c2c3bd1307) (w 0x1c424c3c05b12e6 0x6f40d24989902a 0x16bc13d86229317 0xeb412e498d8b56)))) (q (q (q (w 0x26243e2498f873a 0x18e24c4c415000e 0x1ac43768991877a 0x26561f6898c9327) (w 0x1f124cbc2eb0621 0x19d42cf4999902a 0x26760ba852c9337 0x9724cfc6190b59)) (q (w 0x10f24d0c39f0762 0x974007861f0066 0x5d40b980e3083a 0x268e4d08191031a) (w 0x107400786bb02f1 0x5e64d1808f0116 0x97400780310501 0x6440c686bd01c6))) (q (q (w 0x10cc21a80c30dc6 0x2bc4d08179091a 0x79c2d040c38532 0x5e638e871a81c7) (w 0x1f0238dc2fd01d5 0x22420a8729102e 0x12ec33d859c8e3b 0x454083800e934b)) (q (w 0xc8c1c58974934f 0x26a617f869692eb 0x26ae2b483c50e0d 0x26b634b852b0d81) (w 0x26be18c832f06b5 0x13624d8c1e7047d 0x34c0b649b38932 0x1ac436549b5897a)))))) (q (q (q (q (q (w 0x26e633d84be936f 0x168a4ddc6bb0d2d 0x17dc44549bd83ce 0x185c20e49bf910e) (w 0x185e338866b08aa 0x270633882750cd1 0xf3a4e1c4f90d59 0x49c26f49c58716)) (q (w 0xfd42a7887f138f 0x272e2a789c69393 0x21fa4e6c3411391 0x274644889cf8776) (w 0x274e1e782bb10ad 0x1b324eac86b0716 0x6bc4ea49d78bfe 0x5cc0d349d59122))) (q (q (w 0x115422e89c104ba 0x270644e840b08c2 0x22b433882a1079d 0x102c2e585c708aa) (w 0x6bc02d886b0716 0xcc419d89d51382 0x273402d89d10456 0x27062e385cb114a)) (q (w 0x271e4e789c710f9 0x8941ab89cd8a9e 0x27061fa88a51382 0x1a644e089c31145) (w 0x15e24e0c83f0b8e 0x17d436549d588f2 0xeec44849d98b5a 0x21fc4eec35713b7)))) (q (q (q (w 0x9524f0c22513bf 0x1c4438989e38ef6 0x1c4400349e5800e 0x19fc25e49e78e26) (w 0xa4c1ed49e9862a 0x3e429b89e893d7 0x22a24f6c9c1107e 0x27b40ef81e713b2)) (q (w 0x270429b85c90b8e 0x27b64f088570d62 0x1b044f7c52b01d5 0xc7c1008697001e) (w 0x69a4f8c25b0632 0x259434b86c10a56 0x27c41ad82030016 0x8c412b825b0532))) (q (q (w 0x10cc31249f18d86 0x1b02312c66b0ce2 0x80c20c89f384b2 0xcbc19d83ef0d2e) (w 0x16b42d589f1006a 0x1b0c35886cb0bea 0x27d60b981a093e3 0x27de25985690a19)) (q (w 0x27e645485f71159 0x8c412b82930c4a 0x27844f6886b0676 0x171c2e586c300b6) (w 0x270429b86b10d96 0x27ee035816093db 0x138c27284e113e1 0x278435689ed13ee))))) (q (q (q (q (w 0x1a644e084b30a6e 0x27062e485c700b6 0x25ea4f6c43107dd 0x27de20e89f18956) (w 0x1b3a4fec0350405 0x14dc43589ff8716 0x280e3c088129403 0x2804502c33b139d)) (q (w 0xd444354a018d62 0x282621486ca940f 0x21fc505c22510ad 0xfce01a83f2941b) (w 0x972507c0ed0981 0x5cc0c64a118446 0x285607c89389427 0x224250bc17304b9))) (q (q (w 0x17dc3654a198dfa 0x224437e88ad1437 0x28764e086b10a6e 0x22a250fc3411121) (w 0x64250eca01143a 0x80c0188a21805a 0xf641a0823104ae 0x27641c08891048e)) (q (w 0x16c50e86b10d9e 0x14dc4e085c90b8e 0x10dc1f749d99402 0x288e19d8230943b) (w 0xc4a512c0f913d1 0xe2c07c8a278cf2 0x19dc3654a2993fe 0x19d42ce4a2b897a)))) (q (q (q (w 0x1f163e28414945b 0x276450c834d0e0d 0x270436185691402 0xeac1cd825c93b3) (w 0x28be34783209403 0x9dc1014a319296 0x16ac01a86e50636 0x26be12389ae9467)) (q (w 0x81251ac6191465 0x8c251bc31b04ee 0xd341a0820504ae 0x2c4b24a39848e) (w 0xcbc18c89af0406 0xaec11f4319848e 0x184c51c88ad1122 0x1a5c35d841d146a))) (q (q (w 0x77c105827b0632 0xc6634c824710ae 0xc645198a370dc9 0x1a6435684e1048e) (w 0x10042e485c700b6 0x259615d89b08633 0x215c456886b1152 0x28d60d785789467)) (q (w 0xfcc21e846b1122 0x258418a43f38966 0xf7443580f91473 0x9e42a383f30b56) (w 0xcec198825d121e 0x17242e3805b0456 0x100420e883f03be 0x28ee0dd80c487e7))))))) (q (q (q (q (q (q (w 0x1aec35e83f313a1 0x1aac2e486990d2e 0xfce18c86f3135e 0xd42d58a370dc5) (w 0xfcc34684ad001e 0x91c2e485c700b6 0x81419d89d087e7 0x1a5c255841d0c32)) (q (w 0x26bc1f986d704f6 0x10042e48699048e 0xc52102c3190de6 0xdec0d3424781f2) (w 0xc1218cc6bd0d2e 0x23414040e781ce 0x1c3438f806e87e7 0x20924d7c0070e16))) (q (q (w 0x22c0c84a3788f2 0x28fe1748320947b 0xd0411882991315 0x1bcc35684e309ca) (w 0x1c4447b498b80b6 0x186c2d64a418e26 0x97419d8a331487 0x1a6418c89d10456)) (q (w 0xc6644886470416 0xe04371861f142d 0xcec43580f912ce 0x22a442b805b0462) (w 0xebc0be83208c3f 0x267c30f822b06b6 0x1a3434a84ab083a 0x17240d281a70632)))) (q (q (q (w 0x27844c582050802 0x81634c85c7107e 0xa6405781bb0185 0x100402d8569040a) (w 0x53c4e740c38c8e 0x2440dd89a2840b 0x11ac23c825d104a 0x8ac34b8a350d7a)) (q (w 0x158c4e7841d065e 0x814061854709d2 0x224420085c900b6 0x1a642e3883f1316) (w 0x39c0d3409193c2 0x1a5c1dd8891069a 0x19ac309841d0d76 0x21fc12d82990526))) (q (q (w 0x1b92061c6ef0462 0x974309861704e6 0x1a5c35d86bd083a 0x1384061822b065e) (w 0x1bbc35684e309ca 0x171c02d8699115a 0x24420085c90b96 0x1c2c003409193c2)) (q (w 0x24445840c38e1a 0x47426f409193b2 0x12641fa897c81cf 0x9ce0918160840b) (w 0x206418cc79f0785 0x1072270c4150f86 0xbfc1bf44e382ea 0x81610288a489d3))))) (q (q (q (q (w 0x81230bc54f0aed 0x6f44f540918122 0x8ac4e842058752 0x1c2e4d086e08c3f) (w 0xa4431c83b71405 0x3d40b1470d8dda 0x1c4400388f71317 0x21ac12a877b0e26)) (q (w 0x97412f8857035e 0x1a5c1db83bd0d7a 0x137c24b84a1024a 0x17241fa854f09b2) (w 0x16c118832f0676 0x224430f883f0d32 0x187e22a840a8b93 0x172411283f51399))) (q (q (w 0x13e445245c9907e 0x1724389c8a30e23 0x171c34c86ad0122 0x1dee175832c8b93) (w 0x1ab427c89c91149 0x1a642e483411146 0x1726048883f0b8e 0x2292048c0911145)) (q (w 0x3b426448f78a9e 0x3c01984c69347 0x129427784c901c2 0x23dc02d869909f2) (w 0x129448748f78a8e 0x16c19888a50802 0x27263798890921f 0x13224e6c6ab0b91)))) (q (q (q (w 0x125c0d281a702fa 0x117423083f512fa 0x261a4ecc4d10816 0x16c4ec890f08ba) (w 0x243e4e683310122 0x16c48484a51149 0x24447b83f5138e 0x20fc2e486f3121e)) (q (w 0x21f44e5889491ef 0x243c47b84f9139e 0x1724379883f07ea 0xfb42d745c98122) (w 0x8ac1a689d091ef 0x5fe0bf81a69213 0x243e02d84f912e5 0x288a4b9c035001d))) (q (q (w 0xd4602d83511212 0x242484c1e70481 0x16c2054987921e 0x27360b8818a938f) (w 0x261c4e5813f138d 0x261e43f83f5107e 0x1b3a4ecc08d0195 0x1d324f0c3130cf2)) (q (w 0x243c4e3474d902e 0x261e1a08986921f 0x22424e3c2dd0195 0xfb42674987930e) (w 0x28ce2e488b09447 0x216a51ac0eb001d 0x153c09f4a458a9e 0x291e1c5896c827f)))))) (q (q (q (q (q (w 0xc0434b4a499466 0x202c4c94a4b8952 0x4fc20a87c31032 0x26ac323843f0b6a) (w 0x28cc52485390a62 0x5c4075413f8b92 0xc044d5c1091327 0x4fc4354a338952)) (q (w 0x22c209fc98706a2 0x4fe2e4813f1382 0x243a1a8c9c30815 0x1b42048c091027e) (w 0x23c246413f8d62 0x21aa2e4c0c5019a 0x1e4063435386a6 0x1b461a3809080f3))) (q (q (w 0x267c487c9fd0b55 0xfbc2d749878c32 0x1a5c182800b0406 0xc164c3841d0d76) (w 0x261c18284ab0839 0x2441ac89d0860b 0x1bbc33840918da2 0x261e0ba818a8da3)) (q (w 0x18e24cfc1b90349 0x129427749c19406 0x29261dd88949407 0xdee1be837b0d2d) (w 0xdf62ff838f0d99 0x1fb620a891f0fd9 0xeca03cc08b00f1 0xa64057437786ee)))) (q (q (q (w 0xece08e84dc815f 0xe5e1cb83a504b9 0x1ab248fc6310dd9 0x11842714a4d8a0e) (w 0x293e48181a50342 0x16b2528c677097d 0xf742674a53886e 0x295e22a858094ab)) (q (w 0x132a52cc5f50ca1 0x19f42cf4a5b894a 0x143252fc31514bb 0x19ec2de4a618802) (w 0x332532c4dd14c7 0x18a43764a678146 0x176c2c885d294d3 0x15642754a6b8d32))) (q (q (w 0x12b42784a6d8956 0x3a537c6a30292 0x19d43654a718292 0x29d6035882494e7) (w 0x1eb253bc6290b85 0x117c32147ad9032 0x29ee13c819094f3 0x29f631986350e91)) (q (w 0x173a53fc67b0b81 0x18a42de4a818b22 0x2a1631486509507 0x2a1e23f855d0b0d) (w 0x1b32544c5590b05 0x28c14f4a8b8bee 0x29fe53f84dc951b 0x280a547c17306fd))))) (q (q (q (q (w 0x5cc0c54a0389ee 0x22ec31488b89523 0x2a5637c894a9527 0x69254bc0510ba5) (w 0x10cc2c44a998a8e 0x5e60bc80069537 0x16442ec869f0ba5 0x2a7e05181a4953b)) (q (w 0x1a5a550c58d0b7d 0x16342e04aa386f2 0x17d435786e2954b 0x2aa613882e6954f) (w 0x2aae02780530189 0x2ab645682bd1049 0xe661d3839904b9 0x1b72557c5910b99))) (q (q (w 0x26643d74ab18b4a 0x17f44ccc3e5082a 0x1a2c2d84ab38bee 0x25343704ab58dba) (w 0xb413c8206956f 0x23c601788f09573 0x270a057c053015d 0x73403c49c38d36)) (q (w 0x293e0df8a4e80f3 0x1a4a1c5551285 0x1c3c00347178e2e 0x1e38a80068e1f) (w 0x95238ac77704a9 0x1df412a47778ef2 0x1de63c782f684ab 0xbda3bec79105ed)))) (q (q (q (w 0x1e4c17b478d8f1a 0x1e3e3e0841485ef 0x10523c8c7c30829 0x1f2420a47938f8e) (w 0x10563e584148f83 0x128a3e1c7df0945 0x1f7425147c78fb6 0x128e3ec84a28f93)) (q (w 0x163a3e5c7f70b1d 0x1fd42c747d98ff6 0x1f763fc858e8fb7 0x1d0a2c7c7f30b1d) (w 0x205c3b54743902e 0x1ede40b87b68ed7 0x1c523efc8171011 0x205c3c64715902e))) (q (q (w 0x1e3e40b878e8f1b 0x163a251c8170945 0x206439c458f902e 0x1d8e40c87628e73) (w 0x1ffa3f1c8190fc5 0x206438747f39032 0x1dde40c87768e1f 0x1f6a3c8c8190f21)) (q (w 0x205439147db9032 0x1cee40a873a8e47 0x1dba3b2c8150ec9 0x20543d7476f902a) (w 0x1eee40a87ba8f5f 0x1f1a3bcc8150ef1 0x20543e547c7902a 0x1ec640787b08f97)))))))) (q (q (q (q (q (q (q (w 0x1e22396c80f0e59 0x203c3e94789901e 0x1e40780068fa7 0x1e4a12ac80f04a9) (w 0x1fbc3924793901e 0x1cbe3f7872e8e4b 0x1cfa39ac7ef0e69 0x1fbc3aa473f8fde)) (q (w 0x1d763f7875c8eab 0x1ef23d9c7ef0f65 0x1fbc3ea47bd8fde 0x1fa63f787e88fab) (w 0x1f0238bc7ef0e2d 0x1fbc3e147c18fde 0x1e9e3d487a68f87 0x1d5a3b4c7a90ed1))) (q (q (w 0x1ea43ba47578f52 0x1c9e3d487268eeb 0x1e723a0c7a90e81 0x1ea43af479d8f52) (w 0x1e2e3d4878a8ebf 0x23fa17bc7a905ed 0x79c52f47a98832 0x79c4a483108fdf)) (q (w 0xbbc17689e48feb 0xc5c18981e50fef 0x1fee52e83108ff3 0x8943ffc6a10ba5) (w 0x188413e86e09013 0x133c21b868d101f 0x1d2240ac90b0992 0x167c2d082650852)))) (q (q (q (w 0x21dc3148874902f 0x203e40786dc9033 0xc4247fc4c7086e 0xf74266494983ce) (w 0x2a2c33c894894bb 0x2aee3d583e294bf 0x167c2ce878f03d2 0x2afe15d83ce957b)) (q (w 0x167a560cab90321 0x126c4c44a7394e6 0x11cc2bd4ac3893a 0x2b1e13d8620958b) (w 0x2532564c9610625 0x253637286e104ea 0x2b2e108821713c9 0xb6616c82cd04b9))) (q (q (w 0x972566c11f13cd 0x8542df4acf811a 0x175a568c58d0c52 0x78c3bf4ad38c86) (w 0xf0419583bf047e 0x11b4239841495ab 0x47c38b8ad495af 0x58c0ae806900ca)) (q (w 0x2b6635b852095ab 0x2b6e2b8856f15ae 0x195c2cb86e70d01 0x34c06b8adb0cb2) (w 0xefc3c0877f0e2e 0x84c106832105d2 0x90c0ef81e303d2 0x34e076815b048a))))) (q (q (q (q (w 0x2b6e121832b02bd 0x145c28d82f301bd 0x5642b984150e2e 0x1e043bf806900ca) (w 0x146e1df8adb0dd6 0x2b5c56ec6b70dd9 0x2b862b7864d15bf 0x1884571c68f0dc5)) (q (w 0x2ae4046808f0642 0x17e43274ae58322 0x152c37587c115cf 0x1dfc57085730aa2) (w 0x13c2570c3bf0f02 0x29420e4ae98d1a 0x2b762a58adc95d7 0x1052576c64d15ae))) (q (q (w 0x15442a586eb15ce 0xefc3c08aed0af2 0x2bc610a8aa095df 0x2bce35e82fb151d) (w 0x90a57ac3db05b2 0x262257bc1610656 0x1abc3704af9823e 0x195c375857895f7)) (q (w 0x1c543ca839495fb 0x11cc56184bc95ff 0x146a580c57108da 0x195c2fd85f90c5e) (w 0x1a40328b010cb2 0x34e1e080d315b6 0x126c35b89b50a41 0x9543c0875315ae)))) (q (q (q (w 0x1940ad8b008a37 0x1f74340475380d2 0x194456187170dce 0x854109832501e2) (w 0x90c56d801b04d6 0x11cc28d8753048a 0xf042b8856f08da 0x8b402e49b5877e)) (q (w 0x2740a6840704ba 0x2b6c007825f00be 0x3b408a81070f02 0x1b8c57284150d7a) (w 0x235c2b985350a5e 0x17d4314862f0dd6 0x20b44da86590cae 0x6a4323823501a6))) (q (q (w 0x2c061df83c1035a 0x7a410980f113c9 0x9141218adb03c6 0x158c255899c95b7) (w 0x51c0754b038d76 0x41c0b882fd095a 0xcd4580887e960b 0x2c2616c8820960f)) (q (w 0x5b4297854b15b1 0x2b0c4f387510f8a 0x2b6c07b80f100ca 0x11b41df83c115aa) (w 0x3a3a8cafd08e6 0x27456cc08b160a 0x1d4441680cf019a 0x17c57e847908d6)))))) (q (q (q (q (q (w 0x20b2585c3d715ee 0x11e45858751038e 0x1d1a585cb0715fa 0x114586c131000e) (w 0x58412180f701e2 0x2740074b0f82c6 0x33c066808b1623 0x11ac5828b0f00be)) (q (w 0xcd44104b1395fa 0x2bf423c8b13162b 0x2c5e0e988209627 0x2c2c1eb83d91625) (w 0x182a583c8a3160e 0x1302585c7c1100a 0x48c0bc4b138852 0x58c0b080f701e2))) (q (q (w 0x47c078815c9633 0x1a403281789637 0x105258ccb1b1632 0x15ec2bc85350aa2) (w 0x2c7e58c8b1d95ae 0x1a02590c335110d 0x34c3a84b238b2a 0x34c19a888281a7)) (q (w 0x228c58387519186 0x2c9629784ba960f 0x2c7c56187b507ca 0x1940348b1901a6) (w 0x2bf4239846d15ee 0x2bcc58440d39602 0x6a40d683db066a 0x14bc2a5857695e7)))) (q (q (q (w 0x2c9e10f823e9613 0x1a043148b298b32 0x17d43578651123e 0x15ac1f286e50dc2) (w 0x57425e84bf01b6 0x19456189e701e2 0x1dd458787af00d2 0x11cc2368b1d0f8a)) (q (w 0x2bcc57ecafd1612 0x1d444518b0701a6 0x256c32c40d39146 0x2c1e2cc86808ea3) (w 0x166c3178ac3097d 0x1d4c32c86570bf2 0x90c00a806502b6 0x82c1994753847e))) (q (q (w 0xbe40a787531657 0x2264580887d0d46 0x2b5a3a9c1af112a 0x1d4457e8b191612) (w 0x191c2b487090ea6 0x692069c0d31146 0x14d45624751813a 0x2b9413f88f08ea7)) (q (w 0x4643718191099a 0x191c11a8ac58d1e 0xc8257ec4a50352 0x2c0608c81911572) (w 0x2bf60d4823515fa 0x15ca596c11915c9 0x2cb44144b2f8dd6 0x6a40d68afd165b))))) (q (q (q (q (w 0x2c0257ec647046a 0x1c39e4ac5958a 0x2b140e98a749603 0x191c57b84a5046a) (w 0x167c0f483e29663 0x12945624b338b3a 0x2cd611a8647158b 0x1f842a14b3781a6)) (q (w 0x113428a8b398f1e 0x15e432c86570856 0x2cee25986c30af6 0x2cec23c8b17166d) (w 0x34c57e83351662 0xc8401a83f095fb 0x1b94266868f086e 0x1c2425281190dc2))) (q (q (w 0x34c3238569162f 0x29044f140d395fa 0x20a2520c3b915ee 0x34c4524af783a6) (w 0x2bf608c84c881a7 0x2cc62b285630839 0x2a0a59bc1e30b3d 0x166c32c4a838b1a)) (q (w 0x34e1d780d29677 0x1bb259ec57115c1 0x2cfe3278aa7954e 0x14bc2b684150c5e) (w 0xefc57087810a6a 0x2b8615982a7167a 0x15c42b783bf0a35 0x182c317864e8a37)))) (q (q (q (w 0x201c29a852f082a 0x2d06109832c967b 0x3c40aa867f13ce 0x10a426084bb01ee) (w 0x154437587c10c9e 0x278c59e85730a96 0x146c1df87810efe 0xacc15386c315c2)) (q (w 0x2b8635c83c28a37 0x5343a84b3d8f4e 0x2d0e19a887e8ea3 0x2c8444c4b459122) (w 0x2d1e15d8b449643 0xebc45180d30a36 0x2c560e38b148a37 0x2d1c58fcb09163d))) (q (q (w 0x146e28d88a301a6 0xcb4566c1231599 0xbcc080815e968f 0x9040f48b47064e) (w 0xaec44843278e76 0x2bb41df87809693 0x2d2e314864e95db 0x191c11a8b351659)) (q (w 0x2cb628d80d3057a 0x191c2b481bd162d 0x2c5c57b8894962f 0x34c15d82bd165a) (w 0x26da069c3af0a36 0x223c4df851b8a6e 0x6a41ed49bf9102 0x15a432387030542))))))) (q (q (q (q (q (q (w 0x191c19a89be95ef 0x2c7c57788b6937f 0xacc1538af7137e 0x2bbe3588a8a937f) (w 0x26fa58bc8bf116e 0x17dc28d49bf8742 0x228444c88930a37 0xe424dfc2bb137e)) (q (w 0x2cd638a8b2d8f2a 0x1e0456b4b4d86de 0x1b2c2bd86b306de 0x14dc5394b4f8daa) (w 0x4540c84b518bee 0x69404e800f15b2 0xc9c4f14ad9960a 0x1ad42cf823d046e))) (q (q (w 0x34c4df4b538cea 0xdbc3c78b2c937f 0x1b2c23684730d66 0x17dc0f186590daa) (w 0x195a5aac53716a2 0x2c8429b89b5165e 0x22c41e2830716aa 0x2d5e19a888e936b)) (q (w 0x105432b844d0af1 0x2c7c5ab4b5995ae 0x12ec07b83e4963f 0x1ed45ac849b097a) (w 0x11cc5aa8b211632 0x26d458f85370af6 0xf144df80d3060e 0x19d43598abc936b)))) (q (q (q (w 0x26d64da88a2957b 0xf7404581fd006d 0x12ec007825d01da 0x2740518173097a) (w 0x1940d281a11586 0x53c0dd805f00d2 0x11b441a8b0f160a 0x15dc2bd854708f2)) (q (w 0x163410f4037911e 0x17ec0f1823f0b3e 0x2c3c1ca8065049e 0x14bc5ac87750f3a) (w 0xeec3a98307006e 0x22840d783cf06d2 0x2d5444c403791ba 0xa445a74835835e))) (q (q (w 0x2d442fb81e30ca2 0x6ec56c4b0f8a6e 0x15dc2a38887029e 0xe042bd8479105a) (w 0x290256cc899079e 0xe141c68ad91636 0x20d45878899079e 0xde18380370a6e)) (q (w 0x1e045a7853116b1 0xe141c684730522 0x6bc1e786590ca2 0x22fc45b88930bee) (w 0x34c4df89b5006e 0x1b545a686ca806f 0x21fc17c8320906b 0x19d40ef8a8b0702))))) (q (q (q (q (w 0x13341ee859d0b46 0x26d62fb84a50232 0x133421c802f07e1 0x290608c8191137f) (w 0x2d4c545838115ed 0xacc2fb89b50966 0xd8c4588307054e 0x8d40a989b50646)) (q (w 0x2c541ed49b59162 0xe043818b4915b3 0x193c2268abd1516 0x12cc32385690af2) (w 0x2bde2fb82bd0542 0x129452081d31559 0x1e041b48a8a963f 0xa9c2598ad7157a))) (q (q (w 0x2c8623685f70566 0x2bda58fc381163d 0x2d3c29885391642 0xa9c15988b10bee) (w 0x2c7c5454af7936a 0x15e4327844d157a 0x224429c84b30c8e 0xa9c15985f7169e)) (q (w 0xa9c5764b1f8576 0x26d457b8b1f0566 0xda43bf49b59162 0x22a257bc7c115db) (w 0x26d601b80d3136a 0x9142d1806907c5 0xa441b48780963f 0x1e3c3d58b1f03c6)))) (q (q (q (w 0x1b2c298857116b2 0x11b42398abd1516 0x2af62fb86590ca2 0x22a2590c6b50d9d) (w 0x12cc4da88b1157a 0x290201bc0d3006e 0x64455c83210d2a 0x4641d081d3136b)) (q (w 0x225441a85371166 0xaec15382b31052 0x17dc11a8307057a 0x6bc5aa48359186) (w 0x232c41a8abd161e 0x34c18380371186 0x34e2fb89b6806f 0x20d60a3814d001d))) (q (q (w 0x1dda538c15114e1 0x2af61628785077e 0x1140614b0f84ca 0x3c42cd81610482) (w 0x12f425d806b01ee 0x1e3c3ea849b08fa 0x110c30487fd100a 0x2d262bd8577084a)) (q (w 0x11f43e68b090f1d 0x222c58c84148f9b 0x2d3637b83da9633 0xebc0de83351632) (w 0x110c1ef82a11612 0x2d3e3c887ce9633 0x2d4e19082f906c5 0x1940b080450481)))))) (q (q (q (q (q (w 0x209437b8af496ab 0xe8c0d681a9115a 0x18243f9878495eb 0x99421287f3858a) (w 0x6bc57a889096b3 0x1ff43044af59162 0x9942128b5b8f1e 0x15ec58c89a496bb)) (q (w 0x2c245ae4b198aee 0x2c642bd85770886 0x2d261328b489633 0x2c6444882b90f99) (w 0x15ec2bb844307be 0x2bd44588b49134a 0x1a412047cd806e 0x2d3456288ba9633))) (q (q (w 0x6a415082350746 0x12941d78a40958b 0x6bc0d48ac51126 0x2d261328b5a958b) (w 0x16345afc6390dd9 0x98440b8b618cea 0x1e1440582c504a2 0x1c543c14b638f22)) (q (w 0x168a5b3c2c516cb 0x2b144584b69803a 0x222a562c7cd006e 0x2d3c23e4b4d969a) (w 0x168c1308abc96d7 0xa1c5ac8b6b0842 0xf141508b4d16db 0x2d345b68b14969b)))) (q (q (q (w 0x2c561d183c5066a 0x1ed25a6c2650c11 0x2db600e83e302f2 0x2db42d181e91311) (w 0x152c068812316b6 0x58411d832c96df 0x2dce00e816296e3 0x2c562a584431629)) (q (w 0x58c0b08b6f10fd 0x2c5403582b108ea 0x28fa58ac443066a 0x2c542bd4a3f83be) (w 0x100420e4b158aee 0x163434b88ab0d76 0xbe42ce84f50b16 0x53c20f84210d46))) (q (q (w 0x2dac43f8b5d094a 0x1d2c20a4b5d9146 0x2d725b7cb550262 0x152c2218547006e) (w 0xae44484b5d93b6 0xdc43bc89e296eb 0x2c545ba8b5c96ef 0x15ec2bb87cd006e)) (q (w 0x10523e6c8b1158a 0x98c30182c50f16 0x152c2a886cb050e 0x6bc0d686b112da) (w 0x98c1438af6958b 0x180c2a5896d15ef 0x15ec22186b10d96 0x2d762c68680962b))))) (q (q (q (q (w 0x98c36a4b758c72 0xf7c4d24b798c0a 0xe145904b7b8c06 0x2c06580810096fb) (w 0x1f3401b8ac51629 0xa1c1b48b66958b 0x77c5a94b1592da 0x6bc0d68b1496ff)) (q (w 0x1f345bc8ac50aee 0x11c2e047cd806e 0xa241428aa0958b 0x1a407b81628513) (w 0x2de62c6859e962b 0x12f426083df1585 0x2e0e22685bc9703 0x1a45b94b85888e))) (q (q (w 0x584068817896e7 0x2e1e11e81e902c6 0x167a562c0451589 0xa1c11e867d16b2) (w 0xf8a5c4c16116e2 0x10945a64b8b8842 0x1ed45c585a3171b 0x2e3e4f381791002)) (q (w 0x2da25c8c58d0b39 0x2e1c58c4b6983d2 0x2c663fe88070186 0xcd4450898f0641) (w 0x263e0b180ed05f2 0x2e4e209841108f9 0x223c43e86f71115 0x1e4429a8100972b)))) (q (q (q (w 0x34416287850e72 0x263c0b081630506 0x77c130823d03d2 0x10ac2d14739860e) (w 0x3c42a1498f884e 0x1f143c989e70fce 0xb1412883c2972f 0x10543d1878b050e)) (q (w 0x15b439c898f0f26 0x1c7239cc5510a2a 0x2c3402080bb085a 0x2dba38ec0d103d2) (w 0x58c068871d131e 0x1ce403582b102c2 0x15b42b585150aa2 0x145c06b84a28e3b))) (q (q (w 0x3c40614739896e 0x114422485430096 0x163431c840f0826 0x1f7c0af87390d02) (w 0x8a45678aaa88a3 0x2c145a98115001e 0xcd44508823075e 0xdc4228811d0666)) (q (w 0xd9c35c87e30dda 0xb145b387850f06 0x98411e823703d2 0xa8411a815303be) (w 0x114614382f90d46 0xcca3c5c2650fe5 0x2aae35187f3829e 0x37c3874b6f85f2))))))))) (q (q (q (q (q (q (q (q (w 0xb145b3878506e6 0x37c297816e9733 0x1d3c3d6870f07c6 0x2e6412883c30f3e) (w 0x1a4032815b02b2 0x19ec5b7820b0482 0x1e2c2cf85a30cfa 0x6a40d68451131e)) (q (w 0x2dd2228c287006e 0x1ce43768b77088a 0x1e0c35c80d10fbe 0xb145b3816102c6) (w 0xa1c1838261047a 0x14bc3d68b8a8e9f 0x111431c8b631016 0x168c33a8b730dda))) (q (q (w 0x2d643a78b790b3e 0x1d3e2bc8423050e 0x22845b1c3af16a5 0x3b411a8153066a) (w 0x9025b7c06b02c6 0x4745b781df1656 0x11443a7806b02c2 0x2e5435182f90e3a)) (q (w 0x1c3a5bac0370f9a 0x1e145ccc123023e 0x8f40f482c502c2 0x2be45b84b9b84c2) (w 0x167c2d1867d16e6 0x2be65aa898f1692 0x26c05d842d0111 0x1c3c06187310e52)))) (q (q (q (w 0x2e6c0b08123023e 0x2be4130823d03d2 0x15b42b585150aa2 0x12e4587859c885b) (w 0x57c19683270cfa 0xb143c38237047a 0xb143c28b9904c2 0xf8a193c26103d2)) (q (w 0x1ca631c880b0f5a 0x150c3f387b107c5 0x2da425c87290826 0x8ee196823b02be) (w 0x564394c32b0481 0x19f433a86ed0476 0x1e2c5bc859f0b46 0xa1c0d68327131e))) (q (q (w 0x203422286388477 0x19d45b989e70dda 0x167c2d18b55023e 0x2d645cd8b8916f2) (w 0x12e42ce4327850e 0x2e345b087879666 0x2e1c58c87b51026 0x1e2e3948423046e)) (q (w 0x5840b18123023e 0x15e4193806b08de 0x2dd4143842d0476 0x202e3e68037060e) (w 0x223c43e83a315e5 0xdc183823b08a2 0x8ee3e6856d1016 0x223c43e83a315b1))))) (q (q (q (q (w 0x10b2228c2a10e3a 0x77c5aa442d850e 0x1a3c5b48321161a 0x1b8407680d10bea) (w 0xe8c0b081630dca 0x1144447887d00d6 0x1d3a216c42d0e3a 0x1b82193c579064e)) (q (w 0xe8c51844518d1e 0x3b45b7888f10fa 0x2e3a38ec06b02c6 0x1d3e5b485a30972) (w 0x2e343fe87430261 0x1c740ef8b550e9e 0x1ac0b0816301a2 0x1c74091878a8e3b))) (q (q (w 0x11bc0b0816301a2 0xa1c2bc832700d6 0x202c3e68037085a 0x1cf4080423b8476) (w 0xedc3a482550a6a 0x7a40b0816301a2 0xa8c0d78307047a 0xc9e2a88515055e)) (q (w 0x263c216c3b70e91 0x14542a883270e3b 0x8ec15782a30f9a 0x1d0e3c08806864f) (w 0x14bc080474f969a 0x1e1c33a86ec8f17 0x1ed43c58749088a 0x1d3c12a87810e7a)))) (q (q (q (w 0x5840b180d1076e 0xa8c183823d03d2 0x6bc2bc8423055e 0x202e1db874e8f17) (w 0x167c5bc86750e19 0x1d3c2cf480b9016 0x111437683b70cea 0x15e43c584231016)) (q (w 0x6bc3e68037064e 0x8ee11d82af0546 0x2b12193c42b0b39 0x1294266478b8b1a) (w 0x2b662fa86dc9017 0x128c39c80dd02bd 0xda436685970d02 0xb143c18b6706e2))) (q (q (w 0xa1c2988537035a 0x2d7a251c2610d62 0xb1405d856b08de 0x1f7c39687890112) (w 0x1043c587370e7a 0x58c0688b010202 0x8f40f484a302c2 0xa1c29c853704c2)) (q (w 0x1c6409840418d62 0x16842c6821f0ee6 0x58c0688b0116e6 0x2d54143824102c2) (w 0x15e422286ec8177 0x98c36644a38aa2 0x2af45a2472d8c0a 0x2ea39cc287035a)))))) (q (q (q (q (q (w 0x1ac12081610656 0x128c3c78783058a 0x14dc18380410e72 0x1cb414385310a72) (w 0x1e3c39b40418d62 0x5840b180d10202 0x128c38e823d03d2 0x14dc1838041035e)) (q (w 0x1cb414385310a72 0x165c34040418d62 0x1b32080c6c50177 0x34458042c5945a) (w 0x18144cd872c8e3b 0x1f34020823a8e5b 0xcca020c8a9006e 0x194139423b8456))) (q (q (w 0x1ce600d824084e7 0x1cf607880dd0979 0xda43c4c4a30e91 0xf3c1c683bd079e) (w 0xf3c29c85310d8e 0xf3c1b48afe8f9b 0x87c3ba87b48fbf 0x263c5aa8b79163e)) (q (w 0x1f7c0f1826f047e 0x1a412247df879e 0xef43ef499b83d2 0xcb23e6c3070f9a) (w 0xeec3e647df8472 0x1db425187908f9b 0x167c33a8b55043e 0x78c137823f16f2)))) (q (q (q (w 0x14d429b836915fe 0xf3c1de83070a5e 0x572516c0410f9a 0x8fc2d1832b0972) (w 0x1e641ca81e304de 0x28b458d8273000e 0xda44cd87cd0a6e 0x1f360208307079e)) (q (w 0x5840b180450e39 0x74c520471d8486 0x228c1d084a5104a 0x224455ec06b145b) (w 0x2bce183899b0e3a 0x128a57ccb051621 0x22b437b87c515f6 0x1045794afb9162))) (q (q (w 0x3b45bf4af38f9a 0x223a587c163048a 0xe8419a8b951462 0x2c663e68b449623) (w 0x1b8c2fa878715a9 0x1eac25186af0cea 0x279c06183af0f8a 0x2bea3c3c2731142)) (q (w 0x2c5458d827313ce 0x2c5458d87870742 0x14dc29a852f1632 0x10401b87cd15e6) (w 0x1f360d788908f0f 0x2b5625281190999 0x28b60d68a2d0f99 0x2b045a94af38f0e))))) (q (q (q (q (w 0x1bdc17283da9583 0xe8445888ad104a 0x2bcc29b8af495f7 0x20923c3c0370f0e) (w 0x266c38e806b0376 0x2be40d24af3860e 0x3b408a815d023a 0x151c0a98ac1104a)) (q (w 0xe0438e806b15e6 0x22441e7899b0aee 0x1e1c0208235060e 0x2bd62a384ec95e7) (w 0x2be611a8153161d 0xc1c4cd8abd0e39 0x2af60ef85a28e3b 0x1c7657980410e39))) (q (q (w 0x11f407889e70fa1 0x2bce032806b1702 0x2be4587c38112d9 0x110c58a8b7b15e6) (w 0x108421289a49633 0xf3c1d788a0934b 0x2c545798af90702 0x15dc2218b19134a)) (q (w 0x2bd257cc0370af6 0x2be257ac11d07ea 0x2be638e87870082 0x12ec28f859b0d95) (w 0x1144f38ac30f8a 0x58412282430e7a 0x2c662218b1515e6 0x22423e809b0171)))) (q (q (q (w 0x1cac39987d1041a 0x11407689e71622 0x58c39e81df03c6 0xf140b082450486) (w 0x110c58c8af3162a 0x2c542bd8577134a 0x1c743c38041006e 0x1c7651680b995f2)) (q (w 0x9bc3cb83690721 0x127436586cf13ce 0x1940ad84bd0cee 0x1cae4cd81af060e) (w 0x8344b6836915b5 0x2bec39582431686 0x1c743e681ad0352 0x1e1c02080370172))) (q (q (w 0x29424180ca806f 0x108421288ee8083 0x1f0440286068173 0xde01b88a88e3b) (w 0x2292395c6bd151d 0xabc3bf4037806e 0x4645b147878546 0x18f411585ce8fa3)) (q (w 0xefc1e08b3491df 0x1a8c53884ee934b 0x2b6e24d84ba945b 0x18e2579c6bd0dc5) (w 0x1bac5784af99022 0x2c460e383da95f7 0x189c3764b1985ca 0x173414d825c9637))))))) (q (q (q (q (q (q (w 0x185434586bd0ba6 0x1b7a58fc6e50dc2 0x2c0c20e46df8d7a 0x224450280369667) (w 0x2d3619d887e968b 0x1f025aac63d0ba9 0x1f125acc5510a96 0x2c925afc5510a96)) (q (w 0x1a4427a4b258936 0x129427c84c896c3 0x2dbe29b857696d3 0x15ea5b8c5650839) (w 0xd345a24b7388ea 0xb3c12e4037806e 0xb4406542db85b6 0x2dd63ce8ad6968b))) (q (q (w 0xf3a5bfc6b30d95 0xa6c1184b87871a 0xc825c4c5d30b9a 0x8dc3284b8d875e) (w 0x3a5c7c59f1542 0x23c0c84b95895a 0xb4405180ca9733 0x2e7604e80c49737)) (q (w 0x2e3e2c68629171d 0x221a5cfc4590c85 0x3a42fc85f066e 0x4641904ba18116) (w 0x2e9621b83f09747 0xff25c2cb850af1 0x1ecc4024ba78092 0x2eae3038ba987ca)))) (q (q (q (w 0xcb25d6c05f0499 0x1c5c56682198432 0x16f25d7c77f13c6 0x2e165c284450882) (w 0x2ec603a807b001d 0xf3a5d9c4310839 0x3dc2604bb5856a 0xe2c3664bb787c2)) (q (w 0x1c543fe86069773 0x1c3a3812c9777 0x2efe2ad81a0977b 0x19425e0c6291251) (w 0x1bd436e4bc38bee 0x2f1e30686dc978b 0x2a5a5e4c171001d 0x183c2d94a97809e))) (q (q (w 0x2f36522885c9797 0x6725e7c14309dd 0x1cc0074bd18146 0x2f5623c865897a7) (w 0x2f5e277845d0819 0x2f6606187ab07c9 0x2f6e30881ff0b59 0x2f762e680910b9d)) (q (w 0x16aa5efc5910b59 0x3a5f0c5db0b22 0x2f960a28be38296 0x29aa5f3c4a509e1) (w 0x16445ee4be9845e 0x1bb25f5c6990bb6 0x250c2294bed8c5e 0x2fc625284c697df))))) (q (q (q (q (w 0x2f9a4a3c4f7128d 0x6640c44bf382a2 0x147425e4195832a 0x49c26e41998a2a) (w 0x2fde2c8869697eb 0x160a5fcc38b14bd 0xcc2644bfb8dfe 0x6bc0ae4bfd898e)) (q (w 0x300614e81a497ff 0x161248dc5051235 0x692601c6f50916 0x157452b4c05815a) (w 0x301e23f841c94af 0x1a02604c45b0349 0x1a7c2784c0b8d62 0x303e13d8202981b))) (q (q (w 0x1332608c3a90dc9 0x15846024c138b52 0x30563b281f0980b 0x4340c8802302d5) (w 0x161e24085868047 0x13c6277845d09e1 0x305e34d84f909dd 0x1ab2497c4fd125d)) (q (w 0x140c2644c198d32 0x307617586809837 0x307e34c85df0d59 0x1612610c5db1831) (w 0x1642774c2383ae 0x100c2764c2589d6 0x129427c8c24984f 0x118c3214c298d36)))) (q (q (q (w 0x30ae2e985cd045a 0x1ab2616c14d09e9 0x30be34d84fd0df6 0x15c27e84ed1856) (w 0x30ae34d84070ba6 0x160a618c60d0b59 0xc6c2d64c33837e 0x1a1c2d286ac986b)) (q (w 0xfc261bc90b099e 0x275261cc60d0c26 0x100c27a4c3b835a 0x13ec08784c88807) (w 0x1a343704c3d894a 0x31062358572987f 0x3092621c0ab0349 0x1b92622c6830d1a))) (q (q (w 0x76c2c14a9b9536 0xe840c54c478df2 0x7442c44c4983ae 0x313625484c89897) (w 0x309a36fc60d0dbd 0x188a613c55d0282 0x16442d74c4f84fe 0x131c34686dc98a3)) (q (w 0x275a629c4310866 0x6fc2c049d7871a 0x315e13e862298ab 0x2da262cc2bb0cad) (w 0x23c0674c5b821e 0xebc49f4c5d8912 0x318631f866a98bf 0xf3a631c4ab09dd)))))) (q (q (q (q (q (w 0x1bd449f4c658362 0x31a6351833298cf 0x80a635c76f043d 0x24141964c6d84f2) (w 0x13bc2038b9498df 0x6225cac69f09da 0xa5c3214c71811e 0xb4e16382d298e7)) (q (w 0x268431e82cb0cd5 0x126426e4c758dca 0x174434f840a98ef 0x145420a4c798b9e) (w 0x1a844d44c7b8856 0xefc1e087489353 0x31fe28186ac98fb 0x27f62d5827713f9))) (q (q (w 0x24fc36e868b0b5a 0x86a640c6ef0c1a 0x320e2de85c1051a 0x15e2642c5911011) (w 0x1bdc3724c8782b2 0x26845794c898752 0x3ec0bc4af384ba 0x42c38d4c8b81e6)) (q (w 0x5e463d4c8d8952 0x1b3c18986cd0036 0x1fdc1894c8f8622 0x4e609c894e8fef) (w 0x2ef24a7c38f0d9d 0xc5c17582ef003e 0x932648c4b90626 0x7d603d81f505aa)))) (q (q (q (w 0x321230ec61d0b61 0x2d040f84c858bba 0x278c38b87650256 0x9ac36a4c938efe) (w 0x137264ac38f0622 0x325e095832d0092 0x2a0264cc44107fd 0x17d42cf4a818456)) (q (w 0x327649884da9937 0x18e423e87d51021 0x15dc21186ed0946 0x327e2a781af0af2) (w 0x290a650c06b02c5 0x1c9c0364ca383fe 0x329e2338642994b 0x1c22654c7930f91))) (q (q (w 0x153c3764cab8d4a 0x181c3664cad8d62 0x2d561118b54995f 0x31e62e8845518f1) (w 0x173c658c45f0815 0x32d60aa84de9967 0xeca659ccb31011 0x1e9c20a43b387ea)) (q (w 0x32e61c0895a996f 0x32ee21d827f0c41 0x1e62285c50b02d5 0x1e661c983e50f62) (w 0x32f6037872715ad 0x295265fc68d0999 0x115c2c44a5581da 0x330e35b86809983))))) (q (q (q (q (w 0x15da662c4230a85 0x33262a78cc7835e 0x25f2665c09f0349 0x333625184410cee) (w 0x1962540c6a11501 0x2a3a667c42b0846 0x14dc4f04cd185fe 0x184c242867299a7)) (q (w 0x335e1d4895299ab 0x313a66cc43907e1 0x129460b4c4f8876 0x335e37b8cd6982f) (w 0x24ba5eec69917b9 0x1a645fb492f8d36 0x2fce3518bf297ef 0x2d52638c1d518e1))) (q (q (w 0x14ec5bd4b558bc2 0x1cb6130872c96f7 0x21263ac5e118e9 0x124a041c0830012) (w 0x1752042c495082e 0x3202249c5d10d0a 0x14ec05c44958bca 0x17460f389388173)) (q (w 0x175629785350829 0x304a071c58d01c5 0x1b843728a310d1a 0x320608c83af1827) (w 0x1a3426680351749 0xebc4a58a310dca 0x29d441f4cdb8232 0x32ee65d819099bb)))) (q (q (q (w 0x2b144f24cdf8dca 0xc44143836901a2 0xbac196823f062a 0x98c1884ce1842a) (w 0x8541758ce1047e 0x24b612082eb125a 0xc52670c7d90d01 0x1941204ce383de)) (q (w 0x6fc0c84ce5842e 0x1bbc49f4ce79572 0x33ae21b86e499d3 0x33b6250812109b9) (w 0x57a677c50f0b05 0xa5c5cf4cf1824e 0x33d609084da99e7 0x48467bc3f71311))) (q (q (w 0x167267cc8ed09b2 0x14cc25d4cfb8bf2 0x33f60bc8bd9082a 0x33fe09482f30659) (w 0x340629d8a090975 0x340e061873701f9 0x31ba682c26103e5 0x11e44564d07824e)) (q (w 0x330666085829a13 0x49c094812b1a05 0x343624285849a17 0x343e28b851d0ae5) (w 0x131a5f6c67717d9 0x3e43f74d1189ee 0x195c1328b0a9a27 0x14743e44d158c9e)))))))) (q (q (q (q (q (q (q (w 0x2ed60d58bb48f93 0x345e026805109d9 0x167c21485fb0e91 0x154c3764d198b42) (w 0x1efc1ff4d1b8d6e 0x154c2aa87489a3b 0x23ce17688f29a3f 0x121c690c4810839)) (q (w 0x349634884cc9a47 0x349e2bc84230aed 0x34a634d86ef0d59 0x34ae42684fb1191) (w 0x34ac27c85071085 0x22cc28088409a57 0x18bc31988de9a5b 0x1c5c3b9821c9a5f))) (q (q (w 0x33143c987e69a63 0x2dac15a8748998b 0x1a946958d2c856b 0x8942ee85ce9a57) (w 0x18343844d2d8b22 0x34d6061871e9a67 0x34de0f887170ecd 0x34e64f1876f0435)) (q (w 0x34ee2a4852f0aed 0xcb469ec67d0b7d 0x1a8c0a484ee9a7f 0x64c0c84d41895a) (w 0x79c18a418f831e 0x350e34786dc8327 0x35160ed84ff0b11 0x9fe13f827d0321)))) (q (q (q (w 0x345e0a08d1702d5 0x351e3c787e10a79 0xc44189801b1a6d 0x9f413a83da9a6f) (w 0x14ec2998c7c84eb 0x110c3274d49871e 0x174a6a5c62f0dda 0x353634f8227080e)) (q (w 0x1f126a7c0d11a05 0x16026a8c54d0a92 0x1a846964d538866 0x355e028840a9aab) (w 0x35662e7805b0b99 0x356e3e287bb07fd 0x175a616c4071859 0x3e40af4d5d8816))) (q (q (w 0x2d3e5a7847a9abf 0x90a6b0c5ff0e91 0x5e468e4d6380d6 0xccc1fa80e69a3b) (w 0x359635085d701cf 0x2fd26b3c03307dd 0x16b26b4c32d0cfe 0x1284340490f921e)) (q (w 0x35b63e586809ad7 0x25a26b7c6e90d01 0x4a426d4d7181da 0x35d65de84dc9ae7) (w 0x34426bbc4fd0815 0x12945fe4d11894a 0x35ee08e815c9af3 0x35f6133826f0b3d))))) (q (q (q (q (w 0x1e026bfc2910e91 0x62a6c0c3830712 0x26c2015c18d0056 0xbbc5654d83842a) (w 0x14dc5144d8585da 0xe141c687489b0f 0x4be387812e9b13 0x29fa69acd3500d9)) (q (w 0x278a53fc3f90256 0x14cc3654d8b8eca 0x3cc5de4d8d8d66 0x364629b8a469b1f) (w 0x29f26c9c30f079d 0x77c18b4d958a62 0x17ec2fc87489b2f 0x366e02a840c9b33))) (q (q (w 0x2eba6cec4ed034a 0x278a6cfc0f501de 0xc41014da1959a 0x369617683109b47) (w 0x369e2a886330dd9 0x91c18a80f507c5 0x36ae2dd82409b53 0x36b60f182af0489)) (q (w 0x12a418081451355 0x36be078815e9357 0xf842d04db18242 0xfe45524db383d2) (w 0x155420a4db5842e 0x36e6566815c9b6f 0x13626ddc0f91591 0x6da6dec44117da)))) (q (q (q (w 0x1b2a6dfc4150ebe 0x18bc32b4dc18a76 0x90a6e2c4431b87 0x84c4f34dc78516) (w 0x14543654dc993c6 0x14c456b4dcb8d66 0x5e26e6c5770af2 0x1b326e7c121024a)) (q (w 0x182a6e8c6b5070e 0x1642054dd3884a 0x1e4c3f385409bab 0x1e4a6ebc5550f27) (w 0xf46b44dd9884e 0x5ba6b4c127007e 0x1ddc3b6437386e6 0x1b2c211864e9bb7))) (q (q (w 0x376c10e4ddd8bfa 0x377e1db877e9bb7 0x12646804de1877a 0x378e00583ee9a03) (w 0x30426b8c3811ae1 0x45c5114de58df2 0x379e10585c29447 0x19ba6f4c02f0321)) (q (w 0x19d42df4deb8916 0x37be3148a691bdb 0x37c638a87950725 0x16fa5b9c53916e5) (w 0x24b26f9c28b0522 0x264a496c1e70b1a 0x112432b49938602 0x1ee464c83ff1beb)))))) (q (q (q (q (q (w 0x136409081250e1e 0x57a6fbc49911da 0x90a6fcc065024a 0xffc01f8dfb8092) (w 0x1ee46e784dd1bfb 0x37146ffc791082a 0x11c6a74e018332 0x126447684d91c07)) (q (w 0x109c7008df69c0b 0x37de24c84bd097e 0x346c34086311651 0x1e443ba80db0d6e) (w 0x37f43dc87bf0e1e 0x36f46fa4b29808e 0x912594c4d91652 0x24a42a04df5803e))) (q (q (w 0x1c5c6f04e018892 0xda4133877e9c0f 0x90c12287170516 0x5540ab8125079e) (w 0x7cc13383ce9c13 0x382e121823f02b6 0x109463d8bd90975 0x382c2dd86570ca2)) (q (w 0xfe438b81790ece 0x382447684dd1b8a 0xaec07880f70932 0x5e41fc84dc9c1b) (w 0x145456d4e0f9b9e 0x2b6e3da841507ca 0xfe4121803b18ed 0x1ecc6f04c77842e)))) (q (q (q (w 0xdc43be4e1187ca 0x12ec63d859c9c27 0x111c28f87c507be 0x126470488ed09ba) (w 0x384c34080f101ee 0x1264707871713ce 0x163463b80f101ee 0x385637a894a98ef)) (q (w 0x12ea1bac3750a41 0x377a193c3df064e 0xa8c1578ddf8e2e 0x11345504e179b6a) (w 0x16843e28cf9046e 0x1dfc5be84b90a66 0x163415182af0932 0x3c407b89e70e2e))) (q (q (w 0x1ad41b88680846f 0x3dc24c87170efe 0x14643404e1981e2 0x1fac70985411c37) (w 0x2e0a70ece0f0e2e 0x383c20a8cf907ee 0x18145bc4b838932 0x387e10882390e92)) (q (w 0x2a8411f81e314f9 0x1a0417a8e1f1c43 0x1374223858d0d62 0x2e0c0908db111da) (w 0x36d42c684990a66 0x388e22489289c3f 0x389e2aa8e2589b2 0x1ba714c5610839))))) (q (q (q (q (w 0x2d245bc4e2b8356 0x137411e8199088e 0x385c0908db111da 0x12fc1f084bd084e) (w 0xbd43404b498932 0x111c5bc88170d8a 0x36c447684dd047a 0x2d242998b830242)) (q (w 0x12f4213858d1b6a 0xa8c24c84bf07c2 0x387624c8e1c9693 0x23b46e281990f25) (w 0x1502716ce1d0242 0x13646e781990fd6 0x12f425f842709ba 0x104c2a04e2f8932))) (q (q (w 0x1db4145821e9c63 0x57c12181250e1e 0x388a719c3e11b62 0x104c1ff4e35888e) (w 0x166c3664e378a82 0x1dfc10f86b50482 0xf3438787170eda 0x36c40af8163024a)) (q (w 0x38e615182af07c2 0x1efc3f58e371c5d 0x109c0af81251b9e 0x38de24c84bd097e) (w 0x109c1838db11c39 0x387624c84bd097e 0x29d424581c90b11 0x22c437a8e1d1c77)))) (q (q (q (w 0x109c3238b491c3e 0x134428783e1097a 0x229c25981530d4a 0x36d42c68499097e) (w 0xaec70f8e2c9c3b 0x16346da8e1d115a 0xf8425e8427060e 0x38ea70ec499097e)) (q (w 0x229c4588e370dea 0x16042a38e249c3f 0x37fc7198a750916 0x14cc1f084270932) (w 0x1584047841c9bff 0x16040678e258ab6 0x38e4412805f0916 0x6fc6ff82a10572))) (q (q (w 0x143c1f084bd1c3e 0x12cc0a986a509a2 0x37fe24c84bf114e 0x37fc45682bb1bed) (w 0x126425f83e11c3a 0x19d42c68c9e9bff 0xda41ca824f1afa 0x13621cac1af079e)) (q (w 0x35442bc8c9f9932 0x14dc21383951692 0x279c0b1806b097a 0x1c5c3cd8dcf0f7e) (w 0x6bc0ae81250242 0xe5624c84bf07c2 0xaec6fb88e70ba9 0x6bc0ae8dcf072a))))))) (q (q (q (q (q (q (w 0x126425f83e1097a 0x215c1838dff072b 0xc1c70b8c769693 0x31de5a480f101ee) (w 0x5e426e80651bf5 0x111c6fe4df79b9e 0x382424c88ed09ba 0x3dc24c8df70f7e)) (q (w 0x3dc6ef4dfb81e2 0x377e15182af01e2 0x49403283cb02c1 0x1b326efcdfb1bbe) (w 0x90433a8597070a 0x1db410f8e1913c6 0x55c09289e70e1e 0xa8c15780f101ee))) (q (q (w 0x14cc35986ce9bff 0x38661db87869c2f 0x49438b8e1d9c12 0x4946d68e069c3f) (w 0x31dc6ef4e2d82ae 0x37fc7044b499692 0x1f1263bc0f101ee 0x349c2bb84410a5e)) (q (w 0x377e24c857909b2 0x2b026ffc5530829 0x15546ff4ac1875e 0x38de30286cc9c67) (w 0x12ea5a4cb4910ad 0x33fc4c44e3987be 0xf846b48d5b042a 0x12fc6788199084e)))) (q (q (q (w 0x12645fa8447097a 0x34724c4c12711da 0x38ee07880f7088e 0x22825a4c3bb1691) (w 0x1a0271ec88f066a 0xc1c25e85191c26 0x12642c688ed0242 0x168451f86809c7f)) (q (w 0x390607684b90a32 0xdd633c83750ef9 0xc1c1d78e411986 0xdd43404e418932) (w 0x390471e85330d66 0xc9c38b8b831c7e 0xc1c24c858d1b66 0x23b409281211692))) (q (q (w 0x1ace1438dc686eb 0x15e435c83c302b2 0x1b0c2a08e3f8dda 0x12f42138b491c83) (w 0x1c3c3cf8dcf0fd6 0x347422484410826 0x48409284bf07c2 0x126426c837511da)) (q (w 0x39164948e3c9c87 0xf8468e84491c86 0x126426c8b49097e 0xdd447681250242) (w 0x914142821e9c87 0x11247204e478482 0x14d429784411c83 0x23b424c84d90baa))))) (q (q (q (q (w 0x32642ba4e498fd6 0x1a3c54a88851c92 0xebc1908b53066a 0x13645a481530d4a) (w 0x373c3df815501da 0x391c0ef84990f3e 0x48407b870f0eda 0x4941ba8e4302ae)) (q (w 0x388c68e4e4991da 0x390c07b8e491c7a 0x1364090812506ea 0xdd65a4849911da) (w 0x1ac223856d1b7d 0x4846d884dd02ba 0x2d2425e81991706 0xc9c6d98db506ea))) (q (q (w 0x9126d8c4990b1a 0x154c5c14dbf80d6 0x36cc1938db101e2 0xdd424c858d1b6a) (w 0x36c6223878e9707 0x6642a08e2f0fc2 0x126425e84bf084e 0x390e6e785d49c5f)) (q (w 0x12f42b6854d02ba 0x1940af4e498932 0xffa725cdcf02f2 0x392c3dc84dd000a) (w 0x155420a87911b9e 0x12f425f84270332 0x126425f83e10932 0x393e02482409c9b)))) (q (q (q (w 0x3946092806509ba 0x13743b681571c8d 0x12647288e3b0e1e 0x2cb2729c0f101ee) (w 0x1b4c340836b0f1a 0x147c25d859b0b32 0x166c4db478d8a2a 0x1b3272ac4b9165b)) (q (w 0x1dfc70983690202 0x395e0f186b1050e 0x1f046fb8e550976 0x1e345bd80f7082a) (w 0x39340788e5303c6 0x22842aa8499060e 0x3b40a986a516c6 0x2d247268e5303be))) (q (q (w 0x22123c6c3751706 0xc843478a950a9e 0x150272ac335075e 0x1f046fb87e11cae) (w 0x154c2aa84150f1e 0x394c07880f70932 0x395c59684ba9caf 0x2cb65bd8e530932)) (q (w 0x3b40ef8e5516ae 0x153c1838e4d1ca6 0xdd61ba8b830f1a 0x1e360938afb11d9) (w 0x78c14383271a3d 0x394433e82f10486 0x38ec1098c9700ca 0x12645fa89890f1a)))))) (q (q (q (q (q (w 0xdd43c6c12711da 0x215419a885286eb 0x37a4c4c3751692 0x1d5c0bc82f306e6) (w 0x109c1f08d69082a 0x12f425f8cf10332 0x23b424c8bf5088e 0xc9c6ff4373824e)) (q (w 0x2fd4223858d1c1e 0x1d5e09388ed0932 0x2bee0eb86f919dd 0x2e0e2a384d1179a) (w 0x154c63e8d7d1c6d 0x325c33c867d179b 0x12645fa84471a3a 0x3c43ab8b8310ca))) (q (q (w 0x49c476837301ee 0x2dec35284b302a6 0x49c4768b8310ca 0x2d241ba88551312) (w 0xdce0a984b30d4a 0x1bb21bac7e10a81 0x2f623abc5d5167a 0x2cf609289898242)) (q (w 0x1abc3764b49884e 0x317a6ffc6e31707 0xf2c1224c5f8dea 0x2f6400b801f162a) (w 0x1ff435a8cae9c9b 0x32be299878f0e92 0x1b32726c4271c99 0x39344484e538d6a)))) (q (q (q (w 0x48424c84bd097e 0x26da726c8ed024a 0x395e29d84bb0852 0x93c10f4cfd99fa) (w 0x391c68281f30486 0x22440908e1e9cb3 0x23b41b98e4d01ee 0x222c3578a689c3f)) (q (w 0x221c442860d152a 0x37fc3ab8e4d866a 0x16ec3abc3a3078a 0x5c00f82410422) (w 0x48409383f717b2 0x109c26c88ed024a 0x396e24c84bd097e 0xffc64c84131c81))) (q (q (w 0x1dbc3f187bd0f42 0x7c723876d0ee6 0x49c72d8b49002e 0xf1426c88ed024a) (w 0x126425e84bf084e 0x1f8e1e28e448f43 0x390620a87751c8d 0x14cc3f185bb0892)) (q (w 0x5c00f824116ae 0x12fc21387a11692 0x23b40928127097a 0x15da3d0c49909b2) (w 0x1a3c54a88850baa 0xcd41d181df0642 0x39346f288848fc7 0x12ec5ec84210aea))))) (q (q (q (w 0x91414285bb0eae 0xfdc19a87e30482 0x1db438b87671cb2 0x126426c83070e1e) (w 0x15d467e8e3c8aeb 0x1db43b38e5907ee 0x55c6e7870f0e2e 0x1e8407680f702aa)) (q (w 0x4840928e1f078a 0x126447684d9024e 0x375a2bac373060e 0x347a3abc56d0d86) (w 0xaf41588caf06d2 0x155420a875f036e 0x1d5c142856d1142 0x1e3c65783748eaf))) (q (q (w 0xaec157855506eb 0x15b43ab87a1879a 0x7c1228241050a 0x109c4c48b15002e) (w 0xdcc25f81991bf2 0x1d5e2ba8499097a 0xac43a4836906e9 0x10543af81b7057a)) (q (w 0x91412082850ada 0x1d5c1bac3c50aaa 0x262400b801f162a 0x37e42ba819906e6) (w 0x126425e84bf084e 0xeaf 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,7969840204543671058565),(21,103364831690885),(27,8412530502476195242009),(32,8892262985418631422092),(60,936832844864536709),(65,92369178460297),(66,131956429430928),(72,1121523314164293729),(87,113260906021007),(92,68725181653069),(93,4501496501875354517541),(97,213856219611140),(105,68727060865116),(113,463926291520200745),(115,74356280534697630130487383),(128,37782953708079925550268453),(151,3172948079714691497988),(153,10268893316),(154,100615582834820),(156,972861642084778119),(159,68726725247036),(188,224851335888900),(191,999903031930830990),(199,122608164176012),(201,454892702778335252),(202,122605681148044),(204,52232909922324),(250,8560068465856640852101),(258,1153060605781205159),(268,463901001544548359),(283,1393936788026603599885788560500985222347792390),(285,9076838516396282732694),(291,382835108740366361),(298,220455974060076),(313,247720521641435143),(314,1153051809688166560),(319,130303739035796),(324,56631627227183),(346,2271852729299684337512623165022254),(354,563009333827764284),(361,106115355779241),(364,106115355779217),(365,132504104681649),(379,15089697890763104739346),(386,23112737947774411899109361344386833404154432815272),(396,1765446242194079790),(403,454917444139106381),(423,99510097608728),(424,633900564823228747904940826758),(425,16711360564),(441,54710091988561822652997657),(442,2152158040391442445438102103469531838911094792),(443,9298023808193998979227),(445,1108009767241474203),(446,563017031214342189),(458,2048763556633712892465283816693780),(459,12953559214),(460,139101174472878),(473,109411541114962),(505,8707709976289488437393),(513,74357129229057803783684231),(522,224306412503116),(534,3320765255824458498092),(552,140754468438195),(585,1071984270166769830),(586,9335174030110768922792),(593,67076719501344),(624,27203708975713415065944110),(625,13826097307),(628,1126003273486491802),(630,999917878962077846),(632,9076770979996205965462),(633,3285287),(644,119305065463832),(645,5030592243528567605032049909596296),(653,563012082607071317),(658,138555311251642),(698,448185073570266925975965343769),(707,77379554490087314904318097),(711,213861857525859),(740,594278926303732231058777817224),(744,454893802491289620),(746,1837521980522930254),(779,53332488675360),(782,8449626711987856973988),(783,117661771554950),(786,633901471333153050184327233708),(857,3154452488),(872,76473745654672370307825840),(879,9445872508951535780027),(901,140754468946094),(902,36876370028337545041420332),(903,216055242866692),(904,136903762026582),(905,136903760986196),(906,213858904293420),(907,222652312633348),(908,3318039),(909,7748447747163028619411),(910,33853944789827131569438764),(913,3252489),(914,3318025),(915,3350793),(916,247720521909854216),(917,139100838912178),(918,68726255132717),(919,3318029),(922,3318031),(924,184668476852469765),(925,3252501),(926,414377896640176147),(927,3318037),(928,3350805),(929,200664764760108),(932,3320765255823988736044),(933,3350807),(934,3186971),(935,307042983687456031321362907180),(936,999917325514842247),(937,508960089911697440),(938,3318043),(939,3671532122687368394146686578122772),(942,3318049),(943,3350817),(945,3219749),(946,3252517),(948,3350821),(949,3186983),(951,3252519),(952,8744567407048492089396),(954,3350823),(955,216057927548972),(956,14646976032994075500562),(957,30240126844950),(958,14905230450026009223186),(959,222105241501740),(960,224854020571180),(963,1819489987478298665),(964,302086689357514680561196957728),(965,56631627014151),(966,3726634162789846163481),(967,213861052039244),(968,216060075294796),(969,4575224926977527496780),(972,2515266401832800720248480370884612),(974,3350845),(976,9135455798410426239723731270022572569425323827233),(979,3350847),(980,9445872508950864920789),(982,3219781),(983,3252549),(984,3285317),(985,3318085),(987,3187015),(989,3252551),(990,3318087),(992,222657145061452),(993,14942268070955837972498),(994,217709342736460),(995,14647120165776485146642),(996,14757823148216879308818),(997,218259904036963),(998,105559626096665),(1000,626472621138396292153590710424),(1001,3285329),(1002,3318097),(1004,224307217989731),(1005,216060880781411),(1006,222108194734179),(1007,2029367050631890780169),(1012,3318109),(1014,192970331111500),(1015,486444288650321940),(1017,1108003718115508390),(1018,454900949786730537),(1019,18135842856281024290144260),(1020,18135842856281025699545094),(1021,486444289120182308),(1023,8560329705973257527462),(1025,3285357),(1028,8560329705973257527465),(1029,118211795779732),(1031,9445872513900076630220),(1034,77380587588826833606058132),(1035,250093509938992619872183500836),(1036,1080990366486618164),(1050,14429642884),(1071,1026920227554115624),(1139,463924093772251215),(1140,84122438606985),(1141,382835107532316694),(1142,51682885672982),(1143,74357830281905344559374511),(1144,108313439240333),(1145,382838957635182617),(1146,382838957366747161),(1147,8560320698775009263749),(1148,217707195064364),(1149,2140070034720277184516),(1150,1071984270166614182),(1151,5192923331761425261497769799622866),(1152,123710025089228),(1153,15101321420),(1154,51682885394454),(1155,117107988676740),(1156,454892702174330888),(1157,9445872506201884500116),(1158,50583374045204),(1159,71335183677961894102401192),(1160,84122774159492),(1161,8744711522236567945300),(1162,140754468921580),(1163,60480052568134),(1164,119305065365528),(1165,1013427028241064089),(1166,1116981226327769152),(1167,67077793366063),(1168,8302007694811517321352),(1169,119307280056404),(1170,119307280056406),(1171,35187996295192),(1172,8389509214),(1173,68725785616399),(1174,3800484172986658922534),(1175,1121520016703504534),(1176,7382745171),(1177,60479448473670),(1178,47834460618772),(1179,84672664223886),(1180,30240126828564),(1181,84122639433780),(1182,9150274193224595308596),(1183,1153060609002873020),(1184,117110136283270),(1185,5839118351),(1186,1153060609606557877),(1187,123709488275604),(1188,454896551270432809),(1189,140754468946101),(1190,1153060605445677230),(1191,563017029805056045),(1192,15089679859869974413318),(1193,1153060609002676412),(1194,119307280253014),(1195,9076770979995400429718),(1196,88520954478656),(1197,140754468438125),(1198,1013428677844189334),(1199,10268876934),(1200,46733808001044),(1201,77380587593332631719485609),(1202,4169419059958408093734),(1203,454896551270359060),(1204,32989040254996),(1205,117108257235078),(1206,8389361724),(1207,8389492796),(1208,15905824828),(1209,108312969494662),(1210,9187302776163004817432),(1211,1008928926440472731),(1212,8265105224754282021006),(1213,9076816018191502762162),(1214,53332153090118),(1215,45633759518740),(1216,83023128215684),(1217,33854018585810625662386222),(1218,33854018585810625662386241),(1219,120409141018772),(1220,247614304797868534487954014212),(1221,238708374114467845),(1222,76171182117838041390874820),(1223,55531578957860),(1224,13503521126143398363201),(1225,945856537129287827),(1226,623994323909329235074650570885),(1227,32989040255012),(1228,3689754181594427990020),(1229,454889953395154949),(1230,137453853434066),(1231,122056059568270),(1232,16980091054),(1233,118761551708181),(1234,288263914947772460),(1235,12147925126),(1236,9224412492627606724791),(1237,14295687315),(1238,76171403451734880096239771),(1239,1475820599486753849348),(1240,454892702644117542),(1241,51682885673030),(1242,68916630877785510250807444),(1243,8389492828),(1244,54431530385428),(1245,9335160511064878760114),(1246,486444289657053225),(1247,1026937827122905229),(1248,33854018585804027250196524),(1249,1153058409375523029),(1250,562985691106377760),(1251,72845455256526777146785932),(1252,141304224751680),(1253,436896997308817433),(1254,103364831641747),(1255,1491009),(1256,1573046),(1257,756666864167780384),(1258,508960090515308561),(1259,563017031214440493),(1260,7674638263316085088398),(1261,1572919),(1262,16711491639),(1263,16711598249),(1264,563000534983155732),(1265,217707194990636),(1266,2140029502323630850052),(1267,218254266122244),(1268,414377898519330836),(1269,9445602263833211363488),(1270,116562259910788),(1271,75868175800576053846638739),(1272,9076816018191838306482),(1273,138555311210669),(1274,122058341351574),(1275,74357276803008194235818162),(1276,131956697178221),(1277,184665178586136593),(1278,584377824689863841435209760933),(1279,563017029805154357),(1280,12685058222),(1281,9076811516241478590614),(1282,16711589953),(1283,16711491636),(1284,563017029805252677),(1285,127005875298344),(1286,127004800630824),(1287,81919790981188),(1288,1040433780048076967),(1289,103366643679372),(1290,382836208453320729),(1291,11678351515),(1292,141303956250688),(1293,563017031214735452),(1294,130306356584580),(1295,16711606336),(1296,846767450393575557),(1297,125908578640005),(1298,414377898519330841),(1299,67623992074260),(1300,4612100396326712680473),(1301,563009333223923732),(1302,8191327264458147291268),(1303,1130506872711053460),(1304,9445872479811256221844),(1305,117110270509203),(1306,63475173264295088192798852),(1307,79172421296209),(1308,382843355278901268),(1309,792713258540826760),(1310,846764700809175173),(1311,846776245680496677),(1312,8412674679793524318368),(1313,9335097462319832473764),(1314,963862685744357416),(1315,68725651284021),(1316,117660629778487),(1317,9224480046622218576019),(1318,9445854497302006898841),(1319,123708749963414),(1320,67625669918740),(1321,8560320698774472663204),(1322,118761550553109),(1323,8302007728900203405472),(1324,130299712094256),(1325,972895731307806868),(1326,117112082432069),(1327,4612194980714644938793),(1328,69823731201487537983512728),(1329,60480052420678),(1330,495452589698629654),(1331,7674638264415596716168),(1332,67077793439838),(1333,1121523316177813670),(1334,9076811514592278274246),(1335,972895730301067411),(1336,118209782145156),(1337,563009333827960868),(1338,79167588868105),(1339,62129319755814),(1340,131957435981998),(1341,846771848775729300),(1342,4095641104608263618604),(1343,463918594066268167),(1344,8781695141208258961583),(1345,62129320009798),(1346,62129655570480),(1347,77380144799408473029337248),(1348,9445746396066469306528),(1349,563017031214735420),(1350,1071953480082833553),(1351,137451571470514),(1352,103366643679380),(1353,1080990368634101844),(1354,1139548159779283125),(1355,9076843046387410083975),(1356,87970997715039),(1357,77380587521266241387331744),(1358,8892371100950437871782),(1359,999895335282327697),(1360,60480052568102),(1361,9076816013242291151026),(1362,56631627399206),(1363,1139514067200614494),(1364,8855301943827497287845),(1365,118209782366374),(1366,131951059410985),(1367,9076870068535266418886),(1368,9445872513899606876357),(1369,37783101318059662709923844),(1370,9445872506202756776100),(1371,1153060605445652652),(1372,125355601207437),(1373,1747442840008957956),(1374,90716957876292),(1375,508942496047636512),(1376,5132063716899214248877074236506260),(1377,3136320334185749331972),(1378,56631425687559),(1379,1080994217999302821),(1380,382843355748802580),(1381,31131979875570177766735876),(1382,1787959290313760772),(1383,102266259513485),(1384,508963389520142377),(1385,609139043400997661833436709030),(1386,118211795779765),(1387,1837530776884428881),(1388,140754468946029),(1389,123314123377395616809844740),(1390,7382769755),(1391,15053052131384536842321),(1392,1432212305764335662),(1393,139104060145843),(1394,5132043909858438108840086174072977),(1395,508967237811044429),(1396,9261373529272213880982),(1397,119860458823823),(1398,222105442828332),(1399,68727060865084),(1400,495452590638030889),(1401,139104060031148),(1402,972895723387936791),(1403,405366852517601329),(1404,14905473675745324285998),(1405,626472621581253276056335949976),(1406,118761551708341),(1407,4575067281746565644332),(1408,3099287203109908037636),(1409,16980336855),(1410,14429888659),(1411,4501460462632102674469),(1412,53332421550112),(1413,37480722248671019093557292),(1414,3173083187703512612868),(1415,12684599388),(1416,1153027620096835729),(1417,490942942623146004),(1418,382828510462550021),(1419,9298185950420471021628),(1420,1153054008711544977),(1421,16040018014),(1422,15053052124237241425952),(1423,633901773749088905377800044732),(1424,68725651243067),(1425,4501496501875354673202),(1426,53332421550148),(1427,727939572700668332718904606726),(1428,10322992789144323351376035109675210857540944584708),(1429,1107986125593690151),(1430,1393935426897318482580493641640203743656091669),(1431,61029405655120),(1432,14967038156),(1433,139102651007180),(1434,2361457992901419450412),(1435,486444291670253609),(1436,4575211414528975290444),(1437,4169419068205819101221),(1438,30226355566146061338861572),(1439,9334899240156768485456),(1440,247725470047715335),(1441,12953493558),(1442,72845455265533976401526924),(1443,14646962519995230396420),(1444,30226576976614541754556420),(1445,62129655570512),(1446,16711589942),(1447,3542180230654153293840),(1448,4612194980717128228900),(1449,614076294861681134167680811156),(1450,9076883578782177681577),(1452,222657614962764),(1453,37480832969667857997201452),(1454,549495786166698034),(1455,217709812637772),(1456,9076820523440733208726),(1457,626472620363583494314794352788),(1458,167679415926828),(1459,33852284393686771224117264),(1460,136903627808916),(1461,4132476041012858945552),(1462,3099395315889445421062),(1463,563003286044188704),(1464,122610177990860),(1465,563003284902903825),(1466,1427703210793713745),(1467,1992482575181888716818),(1468,59380540940324),(1469,68726255427661),(1470,68725651284027),(1471,68726725247067),(1472,30528771529027799841030148),(1473,16845226078),(1474,463924644199129120),(1475,562985690770808864),(1476,609136625549358428175966994566),(1477,1459212464192790532),(1478,1139510223473770644),(1479,508966138433806377),(1480,59380540940356),(1481,1513271053555212304),(1482,8523395679932774531204),(1483,2515249074903823188992562502352900),(1484,923341288442593425),(1485,8892267488468502978700),(1486,6493974569610130817159),(1487,131957436063918),(1488,80274080768134),(1489,959370086871089316),(1490,130307430326404),(1491,1468220762757849127),(1492,1643868844672458756),(1493,33853944789819434383802372),(1494,8560081976655523119113),(1495,2089231806845254059076751080964100),(1496,92918531629193),(1497,119860794867909),(1498,292766964148019217),(1499,454914145603756037),(1500,563017030878896181),(1501,33853944789819433645621292),(1502,1992356458997280194564),(1503,1013430323420283030),(1504,68727060881502),(1505,563012083211083824),(1506,1139548160853377249),(1507,1153060609606951141),(1508,10402971780),(1509,8892375604549394137252),(1510,2535603288355037370778114121629751),(1511,74357129233564152391721113),(1512,788217906056052881),(1513,689131017068421252),(1514,508966138030718993),(1515,609136020532996765652402487430),(1516,3689691126247949647876),(1517,8892375604550803300525),(1518,9187550532977523703905),(1519,1062977070912282788),(1520,1121526065091354820),(1521,100615448576132),(1522,12282159236),(1523,9076770979996407218326),(1524,9187519006128649724039),(1525,1121527164602982497),(1526,62128715882575),(1527,4058707082415199346758),(1528,118761685950660),(1529,7969961830873688367239),(1530,391858252256043033),(1531,9224493560170953719986),(1532,4612194980714980483113),(1533,9187491980683802845344),(1534,118761551708293),(1535,436884899660742676),(1536,1076482368477593750),(1537,9335137992517187010705),(1538,1013423727357198486),(1539,1085491219885859020),(1540,999914030134198422),(1541,68726054076466),(1542,8523368657784919343254),(1543,1067452079008948356),(1544,140754468831425),(1545,77380587539278989488464020),(1546,14647165178680061501444),(1547,1121518367436087446),(1548,1153058409375654104),(1549,1121520016569286804),(1550,549493036112338997),(1551,1153058409979633880),(1552,1153058409308528856),(1553,1153045214564843713),(1554,9076798002144061571207),(1555,8302007728900203028615),(1556,1121518367436087431),(1557,75264192600716641195188359),(1558,9076838537839242788999),(1559,1121528813937500375),(1560,9335137996365948010660),(1561,140752589668568),(1562,8707908163813707849909),(1563,633901773859715317827228033172),(1564,1139543212782297220),(1565,508960090515251217),(1566,14430150809),(1567,140754468626620),(1568,114905475432540),(1569,999912927468372103),(1570,1130525566757953671),(1571,9335065933273479258265),(1572,1013416031178408084),(1573,1153045214162190489),(1574,118761551200403),(1575,138554573168781),(1576,1044962122512498852),(1577,9445872495206566863053),(1578,123709958062288),(1579,1135039063399170237),(1580,508967236401635369),(1581,136903627808921),(1582,8892253978219376681096),(1583,1139543212245655733),(1584,77380144848956864486310063),(1585,9076798003793396162710),(1586,436884902009765905),(1587,1139543212245655740),(1588,968374537145335958),(1589,14647174191377277050886),(1590,810740302977540228),(1591,423386197419933718),(1592,1013422626436186257),(1593,131957436039345),(1594,9445872508952005894313),(1595,170158133166154286636793182999781256126485),(1596,71939646596776409890603142),(1597,1837528577726980174),(1598,405366852517552172),(1599,9445854497302006997205),(1600,1153060608197435573),(1601,88859848212345678522023942),(1602,1040457421293019305),(1603,3579091732646768861193),(1604,139104396083393),(1605,1842018980395655174),(1606,959366236768223379),(1607,2535603286540910613948541442342918),(1608,230282539526668469289428901894),(1609,16617114660564635238629881849370001412),(1610,563000534513369133),(1611,391858251249369095),(1612,1468229559052197894),(1613,130298906689572),(1614,60479448473622),(1615,98531217857769513719308294),(1616,184665178586120209),(1617,9335097462319832539309),(1618,15089544747482167164932),(1619,131957435777167),(1620,27204004159657838140555282),(1621,1157557060663509113),(1622,68726859505751),(1624,131406002446470),(1625,4990047236500344315675665480597638),(1626,3468379737510098706453),(1627,175378145067084),(1628,140754467790909),(1629,8855504633849214926996),(1630,2292152472784079615701248995540996),(1631,138003005079700),(1632,1153045214162182304),(1633,53882177339442),(1634,37480131907821365780660300),(1635,436900847075991577),(1636,436899747228819481),(1637,8191142586632828493959),(1638,436896998047211552),(1639,62128648724528),(1640,137451571470519),(1641,4612122914324513988628),(1642,77380587593332632860598448),(1643,139104395829441),(1644,125357547167876),(1645,1153060608130326709),(1646,83572547723273),(1647,77380587588826831726575764),(1648,15053092659383337893938),(1649,454892702778163205),(1650,463893304023654407),(1651,8412728710893082550420),(1652,1139547611097505980),(1653,1153060606586691772),(1654,47833453633555),(1655,633900261816965557705730424984),(1656,391843405828882440),(1657,131957436063921),(1658,423386199231766547),(1659,255042852133805447216663412740),(1660,17115717215089039464917264092310323204),(1661,508962289807368260),(1663,47832447107091),(1664,563017029469773901),(1665,1918569481602930360324),(1666,10773348927599706152964),(1667,423386197419933721),(1668,131947905556497),(1669,3209981195393813356548),(1670,9445818456959444689056),(1671,53332421533776),(1672,123709488275652),(1673,3984951630216428855321),(1674,307043285955912527111399260236),(1675,67103352950413652806238343),(1676,279804977871408416812245041188),(1677,7382720599),(1678,3763487110841554223108),(1679,3505273228957730586668),(1680,1013429776953213073),(1681,123709689569425),(1682,124808865546388),(1683,53332622811168),(1684,9335174030110970544343),(1685,1121515609998917656),(1686,9076870067985376010409),(1687,131956831281231),(1688,30829305680793252013326340),(1689,77682819079764236593529024),(1690,885524789128048197636),(1691,247606143699950350403966746630),(1692,17531416839961858464342022),(1693,436899197473169440),(1694,60480052158502),(1695,495452587550883862),(1696,999917878961954963),(1697,140754468831411),(1698,9445746393866908999833),(1699,3542193746401240399948),(1700,37782363340203725060235317),(1701,67077793480783),(1702,8560329705974398263431),(1703,1918569482702643314692),(1704,1783478785128718412),(1705,8744770122914773704864),(1706,1071983720276615337),(1707,117661570228361),(1708,9076870068535266394247),(1709,3763541157889266212870),(1710,609138438938087858917432672390),(1711,382835107062530056),(1712,309519165997544756920166334510),(1713,216195324652494865),(1714,589329282504676333603024257111),(1715,116561924366485),(1716,391843405828792327),(1717,549493036447842323),(1718,14647264289761727758386),(1719,53882445774898),(1720,103913848496181),(1721,423386199232012307),(1722,215426352397745645625091866628),(1723,9187491977934352736390),(1724,118761685950597),(1725,83015275585556),(1726,55531914371117),(1727,4095582551216038035500),(1728,1842007985816510510),(1729,3800484172986658979881),(1730,31131795439656287464644612),(1731,4612122914324849532953),(1732,37782252628212986168188974),(1733,161082346160172),(1734,68726725238869),(1735,210466129132542415076772069380),(1736,563003285440045109),(1737,2398315446753254703125),(1738,309518561313305554164793163820),(1739,90713736257556),(1740,34156176249234388490338350),(1741,126457663250575),(1742,69521425955105635424272534),(1743,2089231806845364757556692634509333),(1744,17531453733450004876681220),(1745,810742502202318997),(1746,32989308690468),(1747,67077122302031),(1748,97925795604661681705484313),(1749,4095641094160554164232),(1750,454899299512557576),(1751,382819713698390024),(1752,1751952487889862727),(1753,454917444138770437),(1754,463926292795170823),(1755,1837520880809992268),(1756,14646962510098753290244),(1757,382843355748802585),(1758,508958440778506319),(1759,216195324518277137),(1760,563017030879060045),(1761,62127776325680),(1762,62128782958640),(1763,26391433519112),(1764,143617668984422448746939432964),(1765,68726725271643),(1766,15053106176229332729888),(1767,1842020078028251140),(1768,68726724976693),(1769,13429788191944442781740),(1770,117661570228375),(1771,37480242610808754581200972),(1772,4575224926977527496773),(1773,30829748429675369062522886),(1774,563017031214809165),(1775,14610258207224705490976),(1776,27112513580),(1777,116561924366483),(1778,139104060448961),(1779,91816603738182),(1780,887312491423629445),(1781,77380144857966263972266129),(1782,67627347927078),(1783,62129319952422),(1784,4575080794195117850668),(1785,6913015855),(1786,310774765319159813),(1787,1012661249297499906464179961860),(1788,391835709247488007),(1789,252566065287033447161404792853),(1790,12027736546106338050089),(1791,1139540460714180702),(1792,861635285030702192536050040903),(1793,2619671858843062804484),(1794,28412966877247168307175428),(1795,292758166242902020),(1796,1764730582231425007311378505154564),(1797,48518850248057717441857877894756474884),(1798,18777434776265417956711869554173878293),(1799,123616465476733266517180420),(1800,3689691126251104075780),(1801,1819483939761709074),(1802,1139548160853287093),(1803,68725584339004),(1804,222105711288361),(1805,441403896880578610),(1806,8194308901088667821796926716788740),(1808,255046176790489844744339136550),(1809,68725785616455),(1810,123710024589453),(1811,68725315878991),(1812,123710025187532),(1813,653651987263137681299793297412),(1814,2048738791182211683340909577125892),(1815,307038147467718293178493861892),(1816,12839492374438441771084),(1817,224306748121164),(1818,8389255239),(1819,563017030409093165),(1820,454914145604223053),(1821,30831113664392051436986374),(1822,1135006620221702198),(1823,52839044137695587961564993819066441751),(1824,2069028632356399382493496514510854),(1825,240188478356786131135161884676),(1827,88859811120683203371794438),(1828,29319956398888660804730884),(1829,123615874973725988535549956),(1831,319778115947659271),(1832,3210102786537310855175),(1833,68726724984891),(1834,626455997227658851348619386934),(1835,68725181661261),(1836,48855051561269917769169213553247305732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c22380691331 0x664213875709ba 0xdcc24c84bd097e 0x155456d47578aea) (w 0x49407b80f102f2 0x97466580988fc7 0x9e40b88173001e 0x6445b1818b005a)) (q (w 0x225c45081bf075e 0x14ec29a8adb9c3a 0x54c35287e3083e 0x47407685750a8e) (w 0x1d5c07b80f10e2e 0x2b6a3f1c373024a 0x151c0a986a5136e 0x49438b811d01da))) (q (q (w 0x2cf420f84290a9e 0xdcc24c87e30976 0x1d5c07880f70aea 0x2b6e28a8db68fc7) (w 0x126456d89890975 0xa841ed4adb824a 0x77c0de86f9048a 0x38f419a8e55110a)) (q (w 0x126472b83c50742 0x5e43f18adb0a9e 0x3dc076857506e6 0x55c092812701e2) (w 0x341472847e38eae 0x2b6e3b48df702f2 0x35ba5abc201001d 0x90c5b1ce130b72)))) (q (q (q (w 0x111c38b8d1d0796 0xfe41e58dfc995f 0x13742238161195e 0x382a657cadb0f7e) (w 0x34743b38e1916c6 0x2d8e65780650e2e 0x2d8a665c2131a39 0x3dc07884dd088e)) (q (w 0x15d444883bb0932 0xc1c1b987570fc6 0x325c51f8e5086e7 0xcb43758d3c947f) (w 0xe8451f8d1d042a 0x126426e84471686 0x28fe07b80f101da 0x2d8e1208d050485))) (q (q (w 0x1d5c3f18a3f06e5 0x109c5ec43738aea 0xdce1b988568aeb 0x26623abc01717b1) (w 0x13740af8447002e 0x28fe00b81628fc7 0x12fc25e8e490ada 0x5cc0ce4cfd8932)) (q (w 0x23b40cc87e29a0b 0x126425e84bf084e 0x382e2dd89b09a7b 0x14cc709ce230829) (w 0x387e1318df09c3b 0x388e123831705da 0x1a940a9837306c9 0x21dc1b382da9c7b))))) (q (q (q (q (w 0xa843408a850efa 0x34741ed85f50b1a 0x104c28c83a91bca 0x72c38b84990a82) (w 0x49c438887b0df2 0x4840928dcf0fd6 0x12f421384d911da 0xe4a722c499097e)) (q (w 0x91c18b826f05da 0xf147228d1303ce 0x49409087170f36 0x12fc4768b4911da) (w 0x384a689c499097a 0x12fc6898533084e 0x13644768dcf097a 0x2a143b84d138932))) (q (q (w 0x337a3b8c5f51cb2 0x5cc3b8859305b6 0xea41ed818b0542 0x21c443d86f91bca) (w 0xa441e14771837a 0x25b449483691c27 0x39161e28b7b1c3a 0x2d8c72c85bb1251)) (q (w 0x3e40ab87711c8a 0x1e7c3b38d1301da 0x373c38787170eda 0x23b40928121024e) (w 0xf6a3b8c49909b2 0x21c443d86f90752 0xa841e28e230352 0x388e2dd8e469a27)))) (q (q (q (w 0x136470e87751252 0x1d2270ec2410932 0x1d22722c9290892 0x38746894e4987ee) (w 0x7c1208245050a 0x2c5425e84bf084e 0x38f43b880f700d2 0x12644768127024a)) (q (w 0x392c6db477186e6 0x344e0f3824705de 0x6646fc89890fc5 0x126425e84bf084e) (w 0x664689886a8fc7 0x126425e84bf084e 0x1f8e3b883730fc6 0x37da4c4c0f11c59))) (q (q (w 0x344e20a87c11c32 0x6a46014df78aa6 0xaec0b0881f10ee 0x38ec6fd80650572) (w 0x111c6fb83270b1a 0x126443d898909ba 0x3e443880f10a8e 0x31dc11b8e08864f)) (q (w 0x2dec1dd80f1024a 0x1df638b877c846f 0x16542cd86811ca2 0x147c6e584bb16fa) (w 0x111c68984990a2a 0xc9c5bd823709ba 0x3e407884990776 0xc9e6e78e32846f)))))) (q (q (q (q (q (w 0x154c20a8e0f1659 0x2dec19384dd088e 0x1e344348afb10f6 0x134425986a5046e) (w 0x3c42a381530932 0x21da11bc0f910e2 0xaec40f83279806 0x21ec0df8e090572)) (q (w 0x3834193478d90e2 0x19403583ff103e 0x2b6c3df81bf195e 0x111c438887b046e) (w 0x3c42a3878d09ba 0xc9e1dd849901f2 0x15543588d010829 0x21a4193878d8aa6))) (q (q (w 0x3e43b8823715b6 0x12643f180f106e6 0x2bec3c6887a864f 0x21c411b8adb064e) (w 0x12cc3f180f901e2 0x54c1b9849909a2 0x8de3b885470d4a 0x6641ba87a110d1)) (q (w 0x12f42138771162a 0x904122828507c2 0x126407b84bf003e 0xc9e11b806906e6) (w 0x11343b685bd1c8d 0x91414287490eee 0x98c68f43758482 0xc9c123831705da)))) (q (q (q (w 0x7c1208245050a 0x1a425e84bf084e 0x12643b8823701ee 0x11240938e3e846f) (w 0x17543cf83951932 0x1c3c5a48cf90f7e 0x136409281211b9e 0x14d429784bf11da)) (q (w 0x388a193c499097a 0x90420a8d150eea 0xe542248b3e872b 0xea41ed86f710ee) (w 0x15c412288690542 0xf8400f81a9035e 0x21ec1938069162a 0x12fc29785350a6e))) (q (q (w 0x49424c84d9097a 0x377a193c8ed024e 0xc9c07b89e702aa 0xc9e4768121024a) (w 0x33e42208c871c8d 0x373c38785d50eda 0x48409383e103ce 0x12fc26c88ed024a)) (q (w 0x3e425e85350a5e 0xa146f843958932 0x90412282ed04c6 0x2cf400f8247062e) (w 0xe543ab8163035e 0x12f425f85350a6e 0x484092832701f2 0x8dc2a7849911da))))) (q (q (q (q (w 0x7b418b423786e6 0xf8470383278712 0xe56092812101f2 0x113600f83c9062d) (w 0xe543ab81631692 0x12f425f842710aa 0x48424c885101f2 0x8dc1b988ed024a)) (q (w 0x218c39582da8ee3 0x17d417482a1150a 0x37941d4868107b6 0x3474432858d0df2) (w 0x12f420985190a66 0x72c092812109b2 0x12fc1f088ed0ee2 0x126411b885101f2))) (q (q (w 0x380420a472b86e6 0x136425e84270e56 0xf846e787eb10ba 0x126442880f9097e) (w 0x1cae11b837311da 0x1a0c4a689eb0665 0x1e8637c86e107b6 0x1f8e49482911c89)) (q (w 0x21944c4c533071e 0xba417683810f42 0x2d2400f8247062e 0x214c3b881cb0e56) (w 0x23b426c811d024e 0x3e425e84bf084e 0x21741b9849910a2 0xfc715472b846e)))) (q (q (q (w 0x373c26e815f02ba 0x109c1f08db70e4e 0x66424c84bd097e 0x214407c88550e56) (w 0x15023b8c23706e6 0x1f8400f83170716 0x155420a878f1b9e 0x109c42a87711a7a)) (q (w 0x66424c84bd097e 0x8dc42880f90e56 0x302c717477186e6 0x5e41ff82ef0b1a) (w 0x1eec26e815f007e 0x155420a87c51b9e 0xf840cc84bd084e 0x219624c80f9097e))) (q (q (w 0x1cac11b837310a2 0x3c029833295b7 0x320c43081710d42 0x7c12382e90cfa) (w 0x4743ba8dcf0022 0x36dc0938853024a 0x135c0e581a1034a 0x1dc456d8d3d023a)) (q (w 0x217439585470332 0x3e425e84bf084e 0xdcc24c823710a2 0x1dc60d78dde8e57) (w 0xf0c189824f0725 0x1dc437686790d72 0x17543cf879b0892 0x373c387871713ce))))))) (q (q (q (q (q (q (w 0x14dc26c84bf07c2 0x4940908499097a 0x1cac67e88ed024e 0x8dc1b9885101f2) (w 0x112414884e08ee3 0x91c33c82ed0dda 0x2cf40b1801f035e 0x48409287710eae)) (q (w 0x14bc47684d9024e 0x12fc213872b19fa 0x8dc42880f9097a 0x18e21b9c49906e6) (w 0x1ef440887871652 0x36c340858d07fe 0x346c1dd83bd177a 0x104c26c8047076e))) (q (q (w 0xdcc24c85191122 0x13861f0842711da 0x1bb442586af1c29 0x4a422483f71652) (w 0x1fa4061878f0f0e 0x11c21385410fc2 0x12f4427884509b2 0x126425f83e111da)) (q (w 0xe3471b472b876e 0x1cac35887e30ee3 0x136441c883d076e 0x126425e84bf084e) (w 0x2b6e0f1823e8e57 0x1dcc6f08787043e 0xce443f4b29876e 0xffa596c8910776)))) (q (q (q (w 0x5e43dd80db16ba 0x1ac422484150f8a 0x21aa59ec0471252 0xdcc270872b165a) (w 0x138624c84bf097a 0x78c31a82f10efd 0x16345bc8af10d02 0x1074309884a8e57)) (q (w 0x326421f84490c9e 0x1c5c3dc872b1a3a 0x17d441d81290e1e 0x1b9435786bb066a) (w 0x213c37c83a3152a 0x1cae0238839108a 0x1cac578c34b10d5 0x126426c88ed06e6))) (q (q (w 0x14cc59e472b87c2 0x136447684e10e56 0x12fc1f084bd084e 0x16dc34044e18932) (w 0x104c28c8d1b07fe 0x1edc3f285410e57 0xf9406d87ab0f5e 0x1364023842717b2)) (q (w 0x1f960948bd88f6f 0x1ede47684990f6d 0x189c2eb81cb13d5 0x97453486ed1092) (w 0x1b9449f861b1096 0x1a0c34586af0d7a 0xfd41d18a950df2 0x356a596c49909b2))))) (q (q (q (q (w 0x266400b801f1b56 0x2cf629989290892 0x1de410f872b1c91 0xeec3bb876d13c6) (w 0xedc15787870f7a 0x91412082851122 0x1edc0018017003e 0x126426c8047084e)) (q (w 0x11c2138b3d11da 0x1ede476849909b2 0x12fa59ec1f3047d 0x138424c84bd0f6e) (w 0x1dac3b48e5889c3 0x1dae1f287ab0f6a 0xdcc41f8af109c1 0x1ede1b9883e89c3))) (q (q (w 0x15e25a4c33910f9 0xa8c3a484410796 0x8443a44b5d876e 0x31ac4f14c0387ee) (w 0x90c60183bd1817 0x2d241db8dad16ba 0x1dfc0f1824098d7 0x1c5c1e083bf0656)) (q (w 0x13640238c6b0252 0x31ae29788ed0932 0x1b25aec2af16b9 0x300c3938d7d18ca) (w 0x16341fb8e210baa 0x1c9459447278a5e 0x15e40d883bd00da 0x2d743938d5b0882)))) (q (q (q (w 0x13640238b49076e 0x31ac29788ed0932 0xcac56d89e28e4f 0x15e405983c1077e) (w 0x5e44f385d50882 0x31ac39381291a6a 0x23b424c84d9008e 0x1edc1f0842710d6)) (q (w 0xc09640b386e6 0x1c9e2ea89990e96 0x1d5c5ec801f0e51 0x1c9a56dc0470252) (w 0x1ed2393c52f084e 0x1dae1f2876b194a 0x1dac594c0171be9 0x239c22085790362))) (q (q (w 0x2b6c0238b5d0e4e 0x126426c84270a5e 0x2d24434472791da 0x13642138adb0e4e) (w 0x2cc41f88ed0932 0x2cdc3bf40b386e6 0xefc1e086750bea 0x175422486ed1bfe)) (q (w 0x20ec09481790e2e 0x20e442783a1066a 0x219a393c537008e 0xac411f476b867e) (w 0xf0419589e303c6 0x11042bc81b3077e 0x5e44f385d50eb6 0x1c9c1a5876b0252)))))) (q (q (q (q (q (w 0x126426c804706e6 0x2cc1f083c511da 0x20e419a883a8e4f 0x136456d834b166f) (w 0x136456d8b370ed6 0x23b41b980b30e4e 0x12fc27084270932 0x174a059c499097a)) (q (w 0x17d455e44e1845e 0x1ce2393c6e51462 0x6c12247398026 0xce44474abd8026) (w 0x1c640964adb909e 0x11c0688abd0f0e 0xedc1dd8b379a9e 0x11c05983731122))) (q (q (w 0x2d76476849909b2 0x211a632c34b1075 0x211459686f90e4e 0x3902393c34b0746) (w 0x24a422485bb0656 0x11c427853b0a66 0x6c393834b0482 0x3b41b98e050026)) (q (w 0x2d7447680b30972 0x1c9e24c84d9060e 0x278a596c33518c9 0x7470142a5854a) (w 0x126447684bb09b2 0x1c9c18380b306e6 0x7841c483168e4f 0xc5c1e3824496bb)))) (q (q (q (w 0x363a632c017003e 0x31947034c6b81f6 0x2cda632c4bf16ba 0x21a41dd83b7008e) (w 0x136439383730166 0xc5a59bc8ed0932 0x105263bc1e104c6 0x9941224c878d6e)) (q (w 0x13640238bbc994b 0x2662657c8ed0932 0x33e61fb86291a36 0x79c0f08e111121) (w 0x109c65782ef062a 0x33f624c84bd097e 0x4a449c81e717b1 0x109c47684d9008e))) (q (q (w 0x344e24c84bd097e 0x29a47234cfd99fa 0x319c4f1889d0ede 0xbb41c08263050a) (w 0x90444b88990cf2 0x24e418a8317048a 0x7941f0801718ca 0x11c25f8cfd0006)) (q (w 0x33f6476849909b2 0x126426c80471b1d 0x31aa6c7c0fb11da 0xdcc59b8cfd13b6) (w 0x23b424c84d9008e 0x1c9e393886a966f 0x1fbc18b826f0c11 0x11443d04cfd83ce))))) (q (q (q (q (w 0x24e40f28d1288a3 0x344e19f88868f43 0x344c633833f1115 0x1f2c1b489e29b57) (w 0x1b843578681123e 0x7841c08dab19f2 0xbbc18a831303ce 0x109c37c84d9195e)) (q (w 0x33e624c84bd097e 0x36ac3b68a69043d 0xe0413182850eee 0x914120867905da) (w 0xf8400b8315062e 0x13640238cf903ca 0x1e8424c84bf11da 0x36ae1d48daa99f3))) (q (q (w 0x34d26dbcd8f19f1 0x98c1368245017e 0x2fc1df8392817f 0x1e5c64c8d1d0896) (w 0x2fc188444b93ce 0xefc4f1809b03c2 0xf9420784210782 0x279c3998c8b0f6a)) (q (w 0x1cce17580f301f6 0x112a6efc1e111f5 0xe4c131823f042a 0xefc6ef83110897) (w 0x1e5c6db82eb036a 0x322c4f387bf0eb6 0x1edc67c80fb01e6 0x126426c804706e6)))) (q (q (q (w 0x2cdc1e286c311da 0xbbc6574cf98e4e 0x12fc0f383e1062a 0xcfc4424db78932) (w 0x363c6fac7a1108a 0x91402f850a9b1f 0x377c188839304c6 0x1e5c6c782eb077e)) (q (w 0x3ec07989e712b2 0x33e44228df501da 0x1b0c59b83c50e4e 0xdcc26884b30d4a) (w 0x126426c8047023a 0x3844450450b91da 0x126425e84bf084e 0x14cc1c387e292b3))) (q (q (w 0xbbc18989590fc7 0x7940f381e1195e 0x12f425f842709b2 0x262445049598932) (w 0xc5c17782ed18ca 0x13640238959062a 0x12f425f842711da 0x1f8c45849598932)) (q (w 0x109c26c82ef0626 0x1f8e24c84bd097e 0x391c2dd89290725 0x278c38a876f0f2a) (w 0x914176828518ee 0x5c18a83170482 0x23b426c804703ca 0x1f8a4c4c499097e)))))))) (q (q (q (q (q (q (q (w 0x32bc177831503c2 0x31ac4ac83c51312 0x23b424c84d9008e 0x1c9c28589db0fc7) (w 0xe3c47c495986e6 0x2cde04e805c91f3 0x25641e281b50895 0xefc6ef831111f2)) (q (w 0x279c3df875b0f2e 0x4a43d080fb1916 0x142c39387e305d6 0x126447684d9008e) (w 0x239c723444b86e6 0x1d143a3879109e6 0x300c3b78e468a17 0x4b2393c24113c6))) (q (q (w 0x12ec59285350a16 0x3814009801d0036 0x34424c84d9008e 0x6c394450b91da) (w 0x142c70287298026 0x112c47683730166 0xda470887988167 0x78465782ef0626)) (q (w 0x36dc29a84bf03ca 0x142e24c84bd0a6e 0xbbc6328989195d 0x1364023850b062a) (w 0x11c63588ed0932 0x142e476849909b2 0xcac1c98263047d 0x112468e47458776)))) (q (q (q (w 0xc4447c87448f33 0x279c3cb83bf1bbe 0xbac09487a101f6 0x11c1b980b30a16) (w 0x112c476849909b2 0x112e22085788167 0xa9c121828d0ca5 0x1f9c3d883e48a17)) (q (w 0x1f72329c4270a82 0xfdc2c747458f82 0x1a041f289990f56 0x163e21386530d8e) (w 0x225a363c3a910f9 0xa9c4f147978752 0x10ac30547a18566 0x14ec29987c48f63))) (q (q (w 0xa9615882a48fc7 0xa941428d350481 0x3692152c9e713c6 0x103c71842b1870e) (w 0x2b2c152823e92b3 0x8fc10689e2854b 0x12f42ba84be9313 0x3ec0f289388aeb)) (q (w 0xe0c3c3898898cb 0x262617583110712 0x21c263bc28f0135 0x32be42288970696) (w 0x33e644c8d13108d 0x2ad2689c0530465 0x183449f83811b2e 0x15343f48958956b))))) (q (q (q (q (w 0x263c3048b5b100a 0x12f43f7819916ba 0x393a304c1e70932 0xec1204b5b807e) (w 0x2d6e5ad84dd008a 0x363e25e8dd9097d 0x37826d2c0fb1331 0x1aec6034db783c2)) (q (w 0x22a45e38585180f 0x20fc45381d10dea 0x36966d2841f1beb 0x37d26fbc6bb0839) (w 0x107c059854706e6 0x151c6d284bb0f26 0x153c2a985551b1e 0x22b424c83730166))) (q (q (w 0x263c71c4d8f9162 0x3cc0bc8da5882a 0x79c3048b5b01f6 0x12642a985551b1e) (w 0x1bdc44b46098166 0xcfc4474d8f8dea 0x301a6fac8a1109e 0x33e42c28bc7090a)) (q (w 0x18346444c07838a 0x37ee466889719f3 0x37ec6038afb1079 0x301e26884b31b1e) (w 0x212c4688dab1139 0x151c2a78df5180e 0x33f44f38800980f 0xc544c783e105de)))) (q (q (q (w 0x20060f384bd097e 0x322c2a985551b49 0x301c0f38b5b1002 0xdcc24c86a50c12) (w 0x15ac3c946098166 0x2d742138b0b0cb2 0x371425e84bf0332 0x10a432c48018576)) (q (w 0x333e6678792980f 0x333a636c02d18d9 0x1052667cdc50a2a 0x2c2a603cad7180e) (w 0xf3c2b786590852 0x322c5ad81e1061e 0x200415d8dc5180e 0x2d6a603c5490932))) (q (q (w 0x15b464583cf061e 0x371460384bb0baa 0x301e24c88010576 0x2d6a6d2c6eb18b1) (w 0x10543e08c8b1b6e 0x12ec2a98da50842 0x37144008c07199e 0x182405984990576)) (q (w 0x301e57d88449003 0x301c667c33f10fd 0x134425986a51122 0x153c400854706e6) (w 0xdcc4008df50166 0x31ec17781789003 0x12fc3f7831507c2 0x35d2603c1e7097a)))))) (q (q (q (q (q (w 0xf841778c7b888e 0x126425f8315180e 0xbb41524c0783ce 0x147c34085fb054b) (w 0x347420a858d16f2 0xf7c5de84dd088e 0x301c64580f301f6 0x35d624c81e716b6)) (q (w 0x263c28a8d510a81 0x279c3f58d750976 0x301c07d80f31916 0x182440081e716b6) (w 0x182605983730932 0x12fc0cc854f0ca5 0x194e24c8c65097a 0x279c38b8db71311))) (q (q (w 0xbac64b865301e6 0x23ea400cc650932 0x170a4c4c1e1077e 0x2fa6bac2150dd6) (w 0xdbc1c9824f0136 0x26e6ba87d90d02 0x30c3ac81b50e65 0x1ba467040bf81e6)) (q (w 0x26a1b7c32d042a 0x2624188836f09ae 0x15044ac8423036a 0x200405f84bb0a2a) (w 0x1e543ac8c8b0fd6 0x3cc38787310186 0x325c63280b30ca6 0xdcc304849905d6)))) (q (q (q (w 0x150204dc0b30a9e 0x38ca05fc98f0a2a 0x126405f84bb07be 0x2fe64587eb03ce) (w 0x15346a885d51c71 0x3cc64589e7017e 0x325c04d81e71272 0x126430482eb18ca)) (q (w 0x15544cc409b8166 0x12fc0cc84bd0a76 0x1c9c1ba40bf8932 0x19f4176838f050a) (w 0xc5418b8241048a 0x2fc00081e5002e 0x12f425f81990a76 0x10a45ec40bf8932))) (q (q (w 0xc2c33c84b90da6 0x3ec24c830d16b6 0x31ec3f141b581e6 0x3ec24c8b5b13ce) (w 0x6d425d828581e6 0x6d605f8499061a 0x2fc1bacc8b0f19 0x2d6c187896c8847)) (q (w 0x2fc24c84b90846 0x1372211c0b30136 0x10543a38447025a 0x3ec24c8c8b000e) (w 0xfe453b400781e6 0x1b343e58607042e 0x1f0440286b10d02 0x14ec28a84990fc6))))) (q (q (q (q (w 0x78418780070aaa 0x12ec28a853b050a 0xdcc05f81b50846 0x2fe24c809b0166) (w 0x2de434086050549 0x147c26e8d1d0b1a 0x3cc0038bbd0826 0x2dec5ad8c0701f6)) (q (w 0xdcc24c80bf03ce 0x1372003c09b0166 0x14dc29d858f0fca 0x12f425f81990626) (w 0x12641758c9718ca 0x4b610a85c2817f 0x26c0598375017d 0x1c24c82eb192e))) (q (q (w 0x83414389b0817f 0xe1c1c787170efe 0x79c49c831101e6 0xbac6328c97017e) (w 0x1e24c809b000e 0x2ca04dccef1089 0x6646eb40bf8a9e 0xf943d98766836b)) (q (w 0x137401d804516c6 0x44cc8001088e 0xa1634585aa842f 0x21ac43f8339107d) (w 0xdce0038373054b 0x12f425f84270369 0x16aa1bac499036b 0xbcc6b744238bb2)))) (q (q (q (w 0x2264306889c8b1f 0x1372304c9450dba 0x5c12083ff0652 0x163c3408179003e) (w 0xca62aa84990fba 0x5e400f80170481 0xd2c44e465399fe 0x18263048d8f1096)) (q (w 0x84c369c03f16c5 0x84c36984dc8e4f 0x1b4e3b1870f0256 0x5e2398c61b0405) (w 0xeec1b947338426 0x108e2c884228e8f 0x1f743b3c7bd07fd 0x1e823f2c0050b1e))) (q (q (w 0x1c9c6fe82f10eca 0x342a400c7b9192e 0x1c1ba84dd0e52 0x8d436183730166) (w 0xbc434047298932 0x1ef43bf87db0d72 0xffc14382b30f72 0x34724c4c001157a)) (q (w 0x20064c486d31002 0x1abc4c4c3250d01 0x9043dc86090fb6 0x4009801b07fe) (w 0xa1c13089e28c13 0x1c9c6fe82f10eca 0x34743dc8c9716b6 0x155440086090da6))))))) (q (q (q (q (q (q (w 0xdd43a387290932 0x2cc00386c306e6 0x15543f28235046e 0x2cc394849906e6) (w 0x8d4003886b046a 0x29fc39c8d0285e3 0xdd4178821519fe 0xdcc11b80070166)) (q (w 0x3f2178c2350d86 0xbc2304ccff0e72 0xbc611a80b30a9e 0x2c9a05fc235017d) (w 0x8d41b946d384ce 0x1c9e0688bbc86e7 0x1e32394c4471ab5 0x1f2c2c747db82f2))) (q (q (w 0x85c20a87c502f2 0x1c24c85530aaa 0x741b982350166 0x10a44db88b08b1f) (w 0x163e25c82f10b1e 0x1d0430487cb1311 0x12643c686b10fc6 0x8d40598237000e)) (q (w 0x22841a5887a8c13 0x1c11b8609109e 0x163c25d82f1046a 0x2cc2aa849906e6) (w 0x72c422458f846a 0x2cb444846098386 0x8d4003823710d6 0x29fc39c87da8f97)))) (q (q (q (w 0x2cc3e5821519fe 0xbc4458858f046a 0x8dc5a4883c8b1f 0x1f2e11a800710d2) (w 0x194c3dd82150651 0x1e343f187c10653 0x14ec10b85550d62 0x1f2c25e84bf0332)) (q (w 0x1c05984991142 0xbc62c782f1046a 0x194e596876b1071 0x1f8c3e082170651) (w 0x154c00384990f1a 0x1ac411a80b30aaa 0x243425f86530a76 0x163c00382370932))) (q (q (w 0x153c1ba823505e2 0x1d1c11a80b30b1e 0xec26e4217846a 0x35f41c842f18486) (w 0x300c144823e8653 0x111c6ad87490513 0x18145ad8d4f09ba 0x1b3c36a86b50b36)) (q (w 0x8dc00380b31c2e 0x12ec1f08b7b046a 0x340a1bac2170932 0x16545ad868101aa) (w 0xe4628f8dcb0b36 0x165407e80d50d01 0x1ac43c689b70e82 0x2cc24c84bb07c2))))) (q (q (q (q (w 0x85c11a8237000e 0xa2c11f451f921a 0x16346ad458f850e 0x34406a84dd0d02) (w 0x391a2cac6b1000a 0x4c00d8db30b1a 0x1654009c0fd0002 0x15543c687750e82)) (q (w 0x14ec05985150932 0x8d411b8007042e 0xa243bf45958a3e 0x1b14302868105ea) (w 0x2c8a144c58d0b3e 0x166c14446538d8a 0x36c19484dd0d9a 0xbd62c6868105ea))) (q (q (w 0x87c11f872d15d9 0x1a0436685990b1e 0x356c26e80db0ca6 0x1f04358800505ea) (w 0x1b341b582f685eb 0x2d6c2cc859b0d02 0x1dd43ce82f502f2 0xf842aa86b10f1a)) (q (w 0x145429d8595097e 0x1c05984990a3e 0xbc217ac217046a 0x1c543c38447041e) (w 0x340c39b873f0f1e 0x2c8c4db420f81fa 0xe4410780d50d62 0x2df41ba83e1071a)))) (q (q (q (w 0x8dc24c890d0976 0x85c5bd80070166 0x4042ce420f846a 0x4a080c58d0512) (w 0x356a009c73b0ede 0xa2600287c10512 0x36c3298d890d99 0x1ac42c7828909ba)) (q (w 0xa240f18de08513 0x2dec2aa87c10932 0x8d40598515042e 0x13740808d5a8513) (w 0xa2425f80d101aa 0x15543e08499000a 0x83c28a821716f6 0x35611a82f50166))) (q (q (w 0x1a0436683850ef1 0x279c5ad85990b36 0x35400984bf07c2 0x14542aa86b10f8a) (w 0x1c0598499041e 0xbd410b8b7b046e 0x8543944013846a 0x140948cff09ba)) (q (w 0x85c0098b7b0932 0x1611a80b30a2a 0x2cc24c8b5b0fb5 0xf8428f8005046a) (w 0x1f6c05940d5842e 0xf8428f8005046a 0x111c5e64101842e 0x4ac64b84dd0cf2)))))) (q (q (q (q (q (w 0x126406a85990202 0x2cc10b801316f6 0x2dec63e40d5846a 0x1372080c2170026) (w 0x1ce408084470656 0x168c5ad86051a06 0x2cc28a8237000e 0x12fc28f8005046a)) (q (w 0x85c009849901aa 0x13746d887368203 0x40400d8d0b01fa 0x145400280d5097e) (w 0x1c05984990a3e 0x4c5bd8235046e 0xd2c4274005842e 0x1611a8237000a))) (q (q (w 0x2fc11b8007195d 0xd2c6774013846a 0x12cc00280130df2 0x18242a386a509a2) (w 0x8d411b80bf0166 0x224411a800710d6 0x1e31e8a8c800b 0x1c22009c22b05a2)) (q (w 0xeec1b940b38c2a 0x3e425e4005800a 0x3561758c96817f 0x3e441d40fd9916) (w 0x3f2107c8670203 0x166c0f840fd8932 0x8de1c586d4842f 0x5840bc803f09b9)))) (q (q (q (w 0x12640d780f11b9e 0xbc633c83108513 0xbd619c83370f6d 0xbde42789ff1071) (w 0x872194c5dd18a1 0xe243bf436b8b72 0x51400743738706 0x211407c887086eb)) (q (w 0x145617886ce8723 0x1d2228fc58d0b41 0x3dc144458f8712 0x165624c8bf48513) (w 0x312194c1f90651 0x6440cb89a10592 0x3120cbc08b0312 0x1840b046098146))) (q (q (w 0xb2c16b825c80c3 0x62c0468a1685af 0x7c2362c9a10322 0x30c2cd826b0ec2) (w 0xc5c33c801f0d9a 0x4940908dbb0626 0x2f236ac00501f2 0x1a02134c26904c2)) (q (w 0x109c25f436b86d6 0x373c51f84be8e53 0x23b2144c4990512 0x11c635472d824e) (w 0x9dc372473b89b2 0x1d060b881a08e7f 0x15d23a3c38b0da9 0x7b4188476b803e))))) (q (q (q (q (w 0xa242ea47b78712 0x195a144c1af0aee 0x2a4412e462d8c5a 0x1442b47cb9342) (w 0x373c22084148fb7 0x3dc2bc8b091a4e 0x1e323f2c54f02aa 0xd2444848019b9e)) (q (w 0x24363ed887b90d6 0xcb437483c106d5 0x1a042db87dc86d7 0xda472983710ca6) (w 0x1dca1b8c6b10dda 0x5e2329c21d0ece 0x21fa3b3c0f101ee 0xcdc43f42f585ea))) (q (q (w 0xbd41dd890c93ff 0x29e469642f590d6 0x112a486c6a1190a 0x126426c8289035e) (w 0x112e32e84928513 0x378251fc26b0621 0x20fa53bc6b106fa 0x126425f8a7f81f2)) (q (w 0x2bb643f834305ea 0x2c8e37a847f0b09 0x2bb60028aed10ad 0x37624fac9f504b9) (w 0x2c9e2a785550aa6 0x85a596c34310fd 0x1b3418b826b003e 0x18c432842178716)))) (q (q (q (w 0x1a8411283329693 0x19f4641889b16fb 0x49400f8da905d2 0x34f408e84d71002) (w 0x1410b892710ca 0x1dd43b4854f05ea 0x34043c787ab0f1a 0x2bb42a985550d62)) (q (w 0xbdc41e4801867a 0xcf440080f90972 0xbd418386c30d62 0x2bb217bcb2d15da) (w 0x20fa17bc2f7164e 0x2cb417b8499017e 0x1a4c19942f785ea 0x173c6008a789003))) (q (q (w 0x1c0467749279012 0x1dfc1438b491116 0x21f41c783870d92 0x6fc69e87470daa) (w 0x219421387930f82 0x221441d820f017e 0x13442598b2d05ee 0xbd418386a50932)) (q (w 0x15542a9854f0a8e 0x83e002885715da 0x3cc07d89e70fc5 0xf0a17bc4bf0976) (w 0x1d943cf8371042e 0x14cc3f187910f82 0xa443588d010972 0x11c494844905ee))))))))) (q (q (q (q (q (q (q (q (w 0x279210bc49909b2 0x253c1b480f301f6 0xa4410b896d097a 0x23b426c8929008e) (w 0xbd400284990d62 0x1be44484217841e 0x179c306828486e3 0x11340b14285978e)) (q (w 0xe5409087570aea 0x11c21384b90932 0x26c4a98902872b 0x324437a81bf0702) (w 0x12cc1ca884f1096 0x11c2b486a509a2 0x37bc4ac83fe8137 0x378469c87bd0fd2))) (q (q (w 0xef41ca8c910712 0xbd400283b70136 0x126426c80470ad2 0x224204dc20f11da) (w 0x85c04d844d867a 0xc5204dc34315da 0xe24648421783e2 0xfdc21387c11bc2)) (q (w 0xe5442246d5808e 0x15e41e48c90872b 0xa2436a8d5b0882 0x11c21383950a5e) (w 0x1134476849909b2 0x26c1a182f515da 0x23b204dc87f041e 0x12f405f820f0e76)))) (q (q (q (w 0x215c17a809b0932 0x16e41ff409b800a 0x1dcc37487bd0d02 0x155426b836b065a) (w 0xa261dd809a841f 0xbac3588d49191d 0xe561aa889086d7 0x99c47d46d58512)) (q (w 0xc5439dc369003e 0x2bea3a3c4b91922 0x219642787e38966 0xa24094883d06d6) (w 0x1554107859509ba 0x1435284d10a8e 0x26c24c80d505d6 0x112417b420f85ea))) (q (q (w 0x107c48142899252 0x256442787930fc6 0x1efc3f5872b0512 0x1a9426884bf01fa) (w 0x15a424c80d505d6 0x20f409487471366 0x83c39683bb11da 0x126406a82eb0daa)) (q (w 0x229a107c09b05ea 0xc4a144c20f0a9e 0xbac25f83150e76 0xdae1aa889685ef) (w 0x9b613682630179 0x6cc13682690621 0xf041df857913c6 0xbac2ea84411286))))) (q (q (q (q (w 0xe420d9c75b1366 0x1c7c03881b306d6 0x3ec07e89e70186 0xeec476812905ee) (w 0x1410782890e5a 0xbd424c80d5060e 0x219441e40058136 0x1e341dd8395108a)) (q (w 0x1a9426885470a9e 0x1425e80fd017e 0x1c617a809b0932 0x6ce4b683bf11f1) (w 0x156c0c7843b0839 0x1f8c6f283a90ac2 0xe54422883d109e 0x1634661420f81da))) (q (q (w 0x108464c83e5082a 0x6cc10785730882 0x1efc03889b30776 0x3ec07e89e70f6a) (w 0x2fc25d84bd01e6 0xbac35284d1000a 0x26c17a849901aa 0xb6c1ed40058fb6)) (q (w 0x26e53c85ce80e3 0x126447687e509b1 0x3f61378b34817f 0x1bc437041b38522) (w 0x9a60fb8a42841f 0x173a136c005115d 0x158459142898c7a 0xbde219858485eb)))) (q (q (q (w 0x2f1a1b5c54f11d9 0x186c12e43918dea 0x16bc50e85ac8977 0x1b742198c4a8b2b) (w 0x6ac41246d5901e 0x1cee1438b488e57 0x16bc2d680331439 0x1d6e2fe8d608e8f)) (q (w 0x21a2104c0090411 0xe6c190478d8752 0x1f6e1f7898c8f27 0x2d223f1c30d0b41) (w 0x189c24947e58556 0x23e600f8ac890cb 0x23ee29d85330e91 0x15ea4a1c599097d))) (q (q (w 0xfba4a7c1ad08f2 0x327c2b94959890a 0x279624285889367 0x28764e8834504d9) (w 0x2872576c1750311 0x33da50ec26d06ae 0xfd44324b2787f2 0x2d2623c865690cb)) (q (w 0xc542ba801f097d 0x1b8c30c841c8aeb 0x5bc3a68760979b 0xc541c481f082df) (w 0xb2412e474d8626 0x3006323870897b3 0x390a603cd8b03e1 0x126425f84bd07c2)))))) (q (q (q (q (q (w 0x15e2628c0f91897 0x31460d78c5108da 0x253263dc3810321 0x143c6194c8b858e) (w 0x3246033898a991f 0x6bc2a78c5102b9 0xa2412e4c5181f2 0x1a84199869305fe)) (q (w 0x2b243b58316992f 0x327e1338df08ed7 0x1bc44534caf86d2 0x33de0d889d49987) (w 0x2c7a680c34510fd 0x30ca5aacb551342 0x2c6c5ee4d038a8e 0x34b61ab88909a17))) (q (q (w 0x20fa69ec1e51bbd 0x35464488d4f86b2 0x35862c681e70b3d 0x2e226bac34d10d5) (w 0x29e45f44cb19962 0x27ee0d689fa9b13 0x2852650c1ad1941 0x1dbc3d04d8b83ce)) (q (w 0x57a6d2ce47048a 0xbac1968a150472 0x21fc6d4c0f9024e 0x35d41a088571b57) (w 0x34b64488d511a5a 0x1fba6d8ca691135 0x28ba65cc3171972 0x34b41364a2f9572)))) (q (q (q (w 0x34b614e89789573 0x136a6dbc3a90dc1 0x1cc42d74dd78256 0x15c2e947318b56) (w 0x5cc35e84e880af 0x256e4ad87ee89d3 0x174a6efc09b0ba5 0xcbc47e825d1a5a)) (q (w 0x19d45344d2d85fe 0x322e64583da9beb 0x97450886410b9d 0x1a0c35d86bd083a) (w 0x37f630a825c9bf7 0x1a2c35e88ef0dca 0x177c4574e018dc2 0x381607c83169c07))) (q (q (w 0x18f44d04e0983ce 0x325c0a5840a9c1b 0x6fc11582f50926 0x38361d88e0d1342) (w 0x19aa707c6ef115d 0x334412e4e118526 0x385e1a3883e99a3 0xd1c41f80f912b5)) (q (w 0x2ae44e786ef1152 0x2d6c5de495b90d6 0x384614d8e10977b 0x22a41c08e091c2d) (w 0x21ac55c89cf12b6 0x9c4339495b915e 0x256e24a895a9c13 0x38264878e090b59))))) (q (q (q (q (w 0x9c648782710b59 0x22ba432c20b10c9 0x14324adc85712b6 0xedc53e4e1d868e) (w 0x23bc12e4e218dda 0x3802711c68b0d7a 0x17645ef4e2b9c1a 0x347402489b097bf)) (q (w 0x2212716c2bb12fa 0xc5a717c3bb068e 0x79c65c4e318702 0x1a2c3578d0a9973) (w 0x38ce65c88a89a17 0x370a5c1cb830dc1 0x370e15d8e2d08da 0xc42716c6291705))) (q (q (w 0xd1c4e74e378702 0x3e471dc83f1c73 0x38cc71fcab91c7b 0x1a4c6964e3390ae) (w 0x390623785789a5b 0x2ae44568c511151 0x390e1a3887e98a3 0x31442e88e45907e)) (q (w 0x6ac0b14c519152 0x31444534e4780d6 0x3146719895b0de2 0xc42724c20d12c9) (w 0x12646eb871706e6 0x392672482eb03ce 0xfe424c8c6b09b5 0x153c7248dc312fa)))) (q (q (q (w 0x3e407980fb0932 0x22a455c88ad1986 0x215c719895b18a2 0x12ee35e84ba98a3) (w 0x31ae371861b19a1 0x237a668c6190db9 0x1b843578d0b1c42 0x34ec3b583810712)) (q (w 0x49424c8cc70a6a 0x2ae40d7815d0242 0x1f046f04dc38a9e 0x342c3768d2f1c43) (w 0xe041c486e10d5e 0x34ec29a82bb079e 0x153c0d78cc71b86 0x1a2c4874cc79572))) (q (q (w 0x38b44554d3b8dba 0x331c1e785db0702 0xaec2a78593035e 0x15d2663cab9115a) (w 0xdac09585758252 0x20fc721849905d6 0xdae2c98857198e 0x23b2663cb151c0d)) (q (w 0xbbc1894dc3824a 0x69408e88ec9c5b 0x107412e8561015a 0x1aec35e86190c36) (w 0xe040df820f0dca 0x38b43b5420f914e 0x164c24c8dc3041e 0xdac3618499036a))))))) (q (q (q (q (q (q (w 0x23b46eb8574836b 0x21fc68182eb0932 0x1424453883f068e 0x31441b58593036a) (w 0x34f418841b592b6 0x2ae471e81b4841f 0x4841c48cc6836b 0x6bc6e1815d079e)) (q (w 0x22b470b82bb0a9e 0x2ae442b89cf1572 0x14262128b0a86d7 0x38fc378836b114d) (w 0x5820dac95b036a 0x6d4435436b80ca 0x15d6219880e836b 0x268437084bb0dc9))) (q (q (w 0x15d62ba86dc8977 0x24398c3ef0e61 0x186c39f8a428ed7 0x256e13b85b08e7f) (w 0xc42628c6eb0cad 0x34b411d4cc783c2 0x1a842c8873f0976 0x1a8411d8af29a07)) (q (w 0x28f60868a3c95e7 0x12c2696c6a10475 0x34b2294c0e90a52 0x14a41bf4dc38d1e) (w 0x35721bfc2ff1352 0x14a605680a9053a 0x33524d4c4f71af1 0x1a844774cd58dea)))) (q (q (q (w 0x1d3e132874e91df 0x37ea294c2990a51 0x110c6de4d5d8d16 0x1a1634288009af3) (w 0x336a5aac5e116a9 0xfc3ab4c819902 0x31ae4d08c6a8eaf 0x6d20cbc1bb032d)) (q (w 0xeec55c41b58676 0x195a0dac1b510fe 0x1af46fe45098a12 0x2ae64d086e10dca) (w 0x1b520daca1d0369 0x1a844934a1d8d76 0x1a3c1994927844a 0x18a468e4cdb8d06))) (q (q (w 0x9bc3284dbd8c5e 0x2a7e54f89f49baf 0x22ba6adc2131ab5 0x79418a41b5836a) (w 0x2b961d78ae49bf7 0x339e1d78ce71461 0x16126fec1bf0b09 0x28bc3714e178902)) (q (w 0xebc517ccbb0322 0x307a673cce70dea 0xf245134e2d8dde 0x6d600281b4944f) (w 0x27f62c889fd17bd 0x174a0bdc17b0a59 0x136c1fa811d1002 0x14b62a786a112fa))))) (q (q (q (q (w 0x200637a860d18e9 0x15e43ab84411895 0x48429a816312fa 0x6bc49a815d0aee) (w 0x2ada24cc54f0932 0x1a2c3704757875e 0x312e2aa8d1c956f 0x38ce12883831a6d)) (q (w 0x79c3508e311c01 0x38c643588571152 0x261637684a31309 0x229a707ce0f1c61) (w 0x38c645788a318fe 0x4e41580131571 0x383a71ec2ed0e9d 0x383e1e2835b1c06))) (q (q (w 0x378271fc2ef0629 0x1c5c18b8e498712 0x38fc0b18df900d2 0x3782725c1af03ce) (w 0x38fc38b8b5d96ba 0x572726c06900ca 0x7847034e4f8242 0x393c03280691c9a)) (q (w 0x7bc3fb4e4d835e 0x1362728c327062e 0x1ef43e08c990a2e 0x394e09284da9933) (w 0x39563e08c990a2e 0x392c4544e5788da 0x36f2725c86b10ae 0x31fa72ccc9d0942)))) (q (q (q (w 0x1bc47184e5b8de2 0x22bc0da8e31914e 0x392272ece4b0d42 0x1940348e498e2e) (w 0x79c4b38e3f02c6 0x39866fb880e9cbf 0x398e2c48cc118a6 0x6a445385030de2)) (q (w 0x397e0da88a31cbe 0x22a2732ca9b0839 0x215c72585f31cbe 0x383e7078e5d10d6) (w 0x20fa10fc03d043d 0x383e1e2835b1c1e 0x58a725c6bb0db9 0x39760d78e4d9c9a))) (q (q (w 0x176c34c81b51c62 0x21ac42b88af1c1e 0x4246264e0f907e 0x397e1a0887e989b) (w 0x383e7078e679122 0x219e433834110d1 0x133a707ce0f115d 0x39a61f688f70062)) (q (w 0x39ae1ed82cd1299 0x383c35283c506c9 0x39ac53383989cdb 0x22b441282e5038e) (w 0x17c2a7857908d6 0x2b5a533cca102c6 0x34744be849f02f2 0x39be2a7857908da)))))) (q (q (q (q (q (w 0x58c0ae80690242 0x22442da8a671bf2 0xd92533c8571cda 0x13a416c4e6d8d4a) (w 0x13a641383a907b6 0x8ac347854f1ac9 0xf6c4a686e1052e 0x6a473683a9156e)) (q (w 0x383c3528a6706c2 0x21dc3f788d894cf 0x39b67368e0e9ce3 0x39ce2da8e6f1159) (w 0x39ca73acccd0af1 0x58c0ae80690242 0x1bb2739c6f71bf2 0xc541b486791c26))) (q (q (w 0x326400a87a5062e 0x15e401d846d1cde 0x58c0ae85771a4e 0x214452288631c9e) (w 0x39b41e286f71ce6 0x214653385b509a2 0x369618b83691b49 0x2b5a709c1b51145)) (q (w 0x26ce2b989b3093e 0x142c3d083690ff1 0x26cc2b887b10cb2 0x5e44f387b90ffa) (w 0x79c2a7870f0186 0x1b0c6d281e103ca 0x142e456886b0b6a 0x142a3d0c2e90665)))) (q (q (q (w 0x37e437b812102b2 0x56653388510f9a 0x153c26d8e5909bd 0x12843cc450b9176) (w 0x153c26d84df193a 0x36f464e47b18b6a 0x1ec23e6c54f09be 0x37e40ac815f00d2)) (q (w 0x11246bf415990ae 0x136c26f8c9d093e 0x1ec62a783b71a4e 0xe64189822b0f41) (w 0x9723d0c6a10702 0x19246ff48518456 0xa4438a49b38bea 0xda41c98dff0f2a))) (q (q (w 0x1fbc18b85f50bf6 0x20fa533c6c303ce 0x312c26e415982b2 0x312e33f82ef120a) (w 0x35fe04581170321 0x15846d2c0a50349 0x396628785889c9f 0x2940d284570199)) (q (w 0x18641f385b09ce7 0x1b846e1894c9cef 0x5644534e7987b6 0x4743d08e7882b3) (w 0x1be473547a18df2 0x312c189838119ba 0x16d43d0815f00d2 0x72c42b886b1bf2))))) (q (q (q (q (w 0x1a941b08e6d02b2 0x8ac25d41599c1e 0x5660ac883e8f43 0x383e112811d19b5) (w 0x383c1a28bff113d 0x34cc46d4e0f8dc2 0xa0c1b9871703de 0xc5418980b304ba)) (q (w 0x336c17482ff0dc6 0x49444f86a10666 0x383c112811d0242 0xd1444f81af02ba) (w 0x35ec19940b382b2 0x932699c31305d2 0x1a846994e0f98e6 0xd1444f81af044a))) (q (q (w 0x2ce0ac80b30702 0x2cc46985e31c61 0x21ac0ac86a1036a 0x34b453c40b390fe) (w 0x1a3c2e788091a67 0x89435086e1156e 0x8943508cb29c63 0xfa408b84cc9967)) (q (w 0x39e61a288ae9cdb 0x644371802f197d 0x39ee0df81171976 0x396a73ec117032d) (w 0x223444086990bc6 0x5640da80b31cf2 0xcf41ab888c8167 0x163a059c1590166)))) (q (q (q (w 0x127c18984a3077a 0xedc693867f0cee 0x163e0d7854f0a5a 0x2eb273cc6a11c01) (w 0x2eb61e781630542 0x2eb40d781ab0025 0x4e112831703be 0x11ac4b18d7b192d)) (q (w 0x21c40d7854f0af2 0x14b2009c2250026 0x258e434889712fe 0x89473c83810026) (w 0x4741e4815c8027 0x39e611286e119b6 0x2adc40483b31c61 0xece73c83130cfe))) (q (q (w 0x34b4126807b17c9 0x6ac41589a10592 0xba40ef8bad035e 0xecc1c08313062e) (w 0x35ec71843b3844a 0xadc6f04e79835e 0x11b41e78e551cff 0x153c66485791a4e)) (q (w 0x39e41c081af0b6a 0x4c1d9887110ee 0x189c55b85ce8027 0x153c29686770dda) (w 0x258a1d9c8970d42 0x89400983b30702 0x6d42c788b48027 0x163e112858e8767)))))))) (q (q (q (q (q (q (w 0x1b8a4b1cd971759 0x365e64b861519b6 0x6ac02f81971055 0x2f940ae815f022e) (w 0x8941d98d97023a 0xb8c00343b38b1e 0x6bc0d5882b1342 0xe0418b81df175a)) (q (w 0x2612003c2250766 0x349c2968677093e 0x1c43881af0a9e 0x1e11285b50c8e) (w 0x23da1d9c07b032d 0x1c222c7c59103f6 0x2cc00986a5000e 0x23f4073400782b2))) (q (q (w 0x19dc37686270926 0x4e350854f0a5a 0x5641128007112e 0x39e66d86e0800f) (w 0x1a84199452d844a 0x77c22f8e0e930b 0x1a4c47e83151012 0x2df45d6c22505d2)) (q (w 0xe0429686f500be 0x5740b1811d12c6 0x1646594963844a 0x13442968ab71012) (w 0x10742ad8cee8a5b 0x124c3318cf29c1f 0x151c1fa824d0b0a 0x57c48284dd00be)))) (q (q (q (w 0x4745be46638cfe 0xc5c17481df0cc6 0x89429683810626 0x2eb454b8cb28a5b) (w 0x13445be86a10d26 0x9340b98bd88cc7 0x65c0458031031a 0x7d6413800f03ea)) (q (w 0x52c007858f1cf5 0x52c11281f5028a 0xa5c4d041f5828a 0x137412683f50926) (w 0xc4c18b867f03be 0x57c02f81f50702 0x8940da8663023a 0x6a40d5852d0dea))) (q (q (w 0x1bd471541f592c6 0x60c266452d8d42 0xa74527819d086e 0x1a5447e8d431012) (w 0x6fc4d08d2d0d26 0x207a331ce31044a 0x6ac007805f1cfa 0x35ec0a5814502be)) (q (w 0x10dc2634809823a 0x1b8c493857d1206 0x2df434786930d2a 0x60c2644963837e) (w 0x249c14e857d033a 0x2bcc349869511fa 0x258c36d83b11342 0x20243318225037e))))) (q (q (q (q (w 0x7d443684d10a5a 0xfc68e41f5836a 0x5640fa88908a5b 0x184c7074007800e) (w 0x7d60df86f518ea 0x1a3c34a88ff1a85 0x198e3528709130a 0x17c0078e7d1055)) (q (w 0x5740af81af0356 0x198c08e814b028a 0x134428888a3044a 0x3942331c6a5036a) (w 0x14a4569480986e6 0x69400780ab00aa 0x178411286a109a2 0x15f40df83010d26))) (q (q (w 0x1a542ee8ba5098e 0xe0437186e11cf6 0x2df4174868f0626 0x3942055c5dd0bc2) (w 0x209247fc3bd0792 0x52c0078117032e 0x57c02f81ab028a 0x228c055811d02ba)) (q (w 0xf3a055c1b502b2 0x2ac43541979cfe 0x5642ee85e10cc6 0xfc2003c0b3000e) (w 0x1c44840ab8862 0x1682003c159067a 0x93c1b940b3802e 0x1c5c0accde1032e)))) (q (q (q (w 0x5642368c988cc7 0x1c43f49638a9e 0xbb41894007907e 0x2b4e2508d30930b) (w 0x35a413383691bb5 0xcb467889690516 0x2bce09382eb1272 0x2bca432c8651939)) (q (w 0x49c17589390fbe 0x1c2da8cf110d6 0x1f7e08489cc800f 0x2b4a04dc09b14d5) (w 0x49c63784db0782 0xc5c13083ce939b 0x285c0d14ad38712 0x285e22c8457053e))) (q (q (w 0x20fa5becc530839 0x12426f4007800e 0x2f6639f8d3a975b 0x10c422a8d230921) (w 0x34761118ab899e7 0x19741268d570925 0x17842c28b230cce 0x107416b8cd48ccf)) (q (w 0x1af435d85cf0c76 0x33562f086830d16 0x10746abc4590bad 0xec42188cf31422) (w 0x102a679ccdf0b0a 0x112c59186670412 0x1332104c5e10b0a 0x1a2c34686bb19e6)))))) (q (q (q (q (q (w 0x161466f8575073e 0x21fc1cfc6a1037e 0x21fc70686e08897 0x112c2f08d1d19aa) (w 0x151c07684d10b26 0xe7e1cf88868ccf 0x174c679c4550839 0x1aec2668a1107ce)) (q (w 0x1644341868d0d7a 0x1644934d698bba 0x17742c88c851966 0xd7a659c88b124f) (w 0x32cc32786271aaa 0x11ac6b486dd0bea 0x17742c8873f0b0a 0x173c22f841c9967))) (q (q (w 0x133450883e70ba6 0x1a0c34686bd0d76 0x32ca6b4c5dd0b22 0x38aa1cfc39f037e) (w 0x178440088870d42 0x1c07684d1073e 0x6fc493439f8a8e 0xe7a225c44b10fe)) (q (w 0x20521cfc0070cce 0x187a333c4d10a22 0x18f464b86710296 0x2d5455c83b10596) (w 0x89435085e11c02 0x38c40bf8d028c3f 0x35544868be5053a 0x187c33385dd0b1e)))) (q (q (q (w 0x13442a3839f110a 0x35920bfc00701da 0x1a2c34786af1636 0x65434a8332873f) (w 0x1b7421b843b099a 0x15842ad841d073e 0x112c43f8a0d0d42 0x112e076823509a2)) (q (w 0x35541fa86271265 0x112c003490d990a 0xbd448082088897 0x184c37083b1037e) (w 0x20042688cd50dba 0x199a104c44b1a3a 0x824442861f121a 0x5fc00380ed09a2))) (q (q (w 0x644690809882ff 0x266372861b0b0a 0x1072104c1e70ff5 0x334420e444b87ce) (w 0x8ac55c47fb8d1a 0x5fe0bf83649003 0x10d46a181951a59 0x337c4d08e590866)) (q (w 0x156c1cf841d19a2 0x134464785470ac2 0x7d221ac225037e 0x6fc268843505ea) (w 0x5fc44088b506ca 0x5fe00380ed036a 0x15e46938e5702b1 0x177433341f59992))))) (w 0x10d62b482250026 0x21f444581af03e9 0x10d62a785b5086a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,9335092931777203462164),(9,8560329682331609342039),(17,7969840204543671058565),(21,103364831690885),(27,8412530502476195242009),(32,8892262985418631422092),(43,74357498236005667501695111),(48,144128933447737351),(56,9445818439364976787616),(60,936832844864536709),(65,92369178460297),(66,131956429430928),(72,1121523314164293729),(76,348491185207636623908313816981782540746884),(77,5050929130352703849243490825650342),(85,125358352932996),(87,113260906021007),(89,454917440850173957),(92,68725181653069),(93,4501496501875354517541),(95,3579091736499086106645),(97,213856219611140),(105,68727060865116),(106,391858251249393671),(113,463926291520200745),(115,9445872479811390455958),(126,4021678471983831351342),(128,6715299436706505596949),(150,495452588557656105),(151,3172948079714691497988),(153,10268893316),(154,100615582834820),(156,972861642084778119),(159,68726725247036),(172,1819516376227160096),(183,161084493742107),(188,224851335888900),(189,1126021967331868859),(191,42540427928835113841530901575072669750),(199,122608164176012),(201,454892702778335252),(202,122605681148044),(203,1819516376227217440),(204,52232909922324),(217,4095668111911370047540),(218,16979255381),(250,2292164854300572480871638965157913),(258,1153060605781205159),(260,486444289120182313),(263,148570336168010611489771765766),(267,722987208043732522256977526788),(268,463901001544548359),(271,10847144912193109417993),(283,563009333223759925),(285,9076838516396282732694),(291,382835108740366361),(298,220455974060076),(308,9335097462319832473769),(310,16643711061),(312,71335183677961894102442152),(313,247720521641435143),(314,1153051809688166560),(319,130303739035796),(322,9445872508951535845545),(324,74357830281905344559308966),(338,3624304664),(344,68723436593188),(346,2271852729299684337512623165022254),(354,563009333827764284),(361,106115355779241),(363,132503634845865),(364,106115355779217),(365,132504104681649),(376,67623992074276),(378,1139543211977072800),(379,9445800442560935207072),(386,23112737947774411899109361344386833404154432815272),(396,1765446242194079790),(403,454899300049461268),(404,1040457421158785193),(423,99510097608728),(424,633900564823228747904940826758),(425,16711360564),(437,184665178586136583),(439,1010189298707611369461237751830),(440,141304224555072),(441,1819489987679658030),(442,100615448477828),(443,9298023808193998979227),(445,1108009767241474203),(446,563017031214342189),(447,619039843447665090482226553015),(456,1139548160853319905),(458,11342651456),(459,12953559214),(460,139101174472878),(463,9261305957132572278871),(473,9334813692657119928453),(505,8707709976289488437393),(513,74357129229057803783684231),(522,224306412503116),(529,1085497268072390852),(534,3320765255824458498092),(538,1569464773578715269308480320230533738073127179486411268121),(549,1031444175731146949),(550,12282306624),(552,633901772974109457307407745174),(585,1071984270166769830),(586,9335174030110768922792),(588,3579060210200840708116),(593,67076719501344),(605,140754468774062),(624,74357498236005667501957255),(625,13826097307),(628,633901772494494108640636207120),(630,999917878962077846),(632,9076770979996205965462),(633,3285287),(644,2515298598551167508531403343396908),(645,594275295504482316946038112260),(650,563000534983155748),(653,563012082607071317),(655,56631627382820),(658,138555311251642),(660,9076838540038198648975),(662,3763487110841554247684),(698,9445872513900076630225),(707,77379554490087314904318097),(711,8560329707623531487365),(714,8560320698774942154884),(740,594278926303732231058777817224),(744,454893802491289620),(746,1837521980522930254),(772,6494042131851214160008),(779,53332488675360),(782,8449626711987856973988),(783,77380587593332082366406825),(786,633901471333153050184327233708),(790,508963388110798895),(809,30830486412029407640477702),(817,34154552719551230071848964),(834,124806852034710),(857,3154452488),(866,1139506373974982801),(867,1139514621787897910),(872,76473745654672370307825840),(873,5963280981679716535897700746731526),(874,633901773896658352168423325849),(879,9445872508951535780027),(901,140754468946094),(902,36876370028337545041420332),(903,216055242866692),(904,136903762026582),(905,136903760986196),(906,213858904293420),(907,222652312633348),(908,3318039),(909,7748447747163028619411),(910,33853944789827131569438764),(913,3252489),(914,3318025),(915,1992356458997481521156),(916,418881500093194260),(917,79169199546393),(918,423386199433338905),(919,3318029),(920,5132024103121443089840328007811204),(921,15089684372816524361732),(922,3318031),(924,22542538678277),(925,7584186415),(926,414377896640176147),(927,9445872504003733766317),(928,122056529330323),(929,200664764760108),(930,3763586205431351590988),(931,8560320698774942154901),(932,3320765255823988736044),(933,3350807),(934,722987208486467894123423760388),(935,37480832969660160073408558),(936,999917325514842247),(937,508960089911697440),(938,3318043),(939,1153060604975890604),(941,37783101318059662709833774),(942,3318049),(943,3350817),(945,3219749),(946,3252517),(947,1842018978516606982),(948,3350821),(949,5132024103121443089840328007811207),(951,3252519),(952,563017030409134125),(954,3350823),(955,216057927548972),(956,14646976032994075500562),(957,30240126844950),(958,17531416866987303042596868),(959,222105241501740),(960,224854020571180),(963,1819489987478298665),(964,302086689357514680561196957728),(965,56631627014151),(966,1139514621653680180),(967,213861052039244),(968,216060075294796),(969,842272648067317908),(971,1139533863711408192),(972,4095636590559383044100),(974,3350845),(976,9445872503453977600167),(979,3350847),(980,9445872508950864920789),(982,3219781),(983,3252549),(984,3579060199204315201558),(985,3318085),(987,454899300049502253),(989,3252551),(990,3318087),(992,222657145061452),(993,14942268070955837972498),(994,217709342736460),(995,14647120165776485146642),(996,14757823148216879308818),(997,1139506374780387476),(998,34155733464288837255610372),(1000,626472621138396292153590710424),(1001,3285329),(1002,3318097),(1004,224307217989731),(1005,623994323909329235074583462020),(1006,222108194734179),(1007,117110606135443),(1009,3726683693039764267029),(1010,62129655259183),(1012,3318109),(1014,192970331111500),(1015,486444288650321940),(1017,1108003718115508390),(1018,454900949786730537),(1019,18135842856281024290144260),(1020,18135842856281025699545094),(1021,9445872502353728004302),(1023,8560329705973257527462),(1024,9445872508951669956775),(1025,3285357),(1028,122105234316143551899140102),(1029,118211795779732),(1031,9445872513900076630220),(1034,77380587588826833606058132),(1035,250093509938992619872183500836),(1036,1080990366486618164),(1050,14429642884),(1064,1040433780786299047),(1071,1026920227554115624),(1074,70126220356796744439488534),(1075,1121495267557163060),(1085,11341922356),(1139,463924093772251215),(1140,84122438606985),(1141,382835107532316694),(1142,51682885672982),(1143,8892375605650314944687),(1144,108313439240333),(1145,382838957635182617),(1146,382838957366747161),(1147,8560320698775009263749),(1148,3136216737647807332357),(1149,37782363340203724858834988),(1150,1071984270166614182),(1151,3726535066004381401094),(1153,15101321420),(1154,51682885394454),(1155,117107988676740),(1156,454892702174330888),(1157,9445872506201884500116),(1159,71335183677961894102401192),(1160,84122774159492),(1161,8744711522236567945300),(1162,140754468921580),(1163,60480052568134),(1164,119305065365528),(1165,1013427028241064089),(1166,1116981226327769152),(1167,67077793366063),(1168,8302007694811517321352),(1169,119307280056404),(1170,119307280056406),(1171,594281042772673979322696278176),(1172,8389509214),(1173,68725785616399),(1174,3800484172986658922534),(1175,1121520016703504534),(1176,7382745171),(1178,47834460618772),(1179,84672664223886),(1180,30240126828564),(1181,84122639433780),(1182,9150274193224595308596),(1183,1153060609002873020),(1184,117110136283270),(1185,3726688205987186515988),(1186,1153060609606557877),(1187,123709488275604),(1188,454896551270432809),(1189,140754468946101),(1190,1153060605445677230),(1191,508960090381033489),(1192,15089679859869974413318),(1193,1153060609002676412),(1194,119307280253014),(1195,9076770979995400429718),(1196,8892344070006422151300),(1197,8707894651363545030829),(1198,1013428677844189334),(1199,10268876934),(1200,46733808001044),(1201,153824579472834457861469249420627280134150),(1202,4169419059958408093734),(1203,454896551270359060),(1204,32989040254996),(1205,117108257235078),(1206,8389361724),(1207,8389492796),(1208,15905824828),(1209,108312969494662),(1210,9187302776163004817432),(1211,1008928926440472731),(1212,8265105224754282021006),(1213,9076816018191502762162),(1214,53332153090118),(1215,45633759518740),(1216,83023128215684),(1217,33854018585810625662386222),(1218,32989308690452),(1219,120409141018772),(1220,549493036112338983),(1221,238708374114467845),(1222,76171182117838041390874820),(1223,55531578957860),(1224,13503521126143398363201),(1225,945856537129287827),(1226,623994323909329235074650570885),(1227,32989040255012),(1228,3689754181594427990020),(1229,454889953395154949),(1230,137453853434066),(1231,122056059568270),(1232,16980091054),(1233,118761551708181),(1234,288263914947772460),(1235,12147925126),(1236,123709488275589),(1237,14295687315),(1238,76171403451734880096239771),(1239,1475820599486753849348),(1240,454892702644117542),(1241,9334899240156701376593),(1242,68916630877785510250807444),(1243,8389492828),(1244,54431530385428),(1245,9335160511064878760114),(1246,486444289657053225),(1247,1026937827122905229),(1248,33854018585804027250196524),(1249,1153058409375523029),(1250,562985691106377760),(1251,72845455256526777146785932),(1252,141304224751680),(1253,436896997308817433),(1254,252568180980959708661904621572),(1255,1491009),(1256,1573046),(1257,756666864167780384),(1258,508960090515308561),(1259,563017031214440493),(1260,7674638263316085088398),(1261,1572919),(1262,16711491639),(1263,16711598249),(1264,563000534983155732),(1265,217707194990636),(1266,9445818456959042035872),(1267,218254266122244),(1268,414377898519330836),(1269,9445602263833211363488),(1270,116562259910788),(1271,75868175800576053846638739),(1272,9076816018191838306482),(1273,138555311210669),(1274,999894786331902102),(1275,74357276803008194235818162),(1276,131956697178221),(1277,436871705521209361),(1278,596758434119240263244606505128),(1279,12148088886),(1280,12685058222),(1281,9076811516241478590614),(1282,16711589953),(1283,16711491636),(1284,563017029805252677),(1285,127005875298344),(1286,127004800630824),(1287,81919790981188),(1288,1040433780048076967),(1289,103366643679372),(1290,382836208453320729),(1291,63174011819638993691345038),(1292,141303956250688),(1293,563017031214735452),(1294,633901773527669425849033752729),(1295,16711606336),(1296,846767450393575557),(1297,125908578640005),(1298,414377898519330841),(1299,553978491851513876),(1300,4612100396326712680473),(1301,563009333223923732),(1302,8191327264458147291268),(1303,626470203840141370708018331796),(1304,9445872479811256221844),(1305,117110270509203),(1306,63475173264295088192798852),(1307,79172421296209),(1308,382843355278901268),(1309,792713258540826760),(1310,846764701144719493),(1311,490925348289396781),(1312,8412674679793524318368),(1313,9335097462319832473764),(1314,963862685744357416),(1315,68725651284021),(1316,117660629778487),(1317,9224480046622218576019),(1318,9445854497302006898841),(1319,123708749963414),(1320,67625669918740),(1321,8560320698774472663204),(1322,118761550553109),(1323,8302007728900203405472),(1324,130299712094256),(1325,972895731307806868),(1326,117112082432069),(1327,4612194980714644938793),(1328,69823731201487537983512728),(1329,60480052420678),(1330,495452589698629654),(1331,5131915129334524990031733062967316),(1332,67077793439838),(1333,1121523316177813670),(1334,9076811514592278274246),(1335,972895730301067411),(1336,118209782145156),(1337,563009333827960868),(1338,79167588868105),(1339,1819522976518250549),(1340,131957435981998),(1341,846771848775729300),(1342,4095641104608263618604),(1343,83568588398613),(1344,8781695141208258961583),(1345,62129320009798),(1346,62129655570480),(1347,77380144799408473029337248),(1348,9445746396066469306528),(1349,563017031214735420),(1350,1071953480082833553),(1351,137451571470514),(1352,103366643679380),(1353,1080990368634101844),(1354,1139548159779283125),(1355,9076843046387410083975),(1356,87970997715039),(1357,77380587521266241387331744),(1358,8892371100950437871782),(1359,999893686014886033),(1360,60480052568102),(1361,9076816013242291151026),(1362,56631627399206),(1363,1139514067200614494),(1364,8855301943827497287845),(1365,118209782366374),(1366,131951059410985),(1367,9076870068535266418886),(1368,9445872513899606876357),(1369,37783101318059662709923844),(1370,77380587593330981645754388),(1371,140754468757692),(1372,140754468872366),(1373,1747442840008957956),(1374,26391030702085),(1375,508942496047636512),(1376,5132063716899214248877074236506260),(1377,3136320334185749331972),(1378,56631425687559),(1379,1080994217999302821),(1380,382843355748802580),(1381,31131979875570177766735876),(1382,1787959290313760772),(1383,102266259513485),(1384,508963389520142377),(1385,292763115857379348),(1386,118211795779765),(1387,1837530776884428881),(1388,140754468946029),(1389,1135006620221620248),(1390,7382769755),(1391,15053052131384536842321),(1392,1432212305764335662),(1393,139104060145843),(1394,626470203840109838363264188561),(1395,508967237811044429),(1396,9261373529272213880982),(1397,119860458823823),(1398,120407261872268),(1399,68727060865084),(1400,12953264180),(1401,30830818381368988665061396),(1402,972895723387936791),(1403,405366852517601329),(1404,14905473675745324285998),(1405,626472621581253276056335949976),(1406,118761551708341),(1407,4575067281746565644332),(1408,3099287203109908037636),(1409,16980336855),(1410,14429888659),(1411,4501460462632102674469),(1412,53332421550112),(1413,37480722248671019093557292),(1414,3173083187703512612868),(1415,12684599388),(1416,1153027620096835729),(1417,490942942623146004),(1418,382828510462550021),(1419,9298185950420471021628),(1420,1153054008711544977),(1422,15053052124237241425952),(1423,633901773749088905377800044732),(1424,68725651243067),(1425,9335137992517187395744),(1426,53332421550148),(1427,31133160660864922755940356),(1428,37936372719621),(1429,1107986125593690151),(1430,11342651446),(1431,61029405655120),(1432,14967038156),(1433,139102651007180),(1434,2361457992901419450412),(1435,7305658333200229924999),(1436,4575211414528975290444),(1437,4169419068205819101221),(1438,722987208006830026910370938884),(1439,9334899240156768485456),(1440,247725470047715335),(1441,12953493558),(1442,72845455265533976401526924),(1443,14646962519995230396420),(1444,508967237542346769),(1445,62129655570512),(1446,16711589942),(1447,3542180230654153293840),(1448,4612194980717128228900),(1449,614076294861681134167680811156),(1450,77380587615855579202371753),(1451,1031423831544316038),(1452,222657614962764),(1453,391858250309730311),(1454,1819489987142688788),(1455,217709812637772),(1456,9076820523440733208726),(1457,88255274414892394825711620),(1458,167679415926828),(1459,33852284393686771224117264),(1460,136903627808916),(1461,4132476041012858945552),(1462,3099395315889445421062),(1463,563003286044188704),(1464,122610177990860),(1465,563003284902903825),(1466,1427703210793713745),(1467,1992482575181888716818),(1468,59380540940324),(1469,68726255427661),(1470,77380587489741044532781262),(1471,68726725247067),(1472,30528771529027799841030148),(1473,1153060605445128286),(1474,463924644199129120),(1475,562985690770808864),(1476,609136625549358428175966994566),(1477,1459212464192790532),(1478,1139510223473770644),(1479,508966138433806377),(1480,59380540940356),(1481,1513271053555212304),(1482,8523395679932774531204),(1483,2515249074903823188992562502352900),(1484,923341288442593425),(1485,8892267488468502978700),(1486,6493974569610130817159),(1487,131957436063918),(1488,80274080768134),(1489,959370086871089316),(1490,130307430326404),(1491,1468220762757849127),(1492,1643868844672458756),(1493,33853944789819434383802372),(1494,423386196346060807),(1495,2089231806845254059076751080964100),(1496,92918531629193),(1497,119860794867909),(1498,292766964148019217),(1499,454914145603756037),(1500,563017030878896181),(1501,33853944789819433645621292),(1502,1764772674006149489202814628544516),(1503,1013430323420283030),(1504,68727060881502),(1505,563012083211083824),(1506,1139548160853377249),(1507,1153060609606951141),(1508,10402971780),(1509,8892375604549394137252),(1510,9335178527112588542140),(1511,74357129233564152391721113),(1512,788217906056052881),(1513,689131017068421252),(1514,508966138030718993),(1515,609136020532996765652402487430),(1516,633901773380113489857359544488),(1517,8892375604550803300525),(1518,9187550532977523703905),(1519,1085497268072390820),(1520,1121526065091354820),(1521,100615448576132),(1522,12282159236),(1523,9076770979996407218326),(1524,9187519006128649724039),(1525,1121527164602982497),(1526,62128715882575),(1527,4058707082415199346758),(1528,118761685950660),(1529,7969961830873688367239),(1530,391858252256043033),(1531,9224493560170953719986),(1532,4612194980714980483113),(1533,9187491980683802845344),(1534,118761551708293),(1535,436884899660742676),(1536,1157561458710020209),(1537,2089311044680134223620899460161575),(1538,1013423727357198486),(1539,30225285519868054475153412),(1540,999914030134198422),(1541,30829748465705265861550086),(1542,8523368657784919343254),(1543,1067452079008948356),(1544,140754468831425),(1545,77380587539278989488464020),(1546,14647165178680061501444),(1547,1121518367436087446),(1548,1153058409375654104),(1549,1121520016569286804),(1550,549493036112338997),(1551,1153058409979633880),(1552,1153058409308528856),(1553,1153045214564843713),(1554,9076798002144061571207),(1555,8302007728900203028615),(1556,1121518367436087431),(1557,75264192600716641195188359),(1558,9076838537839242788999),(1559,1121528813937500375),(1560,9335137996365948010660),(1561,140752589668568),(1562,8707908163813707849909),(1563,633901773859715317827228033172),(1564,1139543212782297220),(1565,508960090515251217),(1566,14430150809),(1567,140754468626620),(1568,114905475432540),(1569,999912927468372103),(1570,1130525566757953671),(1571,9335065933273479258265),(1572,1013416031178408084),(1573,30830818372360688690577412),(1574,14497259667),(1575,138554573168781),(1576,62128782966832),(1577,9445872495206566863053),(1578,123709958062288),(1579,1135039063399170237),(1580,508967236401635369),(1581,136903627808921),(1582,8892253978219376681096),(1583,1139543212245655733),(1584,77380144848956864486310063),(1585,9076798003793396162710),(1586,382836208453361669),(1587,1139543212245655740),(1588,968374537145335958),(1589,1139548160047636654),(1590,98967322140813),(1591,423386197419933718),(1592,1013422626436186257),(1593,131957436039345),(1594,9445872508952005894313),(1595,148439304364038),(1596,71939646596776409890603142),(1597,87970863480893),(1598,405366852517552172),(1599,9445854497302006997205),(1600,140754468642997),(1601,88859848212345678522023942),(1602,1040457421293019305),(1603,224308627095628),(1604,139104396083393),(1605,9445872482560505094304),(1606,959366236768223379),(1608,238708374114541573),(1609,16617114660564635238629881849370001412),(1610,563000534513369133),(1611,72846340961463739788607638),(1612,8214628457660128986473914811645958),(1613,130298906689572),(1614,60479448473622),(1615,4575080794195117850661),(1616,436871705521192977),(1617,9335097462319832539309),(1618,490917101146767368),(1619,131957435777167),(1620,27204004159657838140555282),(1621,1157557060663509113),(1622,68726859505751),(1623,558481542260047909),(1624,4990064567963310287404147288637574),(1626,3468379737510098706453),(1627,175378145067084),(1628,9445872431973909471252),(1629,8855504633849214926996),(1630,2292152472784079615701248995540996),(1631,138003005079700),(1632,1153045214162182304),(1633,141304224751712),(1634,37480131907821365780660300),(1635,270245118056177705),(1636,436899747228819481),(1637,252563344687385440337195581444),(1638,436896998047211552),(1639,12953264182),(1640,1153060609606852813),(1641,4612122914324513988628),(1642,76473819441644816385253542),(1643,139104395829441),(1644,125357547167876),(1645,138000991568022),(1646,83572547723273),(1647,77380587588826831726575764),(1648,15053092659383337893938),(1649,454892702778163205),(1650,463893304023654407),(1651,76472970819332340091977876),(1652,1139547611097505980),(1653,1153060606586691772),(1654,47833453633555),(1655,633900261816965557705730424984),(1656,391843405828882440),(1657,119860794851527),(1658,423386199231766547),(1659,508960090515578897),(1660,139104396026049),(1661,508962289807368260),(1662,901257829432690471489281269780),(1663,47832447107091),(1664,16711491638),(1666,102815075844238),(1667,423386197419933721),(1668,131947905556497),(1669,9261387048868261929054),(1670,9445818456959444689056),(1671,53332421533776),(1672,123709488275652),(1673,1035923583082487951),(1674,307043285955912527111399260236),(1675,67103352950413652806238343),(1676,279804977871408416812245041188),(1677,7382720599),(1678,9445872508951669842087),(1679,3505273228957730586668),(1681,123709689569425),(1682,124808865546388),(1683,53332622811168),(1684,9335174030110970544343),(1685,1121515609998917656),(1686,1040432131183337622),(1687,131956831281231),(1688,30829305680793252013326340),(1689,72544367760985911259971734),(1690,885524789128048197636),(1691,247606143699950350403966746630),(1692,17531416839961858464342022),(1693,633901773380113489854272471208),(1694,17531453764973553806098438),(1695,495452587550883862),(1696,999917878961954963),(1697,140754468831411),(1698,9445746393866908999833),(1699,3542193746401240399948),(1700,37782363340203725060235317),(1701,67077793480783),(1702,8560329705974398263431),(1703,16711688216),(1704,16710631448),(1705,8744770122914773704864),(1707,74357461319990176701268134),(1708,9076870068535266394247),(1709,252566971723193293342576549927),(1710,76473819401112418329657513),(1711,382835107062530056),(1712,486445391383273513),(1713,216195324652494865),(1714,589329282504676333603024257111),(1715,116561924366485),(1716,626473528497010440557682827412),(1717,549493036447842323),(1718,14647264289761727758386),(1719,53882445774898),(1720,103913848496181),(1721,423386199232012307),(1722,16711688244),(1723,9187491977934352736390),(1724,62128246104143),(1726,55531914371117),(1727,959370085461532805),(1728,1842007985816510510),(1729,3800484172986658979881),(1730,31131795439656287464644612),(1731,4612122914324849532953),(1732,616566683931880379303698219143),(1733,3726625139097782788121),(1734,68726725238869),(1735,1157564208629153856),(1736,563003285440045109),(1737,2398315446753254703125),(1738,309518561313305554164793163820),(1739,626470506219363885588262731926),(1740,34156176249234388490338350),(1741,126457663250575),(1742,69521425955105635424272534),(1743,2089231806845364757556692634509333),(1744,17531453733450004876681220),(1745,810742502202318997),(1746,999912927468372113),(1747,67077122302031),(1748,3210116305033915342873),(1749,6715006702730659307545),(1750,454899299512557576),(1751,382819713698390024),(1752,8486367032112642244672),(1753,454917444138770437),(1754,463926292795170823),(1755,140754468946113),(1756,14646962510098753290244),(1757,382843355748802585),(1758,4169464099250867585028),(1759,216195324518277137),(1760,563017030879060045),(1761,1130530512345358486),(1762,62128782958640),(1763,26391433519112),(1764,143617668984422448746939432964),(1765,68726725271643),(1766,15053106176229332729888),(1767,1842020078028251140),(1768,68726724976693),(1769,13429788191944442781740),(1770,117661570228375),(1771,508967235126427693),(1772,4575224926977527496773),(1773,30829748429675369062522886),(1774,563017031214809165),(1775,74357793388417197140197542),(1776,27112513580),(1777,116561924366483),(1778,139104060448961),(1779,91816603738182),(1780,887312491423629445),(1781,77380144857966263972266129),(1782,67627347927078),(1783,62129319952422),(1784,4575080794195117850668),(1785,6913015855),(1786,62129319993438),(1787,139105066926284),(1788,391835709247488007),(1789,238718270792957957),(1790,140752589668560),(1791,1139540460714180702),(1793,132506789404792),(1794,382838957232390169),(1795,292758166242902020),(1796,5192893616968946859784893688610984),(1797,33551491978487742350098473),(1800,9445818463007429484711),(1801,16980279383),(1802,1139548160853287093),(1803,9445746397715132317841),(1804,222105711288361),(1805,441403896880578610),(1806,9187487474335262343351),(1807,4575080794195117875246),(1808,405366852517634092),(1809,626473529050466816413817823404),(1810,123710024589453),(1811,68725315878991),(1812,123710025187532),(1814,1139547611097522392),(1815,1121519462786007105),(1817,247607655078599311672366743558),(1818,8389255239),(1819,103907406004260),(1820,16711360577),(1821,16710639640),(1822,307042983687456028572718080046),(1823,29139474219027),(1824,436900846203306001),(1825,16711360566),(1826,16710549528),(1827,292756517445337105),(1828,2398351478297777455108),(1829,140754468831451),(1830,240186664156255834419608363028),(1831,1013423726350483601),(1832,30527775292244086690578438),(1833,423386199231766535),(1834,8214628457660128986473914811645977),(1837,9335174032859749687509),(1838,29319661151886698537492500),(1839,16711688246),(1840,9445872508401713004748),(1841,633901773527669425848832401568),(1842,633901772974222062692798529696),(1843,16710631478),(1844,8560320698775210991749),(1845,9445872482560505020561),(1846,117112082899077),(1847,279805280065956296231785381892),(1848,72543961702884874863845396),(1849,7637744768021169315976),(1850,436900846740561952),(1851,9335083949870810767524),(1853,76473413554725100279267461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a333c2250025 0x3b426884350c3e 0x7d21afc17f000e 0xd920fac1af0a9e) (w 0x1784333435f86be 0x224c0fa88bb06ca 0x6d40bf835f1102 0x554331417f8b6a)) (q (w 0xd7e07780f5024a 0x25c37183f1197d 0x1f2c73d8cbb0322 0x3a04bc1bf1342) (w 0x2a7c0a581450766 0x6fc412809704ae 0x249c07681ab012f 0xece26881bf0a8e))) (q (q (w 0x5641af80610e2d 0x3bc07a80ed012e 0x249c1d988ad0a8e 0x224426881bf0a8e) (w 0x32142be80968767 0x137c24b83f50992 0x3b40aa81ab09b6 0x58401f84de812f)) (q (w 0x3bc07a835f0e2e 0x224404b88ad02b2 0x5fc384887f0766 0x25e7098365000e) (w 0x5fc04b86f5114d 0x268432d86e2812f 0x1a3434882890b9e 0x10d628884c88767)))) (q (q (q (w 0x134435082250766 0x14b2112c5e10ad2 0x55c26f8c9d0892 0xece2a780ef01ea) (w 0x1c24076822510fd 0x199c44042258ad2 0x1c240da85e1044a 0x5fc04b83650ad2)) (q (w 0x186c6b44097800e 0x37940eb86e119be 0xf1419e88850d8e 0x117423185cc82ff) (w 0x112c1f685a50132 0x33ac28881d719be 0x1a3435d84cd0992 0xea460886e1156e))) (q (q (w 0x5fc1b086a109a2 0x26604b800701da 0x1b1c3708d1d19a9 0x5fe1e2833d110a) (w 0x1444112c1bf1645 0x1a341cf84c90a8e 0x200466b86e11bee 0x25c04c84d10752)) (q (w 0x5fc1b0800701da 0x10d204cc0970132 0x39ba0bfc6e10d1a 0x3bc07a812502aa) (w 0x13441d4817e88bb 0x25c04c856901da 0x143c6604099800e 0x644293843b083a))))) (q (q (q (q (w 0x75c6f28afb0316 0x6a4274417f8752 0xecc22e816113f6 0x2d6c3cc44e9836a) (w 0x19d433d86ed12fa 0x17d448981e70b3e 0x32242a781b50d86 0xcf442c84e91176)) (q (w 0x264440817f116a 0x3b42da81b509a2 0x25c00380ef01ea 0x9fc73588f08133) (w 0x229a0bfc3a90322 0x13a604b80990df2 0x132424b845d09b5 0x153c07684d10a22))) (q (q (w 0x1bdc37c88ad0b6a 0x6440458bc88a4f 0xe441381a90316 0xecc28589fb02c2) (w 0xea419e885908ba 0x13a429388811176 0x3d407685b5036a 0x25c04c86f7000e)) (q (w 0x32740328798812f 0x34b204cc16109be 0x25c43543b38d2a 0xdae092836a812f) (w 0x3794370817f197d 0x5fe1d486f903ae 0x5fa274c22b073d 0x129c4ce417f81da)))) (q (q (q (w 0x276c04b450b8d76 0x1be41d48c8a8a4f 0x14b421a88b48a5b 0x125c0b089cb0352) (w 0x34c406a803d0092 0xcb40da84d1046a 0x3561e082eb024e 0x14b60f381e11925)) (q (w 0xc8c07680d506c1 0x149c2da80ef01ea 0x273204bc007012e 0x3560938c6f175a) (w 0x340404bc09710d5 0xfc400483508a4f 0x18343688d2508aa 0xb2e16582890c26))) (q (q (w 0x1bc42818c211029 0x187e6c982448b3f 0x1c076859f114d 0x140c4534663812e) (w 0x199e04b86631c5a 0x3bc07a81af0131 0x16d442b88910a9e 0x22441af88ac8133)) (q (w 0x199c29380070132 0x342c115870a8133 0x177c1ad854f0026 0x25c33380990dde) (w 0x384c04b8e5f0a4e 0x31bc66589ca8027 0x107421f854f024e 0x1a3435d84cd19d6)))))) (q (q (q (q (q (w 0x1bcc42b83a90dc2 0x198c1dd89dd1122 0x3d404b80ed0b6a 0x266009800701de) (w 0x31d45aa82230595 0x2ae431e85df0d32 0x11546fb42cb8dde 0xb3c3708b1f0ce2)) (q (w 0xb2c1ad8cd70752 0x1bbc34c8ab90c7a 0x25c07680990bbe 0x384c0098323000e) (w 0x140c716859e8027 0x4e009886a812f 0x14b204cce19079d 0x92c2e642cb85d6))) (q (q (w 0x127c26d424b8bae 0x20fa293c55306bf 0x1cdc07f452d8026 0x1c9c3e640ff8186) (w 0x198e2508d728b3f 0x136a333c1bb0d89 0x1b1607f87270942 0x2072368c10f0a59)) (q (w 0x159a385c2bb057e 0x6942eb817508c6 0x26842948979126e 0x39e350868501ce) (w 0x8bc2eb86411341 0x17cc2d2844b0dc6 0x3c3508a9700a2 0x1a3426781d102d6)))) (q (q (q (w 0x132425384a90d22 0x1cdc01489208e6f 0x248c1a1813b099e 0x229c368852d036a) (w 0x1e6604e80c68e6f 0x133c0b58029001d 0x1f3628284c90952 0x169448586f906b9)) (q (w 0x1f3403b8a970be6 0x1a4434384cf02d6 0x1b440e285050992 0xd7203bc7370a5a) (w 0x10c420e84590496 0x13742a383f50b02 0x4740e283c509b6 0x1a4424b8687099e))) (q (q (w 0x141408784c9094e 0x92e03b87370a5a 0x41608281111221 0xcb420e820b1aad) (w 0x160443e843105d6 0x13742a383f5188e 0x133c0e2811d09b6 0x129c34884970d0e)) (q (w 0x92c08285050992 0x21ac03b852d0e6e 0xdbc145878080ef 0x12840948cff0cc6) (w 0x99c17585d11a7a 0x2d02082c93912d2 0xbac08281298256 0x6d44914105877e))))) (q (q (q (q (w 0x1de03b88a68257 0x33043d484850839 0x92e37a85050b12 0x14b403b836f83a2) (w 0x1b846e18ab88da3 0x13341d9825c8e6f 0x13321d9c02f0126 0x1014346841d0872)) (q (w 0x199433085d70dc6 0x3c1178d970d0a 0x5cc0ba87370766 0x43c51981910316) (w 0x8221d9c6a10702 0x2f1c36e88cd0bea 0x19960768a5c8cc3 0x14b23d4ccb90fea))) (q (q (w 0x295418b412b8256 0x23343e6c1e70fea 0x1a344d148f190ba 0x27f40ef86e3062e) (w 0x23c430685d917be 0x4ec1a1812b0766 0x4ae29681b90a5a 0x4ac1d9c3bb1109)) (q (w 0x1b8435e807091e3 0x2f7a485c3811203 0x77c466890d8c1a 0x217448583111292) (w 0x363c44b81c306aa 0x4ac44282eb11e2 0x4ae03b86d10a5a 0x4ac438836f0a59)))) (q (q (q (w 0xfc4263412b80ee 0x1b54629868d06df 0x4440b385db0b12 0x1a6404b8e5b0de2) (w 0x225a04bc5071c5a 0x4ac04b83591c5e 0x44670980978a5a 0x745ad87271895)) (q (w 0x79c3fa867f062e 0x330420e412b9292 0x43c66f41679536 0x1b843d0839e8da3) (w 0x8ac073439f8a9e 0x167a073c4bb0276 0x8fc1778abd007a 0xaec1888317048a))) (q (q (w 0x1b561d38d3a8b3f 0xcb2393c4a7098d 0xa7a3d0c2eb042a 0x17644fe463f8c7e) (w 0x6f448048f18c1a 0x244609387a09217 0x692332c6651379 0x28c739819d12ee)) (q (w 0x24ce1d4890a924f 0x131a49bc9fb1049 0x25de36e8bfd174a 0x336c1748e370dc1) (w 0x1a9c4bb42e98666 0x112a353c6830d0e 0xa165e382850d76 0x1982125c1db0495))))))) (q (q (q (q (q (q (w 0x26f2330c7a90d1a 0x17d4266897787ba 0xe0437086e50d1a 0x32e40768661139b) (w 0x19f464d8bc48cc3 0x79c3d489490d1a 0x273665c80ed139a 0x2ad24fec68d098d)) (q (w 0x19ba52ac4cd01da 0x297623f8b2308c6 0x2a6e2d88da30999 0x97255ac1cb1201) (w 0x1af413482d718c2 0xb5e2f3860d0d16 0x107255ac3a91569 0x1dbc4064afb8c26))) (q (q (w 0xdbe5fe836e9637 0xa12112c5610449 0x28745be428585ae 0xb5e28281db0b12) (w 0x36da50ecc8110ed 0x76c6604b1f8d76 0x10142eb4b418a0a 0xb5a5aac641045a)) (q (w 0x2c7c20e42d79682 0x12543458c3496fb 0x17943068bc7127e 0x2eb6346836e892b) (w 0xea437286e10c26 0xf4e1e98588978b 0x33aa61ac6e10aea 0xdbc2638c5307a6)))) (q (q (q (w 0x2f141b7cc350d1a 0x1b845d289fc87a7 0x35844354bc58dca 0x273442b4c3590ae) (w 0x15d46298bac988f 0x312e3418e5a8aeb 0x306e2818c371835 0x1c9e35d8ab10e4d)) (q (w 0x1b9437085a513f9 0x112c3fd84c68b4b 0x1b842d28c4a8ff7 0x85449645a58a06) (w 0x2ac61df877e925b 0x743c38b5b0e2d 0xc5c33f82ed05de 0x2d6e0f389490fea))) (q (q (w 0x242a61bc92d10ad 0x226c43089490702 0x24cc42a490b85d6 0x3fc70f8abc9897) (w 0xf041b4866301ff 0x318617581290a9e 0x54c62585d11292 0x6d4361890b0a5a)) (q (w 0x233a485c2eb060e 0xc1c61b890b0222 0x30de60888909217 0x215c0f38b790bea) (w 0x224419f852c9897 0x312c18388ab10fe 0x24cc44c490b9216 0x1edc69c490b9216))))) (q (q (q (q (w 0x31d63c5867f1897 0x2db400e80ef0d89 0x36d45bc84291972 0x153c42b81e701c6) (w 0x25e42eb4b6d836a 0x1a1455c85290c7a 0x1a8409d81b91002 0x134443088530a5a)) (q (w 0xe040954529860e 0x14b409d81530e6e 0x2db429488ab10fe 0x4ae48583070776) (w 0x22a4095866110b9 0x14a6640886a8257 0x3204434412b8256 0x1d3c1868b788cc3))) (q (q (w 0x1b12186c3cf1ca2 0x1a46d64685957a 0x1cde5bb877d0d8b 0x83a485cc1110a9) (w 0xbac0948663077e 0x25e63068c36841f 0x1a2c1d383a3121d 0x2db63068bc7127e)) (q (w 0x19ba4bcc9790255 0x15e41e7846b0542 0x206c09981a4986f 0x321622d84570906) (w 0x206c41081330665 0x19bc25d829305a2 0x6a40d781b1190a 0x1bb41dd8627186e)))) (q (q (q (w 0x29541f6844b0a9e 0x1a34341860d1a86 0xe045e386bb0d5e 0x25e4640886b127e) (w 0x2152095c8a70256 0xea444c49798752 0x30de1c0820914ab 0x1e32642c21f047d)) (q (w 0x25e62fa8979186e 0x173c2e6822d0815 0xe644308c378be6 0x1344431885514d2) (w 0xe043d48a549917 0x206461b839894ab 0x189c6458a5510d2 0x1a34357854f0dda))) (q (q (w 0x25e436e86830d16 0x4ac1d786a509a2 0x295460888688733 0x203c36c868d1216) (w 0x4ac1cc83af082e 0x55400e8bbc8733 0xc5c33f82ef120a 0x83c3fa81e71292)) (q (w 0x7660ec8e6a8dbb 0x20744ea81a90da1 0x14b23fac86303b2 0x21843fa880f9902) (w 0x218c37086af14d2 0x1fd642a84d1148a 0x14b2332c6651971 0x275446b882d03b2)))))) (q (q (q (q (q (w 0x1abc2a788d914d2 0x76440f481d8dc2 0x21dc40c89d50a5a 0x1b942fa881d0cca) (w 0x1abc2a786ed0d1a 0x29a446b481d8dc2 0x1c40c86651ce2 0x133426380ed02d2)) (q (w 0x6a413a862119d6 0x17d42a786ed103a 0x1b84357868d0dca 0x4ac1cc87f51902) (w 0x1a343328660800f 0x226437286e10bea 0x4ac1cc87f5000e 0x23645ad8876800f))) (q (q (w 0x346c3e041698576 0x65e1e781970c9a 0x65c4318c8102d1 0xf3c2bc8d27199a) (w 0x1b7445441698a9e 0x5a40cbc54f10d6 0x1c640838110ae 0x11c4be42758256)) (q (w 0x37843a48c99093e 0x8ac12e825f0f62 0x189c43088531aca 0x1af43768a690776) (w 0x2adc3f2868f0d5e 0x349c4d98ccd0dc2 0xe661db85770af2 0x6a40d786d1106d)))) (q (q (q (w 0x13444318a450732 0x23643328a1c8733 0x2bfc3b986d28c43 0x136c02389631932) (w 0x29a4662849f12fa 0x1abc1dd83c70c42 0x1b9437085f50d1a 0x15dc2bc8d27199a)) (q (w 0x6d43618169077a 0x5a62a783b70732 0x5a41e48c81032d 0x4ac00382750732) (w 0x5a60768316800f 0x29a20cbc3af0f19 0x1abc56c427595c2 0x18861d488908733))) (q (q (w 0x22b2326cd091061 0x318408246d18256 0x2092082c54f041e 0x71c73541d983b2) (w 0x29a40ec880f105e 0x1b444ea86e10d5e 0x4120ecc6210a9e 0x1b4e43181b50d86)) (q (w 0x222c369834b10ed 0x20c2369c153067e 0x1b4c42581ad1cd6 0x27f437046d38352) (w 0x215c0828cce8ee7 0x2bc40a981b50d86 0x6b4735882e8f1b 0x1b843578a691092))))) (q (q (q (q (w 0x1e9c13a47b18352 0x14b43d847f595ae 0x8546f747b18a9e 0x1e3464087b0903b) (w 0x764310812b0da6 0x21f4082866083b3 0x29a412e889b09d2 0x1b8430d86af0d7a)) (q (w 0x153c0da86c30dca 0x1abc6d8410582a6 0x41464086e10a5a 0x76442a889d0a9e) (w 0x416003812b0c42 0x11f20ecc2151a7d 0x349c6f08ccd0faa 0xf3c15782b90af2))) (q (q (w 0x218c1c0847d8a9e 0x1e45e980c689d3 0x5d40c2856708ae 0x4ec54f8a33033a) (w 0x21dc051820f1116 0x20c464083b10976 0x6a40d781b11096 0x1344431854f09d2)) (q (w 0xe0408280070256 0x4141c089d2841f 0x374c32b4457841e 0x21fa274c629150a) (w 0x13a426888ab01ce 0x167c0f08781100e 0xeec1db85930d86 0x215c15d8007077a)))) (q (q (q (w 0x83c22b81a9035e 0x320443581050702 0x39c640836481cf 0x39e08283c50d4a) (w 0x22aa107c2550f45 0x18a41dd887f073e 0x39c368854f1706 0x2a12003c007020a)) (q (w 0x34ea073ca690732 0x16d454285f50be2 0x1a3456c41058d4a 0x233a104c7a90412) (w 0x8244668097020a 0xe0464083b110e2 0x23441d488970576 0x826003885d0256))) (q (q (w 0x20aa1ccc097119d 0x41415082bd1622 0x1b9430d8097119e 0x4ac00388d110ba) (w 0x18a40ec40978412 0x199404b88cc820b 0x36dc2fa88710d1a 0x217444b8c111902)) (q (w 0x2a141cc4097800e 0x234404b82bb0bea 0x4ac003830710ba 0x1c64086e510e2) (w 0x1a344df40078412 0x73c65d81910dc6 0x1e8a04bc3a9021e 0x49c13a821b09e6)))))))) (q (q (q (q (q (q (q (w 0x2a8464e83f90516 0x28ba095c6291506 0x249a0e7c11907b2 0x32445c941d991d2) (w 0xdcc3ea87170413 0x136c09083bd035e 0x1bdc4484399893e 0x2ce21cfc569000e)) (q (w 0x32ec37143d9931e 0x1a9404b870888af 0x13ce1cf8569000e 0x262a2b3c0691b9d) (w 0xfdc48b459f80d2 0x2b92330c62b0c43 0x6b45b546658232 0x1abe59c85770ae6))) (q (q (w 0x14b446f8d2f0c41 0x6a40d688310cca 0x2de2368c84b1cea 0x237c0f380e30852) (w 0x20c4332852d10ee 0x215c69381a9035a 0x19961cf84f31096 0x16ec3408e3d1361)) (q (w 0x237c0f3858d16f2 0x222c19a852d10ee 0x25f426d8291024e 0x1abc24f86b71a36) (w 0x1b0c42586d10cca 0xe7c42b84f3036a 0x73e1d481ce8ccb 0x21243148aa7171d)))) (q (q (q (w 0x1abe1d481cf0a5a 0x299c4de80f51715 0xea44d98b8f10ea 0x1eac0e781b50a5a) (w 0x1b0c59c878f0ae6 0x13cc33286af036a 0x15a40038857073e 0x1ae438a87e08da3)) (q (w 0x1bb42a182a70566 0x11b431785730cae 0x215c0da86c30da2 0x117453346d18cca) (w 0x346c29688190752 0x1adc534849f09b6 0x13cc33286af039e 0x15a40038857073e))) (q (q (w 0x11c0908dbc88bb 0x167433d897d09b6 0x193c1ec842703d2 0x103c23985f90ae6) (w 0x1994357845d0da2 0x215c27981b50d86 0x1c241cf8569000e 0xe7c2b480070d4a)) (q (w 0x2cfc10887f487b3 0x18a44888def1a36 0x73c296887311ae 0x236444c88470752) (w 0x215c1cf84f307b2 0xe7e2a78569000e 0x26c4122803d0d09 0x26d21ecc1e719fa))))) (q (q (q (q (w 0x6c45b5445d875e 0x1b0c59c85770ae6 0x13ce323839f036a 0x204c11f8775043d) (w 0x1c3431c81e31b5a 0x7a43be421f8776 0x16ec340823f01b6 0xf2436e821f0b1a)) (q (w 0x136c26c80470796 0x326210fc3bd0776 0x11f41b983c71c16 0x19962bc8577077a) (w 0x1a161d781b91369 0x87c332893b10d6 0x11c1db86b71a36 0x13cc24f84d909b6))) (q (q (w 0x191c42b839f036a 0x19d42c6870c8d5f 0x109c2ce867583c6 0x168a368c42b131e) (w 0x1094210859d0cea 0xe7c35786d10ae6 0x21aa33ac64710ae 0xeec1ec893b08ba)) (q (w 0x1f9c3f488030f0e 0x6d436185730a86 0x103c323815310ae 0x39d40d483b70826) (w 0x25f21ecc39f0cea 0xf6422084451262 0x1c35287090cea 0x153c1cf83c50ad2)))) (q (q (q (w 0x1bb41db821e87b3 0x127c2bc85730a32 0x11761ec883e8883 0x2be22a1c2b91b7d) (w 0x1cdc340858d1caa 0xedc68d83bd0cca 0x146422e81270242 0x136426d80470aee)) (q (w 0x191c2798441093e 0x346a220c857073e 0x11041db86b7043e 0x215c1cf84f3093e) (w 0x110673a821f8c8e 0x188222ec1191581 0x117429688490c66 0x87c22081a9035e))) (q (q (w 0xf641cf83c50d4a 0x109421089bc843f 0x1b4422e85731072 0x103c69381a9035e) (w 0xe7c1e286a5043e 0x153c32383d910ae 0x1a941cf83c50e12 0x87e4548569000e)) (q (w 0x11f21cfc54f1ce9 0x136c09281af0732 0x9d21ecc54f093e 0x19b213acdef0516) (w 0x23c41388dff0c4e 0x110630685d90b22 0x18e2279c32b1939 0x19dc310c6ed0522)))))) (q (q (q (q (q (w 0x14b40938b428c73 0x22b2332c8ab107e 0x15a400388910dee 0x346c65b82748ceb) (w 0x1abe314881d11ce 0x1e342b48cab000d 0x1aba33ac6750c8e 0x1abe2a78a690cee)) (q (w 0x18a43578473167d 0x125c57e46af8a9e 0x199445584db0a5a 0x14441d4854f0d5e) (w 0x1a942688857115a 0x19d42b480070dee 0xc2434046659122 0xf1c2dd85b7047e))) (q (q (w 0x21ac220847d1156 0x146468d833909b2 0xeec662887f093e 0x349c2358857073e) (w 0x6d436185770af2 0x19941e28709043e 0x153c2b480070d4a 0x15a400386a51802)) (q (w 0x2ce2184c665078a 0x349c0da86c31cea 0x2bf434686e28883 0xf6423ec86b075e) (w 0x1a942688511107e 0x110430685790ad2 0x1a9442b87090aee 0xf1410f8569000e)))) (q (q (q (w 0x1a9460086650612 0x19941e28569000e 0x28cc0ec421f8a9e 0x199c43f82d10276) (w 0x134441283bb021e 0x199410f81b10352 0x1c35287090ad2 0x4ee33283c50ad2)) (q (w 0x87c09d81af107d 0x7661aa813b8cca 0x276a10fc6291a35 0x76609d8b2d03b2) (w 0xc2607a80ef02f1 0x24ca1ecc34f1071 0x18a427944418dee 0x2124220884b1bde))) (q (q (w 0x7642a783070a5a 0x20f409d823507b2 0x2c6c10e43d983b2 0x327422485bb0c72) (w 0x12426d813b046a 0x194a10ec12709be 0x19dc10e8bed14d2 0x137c26d828b0092)) (q (w 0x49c09d823518de 0x8761dd854f07b2 0x16f21ecc1d9107d 0x26ba279c67b09a6) (w 0x5740b084a101ea 0x194e26f83f909b6 0x57424f80f5172d 0x1996693857709b6))))) (q (q (q (q (w 0x1e8c38787d30411 0x1a0417683c30f3e 0xa442db81250242 0x146468d84db09b2) (w 0x349c73a8cc5093e 0x1b0c0da85790aee 0x1e42104c21d07b2 0x9d4314879f1a36)) (q (w 0x15e4693820908da 0x22aa104c86b043a 0x82610481d90a5a 0x137c237803f0cc9) (w 0x194e2bc865302c2 0x19ec24f8b851989 0x179c306866c8ccb 0x1a04150830d1152))) (q (q (w 0xef431385b7079e 0x11ac1db8d1b0732 0x331428c84d5024a 0x15e469382350ca6) (w 0x15dc36181b507ee 0x262c0f780b28733 0xf641cc813a8167 0x14645344399915a)) (q (w 0x239c26c8399198a 0x349c0da86c30cca 0x82443585770af2 0x33144c88d1a8733) (w 0xe7c0fa8e551022 0x15dc693839910ea 0x6d436182090af2 0x153c0ec852d07b2)))) (q (q (q (w 0x7d61fa85c283b3 0xcdc104c21d10fd 0x4ea0ecc13b03b2 0xf640ec81af089a) (w 0x10c42d5413b8412 0x82624681d98866 0x1bd442b89cd1151 0xe6609d88a6843b)) (q (w 0x22421ecc6f51901 0x92e41f83990496 0x21aa226c3b71595 0x2a6a10ec399043a) (w 0x89422545b792b6 0x1a2c34686bb0b6e 0x8743068c670722 0xe6437a8c810732))) (q (q (w 0x5fe0bf8cb8843b 0xe64448886b1152 0x17d4725422590ae 0x11ac629864f083a) (w 0x76c5a085050b12 0x16de456883f0c52 0x84435c82b3041d 0x37bc53480e704ea)) (q (w 0x17d436a86e481cf 0x151c2c2846b0c9e 0x21ac48881cb01ce 0x22442db88ad0c52) (w 0x8742f882251156 0xdc442b83990d4a 0xe641b88c810732 0x346c1db8c0281cf))))))) (q (q (q (q (q (q (w 0x17ec2fc8a830b7e 0x22a42c68629171e 0x39c10e8857115a 0xf3c05a8244841f) (w 0x1f3c137826b08f6 0x10946bc87911616 0xaec68d8a8518b2 0x164c42b88ad0c52)) (q (w 0x87409d86c3041e 0xb5a05ac8ab01ce 0x52c19940e78df2 0x225c6c78932841f) (w 0x39c448421d8276 0x193a073c3990496 0x39c41f422588ee 0x363c55a821c81cf))) (q (q (w 0x35ba125c8910276 0x22b4314812b09e6 0x4ae11a82eb0b1a 0x4ac13ac33d10fd) (w 0xb5e1a4886a8257 0xb5a1b8c33510d5 0x2622095c8a90256 0xbbc38745b78dd2)) (q (w 0x1ba410d86810eda 0x4ac05a46539be6 0x39e448824b01ce 0x984542412b8776) (w 0x366415b8a848497 0x2a8468d83f91a72 0xedc3148a830cc2 0x2cb441f4661877a)))) (q (q (q (w 0x312a095c0b50256 0x245c37683f90cf2 0x19961de83b71542 0x16ec26f8c7509b1) (w 0x34e407a83268ceb 0x245c27983f90ca6 0xedc2c686eb1542 0x1edc7034653877a)) (q (w 0x1abe26d89050942 0x16845bc84290619 0xdcc40481ed02aa 0x135438b86811bc2) (w 0x17041fc86af0242 0xeec33286e70cea 0x7b61de83b70b1a 0x405980f511fd))) (q (q (w 0x16341dd865303da 0x14a20f6c6c30c8e 0xe6411a81ed0dea 0x22a405a812b01ce) (w 0x4941fc84de8257 0xc362508cf483db 0xeec11a86611159 0x2d4073812b1152)) (q (w 0x4941fc8a6481cf 0xa1614283908257 0xe46532832b0b85 0xe5641f83950169) (w 0x2cb2142c6f50509 0xe5605a83950776 0xadc3c886011509 0x86e10d8d390eda))))) (q (q (q (q (w 0x22b21cac395107d 0x13cc2db43f9850a 0x18a41c88c9d0b72 0x49c175832d07f2) (w 0x9d444843918732 0x39c1ca887b0722 0xbb47194275816a 0x1ff41e384e88723)) (q (w 0xfe61c887151a6e 0xadc1c48a3f1509 0x86c2df867d07f2 0x5ba15bc6290722) (w 0x37c189874d06da 0x37e00182ef01de 0x93c15585090fc9 0x134c06f816f856e))) (q (q (w 0x164c5328c9d07ee 0x346c09583bb046a 0xfdc0b740df8c52 0x86a0b7c6291a36) (w 0x16f46fa8555077a 0x4841c8816f0b86 0x18a40958d1b01be 0x8d436183bb115a)) (q (w 0x39c1cc82850b26 0x37e1ca8275016a 0x21aa073c9ff10d5 0xeec073416f8232) (w 0x22ac13a80b501be 0x115c3468a40816b 0x15842c240df837e 0x4ec04b884481cf)))) (q (q (q (w 0x36fa04bc0070dee 0x73c009421b857a 0x1c37b809702a6 0x1e09d8897016a) (w 0x211410e834b00ed 0x4ec44b80b50d4a 0x54c1a4801280ef 0x2d444b800700ee)) (q (w 0x44405a40078276 0x44c34240778276 0x150c415409780ee 0x11743e881bb03be) (w 0x217404b88450a5a 0xf1409d80b50d4a 0xcdc1d94097800e 0x25c003813b00ee))) (q (q (w 0x1b8c5638320800f 0x1dc1ec8006812f 0x4ee19183628223 0x37a0e7c22f041d) (w 0x44403b8007075e 0xc82003c0770232 0x4ea06fc6e30b52 0x16c2088c3c50d4a)) (q (w 0x2d543ab413b87da 0x186430d800f083a 0x1a0c35d810b0236 0xe8c54a8c130dca) (w 0x164403b88910df2 0x83e1cc80b5000e 0x1a5406fc3af01bd 0x44c48d84cf0d1a)))))) (q (q (q (q (q (w 0x80409d41138a0a 0x44608981108277 0x8fc1058be50665 0x1f4417c81df0402) (w 0xebc63388ad0576 0x215c088887f0d42 0x83c1e280770226 0xe6400380b50d4a)) (q (w 0x23f414b824c8223 0x3c508825d152e 0x44e34482fd05f6 0x44c08c80df0651) (w 0x39dc134858f1aba 0x1dc2ee859103f2 0x1e05a80070222 0x1de45783591121))) (q (q (w 0x2d637786f7113d 0x1da06fc9c9115d 0x30d44544111800e 0x1c45741139156) (w 0x4461dd8110841f 0x4460888e43041d 0x224408985f51821 0x22ba089c00701be)) (q (w 0xeec089421d9cce 0xba41058240849f 0x6bc0f38161023a 0x5140a58ba084d3) (w 0x6ec0518927018a 0x17c66e8ab905a2 0x22bc34e84d104d2 0x9a6453883f000e)))) (q (q (q (w 0x3bc07a85fb0899 0xaec72e8b791362 0x21fc1348275915a 0x215c45581e7049e) (w 0x229c088883f1152 0x1bbc13a424f8226 0x215c41f81e7049e 0x22bc45588a71152)) (q (w 0x21ac0888113000e 0x396c62385ec8223 0x22bc45486f10d4e 0x4464358111000e) (w 0x281406f41139902 0x44400388af0226 0x1a64526880e81bf 0x83c37780df0bbe))) (q (q (w 0x141c08788148223 0x444089cc810a5a 0x25a127c0df041e 0x1a3434a86e3086e) (w 0xebc3558afd099e 0x37c29680978232 0x83c088824f1c72 0x4444e4820e8223)) (q (w 0x44606f820f0226 0x32042ef8a4d0a59 0x83c08886990dde 0x18ec557411181be) (w 0x83e3808c228227 0x12f2127c1d717f5 0x8346e4426992fe 0x15846048580841b))))) (q (q (q (q (w 0x3d41068b4684eb 0x8c2142c2eb01de 0xade2e785cd00b6 0xb463418689151d) (w 0x2252174c1b51149 0x33ba194c893000e 0x142c35281bf1606 0xd2661985691246)) (q (w 0x2c7a02dc05b0665 0x17d46f2434b8df2 0x21e21b6c1e716f2 0xe464368867000e) (w 0x17c21cac6f91b6d 0xd041e8844b14ba 0xe9c36c8a9b17b2 0xcd4345833d0696))) (q (q (w 0x22ba1ccc68d0df2 0x14b400383990b4a 0xe5470986f9066a 0x22dc1b688b8872b) (w 0xe44296833d10b2 0xf141918395066a 0xe5419a852d01be 0xf4a06fc1d7067a)) (q (w 0x230a1b6c6f909ee 0xdb4437885b02fe 0x1574591417f8df2 0x64465d843b083a) (w 0x3b41d48de503ae 0x21b445b86f91972 0xcd40bf88b310b2 0x1fea0bfc34b01be)))) (q (q (q (w 0x13dc4d48a2d0aba 0x1be41a588a5094a 0xcf406f817f1146 0x3e419a886e81bf) (w 0x9e4487417f836a 0x393c20e436d8b5a 0x4741a58de50c32 0x1ac41481dd02ba)) (q (w 0x216c421817f02c6 0xd2e06f81b5067a 0x1be41a58cb91185 0x210c0bf833d10b6) (w 0x37c0da833510de 0x474035815e8697 0xea473584511052 0x5fc1a581a910b6))) (q (q (w 0x37c19e81b51086 0x157c2c240df8df2 0x37c0a7845082ff 0x37e37c83a903ae) (w 0xd2e2c888510bad 0x37a1c8ccdd10ad 0xea473240df867e 0x13fc2c185591982)) (q (w 0x161a1cac6f903b6 0x156461943998aba 0xe9e2af8c328747 0x2e021ecc68315d1) (w 0x2edc0ae81630076 0x113638486e487f3 0x7ec2d780290499 0x117622584c688a3))))))))) (q (q (q (q (q (q (q (q (w 0x1052269c38f198d 0x5c56144d58a62 0x58c26084bd0076 0xfc2e044e982ba) (w 0x13ce3c58161007a 0xaa615482ab16d5 0x3aa155c119128d 0x141e25683010292)) (q (w 0x142644181b51101 0xd22285c0051129 0x201c30543498ab6 0x11cc57345438f02) (w 0x16862ed85ae8b0f 0x16de0da80071169 0x16aa300c6fb183d 0x194e2f285af181e))) (q (q (w 0x78c5bc8265047d 0x26e2ed809a8cc3 0x351a332c48718a9 0x1fb42ab46758856) (w 0x1a9e22387488d0b 0x3cc357c49d0979 0x1b463ce83928d73 0xb0222ac4550819)) (q (w 0x2e9c2de46d396ca 0x14c45bf46d58b7e 0x1c3629b8a2a8dbb 0x26a39bc1af02c5) (w 0x61c660409b8d32 0x61c5e247578ff6 0x15d640a85750b12 0xf3a3bac4170c85)))) (q (q (q (w 0x394a3bec2bf0356 0x14f438b849f0aa6 0x1fa407a80f901de 0x1b246a58d488f1b) (w 0x1e8e01e815e8f3f 0x1b322bac4f70ae9 0x1ea62fa8c4f18f6 0x25723d5c14f153d)) (q (w 0x1c5a3d8c4ff027a 0x190a078c0f101ee 0xa6e2e985cd0536 0x1b52265c4f90995) (w 0x1fba3dbc7c50f76 0x9dc53d47cf8bee 0x1f4e28184c68fa3 0x30923eac505099d))) (q (q (w 0x14ac20e47e58ab2 0x1f9e2c884010d2e 0x2d4c2d785d918ad 0xfb4100813b066a) (w 0xdea3f6c591066e 0x24a23facc8d0952 0x38fa3fecdc50c5e 0x2052401c0ef03ce)) (q (w 0x15ea404c5031836 0x1004089480f8a72 0x33c22d80c48227 0x20562b18c629023) (w 0x132a40cc6791515 0x132e25280350062 0x1a7c2e6846309d5 0x117c23184ec903f))))) (q (q (q (q (w 0x15e02b8b88905f 0x20e61378265079d 0x832428cc790ce1 0xddc0c84853870e) (w 0x1be41e943778312 0x21562ac8c6287a7 0x218623f86fb0afd 0x1f522d0c5910b41)) (q (w 0x98418b47d5821e 0x2e42bd486384c6 0xf9c26740b98a6e 0x2d7c35b8a6890cf) (w 0x1e463dc87bb0f22 0x82c1fa89570665 0x1eda434c5bf0b7a 0x31ba3dbc753170a))) (q (q (w 0x12245cd486d842a 0x21c641a8b9490df 0xe8c54389e50839 0x1bc44d4857490e7) (w 0x13f437883a68aeb 0x21de0eb887290eb 0x21e63ad853d0d95 0x21ee351814f1405)) (q (w 0x21ca230c4611b35 0x13dc43b48e789ee 0x9845bc48778e02 0x2fca474c5fb150a) (w 0xe5c1ed48f1880e 0x23fe15e8d6291fb 0x189236ac7910da9 0xe961cb83a50c7a)))) (q (q (q (w 0x26b2312c4890839 0xc0c075479186f6 0x44e34f811281d7 0xc0e0a786a309e9) (w 0xcb2485c6a3179d 0x246e33f849d041a 0x862491c3bb1349 0x196c3704219958a)) (q (w 0x2c243db49278dc6 0x44e2ec81128f6f 0x1eaa039c0730f31 0x6cc49447ab8376) (w 0x1ac44b683690d96 0x16442ee8d4c8367 0x147406b8ca89263 0x14762038c0c81af))) (q (q (w 0x37aa0d9c1af0365 0x2482499c2e50e02 0x45c4834921821e 0x30a44c08c16920f) (w 0x255e61489069277 0x14724adc3e71661 0x99c2d1495d829a 0x6ce0d985768b47)) (q (w 0xda43a4838d0785 0x1f043d289290522 0x258e04e80ca8f4b 0xb3416c83971425) (w 0x25e61f6880a859b 0x13e45fe893b16d1 0x10e41f7493b894a 0x19e4269497f805e)))))) (q (q (q (q (q (w 0x5449c498193ae 0xb624c4c98b01ea 0x6724c5c1bb1a0a 0xbfc0b98333015e) (w 0xe461c8815e815f 0x1a541fa8de70fe5 0x26460a784ef09da 0x14fe2a284110a7d)) (q (w 0x1c6a257c4af12f5 0xc6c2ca45458662 0x1a34005859106fe 0x102a1bfc4ad0952) (w 0xccc22f84a98292 0xbe400687ff0b9e 0x1d1a2cac6a10b22 0x16542a2810b063e))) (q (q (w 0x1644350837f06f6 0x9f40838320863f 0x8ac12e81ff0b5a 0xdfe18f82f90b22) (w 0xdfc17c80e10665 0x9f419040e18d42 0x34b213ec1ff0b5a 0x38413e825d0952)) (q (w 0xdfc3ff85cf08be 0x1644350800d063e 0x12c4551400d85f2 0x184420d832104ba) (w 0x8042d6840b0e8e 0x388c49340e18012 0x10146968643075e 0x8bc3ff85cf00b2)))) (q (q (q (w 0x164465182f90d42 0x2e3218fc00d001e 0x164418f82010e8e 0x1445a431f85f2) (w 0x6bc5b7437f995a 0x227c469884d0a9e 0xce419a837f117a 0xe3405c874886ff)) (q (w 0xef4367854b0aa2 0x6bc29b8b6f076e 0x210c45988951182 0xce419a86b106fe) (w 0x2b6c05f84988173 0x232c45088d50a9e 0xcd405c831f117e 0xe7412e40b98646))) (q (q (w 0xfac13e83210c46 0x3842d785ad0e8e 0x2a04117800f0402 0x164435085cf0b9a) (w 0x9f205fc00d05f2 0xbe42c881ff0e8e 0x9f602c833281c3 0x1644350822f0ffe)) (q (w 0xdfe006800f05f2 0x1a5c20e85230afd 0xde431d865b0cba 0xc8405c850f0c46) (w 0x16b43a3833b07d6 0xdfc19c82010b5e 0xbe42c886a104ba 0x38418f80bf0c4e))))) (q (q (q (q (w 0x34b46ea87fe8173 0x164405c822b0c82 0x102a05cc0bf05f2 0x1a8417c85cb04fa) (w 0x8bc5ab40bf8c76 0xdfe47b800e863f 0x174c18fc22f063e 0x2e42c8800d017e)) (q (w 0x8041bf40bf8d42 0xc7c2e7437f801e 0x1a8405c800d0b22 0x1ffc02c8d32863f) (w 0xbe42c8837f045e 0x2fc18f80b9001a 0x341bf40b9863e 0x101c27040bf8b22))) (q (q (w 0x18ec311431f8d42 0xc842d6841d073a 0x3c019897307d6 0x2d5c2d740338b22) (w 0x38412e89f10066 0x1a842e985cd0456 0xc7c05f800d05f2 0x188a019c5910172)) (q (w 0x1a5c11582890db2 0x10744f884ab04ba 0x16b43a383eb0642 0x38400782010b5e) (w 0x2fc00682f90d42 0xcc2008591063e 0x1764456400d8172 0x12ac4dd4033801a)))) (q (q (q (w 0xbe435087f28173 0x16c205fc00d0b8e 0x16c2070c20107d6 0x269c190437f98ae) (w 0xc6c1d7837e88bf 0x342ed88ae86ff 0x12a600288a48933 0x2fe05f88a30932)) (q (w 0x804199805906e9 0xfb41bf437585f2 0x102c20b8145001e 0xbe42c8833300b2) (w 0x17642e386a1017e 0xdd45d1437f801a 0x1a8400685c705f2 0x13321bac37f017e))) (q (q (w 0x13321bfc3210b4e 0x32343f3849987ce 0x25044bc800f0292 0x2fc1ba8407094a) (w 0x126205fc2f90d42 0xcd42264375894a 0xd2c36083b10c36 0x13dc1ba841d08c6)) (q (w 0x1fd453784f50a56 0x176c2ec8149191a 0x129434b80bf001a 0x526350859105f2) (w 0xdd60a8822f18d1 0x52224cc11b12f1 0xdd424c800f0216 0xeb4190414985f2))))))) (q (q (q (q (q (q (w 0x8ec12e437583fe 0x1b0211dc2f90d42 0x1fd4295823b06ea 0x292c08582f9191a) (w 0x12660a285910d42 0x1386360841b0c85 0xbe40ff83ab0641 0x10643f68be28a47)) (q (w 0x1a5c24c823b0d82 0x176c350859105f2 0xde41bf4419801a 0xbe434b800d0832) (w 0xce429186a10b22 0x190422584cc86f3 0x1af41ba834b04ba 0x1a5c05f83790d76))) (q (q (w 0xde6350859105f2 0x133c28881951bf9 0x1c1462b8c4f0866 0xdfc73b841c86ff) (w 0x129c225831b0b62 0xc841008be28637 0x97432083390636 0x1644350834b0476)) (q (w 0x342ec85db05f2 0xde424c8149017e 0x73e35081ce8293 0x73c00782010f25) (w 0x190a18dc49905f2 0x7fc30e434b84b6 0xcd418d814886f3 0xc6e2c883e706f2)))) (q (q (q (w 0x175c1a5814b0475 0xc6c08d800f045e 0x2fc00685d90d42 0xf9c1bc84170932) (w 0x1c452431b8b22 0xdfe17c81ce8697 0xc8430d839d0291 0x80409d87ed066a)) (q (w 0xdfc007811b0672 0x176c17c85910636 0x141a08dc499001a 0x8fa09dc4ad0f22) (w 0xbe435081df1656 0xe6c1d5823a8293 0xbe40a483210637 0x1445282bb029e))) (q (q (w 0x1a8409d40338066 0xcca09dc2f90b22 0x8040a4c00f045e 0xbe4350831b0642) (w 0x142ee885b0276 0xcc42d814f001a 0x228c00685dd000a 0x4540a440338236)) (q (w 0xcc17c86a1020e 0x4ee0a788a48067 0x46c01988a3000a 0xcc19a88908067) (w 0xce00685db115e 0x3c10083af08bd 0x4ee709813a8293 0x4ea18dc2e91145))))) (q (q (q (q (w 0xde209dc0330236 0x8ec20e83ad19d6 0x144c35e857d0aba 0x12b4537869709ea) (w 0x4ec19c831b0172 0x342ed80bf0236 0x1a842c882f90066 0xbe42e283328237)) (q (w 0x36006813b0d42 0x342eb822f0291 0x164417c8033017e 0x2322006c11b0d42) (w 0x131a019c8bd036a 0x10e45f040bf8d2a 0xda407e411b8876 0x4ee0ee839881fb))) (q (q (w 0x24a20a4c6fb1841 0x17742c7423b8522 0xdfe2af887a86f3 0x393a1ccc1cd1479) (w 0x1bc460d439b8392 0x106637885a4875b 0x202221cc4ab0fc9 0x1414490443b8de2)) (q (w 0x1266200881e88bf 0x2db2283c1bb153d 0x164404d45238dee 0xb360e982cc8137) (w 0xe42295c0ef1c7d 0x116c50b439182a6 0xaa615482b48a8b 0x64215ac6a310d1)))) (q (q (q (w 0x9de636837704ee 0x9fe627827f06ed 0x19b42e78293056d 0x15f62ad8dfc856f) (w 0x2ed22c7c38112e1 0x1d143404595871a 0x169e006886a8b4b 0x204c20a85530c41)) (q (w 0x9ac4cb45b1990e 0x21e22e2c38f12de 0x172e3c787e10d62 0x29a230ec5370d9d) (w 0xebc0c8465d8a9e 0x142e28588928cdb 0x50400746d9913e 0x1d160f389968e37))) (q (q (w 0xada3c9c6f50dc9 0x1a7c10081f913da 0x17642118bdf0b22 0x108e2f28c2e856f) (w 0x57a3f0c34d1121 0x35d23f2c06901ee 0x22bc44888571b52 0x157c2c147e7800a)) (q (w 0x1fce2458b448fdb 0x1fd60da80071171 0x1a123ffc5430c9d 0x110c49448098332) (w 0x5446344445888a 0x216e4d086e2903f 0x170a3cec79d0829 0x160a434c28b0522)))))) (q (q (q (q (q (w 0x102c14d48798ab6 0x22f62dd8c9c90f7 0x21b6093854f10d9 0xdda490c1e502f1) (w 0x2f842d6897f03ee 0xa7a493c59104fe 0x1764116849300aa 0x250624d8c7c845b)) (q (w 0x159e0ae856702c5 0x203a4b8c2af170d 0x15342a4841515ae 0x35f44b7480f9b9a) (w 0x153c11d497b8c0a 0x1e3e3c78aba934b 0x16224d6c3e9099d 0x1d1c49349b3837e))) (q (q (w 0x1b0c0df887103f6 0x1d1e2c884fd0bd2 0x3632493c7071841 0x201e40384150c0e) (w 0x1b3a4dac83912dd 0x3f635889b701fa 0x3a4ddc08d138d 0x109436549bf839e)) (q (w 0x1c2212c5390ae6 0x85433040718dee 0x1b4a4e3cc7d1306 0x1b4e327865704ca) (w 0x36da4e4c6eb1a0d 0x109c50449cd997e 0x27b600388b093a7 0x2c024fec9c91a7d)))) (q (q (q (w 0x743c749ff8e72 0x16442ec8bda9407 0x68c0c28b9a940b 0x22da504c0a30376) (w 0x284e0038a11800a 0x18222bfc6f50afd 0xf3a304c397059a 0x2f441cb4a17835e)) (q (w 0x32a50ec1bb030a 0x184c21e4a2d9882 0x147400746138912 0x28ce0a0851c945f) (w 0x272a51ec3a110d5 0x1ac5b34a3f8b76 0x293629b84bc948b 0x291252ac0f919a5))) (q (q (w 0x90413283c106d2 0x79c6b08d830e8a 0x153c6834745842a 0x228c07c8ca0948b) (w 0x209452288a51386 0x21fc42b86fd1632 0x229252ec5e50682 0x295445189c3148a)) (q (w 0xe0452e4a65842a 0x1d1445485e514ca 0x1bf41e288ab042a 0x35d4456834110fe) (w 0xe5c52e4a6590ae 0x228a52ecbeb0c7a 0x29144528d8b1386 0xf441d24a458dfa))))) (q (q (q (q (w 0x297452288a8874b 0x380c1a0887f10ae 0xb9449b4a458d4a 0x164c1d2832b07b6) (w 0x1a9470186c30dfa 0x197e32f827094bb 0x164431e839707b6 0x291452e88a917d6)) (q (w 0xc1c3528a651c06 0x22b41a0887f0dfa 0x29161ab88571aea 0x228c08885e50a45) (w 0x33a2291c8571b52 0x64c4544a5d8752 0x228c07c8a5d14cb 0x215c17586fd1386))) (q (q (w 0x22c41ab8523114a 0x22b41a0887f148a 0x1d1445445239aea 0x29162ef85e51156) (w 0x21fc1ab88570a46 0x22b46ba83c50682 0x1f9a291c359107e 0x13f445188a506ae)) (q (w 0x117252ec3c50a06 0x22a41278cc10ab6 0x180434388ab0e8a 0x1bf43f388a318fe) (w 0x29741ab8857148a 0xd64291883f114e 0x1f9e1e28d75115a 0x29743f388731149)))) (q (q (q (w 0xd64456883f0dfa 0x6f472f8523114e 0x24e40ab82408a47 0xefc08f81231a7a) (w 0x26723f3c2150f42 0x109463e48738ab6 0x2b324cec6b10b8a 0x6d445d4a459312)) (q (w 0xe1c5904a5d800e 0xda41458c9e94cf 0x10a45d54a6f865a 0x1b244bb84ce94f7) (w 0x7c2cd8baa92ef 0x2a0649c8a2b0982 0x2eaa545ca5d11c9 0x13040c981e513a6))) (q (q (w 0x19dc64a86cb13d2 0x27a652685370cfe 0x11960d084650339 0x3432547c2ef1ad5) (w 0xb440574a9583ae 0xf6c14f83969537 0x1a4c2eb82db00aa 0x52c0e7822f015e)) (q (w 0x2be35089ab001e 0x1c0458c858f1265 0x19bc30785ee9267 0xf4454d45ef8ce2) (w 0x3c0a585ef05b6 0x189c49980af1356 0x72c2c285471252 0x37c4588701067a)))))))) (q (q (q (q (q (q (w 0x10f2057c485082e 0x45c04a818f0b1e 0x22c4380858507d2 0x22b4057848501be) (w 0x622057c1cb0a46 0x3c07684cd005e 0x68408e814b0722 0x161424589ab02ea)) (q (w 0x20fc380833d0ab6 0x11fc07343d1894e 0x75c38083d1083a 0x2be19f88ad015e) (w 0x229423f855d0b09 0x1c0405788a3000a 0x293c27a40e7915a 0x83c2458391023a))) (q (q (w 0x1c04686841d0956 0x39c2af81d7107e 0xcf419a886b01f2 0x229435188ad03ae) (w 0x2bc451883f000a 0xea458c40af867e 0x8a4050863e81cf 0x8a404f829e841f)) (q (w 0x181c1768742813f 0xc6219ac96f0626 0xcd41c383198eee 0x154431b8928866b) (w 0x1e9404e8a9887a3 0x215a21ec82503a6 0x10f4650847f867a 0x5441e8871d0d9a)))) (q (q (q (w 0xf1419a89a5114a 0x1ac429885390646 0x229c45684411162 0x164c19f883f015e) (w 0x25bc1358316887b 0xf443e2458f871e 0xbbc0f787f713ce 0x11fa2f7c313062e)) (q (w 0x22a42f786c90fde 0x14c429c8039087a 0x110445888a70b1e 0x215a21ec8ad015e) (w 0xb9417088251942 0x35fc4d5800e8bdf 0xcf442b8ca1104a 0x10f429b88a30702))) (q (q (w 0x20fc22088b1037a 0x22b405788a7067e 0xcd41e8871c887b 0x79c23f43358b1e) (w 0x10f44b78317066a 0x14c429c8323078a 0x229c45684411162 0x24244544335815e)) (q (w 0x1144d5800f12f2 0x1941b58161114a 0x128c20a81790072 0x104312404590ae) (w 0x22c1cb8b9b15da 0x63a020c2e51afe 0x6941cb8173159e 0x52c04e809f033a))))) (q (q (q (q (w 0xb943138041001e 0x15b441289291356 0xcf40de8045035a 0xcd407680f501de) (w 0x14dc29888a30d62 0x22b422088b10a72 0xcfc41f80af114e 0x2c3404689368083)) (q (w 0x1dfc14189a504ba 0x1ac43678387071e 0x6f40c8818b02e6 0x215c1918b0f0e2e) (w 0xe5c54840458072 0x27e0de82cf05b6 0x1594056814f0349 0x974267841d0a22))) (q (q (w 0x24c017809502e6 0x24e0c8818b130e 0x26ac022800f161e 0x20fc07c80ef1146) (w 0x6f422088b1114e 0x974107841c808b 0x2094007808d011e 0x27a44518ca10126)) (q (w 0x62c0b9817502e2 0x27c0228b0f0322 0x22b422088b1037a 0x20fc05788a70a46) (w 0x11642b8041067e 0x23c2838b710a21 0xf7441284cf011a 0x27a401088a31942)))) (q (q (q (w 0x5d40b8800f0296 0x2c3c0c8818b010e 0x3d403481e5037a 0x110445880450022) (w 0x2bc4538523115a 0x215c020833f107e 0x6042a38a2c8023 0x2740a5819d034a)) (q (w 0x26ac08b8825001e 0x27a445185ef1942 0x110445880ed037a 0x20fc05788a7115a) (w 0x4442b8041067e 0x26da008c371067a 0x349c59c40218bea 0x1163fa88c48083))) (q (q (w 0x230a043c5b71181 0x14e46ca40939426 0x2b637e8642812b 0x16842d683e70c45) (w 0x63e10185db0b22 0x15e20380570a39 0x9da107c03512b1 0x19cc32142778376)) (q (w 0xfbc20b8431015a 0x9c4487803504ae 0xe0c47940ad8b56 0xef41b98098859f) (w 0x130c4f78a4a8133 0x5141f7841d098a 0x19cc01a89730862 0x197c31d86990b5a)))))) (q (q (q (q (q (w 0x16445ee800d068a 0x12bc20e42e58bb6 0x10744f8850c866b 0x97419a800f07da) (w 0x1a6417286110c1e 0x2f7431d88ef0ad2 0xb960a985db0b22 0xb94117827d17d1)) (q (w 0x2ee213ec6ab0d32 0x2f842fa82e58d62 0x9f6006886b04fa 0x123c54b80551475) (w 0x19cc1b689730862 0x29ac30885ab0b5a 0xc0417f832f04ba 0x15a434c86ab04fa))) (q (q (w 0xd1432f863b11de 0x342ed859117ba 0xcd66568d2a84fb 0x176c5ee86271959) (w 0x9f441f433d8b22 0x1a9419e89551162 0x5a4264427d9162 0x13ba19ec4a702d3)) (q (w 0xc042568bf70a4a 0x229418f8a7112e6 0x243c01a8259195a 0x308432d85ab0b5a) (w 0x1a64458827d068a 0x16445ee8627001a 0x1644734427d8bb6 0x3bc69b436d8bb6)))) (q (q (q (w 0xdb400743738626 0xdb62c886991496 0x9f41e28569124d 0x189c259833487a3) (w 0xf442ed859117ba 0x22c41e885691c3a 0x1a642708a4a866b 0x63c12c82570b22)) (q (w 0x36240074431801a 0x14340c782570862 0x341a2833502a6 0x176c2c88bdd0ad2) (w 0x243a19ac3d104fa 0x1dd43ed44318c46 0x29c400783011a5a 0x2f7419a84f9063e))) (q (q (w 0xf4413e85db0b22 0x23946c388ba866b 0x22c40d789c4887b 0x32441f843d0e16) (w 0x13e43218c73053a 0x46c1e88bdd0a02 0x176c2b484170412 0x7ec013827d0b22)) (q (w 0x21ac19a83eb0b42 0x1a6420b887b001a 0x2413e85db0b22 0x329c5ee411b866a) (w 0x123214ec5db0b22 0xa7406443d188b2 0x176c2c88bdd07a2 0x14dc11b429d8ad2))))) (q (q (q (q (w 0x16b42fa88b11146 0x46c4c6899512e6 0x176c2c8800d10d6 0xcd4004800b04fa) (w 0x1c2c51b86548237 0x9c5548237853a 0x2f842d085f518da 0x1cc41e28bdd0c4e)) (q (w 0x176c08d8345001a 0xb9c11b427d8b22 0xbc2d68a430bea 0x12b413e89730052) (w 0x105c23184f50e62 0x174c14d822b0662 0xf145ee86270d32 0xc7c00683450236))) (q (q (w 0x2cca014c5db0b22 0x29e412b890f0c32 0x16445ee80290802 0x341a2811b0bb6) (w 0x3408d852d114a 0x8de198882e8053 0xd1c43f80291159 0x39a4007402990fe)) (q (w 0x95c48786d71496 0xc7c25284990c86 0x341a284f91386 0x9f634c85910bb6) (w 0x46c14ec52d1149 0xa41a3827d001a 0x46c2ed859117ba 0xd1424a402990fe)))) (q (w 0x21fc08d80290dde 0xc042568bf68053 0x176c2c8831f12e6 0xd0401488908237) (w 0x2443d402990fe 0x263413d8203082e 0x164434c8be10b42 0x27d8bb6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,139102516093015),(6,127008962437301),(8,106115153993840),(9,9335092931777203462169),(16,15905824860),(17,7969840204543671058565),(20,1121523316176986166),(21,103364831690885),(25,1139547059529613432),(27,8412530502476195242009),(32,307038449662306733038871625760),(34,1139537163924217958),(43,40878466961410820707946165641032302727),(45,9076694401208206672007),(48,144128933447737351),(56,9335137974922719477920),(57,7674566194725924208775),(59,10268639296),(60,936832844864536709),(65,92369178460297),(66,131956429430928),(67,1139533865389334624),(72,1121523314164293729),(73,1139536064412590180),(74,37783027504065619404734508),(75,77682819084269485421142197),(76,1819489987142688800),(77,9187559539626887987366),(79,132504104607892),(85,125358352932996),(86,338960952926851923830588802865144435900581),(87,1013416031312355440),(89,3726683684792017559557),(90,1157564208629350464),(92,9335160511064878801074),(93,4501496501875354517541),(95,118761551593651),(97,213856219611140),(105,68727060865116),(106,30831076779902308186267652),(107,28715161434176124608938005),(111,139103321989303),(112,8707894651364148945029),(113,463926291520200745),(115,1153060609002578065),(117,7748474768760792842387),(120,1824004580007124998),(126,563000535251583022),(127,168794012184966480344120688314136335106054),(128,6715299436706505596949),(130,508963386433019926),(136,1139536064345866327),(137,1085494519158989007),(141,619045283798388352694890193061),(148,391843407506776071),(149,495452589698260999),(150,495452588557656105),(151,3172948079714691497988),(153,10268893316),(154,100615582834820),(156,972861642084778119),(157,77379554463065167384551569),(159,68726725247036),(164,9187564043226515775704),(172,1819516376227160096),(179,77380587521267341637157024),(180,7969952822015904096292),(183,14295408692),(188,224851335888900),(189,1126021967331868859),(191,1153045214095081632),(199,41875732781497202035038913498015137924),(201,454892702778335252),(202,122605681148044),(203,139100905013300),(204,52232909922324),(217,4612122919274463789081),(218,16979255381),(231,127005875388551),(236,1044961022799651021),(246,463922444504342535),(250,109408789782566),(258,1153060605781205159),(260,72544109497576526230200526),(262,17531453724441157293981700),(263,8892344070006422151333),(267,722987208043732522256977526788),(268,463924641380319239),(269,508929300297359377),(270,8053588022),(271,62129319927895),(274,508967238280781841),(278,72846562322417913339175047),(283,8818516562964070719655),(285,8389378095),(291,382835108740366361),(293,508966138433347621),(295,1121520017173315777),(298,220455974060076),(308,414377898989232148),(310,16643711061),(312,71335183677961894102442152),(313,247720521641435143),(314,1013428677307007126),(315,76169410996186245451907217),(318,5111783786803857670293386949984424),(319,76171182140335695475245204),(322,982941922646356913473246666773),(324,74357830281905344559308966),(333,74357793388417197140459718),(334,1139537713680515224),(338,3624304664),(340,277325772619590373231521382449),(341,123709488275637),(344,68723436593188),(346,65289927183382873105031266),(347,4888650045273899197649841059971253),(354,563009333827764284),(357,1764713253186938012756388855562244),(358,106114751537292),(359,382841706414252057),(360,16577429691),(361,106115355779241),(363,12953395252),(364,106115355779217),(365,132504104681649),(370,68726725025845),(372,16980295765),(376,67623992074276),(378,1139543211977072800),(379,9445800442560935207072),(385,999917328870719671),(386,23112737947774411899109361344386833404154432815272),(388,1842001386330562566),(390,51682885181459),(396,288262265613172780),(397,16980295892),(399,8560329705974398378119),(403,454899300049461268),(404,9335016377178527531072),(414,8080646798906310959140),(420,9445872500154771120212),(421,139102583955577),(423,99510097608728),(424,633900564823228747904940826758),(425,16711360564),(431,51683154124822),(437,391835709717291015),(438,619045283798388353245719748742),(439,633901773527669425848832401601),(440,12953509940),(441,247606143699950350403966803974),(442,9335083925129450070164),(443,76169410996188444139618444),(444,1040457422299537541),(445,1108009767241474203),(446,563017031214342189),(447,123709488275639),(456,756683903913345044),(458,1139534415212847257),(459,12953559214),(460,103364361855109),(461,123708950888593),(463,53332153065504),(465,1153045214363582679),(466,633901471333126028036807336125),(467,140752589619415),(470,9335174023513430990996),(473,123157516910657),(489,9335079445721628975297),(492,1130522268155822230),(505,8707709976289488437393),(508,30528771529027800646492180),(513,74357129229057803783684231),(522,224306412503116),(524,9335174023513430991036),(529,1121528813736173783),(530,563017030140936269),(534,3320765255824458498092),(536,5111761501465225093726588064071848),(538,74961665921339463050657940),(540,9076811514592278274183),(541,9335174029560744943764),(544,16980517057),(546,8389271631),(549,1031444175731146949),(550,76473708756679523212722364),(552,70126147164344535259332741),(554,126457864577158),(555,76473782543651417588236436),(558,8449590689239293116622),(559,1013427024415604872),(560,15436669071),(562,113810192154774),(574,1139540462594072628),(575,12953509928),(585,1071984270166769830),(586,9445872513350387933352),(593,67076719501344),(596,14362288213),(605,140754468774062),(613,1121514519010779269),(617,562979093835259945),(618,15053106167432971141196),(624,9298289548613519884462),(625,13826097307),(628,27808430148951556166459412),(630,999917878962077846),(632,9076770979996205965462),(633,3800484196624749502471),(643,122057334636689),(644,1139528367697477686),(645,963886881375723584),(650,563000534983155748),(653,563012082607071317),(654,8523368657784918950023),(655,56631627382820),(657,16711688304),(658,138555311251642),(659,6107619350),(660,140754468642868),(661,29139474259987),(662,1139537711398584407),(671,1567320846489067604),(673,37480722248663321169739820),(674,7711671364702025597088),(691,15089828488004130512916),(698,76473745650163272652611797),(702,140752589643984),(703,9335137992517187469520),(707,508967237811183693),(711,68723033874452),(714,562985690569318417),(719,238713322386694149),(720,1121523316177797284),(721,486444289657118765),(722,302088200883787143912926838834),(723,127008962437172),(728,15053047623386191741004),(738,68723168157741),(740,594278926303732231058777817224),(741,2535581003922877761965156278419502),(744,454893802491289620),(746,1837521980522930254),(768,1121528813870391512),(772,7121294480752122101896),(777,9335137981520325779596),(779,53332488675360),(782,563017030140862524),(783,19647000139804861551255560),(784,13503566162689428013134),(790,508963388110798895),(796,13503521121195059208270),(806,1080943082923106385),(809,616566985794377865346520776836),(814,549501283859177559),(816,463926289976598566),(817,51682885427219),(818,1013431976446238865),(819,139099899068561),(822,1139510222265680012),(826,4021822604766240997454),(834,3542202753600629358668),(851,28715308972093318854197292),(855,50583239294995),(857,3154452488),(860,50583239565331),(866,3726535061606871801861),(867,1139514621787897910),(872,15089995133836673368108),(873,279807697290302658488111005712),(874,279807698139006029709242384460),(876,1117010369560707136),(878,68726725288027),(879,9445872508951535780027),(902,563009333559468052),(903,216055242866692),(904,136903762026582),(905,136903760986196),(906,213858904293420),(907,222652312633348),(908,3318039),(909,968358042658816132),(913,3252489),(914,3318025),(915,77380587557302186171629781),(916,418881500093194260),(917,79169199546393),(918,423386199433338905),(919,3318029),(921,15089684372816524361732),(922,3318031),(923,436884899660726280),(924,22542538678277),(925,7584186415),(926,414377896640176147),(927,9445872504003733766317),(928,122056529330323),(930,277329702366310821784260517913),(931,2776769486675410289274924821656924296226087037),(932,3320765255823988736044),(933,3350807),(934,722987208486467894123423760388),(935,37480832969660160073408558),(936,999917325514842247),(937,508960089911697440),(938,3318043),(939,5192923325414011220623765154537621),(941,37783101318059662709833774),(942,3318049),(943,3350817),(945,3219749),(946,3252517),(947,1842018978516606982),(948,3350821),(949,5132024103121443089840328007811207),(951,3252519),(952,563017030409134125),(953,9445872495206566756540),(955,216057927548972),(956,14646976032994075500562),(957,30240126844950),(958,508942496047505425),(959,222105241501740),(960,224854020571180),(963,1819489987478298665),(964,302086689357514680561196957728),(965,56631627014151),(966,1002760449472315026431040233493),(967,3320792278522472734724),(968,9298267022916855414939),(969,1139543212715417788),(971,1139533863711408192),(972,7674566190327542120583),(974,174278633439308),(975,309521886228226357071651987509),(976,463901001746030614),(977,175654130839355399),(978,37782400256209871622873142),(979,3350847),(980,76171182140318101141430394),(981,999917327058567313),(982,3219781),(983,3252549),(984,123709488152729),(985,3318085),(987,279807698139006029709242441760),(989,3252551),(990,3318087),(992,222657145061452),(993,14942268070955837972498),(994,217709342736460),(995,14647120165776485146642),(996,14757823148216879308818),(997,1139506374780387476),(998,7969952762092520382505),(999,4612194980714175078420),(1000,95118830076052),(1001,1121520016569286852),(1002,123709353918617),(1004,224307217989731),(1005,623994323909329235074583462020),(1006,222108194734179),(1007,117110606135443),(1008,16711589952),(1009,3726683693039764267029),(1010,382828509992763397),(1011,463901001746030617),(1012,3318109),(1014,1153045214162247840),(1015,486444288650321940),(1017,72846082454832482526281868),(1019,18135842856281024290144260),(1020,18135842856281025699545094),(1021,77380587539281740146843854),(1022,68727060684848),(1023,2515298598550835377058386100469804),(1024,9445872508951669956775),(1025,454892702174224403),(1027,1010196855121254340687550840876),(1028,29017724939481407440912404),(1029,118211795779732),(1031,15053106176229332672544),(1032,7637744768020833730696),(1034,1108005919353659542),(1035,250093509938992619872183500836),(1036,563012082606768179),(1038,508963389050380329),(1039,968374537145335943),(1047,1076479072627450006),(1050,14429642884),(1052,59927746158624),(1064,5192893617573409778599405383106694),(1065,2535452245765937192140834678652932),(1066,9076811514592278274198),(1069,139105000063150),(1071,1026920227554115624),(1072,9187564039927511056591),(1073,29140346839060),(1074,70126220356796744439488534),(1075,1031443076219510932),(1076,6912786479),(1078,3800466176180469702681),(1079,8892253977669620867212),(1080,1040453574210543748),(1081,137454054760658),(1082,139104932864215),(1083,1085491219684565185),(1084,1153045214363582624),(1118,3800452665382661316630),(1139,9445818456958974992544),(1140,62129320009773),(1141,382835107532316694),(1142,51682885672982),(1143,8892375605650314944687),(1144,8523368657785120546951),(1145,382838957635182617),(1146,382838957366747161),(1147,8560320698775009263749),(1148,3136216737647807332357),(1149,37782363340203724858834988),(1150,1153027619291512992),(1151,508929300431577105),(1152,9445872508949119860896),(1153,15101321420),(1154,51682885394454),(1155,14295408774),(1157,8191327264458147291289),(1158,1139543212379906212),(1159,71335183677961894102401192),(1160,3800421122591875735577),(1161,8744711522236567945300),(1162,140754468921580),(1163,60480052568134),(1164,119305065365528),(1165,210474894029341685010047090692),(1166,1116981226327769152),(1167,67077793366063),(1168,15089675365617135403014),(1169,33538796060716),(1170,119307280056406),(1172,8389509214),(1173,68725785616399),(1174,463926290647785513),(1175,1121520016703504534),(1176,1040457422433755271),(1178,47834460618772),(1180,30240126828564),(1181,136904097587413),(1182,9150274193224595308596),(1183,1153060609002873020),(1184,3136320334185749733420),(1185,3726688205987186515988),(1186,1153060609606557877),(1187,123709488275604),(1188,454896551270432809),(1189,140754468946101),(1190,1153060605445677230),(1191,508960090381033489),(1192,15089679859869974413318),(1193,1153060609002676412),(1195,1121518367436087445),(1197,1031446924644491461),(1198,1040450275608510599),(1199,10268876934),(1200,46733808001044),(1201,7674638256168252833927),(1202,4169419059958408093734),(1203,454896551270359060),(1204,32989040254996),(1205,117108257235078),(1206,8389361724),(1207,8389492796),(1208,562985690569449504),(1210,9187302776163004817432),(1211,4381527881580363850244113905917993),(1212,1031442526463230085),(1213,68726255534125),(1214,53332153090118),(1215,14228693133),(1216,4612194960922965811241),(1217,33854018585810625662386222),(1218,32989308690452),(1219,120409141018772),(1220,247727118711201797),(1221,869292044929081486),(1222,76171182117838041390874820),(1223,55531578957860),(1224,74357129233564150579183719),(1225,945856537129287827),(1227,32989040255012),(1228,3689754181594427990020),(1229,454889953395154949),(1230,37782510954695309593600053),(1231,122056059568270),(1232,16980091054),(1233,118761551708181),(1234,68725987008559),(1235,12147925126),(1236,123709488275589),(1237,14295687315),(1238,972894631258914949),(1239,1475820599486753849348),(1240,454892702644117542),(1241,140752589619408),(1242,562985691576115232),(1243,8389492828),(1244,54431530385428),(1245,8892267487368991350926),(1246,486444289657053225),(1247,1040432131183100036),(1248,33854018585804027250196524),(1249,1153058409375523029),(1251,2271904728826406152428330198351913),(1252,499947391085232153),(1253,436896997308817433),(1254,9445872493556158439572),(1255,1491009),(1256,1573046),(1257,68727664648261),(1258,508960090515308561),(1259,563017031214440493),(1260,7674638263316085088398),(1261,1572919),(1262,16711491639),(1263,16711598249),(1264,563000534983155732),(1265,217707194990636),(1266,9445818456959042035872),(1267,218254266122244),(1269,9445602263833211363488),(1270,117106310848599),(1272,9076816018191838306482),(1273,138555311210669),(1274,999894786331902102),(1275,74357276803008194235818162),(1276,131956697178221),(1277,436871705521209361),(1278,3800421122590868971542),(1279,25389360857959355314749446),(1280,12685058222),(1281,3320792278522472734741),(1282,1085494519158710445),(1283,16711491636),(1284,8892330557007174426769),(1285,127005875298344),(1286,127004800630824),(1287,81919790981188),(1288,1026937271394009175),(1290,382836208453320729),(1291,436884902009765913),(1292,141303956250688),(1293,563017031214735452),(1294,869298641998848141),(1295,16711606336),(1296,846767450393575557),(1297,125908578640005),(1298,414377898519330841),(1299,553978491851513876),(1300,4612100396326712680473),(1301,563009333223923732),(1303,69823436044574056038678660),(1304,9445872479811256221844),(1305,8523368657784918974599),(1306,63475173264295088192798852),(1307,79172421296209),(1308,382843355278901268),(1310,12953559092),(1311,33551491960482140067782681),(1312,8412674679793524318368),(1313,9335097462319832473764),(1314,14646962521644095184919),(1315,68725651284021),(1316,117660629778487),(1318,563003285440184340),(1320,67625669918740),(1321,8560320698774472663204),(1322,4612122914324513988633),(1323,8302007728900203405472),(1324,130299712094256),(1325,972895731307806868),(1326,1139542655241158743),(1327,4612194980714644938793),(1328,69823731201487537983512728),(1329,60480052420678),(1330,1026849855454388244),(1331,68725651234869),(1332,67077793439838),(1333,1121523316177813670),(1334,9076811514592278274246),(1335,37479061866044756433608726),(1336,118209782145156),(1337,563009333827960868),(1338,79167588868105),(1339,1819522976518250549),(1340,131957435981998),(1341,4132561619850535206916),(1342,4095641104608263618604),(1343,83568588398613),(1344,2535578526833688868107797263646740),(1345,62129320009798),(1346,62129655570480),(1347,77380144799408473029337248),(1348,9445746396066469306528),(1349,1080932088410931287),(1350,1071953480082833553),(1351,549493036447866899),(1353,1080990368634101844),(1354,9445818456959444689089),(1358,8892371100950437871782),(1360,60480052568102),(1362,56631627399206),(1364,8855301943827497287845),(1365,118209782366374),(1366,131951059410985),(1368,222105040175148),(1369,37783101318059662709923844),(1372,140754468872366),(1374,26391030702085),(1375,508942496047636512),(1377,3136320334185749331972),(1378,56631425687559),(1380,382843355748802580),(1381,31131979875570177766735876),(1382,1787959290313760772),(1384,508963389520142377),(1385,292763115857379348),(1386,118211795779765),(1387,1837530776884428881),(1390,7382769755),(1391,15053052131384536842321),(1393,139104060145843),(1397,119860458823823),(1398,120407261872268),(1399,68727060865084),(1400,12953264180),(1401,30830818381368988665061396),(1402,972895723387936791),(1403,405366852517601329),(1405,1139543212782469326),(1406,118761551708341),(1407,4575067281746565644332),(1408,3099287203109908037636),(1409,16980336855),(1410,14429888659),(1411,4501460462632102674469),(1412,53332421550112),(1413,37480722248671019093557292),(1414,3173083187703512612868),(1417,490942942623146004),(1418,382828510462550021),(1419,9298185950420471021628),(1420,1153054008711544977),(1422,15053052124237241425952),(1423,140754468692161),(1425,9335137992517187395744),(1426,53332421550148),(1427,31133160660864922755940356),(1428,37936372719621),(1431,61029405655120),(1432,14967038156),(1434,2361457992901419450412),(1435,7305658333200229924999),(1437,4169419068205819101221),(1438,722987208006830026910370938884),(1444,508967237542346769),(1445,62129655570512),(1446,16711589942),(1447,3542180230654153293840),(1448,4612194980717128228900),(1449,614076294861681134167680811156),(1450,9076838540037728886919),(1452,222657614962764),(1454,1819489987142688788),(1455,217709812637772),(1456,9076820523440733208726),(1457,88255274414892394825711620),(1459,33852284393686771224117264),(1460,136903627808916),(1461,4132476041012858945552),(1463,563003286044188704),(1465,563003284902903825),(1466,1427703210793713745),(1467,1992482575181888716818),(1469,68726255427661),(1470,1153060606653857985),(1472,30528771529027799841030148),(1474,463924644199129120),(1476,609136625549358428175966994566),(1480,59380540940356),(1482,8523395679932774531204),(1483,2515249074903823188992562502352900),(1484,923341288442593425),(1485,8892267488468502978700),(1486,6493974569610130817159),(1487,131957436063918),(1490,130307430326404),(1492,1643868844672458756),(1494,1130528865292820684),(1495,2089231806845254059076751080964100),(1496,92918531629193),(1497,119860794867909),(1498,292766964148019217),(1500,563017030878896181),(1501,33853944789819433645621292),(1503,1013430323420283030),(1504,68727060881502),(1505,563012083211083824),(1507,1153060609606951141),(1508,10402971780),(1509,8892375604549394137252),(1510,9335178527112588542140),(1514,508966138030718993),(1515,609136020532996765652402487430),(1518,9187550532977523703905),(1520,1121526065091354820),(1521,100615448576132),(1522,12282159236),(1523,9076770979996407218326),(1524,9187519006128649724039),(1525,1121527164602982497),(1526,62128715882575),(1527,4058707082415199346758),(1528,118761685950660),(1529,7969961830873688367239),(1530,391858252256043033),(1531,9224493560170953719986),(1532,4612194980714980483113),(1534,118761551708293),(1535,436884899660742676),(1538,1013423727357198486),(1539,30225285519868054475153412),(1541,30829748465705265861550086),(1544,140754468831425),(1546,14647165178680061501444),(1547,1121518367436087446),(1548,1153058409375654104),(1550,549493036112338997),(1551,1153058409979633880),(1552,1153058409308528856),(1553,1153045214564843713),(1554,9076798002144061571207),(1555,8302007728900203028615),(1556,1121518367436087431),(1557,75264192600716641195188359),(1558,9076838537839242788999),(1559,1121528813937500375),(1560,9335137996365948010660),(1564,1139543212782297220),(1565,508960090515251217),(1566,14430150809),(1567,140754468626620),(1569,999912927468372103),(1570,1130525566757953671),(1572,1013416031178408084),(1574,14497259667),(1576,62128782966832),(1580,508967236401635369),(1581,136903627808921),(1582,8892253978219376681096),(1583,1139543212245655733),(1586,382836208453361669),(1588,968374537145335958),(1589,1139548160047636654),(1590,98967322140813),(1591,423386197419933718),(1592,1013422626436186257),(1593,131957436039345),(1595,148439304364038),(1598,405366852517552172),(1599,9445854497302006997205),(1601,88859848212345678522023942),(1602,727939572700668332718904606729),(1604,139104396083393),(1610,563000534513369133),(1611,72846340961463739788607638),(1614,60479448473622),(1615,4575080794195117850661),(1616,436871705521192977),(1618,490917101146767368),(1622,68726859505751),(1623,558481542260047909),(1624,4990064567963310287404147288637574),(1626,3468379737510098706453),(1628,9445872431973909471252),(1630,2292152472784079615701248995540996),(1631,138003005079700),(1632,1153045214162182304),(1633,141304224751712),(1636,436899747228819481),(1640,1153060609606852813),(1643,139104395829441),(1644,125357547167876),(1645,138000991568022),(1646,83572547723273),(1648,15053092659383337893938),(1649,454892702778163205),(1650,463893304023654407),(1651,76472970819332340091977876),(1652,1139547611097505980),(1653,1153060606586691772),(1654,47833453633555),(1655,633900261816965557705730424984),(1656,391843405828882440),(1657,119860794851527),(1659,508960090515578897),(1660,139104396026049),(1661,508962289807368260),(1664,16711491638),(1667,423386197419933721),(1670,9445818456959444689056),(1671,53332421533776),(1672,123709488275652),(1673,1035923583082487951),(1674,307043285955912527111399260236),(1675,67103352950413652806238343),(1676,279804977871408416812245041188),(1677,7382720599),(1679,3505273228957730586668),(1681,123709689569425),(1683,53332622811168),(1684,9335174030110970544343),(1686,1040432131183337622),(1690,885524789128048197636),(1692,17531416839961858464342022),(1694,17531453764973553806098438),(1696,999917878961954963),(1697,140754468831411),(1698,9445746393866908999833),(1699,3542193746401240399948),(1700,37782363340203725060235317),(1701,67077793480783),(1703,16711688216),(1704,16710631448),(1705,8744770122914773704864),(1708,9076870068535266394247),(1709,252566971723193293342576549927),(1711,382835107062530056),(1715,116561924366485),(1718,14647264289761727758386),(1719,53882445774898),(1720,103913848496181),(1722,16711688244),(1723,9187491977934352736390),(1726,55531914371117),(1727,959370085461532805),(1728,1842007985816510510),(1730,31131795439656287464644612),(1731,4612122914324849532953),(1733,3726625139097782788121),(1734,68726725238869),(1736,563003285440045109),(1740,34156176249234388490338350),(1742,69521425955105635424272534),(1743,2089231806845364757556692634509333),(1744,17531453733450004876681220),(1746,999912927468372113),(1747,67077122302031),(1748,3210116305033915342873),(1749,6715006702730659307545),(1751,382819713698390024),(1753,454917444138770437),(1756,14646962510098753290244),(1757,382843355748802585),(1758,4169464099250867585028),(1760,563017030879060045),(1762,62128782958640),(1763,26391433519112),(1765,68726725271643),(1767,1842020078028251140),(1768,68726724976693),(1771,508967235126427693),(1772,4575224926977527496773),(1773,30829748429675369062522886),(1774,563017031214809165),(1775,74357793388417197140197542),(1776,27112513580),(1777,116561924366483),(1778,139104060448961),(1780,887312491423629445),(1782,67627347927078),(1783,62129319952422),(1784,4575080794195117850668),(1785,6913015855),(1788,391835709247488007),(1789,238718270792957957),(1791,1139540460714180702),(1794,382838957232390169),(1796,5192893616968946859784893688610984),(1800,9445818463007429484711),(1802,1139548160853287093),(1803,9445746397715132317841),(1805,441403896880578610),(1808,405366852517634092),(1810,123710024589453),(1811,68725315878991),(1812,123710025187532),(1814,1139547611097522392),(1818,8389255239),(1820,16711360577),(1821,16710639640),(1824,436900846203306001),(1825,16711360566),(1826,16710549528),(1827,292756517445337105),(1828,2398351478297777455108),(1830,240186664156255834419608363028),(1837,9335174032859749687509),(1840,9445872508401713004748),(1841,633901773527669425848832401568),(1843,16710631478),(1845,9445872482560505020561),(1846,117112082899077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3812173c4fd114d 0xcc644888a30716 0x25ba19ac86b1162 0x22c419a883d12ea) (w 0x77c13d82030996 0xd1c5f085f50b42 0xe8a19ac341001a 0x107445386f109fa)) (q (w 0xcd42008be10c32 0x20ac07c8e46866b 0x217444b8845116a 0x119c064823709fa) (w 0x8ac554829b173e 0x9c19a85d30b9a 0x31b413d82030996 0x164434c8be10b42))) (q (q (w 0xd1c1a0800d10d6 0x215438340278bb6 0xfac20e40b98172 0x96466186c08193) (w 0x12b421b8697121e 0x112c064800f07de 0xc7c610832f0172 0x53c013800d0682)) (q (w 0x1a642e684010b9e 0x2e617385910bb6 0x46c12b8a7907b1 0x176c2c885ad121e) (w 0x205420e4237801a 0xb9c4178237086e 0x1a64013814f0172 0x1f6a013c87f0052)))) (q (q (q (w 0xdb434b84b10016 0x2fa4197841b0173 0x29e404d864309c2 0x1bc4218825704b2) (w 0x342ed85910d32 0x14b4383409b9842 0x10dc04d42379182 0x105c1b687da8137)) (q (w 0x29e432184e117d2 0x243c01a825704b2 0x8dc378809b0b5a 0x176c1a38c210b22) (w 0x2ee204dc00d0682 0x3e449a42378cf2 0xdb6006827c866b 0xf4629686f11181))) (q (q (w 0x10c412c86c10171 0xcbc20584170836 0x26c2e785cd045e 0xd1c61083d106da) (w 0x342ed85910d32 0x1b0419786968137 0x10c400582590962 0x9f420b841b07de)) (q (w 0x173400685031aee 0x1a642ed85cf045e 0x27cc5fb40b98b22 0x105c20d84c30862) (w 0x164434c835104fa 0x1c1c197850d0bb6 0x341a0809b0172 0x176c2e7822f0b9a))))) (q (q (q (q (w 0x2fda05cc5910d32 0x2c27084b1065e 0x106c21887db04b2 0x174c14d822b082e) (w 0x342ed85910d32 0x10dc218400b8a06 0x2c53c8257121e 0x342ed859104fa)) (q (w 0x10c421b827c8017 0x164453c8257121e 0x130c34b427d8bb6 0x96419a84e1116a) (w 0x105c4c6843107ba 0x174c14d822b065e 0x2e4005884504fa 0x26c2ed85910d32))) (q (q (w 0xa4013800d10d6 0xd1c01388a510fe 0xd1c14e400b90fe 0x21fc00680270016) (w 0x9e37784948017 0x382431d8277091d 0x1644138866b0b5a 0xdec1178a348137)) (q (w 0x23bc12e8c9705fe 0x1844355809a8173 0x130c1f68be50172 0x164434c83e7098a) (w 0x341a085db004e 0x17d45dc409b8a06 0x1ac404d8be10173 0x344358503112e)))) (q (q (q (w 0x26e01388b10682 0x9c643582e5112d 0xc413881bf06ed 0x194c2fa861118da) (w 0xd040068be10b42 0x9c601388b10b22 0x83e2d6820f1c11 0x9c0df800d06ed)) (q (w 0x18443078d6712fe 0x176c00686fb041e 0x26c13888a70b22 0x14945ca409b8682) (w 0x16b401a811b14e2 0x176c12c86110b56 0xbfc4fb411b8b22 0x46c487825d0c1e))) (q (q (w 0x23bc00686990226 0x26c01385910bb6 0x164405c890e8237 0x2e6006886b112e) (w 0x2fa4202833d0839 0x22d41f38c4d001e 0xf740ef8035066a 0x2e430885ab0b5a)) (q (w 0x211408d88c10d62 0x22c444b838b0b22 0xd042ed8347004e 0x26c300800d10d6) (w 0xd14014887f0016 0x1f7c007400b90fe 0x2d640ac400d9afe 0x1fbc0768976804f)))))) (q (q (q (q (q (w 0x1d22014c1e714e6 0x121c2c4409b923e 0xd1c1a0883c8173 0x83e5fc88568237) (w 0x1e0212ccd0110ad 0x8dc1894271871a 0x399c10788a8846f 0x21aa107c00b1a02)) (q (w 0x21fc10782778676 0x9f63788cb8841f 0x9f4172c0f91145 0x13f41d3427d90d6) (w 0x14b4378827d1186 0x2c41f8857068e 0x22c443f83471a02 0x9f643f833b041e))) (q (q (w 0x9f408885751149 0x3404005820f1162 0x29c4517420f915a 0x13e42528c4d17fa) (w 0x22c45fc88a884fb 0x22b4448886b053a 0x21fc19d8341068e 0xbfe68088570016)) (q (w 0x3922197c567101d 0x228c58a873700ca 0x64c17781af12ce 0x391443f833b10d6) (w 0x340442b800b1152 0x21fc19d886b05ca 0xbfc13e8e451cce 0xdc435427d90fe)))) (q (q (q (w 0xb9600588a8806f 0x83e13e820f114d 0x215c17281e70661 0x31fc1a3829d1162) (w 0x1bec19d886b0d32 0xd0410785df114e 0x177c4538c2f068a 0x9f61a3883f041e)) (q (w 0x21fa172ca010321 0x1394696427d84fa 0x23bc31e86930926 0x177c45888011572) (w 0xbfe43f820f183e 0xcec14ec29d1161 0xbfe43f82ff068e 0x13e44488d871145))) (q (q (w 0xd0460f827d114a 0x21fc19d886b05fe 0x21fc1a3883f041e 0x246429b85148663) (w 0x211c08d81e70716 0x9f400586a5106e 0x307c680833b10d6 0xbfc43f820f068e)) (q (w 0xac425189c08237 0xef40f38cad0ee2 0xcd643586b1035e 0x2c2da88911152) (w 0xbfc198811b0c8e 0x9f443f833b0682 0x286408dc259041e 0x361c01b4259841e))))) (q (q (q (q (w 0x390c680883f10ae 0xbfe12c827d0016 0x215c1c581e702d1 0x13e419d834510d6) (w 0x22a445288a3094a 0xbfc12c887f0016 0x46c37788b082d3 0x5a60b4811b841e)) (q (w 0x3914680833510ad 0x2c2da83071152 0x964107827d0c8e 0x21aa005c11b02d2) (w 0x2e005811b969a 0x2f0a0b4c38b11e9 0x105c3b5420f8576 0x164453c86431712))) (q (q (w 0xbf4085832084b3 0x9f62a4835e8217 0xbf625284f9098d 0x3a17fc9ad0839) (w 0xcc65b48c4d022e 0x2a19accc11765 0xcf66a7833b93b6 0x214a1a8c71b1729)) (q (w 0xdb6188835f871e 0xd461a881371729 0xc8c34c864104b1 0xd7a1bbc5db0016) (w 0x13221afc0f301f6 0x704039437b894e 0xf4652985a080e7 0x22b21f5c3bb0015)))) (q (q (q (w 0x14dc45143ef97f2 0x105e1dd8d508817 0xd36435834d0675 0x2e2218c21b1045) (w 0x22c24840b983aa 0xf4221ec4e30312 0x22521e8c5db0b22 0x21aa231c893036a)) (q (w 0x1f8443544679402 0x124e317875a891f 0x9cc58a87671b71 0x12662a88572892b) (w 0x18ec2b28b6117b9 0x2c0c4a9841d14c2 0x23ac189811d0702 0x148c3778891035e))) (q (q (w 0xbac34c86470bbe 0x4c38980f90e22 0xd3419e8153060e 0x129e27e88a70016) (w 0xddc12b825b0609 0x16442ed8beb04b2 0xc1c00583230d32 0xd5c42b8a65069a)) (q (w 0x3e438882eb0676 0x54c18380130e26 0x129c005834d067a 0x1b0c14e84fd114e) (w 0xcf40a9834d060e 0xc164ae800e84b3 0x229412c84a517fa 0x54c1a683070026))))))) (q (q (q (q (q (q (w 0xcee12c8c4d067a 0xc8c60c85e306b5 0xc1c19e81530016 0x228a1bbc259069a) (w 0x82c196433b8676 0x20bc535811d094f 0xd3400582eb0802 0x77c50a44af84b2)) (q (w 0x3c2598de307a2 0xa6c0488c7308a2 0x1a6419d8beb095e 0xd6c49885910bb6) (w 0x2c1918c210de6 0xcf40a9834d060e 0x20521e8c2591c5a 0x1b5c20e8bf701ca))) (q (q (w 0x12b41e88be10c32 0x31cc0488451001e 0x1a6449884af0536 0x176c5f585911c5a) (w 0xc8c61086f306b6 0x9641a683070016 0x1bcc524833d02a6 0xc1c009800b1842)) (q (w 0xcf41a6825902a6 0xc1c00988a48123 0x4e19e8153069a 0x22a41ab819310ad) (w 0x24407c82eb1122 0xcf41a6833b07d6 0x72c3f640918016 0x1bcc00988a701cb)))) (q (q (q (w 0xdda009c09104b2 0x4e04880131986 0xcb2048c0f50325 0x224212cc2eb06da) (w 0x13e45fe429b8a46 0x4c458433b894a 0xcf46c3889086db 0xc121bbc36d069a)) (q (w 0xcec25284c90212 0x3134007430589f2 0xfae1ad893107a3 0xeec1bb83051125) (w 0x3e438643778016 0xd3429185f71146 0x278a228c8a9067a 0x11441b644af871e))) (q (q (w 0x2b42d64451860a 0x176c2c8834d060e 0xd5c29b8beb0042 0xddc18284511146) (w 0x1fbc454402186da 0x191c610885713f2 0x148c27e86ff06ae 0x4c458834d114e)) (q (w 0x2b619e834d01f2 0xdb627e86ff1841 0xcec1ab805707a1 0xdb445a84f9094a) (w 0xc8c34c85910bb6 0x22d202bc0ad0016 0x1622182c0ad060a 0x12943e9833b0156))))) (q (q (q (q (w 0x86c41340ab89fa 0x2a2419e841d0172 0xd5c42c86ff03ae 0x180466088bb09fa) (w 0x21640f381d70dfe 0x22dc1a684fd06ae 0xc1437f81d70156 0x180202bc0ad00ae)) (q (w 0x2c5c45d40ab89fa 0x2ac448838b02d2 0x4c458833d0016 0x24ea055c057069a) (w 0x2ae45380ab0abe 0x22d427c833b07d5 0x54c191889702d2 0x22c419e800b060e))) (q (q (w 0x2ac02b834d0026 0x5a61bc83d0815b 0xd6c0a4855f0e8d 0xc1c005832309fa) (w 0x5a419e8153069a 0x2b427e8c2b06b6 0x15c05585910bb6 0x2c19180211162)) (q (w 0xd34183833d02a6 0x2a010c8a50026 0x200c12c405793ba 0x79c09382eb0122) (w 0x2c1a6805710ae 0xd6a048c021067a 0xc8c34c8c7f0dfe 0xc1c19e81530016)))) (q (q (q (w 0x377a055c5db069a 0x4c004818f04ae 0x176c658834d060e 0x1a642c8802109a2) (w 0x2fac253800b0646 0x36a445180ab114e 0x49c1a682eb046a 0x191c005833d0042)) (q (w 0x215a010c0911152 0x4c458802100ae 0x2c1dd88910a46 0x25a414289e28017) (w 0x230a009c2eb09a6 0x12e409f40218abe 0x277a02bc2c50626 0xdfc43f4091868a))) (q (q (w 0x17dc40c80568157 0x2b647d80d280af 0x369c06985390da9 0x197209fc6b10b1a) (w 0x18a409f41498d62 0x5a634d8a6c827f 0x5ee255856302f5 0x21aa0c7c4fd0b05)) (q (w 0xb161c083a111ea 0x21aa182c17108c9 0x31f43d2433b869e 0xd362228498867b) (w 0x37742aa83c10b95 0x1ac468d8929077e 0x19ec4a18246869f 0x11521b6c0f90cfa)))))) (q (q (q (q (q (w 0x2344ec80c500a2 0x26d46f040c588c2 0xfa4576841c86ef 0xde60dd808b1016) (w 0x2182155c2ab10d5 0x12142bf43a18aba 0xfae1c589e087a3 0x5f60d3817d0349)) (q (w 0x15da0d3c19b00b9 0x199427144518a62 0xb9222ac39b0342 0x377420a41198232) (w 0x18c4143865685cb 0xbb457783728933 0xdce358837d070e 0x3462253c21513f9))) (q (q (w 0x2a12258cdbd03d2 0x98417844c384d6 0xe2441c83cf1772 0xbc61d5886a84c3) (w 0x21aa0fec1fd10d5 0x45443543218642 0x41e083886a822b 0x21aa18ec31d10d5)) (q (w 0xce44354337866e 0xbe617c886a8673 0x21aa17dc2fb10d5 0x7e4435439d873a) (w 0x7fe0ff886a83f3 0xd92100c20110d5 0xc1c1b04365860e 0xd6e183835a86c3)))) (q (q (q (w 0x80a1aec30706b9 0xebc4354203860e 0xebe4a5886a8757 0x21aa262cafd10d5) (w 0x2b5443544cb960a 0x13be5a9886a89c3 0x21aa286ca4110d5 0x217c43545159462)) (q (w 0x14b6624886a8a4b 0x21aa2a4c94510d5 0x3854435457398be 0x16864d3886a8aff) (w 0x21aa2dbcce710d5 0x3844354097812e 0xdd61ba886a81c3 0x21aa13fc30704fd))) (q (q (w 0x19b443542b7856e 0x42e085886a8b9b 0x21aa14ec3070539 0x4644354307940a) (w 0xf844b08ce28233 0x12fc33f82468ba7 0x5e00b80150bb7 0x57a2efc79f0981)) (q (w 0x23e418b45e3959a 0x126c55945ef81f6 0xcb41e08da08937 0xefc69e460185d6) (w 0x188e07a8dfa8c23 0x7940f083bf0c01 0x18961df8bae8c03 0x352c3288dcb15ed))))) (q (q (q (q (w 0x1ac46ee892912de 0x59e37c81668c6f 0x18ee27b84a508b9 0x9c231fc54f1bdd) (w 0x6fc6864271870a 0x31bc43284de8c87 0xd3a329c1270dd6 0x30e4688434f995a)) (q (w 0x1f1232ac7931352 0x3d40aa89e71a4e 0x19760da88b08cb7 0x229c32fc0df10fd) (w 0xf0444886659162 0x274c540466b877a 0x19b635885370982 0x19be5158b131501))) (q (q (w 0x1432338c1e11949 0xeac0b784570d1a 0x181e21586068ce7 0x181a34bc0650489) (w 0x9441588dd103ce 0x181e153862c84a3 0x35202cc05900b5 0x49c68389cb117a)) (q (w 0x129a02dc0f50a9e 0x10943d244a7824e 0xaf615e8bd48c5b 0x203c2b3836b0611) (w 0xfdc53184d88acf 0x32722a6c54d0c56 0x3272315c54f0c52 0x361418a46998a9e)))) (q (q (q (w 0x25466446ab8472 0x136c09383c2812b 0x260c2d8849f0f4e 0x16c60ff83208787) (w 0x14c413283b70f11 0x6bc1de83cf0a72 0x1ac41c5896d1772 0x1b062a5845084cb)) (q (w 0x34e2364c67d0fc5 0xe0c4c246d58092 0x22c08a81908daf 0x160c1ea80228dfb) (w 0xd462af813d06a2 0x268469687091a85 0x176a383c00b089a 0x16ac2d683dd03be))) (q (q (w 0x10e420645db81f2 0x5a634d84fd02d2 0x5a221cc6a31321 0x13a20b4c00b0836) (w 0xc82210c4c10842 0xc9c6f044e9941e 0x18a43db470b81f2 0x174e07d85d28e23)) (q (w 0x1b922d1c26f0b45 0x330238dc6f50756 0x385a38ec6f903ae 0x13dc1a547318ac2) (w 0x1c7428188af0e3a 0xd561aa88568e3b 0x20fc38e83950635 0xc6e38e831a8e6f)))))))) (q (q (q (q (q (q (q (w 0x90a3a1c6011429 0x215c66e8215155a 0x13f421183570276 0x4ee39b81530df2) (w 0x12ec4f582c7053d 0x161422d84590752 0x1be41e28569123a 0xc8c39b815306c2)) (q (w 0x22a418d855d0276 0xb1e00588aa8277 0x4ee09d831b915e 0x228c0488d8b10ad) (w 0x1cdc38e813b115e 0xd8416985448123 0x161430d825b040a 0x4ee37c8de50976))) (q (q (w 0x12d46ec85191839 0xdb40f78b810b3a 0x4ec09185f51152 0x15a41918a6f1bca) (w 0x15743528153087e 0x24e4175831305d2 0x228c07c80910396 0x1b0c1e287370e3a)) (q (w 0x4ee1a4841c8123 0x1af41b082d307b5 0x1a940eb83a90dc2 0xf6a102c6f90646) (w 0x232408882d3123a 0x186435e87730a06 0x15a437286e119d6 0xea437c8205078a)))) (q (q (q (w 0x44604886f916fa 0x13dc1d187fb06dd 0x110404886f90222 0x1be427e80e48223) (w 0x1aec37040e5915e 0xe0404886f9083a 0x308a102c83f11ea 0x1b9430c84330042)) (q (w 0xe0426886f9040a 0x1b92102c83f11ea 0x157c730825b85ee 0x8142c986f90396) (w 0x110404888f50702 0xea412d4205907e 0x81409d81cb0abe 0xba404886f901ca))) (q (q (w 0x59a048c1111146 0x1be428286e10d76 0xe5417488a303b6 0x2bc4048c3a90122) (w 0x24437c852881cb 0x24416b413b9146 0x161467984f482cf 0xe4408e855f04b6)) (q (w 0x39ac41f85b701da 0x1a3434183a903ae 0x47637c85490d76 0x11ac2408aad0cb1) (w 0x22b40eb855d0b0a 0x4743068619083a 0x152437286bb0bea 0xea437c816710ae))))) (q (q (q (q (w 0x4ec17480e50122 0x1b846758bac8123 0x59427a40e58ee6 0x1c5c04c411d89d6) (w 0x2ec442b413b8b3e 0x59e08b837882cb 0x37741db83bd1a3d 0x1ac44eb86291782)) (q (w 0x18cc2aa8bee840b 0x14420425b888a 0x5441148c6885a7 0xbde19b885682a3) (w 0x30e08f81230185 0xd261e085c51561 0xdbe44080051105 0x32620e80c91795))) (q (q (w 0x220a1bccce50275 0x2d721c8c09101be 0x14bc62c846d0f82 0xe8e07c86290a6a) (w 0x195c23980270aed 0x5f6029817c88b3 0x116e098800300dd 0x9c20e0c1c11b49)) (q (w 0x1f0420a8377077a 0xdde0d88b730d82 0x215a25ac4cb001d 0xd344a041f983f2) (w 0x13ae51b864c869b 0x25a227ac4851a89 0x48c4d745199346 0x15160ae8163023e)))) (q (q (q (w 0xf3c1db82af0f01 0x2f222a4c3bd1b02 0x6860d281a1013a 0x2d2a326cc850489) (w 0x28c68946bd8bfa 0x20cc00288268df3 0x13c3cc471d9052 0xce441f4737801e)) (q (w 0x692395c72b0e8f 0x1be60a78c690df2 0x199a3b3c6150e35 0x1dae419803302de) (w 0xdd60b783750ce5 0x1dac254c4a91145 0x20c42af86f88ed7 0x1be64718a5d118e))) (q (q (w 0x52c2af817d18d1 0xbe42db85a10ed6 0x17c4521417d84ae 0x31ac2d381ff0d16) (w 0x95c3b3837502fa 0x9dc19b81a905f2 0x37fa0bec7470356 0x151c2ad841d0c32)) (q (w 0x1c741cd85070c52 0x336c30c86e283ff 0x1f2c6028229083a 0xeac0ff816f130e) (w 0xbe40e788ab0296 0x19cc254803283ff 0xbe40e786f903fe 0x62c0168bc88067)))))) (q (q (q (q (q (w 0xeac2d085cd09de 0x157c0a889f4805b 0xbe4016814b0066 0xbd435d8afa805b) (w 0x5f4016857f0e36 0xcdc19c81a9078a 0xb63a381ab04ee 0xce0a78175177d)) (q (w 0x68428382f10df9 0x119c37e873682fb 0x5f4481808f1736 0x5f624582f90666) (w 0xb440478b9b04b9 0x2740be89031376 0x1bf40078be50342 0x38943f9417d8916))) (q (q (w 0x62a0d0ca090146 0x5f4083c171020e 0x122c0d0846682fb 0x5f639581a902fa) (w 0x378438b899b1151 0x914135830d0343 0x6840f188dc83ff 0x9140ff830d12de)) (q (w 0x112c0078039114a 0xccc34384cd07d2 0x31c150829300be 0x6540cd83810196) (w 0x23c6388b990232 0x16142be8547083a 0x26ac0b7885705f2 0x1d1c15581a90e62)))) (q (q (q (w 0x9dc1e2802d0e0a 0x68a063c17d066e 0x3c0ba855b013a 0x31c243843d083a) (w 0x6a40b789ab0e62 0xb413b817d0e0a 0xcc67740c7878a 0x143a019c2770ab6)) (q (w 0x107405c848702fe 0x6a439882770066 0xb40be87050672 0x20940638277078a) (w 0x6bc45387470356 0x1c284402d8e8e 0x191433440339106 0x31e215857a8173))) (q (q (w 0x32e25186c10859 0x264a08cc6bf02f5 0x45c17f4145828a 0x5ee0e4873082eb) (w 0x8b204bc0970a51 0x146c32e417d8c7a 0x6560dd800c82ff 0x8da0cdc6310925)) (q (w 0x71c30441a18716 0x7261fb825a8347 0xe920f1c1e50595 0x3dc00b41ff87aa) (w 0x8b62c684f2802f 0x1f3211bc6c30f51 0x6f40c840298052 0xa4e2f5885684b7))))) (q (q (q (q (w 0x215a165c2d510ad 0xb8442b42d185be 0xb7e2f4885685ab 0x215a170c5e710ad) (w 0x178442b42f58bba 0xcde1a2885685ff 0x215a1a2c35710ad 0xb8c42b42d785ae)) (q (w 0xb26164885685c7 0x215a03ec07d10ad 0x1d442b407b80f6 0xd0e1a1885680eb) (w 0x215a110c22110ad 0x89c42b42238446 0x7de0fb8856844f 0x215a0fdc1fb10ad))) (q (q (w 0x281c42b42498492 0x936126885686af 0x8ca118c2350461 0x8d41034233846a) (w 0x80e11a8202840f 0xd8a041c2350105 0x8d42f94363846a 0xe6e11a85f086eb)) (q (w 0x1fa1d2c2350bd9 0x8d4040407f846a 0xd9611a83648103 0xd6a1b0c23506c1) (w 0x8d41ae435b846a 0xd3e002834e846b 0xd761c7867112dd 0x16bc2d5827b0405)))) (q (q (q (w 0x189c2b6892884f7 0xfde2ca8de087d3 0x4ea216c58f0631 0x11241e1443d86d6) (w 0x32b44e58425077e 0x1ac42a783bb134a 0x57c00a83148893 0xbfc126448781ea)) (q (w 0x357a249c2e31416 0x1c5a277c78b007a 0x1752279c0f10d5e 0x14262bd85790aa2) (w 0x143e25e867f0325 0x2c42483591135 0x15fe2528e6c8a37 0xe822c2c293185d))) (q (q (w 0x157c45943a189fa 0x16be16689628b2b 0x49c5fa85b90ef5 0x9404045b78cf6) (w 0x20600288a2804b 0x16e642780071081 0x7c22e6c0071145 0x17dc01445dd8036)) (q (w 0x178606f883a8053 0x57a2f3c3bb0e89 0x1f3201fc03f008e 0x5dc07545e98716) (w 0x5de5eb8be681d7 0xbd42c881fb11ed 0x30a42a38bc08bd7 0x17c61f68a5a8bdb))))))) (q (q (q (q (q (q (w 0x17ce59883e705f9 0x13b4304c4610349 0x2f9c1fa8a828c8b 0xd6c14946698d36) (w 0x350c0a846719a52 0x131c1f884371572 0x34a42f284a50012 0x12940bb40098dde)) (q (w 0x1340288be682a3 0x2f0c14689b0809b 0x7449c4177854e 0xe1c0f1401d803e) (w 0x2612146c93912d2 0x111c26d43f1870e 0x248420a443789ba 0x13763ad85fd0562))) (q (q (w 0x2e72339c42b1775 0x37cc35346af80ea 0x163453e89171252 0x1aee2a781ec8d4f) (w 0x18e120806316cd 0x96a120c44b1015 0x197a12dcba5005e 0x37c440465f8122)) (q (w 0x80a35fc8930122 0x169c15b46c1806a 0x75c47e42b78c1a 0x1c6e43c8e288df3) (w 0x2a1c54484f50839 0x279438d44f583b6 0x88c0be88508e37 0x1be42c882ff0c7a)))) (q (q (q (w 0x7dc2d6417d85aa 0x145c70d41f78c36 0x23c050841c8df3 0x213a050c963019a) (w 0x325433745e18bc2 0xafc5a4466f85d6 0x1cae522815c8e3b 0x1cc61f88bbb0341)) (q (w 0x163411683fd1905 0xf7e1ef8cfa8e6f 0x16b41ee869309d1 0x1c32274c5f50b66) (w 0x13a22d9cb51061e 0xe3c60344e98702 0x1d164b4893907e2 0x204414084330919))) (q (q (w 0x15a140c08d019e 0x22b445489f90b66 0x1d40a68b3680af 0x8ca113c407044e) (w 0x7345cc42338532 0x16ce11c8938891b 0x1ad61c386b50c39 0x1ae44f38a6713c5)) (q (w 0x182c5d48b248e8f 0x1944236826f1616 0x2884190460b8cae 0x144c6124767822a) (w 0xbc42d8476b801e 0x16c617d89f085e3 0x30c0ab876116c5 0x83c59e47738e72))))) (q (q (q (q (w 0x9c455e82910516 0x203c197838d0ed2 0x83e15d81af142e 0x33c2029c0530465) (w 0x2afa119c069157a 0x9c64c0838d005a 0x12fc0c9853507c9 0x3cc24e86b905de)) (q (w 0x2ca451c432f8006 0x12fa07dc1e501f6 0x2bc441d438d87ca 0x3e4337476990fa) (w 0x1ae4632803b025e 0x134c106877b0486 0x319417586b50d72 0x344196412f8a6e))) (q (q (w 0x29ec26040d185e6 0x2eea106c5370e1a 0xbce36786cd0a76 0x1b2a196c2eb09a5) (w 0x211a137c6cf04de 0x278a35ac89915e2 0xe2c00945e38bc6 0x100a1dac3b9076a)) (q (w 0x2f240c443b9829a 0x3174047807500f6 0x23c357440385c6 0x59e0b3841d001e) (w 0x32543a446b98376 0x2b343bd46cb9a8e 0x1dd608b89788d9f 0x3aa062c0c50605)))) (q (q (q (w 0x97425681370206 0xe64053808d001e 0xea405080cd019e 0x2c0c45840a185a2) (w 0xd5444840a78a6e 0x4de45680eb804e 0x107409b80a70aed 0x15e2053c8ad0ea6)) (q (w 0x70209bc75301d6 0x22420e0c547027a 0x14dc45881590142 0x1f40e681c10aee) (w 0x1f0409b846b09d6 0x1d4c053841b087e 0x228c41f8b09115a 0x29e23f887e8143))) (q (q (w 0x9c5af8891159a 0x32f42bc4137915a 0x5c01d813713aa 0x23ac3a98b0902c6) (w 0x4de45188ad01f2 0x107c07540a18142 0x56444840eb915a 0x7343e080cf05a2)) (q (w 0x13ac236807d011e 0x2c24075857908d6 0x228c4568137107e 0x25a203ec0a1083e) (w 0x332050c939193e 0x3360dd8c5d15d6 0x273a073c6f701cd 0x3ae1aa88910686)))))) (q (q (q (q (q (w 0x20fa09bc2e30199 0xe241e741c181d6 0x15e46938e210552 0x1c2c44841cd876e) (w 0x12fc43f83e50022 0x2d64561811f0f5e 0x142429a817916be 0x5e62a880f90af6)) (q (w 0x15440bc856b0841 0x20920bcc8eb01f2 0x7342378b03026e 0x4de2bc846b0c8e) (w 0x1cac2a2846f0f89 0x4dc448801110fe 0x2dbc69385791162 0x17c00b803b02f2))) (q (q (w 0x70407c88eb02c6 0x1f432388a31612 0x334241841c802f 0x28202fc2e318ba) (w 0x1f629b83bf0782 0x22c2066c3690141 0x4de456866d01ce 0x4dc0668a1b0e89)) (q (w 0x130433b801d0782 0x2854133807d097a 0x209423f887f11ea 0x6bc0d680f91122) (w 0x5e45180170382 0x1eaa066ca270dd9 0x82403c41378aca 0x1eac10180a30aca)))) (q (q (q (w 0x13ac2d6873f0976 0x18a45428c590bea 0x21fc45688ab0576 0x1c2400b839b107e) (w 0x1e62b486a5078a 0x10742b286090605 0x222c0a181b91606 0x1a2c66886911096)) (q (w 0x15941fa830282f3 0x2c0c314841d0b7a 0x33440bc887f1156 0x1e434586910b16) (w 0x15a435283c50e12 0x152458e88ac80f3 0x5c03c81af1612 0x2c0c09b841c80f3))) (q (q (w 0x195a09bc6190c36 0x5e64568aad09d6 0xad409b858b0bb5 0xcfc41f8513029e) (w 0x22b4455862902f2 0x15a403c889110fe 0x22c435280170736 0x151c289843880f3)) (q (w 0x22ac5e08629067e 0x3644448887f115a 0x1e62b486a500f2 0x2b2a154c3691be1) (w 0x64c18880f306d2 0x23a42e98aa11b0a 0x22ac454862903ce 0x1e600b8079115a))))) (q (q (q (q (w 0x199c0478025019d 0x34b42e3841d0412 0xf6466d851d09e2 0x1b8c1eb868d0d1e) (w 0x164434f81371cd6 0x1c72012cb030752 0x1c1a067ccf70dd6 0x22440678825026e)) (q (w 0xcfc079c8ad0ad2 0x6ec01242098286 0x3284412814f01e6 0x82441f851301f2) (w 0x9600b85690d4a 0x3ec526849b0981 0x20fc15080f90ffa 0xe040de833f07b6))) (q (q (w 0x36444b689b71122 0x9438188b10a6e 0x15a4352887f115a 0xcba012c079002e) (w 0x1b469a87210f5a 0x14ac0d7813a80db 0x33c122803d00da 0x174c0f382bb12ca)) (q (w 0xe4c5ba849880db 0x14bc2fd82ed1be2 0x28943f78247062e 0x224419f883f01f2) (w 0x22a402b81e700da 0x5c012887f115a 0x614437841c804b 0x28c3d5819d0aca)))) (q (q (q (w 0x6ec0a789a10762 0x15940d240579606 0x6ec0a7806d814a 0x15b42a485d480f3) (w 0x1a5408e40cf8aa2 0x69414c846118d2 0x257a079c1430d46 0x23c244848d00e6)) (q (w 0x2c0c03c8057083a 0x15e423781cc80e7 0xf7452840fb8362 0x6bc30981cd0946) (w 0x107441f808f01f2 0x3ec412807900e6 0x4444880cf1606 0x191c29b852f1162))) (q (q (w 0x15ec23a8414819f 0x152c2a881b10a92 0x1cc41281b10aee 0x1ce0678d911162) (w 0x1cc07dc33f1121 0x1ce00b802510fe 0x22c420e808f0c25 0x53c40a820d00f2)) (q (w 0x79c0f2882507ba 0x289465084c103c2 0x1cc41f851301f2 0x1a9443f86a3019e) (w 0x9432380170ad2 0x1ce1df80a0804b 0x123420e8565133d 0x2c0c33380a3027a))))))))) (q (q (q (q (q (q (q (q (w 0x18bc6cc85a4819f 0x5e45ea86e70c52 0x20fc0678aad104a 0x28407680f9096e) (w 0xea429782eb077e 0x22b429b88b11122 0x4761e085350776 0x17d430689bd1151)) (q (w 0x1f425c811d1912 0x14dc45883bb1122 0x1c34214834c80fb 0x130425e80a10b1e) (w 0x5e2050c3bb0782 0x33a08ec4eb165e 0x37bc6b640cf8752 0x1ac450d834d16b2))) (q (q (w 0xd241af89e30bfa 0x22c44b685c5136e 0x3e441f811d019e 0xbac1df80a101da) (w 0x1f41dd88ad1122 0x5cc23240cf8782 0x2c0c66b8071083a 0x1d1a038c1bd0752)) (q (w 0x4bc1af830f00c6 0x1c4458896d0b8a 0x28407c883f027a 0x22441e084d1077e) (w 0x1f406786470776 0x9600b802518ca 0x18e26989491775 0x1f61898caf0629)))) (q (q (q (w 0x2662050c0251145 0x6ec02f401f803e 0x33e19b89ce80bf 0xc9c00f411d915e) (w 0x1ae200fcac9062e 0x4be4d582e300f2 0x21fa09dc2931a51 0x6c6076818592d2)) (q (w 0x158c22587cd1151 0x24ec17e84f90aca 0x14dc45788a30716 0x18342ed41cd823a) (w 0x228a0f0c5910bb2 0x22a2104c0ed16d2 0xd6c5f983f51506 0x8364ad84f9078a))) (q (q (w 0x2da461e8907115a 0x916451893b05fa 0x472123c347110d 0x91618d88af048a) (w 0xeec72183a3107d 0x58c35589b08533 0x1d3c3f742b5962a 0xe241c182b50546)) (q (w 0xa8e0f381af062e 0x47412282991159 0x16aa122c31b115e 0x2f1c3458c310d82) (w 0xbf41ee80e28533 0x19c2168c8bf056b 0x32e2171c3310012 0x91410482d10dde))))) (q (q (q (q (w 0x4740e688af0636 0x2600483308413 0x22fc46e85f31275 0x2627c800885a3) (w 0x2f1c708814f19b5 0x2445b89130bca 0xb443778ab906b6 0x73445782450c8e)) (q (w 0x2610483c5023a 0x22fc45b85e51a51 0x824004850118b6 0x2612288af039a) (w 0x1bbc2f2860d0531 0x2ae412b88a90413 0x20fa14cc8b10dde 0x191c29a8a7f0546))) (q (q (w 0x9140048e390532 0x4740e688af0636 0x239c0c386548013 0x47646688b7128e) (w 0xe8420e859507a1 0xad445a816909fa 0x95c104811d09a2 0x22d208ec6ef1572)) (q (w 0x47414989c3185e 0x47600588ab0dde 0x23320e6c95b1199 0x29c41d942458aea) (w 0x15d412288d10cd2 0xbf427c8bfd12b6 0x2c45584a51276 0x476004811d1146)))) (q (q (q (w 0x13440e684230041 0x8407188aa8043 0x2c49d82fd07ba 0x107424289b28043) (w 0x13f41d086fb02d2 0x8601088b501c7 0xa4c61783370765 0x2f0446840218042)) (q (w 0x151c458800b119e 0x36720e6c93b0abe 0x16540df814f04ea 0x2c26883bb1102) (w 0x840e688b509fa 0xa02010c009023a 0x5c40b2800f0062 0x6ec333818d0d5e))) (q (q (w 0x23416583b104ae 0x2600488a68063 0x2e6c05c411d90ea 0x6ec244808f0c1e) (w 0x158c06287aa8173 0x762062c1bb0956 0x13b43488cf30d52 0x1a6c0a7892f10aa)) (q (w 0x157c27e85810b06 0x4047238820831b 0x5a469183bb1076 0x157c27e8581031a) (w 0x235c3148c588203 0x11ac005810111b2 0xfbc2af84fd0b02 0x47445880e3037e)))))) (q (q (q (q (q (w 0x345a010c0090042 0x1ec452b840d0362 0x13f41c5800b0abe 0x22c401081d1068e) (w 0x260678009023a 0x6fc3218b230839 0x22ba010c6f50abe 0x1a0c43940098012)) (q (w 0x3ca080c4ab10aa 0x1c1437189a11a5a 0x4f4485868d0d2a 0x191c004829a81e7) (w 0x5a6323829a823b 0x17d473582bd1049 0x1bcc1d481bd0dca 0x1394234418d915a))) (q (q (w 0xa5c0428565034a 0xf6c735841d052a 0x12ec0de86e50c32 0x2242042c3a9163e) (w 0xd14004811d031a 0x22a20c6c0091122 0x229a0d8c87f0ba2 0x24448418d831a)) (q (w 0x7665e0888e839b 0x237c46c85e71115 0x64c2f688dc848b 0x22220c9c1d905d6) (w 0x9140c988d70ba2 0x151c005834112b6 0x241c07682fd1276 0x6340e6883f16d2)))) (q (q (q (w 0x4760e68345023a 0x1c4a0c9c40b1161 0xab432b41cd89a2 0x4740c988a683b3) (w 0x3a08ec8af031a 0x202a0c6c90712f2 0x64e483800f1bd2 0x9160de81470e81)) (q (w 0x35fc045807b0345 0x28740c4408b837a 0x6f408481710fbe 0x62634f8c2c82e3) (w 0x68e2ac855d0c75 0x22bc27e855f049d 0x4760048891023a 0x93e27f870109e9))) (q (q (w 0xa060ed84ff06a1 0x2600480770239 0x22c41a8171001d 0x1dfc5ac857680ef) (w 0x4761c384ae8117 0xa5616489a11299 0xc43d5856502ce 0x4c2018c1bb1606)) (q (w 0x56401d87190e7a 0x3e40d7816311d6 0x4be581812e82cf 0xb3214bc43315c5) (w 0x31a2060c98b0182 0x1184181869500a6 0xa662af87aa80a7 0x1294278881508b9))))) (q (q (q (q (w 0x14e02981a48547 0x22420d2c4ff184d 0x73445742ad868a 0x59e1dd8166839b) (w 0x73445684d1107e 0x22bc27e88a70012 0x22a0e6c8af055a 0x25a41e08387071e)) (q (w 0xad615688ae8117 0x1bcc1a080850361 0xaec22c408589fa 0x3e404241b1835e) (w 0x22ac31481b11122 0x2c27c88a3107e 0x152c3038748810b 0xaf65e086bd0aa2))) (q (q (w 0x21fc165c14f00a5 0x3e45b7808b0a8e 0x22c2b78bc08117 0xe3c045c2bd08e6) (w 0x2144588a55070e 0x20940d88891038e 0x22ac07c86291942 0x13e4451800b107e)) (q (w 0x8543a14085915a 0x13f404288a6857b 0x2164578009039a 0x736198814d0545) (w 0x732151c2df0d59 0xb3645781cd8d36 0xcc4454814d0cd1 0x22b400588ab059a)))) (q (q (q (w 0x59c44842cd915e 0x134416688a3068a 0x22bc41f80850012 0x2140e64167915a) (w 0x83426341cd915e 0x22445b4833112ae 0x7341d286ad0de6 0x22ac042869b094a)) (q (w 0x22b445781670016 0xd0415e887e839b 0x228c0d88891041b 0x20fc0048629039a) (w 0x2c0b388ad1156 0x17c400741b1915e 0x17b40a88907028e 0x22b400588ab0d36))) (q (q (w 0x6f404541cd9162 0x228c52a8387071e 0x22a45238891039a 0x2c45584d1027e) (w 0x6c445888ad107e 0x214457800902ce 0x22e1c58518810b 0x4fe1a280cf1121)) (q (w 0x157c3224167915e 0x68c0eb818e8363 0x2c37f8c7f074a 0xeec055418f8d36) (w 0x63e453818f1122 0x2c455820d107d 0x21443a88a6839b 0xfac458420d915e))))))) (q (q (q (q (q (q (w 0x3e40e68891041a 0x2441f818f1146 0x2164578167010a 0x63e1ac8e391121) (w 0x1af2042c8af010a 0x7362a58b5915ae 0x83645781690109 0x21fa15ec523115d)) (q (w 0x2212166c8b10116 0xb32045c8b10116 0x129427c813b066e 0x53c2f98c16859b) (w 0xb4606783c506b6 0xd6c72380571049 0x361c07c88b119d2 0xb4406783c51146))) (q (q (w 0x15c21188a680af 0x31416e850680af 0x15c41f40c58ac6 0x15dc2a883f880af) (w 0x6bc45488a301f2 0x22a166c057059a 0x13e409d8c2f066e 0x4ea045c293094a)) (q (w 0x22d209dc2cd05ce 0x4ec4588a290b0a 0x22e41f82cd0116 0x13e404283c505c5) (w 0x22c209dc20d115e 0x834004813b148e 0x228c07c850e8277 0x21404580571152)))) (q (q (q (w 0x83409d8009115e 0x26457818f107e 0x26a02bc78d0fb9 0x1ac42a785310a72) (w 0x22e2aa8a68810b 0x3e41c5801f1bc1 0x8ec18c401f8f82 0xbd42e7409b8aa6)) (q (w 0x2eba09dc5911416 0x6b4030418f951e 0x25b433a86cc80c3 0x260c494420d8d62) (w 0xb365058c968527 0xde2168cbb51bc1 0xb760d780ef03ce 0x17ac0178cbf08ad))) (q (q (w 0xcd42c4402f8322 0x744282870110f2 0x49c44442e38faa 0x2242173c00b0a36) (w 0x178217ec8b101be 0x44645883590222 0xb9c4fd8e6b1049 0xea437981bd0682)) (q (w 0x2c46788e10a36 0x22bc15a8009114a 0x229c436887e85cf 0xad400488a50682) (w 0xd6441f82e7115e 0x932173c891115e 0xb2616f84bb0592 0x33e45780cf05cd))))) (q (q (q (q (w 0xb1a16fc6b70f81 0x55c30f432f8c56 0xcbc15d81af1c9a 0x33c4578009114a) (w 0xb9a067c8a705ce 0x33e06788af1c76 0x228a020c0410aed 0xb9e45281578cba)) (q (w 0xd6a067c0cf1159 0xf4a197c3230122 0xbf443e86c70832 0xab419788b10a06) (w 0x22bc06788b102a6 0x3940c38e62855b 0x16a40b282c881cb 0x162466887d30922))) (q (q (w 0x1a0c34389151982 0x12ec15181870442 0x313437880e50832 0x39621d89070a06) (w 0x1bc420c87270ead 0x1a7472d83a50a06 0xab41e2818786b6 0x39421d81530016)) (q (w 0x228c45780cf1162 0x88600488a50cba 0x394088810f030d 0x228c458800b0876) (w 0x229432e80cf0442 0x2292067c8af0012 0x14c453340098012 0x121c13e8b2681cb)))) (q (q (q (w 0xc3417581271396 0x52418d41118a9e 0x22b44538009019e 0x24488831a830f) (w 0x87610e822182ce 0x112c10580bf0665 0x2fe2a3855b1bde 0xa8e1c5877d1049)) (q (w 0x52c13a80bf08a9 0x2fe445482a3037e 0x22a434e8a23001e 0x8745fc831b10fe) (w 0x140c62680cf0442 0x2fe4578167030e 0x1aa42d687d10405 0xdec511844b1982))) (q (q (w 0x9fc28184c90d22 0x43c0e887d5048e 0xf145fc8417107e 0x1b0c0b380bf1aa2) (w 0x22b40c388af019e 0x36ac00440bf9146 0x22bc50f80bf056a 0x7a0b3c8af1aa2)) (q (w 0x22c51485330a76 0x22bc05f82c70d62 0x38ec00480cf02ce 0x7e45688af02ce) (w 0x153c34c8a3f18dd 0x22bc0b4801e8117 0x33e38d8582817f 0x21fc0b3c3bb017d)))))) (q (q (q (q (q (w 0x61e457833702d3 0x3d40778b2709bd 0x185c29c845117fe 0x140c06742038a9e) (w 0x1b941d88208819f 0x7c30688af0dde 0x8761de87f88413 0x8260c382091151)) (q (w 0x373c20a86331959 0x185c228859f0a72 0x153c0d788b10406 0x82416e8cb88407) (w 0xc6c457801f0dde 0x61c1018187017e 0x80e05f80090636 0x179445386fb18fd))) (q (q (w 0x14ac1bc42099152 0x229c37d80ce8443 0x2fc0f382210352 0x5a434e8209030e) (w 0x22bc101831b003e 0x2e42be841c819f 0x33e06788a28173 0x5ec24585e50171)) (q (w 0x229c41288a90df6 0x7c45789670016 0x3e41c58e470406 0x33c32e80bf030e) (w 0x59c721883f0012 0x16c5794009915e 0x9045aa818c803f 0xbd40fb87cb0fbe)))) (q (q (q (w 0x16e34f89870b22 0xe4a05cc6eb069d 0x29bc061879506d2 0x376c36740bf84ce) (w 0xbc66c40c393c6 0x14c46a587c0805f 0x34c2fb877f0a72 0x92a067c6b1070e)) (q (w 0x6c0778baf04d6 0x6e17589970626 0x2f020b3c2631bad 0x15443764169839a) (w 0x1a8409d417b8c5e 0xc64d580308277 0x22ea009c3bf0025 0xa7a0c3c009004a))) (q (q (w 0x25b4051822b07d2 0x28e1ed8381072e 0x13c2d782971555 0x27420e85c9011e) (w 0x30402981930aca 0x26ac0a78b030752 0x4dc57181ce80a7 0x371a047c3a9032a)) (q (w 0x1144704137854e 0x7364788906808b 0x251a0fbc3c91b75 0xe4444a41cd839a) (w 0x8261f885e28407 0x88643184c3062d 0xc5a115c6bf117d 0x16fa123c8f3180e))))) (q (q (q (q (w 0x232a125c5bd0daa 0x59c11042038406 0x21a418c42218c52 0xdca131c3f10b1e) (w 0xdf4293809b024a 0x13dc0e6426b8d62 0x10ac3c68804839b 0x1e32128cdd104a2)) (q (w 0xd744b78de10856 0x206a13fc38b12da 0x142dc429785b2 0x27341d4825a853f) (w 0x96e48686f71822 0x216a010cb030041 0x95e12b814f19b6 0xa8e00480251171))) (q (q (w 0xab60048025117d 0x1f1c3e484130c71 0x916122800e856b 0xb1e1c7860512dd) (w 0xb264068b5f0c41 0x9ec4ad81890489 0x12942c885d90eea 0x9ee43b8890848b)) (q (w 0xb766e8867514cd 0x124a0bec17d03fd 0x51c182416582ca 0x1ec4c3800f083a) (w 0x6f412683d500ea 0x1ee1758d9e80eb 0x2282019c033111d 0x99c49c41478652)))) (q (q (q (w 0x185412b41ff92d2 0x18cc403424d859a 0xa1c14589b084af 0x265c2ee896885eb) (w 0x278c3b280a71be2 0x56c0aa804a85fb 0xbf41df80a68097 0xbf41e080a685fb)) (q (w 0xc16098848685fb 0xc6e6cc8ad70cb1 0xca668780bb0cb1 0x15c42ce867b0a41) (w 0x10441f183290c92 0x1b9c61d82c10636 0x1e043da862f0dd6 0x2b7a160c7770f0a))) (q (q (w 0x1842c386d316b2 0x1dec01e81610582 0x1d54566899702da 0x1dfc4f180c31be2) (w 0x3d407783bf0f02 0x29c175807301f2 0x166421742c185fa 0x11dc32c86810162)) (q (w 0x1dfc3a48d990f86 0x192432580bc8163 0xf8c33d859d0637 0x2c420885210112) (w 0x1ed431786eb0dce 0x2263bf872f0f02 0x2c63a48d990449 0x2de32780b70ca1)))))))) (q (q (q (q (q (q (q (w 0x1adc37680d70d01 0x35bc22940b18162 0x2c420984710f86 0x12405b85f90b2e) (w 0xf40b081b70112 0x14fc0b6877b0086 0x1d543ae8acd132e 0x278c0618df10fd6)) (q (w 0x3bc1df87810efe 0xbac03980f901ea 0xee01d81628087 0x572024c0bb0629) (w 0x2ec188403b8076 0x22610188c080e7 0xb0417e80430cc9 0x2c611588b48087))) (q (q (w 0x2ca05bc47903b1 0x19e433e86ed0ade 0xec03740b399c6 0x2d7c2b7872302c6) (w 0xc4c3688ad68177 0x2ec37686790d6e 0x94c14386570166 0x2ce31880b70b0e)) (q (w 0x1cc374804b0081 0x1f1c364839307f6 0x280c3cd83090f76 0x3e43e084150f8a) (w 0x195c2368add01de 0xa2c14782870ca2 0x18c412985870166 0x224417e80430cd6)))) (q (q (q (w 0x275423c8c508087 0xec22d404b857e 0x22a2039c15d02c6 0x21fc45580b38276) (w 0xc441240b78c4e 0xc645888a310fe 0x193a05dc6b715ad 0x1e042a1802715be)) (q (w 0x31c32740d7876e 0x2de05b80d708e6 0x88c44786671041 0xa5454640c79416) (w 0xc446588290cce 0x31e31388ab018e 0x9c37680bb0af1 0x31c1db85870f02))) (q (q (w 0x1cc07680f9016e 0x56439287190096 0x15a40d783bb0e12 0x241e286470d4a) (w 0x2ce059887e804f 0x14fc23b85210f81 0x1a04024836d0cb2 0x37406c86eb0dce)) (q (w 0x1cc09882bf05de 0x57431787190e4a 0x189c45580b30076 0x21fc0e688a6816f) (w 0xc5a05dc8a51146 0x11ec1e483cb1676 0x2ec0fb836d07be 0x18bc05b81ab0166))))) (q (q (q (q (w 0xb7a059c8ab0c4e 0x1d342fc804908e2 0xbbc06e86510cae 0x1cc09882bf00ce) (w 0x58c0ae87190e4a 0x1ffa024c7650076 0x6642ab840f0886 0xf3413440b78176)) (q (w 0x6643e085411b8a 0x2dc05d836d07be 0xeec0598049019a 0x278c3eb87eb0fe2) (w 0x22ac36b87810efe 0x2ec4554049804e 0x1241dd80f9004e 0xf1c52c8dfe804f))) (q (q (w 0xc18240498702 0x10c1de80268167 0x2264073882c804f 0x2fc4c481ef035a) (w 0x24e44b481df121a 0x96c448404385d6 0xefc6f8899703be 0x22b4455804301da)) (q (w 0x224205bc3c1004e 0x4444140bb814e 0x2dc05d40c7912a 0x22c205bc8b11146) (w 0x31a021c0f90086 0x22b402184b3004a 0x9c45580b70012 0x1e5c32a88a6804b)))) (q (q (q (w 0x110444c404384f6 0x28540f080bf0ba6 0xbac02180b111ea 0x22405d88b11156) (w 0x9601388ad004a 0x21fc506814f0499 0x22ac45282ff1162 0x9401383bb115a)) (q (w 0x9e33c807c804b 0x1344021c29d0089 0xba012c009004a 0xea40de819100b6) (w 0x129444884cd0882 0x3b407c88a30776 0x15fc007402f83fe 0x229c20e8301002e))) (q (q (w 0xa64581856518d2 0x209411387ab029e 0x97c05d8389176a 0xbc506887f0012) (w 0x10c45880251156 0xc8c1b040258012 0xbe01280090d4a 0x8bc40f8693063d)) (q (w 0x191c047819506ea 0x328441280458752 0x229c00480110d4a 0x62202dc87f01be) (w 0x20c203822f034e 0x6f402281930316 0xea4252814f1356 0x94352805b01da)))))) (q (q (q (q (q (w 0xbc43f80111156 0x37c45380a10012 0xd94017887f0012 0x9600480250d4a) (w 0x14bc1c9817b0f39 0x9601288b0805f 0x19e41768427005d 0xc545128a39062e)) (q (w 0x94021402f81f2 0x16cc67840258012 0x10f2021c1270ef6 0x1162a781af061a) (w 0xefc00d81670551 0x22b200dc3c10c52 0x29c448801b0882 0x173200dc0251122))) (q (q (w 0x74c029405b8cba 0x5e432385690b6a 0x18a4323889110fe 0x14e012801b0fce) (w 0x1f6448801110fd 0x9400d87e700a6 0x2400388a50012 0x23e050800880a7)) (q (w 0x19f411e860b0625 0x18a4388875302c6 0x2860f281e701f2 0xa9c24c84730c15) (w 0x29a2053c6290552 0xc4c13486790ada 0x79c0f280a1014e 0xbe07c8221005e)))) (q (q (q (w 0x22ca050c053011d 0x844013402f805e 0x87c186865b14d2 0x1aec31f862b0a9a) (w 0xcc008802f0a9e 0x14c3f380a10a16 0x6e01280090036 0x191c384804b0061)) (q (w 0x6bc1e285690d4a 0x12cc004801b0776 0x16345c28736804f 0x4c403382ef0e9a) (w 0x1ef43b2876f00e6 0x1dfc4f187250e32 0x2b4c0ae81630076 0x3a017c1af0dae))) (q (q (w 0x112c4bc895b0772 0xc3c1684031894a 0x22a4116851f0e2e 0x202c41283dd0062) (w 0x1a8c0a2812f1606 0x3b4252887f115a 0xef401780ef01ea 0x9c1dd84d1035e)) (q (w 0x2400b80250036 0xb9c1a58008804f 0xf141b24027804e 0x24013801b0d4a) (w 0x224432f88a68037 0xfc2778aa4804f 0x1c115402f81f2 0xee0438089000a))))) (q (q (q (q (w 0xff2025c3bb004d 0x14e1258c830c66 0x409884870cfa 0x1dfc3de87190006) (w 0x19e36b87770eda 0xfc56287a30b81 0x19f4177871700e7 0x1c543b080670e9a)) (q (w 0x57a033c6d70efe 0x7ac0398b0d135e 0xc4c18b867d05de 0x19c56983890356) (w 0x1dfc3de805280cf 0x19a029c7770eda 0x1ce01384d10096 0x229c043c9471145))) (q (q (w 0x1cc050c0ed0113 0x57c01e8aa480e7 0xc9c029878b007e 0x163401384d10dae) (w 0x6c02580730142 0xc9c029404b804a 0x19c2c6802f00a7 0x12c07c82cf0776)) (q (w 0x6c01384d1077a 0x1b5c029404b804a 0x173445240538b1a 0xbc02940738012) (w 0x3e41dd83bd00ce 0x240258073000a 0xd94012801b004e 0x6c01383c50d4a)))) (q (q (q (w 0x37b4376401b8012 0x22c2012c6350422 0x89c006401b8036 0x5c39581ad104a) (w 0x25a408e8381037a 0x224423f887f0782 0x3645288ab0012 0x824566803d0ef5)) (q (w 0x25a408e83f10186 0x36006801a805f 0x48c03080771049 0x224400b80c30072) (w 0xf041df85c5114a 0x3407a801b0012 0xfc4216400d8176 0x2bbc60a82b08097))) (q (q (w 0x9ac19e83190f8a 0x1ac4212837d02f6 0x26942a7804b01ea 0x38d465a839e80a7) (w 0x3941e140618a9e 0x12c02980611306 0x153c4d28cad084a 0x6c358800d003e)) (q (w 0x822006c01b04ca 0x1634671821900de 0x22b40d682e11152 0x278c03d81690e56) (w 0x1c5438f877f0f02 0x17141df82eb0782 0x2740c0819c803f 0x45c007814d0d5e))))))) (q (q (w 0x92403a40538212 0x14c4c3840300be 0x209416a81bd07b6 0x5a4456872b035a) (w 0x24e41c081df003e 0x278c3c0877f12d2 0x2294448801700f6 0x241df85c50782)) (w 0x99400d800d0176 0x178036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,139102516093015),(4,983093),(5,2040039),(6,5608269618899566526489),(8,106115153993840),(9,37781145719973126506618905),(11,5608247094854115721241),(13,83571205644313),(14,37936842579973),(16,139104395993303),(17,7969840204543671058565),(18,56631157448745),(19,16979329088),(20,65289853135177458309832745),(21,103364831690885),(22,100609676443681),(23,20771256376108307270305587168773570564),(24,609135718375328839939080224914),(25,963870384137904182),(27,8412152194057900466201),(29,9335016339795132284992),(31,39034340671495),(32,37480279499791652702765088),(33,3209981195944777162772),(34,3579060199204919255065),(36,9334561468534374277181),(37,4611974278493910712340),(38,9076770979996406718599),(43,16949685432359187976228232936479203349),(44,1107994922022486151),(45,139096543404119),(48,4612122915425300455445),(49,20771459333908819869865572055300554793),(54,968387730076778641),(56,1139543211305869462),(60,118211393020049),(62,66527970197558),(63,648593671881523241),(64,14228070487),(65,83572548509737),(66,309519165554836414897955749932),(67,123709487743060),(68,118207432884308),(69,3800466176180469571606),(71,118211727859765),(72,139103321989175),(73,1139536064412590180),(74,2535576054278599072690340519837721),(75,9335174029560946270260),(76,1819489987142688800),(77,37782289562226932694040620),(79,132504104607892),(81,42539981579635921483168482748946718753),(85,123709488275510),(86,309519165702374333741468598316),(87,1013416031312355440),(89,688320655740280225601519927301),(90,1157564208629350464),(92,4612231016111082758199),(93,4295409704),(96,106114751578257),(98,72846267120461842346066065),(100,72846340952475784269037701),(101,309521885637853974523158036512),(103,309519165702428367590812663852),(104,30239120072723),(105,68727060865116),(106,30831076779902308186267652),(112,8707894651364148551732),(113,136905372737751),(117,1253416),(120,1824004580007124998),(121,349851484130956752510705666127066112983193),(125,12282175552),(126,563000535251583022),(127,168794012184966480344120688314136335106054),(128,1013430327178879126),(130,508963386433019926),(131,103364831633460),(133,959370085729984564),(136,31133418915281953616207897),(137,1085494519158989007),(138,10000310324),(140,14698602683),(141,16710549556),(142,1783494176009527342),(148,391843407506776071),(149,495452589698260999),(150,495452588557656105),(153,10268893316),(154,100615582834820),(155,62125561421832),(156,972861642084778119),(159,2039848),(163,7896071222853985009728),(164,563012082741289047),(168,74357424381469331945603206),(171,14228095063),(178,72846303851792363150254120),(183,14295408692),(184,959372833569530001),(186,981903480318443653),(187,4612194980714175127593),(189,67077793390671),(190,5192920853160968421675876430094376),(191,508962289740341333),(194,100059585093652),(195,8855405545856218964021),(198,1031442526463213702),(199,1360485669730347099899032106072221965416079364),(202,117110606012550),(203,139100905013300),(204,52232909922324),(205,4612194986215491715130),(208,563009331411722260),(209,1031448024693006549),(210,1013428127551135879),(216,8486515702584237621398),(217,4612122919274463789081),(218,16979255381),(224,327704),(228,68726389661775),(231,127005875388551),(241,215419098289421144135301373970),(246,463922444504342535),(250,109408789782566),(252,125905154768936),(253,125905155432488),(254,95118829854772),(256,125905155432500),(258,563012082741207105),(259,1026915284114505769),(260,2535437389880744603344391999913988),(262,4612118413475276505148),(263,309519165554809381203818651673),(267,722987208043732522256977526788),(269,508929300297359377),(270,19647258416741541493243910),(271,62129319927895),(278,463926289104052231),(280,819750800901324841),(281,3209981193195998093317),(282,1116998272918396969),(283,8855504596463134941306),(285,8389378095),(288,8449590688689537269908),(290,596756922851213214126017257513),(291,16617074100696583481937785751116873732),(295,1085491219684401305),(296,20771459301727517779307730661254832149),(298,220455974060076),(299,8275532637153721468358926623408172),(300,309501634506904309066553769988),(304,562985691106353184),(305,37782732207523507789537300),(306,563003284097769497),(310,16643711061),(311,68727664771117),(312,6752071343057886617641),(313,247720521641435143),(314,1013428677307007126),(315,16711606324),(317,1085491219684565056),(318,53332421566486),(319,2535538911240536488067275751071752),(320,1040455223410696345),(322,982941922646356913473246666773),(324,74357830281905344559308966),(326,309511305987302251089151295506),(329,309518863507853457226652549166),(331,7121280979299557638160),(332,1013428125940678801),(333,16711024704),(335,684615321202122776),(337,8486470664381356843061),(338,3624304664),(341,123709488275508),(342,9298127403626053509173),(344,68723436593188),(346,8113946876472705786342697473826834),(347,626470506440724837014913581108),(350,12952993904),(354,869298637636034585),(355,68726255165485),(356,119688157651861513295216716),(357,8486502191233452212265),(358,72846340961463739788476456),(361,954846692007141400),(362,132504104607784),(363,12952436776),(364,106115355779217),(365,132504104681649),(366,37782474043189465130164277),(368,132506789388328),(369,1085491219550183577),(370,123315045836211887536816206),(371,14363033724),(372,16980295765),(376,1031422182813761588),(377,2535603291679657116643798167175212),(378,55528894357545),(379,12281348136),(380,12282388532),(381,12550823988),(383,132506789404712),(385,999917328870719671),(387,1085494519158644788),(388,1842001386330562566),(390,51682885181459),(396,288262265613172780),(397,34156250072199343877750792),(398,12684795956),(400,846774597487591476),(406,562980193548214313),(412,12282175540),(413,35187862077464),(417,12282175528),(420,222109737869365),(421,139102583955577),(423,4612231016112089391159),(425,16711360564),(426,12953264168),(427,16710533160),(432,1116992773346992169),(433,1116998272919207977),(437,391835709717291015),(439,963886880704634934),(440,12953509940),(441,37783101092859337825787910),(442,1117024664621449257),(443,563003284970283025),(445,120411020501140),(446,563017031214342189),(447,123709488275639),(454,97926681120450758465191940),(458,1139534415212847257),(459,12953559214),(462,139100906020916),(463,53332153065504),(467,140752589619415),(469,16980090932),(470,9335174023513430990996),(471,140754468945972),(474,4611978782643293855769),(492,1130522268155822230),(501,563000535318700052),(504,68723436593172),(505,8707709976289488437393),(507,1819522973296697361),(522,224306412503116),(523,16710557720),(524,9335174023513430991036),(530,563017030140936269),(536,58033752512737373753475097),(538,74961665921339463050657940),(539,47834259382294),(546,8389271631),(548,37783064393050166793789465),(550,76473708756679523212722364),(558,8449590689239293116622),(559,1013427024415604872),(561,1139528367697559616),(563,12685000756),(574,1139540462594072628),(579,238718269719232517),(583,16710631476),(586,123627312153226566145671193),(588,7583957039),(593,67076719501344),(595,463918594066292761),(596,14363033721),(600,1260143205871384449953050324392270384251158534),(602,118206493655092),(610,118761551708212),(613,14429610036),(618,15053106167432971141196),(622,20771479616322655425964912011175411718),(624,118211795779636),(625,13826097307),(628,574473395282612384192801513524),(632,9076770979996205965462),(633,14942277077601376845828),(646,8412674679793524146228),(650,9445872479810115239988),(657,16711688304),(658,1026875694246166568),(659,6107619350),(660,140754468642868),(662,1013416029366419508),(691,309519165554809374606010613785),(697,1139543212245655604),(711,68723033874452),(720,10000318516),(721,55529901105197),(722,302088200883787143912926838834),(723,127008962437172),(728,9076816018191838306356),(731,3800475183379724541977),(738,68723168157741),(741,2535581003922877761965156278419502),(751,2535603291981335092664600063549460),(756,65289853135170858824146985),(759,46733271146501),(768,2029380561430840123417),(776,2029380561430772858886),(782,563017030140862524),(785,238718270792998917),(786,255032272667689634925119684612),(790,309521885637935053062493675574),(795,68727060938860),(802,8486502191785355509910),(806,88859811120687052333850660),(809,8560329642743888797721),(814,8322211925),(816,463926289976598566),(817,51682885427219),(823,37783064348007571302817812),(825,33853944789828779494457388),(834,3542202753600629358668),(843,216195324518277127),(844,60479649800214),(851,37782732347149391365619756),(857,3154452488),(858,1026875694917255192),(861,463924093771784199),(866,3726535061606871801861),(869,20771134768315858466097421907279626286),(875,35738087759892),(876,1117010369560707136),(878,68726725288027),(879,9445872508951535780027),(892,53882311630898),(894,846764700607750196),(903,216055242866692),(906,213858904293420),(907,222652312633348),(916,418881500093194260),(917,14646962521644095184916),(918,423386199433338905),(920,2535578529251208416403032958664724),(921,15089684372816524361732),(922,3318031),(924,22542538678277),(925,7584186415),(930,309515234996215998633901981700),(932,3320765255823988736044),(933,3350807),(936,999917325514842247),(941,37783101318059662709833774),(942,3318049),(943,3350817),(945,3219749),(946,3252517),(947,846774597219033140),(948,819690320177823768),(949,41211057896759131286836115241543286916),(951,3252519),(952,563017030409134125),(953,247604632505741808273891450901),(954,125908511531141),(956,14646976032994075500562),(957,30240126844950),(959,222105241501740),(960,224854020571180),(963,1819489987478298665),(966,1002760449472315026431040233493),(967,3320792278522472734724),(968,9298267022916855414939),(976,463901001746030614),(983,3252549),(984,123709488152729),(985,3318085),(989,3252551),(990,3318087),(994,217709342736460),(995,14647120165776485146642),(996,14757823148216879308818),(999,4612194980714175078420),(1002,123709353918617),(1004,224307217989731),(1010,382828509992763397),(1012,3318109),(1019,18135842856281024290144260),(1022,68727060684848),(1028,29017724939481407440912404),(1034,1108005919353659542),(1035,250093509938992619872183500836),(1038,508963389050380329),(1066,9076811514592278274198),(1075,1031443076219510932),(1078,3800466176180469702681),(1080,1040453574210543748),(1083,1085491219684565185),(1142,51682885672982),(1144,8523368657785120546951),(1146,382838957366747161),(1149,37782363340203724858834988),(1151,508929300431577105),(1152,9445872508949119860896),(1154,51682885394454),(1165,210474894029341685010047090692),(1169,33538796060716),(1170,119307280056406),(1172,8389509214),(1173,68725785616399),(1174,463926290647785513),(1180,30240126828564),(1182,9150274193224595308596),(1183,1153060609002873020),(1191,508960090381033489),(1192,15089679859869974413318),(1197,1031446924644491461),(1204,32989040254996),(1205,117108257235078),(1206,8389361724),(1207,8389492796),(1208,562985690569449504),(1213,68726255534125),(1214,53332153090118),(1217,33854018585810625662386222),(1219,120409141018772),(1220,247727118711201797),(1223,55531578957860),(1227,32989040255012),(1229,454889953395154949),(1230,37782510954695309593600053),(1234,68725987008559),(1237,14295687315),(1243,8389492828),(1244,54431530385428),(1247,1040432131183100036),(1248,33854018585804027250196524),(1251,2271904728826406152428330198351913),(1252,499947391085232153),(1253,436896997308817433),(1255,1491009),(1256,1573046),(1257,68727664648261),(1261,1572919),(1265,217707194990636),(1267,218254266122244),(1269,9445602263833211363488),(1270,117106310848599),(1277,436871705521209361),(1279,25389360857959355314749446),(1288,1026937271394009175),(1290,382836208453320729),(1297,125908578640005),(1305,8523368657784918974599),(1310,12953559092),(1323,8302007728900203405472),(1327,4612194980714644938793),(1331,68725651234869),(1338,79167588868105),(1339,1819522976518250549),(1349,1080932088410931287),(1353,1080990368634101844),(1354,9445818456959444689089),(1358,8892371100950437871782),(1365,118209782366374),(1366,131951059410985),(1375,508942496047636512),(1380,382843355748802580),(1382,1787959290313760772),(1384,508963389520142377),(1399,68727060865084),(1400,12953264180),(1401,30830818381368988665061396),(1402,972895723387936791),(1407,4575067281746565644332),(1408,3099287203109908037636),(1409,16980336855),(1411,4501460462632102674469),(1418,382828510462550021),(1420,1153054008711544977),(1428,37936372719621),(1432,14967038156),(1434,2361457992901419450412),(1447,3542180230654153293840),(1452,222657614962764),(1455,217709812637772),(1457,88255274414892394825711620),(1461,4132476041012858945552),(1467,1992482575181888716818),(1469,68726255427661),(1480,59380540940356),(1483,2515249074903823188992562502352900),(1484,923341288442593425),(1500,563017030878896181),(1501,33853944789819433645621292),(1504,68727060881502),(1510,9335178527112588542140),(1514,508966138030718993),(1521,100615448576132),(1526,62128715882575),(1528,118761685950660),(1532,4612194980714980483113),(1538,1013423727357198486),(1541,30829748465705265861550086),(1554,9076798002144061571207),(1560,9335137996365948010660),(1565,508960090515251217),(1566,14430150809),(1567,140754468626620),(1569,999912927468372103),(1570,1130525566757953671),(1574,14497259667),(1586,382836208453361669),(1595,148439304364038),(1616,436871705521192977),(1622,68726859505751),(1636,436899747228819481),(1646,83572547723273),(1648,15053092659383337893938),(1649,454892702778163205),(1654,47833453633555),(1656,391843405828882440),(1659,508960090515578897),(1660,139104396026049),(1667,423386197419933721),(1670,9445818456959444689056),(1674,307043285955912527111399260236),(1677,7382720599),(1679,3505273228957730586668),(1683,53332622811168),(1686,1040432131183337622),(1696,999917878961954963),(1700,37782363340203725060235317),(1701,67077793480783),(1705,8744770122914773704864),(1708,9076870068535266394247),(1709,252566971723193293342576549927),(1720,103913848496181),(1722,16711688244),(1726,55531914371117),(1734,68726725238869),(1747,67077122302031),(1751,382819713698390024),(1753,454917444138770437),(1760,563017030879060045),(1768,68726724976693),(1773,30829748429675369062522886),(1774,563017031214809165),(1776,27112513580),(1785,6913015855),(1788,391835709247488007),(1811,68725315878991),(1818,8389255239),(1824,436900846203306001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x105408e853112d9 0x12c07a830913ce 0x99418684250222 0x1aec6d389a50a9e) (w 0x14e426a401f8d62 0x3400f801680a7 0xf04017400d8036 0xbe05d80178b1e)) (q (w 0x6c01789890175 0x31dc18d89b6805f 0x1f2420985171252 0x1d7434081b70f8e) (w 0x5400c87d90e6a 0x278c12a80030002 0x5c67187810efe 0x1ac417589390782))) (q (q (w 0x742ef83f10b1e 0x2ec3588969002e 0x76017800d0036 0x111405e844f1255) (w 0xb0c15a866f1a92 0x1d743c18681036e 0x5400c88130fb2 0x278c38a82550006)) (q (w 0x5c67187810efe 0xbac4b489390782 0x2ec1f8858f0d62 0x3400d802f003a) (w 0x5613d88a28007 0x2244524017914a 0x22b400b88a68033 0x3e40068018803b)))) (q (q (q (w 0xff2001c00301da 0x1ef419585c31c6a 0x1d141a48001090e 0x7c2000c2eb0782) (w 0xc543b1874b0166 0xff433e87b90f7e 0x12c71a803f1be6 0x17dc2c7800104c6)) (q (w 0x229a000c6290c6e 0x1c041ed4019802a 0x229c448802f85aa 0x278c1c0872b0352) (w 0xfc42c783c111ea 0x445688a50032 0xf0431240018176 0x1ac41be80bb05d6))) (q (q (w 0x3400080ef01ea 0x3e400e80030036 0x3400d80030002 0xe57980ba8003) (w 0x6644880af10fd 0x2ec00480b901a9 0x6c000800301ea 0x1c040be802e8007)) (q (w 0x229c455889105fe 0x376c01e81610352 0x17141df83c10ef6 0x229a00ec6c3024e) (w 0x22b400e802f8032 0x4006801b0006 0x121c0c740038012 0x16dc1e085c5077e))))) (q (q (q (q (w 0x7635882eb024e 0x135c33e8487042d 0xc243c082631be6 0x1f1420a83730eca) (w 0x18dc6ee812b0bee 0x87c3148bc106fa 0xf600e81c90d62 0xfe4e986031721)) (q (w 0xf400e802f0011 0x3400d80010006 0xe18482e48003 0x149c26c812507fd) (w 0x762098553093e 0x14f407c85ef048d 0x17f43de87e9003a 0x2bbc4b78a7706fa))) (q (q (w 0xe2c35883bd12da 0x7ec5f1403d840a 0xb1c0b282cd1152 0xfdc6f0882504be) (w 0x228c17f878d1356 0xf445588ad10fe 0x25b44b7842b0776 0x17e00480050716)) (q (w 0x1efc3f5801d0a79 0x17c36b858f0f02 0x25bc21583bd000a 0x4004838b12da) (w 0x378202fc01b001a 0x1e34293815504c2 0x25bc21581c9041a 0x24002838b12da)))) (q (q (q (w 0x154c0f687f680cf 0xc5c5dd81ef0e92 0x7241de86d70b1e 0xe2c4b6896f0856) (w 0x3402f803d00ce 0x229201ec01b0002 0xf407c80ed010e 0x91a02fc00d114e)) (q (w 0x2b2418b859b077a 0xe2c2f7858f0342 0x228c1bf818480cf 0xf4033838b114a) (w 0x229c00d800100be 0xed40554001801a 0x1a8c1b0400d914a 0x68c626800f184a))) (q (q (w 0x22b401488a91446 0x13dc252800d002e 0x435284b3114a 0x1ff2006c01b0012) (w 0x79c39888fb0576 0x163c36b8317077a 0xe2c07c83eb0a76 0xf6142811c802f)) (q (w 0x17e10482390c01 0x1ff44948ddd1011 0xbc18c82a70c62 0x241f8858f0d62) (w 0xf0402f8a14805f 0xbc07c858f18ca 0x3445180f9002e 0x3600d80010ad2)))))) (q (q (q (q (q (w 0xbbc06e82630b49 0x1eec4f3815d07fa 0x37742a58b5f0ade 0x126403480651252) (w 0x163c18c86b30c62 0x1ac40bd87cf07e2 0x297c0bb80ce802f 0xf2017c6b106fa)) (q (w 0x24e2009c013077e 0x188c2e283c100be 0xac418c403d85d6 0x17e0f382f5058e) (w 0x9412080ed0095 0xb2c2a385650ac6 0x17c45482451156 0x224443f81bd115a))) (q (q (w 0x137401c818c804b 0xc645338dd10a62 0xe6358817b06fa 0xe5c53a80c107b5) (w 0x3bc01c8283026e 0xbc00b87031152 0x53c4d580250c8e 0x229436186a510fe)) (q (w 0x229c1328891037a 0x4c01e40178012 0x23a009c3c10b8a 0x22944538013002e) (w 0x36000801b001a 0x12c00bc38b0439 0x96358837d1bf2 0x15540358ddd169d)))) (q (q (q (w 0x8ec09b86310932 0xfc400b809b004a 0x96358837d1bf2 0x5e6fc858f002d) (w 0x19fc2938e270419 0xbe04c806302aa 0x263c6a5809b0d95 0x17dc06983870616)) (q (w 0x2fe452f81e702ee 0x241be80050ad2 0x56c13f40398d62 0x389a01ec38b157e) (w 0x1be202fc55517da 0xb742fe821f00ae 0x15a41768a671ba2 0x15e004805f000a))) (q (q (w 0x2402180170031 0x10ac3c6802e802f 0x25b45dc83bd04a2 0xd8200cc6b10716) (w 0x5c00c8891015e 0x2400285690d4a 0x5e00d8001001a 0x662b480430049)) (q (w 0xdac187821b036d 0x1d6c3ac89e712de 0x1ac41be871513c6 0xf407780f500be) (w 0x18c40328002804b 0x15c04d8025026e 0x17c358837d0072 0x962001c569007a))))) (q (q (q (q (w 0xbac09481270c22 0x6407a80ef0006 0x6c000800d002e 0x260c3dd801c8007) (w 0x7c03084250592 0x1ac44d28cad0a9e 0x209416c80a2802f 0xc6461d870306ce)) (q (w 0x5c323837d0ace 0x224443f81bd0096 0x7c02280131156 0xc45389a50a9e) (w 0x2435286b1001a 0x20fc000801b0d86 0x1e8457a812c8003 0xd0c0004003903a))) (q (q (w 0x4e1aa8000801b 0x2242006c00d10fd 0xeec00640138026 0x7140d8400d8026) (w 0x1a9411a4013827a 0x4e200bc009001a 0x50c0a8804d021e 0x3a00cc0010d46)) (q (w 0x23c440a89ab02ea 0x50c25284f10032 0x23c00b86a30002 0x13ec0474019914e) (w 0x6449280190002 0x1c1200cc4d10002 0x160c2c0841d090a 0x13fc00486a514ae)))) (q (q (q (w 0x6e2af80010f62 0x50c351885503a2 0x3ca00ec00109fe 0x841d380230db6) (w 0x1446a0800f003a 0x2435287b10abe 0x13fc00b814302d6 0x76000801903a2)) (q (w 0x354c0c186e30035 0x154622841d033e 0x5043d8855f0202 0x40c086800f034a) (w 0x6427f81d1003a 0xc00640198002 0x35c448040038c52 0x1bdc00081c30992))) (q (q (w 0x6e00c84a51162 0x4f415681b111a9 0x7600c80010386 0x74000813d00e1) (w 0x235200dc0190036 0x427d84ff055a 0x409e801b00e2 0x107c5dd401b8032)) (q (w 0x158c029841d136e 0xefc32287810aca 0xf04196892d1b4e 0x70c09e86b1001a) (w 0x22ac00ec0190002 0x158c22e88cc803f 0x24b4322855f0aca 0x40e1813d001a))))))) (q (q (q (q (q (q (w 0x8e00f84a50032 0x7c0118877119d 0xa8a00fc6470032 0x107c12b4025803a) (w 0x157c5988929116a 0xefc32287810a8e 0x341e0832d125a 0x6400081c3027a)) (q (w 0xbc12788ce805f 0x64000801f004a 0x23c492401f8c8e 0x400f84fb004b) (w 0x2fc200dc01b09a2 0x234420e818707ce 0x19141ca85650ac6 0x24b400188d911ca))) (q (q (w 0x40e1813d001a 0x30f4151401f8032 0x7c4708395119e 0x6e00d80190002) (w 0xc00e8023005d 0x92001c01b1156 0xc00084fb09a2 0x5c403f400390fe)) (q (w 0x13c40b58175001e 0x25ac09e81c3102a 0x427d84a51466 0xc34f800d0032) (w 0xc14088a7011e 0x2001c0190002 0xe0018019067e 0x78c4cb80ff1271)))) (q (q (q (w 0x4a42a783bf0cc6 0xf04175800102a6 0x12cc1e288a5001a 0x2400180330006) (w 0xec4584019802e 0x640048003078a 0x25440294019802e 0x24144be8e27008e)) (q (w 0x66c031867f05de 0x25bc21283b70a62 0x1ac4656854f12da 0x340008153134a) (w 0xc452401b8716 0x137c71a899c8007 0x279c39c832b04fa 0xefc33189e3051a))) (q (q (w 0x4a419683c10a9e 0x76001800d05d6 0x229c00082e31159 0x9d420e401f803a) (w 0x219c1f6837b0266 0x76c454810f0faa 0x141400680290a0a 0x7400f8001114e)) (q (w 0x5e43f80170032 0x5c00cc0810005 0x2e6420e40178012 0x27b4001401d930e) (w 0x6c453401f8012 0x7c00180170646 0x117c02783328007 0x4d400786870d2a))))) (q (q (q (q (w 0x1f5462683ed0992 0xc2828017021e 0x14142f488a90002 0xc00f800d0002) (w 0x407d80168007 0x6400440018006 0xd2c45840018002 0x14a2004cc3d0007)) (q (w 0x1b8a006c5690e12 0x22ba00bc0010756 0x9da00cc00106a6 0x7e43f801b8002) (w 0x16c2004c0090031 0x31412040238002 0x40a785a700f2 0xa600082d6804b))) (q (q (w 0x451e809f07b5 0x30c43458016805f 0x7e401cc60d05c2 0xb5c448403b8002) (w 0xbda01ec0010776 0xf1400640438002 0xaac44240458002 0x11600086a5008a)) (q (w 0x10c02282d710f9 0x4458803d0076 0x1164588007114a 0xeac26286950641) (w 0x20fa025c00102de 0xf141b1404d8012 0x2242027c3230d4a 0xc2028c04f19f2)))) (q (q (q (w 0x5bc27083210d12 0xea4000810b1606 0x740a6806c80a7 0x40b784cb031a) (w 0x77c10d8825038e 0x22b444883a900a6 0x240268051009e 0x12d2022c0451162)) (q (w 0xfb44ad830300b2 0x417c86a3094a 0x21fc000804f89c2 0xd8a001c003008a) (w 0xe447140458646 0xe609f800103f2 0x32028c0010a51 0x22c409f80390c8e))) (q (q (w 0x416b80010006 0x3415588d2801b 0x360008003027e 0x2600680090089) (w 0xc004804f1119 0x13e426240098002 0x2600084a50012 0x41e280b50a51)) (q (w 0xe00188ae801b 0x2600080091aea 0x106201cc00108f9 0x13e00083ad063a) (w 0x14e00083570005 0x156000839d0dbd 0x22ac000886d0235 0x14c02788a70016)))))) (q (q (q (q (q (w 0xc00488a5009a 0x139c62140039162 0x1324120895b001e 0x129427087750062) (w 0x40b789870996 0xc6578883e8013 0x5bc017404d8002 0xa5a017c0010e02)) (q (w 0x1d6c150817317aa 0x6f429883db0316 0xefc07e816f147a 0x15a44d2817b0e06) (w 0x212c1e286b10d86 0xd3a027c00115e2 0x28f400e40538c52 0x1344ed40578002))) (q (q (w 0x49c045844880b3 0x229c15588a480c3 0x6f400440638002 0x22944488001147a) (w 0x190412e40098776 0x5cc202808d08d2 0x6442b08481014a 0x28f402b852d032a)) (q (w 0x15e00081dd02de 0x229c017c1cb005d 0xc45688910892 0x10946ad4067894e) (w 0x1a644e5854f1392 0xc32037c6b1024e 0x8cc6788b010dd6 0x27245568a750426)))) (q (q (q (w 0x229c448834f00ae 0x1bc32384b31156 0x49c293806700be 0xf40008003094e) (w 0x2602c80090776 0x22ba02bc00113fd 0x415240098012 0x17e000833880b3)) (q (w 0x2402c4067907e 0x26004887e80b3 0x946d383771049 0x22ac03188910d62) (w 0xdc42d38003114a 0x2d62012c00102de 0x2f041388de11bba 0x22ac03188910c52))) (q (q (w 0xdc42d380030d62 0x10c01288ad0002 0xedc04a40258012 0x25c42d388ab195a) (w 0x10c0128003005a 0x1c600080590012 0x102400e808300b9 0x97460282290152)) (q (w 0x6fc0b7818b02e6 0x25ba00ec0010296 0x3a02ec96d0ce6 0x1741c08767003a) (w 0xef41db89ab037e 0x13442d381530b26 0x25c40b782f905e2 0x229c0008003005a))))) (q (q (q (q (w 0x814456401d8c8e 0x169c038801d1156 0x9402c80090086 0xdc444880010006) (w 0x35d2001c0010012 0x123c00140098002 0xa00ec001139e 0xe000801d04ee)) (q (w 0x228a00ec4e9136d 0x7430e40258006 0x40188890803b 0x457888908063) (w 0x17641f89cf00b3 0x20742a8856b1a29 0x34438740718c52 0xff425e87b90e72))) (q (q (w 0x16fc2a880470cf6 0x85440e8105025a 0x15943b540478c52 0x1a0c30c8115083a) (w 0xebc2268c3f0a2a 0xc2658b030756 0xb5c45040738002 0x14dc01dc03b0002)) (q (w 0x7203ac9cf004a 0x1d401d80010d62 0x273c01281f905c2 0x2d7c720401d8002) (w 0x27ec6508acd172e 0x14dc458403b84e6 0x24fc37b836280eb 0x940a98075032e)))) (q (q (q (w 0x400e805d139e 0x1de1378922803b 0x9445886b10c3a 0x274200ec001003a) (w 0x7643f801d19f2 0x144c03683d91799 0xc581814d080e 0x6f408386fd001e)) (q (w 0xea036c0010752 0x1dc4b6403b962a 0x9403a88b10d62 0x1c2403940758002) (w 0xb5c039c00308c6 0x40fc81530ad2 0x1a0c598876a80ef 0x30fc30c82010996))) (q (q (w 0x1c2422680730dc2 0x40cb800308c6 0x14bc0d6803a80e7 0x1b4412403b8a6a) (w 0xec452806d9156 0x1c40da81530ad2 0x164c29786c30a6a 0x15a40a98073115a)) (q (w 0x11c03688908077 0x253c0da81530ad2 0x7403b803b115a 0x1d402e8025139e) (w 0x21fc012807505d2 0xee0008a3c803b 0x74023c0091121 0xeec449401d939e)))))))) (q (q (q (q (q (q (q (w 0xc4208af100bb 0xadc173406d8002 0x1bd402a825d0c7a 0x418380031162) (w 0x1c600081fc80ab 0xc82039c00106e1 0x40b740758002 0x1e600082f880ef)) (q (w 0x7ca03dc00105f5 0x4100407f8002 0x20e00083aa8103 0x24f2043c0010675) (w 0x423340898002 0x23600084ca8117 0x1432047c0010ef1 0x45bb40958002))) (q (q (w 0x26e0008afe8133 0x149201bc001006d 0x42b9409d8002 0x2860008b62813f) (w 0x2cd2051c0010b41 0x415540a58002 0x25e0008096814f 0x382054c0011245)) (q (w 0x40d940ab8002 0x2c600080fc815f 0x452059c001060d 0x437e40b58002) (w 0x2e60008af0816f 0xb205dc001020d 0x435a402d8002 0x2fe0008768817b)))) (q (q (q (w 0x1dca060c0010ecd 0x410740c38002 0x3161dd889c8003 0x3ac1dd80291079) (w 0x33600e88a6818f 0x4e27f85b50025 0x6435283bb0db1 0x33400980030172)) (q (w 0x337415082428027 0x75c01d8b1907b6 0x4c41f40cf8e02 0x15602a88aa8027) (w 0x205443880810191 0x176427f813d0abe 0xeec44d869f0226 0x229406680b90026))) (q (q (w 0x1e42040c06d000a 0x3040c5800f01d2 0x101c12e808b00f6 0x2cc2c88a9d0512) (w 0x6203dc69f0bb2 0x27ac11840198102 0x1072040c5cf1ab2 0x9742a380231a1a)) (q (w 0x204313863d1252 0x1c0434f81d70076 0x44c1dd883d010e 0x176442680051086) (w 0x212400585910166 0x4c03680550032 0x2e40624013819a 0x12f2009c0131096))))) (q (q (q (q (w 0x27c45840198e52 0x101c05a800e8047 0x12a202aca9d00f6 0x194050406d8006) (w 0x20604f88a080f7 0x33404080911161 0x33c44840818776 0x54c1dd80cd042a)) (q (w 0x15204fc013007a 0x1b0c04680cf0416 0x27c44888ab0396 0xeec01e81530102) (w 0x1b62009c013019a 0x1b415e80030536 0x4e45683bb0026 0x14ec29986850525))) (q (q (w 0x4e009887e80ab 0x111c33d80190d09 0x207409685bf0332 0x85408280c30c52) (w 0x33404889da8033 0x9c45840819162 0x24608f8dae804f 0x85431481f50f61)) (q (w 0x22aa04fc0b91136 0x164c451883f0032 0x27c268801d0006 0x4c066803d0776) (w 0x8dc05584e28033 0x1004051800f0056 0xec0468591080e 0x246c670401d8396)))) (q (q (q (w 0x189c31b85ff0f02 0xcac19285d70fca 0xefc2da86b10416 0x1d44007402b8782) (w 0xac47f8825016e 0x1ac401d808d003a 0x72c2af869f0b22 0xc45180b9107e)) (q (w 0x22442c9803d0102 0x4c32380cd0032 0x22ba001c06d0776 0x21fc00183bb008e) (w 0xa009c0430007 0xe3200cc83f00be 0x13cc38b8535093a 0x1ea00ec7b301e2))) (q (q (w 0x1e1c4f1801d0eca 0x940098593055e 0x99c00e8de08057 0xf3c121823f00ca) (w 0xedc555820b0056 0x2c541de80790b26 0x4c001802d004a 0x26a00ec8a70032)) (q (w 0x8c456402b876e 0x99c015401d803a 0x8e555820b047e 0xb403c83cf077a) (w 0x7400982bb0006 0x127429d838c803b 0x164c078871709e6 0xac1e386968057)))))) (q (q (q (q (q (w 0x1d9403f87af0efe 0x164c1798b1513c6 0xef41db89710d62 0xc01680250032) (w 0x1a5c015403b8026 0x1ebc03f803b0576 0x2c544f1877f0eca 0x644b883b7077a)) (q (w 0xc012802d0b26 0x9b4452801d0026 0x4e001801b004a 0x6644980b91081) (w 0x76039805f1079 0xc03980131121 0x252009c8a90007 0x10a012c0030106))) (q (q (w 0x27440018067006e 0x144458402b914e 0x36c58384be8077 0x3c44f3815d093a) (w 0xf6121823f00ca 0x81a023c0290055 0xdc0264035806a 0x229c02380030056)) (q (w 0xde039887e8057 0x1ac44b6826f0151 0x23fc0488732808f 0x1d7c24a81b700d6) (w 0x36ca026c4150f8a 0x221a028c3e11372 0xeec44c406580e6 0xeec0a340678006)))) (q (q (q (w 0x227a035c65d09a2 0x184035406d8776 0x1ae01580c700da 0x1b626880430065) (w 0x1ac03680431119 0x14c45b5406b8056 0x128c664857906ee 0xac2a781af084a)) (q (w 0x1ac0e088910d62 0x23b4449406b827e 0xac2a781270776 0x1854103406d882e) (w 0x133c30a803480f7 0xd600180390096 0x5c03a80c100f5 0x20c012868d0d2a))) (q (q (w 0x22447181b90006 0x213401580070cba 0xac03588b1000e 0x960a98044802f) (w 0x13642dd86610131 0x153c24f8d1b0df2 0x197402040398b1a 0x1b144f34041835e)) (q (w 0x346c01c82c91382 0x332469380410d6e 0xdac18683b7073e 0x6bc2a788dd077a) (w 0x144401a40398006 0x54c268803900ee 0x1c45040358056 0x1c4714041913e))))) (q (q (q (q (w 0x940208039006a 0x55c035802b002e 0x25c406540178056 0x153c3588425134a) (w 0x94016887e804b 0x1ac448802b0776 0x6c4e74017802e 0x213200bc891002e)) (q (w 0x1c0064025853e 0x36019888c800f 0x1c458403380e6 0x1c54588e2800f) (w 0x5a003c02b002e 0xa444e340358052 0x389c24b84348073 0x2c421285310072))) (q (q (w 0x2f4494829100ee 0x2e41e2854f09a2 0x1c358802b002e 0xac0308003006a) (w 0x1e00b8037000e 0xaa01ac0731119 0x213201bc00702ae 0xdba01cc0b905a6)) (q (w 0x18401a84d10022 0xac00380370072 0xc0324007802e 0x5c29180068023) (w 0x191c384803a800f 0x197402e8017800e 0x24c46e40358056 0x26fa01bc00311b6)))) (q (q (q (w 0x2a4c0dd80bb0182 0x10c55f83810092 0x22c40168cf7104e 0x3403c80171126) (w 0x153c268865d006a 0x3600386470056 0x25bc33d8d7d0151 0x49c44c85f709b6)) (q (w 0xac2a780c70776 0x5e001800d000e 0x352c57786dd0c59 0xd62fb86b10a9e) (w 0x5c01a80030139 0x5e00680070056 0xacc2d18b290f1d 0x352c05485310a72))) (q (q (w 0x17dc358896f136e 0x5c00684b300ce 0x17c4434039800e 0xee01a8003108e) (w 0xd400180011131 0xac00b80390076 0x19a000c00d000e 0x236a00bc05d02fe)) (q (w 0xe601a80031422 0xac0068001002e 0x25c4584001800e 0xc00080070c8e) (w 0x2c0a488aa801b 0xac0038001001a 0x340368000801b 0xa4000c001003e))))))) (q (q (q (q (q (q (w 0x272c0bd84b0801b 0x19ec24f84a10d32 0x84c14583bf0cee 0x134401b8d0709b6) (w 0x2e4012854f024e 0xac000800d000e 0x401584d10066 0x2fa00bc0010012)) (q (w 0xf143238073009e 0x14c4317806e803f 0x153c46d80af069e 0x212012c00310da) (w 0x26dc6a5867b12f6 0x17dc358854f09b6 0x49c00683bf004a 0x1c0008017003e))) (q (q (w 0xd4008400d8056 0x4003802b001a 0x360008009002e 0xf1405e817f1081) (w 0x22da008c0030172 0x228a00fc0030e5a 0xe42a7801f02fe 0x400680170022)) (q (w 0x235a000c02b000e 0x22e2008c0030292 0x442a7817f1782 0x3400b80010016) (w 0x6453802b000e 0x266c340849f102d 0x1e38b808f03d2 0x1284676843707fd)))) (q (q (q (w 0x21fa006c36b0242 0x4641f83bb00be 0x22c200bc83f00b2 0x220200fc0010042) (w 0x21fa010c001014e 0x13ca012c3bb0086 0x2dec11686a70a66 0x841bf88a28057)) (q (w 0x1c41f940218002 0x34b414c800f0116 0x22ac412808d039e 0xae41e3896f0bea) (w 0x2aac105803d0542 0x1dfc4f1802b029e 0xb41db83bd162a 0x94010887f00f2))) (q (q (w 0x4c00b80010ee2 0x3e00f86b10776 0x1ac401f83bf0d4d 0x52010c58d12f6) (w 0xb6a00ac001001e 0x2a541ed841d0232 0x1c040e5855f058a 0xf0402a843f1122)) (q (w 0x15a402385330042 0x5400980170002 0x1f200ac00f003e 0x22b44528015001e) (w 0x3e00080e3115e 0x229200ac6031b81 0x2242007c8ad001e 0x22c200bc029004a))))) (q (q (q (q (w 0x86007801f80b6 0x72468f830d000d 0x1ac4009858d007e 0x1e3bf89e3001e) (w 0x279c034805702c5 0x278c60587bf001a 0x14006c36b0f02 0xdac1de83b7000e)) (q (w 0x4c3588771005a 0x252003c3bb001e 0x1c43f402b8d2a 0x5c01080110776) (w 0x460178890800f 0x30403a8279040d 0x460088000802f 0xc03b80170321))) (q (q (w 0x1c00888a2802f 0x1e457800f000a 0x1a007c9cf0536 0x1e456800f0036) (w 0xaec1de8023157d 0xb403c80070086 0x18c451400f939e 0xef400980ad0023)) (q (w 0x1ff41e78271070a 0x42b480250576 0x3c4e7802d000e 0x86448800f914a) (w 0x42b4800f004d 0x8601480208047 0x142013c00f0061 0x546c6804d01ee)))) (q (q (q (w 0x352c00780010ad2 0x1c01186b10bee 0x9c00085690022 0x4643f80210026) (w 0x2242009cad1000d 0x3e008800f00e6 0x3a008c02b002d 0x1dc03a4015803e)) (q (w 0x19340ef805f1082 0x8144f1800d0ede 0xf3c1c08385077a 0xb401282bb04e2) (w 0x1c4e7832300f2 0x3600a800f000a 0xc00680291131 0x2944e985a2803f))) (q (q (w 0x400285690b96 0x17dc358873b1a96 0xda4003800f002a 0x25bc00681270a4e) (w 0x3c00a80070bee 0x84014887c8043 0x7e006801f010e 0xd3c46b83750ca5)) (q (w 0x191c05e888700a6 0x1c00f800d0d4a 0x8e0018015001e 0x1400c81bf0021) (w 0x2bbc1c0800f0002 0x840018007002a 0x16006801f0046 0x21f41b781d70021)))))) (q (q (q (w 0x8c5778381000a 0x13440038001003e 0xc0068015001e 0x340398898800b) (w 0x12008c003000a 0x77c21840198086 0x1dc00b807503aa 0x1e4003800100e6)) (q (w 0x403986d88003 0x3435284d1003a 0x445778381000a 0x1c00a800f0032) (w 0x227a002c8af0003 0x4fc4e780010052 0x2264009889a800f 0x140058007139e))) (q (w 0xe00280090006 0xc446800910f9 0x12000c001139e 0x10036) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h31 h36 h44 h52 h58 h59 h63 h64 h78 h92 h100 h110 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,Z1808,Z2769⟩,⟨⟨(R Z191 u100 100),Z4054,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1128,Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z484 u14 14),(R u121 Z1277 121),Z2259,Z3310⟩,⟨(R u78 Z702 78),Z1500,(R Z2483 u110 110),Z3525⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3902,(R Z61 u130 130),(R Z61 u130 130)⟩,Z968,(R u37 Z1906 37),(R Z2802 u117 117)⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,Z1182,(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨Z516,(R Z1339 u122 122),(R Z2299 u173 173),Z3352⟩,⟨(R (R u79 Z773 79) u95 95),(R u78 Z1538 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2851⟩,⟨⟨Z382,Z4124,Z382,Z382⟩,Z1203,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3155 u117 117) u127 127)⟩,⟨Z547,(R u92 Z1427 92),(R Z2353 u14 14),Z3420⟩,⟨(R u79 Z808 79),(R u63 (R u31 Z1571 31) 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z2890⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,Z2198,(R (R Z3207 u110 110) u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u92 Z1444 92),(R u79 Z2417 79),Z3488⟩,⟨Z894,Z1732,Z2680,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R (R Z1812 u97 97) u100 100),(R Z2777 u53 53)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4058,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1133 21),Z2053,(R u121 Z2938 121)⟩,⟨(R u78 Z492 78),Z1293,Z2268,(R Z3315 u127 127)⟩,⟨(R (R u78 Z719 78) u110 110),Z1511,(R Z2487 u110 110),Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z979,(R u37 Z1911 37),(R u63 Z2811 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4106 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1190,(R u121 Z2100 121),(R u92 Z3096 92)⟩,⟨Z528,Z1355,(R u101 Z2320 101),Z3372⟩,⟨Z777,(R u78 Z1542 78),Z2586,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3933,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1023 92),(R u37 Z1970 37),Z2862⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1214,(R (R Z2166 u110 110) u122 122),Z3178⟩,⟨Z554,(R u92 Z1431 92),Z2383,Z3428⟩,⟨(R u79 Z812 79),(R u31 Z1609 31),Z2636,Z3668⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R u21 Z1082 21),Z2009,Z2906⟩,⟨(R u65 Z450 65),Z1235,Z2207,(R u63 (R u31 Z3227 31) 63)⟩,⟨(R u92 Z607 92),(R u31 (R u21 Z1449 21) 31),Z2435,Z3496⟩,⟨Z899,Z1756,Z2688,Z3747⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z943,(R u37 Z1875 37),Z2792⟩,⟨⟨Z289,(R (R Z4067 u36 36) u100 100),Z289,Z289⟩,(R u31 (R u21 Z1144 21) 31),(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨Z500,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2274 u100 100),Z3321⟩,⟨(R (R u78 Z723 78) u110 110),(R Z1521 u14 14),(R u121 Z2516 121),Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z983 u81 81),(R u101 Z1932 101),(R u63 Z2815 63)⟩,⟨⟨Z367,(R (R Z4112 u36 36) u100 100),Z367,Z367⟩,Z1194,(R Z2112 u97 97),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z538 u15 15),(R u92 Z1375 92),Z2332,Z3384⟩,⟨Z797,(R u78 Z1546 78),(R Z2592 u122 122),Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u37 Z1974 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2170,(R (R Z3182 u64 64) u190 190)⟩,⟨Z558,(R u92 Z1435 92),(R u63 Z2390 63),Z3445⟩,⟨(R u78 Z816 78),(R u92 Z1643 92),Z2643,Z3691⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4041,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1103 85),Z2021,Z2910⟩,⟨Z463,(R u57 Z1248 57),Z2220,Z3302⟩,⟨(R u79 (R u78 Z645 78) 79),(R u31 (R u21 Z1458 21) 31),Z2450,Z3503⟩,⟨(R Z906 u17 17),(R (R Z1761 u97 97) u100 100),(R Z2698 u100 100),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,Z956,(R u101 Z1891 101),Z2796⟩,⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R u121 Z3027 121)⟩,⟨(R u78 Z504 78),(R u92 Z1316 92),(R u37 Z2284 37),Z3326⟩,⟨(R u79 Z763 79),Z1530,Z2551,Z3602⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z992,(R u101 Z1938 101),(R Z2829 u53 53)⟩,⟨⟨(R Z374 u136 136),Z4117,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1199,Z2135,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z543 79),(R u92 Z1423 92),Z2343,Z3413⟩,⟨(R u79 (R u78 Z804 78) 79),(R u31 Z1558 31),Z2610,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3193⟩,⟨Z570,(R u92 Z1439 92),Z2409,Z3469⟩,⟨Z820,(R u92 Z1651 92),Z2674,Z3697⟩⟩,⟨⟨⟨Z178,Z4047,Z178,Z178⟩,(R u85 Z1108 85),Z2031,(R u57 Z2925 57)⟩,⟨Z475,(R u121 Z1265 121),Z2252,Z3306⟩,⟨(R u78 Z651 78),(R u85 Z1482 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩,⟨Z924,Z1785,Z2765,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z930 u81 81),Z1809,Z2770⟩,⟨⟨(R Z192 u100 100),Z4055,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1129,Z2047,(R u121 Z2935 121)⟩,⟨(R u78 Z486 78),(R u121 Z1280 121),Z2261,(R Z3311 u127 127)⟩,⟨(R u78 Z703 78),Z1501,(R Z2484 u110 110),Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3903,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u37 Z1907 37),(R Z2803 u117 117)⟩,⟨⟨(R u79 Z334 79),(R (R Z4103 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1187,(R Z2086 u33 33),(R u121 Z3041 121)⟩,⟨Z520,Z1341,(R u101 Z2313 101),Z3353⟩,⟨(R (R u79 Z774 79) u95 95),Z1539,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z389,Z4125,Z389,Z389⟩,Z1204,Z2145,Z3158⟩,⟨Z548,(R u92 Z1428 92),(R Z2354 u14 14),Z3422⟩,⟨(R u79 Z809 79),(R u31 (R Z1574 u15 15) 31),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨Z147,Z4030,Z147,Z147⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z2895⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2201,(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u92 Z1445 92),(R u79 Z2421 79),Z3489⟩,⟨Z896,(R (R Z1734 u33 33) u36 36),Z2682,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R (R Z1813 u97 97) u100 100),(R Z2778 u53 53)⟩,⟨⟨(R u78 Z284 78),Z4061,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u31 (R u21 Z1140 21) 31),Z2057,(R u121 Z2939 121)⟩,⟨Z495,Z1294,(R Z2270 u100 100),Z3317⟩,⟨(R (R u78 Z720 78) u110 110),Z1513,Z2488,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z980,(R u37 Z1913 37),Z2812⟩,⟨⟨(R u79 Z344 79),(R (R Z4107 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1191,(R u121 Z2102 121),(R u92 Z3097 92)⟩,⟨Z532,(R u31 Z1358 31),(R u101 Z2322 101),Z3375⟩,⟨Z794,(R u78 Z1543 78),(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3936,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u92 Z1024 92),(R u37 Z1971 37),Z2863⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,Z1215,(R Z2167 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z555 79),(R u92 Z1432 92),(R u63 Z2385 63),Z3430⟩,⟨(R u79 Z813 79),(R u31 Z1614 31),Z2639,Z3670⟩⟩,⟨⟨⟨Z158,(R (R Z4038 u36 36) u100 100),Z158,Z158⟩,(R u21 Z1083 21),Z2011,Z2907⟩,⟨Z455,(R u57 Z1239 57),Z2217,(R u63 (R u31 Z3231 31) 63)⟩,⟨Z613,(R u21 Z1452 21),Z2437,Z3498⟩,⟨Z900,Z1757,Z2691,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u37 Z1879 37),Z2793⟩,⟨⟨(R u78 Z290 78),Z4068,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1156 85),(R Z2062 u100 100),(R u121 Z2943 121)⟩,⟨Z501,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2275 u100 100),Z3322⟩,⟨(R u79 Z754 79),(R Z1524 u14 14),Z2541,Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z985 u81 81),(R u101 Z1934 101),(R u63 Z2823 63)⟩,⟨⟨Z370,Z4114,Z370,Z370⟩,Z1195,Z2117,(R u57 Z3111 57)⟩,⟨(R u79 Z539 79),(R Z1393 u95 95),Z2335,Z3385⟩,⟨(R (R Z798 u14 14) u15 15),Z1548,(R Z2593 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1050 21),(R Z1983 u167 167),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1219,Z2181,(R (R Z3183 u58 58) u190 190)⟩,⟨Z565,(R u92 Z1436 92),(R u63 Z2394 63),Z3446⟩,⟨(R u78 Z817 78),(R u92 Z1644 92),Z2644,Z3692⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,(R u85 Z1104 85),Z2025,Z2911⟩,⟨Z469,(R u57 Z1251 57),Z2221,Z3303⟩,⟨(R u79 (R u78 Z647 78) 79),(R u31 (R u21 Z1461 21) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨(R Z908 u17 17),(R (R Z1762 u97 97) u100 100),(R Z2699 u100 100),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z957 u17 17),(R u101 Z1895 101),Z2797⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4072,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨Z505,(R u92 Z1325 92),(R u37 Z2285 37),Z3327⟩,⟨(R u79 Z765 79),(R u78 Z1532 78),Z2560,Z3603⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,Z995,(R u101 Z1941 101),Z2838⟩,⟨⟨(R Z375 u136 136),Z4120,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1200,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u79 Z544 79),(R u92 Z1424 92),Z2346,Z3415⟩,⟨(R u79 (R u78 Z805 78) 79),(R u63 (R u31 Z1560 31) 63),Z2613,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z2887⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3199⟩,⟨Z576,(R u92 Z1441 92),(R u79 Z2412 79),Z3471⟩,⟨Z822,(R Z1656 u95 95),Z2675,Z3701⟩⟩,⟨⟨⟨Z179,Z4048,Z179,Z179⟩,(R u85 Z1109 85),(R Z2033 u36 36),(R u57 Z2926 57)⟩,⟨Z479,(R u121 Z1268 121),Z2253,Z3307⟩,⟨(R u79 Z660 79),(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩,⟨Z925,(R (R Z1786 u33 33) u36 36),Z2766,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z931 u81 81),Z1810,Z2771⟩,⟨⟨(R Z193 u100 100),Z4056,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1130 21),Z2051,(R u121 Z2936 121)⟩,⟨Z489,(R Z1282 u81 81),Z2262,(R Z3312 u127 127)⟩,⟨(R u78 Z705 78),Z1504,(R Z2485 u110 110),Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3906 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,(R u37 Z1908 37),(R Z2804 u117 117)⟩,⟨⟨(R u79 Z335 79),(R (R Z4104 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1188,(R u121 Z2093 121),Z3052⟩,⟨Z521,(R u31 Z1352 31),(R u101 Z2316 101),Z3357⟩,⟨(R (R u79 Z775 79) u95 95),(R u78 Z1540 78),Z2579,Z3611⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,Z1206,Z2158,Z3166⟩,⟨(R u79 Z550 79),(R u92 Z1429 92),(R Z2355 u14 14),Z3424⟩,⟨(R u79 Z810 79),Z1606,Z2627,Z3665⟩⟩,⟨⟨⟨Z149,Z4032,Z149,Z149⟩,(R u21 Z1080 21),(R u101 Z1999 101),Z2896⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1228,Z2205,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u92 Z601 92),(R u92 Z1446 92),(R u79 Z2426 79),Z3491⟩,⟨Z897,(R (R Z1735 u33 33) u36 36),Z2684,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,(R (R Z1814 u97 97) u100 100),Z2790⟩,⟨⟨(R u78 Z287 78),Z4062,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1142 21),(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨(R u78 Z496 78),Z1296,(R Z2271 u100 100),Z3318⟩,⟨(R (R u78 Z721 78) u110 110),Z1515,(R u57 Z2490 57),Z3553⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z981,(R u37 Z1914 37),Z2813⟩,⟨⟨(R u79 Z346 79),(R (R Z4110 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1192,(R u121 Z2106 121),(R Z3099 u122 122)⟩,⟨(R Z533 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2325 u110 110),Z3376⟩,⟨Z795,Z1544,(R Z2589 u122 122),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u37 Z1972 37),Z2869⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,Z1216,(R (R Z2168 u110 110) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u92 Z1433 92),Z2387,Z3441⟩,⟨(R u78 Z814 78),Z1620,Z2641,Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4039,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1084 21),Z2019,Z2908⟩,⟨Z459,(R u57 Z1242 57),Z2218,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1455 21),Z2439,Z3500⟩,⟨Z901,Z1758,(R Z2696 u100 100),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2794⟩,⟨⟨(R u78 Z291 78),Z4069,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1158 85),(R Z2063 u100 100),(R u121 Z2944 121)⟩,⟨(R u78 Z502 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3323⟩,⟨(R u79 Z757 79),(R Z1525 u14 14),Z2547,Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u101 Z1935 101),(R u63 Z2824 63)⟩,⟨⟨Z371,Z4115,Z371,Z371⟩,Z1196,Z2122,(R u57 Z3112 57)⟩,⟨Z541,(R u92 Z1421 92),Z2340,Z3388⟩,⟨(R (R Z800 u14 14) u15 15),(R u31 Z1554 31),Z2594,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4019,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4139,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1220,Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z566,(R u92 Z1437 92),(R u63 Z2399 63),Z3447⟩,⟨(R u78 Z818 78),(R u92 Z1645 92),Z2645,Z3694⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,(R u85 Z1106 85),Z2026,(R u57 Z2923 57)⟩,⟨Z473,(R u57 Z1254 57),Z2222,Z3304⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1464 21),(R (R Z2457 u44 44) u176 176),Z3506⟩,⟨Z921,Z1765,Z2753,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2798⟩,⟨⟨(R u79 Z331 79),Z4075,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1171 85),(R u57 Z2074 57),(R u121 Z3029 121)⟩,⟨Z512,(R u92 Z1326 92),(R u37 Z2287 37),Z3328⟩,⟨(R (R u79 Z771 79) u95 95),Z1533,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1001,(R Z1957 u110 110),Z2839⟩,⟨⟨(R Z376 u136 136),Z4121,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1201,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u79 Z545 79),(R u92 Z1425 92),(R Z2351 u14 14),Z3417⟩,⟨(R u79 (R u78 Z806 78) 79),(R u63 (R u31 Z1562 31) 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3649⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),Z2888⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u92 Z1442 92),Z2413,Z3473⟩,⟨Z823,Z1712,Z2677,Z3703⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,(R u85 Z1111 85),(R Z2034 u36 36),(R u57 Z2927 57)⟩,⟨(R Z480 u14 14),(R u121 Z1271 121),Z2255,Z3308⟩,⟨(R u78 Z698 78),(R u85 Z1493 85),Z2467,Z3522⟩,⟨Z926,(R (R Z1787 u33 33) u36 36),Z2767,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3817,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z932 u81 81),Z1811,(R Z2776 u53 53)⟩,⟨⟨Z247,Z4057,Z247,Z247⟩,(R u31 (R u21 Z1131 21) 31),Z2052,(R u121 Z2937 121)⟩,⟨(R u78 Z491 78),Z1288,Z2265,(R Z3314 u127 127)⟩,⟨(R u78 Z709 78),Z1507,Z2486,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,(R u37 Z1910 37),Z2806⟩,⟨⟨Z336,(R (R Z4105 u36 36) u100 100),Z336,Z336⟩,Z1189,(R u121 Z2096 121),(R u92 Z3088 92)⟩,⟨Z522,(R u31 Z1353 31),(R u101 Z2317 101),Z3359⟩,⟨(R (R u79 Z776 79) u95 95),Z1541,Z2583,Z3612⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1017 92),(R u37 Z1969 37),Z2859⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1213,(R (R Z2164 u110 110) u122 122),Z3168⟩,⟨(R u79 Z551 79),(R u92 Z1430 92),Z2382,Z3427⟩,⟨(R u79 Z811 79),(R u31 Z1608 31),Z2630,Z3666⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z2901⟩,⟨(R u65 Z449 65),Z1230,Z2206,(R u63 (R u31 Z3226 31) 63)⟩,⟨(R u92 Z603 92),Z1447,(R Z2429 u127 127),Z3495⟩,⟨Z898,Z1755,Z2686,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3823,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z942,(R u37 Z1873 37),Z2791⟩,⟨⟨(R u78 Z288 78),Z4063,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u31 (R u21 Z1143 21) 31),(R Z2059 u100 100),(R u121 Z2941 121)⟩,⟨(R u78 Z498 78),Z1305,(R Z2273 u100 100),Z3319⟩,⟨(R (R u78 Z722 78) u110 110),Z1518,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3557⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,(R Z1931 u166 166),(R u63 Z2814 63)⟩,⟨⟨(R Z349 u69 69),(R (R Z4111 u36 36) u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,(R u121 Z2109 121),Z3105⟩,⟨(R Z534 u15 15),(R u92 Z1369 92),Z2330,Z3378⟩,⟨Z796,(R u78 Z1545 78),(R Z2591 u122 122),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u37 Z1973 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1217,(R (R Z2169 u110 110) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z557 79),(R u92 Z1434 92),(R u63 Z2388 63),Z3443⟩,⟨(R u78 Z815 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4040,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1085 21),Z2020,Z2909⟩,⟨Z462,(R u57 Z1245 57),Z2219,Z3301⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1456 21),Z2444,Z3501⟩,⟨Z903,(R (R Z1760 u97 97) u100 100),(R Z2697 u100 100),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,(R u101 Z1889 101),Z2795⟩,⟨⟨(R u78 Z293 78),Z4070,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1159 85),Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z503 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3325⟩,⟨(R u79 Z761 79),(R u78 Z1529 78),Z2548,Z3601⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,Z990,(R u101 Z1937 101),(R u63 Z2826 63)⟩,⟨⟨Z373,Z4116,Z373,Z373⟩,Z1197,Z2124,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z542,(R u92 Z1422 92),Z2341,Z3412⟩,⟨(R (R Z801 u14 14) u15 15),(R u63 (R u31 Z1557 31) 63),Z2606,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4022 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1221,Z2188,Z3186⟩,⟨Z567,(R u92 Z1438 92),(R Z2404 u15 15),Z3449⟩,⟨(R u78 Z819 78),(R u92 Z1650 92),Z2646,Z3696⟩⟩,⟨⟨⟨Z175,Z4046,Z175,Z175⟩,(R u85 Z1107 85),Z2027,(R u57 Z2924 57)⟩,⟨Z474,(R Z1256 u17 17),Z2250,Z3305⟩,⟨(R u78 Z650 78),(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3517⟩,⟨Z922,Z1782,Z2764,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z962 u17 17),Z1905,Z2799⟩,⟨⟨Z332,Z4076,Z332,Z332⟩,(R Z1180 u95 95),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨Z515,(R u92 Z1328 92),(R u37 Z2290 37),Z3351⟩,⟨(R u79 Z772 79),(R u78 Z1536 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3928 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1958,Z2842⟩,⟨⟨(R Z377 u136 136),Z4122,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1202,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z546,(R u92 Z1426 92),(R Z2352 u14 14),Z3418⟩,⟨(R u79 (R u78 Z807 78) 79),(R u63 (R u31 Z1566 31) 63),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1076,(R u101 Z1996 101),Z2889⟩,⟨⟨(R Z429 u137 137),Z4150,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1225,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u92 Z1443 92),(R u79 Z2415 79),Z3475⟩,⟨Z883,Z1729,Z2678,Z3704⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4053 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1112 85),Z2045,(R u57 Z2928 57)⟩,⟨(R Z481 u14 14),(R u121 Z1274 121),Z2256,Z3309⟩,⟨(R u78 Z700 78),(R Z1496 u95 95),(R Z2482 u110 110),Z3524⟩,⟨Z927,(R (R Z1788 u33 33) u36 36),Z2768,Z3811⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
