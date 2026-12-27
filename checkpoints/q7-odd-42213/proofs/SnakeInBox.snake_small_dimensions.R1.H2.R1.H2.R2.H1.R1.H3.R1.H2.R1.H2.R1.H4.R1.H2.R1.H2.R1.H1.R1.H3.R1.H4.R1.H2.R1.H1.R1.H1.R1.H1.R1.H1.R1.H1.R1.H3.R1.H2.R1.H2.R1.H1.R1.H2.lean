import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2695793 : Store4 := (node (node (node (node (node (lf 57349) (lf 101167016493206) (lf 53332690051153) (lf 3375413)) (node (lf 97316511015049) (lf 126457663250566) (lf 136904835899561) (lf 3309923)) (node (lf 122056529363086) (lf 7583965201) (lf 811059) (lf 1835104)) (node (lf 7315267629) (lf 136904298930389) (lf 141304224686305) (lf 7315267629))) (node (node (lf 13221568645) (lf 4094074925) (lf 8302034753247350751392) (lf 3293511)) (node (lf 10403094675) (lf 5436448837) (lf 13429788193594314162220) (lf 3211631)) (node (lf 55528894341157) (lf 5704933395) (lf 2040055) (lf 136351522422836)) (node (lf 16040452263) (lf 16846119067) (lf 3416479) (lf 16040452263))) (node (node (lf 13355786375) (lf 4094042145) (lf 130307766132933) (lf 3178833)) (node (lf 954862087049461892) (lf 8707854109071898083468) (lf 62129856897103) (lf 3408249)) (node (lf 56627600613383) (lf 1531274456545771540) (lf 1121531562716496056) (lf 136354877866086)) (node (lf 132503030833321) (lf 15101305051) (lf 3277079) (lf 132503030833321))) (node (node (lf 92368641532038) (lf 125358017388676) (lf 128108608413863) (lf 3359067)) (node (lf 1794203) (lf 16040714439) (lf 1657386792527724592) (lf 3383707)) (node (lf 1333088032240467976) (lf 1540278906820018198) (lf 1711436585126035516) (lf 1333088032240467976)) (node (lf 33538661720085) (lf 53332690034775) (lf 3227943) (lf 33538661720085)))) (node (node (node (lf 1106053) (lf 135252279607446) (lf 1585320401457348688) (lf 3506485)) (node (lf 7674638247921714299016) (lf 180325276237892) (lf 1117024664621465768) (lf 3424613)) (node (lf 6509830161) (lf 123709085573265) (lf 2023651) (lf 2031736)) (node (lf 11879686309) (lf 136354476007636) (lf 141303889133792) (lf 11879686309))) (node (node (lf 13221666949) (lf 1423205656064065580) (lf 9445746396616225063072) (lf 3424585)) (node (lf 1220629) (lf 7315497029) (lf 132507057823917) (lf 3342703)) (node (lf 95119098552453) (lf 14430150867) (lf 2039929) (lf 131955623329876)) (node (lf 3288703017) (lf 68725987057755) (lf 3547567) (lf 3288703017))) (node (node (lf 13355901063) (lf 6778626117) (lf 1062977070778040516) (lf 3375445)) (node (lf 1237139) (lf 7449747535) (lf 132507192058063) (lf 3506553)) (node (lf 96218610196615) (lf 119311307530437) (lf 8389615707) (lf 96218610196615)) (node (lf 1080961229026328744) (lf 123709890928845) (lf 3178785) (lf 1080961229026328744))) (node (node (lf 95117487743109) (lf 5302181895) (lf 9076870068535266394278) (lf 3293533)) (node (lf 846764701211852940) (lf 16040714383) (lf 141303419363505) (lf 3506559)) (node (lf 8560118009301034123428) (lf 122610110881991) (lf 141304224653533) (lf 8560118009301034123428)) (node (lf 1387141674136010772) (lf 6510338127) (lf 3408169) (lf 1387141674136010772)))) (node (node (node (lf 1089541) (lf 16711622825) (lf 123710025212121) (lf 3408193)) (node (lf 1543675923) (lf 647245) (lf 62129722662989) (lf 3359079)) (node (lf 15100813457) (lf 132505178579089) (lf 2056403) (lf 123156577386536)) (node (lf 15906218149) (lf 6376087579) (lf 3219847) (lf 15906218149))) (node (node (lf 1543577607) (lf 12685058221) (lf 15504023779) (lf 3162443)) (node (lf 1243039678052057092) (lf 14832771277) (lf 139104127590605) (lf 3457393)) (node (lf 125905424130181) (lf 14430134419) (lf 3080313) (lf 125359358771296)) (node (lf 3288670225) (lf 68725987057741) (lf 3293453) (lf 3288670225))) (node (node (lf 1140924423) (lf 55531042086981) (lf 1062977070777794724) (lf 3490133)) (node (lf 14429642887) (lf 7449862223) (lf 131957436039342) (lf 3375485)) (node (lf 11745419399) (lf 990910679573217428) (lf 16846119099) (lf 11745419399)) (node (lf 3557187603) (lf 15101305037) (lf 3293473) (lf 3557187603))) (node (node (lf 11610988677) (lf 56630687948871) (lf 132506789404901) (lf 3408225)) (node (lf 990895282853150860) (lf 7583965263) (lf 8892402629997261095088) (lf 98965710602256)) (node (lf 8560118009301034107016) (lf 8191327264458147414166) (lf 1153060609606779068) (lf 8560118009301034107016)) (node (lf 846777897163571364) (lf 15101321435) (lf 3522857) (lf 846777897163571364)))) (node (node (node (lf 4630683653) (lf 12550824091) (lf 141302345474257) (lf 3522881)) (node (lf 3422740499) (lf 1794253) (lf 62129722466349) (lf 3506535)) (node (lf 55528357437477) (lf 1080987069898670224) (lf 1728691) (lf 136350717116456)) (node (lf 11879702695) (lf 14832853147) (lf 3293443) (lf 11879702695))) (node (node (lf 4764917767) (lf 1135011022429913260) (lf 1603340847750594628) (lf 3293515)) (node (lf 12147925125) (lf 15906480325) (lf 1080994217999302828) (lf 3359091)) (node (lf 810742502202318980) (lf 51132995625029) (lf 141303956054201) (lf 126459138850916)) (node (lf 97318524493969) (lf 12839492374438441861196) (lf 3277077) (lf 97318524493969))) (node (node (lf 9740061023700435124228) (lf 117111747289221) (lf 1612349146651181094) (lf 3424599)) (node (lf 18924920850) (lf 14966989007) (lf 1657386792662171728) (lf 3473789)) (node (lf 1035923583082487942) (lf 1761367) (lf 1711436586065690716) (lf 1035923583082487942)) (node (lf 1532083) (lf 16980353237) (lf 3260709) (lf 1532083))) (node (node (lf 11745239183) (lf 127008023109831) (lf 132506789404841) (lf 3514795)) (node (lf 14966546583) (lf 62128917192781) (lf 1007715) (lf 1376296)) (node (lf 1532079) (lf 9076798001593970114710) (lf 909407) (lf 1532079)) (node (lf 846777897163456660) (lf 14967070935) (lf 3260715) (lf 846777897163456660))))) (node (node (node (node (lf 155653) (lf 135252279705766) (lf 53332690051105) (lf 3391797)) (node (lf 114910844559503) (lf 4765294601) (lf 136905372803241) (lf 3342691)) (node (lf 122056529330318) (lf 62128917192721) (lf 679987) (lf 1867876)) (node (lf 4094009381) (lf 123159866687700) (lf 141303956250849) (lf 4094009381))) (node (node (lf 11074117765) (lf 8389107765) (lf 9445746397716005191840) (lf 3342663)) (node (lf 14161207443) (lf 6241787981) (lf 13429788191944442740780) (lf 3244399)) (node (lf 55528894275589) (lf 6107619411) (lf 16577781975) (lf 123159530176596)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 3449251) (lf 16040452239))) (node (node (lf 11208351879) (lf 175925887369248) (lf 130307766132901) (lf 3211601)) (node (lf 1237015) (lf 1695823) (lf 7584211023) (lf 3424633)) (node (lf 161630893957126) (lf 1531270608053633044) (lf 1153058409375531192) (lf 138553901154406)) (node (lf 132503030833297) (lf 139103053766869) (lf 3293463) (lf 132503030833297))) (node (node (lf 92368641532036) (lf 1630279) (lf 127008828350631) (lf 3440987)) (node (lf 14698111123) (lf 13893165199) (lf 141303419363565) (lf 3408255)) (node (lf 1333091880732508168) (lf 1540282755446259734) (lf 141304224768237) (lf 1333091880732508168)) (node (lf 1387141674136125476) (lf 6510338139) (lf 3309863) (lf 1387141674136125476)))) (node (node (node (lf 1204357) (lf 135251876954262) (lf 1585320401457348640) (lf 3522869)) (node (lf 7674638256168252850316) (lf 180324605132808) (lf 1117024664621449384) (lf 3457381)) (node (lf 158336117121040) (lf 132505178595473) (lf 2023635) (lf 2064508)) (node (lf 15906250925) (lf 6376104027) (lf 3162371) (lf 15906250925))) (node (node (lf 13221798021) (lf 12685107381) (lf 1859683) (lf 3457353)) (node (lf 46732801122323) (lf 7315628109) (lf 139104396091597) (lf 3375473)) (node (lf 125905692598437) (lf 14698586323) (lf 3080313) (lf 136353669906516)) (node (lf 62125695672361) (lf 68725718605909) (lf 3383707) (lf 62125695672361))) (node (node (lf 13356032135) (lf 6778691653) (lf 1062977070778040484) (lf 3391829)) (node (lf 14429642899) (lf 6375989319) (lf 132507192058031) (lf 3539321)) (node (lf 127005338443943) (lf 121510599237829) (lf 1007707) (lf 127005338443943)) (node (lf 1080961229026295952) (lf 139103322218709) (lf 3211553) (lf 1080961229026295952))) (node (node (lf 11611021453) (lf 6912925767) (lf 9076843046387410583718) (lf 3342685)) (node (lf 990879889287708812) (lf 8781650092566125265038) (lf 132507057856689) (lf 3539327)) (node (lf 8560081976655523119240) (lf 119311441649815) (lf 141304224522429) (lf 8560081976655523119240)) (node (lf 103916265447589) (lf 6376087639) (lf 3424553) (lf 103916265447589)))) (node (node (node (lf 1409359877) (lf 136351858458792) (lf 141302345490649) (lf 3440961)) (node (lf 1812111379) (lf 745551) (lf 62129722662957) (lf 3408231)) (node (lf 15100813457) (lf 132506252353681) (lf 2056371) (lf 125355600674856)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 3227907) (lf 15906349229))) (node (node (lf 2617319431) (lf 139100905971885) (lf 1876069) (lf 3195211)) (node (lf 12147925139) (lf 15906513101) (lf 139104127590573) (lf 3482023)) (node (lf 99517413499013) (lf 14698569875) (lf 3080313) (lf 126458870415456)) (node (lf 7583703081) (lf 68725718556749) (lf 3490067) (lf 7583703081))) (node (node (lf 2751537159) (lf 55531042021381) (lf 1892455) (lf 3539285)) (node (lf 1761431) (lf 7449731087) (lf 131407076245678) (lf 3391869)) (node (lf 15503581351) (lf 972894631594852500) (lf 138555311210682) (lf 15503581351)) (node (lf 168228769128466) (lf 16980386013) (lf 3326241) (lf 168228769128466))) (node (node (lf 13758472325) (lf 47834057990151) (lf 136904835916005) (lf 3440993)) (node (lf 14966595735) (lf 62128917192783) (lf 9445818464107209818288) (lf 117657408552976)) (node (lf 2441260) (lf 9076798002144061571222) (lf 1139548160517701820) (lf 2441260)) (node (lf 846777897163571348) (lf 123710025162959) (lf 3162411) (lf 846777897163571348)))) (node (node (node (lf 4630814725) (lf 16845856923) (lf 141302345474209) (lf 3547567)) (node (lf 5570224147) (lf 1794255) (lf 68726792429645) (lf 3178861)) (node (lf 29139809902597) (lf 1728595) (lf 1126035161941164210) (lf 123157382692916)) (node (lf 11879702671) (lf 14967070931) (lf 3318163) (lf 11879702671))) (node (node (lf 4765048839) (lf 499761) (lf 1603340847750594596) (lf 3342667)) (node (lf 14295408773) (lf 13758931085) (lf 1135039063399170220) (lf 3391859)) (node (lf 1026915284316102788) (lf 51132995624981) (lf 1153058410315186392) (lf 131956697071716)) (node (lf 132503030849705) (lf 12839492372788973043788) (lf 3293461) (lf 132503030849705))) (node (node (lf 92918464454791) (lf 125907840311429) (lf 1612345298024710182) (lf 3473751)) (node (lf 18925436955) (lf 16040730831) (lf 1657386792662171696) (lf 3506557)) (node (lf 1384489) (lf 52232641372183) (lf 1711436586065690684) (lf 1384489)) (node (lf 1466515) (lf 16980353229) (lf 3309861) (lf 1466515))) (node (node (lf 13892722831) (lf 127007486173319) (lf 136904835915945) (lf 3539297)) (node (lf 87971266216078) (lf 53331750395921) (lf 1007699) (lf 1474612)) (node (lf 12483674284) (lf 123709622509781) (lf 210014909087838) (lf 12483674284)) (node (lf 12416606375) (lf 14967038159) (lf 3309867) (lf 12416606375))))) (node (node (node (node (lf 155655) (lf 135252279705750) (lf 53332689952801) (lf 3424565)) (node (lf 6493974569610265067656) (lf 5436399625) (lf 1080992019110461608) (lf 3375461)) (node (lf 122056126677134) (lf 101553901350691461298487312) (lf 1666398938913718322) (lf 1884262)) (node (lf 7315234853) (lf 136354006221012) (lf 141304157634800) (lf 7315234853))) (node (node (lf 13221601413) (lf 8389107757) (lf 9445746397716005126304) (lf 3375433)) (node (lf 14161240211) (lf 7315529805) (lf 139104396091621) (lf 3285391)) (node (lf 10773348923201055662084) (lf 5839151123) (lf 2023655) (lf 125358553464916)) (node (lf 1071953480082833550) (lf 1810525) (lf 3482023) (lf 1071953480082833550))) (node (node (lf 13355835527) (lf 1613893) (lf 128108474179749) (lf 3342673)) (node (lf 152833659912198) (lf 5436465223) (lf 7449927759) (lf 3449251)) (node (lf 161635054706694) (lf 12544200348022960848916) (lf 2056315) (lf 136355548954736)) (node (lf 132503030800529) (lf 14832853205) (lf 3195163) (lf 132503030800529))) (node (node (lf 1206988890464952324) (lf 5839118407) (lf 131407143297191) (lf 3178845)) (node (lf 12684845197) (lf 16040845519) (lf 132507192107217) (lf 3441023)) (node (lf 1333091880732491784) (lf 119311441748167) (lf 139105067180253) (lf 1333091880732491784)) (node (lf 1387141674136125460) (lf 53332690001999) (lf 3326247) (lf 1387141674136125460)))) (node (node (node (lf 1204359) (lf 12416622761) (lf 1585320401457250336) (lf 3178813)) (node (lf 7674638256168252850312) (lf 180325276237832) (lf 1941613) (lf 3506533)) (node (lf 1319057) (lf 132506252353741) (lf 2023603) (lf 98967321215016)) (node (lf 12684992677) (lf 8255152219) (lf 3187075) (lf 12684992677))) (node (node (lf 7231862348606289805445) (lf 139100906021045) (lf 6913040483) (lf 3490121)) (node (lf 46732801122309) (lf 100344827939109294114897932) (lf 139104396091565) (lf 3408241)) (node (lf 99517145063557) (lf 14295916691) (lf 3080313) (lf 138552693194836)) (node (lf 3288702993) (lf 53332555767885) (lf 3178761) (lf 3288702993))) (node (node (lf 7305658333200028598407) (lf 5704818693) (lf 1044961022799544484) (lf 3424597)) (node (lf 14429642899) (lf 7449731143) (lf 132507191861423) (lf 3187075)) (node (lf 11342766215) (lf 119311307415701) (lf 16980599003) (lf 11342766215)) (node (lf 1080961228892078224) (lf 15101305045) (lf 3244321) (lf 1080961228892078224))) (node (node (lf 13758505101) (lf 5839052807) (lf 9076870068535266164902) (lf 3318163)) (node (lf 990895282853200020) (lf 1712209) (lf 9445818464107210014928) (lf 1179664)) (node (lf 8560118005452542083208) (lf 122609976631495) (lf 1153060609606910172) (lf 8560118005452542083208)) (node (lf 103916265447573) (lf 6376054863) (lf 3457321) (lf 103916265447573)))) (node (node (node (lf 4630585349) (lf 12685107355) (lf 123709890961617) (lf 3473729)) (node (lf 3422724115) (lf 181425459019852) (lf 68727060930637) (lf 3424615)) (node (lf 1351717) (lf 1080987069898670284) (lf 1859795) (lf 126455112319016)) (node (lf 15906218125) (lf 14832853203) (lf 3252619) (lf 15906218125))) (node (node (lf 4764803079) (lf 16980091061) (lf 59930162520101) (lf 3244363)) (node (lf 14295408787) (lf 14027432077) (lf 130307497500845) (lf 3506545)) (node (lf 125906229502117) (lf 981902380739747986) (lf 136905775325369) (lf 131956428636256)) (node (lf 62125695639569) (lf 12839366271999406669900) (lf 3178773) (lf 62125695639569))) (node (node (lf 2751537157) (lf 11953940565911115702276) (lf 61029808136231) (lf 3359063)) (node (lf 14429642887) (lf 100949364644900102929432590) (lf 1974385) (lf 3416479)) (node (lf 127005338427527) (lf 990909030104334484) (lf 2072701) (lf 127005338427527)) (node (lf 1482931) (lf 139103053717709) (lf 3178789) (lf 1482931))) (node (node (lf 13758734477) (lf 56630687883271) (lf 128108608659625) (lf 3473761)) (node (lf 14966595727) (lf 6510223437) (lf 9445818464106941382832) (lf 131951059927056)) (node (lf 1433773) (lf 9076770979996205891734) (lf 1153060608667254972) (lf 1433773)) (node (lf 828761849185206420) (lf 15101321431) (lf 3195179) (lf 828761849185206420)))) (node (node (node (lf 10000343173) (lf 1126003273486450842) (lf 141302345441441) (lf 3227973)) (node (lf 82814444134824463330082835) (lf 14631420108) (lf 68726792429613) (lf 3309933)) (node (lf 55528894308389) (lf 5839167571) (lf 16712130791) (lf 125356405981236)) (node (lf 16040468655) (lf 14967070875) (lf 3326211) (lf 16040468655))) (node (node (lf 10134560903) (lf 499745) (lf 1603336999258325028) (lf 3490125)) (node (lf 14295670933) (lf 15906611405) (lf 1957999) (lf 3252619)) (node (lf 1026919682362613892) (lf 51132995510293) (lf 1153058410315186360) (lf 136354743648356)) (node (lf 132503030849681) (lf 123709890978005) (lf 3162391) (lf 132503030849681))) (node (node (lf 92918464454789) (lf 125908377182341) (lf 1612349146650951718) (lf 3490135)) (node (lf 1269907) (lf 14027448463) (lf 13577312605488510795824) (lf 3539325)) (node (lf 22542605918217) (lf 1540282755446358086) (lf 1711436586065559612) (lf 22542605918217)) (node (lf 1482805) (lf 9298167940976811344076) (lf 3326245) (lf 1482805))) (node (node (lf 13892706439) (lf 127008023044231) (lf 136905372803301) (lf 3162467)) (node (lf 999887088542466190) (lf 7584096337) (lf 1007667) (lf 1736788)) (node (lf 1417261) (lf 136903762043093) (lf 141304224751857) (lf 1417261)) (node (lf 12416508055) (lf 1008928926708973774) (lf 3326251) (lf 12416508055))))) (node (node (node (node (lf 141838207991812) (lf 1107986675349635222) (lf 53332555735073) (lf 3473717)) (node (lf 7674566190327676371080) (lf 5436383241) (lf 1117020816129425576) (lf 3391845)) (node (lf 1318945) (lf 132506252353743) (lf 2056439) (lf 1966192)) (node (lf 7315365933) (lf 136354476007638) (lf 141304157569248) (lf 7315365933))) (node (node (lf 11074183301) (lf 68723570810925) (lf 9445746397715736690848) (lf 3408201)) (node (lf 7748434236364146507923) (lf 6241755205) (lf 132507057823949) (lf 3309935)) (node (lf 10773348927599370608644) (lf 12470404365078758055954) (lf 2023639) (lf 126458065109076)) (node (lf 1450033) (lf 53332555817045) (lf 3514795) (lf 1450033))) (node (node (lf 11208417415) (lf 5704884293) (lf 130307497435301) (lf 3277139)) (node (lf 152837887811590) (lf 6376005711) (lf 1648379043718676558) (lf 3473785)) (node (lf 11745435815) (lf 1531274456545656852) (lf 1024123) (lf 138554572243056)) (node (lf 797232803100295312) (lf 16980353243) (lf 3293467) (lf 797232803100295312))) (node (node (lf 9731940485) (lf 6912860231) (lf 9076870068535266394310) (lf 3277149)) (node (lf 12684894357) (lf 14966972559) (lf 132507192107185) (lf 3473791)) (node (lf 101716168335525) (lf 119311441748119) (lf 139105067180221) (lf 101716168335525)) (node (lf 1387137825643986964) (lf 6510338135) (lf 3375401) (lf 1387137825643986964)))) (node (node (node (lf 9798992004) (lf 16711622837) (lf 1585320401323032608) (lf 3350935)) (node (lf 7674638256168252833928) (lf 180325276221448) (lf 68727060930661) (lf 3539301)) (node (lf 1843361) (lf 123709085556881) (lf 2056419) (lf 117659019165736)) (node (lf 11611185293) (lf 6376087635) (lf 3195139) (lf 11611185293))) (node (node (lf 1105927) (lf 16980091067) (lf 194620404039779) (lf 3539273)) (node (lf 1243022085866012676) (lf 14027432133) (lf 132507057627309) (lf 3441009)) (node (lf 125906229469349) (lf 14698602707) (lf 3080313) (lf 123159664394326)) (node (lf 7583703085) (lf 68725987057749) (lf 3211529) (lf 7583703085))) (node (node (lf 1122313) (lf 6778560517) (lf 1062975421309026468) (lf 3473749)) (node (lf 1237127) (lf 5302181903) (lf 131407143362735) (lf 3219847)) (node (lf 15503532199) (lf 990910679573217476) (lf 16980598971) (lf 15503532199)) (node (lf 1466419) (lf 139103322218701) (lf 3277089) (lf 1466419))) (node (node (lf 112711552868493) (lf 6912794631) (lf 9076870067985174806694) (lf 3375457)) (node (lf 990895282853200012) (lf 6510223439) (lf 9445818464107210014896) (lf 92368640737296)) (node (lf 8560118009301034123400) (lf 9076798002144061571270) (lf 1153060609606910140) (lf 8560118009301034123400)) (node (lf 101716973625493) (lf 123710025195735) (lf 3506473) (lf 101716973625493)))) (node (node (node (lf 2483200005) (lf 16845873339) (lf 123709890961569) (lf 3506497)) (node (lf 5570207763) (lf 1695949) (lf 68727060930605) (lf 3457383)) (node (lf 29140078370853) (lf 1080978823360118928) (lf 1859763) (lf 131952670539816)) (node (lf 8707709976289488437388) (lf 16846135515) (lf 3260675) (lf 8707709976289488437388))) (node (node (lf 2617434119) (lf 16980091053) (lf 59930162274341) (lf 3260747)) (node (lf 117110136283283) (lf 14832738501) (lf 139104127393965) (lf 3539313)) (node (lf 125906229436549) (lf 1744981) (lf 141303956185273) (lf 136354475212896)) (node (lf 7583703057) (lf 12839492374438441861204) (lf 3227925) (lf 7583703057))) (node (node (lf 2751602697) (lf 125908377247941) (lf 1612349146651181126) (lf 3408215)) (node (lf 1269787) (lf 14027448519) (lf 62129856946257) (lf 3441021)) (node (lf 15503515783) (lf 990910679573102740) (lf 68727732019293) (lf 15503515783)) (node (lf 12148170899) (lf 14832804045) (lf 3227941) (lf 12148170899))) (node (node (lf 9731956871) (lf 12027736550504854511622) (lf 136905372803303) (lf 3490145)) (node (lf 10403111055) (lf 7583965261) (lf 9445818463007429755056) (lf 136349106503696)) (node (lf 1532077) (lf 9076798002144061472918) (lf 1007727) (lf 1532077)) (node (lf 846776247694688404) (lf 15101321423) (lf 3244331) (lf 846776247694688404)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 9445746397716005191888) (lf 3293509)) (node (lf 10134659219) (lf 1679437) (lf 13429734148748914294828) (lf 3342701)) (node (lf 55528088969221) (lf 6107603027) (lf 16712130775) (lf 126455917625396)) (node (lf 11745419407) (lf 14698569883) (lf 3350935) (lf 11745419407))) (node (node (lf 11208302727) (lf 401441) (lf 1603340847750348836) (lf 3359055)) (node (lf 117110136283269) (lf 15906480269) (lf 7584211047) (lf 3375481)) (node (lf 1368103) (lf 1531274456545771588) (lf 1153058410315055288) (lf 138553766936676)) (node (lf 97318390276241) (lf 139103322218715) (lf 3211543) (lf 97318390276241))) (node (node (lf 92368171745412) (lf 116561924366468) (lf 131407277777063) (lf 3539287)) (node (lf 1532059) (lf 14966972615) (lf 1657386792661942320) (lf 3359103)) (node (lf 1333091880732508196) (lf 1540282755446358038) (lf 14020088513050138345532) (lf 1333091880732508196)) (node (lf 29140480991253) (lf 1826911) (lf 3211559) (lf 29140480991253))) (node (node (lf 927837190414786694) (lf 117661570228358) (lf 132506789388457) (lf 3228003)) (node (lf 122056529363094) (lf 6510223377) (lf 811091) (lf 1753174)) (node (lf 3288703013) (lf 136904298930391) (lf 141304224751841) (lf 3288703013)) (node (lf 12013854871) (lf 1843297) (lf 3309875) (lf 12013854871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ca3a4c26b06b9 0x1434104474b87b2 0x1b1433942018402 0x1d360ea82048413) (w 0xcfa3a7c31d06bd 0x193c3a8c55909f6 0x1a2c2d185a50dae 0x123c125843f0d12)) (q (w 0x1d5636a86868ea7 0x1b8432a47578d5a 0xa2c1b186250eb3 0x1b54369475b84d6) (w 0x15643afc6710ebb 0x143428b84688ec3 0x129401482608a1b 0x15342b6834f06a2))) (q (q (w 0x140c1af47638656 0x1d9e05a800e8ecb 0x1da61a783510052 0x1dae2b6851106a1) (w 0xdc41b985230501 0x1dbe37086de8edb 0xdc61b8850b06ed 0x15641bbc75d0d59)) (q (w 0x1294392477189b2 0x15b23b9c7290e5a 0x10b422b47758a0e 0x168c36185308eef) (w 0x19223bdc6730ef3 0x18423bec6550dc2 0x1b3c319477f8daa 0x1e0e370866e8f03)))) (q (q (q (w 0x1e1e20687858dbe 0x14123c4c77d0685 0x181235cc5ab0d72 0x1acc32d478b8d8a) (w 0x13fc21e478d8d2e 0x1e4636a864a8f1f 0x1e0c32a47938ce2 0x1e5633c86768f07)) (q (w 0x1dfc30147978c2e 0x1e6e2a3857a8f33 0x79a3cec6c50c99 0x1e7e32885a70c12) (w 0x15ea3d0c3f506e5 0x1e961ae87a389f6 0x103a3d3c5a70dd1 0x1ea632585a10ce2))) (q (q (w 0x192c2d086c10a61 0x1eb630882428f57 0x15ea3bcc7790c25 0x1b8435547af89fa) (w 0x1ece25285748f63 0x10322e1c59b0b85 0x19b431c477b8ef6 0x1ed60b982950bf6)) (q (w 0x7ca3dbc5210a7d 0x2dc00747b983ae 0xb3c16987a48f77 0x5cc2cf85fc859f) (w 0x17f6194835085a7 0x15c23d2c5010879 0x153c0bd47bd846a 0x1f061f3840c8f7f))))) (q (q (q (q (w 0xa723e1c3d906a1 0x180a3e2c3c507ae 0x12ac2ba47c78daa 0x19e430447c987b6) (w 0x1e7c1a147cb8ca2 0x1a2c359864e8f3f 0x1f3e21e83430f9b 0x7ca3e8c52508d9)) (q (w 0x51c10047d3846a 0x1f4e0ea87d28fab 0x123c38147d7817a 0x1e663cc82428fb3) (w 0x19423d4c7a9068d 0xebc38547db8cf2 0x1f7e28c83748fbb 0x1b023f0c48d0ae9))) (q (q (w 0x1b8434847e38f22 0x142c28c82068fcb 0x1fa60e782068fcf 0xd0a3f5c3c70539) (w 0x17ec0b947ed8a06 0x137c3d886de8fdf 0xccc07183a28f63 0xcce293820681c7)) (q (w 0x1da23c5c78b0dad 0x1b1436b47f18f8a 0x1e2e3c5855c8fe7 0x2fc3dd47f583d2) (w 0x6cc3cc81e88f77 0x151c2ae4799823a 0x1fe62a3855a8fef 0x1bea3fdc3290fe1)))) (q (q (q (w 0x112c38147fd841e 0x1dfe3bf86d28fff 0x57c30186d50bd1 0x200608e81b303c6) (w 0xb7c1cec39d07f9 0x146a401c10301f6 0x1e2c0f148058aa2 0x201e1f3835c8f17)) (q (w 0x792404c5ab0caa 0x86c082480b8a06 0xb7c1ec81fd0aa6 0x1fc43b4829b05c6) (w 0x14742a0804b0a22 0x1e04350476988c2 0xea43c0c4c7052a 0x1b942ae857b0762))) (q (q (w 0x19642d585a30da2 0x151c26a835d0caa 0x9fc161858707ce 0x146c18d83290dfe) (w 0xffc131822303f6 0x1fc637d870b0096 0x1fee02587fb04fd 0xd5c31282450511)) (q (w 0x195405d82fd0b56 0xf9c1ae800f0e0e 0xc6c196857d07b2 0x98c0fd851b0fe2) (w 0x1504231804b08a6 0x1da4230851d0a76 0x1da63fd82790dfe 0x1fc6083808d0dd9)))))) (q (q (q (q (q (w 0x19623fdc14f0df1 0xd74372880d8d8a 0x1da40ee87fc901f 0x1da6230851d0a82) (w 0x71c408c10d0205 0x71e27a84ed0316 0x45408e848d0ffd 0x17ac358815f09c2)) (q (w 0x184c30a85a30b4a 0x1ffe36286288c27 0x205614688138ce6 0x42402b8817881a) (w 0xbf440886ed1033 0x54c37c81c70e0e 0x71e1f381fd0422 0x103402780570fe1))) (q (q (w 0x1fc6312866f051a 0x1bb20e3c539038d 0x1af42c9481b80ae 0x207e00385f7103b) (w 0x12ea410c4490e05 0x208e224844d0322 0x7e428c856b06a9 0x140c0f3456b83ea)) (q (w 0x168432a860306ba 0x57c2f385e90b56 0x9c09c4603823a 0x1c0c224844d0966) (w 0x2a43dd86fb0c06 0x17aa301c6f904c6 0x13840af86af0d8a 0x1124226848d022a)))) (q (q (q (w 0xc6c1d28354904b 0x1954339835d0812 0x179c2f585ab0b46 0x15ac37d482787ce) (w 0x57c3818115023a 0x98c3018827104a 0x118c230804b027e 0xffc26a858707ce)) (q (w 0x200a2b5c6f90366 0xd8c20680c3020e 0x16ac2d186550ce6 0x180e14486250c52) (w 0xbf40a7856b048a 0xb7c0e3853d07fe 0x119413f82e305ae 0x118428e82630096))) (q (q (w 0x1da41be86ff07ce 0xffc13186028ad7 0x402301c6ff07ce 0xe4c20580d7020e) (w 0x18cc14a83a90646 0x15ec26386a10b22 0xf9c33186730dca 0x207431a40d78a8e)) (q (w 0x26c331c295000e 0xd8c02980550646 0x18a432c828b06ba 0x180c17a80d70b46) (w 0x26e37f83e704c6 0x151c301c4c70af5 0x20960618810903b 0x1bb42d1865906c6))))) (q (q (q (q (w 0xf9c17a82ff01ae 0xa9c20448278e16 0x16ac2d1866f01ae 0x35e1f386550cb2) (w 0x20641b188250dd9 0x98c04d882701ae 0x1be438586ff07ce 0x9fc16f82e30586)) (q (w 0x1c1c2be814f0096 0x71c29e84530ad6 0x9fc17182d705be 0x11943b4837d0dfe) (w 0x118428e82630096 0xec43b084088137 0x1684369855c81af 0x15ae3af855c838f))) (q (q (w 0x10ea32cc25d1045 0x7540fa476189f2 0x92c24688208ed3 0xcfc2ac8821848a) (w 0x19542d586490da2 0xc741f3854706ba 0x1b543134825875e 0x209438548278c96)) (q (w 0x72a412c2630dfa 0x1be42d587f11022 0x7f410881530caa 0x1c1c1f382fd06ba) (w 0xb5c2a088250afa 0xc7413f838305c6 0xffc28e826306b2 0x1bf423184610096)))) (q (q (q (w 0xf1c1d147f18136 0x208427043c781c2 0x1122408c1b30512 0x91412587030962) (w 0x20962bc84de9043 0xa2431485a30d5e 0x1b404348298366 0x8bc11b817a9057)) (q (w 0x1fae1ed87ea845f 0x3c25b80290581 0x37c050829d02f6 0x8bc07880ef01c2) (w 0x1534071482d8fd6 0x1b4033829d001e 0x65a071c7eb105a 0x2840bd800f004e))) (q (q (w 0x15cc07880ef0a9e 0xc5415982b50106 0x67c03f822f01c6 0x47421e40838fd6) (w 0x6fc34386f901c7 0x189c0cb86fb0b42 0x3c14480270172 0x1c0c2a780a102f6)) (q (w 0x11242b980f101de 0xabc15982b51042 0x1fac1318319062a 0x34c08140a1845e) (w 0x12c37f82790106 0x167c2ce408387fe 0xc660eb80a6856b 0x206414e88211051))))))) (q (q (q (q (q (q (w 0x1be403f810501c2 0x1bb40a7815301a6 0x12c1318083021a 0x1bfc13c846308c2) (w 0x15f438382fd0fe2 0x161a03fc09b0dfa 0x13fc21c408387fe 0x192c343833f020b)) (q (w 0x6a40b9459d8b42 0x1d3437d82230486 0x1014069876d0a72 0x166c35085fb103a) (w 0xa5431986390b22 0x114c19f831b063e 0x184426a83af0a3a 0x2cc007459b8dc6))) (q (q (w 0x7540f9859f8172 0x87c11186fb0ffa 0x1a1e0ec851a8bf7 0xa740bd832f0aa2) (w 0x1c0c22484a70952 0x166a3b6c2450496 0x1b4c2d082f505de 0x157436b85a30c9a)) (q (w 0xa241d785470bf6 0x1b4c2d086270eda 0x147413185fb0aba 0x9e423184610096) (w 0x26c37e83af0dfe 0x151c3f8814f0df2 0x166e0a9807f0e16 0x1db637487950811)))) (q (q (q (w 0x1fe03f859b0105 0x20e31386ad1021 0x19722cdc7590da1 0x2cc3dc47f18cf2) (w 0x20a608e815e8f73 0x1572417c1d902f5 0x19bc368840b047a 0xc741ae86550b56)) (q (w 0x1572418c3af0a8e 0x20d636888338bf6 0xe4c1a0809301b1 0x18cc3268295063e) (w 0x1b5c2c885a30b8a 0x8f440e855d0d42 0x151c204840b05de 0x1b4c4194093875e))) (q (q (w 0xa7c04986710b42 0x151c1ef83f9053a 0x16ac33086df075e 0xebc41886ff106a) (w 0x13542be870b0a8e 0x1bf4025845304c6 0x1fc16f83df0136 0x3662a385588127)) (q (w 0x18a435888110ff5 0x19cc33a85a30b4a 0x118413182fd0812 0xf7c04d86fd08c6) (w 0xe4e049870700fe 0x2a405084ff0685 0x1b408680f1105a 0xa74376864b1042))))) (q (q (q (q (w 0x20c2a688190b42 0x7ec37c822f0a36 0x150417e814f02a6 0x12c131836906da) (w 0x24c38382df07be 0xe4c1d7870b074a 0xffc230846300fe 0x9fc04d86fd0a3a)) (q (w 0x1fe025807f05be 0x5ea041c54d0a35 0x15342a7829d096e 0x1fac11785750ae2) (w 0x14ea050c1530127 0xffc28e836d8706 0x26c1ac807f08c2 0x14743fe853c8727))) (q (q (w 0x1c2a2c8c07f08c2 0x10fa2d2c2230126 0x184c12145ab823a 0x103a2e2c1b305fa) (w 0x1c2c1d785590ebe 0xacc246829d0a9a 0x151427a84ef05da 0xebc050870a8c27)) (q (w 0x153c38540a1881e 0x12340c5855b02f6 0x19dc05082ed09da 0x185c2d085a70da6) (w 0x184c0d382430c22 0x119409f85c50e0e 0x53c37c809b0dfa 0x9e42c881530b4a)))) (q (q (q (w 0x14f40fd851b0a8a 0x147403f853b06ca 0x118c1c986ff08c2 0x38406f85528137) (w 0x26c08380ff0126 0xda40a981fb0a36 0x14ec29e836506d6 0x1fc23184610a3a)) (q (w 0x1fe1c986ff04f2 0x14ea049c56b0815 0x1dfc2ad409b86fa 0x58a050c2230486) (w 0x18b42d385ef0366 0x156a1b2c2fd051a 0xe4e1118369892e 0x17bc231c6790c59))) (q (q (w 0x1696181840c8b23 0xd1a2e2c51d0a79 0x92c19f45ef8496 0x1b5a30bc5030c27) (w 0x13ec1a046618f3a 0x169c36b86510aba 0x169e30286090b46 0x164e2ca8593000d)) (q (w 0x16562d1864d0681 0x15740f286d70a06 0x193611186058b4e 0x1932328c2ed09d9) (w 0x37c07f464d8a8e 0x1a8619788048cef 0x1aa236fc24b0e39 0xaa42ac475f85a6)))))) (q (q (q (q (q (w 0x20464178204900b 0x18a4144481982a6 0x168e20786730b46 0x17aa339c1d503e1) (w 0x16a42f842098412 0x17c617e828c8bd7 0x5ca2d4c5a90c15 0x83c3b4460b903e)) (q (w 0x204e409840e903b 0x169e27e85a703c9 0x5ca40fc2fd0511 0x19841a045f78bee) (w 0x18d414a48218ab2 0x8c4115817a8c6b 0xcfc27d855c905b 0x16862d0864b0da6))) (q (q (w 0x19d4358c6b30d61 0xbf412585a28da7 0x20be12582888b47 0x20ce3de851303ed) (w 0x20a241ac7550c4d 0x9c0f948378366 0x20ee00f805e9073 0x18aa41ec18d03e5)) (q (w 0x209c1a1462b8d66 0x20fe1078672904f 0x112a420c20f0e99 0xeb419f48438966) (w 0x16342c58006908b 0x163635985ec8b17 0x17b632e87a70af5 0x20c232ec8090cdd)))) (q (q (q (w 0x30c1b147a787ce 0x20c6070829c9013 0x15ec3afc75f098d 0x21261ec8574908f) (w 0x582425c25d0899 0x374076484d823a 0x2146035808a909f 0x1032429c4fd0ab9)) (q (w 0x8123c1c3630f06 0x9741ab4855839e 0xcb40ed851a90af 0x216e06e80a690b3) (w 0xcb40ed885d816a 0x218604d827e90bf 0x103a431c4fd03c9 0x1b842f347978f2e))) (q (q (w 0x219e07080ec90cb 0xdca434c48f0ab1 0x86428d486b8652 0x85411c42198436) (w 0x86e0d88242842b 0x14f211cc6db10d1 0x9141ab4869841e 0x21be16b842090db)) (q (w 0x92c2b08661067d 0x21ce370868490e3 0x79c43ac5010875 0x21e61be854090ef) (w 0x21ee1b084ff08ad 0x15ea43ec0790119 0x1ec42bd487f897e 0x220636286e48f63))))) (q (q (q (q (w 0x14f2441c3810a7d 0x221628e84770b06 0x1474239843108d5 0x22263f98688910f) (w 0x223621f888b8ab6 0x20e60ea8839107d 0x20fe19783ef06dd 0x149c066833106e9)) (q (w 0x1a6633c8698911f 0x18b2448c4bf08b9 0x1b54349462d8d32 0x12402582068d33) (w 0x225617084d09127 0x116a44bc4c50f69 0x10c4234489989fe 0x227636286ae9137))) (q (q (w 0x136a44fc6ab09bd 0x12fc22b48a18eae 0x229625f84da9147 0x157a453c4f908ad) (w 0x94424d83450cc2 0x1a263628688868b 0x4642af88890875 0x1f3421c455f893a)) (q (w 0x220644086948f9b 0x1a5a3d8c5470f61 0x1a6432546978d66 0xc1c1f984268c97) (w 0x22a61e884288d33 0x156a348c8650d21 0x98c2374865891e 0x4fc456c4bd1157)))) (q (q (q (w 0x92c247888c915f 0xdd42308206911b 0x1a2e359868a9163 0x1ace28e84730a81) (w 0x692314c89d0c51 0x54c10148b380f2 0x15743f986c2916b 0x22de2a387f38a56)) (q (w 0xd8c45cc7590d7d 0xd7a45dc26b0a56 0xc7445cc52b1172 0x22fe1e98570917b) (w 0x21aa460c0df0439 0x91421e486b86f6 0x7400f81f89187 0x231606f80ec83f3))) (q (q (w 0xc7429587e30681 0x231e252856e8fc7 0xd8421e88730ca9 0x1956216826b0496) (w 0x1ec2439c04108d5 0xddc27048c9897e 0xc0414748cb8ab2 0xad615a8006919b)) (q (w 0xa3a465c5471195 0x55c10348cf80ae 0x234e03c810291a3 0x80a46ac13703e9) (w 0x14943a648d78342 0x20f641e81f491b3 0xa2a361c89d0d85 0x4fc1004827904e)))))))) (q (q (q (q (q (q (q (w 0x6cc0d886f4913b 0x236e10b851a8deb 0x40a30cc61b0c31 0x3c230dc201033e) (w 0x10b422d48dd8046 0x6240e448df84d6 0x238e023820291c3 0x1bb234ac6c50d29)) (q (w 0xf2c1a846c58602 0x239e218846691cb 0x15b2474c5471119 0x143c22748eb8882) (w 0x92c39f48ed8ada 0x8c0c7813a91df 0x2106290884091e3 0x21a204dc51f0135))) (q (q (w 0x147c43c48698a42 0x20e6107883890f3 0xd1240cc5251031 0xfb416743458766) (w 0x16662cc8006859f 0x1a2c7c58f000d 0x16cc04e40078b2e 0x165e2f98172813b)) (q (w 0x5ca2d9c5f502e5 0x17fc0e941738bf2 0x17ce318829483a7 0xa522fac6330529) (w 0x18e414a45f98c6e 0xa5631d82948bff 0xb52156c63d0559 0x191c19342d58c7e)))) (q (q (q (w 0x18c633f842e864f 0x10ba319c683085d 0x19f421746378d02 0x141635d8504885f) (w 0x141216ac6e105a9 0x19e404e45058daa 0xab633c82ac813b 0x165a2dec6cd0b79)) (q (w 0x1b342f945978d9a 0x10be366842e8be7 0x16ca2c7c6cf0b1d 0x1b3c2fa45b38d9e) (w 0x16de35e85b68beb 0x17822ebc6bd0bad 0x1af430e45e18d7a 0x18c635e86308c3b))) (q (q (w 0x1a2ecc6a50bb1 0x1a940b940078d4a 0x17e635285f882e7 0x16ea2d8c66d0b61) (w 0x19b42e345bb8cda 0x174633685d08b8f 0x188230fc66d0c3d 0x19b433446218cda)) (q (w 0x166633685988c73 0x17722ffc66d0bfd 0x183c2f245dd8c1e 0x174e30785d28bcb) (w 0x1d8a307c8190401 0x47443b463b8532 0x18fe3bc82428c7b 0x191e08e87a503c5))))) (q (q (q (q (w 0x46c334c1d10c15 0x4ea336c1e903ca 0x19e60fa883d003e 0x191e3e387550c8d) (w 0x1a2433ec87503c5 0x156c36e86d70b52 0x11aa33fc11d091e 0x1a0e0a786818a4a)) (q (w 0x1a9625c81930ae1 0xd441ab82b90a22 0x164a35dc3cb0ed6 0xd7c1b1832504da) (w 0x1b3609681f48d7b 0x1382352c6a50ad9 0x1b0e180852b0d86 0x13e4303868b0875))) (q (q (w 0x123c08e867f03c6 0x1b5612283548d9f 0x19fe33f84fd0d9d 0x3c2367c02703e1) (w 0xc7c33146e191e2 0xbf414747638642 0x204e409828e8ef3 0x79240cc1910971)) (q (w 0x1fb63e387910fda 0x15d42b8818b0f7d 0x169e2d386048317 0x181628f837d0a7d) (w 0x4ea3dfc1410c15 0x7c40f980270322 0x7c62ba85710a26 0xbce17982f90529)))) (q (q (q (w 0xdd217cc5130ae5 0x15e420648758a22 0x1834114487789be 0x6cc12142298b2e) (w 0xfe419783c68c1b 0x32c05343c78a9a 0x3740eb8331014f 0x1adc43b40cb8166)) (q (w 0x1a7425141d78cf6 0x163436348778bfe 0x23d6054834291e7 0x102a47bc3a7067d) (w 0x1f8247cc3a707c6 0x67447048fb874a 0x17cc33283ba91fb 0xf6405e83508777))) (q (q (w 0x228e21688a291ff 0x982480c54710c9 0x3c41aa82bb004a 0x7dc28c8903817a) (w 0x362482c0f111e2 0x123c06c49078eba 0x242e0ea81f69213 0x24362f9869b0941)) (q (w 0x1672320c5f30c81 0x116a487c49b04a2 0x1a2c36349118072 0x244e21685310876) (w 0x245616582d108ad 0x10e2488c0371221 0xaac21f4917885a 0x10b44884919854e)))))) (q (q (q (q (q (w 0x247619483549237 0x15ea48fc48d0ad9 0x24861f4840d0592 0x155c21ac4350d71) (w 0x2496015800e9247 0x592493c01702c1 0x82a479c53311e6 0x2f41aa492982ae)) (q (w 0x1b84485492b8652 0x24b6069820a8dc3 0x167615082a50b39 0x1b1a351c6a3098d) (w 0xbaa497c5310d2e 0x1ec18584c904f2 0xa943a842eb87f6 0x1a7424f49318542))) (q (q (w 0x6a43f749338bfe 0x132c0a98468926b 0x205640a840e926f 0xa2a49cc31f067d) (w 0x222421c493b849e 0x24f618d833e9113 0xdc249fc4bd0af5 0x6840bd494184c6)) (q (w 0x143c2a7846b08ce 0x250e2ba8571095a 0x11b24a2c0670115 0x1e3c19f446d8996) (w 0x24e2a38092928f 0xd441a982b70539 0xfa41f185fe9293 0xfa41f186349297)))) (q (q (q (w 0x23de18f88f6929b 0x253e194837d06a1 0xc524a8c13f040d 0xbec207495385ae) (w 0x25560de808a85f7 0x90a4abc5490ab1 0x8d40fb477f8efe 0x256e3c9834692b3)) (q (w 0x257620587930681 0x3a367c6cf03e5 0x1e142bd495f8662 0x1b407849618816) (w 0x6f403c808a92c7 0x2f441681f28117 0x259e03b808492cb 0x10323a9c3af0ea5))) (q (q (w 0x25a617782890596 0x25ae124849b0871 0x1a724b6c2b904c1 0xb1422b461f8c3e) (w 0x6b431f496f8592 0x25c60a38202835b 0x156a4b9c4fb0fe5 0x1e5436449758446)) (q (w 0x1c2e080c492ef 0x25ee17f840c92f3 0x1dc24bec0c30401 0x15b23b8c4bf0a8e) (w 0xf2c1ab497f8b02 0x260e252856c9303 0x137a468c52511a1 0xb5c13f49858d62))))) (q (q (q (q (w 0x21ce01f8872930f 0x10e240bc26b102d 0x5441004989891a 0x151c0e386e29317) (w 0x6842328158838f 0xbf43bd498d8096 0x14fe2be853e8ef7 0xdd41b982df0501)) (q (w 0x264628f8331131f 0x264e260826708ad 0x265626f86d3081d 0x4ee0fa883d0275) (w 0x1d224cbc4b30ae5 0x1fc23448999132 0x10c4225499988ce 0x267623e853c9337))) (q (q (w 0x267e23984310891 0x268603c81990109 0x3244d1c0cf001d 0x269e1948374934b) (w 0x21024d4c157110d 0x238e0ea852111c6 0x26624d5c57d1339 0x26b628e84730862)) (q (w 0x26be28e84730a79 0x24324d8c4c30af5 0xb3c16a49b3830a 0x1d642618265059f) (w 0x1e3422b42d58ede 0x26aa4dbc363136b 0x116a4dcc4a50eea 0x9141a749bb8f1a)))) (q (q (q (w 0x10b412587ce937b 0x17f61bd85fc937f 0x21ee3ac87e510f5 0xd0a4e0c3cb0ae9) (w 0x2e446a49c38f9a 0x269e06a89a6938b 0xdfc06a83f506e1 0x271e29081d51126)) (q (w 0x10ea082c1050685 0x3e407549c9885a 0xe3c1a040f381e6 0x1eac19f40f98716) (w 0x2736218851a9397 0xd4233fc2230cfd 0x40a4e7c34f0052 0xfcc43749d18346))) (q (q (w 0x274e16e810290df 0xdd24eac5470d71 0x64409c49d78a46 0x276e223835493b3) (w 0x109a497c92f08ad 0x16a434744278612 0xdcc16f837493bb 0x147c1be837293bf)) (q (w 0x1e861bf87a093c3 0x23924f1c51d0a75 0xadc1a949e58702 0x11dc29d49e786a2) (w 0x11cc4f149e98a3a 0xdbc024837293c7 0x147c194837d13d7 0xdfc2c1853a93db))))))) (q (q (q (q (q (q (w 0x129422549ef8a3e 0x11e023837493e3 0x1d5e21c875709b1 0x112a4f9c10f0845) (w 0x110429d49f583d6 0x27de3b589810a16 0x27e625284ab04c1 0x12ea4fdc32d06a1)) (q (w 0x14442b649fd832a 0x27fe15782b3069e 0x10821b4c22506d1 0x137a500c3d1021e) (w 0x12ea501c1b70602 0xf041d14a058326 0x281e23d85408747 0x23a504c1b309bd))) (q (q (w 0x1eca505c31100da 0xf641a74a0d846a 0x284608a8450941f 0xdca509c4cd09dd) (w 0x27642244a15865e 0x53c0b649d9889a 0x286624684e0942f 0x82a50dc5810f65)) (q (w 0xe9448f4a1d8a4e 0x77c2824a1f8872 0x288e2be853c9443 0xd3a512c04b0501) (w 0x53c1034a278796 0x28ae23b8a229453 0x7ca516c18f0271 0x4bc3b44a2f841a)))) (q (q (q (w 0x9f44af4a31841a 0x257e291837106e6 0x80a0cec19d09a1 0x5741454a338a4a) (w 0xa5251ac8df04d6 0x1a1a51bc2ab0716 0xe0429d46878a4a 0x28ee01581389473)) (q (w 0x112c51ec449031a 0x12943d9856d0a1e 0x50c22d4a3f8afa 0x290e21886829483) (w 0x291605580ad0569 0xc62523c3af0b41 0x792524c32d016e 0x89c2ae46698cd2))) (q (q (w 0x74400d89789497 0x293619e81e503d2 0x290a25ac4b5089d 0xc7432a4a4388ea) (w 0x237c3c683628cab 0xe9445b478d84d6 0x2946125843c949f 0xd52529c20d0fad)) (q (w 0x54c44d4a559186 0x295e246843a9137 0x210a3d1c7a306bd 0xba42684a59826a) (w 0x2976154828894b7 0x15ea52fc2b904bd 0x103a530c54707ce 0x52c2364a6385fe))))) (q (q (q (q (w 0x2996170827e88db 0x29a63418a6788d2 0x29ae29082110a81 0x12e23f0c21f0fc1) (w 0x1022536c2bf032a 0xf642b84a6f87ce 0xd2c4cf4a71843e 0x29d6288835494e7)) (q (w 0x237a436c0a910d9 0xb642144a778d22 0xb1427d880694f3 0x149444d4a7b9242) (w 0xaac15184e09137 0x23060ec88c094fb 0x23ea53fc2ed0819 0xac12f48fb843e))) (q (q (w 0x112c22483db1503 0x231e463850f0aea 0x2a0e255830d09ed 0x2a16194837b11c9) (w 0x27f2440c88110fd 0x83c47149fd857e 0x278619489e091c7 0x22d24ccc51d1331)) (q (w 0xac44ff48b58a4a 0x1e8628f87a093ff 0x269a4e6c51d1399 0x15f44dc49a78a4e) (w 0x11b623c846c9373 0x243a31dc3c30c75 0x344c8490f8766 0x22c629288b09323)))) (q (q (q (w 0x18a16ac3ed05a9 0x732030c0610012 0x1672031c1cb02ea 0x11f451f41cb8546) (w 0x16761d98930839b 0x271a16ac2f105a9 0xeb414a4931841e 0x10b407149c7874e)) (q (w 0x28361e98a0c947f 0x15d4419851113b5 0x2f411a83d90ae2 0xd54015896c93b7) (w 0x1ef441985750a22 0x1ef61ec80bd046a 0x16aa419ca210685 0x1d54323861311f6))) (q (q (w 0x23ee29886c10f22 0x15d4536ca6d01e1 0x2a2609181e6950f 0x2a2e29082110a79) (w 0x231a3e5c7cb03d1 0x237a463c57d094a 0x28d421e464b8c96 0x1f94315868b151b)) (q (w 0xc7430986490c9e 0xae42ba4a8f885a 0x2a4e176828c9523 0x2a023dbc20f0f6d) (w 0x2a5e2258a95856e 0x2a6625289b90892 0xd0c54dca45138d 0x120c5454a9d8c26)))))) (q (q (q (q (q (w 0x79c4ee843c953f 0x2a8e1c284229543 0x2a96015844504c1 0x10b4553c26b08ad) (w 0xa2418d86d49553 0x118c35f875906ba 0x25dc2074aab8d92 0x9ac1b049778a56)) (q (w 0x9242488438955b 0x201419f4aaf89fe 0x2ac63ae87910766 0x2ace2c585b5015d) (w 0x692093c17f024d 0x29e42114ab5897a 0x2ade1e9857294f3 0x289a55cc4fb1361))) (q (q (w 0x1d5431e4abb86f6 0x137c0c08876957b 0xe3c1934abf89b2 0xe3e0ea8a2e864f) (w 0x28be2a583eb0af5 0x1ed2560c11101f9 0xa72561c3eb07da 0xd52562c30f0612)) (q (w 0xa8c2054ac78a2a 0x15f429d4ac9881a 0xbbc3da4acb8a3e 0x2b3e2408a6a959b) (w 0x2b46384837d0dfd 0x1bf2569c57d153d 0x81a568c52915a2 0x11d42344ad58a1a)))) (q (q (q (w 0xa5256bc431029e 0x134c2784ad9948a 0x16b62c585ac95b7 0x2b762fb85e10285) (w 0xa2256fc2fd09bd 0xdca570c2ef04ca 0x2b8e1988527019a 0x79a548c2b71521)) (q (w 0x1a2c51f4ae5823a 0x5bc00f816895cf 0x5be289856c82d3 0x3c2362c6c50e0d) (w 0xed20cac1950326 0xd721dac5f30cca 0x19ca574c3ed04ca 0x2445594aeb841a))) (q (q (w 0xf941f0863495db 0x2bc6123866295df 0x14fa514c5251451 0x4743a9453f8a42) (w 0x22ae09f88aa8ea7 0x11ba579c52515ad 0x12fc56f4af584fe 0x25064a0845c95ef)) (q (w 0x202257cc4970f69 0x97a404c20b04c6 0x28ec2244afb8052 0x25e41b04a3b8896) (w 0x2bfe1e6842495fb 0x2aea580c37f04fd 0xca44e74abb8652 0x1f9c1b94b038796))))) (q (q (q (q (w 0x60c0c3843a960b 0x2c2611082d2960f 0x188a3dfc1d10f7d 0x8943da4623856a) (w 0x2c361258a3e9617 0x2262587c11b02c9 0xeac2ac489984d6 0x1d645564b118a92)) (q (w 0x25e2589c5330d7e 0x12c0234b158156 0x1d643f28898808f 0x2c5e0f082429133) (w 0x7a258cc3a9112d 0x87c4744b1b822a 0x2c7e13588a2963b 0x1a543a484ff154d))) (q (q (w 0xf9c53086e5101a 0x29be17e8a6e9643 0x1aac432823b09b5 0x123c34987e50eba) (w 0xa22591c547097e 0x2b7a41ac439106a 0x12443da46298c52 0x19843094b258926)) (q (w 0x21fa593c5590cc3 0x2c8c451480f901e 0x13fc34a8aa69653 0x12fc43f880f0dca) (w 0x4740f1469584d6 0x1160228280954f 0x15ea595c24b0685 0x24e2596c3e9098a)))) (q (q (q (w 0xd72597c24b0756 0x2cc6135832307d6 0x24d2599c5970d35 0x6a40b24b358b32) (w 0x19041824b378232 0x76c064885c8c83 0xf341aa485d865a 0xb1c26184de9673)) (q (w 0x2cf60d984e09677 0x2cfe2a4838b0ab1 0x21fa5a0c04904fd 0x60426c4b438a8e) (w 0x199c1dc4b4589be 0x2d1e1f686678bf2 0x103a5a4c2490511 0x16cc2ef4b4b875a))) (q (q (w 0x156415184d8969b 0x1ac4360875d092a 0xb2c1444b4f8d8e 0x252c3f74b51858e) (w 0x2ac618e8ab096a7 0x5945aac1170fdd 0x215a5abc1b100ae 0x4fc22e48578176)) (q (w 0x11625adc20116b3 0x2d7625f887f09f2 0xbea5afc0570519 0x8412f42fb8762) (w 0x1e3e125878e96c3 0x76c42d4b638c26 0x2d961d788b690b7 0x164a5b3c3a5081d))))))))) (q (q (q (q (q (q (q (q (w 0xb343cd4b69815a 0x2db61f6835d16d7 0x2daa149c2930771 0xc745954b6b8596) (w 0x14c4360879116df 0x8d41e986e096e3 0xad459782948dc3 0x2dce24e855a965f)) (q (w 0xcfa5bac26d165d 0x5140b04b7784a2 0x2dee01d816096f3 0x1ed2506c5811419) (w 0x9ac5bc4b7d8756 0x1d6418e874896ff 0x5140b14b818d7e 0x2e165bc81271707))) (q (q (w 0x2e125c0cb810a61 0x163c2cc85df0bb6 0x5840938162970f 0x2e2616687b4824f) (w 0xa520e9c59903a5 0xfac1f685471562 0x88409081e89717 0x2dce1128b72971b)) (q (w 0x18d42ea85e11709 0x17945c24b8f8be6 0x10be21786330baa 0x10bc35c838d171d) (w 0x198a217cb870132 0x10ba2eac24d04ca 0x1afc18e824d04ca 0xa9c29886cb0bd6)))) (q (q (q (w 0xd745c082830072 0xc7429886bf0eb2 0x1e441a08343117a 0x2dc418e85310d82) (w 0x2dc644e8b5c885f 0x8125c0c15708d5 0x4c4934b8f8a0e 0x4c00b8164924f)) (q (w 0x24d42e180c49723 0x2bb401c80911722 0xe436585eb085e 0x14c435f875906ba) (w 0x1362217c8bd063a 0x7a2162c2c5059a 0x5925c9c1170442 0x5400d81e90476))) (q (q (w 0x2c560568b14972b 0xd0c5c98b950c15 0x2e5e2a58294972b 0x25e25ccc18102c9) (w 0xc743ac835d0072 0x2e6e29886bf117a 0x1784141826b1705 0x2e1a5c1c23b0bee)) (q (w 0x12825c3c0190496 0x47431e81e9030e 0x2dfe1418b7e973b 0x18ca47dc24b11f5) (w 0x2e0a597c2b5165e 0x1d641ae80390bd6 0x1e4418e8343117a 0x16a40f286bf0d82))))) (q (q (q (q (w 0x2e6c0e885310d96 0x2e525c1c11b022e 0x17ac5c181e703a2 0xd7401c86cb0b52) (w 0xc7445e86bf0eb2 0x2c5429886c10f22 0xc743ac835d0072 0x10bc29886bf117a)) (q (w 0x2e0e03b804c885f 0xee433282650be5 0x17fc31b4665854e 0x18d231bc26504d6) (w 0x2e1a5cac3b30756 0xa4a5c3c26b0506 0x17940a242938522 0x2e6e132826b052a))) (q (q (w 0x23b25afc2ed16bd 0x12943d9821f1636 0x91c13685d491db 0xf9431c82928bab) (w 0x2464250890d0d3a 0xd0431e80f91726 0x2dea250c11d063a 0xc40b04b1b806a)) (q (w 0x2c6e58d8361006e 0xd041a182a70ccd 0xa345ab830496f7 0x291432185d500a6) (w 0x2ac14a85ff0bea 0x43c5514b57848e 0xcfc1d287010b02 0xd6419b852916ae)))) (q (q (q (w 0x1b2423185eb07be 0xf9c1f583ed16f6 0x1b2c3608791085e 0x2e7e383831d0a62) (w 0x4fc0af81a90bed 0x1494238846b16aa 0x164c2cc87430862 0xa24029826304d6)) (q (w 0x199c1518747051e 0x2e7c39f8b57067e 0xc745bd80ad0156 0x1b043c886cb0bd6) (w 0xf9c29886c908c6 0x1d0e21783ed07d6 0xad414a891916ed 0x128458d80ad0156))) (q (q (w 0xfac1f68743023a 0x16a42f5842f063a 0x1b043aa87910d96 0x128629886bf0eb2) (w 0x21dc27084010ccd 0xd0c07c8b93054e 0x1d0e0d98b3b0682 0x199a5abc2a909c1)) (q (w 0x8c5164a7d94fa 0x2cec1c58a7c8047 0xbcc5ab8294945b 0x1384154887694fb) (w 0x45c0f0863f080a 0x17ac53e8a451636 0x6cc59d86bf0eb2 0x1e4436386b10e86)))))) (q (q (q (q (q (w 0x14c436585a90d82 0x2c6a202c3e1063a 0x100c522863f03c2 0x17ac202833f138e) (w 0x6cc59d86bf0eb2 0x1e4436386b10e86 0x14c436585a90d82 0x15e45044405863a)) (q (w 0x29145aa8b1a94fb 0x29f415082950bfe 0x1014516833f07d6 0xc740d98b3b0e86) (w 0x1b2c2d485eb085e 0x1afc3ac86c10f22 0x128429886c70d62 0x28dc0e882b4880b))) (q (q (w 0xd0c31e81e704a6 0x2bf2250c11d0682 0x94c0e887438596 0xc741a181e70942) (w 0x2bbc1dc44a1823a 0x92c19f89190716 0x2ac52285930cd6 0x47458d84a1015a)) (q (w 0x17ac217831d080a 0x1d543c886cb0b52 0x14c435f87590d82 0x1016599849e8773) (w 0x1ed416382d11412 0x2e4c0f284fd0ab6 0xc41464a7d8446 0x2bf61b082c715df)))) (q (q (q (w 0xd0407c83b314f9 0x1ac43ae86cb0b52 0x14c436087910d8e 0x2dfc1b04a7d863a) (w 0x2c6c2c785df12f2 0x2ac056831d03be 0x164c3a18b949667 0x2ac056831d1636)) (q (w 0x77c599833f0e87 0x1afc3ac86cb0bd6 0xc7429886c10f22 0x29145c54b3394fa) (w 0x2d5653e85310d82 0x1d6458d81e1116d 0xcf45aa86cb0bd6 0x29f418e85310d7e))) (q (q (w 0xd825aac42f0772 0x17045abc2cb018a 0xc745228007052a 0xa2a003c0ab015a) (w 0x2df22e0c26d00a6 0xe2c3da4b778766 0x9d44484b7f8766 0x156c318849f0282)) (q (w 0x17fc34e85470d72 0x1f94360875d172a 0xe2c18e85310d7e 0x78400383ed0766) (w 0xe2c1d98743022e 0x29f45998b55067e 0x1d6436585eb085e 0x1b043c883b90d7e))))) (q (q (q (q (w 0x184a318c31d0a62 0x47458d84a10e86 0x17ac217831d0c62 0x1d543c886cb0b52) (w 0x14c435f87590d82 0xa0c5c243b98772 0x1c02141c361155a 0xf9c21744a19546)) (q (w 0x10bc07c8b468c63 0x1e441a08343054e 0x1d0e18e85310d82 0xd82448c2cb15f9) (w 0x49e0298127006e 0x22442ff85db04da 0xf9c3a148918002 0x178c1414743885e))) (q (q (w 0xd82141c0910bb6 0x6418e8979170e 0x91c44885ff0506 0xcfa141c31d0032) (w 0x176e0d98283145a 0xa0a448c50f0891 0x1b2423183eb07da 0x1b2c2f586bf0eb2)) (q (w 0x6c43764a7d8a62 0x41c088821f0c7e 0x1c0c3838aa31436 0xe941ac83370a52) (w 0x14c43608791067e 0x2a8e1ef8701063a 0x2a8c38085810e0d 0x17ac18e85db14fa)))) (q (q (q (w 0x1d6436087910d96 0x1ac436484630d7e 0xfb41f585310d8e 0x1d0c1dc842f0e16) (w 0x11222edc42f07ce 0x12cc09c474388e2 0x1d0e218874294fb 0x25e2551c2a30511)) (q (w 0xb2c0934afd8122 0x16d42dc85f30bb2 0x1d640028001015e 0x25431b89d4800b) (w 0x1d6457e8ab306c2 0x17d42e18b56815f 0x5c5bc85df0bc6 0x1d6405780030026))) (q (q (w 0xebc3f140af800a 0x17660678200824f 0x143ac8aed1559 0x17ac2a38ab1015e) (w 0xee41f586bf0d96 0x14c4360842f063a 0x2e440d48b7c800b 0xc74141833f000a)) (q (w 0x1e4436585eb0772 0x1b2423186bf0eb2 0x2ac421783ed07d6 0x1629886c10a8e) (w 0x18fc0b280570215 0x2dfc2ad81a9030a 0x151c5c585d31616 0x1d7436585eb07da))))))) (q (q (q (q (q (q (w 0xecc093842f01f2 0x1e4418e80050682 0x162ed85310d82 0x14ac36087910c25) (w 0x16d2057c005063a 0x92c00241278b2e 0x10fc24e8ac28507 0x165c08c87ee8b2f)) (q (w 0xfb42ff87550506 0x2bc1c58005121e 0xa0e29886c1085e 0x22ca2cbc10f0dc1) (w 0x176e0a981bd0996 0x165a31bc2830e15 0x10cc333825111ea 0xa0c002831d0e02))) (q (q (w 0x18c429886c10f22 0x10bc1f680af0716 0xee437d863702b6 0x2ab2057c6f9000b) (w 0x12a422542838efa 0xa321dcc47f0256 0x1ac426d442f80a2 0x18c64888a408b2f)) (q (w 0x158231bc4370249 0x13f40f145618446 0x1df610680ae8dc3 0x157247ac2210fdd) (w 0x10b421e46e18dc2 0x1ac03684b8921f 0x21225cc0f10ae6 0x7040bd49d580f2)))) (q (q (q (w 0x37c0bd4ab38376 0x8bc07880ed00d6 0x28b60db8a2c95db 0x2902575c12f15d5) (w 0xe458a4b0b885a 0x6342ba4b3386ba 0x2d5625b8572968f 0x2d5e110812103c5)) (q (w 0x5ea5bcc1d51451 0xe3a462c22f118a 0x5342ec4b7d846a 0x2bc61268af08bb3) (w 0x2bc00781d50d99 0x2dfe3be80cf0192 0x1df45bc8aad0e09 0x1afc3ac80af16fe))) (q (q (w 0x3a5bfc52b063a 0x2df43854b858192 0x1c1448d8b0a970f 0x145c585e50e06) (w 0x14ac35f87e50d82 0x30c5bc8a3106b6 0x2e1c057877d16fe 0x1df42ec4b0b815e)) (q (w 0x2c2e0578b0b0b3e 0xd845bfc0310515 0x118c35f875904da 0x1df45bc4b878d92) (w 0x30c057826b0e0a 0x1afc3ac831d06ba 0x1df658588bd0a56 0x1494521889515ad))))) (q (q (q (q (w 0x1df63be86fa95af 0x2c2e22e80371629 0x1642c08a2d0e0d 0x16bc211870b051e) (w 0x163c08783b30546 0x2ac0568701000e 0x1d6423186b10686 0x1b243638b870f22)) (q (w 0xc7429586c10d7e 0xf9c1ef877d000a 0xd641c283a507d6 0x1282516c3370a52) (w 0x128619b8701021e 0x272e18e8a2d1395 0x1fba516c18503c5 0x12825c5c5470726))) (q (q (w 0x1092250c7070b02 0x4925cfc581060e 0x88c0f4855b030a 0x19de33b817a9743) (w 0x1b042d4875d1741 0x142a3852b0d96 0x92c126833d0efa 0x17741f386671743)) (q (w 0xfb41f582a7052a 0x17745d04ba39396 0xfb41f582a7052a 0x292c3da4ba19396) (w 0x1b043ae8ab11742 0xfac3be85470a56 0x6c31b4ba187da 0x88c2ad81e9030a)))) (q (q (q (w 0x10840188a928c6f 0xcdc2ea838506c2 0x1c294831d06b2 0x1d6405589cb07d6) (w 0x14ac36484630d7e 0x1f8c38583d3021e 0xf9c5d18ba10e02 0x1c12003c77d07be)) (q (w 0x136425e84bf15e6 0x94415082a90e06 0x1ac41e984a1000e 0x14a41ac852b0d8e) (w 0xf9c38089cb07be 0x82a003cba10e16 0x274444a40318a2e 0x2ba128c68308d2))) (q (q (w 0x164c5ca4007800e 0xd0c19f80ab015a 0x2e542eb8636815f 0x2bc2a3875d067a) (w 0xe43b7879b059a 0xc743c8875906ba 0x2ac056860a815f 0xe405783411496)) (q (w 0x1e443ae875906ba 0x1b2c36086bf0b52 0xc742a3852b117a 0x2be003877d000a) (w 0xd0a250c03915f9 0x1afc3c887591666 0xc7429588bd0d82 0x14122ebc0070efa)))))) (q (q (q (q (q (w 0x8840e882d30c66 0x19942a58a4d12f2 0x92c1268039063a 0x1294448460b84d6) (w 0x1382319c98308fe 0x1b0231bc1e9030a 0xd7436585a90c16 0xc7429586bf0eb2)) (q (w 0x182e3be8007117a 0x79a332c23d03d1 0x177411081d1024a 0x182c4e38a4d12f2) (w 0x16a419e877d000a 0x93445e80390d96 0x1d641ae8ae90496 0x1c18e852b0d7e))) (q (q (w 0x2cca002c5d7015e 0x14ac45e86bf0eb2 0xc743d58341000e 0x20b2002c77d000a) (w 0x75429081f312e2 0x11ec533846a800f 0x49644a8468815f 0x1c222ebc6d309bd)) (q (w 0x2e44d145dd800a 0x21042ee80070166 0x22fa003c6fb0bba 0x11ec2e2460b8afe) (w 0x1df609588428b8b 0x1c108820d0e41 0x132c2344007800a 0x1f8e187829c8f57)))) (q (q (q (w 0xa72448c10914c5 0xfdc5cf48bd87ee 0xc741418612917f 0x25c62c089828507) (w 0x112a453c4bf114d 0x5ea4e5c4a508fe 0xadc12f49d18966 0x1986330855c9497)) (q (w 0x29362268a5f0895 0x184a531c6190d6d 0x1e4c5374a678f26 0x29ba549c6130f27) (w 0x12f4328465d8cba 0x19461358aa90512 0x297a503c51d140d 0x297e226844b0052))) (q (q (w 0xa72579c49515f1 0xcfa57cc3c107a2 0x13e411c47cd8f9a 0x123c19f87cd0fb6) (w 0xb543128ae08473 0x287e50f833e9667 0x2e8627082c909b5 0x208a5d1c22b03ed)) (q (w 0xf4c4f94ba584be 0x194424687cc974f 0x19243f2824b085a 0xc74309864f0c56) (w 0x1f3612587cc8ca3 0xf3e1df83cf0539 0x195432b87911065 0x10b4125831d155a))))) (q (q (q (q (w 0xd0c0ef843c8cab 0x20ce3c887550a0a 0xb1413680ab165d 0x1ac41b083430872) (w 0x1b643ac879d0d12 0x195409186d10dae 0xecc125888d10ca 0x223618e848f10e2)) (q (w 0x1ab41b082c516e9 0x1a343aa87590fb6 0x10e405580ad0d0a 0xecc44684f91386) (w 0x123c18e824b10e2 0x1ed4139835c858b 0x1c1a139c6691586 0x9b45bf48718b06))) (q (q (w 0x1ffc12582c5162a 0x1c11188650dae 0xeac1298272858b 0x20841a28343171a) (w 0x16a43ac879d058a 0x219436e86d10dae 0x1c2478223063a 0xb1643882538a8e)) (q (w 0x802129c2530e0d 0xb143854345829e 0x2bcc4ba42c58bba 0x1a5432b83ed0eba) (w 0x1c0a410c547155a 0x53c05742c5858a 0x21962908431015f 0x1c1434a83eb1041)))) (q (q (q (w 0x1c1c06788651043 0xc74061854706b2 0xd144104865800e 0xc742a382110e0e) (w 0x17fc5c54821800e 0x1174349875d1562 0xfb41f58b15006e 0x1c1425f826b0d2a)) (q (w 0x8440038707068a 0x5f43f748718a8e 0xfb42ff861b0cee 0x1c1c1a287050d2a) (w 0xecc1d585470422 0x1c11188710b4e 0x29ac20e84131042 0x1fb2410c4810b06))) (q (q (w 0x219441048718036 0x1c2c2ee8583058a 0x1fdc2cd874e858b 0x16522cdc3af07ce) (w 0x1fdc01c86d7162a 0xebc111831d0f4e 0xb1616287008b2b 0x1c11185950b35)) (q (w 0x116a162c70b058a 0x1ed222dc28b0066 0x12042a045958986 0x8e612582388b37) (w 0x9ac3a484f91369 0x12fc1f388218d2a 0x2236186825e90cb 0x2ba4dac30d0851)))))))) (q (q (q (q (q (q (q (w 0xb1454f40af8a42 0x120454549c38bba 0x270c12987029517 0x1c2c16285dd1516) (w 0xb1607080ea84a7 0x2c7a2e2c2110b89 0xebc11c49c39646 0xc0e18184de953f)) (q (w 0x272e4b8850f1395 0x145c0ec87ab02f5 0x1c02558c5250416 0x94c2ee8b238afe) (w 0x169608485a4965f 0xd125bac26d0511 0x281c38243458422 0x8441ac838310ca))) (q (q (w 0x94c2bf831d066e 0x15f43838b2f0bba 0x1c1a503c2530bba 0x8bc4a14b2f95a6) (w 0x2cbc129446d88da 0xbdc33349438bba 0x19243128289067e 0x92c58f826b0fca)) (q (w 0x2a2c2e287030e0a 0x17741298555063a 0xfac1f683e7140e 0x12fc41042539286) (w 0x20842e287049043 0x94c50385dd063a 0x2dd454e42539286 0x195c32d87910c56)))) (q (q (q (w 0x287a4a1c24b063a 0x195c2a287910eaa 0x92c18e8aad0caa 0x151450f4655885a) (w 0x20ce3c887551066 0x1b4e26c86d30819 0x20ce216824b1065 0x1e7a49fc93f1331)) (q (w 0x1cc2503c11d0496 0x59250fc733135e 0x12342d542098412 0x2a2e1d2833d0aea) (w 0x200e0d18803110d 0x1dbc1af80c316e1 0x1022597c7590fca 0x19c45374a6794ce))) (q (q (w 0x2a745228791138e 0x2ccc4a1880704da 0x250e125831d05fa 0xd0254ec2ff119d) (w 0x2a4a3c9c31d0f26 0x1a5c5464a93863a 0x195c32d87550c56 0x1c7436f8807085a)) (q (w 0x9ac18e870d0e36 0x1f1c3aa8b9c8dbf 0x1c7628087ce8e1b 0x281e08e824b140e) (w 0x2a360f487e10c79 0x200a599c2e50ced 0x2ccc268480382a6 0x29f422648039006))))) (q (q (q (q (w 0x1dbc5ae4a7d8892 0x4942354b338fca 0x2dd60e788b496bb 0x15d45bfc4ad02f5) (w 0x15c4287854f126e 0x21f60de887c973b 0x22fc3e88b411561 0x2ea6117810f02a6)) (q (w 0x13ba56ac52515a9 0x23040bd4bab8332 0x2eae0d08baa9183 0x13da44ec89d02bd) (w 0x2a5c4cf44f78312 0x112a54bc47d0862 0x112a27bca3b09ee 0xdb20c4ca3b0312))) (q (q (w 0x225c2bd436d8a42 0x195c4198702975b 0x11dc18e87050e92 0x15f41ff836d07ce) (w 0x1c7a5d7c33706b2 0xdb423b8baf0dbe 0xffc2be8359066e 0x123413188348dbf)) (q (w 0x206c145483585da 0x1c1423181bd04d6 0x24dc266868d09ea 0xa740bd843f060e) (w 0x15342a7848d095a 0x182c3e485750a1e 0xd6419b836d07a6 0x182e12585210afa)))) (q (q (q (w 0x20cc31385c11629 0x182c23b87050caa 0xc74503811d0496 0x24dc0bd460b8afa) (w 0x1c0a32ac50f0a9e 0x132c5d4460b8c16 0x8dc11783d306b2 0x15c15183048f93)) (q (w 0xa4e14582890526 0x1f24382826b0ca2 0x15541ac833706da 0xa8e125857d09aa) (w 0x1c141358293151d 0x191433582a308ee 0x191c31385c1148a 0x155418e8a070496))) (q (q (w 0x182c381821f09aa 0x231a149c6fb0dbe 0xf4c1b642a388fa 0xcdc2be847d06b2) (w 0x1c2437c8293039a 0xdb6238899a8527 0x182e2878545127d 0x29142f587591635)) (q (w 0x194645089c88c8b 0x23c043819b0391 0x130c4c2865a8337 0x2c544e382f306be) (w 0xe9c1f3831d148a 0x17a432b8b1a8cd7 0x17ac4068b1a8dbf 0x15ea419c6eb0dca)))))) (q (q (q (q (q (w 0x88427c88330b2a 0x1b7c3aa8647087a 0xcf41d683a70cd6 0xf9c08e81b3063a) (w 0x19ae2a789d08b2b 0x20ce2b984b31181 0x228625883db0ad9 0x12f425f89ad0e09)) (q (w 0x15b42878a3a9183 0x165e25f8596918f 0x282426d82a510ed 0x261615986a4927f) (w 0x8bc2b8866b0ae9 0x26164c2856c8cd7 0xcdc1c189e30e05 0x266e18e8a0706b2))) (q (q (w 0x1c1c432c8650e09 0x2a3e5c987b493a3 0x27425d4c5a905aa 0x278a4cdc99b063a) (w 0x1cc41ac83370706 0x1ac45c9893e93a3 0x6cc329864f0b52 0x20841f683eb16f6)) (q (w 0x27443998653897e 0x281c2aa899b0e6a 0x12dc2ba493f863a 0x82a25bc22f02f6) (w 0x281c381499b82a6 0x97c53e49d1863a 0x12c413f800914fb 0x226c4638887099e)))) (q (q (q (w 0x10c4335817502a6 0xcdc4e88b7b88e6 0x274649f83d306b2 0x2d1e2598b471085) (w 0x155438386530e09 0x27441ff831d140e 0x250c3814653927e 0x1c1c380838313c6)) (q (w 0x2a4a49fc359066e 0x2c543a745958b2a 0x19bc13687590e9f 0xf9c18e8a6f0cba) (w 0x1d6436f874e8cbb 0x47418e86490f22 0x191c10f8a8a8e9f 0x24fc32949438eaa))) (q (q (w 0x1c1c4328700927f 0x24fe49f831d10cb 0x20dc2cc85e30289 0x184c4a185e90dbe) (w 0x2ac056831d0e9e 0x20923a7c24b023a 0xbb410f86470d5a 0xf7c0878425150e)) (q (w 0x2a4381824b0e9e 0x2dec1e987070366 0x194c1ac833707a6 0x21ea3a7c453127e) (w 0x282435587e51616 0xf7c087842505da 0xf4c13584bf1042 0x1d3c18e87070e0a))))) (q (q (q (q (w 0x36a329c653127e 0x194c37c43918722 0x17045708ad88ca7 0x1d3e19e83ad074e) (w 0x1754412c0530be1 0x10241f283e115e2 0x1ffc3ca874f067e 0x1ab435786b50f22)) (q (w 0xf8605582fd063a 0x2b7c35b8ba90d55 0xe9c0d987031182 0xc745038793075a) (w 0x19121f2c57f0e02 0xa543178625022e 0xe9c3a784c310ee 0x197450484e1075a))) (q (q (w 0x6cc2aa831d07c2 0x227a1f0c59505fa 0x165617882d50986 0x1c1c1f283e10e01) (w 0xf8637c86530afe 0x2e441f2c5910ef1 0xf4c33545918026 0xa4c1f086fa8bab)) (q (w 0xf8608b81e28527 0xcd2322c5251335 0x874052c0a5073e 0x2c0a10ec1d90d0e) (w 0x8345bc439f86f6 0x19762c08a828ca7 0x2c123a7c525126d 0x11f454c47938a4e)))) (q (q (q (w 0x24de2898b8e913f 0xc249fc26d1735 0x11e423649438a12 0x11044e7826088db) (w 0x142c1a782b90a86 0x141c1e5856d0702 0x1ef24e8c57f1106 0x8bc41947bd93b6)) (q (w 0x276e28e8a2a9067 0x227e4d58509113d 0x192e18e864b1655 0x167c0ab80cf040d) (w 0x754290820f0fa6 0x8d41e981f09357 0x19cc221857483e3 0x2262221c23507a6))) (q (q (w 0x11cc0f84673827e 0x110e2218484940f 0xc744df815d0c95 0xd641c1853e8c97) (w 0xe0c2a0453f866e 0xd6419b89ab090a 0xe0c35949ab8a42 0x21944d58359066e)) (q (w 0x7743fe853f063a 0x192c13588268a7f 0x276c38187050496 0x192e18e8337113e) (w 0x1ff42bf8a0710d1 0x192c221853f03ba 0x15fc0ee87fd10d2 0x7c2221c6f90a7e))))))) (q (q (q (q (q (q (w 0x110c14941f1841e 0x15d42a78b7e8887 0x110a29fc22f0ae2 0x1494128444384a6) (w 0x144c1054251829e 0x110c2ee464b8a0e 0x209e46986768887 0xa4c054820f0fa5)) (q (w 0x592149c7090886 0x15f44f443e587ca 0x94e12982928887 0x9fa149c1af05a5) (w 0x8f44314865899e 0x94e002825290c7 0x227e28485170409 0x234e2188a3d06d9))) (q (q (w 0x98c061803108d5 0x14943ac880706be 0x167c3e9403187ce 0x7a401886008fa7) (w 0x2e7429f821f02a6 0x1e024d5c52507b2 0x1bac564857b1242 0x2cdc42349bf8cf6)) (q (w 0x26fe27d89be93b7 0x281e1ec85db0a7d 0x4743e387551519 0x94c4d586fc9457) (w 0x16a44df49ab823a 0x26ac281832303ce 0xf9c08e84d508a6 0x42450386ec9357)))) (q (q (q (w 0x15f451c87011356 0x1be438186fd08ee 0x94c29287090df6 0x7a409186689357) (w 0x1f1c55e49bf971a 0x17a43e38664940f 0x15fc51c466582ca 0x2a0e0198144947b)) (q (w 0x75c0f384d70f5d 0x17ac3e38a070ede 0x75e08e85e90bce 0x75c41b8a8302c9) (w 0x1e6411085b30bbe 0x2a0a0ebc1b3023a 0x75a26bc5b30bbe 0x124c5a641d787ce))) (q (q (w 0x1ac441b8b3d1506 0x8f40f486070b1a 0x47433282fd023a 0x75e22981d70366) (w 0x135e3cc822109ad 0x27fc14e854d0d49 0x41c2c6c42914f2 0x17a441b816509ae)) (q (w 0xe042bf83cb1456 0x4740d981d70e02 0x1be438187070dfa 0x94c22987090df6) (w 0x29cc1c141d79356 0x135e22184a5039a 0x73426b8a39152d 0x11cc28e857d094a))))) (q (q (q (q (w 0x16ce1ea829c89af 0x5d440146658786 0x1e8c30580c31066 0x26b425e835907ce) (w 0x14742398a3d0e02 0x41c12986fd07b2 0x1d643b787950f82 0x12f426f86ab0d6a)) (q (w 0x1c1c4d681b305fa 0x11cc51e84d70e02 0x1c2437c86fd0a3a 0x75e129835903ae) (w 0x1f0a2ebc5d70819 0xd5a305c0b5065a 0x97442586a5804e 0x1f0642a81e48f33))) (q (q (w 0x183a401ca7b0819 0x26ae2b8856d0326 0x7a41b6811d0e05 0x12b42b9821f031a) (w 0xe944d585890c1e 0x14a41f389370816 0x25b24d5c6f907fe 0x144c1a7874b1066)) (q (w 0x55c10387e7070e 0x217c07880bb001e 0x5d403583d9046e 0x41c084860f0dda) (w 0xffc29483591356 0x26ae12986fd0a4a 0xd8c3d183231711 0x281e1f38ac906be)))) (q (q (q (w 0x87c1178b7503c9 0xf6403380bb01e2 0x33c06486ed001e 0x30c50381070212) (w 0x1bf41098b931356 0x1d6436585a90df6 0x1b243ca86bf0ede 0x94c29486f90a5e)) (q (w 0x281e0a9817a9357 0x15c24d5c9ab03ad 0x1fa2539c3cb126e 0x47441b81e7027e) (w 0x3c23f4c5a90bd6 0x21a53dc0670176 0x2a1e07080f7158a 0x2a2e1fb807b0205))) (q (q (w 0x1ec08182d90119 0x12c412b844e85b3 0x14a41098a72951b 0x1c0c0a9866a94e7) (w 0x7a40e7811d040e 0x1be4539821f03ca 0x1c041e585250df6 0x84c12986fd1356)) (q (w 0x29ce06181d70a52 0x8122e8c5d10215 0x12cc2b98a938a26 0x1f0254bc5250c1e) (w 0x1fa43818a97043e 0x1604383852d0d96 0x149437d86f914e6 0x1bf44d587010796)))))) (q (q (q (q (q (w 0x75c294821304a6 0x14bc36585a90186 0x22d40bd4a7383ae 0x153c31e87030966) (w 0x27042b8848d0a26 0x94c37e83cb0df2 0xd84136866c8c7b 0x1afc3ac81e50a06)) (q (w 0x14bc36585a91726 0x29cc37c86fb03ae 0x1fa454b87028cdb 0xf2c29286f90df6) (w 0x54c0d247e98e02 0xa74031817b099e 0x3dc033807300e2 0x3b407880e101be))) (q (q (w 0x33c064800f0176 0x1c1c38083cb0fd2 0x87c31e8581021e 0x1bec29482130cda) (w 0x1b2c2d482530dfa 0x1c0429786c10eaa 0x1a0a031c1d71356 0x1ce23d80af0092)) (q (w 0x5aa057c5ed06b9 0x12f43d140f7833a 0x19bc3e887590ede 0xf9c3c1840d04c6) (w 0x53c2928a68833b 0x75e322822e834b 0x2ec536864b0ae5 0x15cc0128a748bdb)))) (q (q (q (w 0x43c05d8a6d01e2 0x6bc3f7463d8796 0x1f4428688088cdb 0xc427d857b097a) (w 0x1dbc3ac852507ce 0x45417080f68063 0x145c28681e70d06 0x69207bc14f039e)) (q (w 0x149428b80f710e6 0x1e0e292820a81ef 0x1fa6033810f150d 0x90a404c23d137d) (w 0xbdc156466d8cda 0x1e92156c4910492 0x48e0918a89049e 0x19a23d2c1d10139))) (q (q (w 0x18d2334c1e90242 0xd7c35e8323155e 0x21ce3ac83e705aa 0x2022336c8f50cd9) (w 0x202629586cb0b52 0x69407b80cf0c89 0x3de218847515ae 0x173e2fc85cf0215)) (q (w 0xd8c1b083eb155e 0x1d54404826d00a2 0x1afc3ac82d50d82 0xc042e740518a56) (w 0xd8414683eb155e 0x144404826d06c6 0xd6416a80f70e06 0x1d5436585a907fe))))) (q (q (q (q (w 0x118c35f87590d82 0x146383852b0d92 0x160423c87c91739 0x1bf41e5852500a2) (w 0xe441af405184a6 0x166419281d1013a 0x171c35f87590d92 0x16a436087550246)) (q (w 0x17fa04ec52b0d96 0xd8c1b083eb155e 0x3dc381809d04da 0x1d543ac82d50cda) (w 0x1b0435f86190b52 0x1c1c1ac852b0d96 0x14603186fb00a2 0x272c13689bf0e05))) (q (q (w 0x7a4281811506c2 0x1afc2d4875903ca 0x1bf41e5852f0d96 0x11e45ce821f04a6) (w 0xf2c29280510b02 0x18c37d82530dfa 0x9241f5827280a3 0x140c01c8b8706ba)) (q (w 0x1afc3ac81e50cd2 0x2e3436087550246 0x27629586cb0b52 0x3dc3818123847a) (w 0x14ac36585a906b2 0x17fc17b8b4884e7 0x2e0a1adc35b07d6 0x15dc21a439180b6)))) (q (q (q (w 0x1b1450181b709c2 0xd7413183910dda 0xc940e881e706b6 0x17b4007802f018a) (w 0x27410f810f10be 0x53c1ac80f70e06 0x30c12986fd0796 0x1afc16a87590b52)) (q (w 0x1b1c35886c908c6 0x1b2c30c866d0b86 0x18c13987070a56 0x73c3c1409d8df6) (w 0x87c36585a903ca 0x160423c8b9d0a5e 0x18c0a78525013a 0x94c37e83cb0df6))) (q (w 0x21ca028c0510186 0x1d9438387031512 0xc41f3847908ea 0x1b2c2d48759029e) (w 0x14bc35f86c10eaa 0x9d8e02 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,92914571714612),(17,98967322140813),(24,15238055567002373464151),(34,126457663250575),(35,9076770979996205637767),(40,76473081499796229438758932),(48,11275468937),(49,9335092931778277203988),(57,9187519004480455909527),(63,1121523314164293729),(65,9335160511064878760114),(69,8892267488468502978700),(73,4612122919274463854624),(77,1153058409375523029),(78,571996004231288586538231971860),(80,4612235516959112167456),(82,117661972979867),(83,7933045805483725848723),(87,4501501001627026997318),(101,14429888659),(107,37783433354953239219011661),(108,208915598770268),(113,13134536697924198768681),(121,1004423673317326988),(124,1531276106215890964),(130,107606942218116409841975316),(145,36573732677487728718438420),(146,609139043437913678974176051366),(147,2269228),(157,68915560935102388437680260),(180,8560118009301034123397),(183,1153060608667254963),(185,3285036),(196,71335183677961894102442152),(197,9445872497403912134830),(202,1067474069577007252),(205,594274089346039146732810502280),(206,574473999819255121857583775766),(210,8560329705974331154566),(214,544968543280824337),(227,210564866080828),(229,1878056575655616589),(230,76473745654667421699965096),(233,234215219377782788),(235,1139537712002777238),(248,77380587629359230856110248),(252,846777897163235461),(256,12349390998),(260,1589797059492610056),(266,1135011022027194523),(268,1108009767241474203),(269,1441184868859117585),(270,75566387139607554990506171),(276,68173814988844),(279,16980091054),(284,4612194980716792684626),(296,594281345077933878070444556438),(297,16979255381),(321,3800484193329906098198),(329,27448451121),(330,224306412503116),(337,9335174030110769184956),(342,15827815377532200001548),(346,224851335888900),(354,990912325283381388),(359,8377581055865370199753447348756550),(361,3350572),(362,227056735150159),(364,7637744768021169315976),(373,1085494518219399313),(377,1837530776884428881),(380,1139540462862303411),(381,12987070831176427241489),(385,13577312605487772336145),(396,7748447747163028619411),(403,14757823148216879308818),(409,968375086901149846),(418,136904701190294),(434,4169401048307872350216),(436,1711436586065731629),(438,1085497268072390820),(440,999917878962077846),(443,3121521),(455,103366241099924),(457,14020088513050473570349),(462,1008928926440472731),(463,1139534415213011077),(465,9224385468831423414426),(474,3542193746401240399948),(476,1085493419445690537),(477,4575211414528975290444),(483,16980336855),(487,139103322218702),(496,11363464594523139973161),(498,34155733378734739530481672),(514,504463088360718380),(531,77379554490087314904318097),(535,1477224662940393479),(545,1139547611097522392),(557,108210962383546306989162503),(561,3514697),(566,633901773749088904827306033321),(592,39034206461956),(602,8449626711987856973988),(603,9445872497405053059246),(604,5132068672287477190466749028532369),(619,626472924403044530715452932264),(635,5192893616968946859784893688610984),(642,1878068121400131634),(646,1071984270166614182),(671,1153060609002799278),(687,309521885785527021148983107625),(688,1711436585126035509),(693,1589839396126556220),(709,213856219611140),(710,5192923328738667936555834258661536),(711,216055242866692),(712,34155733378734739530358789),(713,218254266122244),(714,62128246087728),(715,1914091971288031280),(716,222652312633348),(717,9187586560124268249257),(718,14021056788617746849869),(719,12147925126),(720,15385147558010427047996),(721,34155881083315910609518624),(722,1585329197751713809),(723,4612100396326377136148),(724,3547445),(725,13134568224770857803817),(726,145686498689028),(728,3318029),(729,1139532216391082190),(731,3252501),(733,3318037),(734,3186967),(736,1477228511097069575),(737,3318039),(738,140754200354985),(739,3318043),(744,222657547345936),(745,3350817),(746,1153060608197533870),(747,34156213124710336557350944),(748,12349415559),(749,132506654728337),(750,16643711061),(752,3252519),(754,3350823),(757,3547433),(759,1531279404817883156),(760,1477242806694625288),(761,213861052039244),(762,216060075294796),(763,3244076),(764,220458121805900),(765,136898191269949),(766,1013430876867567764),(767,222657145061452),(769,115465919339359775612452942),(770,1153058408234655928),(773,139102718173331),(774,1441214007192395808),(775,127005942448278),(777,1531279404817883218),(779,1531279404817883187),(780,3547457),(781,999900284091367574),(782,3252549),(783,2990405),(784,3318087),(785,179771359150084),(788,1481746407194632240),(789,3481929),(790,2941257),(792,108209708004949294739423255),(793,77380587593330983257538729),(794,217709342736460),(795,7464689339363120663672111969443860),(796,3318109),(797,9445872508950864920789),(798,76473413554725100279267461),(799,66524480405536),(800,33853465129440271045066768),(802,127005539819670),(803,15385039458423552778281),(805,16845684886),(806,563000536660877332),(808,34156213174254881670037540),(809,127005741097110),(810,76473819464168312550514860),(812,623994323909329235074650570885),(814,9335137996365679403184),(816,37783433323425292444385340),(817,3320765255821304053764),(818,139103053717710),(819,4575224926977527496780),(821,1153060608197492910),(822,1819630178901860384),(825,1860078462237917271),(827,999894786331902102),(828,68915560935102388437680265),(830,107605761626495690752827428),(831,563012082606710825),(832,1044962122311188646),(833,1044962122311188649),(835,1126026915603955899),(836,3449189),(837,3481957),(840,2941225),(842,549501283859152983),(843,3481959),(844,77380144799408473029337248),(848,9076816018191838306482),(849,1783487032539791438),(850,8117540287062857785477),(856,3481969),(857,1121523316177961144),(860,1860053722890649650),(861,633901773527669425848832401556),(862,14648255077280829849604),(865,544997684566949905),(866,16107307089),(870,6789217068525546537093),(871,846777897163571333),(873,34156213174251582665654304),(874,990909030103941189),(879,15348082927576656674823),(880,114859316620739711664037924),(890,131951059410985),(902,8458666062552179257257493067538452),(910,30528513261094473547677716),(929,1085497268072390852),(932,1540287703718486098),(933,1139548160517644476),(934,135252279730326),(935,1085495069049110703),(936,114860497212369227316109380),(937,37783101282034714451288105),(938,3416421),(939,34156213174253781957345348),(940,3383639),(941,3800452665382459850760),(942,3416445),(943,504464188006580268),(944,1603349094557589540),(945,3136320334185749331972),(946,1540282755446104086),(947,117107988676740),(948,101167217803412),(949,77380587570808037050065044),(950,1724931989905834064),(951,3383679),(952,4612194984565821636688),(953,8744711522236567945300),(954,1153060609405583580),(955,1612349146651205702),(956,1477242806694608904),(957,544997683829129248),(958,9335097462319832473769),(959,209460992016416),(960,4132570628150711140428),(962,3137889),(963,1724931989905735712),(964,1544781406935744532),(965,37783433282875301464260644),(966,3800484194429417340950),(967,1603336998386032676),(968,3416405),(969,8191327264456402321558),(970,3514721),(971,1445708812874547232),(972,70126147164368727669645445),(973,210015110414430),(974,3449173),(975,25692699239112873404039188),(976,1121520016703504534),(977,14094852763866106617878),(978,129660319658402142732058643),(979,563003285574426694),(980,29319845709414273399390228),(981,74357830281905344559308966),(982,228702445502496),(983,210014103650355),(984,4612194985664729186352),(985,9445872508951536042172),(986,49483258363948),(987,140754200232117),(988,103366442524819),(989,117110136283270),(990,140754468642997),(991,31131795439656287464644612),(992,93096364737155510386991124),(993,1139529467276443796),(994,14832804046),(995,3416373),(997,1535760461839237140),(998,3984951637365872042066),(999,30528992889958886600376340),(1000,1071984270166769830),(1001,139100570427526),(1002,101166815191190),(1003,139102516609205),(1004,125352715100269),(1005,3514709),(1006,138544975421525),(1007,9076770979995400429718),(1008,1153060607592603709),(1009,1013429776953229457),(1010,3383655),(1011,116010826121366),(1012,8301732974134400450693),(1013,16980353230),(1014,15384967400829514850324),(1015,3309612),(1016,3514711),(1017,563017031751532604),(1018,37783433282875301464145940),(1019,208915598639164),(1020,208915598770236),(1021,15503515688),(1022,16711622708),(1023,3449161),(1024,34155880916661281571020838),(1025,945892588104166464654378917920),(1026,14020088513049064480837),(1027,1540284404713799750),(1029,1387154318989631508),(1030,3449175),(1031,36876406926329292692013126),(1032,1107986675081248918),(1033,3579082725450399875080),(1034,3579082725450534092808),(1035,31133418946813199999303688),(1036,1080994217999302821),(1037,9664012297),(1038,136901345706132),(1039,1477242806694625348),(1040,508963389050642514),(1041,76171182117838041390874820),(1042,12101573072442370629639),(1043,999893686014886033),(1044,10920927384338698674214),(1045,7674768860557446594696),(1046,12685058222),(1047,1477236208819634246),(1048,13826097307),(1049,1139548160047939758),(1050,8744698052668633661508),(1051,10920981453922841731110),(1052,136901815607429),(1053,92370050818182),(1054,828761849185280148),(1055,9076811514592278274246),(1056,16711590038),(1057,9335097462319832473764),(1058,12544222866021097775172),(1059,115456917283210310982418476),(1060,1153060608667197628),(1061,8560320698775009263749),(1062,10920927384338228887560),(1063,990895282853150867),(1064,7674638263316085088398),(1065,1711436584052031539),(1066,135252279476275),(1067,1031445275444158597),(1068,1126035161941188755),(1069,115458788458643),(1070,1745043),(1072,633900564823228747904940826758),(1073,1387176308752261140),(1074,8818584116408188526726),(1075,990912327162527892),(1076,140754200363189),(1077,9076811516241478590614),(1078,990910679572062229),(1079,68010194893611054185111712),(1080,126033652911562739270451205),(1082,9261373529272213880982),(1083,37480722248671019093557292),(1084,1121523864994226360),(1085,15237506057473788264470),(1086,8892267488468502978696),(1087,1720442135448969310),(1088,1616859344019447902),(1089,9445854497301537136824),(1090,1121528813870391480),(1091,1121523316177813670),(1092,1715930838434857028),(1093,1607853794636169276),(1094,8892344070006422151300),(1095,118761685827731),(1096,193520556802065),(1097,1107994922089595015),(1098,131957435981998),(1099,499956189527375916),(1100,1860043277261791270),(1101,1071984270167023791),(1102,10921301236434084372516),(1103,15235219606),(1104,1153060609606852813),(1105,1612350795918647366),(1106,1657386792527913008),(1107,1612356294147891270),(1108,9445746394416664912032),(1109,9076870067985173766183),(1110,9076838540034976899143),(1111,9076838540031285583911),(1112,576949881743031782161312530582),(1113,1071953480082833553),(1114,127005942497455),(1115,68727597662268),(1116,544987237797478422),(1117,544992186069606422),(1118,123710025187532),(1119,9335137992517053178016),(1120,1121522208880844897),(1121,1603389776018030628),(1122,9335043388884110278804),(1123,5192923327529889708908190853595304),(1124,4612194981816438489136),(1125,4612194984565083340848),(1126,1477242804748034056),(1127,1477224662806372369),(1128,1040432680938946695),(1129,596758434119240263244606505128),(1130,8449437547608159715461),(1131,1108016912322150575),(1132,127005942522006),(1133,9076816013242291151026),(1134,8117414159882596286597),(1135,1612345298226176038),(1136,1080961229026295973),(1137,16711590023),(1138,9335065929974743187604),(1139,9076870068535266418886),(1140,4612194980716322717732),(1141,77380587633865579531305157),(1142,6247616059698279057990599152410644),(1143,1135032458745126981),(1144,125355601207437),(1145,544961945942654984),(1146,27112480821),(1147,1531277205727518788),(1148,1585320401255964704),(1149,633901769136772302178475221033),(1150,1080995314088083621),(1151,1139529467276443829),(1152,1711436585461653564),(1153,68916889244808477129744544),(1154,564567156693371961605902041236),(1155,229256563884124),(1156,1711436585461653596),(1157,103366241058964),(1158,37480832969667857997201452),(1159,1603338098971279396),(1160,1612345298024325127),(1161,544994935452770340),(1162,1612345298024915023),(1163,1603340847884836932),(1164,1603336998922854436),(1165,1612345298225651719),(1166,990910129817288852),(1167,1153060609606778989),(1168,14094897806459651350560),(1169,1022576255403432186992226877477),(1170,108312969494662),(1171,1333088032240345093),(1172,1108012513872756871),(1173,990910129817288885),(1174,135254360080550),(1175,544996034964373574),(1176,1121520016703266951),(1177,33853944789827131569438764),(1178,27112382505),(1179,16845832342),(1180,1531274456948449348),(1181,1477236207812411397),(1182,1531339877957410884),(1183,405371800320008231),(1184,886432171481282684980134993958),(1185,15235072150),(1186,7674638256168252850309),(1187,107606942186586264648056868),(1188,8043753310768959438996),(1189,222657614962764),(1190,217709812637772),(1191,1121517267924459668),(1192,1107986675349504039),(1193,1080987069898653895),(1194,72845455265533976401526924),(1195,1711436585126035547),(1196,1139510223473770644),(1197,1589821251701473300),(1198,29319919527918515347783700),(1199,8523395679932774531204),(1200,4501501003276764282912),(1201,8117490733720645304465),(1202,959367887847833774),(1203,6493974569610130817159),(1204,12987985061900917964832),(1205,1603350193599430733),(1206,130307430326404),(1207,1612345298024800335),(1208,9335178533710396661980),(1209,563016480049487932),(1210,1711436586065690677),(1211,544988887400448032),(1212,12645591728132),(1213,1585320401456857105),(1214,12349390871),(1215,9335178533710866424028),(1216,9335065929974743072916),(1217,9445872513900143747292),(1218,77380587633869427754893521),(1219,117661771554950),(1220,1603411766250586180),(1221,101166815035527),(1222,131404995559591),(1223,74357424381469331744276614),(1224,9187514495383337353363),(1225,1612350795918622799),(1226,34156213124709237045723168),(1227,9335178527112722612397),(1228,9187550532977523703905),(1229,1108012513872961686),(1230,9445854497302611009720),(1231,1121526065091354820),(1232,6457112614906776092808),(1233,10134634628),(1234,1237124),(1235,972895731307823239),(1236,1121523316177813639),(1238,1121527164602982497),(1239,1153058409308528824),(1240,1720442135448895567),(1241,37480832969667857997201445),(1242,77380144799410672119685280),(1243,33249260510085932839911446),(1244,9335174030110769250488),(1245,1544791303614152742),(1246,990910679573217349),(1247,11363649245956353982470),(1248,9445872506202488479932),(1249,563012082741321815),(1250,1031425481885761669),(1251,1837521980522930254),(1252,1603340847884836900),(1254,9224493560170953719986),(1255,990910679573217413),(1256,1139547610023633080),(1257,999914030134198422),(1258,6494042131851214160008),(1259,8523368657784919343254),(1260,70126147164355531113824388),(1261,63476640694063637097774978488439480328),(1262,2924853),(1263,9076770979996205965462),(1264,1121518367436087446),(1265,1153058409308528856),(1266,9335174021313602404500),(1267,972894631594926228),(1268,1153058409979633880),(1269,9076798002144061571207),(1270,1121518367436087431),(1271,1121528813937500375),(1272,9335137996365948010660),(1273,1153045214564942040),(1274,71335183677961894706487477),(1275,42540427931310390674857142852433633428),(1276,1139543212782297220),(1277,990910679572709523),(1278,138554573168781),(1279,9445872495206566863053),(1280,1013431976446263501),(1281,202317723713553),(1282,1135039063399170237),(1283,127006076666023),(1284,1657386792661942313),(1285,8892253978219376681096),(1286,1139543212245655733),(1287,1139529467276443844),(1288,1062977070777794597),(1289,77380144848956864486310063),(1290,9076798003793396162710),(1291,8560329682881567031432),(1292,1657454962584191024),(1293,9335137994716412084412),(1294,118209446723734),(1295,77380439942792452984569952),(1296,126035018141776923609833493),(1297,9335174032860353724600),(1298,126457663250599),(1299,9335065929974743187652),(1300,1040432680939102358),(1301,1032519373351505834276999733268),(1302,11363685274753373192237),(1303,210014103625815),(1304,125906229469332),(1305,127005942497446),(1306,886464203846024866999950450725),(1307,1837528577726980174),(1308,9445854497302006997205),(1309,71335183677961894102401192),(1310,9335174032859749687509),(1311,13134545706772720951337),(1312,108209708004949294739423238),(1313,127008962560169),(1314,1842018980395655174),(1315,15385147560759206117436),(1316,959366236768223379),(1317,121510263562372),(1318,8560320698774942154884),(1319,121504424468540),(1320,1603336999258464292),(1321,139102516584617),(1322,881479806750528373025441333284),(1323,1603411766250586148),(1324,9335097462319832539309),(1325,131957435777167),(1326,1477240606530576454),(1327,8560320698774942154901),(1328,1720443784515035223),(1329,3023169),(1330,131406002446470),(1331,30528956037008634526974032),(1333,136904768684201),(1334,72544293960510362747142292),(1335,1585329197751697495),(1336,1153060609606721597),(1338,1130524467044843668),(1339,1337625720956575782),(1340,9445746396616225054880),(1341,8117526762517664243845),(1342,5132024103121443089840328007811204),(1343,1585381974309847072),(1344,116561924366501),(1345,161635054706697),(1346,1139534415213011092),(1349,1013423726350483601),(1350,9335083949870810767524),(1351,93090608875582270105526292),(1352,1153060606586691772),(1353,138005219573910),(1354,121510263562405),(1357,29319882602901320300142598),(1358,1477234008655208465),(1359,4612194980717128228946),(1360,30528992813381748808515604),(1361,1477231810236170308),(1362,128106796458149),(1363,11363649245956354228265),(1364,1612349146651205719),(1365,933473288400235091706553958470),(1366,1540287703248683030),(1367,1603343596529541197),(1368,8892375605646690926742),(1369,132503634845865),(1370,792729752825872495),(1371,1139548160517742780),(1372,1720437186371412047),(1373,1139534415213011140),(1375,7464233777429770628539699872514124),(1376,8302034716959037333646),(1377,52232641413164),(1378,123709689569425),(1379,1022438075987951764),(1380,1585320401457225760),(1381,9335174030110970544343),(1382,436898647314628652),(1383,136904567357609),(1384,136903760986196),(1385,139104932995241),(1386,8781695141205238923414),(1389,596758434119235748101247860910),(1390,24191940485126),(1391,1657386792662081584),(1393,122060287959187),(1394,11363649242107862130708),(1395,15680196388944639074345),(1396,188022327492687),(1397,125906699329705),(1398,9335043388883304874129),(1399,1477224662940442631),(1400,3320796782121629925382),(1401,563012083143884878),(1402,609138438938087858917432672390),(1403,1657386792192319536),(1404,15101305038),(1405,116561924366485),(1406,12645793054724),(1407,9445746397715535364256),(1408,9187491977934352736390),(1411,1603336999258267693),(1412,27448025141),(1414,13134545706773861802025),(1415,10920711208807335788549),(1416,1711436585126027349),(1417,544992185599803414),(1418,382835106928304134),(1419,11806154924345126027285),(1420,37783027504065619404881964),(1421,103374078441400680801665031),(1422,6973432271944817483812),(1423,1612350795918647383),(1424,563010433473847383),(1425,141304224751712),(1426,508966688055312462),(1427,37783433354955438108090450),(1428,563012082741321798),(1429,1531279404348096532),(1430,1720442134777831503),(1431,124828379785992976454049874),(1432,188023401308247),(1433,1860048775423967270),(1434,220698922937532420),(1435,1333121018059104264),(1436,1013427028241186964),(1437,1657386791655301168),(1438,1657386792527724585),(1439,1711436585126060123),(1440,117661570228375),(1441,1720443784716410974),(1442,1657386792661942317),(1443,77380587552798587014054061),(1445,12986944723789992796192),(1447,13909408048608216727629),(1448,180326282944580),(1449,53332689911852),(1450,9335178522163913654445),(1451,1387164214124494893),(1452,1612380483202375750),(1453,13208697501578230030406),(1454,74357793388417197140197542),(1455,1477295581440581649),(1456,116561924366473),(1457,13135613059886018633764),(1458,563016480385048636),(1459,1585388571379499040),(1460,14647097629632178044934),(1461,210015110160455),(1462,14094852772111974023247),(1463,1531279404482338836),(1464,115465624470698664615796830),(1465,1711436586065633325),(1467,563001086416896044),(1470,139100369002644),(1472,9076843046387410583687),(1474,10134536324),(1477,1819663165056491573),(1480,1333091880732368901),(1481,1387137825308483604),(1482,1783494178157273166),(1483,224308627095628),(1484,10920963408737201324040),(1486,633901773749088905377800224956),(1487,76473450434700800018735264),(1488,1657386792527716400),(1489,842272648067317908),(1490,623994323909329235074583462020),(1491,1153060607929073880),(1493,9445818463007429484711),(1494,115456917242673516021121068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695793,get4 s2695793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c38181230ef5 0xc41f3847908ea 0x27429786bf029e 0x1bec03180510e02) (w 0x1cc28b820280a3 0x1443848211068a 0xd640318525029e 0x18e05a884e80a3)) (q (w 0x90a04ec125110d 0x3de11081e902fe 0x290c0d2804904a1 0x261a091c4750862) (w 0x132c55884f5019e 0x11b429f82370376 0x53c2928479173a 0x47433e412587b2))) (q (q (w 0x79e0d88164834b 0x14fa128c2570539 0x33c57a427382a6 0x22d430788bf0a2e) (w 0x54c0ba8525021e 0x53c018435b8996 0x29d221ac4790723 0x1d455b846d84c2)) (q (w 0x231431e8a6d01e2 0x1a8a2bbc10f045e 0xd8c3d186bd059a 0x33c432846a8b9f) (w 0x22d430d85170a1a 0x1322f6c52502a6 0x9ec03e8157019e 0x1ac128800f00c2)))) (q (q (q (w 0x3c4031835500e2 0x8bc46285110a9a 0x974007404d9066 0x14640ed80cf06aa) (w 0x13602688b50c36 0x13424585ed0aed 0x84c1ad404d821e 0x1aea030c53f024a)) (q (w 0x18e2bf838113c6 0x173a038cb1702c9 0x18a03ec7590ede 0x90a031c3810886) (w 0x1b42364125926a 0xf640788a7b0972 0x1861ec806086b7 0x2bb2236c13f1465))) (q (q (w 0x17ac03844b9916a 0x2c9426d40718c32 0x17da2bbc23f0af2 0x10ba2e7c1e3022e) (w 0x1734136810b0602 0x2c42da85b70b16 0xf2c109804c885f 0x48c2bb8702809b)) (q (w 0xd7c1ef83eb009a 0x2a41ac83250122 0x1d6412986fd00a2 0x1c1c16a86c70d62) (w 0x41c384852f0d7e 0xc8c062835e8aef 0x17242fa85bd07d6 0x233417b810b0b96))))) (q (q (q (q (w 0x400c8013051e 0x1441298577085e 0x1b2423187590e02 0x14bc35f870705aa) (w 0x6dc032442f8e12 0xab42488b5709c2 0x17fc1db870305ee 0xf7c1f5804d0246)) (q (w 0xc940e8809106be 0x1b2405483590162 0x1b1c35887590b52 0x16ec2d886bf05aa) (w 0x1864383866d0c72 0x10bc087852f0d96 0x94c37e87090aaa 0x13638080510df6))) (q (q (w 0x17fc1f5832306bd 0x4c062828f05ee 0x13400180010032 0x1b24231875900a2) (w 0x19b42e186bf05aa 0x1b2c30c842f0e0e 0x637d87090a5e 0xc8c03e84a106b9)) (q (w 0x182001c75907d6 0x160412986fd06b2 0x162c2da80b0809b 0x1c04026800080c3) (w 0x24400980608003 0xc6c12288b90ef2 0x2aac1a8835704da 0x118c3ca8a6f074a)))) (q (q (q (w 0xbf41c385310d92 0x1c2437e80a906b2 0x438383e707fe 0x2bb2026c25300a2) (w 0x1bb43228065821a 0x9141af8a9d0186 0x1f0c1ab85190636 0x2a412986fd07b2)) (q (w 0xd641c3875907ce 0x1b2423186bf07fe 0x78a091c7090a5e 0x48c37c42ad8a06) (w 0x14429786bf086a 0x6000804d0e12 0x41c37683a50971 0x67428b85a514de))) (q (q (w 0xe4406180730cde 0x11ec1088345029e 0x1c0417e83e706b2 0x13612986fd00c6) (w 0x14c1b1803706c9 0xc941af412384da 0x16420cec06115fa 0x48c0ce43658032)) (q (w 0x6cc1b283e70eb2 0x14c0e885988247 0x124c0b281e30fde 0xd6c381821f023a) (w 0x2cf437681071182 0x1aac2d2840d1412 0x48c2f386010cde 0x1bf405481b306ca)))))) (q (q (q (q (q (w 0x1c1c17e83e704a6 0x18c380804d0df2 0x1c1c05482530dfa 0x13602880010df6) (w 0x10ac56386851185 0x14fc139874f0062 0x135c381811d07b2 0x1bec1ac8ad30df2)) (q (w 0x14405480630e02 0x94c37e84770afa 0x1bba000c001009a 0x28aa018c1b3036e) (w 0x12340d2404d8152 0x1464c1856d0e62 0x28ac32380a90da9 0x2ba458d866280c7))) (q (q (w 0x74400c82490006 0x2a9c32381e90a06 0x16a42f586c1023a 0x14bc35f87590d96) (w 0x191c43681e88007 0x9ce1308a268247 0xd6e1e1832b069d 0x12941b2c47111a5)) (q (w 0x142c28c82028723 0xc6c27f8a54876f 0x3ec1ce8102885f 0xd3a16cc07905b2) (w 0xe762b689cf12da 0x1d645538503100d 0x10d634786850b52 0x81409f80c30f19)))) (q (q (q (w 0x1a4442644a18406 0xd2c22444b991be 0x15de25289b909af 0x141c28585350739) (w 0x18cc2a68250873b 0x15344c145359306 0x267c264834b04a2 0xd2e22184a5135a)) (q (w 0x16a4031851100a1 0x14636087550d96 0x12341aa82450b55 0x15c42ba858b8a22) (w 0x28ac0548051043e 0x25fa028c6c10eaa 0x2a9c288850114ae 0x4743aa83cb00c6))) (q (q (w 0x27042c585708b23 0x28ac0548591043e 0xd3a2c5c7550796 0x16a42c545918a22) (w 0x7a22d2c6cb0d82 0x2a447645b193ba 0x1f1c2c545b586aa 0x47c127843c8b17)) (q (w 0x2acc509817a8b6f 0x1294287854f0efa 0x12ac14e45bb88fe 0x9ca2dec63b0ed6) (w 0x14d2139c3cb139e 0x9ec23745358b76 0x27d20aac4cf02aa 0x26e43d981cd0a1e))))) (q (q (q (q (w 0x73623e84a51306 0x289a2ddc51104e5 0x15c44b685c98a22 0x29c40f445cb9382) (w 0x9cc34785110b52 0x47424684ab1392 0x181c1228ae684e7 0x87c28889bf069e)) (q (w 0x5822e6c9c112fe 0x206c0f18b370f7e 0xb9c34780890b52 0x440108025043e) (w 0x25b42b8841f1392 0x1444183848d09d6 0x27942de876b1302 0xe041e5839d0a76))) (q (q (w 0x27442c585e9023a 0x13ae40d816485cf 0x27fc2dd45bd8dea 0x28f22f6c3cb130a) (w 0x27dc4f2461b8a0e 0xd6a319c3810796 0x17221adc54d11d6 0xf2c4e085710882)) (q (w 0x1444450829c8883 0x186a2e4c251144e 0xe041e585710882 0x924583890c8883) (w 0x47451f8aa71226 0x140c19184c5085a 0x2b72124c7491552 0x246c30dc50316ae)))) (q (q (q (w 0x16a446f88bb0e92 0x1afc3f287590d96 0x15541f382490a5e 0x1d5436585a909aa) (w 0x1afc3f287590d82 0x438a42498a5e 0x170c47a463983ba 0x22e40488003018a)) (q (w 0x28ac054842f1636 0x1b2c2f584d507b2 0x4741f386c10eaa 0x18e429786bf0eb2) (w 0xf6402840038492 0xe29780030e22 0x170c08d88f503c5 0x140c19280c512f2))) (q (q (w 0x226445d87490282 0x1c4c1f387590b52 0x14629786cb0d7e 0x1cc402880010e71) (w 0x1bea001c1dd0006 0xe00180518f7a 0x29d2048c05703cd 0x79e515856d0152)) (q (w 0x672124c0bd0df5 0x574156442f9722 0x5763ac88990e92 0x18fc17681a709e5) (w 0xc2c37642ad881a 0x19ac0de86ec8adb 0xab4084856d09e6 0x9441f3857b097a))))))) (q (q (q (q (q (q (w 0x16a43b787950b6a 0x14bc36586bf0d92 0x15342a28511094a 0xab63d9821f1306) (w 0x69c3ca8a7f09e5 0x13ce299863f0d92 0x19ac0de86731165 0x12f427981090de2)) (q (w 0x14cc35f876f0af6 0x151425283910e3e 0xf9c3d9821f1306 0xc1ec87bd055a) (w 0xab60de817a8007 0x57a001c0030e01 0x15b60b284f39506 0x1d9400c8b1b12f1))) (q (q (w 0x2a9c0f4850303a2 0x26c231cc647023a 0x13ec597463b89fa 0x13ec410463d90fe) (w 0x16442b846638d2a 0x19a600187068b23 0x4109863d0e09 0x1afc3b783e70f7a)) (q (w 0x18f629486690a66 0x22942468489118d 0x247a334c52908a6 0x1d5403181a50a22) (w 0x4334873280c7 0x16a435880630e62 0x14b436586c10d8e 0x87c3de82370e36)))) (q (q (q (w 0x1c4400187350366 0x439940638c7a 0x18e1ec8062834b 0x6cc24688a50349) (w 0x1ac40ee87110e6a 0xc31e852d0d8e 0xf643de85750e36 0x1dda001c0630c7a)) (q (w 0x1d64401406384e2 0x1b243ca86bf0ede 0x594019842e834b 0xce08e870d1052) (w 0x1aa40af85e51505 0x211c2638119166e 0x26408f81d2885f 0x10b422a850502be))) (q (q (w 0x8fc11e8639085e 0xe61af835d0072 0x2663a4828513b5 0x46427c842d108d) (w 0xaac48c82a70872 0x2f411a8904823f 0x24d401986fb03a7 0x1a6c20583d9020e)) (q (w 0x15542f983bb0bfe 0x1b2c2f586f904a6 0x135436487950d82 0xce29786bf0eb2) (w 0x10241c680390af5 0x16a42f586c1081a 0x1b243ca876f0d96 0xc8c29786bf0eb2))))) (q (q (q (q (w 0x1b2c2f58098850b 0x1d64191835d0ede 0x1be426a82850d7e 0x1b243ca840b071a) (w 0x28ba04cc0330a5e 0xc8c04c854b0072 0x17ac36086f90066 0x13543b786cb0b52)) (q (w 0xce29786bf0eb2 0xe601981a50a5d 0x18a04cc3d903a5 0x2640008705098a) (w 0x1f940198039020e 0x16aa019c52f0d7e 0x102437d82a50542 0x2b24083811f0132))) (q (q (w 0x1d5437c80330522 0x1e5435f876f0d82 0xf9c26a852f0d92 0xffc00185290b12) (w 0x10c424440338e06 0x123408a844f08a2 0x233c2708165048a 0xa2a01cc1b500ae)) (q (w 0x1d24135831b137a 0x13fc318836280c7 0x1f4208fc74904d6 0xeea0e9c47102ae) (w 0x2b241298555034a 0x69629986c90f2a 0x1c1425e81d3001d 0x1d24517860b10ae)))) (q (q (q (w 0xe1c191876f0eb2 0xe941ff852906b2 0x694191835d04c6 0x1d6436487950816) (w 0x14a42c485330d7e 0xf9c01983ff0006 0x6960de82d88007 0xa743a481550e09)) (q (w 0x142c18d85150656 0x1941ab835104ae 0x182c1ec8857001e 0x18c11e815c82ab) (w 0x2f400086fb0e0a 0x14a41ac838702aa 0x1d6436585a907fe 0x14cc36484630d7e))) (q (q (w 0x1be41ec81090dda 0xe1f380030066 0xc8c2f08b2d0c69 0x1d643a4811f09f6) (w 0x952019c76f0fca 0x561468289002a 0x1c143ca8ac90065 0x14c400086bf0d92)) (q (w 0xce001815b03ba 0xcc37d8a530005 0x5c0ce403387ce 0x5e11e81e503c6) (w 0x18e3b2836304ea 0x140c27f8911002d 0x1d643f2874900c6 0x14cc36586bf0b52)))))) (q (q (q (q (q (w 0x94c00086fb0e0a 0xc52983e70066 0x5e00087048007 0xce15982af0891) (w 0x16943814063862a 0x1ef208fc5810df2 0x47c37d41558b02 0x1094186829c823f)) (q (w 0x74e192897882bb 0x24440f1811b12f1 0x22ec28184ff064a 0x1d6436585a90e92) (w 0x9d629686bf0fca 0xc1412a81b1161d 0x17d431a86430c3a 0xfac145828d0542))) (q (q (w 0xc380428587da 0xa4408f85328523 0x2e7c088881a823f 0x9ac1ef828504a2) (w 0x1bec38282750b6a 0x160426a800304a6 0x118c36585a90bd6 0x286c10f84330d92)) (q (w 0xf2c4b8854d0a22 0xa4408f86f90a66 0x47e14885810f7a 0x1f943838b1f0e05) (w 0x9d608f85330d7e 0x229426f82a50be9 0x2b740a181af0bbe 0x21ec22e8a2f006e)))) (q (q (q (w 0x9ac38b82d5097e 0x90a142c76f0fca 0x21dc2e981870216 0x28bc50482a5052a) (w 0xb5425f88a51406 0x1ac414287070366 0x1afc36386190ede 0xc2aa85330d96)) (q (w 0x1c1408f82750866 0x47e067820a8007 0x9d655485791175 0x246c3a4861b0df5) (w 0x56c13a857914a6 0x9d63f288df0eb2 0x2aa20aec8bf02b9 0x1afc2d487e504ea))) (q (q (w 0xc381852b0d96 0xf2c29a897084eb 0x126445242858b02 0x2b742ef81af0bea) (w 0x21ec22e80370286 0x28bc3f2826b05aa 0xa14383876f097e 0x1afc36386b10522)) (q (w 0x9d4001815b0a5a 0xde00080038e0a 0x50e2b9881903ed 0x55601b81550521) (w 0x26213ac9a50c89 0xa4401b87bd083a 0x50c15c8572850b 0x26042888519046a))))) (q (q (q (q (w 0xa1401b83cb11ca 0xdc05e829102aa 0x47e0ab811e82ab 0xa160aa8b7d006d) (w 0x2fc00780cf0ca5 0xdc0018285016e 0x974227415582aa 0xa4611a8036850b)) (q (w 0x9d2142c1370509 0x24a4007427583aa 0x153c4d2885905b3 0x9d429281d502f6) (w 0x4dc00181550862 0x242c01b8155026a 0xdc05e80370522 0xd8c48d81d28007))) (q (q (w 0x79c32b86930e92 0x1540e9403784d6 0x5943a483631236 0x17ac3ac87e50476) (w 0x4743478685086a 0xda0aac3e704d6 0x16dc122848d07b2 0xf9c0aa8a3f1392)) (q (w 0x198a01bc42d023a 0xdc381415587ce 0x1c1a01bc6f90e0a 0xdc38041d382aa) (w 0x1c242be81d2806f 0x1c1401b800303a7 0x173201bc6fb0e02 0x2a446f82730282)))) (q (q (q (w 0xe042c582e70d26 0x160438486f90e06 0x14ea0f3c3cb0006 0x15fc1c089d1073a) (w 0xc0f384850e12 0x79e38280370796 0x79c39087fd13a1 0xde3de8003006e)) (q (w 0xc01b81d30e01 0x124c3da41d38e0a 0x136c51782f705e2 0x1a5c35586e71412) (w 0x6cc25f8b1f0fca 0x1cf438c87410e8a 0x74c01b857f0b02 0x82420640378006))) (q (q (w 0x401b41d380ae 0x16dc03041e78f7a 0x9ce2ed80648413 0x4240d882ff03a5) (w 0x9d60ee800083a7 0x4544854291806e 0x241408686f703a6 0x1c641ec80bd046a)) (q (w 0xa4439083e70006 0x79a0e9c0030e6e 0x50a148c1d30afa 0x144428c874b0572) (w 0x8d429c88ff06ae 0x41ec80bd0fae 0x22bc56f4143806e 0x189c35688290512)))))))) (q (q (q (q (q (q (q (w 0x1eb2173c2fd0bd2 0xa440a142f18c8e 0x2620a1c1d303ce 0xdc0008143021e) (w 0x10541cc83dc806f 0x23c07880e90562 0x2a8428187ce8133 0x23520a1c11d0496)) (q (w 0x132447341d3817e 0xa46194838883cf 0x2afa158c80b0681 0x15f41a543058d62) (w 0xfdc4e984208697 0xaa6154849e86bf 0x13241b5889304fd 0xe66234846b040e))) (q (q (w 0x27ca1ceca6309b9 0x94c37f43bf877e 0x12e025820a87bb 0x28ea1fbc24b122d) (w 0x11ba0c7c44b031e 0xa7220ac431140e 0xfcc213442f85ae 0xefe1f783be884f)) (q (w 0x21d221ac3f5174d 0x33400744558a0e 0x16242ba448981aa 0xf8611383e08933) (w 0x17f2263c18302bd 0x76c0534505817a 0x160c4f440a78662 0xc0618080388a6b)))) (q (q (q (w 0x128e169869f0945 0x183a2a5c4730899 0xf7c3cd457982ea 0x84423d8a168b17) (w 0xa5c1578ada8b4b 0x50c27f8b2a855f 0x16d623e89d88b57 0xdb204ec4730139)) (q (w 0xc3c500436d894a 0x176e1e6834e8b9b 0xe2e191838b06b9 0xed22efc2a71545) (w 0xf9c1da45f38556 0x1b043ae87f8876b 0x99c14445fd8a56 0x2d92318c96f0c37))) (q (q (w 0xb2c3da46398446 0x18f60558b688597 0x2ac056826f0b25 0xb5e16b82808c87) (w 0x194e25f897d10f5 0x1d42334c95b0811 0x255a339c247092a 0x241c360467d8752)) (q (w 0x147404e46918a66 0x17240738a78813b 0x10a407385ca8b93 0x172e1e586bb0bda) (w 0x108a2f6c29709a1 0x1a561f783bd877a 0x172a282c3cd0a09 0x34c41345cb86f6))))) (q (q (q (q (w 0x5bc0eb85748d37 0x1a8e1d5855c83af 0x1ed2339c3b30ce5 0x68426846bd9326) (w 0xd4a0d0c46b08ce 0xe042ed46d586fa 0xc8c59f835c8bb7 0x1bbe1f789ea8dcf)) (q (w 0xa721b0c4fb06c1 0x10c413c851b0742 0x11342388a048de3 0x97409b82851216) (w 0xcb410c46f78862 0x130c3cd470d9492 0x13e43e647119676 0xd4a389c55909f6))) (q (q (w 0x2a9a1a9c9e7154a 0x1c563e3875d10a6 0x1b8210dc1090435 0x1aea370c7c70eba) (w 0x251a35dc3810c66 0x103a38bc7910eaa 0x79a38cc2f50762 0xac352471b84f2)) (q (w 0x23c16e80848d4b 0x11f4253844885bb 0x1c861fc8a148e3f 0x1cc617f87970435) (w 0xdba36ac3290da9 0xdbe291846705ca 0x1cce17082e506e1 0x3d604480f5011d)))) (q (q (q (w 0x26d239ac42d1541 0x179451b43c98792 0x60431f45e59482 0x10c43404737830e) (w 0x3ac10a80f08e7b 0x9561508254842b 0x2852150c11d0e69 0x160c20f43ef87de)) (q (w 0x10c42a54307860e 0x1cd61fc82508a97 0x82a049c3e70125 0x115c09f82630fbe) (w 0xc44045445788b2 0x15e444a8ad488b3 0x12244af457986d6 0x1d160d881628e83))) (q (q (w 0x172e2bf839f0b95 0x10d61bf857f0869 0x194a3a8ca4f0849 0x21aa329c45d027e) (w 0x1123b2c52701a6 0x18b422e404585c6 0x18b613e89a688bb 0x8622b5c56b0811)) (q (w 0x6ac27040a5814a 0x1dae27f88888357 0x80428680cf14c9 0x1df6290807f0406) (w 0x86428d83a10aa5 0x1e5e06f80e88f07 0xd3a38dc5230e35 0x149c1bc47a387ae)))))) (q (q (q (q (q (w 0x187400a47ad81a6 0x16b62d68058802b 0x18762b984e30ae1 0x1ef628c81ff06f1) (w 0x1c6a3dfc2471089 0xb34144471b88e2 0x1f0e1f482ef0af6 0xa24147803504ed)) (q (w 0x1a6e086869a84ef 0x1f261f482ef0811 0x81a3e6c27d13ad 0x1f3e29381db019a) (w 0x27b44f0809f001d 0xb161e282c48faf 0x253a3efc25d1239 0xca41be89cf0fae))) (q (q (w 0x9415d825e8faf 0x92c24781049007 0x17fa082c7550f22 0x15741f687ef0556) (w 0x1b74517879b0ab6 0x151c30085a90ede 0xda427e83e09013 0x1b043ae86cb0b52)) (q (w 0xaa430f82549017 0x6e00d8185086e 0x24b212ac0d31451 0xdc428c826316b2) (w 0xc62154c0d306e6 0xc660ea81f303fa 0x87446c81eb1499 0xcb4288800b0862)))) (q (q (q (w 0x9fa051c0a30662 0x82c170821d819a 0x754006868108d2 0x297a196c5250862) (w 0x2dc04f88d903de 0x86410b832d0632 0x10c429280a30a36 0x2cc0fb40a383aa)) (q (w 0x5ec09a844b0326 0x28c0ea843102a6 0x75404f820a8167 0x7da04fc5250166) (w 0x64e09a844b0326 0x64c0bd821d0c89 0x1a0423482e1013e 0x149400680a30166))) (q (q (w 0x2352006c1d50862 0x236a04fc13714be 0xa6c0fb817b066a 0x112c13f8a5f0952) (w 0x1122051c009026e 0x129432a861d1496 0x9ec32284d1046a 0x55c34084690092)) (q (w 0x10c452c81d50a4a 0x2562059c00d001e 0x10c4059813714be 0x1439140b383aa) (w 0x14bc35f876f14c2 0x1c2a0f7c6ff0e12 0x5ea0f7c1ef0166 0x64c0fb84bb045a))))) (q (q (q (q (w 0x11342258a5f04b6 0x55c00781370146 0x149423484671136 0x28e00681d50862) (w 0x10c409a8a5f0325 0x124105419383aa 0x14940ab86810433 0x3400781d50862)) (q (w 0xe6c1ca841e843b 0x138c272851b053a 0xe1425d82170992 0x83c12d81f703de) (w 0x27c226844b14be 0x14940bd821d026e 0x28c25e81d50862 0x1a0204fc1930166))) (q (q (w 0x54c26786451682 0x28c0ea8431013e 0x119410c827e813f 0x28e264852503aa) (w 0x55c059c137001d 0x866425800e83df 0x11ac0f7c15703de 0x27c218800d0146)) (q (w 0x4dc10c40a38a4a 0x7bc2344219801e 0x149404f800d0862 0x124322889483df) (w 0x10c410c81570d02 0x7bc04f800d03aa 0x86204fc1ef0146 0x2e02051c431001a)))) (q (q (q (w 0x12ea0f7c52504fa 0x112c14e822d0992 0xa4492825b03ee 0x1132014c431001e) (w 0x5ec35080290166 0x11ac23381530326 0x28c00681d50a4a 0xa6218809f03de)) (q (w 0x54c3d585670975 0x1a84197817b0a36 0x297c12d81f7053a 0x3c09b844d0896) (w 0x340ea85250326 0x9e421881ef0146 0x1c1a006c09f0052 0x20a014c00d08e2))) (q (q (w 0x2e40164083865e 0x754292892c805b 0x113a04fc00d08c2 0x167c0fb40a3940a) (w 0x7ac11a80a28167 0x64e00286fe8147 0x86600684730e11 0x87607083f11581)) (q (w 0x27c37e81930431 0x82c0248b84813f 0x28a10cc1d5026e 0xa5c064800f04ba) (w 0x80c105804904fe 0x149404f81d50862 0x28e006847108c2 0xd4c2228b39070d))))))) (q (q (q (q (q (q (w 0x8640fb427b83ee 0x3423081d5017a 0x28e051809f0a4a 0xa141cb82bd0539) (w 0xf5c1aa42198fbe 0x33452486f104ae 0x1eec28d8219001e 0x28c13e82790652)) (q (w 0x7542188525013e 0xd541ea8552813f 0x28e1d0832904ae 0x8dc25983d90931) (w 0xa7417284150aa6 0xde41d0837b0146 0x334524870d111e 0x27c006847308e2))) (q (q (w 0x10c40ea83290a36 0xaf450240a38a4a 0x4dc14281f70aca 0x55c50e42198fbe) (w 0x2fc10c427d81aa 0x3c05b80a28433 0xca428d827d0432 0x11c40ea84310a4a)) (q (w 0x8cc0fb40a3801a 0x266c0bd4219826a 0x154a170c1d50a4a 0x1c341d082e10432) (w 0x216405b81d51492 0x2de06484310a4a 0xc662a9829b09a1 0x75409a823103ed)))) (q (q (q (w 0xa6437b89a2865b 0x146c05b82e10aa6 0xd4e292843103aa 0x11cc1a9821704f5) (w 0x75428d80a3001a 0x9ee19685250862 0x94414e83d506a9 0x86420a817b099e)) (q (w 0x27c13d854d0a9e 0x149421881d50a36 0x3cc0878afe8433 0xf5c1598357070e) (w 0x3ce2c28a0513fa 0x113c0798a8d0539 0x3ce195825103d6 0x268a0f5c3d50ae5))) (q (q (w 0x133c07981f7026e 0x1054170817b11ae 0x11cc0ea84310a4a 0x28c04f800d08e2) (w 0x47a051c219016e 0x4dc5d140f38a4a 0x2dc0ea80f3001e 0x5e60bc84d0823f)) (q (w 0x28a09ac1350969 0x10c412b8135023e 0x5e406782e0823f 0x2fc007815708de) (w 0x342388525023e 0x4d414b80b7013e 0x3ca08fc43104ae 0x8b4051417983aa))))) (q (q (q (q (w 0xa1437b81f70966 0x5e400780bf026e 0x2dc0ea8431023e 0x2de06a88d08147) (w 0x29e1988783014d 0x140ea85250dfe 0x3540c9411f8862 0x5e60ea88d5001e)) (q (w 0x34c37982310335 0x200c010860d020e 0x4dc0fb844f043e 0xbb424680f3001e) (w 0x11bc25e8a0909b6 0x10c4292817903fa 0x14051809f03aa 0x17ac18086190366))) (q (q (w 0x1b2423184730d96 0x11c429586c70d62 0x47c00684750052 0x57c09f820a823f) (w 0x5e60ea8525022a 0x866115823105c1 0x17ac08f817903ee 0x6cc0ea852b0d96)) (q (w 0x149405340298052 0xb62053c1d50862 0x149410c81f7026e 0x11d438780a703aa) (w 0x1c3c069800d000a 0x3423a80050052 0x167a014c0a30dfa 0xa40ea85251252)))) (q (q (q (w 0x1bfc06a859e814f 0xa405386fd000a 0x3423987090146 0x4dc11a80b28053) (w 0x75406a80a7801e 0xf7437e40b38052 0xa405180b3023f 0x2cc066811e8167)) (q (w 0x4d2059c0290146 0xb8414e82331522 0xe242a7841307e6 0xcc4447851b06f2) (w 0x28c059811f0106 0xa40068473013e 0x28e292843103aa 0x14940ea845f0415))) (q (q (w 0x58a006c00d0166 0x29a059c81b0dea 0x27c006846f02ae 0x149421881d50052) (w 0x944224400d8146 0x27e28c87a28053 0x28e15f82bb133d 0x206c37a86290be1)) (q (w 0x23f404440a78e0e 0x29e25e86f9014e 0x4d614b829907f9 0x12943a18a9506d9) (w 0x10341d48acc826f 0xa220bccac90816 0xb54164849f049e 0xa9452e42198bfe)))))) (q (q (q (q (q (w 0x1b043ae85df01b2 0x36629586c908c6 0x8641648aef0b25 0xd7419183250f6a) (w 0x2b0c34f879b06c6 0x1d643f782d30bee 0x1f2c1a142198ede 0x40606f81008457)) (q (w 0x2a2a116c3f50ec9 0x15fc31942338222 0x9ee2bf844084af 0x1bba0f3c47103cd) (w 0x15fc35d4285865e 0xaee293892c8533 0xd6a15fc3db096d 0x9e41b742d58786))) (q (q (w 0xb86086882685b3 0xaba04ec4310139 0x92c38b42af8572 0xcb629283988647) (w 0x115a1a9c1090e61 0x56c18043558a4e 0x1b842468a108603 0x1d74122833d0ac2)) (q (w 0x63407843578446 0x180a1adc023042a 0x2e5c354829507d6 0xdbe1d787f286bb) (w 0xb021c2c2f51695 0x270203ac075095e 0x2d44fd43878b02 0xe5e23e89ee816b)))) (q (q (q (w 0x1e6a1ccc31312a9 0x5ea163c2c9058e 0xb2628b81d90772 0xef21cdc22f0e95) (w 0x1e2455643a187e2 0x9fc0d043b9863a 0xf6e38e879e877b 0xf760ea820d0d99)) (q (w 0xcb21d1c0e10745 0xbf4533432d829e 0xb9c2158a5087fb 0x47432787910d16) (w 0x2e4c43b44138496 0xc7c1908af0882b 0xcca1a0c3470682 0xf64495433383aa))) (q (q (w 0xecc27f8612883f 0x2c1c3fc444192d6 0x11363ae8755093a 0x113e247867d05e5) (w 0x115e24d83b3164d 0x22a2156c1c30559 0xec42ff445f821e 0x6a43bf8b7288c3)) (q (w 0x161c4f14465844a 0x12be39b87f888df 0x25ea25ac0551275 0xa942ac44b78212) (w 0x6aa267c3b10812 0xec42fa41ab892e 0x1396153880489b7 0x219a2acc37b0d29))))) (q (q (q (q (w 0x22b426f43c5878a 0x1f3400744df8512 0x159e453887e8acb 0x6222f8c0bb0ecd) (w 0xfc41d1418989ce 0x139e1fd87ac8747 0xf601f803d0401 0x89c3fc818503d1)) (q (w 0x17d61d88b18807f 0x223230ec1370399 0xe74121461f8056 0xd2e1a5861c873b) (w 0xcb2092c8f50249 0x11cc3a782110592 0xd341ad42c98862 0xe9408684490896))) (q (q (w 0x25d42ae86ed091a 0x1b8c30c875d0436 0x1be42a38a610dd6 0x2b4437e86fb0446) (w 0x12f40e38a60865b 0x88c21884731332 0x71e1d7800d0df6 0xd940c7883b0131)) (q (w 0xa7204cc4310896 0x12a4253869b07f2 0xd4c376810d0132 0x132437c86ff03de) (w 0x169c05483370312 0x71c37d8223075e 0xb2400684bd065a 0x1c2c23984311332)))) (q (q (q (w 0x1bfc2c587408133 0x88c37086e314c2 0x1bfc40481e88313 0x24941a881ef0152) (w 0x1bf4014885d0656 0x88c0c483a5075e 0xac08a800d0df6 0x28ec0be84310896)) (q (w 0x2b3c4f184e30892 0x34264870b0132 0x11cc2188999097a 0x97415e899e8133) (w 0x11cc21887990cb2 0x10c428e8859001e 0x1ab41ab85a08313 0x6cc1118adf0b4e))) (q (q (w 0x11ba0c7c6fd075e 0xcb20e3c09907fe 0x266425e800d066e 0xe0c0e384730862) (w 0xd12195c1c707fe 0xcac385407380e6 0x28ea195c43100e6 0x17b45d2432d8976)) (q (w 0x122400781db0c8a 0x2664195837d03de 0x71c04c84730862 0x68c13180a6838f) (w 0x266428e84d10342 0xffc14b80630146 0x7c04c843108e6 0x71c12d854b0262))))))))) (q (q (q (q (q (q (q (q (w 0x10c452d899880c7 0xb6c18a40a388e6 0x29c0518088814f 0xffc23984311332) (w 0x1c2c0c786f88113 0x19644cc84bd0e0e 0x208c49280210b4a 0x264239843100c6)) (q (w 0x1bec0e380090016 0x15e40394063801a 0x8440a78acf1486 0x15e204cc4730862) (w 0xd9c30740a3931a 0x210c053c563139a 0x7bc4d789250896 0x2c1ff86b30706))) (q (q (w 0x18c04c800d14fa 0x29a0c7c43108e6 0x1ef40c7899f0966 0x11ac0d0829705ca) (w 0x1acc4d783830146 0x10c44cc83ff0a3a 0x28e04c806308e6 0xe7410f8b670ae1)) (q (w 0x29e26e86b50f2a 0xbf405381070ced 0x2384018c0890062 0x12342598023003e) (w 0x266425e899f0a96 0x18c04c800d14fa 0xc2044c43108e6 0x112c421848d0392)))) (q (q (q (w 0x2244928021004a 0x29f429c85110662 0xa5c39982e506f2 0x11ac0d0815303fa) (w 0x18c4cc84bd0a3a 0x7bc051800d0132 0xa72010c4730862 0x5d451d84b1078e)) (q (w 0x26640108279112a 0x26403184730862 0x86031811f001a 0x1c1a012c1fd0e65) (w 0x1e6400740218042 0x28ec2b1856910b2 0xca416c84d102ea 0x2641be809b03de))) (q (q (w 0x14742188473001a 0x22600086fe8063 0x84018800d00c6 0x18c23984311332) (w 0x15f4569834a8043 0xa8a010c0630042 0xc60068ad30722 0x24940ed83311399)) (q (w 0x18e239843103de 0xdd204dc2c9159d 0x241de40a383fa 0x208c0c88139052e) (w 0x10c428e899f0a96 0xdfc38040a788e6 0x17ac0cd85bc831f 0x156c05086dd020e))))) (q (q (q (q (w 0x7bc2fd81b30a8e 0x10c441182b30046 0x4e400f870b0e0e 0x12342a581150322) (w 0x3423986fb133e 0xdfc1df40a18df2 0xa7438081918afe 0x28413c899f0962)) (q (w 0x63c01286b28143 0x28423584670342 0x9623984310a3a 0x20e04183ef0b0d) (w 0x154a050c25b0539 0x146c51d81771646 0x3c12f83310572 0x7ec04182510142))) (q (q (w 0x340f789e30d66 0x9e423480d3004a 0x10c4239851d08ce 0x225422a4083831e) (w 0x112c51d806302ea 0x18e00684730862 0x18c15c87210539 0x34c041818f0e66)) (q (w 0x96010851d004a 0x146c19a800b1749 0x7ec14d80638312 0x27426883191352) (w 0xcb40ba8177112a 0x1acc218851d0afe 0x20e4f1800d08e6 0x27639780010b0d)))) (q (q (q (w 0x2e92041c2b90105 0xc644d482970312 0x5d40bb889509a2 0x20c2258a3b0056) (w 0x278c218809d0afe 0x29a041c00d08e6 0x15fc397409d801a 0x154c03140a18002)) (q (w 0xa5c14d832d02ee 0x119c0ab81fb04fe 0x28404e808308d2 0x10c428e89e30d66) (w 0x40a031c00d08e6 0x7ec0ff89af083a 0xcd42a9851b0107 0x97c196800b02ee))) (q (q (w 0xa5c14d82e305be 0x341c08b01014e 0x11cc234815708ce 0x154a04ec4310a3a) (w 0xd2419689cd02ee 0x218405382970536 0xe0c23984310a3a 0x2742c38a1f03f6)) (q (w 0x34031843308a6 0x11cc234815708ce 0x273204ec4310a3a 0x2c18c83350106) (w 0xba41968ba502ee 0x54c14b829b05ca 0x10c428e846b0342 0x20e1c0800d08e6)))))) (q (q (q (q (q (w 0x5d451d82b90659 0x10c40538083112a 0x274380800d08e6 0x224010802500c6) (w 0xc2012c00d004a 0x129422181cd09ae 0xc623984310afa 0x79a031c3810e01)) (q (w 0xf04080829d05c6 0x852041c4170822 0x5ec3808083021e 0x1c7c2548023004e) (w 0x14744cf854b0b6a 0x10c4239874f001a 0x187c27b40238062 0x3410a40838896))) (q (q (w 0x2bec4018031021e 0x160c04184a9094e 0xc62188473001a 0x2762a883951399) (w 0xcd4343821701d1 0x2940188417013a 0x2bec12f81d90016 0x20c25484a702f6)) (q (w 0x14741bf85831006 0x10c4239874f001a 0x8e01180630e02 0x9401185350e01) (w 0x26c04c40218042 0xdac03940218042 0x80c10085170d06 0x29ac0a782110a3a)))) (q (q (q (w 0x252c336402388f6 0xc61878428804b 0x2db436d8b7316ed 0x8e432b86e30fb6) (w 0x18e0828b6f0a8e 0x106c465819b0d89 0x23c435283a50832 0x207441e86790276)) (q (w 0x1edc0ea820f091e 0x8437c81b3017a 0x19fc37c40738046 0x8c03986fb0107) (w 0x20e011808280e7 0x20740f981151639 0x26637d81d50dfa 0x26e37f89310b3d))) (q (q (w 0x18a04ec22505a5 0x264054809b063a 0x1bf404186fb0ffa 0x18e010870300e6) (w 0x23a2039c1151039 0x16543da82250232 0x6cc11c83b30756 0x1c0c37f831d0df2)) (q (w 0x18c1c0837f0dfa 0x10a2031c0230042 0x20e08984270fc6 0x1d5432387e1087d) (w 0xf4c04185bd0bd2 0xdfc0c8811d0496 0x47c37c87030dfa 0x15fc01180210df6))))) (q (q (q (q (w 0x840f880630e16 0x18c385857f0046 0xdc2e586fe8107 0x84031870b0106) (w 0x1f1c09140638046 0xe9438a4083823a 0x33c46840838106 0x20b441c87b9001e)) (q (w 0x26610781d5116a 0x2d8a031c0630e0d 0x1f6c303868b075e 0x12242b2409b8c12) (w 0xf6430589cf0143 0x22c2052c37d0652 0x29e24480a103b6 0x1bfc33f80010e15))) (q (q (w 0x1bec38380210e06 0x601186f9041e 0x1bf4080c3d9129d 0x46605480ab020b) (w 0x41605480ad0209 0x23d40d9824b05e1 0x41408c859900c2 0x1bf2091c67f0e16)) (q (w 0x4ee12286d50496 0x14c1f241898152 0x63e38181b3023a 0x1bec00081230312) (w 0x1c1c0108703041e 0x20020c4c0230df2 0x16642f1823d028a 0x1c2c082811908a6)))) (q (q (q (w 0x1c1c01087030cfe 0x1bec00080230df2 0x6262808189041e 0x20da09dc13b0e05) (w 0x10f434785eb028a 0x63c2cc81890bc6 0x2a408e84530276 0x19fc38581050232)) (q (w 0x1be438380210e06 0x83c37d80010046 0x9e41fd8378820b 0x145432280650fd6) (w 0x104c2d541198a2e 0x1c0c28e86fd0277 0x6cc3858105014a 0x8437c87030cfe))) (q (q (w 0x83c37d87070046 0x8c37c40018002 0x3c0ab87e6820b 0x92c3b540a18142) (w 0x123c1d78713153e 0x14c09141458e06 0x6263e986fa8247 0x92c09d812307c9)) (q (w 0x48e0d9811d0a3a 0xca44e789df0b65 0x19fc38581230dfa 0x1c0c04c86fb020a) (w 0x34c39087070042 0xcc405341238a3a 0xc8c17340a18142 0x29e0328119074a))))))) (q (q (q (q (q (q (w 0x1bf4125813b0152 0x48c08480a50dda 0x19fc38585410142 0x1c0c08e851d0366) (w 0x41401080990df6 0x34c30781750e0e 0x29c40d40a18002 0x6cc09d83e50152)) (q (w 0x92c06986fb023a 0x28456881450e16 0x1c0c069860f02ea 0x1c1c010851d0132) (w 0x608283590002 0xde37e80370dfd 0x401b867f0e15 0x1c0c38380210046))) (q (q (w 0x47c38540378042 0xdc19b87030ea6 0x601087070002 0xde0a184ff07b5) (w 0x601180010df1 0x1c0400080990df5 0x7402f400180c6 0x76037831101ea)) (q (w 0x17e00088850e01 0xd72031c9ef023d 0x115c1158b6d148a 0x27bc37f831d0b82) (w 0x47426a84530a8e 0x191c37186570c4e 0x92c031870b0446 0x8438186fb0dfa)))) (q (q (q (w 0x21a428e8a390df2 0x423b87010b06 0x3c202fc05f0422 0x1a240714063905a) (w 0x1be3fb85010dae 0x17c28e807f0145 0x9cc17587ea80ff 0x1a342318a9d0dda)) (q (w 0x10ac0a180e30152 0xda04cc24b0df6 0x14fa01bc24b023a 0x26643a784c90fd6) (w 0x17c37c87030132 0x423b88690b8a 0xdf438586fd0042 0x22204cc00113d2))) (q (q (w 0x1c2c000847710d2 0x1bc55340898132 0xebc111824b0136 0x1be43818ad1023a) (w 0x27a42e2805f0042 0x11dc43486fb0112 0x1a24104406f8002 0x1b842ae86df0dae)) (q (w 0x140427e811d03d2 0x88c55381d10a06 0x2c424e81268133 0x4740f485b70876) (w 0x88c55381d10a02 0xd641ff8383066e 0x171437c80210e06 0x21a437d89e900de))))) (q (q (q (q (w 0x17c044800108ee 0x249c49f84b48143 0x17ac23186df00c2 0x284347868d0eaa) (w 0x74404c83b10752 0x4740f48aa70a06 0x11dc43486fb0446 0x1be401087030112)) (q (w 0xffc1c183370b8a 0x27a4037835900be 0x99410c40618002 0x133c5b98099908e) (w 0x1b742a383e70ab6 0x16a43b7862b0f2a 0x18430086070c12 0x1c0c03784d508a6))) (q (q (w 0x1bec111805f0042 0x224000847710d2 0x1be3e289ce80c3 0x22626482790fa1) (w 0x2860ea88b512c9 0x7bc2748169001d 0x17c00084771332 0x28e10887cf00c2)) (q (w 0x1b5c0f1879d0c2d 0x88c08e855d0136 0x10f204dc3af0df6 0x17bc27f80a900e6) (w 0x1b5c3ce86890c26 0x75405b85fb0aba 0x17c1d7809b041e 0x1ce2a386f90496)))) (q (q (q (w 0x53c12a85170145 0x1cc381409b8422 0x1ce01086ff0136 0x252437681c30039) (w 0x2ac410d89e1053a 0x20c30880d30e42 0x17ec03f87fd0112 0x1bf431688790652)) (q (w 0x14743818ad10df2 0x402f84770042 0x7601186ff00e6 0x184039c57d0e15) (w 0x7600e807f8002 0x93c2818b1b0339 0x191c4068aa703d2 0x1b8c37285eb0b52))) (q (q (w 0x5e2041c11d0dd6 0x19bc5b98829047e 0x4403e86d10bce 0x4fc0ab80c3001e) (w 0x114c3be87d1113e 0x266442e835909aa 0x1c0c0418a61097a 0x8c37c83370042)) (q (w 0x1fc1f382230a8e 0x423b805f003a 0xb0c2af875e8137 0x3c4e7806f074a) (w 0x10ac04d80f30a72 0x12f44cc85170a2a 0x1c0c42e808314c2 0x13540108453066e)))))) (q (q (q (q (q (w 0x88c030800108ee 0x151c02f801d07ce 0x8601186f900fe 0x1b440568afd00f9) (w 0x1e9c2ae85a704da 0x114c01086fd075e 0x741f3800109aa 0x1fc111805f0a8e)) (q (w 0xffc05083828043 0x1474107854100be 0x8437d800108ee 0x1ed2000c01d06b2) (w 0xdf41a7401d8b3a 0x15242b540218652 0x2ec00740238752 0x163202fc1010c16))) (q (q (w 0x1d844ba40618796 0x123c2278b3c80df 0xc6089803080fb 0x20c40758067062d) (w 0x20e41686fa80ff 0xd0204dc4c315e5 0x1b7403740a18f22 0x78c30385a90d16)) (q (w 0x28b42ad406f8446 0xf3405a40a3844e 0x124c0908650814b 0x147c41f40a7835e) (w 0xc61e88030816f 0xd3a075c6990539 0x1db45a140f584a2 0x4161eb80208203)))) (q (q (q (w 0xdc208cc4fb12c1 0x1b3c37d41238522 0x21402082d6824f 0x106022806b10a2) (w 0xa72042c4af0fdd 0x19c48e8259058a 0x1bea09dc10d0f8a 0xfcc18341438a0a)) (q (w 0x12941288742828b 0x55e42086fa829f 0x28a0b4c0f70f69 0x1734418418f8a06) (w 0x18a0c8c23301fe 0x8c437d4063817a 0x4ce09986fa817b 0x1bea0cdc1f50df5))) (q (q (w 0x7cc37d419d8e9a 0x71e0fb86fa835f 0x1bea060c1dd0181 0x7b437d40b98172) (w 0x2fe05f86fa8393 0x1bea096c12d0df5 0x75437d41cd841a 0x4be09786fa83ab)) (q (w 0x4e20edc1dd0425 0x77409e413983ba 0x79e11a86fa827b 0x1bea0f6c81d0df5) (w 0x235437d41ef83f2 0x32e06586fa83e3 0x1bea0f9c6790df5 0x240c37d41f59256))))) (q (q (q (q (w 0x7e64b286fa83ef 0x1bea0fdc8e30df5 0x271437d41fd8b3e 0x82651886fa83ff) (w 0x1bea106c7690df5 0x283437d420f871e 0x8ae3dc86fa8427 0x5a118caeb0df5)) (q (w 0x77410a401783ba 0xb601686fa83bb 0x1bea10ac7bb0df5 0x3437d41d383a6) (w 0x8ce19986fa801b 0x1bea11ac41f0df5 0x18c37d423987ba 0x1cac000872680c7))) (q (q (w 0x1afc3b78710849f 0x7a212ac6c70d62 0x16a436080ad10e2 0x14a418042598d96) (w 0x118c36585eb09aa 0x14ac36386b10d92 0x58c455828c84bf 0x9b630c802484cb)) (q (w 0x89c0af81810ff1 0x27e455d4273822e 0x1c2a13fc387073e 0x474191425384a6) (w 0x1f1c3c882b08523 0xac608b8b98852f 0x15744ba82ab093d 0x252c0bc42c58446)))) (q (q (q (w 0xb260d98af682f3 0x12a16bc68b121d 0x21dc27040498092 0x1b043ae80848097) (w 0xd415a40858a5e 0xf8c1d4840a856b 0xb6e1eb896285b3 0xb7e03380b901e1)) (q (w 0xdfc05b82850501 0xbd414440b78a3e 0x149c1544281848e 0x414d80b6850b) (w 0xcc40668378816f 0x2b431140cd8a4e 0x1de413b8321006a 0x91c3df8281068e))) (q (q (w 0x18f41a0428185fa 0x291c21b86e08537 0x1d741d782230ac2 0x2d4425b80588553) (w 0x18f42c786350b5e 0xeb414480350156 0xd617e88f70ef2 0x151427c89890ae5)) (q (w 0x243427c87c280b3 0x2432171c43f087a 0x1fb41a18223063e 0x25cc48642e58f22) (w 0x2432173c31f0676 0xcfc49186b9071a 0xb940f081df05ce 0x14cc36087910d7e)))))))) (q (q (q (q (q (q (w 0x2d4455c41df830a 0xa74186845e85cb 0x15c454885ba85cf 0x47a174c3cb0b22) (w 0x220445142f18006 0x92c16b864e85eb 0x49c00742d78bde 0x7543ea80830456)) (q (w 0x8e2093c1cd0bb2 0x49e09389a50172 0x183209dc0bb0275 0x8ae383870b0446) (w 0xe60ad85290071 0x12fc5a18b4f1585 0x1d741b486bf0ede 0x1c02183c5470d82))) (q (q (w 0x1be4078807d021e 0x9240e3820f11e2 0x242410f809d074a 0x1c1400687031202) (w 0x1bf43ae86b1060e 0x14b400286c10d8e 0x8ec2b6407d83aa 0x17dc08a86f90bc2)) (q (w 0x75410f81c7041e 0x1d745b986cb0bd6 0xc362a3852d0d82 0x211c1638b6b1555) (w 0x17f41d2849b1586 0x114c124830d116e 0x1d745b980050dfa 0x151c00687030d82)))) (q (q (q (w 0xc3629686bf0ede 0x2dcc26283b51759 0xa2a18cc5471552 0x206c0b2828d0036) (w 0x1c0c10486f90362 0x22dc2fe838b0632 0x1b2c2f5826b01b2 0x1f943ac86c10eba)) (q (w 0x1b2423186bf0ede 0x1bb418687050a56 0x1be411d84ea8037 0x87c0e3820f022a) (w 0x1b2c2f581d50036 0x864373401b8a56 0x1fbc14e82c30bfe 0x87c11283c505b6))) (q (q (w 0x1b043ae826b01b2 0x92436484630eb2 0x83e29586bf021a 0x1ec18582ad0119) (w 0xb6c076829d01be 0x1c02076c10d078a 0x22cc18984bd14c2 0x3b4041887d037a)) (q (w 0x5940af804f027e 0x4341248219030a 0x6a420240ed8ede 0x1c0c10486f901da) (w 0x17f41d2838b0632 0x92400d820f116e 0x9ac06c83370e0e 0x1b043ae86cb0bd6))))) (q (q (q (q (w 0x118c3b787e50eb2 0x1c1429586bf0d92 0x190400a401b861a 0xfb416740158c6a) (w 0x1dbc3ac82c7098a 0x6e00d870a81db 0x1f400d80050df9 0x6e1ac82f10e16)) (q (w 0x3a03ec1d504f9 0x8d20b2c07d10ba 0x79c0e38209924a 0x1f40b282150016) (w 0x2174104400b83aa 0x8540e3801b0dfe 0x287203ec1e703aa 0x121a0a8c0d502a2))) (q (q (w 0xf54278891d088a 0x134c14e83110956 0xfec1fc81a71036 0x4fc1bc815f02c2) (w 0xca429382bb0092 0x54408a86f901aa 0x1b2c2f581e7038e 0x1c1c0ea85290a66)) (q (w 0x149c0ce81cd0016 0x6c37f807d01aa 0x1624028400b8492 0x2c26a8249150a) (w 0x2e00d86ff0a52 0x1a8a028c2310df1 0x4c15a407d8a92 0x1ada009c28f0512)))) (q (q (q (w 0x6cc50485d704da 0x46608c895c82cb 0x21201dc03b0515 0xb642ff8295013a) (w 0x1b243ca810905f6 0x5c437c40858a5e 0x4be09786f8813b 0x1be20b8c59b0df1)) (q (w 0x6a4169416d82da 0x23ca0d3cb090486 0xe4c35e420989e6 0x1ab4355875d0fca) (w 0x1dc426c83b10752 0xbf42a3848f085a 0xec43b8420f897e 0x6c37f4231892a))) (q (q (w 0x3a211dc5270037 0x3a603381ef0fd2 0x8ec00d80d30339 0x8ee084870083df) (w 0x9b60f781570e11 0x20c00f89a10405 0x14840d7819b00ce 0x75438481fd001e)) (q (w 0x1bb413680cf0192 0x7e0f781070476 0xc241878af900fd 0x2e403389450732) (w 0x33c0cc800f00f2 0x7cc043407f8192 0x49c05c81f100ce 0x141c1d189a5158a)))))) (q (q (q (q (q (w 0x1e403f8203076e 0x2e4074407f83aa 0x41c03f8083134a 0x29dc0af401f803e) (w 0x1be410181b1027e 0x7c411c81150e06 0x1bfc0fe800f03da 0x1c1406980cf0192)) (q (w 0x1c2437680010a42 0x9b400f81ef03aa 0x19dc09981c6803f 0x67c0fe800f0106) (w 0x32c1fa81030086 0x1fe06981d5143a 0xadc0cb80810059 0xa740788133057a))) (q (q (w 0x2f403581fd001e 0x1a6c021807b01c2 0x2874065810301fe 0x1fca016c0d303aa) (w 0x2062a383a5047a 0x151c37e823d06dd 0x4ec0a8800e810f 0x1b4040808700c6)) (q (w 0xb41fc83fb053a 0x1fc11d87010dda 0x6c065810703aa 0x18e00f87fd0e12) (w 0x5ec024845516a9 0x3bc0a880df0712 0xa7416f806d001e 0x149c0ea83fb0fd6)))) (q (q (q (w 0xf1c0f380cb01a6 0x12640e181968103 0x1bb4040802c810f 0x2c00d81070476) (w 0x1ff438480630e16 0x1c2400d807f003e 0x2e00f87fd020e 0x1ed200dc4d309d9)) (q (w 0x1bb200fc92105b2 0x1e9c129402d8476 0x1fe000899080c7 0x3b2040c0c910b5) (w 0x155c51040bd84e2 0x1c216828307ee 0x1a5c3158a350df2 0x1d5448783b90cb6))) (q (q (w 0x94c18e8aad0cae 0x120c37c40078496 0x3b60df86f881d3 0x1be2078c1c10df1) (w 0x120437c41278252 0x66623f86f88253 0x1be20d7c4750df1 0x84437c41bf88f2)) (q (w 0x7160e286f88383 0x1be20ddc1bb0df1 0x17437c41b98372 0x16e02d86f880bb) (w 0x1be2096c12d0df1 0x51c37c41cd839a 0x5260a486f8828f 0x1be20a5c14b0df1))))) (q (q (q (q (w 0x4c437c412b8256 0x59e0b386f88263 0x1be20a6c14d0df1 0x56c0ac416b82d6) (w 0x4e60ad813882b3 0x122a09ec15b0279 0x56c24241ed82b6 0x56e0ad81da83df)) (q (w 0xe20edc4d50601 0xac43fc403989aa 0x14c59a41f1844e 0x18e135806283e7) (w 0x191c1ed86df1629 0x474125831d000e 0x160c44142118446 0x8ee50487468473))) (q (q (w 0x1a4076805d011d 0x9b60a6800e80d3 0x9f607881bb02f5 0x7ce42681f31051) (w 0x17a4029803b02c1 0x3a44f7403b8c4e 0x5161bf81448507 0xa3e38580030df9)) (q (w 0x212a156c3070a55 0x4c60d784310262 0x8041ef813f1281 0x12fc3f2876f16e2) (w 0xdc40228102856b 0x58e2f38162857b 0xae429f816f02a1 0x245078261056e)))) (q (q (w 0x15f4565847d0652 0x54659981628013 0x22720b1c14702f5 0x2d6a0b7c1170352) (w 0x832130c4bf0fca 0x6bc39e420d825e 0x16c4b342b98ff6 0x1ddc165879a8587)) (w 0x48421d42c7912e 0x89c24e888b093a 0x243c31889b2859f 0x16cc42d07ee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,139102516093015),(2,8120885333),(3,463926292795531286),(4,76473745654660274539110535),(5,426017),(6,15504023604),(9,15090913876957219430418),(10,54500619704674185173682656166128697360),(11,139095066730549),(13,633898146602654646518383493294),(14,940937193163647641531716321324),(15,945892580098392128303646736416),(16,1121517267924459716),(17,4612122919274396909628),(18,96718234970232388093124640),(20,71335183677961896652873934),(22,15033565217),(24,1153045214162165905),(25,1044961022799651021),(26,3925393993461042128875838316188794244479229956),(27,454910295165706260),(28,7464738912278545730738922889486353),(29,1873534831133229063),(30,12349153415),(31,14020912673427523215380),(32,8486398587000874860689),(34,15436669071),(35,9076770979996205637767),(36,135253286338695),(37,61147003104701658305468266212588126252),(38,1032519373351505860668500123689),(40,125906698272808),(44,107603732989098573951705156),(45,79723788034088),(46,79723788017704),(47,9335174016365934321798),(48,633901773527669425848832401568),(49,56631359103061),(50,1139531663681945745),(52,7674624745369370665000),(55,4612172462716038299684),(56,130868175544350745624223752),(57,141303956250748),(58,8892321549808993599661),(62,1711436583985127484),(63,1121515068900688019),(64,14094074003),(65,12685000756),(66,563016480384991249),(67,42041865988655076600860110466766217356),(68,8892375605649576943782),(69,8892267488468502978700),(72,162730472669201),(73,4612122918174616682528),(76,4605623889454112303172528637992748876554666028),(77,563012083278258266),(78,8560118009300698333224),(79,972894631259308211),(80,15384998935373962969094),(81,114859316620756203868667949),(82,123709555384467),(83,4169459613248996679725),(87,4501501001627026997318),(89,1333197440761012262),(90,120960776315027),(91,136904298946775),(92,10000310324),(94,1860055372493676623),(95,117107988668468),(96,954845044417790005),(101,14429610036),(102,122060220711059),(107,37783433354953239219011661),(108,68727597539398),(113,13134536697924198768681),(116,136905372803112),(117,633898146196763218805878522016),(118,97318390079528),(120,132503030833192),(121,15503605895),(122,69219120722233432773116110),(123,11807303344999421444116),(124,1531276106215890964),(128,37783101291041914310328400),(130,1121514519011107012),(140,33249039131141550169653268),(143,16980295892),(145,74961665957369359648735382),(146,1819630174875230240),(147,95118829854760),(148,136904835899432),(149,125905692565544),(150,90718635196456),(151,125905154768936),(152,1040457422299242536),(153,95118829854772),(154,123160269340877),(155,9335137995816192155860),(156,774709854475821097),(157,968391031698628741),(158,1026911433608568873),(161,123709488275508),(162,9187564039927376830671),(163,11745419304),(164,96218475716648),(165,127005338427432),(166,11208286248),(167,76473450461726245939486926),(168,34155954856757214356750344),(170,62129319977047),(171,16711335988),(172,1035923583015108649),(173,136351857418281),(174,633901773564549401548370428064),(177,102266125475880),(178,279807697917564024484348108832),(179,101716034101288),(180,792374715751518958205544955924),(181,8560081975006121230376),(182,8560118003803140194344),(183,10921301236434419949609),(184,9187586560124268249128),(185,3285036),(188,122416726306812380299231264),(196,139100570042420),(197,9445872497403912134830),(199,114859316620756205881958445),(200,8302034751044568924305),(201,14362288213),(202,1067474069577007252),(204,132506789388328),(205,828760198978109492),(206,135252279476276),(208,74357793388417197140459718),(210,596754806677446393188637089928),(211,1842148173012082720),(213,13577366650331427348521),(214,544968543280824337),(215,128108608659496),(220,97318524297256),(221,132503030849576),(223,132506789404712),(224,16711622696),(226,132503030603816),(227,846774597487591476),(228,103916265185332),(229,1878056575655616589),(230,12415565864),(233,8449568153646620778548),(234,1466420),(235,9445872506202891190422),(237,911223011752837792163388792849),(238,76170443977821176980406325),(239,164715276992707945446280564695102097104933),(243,16980090932),(245,9335178530960543686844),(246,1117024664621449257),(247,1080992019110461481),(248,114858873898860501151326216),(249,89464237132498771046973444),(250,990910129817288756),(251,68916889244808477129572404),(252,959367887646474292),(253,16711213108),(254,10000318516),(255,1031425481684066356),(256,12349390998),(260,89471357881989533371015204),(262,1031425479670136872),(263,4612194981816908390453),(264,37782732347147742702116905),(265,1139543212245655604),(266,117107988676660),(268,1022637608979109465279630458924),(269,1441205211099373585),(270,1013430322749120654),(276,68173814988844),(277,11807051246225162838048),(278,15101255893),(279,16980091054),(280,4612194981816639815757),(281,968375086095712308),(282,1139528917520515124),(284,9187586566721942233272),(285,111230473644491121359454249),(292,14295408692),(295,116556286443604),(296,1031444175731146949),(297,8322211925),(298,1697925786579361840),(299,9335174023513430990996),(300,1697903792789823493),(303,1031390842704961553),(304,15237839349686482034758),(306,54504352029562670621589363097424175112),(310,91819019894824),(313,114858873898860501151326246),(314,139103723774005),(315,99143944944950097314693188),(317,9335174023513430991036),(318,132503634845736),(319,9335137992516717682876),(320,462838519652468346161477211599417555656757),(321,1121528813467656232),(322,13208868674655000313959),(327,68177841807444),(328,15385039471619370033193),(329,27448451121),(330,224306412503116),(331,15384998935372755279892),(332,9335174029560744943764),(333,119998431797099968281878534),(336,31133566403653505653219348),(337,9335174030110769184956),(340,15385147562959034818613),(342,563016481458937943),(343,72846340956972236466946222),(344,10920963413135516311560),(346,124829560837025389836378215),(348,127008962560040),(349,14429864102),(350,8486502191785355509910),(351,1153060606586601646),(353,6493974569610130808872),(354,940944446718709459339522252844),(355,945894393487035984054451798060),(356,1657386792192319529),(357,427891447724302380),(359,4612235513113841410093),(361,3350572),(362,77380587557302186171629781),(363,3800484193329771479060),(364,487343506729533701417110764021195110711364),(366,7637744768020833730696),(368,122057334636689),(369,4259926949510707559706795387649645832416100388),(370,14094789715119852609604),(371,9445818456959176343758),(372,77380587534781988810170556),(373,1085494518219399313),(377,1837530776884428881),(378,4501514517374651056198),(380,1139540462862303411),(385,13577312605487772336145),(386,8620331124837915842704693195817036),(387,1697925786579558487),(401,1878056576125411364),(403,14757823148216879308818),(426,108206830817305544302059618),(431,8302025743848468381846),(432,1540298698364862486),(436,1711436586065731629),(438,1139543212379906212),(440,999917878962077846),(443,3121521),(450,1585320400853245984),(457,14020088513050473570349),(459,1121528813736173783),(461,1139548160517644462),(464,9445746396066469290144),(465,137454054760658),(477,4575211414528975290444),(483,16980336855),(484,77380144799408472895103136),(487,139103322218702),(496,11363757328498919055401),(503,9076811514592278274198),(507,1603340847884836949),(510,34155881083317010591031378),(514,504463088360718380),(522,51177793126411268944397662760982618132),(535,119860794851527),(538,139104932864215),(544,13135613073080762146893),(550,1878069770869030957),(556,8892253977669620867212),(557,108210962383546306989162503),(558,1481744757457207334),(560,14942425702990713929806),(561,3514697),(562,4612235513110284541984),(566,127005942497319),(592,74355727109816184658968663),(593,558506283889164332),(603,193520556818449),(604,31133566489221897969254408),(611,10920747237604623458342),(615,114860939934234693262360653),(621,14499703845221684691022),(623,61151141045592451034640000539163131952),(626,1711436586065436741),(627,118211594543302),(646,1071984270166614182),(671,1153060609002799278),(684,9445746396066402181280),(691,14094924823110016024646),(699,5132066196709777689115737393373368),(713,218254266122244),(714,62128246087728),(715,1914091971288031280),(721,34155881083315910609518624),(724,3547445),(726,1475820599486753849348),(728,1607818055877165076),(736,1477228511097069575),(737,3318039),(739,3318043),(740,42540427881791579993145869290943520917),(743,14611208448052101005353),(744,222657547345936),(745,3350817),(746,1153060608197533870),(749,1121520016569286852),(750,16643711061),(751,180326148710470),(752,3252519),(754,59485163849067053625190722897747181574),(757,3547433),(760,14295408774),(761,4021822604766240997454),(762,4612185974617385181228),(763,3244076),(764,220458121805900),(766,68727597793340),(767,222657145061452),(769,115465919339359775612452942),(770,1153058408234655928),(773,139102718173331),(774,1441214007192395808),(775,127005942448278),(777,1531279404817883218),(780,3547457),(781,1477237307995709508),(784,3318087),(790,1040450275608535175),(792,13209345994085242626116),(794,217709342736460),(795,7464689339363120663672111969443860),(796,563016480385048629),(797,1720437186371379251),(798,1787975784867209222),(799,66524480405536),(800,33853465129440271045066768),(801,14647178712021012488213),(803,15385039458423552778281),(805,16845684886),(806,563000536660877332),(809,1022646678099490402740873125958),(814,9335137996365679403184),(816,37783433323425292444385340),(817,62129319952471),(818,139103053717710),(819,4575224926977527496780),(820,29319919527918515213860884),(821,1153060608197492910),(822,1819630178901860384),(825,14021056788619625930829),(827,999894786331902102),(831,563012082606710825),(836,3449189),(840,68727597793372),(844,77380144799408473029337248),(845,122060220498065),(856,3481969),(865,544997684566949905),(866,16107307089),(873,34156213174251582665654304),(906,126035128835757662777286697),(908,1585335794821341216),(909,1085494519158989007),(911,9187564042126802657476),(912,1108005919353659542),(922,8449613206687674122437),(929,1085497268072390852),(930,1333088032240312328),(932,1540287703718486098),(936,633893310382759229058282627132),(938,3416421),(939,34156213174253781957345348),(940,3383639),(941,3800452665382459850760),(942,3416445),(945,3136320334185749331972),(951,3383679),(952,4612194984565821636688),(953,8744711522236567945300),(954,1153060609405583580),(957,544997683829129248),(960,4132570628150711140428),(962,3137889),(963,1724931989905735712),(965,37783433282875301464260644),(966,3800484194429417340950),(967,1603336998386032676),(968,3416405),(969,8191327264456402321558),(970,3514721),(971,846779545021481100),(973,210015110414430),(974,3449173),(976,1121520016703504534),(978,129660319658402142732058643),(980,29319845709414273399390228),(981,74357830281905344559308966),(982,122060220809414),(983,210014103650355),(984,4612194985664729186352),(985,9445872508951536042172),(986,49483258363948),(992,93096364737155510386991124),(993,14094789720068594458692),(995,3416373),(996,193520556802127),(1000,1071984270166769830),(1003,1121518367771648213),(1004,125352715100269),(1005,3514709),(1006,138544975421525),(1007,8449599695888791535749),(1008,1153060607592603709),(1010,3383655),(1013,16980353230),(1014,15384967400829514850324),(1015,3309612),(1016,3514711),(1018,37783433282875301464145940),(1019,208915598639164),(1020,208915598770236),(1021,15503515688),(1022,16711622708),(1023,3449161),(1025,14228693133),(1027,1540284404713799750),(1029,13909408043656387338281),(1031,36876406926329292692013126),(1032,1107986675081248918),(1033,3579082725450399875080),(1034,3579082725450534092808),(1035,31133418946813199999303688),(1039,1477242806694625348),(1042,12101573072442370629639),(1045,7674768860557446594696),(1047,1477236208819634246),(1049,1139548160047939758),(1050,8744698052668633661508),(1060,1153060608667197628),(1066,135252279476275),(1067,1031445275444158597),(1070,1745043),(1073,1387176308752261140),(1079,68010194893611054185111712),(1084,1121523864994226360),(1085,15237506057473788264470),(1095,118761685827731),(1096,193520556802065),(1099,499956189527375916),(1100,1860043277261791270),(1103,15235219606),(1104,1153060609606852813),(1106,1657386792527913008),(1113,1071953480082833553),(1115,68727597662268),(1117,544992186069606422),(1118,123710025187532),(1124,4612194981816438489136),(1134,8117414159882596286597),(1143,1135032458745126981),(1147,1531277205727518788),(1148,1585320401255964704),(1149,633901769136772302178475221033),(1152,1711436585461653564),(1159,1603338098971279396),(1162,1612345298024915023),(1164,1603336998922854436),(1166,990910129817288852),(1168,14094897806459651350560),(1169,1022576255403432186992226877477),(1175,544996034964373574),(1177,33853944789827131569438764),(1178,27112382505),(1179,16845832342),(1180,1531274456948449348),(1182,1531339877957410884),(1185,15235072150),(1188,8043753310768959438996),(1189,222657614962764),(1190,217709812637772),(1191,1121517267924459668),(1192,1107986675349504039),(1193,1080987069898653895),(1204,12987985061900917964832),(1209,563016480049487932),(1210,1711436586065690677),(1211,544988887400448032),(1212,12645591728132),(1215,9335178533710866424028),(1217,9445872513900143747292),(1221,101166815035527),(1223,74357424381469331744276614),(1226,34156213124709237045723168),(1227,9335178527112722612397),(1230,9445854497302611009720),(1233,10134634628),(1235,972895731307823239),(1243,33249260510085932839911446),(1245,1544791303614152742),(1249,563012082741321815),(1251,1837521980522930254),(1252,1603340847884836900),(1255,990910679573217413),(1256,1139547610023633080),(1258,6494042131851214160008),(1263,9076770979996205965462),(1264,1121518367436087446),(1272,9335137996365948010660),(1281,202317723713553),(1284,1657386792661942313),(1285,8892253978219376681096),(1292,1657454962584191024),(1294,118209446723734),(1297,9335174032860353724600),(1298,126457663250599),(1301,1032519373351505834276999733268),(1310,9335174032859749687509),(1311,13134545706772720951337),(1314,1842018980395655174),(1320,1603336999258464292),(1340,9445746396616225054880),(1344,116561924366501),(1346,1139534415213011092),(1351,93090608875582270105526292),(1353,138005219573910),(1357,29319882602901320300142598),(1358,1477234008655208465),(1363,11363649245956354228265),(1364,1612349146651205719),(1366,1540287703248683030),(1367,1603343596529541197),(1368,8892375605646690926742),(1370,792729752825872495),(1375,7464233777429770628539699872514124),(1377,52232641413164),(1378,123709689569425),(1380,1585320401457225760),(1384,136903760986196),(1391,1657386792662081584),(1393,122060287959187),(1394,11363649242107862130708),(1400,3320796782121629925382),(1401,563012083143884878),(1414,13134545706773861802025),(1416,1711436585126027349),(1417,544992185599803414),(1418,382835106928304134),(1424,563010433473847383),(1428,563012082741321798),(1429,1531279404348096532),(1430,1720442134777831503),(1432,188023401308247),(1433,1860048775423967270),(1438,1657386792527724585),(1441,1720443784716410974),(1442,1657386792661942317),(1443,77380587552798587014054061),(1449,53332689911852),(1454,74357793388417197140197542),(1455,1477295581440581649),(1456,116561924366473),(1462,14094852772111974023247),(1465,1711436586065633325),(1477,1819663165056491573),(1481,1387137825308483604),(1482,1783494178157273166),(1488,1657386792527716400),(1493,9445818463007429484711),(1494,115456917242673516021121068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6e12883d71239 0xb7e08e878f11f5 0xbc60df814b0f55 0x11244f8865d1501) (w 0x260c10b850f04fa 0x85e0cc84a50f66 0x10ac277883509e9 0x132c17881bb0fa2)) (q (w 0x4e20a5c1bf0296 0x4e65a3802b8056 0x1a642ac83c90539 0xe8445e41bb86f6) (w 0x12cc095844a84fb 0x804093826c85e3 0xeec13185de84db 0x53406a823285f7))) (q (q (w 0xa4c14a4233839a 0xd619e80348527 0xc06055833d0025 0xc0a184c07b0539) (w 0x742704303836e 0xc5200ecb111742 0x23c16e81970566 0x3b4047419780d6)) (q (w 0x2092047c10d00d6 0x67c0ac42b384de 0x2e446e81c682b3 0x1b0c12f87d88173) (w 0x10c0ac41b5836a 0x894005860c82b3 0x97e36586191016 0x1e2a16ec05315e1)))) (q (q (q (w 0x89431f430d8446 0x17400741a98352 0x1b4161422580b6 0xc3e09d829d001e) (w 0x2ec3ef4313821a 0xc5602087ac8177 0x25dc30c83ad0049 0x1bf429886cb0ef6)) (q (w 0x5a218cc70705fa 0xc0436585a90c32 0x1e541c288f9052a 0x14ac364846312ee) (w 0x2b8c034800e82d3 0xa6c086802f0d36 0xbb417f84010dda 0xf7c360879102d2))) (q (q (w 0x1e541c2894d07d2 0x14a41c4852b0d92 0x9bc22d406987fe 0x78c27e85010c06) (w 0x90c522833d02fe 0x18643da822101ee 0x1dbc3f286cb0b52 0xa5420584630d7e)) (q (w 0x103417785ff0d4e 0x1b243ca838511f2 0x135403480f78a56 0xc2404640698632) (w 0x1a603486fc811b 0x2360868a0b0119 0x282c046830b0539 0x28642ba408d838a))))) (q (q (q (q (w 0x1fba0b4c21f0482 0x17fc0b482930c6e 0x96401a81e50c76 0x14a4383858902d2) (w 0x1e4436585a907fe 0x1b243ca84630d82 0x18e438586c70d62 0xeb41d38407074a)) (q (w 0x14c435f876f0806 0x3c131888e806b 0x13c02d805d051a 0x41c2038035011a) (w 0xb429886c908c6 0xffc31c870b078e 0x23c15f8952806b 0xdc4112817502ee))) (q (q (w 0x10241ef8ae30d36 0x14a4383858905fa 0x91403a416987fe 0x1fec14583111562) (w 0x98c3f5829d037e 0xcc444789df131e 0x13c02d805d001e 0x34c2938169011a)) (q (w 0xb438583c7006a 0xffc29486390712 0x1b243ca8463020e 0xd637e80690a62) (w 0x1a6a02dc8630af5 0xb24382405d87f6 0x14cc36386b10e0e 0x17414e4069806a)))) (q (q (q (w 0x17625884b3078e 0x105203ac1cf1439 0x282426f84c3067a 0x10c421981b3167a) (w 0xe9c1d6866b02a6 0x155417e8523074a 0x14c0d98264811b 0x253455f829b097a)) (q (w 0x1f24204828107c6 0xbf4218843308a6 0x14a42c4808c82a7 0x1b1c35885a907fe) (w 0x14cc36484630d96 0x1e54360879102a6 0x1ac42aa852306b2 0x118c36585eb0d8e))) (q (q (w 0x1a401a85330d92 0xeb41808414811b 0x130c0a989c7074e 0x1e442d4823b167a) (w 0xbf421987950d82 0x1b2c2f586c70d62 0x18e429986c908c6 0x148c1ac8035011a)) (q (w 0x8dc2b7406980d2 0x1a4383408d8a22 0x13e43e189c680d3 0xdc07183230602) (w 0xb7c3814153823a 0x1d541ff85290b12 0xd403485330d82 0x1cfc477815282d3)))))) (q (q (q (q (q (w 0x1d5417e81690c72 0x118c35f876f0d82 0x1a401a85330d92 0x191c0c382e282a7) (w 0xc8c48c843f11ee 0x1cec154811d0496 0x1b043aa879102a6 0x1b2423186bf0ede)) (q (w 0x1a603480350a66 0x88414680f90595 0xbfc25b838503c2 0x42410d809100ae) (w 0x39422c829c81f3 0x1e434d80fb07f6 0x434069822f046e 0xfec08140e5878e))) (q (q (w 0x1ee08680d300f6 0xfa420181a7138d 0xa2416e828c82a7 0x5de578893c82d3) (w 0x16a44e38301151d 0xeb41d386c908c6 0x18640a980f7080e 0x1e920bfc5330d96)) (q (w 0x171c2c980c701b6 0x93419c80530b86 0xa2414687ef0bee 0x118c5c9805b059a) (w 0x8f431e85ce818f 0xa243e1826909fa 0x101c0bf80c7067a 0x18641d3815301ee)))) (q (q (q (w 0x1afc3b786cb0b52 0x31e29986c908c6 0x131413384f9125d 0x5040b040db965a) (w 0x5dc1bc40f780a6 0x31a0b0c26304de 0x1fac2b940c789aa 0x129403d80e5126e)) (q (w 0x56c376870b0e06 0x1864294863901f2 0x118c36087910bd6 0x1b2c06986c90f2a) (w 0x1b0406382910a66 0x1a41ac80350a66 0xf84553840480d3 0x3e60e08708818f))) (q (q (w 0x8040be81d902c5 0x130c3694163840a 0x12343f787b51296 0x8bc0bd857302fa) (w 0x80428981d9028e 0x43824177840a 0x12fc3558ade82ff 0x8fc09f817f1666)) (q (w 0xe940bb82010806 0xbf429383ad074e 0x1c1c07c870901a6 0x3a40e08a2282ef) (w 0x5dc38481878a3e 0x71403d831282ef 0x5dc37e41a790ba 0x3440e0820082ef))))) (q (q (q (q (w 0xca428f837d008e 0x7660e0887881a3 0xdf4068c0d100bd 0x18120bbc70902ee) (w 0x7861ff85870382 0x8ee0e081290a79 0xffc10785870e4a 0xebc394824f0a3e)) (q (w 0x1c2c0bb870903c2 0x3a40ec41e182ee 0x58e0b187ee847f 0x784384823f0df9) (w 0xa7c14e41e1875e 0x5dc0f0870a8483 0x4742d88a3e82ef 0x6cc17e88c883c3))) (q (q (w 0xfec39a424d8e0e 0x1c140f08703049f 0x844a782450152 0x1bf400082230fae) (w 0x5dc1d283af0e12 0x1ac45c9804a83c3 0x6cc30886150f8e 0x1ac42608a088097)) (q (w 0x1c22025c6150096 0xac224425982fe 0x12944c1850f13e2 0x2a44a786fc8057) (w 0x9a63848265874a 0x1c0c15084fd05e9 0x93c1be89a704c6 0x17c4383824507be)))) (q (q (q (w 0xe943eb8021129e 0x1c240bb82690dfa 0x99c4e3426984b2 0x1dbc3ff85670026) (w 0x1aac35784030fca 0xeb417e82c902ca 0x1c1c25f833d0156 0x1dbc3d78ae48027)) (q (w 0x282435b86ab0b52 0x1fbc169894b05e6 0x16a140c4bf014e 0x5940a985a90ede) (w 0xb2402586b70d56 0xeb414084bf05fa 0x9a43838013074e 0x4e12c81e102ee))) (q (q (w 0xa8406a804700e9 0x273c05a8245001e 0x1cb4194802106fa 0x2402f40478a3e) (w 0xd6456886fd0013 0x4c13283a5008e 0x9640bb81e10e12 0x1f5c1278020808f)) (q (w 0x861d2872d0e7e 0x192a025c37d0011 0x11f44c18bab01a6 0x14fc02587250ee6) (w 0x4c26a80210afa 0x11c1d281e10e12 0x15f423e802a8043 0x14fc0ba87030057))))))) (q (q (q (q (q (q (w 0x11e38583a50afa 0x118c01d86311535 0x1a1434687550fca 0x47401b833d147e) (w 0x4c0108047085a 0x5dc0f0870904b2 0x160c05b82e68027 0x9c0cb4021828a)) (q (w 0xb0c06e8225001e 0x5d4086806501de 0x9e03580ed046e 0x10d4009c0130e01) (w 0x70c06081dc8077 0x22c16082af04b6 0xa74253831100da 0x1fc390807b021a))) (q (q (w 0x11f428f800101a6 0x129c045801a808f 0x6e086831100da 0xcbc1fc83150d35) (w 0xe94010404b821a 0x14dc019402186fe 0x21bc512842f0f26 0x1e841f783710a2a)) (q (w 0x108c28f800101a6 0xce1fa837f0842 0x282435587e50509 0x16e39d8739097e) (w 0x16a02fc67f0e0d 0x108417680010066 0x43c02f83f506fe 0xec38583a50042)))) (q (q (q (w 0x21bc51240218026 0x704069879306e2 0x43c1bf83f50002 0x4e1d280130042) (w 0x80417881471021 0x39c0dd4021913e 0xce542827f0b02 0x572009c0130e11)) (q (w 0xee2c083f5021e 0x23c02080cd0449 0x802020c69b01da 0x6e44ea405b828e) (w 0x1ae107870280bf 0x3a03ac7dd0df9 0x1e1c596407f8262 0x1141bc408f85de))) (q (q (w 0xe8c070850701fa 0x8bc0c540b5865e 0x1a6c1fd830f0372 0x4341ec83c7004e) (w 0x3061e381a6804f 0x2872066c2db0539 0x1143d6851902b2 0x3561fa869a808b)) (q (w 0xf4c0198581042d 0x1c8433280f481bb 0x40a077c32913be 0xbbc30d4045808a) (w 0x2cb43c287c881eb 0x99c03880a081fb 0x205433d867104de 0xbfc0d881091122))))) (q (q (q (q (w 0x1e5c0bd407180ae 0x65a050c05f045e 0x28411780ed024e 0xb8202fc06700be) (w 0x9e41fd8379011a 0x148c02e81d70fd6 0xfa41f1830480bb 0x46412582470cea)) (q (w 0x1c241be86fc80cf 0x7040698020811b 0x8638181290a3e 0x9bc05680ab0b59) (w 0x168c3d48813036e 0x28612582fd132a 0x92c17e8b530cd1 0xbc02f800e81db))) (q (q (w 0x3f40408763044a 0x17e1bf84fb0636 0x19244a6864304c1 0x34c02f861307fa) (w 0x3b405480ad0382 0x12440508107005a 0x92c21680a70eae 0xbf438284bf0042)) (q (w 0x234383837f0002 0xdfc38087090026 0x8ec38140218e12 0x4382870b041e) (w 0xdfc28f87070b0e 0xdfc38080210e12 0x19c3d440218e12 0xa5a02fc2fd081e)))) (q (q (q (w 0x17c16486ad047a 0x438284bf0aaa 0x5840b4405f8dfa 0x1f2420483df07c6) (w 0x34c3c887ff0f2a 0xb2435686af0d6a 0x17e02f80ab05fa 0x1c141be86fd0a3e)) (q (w 0x50422e40678002 0x193431e826f0566 0x2060808231129a 0x1c1425f80670e16) (w 0xdf437e800105fa 0x116069804480cf 0xdfc38080670e0d 0x8638480130042))) (q (q (w 0x5c2033c1290a75 0x1c24010851f01f2 0x1c2401080d0811b 0x24e41ef81608143) (w 0x19bc204882f01ea 0x34c15a86250c92 0x124407680ab0382 0x28437e824b0eae)) (q (w 0x234381842d014e 0xbf425f80210a3e 0x1c2400087050e0e 0x19c035408d8026) (w 0x1c1c04685870e16 0x1c2428f80010e0a 0x3ba035c3ff0042 0xd52046c51f01a6)))))) (q (q (q (q (q (w 0xb2435580d30fca 0x234381842d097e 0x23638380010e0a 0x1dc424b8b530499) (w 0xbf400087050462 0x236046870b0e0e 0x1c12050c1050539 0x1bf4383800100be)) (q (w 0x20202fc51f011a 0x1c2c17e8705097e 0x1c1c04686fd00be 0x1c24000801300d6) (w 0x7040b8405f8042 0x43c1fa82bc80d7 0x17c010870101a6 0x8c2010c7090002))) (q (q (w 0x17e1f1894b05e6 0x27422882af16c1 0x5d407884a90256 0x23607282a28103) (w 0x2042053c47d03b1 0x704069808100b6 0x11f428f8001014e 0x277c12780a08103)) (q (w 0xdf406989e10e42 0xb82050c51f0652 0x12e1fc804b0386 0x14541ba8049131d) (w 0x11c15b871f0a2e 0x4025829d0a3e 0x14e4408404780f6 0x134c27881c3008e)))) (q (q (q (w 0x6c03683110116 0x1ec025829d094e 0x1bb4086808d01a6 0x1c0405086fd00e2) (w 0xe5c23e80810e0a 0xb1a00dc51f0002 0x1b8c3ce86890882 0xaa436b831f0d26)) (q (w 0x151c3fb8661059e 0x1bf40c3870b0446 0x4382842d047e 0x11c1418700808f) (w 0x82023c01b0e06 0x26384837d0012 0x2a439089df1291 0x88c2a387f501a6))) (q (q (w 0x47428f80090e16 0x8400d8703008e 0x1c241be83290026 0x12c12086348013) (w 0x23dc31e80d300f6 0x92c38282d701ea 0x44c07540718dfa 0xdfc05b85830062)) (q (w 0x3dc37680710e02 0x17ac23187db0122 0x1bf4586868f0d1a 0x1c14381811d0012) (w 0x4009801b008e 0x194a004c0210e12 0x4e13584bf0fca 0x6e13883ed101d))))) (q (q (q (q (w 0x10c43fd81af08d1 0x1fdc2f9855a8043 0x1e043cd40318a8e 0x195c371874916da) (w 0x1c63fd8ab0808f 0x2061c983770355 0x19bc2ad84cf018d 0x35a046c6d10c02)) (q (w 0x1ec401187b50136 0xbf411185470102 0xbfc40b40238366 0xae204dc10900ae) (w 0x1f42ff40a184c6 0x1b643278b8b0ce6 0x148403540a78446 0x1ac594870280d7))) (q (q (w 0x29a035c26b0702 0x16541f58af30b2e 0x5aa053c1b30cc6 0x2b6094866b0372) (w 0x1bfc05bc15502fd 0x1c1c00487010e12 0xba4073806081a3 0x111c11280ac80c3)) (q (w 0x10a445085db062e 0x141c285877514f2 0x175403380e70292 0x15fc1e9806104f6) (w 0xa642f883810c16 0x9ec16a85c880c3 0x7bc1c0857f07a6 0xa640308521147a)))) (q (q (q (w 0x1c2c08f870b0002 0x186384800901a2 0x2437f806b0e09 0x34403087090002) (w 0x4fc04f820a80cf 0xfc40a8829d04a2 0x13c415406b87be 0x8740358ac5053a)) (q (w 0x33c1af80770322 0xc2035c10f079a 0x1ab41f583ed0eba 0x1bb43628a030f62) (w 0xffc19b84bf00d6 0x19fc38181b30446 0x1c0c2908857001e 0x19fc1c080a5079a))) (q (q (w 0x2403386ff02fe 0x1c1c068870900c2 0x1ae00486fe80cf 0x1ed203bc0670df9) (w 0x18943fb83930bbe 0xfac0e080130da2 0x88c13586630036 0x1dc0bf8547063a)) (q (w 0x4e384806100d6 0x19c12c80a70df9 0x2437f801300c2 0xfa404740138e0e) (w 0x1861e4827c8037 0x19e29081c10a79 0x2740d2826d1021 0x108a035c225038a)))))))) (q (q (q (q (q (q (q (w 0x3a030c3cd00c2 0xe0403040118022 0x8dc0154061821e 0x1c242be83d91092) (w 0x26ea015c013094a 0x140c1058807027e 0x101203bc1cf0a02 0x1d744ba84e50562)) (q (w 0xd8c32f86570bd6 0x23e2a3826b0eb6 0xfb42628271015d 0x1862c18060813b) (w 0x267428485770a85 0x19e0748066813f 0x1c22052c7090026 0x42039c01300e6))) (q (q (w 0x7a40e880b1019e 0x61405185b902c6 0xea43da85f90bfe 0x1fdc2ad84cf165a) (w 0x16a43ae866f0dd2 0x197c32b87590fe2 0x1c240e085210446 0x151c00486ff07ce)) (q (w 0x41c035802c8023 0x6c230816280d7 0xd8c061806b0126 0xf9c13583ff1662) (w 0x70442e80110a8e 0x29403982230a42 0x964384801301d2 0x4637e80090dfe)))) (q (q (q (w 0x1e344db813f1569 0x22ca00dc42d04d6 0xa7425c84cd027e 0x3ec09a804f01c2) (w 0x6c06182e1034a 0x14fc0ba81bd00f2 0xac38183d9021a 0x1bb41ff80130afa)) (q (w 0x1c2400087050136 0x6e00486ff07ce 0x126c015c3a90f69 0x4742a3806f061a) (w 0x17d438a8656809f 0xb3c0278503100e 0x88c00486ff085a 0x2e4a027c4c50a8e))) (q (q (w 0x24cc2c9808d012a 0x156c26783a90c6a 0x16a43ae866f0aba 0x15432f86570eb2) (w 0x1354047836300a6 0x151c11183e70026 0x9ac590804f098a 0xc32027c0090dfe)) (q (w 0x31408d85bf09b6 0x2264046405392f2 0x201c19280530282 0xf9c00984d51662) (w 0x2c8426285470446 0x13c00486ff04d6 0x14c3ac808c80a7 0x88c1f3801309aa))))) (q (q (q (q (w 0x1dc00486ff0a8e 0x6c385804f0186 0x1bf4382826b0a42 0x1bfc00887090002) (w 0x18400940118012 0x1bf400887090e02 0x1bfc03182588023 0x19a00dc0110012)) (q (w 0x1c2400d87010b06 0x2e4c162404f8026 0x189c2d480538eba 0x14a02ac5470c5e) (w 0x1092029c5470f8e 0x4941ef810b16be 0x1540298611008e 0x13c087826b09aa))) (q (q (w 0x6c38080130b06 0x1a7414a85d3074a 0xc7404e83ab0bfe 0x151c38480010e0a) (w 0x2437f82530766 0x45c16240478022 0x189c2f5875d01ee 0xcf431e85c10c5e)) (q (w 0x2e542ff869d008e 0x4c26a83b30756 0x1c1418e809d009e 0x94c2a387090002) (w 0x11e00486ff0022 0xa1c32081410e89 0xcfc0b48b15048e 0x1e743ff8b31155a)))) (q (q (q (w 0x1b5c05585eb0eb2 0x1fdc32686dd0da2 0x13542a3809d008e 0x88c00d831d0026) (w 0x1bfc135801104a6 0x1c2400087050012 0x43828211009e 0x1bfc00882530e12)) (q (w 0x2d0a004c04f0012 0xfa42bd401180be 0xa9c13b40138986 0x6e01283e90c42) (w 0x172012c85d004d 0xf9c00d402781a6 0xbf43bd866d081e 0x9401a401b8012))) (q (q (w 0x1c0400482750dfe 0xe4c00987b4808f 0x1fdc2a383b10752 0xb4023870b0446) (w 0x14a438285890036 0x1b2c30c87010e0e 0x1afc3b786c10eba 0x14c4364879508c6)) (q (w 0x94385401b8012 0x1fbc16986ed0022 0x2d1401a83030b12 0x6c0aa84bf0dfe) (w 0x1afc363876f0d62 0x1c1c380853105fa 0x1eb2008c0090a52 0x1bf200dc0d30246)))))) (q (q (q (q (q (w 0x9a012c00900d2 0x14a401c86ed0b12 0x1b2423186cb0bd6 0xbf429886c70d62) (w 0x2400887010e0e 0x1c0c2c48a2a804f 0x1b0429483d9004e 0x1c04012870b0a62)) (q (w 0x68201cc0090022 0x38c131842b09ce 0x7b43818245103e 0x2a41ec8027123a) (w 0x1b043aa85290072 0x1c1c29886c908c6 0x94194870b0a46 0x1bfc00480110e02))) (q (q (w 0x9e382870b002e 0x2438c8b530ef5 0x1fdc20180228073 0x4c360875d0446) (w 0x14c435f876f0a8e 0x151c04080390012 0xbf43648795004e 0x2400885310e02)) (q (w 0x1b1c35882c90e0e 0x2400887010a62 0x18b42f840118e0e 0x2b12009c37b150a) (w 0x44c1fa8041078e 0x280c06a86ec8047 0x6bc01082f1097a 0x14ac36386b10862)))) (q (q (q (w 0x9e00485230e0e 0xe600887050e16 0xc7c1a382e50ccd 0x1c0c595824b155e) (w 0x1d543c883ff0072 0x118c35f876f0d82 0x24383852b0d92 0x1c1438580130dfa)) (q (w 0x9c38240398022 0x5d406a40278022 0x137a020c3d300ca 0x10436286ed036e) (w 0x148c38380d31286 0x2a401387030496 0x1fec00986fd0072 0x118c38280110e16))) (q (q (w 0x14ac36386b10d92 0x40a013c0090dfe 0xfd45ae81a3021e 0x1fec21881af0042) (w 0x88c480870301a6 0x4437f8523004e 0x14ac360875d0e0a 0x862010c0090e0e)) (q (w 0xda438184950142 0x1c142a389010ff2 0x118c35f86c10eba 0x24383852b0d92) (w 0x8400b870b0446 0x1c2c22980228043 0x12fc0088a030dda 0x14ac36386b10dfe))))) (q (q (q (q (w 0x8e00487070042 0x88c3a88ac50dd9 0x43c2c280b51406 0x15545a183df01a6) (w 0x114c00885290046 0x1b1c35886bf0ede 0x2437f84bf0a56 0xa3a011c0210e0e)) (q (w 0x843838005055a 0x1f02010c0230012 0x148c54940238b52 0x8c10f83d30ae6) (w 0x1b2c01b87030966 0x2429180210a62 0x183c00880130dfa 0x2544059401381a6))) (q (q (w 0x8dc020819505f2 0x4c054810f07a6 0x1b2c2f580d30c1e 0x840ad85230a62) (w 0x1c2c00880090a52 0x2b143a840138e0a 0x3fc2c280e10446 0x1bb408980d307ea)) (q (w 0x1bfc0098555036a 0x2438380110a52 0x17445c540138042 0x8ac33f870303b6) (w 0x186438383ff0a52 0x1b043ae86cb0bd6 0x1b1c35886c908c6 0x5c38580210a62)))) (q (q (q (w 0x4e00480110026 0x5bc37e8b0d0945 0x1b2c2f580d3045a 0x14a40ad86c10eaa) (w 0x282417b81b3114a 0x4400986ff097e 0x8429886c70d62 0xa3a011c7070012)) (q (w 0x240118027800a 0x1bb408880448047 0x1bfc5a181b507be 0x1afc3b787070022) (w 0x4c22980210a62 0x22008c0230012 0x4c0118011055a 0x192c1cd40118e0e))) (q (q (w 0x42009c17501a6 0x4dc10b40218066 0x12743fc40238b02 0xfd40224037844e) (w 0x1c425680128073 0x1fec012801381a6 0x10e2020c011037e 0x92c27f87ed0fc2)) (q (w 0x1bf401187031656 0x1e442c083cf0042 0x2429686c10eaa 0x440df87fb0112) (w 0x8402087008043 0x7940e782ba8043 0x10636585a90446 0x1fec02080210e15))))))) (q (q (q (q (q (q (w 0x1bfc00487050a5a 0x6fc3fd80128043 0x4e37f80110e0a 0x1c0c125814b0a7d) (w 0x1c04011858107a6 0x4400986fd006a 0x2437f87050a46 0xcec04b83268027)) (q (w 0x78c25e89230f36 0x101415d81cf0a1a 0x22dc15581730ff6 0x1c2c2a3822312ea) (w 0x1c140df84d50026 0x1b2c2d480210022 0x1afc3b786c10eba 0x4e00486ff0a5a))) (q (q (w 0x5f40df80d300e1 0x1bfc38280110026 0x1dbc56180988027 0x32403f40218a8e) (w 0xdc0388703019e 0x1437e802102fa 0x135445b87f90556 0x88c0088705037e)) (q (w 0x1b043ae80170e16 0x14bc36484630d7e 0x6a009c0090026 0xf7c1f183e905f6) (w 0x30437684b71122 0x118c00885290e02 0x2429686c90f2a 0x4401983370e16)))) (q (q (q (w 0xa6c2fb40178e16 0x72c155828904de 0x92c528863103be 0x374381842d07ee) (w 0x5c37e80350e02 0x1bfc00884d50e16 0x1f9436087550f22 0x14b436484630d7e)) (q (w 0xaa00bc0090026 0x1c02011c547165a 0x24540ef402b845a 0x1014216824b14a2) (w 0xac37e807d175a 0x22dc4ba82ab0046 0x1dbc00b85470446 0x1afc3aa875d0fca))) (q (q (w 0x4426a852d0d82 0x5e00486ff0026 0x6b2020c42d059d 0xcc06086ed005a) (w 0x2400b82210022 0x92c487402d8dfe 0x1c0406e87030242 0x4401686fd006a)) (q (w 0x1b043aa80170dfe 0xb600480130a5a 0xfec1fc82511005 0x59c0ee867708a2) (w 0x41c15d8205028e 0x73c121819901a6 0x12340c080a90e06 0xfc01b80a3074a))))) (q (q (q (q (w 0x1c2c2a388b70bfa 0x16a43ae8527005a 0x14b436586c10c32 0x1bfc00b817d0442) (w 0xc200bc0090022 0x36459888b70046 0x1d74002826b017a 0x1afc3b787590d82)) (q (w 0xb611180090a56 0x4c00b8005051e 0x63c40340358012 0x1d6413580378a8e) (w 0x1b043ae80350d7e 0xa3c29586cb0b52 0x2400b8013000a 0x2f45988030806b))) (q (q (w 0x1d64360875d000a 0x88c004852b0d7e 0x5c002828f006a 0x265a009c0090026) (w 0xa40c683c30a9a 0x12b4218847106da 0x81c09f81f2802f 0x7a40e781d10032)) (q (w 0x1c0c08e8aa70c8e 0xbac069860f002e 0x1b04008821b0dda 0x1b2c2d485eb0c32) (w 0x94294815b0a46 0x5e00480130a5a 0x5ea00cc71b029d 0x1b42a780870116)))) (q (q (q (w 0x4f4255831103d6 0xbac09d810d053a 0x1c0c08e80910dda 0x87c1ec83c70032) (w 0x14a41ff8025002e 0x14b436585eb0022 0x4e200bc0090026 0xdb42528743079e)) (q (w 0x160438d843108e2 0xf2c0268a848033 0x6438182df0dfa 0x1b043aa80110b02) (w 0x6600480130a5a 0x1c2c00c80170e01 0x34c42a80c6802f 0x88c4ba88b70556))) (q (q (w 0x4426a852902b6 0x1b043ae86cb0b52 0x151c29180130a5a 0x5e0048705002e) (w 0x2ec419898b001d 0x15ca00cc85d07b2 0x2724376848d01ca 0x64381811d0122)) (q (w 0x9406983d9126e 0x1b043aa85eb0022 0x2429686cb002e 0x153401d40198026) (w 0x1c0c25283d312fe 0x1c0401986fd161a 0x1b043aa80110032 0x4c004852d002e)))))) (q (q (q (q (q (w 0x4c294870b02b6 0x101200cc6ff0012 0x8c01586fd161a 0x88c4ba88b70556) (w 0x1d743aa801109aa 0x14b435f876f0d82 0x642a380170026 0xaea00bc0090dfe)) (q (w 0xf8413981cf027e 0x16a43ae80170032 0x14b436586c10bd6 0x5e00480130dfe) (w 0x1fe445b82ab0041 0x9cc0e7846c8033 0x56c2a380190146 0x135429487050446))) (q (q (w 0x1414786bf0022 0x1d7436585a90bd6 0x14ac36484630d82 0x860048013002e) (w 0x52011c0d90f69 0x1040f8803700ae 0x2cc405e80d9005a 0x16a42f580050a8e)) (q (w 0x1d64360875d0d96 0x14ac36484630d7e 0xa3c010826b0012 0x13540098017000a) (w 0x225a004c0090022 0x332008caa91662 0x34c006807b0096 0x85410640138012)))) (q (q (q (w 0x5600481cd0466 0x1eb402480cb001d 0x149c194825d049e 0x2411a800903aa) (w 0x92400940178e16 0x5c37f40138012 0xe384870b0006 0x15f423e87fd013d)) (q (w 0x72413d40218012 0x96004825713a2 0x1bfc01080b70e0d 0x1c2c00180250e02) (w 0xa944994003802e 0x8040a68214802f 0x8600481cd041a 0x25cc16885e50ab5))) (q (q (w 0xbc43d836109fe 0x85445d826b1626 0x8340618705043e 0x8400681cd00a2) (w 0x1afc3ae87590fca 0x5437f80030d82 0x1bb200ac52f0012 0x36c38380850026)) (q (w 0xc38287010592 0x1b1c35886bf0ede 0x3437f80150a62 0x2437f81430012) (w 0x2f459880228027 0x9ac29786bf0eb2 0x2400581a90043 0x54001800d0e0a))))) (q (q (q (q (w 0x5b2001c0090026 0x240a681cd007a 0xe00187088027 0x74c42e89a30339) (w 0xc29087fd03aa 0xf8c00b40038012 0x56490840b081e 0x4ca001c0030df9)) (q (w 0x240cd40178012 0x9600481c68047 0x2fa014c0090491 0x240ea402b8012) (w 0xbe00481e6805b 0x1ff2018c00902ad 0x2404140338012 0xde00480ca806b))) (q (q (w 0x7da01dc00903e9 0x24114403d8012 0x10600481f8807f 0x7fa022c00903f5) (w 0x2410940478012 0x12e004819c8093 0x622026c00903f9 0x24006404f8012)) (q (w 0x146004812e801b 0x2a029c0090259 0x240e6400b8012 0x15e004820c80ab) (w 0x2e202ec0090465 0x17402640098012 0x13202ec05500ae 0x64c38481290026)))) (q (q (q (w 0x15c028800300ba 0x54348401380aa 0x4fc263863e802b 0x17fc3f782bb126a) (w 0x1c0447c80db070a 0x1b2c2f5800b005a 0x1b243ca86bf0ede 0x1c1400180130a5e)) (q (w 0x1c2a028c709001a 0x12602887070092 0x4fc0af8183007d 0x14b436585eb0576) (w 0x6cc005802d0c7e 0xfe02487090026 0x5201cc10f0071 0x1afc3b78547075e))) (q (q (w 0x1c0429786c90f2a 0x2c00181a90866 0x23e438040158026 0x6cc12a801d15e6) (w 0x1d743c881a9002a 0x1ac436487950d82 0x2c001852f0d8e 0x3401c40158026)) (q (w 0x1c2401f80150026 0x4e0698030801b 0xa006c6ff001a 0x3a001c00d0bba) (w 0xc406780c9008e 0xe0018033005a 0x3638c81790fdd 0xc01783d90079))))))))) (q (q (q (q (q (w 0x149c02a804a802b 0x43454e86ec803b 0xf6401d8015048a 0x14b436484630652) (w 0x151c232800c802b 0x1b243ca80150e16 0x2c381801d0a5a 0x8a006c00301a6)) (q (w 0x1c0200ac02b00a6 0x1bfc37e8709001a 0xb643c0857a801b 0x92c3bd896900b2) (w 0xebc03a8703005e 0xcdc2058ac9074a 0x1dbc3f286c10eaa 0x1e5447c84630d7e))) (q (q (w 0xc005852f0d92 0xa242008612803b 0xdcc12582630636 0xf7c38183890036) (w 0x34c2938337003a 0x1b2423186c10f22 0x1c0400680030a5e 0x12a006c6ff0e12)) (q (w 0xc381401b8186 0x36009800c803b 0x4e3858045009d 0x1c22006c00d0dfd) (w 0x42011c00d004e 0x1d643f28795099e 0x1afc364875d089a 0xf9c216852b0d82)))) (q (q (q (w 0x4600187030a8e 0x149401680550405 0x1c2400887050ff6 0x16a008c00d0046) (w 0x1484250402b80aa 0xbe3818705005a 0xc0e0800107ce 0x7a008c011001a)) (q (w 0x133c35f876f0352 0x1d742a386c90f2a 0x2c1f3852f0d82 0x8c0088709001a) (w 0xf9c019802e8023 0xc0088001001a 0x268c015400d8e02 0xb400a804110ba))) (q (q (w 0x3c00b80248023 0x10c0bd8035009a 0xaec08180df033e 0xfd4087803701fe) (w 0x3437f802d01a6 0x1400886fc802b 0x52008c01500aa 0x240074017804e)) (q (w 0x1c1400c80f3043e 0x43c1e6885d0042 0x2dcc3648463001a 0xb4360875d0a8e) (w 0x5400e852d0d7e 0x5400286fd002e 0x6c00340098e12 0x1484000801d0e0a))))) (q (q (w 0x8e437e80150066 0x24290800d0066 0xa401240078e0e 0x178410481150dfa) (w 0x17ac10f83070bee 0x6cc365825f0c7e 0xb400580110a62 0x5c00a8005000e)) (q (w 0x544e18006800b 0x160028708800f 0x1c00280330025 0x1400087050e06) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h36 h44 h52 h58 h59 h63 h64 h76 h78 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3919 u12 12) u15 15) u76 76)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u91 := (R (R (R Z3924 u12 12) u27 27) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2695793 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u91 Z1388 91) u95 95),Z2437,Z3563⟩,⟨Z385,(R (R Z1814 u97 97) u100 100),Z2688,Z3773⟩,⟨(R (R u79 Z774 79) u95 95),(R u36 Z2030 36),(R u57 Z2927 57),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),Z2261,Z3304,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1511 32),Z2483,Z3649⟩,⟨(R u65 Z437 65),(R u37 Z1906 37),(R Z2777 u53 53),Z3820⟩,⟨Z901,(R u57 Z2074 57),(R u121 (R u91 Z3029 91) 121),Z4047⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3331,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1620 32),Z2579,Z3689⟩,⟨(R Z509 u76 76),Z1957,Z2812,Z3859⟩,⟨Z946,(R (R Z2140 u44 44) u58 58),(R Z3102 u122 122),Z4151⟩,⟨Z1221,(R u78 Z2359 78),Z3427,Z1221⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z1761 u97 97) u100 100),Z2630,Z3733⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1996 101),(R (R Z2885 u52 52) u64 64),Z3881⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),(R (R Z3184 u58 58) u64 64),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1305,Z2383,Z3501,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u91 Z1392 91) u95 95),(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z402,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2698 u100 100),Z3778⟩,⟨(R u32 Z797 32),Z2046,(R u121 Z2936 121),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u85 Z1103 85),(R (R Z2275 u76 76) u100 100),(R (R Z3315 u96 96) u127 127),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1525 u14 14) u29 29),Z2487,Z3654⟩,⟨Z459,(R u37 Z1911 37),Z2792,Z3825⟩,⟨Z921,(R u121 Z2093 121),Z3052,Z4120⟩,⟨(R u32 Z1193 32),Z2332,Z3339,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1724 36),(R Z2588 u122 122),Z3707⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 Z1961 37),Z2838,Z3863⟩,⟨Z968,Z2145,(R u57 Z3111 57),Z968⟩,⟨(R Z1230 u96 96),Z2366,Z3469,(R Z1230 u96 96)⟩⟩,⟨⟨Z285,(R u36 Z1772 36),Z2642,Z3747⟩,⟨(R u78 Z718 78),(R u101 Z2000 101),Z2894,Z3885⟩,⟨Z1037,Z2201,Z3198,Z1037⟩,⟨(R (R Z1314 u28 28) u58 58),(R u63 Z2390 63),Z3509,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1429 91),Z2462,Z3615⟩,⟨(R u1 Z408 1),(R u37 Z1873 37),Z2765,Z3784⟩,⟨(R u79 Z812 79),Z2053,(R u121 Z2940 121),Z4025⟩,⟨(R u85 Z1109 85),(R u37 Z2291 37),Z3320,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u78 Z1543 78),(R u121 Z2516 121),Z3661⟩,⟨(R (R Z481 u12 12) u14 14),(R u101 Z1933 101),Z2796,Z3829⟩,⟨Z925,(R u121 Z2106 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4133⟩,⟨(R u32 Z1199 32),Z2343,Z3378,(R u32 Z1199 32)⟩⟩,⟨⟨(R u36 Z148 36),Z1729,(R Z2593 u122 122),Z3713⟩,⟨(R u79 Z556 79),(R u37 Z1972 37),(R (R Z2856 u117 117) u127 127),Z3873⟩,⟨(R u91 Z979 91),(R Z2166 u122 122),(R u121 Z3150 121),(R u91 Z979 91)⟩,⟨(R u57 Z1245 57),(R u78 Z2370 78),Z3473,(R u57 Z1245 57)⟩⟩,⟨⟨(R u78 Z290 78),Z1782,Z2674,Z3759⟩,⟨(R u78 Z723 78),(R u36 Z2017 36),Z2908,Z3901⟩,⟨Z1041,Z2218,(R Z3207 u122 122),Z1041⟩,⟨(R Z1336 u122 122),(R u79 Z2412 79),Z3515,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1490 85),Z2475,Z3619⟩,⟨(R u1 Z420 1),(R u101 Z1891 101),Z2769,Z3791⟩,⟨Z896,(R Z2062 u100 100),(R u121 Z2944 121),Z4031⟩,⟨(R u85 Z1156 85),(R u101 Z2311 101),Z3325,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1548 u96 96),(R (R Z2562 u52 52) u58 58),Z3668⟩,⟨(R u78 Z502 78),(R u101 Z1937 101),(R Z2802 u117 117),Z3833⟩,⟨(R Z930 u81 81),Z2122,Z3097,Z4141⟩,⟨Z1214,(R Z2353 u14 14),Z3417,Z1214⟩⟩,⟨⟨(R Z162 u12 12),Z1756,(R (R Z2616 u52 52) u59 59),Z3719⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u101 Z1986 101),(R (R Z2880 u52 52) u64 64),Z3877⟩,⟨(R Z985 u81 81),Z2170,(R (R Z3179 u58 58) u64 64),(R Z985 u81 81)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u78 Z2374 78),Z3493,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u79 Z334 79),Z1808,Z2680,Z3763⟩,⟨(R u79 Z763 79),Z2025,(R u57 Z2923 57),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u85 Z1066 85),Z2222,(R u63 (R u31 Z3231 31) 63),(R u85 Z1066 85)⟩,⟨(R Z1340 u122 122),(R u79 Z2421 79),Z3522,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u91 Z1389 91) u95 95),Z2439,Z3564⟩,⟨Z389,(R u36 Z1822 36),Z2691,Z3774⟩,⟨(R (R u79 Z775 79) u95 95),Z2031,(R u57 Z2928 57),(R (R Z3932 u12 12) u76 76)⟩,⟨(R u21 Z1081 21),(R (R Z2271 u76 76) u100 100),Z3307,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1513 32),Z2484,Z3651⟩,⟨(R u65 Z447 65),(R u37 Z1907 37),(R Z2778 u53 53),Z3821⟩,⟨Z903,(R u57 Z2076 57),(R u121 Z3039 121),Z4115⟩,⟨(R u85 Z1171 85),Z2325,Z3333,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2580,Z3690⟩,⟨Z512,Z1958,(R u63 Z2814 63),Z3860⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R (R Z2141 u44 44) u58 58),(R Z3104 u122 122),Z4152⟩,⟨Z1224,Z2361,Z3428,Z1224⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1765,Z2636,Z3737⟩,⟨(R u78 Z651 78),(R u101 Z1997 101),Z2887,Z3882⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3186,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u63 Z2385 63),Z3505,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u91 Z1393 91) u95 95),(R (R Z2458 u44 44) u64 64),Z3570⟩,⟨Z403,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2699 u100 100),Z3780⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z2047,(R u121 Z2937 121),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3317,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1532 78),Z2488,Z3656⟩,⟨Z469,(R u37 Z1913 37),Z2793,Z3826⟩,⟨Z922,(R u121 Z2096 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4121⟩,⟨Z1195,Z2335,Z3341,Z1195⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1726 36),(R Z2589 u122 122),Z3708⟩,⟨(R u79 Z551 79),(R u37 Z1969 37),Z2839,Z3864⟩,⟨Z969,Z2154,(R u63 (R u57 Z3117 57) 63),Z969⟩,⟨(R Z1233 u96 96),Z2367,Z3470,(R Z1233 u96 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u36 Z1773 36),Z2644,Z3749⟩,⟨(R u78 Z719 78),Z2009,Z2898,Z3886⟩,⟨Z1038,Z2205,Z3200,Z1038⟩,⟨Z1325,(R u63 Z2394 63),Z3510,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1446 u76 76) u96 96),Z2467,Z3616⟩,⟨(R u1 Z411 1),(R u37 Z1879 37),Z2766,Z3786⟩,⟨(R u78 Z818 78),Z2057,(R u121 Z2941 121),Z4026⟩,⟨(R u85 Z1111 85),Z2299,Z3321,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1544,Z2541,Z3663⟩,⟨(R u78 Z491 78),(R u101 Z1934 101),Z2797,Z3830⟩,⟨Z926,(R u121 Z2109 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4134⟩,⟨(R u32 Z1200 32),Z2346,Z3408,(R u32 Z1200 32)⟩⟩,⟨⟨(R u36 Z151 36),Z1732,Z2594,Z3715⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 Z1974 37),(R (R Z2858 u117 117) u127 127),Z3874⟩,⟨(R u91 Z980 91),(R Z2167 u122 122),(R (R Z3155 u117 117) u127 127),(R u91 Z980 91)⟩,⟨(R (R (R Z1256 u17 17) u27 27) u29 29),(R u78 Z2371 78),Z3475,(R (R (R Z1256 u17 17) u27 27) u29 29)⟩⟩,⟨⟨(R u78 Z291 78),Z1783,Z2675,Z3760⟩,⟨(R u79 Z757 79),Z2019,Z2909,Z3908⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),Z2219,(R Z3209 u122 122),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53)⟩,⟨(R Z1337 u122 122),Z2413,Z3517,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1493 85),Z2477,Z3620⟩,⟨(R u1 Z421 1),(R u101 Z1895 101),Z2770,Z3810⟩,⟨Z897,Z2064,(R (R u121 Z2945 121) u122 122),Z4041⟩,⟨(R u85 Z1158 85),(R u101 Z2313 101),Z3326,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u31 Z1608 31) 32),(R (R Z2563 u52 52) u58 58),Z3670⟩,⟨(R u78 Z503 78),(R u101 Z1938 101),(R Z2803 u117 117),Z3835⟩,⟨(R Z932 u81 81),Z2124,(R Z3099 u122 122),Z4144⟩,⟨Z1215,(R Z2354 u14 14),Z3418,Z1215⟩⟩,⟨⟨Z173,Z1757,(R (R Z2618 u52 52) u59 59),Z3721⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),(R u101 Z1987 101),(R (R Z2881 u52 52) u64 64),Z3878⟩,⟨Z989,Z2188,(R (R Z3180 u58 58) u64 64),Z989⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u78 Z2375 78),Z3495,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u79 Z335 79),Z1810,Z2682,Z3764⟩,⟨(R (R u79 Z771 79) u95 95),Z2026,(R u57 Z2924 57),(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2250,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 Z1369 91),(R u79 Z2426 79),Z3524,(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u91 Z1390 91) u95 95),Z2444,Z3566⟩,⟨Z400,(R u36 Z1825 36),(R Z2696 u100 100),Z3775⟩,⟨(R (R u79 Z776 79) u95 95),Z2035,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R (R Z2273 u76 76) u100 100),(R (R Z3312 u96 96) u127 127),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1515 32),Z2485,Z3652⟩,⟨(R u65 Z450 65),(R u37 Z1908 37),Z2790,Z3823⟩,⟨(R Z906 u17 17),(R u57 Z2080 57),(R u121 (R u91 Z3040 91) 121),Z4116⟩,⟨(R Z1180 u95 95),Z2329,Z3335,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),Z1712,Z2583,Z3696⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u37 Z1959 37),(R u63 Z2823 63),Z3861⟩,⟨(R (R (R Z962 u17 17) u23 23) u27 27),(R Z2142 u58 58),Z3105,Z4162⟩,⟨Z1227,(R u78 Z2362 78),Z3443,Z1227⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u36 Z1770 36),Z2639,Z3742⟩,⟨(R u78 Z705 78),(R u101 Z1998 101),Z2888,Z3883⟩,⟨(R (R Z1015 u28 28) u52 52),Z2198,Z3192,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2387,Z3506,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1422 91),(R (R Z2460 u44 44) u64 64),Z3598⟩,⟨Z404,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2753,Z3782⟩,⟨(R u79 (R u78 Z805 78) 79),Z2051,(R u121 Z2938 121),Z4017⟩,⟨(R u85 Z1107 85),(R u37 Z2284 37),Z3318,(R u85 Z1107 85)⟩⟩,⟨⟨Z87,Z1533,(R u57 Z2490 57),Z3658⟩,⟨Z479,Z1931,Z2794,Z3827⟩,⟨Z923,(R u121 Z2100 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4122⟩,⟨(R u32 Z1196 32),Z2340,Z3351,(R u32 Z1196 32)⟩⟩,⟨⟨Z139,(R u36 Z1727 36),(R Z2591 u122 122),Z3710⟩,⟨(R u91 Z554 91),(R u37 Z1970 37),Z2842,Z3866⟩,⟨(R u91 Z970 91),Z2158,(R u121 Z3137 121),(R u91 Z970 91)⟩,⟨(R Z1234 u96 96),(R u78 Z2368 78),Z3471,(R Z1234 u96 96)⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1774 36),Z2645,Z3756⟩,⟨(R u78 Z720 78),Z2011,Z2906,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1039,Z2207,(R Z3205 u122 122),Z1039⟩,⟨Z1326,(R u63 Z2399 63),Z3512,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1481 85),Z2472,Z3617⟩,⟨(R u1 Z414 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2767,Z3787⟩,⟨Z883,(R Z2058 u100 100),(R u121 Z2942 121),Z4027⟩,⟨(R u85 Z1112 85),(R u101 Z2307 101),Z3322,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1545 78),Z2548,Z3665⟩,⟨(R u78 Z492 78),(R u101 Z1935 101),Z2798,Z3831⟩,⟨Z927,(R Z2112 u97 97),Z3088,Z4137⟩,⟨Z1201,(R Z2351 u14 14),Z3412,Z1201⟩⟩,⟨⟨(R u36 Z157 36),(R Z1737 u33 33),Z2613,Z3716⟩,⟨(R u91 Z558 91),Z1983,Z2859,Z3875⟩,⟨Z981,(R Z2168 u122 122),Z3158,Z981⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2372,Z3488,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u78 Z293 78),Z1785,Z2677,Z3761⟩,⟨(R u79 Z759 79),(R u36 Z2022 36),Z2910,Z3914⟩,⟨(R u85 Z1060 85),Z2220,(R Z3210 u122 122),(R u85 Z1060 85)⟩,⟨(R Z1338 u122 122),(R u79 Z2415 79),Z3519,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1496 u95 95),Z2480,Z3635⟩,⟨Z429,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771,Z3816⟩,⟨Z898,(R u57 Z2067 57),(R u121 Z3027 121),Z4042⟩,⟨(R u85 Z1159 85),(R u101 Z2317 101),Z3327,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u31 Z1609 31) 32),(R (R Z2565 u52 52) u58 58),Z3677⟩,⟨(R u78 Z504 78),(R u101 Z1939 101),Z2806,Z3854⟩,⟨(R Z933 u81 81),Z2135,(R Z3100 u122 122),Z4145⟩,⟨Z1218,Z2356,Z3422,Z1218⟩⟩,⟨⟨Z179,Z1758,(R (R Z2619 u52 52) u59 59),Z3722⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1988 101),(R Z2883 u64 64),Z3879⟩,⟨Z992,(R (R Z2191 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),Z992⟩,⟨Z1288,Z2376,Z3496,Z1288⟩⟩,⟨⟨(R u79 Z344 79),Z1811,Z2684,Z3765⟩,⟨(R u79 Z772 79),(R u36 Z2028 36),(R u57 Z2925 57),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1076,Z2252,Z3301,Z1076⟩,⟨(R u91 Z1375 91),(R Z2429 u127 127),Z3525,(R u91 Z1375 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z1391 91),Z2450,Z3568⟩,⟨Z401,(R u36 Z1831 36),(R Z2697 u100 100),Z3776⟩,⟨Z777,Z2045,(R u121 Z2935 121),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u21 Z1085 21),(R (R Z2274 u76 76) u100 100),(R (R Z3314 u96 96) u127 127),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1518,Z2486,Z3653⟩,⟨Z455,(R u37 Z1910 37),Z2791,Z3824⟩,⟨(R Z908 u17 17),(R Z2086 u33 33),(R u121 (R u91 Z3041 91) 121),Z4117⟩,⟨Z1182,Z2330,Z3337,Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1723 36),Z2586,Z3703⟩,⟨(R (R (R Z537 u12 12) u15 15) u27 27),(R u37 Z1960 37),(R (R Z2829 u23 23) u53 53),Z3862⟩,⟨(R u91 Z967 91),(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3106 57) 63),Z4163⟩,⟨(R Z1229 u96 96),(R u78 Z2365 78),Z3447,(R Z1229 u96 96)⟩⟩,⟨⟨(R u78 Z284 78),(R u36 Z1771 36),Z2641,Z3746⟩,⟨(R u78 Z709 78),(R u101 Z1999 101),Z2889,Z3884⟩,⟨Z1017,Z2200,Z3193,Z1017⟩,⟨(R (R Z1312 u28 28) u58 58),(R u63 Z2388 63),Z3508,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1424 91),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨Z405,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2764,Z3783⟩,⟨(R u79 (R u78 Z807 78) 79),Z2052,(R u121 Z2939 121),Z4024⟩,⟨(R u85 Z1108 85),(R u37 Z2287 37),Z3319,(R u85 Z1108 85)⟩⟩,⟨⟨Z88,(R u78 Z1536 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3660⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 Z1932 101),Z2795,Z3828⟩,⟨Z924,(R u121 Z2102 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4124⟩,⟨(R u32 Z1197 32),Z2341,Z3352,(R u32 Z1197 32)⟩⟩,⟨⟨Z141,(R u36 Z1728 36),(R Z2592 u122 122),Z3712⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 Z1971 37),Z2851,Z3868⟩,⟨(R u91 Z971 91),(R Z2164 u122 122),(R u121 Z3138 121),(R u91 Z971 91)⟩,⟨Z1235,Z2369,Z3472,Z1235⟩⟩,⟨⟨Z289,(R u36 Z1775 36),Z2646,Z3758⟩,⟨(R u78 Z721 78),(R u36 Z2016 36),Z2907,Z3900⟩,⟨Z1040,Z2217,(R Z3206 u122 122),Z1040⟩,⟨Z1328,Z2409,Z3514,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1482 85),Z2474,Z3618⟩,⟨(R u1 Z415 1),(R u101 Z1889 101),Z2768,Z3789⟩,⟨Z894,(R Z2060 u100 100),(R u121 Z2943 121),Z4030⟩,⟨Z1128,(R u101 Z2310 101),Z3323,Z1128⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1546 78),Z2560,Z3666⟩,⟨Z495,(R u101 Z1936 101),Z2799,Z3832⟩,⟨Z929,Z2117,Z3096,Z4138⟩,⟨(R u32 Z1202 32),(R Z2352 u14 14),Z3415,(R u32 Z1202 32)⟩⟩,⟨⟨(R u36 Z160 36),Z1755,(R (R Z2615 u52 52) u59 59),Z3718⟩,⟨Z618,(R u101 Z1985 101),Z2862,Z3876⟩,⟨(R u91 Z982 91),(R Z2169 u122 122),Z3166,(R u91 Z982 91)⟩,⟨(R u121 Z1271 121),(R u78 Z2373 78),Z3491,(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1791 u33 33),Z2678,Z3762⟩,⟨(R u79 Z761 79),(R u36 Z2023 36),Z2911,Z3915⟩,⟨(R u85 Z1062 85),Z2221,(R u63 (R u31 Z3226 31) 63),(R u85 Z1062 85)⟩,⟨(R Z1339 u122 122),(R u79 Z2417 79),Z3521,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,Z2482,Z3639⟩,⟨(R u65 Z434 65),Z1905,(R Z2776 u53 53),Z3817⟩,⟨Z899,(R u57 Z2070 57),(R u121 Z3028 121),Z4043⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3328,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u31 Z1614 31) 32),(R (R Z2567 u52 52) u58 58),Z3680⟩,⟨Z505,(R u101 Z1941 101),(R u63 Z2811 63),Z3858⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),(R Z3101 u122 122),Z4146⟩,⟨Z1220,Z2358,Z3424,Z1220⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1760 u97 97) u100 100),Z2627,Z3724⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1995 101),(R (R Z2884 u52 52) u64 64),Z3880⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),(R Z3183 u58 58),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1296,Z2382,Z3500,Z1296⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1813 u97 97) u100 100),Z2686,Z3769⟩,⟨(R (R u79 Z773 79) u95 95),(R u36 Z2029 36),(R u57 Z2926 57),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u21 Z1077 21),Z2255,Z3302,(R u21 Z1077 21)⟩,⟨(R u91 Z1381 91),Z2435,Z3560,(R u91 Z1381 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
