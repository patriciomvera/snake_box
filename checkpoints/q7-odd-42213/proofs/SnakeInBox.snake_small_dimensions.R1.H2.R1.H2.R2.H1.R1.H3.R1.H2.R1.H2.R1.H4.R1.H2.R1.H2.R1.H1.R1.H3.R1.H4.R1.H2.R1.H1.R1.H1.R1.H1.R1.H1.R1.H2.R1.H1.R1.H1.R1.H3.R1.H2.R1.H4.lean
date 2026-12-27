import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2676383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771959336) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 127008023044231) (lf 9076843046387410583718)) (node (node (lf 11342520455) (lf 123158724870216) (lf 11342520455) (lf 11342520455)) (lf 1450033) (lf 6375989319) (lf 1153052362061512880)) (node (lf 954862087049461892) (lf 1107989974220161174) (lf 990909030104334484) (lf 17249018049)) (node (lf 417827) (lf 141300197744801) (lf 123710025195735) (lf 3342703))) (node (node (node (lf 1597587) (lf 16912908340) (lf 1597587) (lf 1597587)) (lf 368675) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 112159850864772) (lf 125358687682646) (lf 112159850864772) (lf 112159850864772)) (lf 11879686313) (lf 53331750412361) (lf 1859795)) (node (lf 963870385950048390) (lf 35738222026805) (lf 9076798001593970114710) (lf 3178789)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 123710025212065) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 12175328519692063703106) (lf 1639370194860933196)) (node (node (lf 7674566190327676371080) (lf 16913301604) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 123709085556881) (lf 17181909224)) (node (lf 14631256219) (lf 1135012671898730668) (lf 53332555817045) (lf 3326257)) (node (lf 30239724216359) (lf 112713432342661) (lf 8634112179769926238370) (lf 1597603))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 7315497029) (lf 16040911055)) (node (lf 7748434236364146507923) (lf 103366241173652) (lf 14698602707) (lf 1139548160517701820)) (node (lf 794657) (lf 106115691405495) (lf 1135028616763703500) (lf 3342667)) (node (lf 100617059360903) (lf 47833655336967) (lf 1062977070777794724) (lf 1925283)))) (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 1646665) (lf 136904835916005)) (node (node (lf 11342520453) (lf 15772221512) (lf 11342520453) (lf 11342520453)) (lf 26941055115281) (lf 14027448519) (lf 1007667)) (node (lf 47832446984211) (lf 1531963) (lf 51682885648454) (lf 3162371)) (node (lf 1466531) (lf 141300197630113) (lf 123160269340878) (lf 9663963152))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 1044949476249747652) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 12953460905) (lf 44535388905489) (lf 16712130791)) (node (lf 10805747849) (lf 4362575925) (lf 4501428942933745877018) (lf 3162407)) (node (lf 95119098552453) (lf 1613893) (lf 123709890896033) (lf 16912613392))) (node (node (node (lf 1543577607) (lf 125357211287616) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 1925325) (lf 15906676909)) (node (node (lf 7674638256168252833928) (lf 16913317990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 14027399313) (lf 16980599003)) (node (lf 6241345549) (lf 4362592315) (lf 6510321749) (lf 3350935)) (node (lf 56627600613383) (lf 125908377247941) (lf 59380406698020) (lf 14228414548))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 15906513101) (lf 1076488969238724782)) (node (lf 46732801122323) (lf 1499191) (lf 51132995510293) (lf 8188182622)) (node (lf 4362346513) (lf 1581121) (lf 6510338139) (lf 3318163)) (node (lf 6715398561535624495238) (lf 98530627489893313900199942) (lf 61029808136231) (lf 98967321215016)))) (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 43985364631620) (lf 15638257865)) (node (node (lf 13490069641) (lf 123159530176596) (lf 13490069641) (lf 13490069641)) (lf 11215908654132681342992) (lf 14966972615) (lf 67076786634802)) (node (lf 47832446984199) (lf 12685107379) (lf 423386199232135190) (lf 3252619)) (node (lf 55528357437477) (lf 9445602264933595480224) (lf 53332555735073) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 1044949476249747592) (lf 909419)) (node (node (lf 113261375783055) (lf 15033262176) (lf 113261375783055) (lf 113261375783055)) (lf 1466419) (lf 123709085573321) (lf 16577781943)) (node (lf 10067542152) (lf 106115557187765) (lf 14832853147) (lf 3326247)) (node (lf 125905424130181) (lf 46734143692805) (lf 1153045214564941984) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1794243) (lf 139104127590605)) (node (node (lf 10134659219) (lf 2064619) (lf 10134659219) (lf 10134659219)) (lf 32988906012692) (lf 5839167571) (lf 141304224768189)) (node (lf 6241624085) (lf 4362592303) (lf 139103322218715) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 130307766132933) (lf 15033720928))) (node (node (node (lf 22541129293829) (lf 1597547) (lf 22541129293829) (lf 22541129293829)) (lf 16040468655) (lf 13758931085) (lf 15906709713)) (node (lf 46732801122309) (lf 34088551858198) (lf 414377900465750036) (lf 67077592039486)) (node (lf 12953329809) (lf 35738289143840) (lf 6510338127) (lf 3178861)) (node (lf 1384489) (lf 127007486189767) (lf 60480052314150) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 43985364615176) (lf 16712016101)) (node (node (lf 3020038157) (lf 15772319828) (lf 3020038157) (lf 3020038157)) (lf 106114751783057) (lf 14966972559) (lf 2023603)) (node (lf 14429642887) (lf 16845889723) (lf 999917328870719638) (lf 3350935)) (node (lf 29140078338053) (lf 565315) (lf 436900847076114464) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 647235) (lf 1958123)) (node (node (lf 44533509398537) (lf 126459138850916) (lf 44533509398537) (lf 44533509398537)) (lf 3959873587) (lf 14027448465) (lf 140754200477928)) (node (lf 221203) (lf 139101174472885) (lf 14698569883) (lf 3309867)) (node (lf 8412490009117514285188) (lf 97926090784102505085681668) (lf 1859683) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 5436448837) (lf 7449927759)) (node (lf 10403111059) (lf 103915996995749) (lf 5839151123) (lf 139104127525053)) (node (lf 423372451980984334) (lf 516155) (lf 139103322218701) (lf 3162443)) (node (lf 127005338443943) (lf 1630279) (lf 1062977070778040516) (lf 15436374118))) (node (node (node (lf 9740205138888510980100) (lf 2064451) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226767) (lf 1695823) (lf 1153052362330144976)) (node (lf 12147925125) (lf 105015642841255) (lf 121510330671253) (lf 17249050849)) (node (lf 123158188531856) (lf 106115691421873) (lf 778331) (lf 3211631)) (node (lf 216195324652584968) (lf 127007083520135) (lf 131407143297191) (lf 123156577386536))))) (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 7896134315035445444742) (lf 9076870068535266164902)) (node (node (lf 13490004103) (lf 125357748158536) (lf 13490004103) (lf 13490004103)) (lf 35737416622121) (lf 7449731143) (lf 1153051262549885104)) (node (lf 1237015) (lf 1107986125593821334) (lf 120960574849172) (lf 141303956119745)) (node (lf 811043) (lf 106115557105825) (lf 123710025162959) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 876603) (lf 128107132035269) (lf 16712016073)) (node (node (lf 112161729912964) (lf 126458199326806) (lf 112161729912964) (lf 112161729912964)) (lf 106114751766673) (lf 44535523123217) (lf 1859763)) (node (lf 10805764245) (lf 4362575931) (lf 1794139) (lf 3227941)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 123710025113761) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 1695949) (lf 1639370194860736556)) (node (node (lf 7674638247921714299016) (lf 15435915366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 14027432081) (lf 2056315)) (node (lf 119859250946194) (lf 1135011022429913260) (lf 6510321755) (lf 3227955)) (node (lf 56628003282983) (lf 125908377215173) (lf 1876069) (lf 13422362659))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 7315628109) (lf 16040911023)) (node (lf 1220629) (lf 99517749035156) (lf 14430134419) (lf 1153060608667254972)) (node (lf 4362346513) (lf 106115691372719) (lf 1826911) (lf 3178833)) (node (lf 127005875364007) (lf 56629748359175) (lf 1892455) (lf 16644333688)))) (node (node (node (node (lf 286727) (lf 12080144436) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 44535120453701) (lf 128108608659657)) (node (node (lf 13490004101) (lf 136352864600136) (lf 13490004101) (lf 13490004101)) (lf 35737416605713) (lf 14966989007) (lf 811091)) (node (lf 3691175943) (lf 4228358203) (lf 51682885648406) (lf 3187075)) (node (lf 1859747) (lf 869299194305052832) (lf 122610177982670) (lf 10939924496))) (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 936859236700815496) (lf 9150634525732254580904)) (node (node (lf 95667176464518) (lf 16913186902) (lf 95667176464518) (lf 95667176464518)) (lf 11879653521) (lf 53331750363153) (lf 16712130775)) (node (lf 87970997764232) (lf 4362575917) (lf 14967087323) (lf 3211559)) (node (lf 125905692598437) (lf 46734412161093) (lf 141302345474209) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 1695939) (lf 16980484301)) (node (node (lf 1543675923) (lf 16643981419) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 15101206673) (lf 16980598971)) (node (lf 4093911061) (lf 35738356211759) (lf 6510321741) (lf 3178821)) (node (lf 56628540203047) (lf 117111747289221) (lf 55531914428452) (lf 14362001443))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 14027432077) (lf 16040960233)) (node (lf 3556941829) (lf 30239992635415) (lf 50583239802948) (lf 8188182590)) (node (lf 6509830161) (lf 35738356260913) (lf 53332690001999) (lf 3162467)) (node (lf 8486322024707362447522) (lf 98531217785703672605851654) (lf 60480052543558) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 360328107062231048) (lf 15638257833)) (node (node (lf 110512261177481) (lf 125358553464916) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 16040714439) (lf 2056439)) (node (lf 12282159251) (lf 12685107355) (lf 122609976631495) (lf 3260675)) (node (lf 29139809902597) (lf 1153027620231053472) (lf 53332622934096) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 126456051843126) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 1044949476249731208) (lf 876643)) (node (node (lf 113261375774854) (lf 15772418144) (lf 113261375774854) (lf 113261375774854)) (lf 3691421747) (lf 14027448521) (lf 16577650871)) (node (lf 10738647176) (lf 139101174472891) (lf 14967070931) (lf 3162411)) (node (lf 125906229502117) (lf 55530236715013) (lf 9445746397716005126304) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 16913006656) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 1925339) (lf 139104127590573)) (node (node (lf 10403094675) (lf 16913465464) (lf 10403094675) (lf 10403094675)) (lf 29140413874196) (lf 6107603027) (lf 139105067180221)) (node (lf 2214813719) (lf 4362592303) (lf 139103053766869) (lf 3227975)) (node (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 130307766132901) (lf 15301640227))) (node (node (node (lf 40134925950981) (lf 1925315) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 14832738445) (lf 15906709681)) (node (lf 12147925139) (lf 30239925518358) (lf 50583239688212) (lf 17249050873)) (node (lf 15100813457) (lf 292768064666468384) (lf 6510338127) (lf 3195245)) (node (lf 26940786663461) (lf 113812943986823) (lf 131407277777095) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 12080472116) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 114912455614661) (lf 15638241481)) (node (node (lf 112709673787525) (lf 136353669906516) (lf 112709673787525) (lf 112709673787525)) (lf 12953460911) (lf 16040714383) (lf 2056419)) (node (lf 14429905047) (lf 16845856923) (lf 1108007568553951382) (lf 3211529)) (node (lf 55528894341157) (lf 581699) (lf 53332622835744) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 16912924726) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 745551) (lf 1925347)) (node (node (lf 2951623176328392572936) (lf 15301697636) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3691405331) (lf 123709085556937) (lf 140754200477928)) (node (lf 483355) (lf 139101174472877) (lf 16846119067) (lf 3326251)) (node (lf 8412526037914533249156) (lf 97926681079912863791333380) (lf 6913040483) (lf 548899))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 6241787981) (lf 7449927727)) (node (lf 12013723795) (lf 103915996995733) (lf 14430150867) (lf 1153060609606910172)) (node (lf 1318945) (lf 4228309039) (lf 139103053717709) (lf 3195211)) (node (lf 100616656707719) (lf 47834058006599) (lf 1062977070778040484) (lf 876579))) (node (node (node (lf 9731907719) (lf 2064579) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 5436465223) (lf 1153052362330144944)) (node (lf 14295408773) (lf 105015642742935) (lf 120960574963908) (lf 17249050817)) (node (lf 1335331) (lf 106115691421857) (lf 6376054863) (lf 3244399)) (node (lf 26391030841380) (lf 127008023109831) (lf 9076870068535266394310) (lf 125355600674856))))) (node (node (node (node (node (lf 286725) (lf 16912810024) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 110512261111943) (lf 126457259802696) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622097) (lf 5302181903) (lf 1007715)) (node (lf 3691175955) (lf 1107989974220062870) (lf 1761367) (lf 17248821441)) (node (lf 1351843) (lf 141300197728433) (lf 123160269373654) (lf 3187075))) (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 114912455598217) (lf 16712016041)) (node (node (lf 9961593105863934074886) (lf 14362173526) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460909) (lf 53331750412305) (lf 1728691)) (node (lf 10134659209) (lf 4094124085) (lf 6376104027) (lf 3309861)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 141302345490593) (lf 15771762704))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 1679555) (lf 16980484325)) (node (node (lf 7674638256168252850316) (lf 15772467302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 15101206729) (lf 1007707)) (node (lf 2214813717) (lf 1564735) (lf 6241869909) (lf 3277107)) (node (lf 30239321546759) (lf 117111478853765) (lf 59930162520101) (lf 13423108168))) (node (node (node (lf 13355901063) (lf 15301640259) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 14027432133) (lf 16040714415)) (node (lf 3556941843) (lf 846776247694688404) (lf 1744981) (lf 8255299647)) (node (lf 6509830161) (lf 105565935583406) (lf 53332690034775) (lf 3211601)) (node (lf 127005338427527) (lf 56630687948871) (lf 61029808365639) (lf 2064419)))) (node (node (node (node (lf 548871) (lf 13087703092) (lf 548871) (lf 548871)) (lf 97318121808009) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 110512261111941) (lf 16913072200) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 16040730831) (lf 811059)) (node (lf 5838659591) (lf 4501284810151336230938) (lf 47834259308566) (lf 3195139)) (node (lf 1351717) (lf 1153027620231151792) (lf 1843297) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 113259362508934) (lf 125359358771296) (lf 113259362508934) (lf 113259362508934)) (lf 12953460881) (lf 12396576851988690042896) (lf 16712130743)) (node (lf 87970997764232) (lf 4094074925) (lf 14832853203) (lf 3227943)) (node (lf 99517145063557) (lf 55530505183301) (lf 1153045214564942032) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 12885778496) (lf 4764803079) (lf 4764803079)) (lf 11879686285) (lf 1794255) (lf 16980484269)) (node (node (lf 3422740499) (lf 16644923512) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 8265082710607389065360) (lf 16846119099)) (node (lf 6241394709) (lf 4362592311) (lf 6241820749) (lf 3227973)) (node (lf 56628540137479) (lf 125907840311429) (lf 59380406452260) (lf 14362632278))) (node (node (node (lf 22541129293831) (lf 876611) (lf 22541129293831) (lf 22541129293831)) (lf 11879702695) (lf 14832738501) (lf 16040960209)) (node (lf 5704425477) (lf 34638307581975) (lf 50583239802900) (lf 8188051518)) (node (lf 6510092321) (lf 292768064666468384) (lf 6510338135) (lf 3309923)) (node (lf 8486285992611741450374) (lf 98531217821735768159698950) (lf 60480052543526) (lf 105564391079976)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 1044931881915957412) (lf 40136872591368) (lf 136904835915945)) (node (node (lf 13490266249) (lf 126458065109076) (lf 13490266249) (lf 13490266249)) (lf 97318524493969) (lf 13893165199) (lf 2023651)) (node (lf 14429642899) (lf 16845873339) (lf 122609976533143) (lf 3293443)) (node (lf 55528894308389) (lf 1153027620096835744) (lf 436900847076114464) (lf 9664225296))) (node (node (node (lf 10000343173) (lf 12214689846) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 647245) (lf 1007723)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 15101206735) (lf 1117028512710705334)) (node (lf 10738630792) (lf 139100906021045) (lf 16846151899) (lf 3195179)) (node (lf 125906229436549) (lf 55531042086981) (lf 1153045214564843680) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (lf 12013707411) (lf 270245118056103956) (lf 5704933395) (lf 141304224653533)) (node (lf 4228128791) (lf 532543) (lf 123709890928845) (lf 3293511)) (node (lf 100617059377319) (lf 8412670170696942895236) (lf 128108474179749) (lf 15302156388))) (node (node (node (lf 40134926016521) (lf 16643981379) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 15906480269) (lf 15906513073)) (node (lf 14295408787) (lf 34088551759894) (lf 121510330785941) (lf 141304224751841)) (node (lf 15101075617) (lf 35738289045536) (lf 794719) (lf 3309933)) (node (lf 22542605918217) (lf 127008023060679) (lf 128108608413863) (lf 116559507521576)))) (node (node (node (node (lf 1597575) (lf 15772057652) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 128106595147973) (lf 15638241449)) (node (node (lf 112711552868493) (lf 16913170516) (lf 112711552868493) (lf 112711552868493)) (lf 11879702673) (lf 8781650092566125265038) (lf 2056403)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 1108003719927611542) (lf 3326217)) (node (lf 55528357404677) (lf 680003) (lf 53332488618016) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 876623) (lf 2056427)) (node (node (lf 88520417992841) (lf 15772450916) (lf 88520417992841) (lf 88520417992841)) (lf 92484965266054652776169490) (lf 14027432137) (lf 17181909238)) (node (lf 12483518610) (lf 139100905971885) (lf 9224371956933029675162) (lf 3178801)) (node (lf 8412526040113556504708) (lf 117111747322053) (lf 106993846205060452603936802) (lf 1597475))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 7315529805) (lf 7449731119)) (node (lf 14161207443) (lf 103915996881045) (lf 14698586323) (lf 1153060609606910140)) (node (lf 270353) (lf 516151) (lf 1008927827197329612) (lf 3244363)) (node (lf 127005875314855) (lf 56630151028807) (lf 1044961022799544484) (lf 1925155))) (node (node (node (lf 92918464454791) (lf 116561655005256) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 6376005711) (lf 1071986469257216176)) (node (lf 14295670933) (lf 855784546461073558) (lf 120960574963860) (lf 141304224555201)) (node (lf 303139) (lf 106115691323553) (lf 778327) (lf 3285391)) (node (lf 22542538801160) (lf 118211393151111) (lf 9076870068535266394278) (lf 126455112319016))))) (node (node (node (node (node (lf 548869) (lf 100067638165556) (lf 548869) (lf 548869)) (lf 128104447402149) (lf 8486466157489704943750) (lf 15638257893)) (node (node (lf 9731907717) (lf 13422649416) (lf 9731907717) (lf 9731907717)) (lf 35737416605737) (lf 7449862223) (lf 1007699)) (node (lf 5838659603) (lf 9076653868811560468630) (lf 52232641372183) (lf 1157563659344150720)) (node (lf 1368227) (lf 141300197728417) (lf 123160269373646) (lf 3219847))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 128106595131529) (lf 15638012073)) (node (node (lf 113809185431687) (lf 15772336214) (lf 113809185431687) (lf 113809185431687)) (lf 11879686289) (lf 53331750395977) (lf 1126035161941164210)) (node (lf 10805764233) (lf 35738221977645) (lf 8255152219) (lf 3326245)) (node (lf 99517413531813) (lf 1859779) (lf 141302345474257) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 3984766962290204639244) (lf 1794253) (lf 15906676941)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 123709085524113) (lf 1007675)) (node (lf 4093861909) (lf 35738356244535) (lf 53332555767885) (lf 3309885)) (node (lf 56628540153895) (lf 125907571875973) (lf 59380406698052) (lf 14227767331))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 14832771277) (lf 131407143362735)) (node (lf 5704425491) (lf 103366241058964) (lf 51132995624981) (lf 7449862207)) (node (lf 6510092321) (lf 105015844192430) (lf 6510338139) (lf 3293521)) (node (lf 127005875298439) (lf 56630687883271) (lf 56631493189671) (lf 2064547)))) (node (node (node (node (lf 9518817198302440767492) (lf 109963242962996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 44535120453641) (lf 16712016103)) (node (node (lf 11342585993) (lf 117661971955796) (lf 11342585993) (lf 11342585993)) (lf 11215841098488869093392) (lf 14027448463) (lf 679987)) (node (lf 5838921751) (lf 12819341499) (lf 51682885550102) (lf 3227907)) (node (lf 29140078370853) (lf 1153027620231151776) (lf 53332690051153) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 1044945627757707400) (lf 893035)) (node (node (lf 927837190414786694) (lf 126458870415456) (lf 927837190414786694) (lf 927837190414786694)) (lf 7084346957107568115856) (lf 12396644407632502292496) (lf 16577781975)) (node (lf 10738647188) (lf 11658630518499585720364) (lf 16846135515) (lf 3309863)) (node (lf 125906229469349) (lf 55531042054213) (lf 1013431976714698912) (lf 12080021539))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 1925327) (lf 15906480301)) (node (node (lf 3025491222364862709779) (lf 2064491) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988906012708) (lf 1728595) (lf 1135045110511911098)) (node (lf 6241624097) (lf 4362592311) (lf 123709890978005) (lf 3342661)) (node (lf 88858040197222780681601030) (lf 125908377182341) (lf 130307497681093) (lf 15033172003))) (node (node (node (lf 40134925950983) (lf 1925187) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 15906480325) (lf 16040730801)) (node (lf 5704687637) (lf 34088551858214) (lf 46734747664404) (lf 7382745150)) (node (lf 53330676293649) (lf 35738289143856) (lf 6510338135) (lf 3342691)) (node (lf 8486322024707295297670) (lf 118211393167559) (lf 56631426072614) (lf 11274838056)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 43985364631560) (lf 128108608430249)) (node (node (lf 7379454313395251101828) (lf 14227955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702697) (lf 16040845519) (lf 2023635)) (node (lf 12282159239) (lf 12819325083) (lf 1108007568553951430) (lf 3326211)) (node (lf 55528088969221) (lf 1597507) (lf 53332622934048) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 630851) (lf 1941739)) (node (node (lf 44533509398543) (lf 16913268832) (lf 44533509398543) (lf 44533509398543)) (lf 3557187603) (lf 123709085573265) (lf 2039929)) (node (lf 1269787) (lf 106115557138605) (lf 14967070875) (lf 3244331)) (node (lf 6641602578041397330052) (lf 55531042021381) (lf 1153045214430625952) (lf 12885426211))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 1679437) (lf 1957999)) (node (lf 14161191059) (lf 32988905898004) (lf 6107619411) (lf 141304224522429)) (node (lf 423372451980984342) (lf 4228341815) (lf 139103322218709) (lf 3342663)) (node (lf 96218610196615) (lf 8412670172895966150788) (lf 130307497435301) (lf 15435874339))) (node (node (node (lf 9740061023700435124228) (lf 16644595832) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 8707854109071898083468) (lf 17248886961)) (node (lf 117110136283283) (lf 279253416822489110) (lf 117112149942421) (lf 141304224751809)) (node (lf 123708011454609) (lf 35738154827808) (lf 6376087639) (lf 3342701)) (node (lf 26940786647049) (lf 118210990497927) (lf 131407143526567) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 385069) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 94567664820356) (lf 123159664394326) (lf 94567664820356) (lf 94567664820356)) (lf 106114751766697) (lf 1712209) (lf 2056371)) (node (lf 118209782145159) (lf 1548349) (lf 1108007568553853078) (lf 3211535)) (node (lf 55528894275589) (lf 811075) (lf 123710025212113) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 876635) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 136354743648356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 15101206733) (lf 16712122600)) (node (lf 14631002258) (lf 864795044787683500) (lf 1810525) (lf 3244337)) (node (lf 1368103) (lf 125907840344261) (lf 15504023779) (lf 1335363))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 6241755205) (lf 13503516619794991923246)) (node (lf 12013756563) (lf 103366241173668) (lf 14295916691) (lf 1153060609606779068)) (node (lf 532513) (lf 516143) (lf 1135030266232520908) (lf 3293515)) (node (lf 127004935774343) (lf 56630687899719) (lf 1062975421309026468) (lf 1335403))) (node (node (node (lf 110510650499207) (lf 117661166649416) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715618958) (lf 7449747535) (lf 1153052362329948336)) (node (lf 117110136283269) (lf 1107989974220161190) (lf 117112082825364) (lf 17249018081)) (node (lf 319523) (lf 141300197744817) (lf 778319) (lf 3309935)) (node (lf 26391030841352) (lf 127007486173319) (lf 8781695141208057757862) (lf 11275165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x57c46ac34d06e1 0x23661ef850891af 0xbf617e86990609 0x142a182c2bf0601) (w 0x1a1c37648db89a2 0x237e1ef841491bb 0x23862f7868d05e5 0xbba471c3df0a1d)) (q (w 0x68c112835b0382 0x1c2c38887210e6e 0x239600787090e1e 0x239e34c86a30bf9) (w 0x115405180a70185 0x191402183d291d3 0x1b2436d84fb09fa 0x34c09e48eb89ba))) (q (q (w 0x23be34482f091db 0x1a3c28548f18dda 0x1b6c34e84fc91e7 0x23de15982f091eb) (w 0x134427648f9821e 0x23f6087850c91f7 0x1344087857d0a15 0x146434b851e91ff)) (q (w 0x147e2c183ef0a33 0x3fc480c3c509fd 0x208432288169207 0x22743228892920b) (w 0x1bdc37a8846920f 0x22dc38188529213 0x242e36089099212 0x17aa486c6930db5)))) (q (q (q (w 0x3f427e490f8b76 0x244e31486c09223 0x142248ac7870eb5 0xfdc034491789a2) (w 0x246e34585ca9233 0x176248ec6450bb1 0xfd4300491f8c42 0x248e35983009243)) (q (w 0xb4a492c3f50a39 0x1a1c3744927804e 0x13ea495c5091253 0x1344277492d877a) (w 0x6bc45e8238925f 0x1462498c185034e 0xd3c376493387ee 0x24de31186c0926b))) (q (q (w 0x8e249cc69905c1 0xacc169493b853e 0x24fe1de8502927b 0x16da4a0c2a90729) (w 0x1a243744943898a 0x1fd407e87e8928b 0x21f407e880e928f 0x252e35686be9293)) (q (w 0x253640f80fd1135 0x1b724a7c6450dc5 0x3f441049518d3e 0x1da43af4953913a) (w 0x255611284410e72 0xc0a4abc6ab0d79 0x1ab435e495983b6 0x3dc16182e092b7))))) (q (q (q (q (w 0x18a631486be92bb 0x8a4afc2a90719 0xd14180496187ee 0x259619c86de92c7) (w 0x1cea4b3c31f0dbd 0x1afa39dc2250e32 0x136c27e49698d56 0x25b6033821892d7)) (q (w 0xbf24b7c8dd0a11 0xb1c180497183b6 0x25d634685ca92e7 0x10c24bbc6cb0471) (w 0x8e24bcc42f08ca 0x21dc011497b8492 0x192c37148778fc6 0x25fe163802292fb))) (q (q (w 0x20224c0c1d505f9 0x25824c1c81502ea 0x5d442149618746 0x5d442249859122) (w 0xaa410e4987913e 0x262e2dd85ca9313 0x8624c6c5a50dbd 0x1b8a4c7c185030e)) (q (w 0x160449949918c7e 0x264e36286ec9267 0xc0a4cac6450cf1 0x1bb24cbc6970d4a) (w 0x1b2429e49998d12 0x26762ac86de9337 0x13ba4cfc5590b59 0x1ce411249a18d1e)))) (q (q (q (w 0xc3c13983668e73 0x185c0ef821a9347 0x269e2498668934b 0x1ac41fc897f0605) (w 0x11b422a497f83ba 0x16d42db84910a56 0x26ae32b86ee9353 0xa7e14f81a70439)) (q (w 0x26b632682a10d05 0x86a4d7c8dd0a15 0x48411c80630526 0xa7c4c780db0582) (w 0x26c63598302853f 0x26ce0c381890f6a 0x189c10e82550cf5 0x26de2b6859a936b))) (q (q (w 0x26e631382a90435 0x26ee1fd83f110fd 0x4b24dec2b305a1 0x24409949bf8122) (w 0x270e1e784fe9383 0xacc4e2c34f05dd 0x27260718130938f 0x1a9a4e5c3c30bb9)) (q (w 0x15b428449cd8d9a 0x274634782d0939f 0x197c22089150ef1 0x274e0c681fa922b) (w 0x27144eac6891269 0xdd24ecc56d13af 0x27760b389db86aa 0x1cdc4efc7830e1d)))))) (q (q (q (q (q (w 0xcf411c49e1801e 0x277c3ae49e3866a 0x7f24efc441001e 0xacc16749e58062) (w 0x27a63c1875c93cf 0x16724f5c2bf05c5 0x19442ec49ed8a92 0x1b8418f837293df)) (q (w 0x27ce32885da93e3 0xbba4fac68d05dd 0x5b41ba49f78566 0x27ee0ca85ca93f3) (w 0x38238bc7190e2d 0x1a2c2e347198586 0x1a9a4ffc4eb13fb 0x1b3627086cd058a))) (q (q (w 0x15b4500c16d0b2d 0x281636186ec9407 0x8e2503c19503f5 0x1b243534a09858a) (w 0x283607784ec9417 0x6542e64a0f8a92 0x21241d788409423 0x285614083769427)) (q (w 0xebc2754a178d02 0x1c44387800e9433 0x9cc136838c8e1f 0xb4c34784ec8e23) (w 0x1a0423486549437 0xebc20a4a1d8cf6 0x288608182f4943f 0x205a4e6c4e11399)))) (q (q (q (w 0x20a2511c80f075e 0xc02512c831075e 0x28260c381e31412 0xb7a513c04507a9) (w 0xc643534a29857e 0x61c11c8a09058a 0x76411c4a2b83c6 0x27864f08224945b)) (q (w 0x110239bc7370449 0xcc411c475d8eba 0x28c62a484f2945f 0x164a519c25105c1) (w 0x194c2ed4a358a92 0x28e62a48596946f 0x3a51dc54709d5 0x23ea384c70b0e12))) (q (q (w 0x1524276470b8a92 0x28fe081850e947b 0x165a520c2c50639 0xacc1794a438ada) (w 0x291e1e785dc948b 0x1402524c68f0a19 0x6540fe4a4b8abe 0x293e2b1851a949b)) (q (w 0x1a9a528c56d0fed 0x295626f8a53858e 0x4ba52bc5491405 0x56c0974a5981c6) (w 0x29760b0859694b7 0x146a52fca1309d5 0x9d40574a6189b6 0x298e04a8134815f))))) (q (q (q (q (w 0x28ba532c1030a19 0x9441a04a2f866e 0x89c118834094cf 0x29ae34589ce94d3) (w 0x29b62ee846f0bb5 0xdc2537c4db09fd 0xd543764a7182b6 0x172253ac57d14e7)) (q (w 0x29e61698a778d1a 0x29ee34084690cf5 0x143a53ec2750165 0x174c16f4a7f8afa) (w 0x1af434986990dba 0x92416f45d38d82 0x2a0612786dd0d3e 0x1aea541c4c50855))) (q (q (w 0x8ac1b24a858dfe 0x160c28b4a87844e 0x13842c085169513 0x474271851c9517) (w 0x246c2774a8d8d66 0xf2427d4a8f875e 0xce44688a2e9523 0x2a561d485de9527)) (q (w 0xb7a54bca1309dd 0x2a6611582c10372 0x2a6e03280670605 0x2a7632c865b12a9) (w 0x6e254fc68b0bdd 0x16fc2fe4aa1808a 0x2a9613981ec9547 0x2a9e35289970602)))) (q (q (q (w 0x2a92554c5310285 0x147418183011536 0xdc1714aa58236 0x17ba555c0f9026a) (w 0x2abe1ef8aad8b76 0x188c30c88411092 0x2ace34285ea9563 0x2ad62ac84bb0b6d)) (q (w 0x1b7255bc6231111 0x46c4d94ab98c7e 0x16d2552caa51367 0x181255dc4b50b06) (w 0x15f44554abd87b2 0x14742fa8302957f 0x6fc08183028beb 0x4cc01a812e9583))) (q (q (w 0x2b1629f85029587 0x1b02304c6090d7d 0xc3c5334ac78c1e 0xe4a533c2e305c2) (w 0x1a7c1704ac984da 0x14fc07186df1597 0x8e2566c4eb09de 0xe541b08363054a)) (q (w 0xd8411c4acf871e 0x2b4e1d485ca95a3 0x2b5601a803705cd 0x9cc17d806303d1) (w 0x2b5e32286dc85f7 0x143256cc6dd11a1 0x9bc4bd4adb87be 0xb8417382c112f7))))))) (q (q (q (q (q (q (w 0x3f427f4add872a 0x2b862be88da95bf 0xb8a571c6a305bd 0x1abc3024ae58d46) (w 0x2ba626d8ade95cf 0x28a575c4690b6d 0x1c5c007447588ea 0x2bb62c085188e2f)) (q (w 0x16fc30386af0c01 0x2bc603a841895df 0xd92579c1e70605 0x6d41714af5861e) (w 0x2be613b82fe95ef 0xafc18282730605 0x1a4c365823915f7 0x2bfe2dd85ec95fb))) (q (q (w 0x2bd2580c6b10609 0xb8a57ac30515f6 0x440904a339466 0xd1417e4b038026) (w 0x212a583c1bf160b 0x16ac09a4b0987be 0x2c3613682fc9617 0xb82587c6c30dc1)) (q (w 0x2b3a588c2bf15ea 0xf0c0dc4b138e0a 0x26ca58ac2e309fe 0x155c27e4b1785d2) (w 0xcec19982389633 0x89c11883429637 0x2c7e2df85fa963b 0x2c361b18b0d0725)))) (q (q (q (w 0x13fa590c6570c09 0x27a43a64b238072 0xb8a4f4c3bb0882 0x1a9432686451542) (w 0x155c488850311ea 0x43c41d4aa181fa 0x1b6c34d85de964b 0x1a7c31b86dc964f)) (q (w 0xce41c782e115ba 0x22341d788c095bb 0xafc16181209653 0xf412981b88243) (w 0x29f602f8a7c9657 0xbea057c05f015d 0x61459542fb830e 0x7ae0c381ea9657))) (q (q (w 0x19a2367c63d0d9d 0xe8c20346698c72 0x10161d18404880f 0x100a2e0c3a70b81) (w 0xe841eb44038746 0xf461d083d087af 0xf521e9c3a107a5 0x61c0f443d58742)) (q (w 0x7be0c381ee83d3 0x19520f6c18703d9 0x6140dc46558c6e 0x6de0c281b68373) (w 0x6f20ddc1850375 0x18e44d341bd830a 0x289e1d08a26934f 0x25ea596c6ad0d75))))) (q (q (q (q (w 0x1bfc49b497b830a 0x19063178640965f 0x73a321c62f0c85 0x5fc0e941cf82fe) (w 0x7460bf81d083a7 0xeea15ec1810579 0xe6c1f443bb8732 0xfb61cd83ec87d3)) (q (w 0x6821f5c39b07d5 0xe641dc41a182fa 0x197e318865e8773 0x68a2dec6330b79) (w 0x5f40d241a382fa 0x269604289a4834b 0x26d2540c33d1501 0xe844d449b58542))) (q (q (w 0x28263588a089353 0x2a9a54cc2351531 0x11444754aa78d2e 0x25fe1d1897e91d7) (w 0x28aa54ec6311539 0xba45524a2b8d62 0x23a600e88e8954b 0x3a472c17d11c9)) (q (w 0x1c3400747158e2a 0x3e389800e8e1b 0x892389c7330449 0x1d0c15e42258e6a) (w 0xaf63a282bc8e67 0x110239ac7590881 0x1d7c22047438eb6 0x11063b084408e8b)))) (q (q (q (w 0x16f23acc76f0b79 0x1dac2de475b8eda 0x1ca63c287288b7b 0x1cd2389c7850e25) (w 0x1e142de47358f0a 0x1d7e3c387728b7b 0x892386c7870e19 0x1e1c3a142258f0e)) (q (w 0x1c8e3c187228e87 0x1d32396c7830e59 0x1e0c3a9474d8f06 0x1cce3c187328ea7) (w 0x1d52007c77d001d 0x1da43b347558ed2 0x1c563b487148ec3 0x1c9a3a2c7690e89))) (q (q (w 0x1d2439847278e92 0x1c763a4871c8e63 0x8a3a0c7490e81 0x112c011474990e6) (w 0xe961d280228897 0x8a1d0c3a10045 0x21c401147678f7a 0xe5e1cb80228ed3)) (q (w 0x8a1d1c3a30045 0x111401143a7874e 0x11462288022888b 0x8a3b5c7f10045) (w 0x215c011476d90ce 0x1dce42d80228edf 0x8a3bec83f0045 0x217c011478390f6)))))) (q (q (q (q (q (w 0x1e1e41380228f0b 0x8a3dec86b0045 0x203401147f190c6 0x8e3cb8022901b) (w 0x1152010c02108a9 0x5c22a47978f82 0x7600e8454802f 0x1d2222ac7e10f2d)) (q (w 0x62c2e047498fc2 0x1d9e0bd87668b83 0xe5a3b4c7df0ed1 0x62c1d343978f7e) (w 0x1d660c18758874f 0x16f23adc1830eb5 0x1eb43b545bd8306 0x1db63ea876c8ed7))) (q (q (w 0x1dca3b7c7c50edd 0x1ee43be47738f92 0x1e0e3f387828efb 0x1e1a3c2c7cd0f09) (w 0x1f643de47878f6a 0x1ef63e887f08f2f 0x8a3e0c7b11019 0x282417e40238f16)) (q (w 0x1fc622388ea8f17 0x23a2406c6b31549 0xafc14f48278022 0x20fe0ca8a78853f) (w 0x215e08b81130ef9 0x216e0ca8975059d 0x140c26f83c50749 0x278242fc55709fa)))) (q (q (q (w 0xb440c982b7056a 0xf0c219486385ae 0x2ac2433c4c50c36 0x1ab44258823038e) (w 0xdc0dc486b8d52 0x21da438c2e31466 0x233400b801d0042 0x13141e3843290e7)) (q (w 0x44c1d0487b8c36 0x44c43b48e9822e 0x29dc16748eb822e 0xd3408782f09413) (w 0x2a96358860094f3 0xa8419f4ab183ba 0x1b8c36d86830d96 0xd02598c61d0c8a))) (q (q (w 0xb8c2ed82c10c92 0x18740d78ae505ce 0x23e61ae88f88683 0xdc2599c2c305c5) (w 0xca41bb4b3586aa 0x2ce607784ee966f 0x2cee07a80fb0ed5 0x131459ec6270861)) (q (w 0x2d061948b34967f 0x18bc11f846112a9 0x20625a1c5c90b96 0x1c3a5a2c80f07be) (w 0x142c28784d907c2 0x23a41d1842e968f 0xb8a5a4c113022e 0x2d3615f8b4b835a))))) (q (q (q (q (w 0x2d3e4cb81db0749 0xe825a8c4b50b59 0x2d4e281891109be 0x2d5608b81130ed5) (w 0x2d5e08b81130f81 0x17f25acc32911ad 0xa8c5684b5b83ba 0x2b461ca838f0532)) (q (w 0x165a5aec3630725 0xea42804b5f8a7e 0x2d8e32b86ea96c3 0x2fa5b2c2b105e1) (w 0xb7a5b3c26f04f2 0x2a641608b698082 0x2a0413782391533 0x2dae56e8395071e))) (q (q (w 0x277e26a84d313bd 0xb9c5b6c18d0b95 0x13cc27580e30d16 0x2dc64d082d096df) (w 0x1b8c36f824f12ed 0x70c0e489e0849f 0x2dae19c8b6a92ef 0xb8402082550371)) (q (w 0x1b8c36f869f05be 0xb0454c82e096e7 0xa8c14c82389533 0x2dd62b389928547) (w 0x2bfa5bbc69d0a39 0x15a42cb4b79838e 0x5fc0be81fa8ad3 0x2df615d82f096f7)))) (q (q (q (w 0x13aa5bfc0e309dd 0x15042b44b818a82 0x2e1629f89909707 0x15a25c3c6cb0dbd) (w 0x11c405145698a86 0x2e2602283d288e3 0x146c36185630dd9 0x2e360e385ee9717)) (q (w 0xd745c7c5750ddd 0x2e4e1f9842a9723 0x14742b1810311e1 0x156c4964b958a2e) (w 0x2e6607f84fc972f 0x5c00e80210ef9 0x2e7634482ee9737 0x13b25cfc1c505e5))) (q (q (w 0x1bb25d0c6e10a7e 0x17243e9435986b2 0x1baa5d1c17d0306 0x13aa5d2c26104ca) (w 0x1bba5d3c39d0732 0x1d0a5d4c26104ca 0x1d9625687651706 0x18bc39a87710c85)) (q (w 0x2e925d6c23f1757 0x2e76130825f173a 0x1cf25d7c65f0dd1 0xa46148873d8e26) (w 0x12b625687350ec5 0x145a3b1c1f305dd 0x190a5d8c6af07ea 0x1c5c3a74bb3847e)))))))) (q (q (q (q (q (q (q (w 0x2ed61cc802f0772 0x17225dbc2bf05c1 0x12ac4204bb98c66 0x2ef634685ee9777) (w 0x7f25dfc26105dd 0x17ba5e0c17f02fa 0x16ec2e44bc380a2 0x120424385ea978b)) (q (w 0x2f1e19c8bb6890f 0xee25e1c04f1785 0x11745d94bc988b2 0x2f362dd85c69797) (w 0x28a25e7c4a10eb9 0x1bec4114bd18672 0x1bec41e4bd39076 0x1a7c36f4bd590f2))) (q (q (w 0x118c5d64bd785ca 0x2ecc39d877697b3 0x18c43744bb38c5e 0x1b1c3764bdb8c6a) (w 0x171a5efc34917bb 0xfd42fd4be188c6 0x2f962dd8bc297c7 0x15c42cd847f0dd1)) (q (w 0x2ee63178bb897cf 0x6e25f4c0450741 0x15d42cb4beb8c9a 0x8400e876c97db) (w 0x136c4924bef802e 0x2fce359830497e3 0x2a4e19c87e71525 0x2fa25fac3450dd9)))) (q (q (q (w 0x213c5cd4be9830a 0x2fde0c685cc9737 0x2fe622c845d13fd 0xdd25fdc77b0cbd) (w 0x18cc2e3435186a2 0x11b42af4bfd8c5e 0x6fc1834bff89fe 0x841d14c018206)) (q (w 0x1e063c0865e9807 0x1ce2602c7530eb9 0x17f2603c283050e 0x1e12604c66303c6) (w 0x229c0108017003a 0x3dc5198b149817 0x147258ac9030586 0x303635983f7023e))) (q (q (w 0x13aa607cbdf12a9 0x27541784c1189a6 0x304e11f85c893ab 0x1ba260ac4db1761) (w 0xf6428c4c178cae 0x161a60dc1031833 0xfd42184c1d8886 0x195c3784c1f8c22)) (q (w 0x12cc25e88729843 0x13fc23683d29847 0x4c07b8c2589fa 0x30a6226855e984f) (w 0x1b72615c6cb0db9 0x8e44f18c2d8c9a 0x30c61d48414985f 0xf4a619c01d17d1))))) (q (q (q (q (w 0x13fc2368c35802e 0x159c3a24c3789fa 0x19844dd86028acf 0x2e062698b809377) (w 0x8e261cc5bb1719 0x166a61dc2a50536 0x61416f4c3d8956 0x12ac3cd4c3f8312)) (q (w 0x310e200851c9883 0x300e1f783f71805 0x10ca622c4db1205 0xfd428c4c478782) (w 0x25e41eb842e9893 0x62450584549897 0x2752626c3a70746 0x9dc0f449d5869e))) (q (q (w 0x10c2627c6010bf6 0x314e03f8c518992 0x10a22e0c63b0b81 0x10a262ac4310072) (w 0xd545c74c5787ae 0x316607b84fe971f 0x14625b4cb6905c1 0xc7c55c4a219442)) (q (w 0x1b3e29786ce9573 0x316e1fb811f0a31 0x10aa62ec4e30749 0x15244474c5f87ae) (w 0x2da45f582de98c3 0x318e34986990dba 0x2162142c28506a1 0x1cb40e84351974e)))) (q (q (q (w 0x319e23783d298cb 0xfa2243c4870b35 0x1cf41474c6980a6 0x72e0e582ee8e7b) (w 0x7341794c6b8696 0x11fc23d85ea98db 0xb8a243c48718df 0x104442a4c71831a)) (q (w 0x166a639c39b0732 0x90c0d045738ae6 0x31de32b85ec98eb 0x17ce2f984930809) (w 0x153c06880170745 0x19427d84ff0aaa 0x124428a840298f3 0xf0c0dc451580ca))) (q (q (w 0x188c38086c098f7 0x31c01980a298fb 0x5b451c4033818a 0x320608182fc98ff) (w 0x1af2641c4b10b69 0x11cc0514c858dea 0x304063824d0076 0x93624884068183)) (q (w 0x4cc07980830ed5 0x3e409a4c87825e 0x2b72645c08b1913 0x16844c64c8d8dfa) (w 0x263637c86da8b43 0x3212647c3650601 0x155c2814c858d5a 0x324e32286da9923)))))) (q (q (q (q (q (w 0x4cc0808019012d 0x2d7264acac3025e 0x2b3c1998b1b1876 0x2bce3588af2992f) (w 0x50a64cc11b025d 0x16c20241438626 0x326e28d851d0b06 0x1a0a64ec6470bc1)) (q (w 0x2c843774c9f8c8e 0x328602c81309643 0x18fc2e34ca38606 0x329e08d851a994b) (w 0x325a654c1e105f9 0x21c09a4c978df6 0x32b637b86bc9957 0x1472657c6f30d79))) (q (q (w 0xe92658c11b132e 0x12442024cb38106 0x147465bc51b196b 0x32ee08788da9973) (w 0x32f602285d50371 0x32fe09780570269 0x10b263dc3c518f5 0x1d2c1dd4cc1893e)) (q (w 0x28cc0dc4cc38e12 0xfaa663c2e3198b 0x2a7c46c4cc98906 0x19240d985da9997) (w 0x333e0b389b6999b 0x1aea668c5bf0bb5 0x9ec57c4cd38c32 0x335626d851c95f3)))) (q (q (q (w 0x334a66bcc7b0a05 0x127c33f4cd38de6 0x336e03181ec99b3 0x2eaa66ec6730719) (w 0x33862e58cdf8486 0x338e322890d19a5 0x13ea672c3df082d 0x28cc65e4ce789b6)) (q (w 0x33ae1d785ca99d3 0xb8a676c3c309f5 0x9b40f64cd799ae 0x155c3714cef85fa) (w 0x33ce262868299e3 0x13ca67ac11f19a9 0x13142da4cf7875e 0x5fc0c082ee99f3))) (q (q (w 0x33f637e887899f7 0xd3c1784cff8b62 0x13ec02184fc9a03 0x34162df84049a07) (w 0xb9c17082c317d1 0xe641cd84149a0f 0x342e27788589a13 0xe5a686c34d06e9)) (q (w 0x13f46818d0f81a6 0xe741cd88fc9a23 0x343a689c85d11fb 0x283c42c4d0f81f6) (w 0x14c429c839d1a22 0xce437d86de9a2b 0x14c429d8d151016 0xe742774d1590f2))))) (q (q (q (q (w 0x202c68bc0ef0732 0x3bc4974d1990b2 0x21840ba8cfe9a37 0x33fe29b85311a2a) (w 0x34561cc839b0821 0xd4268ec4c50b59 0x347e42c83518a92 0x348629885391a22)) (q (w 0xca4691c16d11a9 0x349e18f88d49a4b 0x171c4324d298dc2 0xe7c1cc863f0c8a) (w 0x1be469386de9a57 0x171a29dc5310a76 0x31ca696c39f0732 0x2182263c49f098e))) (q (q (w 0x14ee43c8d210a76 0x5a43ca84c70b5d 0x14ec0ad85310a6e 0x20f44128d2110c2) (w 0xfc42fd44c799fe 0x33fe0d782e68a77 0x34861ce839b139d 0x29438f83230449)) (q (w 0x1eec21c859b016e 0xdc411e800d10da 0xdd409b815904c6 0x21842ba8167069a) (w 0x3442052c825107a 0x34ac36d40b789b6 0x4de43c86930df2 0x4b4131c06b0829)))) (q (q (q (w 0xe6c09f80d90873 0x146a38fc8550732 0xc6c06c88790b42 0x1c7c0a0813f0626) (w 0x138c09f471f826e 0xe641ce8b7f0e3e 0x2f8a05bc0b710b2 0x58c4ed471f8d5e)) (q (w 0x1fbc3ca8d11851a 0x36409680950122 0x34be05b813f01a6 0x21e42d086f90b59) (w 0xc6c28f80210976 0x4fc0a080d90626 0x344c43780b71a5e 0xe741cd850c816f))) (q (q (w 0xe641cd82628637 0x168659c880a84c7 0x20f259cc49f0821 0x131c41280a5016e) (w 0x344e10185fc816f 0x34be0108017072d 0x2164698c53f174d 0x34d62ab88789a67)) (q (w 0x2dc698cd3110b2 0x3bc16840a5814a 0x1e540b88438816f 0xe641cd8d150956) (w 0x6d42e588648873 0xe5c0a182e7031a 0x50e687839f0732 0x37c17083130281))))))) (q (q (q (q (q (q (w 0x218206fcd0f0286 0x4bc0ad817517da 0x343c09f80d90a7e 0x50e26380a51a66) (w 0x27ea68ac6af0a39 0x6da699c39f0732 0x15244304d3784aa 0x34ee06c813e9a73)) (q (w 0xe6c20a806b0262 0x4c269ecd0f0732 0x3643f78d3f812a 0xf1443283971a66) (w 0x202c69e88550786 0x37e687850301be 0x21640ba835110c1 0x343e69d812e86a3))) (q (q (w 0x2e32492c6af1249 0x343a69dc39f0736 0x131c0a180df06a2 0x37c42c8b7f014a) (w 0x50c2638399073a 0x11942458d2e814b 0x5d42db85b10a06 0xf0c27f40df90de)) (q (w 0x131e62a8c568287 0x1a4262bc6510dc1 0x343e1cf839d0d86 0x147269ec4b70b69) (w 0x4ba6a0c51b0922 0x14fc5014d4382ea 0x2de19480b69a8b 0xacc3484d478566)))) (q (q (q (w 0x161a6a4c39f073a 0x146c6a5c51d0922 0x353e047812a9a9b 0x354627e846d09fd) (w 0x19f25ffcbff09f9 0x34ec3f74d538cc6 0xdd26abc8691aab 0x1c0c3604d59851a)) (q (w 0x35762aa85029ab7 0x357e28b80650a35 0x14dc6b0c019027d 0x35962a48a189ac7) (w 0x14626b3c1190a31 0x127c6394d6987fa 0x35b61a689f89ad7 0x2a126b7c48b0039))) (q (q (w 0x1bcc43c4d718d56 0x35d632285da9ae7 0x14726bbc3d10bb9 0x18643604d7980c6) (w 0x35f6189813c9af7 0x324434b85d10d71 0x192c1e94d7f91ea 0x14c409f4d818c8a)) (q (w 0x36161e185d89b07 0x21726c3c1c713b1 0x20410d4d899a42 0x1a9436b82e09b17) (w 0x363607e8adf0a06 0x2fb26c7c32905a1 0x136c27e8d918a7e 0x365626d8b969b27))))) (q (q (q (q (w 0x364a5d3c549174d 0xdc4194880b01fa 0x21745d38859069e 0x2dfc0964d9382da) (w 0x24426cbc399073a 0x2f526c1c4db1b06 0x364e4128d211b26 0x2aa26ccc4b30865)) (q (w 0x34ac36e86db0626 0x202c6a486c310f2 0x29468f80191b06 0x165a554cd93104a) (w 0x364e29f8d8382b6 0x36226cdc35d05e1 0x12ac3ca4aa99552 0x367e47e88249b3b))) (q (q (w 0x36860ba86fd0b61 0x16dc2d8846f1add 0x1a7436f4d6f8db6 0x1a4c34e8d5e9b47) (w 0x2bae57586e29b4b 0x14e429881371abd 0x367c42e8d631ac2 0x2965548861014a)) (q (w 0x40c08c831b10b9 0x12ec1df842a826f 0x14e615486828637 0x2cfa554c0e3125d) (w 0xe5c1e8821900ce 0x3cc07c80fd0252 0x177423786450682 0xd060ba81af0bb6)))) (q (q (q (w 0x278c67982710cf1 0x21e437c894f0c8a 0x358643787bf098a 0x358442a80751a11) (w 0x35863f781730f2a 0xa344ed43418682 0x21e26b1c83d0f2a 0x35aa6d3c5b70df2)) (q (w 0x140a6d4cda7098a 0x36a26d5c0fd0786 0x3cc07043418682 0x36a635086a3022a) (w 0xe5c04183f70861 0x263443c4da99b52 0x173e1a0869b0b9e 0x358420384910b5d))) (q (q (w 0x16c04580951b52 0x13142e784290866 0x16be1a085bf014a 0xb8a2e7cd6b1b4d) (w 0x173c6b081af16fe 0xe7448888590b5e 0xd0435086a30732 0x1e540b98da68683)) (q (w 0x34246398075093e 0x18746ab45af90aa 0x20941a085cf8c0e 0x5d40b98d628683) (w 0x35866d387ef02b6 0x3cc16184e301c1 0x24cc00e4d63822a 0xc2411c49338a3e)))))) (q (q (q (q (q (w 0x1c8415082970e26 0x195c13481a10cfa 0x17ac2f7863f0486 0x1fbc31385cb0b8e) (w 0x217460f88691a76 0x21bc3df839b11fa 0xe64003886d0f76 0x25426282c9073e)) (q (w 0x3584412834110ca 0x1ddc3214309898a 0x68247ec4370e4e 0x171c12188fd0b5e) (w 0xd0443283090b96 0xb241cf8399000e 0xa044ed41a19a62 0xd060ba883c8613))) (q (q (w 0x30aa2d7c01d1a5d 0x21bc2d748fd8c8a 0x307e08c8d688b5f 0x22c43d4c2b8b06) (w 0xfdc18d893290f7 0x4b218dc0830232 0x137c0a1493381c6 0x34c62df85dc9a5f)) (q (w 0x266a6b0cb1910f1 0x57c1ba4d698b02 0x25926d3c34d1ad7 0x1ac0964da98dfa) (w 0x38c07e8d0a9b5b 0x34660d08d189a17 0x36be2c085830b5d 0x37a6d8c34f06dd)))) (q (q (q (w 0x2c6426e81751ade 0xc7c16880e30a06 0xacc43788790dbe 0x2d6441e40df8d86) (w 0x37e6a480df1adf 0xd060ad8b410681 0x346406f8cfd1add 0x34d441281a11016)) (q (w 0x1a7436d40df9a32 0x686232846909f6 0x180a67ec08b0855 0x16d268cc6af07ea) (w 0xacc6804d3582ea 0x1b043128d549a03 0xe5a6aacac710d2 0x185435f4d6f81ea))) (q (q (w 0x36ce31286c08c2b 0x35ba6dac4e31249 0x2544384d6f81f6 0x36e637989369b6f) (w 0x355641287011aa9 0x21844ab89d910b9 0x71c6aa883d01be 0x1fbc412860f10d2)) (q (w 0x1b024eccd730c4a 0x19ea4ecc9d91ae6 0x1cf26aac683091a 0x2e5239ec86d0f76) (w 0x21b643486af06ba 0x12cc30d83c30851 0x6342f04b9587de 0x202c071893d0b9e))))) (q (q (q (q (w 0x136c4128ae909fe 0x36ee332867a9ae7 0x2f5456b8b1b0536 0xacc6878d25107a) (w 0x37c430886f0f7e 0x20f26dec8250c8a 0x146421c85631402 0x202c6b1844b026e)) (q (w 0x218405287bf1b7a 0x173c412413781be 0x202c0b68b368873 0x19e46b1828117aa) (w 0x124c24483970cfa 0x13e421c813707fa 0x2e5442a8d73079e 0x37c43080a50c8a))) (q (q (w 0x156c2a985af0a7e 0xa046b68bd4826f 0x1224695867d0cf2 0x37c43088250926) (w 0x1dc69d886c8873 0x12ac32187770e3a 0x34242e58c730486 0x3400384090b8e)) (q (w 0x218421b839f0732 0xe5a2e7c82501be 0x34cc4058c551ac6 0x10c404180950fde) (w 0x10e42e788550966 0x18446ab40a5814a 0x7c431544398c4e 0x12ac1fd807710db)))) (q (q (q (w 0x215463985cf1a12 0x190c3bb871d0872 0x2942e385cb0486 0x1c26d813710ca) (w 0x10dc1cf8399001a 0x20944ec80df10c2 0x1e2ad85530b5e 0xdc2006c3f10861)) (q (w 0x367c42e40a582da 0x122c2154007800e 0x4de08c85190106 0x270a21bc0830895) (w 0x20c096443981f6 0x270e01c81348b9f 0xe5a003c00710f1 0x145a4ecc0810112))) (q (q (w 0x157c226852b080a 0x13ac42c4d2b9aa2 0xe641ce853f000e 0x34b631f8d2c800f) (w 0x216239ec23b0e79 0x26f40718a0f12d6 0x37c430839d063e 0x20940038d9f10ba)) (q (w 0xacc68780070dc2 0x34b6696882510f2 0x2e9e06f8ba710c1 0x347c69dc0fd12d5) (w 0x21844328d2d1016 0x367c42e800701be 0x34ec5d388589a5b 0x2e9e6cf885d000e))))))))) (q (q (q (q (q (q (q (q (w 0xdbc12f81f30e79 0x34a41a789c702de 0x1b1c18f8bd5059e 0x352468786e10db6) (w 0x21845d3880b0566 0x1914003882501be 0x339a003c8791a5a 0x10dc21740df8786)) (q (w 0x1efc60185af151a 0x13c221bc00710de 0x38c07a88590a92 0xe5c43082c701c2) (w 0x146c60685371b5e 0xe641ce843709c2 0x10de003811b0d66 0x146c39ec4471839))) (q (q (w 0x2096003811b0d66 0x20925d3c345060d 0x12ec1fb839709c6 0x10de21b8433085e) (w 0xb1c27189251019 0x10dc04a8083072e 0x146a21bc0070236 0x16bc6d7880d89c2)) (q (w 0x209600386b30976 0x38c07d8a3110b1 0x122441288610262 0x10dc0458433085e) (w 0x10de003811b0732 0x21641cb81b50b41 0x136c27183fd0bba 0xe7428d85190d42)))) (q (q (q (w 0x1c359811b0732 0x176432288788b43 0x1684248851d0d42 0x168600386b30236) (w 0x365c412c15b1471 0x307427d8858983b 0x158c6d7852b10c2 0x16842d784e10a36)) (q (w 0x168600386b30236 0x136c27d855b10f1 0x343e35085d8983b 0xe74694c9c909dd) (w 0x168460e88590732 0x326a2d0c0070236 0xb1c271830303ba 0x1c08d86b313b2))) (q (q (w 0x215413185a09a5b 0x34dc2ec4263886e 0x10ca21bc6a10bba 0x15bc43045a1898a) (w 0x352668488549a6f 0x355e1ce839b14c9 0xe741cd857d0a11 0x98e131885d1adb)) (q (w 0x342e1cc839d1a15 0x34ba6b9c1dd0431 0x20c0994d2f81ea 0x328a6cfc1171b2f) (w 0x1ac6944ca3822e 0x46c1cc839d1a12 0x12442d74d29800e 0x13ec28e851b0a56))))) (q (q (q (q (w 0x46c35984db183a 0x34a442c4c1d800e 0x186c42a4c1d983a 0x98a60ec263183a) (w 0x34dc2844d298c36 0x1d4099879502e6 0xe741cd8d0900d6 0x2154131861d0fde)) (q (w 0x299460e885d1a52 0xe741cd8c1d10ba 0x46c286885c84c7 0x29961ce839b0206) (w 0x5cc4994c1d800e 0x253a499c79509de 0x1acc1834d298df2 0x36be5fa82fc9a6f))) (q (q (w 0x1aea165c2cb0d21 0x34cc3f746bb8de6 0x36fe29585869b7b 0x146c28e849109f6) (w 0x46c359858d09b6 0x347c690885d000e 0x28c60718a309b83 0x36f26e1c0950865)) (q (w 0x36f61318865012a 0x35226e2c6a50601 0x21826a4c06b1b7a 0x34b26e3cdc10682) (w 0x1fbc6e381331b7a 0x46c13188651a66 0x34b60038dc110c2 0x4ca699c55709f5)))) (q (q (q (w 0x21746ab8d491b8e 0x7741814d2d9a5a 0x355e07e82e29a93 0xe646858c710b95) (w 0xafc1318865073e 0x98e0038d2d1016 0x5d458886971ac1 0x355c02288e9025e)) (q (w 0xafc13187bf01fa 0x107c5464c71800e 0x1acc651813117d2 0x5d45434d0b8236) (w 0xc6c0ed8d9f0372 0x11468580f317d2 0xc0c182826310de 0x1c08d82bf0d66))) (q (q (w 0x5d457a82de8637 0x46c35982bf1b3e 0xe4021813095eb 0x202c1a081329a5b) (w 0x32c26b0c0070236 0x36f6359805900b6 0x2c4a6e0c6b314c1 0x57c5a04b1382ea)) (q (w 0x31c6638880b1b8f 0x2c444e786b310b9 0x21846e3880b01fa 0x1c1ce839b18e2) (w 0x3f45e34c7186d2 0x12442a985ae9b93 0x146c28e84fd1aa2 0x21e400386b309b6)))))) (q (q (q (q (q (w 0x5c46ce88608b5f 0x4cc6b0885518e6 0x16bc6b78dbd07ee 0x217435984db0a3a) (w 0x31c441e8dc91ada 0x1c532800710f2 0x31c630786ba8b5f 0xbf4162827b0471)) (q (w 0x1efc0ee81ab0606 0x4aa6b0c00710de 0x31cc071858f104a 0x342403584ef09d6) (w 0x16bc42c8399073a 0x1a946854c7390aa 0x273c071885d124a 0xe641ce839b09de))) (q (q (w 0x16bc42c8263000e 0x2aa40984d0b98e6 0xe641fa841f10ba 0x107e2d7885904c6) (w 0x1efc00388e91a15 0x1d44994aa984c6 0xe641ce8d0900d6 0x20f2499c5af10b2)) (q (w 0x5d40fc8795051a 0x4c4097806b0122 0x2a3442e892f01c6 0x18040df81e7072e) (w 0xe644998855083e 0x23a435885af10b2 0x218413187bf000e 0x7e62df818d1552)))) (q (q (q (w 0x13ac41e815106e1 0x38c097815b02ea 0xc0442e8345125e 0x79c1cb82c7151a) (w 0x24cc42a841f0c02 0x16bc42c8399073a 0x1c47485bf0d62 0x3622497c2630f7e)) (q (w 0x21bc51b8a2b09c6 0xe5c43c80070b7e 0x16fc20f860103ce 0x7e413187bf11d2) (w 0x1c358892f10c2 0xf444f98878883f 0x98c2df85af083e 0x276410c41f983f2))) (q (q (w 0x17f41818d61058e 0x23a40fc87ef03ba 0x1c35882630f7e 0x24cc42a41f98b7e) (w 0x1146b987ef078e 0x1c13181f90072 0x107c6398860883f 0x299413181f9078e)) (q (w 0xa341b641f9800e 0x5cc3ca8151083f 0xd1441e8d3902b6 0x6fc09782fd06a2) (w 0x13bc27585ef01c6 0xe641ce839b183a 0x16bc42c8007073e 0x1e562d78d1e86a3))))) (q (q (q (q (w 0x24be0d780f305c5 0x2dfa499c0950265 0x16bc42c8399073a 0x27641a0812e93b3) (w 0xe5c163892f1016 0x98c00387bf11d2 0x7e443483510fde 0x17ba1a0c79510c2)) (q (w 0xe40228219037e 0x1fbc131839f0736 0x27660fc886906a2 0x20f41ba815b0265) (w 0xd14140897b06c2 0x20417e82190436 0x2764474834103b6 0x7e443483510fde))) (q (q (w 0x98c003886f0f7e 0x21a21a0c61d03f3 0xd043f783510c0e 0x36dc09841f983f2) (w 0xe6c2be89168683 0x217418d8af486a3 0xd04079839706a2 0x218460e8d2d10b2)) (q (w 0x98c0fc85af0f2a 0x216218dc007057e 0x202c1a8c5af1a2e 0x27ac405431b8636) (w 0xf54513804306a2 0x98c00381f90636 0x1cb40e941f98b5e 0xc6e0d789ea84c7)))) (q (q (q (w 0x1dca1a8c8f305e5 0x226400e80170042 0x3cc07c87728b5f 0x146c2008c5c8f2b) (w 0xb7a41ec6af0a32 0x24ea434c1af0582 0x1ac417f49178526 0x124c02d84069277)) (q (w 0xf5a4ecc4290866 0x100a4f9c04309f2 0x289e2fe85ff0d5e 0x28ae23185250881) (w 0x2552532c6af17e1 0x6da554c35706b6 0x9a40e74af5808a 0x2ac25bfc5eb0bde))) (q (q (w 0x3c438b4bf18b7e 0x13846b44c1d81d2 0x12ec00e4c5d8aa2 0xc3c11c4c738962) (w 0x342636f86db04b2 0x2bc17e805d0159 0x10401a8212815f 0x345e37b8adc9a17)) (q (w 0x347e25581650b35 0x146269cc0f91465 0x18345f84d618236 0x24b62aa892c97e3) (w 0x1c8c0888b9f0345 0x35a639c87370e2a 0x26ba6b6c47b07d5 0x35ce1a78d6f8ada))))))) (q (q (q (q (q (q (w 0x26ba6c4c3df0bdd 0x2e8a6cec57d06aa 0x44c3b34db78c7e 0x373607c8af69b97) (w 0xafc08b81130ece 0x37463568cac9b9f 0x36260c1817f1b11 0x1eda6e9c11b0a39)) (q (w 0x160c2024dd5966a 0x33d407f87669baf 0x37663598c2709fe 0x25626edc0ff1695) (w 0x57c1b84959823e 0x60c0be8cea9bbb 0xea457487ca9bbf 0x377c2e58d890f8e))) (q (q (w 0x184c3e987c30fae 0x60c0be861d0c4e 0x1acc5188b109bc3 0x17bc6c4840d0f96) (w 0x373c30387c30fae 0x7f41b481830c36 0x37843d5817d02fe 0x190c3af871a9463)) (q (w 0x172c6ef846100f2 0x28c43afc7d31746 0x5fc5bd81fd051a 0x60c0be800b000a) (w 0x28c66f087ab0442 0xd145d1c57511b9 0x23ec27687cb17e6 0x3e43b38549022e)))) (q (q (q (w 0x1edc5e380e301e6 0x2cd2518c7e51462 0x37860b68dcf863e 0x372407e87b705c2) (w 0x1f9415f8a310f8e 0x5ec0ba8c969463 0x28c43e787e50fba 0x1f5c63b867e9bc7)) (q (w 0x2c002875e98ef 0x16110818302fa 0x14322860718ed 0x1e242658aa10f8e) (w 0x2dec0fe8281051a 0x5f40bd817f0df2 0x28c43e787e50306 0x160f88de30f6e))) (q (q (w 0x1f2c1ec84db1bb1 0x2abc2f783a90f8e 0x1f0c3eb85cb1bbe 0x187431386130fa6) (w 0x1eac0c1817d02fe 0x57c59a4005800a 0x88608b8dca8017 0x1f9429f8db70dc1)) (q (w 0x86416e81af11f6 0x1f1c3b381db0102 0x38c07e80f301f2 0x1acc3e58693000a) (w 0x36241a087c28ebf 0x1f5c35987cb057e 0x1d7e3af831b0d62 0x1f4e11080f91695))))) (q (q (q (q (w 0x1f4a3afc2bf0ebe 0xd8458847d3857e 0x5ec4f581a70472 0x1f4c1828afb0fba) (w 0x3e43b349eb8ebe 0x27ac550c0f31463 0x1d7c3e9830303b6 0x2b4c280475f857e)) (q (w 0x27ae5e387e48fa7 0x88459a815b1555 0xbf44f587b7057e 0x2b4e15f82e1063e) (w 0x30c33e803d08e9 0x1ac3e187890992 0x2dec0fe8d89051a 0x9d413689eb0f6e))) (q (q (w 0x140be817f04ee 0xb8c113875f0f56 0x1f5c35987cb057e 0x37743db44758d62) (w 0x11d4569834506c6 0x11d615f82e1063e 0x40c6ce89eb0f6d 0x11d457d811b0f96)) (q (w 0x27ae0f18aa288eb 0x180c06880651461 0x1ac40f18af915f6 0x28c623a8005057e) (w 0x17bc03583d900d1 0x1d9c17e827903fa 0x5fc07980f90442 0x1f5c23a818302fa)))) (q (q (q (w 0x8863af87ab1462 0x11d411081e11541 0x11d631f85c88443 0x29723bdc7530ef5) (w 0x15d452e4a318a92 0x1f3a569c5491547 0x5ec5178ad31626 0x31a589c2210fba)) (q (w 0x12b25a5c4cb02e6 0x134c2068c7788b2 0x5b427684f30b3a 0x1e245a587cf0a92) (w 0x120c58987b7051a 0x1f1c3eb85ef0bda 0x2a8407e81e700be 0x1f6c3dd818301c6))) (q (q (w 0x7f40358b7b0502 0x1d7c3d5817d02fe 0x1ac09882bf0606 0x1eac0be817f03fa) (w 0x2c4c3e347bb8ebe 0x5ec5178bb701fa 0x1e223edc2210fba 0x1f6c3db828d18a2)) (q (w 0x36242f787c307b2 0x1acc35887cb0fae 0x2dec00281830f76 0x5f40bf81fd00d6) (w 0x2eda002c75f0f56 0x1f2c6ce87b7145e 0x40c08b811b1542 0x8843ee817b000a)))))) (q (q (q (q (q (w 0x5ee494850a800b 0x255a110cdbd0265 0x1abc627475f8dea 0x1eee2ab8d3a8f13) (w 0xbca3e1c6a505c5 0x1f6e3d9818102fe 0x5c00e80210ecd 0x2a862df8be29253)) (q (w 0x143d9835d19f5 0x2c4e23783d0800b 0x14825bdc1750725 0x3f45314be38206) (w 0x2c5267dc17518a3 0x12245134b1589be 0xcc44344a278bfe 0x17f424984029b13))) (q (q (w 0x77c1fc86009b97 0x6a60d4821c9bb3 0x26426eec329059d 0x3bc1694ddf863e) (w 0x143d7818102fa 0x379603581fc9bc7 0x1ebc0be818105a5 0x1a742804de7800a)) (q (w 0x155c6d18b189bd3 0x5440a58a429b47 0x60416782d31bd7 0x37b600287af02fa) (w 0x36846f7c48b0b6d 0x11bc3db801d02ea 0x1b243b38d330652 0x1b7c07d80f50d3a)))) (q (q (q (w 0x1f7418f8da319e2 0xb3c2ab80050f5e 0x5f40c08ded0f9e 0x1ebc6f187c70fca) (w 0x37743db47c7800a 0x1f940be81810dfa 0x1f1e3e380050f5e 0x1f3c6f38deb059d)) (q (w 0x1ebc0be81810f8e 0x1a1c4e747c7800a 0x27aa5f3cbe708f6 0x127c2cd49eb8d62) (w 0x12440ee84049bc7 0x36ce3808db29bd7 0x1f6a6f6c0890269 0x24a23edc1030236))) (q (q (w 0xc7c5c247dd8fba 0x2e1608a8db49253 0x1f6e3e387db0f95 0x19ec341848d0cd1) (w 0x37c602283d09b6b 0x37ce32584bf0d05 0x2d3a575c55915d5 0x36dc36e4b4f89c6)) (q (w 0x146c18f869d15ae 0x5f40c087db059e 0x143d787c70f96 0x1f6c60c85ee9b6f) (w 0x5fc6db86af0fae 0x60e3e387cb0306 0x1f5e0b984cb0b69 0x165a60cc4db1631))))) (q (q (q (q (w 0x60c2b181510296 0x5f43f282cf05a6 0x36de0c080050f5e 0x56c0ba831f1ba9) (w 0x192c25f85b70dc6 0x160c2c087dd0ab2 0x1f940c18db70f9e 0x19ea0c1c7c70f96)) (q (w 0xc7c1ca47cf8502 0x60c37d87e48fbb 0x1f9608d8d408307 0x36de099838105f9) (w 0xb1c28d8deb0605 0x2243b384e3151a 0x1acc0988dbd012a 0x5fc3ed89c50f66))) (q (q (w 0x1edc3e387cb0302 0x5fe6f380e30306 0x2f0403587db0261 0x5fc3d582d301c6) (w 0x5f400287af0302 0x5f61cf875a800b 0x16f20bfc39f0eb1 0x11b44f94181873e)) (q (w 0xe7e07e87948307 0x33d20d0c4670341 0x1bcc67145bd8d66 0x1d6e35989588eb3) (w 0x1fc23b3c62f1455 0x7c58a47958aa6 0x1ebe3598cb08f57 0x2d4a142c1630509)))) (q (q (q (w 0x1ac42fa47b381fa 0x1ede2218c288beb 0x16223e3ca3319ad 0x180a2c2c585089a) (w 0x24ba2c4c5ff0d2a 0x137c61345ff8586 0x1f2e22d8bf88c07 0x312a3edc56d11b1)) (q (w 0x24f23f8c42f0086 0x69c5e8492f832a 0x15042a3844092b3 0x27ee2dd89fa93e7) (w 0x13ba515c0211865 0x2eac4ef86c50596 0x117412180290096 0x172c5568411082a))) (q (q (w 0xa600285bb0b8e 0x216c50c89291421 0x32c5e189e08097 0xb4c16782610616) (w 0xacc4fb82f303f6 0xb3a165c005038e 0xacc16581fb047a 0x1c1598927038e)) (q (w 0x16ec0e381fd05d2 0x2de431882cb832a 0x24a60cf82d2924f 0x330a4f0c4d11431) (w 0x21ac3f64b15800a 0x242c35e88450c4a 0x255c422486b92ae 0x1524435490b93c2)))))))) (q (q (q (q (q (q (q (w 0x212437988431216 0x21ae31188410c32 0x355a485c46f0dc5 0x1a5c34c8adf19d2) (w 0x21ac4f0c0fd0d7a 0x37c2435c6f30c4a 0x17642ed8b5388da 0x1b025e0c6450eb2)) (q (w 0x2cb2435c6f310d6 0x27d42f64b2d8c4a 0x1142ea83d293eb 0x3f456f8d5117f3) (w 0x21c404083a4984f 0x30a60c286a5006e 0x16ec619c3df0bd5 0x10442678b609963))) (q (q (w 0x22f45f74cc38a12 0x193419e86e297df 0x2040ed8218867b 0x64008810099af) (w 0x42415d82f299c7 0x33d611d81a499d3 0x4ba655c0f91955 0x355a6eac11501e6)) (q (w 0x4d2662c0fd198a 0x7646954de782ea 0x114c5818213145e 0x340c0988bff0706) (w 0x2240088015026a 0xb9c19c82bf0d32 0x1a9448180fd035a 0xe845254a2f9bb6)))) (q (q (q (w 0x30a4525c44508a2 0x26ba614c18501fa 0x34ae087857d06ba 0x180a6f5c1d70425) (w 0xce445b4df58bfe 0x3f416182e11bef 0x26944c588ae9bf3 0x13fc61389170752)) (q (w 0x1a94160829f031a 0x33fc17082e7115a 0x4c408c87d11166 0x37e43de80fd0102) (w 0x30a214fcdf7145e 0xce4517821b1b16 0x83409a49a5835e 0x2543014c298706))) (q (q (w 0x30a40d7821b134a 0x37ac11c49a581fa 0x292c2298081122e 0x62435282c317fe) (w 0xb8c19b83390662 0x30a651780fd05ce 0x2872525c3a51495 0x2ffc229823904ee)) (q (w 0xcc41c38a4b09be 0x6bc0c28a2f0672 0x4d41038203034e 0x30a4102813100c6) (w 0x2ba40904a1d81fa 0x18c50e82e11a0e 0x30a407e82050262 0x362e0ad8bec943b))))) (q (q (q (q (w 0x32fc488853f053e 0xb0c35284ff0742 0x30a40c28a2f05c2 0x142c4554deb81fa) (w 0x26e461384cf0aea 0x40c19c829f0232 0x37ac4d282110262 0xa7e07e8c29143a)) (q (w 0xa7c52589b90c05 0x37ac19c89a50422 0x30a40c281af143a 0x190a108c0fd145e) (w 0x1a2c2e585c70486 0x5c0108022853f 0x16c24d2c7a5003a 0x19c28c4a1d9bde))) (q (q (w 0x16c28c4a2f80c6 0x160c28d4a4b80ae 0x1acc546811d080a 0xfd45454c278032) (w 0x43c17a4c298d5e 0x1fc62f4deb86ba 0x15dc374407f8022 0x23bc3754c5f8d8a)) (q (w 0x1d5e3ab83ea9bdf 0x37de26084b7002d 0x116e2cd845b0b2d 0x2a726fcc6ab0d75) (w 0x144314a9d800a 0x25de002897690c7 0x1c225a1c0051685 0x140074709800a)))) (q (q (q (w 0x1c36002870c801f 0x1c5a4efc00513bd 0x143874717800a 0x1c5600287148e1f) (w 0x1cea39cc0050e71 0x1439b473b800a 0x1c4e00287128e6f 0x2d1a112c0050449)) (q (w 0x146074b47800a 0x25560028954981f 0xa42603c005180d 0x145da4291800a) (w 0x2ece0028bb2976b 0x3072554c0051551 0x146b44c1d800a 0x35a62508954800b))) (q (q (w 0x86a6fdc6ab195d 0x22726fec08103b6 0x1bcc5964dff8de6 0x38060cd8a9c965b) (w 0x742701c99905a1 0x2a82397c7150e5e 0xd540524aa18c16 0x381e2a98d4a9c0b)) (q (w 0x3826256828b12a9 0x16fc0ee860d0bf9 0x22840ca87f69c17 0x383e04782129c1b) (w 0x1ea2708c1bf0425 0x19f2709c88d0956 0x1c9270ac2550492 0x73a70bc1a30e2a)))))) (q (q (q (q (q (w 0x1bba0e7c7370e5a 0x15b43774e198af6 0x387604081329c37 0x8400b801d0f79) (w 0x1c5c2204e1f9166 0xddc1a38c069c43 0x47428d4e2386e2 0x242a712c4e30d66)) (q (w 0x1b242ae490b88da 0xb4a713c6dd0dc6 0xdc10a4e29832a 0x1a7c36d4e2b8436) (w 0x38be0ba85b69c5b 0xc02516c1871459 0x38c635286970236 0x14626e0c11b1b81))) (q (q (w 0x385a719c83d080a 0x385e16782d1005a 0x38d62bd83db0a11 0x38de1138231067d) (w 0x180271cc19b059d 0x38ee35781df0802 0x388271ec2650cbd 0x1ac46a44e3f8756)) (q (w 0x39063568cae9a93 0x390e1e280fb0a05 0xf1428180350855 0x391e07f85009c8b) (w 0x19e2724c1dd0c09 0x392e31b8639098a 0x393631b863d0db9 0x11242ec8df10bb5)))) (q (q (q (w 0x4ca6f8c63b0c6e 0x39344684e4f8206 0xdfe1bc837f1ca3 0x1e92705c6b11c15) (w 0x16c2014e53855a 0x2d6e3588b5a9cab 0x80272bc0e31279 0x1a9456f4e59832a)) (q (w 0x3f465f82e11a0e 0x18e41078d129cb7 0x19c2fd4d138c76 0x344c65e8e5d8bfa) (w 0x1a9416184ff17d2 0x8b417382e10d32 0x1812689c63b0c72 0x18ec31c81e71536))) (q (q (w 0x398606b87489cbf 0x398e3ae875307d5 0x2da2644cad51911 0x46c1814e658d32) (w 0xacc0e382ee9ccf 0x39ae47b88369cd3 0x4d2506c4d11419 0x1d22736c13301a2)) (q (w 0x3612737c113022e 0x22226c2c63b0c6e 0x113c15689a515e2 0x17641d4844908a6) (w 0x18dc33c849f0c76 0x5ac4f64e718c72 0x114c224844f1c3e 0x39c47258d851132))))) (q (q (q (q (w 0x18dc31c8679093e 0x113c15689a51002 0x2a526c2c44908a6 0x18dc1008419031a) (w 0x46c6054e4b8c76 0xea417e841507be 0x6fc0e385df106e 0x112410081ff031a)) (q (w 0x18ec31b8453089e 0x361430d888900ea 0x2694400837f0502 0x1124229844f055a) (w 0x39c637d88d09b0b 0x4643a44d859b0a 0x22f2739ce6d0266 0xd7417a4d859b0a))) (q (q (w 0x40c08d8837038e 0x39de0e381fe9ceb 0x20dc17e8dbd03d9 0x178c119806b1cee) (w 0xe0c7284e799002 0xa0473c81330712 0x302c4008e7506fe 0x39d6224844f08a6)) (q (w 0x39e617f8cdb0601 0x393273dc11b05f9 0x39f611988d11526 0xbfa73fcbd111a1) (w 0x336e15f830519b6 0x20dc73a81c71bd5 0x240c6624deb9002 0x39941c18aaa9d03)))) (q (q (q (w 0xafc1168e7f0372 0xdfc1198deb19b6 0x336e6c285c30bc6 0xf7c16984d91769) (w 0x236c28788f30a16 0x72417e81030afa 0x2f1423081fb037e 0x39d41bf828113f6)) (q (w 0x20744008d85032a 0x3ec6f34deb99b6 0x20dc0e381fa9ccb 0x336c40e81951bd6) (w 0x336e4008d850502 0x336a6c2c0fb0269 0x33ec1084cdb8552 0x37ae0bb85b699f7))) (q (q (w 0x394a3abc7170ead 0x28fa729c8890956 0x181451fc30707b2 0x18f436d4e758d62) (w 0x1d472c4e7f8c6e 0x1844303888917de 0x3966229844f0892 0x6340ca85db1179)) (q (w 0xa0403a82011d07 0x200415689a50c6e 0x113c229863b0552 0x2bd42ec4e858892) (w 0x18dc1168af58bb6 0x34ac41b4e878c76 0x229c2fe86b11d13 0x18ec74288890e3e))))))) (q (q (q (q (q (q (w 0x3a1666d88c50c72 0x3a140df8e8303f5 0xaa440086370502 0x80c2ed4e838c76) (w 0xab472c89a49d0b 0x114c22784490502 0x366a745ccdb118a 0x3a2c4004d9b8206)) (q (w 0x39bc4b94e839d06 0x42428549738e92 0x3a0e1548e829cdf 0xab44d2807503fd) (w 0x113c22482811112 0x77440081bf08a6 0x3a0c40e82bf1276 0x184466d88c506fe))) (q (q (w 0x29fa745ccdb118a 0x229c74585fb07b2 0x1ac418281030236 0x23141bf863b0c72) (w 0xdfe741881d19b6 0x3a2253fc0f5025d 0x16c2745c8a706fe 0xce41c285150ac2)) (q (w 0x37541d18c891586 0x114c22487e102ea 0x336c4628e8b07ea 0x37c21c2ce83103a) (w 0x10441d788bd0c0e 0x13941c288b31ca6 0x3a2c1fa888907b2 0x344a1c2ccdb118a)))) (q (q (q (w 0xe1444c839f1526 0x23141198e83103a 0x1004745438599b6 0xe1666d88c5070a) (w 0x82c0f480631941 0x8cc31c86050bf6 0xe1466d88c50c76 0x3a0c40e80fd06fe)) (q (w 0x1a6454982e086ff 0x3a0c40e80fd06fe 0x1574370437f8466 0x18f44688e7d0dfa) (w 0xe1631b84530892 0x2a4c741881d06fe 0xdfe741881d0466 0x4c2644c15f13b5))) (q (q (w 0x4ca650c11501ea 0x1be44684cdb8236 0x18dc689c4cb0cf2 0x8b41bf82af0c72) (w 0x34c1d14e538466 0xa044ee4e838086 0x213c72988b31d17 0xc7c7284e5386fe)) (q (w 0x213c14083771ca3 0x394c33b815f06fe 0x3312729c37f109e 0x15343ae4e8d857e) (w 0x36c2747c70f0a8a 0x59c4274e918502 0x24c42ed4e9386fe 0x18dc11b8233117a))))) (q (q (q (q (w 0x18e45ad49318c76 0x26641774b5b8c76 0x3a5e194836e9d2b 0x213c1a782811ad5) (w 0xca440e4d6b86fe 0x3a6e26d8d329d33 0x3a762ab84db1a05 0x20da74fc9970a35)) (q (w 0x77474f8d6b0236 0x394c6b588370d62 0xd1474b881c9d43 0x397c74bc2fd057e) (w 0x1844750840300ca 0x1ac40ee8b5b0c0a 0x113c31c8d6b106e 0xdfc42782810c76))) (q (q (w 0x158c6d74e5f9ca6 0x24d441b4daf9cbe 0x213c28486871b5e 0x14541ec856306fe) (w 0x100445380671cbe 0x20dc1a7896e9b5f 0x3a863098e5292df 0x158c1bf89d7109d)) (q (w 0x18ec2fe81bf1cbe 0x3a8e75086af0c72 0x7745ad8e970be9 0x100c2898ea3106e) (w 0xa0422785151b5e 0x397c729837f109e 0x18e43588e488a2b 0x3a842c445f58c76)))) (q (q (q (w 0x6fc4eb4daf8c72 0x213c2fa88371b5e 0x397c2b18e5306fe 0x2d6c4b788a68beb) (w 0xf6428a861107ea 0x394c72f85630bea 0x1e9228ac37f109e 0xd3c1ba82ab02d2)) (q (w 0x17d61bf884f0502 0xdd24b7c2ab0f49 0x213c14089d782d2 0x213c1aa896f06fe) (w 0x13445d0496f86fe 0x38c07e889911a2 0xc7c31b863d05c2 0xdfc194884e96b7))) (q (q (w 0x36be16684f29743 0xa045d0835506dd 0xbd25d0c37f109e 0x9142e445078a0e) (w 0x237446c42418482 0x394e0e38a069c93 0x25da72fc0910861 0x271274bc2b5056e)) (q (w 0x22ca5dec1c7177a 0xabc31b86391a26 0xdfc4b78233045a 0x3a8652b88989a27) (w 0x344c1bf8e8b109d 0x3a8e1d789fa9a27 0xdfc42782bf1d31 0x332e1ef8cca9d33)))))) (q (q (q (q (q (w 0x30e64ad8c39106d 0x2c160818b0511b9 0x3a52752c5631d29 0x1acc74f4ea7838e) (w 0x2b6618f8ad89d3f 0xdbc74c836505fd 0xa0411b823306aa 0x20dc359837f109e)) (q (w 0x53c47d4d6b9ad6 0xb8407180fd1132 0xa041ba836f063e 0x35ac453837f109e) (w 0x3a661bf884f06aa 0x3a6674c8ba11039 0x3a52640c3451901 0x71c1a78bbd0a0e))) (q (q (w 0x1b9c06588e28a0f 0x7d403785f10e1e 0x22241d483df082a 0x22f439b861b0bbe) (w 0x6540c7834906a6 0xb441b7818d0326 0xafc40e8e51059e 0x200433b8507106e)) (q (w 0x21bc31d86370c5a 0x14544628d130502 0x35ac453837f109e 0xdda6b5ce990562) (w 0xdfc427828102c6 0x2b646b582ab0f4a 0x344c31b863d0cee 0x16410481ec95b3)))) (q (q (q (w 0x7ac03385bc8413 0x19c6bc4d1383da 0x18dc1058e849ad7 0x20726bccad90c76) (w 0xc7c194818d1452 0x20040f5836f03f6 0x1a2c2848d790dce 0x2abc2f785f1117a)) (q (w 0x6fc140823307be 0x22241bf884f15b2 0x2342728c515118a 0x309c0ed87491d3a) (w 0x145456c8d1309b6 0x17d441b4c278466 0x2b641198d13184e 0x309e72888a70a2a))) (q (q (w 0x2b6441b85f503d5 0x27c22fac2330a2a 0x166c383853f0dce 0x12ac0b786790b3a) (w 0x2bfc15587a5099a 0x18f41058d79117a 0x18dc22784490c72 0x1adc56c81bf0502)) (q (w 0xdfc4278c271166 0x344c28a88c51112 0x14541198e51114e 0x3a3440e49f195b2) (w 0xea41e188bd13f6 0x13240f582090856 0x19c008822d055e 0x2b6411989f103da))))) (q (q (q (q (w 0x1454462880106fe 0x14942318baa984f 0x171c2ce859b0486 0x10c41d4849f0b96) (w 0x824437816f085e 0x19642dd89f10466 0xaac3d28aad07b2 0x82c1bf884f15fe)) (q (w 0x35e445e8ad9037e 0x14966138515118a 0xf642928b3f1165 0x309c6bc88bd155a) (w 0x2b6410481bf13e2 0x149628a88c50466 0x2cfc157807f03d9 0x8b42e18aad07b2))) (q (q (w 0x6fc462837f0892 0x8cc28a8ad90412 0x207203fc4c50a4a 0x1a2c49884ef01de) (w 0xf6403385ef03da 0x186c2d084310752 0x6fc262807f117a 0x23141198ad90412)) (q (w 0x1fe29288990a2a 0x17824f8c0670809 0x16da613c20b0406 0x4b406085e10cee) (w 0x7ec265818d02e6 0xf446138801055e 0x8b4008806300be 0xdfc14086370892)))) (q (q (q (w 0x145456c8209037e 0x7b202fc5250466 0x8cc45e805f1af2 0x17e03f851515b2) (w 0x46c28e83651b89 0x1acc119837f046e 0x17c55788a70bea 0x113c03f888913e2)) (q (w 0x2b640df8515118a 0xf442ef405f9166 0x7b40fd8011031a 0x1124119820b1002) (w 0x6fc140863b0c6e 0x37c4292851515b2 0x274c2ed407f8a4a 0x18ec31b89311002))) (q (q (w 0x170c56c81bf0502 0x3046bc8e868183 0x1fc203fc07f0c36 0xf6429282330412) (w 0x231403f88bd155a 0xb9c10581bf0a2a 0x2b641018ba1103a 0x14fc37088d08183)) (q (w 0x38c060888919ee 0x226431b863d05ce 0x207403f88bd0a4a 0x30656c82031742) (w 0x30418f816d06ed 0xdfc427805f0502 0x27cc37385968183 0xdd4135830b0e76)))))))))) (q (q (q (q (w 0x7ec0c88e9306ee 0x21bc31680c11002 0x120c29288990502 0x213c02f8aad15fe) (w 0x231403f88bd06fe 0x17e56c81bf0a2a 0x17c46686771295 0x2b64119896f03d6)) (q (w 0x7ac35686bd0a2a 0x145456c823312de 0xb8202fc05f119a 0x1bcc360407f81fa) (w 0xb5a101c8d10183 0x6541674209831a 0x1d2403d8e728417 0xdfe0b88dd51956))) (q (q (w 0x112610186251001 0x112445383df1871 0x22f430788c5156e 0x80e4ab82030c32) (w 0x80e10186f311a1 0x2442224c1951bb9 0x331417386a50dae 0x3f46c683c5197a)) (q (w 0x149603d81328a2b 0x13ba2fac3a91589 0x1040db4677875e 0x24c618f82d0919b) (w 0x25be2e58c750b8d 0x274e2b886590dd1 0x301a55bc7130ee1 0xa1c1004ac58e2a)))) (q (q (q (w 0xedc2e54ad98322 0xf9c5564aff832e 0xb42e543e78392 0x1cdc0e2870e9743) (w 0x30e62ab8e7e984f 0x100a63ac31f0dc5 0x151c2ce4cab80ca 0xe1654983849a27)) (q (w 0x10426bcc34506e1 0x1ce2240c47d0902 0x2cd26f8c3530692 0x2d6e15f815f16b6) (w 0x1acc08d83650609 0x8cc4278b5b114e 0x1bf473e4e51846e 0x43c4ea4e7391a2))) (q (q (w 0x3932742c57d1cff 0x20dc46b831f0df2 0x39cc42788d11ca2 0x105c1ef88c49ca3) (w 0x1e9414680751cb2 0x127c26284cb1112 0x18e437c867b0cfe 0xa2739c05f0c6e)) (q (w 0xebc6198aaf0bd2 0x134446285bb1c6a 0x226430988bd1112 0x30e4400861d098a) (w 0x1be4739867b0cfe 0x21bc31b862d0c72 0x2344728881d00be 0x53))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,532540),(6,8560329696078257004680),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(20,129207716470849),(25,62871669684270893737582734),(37,5192923286723219292046818753814569),(47,1925297),(63,117110606307506),(82,53330676531260),(87,927845989125062799),(91,46733606690866),(96,16980582632),(111,1031445275377049801),(144,963869838073323654),(155,7933032307332180639879),(161,1031441426750709908),(189,60479448473622),(190,222108194734179),(191,224307217989731),(192,213861857525859),(193,125359158239381),(208,1153060607123661005),(209,10773348923201055662084),(210,10773348927599370608644),(212,8560081978854747472005),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(229,463904850171019311),(231,262460819745340580137078677510),(232,10847144907794660253702),(233,10847144912193109417990),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981531652230),(252,67),(257,2040043),(260,90713736257556),(261,454896551270432809),(264,1008923427472842921),(272,968374535937245319),(274,1769972931565568044),(288,55531914371117),(294,1035950524204638342),(295,633901773306272447823716139170),(305,14647174191377277050886),(322,4362461201),(328,32038895664264827462058000),(335,1639365795270721604),(337,8633945523490613641361),(350,14757656497436332810258),(357,3911173669917072728105),(381,105014636109975),(382,104465886920854),(386,1107989974220185750),(388,11878801440),(397,1031424932129874068),(414,1153060607593193645),(416,8412620620654405927060),(424,423386197419933718),(428,8188051515),(447,1058464122885546129),(450,1058462473618104494),(459,80273342496835),(463,99515802632276),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(476,11953868503918762827780),(477,11953940561512800755716),(488,954875284611965060),(489,1026932878649892996),(490,1026937276696404100),(491,1026937276964839556),(499,463926292795170823),(500,12027664488512367419398),(501,12027736546106405347334),(502,12027736550504854511622),(513,963883583378350214),(514,1035941177416278150),(515,1035945575865442438),(527,2398355985747239239697),(539,70126147096801536703266948),(540,125908377288837),(544,15053020595190753755202),(546,923326993851793540),(548,454899300049502249),(549,932334193106534532),(552,986377388634980484),(554,119860593524899),(557,53332622811168),(568,108313439215748),(570,130298906689572),(576,52232104517700),(579,463924644199129120),(598,262470492148165809933201719312),(611,70126110207823587592184006),(643,463918594737496105),(650,5213205736226699368600537216155816),(652,122060220711062),(655,1013428127551529110),(658,87970997739655),(668,9445795942808658911401),(669,74357719601440902302261449),(691,122407650382626226256314434),(692,6510305312),(697,53331683303456),(706,15034212566),(708,1071984270166769830),(720,1044958822098567304),(727,981901280825409620),(734,968391031162069127),(736,15436906723),(743,905311496099233927),(745,9445872513349582291125),(761,1076488417469587590),(762,117107921231941),(767,125906229469331),(769,1026937826452086931),(772,136905708331237),(778,136905708331177),(788,136905708085417),(800,200118431940684),(801,200118431744044),(810,1135037413527748780),(815,1648378493358686254),(820,131407076245678),(827,454910297112125460),(861,139104933036264),(870,9076816018191838306487),(871,138555311235258),(900,1751936540138848260),(901,53332153114644),(902,1769950938648330244),(903,1787965337157812228),(904,1153027620096827559),(905,1751958533056086060),(906,1823994134176776196),(907,1842008532686258180),(908,7748447747163028619411),(910,3350793),(911,8781695141208057897161),(913,3252517),(915,3350821),(916,3186983),(918,3252519),(919,252559716987521837668862312452),(920,3350823),(921,14646976032994075500562),(922,14352044320389790793794),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(926,15034212557),(928,3350833),(929,14499618272979467206722),(930,14942340130748496445506),(932,129202415255684),(934,3252549),(937,3252551),(938,3318087),(939,252563344724350999821138575364),(940,139104932896988),(941,968374537145360519),(942,14610298737421724516418),(943,139104932864215),(944,3318097),(945,2287643990610569142309),(946,17614238548355979832402798062946484240),(947,15053034108739421585474),(948,80273342496875),(949,756685010740740136),(950,1026900988382969956),(951,900800198816596040),(953,954843394345042004),(957,3006791),(958,864771401797632064),(960,1837529677708247086),(961,138548264091780),(962,963850593599782998),(963,819735405523927094),(964,574474002033395896488501248134),(965,8634116662475879710870),(970,1153060607526346952),(971,1035908187637710950),(981,959377233696587923),(983,118210789040294),(985,8117526758669507674244),(987,138553499295951),(989,1139534415213011125),(990,1008886589873487968),(992,810728206269186100),(993,116010624778388),(995,66498779297103047728365716),(997,55531042119757),(999,1153052362330144817),(1001,66498779337617297264885796),(1003,140752589668497),(1005,463924093772251209),(1006,1153027619291398205),(1010,1108003719927685303),(1016,70126110207819738898407560),(1030,1108007568822427798),(1042,88517196365909),(1043,4746623651983288989274405549965447),(1054,8523395679379461947524),(1055,486444288650321940),(1067,864791743903596608),(1069,454900949786730537),(1071,76472860084835697019748486),(1073,2150098844208105591415721020260358),(1075,1031448024021803144),(1076,1031427681311695017),(1077,1139547607808778304),(1078,9150634525732254580777),(1080,8412530547011919970441),(1081,1117012568181407864),(1083,1116972980930379896),(1085,125909182521477),(1126,810742502202318997),(1130,35738154885152),(1131,4362567735),(1132,463922444504809545),(1133,51682885672982),(1134,6308913214),(1135,463918595274473480),(1136,463909248217432086),(1137,463922444504735766),(1138,144296340263207871467024375518977994047492),(1139,1071984270166614182),(1140,887309742778802308),(1141,1116993323036344440),(1142,12483518613),(1143,67624126308374),(1144,51681207705622),(1145,51682885394454),(1146,9445872506202152935572),(1147,34088551882774),(1148,5838921781),(1149,50583374045204),(1150,1153060608197230779),(1151,5839167543),(1152,959382182840926341),(1153,959382182841196677),(1154,130304208306228),(1155,130306355789908),(1156,141303955062848),(1157,1153060606586691772),(1158,1153060609405583580),(1159,60480052568134),(1160,120960574963893),(1161,140754200109225),(1162,274854729019115366590001463342),(1163,8633945523490613698722),(1164,64987179143083960426365063),(1165,55530907795492),(1166,1139538264443338948),(1167,8707894651363880632489),(1168,74357498236005668642955430),(1169,968378385771675798),(1170,1040449725517078678),(1171,463926290647785513),(1172,454892702778163205),(1173,60479448473670),(1174,1013427028241260745),(1175,454893802491289620),(1176,103907406004244),(1177,110512261300374),(1178,67076518060087),(1179,17181909193),(1180,135802303979668),(1181,1040435979809603750),(1182,30240126828564),(1183,990909029768831124),(1184,1153027620096778400),(1185,1153045214430568608),(1186,7382745139),(1187,756686656652083240),(1188,900801844728102964),(1189,16712007863),(1190,1116974629257904180),(1191,1153060608197492924),(1192,1153060608666992819),(1193,138548465008692),(1194,262470492037476332793191841836),(1195,17181909207),(1196,9334921796642577686697),(1197,17181909175),(1198,117110606307475),(1199,1153027620231151785),(1200,7933005284632488460420),(1201,1107986125593690175),(1202,9445872513898734166197),(1203,1153060609606778941),(1204,16712007895),(1205,120960709206164),(1206,8560185559446818193543),(1207,88255311515560969450618884),(1208,855784545856962695),(1209,9076856534643418120324),(1210,55529901023268),(1211,2150190453584585897409895756611588),(1212,1044947826982305928),(1213,1053947328648847525),(1214,1153060607593390268),(1215,571989054014909715107240132740),(1216,855784546259771542),(1217,810736450055700532),(1218,954851638131720256),(1219,963858837386477632),(1220,1044941227764777096),(1221,56631627382820),(1222,1139548160517742812),(1223,127554691555464),(1224,1153060607593250925),(1225,6308978750),(1226,9445872507302470000848),(1227,116010759012502),(1228,6308741171),(1229,9335052421375286984858),(1230,9445872513899069808828),(1231,9445872500154973159629),(1232,46733808001044),(1233,105016045519015),(1234,981897982155816976),(1235,131407076188334),(1236,77379886544987041975279776),(1237,16039788606),(1238,9445872504002324045993),(1239,51682885484566),(1240,968374537145335958),(1241,118209782243382),(1242,9445804932963134414984),(1243,53332153073696),(1244,905329639316308104),(1245,74357498235995219993215048),(1246,32989040254996),(1247,905311496099233937),(1248,110511657238673),(1249,108312633966725),(1250,35737819299878),(1251,35737819324454),(1252,10067443733),(1253,8560320698775009566884),(1254,9076816018191838306482),(1255,53332153090118),(1256,45633759518740),(1257,67077122302031),(1258,51681409032214),(1259,35738289045521),(1260,72241878047169870420320452),(1261,4362469408),(1262,6510092336),(1263,262468981064678267941168398340),(1264,9445854490153905987752),(1265,9335106447525834768546),(1266,310770916827136005),(1267,32989040255012),(1268,2150183033198643116711202311913476),(1269,8781695141208258961583),(1270,53332018855968),(1271,9335097462319832735940),(1272,1035941177416278183),(1273,123314344747336099095494722),(1274,495452588020785190),(1275,34088551882790),(1276,53330676531248),(1277,463926291520200745),(1278,59380406575172),(1279,486444291267928132),(1280,53332622934081),(1281,53332488675393),(1282,16845094974),(1283,454892702644117542),(1284,486444289120182308),(1285,9335160511064878760114),(1286,50583374045237),(1287,53332018872373),(1288,486444289657053225),(1289,8412616123095850721344),(1290,97311141625888),(1291,77380034150464820049575968),(1292,454914145604223049),(1293,414377898519330836),(1294,1153045214430617760),(1295,454910296508121096),(1296,8191322751502737924134),(1297,8412616116498780954676),(1298,8412616117598292582454),(1299,589329584920792349826102902918),(1300,103366375415972),(1301,8634058124478226407589),(1302,8634116660276118233255),(1303,122060220457095),(1304,6510329941),(1305,99517749108884),(1306,53332622876752),(1307,9335097462319832473764),(1308,53332622876704),(1309,436895898602676292),(1310,53332018872340),(1311,609126650398519927660924878935),(1312,9224227824150620070042),(1313,53332488675360),(1314,30240126844950),(1315,8560320698775009263749),(1316,47833453846550),(1317,122060220211335),(1318,454892702174330888),(1319,1108003719927218271),(1320,963862685744357416),(1321,9224480046622017249427),(1322,9224480046622218576019),(1323,53332153114689),(1324,10738647061),(1325,10067542049),(1326,6510329948),(1327,68916151280405058473836608),(1328,1108007568553975958),(1329,110512261300372),(1330,1040449725718405270),(1331,9298023809293577765012),(1332,138551351550127),(1333,54432335847494),(1334,1044961022799618212),(1335,118211795779732),(1336,88515048620092),(1337,8188051521),(1338,8187994177),(1339,59380406312996),(1340,47833118335026),(1341,1153052362061488304),(1342,13825794191),(1343,117108727005331),(1344,1153060604975915181),(1345,1013420430366113928),(1346,136905708339425),(1347,12886466733),(1348,9076811512392852299974),(1349,1108009218089869510),(1350,118210789040275),(1351,454910296507842580),(1352,1031445275242807501),(1353,106115557138606),(1354,1062975421308764229),(1355,68916151280401209981665300),(1356,1026924081684324520),(1357,1107994922022486151),(1358,33551491928950896100589612),(1359,56630419439654),(1360,9076870067985376272585),(1361,794716),(1362,8560329705973257527462),(1363,69521019978091384634785926),(1364,262470492037476332793527459884),(1365,99517749002373),(1366,56631627399206),(1367,463926292795432998),(1368,8560329705973257527465),(1369,67627347927110),(1370,9445872500153832251552),(1371,1643872141999194156),(1372,1153060609605869629),(1373,1153045214095073440),(1374,9076870067985174544455),(1375,16913186911),(1376,1107986125592780823),(1377,10738647173),(1378,2150098845719447346883892655210500),(1379,17181909223),(1380,9445602264932722991264),(1381,138001327235220),(1382,77380587354613805667205188),(1383,77379886400860857709117600),(1384,633896029395852146353091379345),(1385,794709),(1386,103366240837765),(1387,1153060609606852796),(1388,454899299512557576),(1389,463918595878494230),(1390,77380587377131808972079252),(1391,117112082825397),(1392,5839167510),(1393,124807187701924),(1394,124806717800596),(1395,8781690634858913120422),(1396,118211795779765),(1397,9445872500153832145056),(1398,1013430327111630998),(1399,1040457422433992870),(1400,360328106927792145),(1401,1040432131183132807),(1402,71335183677961894102401192),(1403,1031423832416747653),(1404,1108016912255041711),(1405,1107986125795221654),(1406,626473528607483721824894992534),(1407,454917444138770437),(1408,1040435979809628310),(1409,117659959222405),(1410,824249997582819351),(1411,100615380787239),(1412,8486367012868504215616),(1413,1157548814124613768),(1414,9445602261084432236694),(1415,1139540462862303355),(1416,9076662876011016405140),(1417,1067469673342738564),(1418,247610980104290664207699984388),(1419,14429905059),(1420,1139534415078768788),(1421,9335106449725394895010),(1422,138551150149807),(1423,9076870068535266418886),(1424,74357461319984126634999870),(1425,959382179284066437),(1426,138550679625751),(1427,77380587570812985120686244),(1428,1135032463845400645),(1429,125355601207437),(1430,139104932520105),(1431,16711950537),(1432,633901773121805018082743582889),(1433,99516809379987),(1434,4362567712),(1435,35737685065760),(1436,114903864623172),(1437,959359089606967336),(1438,936859236700594312),(1439,1013420430365892744),(1440,4362510368),(1441,2048766033420227578026672261546020),(1442,8486403092793753395252),(1443,119989355976491107170304004),(1444,70125113953013925757911172),(1445,1013406682913554568),(1446,824258248953725061),(1447,64987548154537074985451652),(1448,1153045214564942031),(1449,995412079304810661),(1450,824251100920053800),(1451,824257697989820468),(1452,4362526773),(1453,1058446529893425217),(1454,9445602261084499468448),(1455,121502545199136),(1456,990909030103941189),(1457,16040017982),(1458,98410451886102),(1459,7047444454062500708488),(1460,103366241173637),(1461,5192923326925279062997258722361504),(1462,90716488089668),(1463,6936790978778857381956),(1464,382843355748802580),(1465,77380587534779238151790760),(1466,6510305342),(1467,1130538760830238870),(1468,495452590638030889),(1469,1153045212618539184),(1470,34088551628819),(1471,88859848212345678522023942),(1472,53332421550148),(1473,53332421550112),(1474,127008023060627),(1475,1153060607593251003),(1476,1026932878649893029),(1477,9261373528722122129470),(1478,463924642386993193),(1479,7382769729),(1480,7382769719),(1481,7674777890300112208007),(1482,1031442526463713481),(1483,1139527817807634633),(1484,990909030104211589),(1485,981897982156210240),(1486,3691388975),(1487,247725470047715335),(1488,454917442997755909),(1489,6510239806),(1490,8187682863),(1491,9076622340864584368191),(1492,6308634671),(1493,4021795574921199894572),(1494,4021795574921199894577),(1495,13503566157191332872238),(1496,1040453574143393993),(1497,4021732513529488326700),(1498,25390246441303524251942918),(1499,103366375415956),(1500,7181475876),(1501,7379562373944026071057),(1502,463909248888660009),(1503,247725470584791078),(1504,76473745614135025456545992),(1505,56631425687559),(1506,59380540940324),(1507,1139516820879220884),(1508,11953868506667541897220),(1509,200118431785009),(1510,59380540940356),(1511,980480551227314684194674253890),(1512,1139516820879220900),(1513,141299458506806),(1514,17247526976),(1515,77380587498732848476881044),(1516,4021809092317285990449),(1517,876638),(1518,6308741179),(1519,6308765755),(1520,454917444675936324),(1521,9076798001593970114583),(1522,56631627014151),(1523,436896998047211552),(1524,108312969494662),(1525,9335119979764321132676),(1526,6510313504),(1527,1026940575633997924),(1528,1040457421293019305),(1529,968378385771700374),(1530,12818792542),(1531,90716957876292),(1532,1049450876786745509),(1533,1783486482179801134),(1534,7181475908),(1535,9298167939327208341652),(1536,9076653868811559428119),(1537,579421832775745762476176982148),(1538,12064648055249806393410),(1539,14905446628855839596585),(1540,9076843046387410460847),(1541,981902380337037398),(1542,968389382095954055),(1543,2150168177918171692144604718940204),(1544,50583642480708),(1545,454917441722884132),(1546,1040453574143418569),(1547,16040018014),(1548,1139534415213011092),(1549,122060219670551),(1550,15089819494550180372486),(1551,122060220784775),(1552,131399827570750),(1553,1117012568382709880),(1554,8412674679794329354372),(1555,17613609726801645310645872814238875652),(1556,1040455223679312073),(1557,123709488226439),(1558,1153060609606516909),(1559,633901773896631307477961785506),(1560,108306794856456),(1562,70730573144651400432124101),(1563,579424855201015800836289790100),(1564,1153060608600187093),(1565,1053948428160475298),(1566,436900845800652817),(1567,12617949347),(1568,7822068058931142991945),(1569,9076838533990616055943),(1570,968391031363379333),(1571,8560226111637156855941),(1572,1040453574143320214),(1573,70126110207819738898301060),(1574,5132058759699407531524040141357188),(1575,609136625549358428175966994566),(1576,959377233696596128),(1577,1044945627757289607),(1578,1044949476249747589),(1579,9335178527112722751676),(1580,959382182505652371),(1581,999917328266616967),(1582,1139534415481462938),(1583,7382720599),(1584,963886875000152150),(1585,77380587620352029118341288),(1586,14647174186978827886598),(1587,1067478469435760772),(1588,12027664488512367419431),(1589,463906499438460975),(1590,463901001544548359),(1591,56631426162767),(1592,139104933036263),(1593,8634089656273023344775),(1594,1153060608667254845),(1595,262470492148165807733977137168),(1596,4746640984655217755168260771561623),(1597,7859218307238809895077),(1598,16711753921),(1599,53332622876737),(1600,100616454529047),(1601,9445746397715132653728),(1602,139104932864183),(1603,60755200913682507282546728),(1604,532528),(1605,110513066606725),(1606,76472859994752709356159124),(1607,74356022293794146663907478),(1608,1139534415078654100),(1609,1153060609606852828),(1610,64080447947945132722143376),(1611,9335106449724992143520),(1612,118209782218900),(1613,609136020865038158979241525385),(1614,1044961021390258340),(1615,9445777926760882086064),(1616,118211795378312),(1617,1107986125593673863),(1618,130298906689604),(1619,1108007568553951415),(1620,855784546259615879),(1621,963883583378350231),(1622,139104933036225),(1623,16980582646),(1624,495452590638293065),(1625,7785431311700773118084),(1626,1035950523265114246),(1627,609136020496080754009288392838),(1628,74357424376962982666748038),(1629,51682885673015),(1630,1049447026616762533),(1631,10738630791),(1632,8560194582591139020881),(1633,544757998046121431976292982854),(1634,8412674663849934520452),(1635,8412530547011919970436),(1636,12027777091697191215110),(1637,463922444504735782),(1638,1044961022799421613),(1639,53332153073729),(1640,1062977070912282788),(1641,139104933036261),(1642,1108003720128938134),(1643,1044935730206638215),(1644,1153052362329686097),(1645,118209782218888),(1646,9445800446957035438268),(1647,4021795574921199894565),(1648,269901457557125374614260187202),(1649,116560313360519),(1650,463918595744276488),(1651,120960709206212),(1652,47832447107091),(1653,454917444139032612),(1654,1031445275242807497),(1655,69520245214845237038596230),(1656,9445872506202488479932),(1657,9445795942809799827632),(1658,10773348927599706152964),(1659,454914145604149268),(1660,1153045214564786336),(1661,959377234502000809),(1662,936859236700815493),(1663,1031427680908943508),(1664,35737819324438),(1665,120960574963845),(1666,8449631216137508806790),(1667,887312492832915590),(1668,633901773896631326170330546338),(1669,792726454291046533),(1670,35737819283488),(1671,1062977070777917636),(1672,4362412049),(1673,436895898468458528),(1674,1040449725517054102),(1675,76473745438468247414636692),(1676,8781695141207319584934),(1677,47834460618805),(1678,1153045214564942025),(1679,53332622778385),(1680,6510272579),(1681,53330676514871),(1682,53330676473909),(1683,103908211351584),(1684,1139536614907412668),(1685,712759),(1686,13221675141),(1687,125908377215123),(1688,1044962122512498852),(1689,1139534415078768836),(1690,1153045214564843713),(1691,7932955736241568268438),(1692,99517749108869),(1693,120960709206197),(1694,9445746397715132317841),(1695,110512261218452),(1696,1108003719927685270),(1697,123708011364500),(1698,121502545141825),(1699,46733606707253),(1700,1040432131183288470),(1701,74357203052067294224728214),(1702,9076807010442827939990),(1703,761196308023378065),(1704,117112082899092),(1705,8707908164912011411631),(1706,1153051262549876912),(1707,117110136520868),(1708,292768063391268881),(1709,136904768757953),(1710,1013427027905642644),(1711,1108007568553951367),(1712,122060220711095),(1713,118209647952019),(1714,454916894383292489),(1715,122060220711047),(1716,17614238560735380151456110419145769004),(1717,1108003719927357575),(1718,12027736547755672788998),(1719,53332152926230),(1720,136904768757975),(1721,436896996973273110),(1722,1139538264443338916),(1723,574473397570472581674774593668),(1724,105007723020320),(1725,17181909221),(1726,12684845202),(1727,5192923331458787924176897119510676),(1728,1139541011276013700),(1729,88517196365916),(1730,117108726890629),(1731,3800466176181140906025),(1732,1031430430090764457),(1733,10805321820),(1734,1157564206750924981),(1735,35737685082132),(1736,14831853600),(1737,121506840191070),(1738,1139528917520589001),(1739,110511657238663),(1740,1044948926493917320),(1741,10133889074),(1742,5839003670),(1743,110513200824455),(1744,1139534415682830529),(1745,9445872500154369015956),(1746,138003609215111),(1747,4362526768),(1748,9335178524913699397813),(1749,1031445275242733749),(1750,87970997764105),(1751,3394583752918373408805),(1752,35738154885168),(1753,16711688361),(1754,9445795942810135167150),(1755,9482495749231247278216),(1756,16980582601),(1757,9445795942808591663279),(1758,118209782030471),(1759,123160269398222),(1760,122060220833975),(1761,1044949476249731241),(1762,1108001519562055830),(1763,532533),(1764,1139527816666603701),(1765,4990047236500344315685013342699654),(1766,125906229543045),(1767,12684107808),(1768,139104932602039),(1769,1108003719927611575),(1770,118209648001171),(1771,69521536667095274670841990),(1772,74357498236005667703169159),(1773,959366238378991749),(1774,35737685082148),(1775,1153060607592603709),(1776,12684369985),(1777,114905475432480),(1778,75319298277412),(1779,123708011348104),(1780,1130524467044843668),(1781,9445746396615688069265),(1782,92919471177861),(1783,60477300727830),(1784,1819512527936544812),(1785,9445872504003465158832),(1786,959376683940782227),(1787,8634089656273022886021),(1788,139104932921559),(1789,16980582615),(1790,1044935730676441223),(1791,141303956013140),(1792,2251602512182125906907287949582373),(1793,423372453860253716),(1794,6510092348),(1795,5132058763931275166043742632820886),(1796,144294679032498808326202026140991415001134),(1797,1071983720276615337),(1798,8412679160296561352741),(1799,792726454291169425),(1800,792726454156722215),(1801,1135017066924613713),(1802,1071984268623061157),(1803,2028404386586195586886435954900998),(1804,60478978646078),(1805,60479649800254),(1806,92919471194247),(1807,1008926177124515936),(1808,262470492037476332790507159556),(1809,122105418783588137889505312),(1810,122060220588179),(1811,77380587570810235804811452),(1812,454892702778335252),(1813,1044931881915957381),(1814,1153060608667254963),(1815,1153045214430625985),(1816,118211661512887),(1817,549710364806472495737670254724),(1818,47834259382345),(1819,105565801316527),(1820,454896551270432813),(1821,8560329705974398263431),(1822,1648378493358686257),(1823,17614096571487847391846150224063021060),(1824,16980582583),(1825,120960574890117),(1826,8117526773515532419205),(1827,8117526774614708363397),(1828,463922444504735806),(1829,71032840871473328574242824),(1830,140754468823228),(1831,10738532375),(1832,15772426421),(1833,3800484172986658979881),(1834,963883583378350217),(1835,81917307691044),(1836,71032989125458466867322897),(1837,117110606307488),(1838,9076870068535266394247),(1839,1044949476249747601),(1840,1058461920909115524),(1841,2150187984958800258232302042628102),(1842,1013427027099844741),(1843,1108003718115508390),(1844,463904850171043881),(1845,1058445972151377942),(1846,10738622600),(1847,423386199232012307),(1848,17248903361),(1850,4827785482278566801817606686490711),(1851,463901001410486280),(1852,74357424264358147099312296),(1853,118210252169382),(1854,140753260519605),(1855,51682885509175),(1856,68916630976875698041798824),(1857,7342691439533838475398),(1858,5839003703),(1860,15772074071),(1861,11879063617),(1862,8412674664949647474820),(1863,262471398990104467993576652804),(1864,97311141625911),(1866,51681207705638),(1867,2150190453584401461496005454520324),(1869,1139534415213011140),(1870,1139534415213011077),(1871,999917327058518166),(1872,1058462467174883393),(1873,3800484189480675614761),(1874,122599707697190),(1875,463922442826866729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676383,get4 s2676383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213a619c0b71131 0x18aa014c8b30052 0xa3472c80751c96 0x392e44482031002) (w 0x4bc6de8e611935 0x46c35981331586 0x16a419f86e29cb3 0x1e9472586131cb2)) (q (w 0x19fc24f84c50996 0x18e411686f90cf6 0x213c02f8637046e 0x30ca725ce51103a) (w 0x20dc15986f91872 0x234401488a71c96 0x22cc728881d109e 0xb5c0c788628053))) (q (q (w 0x392e0a683709867 0x1c5c72cc4830881 0xc422f85450de2 0xb5c27685090d12) (w 0x2dc4086810705a2 0x18b42be84d111b6 0x294a730c0ef10de 0x2b0c097810109c6)) (q (w 0x398445386b30236 0xe4c1ca8345063e 0x207402f863b0c7a 0x30e444c81751ca2) (w 0x26f440e463d8dfa 0xd9c1c84a539ca2 0x20dc0778a53063e 0x1bf461c88990c7a)))) (q (q (q (w 0x207402f82370466 0xa446881751ca2 0x132c33f40299166 0x18f611d82ce846f) (w 0x13242cd816f0f49 0x3a82459c029093e 0x22cc33e861b0a2a 0x17c31b8639045a)) (q (w 0x35a2116c0290ada 0x2dd4143828308b6 0xd544ee8167199e 0x15b45ef886f0c5a) (w 0x12ac3d245158052 0x145444448b38b36 0xa42c68707045a 0x80e1b488010406))) (q (q (w 0x19fc24f816d0b35 0x17c31b86390406 0x39f2101c0290ada 0x80c42788d10df6) (w 0x8b65ad8e888407 0x8b442782110709 0xa42c682330406 0x8b634285ec8407)) (q (w 0x116c1c2c47f12a9 0x1bbc5ba83271752 0x38144ee8167199e 0x21bc3168bdf06aa) (w 0x80c40e80290ada 0x160c980048407 0x19fa28ac1c71995 0x166c24f87079ce2))))) (q (q (q (q (w 0x127c0b0859a90df 0x234437d867f14a7 0x15b402f86370c72 0x80e101884f0052) (w 0x1c3a5adc56f1cfd 0x3ec0984c398222 0x36b60718dac9ad3 0x39464278e050051)) (q (w 0xdbc4fb81f3059d 0x39c620e851c9cc3 0x4bc0ad81711165 0x177c2ed8e711112) (w 0x38c0c68195117a 0x18ec31b82d1059e 0x394410188a70052 0x2fcc180881d0562))) (q (q (w 0x229c08d86b31c62 0xa2459c8010406 0x18dc31c886f02d6 0xe2a437c02900be) (w 0x21bc3d281711526 0x1e92119c05f0466 0x56c01489bf02d6 0xf640358c308717)) (q (w 0x136c28e812d0bbe 0x18ec31b80ef1132 0x38c1c5888902b6 0x39da4dfc203114e) (w 0xd5c1ad82911b5a 0x18b44df86af118a 0x229c0ad881d1002 0x2a5420c462d8406)))) (q (q (q (w 0x222431684ab00ea 0xa431d86370716 0x1c1a1c5c0e31002 0x127c02f86370c72) (w 0xda4014838b0b36 0x20da1c5c3450466 0xe2c45e462d9b36 0xb3c0c68195031e)) (q (w 0x207415989bd0c5a 0xd1445988370466 0x1e92119c8011ca2 0x80c453886f06fe) (w 0x2724168437f9ca2 0xac44b980890717 0x1acc17e830103b6 0x80c45383450236))) (q (q (w 0x18b61bf881d0466 0x353a31bc0e314b5 0x12ac383c7a502e2 0x18dc2cd8d3f1112) (w 0x84a31bc0e30052 0xbcc3a481bf0112 0x17c0818119022a 0x26f4167818d0c6e)) (q (w 0x229c31688370566 0x207472882330406 0x181c45e423386fe 0x1d2641280288c5b) (w 0x654357862d0bf9 0x39a416781bf118a 0x18ec31c82b313ee 0x3932316c203114e)))))) (q (q (q (q (q (w 0x38c097837b0702 0x22cc468899905a2 0x8cc728862d106e 0x18e61bf881d1002) (w 0x18e408d862d106d 0x8cc10188a71002 0x1c1a316c37f103a 0x1d2444c46399a3e)) (q (w 0x18ee04a8a610266 0x2fc290803b169d 0x84c0ee8a7d13e2 0x347c3d28171011e) (w 0x1f842c3863b1112 0x163402f8453089e 0x2222227c6b30052 0x6342278d3f0c72))) (q (q (w 0x2664014863705aa 0x23c68f87a4889f 0x63469f82131112 0x27dc16780e3037e) (w 0x113c41b82b3137a 0x80c453802900be 0x18b41bf881d0466 0x46c735405f9ca2)) (q (w 0x80c453805f0206 0x17e1bf881d0466 0xa40b38a390051 0xdfe29f8a008467) (w 0x229c11988991a76 0x80e40e80290406 0x17a119c34f1cd1 0x80e42782030652)))) (q (q (q (w 0x3932227c61b1395 0x17c18f88d10df6 0xebc48d405f8406 0x29618f80a48407) (w 0x283a229c16f1ab1 0xa2290c0b70d1e 0x1c3a014c05f0aea 0x63449e405f81e2)) (q (w 0xdd40a7836e8c5b 0xddc1958df08c6f 0xdd40a5836e8c73 0x1c1e08887168c77) (w 0x1d2627587670b8d 0x1d9e1da8be109d5 0x18d411182bd0d21 0xaf631c83748447))) (q (q (w 0x388231cc6330445 0x71c5bc8ce90c62 0x80412f81d28f4b 0x14c0fe47e183fa) (w 0xce437e8b729003 0x1b8436186e8903b 0x7fc10f81d2906f 0x6963f08cf5034a)) (q (w 0x692427c34f0dd5 0x1c3438a872b0e4a 0x39dc67a81fc90df 0x33d40ff4889838e) (w 0x103458a489983fa 0x301c15e48a78056 0x1bba459cbdf057b 0xf944aa48bd8bd2))))) (q (q (q (q (w 0x1bbc2938e58918b 0x234638a8df10dda 0x1e41b78ad91be1 0x301c4598169029e) (w 0x7e422087450e3a 0xd1470c407997be 0x120c41186b1060a 0x134428483e51096)) (q (w 0x64460981fa8e3b 0x1b1c176835b0e72 0x1c743748e190d0a 0x1c5438b84410906) (w 0x14408181f9020e 0x1c761db84d10a12 0x386248dc6f91285 0x1e603c848306aa))) (q (q (w 0x1424028845f0e3a 0xebc1db88db09a2 0x1c7403c88088e3b 0x144276845f0a8a) (w 0xebc1db88db0a12 0x10a203cc4d109de 0x1e0a38ec611098a 0x4cc07989738106)) (q (w 0x20745948c8b025e 0x1bec5b9481d82ea 0x40c40e88b70672 0x246a40ec5c311b6) (w 0x288c4dfc8211306 0xda42e1881d102a 0x13bc276853f00f2 0x1e943ab407989a2)))) (q (q (q (w 0x1a44066800f0446 0x18d421e843f0c66 0x7e41db83af00f2 0x14427684ef08be) (w 0x1e646d84d10a12 0x317c1f585e50d21 0x692111c43b0a4e 0x1cd43ae87210e5a)) (q (w 0x191430d8682887b 0x1c5c08481a4887f 0x1d5e22087270e62 0x22623d2c1071629) (w 0x1d5a40ec69105d6 0xf6c20683df0a8a 0x1036028845f0f4a 0x5fc39087310349))) (q (q (w 0x7e420641818302 0x1036268850911b6 0xd1435888bd1095 0x6fc15f82fd0606) (w 0x182c4d585888eaf 0x208c17681c71096 0x202442488410eae 0x134428483d90206)) (q (w 0x88c46247a5837e 0x1cac39b873303a6 0x332437741d3844a 0x1d540e9834f0a0e) (w 0x1e945ef8287180e 0xc410081fd04be 0x103400183b10056 0x1424028845f03f2))))))) (q (q (q (q (q (q (w 0x10f20e9c8db09a2 0x3340c086910a4e 0x149c40e418190de 0x5f20bfc17f0e4a) (w 0x149c1f586910eaa 0x279458a417d8876 0x88e45383df038e 0x10361d883db1c41)) (q (w 0x134427681d309dd 0x179c44c41d380f2 0x149c3a786910e4e 0x2c544f483bb019a) (w 0x20ea21dc05108be 0xe5419c8a93161a 0x253a21ec1750e0a 0x22b445b83390df6))) (q (q (w 0x26fc407443d887a 0x804140843d102a 0x40c21d843d8062 0xf7c1b488db0a7e) (w 0x10ee268850907ca 0x149c34885e518bd 0xac45389e9019a 0x117c1ef83e50876)) (q (w 0x236c268850900a2 0x1ca439381a48877 0x10f41dd874b0e9e 0xf6c0c041a586d2) (w 0x40c26881a50762 0x606028845f0a7e 0x10ec0c08107114d 0x1344284805108be)))) (q (q (q (w 0x120c70c418191b6 0xbb4175817d1cc6 0x229c58a803103fa 0x117c02881090446) (w 0x1c5c38a817e82fb 0x229c26883b1081a 0x117c02881090446 0x1344284818102fa)) (q (w 0x1bf41ca417d91b6 0x7e40be417f8672 0x134427684ef03a6 0x234203ccbdb00f2) (w 0x70c4aa417d8e2e 0x98c39b418187ca 0x13b42a48078834b 0xa457e407989a2))) (q (q (w 0x88e0f3860083a7 0x1a4c3618bf50601 0xd8c0c3823884c7 0xa4180830306c2) (w 0x2f5c31f8bf685d7 0x3b474743bb8dc6 0x9c01682008877 0x1ac41f2884a887b)) (q (w 0x7e44118b110876 0x40c65d884d01c6 0x142402880790196 0x22f2293c8db09a2) (w 0x1cdc39687e106aa 0x10f40fe8283050e 0x17960288027005a 0x149c0a681511669))))) (q (q (q (q (w 0x18cc348452780f2 0x1bec56645e78c6a 0x13a626884e90672 0x13a4348cd43116d) (w 0x38c46d85270206 0x3792274c2c900f2 0xb8c0c681310eae 0x22ca293c823057e)) (q (w 0x18e4293872582be 0x3c38a81030592 0x3e0fc850900a2 0x3a293c3ab0881) (w 0xbc06580e31976 0x236c26884e909d6 0x2b72007c2c900f2 0x20bc0ba86fd187e))) (q (q (w 0x5fa274cbc70672 0x32ec274417f82ea 0x3c164807901c6 0x236c0818d428c73) (w 0x38c0078639116e 0xb5a007c2c900f2 0x266231cc18f064e 0xb4c16b820106d6)) (q (w 0x1cda1b5c02b0062 0xb3419381fb04d2 0x301c1aa836f0dde 0x3c4074870f0e2a) (w 0xdac0be472983f2 0x5f6277863908be 0x7e42f287150e49 0x32ec5ef80cb00a2)))) (q (q (q (w 0x3c03c881b1012 0xdae46d84d10a12 0x17960c7823d05ad 0x1cda1acc6c706b1) (w 0x110231cc5e51752 0x1bbc37684830d8a 0x1a3412088a68e4b 0x63c16982d70402)) (q (w 0x18e4392835f0e6e 0x13b4277845f06b2 0x142402887170e1e 0x18e60fc88db09a2) (w 0x1cce46d810717b6 0x239420683571325 0x24f40ca818f162a 0x142402882b30212))) (q (q (w 0x13b4277845f11b6 0xc7c694474f89a2 0x5f416b88471092 0x1ccc0018193076e) (w 0x7e427684ef0a7e 0x236c268850900a2 0xe1b580ef17b6 0x236c0718103025d)) (q (w 0x5f603c83691306 0x1cce262861b0851 0x5f6007817d0005 0x20fc16b82450c85) (w 0x64c3a74757832a 0x2b3a3d2c93d0e9f 0x207601488310faa 0x21be349869f05d5)))))) (q (q (q (q (q (w 0x1bf40ba8d291039 0xb440ca881d863e 0x14fc31c82b705a6 0x22665ed84d109da) (w 0x64c1db881d05ad 0x13b429f84ef1132 0x179c3a7481d89a2 0x134440e82b3127a)) (q (w 0x1f5464b45e783f2 0x12a3a7c0291062 0xd5c5ee404b875e 0xacc0c788e4903b) (w 0xc07785e69133 0xadc31c400382fa 0x13bc0ca83b705a6 0x41c31c45e789a2))) (q (q (w 0x22ce45888db0326 0x229c0fe8b071331 0x179c45982d3056e 0x14408181f9105e) (w 0x117c45888db0a12 0x1e9426884ed09de 0x22622f3c8b103f2 0x3bc2f34899832a)) (q (w 0x2962001c17d0006 0x1e440a836b02ea 0x3e46d8103001e 0x60203cc10711b5) (w 0x1cdc39687e10a8a 0x80415a825f0bca 0x64c01582d303fa 0x117c46d850900a2)))) (q (q (q (w 0xae26884ed09de 0x7e401580790c71 0x1ca4429402b919e 0x1a4402888cf06b2) (w 0x1424081802b01c6 0x1e92015c8db09a2 0x3c467802b01de 0xe51881f90006)) (q (w 0x3e363830b0dd9 0xae322861b0bc1 0x1e60aa81530619 0x21220a9c52709d5) (w 0x82459341558e9e 0x34a437c817d863e 0x5f44a741818c8a 0xf84206417d8c8a))) (q (q (w 0x13440042098756 0x13c02481fc8617 0x211a024c30b0a1a 0xa185c6f90df6) (w 0x61c17f40038afa 0xcb416b436b8312 0xadc38b440d831e 0x39a437385f08a1b)) (q (w 0x41c0674527838e 0x1be440a40cf8272 0x179608b87828273 0x20ba2f3c69b0bb1) (w 0x39c21d45f18df2 0x18e630385d88877 0x6da348c10916f9 0x54472547298ca6))))) (q (q (q (q (w 0x18e62df86388e9f 0x1e9640b8819120a 0x209a11cc0290471 0xa44d448018052) (w 0x1e2e014878a904f 0x2b3a453c02912f5 0xa458d48b38052 0x231601489e2917b)) (q (w 0x2daa00bc029002d 0xa456848d18052 0x93e014824e92f7 0x72151c0290545) (w 0xa4010401d8052 0x264e0148c2e8043 0x30d24d4c029186d 0xa461d49bf8052))) (q (q (w 0x272e0148c789393 0x300a4f1c029192d 0xa468449e58052 0x245e014891694b3) (w 0x37da530c02918e5 0xa45154a7d8052 0xa60148a2c9457 0x1f02001c1f10005)) (q (w 0x2edc4174a2d802e 0x2b3e1a58738952b 0x13a645b84e91029 0xce4468cc3f11a1) (w 0x2bf621d84ee95a3 0x2c1e00b80210f0d 0x1e5a58dc0210f05 0x2c9e00b8021003a)))) (q (q (q (w 0x2d3e04a86270b41 0x28b6010801d1459 0x2dae00b80210ed5 0x245a5bcc3391281) (w 0x2df61ca838f06c2 0xccc45e891716b9 0x2f0c5bf4b5d96fa 0x2f5e3068d3096ff)) (q (w 0x2c6e00b801d1635 0xb3c70b823b06dd 0xc84193873897bb 0x2fde04a8b3e97c3) (w 0x300e0c4818505c5 0x33ca609c08f0269 0x6bc5eb4c2f8c4e 0x4ba5ebc3a91426))) (q (q (w 0x2d12618cc8b16aa 0x25c261ac3d917e2 0xa8411c4971822e 0x24cc4204c37852e) (w 0x317e0d78a289877 0x1a425882790161 0x296c2cb4c738856 0x10ba52dc8fb01c6)) (q (w 0x40c52d4c798c4e 0x9443714a5b91b6 0xc6c69f8a5e992f 0x297e26888fb01c6) (w 0x2c22664c10311b5 0x17fc0114b0997ae 0x20404780890f42 0x1314313868097af)))))))) (q (q (q (q (q (q (q (w 0x17962f2883a99eb 0x13441ed820915f9 0x2fc44564afd8a8a 0xc9c71c4d09915e) (w 0x353e1638d489a63 0x22325b5c01d16d5 0x745834dad9266 0x37961b08238960f)) (q (w 0x2c365be8b0d1179 0x2df63108cc1199d 0x33066a486a31561 0x2f1c4024df78c2e) (w 0x385e00187e90fd6 0x38c70b856d1975 0x4bc0818ae09c2f 0x38c70b87f902ea))) (q (q (w 0x36844024e178006 0xc26884ed0a7e 0x236c0818c869c33 0x5d46458e190ac6) (w 0x1fa470b870b0ff2 0x2094097470b8006 0x20962b688db0206 0x2012133c26703a1)) (q (w 0x20943fc8175191a 0x209600187ad01c6 0xd144cc80cf15f9 0x134427687ef1602) (w 0x2bf2643c3df0ffa 0x14464387eb0212 0x15f446d85090206 0x1c2c3f9882509da)))) (q (q (q (w 0x13443f787ed0fd2 0x63423a470b8006 0x209637e8b7888eb 0x2de64178bc7116d) (w 0x2b2e19c8acb12c9 0x54e21d871702a5 0x362431089170439 0x39c0a9443b835e)) (q (w 0x18fc2e6415381da 0xec407684ee990f 0x296e2a48a5a9b13 0x5d452d88ff16f1) (w 0x2de61b18de491ff 0x20ba6f2c95912e2 0x1ef445b8de51976 0x3cc07c8a5b0fa2))) (q (q (w 0x15f4385817511fe 0x23fc664812e91ff 0x393c46d4cbb8afa 0x332652d87bd0102) (w 0x236c0818e1d0f05 0x84a664ccc9104a 0x33226f2c1d70102 0x23fc65d80f301f2)) (q (w 0x297a47fc57d0e16 0x208c284884115fa 0x43c083810d1a7e 0x7e426888db0206) (w 0xf646398a1294bf 0x317c4b881db0752 0x43c41184ef0a12 0x208a639c4d111b6))))) (q (q (q (q (w 0x9bc4c08ae1021e 0xb7446281d70426 0x296c423817318e6 0x3e409481230efa) (w 0x214c52f80e301e6 0x23fc3dc857d0e16 0x15f447f8a5e85bb 0x10245844a5f8e16)) (q (w 0x40c61d84ef0a12 0x297c07184d111b6 0x15f438588ff05ba 0x23fe52d898285bb) (w 0x297e586810f100d 0x84c10d861d0379 0x241430e867a9613 0x296c40a4c73902e))) (q (q (w 0x297a52dc2dd0afa 0x1bf457087b10206 0x202447f882114b6 0xb76385857d05ba) (w 0x38fa385c6b115f5 0x56c59a48ff8762 0xf7c3f98c3114b7 0x2c4418f86b10ffa)) (q (w 0xda43f582bf05c2 0x744398878094bf 0x3a5424185e904d2 0x144001834f0dde) (w 0x2b8646d84d10a12 0x120c731832b1539 0x57c377820906e2 0x151422f8355020e)))) (q (q (q (w 0x297c07188fb09de 0x1424081805115c2 0x1fbc2be8bdf11b6 0x82616e800309a2) (w 0x54a52fcd3f1105 0x1441cd8a750d8a 0x134471a88db0a12 0x2bf20a9c2dd0afa)) (q (w 0x1441cd8c31820e 0x1344284815311f6 0x20a20a9c57d11b6 0x297e52f831b1a7e) (w 0x110438b802f1741 0x1bbc2418a5f0ece 0x29d41aa86850d8a 0x1441cd81030412))) (q (q (w 0x32c0a984d10a12 0x2e8616e857d11b6 0xd5408387170e49 0xe6c0818a5f076e) (w 0x117c268850900a2 0x13445d088fb09de 0x82416e857d11b6 0x18846fe4a5f82a6)) (q (w 0x2e8644088ad0f7a 0x4cc0b98bf70f31 0x20ba3cccbd707b2 0xa0414587991742) (w 0xedc54e832b06e6 0x120c0af87171cc6 0x41c36286ef0e4a 0x40c5ef8a7506aa)))))) (q (q (q (q (q (w 0x134428480510736 0x13bc52b845f11b6 0x38c07980f911f6 0x15f4104815314be) (w 0x1d9a0a9c2dd09a2 0x2b840a942098b76 0x2bf20a9c2dd0afa 0x142402881531016)) (q (w 0x134427780cb09d6 0x203a392c57d11b6 0xc3f487251a7e 0x236c27780e30206) (w 0x1c960a9857d09a2 0x34fa3cccc351445 0x40c00187e901c6 0x41c38b4a5791b6))) (q (q (w 0x20544f98051076e 0x37dc40c83e517ee 0x202c46d810307b2 0x14243cc8a5711f6) (w 0xc3f4880709a2 0x23ee0a9857d0e4a 0x205447d8b7d102d 0xea41ec809517ee)) (q (w 0xb7426885090f32 0x54c00187e9100e 0x54e695857d0e4a 0x12d42d942dd9a36) (w 0x1be442947258df2 0x184c66047998e0a 0x30ec3e28b0c91f7 0x20ba52bc9331b5a)))) (q (q (q (w 0xe646184a5f8a92 0x1bf461d4ae180a2 0x210252bcdad14ae 0x2b8452b817517ee) (w 0x40c28483d91b8e 0x15f40a984d111b6 0x19142f34a5785ba 0x54a2f3cc930c3a)) (q (w 0x6f410a4ae19b8e 0x25fc6fb4b0d9c56 0xf7c2a48d0892ff 0xf6452b82dd075e) (w 0x2df62be84d10a12 0x6f25d0ca9d0ddd 0x1c5c4da894f004a 0x7542208669117a))) (q (q (w 0x10b410d83e50966 0x189c04a821d115e 0x220408382a911f6 0x1f4445b88470616) (w 0xb242688a0f0a8a 0x117c1cc83a90a7e 0x371c02883d90206 0x134446d850916fa)) (q (w 0x295c16e857d02a6 0x41c0868afc87cb 0x15f426888db0a12 0x2d3a083c2dd0732) (w 0x41c41482dd0752 0x28341f28a5f07ca 0x12cc334410782a6 0x5d44f1880485bb))))) (q (q (q (q (w 0x1fac3d68ae10fda 0x1fe21f2c003020e 0x54c26883e5141e 0x54a001c003020e) (w 0xe42001c00311f2 0x15f437441079392 0xc0a9c6310c6a 0xf966e586008007)) (q (w 0x134625d83c10855 0xafc51982eb1621 0x28361b2836a936b 0x28da52bce550435) (w 0x198c2fe4a5f8356 0xa5c0eb821a95c3 0x2df626585b695fb 0x20925ebc6650cfd))) (q (q (w 0x1be46494c3182ea 0x191430e85da986b 0x32ee51b82389877 0x2545fb862712d9) (w 0x14461ec851092db 0x23144348ae31975 0x21a610c821d04da 0x1b0265dcd830269)) (q (w 0x33263128cc18dfe 0x342604480810f05 0x346e2ee8b130bb5 0x1e7a060c6250181) (w 0x195c2fe4d8382d2 0x263c4344dad8dd6 0x18945424869835e 0x18563548614950b)))) (q (q (q (w 0x6bc17186991509 0x176c0218b12950b 0x69c11c4b138bba 0x372e17082e70582) (w 0x209a6fbc2690cbd 0x2d3c5fb8175098a 0x22404083a69c2f 0x17fc30e88691876)) (q (w 0xefc2f04e19835e 0x14ac2ae4e1d8c8e 0x15442ac8a2c9c43 0x124c61b8a569c73) (w 0x352447d82c511ce 0x122420348fb83ba 0x162252bc42f0866 0xf1c2f04e3f8cae))) (q (q (w 0x1772725c6210362 0x2a6c1d14e4d8d2a 0x394613681ee9c9f 0x2d3a72ac21d0432) (w 0x2d3e2628bf7104e 0x1a0a72cc4bf0b6d 0x45c3b74e63897a 0x66c4aa4e6b8226)) (q (w 0x6140c382149ce3 0x38fe1ec8e3e9ce7 0x21ca73ecd011071 0x21ca73fc5510ab2) (w 0x351c41c4e87891a 0x2b3e1a38ace9d13 0xaa43268b790719 0x1de03b84189d1f))))))) (q (q (q (q (q (q (w 0x226261dc1851875 0x149c28448998326 0x1b8c31f8a108a4f 0x3a662558af09d27) (w 0x1722750c6191061 0x3aae2dd8ea9832a 0xce465685d318c5 0x3abe06883029d5b)) (q (w 0x23fa758c55116d5 0x1c4473c48ff8732 0x14ac5164eb385fe 0xb5c6ef883e9d6b) (w 0x30c42e988d09bbf 0x174e19c86f702ea 0x2022468c6c90dbd 0x1984340486b90d6))) (q (q (w 0x176439485dc9863 0xf1c0da85dc8e53 0x18e03186009d6f 0xefc51584b30d05) (w 0x176c2ec86c91392 0x25409388fa9457 0x3ae673981dd0436 0x86a75dc2c51275)) (q (w 0x28aa75ec98f122e 0x191456b88fd0d36 0x2de4089878a9457 0x28ae30d8a2a9d7f) (w 0x10fa4acc95916f1 0x28ac456443f898a 0x743b74ec19102 0x2c32761c021002e)))) (q (q (q (w 0x5f2586c83103aa 0x198c45e4ec58a7e 0x23f44e44ec78cf6 0x15442ac8b9a9d93) (w 0xc44187893a9d97 0xefc4f74ecd986e 0x30c62598c3093df 0x1df2767c64b0d05)) (q (w 0xb8418180f303ce 0x215e35882bf10ae 0x1b8c768c64d0471 0x1b7c34d86cb1812) (w 0x183c308888a9da7 0x14ee330853a9dab 0x19e276bc26d0cf5 0x9dc76b4ed98cca))) (q (q (w 0x2bd412885da9daf 0x1914349869515ae 0x176a76dc6190de6 0x38fa76ecaf50492) (w 0x2ad47584e3f837e 0x3b7e60482389d63 0x2aba770c69b0d96 0x181c6684ee3838e)) (q (w 0x11e412e895499a3 0x1b6c34d8af49dcb 0x3ba644c82ce9dcf 0x259a19fc30f067d) (w 0x325c51b4eeb8d86 0x1bc0ff4a378ca6 0xfe01f8470992f 0x3732238c6af1541))))) (q (q (q (q (w 0x186c70e4aa1857e 0x37ce37c8df29b9b 0x10fa61dc18b1875 0x1ac4604443f8df2) (w 0x14ee308853a9813 0x2eca4efc39d13bd 0xe6458a4bb3847e 0x33e26c80ce962b)) (q (w 0x372a70ec01f1d7d 0xe644f44dcb987e 0x27a637d8e8e8733 0x98a5e0c6191781) (w 0x184c47d42638d3e 0x2c361138b0c91f7 0x1744681893707a5 0x1a5c27d846f0d82))) (q (q (w 0x1af434985570db6 0xa4c5864e8f8dea 0x31c63548c70961b 0x2f0235dc6230d75) (w 0x22b25e0ccd30d2a 0x95436e4ebf9b0e 0x1b8c3658ed09ddb 0x19943404ed18dbe)) (q (w 0x276433c4eef8966 0x3bce23686da9de3 0x2fc447d84931955 0x186c48e4cab9c16) (w 0x3bd60418430923b 0x38423bdc77b0cbd 0xcd454c4ef78502 0x3bee0ba8ad09df3)))) (q (q (q (w 0x231461b81d50435 0x372a77ecbb7066a 0x38fc3774dcb918a 0x38fe2b689cf1d2a) (w 0x106e20d846507a1 0x3bfe34a86a30601 0x16fc668825115e9 0xc1c1a286ee9e03)) (q (w 0x18042c486a30cae 0x273c28583d90206 0x8e2781c56d0d62 0x1b7a5c3c8c5170e) (w 0x2041d04f058d36 0x377e0ca8dde9e0f 0x1b6a784c6f50d71 0x3c046944f0b8d92))) (q (q (w 0x2daa786c6070c8a 0x1a02787c5530ab6 0x1042814f118cc6 0x14ec32584549e27) (w 0x3c1435886111da6 0x3c5636f86c90dc6 0x3c5e0c481870605 0x31278ccbe70b35)) (q (w 0x64c3f042a38546 0x15442ac85ae9e37 0x1a341dc85ca9e3b 0x38ac12a81bc9e3f) (w 0xca41b84e2b842a 0x154c2ad88729e43 0x1b245cb88729e47 0x6c45234f258d3a)))))) (q (q (q (q (q (w 0x239c51f4f278b7e 0x1ba41a286570b12 0x15b4781868711ba 0xe8c55848e78d62) (w 0xcac39c4a3f874e 0x1b142944ab18646 0x1ce2294c57709ae 0x25d2781c325065a)) (q (w 0x25d60cf89290766 0x2632794c46507a5 0x3cae3258b970d3a 0xd1430286a31275) (w 0x5ec46e83d90cae 0x3cb6358850b0a1e 0x237432b8abd0a11 0x8ec1bb4abd8dde))) (q (q (w 0x2552797c32705ae 0xca44de4f3188ae 0x15b446e8e3e9e67 0xbcc029850e9c7f) (w 0x1b0c6d640538222 0x39d26d6c6930d36 0x1a6c34f86c3182e 0x24aa5fac6c317ea)) (q (w 0x2fc470583d90cae 0x28260ca8a089257 0x3cb25f8c28d0401 0xe8260bc1e30206) (w 0xf2422a801d0042 0xe942804e0b879e 0x7400b89bf0042 0x77447349bf88aa)))) (q (q (q (w 0x142279ac6131ceb 0x2fea1cdc39b073a 0x143c0bd8b470906 0x142c13588dc97f7) (w 0x285a5fdcbfb02f6 0x156c5164a17863e 0x7cc0e84f378aa6 0xca431d82cf173a)) (q (w 0xacc0fc870d0e56 0x2d1a31dc9c7069e 0xb3a086c70f021a 0x185c73a4f39805a) (w 0x39be26c8e6e9ceb 0x116c2cd8569179d 0xd6c0e089f6979f 0x3cf62a589549e77))) (q (q (w 0x36726a7c1131a9d 0x126c0344f3f8206 0x1ef27a0c3ff0c0a 0x1e1a7a1c0f501f6) (w 0x34ac4114f339e66 0x2e7a7a3c1751e8b 0x23e44174b9f8222 0x7400b8a3e9e93)) (q (w 0x28743ca84bf08aa 0x1be42ab8b4f0b6e 0x3ae251fcd4f0c26 0x77451f8ed31d9a) (w 0x1ac437c85570c26 0x3b3618f885a947f 0x38c6488da30752 0x1fb44248f4b9bbe))))) (q (q (q (q (w 0x155c3dc8a3f1e1a 0x12fc22a4f4d8df2 0x250c2db8a1d0f2a 0x371c7a6817513c6) (w 0x3d3637c85570a0a 0x1e547a7c4bf160d 0x155c4a185b7143a 0x371c7a34f518df2)) (q (w 0xe846994f519ea2 0x5c0108455074a 0x28743ca84bf003a 0x1be42ab89430b6e) (w 0x3d5619488d49ea7 0x56c7a68f511e8e 0x22c0994f4d9ea6 0x282247dc8fb12fe))) (q (q (w 0x324c36d88ad0c7e 0x216c0718b6092ff 0x3aa44564a099bbe 0x1e027abc63f0c8a) (w 0x56c5a047818e76 0x19cc17d838c9eb3 0x1b8c5fa82630c26 0xbee35886df1da6)) (q (w 0x2fd630982a91d71 0x193475ccb790f15 0x1e02769c2630dba 0x40c4d7817b06be) (w 0x156c70f84791da6 0xc7c19682fb0aa6 0xd643e888b10bc6 0x305c3c54f5b8afa)))) (q (q (q (w 0x305e1bd833b117a 0x82c0128bfb1d81 0x45c08988f30f7a 0x3d6c60b8ed30206) (w 0x278c2be8bf50ff2 0x14146e3830b108e 0x3b4e3e881f90bc6 0x26f4167802d0c75)) (q (w 0x1a4408883290566 0x1c5231dc34f1a02 0x3d227adc0e501d6 0x3d367a68ed39da6) (w 0x201c1468a3f0fd1 0x1ec42828e851912 0x260c7a981730f1e 0x3d367a688151ea6))) (q (q (w 0x29d2699c3d31a65 0xf427aec20b0d12 0x3b742ac8045087e 0x181c7868cd10bb2) (w 0x3d7448388930b7e 0x3cfc47d87f50652 0x204444887c90a0a 0x20aa1e8c0031e9a)) (q (w 0x20442f183d10c76 0x3c0a1e8c0031e9a 0x23ee5cf863b9eb6 0x1f245ae88f91055) (w 0x18ea7adc6fd0006 0x33444494f5d912e 0x24bc7afc18d120e 0x3d7c1674f61927a))))))))) (q (q (q (q (q (q (q (q (w 0x2e7c7b08f5d0416 0x278c41582b31e76 0xf444218f5b0fea 0x204444887c903f2) (w 0x26121e8c0031e9a 0x3d3440883d11b8e 0xacc10543d18006 0xe5413988bc9e9b)) (q (w 0x3bbc7914f5b8726 0x28ac19d8ee69ebb 0x272445e8f5d0c8a 0x186c3f18a2b0666) (w 0x3d7e07a84fc9ebb 0x23ac3f18877154e 0x22f41bd8ca89ec3 0x1b7c326886e9953))) (q (q (w 0x23ac7b08ca90dc6 0x21be3f189e31c86 0x22f436c838317ad 0x1a0c3268b789ec3) (w 0x7b417e4f63871a 0xc7409f80190226 0x27241be86cb058a 0x91a7b2c9e30536)) (q (w 0x89c0dc4f678132 0x1a7c35289931206 0x28ac17382e11df2 0x3a027b4c2110672) (w 0x50a740c6970d32 0x19141e1861b1a1e 0x27864f086c09a1f 0x2ed27b5c0eb1251)))) (q (q (q (w 0x13ea7b6c2d7056e 0xd427b7c55309ba 0x38c4de4351838e 0x16527b9c31f1ee3) (w 0x14fc36c8cd999b2 0x3c8c7bbc6651eeb 0x26e27bdc56d1ef3 0x23b427e4f7d812a)) (q (w 0x3dfe36484dd0a7a 0x13f458480f51e0d 0x140a783c4fb1a06 0x23ac7bd8213008a) (w 0x7544c081270246 0xcec5bc88bd16ba 0x5843f183331392 0x27247bc88bc9303))) (q (q (w 0x105a7bcc7e30666 0x222c1ef80750956 0x5c43d38f7910de 0x5844c0880313c6) (w 0x21be463856d0fc6 0x16524c0cc210cfd 0x1b0c1a28981093e 0x1b740ad838d0a7e)) (q (w 0xaa44f48b5d0dc6 0x93a7bcc56d0fc6 0x3d9614d8f650aa6 0x222a4c0cc231301) (w 0x26062b6898111c6 0x6ec7ae8ccb1115 0x7b400880a104b6 0x26040818303037e))))) (q (q (q (q (w 0x156c349869f0d86 0x193437186dd0aa6 0xe341a2836316f2 0x3de44f181711eca) (w 0x15b43f182c910de 0x1254302486f918e 0x9fc0b886a3015e 0x2de40f189e31276)) (q (w 0xcec47c88390d62 0x22f433183331392 0x181c78040af8fc6 0x14fc2ca44958c8a) (w 0x3c8c3308cd89277 0x2de432686e30a7e 0x23e441c87e3071a 0xc724c0c56d02c2))) (q (q (w 0x1b2c1628553027e 0x27241be8e1d049e 0x278c4c082a50536 0x2bc3f188f91072) (w 0x1a5c35282fe815f 0xd460878350849f 0xa433d86451c55 0x1a2c28440298c26)) (q (w 0x308e087850e9303 0x143c1a883df0fe5 0x1a2c3e94351821e 0x12ac2ca47d3899e) (w 0x5c429f888b0f4e 0x3f456e8acb1ed2 0x5842b787e30b1a 0x89c115836695bb)))) (q (q (q (w 0x1934125867e99b3 0x38ae19488228497 0x1b6c6818c6709f5 0x337666e86dc9e03) (w 0x272445e81611eed 0xccc47c8b070f6a 0x33762ba869319ba 0xde445e827b1ee9)) (q (w 0x24dc3498f010f6a 0x32b434b895b02c2 0x1b7431f8bc49ebb 0x20cc3f581951eba) (w 0x15d466e88f91062 0x1e54360895b18e2 0x1a4c34b8f010ab6 0x32b476d8937195a))) (q (q (w 0xbfc0df8aae99bb 0x3d7634d8ad685ff 0x1cdc14880710e1d 0x2e7c79d823f06ae) (w 0x3aac4fb81fd19d2 0x1c15981c71ca6 0x1b7211fc19505d2 0x2ae41054f65863e)) (q (w 0x3c0255cc2b31d56 0x382a780c6930d2e 0x179e64985e70d92 0x1fe44568eab115d) (w 0x5d47a94f69902a 0x282434e897e9eeb 0x14041d48a1092ff 0x1b7c371869d0c7e)))))) (q (q (q (q (q (w 0x377c071897f063e 0x3cec47d893c92ff 0x155c7a548fb8566 0x284634e84fa9413) (w 0x3d2e3e889e31e91 0x55c16781471c51 0x1a7c181810311e6 0x2de432686dd0d26)) (q (w 0x6fc140838d068a 0x65403a8a4d0402 0x16e4358853a828f 0x1fe431f8f571ed2) (w 0xd146104157902a 0x14ec4e48eb30cfe 0x1a6c34f86c30d96 0x12cc0ab86dd0d26))) (q (q (w 0x15f43e881471102 0x56c7a481710f3e 0x20543fc88ad1e96 0xf7c03a8416828f) (w 0x12cc25c88810f3e 0x387c332867f093e 0xbaa0abc5530ab6 0xd44287882f0206)) (q (w 0x186c44083df0afa 0x324c7168ee70d26 0x1254457833b0c8a 0x22f44e488af02ae) (w 0x1fe43e88333092a 0x339445741578c8a 0x1e7c24f860700ea 0x195c0b8867f0cf6)))) (q (q (q (w 0xe541a2857d0de2 0x2b5c76486c3071a 0x1f443fc81571d82 0x5f20abc6450b86) (w 0x19fa0bec50101c6 0x12d43928351892e 0x177c46685008e4b 0x22f44e48bd6919b)) (q (w 0xa247b343338666 0x1e9c1aa841e949b 0x107e7a9817302b6 0x13a2610c1731ea5) (w 0x13a616480fd1a56 0xafc5e88b690371 0x1a7c03f4ce58672 0xeea760c33915ae))) (q (q (w 0x259434e833916c2 0x32440228d568777 0x2d8607e82bf1d1a 0x3f46d1831f083d) (w 0x2e24171441f9006 0x3244352864b0f8e 0x1f1e2ab8b1911ea 0x19940148bcd115d)) (q (w 0x18fc32583a91c3e 0x22b447a85031efe 0x161411882270552 0x22f47684b898a0a) (w 0x3ec0de8de49da3 0x89c1548b891e86 0x20ba5c4c7d11da2 0x8445c44f499a56))))) (q (q (q (q (w 0x9fc2478f609713 0x2d740ea8b7912be 0x3d2433282270552 0x1f442ad85531c3e) (w 0x143c5608aae891f 0x2d762be8ac187be 0xaa431384b31ec5 0x3d2c5ae88809e97)) (q (w 0x1b7445786930d3e 0x34ac41789e917ea 0xaa41ca87d10a0a 0x22b43e8848f117a) (w 0x123e2ad85531c3e 0x387a4f4c4b30861 0x8e25aec5530ab6 0x1b2c52f8c371b76))) (q (q (w 0x297e30e86450d36 0x6140c4833905bd 0x23d432589be97eb 0x12fc2d649bf8f2a) (w 0x3f44df4dbb8b16 0x36ec5cd49bf8aae 0x36ee28285570f2a 0x13f407a896d0745)) (q (w 0x390c2c581bd09ba 0x34744d6896d97ee 0x14146dd84c50c4e 0xf4a6ddc7b90aae) (w 0x3f464886a51bb6 0x3c1a7a5c5571222 0x38dc0ea86df0d3a 0x34ca783c227052e)))) (q (q (q (w 0xbfa699c5571a06 0x1a5c34e86a514b2 0x28fc4258f071a66 0x155c2828d2b1046) (w 0x110c42488410f72 0x28fe52f85e685ff 0x199c0f283ff0c09 0xffe25885ac83cb)) (q (w 0x19fa333cf751095 0x1a4c7844a598cd2 0x297e2ab86191926 0x34ce2ab8d7f1631) (w 0x2eaa6bfc4550749 0x82c5e283ad0482 0x3c1e2dd819513f6 0x2e1a784c17513c5))) (q (q (w 0x2a7c2934f57867a 0x22f2293c1c707be 0x11243fe4a9f8536 0x301c02487149ec3) (w 0x1a3c15a82b7005e 0x2ee4105885b05ae 0xbb446e42b7832a 0x294466588e311b2)) (q (w 0x249c3fc85050fe6 0x129c2508440924f 0x5140a685290b26 0xb438b870f179e) (w 0x39bc0fc89bd059e 0x23ea0a2c2b300a6 0x5c44f1452983f2 0x1fb468f878d1ec7))))))) (q (q (q (q (q (q (w 0x15d43f987ad0fd6 0x135c32c8f068f1b 0x3d9e46c8cb10d1e 0x1d2c6ef843d0771) (w 0x121c39a853f17b2 0x3d9c0b085690b2e 0x2ee41cd85bb0006 0x27ec0ca8bc508c2)) (q (w 0x4321dcc5750f1a 0x377c21ec0e501d6 0x5842cb8bcf0a7e 0x2ee42ba839b0e97) (w 0x14fc17d4f77832a 0x278c0ad8c170b2e 0x3ddc44288291082 0x1d2c3e242fb8aea))) (q (q (w 0x1e340ca8bb905f6 0xbee1dc85750736 0x15dc220850d1e0d 0x3d9c23083b30773) (w 0x22bc7b489fb07ce 0x25fc5ae83d108f2 0x218445887f91102 0xbee1648d2b05f6)) (q (w 0x23ec007832d0009 0xacc79d8e6f028a 0x162b688651176 0x238c46c81bf1609) (w 0x14362b681459996 0x20c47b18d1f0f41 0x1fec424856d000a 0xbec45687d51106)))) (q (q (q (w 0x120c1348780800b 0x2f7c46e86ef139e 0x15b45ed834f138e 0xbee15989271a62) (w 0x1fcc46c868714e9 0x1a3c69881ce8aef 0x238c46c865b17ca 0x2f6c3f98aaf1962)) (q (w 0xadc59b41cf97be 0x1e060b6874b8652 0x73e2b68d21039e 0x1de4698865f1289) (w 0x2ea4250874312aa 0x2cdc2cd845b0ad2 0x1fcc5ef8bdb02da 0x301a3c6cd210ada))) (q (q (w 0x1e3247dc4a10e8a 0xbec0e78d210f02 0xadc1b741cf800a 0x3d9c65883290dce) (w 0x1fe444083d1115e 0x1416481cf10c2 0x116c2b488fa839f 0x2f7c0b68b370b36)) (q (w 0x219444187fb0ada 0x140e788ad1176 0xeec6c98ad0800b 0x3d8c3c741cf81fa) (w 0x201c3d888091a3e 0x32c06680ce856f 0x94066c10d168e 0x5847468bcf019f))))) (q (q (q (q (w 0x34842b681cf1046 0x15b46958bdb056e 0x14fc52e410d800a 0x2104672833d056f) (w 0x34ac0868829101e 0x211a086c0050ada 0x434002881509d2 0x23641348c64821b)) (q (w 0x23743778e95179e 0x27541a7816d0222 0xbee28287ff14a2 0x2e1c711825d1561) (w 0x14fc2a18745067a 0x166c2cb845b0942 0x2ac471143bb82da 0x129c2a5859c8dcf))) (q (q (w 0x23ee14183748f1b 0xaf2373c6e70696 0x128415ec5690e8a 0x206c493c59b08b6) (w 0x5b4405856d17be 0x102c5354ad18fd2 0x2ecc11d85cd0b92 0x9744aa8ab106ee)) (q (w 0x14fc3a2833d170e 0x1e342cd85970942 0x29445ef816d0ad2 0x14143f787ad0ffe) (w 0x15b40fc8926867b 0x15b45ed8bdf02da 0x140868ad1067a 0x166c5f382bc867b)))) (q (q (q (w 0x5b4205c45b057b 0x1fcc493c56d17be 0x43419e8855110e 0x8940398ad8867b) (w 0x9a432f87790e1a 0x23743778e951c6a 0x27541a78e6f0222 0x1fa42acbdf1dc6)) (q (w 0x29ae15f8b35063e 0x29aa568c07517e1 0x21544178a6b82be 0x15f43fc88b110c2) (w 0x43419e8881102a 0x3724418410d800a 0x215640b8d2b067b 0x97456ccab106ed))) (q (q (w 0x14fc3a28f57180e 0x166c2cb85690942 0x21240b68bdf08b6 0x1fec40b856d10aa) (w 0x22ec3ea88651106 0x16002810d115a 0x32a45538f5f0ed5 0x390c1c68b55182e)) (q (w 0x3b441b1829b13c6 0x14fc3f687eb0f5a 0x436695856d0b2e 0x1fac086815b13c5) (w 0x4363f687ad1a56 0x165c5da853f1d25 0x3b3242ac00308b6 0x1240658855176a)))))) (q (q (q (q (q (w 0x377c07187d30a16 0xc22d85970a7e 0x14a410547d3832a 0x5843e945298566) (w 0x37a23e9c4090ada 0x21566ef86db01c6 0x255431f81911499 0x129418f86db0ad2)) (q (w 0xd8c3c7838d04c6 0x3b447b1825d0536 0x1ec44038b5706b2 0x116c5ed81cf1c86) (w 0x34842cb853f0b36 0x4343e981610ada 0x390c74641cf9a56 0x2a9e2cb853f149b))) (q (q (w 0x202469588230ada 0x5840e7810d0fa6 0x1904123410d800a 0x63c14480990ee2) (w 0xc7c2b489550e6a 0x1e841c68359094a 0x21943ea88bb1ec6 0xd8c418859b08b6)) (q (w 0x97414d8d2b1062 0x1f542cb853f1da2 0x34ac0aa40998ada 0x21243fd809902b6) (w 0xd7408789ae8133 0x205c19e856d02ab 0x26608688490132 0x12cc31f8333028d)))) (q (q (q (w 0x25fc7698b5d1ed2 0x1fe43e880050592 0x43604c8847115a 0x211c08684e91029) (w 0x1dec1f540998132 0x273c2f482690906 0x2374377899905de 0x15b46b9834f0222)) (q (w 0x2f142438e70821b 0x29543b541478b76 0x390c0f386d30bee 0x3c5447386830d02) (w 0x1ff20e7c6110d62 0xa045d981cf028e 0x15a41b8837706a6 0x2f7c5ed8d210652))) (q (q (w 0x116c204810d0fd6 0x5b42b6859b093e 0x34843c0856d06fe 0x1fa40b68aa6828f) (w 0x102a0e7c56d0fd6 0x15b45ef8bdb1a42 0x10240868147039e 0x51e04c800502da)) (q (w 0x15a41bb828d0959 0x166c22d8be70652 0x1fec43288bb0812 0x20c20e7c56d02da) (w 0x205c204810d149a 0x5b42b68b5f039e 0x51e04c8005028e 0x30c453d86c91c3d))))) (q (q (q (q (w 0xa0430886630dbe 0xdc41ba88af063e 0x20ba0e7c34f0a0e 0x20547ab81cf149a) (w 0x1fe43e8800512fe 0x73e0a38099115a 0x91e15f8f3f0681 0xa04144c6111861)) (q (w 0xd3c2838375115e 0x91e07e8246867b 0x20ba1a0c35311f5 0x1d2c40a833d048e) (w 0x218400281cf16ba 0x51c04c88ad0ff2 0x2ce2002c09902be 0x382c3f9833307be))) (q (q (w 0x23343fe83a90786 0x1b2419d8339092a 0x324c4a7869b0d3a 0x15b415b87ad0c8a) (w 0x3ba204cc0050fda 0xacc5cf8e6f06ae 0xccc1b587b4828f 0x300447141cf94a6)) (q (w 0x208c42588411996 0xf0c7058147039e 0x3484164817d092a 0x1a4c3228e2d17b6) (w 0x253c18f86c90d3a 0x324c36186ed068a 0x2d1459c41478ada 0x186c1d4867f101e)))) (q (q (q (w 0x1ec477388cd1392 0x191419c833b092a 0x1b2c34e869b129e 0x12e470541cf9926) (w 0x3f414e85010cfe 0x1e4a0b5c16b0f26 0x19e414e861b1776 0x5ac2cd849f0cfe)) (q (w 0x73c3dc88091eae 0x1b243748657028e 0x1914649869d0d86 0x2642b682b70ada) (w 0x378c33f4099800a 0x5b41bb8281028f 0x1b0c32286e90cae 0x15b44a7831f1926))) (q (q (w 0x26600280991a8a 0x2640028ec102ad 0x5ae14e823882af 0x373a0e7c6c314e9) (w 0x55c423829d82be 0x73c56b42b78132 0x2640ab8847056e 0x3f42814005800a)) (q (w 0x55e048842a8133 0x1b7a0e7c68711b1 0x30fc3d842b79422 0xd5e07e8a94867b) (w 0x141b5c6fb0fd9 0x29dc69843eb8b1a 0x9845d98df10336 0x102e1948b3706e2)))))))) (q (q (q (q (q (q (w 0xbee3f782fb0219 0xafc243cdcf05c1 0x102c3f587e9128e 0x166c5f3874505f6) (w 0x15b42b48bdf08b6 0x1fec3ff87ef0006 0x1d5a17dc3eb02da 0x1d143ba875d087a)) (q (w 0x15b422d859b17ce 0x33c746440b8ad2 0x102c40481551046 0x166c5f3875d05f6) (w 0x15a42b6845b17aa 0x1437d884d1092 0x3ac5e440cf8b1a 0x262a205c75710b6))) (q (q (w 0x273c38b8d6d032e 0xea426780471cde 0x26448887b31046 0x390c2058809149a) (w 0x1ee400180cf1082 0x11042cb853f05f6 0x1d4c3a687450eea 0x15a42cd8be70eba)) (q (w 0x15b422d8bd5109a 0x163400286fb1092 0x2f143428bae8133 0x87c0c882450482) (w 0x3c0a88757065e 0x1d1c3ba877f0132 0x165c2cd8be70e8a 0x21345ea856908b6)))) (q (q (q (w 0x1bec42482fb0ada 0x3e0b0858d000a 0x2660a7814d05ad 0x6541058f6d10b5) (w 0x87e03d812a819f 0x9161cd8e6f0e0d 0x1c5c12288f300a5 0xaf2029ce6f0736)) (q (w 0x116c5ed824597be 0xbec2b6839b02da 0x15b4122400f801e 0xa1c1bb424582da) (w 0x3ce461942bd8656 0x1a3c26c8f030e1e 0x236447181c3009e 0x195c33e42fb9996))) (q (q (w 0x16fc24a8edd106e 0x13ea197c6450c0e 0xf0c30d8e43086e 0xcbc42582fb1082) (w 0x21345ea800f1012 0x1634002856d0df6 0x143c6408bd285f7 0xf7c0df81c711ba)) (q (w 0xcbe2b68ccb11b2 0x197c0fe82ed02f5 0x38fc029835b00e6 0x302446240538ada) (w 0x6d40298bd310ae 0x181c2df8cd1031a 0x36ac420832f1096 0x11043a2877905f6))))) (q (q (q (q (w 0xfac2b487430eba 0x1ee45ea800f0c8a 0x14fc78c86fb109a 0x15b42cd849f0b2e) (w 0x197a029c58d000a 0x2374135c6e904d6 0x15b422d42fb8d0e 0xcbc17d405380a6)) (q (w 0x12205c7450efe 0x12b62c6843d8df6 0xf6c3a2877f05f5 0x202407e832f1986) (w 0x53c0a6854b05a2 0x21340fc85930a7e 0x102a0a7c4d70d1e 0x135c0a784a70942))) (q (q (w 0x4aa0a7c84d03f2 0x264035880901fa 0xbee0ad85930832 0x239c41182ed1c7d) (w 0xbec20781fd037e 0x33442ec818d0752 0x212c08186070b7e 0x53c28488d90a16)) (q (w 0x3c2c680050c8a 0x15b425683eb00a6 0x202404c8a5c829f 0xac687818d01fa) (w 0x15b437d88410786 0x14c007858d000a 0x1a842ef4053829e 0x322471e86ee8133)))) (q (q (q (w 0x1dfc122857706aa 0x150c2508bdb0e8a 0x7e42b78a03199e 0x2dfc287414f8f1a) (w 0x23641ef868b05f7 0x53e0a78052865f 0xf6e2b285430b2d 0x15b4443845b0489)) (q (w 0x14c0fc814f0fe6 0x36ac30d8436829f 0x165c29f8e4319da 0xa0c43142458786) (w 0xfae1948b371e5e 0x3c0a7856d0489 0x1f12007c05302da 0x25d2029c1871efa))) (q (q (w 0x3cd445c414f81d6 0x53c06642459062 0x2f3c396832f048a 0x53e5ed81f903e2) (w 0xb5c16780eb1e3d 0x189c58640eb8336 0x3c0c07542459106 0x1d743a289550e9a)) (q (w 0x7547be40eb8ad2 0xd6407582448817 0x53c0298ed104ba 0x3c642cb845b0a7e) (w 0x2f6c37d81f90006 0x5542c6821102c2 0x102c76840eb801e 0x165c68f853f101e)))))) (q (q (q (q (q (w 0x1ec47b1878f02c2 0x84437d80eb100e 0x3ae0aa800f0b1a 0xe541c982791179) (w 0x514425414f818e 0x2ac20a2c8231e6a 0x2f6c59a89db1752 0x7e42b48745048b)) (q (w 0x5b422d8f1917b6 0x554075800f028a 0x172c26b8e00828b 0xea42dd8509121e) (w 0x10c4219884b07b2 0x208c04a86271cea 0x116c0fc88491082 0xd646e3859b093e))) (q (q (w 0x189c07e8efc895b 0x21044118809012a 0x16ec17d44e98f72 0x39d4218881907b2) (w 0x203c40380950c4e 0x2b6217dc1f1102e 0x300c6e5825d1c12 0x1d1439682fb01fa)) (q (w 0x2f6c0fc85690eba 0x166c24f845b1e32 0x51425684e917be 0xbee00780eb02aa) (w 0x367c73680fb0ef9 0x2104411809514c6 0x51417d815b02da 0x3ae075800f02aa)))) (q (q (q (w 0x51628188e90261 0x212a17dc6fb0a71 0x2062256cbd31256 0x18f2274c8071956) (w 0x98471e828f128a 0x13a41948b3706e2 0x1d043bc832f095a 0x2f6c22087430e62)) (q (w 0x14fc2a182fb1662 0x116c24f84a10956 0x7c4282859b0b2e 0x191430e840903f2) (w 0x3c0b08c3b1c32 0x370a0aac15501d6 0x191417d88410786 0x188421942618c3a))) (q (q (w 0x982197c3c3012a 0x3ac2cd849f02aa 0x5840aa810d001e 0x98624f8260821b) (w 0x1dbc1948d7912e1 0x12b607d80f51292 0x12b418d8dc7101d 0xcbc41482610006)) (q (w 0x5542cd810d093e 0x3e0b0800f01d6 0x6140c38e0f0045 0xaa400f80150036) (w 0x4260848c3881d7 0x27ba086c3470449 0x15b400741558d42 0x256437d895e801f))))) (q (q (q (q (w 0x137c7af42618672 0x11a423285d8895b 0x740aa8b9688cb 0x3dbc2178489080e) (w 0x5561e18095065e 0x12342f3855b0999 0x1bec17d8f630cf6 0xcbe61d86450552)) (q (w 0x5c00e83a70bb1 0x68424680211c16 0x1bec17d867b0f2a 0x3c4217dc6450552) (w 0x6f2274cf57052e 0x14e66fe8cd70542 0x3aea2b2c0170749 0x21222bbcebd06c2))) (q (q (w 0x3dd44c187ed1412 0x3d122f3c30b1ea6 0x3c18580051eea 0x22b416588148bef) (w 0x22c445787f9105e 0x205c771880e8597 0x18f63f488071032 0xf7c5de465f9b8e)) (q (w 0x22bc3fc882f1102 0x56c50b4707801e 0x3d4c25a86651b46 0x1c1c37c89bf01fa) (w 0x155c37c8f570cbe 0x17de2fb865f0e0e 0x3c18585e70009 0x1b24777858a8cbf)))) (q (q (q (w 0x3a52383c9650536 0x212c398c1c706ba 0x3d5c38387ed1046 0x155c68e85630cbe) (w 0x3c282830b000a 0x2d643f4465f8bee 0x1d061598a788e0f 0x1c1c3a085071031)) (q (w 0x20c450488068e0f 0xb2c38386f90fd6 0x141c41742cb801e 0x1c1e00788af0ff2) (w 0x137477a83f30b15 0x131407e891110be 0x1d0637c85571a3a 0x276435a84f70d4d))) (q (q (w 0x1be467986810da6 0xc7c16d8a15098a 0x250c0ad8b730f8e 0xb2c38385570df2) (w 0x1adc28285f70cbe 0x33143d842db8b82 0x1eb43ea86f91412 0xb6c0c480150fa2)) (q (w 0x1c1c18542db801e 0x208a27bc00f000a 0x3dd433387ed0e62 0x1be42ab8d1d0ac6) (w 0x1adc16d862b09ee 0xbef 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,9445872499604613038167),(3,1491011),(5,532540),(6,8560329696078257004680),(7,139102515896407),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(20,5192923328134315531550583543922857),(21,1139536613296603300),(25,62871669684270893737582734),(31,13221855373),(36,391858250309730311),(37,633901768398830479986183807017),(41,106114214813768),(47,119989023840511190087385094),(49,74357498236005667501695111),(59,653656521952603979257793789956),(60,4501275802401721557015),(63,117110606307506),(76,1062975420302393508),(82,103910358917182),(87,42540427928835114616352681873910718517),(91,46733606690866),(96,16980582569),(102,14647138180724012105732),(103,250089278182088114108220383238),(111,1031445275377049801),(117,106114214813712),(131,77378373754336014845100192),(132,14647106643980540108804),(134,118780872779649556926545964),(144,963869838073323654),(155,7933032307332180639879),(156,1157564204535513140),(161,1031441426750709908),(162,66498779216027807061704836),(163,77380034168461628520775712),(167,5192923319065969886845369855385736),(169,876631),(170,626467786062473783474191409321),(171,936859236700815505),(181,837766849014022289),(189,60479448473622),(190,633901773121805020832730742837),(191,1139534413736353968),(192,76473007712841929865994260),(193,125359158239381),(208,1153060607123661005),(209,10773348923201055662084),(210,262474118076966323544475885574),(212,8560081978854747472005),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(229,463904850171019311),(231,553999385324347465),(232,10847144907794660253702),(233,76473819180408546650243222),(242,9076838540037728886919),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981531652230),(252,67),(257,454910297179234340),(260,463926292661289037),(261,454896551270432809),(264,1008923427472842921),(271,720658413684662407),(272,968374535937245319),(273,74357498236005667501957255),(274,1769972931565568044),(278,67627347927078),(281,463906499438485545),(283,9445804952208077619345),(284,102266259734690),(287,262474421894989846224837189673),(288,55531914371117),(290,222107657576480),(291,68916630936333405790068801),(293,9445872507300859060397),(294,1035950524204638342),(295,116011228913830),(304,9334921796642577653922),(305,138000991436894),(307,10847144917140509089798),(309,13503566157191332872255),(322,4362461201),(324,1153048512093036720),(328,32038895664264827462058000),(334,1548353),(335,1639365795270721604),(337,515041393876433066745964642444),(347,9445872497405590012092),(350,35737148137504),(357,5132019151058574742948470902677569),(365,5132024103423748336211784333467735),(366,1076486768806142126),(373,9076667379610442629270),(381,76473118411316922611671209),(382,104465886920854),(383,2854839789054805701297546903905074318207017024),(386,1107989974220185750),(388,11878801440),(389,141304223498304),(397,1031424932129874068),(407,5132024103121369307365434646257833),(409,633901773380005391369460228258),(414,12617801780),(415,864796144500637868),(416,35737282355232),(424,9445795937860856701104),(427,8265100715108749541430),(428,770107),(437,1157564203729944616),(447,121502545199169),(450,2251609936497483573855380341899308),(453,675614714923229234),(459,80273342496835),(460,262473514794756239832910438404),(461,6308945987),(463,99515802632276),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(476,9683596973184818743463063357538431292839552925700),(477,2854839781244313169303718317001983370287570985),(488,1139537711398125655),(489,1026932878649892996),(490,1026937276696404100),(491,1026937276964839556),(493,53332421566496),(498,609136625549358436973267959942),(499,463926292795170823),(500,12027664488512367419398),(501,262463238002839702564625350662),(502,12027736550504854511622),(511,9445746397716005118153),(513,963883583378350214),(514,1035941177416278150),(515,1035945575865442438),(517,905329640255905961),(518,29140078370836),(525,954878033323925636),(527,5192923331156408841256011123589185),(539,70126147096801536703266948),(540,125908377288837),(541,69218419633349396719222920),(542,9335061424724505854039),(543,1139536614907257008),(544,15053020595190753755202),(546,923326993851793540),(548,454899300049502249),(549,932334193106534532),(551,1031448573777617060),(552,986377388634980484),(553,436884902143926289),(554,119860593524899),(557,53332622811168),(562,1044961022799651021),(568,1071983720276877513),(570,130303201681506),(576,52232104517700),(579,815249399021576224),(583,42540427879315397719991162585796575319),(586,9335092958717722132648),(598,14765695123),(611,70126110207823587592184006),(616,8301958181607116439685),(628,5192923326320926955266420610769058),(635,76473044601822628428447831),(643,463918594737496105),(646,824215363167903817),(648,896268008732377110),(650,3800452665382795665449),(652,122060220711062),(655,1013428127551529110),(656,53332018733109),(658,87970997739655),(659,3800421132487614701609),(660,32040260853933970167242788),(668,70126110077203802886299780),(669,1108012517094449353),(690,65894242622850079749456006),(691,122407650382626226256314434),(692,6510305312),(697,53331683303456),(699,70126220802705890685010056),(706,15034212566),(708,1071984270166769830),(720,1044958822098567304),(727,981901280825409620),(734,968391031162069127),(736,15436906723),(743,905311496099233927),(745,1139547610023469237),(754,1134990129024237622),(755,626466576952114651819164827712),(760,1157564204669730870),(761,1076488417469587590),(762,117107921231941),(763,5132019151058574742941870678794304),(767,125906229469331),(769,1026937826452086931),(772,136905708331237),(778,16711999657),(788,136905708085417),(790,90713400713236),(795,51131653275696),(796,129757876101316),(797,32038969464754120205443078),(798,569521334222510343899878973492),(800,200118431940684),(801,200118431744044),(810,1135037413527748780),(819,9335088452920681480256),(820,131407076245678),(827,454910297112125460),(840,47832917008403),(861,139104933036233),(870,9076816018191838306487),(871,138555311235258),(883,14905446628855638204448),(900,1751936540138848260),(901,1040432131384664214),(902,1769950938648330244),(903,1787965337157812228),(904,1153027620096827559),(905,1751958533056086060),(906,1823994134176776196),(907,1842008532686258180),(908,7748447747163028619411),(910,1040455222471213252),(911,8781695141208057897161),(913,3252517),(914,633901773380081959710890524832),(915,3350821),(916,626467786025566774630070681732),(918,3252519),(919,252559716987521837668862312452),(921,1031448023216472260),(922,14352044320389790793794),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(926,15034212557),(928,626467785877938788192124051618),(929,14499618272979467206722),(930,14942340130748496445506),(932,8275473211800005024569481281175618),(935,51131653275669),(937,3252551),(938,3318087),(940,139104932896988),(941,968374537145360519),(942,14610298737421724516418),(943,139104932864215),(944,3318097),(945,2287643990610569142309),(946,17614238548355979832402798062946484240),(947,454917444139106381),(948,80273342496875),(949,756685010740740136),(950,1026900988382969956),(951,900800198816596040),(953,954843394345042004),(958,864771401797632064),(961,138548264091780),(962,963850593599782998),(963,819735405523927094),(964,574474002033395896488501248134),(965,1040435979809554582),(966,53331481927712),(970,1153060607526346952),(971,1035908187637710950),(972,17248821312),(978,882804489857040436),(981,959377233696587923),(983,118210789040294),(985,8117526758669507674244),(987,138553499295951),(989,1139534415213011125),(990,1008886589873487968),(992,810728206269186100),(993,116010624778388),(995,633901773084934050681502105748),(997,55531042119757),(999,1153052362330144817),(1003,140752589668497),(1005,463924093772251209),(1006,1153027619291398205),(1008,88859811120683203371794438),(1010,1108003719927685303),(1016,70126110207819738898407560),(1024,539804728798110070748749037703),(1030,1108007568822427798),(1038,6308716599),(1042,9335065917328211648672),(1043,9445746390018014355616),(1054,8523395679379461947524),(1055,486444288650321940),(1063,67077591801911),(1066,5192923327529446914979628344320041),(1069,454900949786730537),(1071,76472860084835697019748486),(1075,1031448024021803144),(1076,9335097462316812542088),(1077,1139547607807819828),(1078,9150634525732254580777),(1079,348491185593014783057082882889948387270709),(1080,8412530547011919970441),(1081,1117012568181407864),(1083,1116972980930379896),(1085,125909182521477),(1092,722988116472113698553806782468),(1100,2150098843603716500108249126813702),(1107,105015844151461),(1113,9445602263833748193440),(1118,1139516821281816738),(1122,1139514621721690274),(1128,1153060607593504956),(1130,35738154885152),(1131,4362567735),(1133,51682885672982),(1134,6308913214),(1135,463918595274473480),(1136,463909248217432086),(1137,463922444504735766),(1138,144296340263207871467024375518977994047492),(1140,887309742778802308),(1141,1116993323036344440),(1142,12483518613),(1143,67624126308374),(1144,51681207705622),(1146,9445872506202152935572),(1147,34088551882774),(1148,5838921781),(1150,1153060608197230779),(1151,262470492295739760873408970758),(1152,959382182840926341),(1153,959382182841196677),(1154,130304208306228),(1155,130306355789908),(1156,141303955062848),(1157,1153060606586691772),(1158,1153060609405583580),(1159,60480052568134),(1160,120960574963893),(1161,140754200109225),(1162,274854729019115366590001463342),(1163,869296994543542434),(1164,64987179143083960426365063),(1165,1139534415548457120),(1166,1139536614974365892),(1167,8707894651363880632489),(1168,74357498236005668642955430),(1169,968378385771675798),(1170,1040449725517078678),(1171,3911146640623465406505),(1172,454892702778163205),(1174,1013427028241260745),(1175,454893802491289620),(1176,103907406004244),(1177,110512261300374),(1178,67076518060087),(1179,17181909193),(1180,135802303979668),(1181,995348850271715360),(1182,30240126828564),(1183,990909029768831124),(1184,1153027620096778400),(1185,1153045214430568608),(1188,900801844728102964),(1189,16712007863),(1190,1116974629257904180),(1191,1153060608197492924),(1192,1153060608666992819),(1193,138548465008692),(1194,262470492037476332793191841836),(1195,17181909207),(1197,17181909175),(1198,117110606307475),(1199,1153027620231151785),(1200,7933005284632488460420),(1201,1107986125593690175),(1202,9445872513898734166197),(1203,1153060609606778941),(1204,16712007895),(1205,120960709206164),(1206,2542591243819412925272241959916609525075222690),(1207,88255311515560969450618884),(1208,104465886945415),(1209,1135017616814973060),(1211,2150190453584585897409895756611588),(1212,1044947826982305928),(1213,77378373745326065200660625),(1214,1153060607593390268),(1216,54432134520902),(1217,810736450055700532),(1218,954851638131720256),(1219,963858837386477632),(1220,1044941227764777096),(1221,56631627382820),(1222,1139548160517742812),(1223,127554691555464),(1224,1153060607593250925),(1225,77380587633839737786450082),(1226,9445872507302470000848),(1227,116010759012502),(1228,6308741171),(1229,9335052421375286984858),(1230,9445872513899069808828),(1231,9445872500154973159629),(1232,46733808001044),(1233,105016045519015),(1234,981897982155816976),(1235,131407076188334),(1236,68916815457832183499653268),(1237,16039788606),(1238,9445872504002324045993),(1240,968374537145335958),(1241,118209782243382),(1242,1107986125795016852),(1243,53332153073696),(1244,905329639316308104),(1245,74357498235995219993215048),(1246,32989040254996),(1247,633901773084934050683180089525),(1248,110511657238673),(1249,108312633966725),(1250,35737819299878),(1251,35737819324454),(1252,106115355779234),(1253,557137400726875964603970633879),(1254,9076816018191838306482),(1255,53332153090118),(1256,45633759518740),(1257,67077122302031),(1258,51681409032214),(1259,35738289045521),(1261,4362469408),(1262,6510092336),(1263,32039670540121858879045636),(1264,1153058408100176040),(1265,1139516820879065248),(1266,65894390187793823386845316),(1267,32989040255012),(1268,1044948926493933704),(1269,8781695141208258961583),(1270,53332018855968),(1271,9335097462319832735945),(1272,1035941177416278183),(1273,123314344747336099095494722),(1274,495452588020785190),(1275,34088551882790),(1276,53330676531248),(1277,463926291520200745),(1278,59380406575172),(1279,486444291267928132),(1280,53332622934081),(1282,16845094974),(1283,454892702644117542),(1284,77380587521264585139462185),(1285,9335160511064878760114),(1286,9076662877660418261155),(1287,53332018872373),(1289,8412616123095850721344),(1290,97311141625888),(1292,454914145604223049),(1293,414377898519330836),(1294,1153045214430617760),(1295,454910296508121096),(1296,8191322751502737924134),(1297,8412616116498780954676),(1298,8412616117598292582454),(1299,589329584920792349826102902918),(1300,103366375415972),(1301,77380587539272392754299042),(1302,981897982156111924),(1303,122060220457095),(1304,6510329941),(1305,99517749108884),(1306,53332622876752),(1307,77380587552798587014054061),(1308,53332622876704),(1309,436895898602676292),(1310,53332018872340),(1311,633901773933502296321089151138),(1312,9224227824150620070042),(1313,53332488675360),(1314,30240126844950),(1315,8560320698775009263749),(1316,47833453846550),(1317,122060220211335),(1319,1108003719927218271),(1320,963862685744357416),(1322,9224480046622218576019),(1323,70126184003803232857030790),(1324,77379960354481335419928750),(1325,10805059644),(1326,6510329948),(1327,9445872513349582594261),(1328,1013429776953188487),(1329,110512261300372),(1330,1040449725718405270),(1331,9298023809293577765012),(1332,138551351550127),(1333,117110270763073),(1334,1044961022799618212),(1335,118211795779732),(1336,88515048620092),(1337,8188051521),(1338,8187994177),(1340,47833118335026),(1342,1013429776952729733),(1343,117108727005331),(1344,1153060604975915181),(1345,1013420430366113928),(1346,9187509996729230762132),(1347,12886466733),(1348,9076811512392852299974),(1349,1108009218089869510),(1350,118210789040275),(1351,454910296507842580),(1352,1031445275242807501),(1353,106115557138606),(1355,68916151280401209981665300),(1356,1026924081684324520),(1357,1107994922022486151),(1358,33551491928950896100589612),(1359,1139516821281841314),(1360,125906363785349),(1361,794716),(1362,8560329705973257527462),(1364,262470492037476332793527459884),(1365,99517749002373),(1366,56631627399206),(1367,463926292795432998),(1368,1819512527936528430),(1369,67627347927110),(1370,9445872500153832251552),(1371,1643872141999194156),(1372,633901773896041289189075361833),(1373,1153045214095073440),(1374,74357461319966529617059902),(1375,16913186911),(1376,609121814252159281068977610825),(1377,10738647173),(1378,2150098845719447346883892655210500),(1379,17181909223),(1380,9445602264932722991264),(1381,9445872497404247711892),(1382,77380587354613805667205188),(1383,14905446628856175190060),(1384,328798509677707281),(1385,794709),(1386,103366240837765),(1387,1153060609606852796),(1389,463918595878494230),(1390,5192923331155966029326246325526615),(1391,117112082825397),(1392,9076843046387410395302),(1393,124807187701924),(1394,124806717800596),(1395,8781690634858913120422),(1396,118211795779765),(1397,9445872500153832145056),(1398,1013430327111630998),(1399,1040457422433992870),(1400,360328106927792145),(1401,1040432131183132807),(1402,71335183677961894102401192),(1403,1031423832416747653),(1404,1108016912255041711),(1405,1107986125795221654),(1406,1044931332159897735),(1407,454917444138770437),(1408,1040435979809628310),(1409,117659959222405),(1411,981897982156128310),(1412,54408155911284314405404804),(1413,1157548814124613768),(1415,1139540462862303355),(1416,9076662876011016405140),(1417,70126147164364328548991125),(1418,30225949719762040749342724),(1419,14429905059),(1420,1139534415078768788),(1421,138553096519884),(1422,138551150149807),(1423,9076870068535266418886),(1424,74357461319984126634999870),(1425,959382179284066437),(1426,138550679625751),(1427,1035947774888738918),(1428,1135032463845400645),(1429,125355601207437),(1430,139104932520105),(1431,16711950537),(1433,99516809379987),(1434,4362567712),(1435,35737685065760),(1437,959359089606967336),(1438,936859236700594312),(1439,1013420430365892744),(1440,4362510368),(1441,2048766033420227578026672261546020),(1444,70125113953013925757911172),(1445,1013406682913554568),(1446,824258248953725061),(1447,1153045213155238048),(1448,1153045214564942031),(1449,995412079304810661),(1452,4362526773),(1453,53332152950839),(1454,9335061429123894853728),(1455,121502545199136),(1456,76472970819349933284827304),(1457,16040017982),(1458,98410451886102),(1459,7047444454062500708488),(1460,103366241173637),(1461,981897982156013608),(1462,90716488089668),(1463,6936790978778857381956),(1464,382843355748802580),(1465,77380587534779238151790760),(1466,6510305342),(1467,1130538760830238870),(1468,869299743725289634),(1469,1153045212618539184),(1470,1153045214430232721),(1471,88859848212345678522023959),(1472,53332421550148),(1473,53332421550112),(1474,127008023060627),(1476,42540427879315397683097674438377472087),(1477,9261373528722122129470),(1478,463924642386993193),(1479,7382769729),(1480,7382769719),(1481,7674777890300112208007),(1482,1031442526463713481),(1484,990909030104211589),(1485,981897982156210240),(1486,3691388975),(1488,255044061170305523542269575212),(1489,6510239806),(1490,8187682863),(1491,9076622340864584368191),(1492,6308634671),(1493,4021795574921199894572),(1494,4021795574921199894577),(1496,1040453574143393993),(1497,490934144717955118),(1499,103366375415956),(1502,463909248888660009),(1503,247725470584791078),(1504,1139547610292060360),(1505,56631425687559),(1506,59380540940324),(1507,1139516820879220884),(1509,200118431785009),(1510,59380540940356),(1511,119687567288492760521785376),(1512,1139516820879220900),(1513,141299458506806),(1515,9445795929614452129967),(1516,4021809092317285990449),(1517,876638),(1518,16616688747296235092697038377055305734),(1519,6308765755),(1520,14905446628856040955950),(1521,9076798001593970114583),(1522,56631627014151),(1524,108312969494662),(1525,9335119979764321132676),(1526,6510313504),(1527,1026940575633997924),(1529,968378385771700374),(1530,139101174407331),(1531,123708548628649),(1532,1049450876786745509),(1533,30831076779912205535723524),(1534,7181475908),(1535,9298167939327208341652),(1537,12148039828),(1538,12064648055249806393410),(1539,14905446628855839596585),(1540,1044962122311065775),(1541,981902380337037398),(1542,968389382095954055),(1543,2150168177918171692144604718940204),(1544,50583642480708),(1545,92919471177873),(1546,1040453574143418569),(1548,1139534415213011092),(1549,122060219670551),(1550,15089819494550180372486),(1551,122060220784775),(1552,139103322153105),(1553,51682885550135),(1554,8412674679794329354372),(1555,17613609726801645310645872814238875652),(1556,1040455223679312073),(1557,123709488226439),(1558,1153060609606516909),(1559,9445795938959898312873),(1561,262463237818372264576912883718),(1562,1139548160047980764),(1563,102266461036706),(1565,139103590228131),(1566,436900845800652817),(1568,7822068058931142991945),(1569,9076838533990616055943),(1570,968391031363379333),(1571,8560226111637156855941),(1572,1040453574143320214),(1573,70126110207819738898301060),(1574,5132058759699407531524040141357188),(1575,609136625549358428175966994566),(1576,959377233696596128),(1577,1044945627757289607),(1578,1044949476249747589),(1579,9335178527112722751676),(1580,959382182505652371),(1581,999917328266616967),(1582,1139534415481462938),(1583,1031427681043259561),(1584,963886875000152150),(1585,77380587620352029118341288),(1587,1067478469435760772),(1588,12027664488512367419431),(1589,463906499438460975),(1590,463901001544548359),(1591,56631426162767),(1592,16980582631),(1593,77380033916260054219915316),(1594,1153060608667254845),(1595,262470492148165807733977137168),(1596,905332389907341448),(1597,7859218307238809895077),(1598,16711753921),(1599,53332622876737),(1601,9445746397715132653728),(1602,139104932864183),(1603,130298906443812),(1604,532528),(1605,110513066606725),(1606,76472859994752709356159124),(1607,74356022293794146663907478),(1608,1139534415078654100),(1609,1153060609606852828),(1610,64080447947945132722143376),(1611,328789163828887559),(1612,118209782218900),(1613,609136020865038158979241525385),(1614,1044961021390258340),(1615,9445777926760882086064),(1616,118211795378312),(1617,1107986125593673863),(1618,130298906689604),(1619,1108007568553951415),(1620,626455997522892332621903347847),(1622,139104933036225),(1623,16980582646),(1625,7785431311700773118084),(1626,1035950523265114246),(1627,609136020496080754009288392838),(1628,74357424376962982666748038),(1629,666607518151852124),(1630,1049447026616762533),(1631,10738630791),(1632,16712007905),(1635,8412530547011919970436),(1636,16711950505),(1638,1044961022799421613),(1639,53332153073729),(1640,129757876101284),(1641,139104933036261),(1642,1108003720128938134),(1644,12819284141),(1645,118209782218888),(1646,42540427931305553790806893237163974709),(1647,4021795574921199894565),(1648,269901457557125374614260187202),(1649,116560313360519),(1651,120960709206212),(1652,47832447107091),(1653,454917444139032612),(1654,1031445275242807497),(1655,69520245214845237038596230),(1656,9445872506202488479932),(1657,9445795942809799827632),(1658,9445804946159153053865),(1659,454914145604149268),(1660,1153045214564786336),(1661,959377234502000809),(1662,936859236700815493),(1663,1031427680908943508),(1664,35737819324438),(1665,120960574963845),(1666,8449631216137508806790),(1667,887312492832915590),(1668,138549807693961),(1669,792726454291046533),(1670,35737819283488),(1671,1139536614101950612),(1672,4362412049),(1673,436895898468458528),(1674,1040449725517054102),(1675,76473745438468247414636692),(1676,8781695141207319584934),(1677,70126147164364328548991108),(1678,1153045214564942025),(1679,53332622778385),(1681,53330676514871),(1682,53330676473909),(1683,103908211351584),(1684,1139536614907412668),(1685,712759),(1686,13221675141),(1687,125908377215123),(1688,454899300049502253),(1689,77380587629359780612186260),(1690,1153045214564843713),(1691,7932955736241568268438),(1692,99517749108869),(1693,120960709206197),(1694,9445746397715132317841),(1695,110512261218452),(1696,1108003719927685270),(1697,123708011364500),(1699,46733606707253),(1700,1040432131183288470),(1701,74357203052067294224728214),(1702,9076807010442827939990),(1703,127005875314835),(1704,117112082899092),(1705,8707908164912011411631),(1706,1153051262549876912),(1707,117110136520868),(1708,292768063391268881),(1709,136904768757953),(1710,1013427027905642644),(1711,1108007568553951367),(1712,122060220711095),(1713,118209647952019),(1714,454916894383292489),(1715,122060220711047),(1716,117108055801989),(1717,1108003719927357575),(1719,53332152926230),(1720,136904768757975),(1722,1139538264443338916),(1723,574473397570472581674774593668),(1725,17181909221),(1726,12684845202),(1727,65894242622850078675615876),(1728,1139541011276013700),(1729,1008885487811174433),(1730,117108726890629),(1731,3800466176181140906025),(1732,46734747705349),(1733,10805321820),(1734,1157564206750924981),(1735,35737685082132),(1736,14831853600),(1738,1139528917520589001),(1739,110511657238663),(1740,1044948926493917320),(1741,10133889074),(1742,5839003670),(1743,110513200824455),(1744,1139534415682830529),(1745,9445872500154369015956),(1746,138003609215111),(1747,4362526768),(1748,9335178524913699397813),(1749,1031445275242733749),(1750,1130531065322324030),(1751,3394583752918373408805),(1752,35738154885168),(1753,16711688361),(1754,9445795942810135167150),(1755,9482495749231247278216),(1756,16980582601),(1757,348491185187354211584136276519557645656128),(1758,118209782030471),(1759,123160269398222),(1760,122060220833975),(1761,1044949476249731241),(1762,1108001519562055830),(1763,532533),(1764,1139527816666603701),(1765,9334867748498441519252),(1766,125907840344228),(1767,12684107808),(1768,139104932602039),(1769,1108003719927611575),(1770,118209648001171),(1771,69521536667095274670841990),(1772,74357498236005667703169159),(1773,959366238378991749),(1774,35737685082148),(1776,12684369985),(1778,792729753027379335),(1779,123708011348104),(1781,9445746396615688069265),(1782,92919471177861),(1783,60477300727830),(1784,1819512527936544812),(1785,1139538264174731440),(1786,959376683940782227),(1787,1648378493358686247),(1788,139104932921559),(1789,16980582615),(1790,1044935730676441223),(1791,141303956013140),(1793,423372453860253716),(1794,6510092348),(1795,5132058763931275166043742632820886),(1796,144294679032498808326202026140991415001134),(1797,1031444175731146949),(1798,8412679160296561352741),(1800,792726454156722215),(1801,1135017066924613713),(1802,1071984268623061157),(1803,1153045213155434665),(1804,139103590326441),(1805,60479649800254),(1806,1040437629076996243),(1807,1008926177124515936),(1808,1008928926910283980),(1810,122060220588179),(1811,77380587570810235804811452),(1812,454892702778335252),(1813,864791188107345973),(1814,1153060608667254963),(1815,1153045214430625985),(1816,118211661512887),(1817,549710364806472495737670254724),(1819,105565801316527),(1820,9335065932723052249140),(1821,8560329705974398263431),(1823,8560329635047307460663),(1824,16980582583),(1825,120960574890117),(1826,8117526773515532419205),(1827,8117526774614708363397),(1828,463922444504735806),(1829,1062975419631083653),(1830,1112516666678870180),(1831,74356280534697629862477956),(1832,1035927981732978822),(1833,3800484172986658979881),(1834,70126183859670450447646854),(1835,81917307691044),(1836,1153045214430601376),(1837,117110606307488),(1838,9076870068535266394247),(1839,1044949476249747601),(1840,19647332235249081842548777),(1841,9445795942808457650352),(1842,1013427027099844741),(1843,1108003718115508390),(1844,463904850171043881),(1845,900820540922560584),(1846,10738622600),(1849,127555161366691),(1851,463901001410486280),(1852,74357424264358147099312296),(1853,118210252169382),(1854,9150404781667179208726),(1855,9335169517714511872120),(1856,9113718510239037694120),(1857,7342691439533838475398),(1858,5839003703),(1859,9150661540731674001528),(1860,9150404781668521484341),(1861,11879063617),(1862,8412674664949647474820),(1863,139104932864213),(1864,97311141625911),(1866,51681207705638),(1867,2150190453584401461496005454520324),(1868,436889300593090577),(1869,1139534415213011140),(1870,1139534415213011077),(1871,999917327058518166),(1872,1121524412534521910),(1873,3800484189480675614761),(1874,122599707697190),(1875,463922442826866729),(1876,486444291670319145),(1877,486445391383273513),(1878,9445872513347166314664),(1879,9076622340864584360083),(1880,5192923324204937773005101417627688),(1881,5192905994554511962466671706652840),(1882,8228243265655498244148),(1883,8560320698774204096645),(1884,8523265057398753345686),(1887,564568361560511511567807209513),(1889,981897982156275784),(1890,77380587539269637263237140),(1891,5192923327529889717900547305373858),(1892,77380587539267994372153506),(1893,9335065932723052347456),(1895,9445872504002324308144),(1896,9445872497404247654562),(1898,128108607766600),(1899,1153051262549614759),(1900,9445795942808659026095),(1901,9335174033409303806120),(1902,71335183677961894102442152),(1903,609136625549358421578964369570),(1904,626473529050426283464194359458),(1905,3800484190580187258921),(1906,512560070679870683213390626860),(1909,1153060607592718397),(1910,9445872513896586518693),(1911,9445777914665784180911),(1912,633896635297797159646890893508),(1913,9445872513899808006341),(1915,761198506106298407),(1916,1139536062601142440),(1917,77380587534781987266404520),(1919,124807321936022),(1920,77380587620352031266087112),(1921,1819512527668027438),(1922,1153060608063275196),(1924,1139534413736370338),(1925,1153060608667255003),(1926,76473081517835373604405416),(1927,9335047913926496157736),(1929,990909029164556421),(1931,135252212474006),(1933,727939572700690847966047551493),(1934,9335065932723455115348),(1936,35738289086496),(1937,9335169515514951745656),(1938,76473819473160116897390712),(1939,8560329707623531487365),(1940,1026935627428962436),(1941,9335065932173766402249),(1942,8523220012051395698710),(1944,507587455961990950708201242668),(1945,55011511845290072835792916),(1947,9335047913926496256052),(1949,30240126918697),(1950,2150175606465544500002193808932908),(1951,10134151233),(1952,609136323133350497794323972231),(1953,1008923424519667808),(1954,105565330792512),(1955,1013409982521729088),(1956,123157516910679),(1957,626466576952114665015452541097),(1958,454896551404675113),(1959,8302016732800856014902),(1960,76472860084825246625349685),(1961,139103322153120),(1962,35737819324448),(1963,9445872497403442348194),(1964,10805059637),(1965,77380587377129060528570528),(1966,1153060608197550268),(1968,69519433193272635646451762),(1969,1139516820879065233),(1970,1153060609606910013),(1971,255046176938113345177461891113),(1973,55528894382085),(1975,139102919499972),(1976,81917643251765),(1977,103913848496181),(1978,139103322153153),(1982,110513871986854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c07e8dcf1b45 0x155c4a1865f8df2 0xb6c31585f70596 0xb2e27b86f90d6e) (w 0x199c3f685271081 0x3c7ba8f531306 0x19144c6869d19da 0xb6e27b82cb0aae)) (q (w 0x13dc16d8f751045 0x19144c6869d1222 0xb6e27b85570596 0x382c25f817d1459) (w 0xa042b187250b66 0xdc40ad8db1126a 0x1be4678831f069e 0x263434e86c90d86))) (q (q (w 0x201a0bec5570c8a 0x13dc165817d1ea2 0x263434e891105b6 0xb2c32284f70aae) (w 0xecc2bd83b882fb 0x22c443088811ece 0x6545e2846107ce 0xca406742cb93f6)) (q (w 0x2f1423082cb0812 0xc0ca89fb07ce 0x15f40e742cb801e 0xb6e44081cf94ea) (w 0xece00780050616 0xca416b80e31a1d 0xecc1e1802b031a 0x1fe440a82cb115a)))) (q (q (q (w 0xae00780050616 0x355c6c68a3318f5 0xac1d982bf01fa 0x5f400788af000a) (w 0x1b2c0918c8e8057 0x38b447a8e370d26 0xb2e3228d29186a 0x155c7ba8f530bce)) (q (w 0xac0be800f0df2 0x1f1c2eb88f48767 0x155c07e8d571922 0xecc1dcc2bf0df2) (w 0x1fa21d9c02b02fa 0x28243d043e79b8e 0xf4a27bc6f90f1e 0x368c15b864b01f6))) (q (q (w 0xddc18f852799e2 0x155c1f384f7051a 0x3d4c0b9815b0df2 0x1be42ab8f530596) (w 0xecc015817d06d2 0xb2e015817d0772 0x19141e1861b1de1 0x1a7c09183008af7)) (q (w 0xd1436f8da30d26 0xa341bb8375063e 0x1be42ab817309ee 0x1be44a183e702b6) (w 0x155c79543e78aae 0x2cd47758a7489ef 0xecc1dc83e68bcf 0x1be416584c50af6))))) (q (q (q (q (w 0xae282817d0056 0x10a20bec0fb086d 0x2e22165c43300b6 0x3c423830b091e) (w 0x36ea1dcc02b0767 0xbfe007830b05fe 0xbfc7a58443137d 0xbfe7ba800f0616)) (q (w 0x1d044d6849112d9 0x189c2628d1d17ee 0x14147ba87b905fe 0xac007830b0aae) (w 0x2fd43d842ff8772 0x51429c8f428773 0x25431387d11c86 0x2d7427c8d9887cf))) (q (q (w 0x189c04a83e70262 0x3cfc16481cf1102 0xf9e0078e85105e 0xf9c40a824705b5) (w 0xbfc0078e85105e 0x42463642478056 0xd1c56787370e2a 0x1be42ab85e687cf)) (q (w 0xbfe17f8f5302b6 0x91a247c64b1e95 0x12f400b424785fe 0x28fc61a42ff8966) (w 0x55229ccc3b0aae 0x187419741558c42 0x141442381551e92 0xcbe123802b001e)))) (q (q (q (w 0xac123830b0a71 0xb6a197c32f001e 0xac007850502aa 0x14e20aac32f048e) (w 0x1f0c48842db8df2 0x91c16d8154865f 0x199c45741558056 0x2632123c155001e)) (q (w 0x371c3618819091e 0x22bc2ab802b14ea 0x123e1238155001e 0x123a29ccdc7048d) (w 0x56c243448f8812 0x3f44888c510d4a 0x123c44285391032 0x55445785570056))) (q (q (w 0x355a123c247001e 0x20640d789110d4a 0x155c01582470a72 0xae0078155115e) (w 0x556007843d108d 0x552123c3611481 0xf4401541558766 0x3a140aa43b3801e)) (q (w 0x20bc53583b2887b 0x5560aa800f087a 0x10f61a4832306e1 0x1a8434b86171bb1) (w 0x36a45b08f44890f 0xecc2ab89110d3a 0x197c7a9448f82aa 0x123e24781550766)))))) (q (q (q (q (q (w 0x111465f8ca31e8d 0x300c34b86a50796 0x24447a586031922 0xecc0aa855701fa) (w 0x8c47ab4539891e 0x2fd43dc457b846a 0x1be426284e88bcf 0xac29c85e70c2e)) (q (w 0x123c1d981550aae 0x14e618f8a7089d3 0x18141aa857d1355 0x764040813100ca) (w 0x1a5c35083cb088a 0x180c6488c031b96 0xac2ab89111e96 0x13a424783b302aa))) (q (q (w 0x217a274c3b301fa 0x3f458c84871806 0xac1d9848f09d2 0x175c172415582aa) (w 0x45c1d244878dc2 0x23143538a5515f6 0x2a8435882bf0da2 0x1f442df882f06ae)) (q (w 0x55400283b31a56 0x1ef2002c00f0056 0xecc2ff88690102 0x3c002860d1e4e) (w 0x2312002c02b02aa 0x121c60183a103ca 0x137c26e83cf1c16 0x324434b869d0d4a)))) (q (q (q (w 0x155c2df80fd1222 0x140aa802b0766 0x231c755881e800b 0x33743f6400f917e) (w 0x143fc88030fd2 0x556360888a8057 0x79637986fb10a1 0x231a007c00f1005)) (q (w 0x1445f88031dc6 0x79400281550d82 0x144374155800a 0x22d440f88511072) (w 0x140f281550d82 0x1fe45288a0082ab 0xece7558ebe86af 0xd5c1d984491171))) (q (q (w 0x1fa21d9c5050566 0x112640c88151b0e 0x1ae4780853f0766 0x3e0aa8005001e) (w 0x22d44018d87118d 0x3afa243c0050767 0x82c45c448f9dc6 0x14141598357091e)) (q (w 0x2ae440743578892 0x123e44288830fe6 0x1b7429f831f06ae 0x121c35c86931e02) (w 0x3e0aa800f0c7e 0x1400786f30765 0x1a3c167400f82aa 0x65419487db06af))))) (q (q (q (q (w 0x22fc40188c7103e 0xece00288b51116 0xddc1a483531685 0x5b423c837109ae) (w 0x156c7158b070fb6 0x1e541d4863f10aa 0x6542e58bc50de6 0x1fac41488310b76)) (q (w 0x252c4178833100e 0xda40fc800f0766 0x213411f400f82aa 0xac66e884b1092) (w 0x556007862b0de6 0xd264578ee31159 0x18ac379802b02aa 0x8fc3f9402b801e))) (q (q (w 0xac4428883110e 0x18ac379895b0c7a 0x3374403402b801e 0x1bcc4ad8823105e) (w 0xae007862b0056 0x29440aac34f1c91 0x8fe28287f90ffa 0x361c45c82b31ec1)) (q (w 0xac224823f0692 0xd3c2b68a04847f 0x1bcc11f8881091e 0x8fe015800f0c56) (w 0x11e41bb84d71759 0x38ac583816d0fb6 0xeb431f88550ab6 0x6544fd8bc50752)))) (q (q (q (w 0x20cc40387eb1052 0x7e411f8ea1105e 0x18ac379895b0f2a 0x3e0158369001e) (w 0x14015ce8f1005 0xd267478850847f 0x282445f4353800a 0x8fc74783ad8df2)) (q (w 0x207a11fc00f000a 0x14007823f1d1e 0x8fe4f08802801f 0x1f3a1d9c00515b9) (w 0x3c8c36c83770cca 0x5b456086971c8e 0xafc5b4831f000a 0x3be46ab8be90472))) (q (q (w 0xafc00980111a72 0x15b46c388391d1a 0x22fc31583b310a2 0x3c11f88b50fc6) (w 0x8fe00789e1000a 0x2b02224c9e1001d 0x11436b85010d2e 0x3f47468d5705c2)) (q (w 0x20e415f8005117e 0x22d4401856d1b0e 0x8fc0f2800f0de6 0x1124463423f800a) (w 0x231c379823f000a 0x222a11fc005047e 0x1bcc11f80050892 0x8fe002823f1116))))))) (q (q (q (q (q (q (w 0x3c20f8f7506a5 0x8fc7478005047e 0x207a007c23f0df2 0x3772057c005015e) (w 0xf843f0423f8566 0xd5c4e7840f032a 0x6542cd8bcf0e5a 0x232c43a83290ada)) (q (w 0x65411f85e3000a 0x1444588bf103e 0x3c057885102da 0xeea057c0051006) (w 0x1f8c46588750ada 0x40c5fd423f800a 0x3f47468025136a 0x8fc41c86b110ea))) (q (q (w 0x178c1d988510ada 0x3c05780051006 0x1445a80051116 0xd045588370815f) (w 0x129c2b487451be2 0xaf40b689b70942 0x5b440188cb10ea 0x2bc0f280051116)) (q (w 0x3a057c005116a 0x2bc007c6f3158e 0x8fe1a787ea815f 0x214420f83ad103d) (w 0x3c00288031eea 0x3e05786f9015e 0x67c1128321059d 0x34c40e8872f0e56)))) (q (q (q (w 0x27dc34882f10222 0x15b40aa40af8566 0x74608d892482ab 0x33aa112cea91175) (w 0x27c417e4353832a 0xeb60458d6886af 0x1da21d9c0ff15ed 0xeee00e80170042)) (q (w 0x146a1f0c4db0a2d 0x1a94527440f9b8a 0x2f6c08d86b30602 0x107c1a286ea883f) (w 0x107e41a86310c6a 0x2c7a224c4e31935 0x15641dd44878cc2 0x107c45243bb8aa2))) (q (q (w 0x123e62a83a0883f 0x272226bc9d109d9 0x381218ec38d063a 0x70461344e98652) (w 0x4ee09d830c8a03 0x13ea186c6ff116d 0xc1a0bec50302fa 0x219c44645e78236)) (q (w 0x17de45b889d1182 0x11f6637847d1301 0x17f42fd806703d1 0x7a61398ac880cf) (w 0x1b7c31ec0d91af9 0x199e26287948cbf 0x101235ac5511a39 0x18f409e85190032))))) (q (q (q (q (w 0x201a368c6df0626 0xd5459a82f51c56 0x210450984108e0f 0x19b451381bf0e0e) (w 0x3c14371857b0ce2 0x18f408d83d9027a 0x145c6af810301b2 0x317436886af101a)) (q (w 0x368424f815b09c2 0x11342d685b1186a 0x36635a85510d92 0x3644228dcf0dbd) (w 0x16c40ad86c91b42 0x203206cc0030aa2 0x317436886af0cbe 0x18f62a886c9089a))) (q (q (w 0x40c2bd870b1325 0x73c6ce8811112a 0xc7c46b882b1b8e 0x210c447887d0dbe) (w 0x1b246d086670f92 0x18f406c85510b5a 0x210c002884481b3 0x16b426280d8839f)) (q (w 0x62c35340d98aa2 0x160406c457b8312 0x193419d86e28c7b 0x204400188128cbf) (w 0x19c600187728ccf 0x6c3e686b5800a 0x226a368c01f002a 0xc3e447079eea)))) (q (q (q (w 0x160c1ff470b8f9a 0x1cc61d78bcc87ff 0x2bd23a0c22d0dd5 0x320a3a3c5db04a6) (w 0x279438e474b8b06 0x8400b8b270742 0x2c5c3e6474d803a 0x1dee3598dd28eaf)) (q (w 0x1dfe60580030b5d 0x1c2e7848b170e15 0x1c1c78480050ead 0x1c1e642870b09ca) (w 0x1c2e08080970269 0x145c3c0c6a10c09 0x24bc45f47938d5e 0x1f3e35085168f8f))) (q (q (w 0x4543858abb002d 0x5d437e8c950232 0x1012385c5510ab2 0xbda3e9c489003a) (w 0xacc3edc1c706ba 0x2dac5938b070fc3 0x40c2a885591c72 0x38bc25f85ae906f)) (q (w 0x5d42d88581143a 0x3bc4de45af8dfa 0x2fba42bc31f10ab 0x26943228af1075e) (w 0x1b8c5758ec316d6 0x127c37e8a1d10ae 0x5d42d885811c5e 0x1c1c7a785af0dfa)))))) (q (q (q (q (q (w 0x16c42c08e2f143a 0x28b242fc6fd02ea 0x160442f8861897e 0x1c2c71785b1143a) (w 0x1304431c6fd02ea 0x160450e8e2f145a 0x219e37e81750b62 0x2c9c0df86af1641)) (q (w 0xe9c1ae8e691d2a 0x2dac58384550746 0x130453e801d0042 0x158c2c0886710be) (w 0x1c1c71785b1143a 0x217e27286fd02ea 0x38cc28b86af106d 0x8422a83a3074a))) (q (q (w 0x12dc2cf8a7d003a 0x23922cfc5510ab2 0x26f40e28105064a 0x6540c789f705e2) (w 0x3bc1ae8a1b0326 0xeec5b58b070566 0x1c1c00385b50b06 0x156429f86fd02ea)) (q (w 0x167c385418f8aa2 0xeee42f84e50e0e 0x16d40c785831c71 0x5d437e885f0776) (w 0x160c69e8862831f 0x5d437e85571e3a 0x3d4c2d743bb831e 0x63e0ba818f0776)))) (q (q (q (w 0x3b221ddc5831a79 0x5fc77d8339067a 0x63e37e818f0592 0x4942028aed0041) (w 0x2c240148ce30202 0x8c411388251eea 0xa4c1c9827b03d2 0xa60ba818f0dfa)) (q (w 0x20a44158a250825 0x20445118412824b 0x183409289bd101e 0x2094383869b0bfa) (w 0x9ec1ca831f03d2 0x5d437e82930726 0x326c1ec86db093e 0x138c035890d0a3a))) (q (q (w 0x11a408081151cda 0xa42ac8e2f0342 0x63c37e882501c6 0x23dc3e0402982ea) (w 0x32fc08181150f0e 0x20943838029025e 0x1bf41498393068a 0x37b2014c175031e)) (q (w 0xa4c0f480291a16 0xa60c781750dfa 0x1ed43d888550f91 0x38bc18f88bd0342) (w 0x1bf4383855915d6 0x2502092c175104a 0xa40928455117a 0x63c0ba86fd0c7a))))) (q (q (q (q (w 0x4960ba8aba8053 0x23da014c6fd0052 0xd744fb418f86ba 0x3bec0e38a2d03d3) (w 0x385c399874d16d6 0x7458389e50742 0x1d2c22a80170042 0x5d431e8029156a)) (q (w 0x2dda014c7070dfa 0x14cc2c344138d26 0xd92299c5190a3a 0xb1448b82fd04de) (w 0x46c359826f8606 0x1264058459f962e 0x13fc296855e8b5f 0x1a745c5452d8a06))) (q (q (w 0x1a946a8470b8d26 0xb1c08e80e08e67 0xe9428b474b89c6 0x235c3be48378746) (w 0xc415485f8f0e 0xc4224863905a 0x256a434c1cf10cf 0x390444e486f8dfe)) (q (w 0x221e16289c890eb 0x2242466ce790726 0x19da46cc003000a 0x18021a9c3530d16) (w 0xfd4472c1870316 0x123a473c7cd0d5e 0x1abc5c284291ad6 0x14333448f87ea)))) (q (q (q (w 0x13d465d48f39026 0xaa473944f58a7e 0x62c0c38ae691f7 0x24ae4d98786922f) (w 0x1f424a2cdfb0fcd 0x39a43d68cc902aa 0x1ab45064155869e 0x6c00a801f0f0e)) (q (w 0x1f9a4a3c235045e 0x1f144acc9370de6 0xc1cf415582aa 0x61400d818905c6) (w 0x251a4b6c9450f9a 0x25143e6877d02aa 0x5400d896d0f82 0x25642014155803e))) (q (q (w 0x183c30085fd0cc2 0x61c0aa87d90d52 0x6c3f189450316 0x25163228cd082ab) (w 0x1f2467581f5143d 0x1a2434284db138a 0xd3c6d68b630af6 0x1abc30083d90bfa)) (q (w 0x1dac495818b030e 0x1ad43c289450eda 0x6c00a801f030a 0xa044eb802283eb) (w 0x544c78e73011e 0x15ea495c01f0036 0xd3c495457b89b6 0x1dbc0fa8b170f0e)))))))) (q (q (q (q (q (q (q (w 0x543f386b50f0a 0x1e1a0fac01b003e 0x24ae1a285e7069e 0x6c00a8189003e) (w 0x61c00d83e4928f 0x7d43be43e58316 0x7c00d80150fb2 0x256635a87e683eb)) (q (w 0x6c00a896d8f9a 0x46c3854975803e 0x1f0419489bd0f0e 0x156c6a88d3b01c6) (w 0x136c3f3857b189a 0x6c00f80150ee6 0x6c00f80150efa 0x1df40c381891256))) (q (q (w 0x25fe00d8015003e 0x1df40c381891255 0x544ba87d90d5e 0x303a495c01f0036) (w 0xdc41ba8341047a 0xa7c50c85910b1e 0x1d1430987750ed6 0xebc20884a10f96)) (q (w 0x7c5ba86070eda 0x1f7c3df801b002a 0x8f479884548b23 0x235c62e843d173a) (w 0x15e409e815f1912 0x1efc11a801f0afe 0x1c5209ec3fb0fbe 0x4140af82451b12)))) (q (q (q (w 0x237474a89d5009e 0x1f9c2c887d1027a 0x6241b285e70f0e 0x1efc11a822f030e) (w 0xfec4bf83d90efa 0x25d43ec86af122e 0x6c00a876f03ea 0x1bba09ec92b003e)) (q (w 0x37ba117c56306aa 0x1e1c0818245869e 0x7c1178d610a32 0x7d42f9801b002a) (w 0x7c3be813d0cae 0x251a09ec01b002a 0x4f44b641f5830e 0x4f600d8015003e))) (q (q (w 0x1ad4117c61111cd 0x6c00a801f0fce 0x256209ec13d0fb2 0x164600a801f0036) (w 0x179e0c581850bb5 0x17ce0c281891aad 0x14722c8c59102a9 0x1acc08d8dc1196a)) (q (w 0xf74208477589b6 0x38c61248e798de 0x1dd42e184db1e66 0x543c287730812) (w 0x1df400d85e3003e 0x4f400d801f002a 0x2c6427487d0922f 0x7c00d878509b6))))) (q (q (q (q (w 0x26f43c3492b802a 0x6c00a801f0d66 0x7c1f78c4c928f 0x1f424acc01b002a) (w 0x7d42c1837102ce 0x1b244ac851708aa 0x24ac07189470af6 0x1f143f38d950652)) (q (w 0x1dcc26d877d122e 0x6c00f80150f0a 0x2c6469187d083eb 0x1f9c799832901c6) (w 0x1dcc26d87750f0e 0x113c00d801f002a 0x62c0c281f50faa 0x1e143b9813d0bc6))) (q (q (w 0x6c00a801f0efa 0x7d46ab87b083eb 0x7c0c281890ee6 0x217a0c4c01b002a) (w 0xc7c00a801f0036 0x16443c28b17067a 0x7d600d801f002a 0x177a19ec6510bbd)) (q (w 0x15ee0c581850c8a 0x1f5619480ef16e1 0x1df409e82330ed5 0x6c00a87570f0e) (w 0x54799476b803e 0x271a42fc01f0036 0x1efc5f08715039a 0x2f9417949178fbe)))) (q (q (q (w 0x1c8c38781a3039a 0x68e3ef87bf0e6e 0x8ec0d186c700f1 0xd3c6808db106e2) (w 0x245c4f3876b03e2 0x31ac42f80e901e2 0x6243be813d0566 0x16440fa87570f0e)) (q (w 0x7c00d801502aa 0x17e074805e80f3 0x113a09ec4d509d9 0x1f9a0aac18b030a) (w 0x34ac3e64189995a 0x1f4468f80ea8347 0x3ae03c87e70052 0x1f4420284891a69))) (q (q (w 0x3ac2b185750a32 0x14c03c801b0812 0x39a417887ad0206 0x178c03c81a306ba) (w 0xe2410941f58566 0x1eb408180951266 0x61c0c28e6905e2 0x1f141ae82b300f2)) (q (w 0x1f4401487e68713 0x39a43d680eb0aea 0x7d403c838906ba 0xd7473440eb8346) (w 0x1e435681888347 0x7c00d80150f0e 0x1e1c58b896c8313 0x7c075818910ee)))))) (q (q (q (q (q (w 0x1f9a075c01b002a 0x1e407581898772 0x62c0c28a6c81d7 0x1ad458b878483eb) (w 0x113e07587968713 0x17aa2c8c1610b39 0x113a2f6c5ed18d2 0x113e00f801b002a)) (q (w 0x1d5e2c0854f0b61 0x1dae2aa854f08a9 0x1a2c29f89910b8d 0x1f462b188368f7f) (w 0x357a3efc5831abd 0x132c6f548378b02 0x3ec27f485f8e0a 0x45421c83a6922f))) (q (q (w 0x1a8434a851b1abe 0x3cc07c87848873 0x44c08b87849257 0x21c03d8784928f) (w 0x204044878492b3 0x35445fc84fe92db 0x80e10184ea92eb 0x36d24bfc3fb090d)) (q (w 0x926113824904aa 0x17624c0c0451e25 0x2c2c4c0498f8c8e 0x8e24c8c0fb006e) (w 0xbea4d2c2eb058a 0x124470549ab8c3a 0x136c41e851d0a56 0x125c28c49ad8d5e)))) (q (q (q (w 0x18c62749af8926 0x1abc1fd8a8880c7 0x26de2aa8e589367 0x31624dfc5bf1549) (w 0x1bfc6bd49d189be 0x13b41d48ec493ab 0x160440644ef89de 0x28061fa871c93b3)) (q (w 0x37e248bc3c5122d 0x3541d14a038c46 0x16ac4e14a098082 0x256a4e1cd0309fe) (w 0x3a1441d8a0d861a 0x5d44298a119d1e 0xdb250bc58d1d1e 0xd3c194828d02d2))) (q (q (w 0x2abc4ea88c086db 0x1af435488c9038e 0x22343d4836d1212 0x3424041807b100a) (w 0x2b0c07a89530f06 0x3a3c50b8133025e 0x63a1b6c58d09ca 0x22ac1b68a178206)) (q (w 0x254c2c6890912ae 0x3dc250ece8f09ca 0x254c50e8a258652 0x201250ece8f09ca) (w 0x2b1c66488c91cd2 0xd3c747858d061a 0x20ec2c68a0c947f 0x22aa506ce8f147e))))) (q (q (q (q (w 0x4d42d5896b1422 0x1af43148df51a12 0x28344a988210b1a 0x244a314c4e51d1e) (w 0x376c1e98a630b56 0x1a646a884fd15be 0x208454286290d2e 0x13947478a0d12a6)) (q (w 0x208418689e08c53 0x3a3c314858d141a 0x36c4ba8d568c53 0x32fc09a83a1084e) (w 0x13f456f85ab025e 0x32f42d585029227 0xe945198d57197e 0x16ae48986a509be))) (q (q (w 0x16ac4c887c31385 0xb8c0c788208b57 0x379c081842712ea 0x1a6450e836d09fe) (w 0x1af4455883b0d2e 0x24244ab895b1ab6 0x1634747862910a6 0x109e0b18d5886db)) (q (w 0x1472314c64f1cc5 0xfbc00b4909822a 0xf246ae491393ca 0x26462a78a2c92a7) (w 0xd9a4e1c27d0165 0x5cc5be49e5861e 0x46408a87c0941b 0x203c6dc88209423)))) (q (q (q (w 0x28fe0608820943b 0x3c76d8cd31041 0x199c50e8409147e 0x3b3a50ec8210a0a) (w 0x32bc41044c38986 0x287650e88130d56 0x28b214fc29f0ced 0x18f455d8e391cb2)) (q (w 0x218625a8860947f 0x29062d885b70b02 0x2642526c8f31041 0x26465208abb136e) (w 0x14022dec4010b79 0x221c1c64a418572 0x293e3808ac6910f 0x327a528ca1d103d))) (q (q (w 0x22f47644a53897a 0x191c75a4a558536 0x39342f08d5f1a82 0x3d450881b70f82) (w 0x136c27f817d01f6 0x20544c1899094c7 0x146c29a86a69323 0x1a9a06ac0d101aa)) (q (w 0x13fc29789ad01b6 0x1abc26d80d509fa 0x1abc4bf40d58b7e 0x14be323863881b7) (w 0x390c508497f9c16 0x1004508851c935b 0x13fa535c6af0f82 0x136c07a80d51c16))))))) (q (q (q (q (q (q (w 0x38ec79387c101ab 0x181c06d85bf0f62 0x354621845094db 0x1ec41e78e0b1422) (w 0x298a06ac6af09b6 0x35430386390c92 0x35630380db14da 0x2022531c5c31209)) (q (w 0x1e3c05f8171177a 0x71c0c681fd00ea 0x201c3a385db1dba 0x10e452583d900c2) (w 0x1ec471985191b82 0x298c3f480d51032 0xf0c40783cf1422 0xc7c59a880880c3))) (q (q (w 0x1b843ca86fb017f 0x20543a3c1611042 0x1842c085350a56 0x18670583c314c6) (w 0x385424587d30a31 0x26bc34a85db15ea 0x11345088a631a82 0xf3c06a84db00c2)) (q (w 0x3282030c3c30792 0x24142ed867d041a 0x26bc60f84890f82 0x146421c80610b86) (w 0x1b8221cc3cf1422 0x3cdc3648815014a 0x167c6fe42db85b6 0x136c35987751ad6)))) (q (q (q (w 0xd3c16d88208a6b 0x18429a88071c16 0x208216dc0d50786 0x18416d880905f6) (w 0xb6e2e189050786 0x19f4404828113f1 0xd74410890505f6 0x160c2458807102a)) (q (w 0x35044d784390d66 0x170c26d8a1105b6 0x18603083c3079e 0x28fa16dc49b1385) (w 0xbee47985a70b52 0x205429f849f0b21 0x1acc65342fb85f6 0x126e24f859c8873))) (q (q (w 0x1a3c26a850105e5 0x167e35783e08a6b 0x294417dc2fb1041 0x19ec37d88208b4f) (w 0x87433481bd04aa 0x4cc0bc82a915fa 0xd742648ea70fd2 0x108c3e08a2d0b02)) (q (w 0x201c07a83bd084a 0x122c35984fd09f6 0x146428e88190ac6 0x37c72189ad124a) (w 0x25459e84db0b4e 0xea467085c684ab 0x116c23f853f09f6 0x136c0b0859b0b2e))))) (q (q (q (q (w 0x208447988171016 0x190c32e8ab68847 0x171c2e582431756 0x204474d8814884b) (w 0x117c22c83b50b26 0x208450e881f11e6 0x189c6e1445f8752 0x3a9c6fb8e948cbb)) (q (w 0x1d0c3bc865d0fd2 0x206c405849f08fe 0x1bb436286ef146a 0xaa4404465d86ba) (w 0x90411d8cf51b62 0x20647538a9d0fd2 0x197440a81391402 0x1a1440e880b1446))) (q (q (w 0x1bbc32b86ed0d8a 0x207c41088f306ba 0x9061d485c3143a 0x1bbc74d84231029) (w 0xd7437686c50d0a 0x208450e881f11e6 0x270e75387e8935b 0x2804531c6271032)) (q (w 0x4e431f84c50cf2 0x90432e85c9102a 0xea44d688111446 0x1bbc32b86ed0d0a) (w 0x207c41088f306ba 0x202c21285c3143a 0x1a14377881d1036 0x9061ae86ed0d8a)))) (q (q (q (w 0x164c40a85571319 0x171c31f845d08c6 0x9043b3845f1022 0x1a14361882111ba) (w 0x2022120c35d0dda 0x38e418f833311ae 0x1b0c61a8ad705f6 0x207c3d8835d0dda)) (q (w 0x11764108645143a 0x19fc231c2811911 0x1b0c32b8c3505f6 0x20241aa86ed0dde) (w 0x207c22e88070e0e 0xbee4108645143a 0x28aa22ecbc318d9 0xdd232ec6fb117a))) (q (q (w 0x4e431e416f82de 0x287440f88f3102a 0x201c1a7816e8ecf 0xefc106843282df) (w 0x28b2106c4bd1b9a 0x20763d8891313d2 0x24cc40e89d902f1 0xaac30d86b3041a)) (q (w 0x83650880950552 0x23cc61a851f1c71 0x205240eca1d103e 0x2024106881d02de) (w 0xaa4508878f0d96 0x1ec472582ab186e 0x191450e881f11e6 0xd144fc416f8502)))))) (q (q (q (q (q (w 0x6fc0e388071a6e 0x20741ec88150bde 0x287440f88f30a3a 0x21ec4ee8814841b) (w 0x23cc3f4820d1422 0x2952106ca1d103e 0x2e5479b481d8df6 0x287440f88f301be)) (q (w 0x16fc106881881bf 0x1a6c35186a10b72 0x19140b78edd0d2a 0x207440482810c36) (w 0x5b440a416f8f62 0x28e2106c16f087e 0x2054106887b8aea 0x37c408816f087e))) (q (q (w 0x83632b85ec81bf 0x3bbc51685a71e15 0x1bec32e8a530d06 0x186c0b780df1012) (w 0x23ca06fc7b10c8a 0x5be50e881f0052 0x10ba499c3d90bd5 0x11bc77949ad97d2)) (q (w 0x32ca289c5130856 0x38e42d649f98116 0x294e40a8139098a 0x13ec4898e831335) (w 0x1ec440884db1b2a 0x287440f88f307ee 0x165c408853f12d6 0x108c408499b9472)))) (q (q (q (w 0x16ec50e881f1472 0x243c29188171032 0xf642c681650b0e 0x205c1fa881907de) (w 0x23cc2b1878f01be 0x1b8a52aca1d103e 0x192c0b780bf817e 0x38e42db891302b6)) (q (w 0x205409c8767098a 0x23cc1f787b114aa 0x266a52aca1d103e 0x295452981650aea) (w 0x287440f88f307de 0x3d8c403499b8f1e 0x1a0431387e9038e 0x13243d886fb055a))) (q (q (w 0x195c2dd85ef1336 0xf6406f8817121e 0x207c47983f51032 0x7cc4ee4a55943a) (w 0x16ec2f7863f0b92 0x37c40b83ef14a6 0x23cc1fa881907b2 0x207c52a88090fd2)) (q (w 0x138421c41f3943a 0x29b650e881f11e6 0x14fc0ad87650b39 0x26c40884770192) (w 0x29b448984571b2a 0x108420e8e250f82 0x201c74581f30cfa 0x206c40587e9177a))))) (q (q (q (q (w 0x2d41fb84090f62 0x195c32c899b0992 0x205c1f78a53121e 0xfd440c83d901be) (w 0x202450e881f11e6 0x11d410b409b94aa 0x189c15580930cfa 0x17bc32b81bf0136)) (q (w 0x20642dd83d9121e 0x287440f88f307ea 0x266c26480df102e 0x189c5b682168137) (w 0x2ab205ac0930556 0xea42dd80b5037e 0x205c31380930866 0xfd440c83d901be))) (q (q (w 0x207c479899b0992 0x118c4044093943a 0x38e4489885f0986 0x1ec440a81390ece) (w 0x207c479899b07de 0x3a2c40440b5943a 0x243a0f9c99b055a 0x37c40b86810cae)) (q (w 0x23cc1fa881907b2 0x266c2648a1d103e 0x2a72210c0b503e6 0x244c0c8845f0a46) (w 0x18fc3258bc5179a 0x17ac5ef86570cfa 0x7cc21086fb1012 0xf643d8880b016a)))) (q (q (q (w 0x23cc1fa88190b76 0x37c40b8a1d103e 0x26c2b1899b0992 0x27b205ac0930fd2) (w 0x2774408845b1c12 0x244c2918f6f02ce 0x10243d8881b1016 0x158c5ef80b5083a)) (q (w 0x17ac32c865b0136 0x16ec1ec86fb1012 0xfd440c80df102e 0x1cf450e881f11e6) (w 0x2a7205ac58d0136 0x117c0c8852306b2 0x192c5e685c91226 0x243c32b867f0c7e))) (q (q (w 0x16ec1ec87b11016 0x207c47983f51032 0x132406f8817143a 0x1fa404d85631336) (w 0x24e05a81f30126 0x2fa04dcc751669 0x244c42f815b0c96 0x4e43b38e390b6e)) (q (w 0x266c2648093102a 0x207c47987b107de 0x156405f4093943a 0x28fc0ad864b02de) (w 0x207c47988150272 0x83433f40b5943a 0x322455882810eaa 0x2f454140bf966a))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c5e6849d0752 0x2fc213863f0cd6 0x16ec404834106aa 0x18443f4881902ea) (w 0xffc2ab84c70c4e 0x2d451684790b06 0x205c20485051036 0x13143b3809301be)) (q (w 0x205409c8a3f02b6 0x2d650e881f11e6 0x201c359811b0a65 0x24c40b88f30482) (w 0x207c06f80b50b1a 0x2f605a8575143a 0x315205fc5750169 0x145c50886af14c6))) (q (q (w 0x12cc049835d0a32 0x287440f88f3017a 0x10e440340bf817e 0x287440f88f3017e) (w 0x23cc35987e4817f 0x5be05e8a1d103e 0x1fa43138255098d 0x110c04988191d4e)) (q (w 0x201c1ae85630966 0x2f405f80df02de 0x2fe50e881f11e6 0x1abc308848f1375) (w 0x23cc28287b1017e 0x12cc50e881f0812 0x33845e640bf817a 0x27e421583a91702)))) (q (q (q (w 0x204440c85bb0412 0x1a8427184db0a76 0x12cc05f8697099e 0x24c05a80bd08f2) (w 0x1ec440580df102e 0x24e50e881f11e6 0x33ac398820919bd 0x2f65ef8ba0816b)) (q (w 0x36a05fc3ab1475 0x128451a40db8c0e 0x203c4058bab0ae2 0x1f2c2c840df8126) (w 0x171c12180df0a8e 0x24c4078b8119d6 0x5be13586ec81bf 0x128437484830821))) (q (q (w 0x1a2c6b241f38ae2 0x203c40b8a2301be 0x5842b440df8126 0x239c2e582431756) (w 0x115c40c85bb179a 0x3d41d483d314d6 0x3cdc27e84fb1a06 0x202c06f881109b6)) (q (w 0x23cc40b8093101e 0x26a104ca1d103e 0x2024516815b0c96 0xa471c863d147e) (w 0x23cc10488150272 0xfb204dca1d103e 0x8262088419009a 0x8362b884a10b25))))) (q (q (q (q (w 0x9062df860d1c75 0xc0a12ac4011a29 0x9ae35982c7023a 0x8de1568705046d) (w 0x2c8a20ec0931041 0x14fc551442181f6 0x3a74681881508bf 0x123e50884db1042)) (q (w 0x18440c861d1385 0x117c21184fb01aa 0x1b1434286ef09b6 0x186403835d0dda) (w 0x3a6c17d8c671319 0x205409c8e9d0aae 0x2084361809300c2 0x186403835d0dda))) (q (q (w 0x3562ad8a910135 0x26a211c56300c1 0x205409c85571926 0x202438289908b97) (w 0x155c36f45eb902a 0x235c410831f0272 0x1842ba88150bd6 0x201c211851b0d26)) (q (w 0x172a030c48f09b6 0x28b432286c90e8e 0x24c79b80d50136 0x1acc6a0882109b6) (w 0x18624784db00c2 0x294206ac6af0a35 0x3a0c29e406180c2 0x12842b9442389f6)))) (q (q (q (w 0x114e1a78452891f 0x26b22b9c9fd0ced 0x11f22e5cb8507ea 0xa2c1b9447d88f6) (w 0x1dca145c0bd0656 0x2dfa1b9c1170226 0x142628785090d16 0x17ae44e80031155)) (q (w 0x19ae35883f90445 0x6cc2ed82591451 0x6cc68d860b0b7e 0xc3c5db47478b7e) (w 0x1d5406e8b008eab 0x34458040d781ae 0x1a9c18a8319176e 0xafc2df86b101ae))) (q (q (w 0xb9407b874681af 0x8e40d985db04b2 0x4c15f85bf03c6 0x3aba06ec0d7003e) (w 0xc5635880dd057e 0x6cc2ed825905c9 0x1d1c57c82388e8f 0x35c06e85fd062a)) (q (w 0xafc2df86b1003e 0x3adc5898af681af 0x6144a240dd836a 0xe823aac7e7062b) (w 0x17740218b130cd6 0xafc2df81b30e8e 0x2a6c552474781ae 0xafc2df86b103ce)))))) (q (q (q (q (q (w 0x1dcc00187848ecb 0x16fc06e80d70eca 0x5541f240dd857e 0x382c4c7801c87cb) (w 0xc1c18c86a709ba 0xafc2fc840300ca 0x16fc6048ccd0472 0x198435880dd07ca)) (q (w 0x177452383a080cb 0x6d432287828633 0x19430081e70632 0x3741f285bf01ae) (w 0xc645f485d90d62 0x16fc032860103ce 0x1ac406e83e501ae 0xe8c0da831880cb))) (q (q (w 0x16fc2fe85fb03ce 0x1ac406e83e501ae 0x176433684288807 0x19ac75b83c30746) (w 0x3741f2840300ca 0x19606b85bf0d62 0x35c18c8be915d1 0x34ea06ec5bf00ca)) (q (w 0x37411a83150d9e 0xafc03284db0d4e 0x88a06ec6b10b7e 0x5a111c6b10802) (w 0x8d61d083cd0cc2 0x1a9c36187d10dd1 0x8d42ee81b5074a 0x195c3a38239139a)))) (q (q (q (w 0x18042fd88e503c6 0x37406b82bf0d62 0x8d62df80650446 0xf3400b89cd1dbd) (w 0x1d1c1d181b50bba 0x37406b82bf0d62 0x8d41fd85bf0446 0x7d46bb40d780ca)) (q (w 0xfd406b8015030a 0x19411180dd046a 0x138450540658b7e 0x5c1e6833c81af) (w 0xf342ef40dd836a 0x181c03241f5836a 0x88e08b8af280cb 0x1fd411ac0030fed))) (q (q (w 0xc6670585d8862b 0xcf644d80031151 0x112a1f2c3af13fd 0x229a201c0f501f6) (w 0x184421745f9858a 0x10ca300c3a30742 0x2512335c3bd097a 0x1b3e322863916a6)) (q (w 0x10f621e878d12a9 0x176a3a3c6891389 0x62c0c286450c36 0xbc413382f28317) (w 0x3524202851c84cf 0x2d723adc75b0d66 0x46c4a347658aae 0x1f960c28a088ecf))))) (q (q (q (q (w 0x34ca42fcbf51a2d 0x2fd413048a78dea 0x121e303848684c3 0x242241bc4e1106d) (w 0x1bec51548e589c6 0x243e37d8ed09213 0x8824a3c1871eb5 0x1a4c7704221822e)) (q (w 0xcce37d8332931f 0x1c924c8c01b1951 0x11543a647258df2 0x80e1d7820288ab) (w 0x9ba066c39b0199 0x1a74289426f9e2e 0xe761ce85348737 0x144e4168db11089))) (q (q (w 0x14d6382817519f1 0x19f42fe826d00cd 0x14d4295894280cf 0x12d424e467d82ea) (w 0x30a41df84548e9b 0xefe2f18a0101b6 0xe8c1d2877b0f0d 0x12fc25a8bee8ef7)) (q (w 0x26b600188929337 0x129c68949bb9142 0x219e43388429387 0x1ef24e6cbbf03f5) (w 0x24824f6c1150232 0x182e35785bf0c16 0x19a490c6f919e1 0x17ec0da81af0836)))) (q (q (q (w 0x18e466885bf0d5e 0x18646b849fd8c0e 0xc00288949403 0x282e35988329413) (w 0x369428b84bb0809 0x1a7434984430b5a 0x201400287f49423 0x28b60718d8e9457)) (q (w 0x236a51dc1731825 0x22ac55f895b164a 0x236e1b6889d12ae 0x1ea2528c31f06e1) (w 0xc3446d4a539a22 0x37542f5430d8b1a 0x2540938d091bea 0x6b4184821291b7))) (q (q (w 0x29540df82f494ab 0x2956429883b069a 0x2012531c31f11ad 0x22ac08d8a551a22) (w 0x1ea40ad81030006 0x4d40ba885302e6 0x2340d44a5581f2 0x3e407987828353)) (q (w 0xe6622c839894d7 0x1c42536c1b10439 0x31ac1f34a71963a 0x25ce045897287cf) (w 0x2d3453bc1130bc9 0xac403f4a7b9076 0x227446b8a79063e 0x29ec4298a798006))))))) (q (q (q (q (q (q (w 0x84446d8de694fb 0x29f6001889d14fa 0x28cc1898a690471 0x137c161871912ba) (w 0x299c4b887828e33 0x29e441d82bf169a 0x29f43f388530e32 0x8424b8c003113a)) (q (w 0x227453e89711a86 0x198c46449718006 0x223413f8b2511c6 0x164041805505fa) (w 0x34bc04b4a678ade 0xe0c1bd8a670f06 0x21c417083b31526 0x350c45b8003113a))) (q (q (w 0xece09781710262 0x14fc0418e130b29 0xb0c21089110f06 0x5c42b783b30d4a) (w 0x2274097813102b6 0xece6a188b70006 0x164c1d4853f09f5 0x25c41d94a678832)) (q (w 0x29e6695883a8767 0x34ac2f24a7d976e 0x22744b887ab1206 0x18442034a858006) (w 0x31ec27a85029513 0xcdc54286a505c6 0xecc2b7812714fa 0x22dc001889d12e2)))) (q (q (q (w 0x24ec48844f582ea 0x13d4709850b099e 0x5d40b888b70ade 0x40c001889d02b6) (w 0x127c6a944f58766 0x31249dc29914ce 0x153c70584b70152 0x24ec46f88c88153)) (q (w 0x175c05488b70ade 0xa644ba83a9007e 0x25c3d984df13a2 0x21c41718aab0f06) (w 0xecc28287e70242 0x2a4c65f888d12e2 0xc44e8e5b066e 0xfe27a813500d6))) (q (q (w 0x2a621086a51555 0x1e0a090ca771075 0xfc3d58c8b197e 0x25c4001889d09ea) (w 0x396c5318120807f 0xcde001889d025e 0x12de4f3863b1279 0x21e043807b0f05)) (q (w 0x1e0a27ac3f51cbd 0x24423d9c119022a 0x331a438c4dd0a9e 0x140c45583cb12e2) (w 0x155439989531a76 0xcdc429473381fa 0x2a43d988ab007e 0x2a607e812f026a))))) (q (q (q (q (w 0x5d40b98a5310a5 0xcde45b88050152 0x5740ba8b3510a5 0x237e18f8a3b0f52) (w 0x237c09788db0269 0x2ba42c18c1f1a0e 0x2c6c19b89711156 0x3f445b88710e66)) (q (w 0x34fc3d58972866f 0x5e2399c0fd0262 0x1f9c1b48719010e 0x4c405483370b1a) (w 0x14ac525471981fa 0x136c01c8bff012e 0xecc4558d3b15d2 0x2a419b858d02e2))) (q (q (w 0x214a1d9c0fd0262 0xece39983b30e32 0x3f46fa8d090261 0x30a1d9c7330766) (w 0x214c0598467142a 0xfc0bc8a690a5a 0xc7c59589810f6e 0x2da44558d5717d2)) (q (w 0xafc08981171542 0x20ec53d81210236 0x56c19b858d01fa 0x30e05483b3024e) (w 0x2ba408c831f1a0d 0x3f45ad88ab06e2 0x56c429834d066e 0x30e06180a90766)))) (q (q (q (w 0x14fc1e28e130b39 0x22ac69d8ae90f66 0x3f40618171007e 0x2a41d9815b066e) (w 0x108401b87c2807f 0x3cc72740a981fa 0xdda061c2bf01f2 0x227219bc31f02b6)) (q (w 0x15d4429803f18fe 0xbc415d85008767 0x235c15e832305ea 0xd3443c88cf100a) (w 0x15d463f452d82be 0x22c52a8719916e 0x227400188ab0f66 0x19bc38f4733807e))) (q (q (w 0x189c72a8c55043a 0x19bc1fa8e548cdf 0x1ecc0d68ae50c4e 0x22ac69f811b0232) (w 0x25401f889d0006 0x152424f85928cdf 0x2cfc31388b70862 0xfdc28c8563012a)) (q (w 0x3e43d980f30f06 0xfc44e80031156 0x2ccc684466f8cde 0x21ec45b471f8262) (w 0x1ecc0938a550f6f 0xc455815b0e3e 0x342238fc03f113a 0x22ac38f81351baa)))))) (q (q (q (q (q (w 0x1c7e01f889d0006 0xfc438cad31139 0x237e43d889c91b7 0xc8c2e6854d1765) (w 0x235c10189db050a 0x8140ad826b1076 0x4c409788530f52 0x236c45b8d431476)) (q (w 0x1ecc3c188c11652 0x1c7c0c681ad035e 0x19bc44680031156 0x4c2102c03f113a) (w 0x22ac10281190102 0x81601f889d0006 0x167470981710765 0x22742a4866f02b6))) (q (q (w 0x15fc4ef4285807e 0x13b41d583b111ba 0x38c467835509e6 0x2274337888d008e) (w 0x3e40798783007e 0x22dc0ba8853040a 0x2ac446b43b3850a 0x10e43a2865b1076)) (q (w 0x9542b1857f1192 0x1a1c26788dd0dd6 0x17361aa8879119e 0x158c517861d0431) (w 0x6bc12088c90516 0xd542e686771182 0x22ac3d980e310f2 0x22340ad8d090006)))) (q (q (q (w 0x3e407987830cde 0x5cc3d4817510a6 0x15142a68285116e 0xfc44e82050766) (w 0x134c26a88fe8483 0x34241208132850b 0x81407c80f30f66 0xfc44e80031156)) (q (w 0x13cc14284ec840b 0x1bc424184168483 0x9041ae86870946 0x20ec2b187a909da) (w 0x36f4525808701c6 0x2234099812f00d6 0x4640238019119e 0xfc44e80031156))) (q (q (w 0xa2e08c8d96850b 0xece1ee8aef1191 0xfb2241c2bf1361 0x1c9c3a983ed9112) (w 0xec41d989f30eba 0x3a6420b8b29075e 0x233c2a085471c26 0x223400188ab10f2)) (q (w 0xec41f643b38f52 0xec65788417075e 0x127c2db84270f31 0x1c8c3a983b087db) (w 0x5240ac43b18eba 0x105c1d884850176 0x15342a2815d07da 0x22dc525856306ba))))) (q (q (q (q (w 0x1ea4241883b0766 0x1ac043805b00b2 0x2234142853f0266 0xb2443c88cf0516) (w 0x11c00c8205100a 0x227400188ab0232 0x2ef44644087807e 0x28e23580a28177)) (q (w 0x249435783f50f01 0x6fc0e386571192 0x2ea0a4ce950dde 0x158c28c83d907ea) (w 0xc45587330292 0xfc44e8205100a 0x191c0fa40bb869e 0x4b40358a1f1182))) (q (q (w 0x203407c86a11636 0x1abc41e83fb0a36 0x14641ec8bbd1192 0x201400188ab0fce) (w 0x52601f889d040a 0x1ac50f86071181 0x17f42df88c082b3 0x1abc32b8159143e)) (q (w 0x56603580031156 0xf6430286a10a39 0x2324357812d02b2 0x1bbc0df81c70cae) (w 0x22ac0a485631d2a 0x20140438a6b0006 0xd3c01f889d040a 0x10f205dc0bb111a)))) (q (q (q (w 0x5b42b88341057a 0x94296414998fe 0x22ac05d81030f66 0xfc44e82050006) (w 0x1c5c3a488c08177 0xaec0e28af711fe 0xbd4158868d0d1e 0xd742bf857905e2)) (q (w 0x1ecc4b98025111a 0x350c09a8dd50206 0x21e44678575116e 0x21c53580031156) (w 0xfc44e8205100a 0x23c205dc0bb10a6 0x4bc081815986ba 0x2ee0438a6b0176))) (q (q (w 0x29ac05d8c991075 0x227400188ab010e 0x384c2cd4087807e 0xc345f688b68177) (w 0x22dc043815b0a92 0xfc44e88d3061a 0x1ea40b9871883eb 0x20140ad89db051a)) (q (w 0x214c01f889d010e 0xd342134205840a 0x8140ba87b6850b 0xfc44e808702b6) (w 0x21e6c589e2807f 0x2702102c1dd0aed 0x18447942bd82e2 0x287440f83b19042)))))))) (q (q (q (q (q (q (w 0xfb652482f08767 0x39e21e5c3cb0a05 0xa9c0b5441795f2 0xa9e0468c4682d7) (w 0x108221ec16717d9 0x160c6b0446b899e 0x26a251c3fb090b 0x23cc2518e391e1a)) (q (w 0x20840f88a1d103e 0x5b42b444a3902a 0x2084049880f0292 0x526408880b1036) (w 0x3d8c410452d8946 0x15d451a84ab0f1e 0x14b4404841d101e 0xec425187b11022))) (q (q (w 0x4c2251ca1d103e 0x10043e080891a16 0x1ac408d87af04de 0x128c3f481dd1a9e) (w 0x9be50e881f149a 0xda4543811b081d 0x83c157440f8d66 0x19fc2ec85df1c6e)) (q (w 0xea4511890515ae 0x38e44d784eb1432 0x203c3eb85ad0a7e 0x1a8441080930272) (w 0x146c430869d099e 0x1acc1b4811b13b2 0x26a107c40f0b1a 0x1634410813905f6)))) (q (q (q (w 0x83c04dc5830ac6 0x381411e80bc8273 0x2e0c405835513ba 0x107440781671386) (w 0x4e440a826f1032 0x199c09c88150aea 0x1be441040bd89ca 0x2f41d888108273)) (q (w 0x203a05eca1d103e 0x20842ba80931a3e 0x20243d88f62841f 0x83c3c78821017a) (w 0x41e37d8106841f 0x29b2137ce310871 0x1c1c410408d811a 0x2f4404820f102a))) (q (q (w 0xd742ba8ea6817b 0x37c4a784951032 0x2f43f48811100e 0x195c5c8420f8df6) (w 0x169c322881d0cfe 0x1ec437d820f01be 0x208405e8811100e 0x5243f4420f902a)) (q (w 0xecc40a820f1012 0x37e06f88208293 0x1902107cba31029 0x83c05f87350ee2) (w 0x202c40d80df0b86 0x1074407820d1022 0x37e40a806116ea 0x83e0658bc311fd))))) (q (q (q (q (w 0xbc40e682bb11fd 0x17642dc820f05ea 0x24141d4861d0f4a 0x286427684eb102e) (w 0x52405e88071036 0x9c4ef41499022 0x9e2088415094e 0xf642f48aef1031)) (q (w 0xf940138817037e 0x1bac02788ff0482 0x1a1c26a82ef05e2 0x204440d81490d1e) (w 0x2dd420e880f041a 0x2f4403881500c2 0xd74403402781be 0x20442a48027017a))) (q (q (w 0x207a013c81500c2 0x9e0138a1d149a 0x19fc639863f07c9 0x24c40780270df2) (w 0x40c6f740939042 0x38e40498657135e 0x36443085ad0a7e 0x276c14088210df2)) (q (w 0x2f4403834f004e 0x202404d80611022 0x207c526802702b6 0x1be451f4061943a) (w 0x9c50e881f11e6 0x18603080939042 0x26c3c781390fad 0x204c05e8807050a)))) (q (q (q (w 0x1fa401388110006 0x207c40480610762 0x306c17a4061943a 0x26e1a781c7177a) (w 0x1841b489830125 0x2aa2013c0270b1a 0x2374374832d08fe 0x1a1c2698459137a)) (q (w 0x164c0778a0f09e6 0x28c444f40618a92 0x2d9c05180c68127 0x223a051c2270532) (w 0x227c0b080fd10f6 0x2f42e9803e817b 0x207454c89c8817b 0xce40bf8825018f))) (q (q (w 0xce406340d982ea 0x362c1ca40c78552 0xce406380d9113e 0x2dca06fc7cd0df6) (w 0x14fc06f4139929e 0x37e19c86fb0272 0x37c1088a39111d 0x227c1ca815b0aea)) (q (w 0xce437d80d9018e 0x1be44ca40df8f9a 0x166c11e83848293 0x2ea45ba835908b6) (w 0x59c1ba8b35171e 0x7044e6417f86aa 0x83e19986dc8383 0x223a14cc81d087d)))))) (q (q (q (w 0x26f417dc0ef1ea6 0xcce383882d063e 0x1b3c1a28e691145 0xa6469489210722) (w 0x20b43e68645103a 0x38a214cc3330e0e 0x1fdc14c88a105f6 0x2504383882d0566)) (q (w 0x156460542998666 0xce401342fb8aa2 0x71c3a386ea8667 0x1f7c00e4385869e) (w 0x181c6664391906e 0x144d643b18b7e 0x103e37c899e8767 0x21fa20ec6971621))) (q (q (w 0xf2a21cc88b000a 0x46412a43cb8aaa 0xaee15d8a4084ab 0x223222cc2bf1aad) (w 0x1f747a6447f9ba2 0x27da251ce530502 0xc7c1c6851b868a 0x71c72982811e9a)) (q (w 0x3ab4446452d8fe6 0x293c442852d004e 0x1b0430c88830c4a 0x31f423f88290e02) (w 0x8ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,139102516093015),(3,1491011),(5,532540),(6,8560329696078257004680),(7,9335079439123485098071),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,1474612),(20,139103322169537),(21,9335065928322455109672),(25,62871669684270893737582734),(31,2064565),(36,391858250309730311),(37,633901768398830479986183807017),(41,106114214813768),(47,14647097636781151133702),(48,32040113311523071429369909),(49,609136625549358428175966994583),(50,127008962437301),(51,4990062093292194452270971035762856),(59,653656521952603979257793789956),(60,1573027),(63,117110606307506),(67,9334921796641301995612),(70,8560320685028630929541),(73,1008923970584100949),(76,1062975420302393508),(77,8191322699276136931369),(81,477902587829124466117000102020),(82,103910358917182),(84,117110136184965),(87,144296673280162957671179105701973771796520),(90,2089338282686061077824832543465538),(91,46733606690866),(93,9298059812246435643424),(94,9187442425142633996374),(95,436895898602676297),(96,16980582569),(97,9076694401208408096917),(99,1139516820744970402),(102,1787980734951661572),(103,250089278182088114108220383238),(106,1040453574143393942),(107,9335160511064878801074),(108,1139534413736353954),(109,127008962699471),(110,76473007717344430653874309),(111,1139528366422401110),(117,1335399),(131,76471679389625042964070560),(132,14647106643980540108804),(134,118780872779649556926545964),(144,138548599619638),(146,1153045214095073473),(155,7933032307332180639879),(156,9445872497403912167592),(157,549473243426676786),(158,50583239294995),(161,1031441426750709908),(162,66498779216027807061704836),(163,77380034168461628520775712),(164,9335124485567065891024),(167,5192923319065969886845369855385736),(169,876631),(170,125908377215139),(171,936859236700815505),(172,6308683798),(181,102266460979345),(183,1648384540672770126),(189,60479448473622),(190,70126147137343280272277672),(191,477434893123993665),(192,76473007712841929865994260),(193,125359158239381),(196,12953346100),(197,139103590490275),(199,3691421718),(208,1153060607123661005),(209,56628540252201),(210,262474118076966323544475885574),(212,8560194570494967881861),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(224,247725470450524196),(229,463904850171019311),(231,9335016377178527531072),(232,1040449725517078711),(233,76473819180408546650243222),(242,141304223694912),(244,3691421734),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981531652230),(249,549492486155345988),(250,16912916600),(252,67),(257,454914145604149284),(258,8560329687830308921480),(260,98531217821736868141146180),(261,454896551270432809),(262,53332488609865),(263,633901773896640326773589418146),(264,1008923427472842921),(271,720658413684662407),(272,118209782218887),(273,127005875388551),(274,8412201745201760739369),(278,67627347927078),(279,127007083225174),(281,463906499438485545),(282,117659019157544),(283,1071986468787331217),(284,102266259734690),(287,819747495520755752),(288,32039928803546089866297350),(290,60477502054422),(291,9224241334949502181530),(292,1153049063392125093),(293,9445872507300859060397),(294,1035950524204638342),(295,116011228913830),(298,127008023134343),(304,1139516820879220905),(305,138000991436894),(307,88859811125191751070040070),(309,118209782268051),(311,122060220645559),(322,35737819226129),(324,1153048512093036720),(325,118210990178439),(328,32038895664264827462058000),(332,633901772974204035646817484853),(334,1548353),(335,110015976210081898895540244),(337,515041393876433066745964642444),(339,8560226111637157126277),(347,9445872497405590012092),(349,262463237633895815541051154436),(350,110513871831185),(357,1044949476249731207),(365,16040190086),(366,1076486768806142126),(373,9076667379610442629270),(381,9335065932723589333078),(382,104465886920854),(383,119860794826885),(386,1107989974220185750),(388,11878801440),(389,141304223498304),(390,16913473761),(394,117661972627496),(396,71335183677961896652873934),(397,1031424932129874068),(398,633900865099139614818897772698),(407,990909028157915284),(409,139101174472756),(411,103914653884464),(414,136353804877944),(415,864796144500637868),(416,35737282355232),(420,9335065928324065722432),(424,9445795937860856701104),(425,3726625148993387438100),(427,69520835587228885514117270),(428,770107),(437,1157564203729944616),(438,16711950549),(441,954863736451006548),(447,121502545199169),(450,495452588222111785),(452,76471310333123285599944825),(453,675614714923229234),(456,9076811512392852275335),(459,80273342496835),(460,262473514794769751731304177668),(461,5192923323600253524790751226568840),(462,2150145892881106406623418683408388),(463,99515802632276),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(470,117111478468741),(472,127008962420909),(473,1139536058171293783),(476,139101174259764),(477,9445746393866841620625),(479,1040457423105220809),(485,1013427027905249413),(488,1139537711398125655),(489,1026932878649892996),(490,1026937276696404100),(491,1026937276964839556),(493,53332421566496),(496,1108007568553976006),(498,486444291267928137),(499,144296839149656702550584573363150118862852),(500,12027664488512367419398),(501,262463238002839702564625350662),(502,391851654649405462),(511,9445746396616157946057),(513,959380530956247174),(514,1035941177416278150),(515,1035945575865442438),(517,905329640255905961),(518,29140078370836),(519,1139534415682732237),(521,138003139313814),(523,74357756485899307592335528),(525,954878033323925636),(526,7785390790851347792020),(527,7181353014),(528,117112082342021),(529,41542878107970445532528149560772698246),(530,2251609939822656830150009709674554),(531,35738288988177),(539,70126147096801536703266948),(540,9335169511666660999240),(541,69218419633349396719222920),(542,6510313537),(543,1139536614907257008),(544,15053020595190753755202),(546,923326993851793540),(548,609136020865038153478327918729),(549,932334193106534532),(551,1884323),(552,986377388634980484),(553,436884901674164241),(554,68010121102126211715899494),(556,117110270763172),(557,53332622811168),(558,463924641380319239),(559,1810529),(561,1450049),(562,1044961022799651021),(565,117107183362131),(568,1071983720276877513),(570,130303201681506),(574,56630687965263),(575,16711688264),(576,52232104517700),(577,968374537346662550),(578,1013428127551504567),(579,1108012517295775942),(583,53331616145440),(586,9335092958717722132648),(589,114905475416096),(593,633883636688333136483735478313),(598,14765695123),(603,32038969437732522441342982),(609,9445872504002122743953),(611,70126110207823587592184006),(616,8301958181607116439685),(619,414377898989232148),(628,6510092341),(631,77380587539208613629698068),(634,8560329699926614810769),(635,1139534415078727881),(640,2150098843603716459575852614696964),(643,463918594737496105),(644,88859848194340626935234600),(646,824215363167903817),(648,896268008732377110),(649,7896071254737473208368),(650,3800452665382795665449),(652,122060220711062),(653,105007051874342),(655,1013428127551529110),(656,53332018733109),(658,87970997739655),(659,633901773084934054531940548796),(660,32040260853933970167242788),(663,127008962617540),(665,9076807008792956420246),(666,123709957939393),(668,103914653884478),(669,1108012517094449353),(690,65894242622850079749456006),(691,122407650382626226256314434),(692,6510305312),(697,3984951630217771253780),(701,139103590449315),(706,15034212566),(708,1071984270166769830),(712,6510313552),(719,1040453574143418566),(720,1044958822098567304),(725,636371608423672212854582558868),(727,122607224619151),(734,1040449725718257799),(736,15436906723),(741,70126220901794977823129734),(743,905311496099233927),(745,1139547610023469237),(754,1134990129024237622),(755,129757943210147),(757,16913187028),(758,98531513046213137300832328),(760,1157564204669730870),(761,14295670947),(762,117107921231941),(763,9297771557680960929864),(764,860288146155643045),(767,125906229469331),(768,69822882403525879189782660),(769,1026937826452086931),(772,136905708331237),(773,1040457422434017446),(778,16711999657),(788,9445777913566272553133),(790,90713400713236),(795,51131653275696),(796,129757876101316),(797,32038969464754120205443078),(798,1153060607929049303),(801,200118431744044),(810,1135037413527748780),(814,9335083936125572989090),(815,1153060607593291949),(820,131407076245678),(821,1044952225297277064),(824,954843394345042007),(827,454910297112125460),(830,1153045214363459777),(840,47832917008403),(858,9334710100518767632471),(861,139104933036233),(870,9076816018191838306487),(871,9335092958719869878472),(872,139102583545977),(883,14905446628855638204448),(899,139103321989303),(900,1751936540138848260),(901,138003138920510),(902,1769950938648330244),(903,1787965337157812228),(904,1153027620096827559),(905,1751958533056086060),(906,1823994134176776196),(910,1040455222471213252),(913,3252517),(914,76473265967258962538922144),(916,626467786025566774630070681732),(918,3252519),(919,252559716987521837668862312452),(920,486445391383535689),(922,14352044320389790793794),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(926,15034212557),(928,60480052248614),(929,14499618272979467206722),(933,968374535534575763),(934,8781663611061588770958),(935,51131653275669),(938,15504023715),(939,9445746396066402181280),(940,139104932896988),(941,532377693099202665149365559446),(942,14610298737421724516418),(943,139104932864215),(944,3318097),(945,2287643990610569142309),(946,1139532216055480416),(947,100615448461398),(948,80273342496875),(949,1013431426489106595),(950,1026900988382969956),(951,900800198816596040),(953,954843394345042004),(954,8486470664937690030214),(957,7932829615108083712054),(958,864771401797632064),(959,981902380739707084),(961,138548264091780),(962,963850593599782998),(963,819735405523927094),(964,574474002033395896488501248134),(965,1040435979809554582),(966,53331481927712),(969,8781690632659889864870),(970,1153060607526346952),(971,1035908187637710950),(972,17248821312),(981,959377233696587923),(983,118210789040294),(989,1139534415213011125),(990,1008886589873487968),(991,77380587354569825738973252),(993,116010624778388),(995,74961813071866815798648852),(997,55531042119757),(999,1108010317802823878),(1000,74356870735914802328141919),(1001,8486484173537817460935),(1002,46733808115765),(1003,140752589668497),(1005,463901001544704022),(1008,463901001746030614),(1010,896314743211597958),(1016,70126110207819738898407560),(1024,539804728798110070748749037703),(1038,1139536612759576738),(1043,9445746390018014355616),(1051,1108009218089869447),(1054,8523395679379461947524),(1055,486444288650321940),(1063,67077591801911),(1066,46733271162933),(1067,103909553528885),(1069,454900949786730537),(1071,9335174003719268466836),(1073,117661972742198),(1075,117661972824128),(1076,1139528366354800704),(1077,1139547607807819828),(1078,9150634525732254580777),(1079,16711950519),(1080,16913170529),(1081,1117012568181407864),(1082,136903426236500),(1083,1116972980930379896),(1085,6510256160),(1091,77378373754336014643912866),(1100,2150098843603716500108249126813702),(1107,9335174023513430990996),(1113,9445602263833748193440),(1118,1139516821281816738),(1122,1139514621721690274),(1126,42540285907390561996504451674289750176),(1128,1153060607593504956),(1130,35738154885152),(1131,4362567735),(1132,1139533859148005463),(1134,6308913214),(1135,138552692973600),(1136,463909248217432086),(1137,463922444504735766),(1138,135254360244371),(1139,463924642991120452),(1140,887309742778802308),(1141,1116993323036344440),(1142,12483518613),(1143,67624126308374),(1146,9445872506202152935572),(1147,34088551882774),(1148,5838921781),(1149,127556302217379),(1150,1153060608197230779),(1151,262470492295739760873408970758),(1152,959382182840926341),(1153,959382182841196677),(1155,130306355789908),(1156,9335083936125573103778),(1157,1153060606586691772),(1158,1153060609405583580),(1159,1139531664957227170),(1160,120960574963893),(1161,8043748802220925706402),(1162,274854729019115366590001463342),(1163,117112082866309),(1164,64987179143083960426365063),(1165,1139534415548457120),(1166,1139536614974365892),(1167,8707894651363880632489),(1168,1139540463198052540),(1169,968378385771675798),(1170,1040449725517078678),(1171,3911146640623465406505),(1172,454892702778163205),(1173,963869836059918422),(1174,1013427028241260745),(1175,454893802491289620),(1176,103907406004244),(1177,109408789782626),(1178,67076518060087),(1179,17181909193),(1180,135802303979668),(1182,30240126828564),(1183,990909029768831124),(1184,1153027620096778400),(1185,1153045214430568608),(1186,139103724937380),(1187,9445872482559699771552),(1188,900801844728102964),(1189,16712007863),(1190,1116974629257904180),(1191,1153060608197492924),(1192,1153060608666992819),(1193,1031448024021835924),(1194,262470492037476332793191841836),(1195,17181909207),(1196,963850594338021462),(1197,17181909175),(1198,117110606307475),(1199,1153027620231151785),(1200,7933005284632488460420),(1201,1107986125593690175),(1202,9445872513898734166197),(1203,1153060609606778941),(1204,16712007895),(1205,120960709206164),(1206,963863238788849750),(1207,88255311515560969450618884),(1210,8597142120531425009812),(1211,2150190453584585897409895756611588),(1212,1044947826982305928),(1213,77378373745326065200660625),(1214,1153060607593390268),(1215,8523427206229543993549),(1216,120960574595205),(1218,954851638131720256),(1219,963858837386477632),(1220,1044941227764777096),(1221,56631627382820),(1222,1139548160517742812),(1223,76473819401112416920371362),(1224,76471679385118692879810695),(1225,77380587633839737786450082),(1227,116010759012502),(1228,6308741171),(1229,1026944424730042468),(1230,9445872513899069808828),(1232,46733808001044),(1233,105016045519015),(1234,74356059173766546995822742),(1235,131407076188334),(1236,68916815457832183499653268),(1237,9335083942723112673449),(1239,131406069620886),(1241,1040455223410835663),(1242,1107986125795016852),(1243,1153045213960839328),(1244,905329639316308104),(1245,125358688600164),(1246,32989040254996),(1247,8560329707622524969126),(1249,436895898267099168),(1250,35737819299878),(1251,35737819324454),(1252,106115355779234),(1253,557137400726875964603970633879),(1255,53332153090118),(1257,67077122302031),(1258,16711983329),(1259,35738289045521),(1260,1108009218089869462),(1261,4362469408),(1264,1153058408100176040),(1265,1139516820879065248),(1266,105016045519022),(1267,32989040255012),(1268,1044948926493933704),(1269,8781695141208258961583),(1270,1008924524165496928),(1271,9335097462319832735945),(1272,1035941177416278183),(1274,495452588020785190),(1275,34088551882790),(1276,950370033166598281),(1277,463926291520200745),(1278,589330793846625478553500041397),(1279,486444291267928132),(1280,136904567431383),(1281,139104932782281),(1282,16845094974),(1283,454892702644117542),(1284,1139537157682937943),(1285,1112515566226948150),(1286,140752589652113),(1287,53332018872373),(1288,633901168695811224612172914893),(1289,8412616123095850721344),(1291,10133889077),(1292,454914145604223049),(1293,414377898519330836),(1295,454910296508121096),(1296,8191322751502737924134),(1298,81917978796085),(1299,589329584920792349826102902918),(1300,103366375415972),(1301,756671263690883112),(1302,81917978779698),(1303,122060220457095),(1305,99517749108884),(1307,77380587552798587014054061),(1308,53332622876704),(1310,53332018872340),(1313,53332488675360),(1314,30240126844950),(1315,8560320698775009263749),(1317,122060220211335),(1319,16711999681),(1320,103908211408928),(1323,70126184003803232857030790),(1324,77379960354481335419928750),(1325,10805059644),(1326,6510329948),(1327,9445872513349582594261),(1328,1013429776953188487),(1329,12684107831),(1330,1040449725718405270),(1335,118211795779732),(1336,9445867978960340902055),(1337,8188051521),(1338,8187994177),(1340,16912924759),(1343,117108727005331),(1344,1153060604975915181),(1345,1013420430366113928),(1347,12886466733),(1348,8597146621932096512134),(1349,1108009218089869510),(1350,118210789040275),(1351,454910296507842580),(1355,68916151280401209981665300),(1357,1107994922022486151),(1358,33551491928950896100589612),(1359,1139516821281841314),(1360,125906363785349),(1361,794716),(1366,56631627399206),(1368,1819512527936528430),(1369,67627347927110),(1370,9445872500153832251552),(1372,633901773896041289189075361833),(1373,1153045214095073440),(1374,74357461319966529617059902),(1377,10738647173),(1378,2150098845719447346883892655210500),(1381,9445872497404247711892),(1382,77380587354613805667205188),(1383,14905446628856175190060),(1384,328798509677707281),(1385,794709),(1386,103366240837765),(1387,1153060609606852796),(1389,463918595878494230),(1391,117112082825397),(1392,9076843046387410395302),(1393,124807187701924),(1394,124806717800596),(1396,118211795779765),(1397,9445872500153832145056),(1398,1013430327111630998),(1399,1040457422433992870),(1400,360328106927792145),(1402,71335183677961894102401192),(1405,1107986125795221654),(1407,454917444138770437),(1409,117659959222405),(1415,1139540462862303355),(1416,9076662876011016405140),(1418,30225949719762040749342724),(1419,14429905059),(1420,1139534415078768788),(1421,138553096519884),(1422,138551150149807),(1424,74357461319984126634999870),(1426,138550679625751),(1427,1035947774888738918),(1430,139104932520105),(1431,16711950537),(1434,4362567712),(1435,35737685065760),(1437,959359089606967336),(1440,4362510368),(1441,2048766033420227578026672261546020),(1444,70125113953013925757911172),(1445,1013406682913554568),(1447,1153045213155238048),(1448,1153045214564942031),(1452,4362526773),(1455,121502545199136),(1457,16040017982),(1458,98410451886102),(1459,7047444454062500708488),(1460,103366241173637),(1461,981897982156013608),(1463,6936790978778857381956),(1466,6510305342),(1468,869299743725289634),(1469,1153045212618539184),(1472,53332421550148),(1473,53332421550112),(1474,127008023060627),(1478,463924642386993193),(1480,7382769719),(1481,7674777890300112208007),(1484,990909030104211589),(1485,981897982156210240),(1486,3691388975),(1490,8187682863),(1491,9076622340864584368191),(1493,4021795574921199894572),(1496,1040453574143393993),(1497,490934144717955118),(1499,103366375415956),(1504,1139547610292060360),(1506,59380540940324),(1507,1139516820879220884),(1509,200118431785009),(1510,59380540940356),(1511,119687567288492760521785376),(1512,1139516820879220900),(1513,141299458506806),(1515,9445795929614452129967),(1516,4021809092317285990449),(1517,876638),(1518,16616688747296235092697038377055305734),(1519,6308765755),(1521,9076798001593970114583),(1524,108312969494662),(1525,9335119979764321132676),(1527,1026940575633997924),(1529,968378385771700374),(1534,7181475908),(1535,9298167939327208341652),(1538,12064648055249806393410),(1539,14905446628855839596585),(1540,1044962122311065775),(1541,981902380337037398),(1542,968389382095954055),(1544,50583642480708),(1546,1040453574143418569),(1548,1139534415213011092),(1550,15089819494550180372486),(1551,122060220784775),(1552,139103322153105),(1553,51682885550135),(1554,8412674679794329354372),(1556,1040455223679312073),(1557,123709488226439),(1558,1153060609606516909),(1559,9445795938959898312873),(1561,262463237818372264576912883718),(1562,1139548160047980764),(1566,436900845800652817),(1568,7822068058931142991945),(1570,968391031363379333),(1572,1040453574143320214),(1573,70126110207819738898301060),(1577,1044945627757289607),(1578,1044949476249747589),(1579,9335178527112722751676),(1581,999917328266616967),(1583,1031427681043259561),(1584,963886875000152150),(1585,77380587620352029118341288),(1587,1067478469435760772),(1589,463906499438460975),(1592,16980582631),(1595,262470492148165807733977137168),(1596,905332389907341448),(1598,16711753921),(1599,53332622876737),(1602,139104932864183),(1603,130298906443812),(1604,532528),(1606,76472859994752709356159124),(1608,1139534415078654100),(1609,1153060609606852828),(1611,328789163828887559),(1613,609136020865038158979241525385),(1614,1044961021390258340),(1616,118211795378312),(1617,1107986125593673863),(1618,130298906689604),(1623,16980582646),(1627,609136020496080754009288392838),(1628,74357424376962982666748038),(1631,10738630791),(1632,16712007905),(1635,8412530547011919970436),(1636,16711950505),(1639,53332153073729),(1640,129757876101284),(1642,1108003720128938134),(1644,12819284141),(1645,118209782218888),(1647,4021795574921199894565),(1649,116560313360519),(1651,120960709206212),(1652,47832447107091),(1653,454917444139032612),(1654,1031445275242807497),(1655,69520245214845237038596230),(1657,9445795942809799827632),(1659,454914145604149268),(1660,1153045214564786336),(1661,959377234502000809),(1662,936859236700815493),(1663,1031427680908943508),(1665,120960574963845),(1666,8449631216137508806790),(1667,887312492832915590),(1670,35737819283488),(1672,4362412049),(1676,8781695141207319584934),(1678,1153045214564942025),(1679,53332622778385),(1682,53330676473909),(1683,103908211351584),(1684,1139536614907412668),(1685,712759),(1686,13221675141),(1687,125908377215123),(1688,454899300049502253),(1690,1153045214564843713),(1693,120960709206197),(1695,110512261218452),(1696,1108003719927685270),(1697,123708011364500),(1699,46733606707253),(1701,74357203052067294224728214),(1702,9076807010442827939990),(1704,117112082899092),(1706,1153051262549876912),(1711,1108007568553951367),(1713,118209647952019),(1715,122060220711047),(1716,117108055801989),(1717,1108003719927357575),(1719,53332152926230),(1722,1139538264443338916),(1725,17181909221),(1727,65894242622850078675615876),(1728,1139541011276013700),(1729,1008885487811174433),(1730,117108726890629),(1731,3800466176181140906025),(1735,35737685082132),(1736,14831853600),(1741,10133889074),(1743,110513200824455),(1746,138003609215111),(1747,4362526768),(1749,1031445275242733749),(1751,3394583752918373408805),(1752,35738154885168),(1753,16711688361),(1755,9482495749231247278216),(1756,16980582601),(1758,118209782030471),(1759,123160269398222),(1760,122060220833975),(1763,532533),(1764,1139527816666603701),(1767,12684107808),(1768,139104932602039),(1771,69521536667095274670841990),(1774,35737685082148),(1776,12684369985),(1778,792729753027379335),(1779,123708011348104),(1783,60477300727830),(1785,1139538264174731440),(1789,16980582615),(1791,141303956013140),(1793,423372453860253716),(1794,6510092348),(1795,5132058763931275166043742632820886),(1797,1031444175731146949),(1798,8412679160296561352741),(1800,792726454156722215),(1804,139103590326441),(1805,60479649800254),(1806,1040437629076996243),(1807,1008926177124515936),(1808,1008928926910283980),(1810,122060220588179),(1811,77380587570810235804811452),(1812,454892702778335252),(1813,864791188107345973),(1814,1153060608667254963),(1815,1153045214430625985),(1816,118211661512887),(1817,549710364806472495737670254724),(1819,105565801316527),(1823,8560329635047307460663),(1824,16980582583),(1825,120960574890117),(1826,8117526773515532419205),(1828,463922444504735806),(1831,74356280534697629862477956),(1832,1035927981732978822),(1835,81917307691044),(1836,1153045214430601376),(1838,9076870068535266394247),(1840,19647332235249081842548777),(1841,9445795942808457650352),(1842,1013427027099844741),(1843,1108003718115508390),(1844,463904850171043881),(1845,900820540922560584),(1846,10738622600),(1851,463901001410486280),(1852,74357424264358147099312296),(1853,118210252169382),(1854,9150404781667179208726),(1855,9335169517714511872120),(1856,9113718510239037694120),(1858,5839003703),(1859,9150661540731674001528),(1860,9150404781668521484341),(1863,139104932864213),(1864,97311141625911),(1866,51681207705638),(1867,2150190453584401461496005454520324),(1868,436889300593090577),(1869,1139534415213011140),(1870,1139534415213011077),(1871,999917327058518166),(1873,3800484189480675614761),(1874,122599707697190),(1877,486445391383273513),(1880,5192923324204937773005101417627688),(1881,5192905994554511962466671706652840),(1883,8560320698774204096645),(1884,8523265057398753345686),(1889,981897982156275784),(1891,5192923327529889717900547305373858),(1893,9335065932723052347456),(1898,128108607766600),(1899,1153051262549614759),(1900,9445795942808659026095),(1905,3800484190580187258921),(1906,512560070679870683213390626860),(1910,9445872513896586518693),(1915,761198506106298407),(1916,1139536062601142440),(1919,124807321936022),(1921,1819512527668027438),(1922,1153060608063275196),(1927,9335047913926496157736),(1931,135252212474006),(1933,727939572700690847966047551493),(1936,35738289086496),(1937,9335169515514951745656),(1938,76473819473160116897390712),(1940,1026935627428962436),(1942,8523220012051395698710),(1949,30240126918697),(1950,2150175606465544500002193808932908),(1951,10134151233),(1952,609136323133350497794323972231),(1956,123157516910679),(1958,454896551404675113),(1961,139103322153120),(1962,35737819324448),(1963,9445872497403442348194),(1964,10805059637),(1966,1153060608197550268),(1969,1139516820879065233),(1970,1153060609606910013),(1973,55528894382085),(1977,103913848496181),(1978,139103322153153),(1982,110513871986854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b619c80c70729 0x19ea0f7c27303dd 0x72a16ec68305ba 0x155449f41cb86b6) (w 0x15061f9842886b7 0x34fa2bbcd0714dd 0x19522d3c0f3022a 0x33cc04682a70352)) (q (w 0x1c1438382a90c4e 0x29c44d2408d898a 0x2de43598bf305fa 0xd0c1888e788353) (w 0x221c75942a7963a 0x5408d81a88623 0xa9a2dcc7070e0a 0x19fc3088417057e))) (q (q (w 0x1c14383838319e6 0xfd462a42a7898a 0xf842b045cd8c22 0x110c226858307fe) (w 0x12721f0c669134e 0x22ca1ffc3ef0b06 0x127600a870502ea 0xde412c83e10cfd)) (q (w 0x1c143838b7906c6 0x23321bcc6b3098a 0xf821c1c29b0706 0x1c1c33f82a7044e) (w 0x1c141c986b3098a 0xf8612c85b8854f 0x1c141bc8383054d 0x1acc18883e10d66)))) (q (q (q (w 0x23426285cd002a 0xde424e408d8e0a 0x13142e68015011a 0xa9e1528628811b) (w 0x22c2d08a8909a1 0x2341e084430022 0xd430885a086f3 0x153c7228503080e)) (q (w 0xf1400884c5002e 0xf861f8871c8707 0x14d21f8c37d19dd 0xe0c1f08011049a) (w 0x13141e28cfd078a 0xe0e382867c849b 0xe0c0ba85610b6d 0xf8638384c50e0a))) (q (q (w 0x2360468379049a 0xbf2126c58b0a69 0x4ba1bcc05900ae 0x1f9c0908d9f0806) (w 0x93438382e902ea 0x486046838307c2 0x47454689d91225 0x147c00e43838d66)) (q (w 0xf86359811f106e 0xf8417483830ef5 0x4860468121162e 0xd8c4e4864f14b1) (w 0xf86221836116f2 0x18a4327861114b1 0x1c1c0d48227054a 0x2c5c22184c50e0a))))) (q (q (q (q (w 0x47c08e84448353 0x9320d4cb170352 0x4840d484470886 0x1c1c446808d811a) (w 0x278c0ad887a8243 0x48444087c5111a 0x1f144f1888c8353 0x46c2108130849b)) (q (w 0x223407d843909b6 0x127621c888c880f 0x136c08d8e071b81 0x223421c890f0d66) (w 0x30b221cc7c506c6 0x269444686fb1322 0x1a7c163876f03c2 0x101c735830105fa))) (q (q (w 0x1acc24e44078f8a 0x93443e8439080e 0x6a6090847f0352 0x9a126c993004d) (w 0x18441f04407807e 0x389a1f0c4bd0c52 0x6e432683e11b92 0x31c5b48909071a)) (q (w 0x1bec130833917a2 0x9c15f84070772 0x13fa130c1a90242 0x6ee0dd8041008a) (w 0xee1e2803b09fd 0x96c01d81710141 0x27245bc83e10376 0x19744f1869d06c2)))) (q (q (q (w 0x2de432686dd06c6 0x12cc1a8403b8df6 0x2d8c33f40a18b0e 0xf8401d8e268377) (w 0x2de432683611392 0x98416481210df6 0x254102403b8352 0x193401d862705ba)) (q (w 0x1bec0d48b791392 0xe2201dc36306c2 0x81600f80150036 0xd8c10288bd0075) (w 0xd4601a844a8077 0x227a1c4ca091145 0x44c1f843e191b2 0x243c298813f0032))) (q (q (w 0xc444e48693048e 0xec4af89e3071a 0x318404340198df6 0x19d426383d90a1e) (w 0xf8472186e30aea 0x49c5a484470a62 0x91c09f81030236 0xa944e48e1d0f16)) (q (w 0x1bec48489e3071a 0x126c70f40878c22 0xa9c29f815b0d06 0x14ec4e481070c9a) (w 0x1b2c364898f121e 0x184435880870d36 0x1bec01d81210032 0x132405640198352)))))) (q (q (q (q (q (w 0x9fc340830700ba 0x198c0f182890d46 0x21e30886b11812 0x1bec00c829b0719) (w 0x1bec04340198076 0x38345e240878536 0x65418a40ad9142 0x2b400283b3178a)) (q (w 0x22c1c540ad8712 0xac4163891308a2 0xc7c32586d30d4e 0x1acc08d851d0b82) (w 0xc042958e2c820f 0x264408380a18142 0x1acc1378e310236 0xa6c37d89e3015a))) (q (q (w 0x282043c8bd010e 0xa6c37d826f0236 0x51c1f040a18d66 0x41e1d988a0815b) (w 0x1fdc37486890415 0xbf4083810302f6 0x15d4056865704ee 0x278c050815b07c2)) (q (w 0x6a409080870c7e 0xa6c18f803b0df6 0x21e1308019117a 0x19ec34a86a3082d) (w 0x186c322849515ea 0x98416481a9010e 0xa6c19d803b0df6 0x22f42058019117a)))) (q (q (q (w 0x6610281a90032 0x22da01dc3cd002d 0xc44f4087861a 0xfe19c803e8143) (w 0x20ea056c4970b11 0xfec2c4414798e2 0x1bcc429417b8cc2 0x183c4a541a98e02)) (q (w 0x3dc1724147828e 0x97c05740f78586 0x444016871483c7 0xb3c1688d31159e) (w 0x1c4fb82f319d2 0x2242088c2b305d2 0xaec17a40a18142 0x816174800705e2))) (q (q (w 0x9a123c2b31cc1 0x654294426f96d2 0x9fe2bb802684ef 0x9a14dcc7110a5) (w 0x293c14d42a796de 0xaee12f836e8537 0xc1e001800f1125 0x223a19cc4530f35)) (q (w 0x31c4460438b9a56 0xa6a1e6c6a90c12 0x6540a382b31bba 0xf3435b81f5004e) (w 0x1fd20a3c615100a 0x51a0fac7f3075e 0x29842b2414798e2 0x35fa14dc4bb0962))))) (q (q (q (q (w 0x1a9466343cd802e 0x26043e143f1984a 0x146207fcb9901fe 0x18c4d7440b80c6) (w 0x1f3c205406387f6 0xf3600e83cc8817 0x340c29e80d30741 0xc43f40d389f6)) (q (w 0xc34747875f10fa 0x10e61e28a56882f 0x13f2223c58116d5 0x108e36485530846) (w 0x1c0400789570fed 0x11fc2e188050812 0x126c4ab83148937 0x3c3c5e0449b8e02))) (q (q (w 0x2074341867b091a 0x1fec30c87590c8a 0x1c043d688050936 0x2012246c47f0812) (w 0x2784013449b9d62 0x12ee7058ce6893b 0x2343f58d2b0fed 0x131424d85b68a1f)) (q (w 0x1c1409281750e0a 0x59463b41258a1e 0x15242cb859309d6 0x25ac7b980268937) (w 0x1fdc4b287eb0dbe 0x28ac361836b0032 0x10241b486ed100a 0x13ae3fa848d1006)))) (q (q (q (w 0xd743f580191009 0x1234401853f09d6 0x4943fc85750812 0x4943fc857514ba) (w 0x143e3088d1889d7 0x143c3fe86590935 0x237474a8657037e 0x1fac1ae8b9116ea)) (q (w 0x13ac11a88050032 0x10243ff87ef0aea 0x123440181250ff2 0xe4c54f838e824b) (w 0x4de1f78136871f 0x163c3a1877902dd 0x15d40bf416f8942 0x126e0018a2a82ff))) (q (q (w 0x9a0bec3c302f9 0x15d468f44a19222 0x2dac2ac8e5889d7 0x12fc20745299576) (w 0x19147058638881f 0xb0e16180268a6b 0x1a9435f85d5198d 0x3fc48885030d2e)) (q (w 0xf2a197c027065e 0x1444b43cb81f6 0x1bec1c74561919e 0x159637d865e871f) (w 0x386c46e85e9139d 0x162608c8a648aef 0x9a0d3c1a7004d 0xb8c01342df85be))))))) (q (q (q (q (q (q (w 0xc16182802685c7 0x9a170c2e1004d 0x3f401343318662 0xb96172802681fb) (w 0x402173c2e7004d 0x3cc01341018592 0x3e607c802681e7 0x9a0d6c1ad004d)) (q (w 0xb241a142bf857e 0xb6616c80268687 0x9a160c2c1004d 0x6bc0134335866a) (w 0x6ce0d98026835f 0x6da0dac1b5004d 0xb240de41b78592 0x163e5148026837b))) (q (q (w 0x9a2c9cad5004d 0x2ba401345a195be 0x170656680268b73 0x9a2e6ca81004d) (w 0x231401346099466 0x185658880268c1f 0x9a314cafb004d 0x2b94013464195c6)) (q (w 0x19761648b1c8c9f 0x9a32fcbf3004d 0x2edc0134667978e 0x180e30180268cdf) (w 0x9a33ac7ab004d 0x318c013467d9206 0x1aa66d580268d2b 0x9a369ccff004d)))) (q (q (q (w 0x259401346e39a0e 0x1c5e6b180268de3 0x9a38cc85f004d 0xe7c013471d8f76) (w 0x10de1648436873f 0x9a38fcc45004d 0x34ec013431b8636 0x17fe2ff80268e4f)) (q (w 0x338a108c211004d 0x33ec01347338592 0x1d1e55080268e8b 0x9a3a4c2c91c6d) (w 0x26d401341d383a6 0x10ee21d80268ea7 0x9a3accc5f004d 0x2b2c013475f991a))) (q (q (w 0x1e0649c80268ef3 0x9a3c5ce19004d 0xb2439445d38ba6 0x1e3e77c80268e53) (w 0x9a3d2ceb7004d 0xb2424a407f80fe 0xcfe164833e892b 0x9a1e8c2c907a1)) (q (w 0x3d5c01347ab9d02 0x17ce2f980268f63 0x9a3d9ccc7004d 0x16ac01347b792ba) (w 0x37606e80268b57 0x9a032c065004d 0x120c01347bb93fa 0x30e06180268907))))) (q (q (q (q (w 0x9a054c0a9004d 0x14b4013445988b2 0x36606c80268a5b 0x9a06fc0df004d) (w 0x2f401347c19256 0x107620e8026817b 0x9a07bc0f7004d 0x4e401340c7818e)) (q (w 0x169e2d380268273 0x9a01fc03f004d 0xfc401343b18762 0x9e07f802687e3) (w 0x24a207fc2c902f9 0x22520bec3b71342 0xa62164c89b028e 0xa660ba80df0dfa))) (q (q (w 0x1c1c45543b78bd6 0x2b3c15d46fd913e 0xc45142bb8222 0x14c40a047c38592) (w 0x140464b87148f8b 0xe0c07a835a8f9f 0x1e43bd435b803e 0x30341748e430707)) (q (w 0x2361ad808d09b6 0xe4454584231191 0x30a42c087d909b6 0x34c1fb8d6686b7) (w 0x1f641ad869309fa 0x34e26d8c290b02 0xd6e42580291191 0x1741ff8657048a)))) (q (q (q (w 0x20cc27e80d10f2e 0x26cc1f781031c8a 0x23426d851f0962 0x174069845480bb) (w 0x24b202ec4db125a 0x2bb400e408d89b6 0xe8408c83f70a3e 0x390c07a80eb09f6)) (q (w 0x13f4046805d09b6 0xaa4617405d89b6 0x45428f408d8e0a 0x1742aa854f0042) (w 0x10ac525835081a3 0x155c46440d389f2 0xd4626d89b300ba 0x136c06989010895))) (q (q (w 0xd4460f80eb07de 0x1314068805d0b06 0x155c2a785551636 0x3b8c183405d80ba) (w 0x223c59789d510fa 0x33243fa86f912ae 0x1a345c640d19136 0x6fc74a40d385de)) (q (w 0xda44c28f7d0aea 0xccc4af8941068a 0x56c6c843078df6 0x36429681391122) (w 0xccc3e486fb060e 0x3a746c08e9a81b3 0x2882183c05d1242 0xb8a1a8c3d90bd2)))))) (q (q (q (q (q (w 0x27a45cd43918d32 0x34a1ffc7b91226 0x2b4c45a40d3838e 0x130404e82a28847) (w 0x2cc3ad8873012e 0x5d44ec81331a82 0x8ac11384e30fc6 0x1acc43b82c705d6)) (q (w 0x27620484230236 0x1652059c6fb11a5 0x56c2a484ab0aea 0x5d445a81710f4e) (w 0x27604e82210547 0xa8c04e811b1585 0x27600188391152 0xa8e0e2810b05e5))) (q (q (w 0xbce55d8e7f0b6d 0x108e04181190259 0x24f415a8e970349 0x1c40368a071c52) (w 0x22aa038c1950402 0x80642281a581be 0x16742cb84a70acd 0x12ac0b2859c88ab)) (q (w 0x12c61c886bc82cb 0x228c6428e771059 0x1ac14688ab028e 0x40c3f044c18fee) (w 0x1c0c6a1882d0962 0x1e7426088450dfa 0xdc04489590fee 0x51c451889f006a)))) (q (q (q (w 0x2c0c56140138026 0x163442289870dfa 0x32144de882c8983 0x38c3e083291156) (w 0x22aa260c4c10022 0x4c458184f9990a 0x13e441644c18982 0x163400984c08acf)) (q (w 0xdb46a3888e8027 0x130645484f9105a 0x16ac1f887ab0d7d 0x1af21f8c49d01fa) (w 0x13c227cc6990dfe 0x1cc2278c6db0a7e 0x1a3c4e245958c7e 0xebc0e3859509e2))) (q (q (w 0x22ac45087f70d26 0x1bfc35e8b2f10fe 0x223c27c87b301c6 0x228c3e68cc907e2) (w 0x13042b38013028e 0x174c45540139152 0x332425187f687e3 0x22840a388a307e2)) (q (w 0x1bf44168703130e 0x22a42c68013108a 0x25d2009c8a913aa 0x1af436084b10d2e) (w 0x30445443f181fa 0x13a444f44a39156 0x39a406f44b18026 0x128c3fb81471146))))) (q (q (q (q (w 0x1bcc6bd40df9152 0x37c22988448983 0x128c3fb8013113e 0xc7c5af813881bf) (w 0x211427488d50de6 0xd7406f879d02e2 0x15d40ad84a31152 0x20b206fc013113e)) (q (w 0x22ac45480df1c82 0x2961a780a481bf 0x390435e882d0d2a 0x22ac37984c10946) (w 0x4c44f88a90962 0x37c05e87188963 0x22ac45484b1108a 0x37440d1882c817b))) (q (q (w 0x1fdc0a388a31156 0x22a425888450946 0x25b409a40bd817a 0x80206fc0fd0bfe) (w 0x235441644b182be 0x20b2260c20108b2 0x4bc3b384f191ae 0x130227cc20101fa)) (q (w 0x12c625884f9036a 0xbc43ce8103043d 0x1e14416834d084e 0x1edc0da82b1057e) (w 0x12c418f82e705c2 0x80407e80df0fee 0x1b4c693882c81bf 0x56c10080fd0636)))) (q (q (q (w 0x56c260421f81be 0x2b443ce431b81be 0x804702889f02e6 0x63410f87f701be) (w 0x328c278421f8636 0x12c40da87848963 0x21fc69781430d2e 0xc7c18d82d9043e)) (q (w 0x115216cc20101fa 0x154c44f8e0b08f2 0x229455888ab1632 0x168427e853f10ba) (w 0x3f40a1887f0402 0x8e443f825d043e 0x6cc35282c10286 0x56c16c82e705c2))) (q (q (w 0x37e3e680fd01be 0x1e74081807b0261 0x1e141a6828505e2 0xac415f82c3105a) (w 0xb9c17087f7036a 0x29c17d41438da6 0xa0437c894f1696 0xd3414283750f3a)) (q (w 0xbbc77b8374814f 0xb7c41682b1069a 0x1f040d787590102 0x24a0dac14302be) (w 0x1ec053889f0aea 0x1ee0af82850f3a 0x2b4c44f86f915ad 0x1d9c2c781b303a6)))))))) (q (q (q (q (q (q (q (w 0x6d43fb807b105a 0x50c07c87c11156 0xc7c06f888f0f9a 0x24e16182e080f7) (w 0x1ee100807b0015 0x1fda053c95f0621 0x186c21940df8936 0xf0c697815513f2)) (q (w 0x6ce233855e8287 0x6ca0dac489002d 0x13740aa81430536 0x150c79e41b39a5e) (w 0x6cc30d80fe83a7 0x11a424483cc81ff 0xf0c310891f085e 0x5544fc84dd0d42))) (q (q (w 0x6d20d9c1431a5e 0x1a84217843713de 0x27e41e180ff0c36 0x34bc26e81550286) (w 0x12cc1e640ff8366 0x50c07f86a908ce 0xe8a07fcd2f09ba 0x50e21984290106)) (q (w 0x742a985910bed 0x139420485c30106 0x33b4233849f0a7e 0x245c30d81430966) (w 0xf0c07f81551a5e 0x157c04a87288367 0xe8c22883a7085e 0x50c23384c50366)))) (q (q (q (w 0x168467689170c36 0xf0c0aa8d2f01fe 0x50e2ab83e081ff 0x55600e84b30a81) (w 0x5560aa84bd0595 0x6ce26f84dd0799 0x6d636b8ed90c1d 0xa40ad8b410fd9)) (q (w 0x37c402871d1ea6 0x87e2ba835881bf 0x1fe43f787ff02fd 0x357a165c0df0537) (w 0x319a16cc1191a96 0xb64349890d1926 0x13f427d8d031676 0xb2c1b5879509b6))) (q (q (w 0x201424d87f701be 0x37e06f87f908be 0x37c09282cb0fd9 0x37c6fd880281bf) (w 0x3f419742cb900a 0x1fac642880485b3 0x1fb40ad82d91eaa 0xb6606f8803091a)) (q (w 0xb642d886f51009 0x201216cc0df1006 0x3a16cc2d90aae 0x1aec35c83118c32) (w 0x200c40286ad0de6 0xc6e16587f701be 0x8fc3798f210939 0x12343f6816d0636))))) (q (q (q (q (w 0x200c16c87f9100a 0x37c015423f81be 0x8fc16585848057 0x1fd2015c8050056) (w 0x14a206fc02b18fe 0x34a431e831f14b6 0x1fdc06f87f90df2 0xac3fa8003100a)) (q (w 0x2aec25f844681bf 0x1c140ba8e2f0b62 0x37c3f6802b062a 0xac56987f481bf) (w 0x16ca06fc0df0ff2 0x8ec4f3423f8df2 0xefc2ba87f88477 0x15d406f42cb81be))) (q (q (w 0xa44e287ec85b3 0x19445b580d70562 0x1fac40286af0b7e 0x2daa06bc1bf0ff2) (w 0x194c32882390d9a 0x201435785bf0f5a 0x17f416c80d713d6 0x1abc2df85fb07f6)) (q (w 0x106c712806681af 0x17642ed804517d2 0xac06f856301ae 0x1abc2df8e5d0bf6) (w 0x201424a8d2880cf 0x37206bc2d90ff2 0x9140818e3313b2 0x102c03187ed0802)))) (q (q (q (w 0x1abc2df87ad0052 0x158c03287eb0cae 0xb643fc82cb01be 0x18e40280d700ce) (w 0x18a033c7510411 0x129c20840638c0e 0x1a3c27740d78756 0x1f4a06ec0ef016e)) (q (w 0x1a7428b85ad1422 0x1be461a890d0d92 0x158c32282d90ff2 0x2014031840901be) (w 0x15e42bf844080c7 0x2e9412f822c8413 0x1fe437c8d1c848b 0x37c2b188050aea))) (q (q (w 0x1fd411a80630fe6 0xc3fa40638056 0xa43fb40df8056 0x8d601587f50006) (w 0x1a4c34e84930a2d 0xa0456b86450cfe 0x160c0ad85a913b6 0x18c2ac855116d6)) (q (w 0xac3fa80030fee 0x1fdc03185510a52 0x1be401587f50006 0x8d43f6800b063e) (w 0x13c47b400b900a 0x117c031404f93ee 0x19a005c00b0ff2 0x3c40be40638e86)))))) (q (q (q (q (q (w 0x1064026870880cf 0x1363e580d70e42 0x1b0c3428ca50dc1 0x3c66d7820281af) (w 0xb426a804d12dd 0x13cc50c85c51756 0xb65c089ff041a 0x151c0f9816f00c5)) (q (w 0x1cc42e383e50d0a 0x18f4294404d9702 0x106423d8a1e80c7 0x1c2c4ce8b6a82df) (w 0x37c3fb863d0a3e 0x7ce5b282e082fb 0x40c08d81230fd6 0x2cd45a0831f02fa))) (q (q (w 0x37c3fb835502b6 0x1fdc09287ed00c6 0x20120bec80501be 0x2ecc2b9420d846a) (w 0x15343d8825d0e9e 0xc7c19182a70a7e 0x56c1aa8b351912 0x8343f687d500c6)) (q (w 0x5f43f981f5100a 0x1fd400587fb0f5a 0x18e06f87f70056 0x3bc016417d8536) (w 0x1341018cf70486 0x1fb409287f303ea 0x18c3fc854902fa 0xac3fa87ef0ffe)))) (q (q (q (w 0x2e06f800b0ff6 0xae005836b1009 0xa6c00586f91009 0x15644be400b8056) (w 0x139400183b68057 0xb47ba838a805b 0x33641c6402d8052 0x222c47188a880c7)) (q (w 0x21cc0a38b2681bf 0xc06882c8824b 0x7d62c0887282fb 0x83656b8beb0db9) (w 0xb0c11ac33305c1 0x1c3e787388537 0x1efc2e042cb85d2 0x219a16cc3af054e))) (q (q (w 0xb64447802d1d0a 0x1a7425043159376 0x1be418a85570dbe 0xc7c46b8844862b) (w 0xc5218dc315005a 0x73c1a4431594c6 0xc6c00183151086 0x34ac2514315805a)) (q (w 0x223c5168c908637 0x23d2197c3a9075e 0x1da1a4c5570df2 0xdc41b781631796) (w 0x1cdc38683470e36 0x307402f80e90eee 0x38c1668349111e 0x262c31f819f1b1e))))) (q (q (q (q (w 0x31ac22e832f179a 0x7c417480070b76 0x21a418a82b31a62 0xc6c4528107005a) (w 0xb46a3886880ef 0xb3464386e081d3 0x13c3974163863e 0x1c289834f04be)) (q (w 0x97e016886905d2 0x23dc395834b0219 0xacc00480cb04ce 0x240cf825e8013) (w 0x1a744e3816313ce 0x3a444785571632 0x229469881f101c6 0xacc0168869065e))) (q (q (w 0x21a418a82b31b1e 0x1dc18d8107005a 0xbb426c8ada80ef 0x32e174800707ce) (w 0x42439f8169051d 0x32c1f6837106de 0xba40038c6b07be 0x2bc38a82ba8197)) (q (w 0x32c004835d009e 0x26f44f38111033e 0xacc69882e9000e 0xc2b0802d10d2) (w 0x41c43480770652 0x7c401683150636 0x1de2ab85268013 0x1024009800f02f9)))) (q (q (q (w 0x3a1443440138012 0x3a600980cb805a 0x7dc1ce8051143d 0x80c50c87cf0e2a) (w 0x52c19181510dce 0x39c17480070656 0x1f2c257405181da 0x1c54037841902de)) (q (w 0x80a084c3af0ec2 0x2b3c0a682b90ec6 0xa3408486e7180e 0x39c1748007050e) (w 0x1634174851301da 0x21a408388a500a2 0x4c01680090016 0xd2c1a382ca80a3))) (q (q (w 0x7dc0b741098c6e 0x171c0c8810917b2 0x13542698aff19d6 0x14433b84f30d16) (w 0x3a4452888f075e 0x21a408382e9000e 0xb400980090016 0xa34610879c80a3)) (q (w 0x3d4c19b807681d3 0x14400280e90df2 0x2400588690812 0x1072004c02d0026) (w 0x12844c0850311d2 0x3a028c45901fa 0x29ba03bc08f0122 0x152441540e9806a))))))) (q (q (q (q (q (q (w 0x5c01d8c9c8213 0x1e6c001879c821b 0x52e35b80bc8223 0x536221844d0ab9) (w 0x253a026c3af0099 0x1be42ab815b1b9e 0xa64693884482c7 0x2f3429d838882d3)) (q (w 0x1a4c36483a91816 0x3c1436f82b70c7e 0x13dc0ad81691242 0x2284004887f1286) (w 0x5a641686f90aae 0x21140b481631ea5 0x1b0c53941638532 0xa6442286f91926))) (q (q (w 0xa640af884482d3 0x374332860e82df 0x12d41bb82810cfe 0xa6442287cd05f6) (w 0x5f618f86f90c8a 0xa6442283090e49 0x158c0b441918c8a 0x64460584bf047e)) (q (w 0x223c0be8c930d92 0x5a60b78f530df2 0xc7c14c8b351089 0x1ea0b4c16902b6) (w 0x1be414c884501ba 0x19140b48921111e 0xa64231884481bb 0x158c0b985b282d3)))) (q (q (q (w 0x14fc21386ed0f3a 0x171c1f2800b0d0a 0x1a041d7863f0c26 0xa24330887f0cfe) (w 0x1be425a816906aa 0xa6442280dd1142 0x33e424c803282df 0x2c213879d02e6)) (q (w 0x1934398887f0c4e 0x5a41aa84430c7e 0xa6442286f9096a 0x52c454816f0712) (w 0x33e2019c0dd1142 0x109c315879d02e6 0xa6442286f903e2 0x21fa0bec0dd0296))) (q (q (w 0x2d62dd885d016a 0x2d4617817d0015 0x6ec24b86870d8a 0xd5423c80330cfe) (w 0x211437c84b502d2 0x22a40b783890532 0xce06e88a10296 0x1b142f683b51809)) (q (w 0x18fc3758731179a 0xcc34086830cae 0x5a40b783890b76 0x1be442e88a506aa) (w 0x52c4548299108a 0x12d423c80dd1142 0x2d3c33b887e8067 0x2dc16b868f1c1a))))) (q (q (q (q (w 0x223c07788a10652 0x2d606e86f91ea6 0x50c7a98f5900a1 0x2f42c683690f9a) (w 0x2de06e8009105a 0x5a659a831f05b1 0x5a20b7c15b1682 0x228405b888f0df2)) (q (w 0x2d40af887f01ba 0x2dc44786f902de 0x2d606e88a110fe 0x259c05a8a5b1235) (w 0xbec2d6858b0d92 0x2d605a84c50df2 0x50c0b18b4100a1 0x2d4019815f111e))) (q (q (w 0x2f41b487cd0b1a 0x27b41fb8cd48067 0x19d433e805d0742 0x17cc3a280ff0f56) (w 0x22da05ac4db0b72 0x10843718de70666 0x136c07e8c250022 0x2d60d280b50b72)) (q (w 0xe8419887c50e2d 0x16e439385f30dc6 0xccc2af40b781fa 0x292c66a852b0f02) (w 0x32fc098817500b6 0x16e423680fd0232 0xf3c05a41438e4e 0x6942dc8143016e)))) (q (q (q (w 0x101c19981f2816b 0x46c417810306ba 0x10aa05bc0f90262 0x874005416385fe) (w 0x2dc01f859282d3 0x1d7c20340b7834a 0x3e405b817502df 0xa420340b7802a)) (q (w 0xb0c11a840682fb 0x2dc0be87bd01e6 0x36fc6d240b7834a 0x22b20c8c94f15ae) (w 0x6461fe819105b2 0x104c39e8e210de1 0x1bec0c8819f8a32 0x64644083331122))) (q (q (w 0x6441fb86fb033d 0x69405b8119080e 0x9f405840b5816a 0x2c60348f410c0a) (w 0x2a05bc2a90015 0x5f405a4191835e 0x1a9417040b5834a 0x3cc16182e282fb)) (q (w 0x7ce1178600835f 0x67a0fbcc410b39 0x30c08d865f0702 0x1acc1dc83330cde) (w 0x8fe56980b4843b 0xa6a12fc6fb0a59 0x7dc43e426781e6 0x9fa0fbc17102b6)))))) (q (q (q (q (q (w 0x7da0a1c0fd0286 0x1bec12f81390a7e 0xccc0a183b9016a 0x225209cc1a5080e) (w 0x1c4413d81c70a1e 0xe343c783671d2a 0xd7437d80c71212 0x163410e882b0aea)) (q (w 0xccc0a183b90016 0x7de1dc825e8287 0x2d40d281390286 0x312a09cc23f080e) (w 0x262421d81ad12c2 0x169c04a862700a6 0x80c3cd40538812 0x224a0a1c59d0956))) (q (q (w 0x21ec43e420390f6 0x14c1018143043b 0x56c2c682110f16 0x101c1dc825f02e2) (w 0x1b246a64053831a 0x1bc409186930d3a 0xb0412642038ef2 0x84c16f82730d3e)) (q (w 0xe34101853f00a6 0xccc1dc86fb04be 0x2d42c681a5080e 0x67a029c1390552) (w 0xee413386fb0746 0x16341088127080e 0x101a0cfc0890102 0x2d40d2819f03ee)))) (q (q (q (w 0x1e9a029c0530272 0x3cc04940b582ca 0x4e608d86288127 0x21da0b2cd1f0f4d) (w 0x14920cfc1150232 0x5f428e41a582e2 0x5f608c813100b6 0xb820fbc2931bc9)) (q (w 0x15bc44842038d3e 0xb9c0c2816e8423 0x97c203416f82ea 0x21f211fc2e7030a) (w 0xf8400283b30286 0x290c45a41438a0a 0x1b7c56b853f0286 0x80c20380030df6))) (q (q (w 0x5c40ad82e7031a 0x1af20a1c053047e 0x50e3c081430e02 0x83433e80d910c5) (w 0xb041b387111efa 0x199c11a838d0d4a 0x101c00186fb018e 0x80c02985050286)) (q (w 0x31e0b782e7030a 0x50e0b0815d0f3d 0x101a01fc03f018d 0xb420340c78e0e) (w 0x14c00180c71056 0x14a063c03f01fa 0x364203416f8006 0x3f4130816f1056))))) (q (q (q (q (w 0x1e6a06cc409007e 0x101c12f81711a3e 0x3644a480eb0ada 0x31c01f80fd1122) (w 0x31e029800300a6 0x88a040c0810015 0x34ac02940d9857e 0x31c44a80d91056)) (q (w 0xfc07e816f073e 0xacc3ed800a807f 0x31e380895680a7 0x3ae35b8003017a) (w 0x20ec6d98b2500a5 0xfc464870112b6 0x1adc06380bd028e 0x2f46d9831080a7))) (q (q (w 0x1bdc36086b7018e 0x2ae20b7cc7d00a6 0x84461141858d26 0x20ac016847f07be) (w 0x14c0b782c910ea 0x3ac35b80c7017a 0x20c407f882880a7 0x20ec5e98794818f)) (q (w 0x269c324867e81d7 0xbf45bc836306fa 0x113c1b480eb1b6e 0x133427d83d30266) (w 0x1cf44b085871b7e 0x357c6b58cd51a82 0x4640998175034a 0x3ae650844f0ef6)))) (q (q (q (w 0x1c20b7cd1f1051 0x20fc20684611766 0x6f40fb800b13f6 0xfc0fc822704ba) (w 0x154c0c1815480e3 0x24640f5890f0c4e 0xd6441d80710b5e 0x4c40718505083e)) (q (w 0x3fc20480c71066 0x15d40b789610a32 0x5d441781a50f22 0x113c3bd81190266) (w 0x6f40fb40719942 0x1c20aac03f044e 0x1dea038c0eb0d66 0x1c2075c787162e))) (q (q (w 0x1c665080eb04aa 0x3ae36d83870dc1 0x2ea0b7c2190015 0x14f44768231121e) (w 0x56c00d846f003a 0x15d40ad80bb01d6 0x864734800a83ef 0x3ac63385d10bae)) (q (w 0x5d40fb835d116e 0x13ac44240eb807e 0x307c07587a3115e 0x69412a8da5145e) (w 0x46409981750262 0x2212075c4fb00e2 0x2a0fbc7a31a3e 0xfc1ae8e691356))))))))) (q (q (q (q (q (q (q (q (w 0x1cf405d83d303ee 0x694038856304aa 0x464099817502b6 0x22da0fbc0eb09f6) (w 0x80e08c813302ea 0x126403481bf13ed 0x1bec3ca858707fa 0x4cc0ba820306ba)) (q (w 0xc72101c03f0232 0x1bec10786d90a36 0x1a4c34c8069037e 0x35041fe84990916) (w 0x6c39e8dbf0abe 0x4fc01f813302ea 0x7dc65081190a56 0x2ea09fc0710406))) (q (q (w 0x154c00e40bb8aea 0x2ec45b41f78ab6 0x4fc60f80eb03ee 0x4cc0ba815b034a) (w 0x5542d740bb8232 0x6fc44c80690016 0xd740ac8e95020a 0x158c023803f03f2)) (q (w 0x26f4192893d17b6 0xfc07f80e3034a 0x32844b085190ac6 0x1a608c81310036) (w 0x2ea075c9b90015 0x38a2034c07100d2 0x2e140f940bb81c6 0xe8c63c413f8a0a)))) (q (q (q (w 0x70425b41558742 0x78e0f189f6834b 0xd4c27380f110b5 0x2c025c04b075e) (w 0x7ce152825a81e3 0x7de7918f250dbd 0x360a101c16d0f79 0x186c0a4416782ce)) (q (w 0x36fc4684149898a 0x1be4015420d8b0e 0x20b400288628057 0x55604a81548423) (w 0x1dba10cc6110f11 0x104c7b2423581e2 0x291431f810313ce 0x86459381c71d56))) (q (q (w 0x1dec17480f11d86 0xe8c35a8785074e 0x65422284510896 0x2ea078c00b0eda) (w 0x1dcc3bd84ff0566 0xe9435a878501e2 0x2ee005876d0742 0x2a0c04882850045)) (q (w 0x1df400583a30742 0x280c43b80bb007e 0x55e264815681e3 0x3c410cc4530f79) (w 0x2c05d803f0efa 0x21dc1d081570046 0x1df2078c3a31406 0x3c437d86f90432))))) (q (q (q (q (w 0xe840ab80230016 0x8bc22740f18746 0x86628281578742 0x17f4413866d19a1) (w 0x1c140ba86af15de 0x2fa41d38079089e 0x1e1a11fc3a1030e 0x113a12dc707005a)) (q (w 0xe8411f825d8c0e 0x15543828e2e847f 0xf541e983a100f2 0x86610c823f1e52) (w 0x4c3f18b2d0f69 0x1dbc3c18005001e 0x8643c283bd0792 0x289c227400f8742))) (q (q (w 0x61c1d385e70cda 0x3c26283d30742 0xe8426283d304ba 0x9741d04013801e) (w 0x209c056876a847f 0x113c0ba85b70b6a 0x1c141d08187047e 0x9dc0c440138026)) (q (w 0x23400581210f0e 0x1db41e986550812 0x8a43b4825b0026 0x3c10c87850742) (w 0x1e1433883a100f2 0x55c1ea400f8432 0x216c00540138ce2 0x130c18f83330c26)))) (q (q (q (w 0xea437d82ad1216 0x1e430988fa811b 0x2343c140ad889e 0x2b40058e990046) (w 0x113c117876f07a6 0x1ef41d083a900f2 0x1e0a007c76d001e 0x3c0298877000a)) (q (w 0x3e1d080790026 0x2e9a009c755089d 0x4c1d0408d8d66 0x395c537400f801e) (w 0x21dc3688b170f0e 0x1db42f98053032a 0x1f24005800f0af6 0x4e03c8783015a))) (q (q (w 0x113c056822f0469 0x3c2bd876d007e 0x1e400980030df6 0x38444fb40138f06) (w 0x257c1ca83450252 0x24f40c682d1063e 0x1bec00980bb0552 0xacc02988770f06)) (q (w 0x177a03cc0e3007e 0x38c03c86450c5a 0x143c2877b14de 0xe9c01f805310ee) (w 0x1e63c18013001e 0x3c3bd8a2514dd 0x2b603c877d0026 0x256c00582330f0d)))))) (q (q (q (q (q (w 0x21cc09286f30182 0x112c0568785000a 0x1e0c009844508a2 0x3c2d080790efa) (w 0x1dea03cc013074a 0x1e43bf815501e2 0x4c225844508a2 0xe9c0078783123a)) (q (w 0x2ee313800a815b 0x30603c8ad30ee5 0x96c3be8d470ef5 0x1dfc3b980c10f7a) (w 0x11143c1845100f2 0x4a060c0130896 0xe243e14013803e 0x3c6077803e803f))) (q (q (w 0x25fa092c18b1211 0x3c5c4d241558886 0x61e3568ca282af 0x28a0c4c6311229) (w 0x99412240a384f2 0x14601f80508317 0x6d2107c6fb041d 0x189400541b58db2)) (q (w 0x8a6150800a8433 0x2a0d3c1a70015 0x1834005422f8c3a 0x8fe309800a846b) (w 0x2a122c6170015 0xa5c005425b8556 0x97e14a800a84bb 0x2a047c08f0015)))) (q (q (q (w 0x2240054095812a 0x1f603e800a8113 0x2a042c0850015 0x75400541ad835a) (w 0x75e0eb800a83ab 0x2a0ecc1d90015 0x77400541df83be 0x6ae0d5800a83bb)) (q (w 0x2a0d8c1b10015 0x76c0054207840e 0x85610a800a83b7 0x2a109c2130015) (w 0x85c005421b8436 0x7ae0f881ea8017 0x6e20f6c1f103d9 0x7c40db41b983e2))) (q (q (w 0x85e0f882ae836f 0x109204bc1f1012d 0x298c16c41f197fa 0x11443bf86f90706) (w 0x1db400984450896 0xfc3be80790ee6 0x1e0c056876f0182 0x1acc3e88c7e84c3)) (q (w 0x111422584510efe 0x30401f877d0026 0x7c2132c0790ee6 0x2f7c3778685017e) (w 0xd3c1d7893511ba 0x2eac10189c2817f 0x1abc3cb898b0486 0x13405f84810fa2))))) (q (q (q (q (w 0x387c5c082650f0e 0x1df43b783af04c2 0xe5c3b4803f015a 0x11443bf80030182) (w 0x1db400984450896 0xfa026c0790ee6 0xae456240ad8182 0xd3417a82ef020a)) (q (w 0x7ec0fe807300de 0x1dbc1cb8769038e 0x1df42ef818d123a 0x18e43cb822f015a) (w 0xe9c00786450bb2 0x6ea037c04d0f06 0xd543de86f90996 0x1b0c365816b02fe))) (q (q (w 0x1e1c35982bf0d4e 0x1df4568802300de 0x1dbc117818d015a 0x191448e85d90bbe) (w 0xe9c1cb8769009a 0x1dfc1d280c1001e 0x111403c844b08a2 0x86a007c7830026)) (q (w 0x2542174023816e 0x210407f8842809b 0xc3c1a1406f9092 0x5d438283950726) (w 0x2b615f807e80f3 0x12205fc2191981 0x12616780cf0d1e 0x30628280cb07c1)))) (q (q (q (w 0x33e044826b001d 0x1c520ddc6b31ccd 0x51c46141f1827a 0x14c42541fb9196) (w 0x97411c4203828e 0x7944a742438452 0x996008843884c3 0x99e04a80bb0861)) (q (w 0x3a0fac58303e9 0x5e010801d002e 0x8606480550189 0x11dc129803d036d) (w 0x15625f86470bbe 0x3a064c0891cc9 0x94e7368133022e 0x3a13bc11314fd))) (q (q (w 0x2af213cc25306f2 0xbf418183450d46 0x1ac40ee8f2d0206 0x94c040800e84fb) (w 0x214a146c0c904ee 0x1cc78d428f90d2 0x639680cd0002 0x2322066c2111075)) (q (w 0x1443e42118712 0x38c46b58cb88527 0xa5608d86b305fa 0x158c34289330a31) (w 0x20403442978206 0x76c08f82fc8537 0x33546a083568543 0x4ca152c6b309b6))))))) (q (q (q (q (q (q (w 0x3d400742a9811e 0x46c0c7882e8557 0x46c15242af8206 0x137c0c3800e854b) (w 0x6b422c41878d4a 0x4bc0478178856f 0x2246b442b98262 0xb2665b8cd48577)) (q (w 0x8d42df81b1148d 0x446de80688597 0x136c14d406989b6 0x7744cb429b8022) (w 0x90a166c11b03a2 0x6ee0dd821b058a 0x26a16cc3cf0b71 0x94a04dc1c71d4a))) (q (q (w 0x86436042539b0a 0x27c2176c6f305bf 0x6b417342fb8922 0x61c4ba430981f2) (w 0x61e4a580fd08b2 0x3352164c4db0591 0xe4074430f80b6 0x15e02b830e81d3)) (q (w 0xb8a187c1dd019d 0xb0e30182c30322 0x9ac180827303d9 0x252a08ec2c7023a) (w 0x2242139cf490432 0x39440b743118006 0x17e410d431582d2 0x5a218dc2fd0606)))) (q (q (q (w 0x1b5c45b431d8452 0x1afc3568f48865f 0x44c00743318c46 0xcbc0134117822e) (w 0xcc44ad8187015a 0x22ba0c3cf490622 0x22da188c1470466 0x61c188882f1c82)) (q (w 0x61e029884704e6 0x22d428283e1116d 0x78c5ee4187830e 0x13c1b7869118d6) (w 0x78e1a582b3048e 0x9ce0ee823f0435 0xbe018802f1279 0x3432018c9750425))) (q (q (w 0x8d44df416782ce 0xc6c0b7431183ba 0x81e103824882df 0x76c0ee87751c4d) (w 0x7cc4a884730606 0xe345bc85650c9a 0x7ce08d86b3016e 0x281c0fe806d0521)) (q (w 0xc9425b80e50a02 0x65471481c1065a 0x1b61598f6b1e9a 0x4e00a801b0025) (w 0x65407785491435 0x262c4738cde802b 0xfa200dc5bb0e62 0x2c543a885ef086a))))) (q (q (q (q (w 0x4f4386868b12ee 0x286c0c98a0f09e6 0x3bc26b832d064a 0x2ec0ed802281cb) (w 0x69c0b44085810a 0x1660eb80590472 0x18a09ec2510379 0x2240de40638676)) (q (w 0x64e0df821b042a 0x3b1c4a781250d9d 0xbec71241c18c8a 0x33c00781d7951a) (w 0x7ca067c0810112 0x75445e8157040e 0x3bb20f9c6b30236 0x84c34f8b7906f6))) (q (q (w 0x33c0f983031cf6 0x278c08d86b30812 0x7020f9c0b70032 0x2b820e0c81d0c0e) (w 0x398a103c23f03b2 0x63410a42518176 0xbee0e389f48523 0xc6e2ac8551002d)) (q (w 0x6e00d85451821 0x2aa197c58316a1 0x1f5c60f879304ea 0x2ae2c183fb0e9a) (w 0x94433c825d0cd1 0x85c33f42518176 0x20a210bc6690496 0x20aa125c02d0e0e)))) (q (q (q (w 0x9d6421802d0e0e 0x19e433f886d0485 0x34c1a882fa8487 0x3d746ba40d386ba) (w 0x28dc02281b685f7 0x191403287ba836f 0x85e3a482168663 0x8bc32482290d05)) (q (w 0x8bc0c885e08453 0x27c02a82288667 0x13ec23b80fd0d42 0x283470589530c8e) (w 0xe5202ac4bf0796 0x16410a409f82ea 0x23240d1883a80b3 0xcde4db80168453))) (q (q (w 0x16c425a854f002d 0xcee0ba8d35136e 0xa321a1cabb002d 0x1d5c19b428d82ea) (w 0x268c5bd43379576 0x2dc04f828d042a 0x19246684215847e 0x22400741ab8356)) (q (w 0xd2616383478102 0xd2e08980f30c29 0x1f60ed807d0425 0x47e0ed811f0905) (w 0x221a6c187113d 0x734470435181ba 0xc720e6c3e30216 0x9740b4431d834e)))))) (q (q (q (q (q (w 0xd660b683da86af 0x4fa1b1c11b1d3d 0x91404a804d078e 0xd9e30581df07ea) (w 0x8fc12e81d90435 0x69615981a483b3 0x208a13ccac304f1 0x46c182436b807e)) (q (w 0xdbe26484f4860b 0x9fa024c1950091 0x1c9c07e86d702fa 0x1474650896082fb) (w 0x136c08d8095075a 0xdde2a9801686eb 0xde641d8b5910a5 0x354207dc0fb001d))) (q (q (w 0x19aa1c1c4db01fa 0xd1a1c3c0bb012a 0x8fc0ee81bb04d6 0xe2611781bc84d7) (w 0x210c0b886fb029d 0x1e6c047825b09d2 0x15d42cd849f0956 0x87443d8013113a)) (q (w 0x18c4427841e829f 0x75445e421d8c6a 0x53e0b0814e8717 0x236158808d1331) (w 0x274c32c83dd1565 0x1acc08d82ea872f 0x9ae009826a85d7 0x5a1cec69f0dc1)))) (q (q (q (w 0x19ec34d866508ca 0x95400743a18d06 0x21ca1d1c4db01ea 0x25520aac0db02aa) (w 0x9b40f543a5881a 0xe9e0ca8ad084db 0xbcc2d884bf03e9 0x2a1c19f42f38df2)) (q (w 0x18f41978016867f 0x90a1dac6f9081e 0x26341d186cb0cd2 0x17460c8e9d00aa) (w 0x16042c186f91136 0x7d432582f30b46 0x3a2202ac013076a 0x1763258e2d1246))) (q (q (w 0xbce081811b1cf9 0x1d2419f805500ba 0xed437c81f50056 0x5cc154405586d2) (w 0x7d62a4884280bb 0x1b2464986450741 0x243c05b8c93045e 0x20e2154c01303ca)) (q (w 0x12ea1d0c02d0e0e 0xaaa1dbc5810b06 0x136c27e8d030536 0x14fc2a482ab9136) (w 0xee645a8dc710a2 0x1a41dec1a31071 0x3d41d1800f118e 0x226c26d84fd1a06))))) (q (q (q (q (w 0x15246e388510a7e 0x234a1dcc8b50772 0x21441dc83bf8052 0x37ec42943b99b8e) (w 0xee40298dc70787 0x19146aa8f228773 0x79405b82a9045e 0xe2c1c642a986d2)) (q (w 0x5a1c5c01305fa 0x8e21e3c51f13b2 0x4c45942398026 0xf3600988bc8797) (w 0x2d221e7c0130c1d 0x4c4bd43d58026 0xf7600988e887b7 0x9321efc0130895))) (q (q (w 0x4c4e5424d8026 0xf8e00989e287c3 0x2de21f2c0131079 0x4c48743e78026) (w 0xfb60098f6287d3 0x5121fec0131d71 0x4c3d841458026 0x102e009881c8803)) (q (w 0x393a201c0130805 0x4c0b5440f8026 0x30e00980c282d7 0xe3a107c013041d) (w 0x4c053438f8026 0x6d600981b4814f 0x14220cc01312c1 0x4c0dd40518026)))) (q (q (q (w 0x16600980588377 0x702121c0130485 0x4c0f941c18026 0x4e009837483e7) (w 0x8406282db046d 0xe4c1f3825704b2 0x1c14265817707b6 0x26a468183a28043)) (q (w 0x5de1a988be818b 0x3a11bc0f5068d 0x136c14d8ca1122e 0xbda12bc0951136) (w 0x1140818213037e 0x309453784210576 0xaa4791835d0806 0x214405b829b0556))) (q (q (w 0x68c44d84db0566 0x96646988c71072 0x84c1e680410145 0x251c1c783950256) (w 0x28e05b8171011e 0x84c1e6803d16cd 0x251c1c78395033e 0x2dc0b8808f0146)) (q (w 0x21441dc81e5016a 0x135a01ec8d3116a 0x9ec1c6408f81de 0x534233867f0cd2) (w 0x102c32282611c4e 0x23c18f88d303ca 0x139401e8ea3117e 0x214444583b904b2)))))))) (q (q (q (q (q (q (q (w 0x3c8c062408f918e 0x366c6a040b589b6 0x136c3ca8155016a 0x2d635782b31136) (w 0x139407781c102ed 0x214444581e5016a 0x20e4047803d11a6 0x1a43ba403d9116)) (q (w 0x27604e889a811f 0x23e174888b011e 0x266205acf230ac9 0x234a062c2b112c6) (w 0x1acc26d8d41016a 0x27408d808f07fa 0x2144445803d05d2 0xf66e38851077e))) (q (q (w 0x1a8469681b10bb9 0x307c6a08e25001e 0x23e08d86b30b06 0x2aa02ace7f00a9) (w 0xacc16a409d8cc2 0x6f400881ee8157 0x2ac18f8125071a 0x1bec12b806301de)) (q (w 0x63410d883911a6 0x25405d80b702d2 0x2cc12440ab807a 0x46c35981d502ae) (w 0x2dc10d81690156 0x214401e80950176 0x2ac1de88c68157 0xeb408e88768167)))) (q (q (q (w 0x2d6359811b00d2 0xb741bd8ed71cf5 0x186c2058645024a 0xb52092c3e30df6) (w 0x4ae11382eb0562 0x159462d814d1b7d 0x46c095815703da 0xdec106412b8d66)) (q (w 0x1ebc73d8e9f07de 0x1ccc651414d8236 0x29c38882f903da 0x6540a6812b063e) (w 0x1bec1f18125117e 0x2d444d80ef0d66 0xf442880ab0166 0x29e45a84e911a6))) (q (q (w 0x5a410d81df0b95 0x2ae30880b7012a 0x162426d891710ed 0x3bc3e340b3970a) (w 0x1bec059889b0382 0x2144055883911a6 0x14ea055c03d014e 0x46c0e885330d42)) (q (w 0x2aa059c3f50d5e 0x29c45a80b309d2 0x2ae1df80a7807a 0x29c179851f00a9) (w 0x2ac42888d3007a 0x12cc1f78266807b 0x42c082870e80ab 0x121c25984c6814f))))) (q (q (q (q (w 0x7fa055c6110886 0x5a059c1c30316 0x2d62c183b70aaa 0x3502085c8751055) (w 0x3702092c3df0232 0x1ccc09840b5816a 0x10f402983c28257 0x1aac6578086829b)) (q (w 0xeec18d414d829a 0x53401e415582e6 0x8d42fe403d8772 0xe2a0a6c5bf03ba) (w 0x3a1a0bbc0b703ca 0x1e5433d86830342 0x67e7a688be8317 0x1a8c05841a181fe))) (q (q (w 0x21dc11183f903ce 0x390c0a288eb01ea 0xc410d40b18d62 0x7540938123049e) (w 0xe3441c83cd02ee 0x35bc1a2835d071e 0xc642880b703ca 0x18c0de8b030575)) (q (w 0x99412481bc8247 0x2ec0b4812304e6 0x7944548031012a 0xcf442882a9016e) (w 0x181c0c54031807a 0x231c0cf840b0c8a 0xf4454833d11c6 0xfb40b241459116)))) (q (q (q (w 0x222c0a2883902cb 0x51601e88a90ada 0x5de01e81a10679 0x133c26e851102c5) (w 0x2e4a0b1c917078a 0x1b7c0fb81830966 0x98c07a800f1322 0x3fc0b188eb0262)) (q (w 0xf419e88a907c6 0xd840f682fc82c7 0x38427e87c50462 0x49c43b82c709be) (w 0x58c04580830252 0x58e1f1803d067a 0x2c479184b30019 0x1592006c4091daa))) (q (q (w 0x137c070822b0f8a 0x49c43b83fd058e 0x3404580830252 0x20e41f183ed02c6) (w 0x22a42b6814502ee 0x794018803d067a 0x22a2058c85111a6 0x20e20a2c03d021e)) (q (w 0x3d40878877010a 0x22a419e83ad0262 0x5de04a8103007a 0x15b4428816511a5) (w 0xf445481659116 0x51605881451072 0xbf40f084ad10ed 0x36442b283e907ce)))))) (q (q (q (q (q (w 0xeb40b0810f1072 0x22a408188d3067a 0x2c44288183807a 0x34ac45440b1828a) (w 0x59441c4145807a 0x59601e88a9028a 0x59442881770061 0x49c77f403191a6)) (q (w 0xa24006853b06fa 0xfb40c181630d62 0x15b40a2883907c6 0xc4058831f03ee) (w 0xcf40f281651152 0x3642888d3007a 0x774181834902dd 0x3ea018c6b1047e))) (q (q (w 0x13a400640b181ea 0x3ee001889a801b 0x234a089c113068d 0x49e001889b1ea6) (w 0x22a2010c2ad0041 0x155c19e4127824e 0xe845a08850828b 0x1e9c0ae800d116a)) (q (w 0x5cc093415d91a6 0xf400688b502ba 0xb3c31d82d2801b 0x346928202824f) (w 0x58e029885282bb 0x21020b2c0ff1181 0x24dc440417780a6 0x21f20c1c6f31d1e)))) (q (q (q (w 0x21c0c180a1165e 0x6a400640a18006 0x60e00682190d82 0x20ea0c5c2df0019) (w 0x1bcc10c894b1a4a 0x60e0c1818b001a 0x15b400685150405 0x256a0c5c03d017a)) (q (w 0x62c0cfc8230352 0x62e0c1800d00a6 0x51c44a8d870215 0x62e274818a8343) (w 0x1ae20b2c1651119 0x58c0378623030a 0x11fc0bb82030352 0x8cc0c14163801a))) (q (q (w 0x62c0c1816302ba 0x11fc274819e82bb 0x576006818b02ba 0x3401e80bf0699) (w 0x58e37f8a5e817f 0x256c3c883a71061 0x58c004819f141a 0x1bfc04380530aae)) (q (w 0x2fc01e834d001a 0x28405e405382ba 0x14c0ae800d007a 0x42c068808680a7) (w 0x5741a68053112a 0xc01e800d028e 0x532006c03d017a 0x1abc505403d8d62))))) (q (q (q (q (w 0x213c016884c80a7 0x18d4318841f119e 0x28614c8844810f 0x22aa05fc2751139) (w 0x306405f40a18142 0x18cc11240d18142 0x2b4c415410b8c5e 0x53611782fa828f)) (q (w 0x81c18c855307d1 0x8fc06d85bf0c8a 0x122c5f1415d8d5e 0xfec0df8681148a) (w 0x58e357817b0cc2 0x57637d815d0381 0x5de193823b1b61 0x6da0bdc0db0a69))) (q (q (w 0x251432286390636 0x1be406d85bf0c0e 0x60e2ad837681b7 0x61615a832505a1) (w 0x22420c5c0a1113d 0x64416419f817e 0x6441541a9908a 0x2b4c43e41b19086)) (q (w 0x20c400c8848836f 0x7460a9841e837b 0x22020efc1531149 0x1d020f2c8410496) (w 0x79e32d81c306be 0x1ba20f6c29310fd 0x70e32d81c3045a 0x7be2b5847d0b35)))) (q (q (q (w 0x220442081211051 0x7fe053873683ef 0xd3445580330315 0x1e605b80788407) (w 0x1c145bd89e5013d 0x4f410a4207816e 0x2dc38280c9013e 0x2c460c83788193)) (q (w 0x37cc18f8e90827b 0x197404f420d8056 0x9ac05b8705040e 0x20ec0148822813f) (w 0x9540ba813c840f 0x4f63cc84db066e 0xaa04fc09f10a5 0x27c31e801710ae))) (q (q (w 0x274103813d017e 0x80c6e3826b0f32 0x27c6e3835a813f 0x64c4fb409f8406) (w 0x22dc185806306ba 0x20bc6e38847016e 0x27c457826b047e 0x57445b40638406)) (q (w 0x211c031834d115e 0xc2031c09f1b8e 0x3cfc018409f87ba 0x3403180051076) (w 0x96c4eb8110817f 0x22413983550502 0x2fc431803106e6 0x2fe03180030a0a))))))) (q (q (q (q (w 0x34002828d10a5 0x324411413d830e 0x8a09ec187027a 0x8fc0ee80310226) (w 0x2fc09e886310ce 0x78a05fc0630a0a 0x23040a980af0652 0x3400281f9069e)) (q (w 0x32442940af80c6 0x1405f8187015e 0x17aa057c00d00c6 0x18c28280bf87a2) (w 0x6cc1f040af815e 0xc404f86610a5e 0xf6165803d0622 0x3404fc5050199))) (q (q (w 0x1a441948bdc8193 0x324159834f009e 0x170c0c381f9007a 0x214a01ec0af00c6) (w 0x3400281ab00f2 0xf40318187015e 0x4bc11b8132807b 0x141401e80be80f3)) (q (w 0x18c282821100c6 0xf1409f403d801a 0x2541fa8589009a 0x7e40bf40af848a) (w 0x4c2064c41f017f 0x2c4089c11b061e 0x32401e413d8b7a 0x9f406640c98bc6)))) (q (q (q (w 0x178c01e85050ada 0x352064c00d0192 0x349401e40d589b6 0x20ea064c0c90bc6) (w 0x142b68d2b04fa 0x54e00685e3007a 0x61e058845f09f9 0x21140c9c4db04aa)) (q (w 0x54c06485e3007a 0x62613481888357 0x27dc5ba854b091e 0xd745c88aa302c2) (w 0x78e01e81f910fe 0x5743ca81631351 0x136c05b823f0df6 0x54c0f1829b0162))) (q (w 0x27da0aec1ab0bc6 0x1e341ae8b910312 0x15a40ae888d091e 0x178c01e816103f2) (w 0x2bb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,982955222269371850474635305001),(1,712789),(2,139102516093015),(3,1491011),(4,9335079445721493610551),(5,8560081975006121230376),(6,983093),(7,9798992004),(9,9076766475296462790696),(10,454916894383054889),(11,14631420108),(12,1139516820878729288),(13,31133566480227345245962306),(14,119860593524871),(15,1139537163924963430),(16,123708011634833),(17,1044941227563221032),(19,120960574332980),(20,139103322169537),(21,139103322087612),(22,139103321989175),(23,37936842579973),(24,127005875159080),(25,1139534415144861761),(29,1031444175261311109),(30,56081535901736),(31,1581108),(36,250090185171618751255503347753),(37,77380586962747860722294825),(38,1044945627757707304),(39,34088551882759),(40,120960574742580),(41,135804115271734),(42,118211393167400),(43,1108003720128438407),(44,70124560519167615516966952),(46,123705125642280),(47,14647097636781151133702),(48,32040113311523071429369909),(49,459419944321720360),(50,127008962437172),(51,55531041890309),(52,968391030826524807),(54,32040260759363325929103401),(55,864746109674258496),(56,64987622063123752157216822),(59,9335079439119793856599),(60,117108727005224),(61,125908443381812),(62,6752301054681798467624),(63,117110606282804),(64,9195020328),(66,905329640255578152),(67,15100371030),(68,9195003944),(70,7932924201696448200755),(71,70126147159862378658979880),(73,12617670708),(74,13490004008),(75,7379346223155702169641),(76,1062975420302393508),(77,7932563858195015458857),(78,1153048513301110991),(79,100063679012918),(80,123709420126272),(81,9445872482557954760744),(82,103910358917175),(83,1787965339640979460),(84,117107183362100),(85,9076838532341147705542),(86,117110606323764),(87,1040449725718405160),(88,14295408774),(89,56628003282952),(90,8449622215536330580151),(91,12953460776),(93,15638011944),(94,14362280022),(95,7114334273),(96,1139477232621379639),(97,1107994922022248500),(98,1107986123714183219),(99,959366782899519542),(100,126997955518504),(101,9335065928869056536631),(102,117659958976566),(103,8486470657789723222056),(104,9335065892582823985216),(105,999917321688899625),(106,1040453574143418518),(107,9335043396577402855492),(108,127005875036212),(109,76473081517835373267820585),(110,1139536614907363414),(111,74961296923356459604623382),(114,1182079708474612021998304872019809285129445382),(116,118211795296389),(117,905329639114735656),(120,12952707093),(121,10000425012),(123,959370085729984564),(124,10000310324),(125,136353669906519),(126,14295408692),(127,15369674953),(128,954845044417790005),(131,1139536064412590180),(132,954863183070994486),(133,125351506649129),(134,8560320694376492990597),(136,117661972430864),(137,8523364136588944654376),(139,12282159236),(142,74357424376948135702872105),(143,968374534258720808),(144,123708011634760),(145,348491185187326976902792337769397850906664),(146,9076766473647597699204),(147,32038969428723673919160326),(149,954845593502539829),(155,968387732828618887),(156,1108003718115483700),(157,549473243426676786),(158,1040449725718257704),(159,8523364146483743998084),(161,15033565217),(162,9335169517714511937656),(163,116560447152182),(164,1139541562978214089),(165,16711860310),(166,9445872502351714353192),(167,954873078675316776),(169,1040448617749848104),(170,9445872500154906108049),(171,9076667379610174193814),(172,6308683798),(174,8523355138729296961576),(178,138552760107080),(179,1008885485730717744),(180,1044931881580167208),(181,12483698833),(183,74357498019799896817729576),(187,35737819324461),(189,9335092958719668576469),(190,9482765999846794633268),(191,58280626372673),(192,76473007712841929865994260),(193,139103053717710),(194,3959857172),(195,117112082317409),(197,117654187327552),(199,3691421718),(200,125905154768936),(201,127008023158881),(207,116554675683392),(208,75263454127394917223768105),(209,56628540252201),(210,32038969437732522105798662),(211,95118829191208),(212,76472453842071681732444214),(213,1040448624796278824),(214,90718635196456),(215,11007057972),(216,76472380055094287382609974),(217,117112150016204),(218,76473118375285377283366964),(219,116561655111752),(220,1026915284114505769),(221,8560257624737571733544),(222,76472970350913442181283894),(224,9445872503453977837761),(225,56631157448745),(229,56628540227631),(230,56629748228103),(231,9335016377178527531072),(232,876598),(233,262472608211071987804788867116),(234,100617059360808),(235,8486470657789723467923),(236,127005338173480),(237,100616522227752),(238,127005875298344),(239,1753195),(241,64684910506426589350633512),(242,1139520663330553920),(243,6912598057),(244,3691421734),(245,1035927981531652137),(246,9335016381576574042184),(247,463924093772226592),(248,122407133819733020048932868),(249,5192923325716205768515829749456936),(250,954868680629133376),(251,900772706864594998),(252,67),(253,8053940326),(255,262463237744594295481530769412),(256,117653516058676),(257,14362083414),(258,32038821863774984626946052),(259,1013428125872685110),(260,1837526928459399234),(261,454896551270432809),(262,9335097460119399047223),(263,9335178530960208158913),(264,126458199482470),(265,792724804889280552),(267,348491185349625866302585219200544303128617),(269,1044931881714384936),(270,7181353025),(271,794683),(272,118209782218887),(276,1135033562148806697),(278,67627347927078),(279,15638241320),(281,463906499438485545),(284,12483674284),(287,15638257704),(288,32039928803546089866297350),(289,5192910948734107343373345679278266),(290,128108608430120),(291,2398355985748178935849),(292,1153049063392125093),(294,9445872513896452309044),(296,633896635223911099762002698280),(297,117110270591112),(298,127008023134343),(301,11879456808),(302,11879702568),(303,97318524297256),(305,138000991436894),(306,70126184003809830262341765),(307,114362699792424),(310,1035927981732978729),(311,103366039478324),(315,117110270591123),(316,855784545252982930),(318,1040432125545472040),(319,7933059321779763331124),(322,35737819226129),(325,118210990178439),(326,1013427027100229672),(327,117660630065216),(328,1044931881713598501),(330,1035946125218529463),(331,7932653954929326284823),(333,968391030826131496),(334,1548353),(335,110015976210081898895540244),(336,968378385771323432),(337,30239925542919),(338,8486470664937690087607),(339,6936430685860395515956),(343,1008924524165201973),(347,959367334869762088),(348,1008911879714799656),(349,117108055777320),(350,110513871831185),(351,12282388532),(352,12550823988),(353,7859213776699468972072),(356,74357424376964631934189702),(358,1040449724912951336),(364,1031442526463107124),(368,103366039601204),(369,97867541938228),(370,846774597487591476),(371,103365100077108),(374,16980582440),(383,119860794826885),(386,1108003718585311284),(387,1139534415213011132),(388,103363018915880),(389,141304223498304),(390,16913473761),(394,70126183859667699789512744),(397,139103322218702),(398,1044930230432989224),(407,1153045214430683343),(408,76473339781261803480842292),(409,1062975419294580776),(410,139100906020916),(412,64078381538763922316124201),(413,1153045214564884673),(415,105565935607861),(416,35737282355232),(417,9445746395516646293664),(419,9799016488),(421,1107991073731534900),(422,15034138720),(424,9335065928866707611703),(425,3726625148993387438100),(427,1044931331824353320),(428,53332421566529),(433,122060220588198),(435,1040457422434017320),(437,100059853537332),(438,16711950549),(439,1044962121573015697),(441,954863736451006548),(447,121502545199169),(449,118211795853364),(450,495452588222111785),(451,117111747321896),(452,8596957448203126874152),(456,135800693096500),(459,56631359037513),(460,262473514794769751731304177668),(461,5192923323600253524790751226568840),(462,1139540462862303411),(463,81922609545268),(466,17614096554156082120637055288106885140),(470,117111478468741),(472,127008962355252),(473,1139536058171293783),(474,1139534415682830551),(477,9445746393866841620625),(483,9076811512392449597590),(485,1153027620096893088),(487,139100905914420),(489,1026932878649892996),(490,8560194574341781913732),(491,1026937276964839556),(498,1040453574142902404),(501,262463238002839702564625350662),(502,139101174423697),(504,1153058408100331572),(511,574470072618604241376110510144),(512,1153060607593136180),(514,1035941177416278150),(515,2064436),(518,29140078370836),(519,9076694401208206639236),(521,138003139313814),(523,136904298790984),(524,968384434159108228),(527,7181353014),(529,968384431541878919),(531,35738288988177),(543,1139536614907257008),(548,609136020865038153478327918729),(556,117110270623796),(557,53332622811168),(558,463924641380319239),(559,1810529),(565,117107183362131),(568,1071983720276877513),(570,130303201681506),(577,968374536339898420),(578,1013428127551504567),(592,120960574963764),(598,14765695123),(603,32038969437732522441342982),(611,70126110207823587592184006),(616,8301958181607116439685),(628,6510092341),(643,463918594737496105),(644,88859848194340626935234600),(646,824215363167903817),(652,122060220711062),(655,1013428127551529110),(656,53332018733109),(665,9076807008792956420246),(668,103914653884478),(692,6510305312),(699,3800466180030908055591),(708,1040449725718405255),(711,103366375276596),(719,1040453574143418566),(732,118211795779636),(734,1040449725718257799),(742,1153060604707446836),(743,905311496099233927),(754,1134990129024237622),(757,16913187028),(760,1157564204669730870),(762,117107921231941),(772,97868145918004),(773,1040457422434017446),(796,129757876101316),(798,1153060607929049303),(800,124807187562548),(801,200118431744044),(807,124805576818740),(871,9335092958719869878472),(903,1787965337157812228),(905,1751958533056086060),(906,1823994134176776196),(907,118207835955252),(910,1139534415213010996),(911,968391031362986036),(913,3252517),(915,120960709206068),(918,3252519),(921,116558232870965),(922,14352044320389790793794),(923,1783483730447679532),(925,1842030525603495980),(926,15034212557),(931,125906363392052),(933,968374535534575763),(935,51131653275669),(937,1107986123714625588),(942,14610298737421724516418),(946,1139532216055480416),(947,100615448461398),(954,8486470664937690030214),(972,17248821312),(978,8560320698774203703348),(983,118210789040294),(989,589330793846625478553500041268),(994,14832582811),(1003,140752589668497),(1010,896314743211597958),(1016,70126110207819738898407560),(1024,539804728798110070748749037703),(1055,486444288650321940),(1066,46733271162933),(1073,117661972742198),(1075,117661972824128),(1077,1139547607807819828),(1078,9150634525732254580777),(1079,16711950519),(1080,16913170529),(1081,1117012568181407864),(1100,2150098843603716500108249126813702),(1107,9335174023513430990996),(1131,4362567735),(1135,138552692973600),(1138,135254360244371),(1143,67624126308374),(1146,9445872506202152935572),(1147,34088551882774),(1148,5838921781),(1150,1153060608197230779),(1151,262470492295739760873408970758),(1155,130306355789908),(1163,117112082866309),(1164,64987179143083960426365063),(1168,1139540463198052540),(1170,1040449725517078678),(1171,3911146640623465406505),(1172,454892702778163205),(1175,454893802491289620),(1176,103907406004244),(1178,67076518060087),(1186,139103724937380),(1190,1116974629257904180),(1195,17181909207),(1204,16712007895),(1207,88255311515560969450618884),(1212,1044947826982305928),(1221,56631627382820),(1222,1139548160517742812),(1229,1026944424730042468),(1245,125358688600164),(1246,32989040254996),(1251,35737819324454),(1258,16711983329),(1260,1108009218089869462),(1270,1008924524165496928),(1275,34088551882790),(1277,463926291520200745),(1280,136904567431383),(1282,16845094974),(1284,1139537157682937943),(1286,140752589652113),(1289,8412616123095850721344),(1291,10133889077),(1308,53332622876704),(1310,53332018872340),(1313,53332488675360),(1320,103908211408928),(1329,12684107831),(1330,1040449725718405270),(1335,118211795779732),(1338,8187994177),(1340,16912924759),(1347,12886466733),(1350,118210789040275),(1351,454910296507842580),(1355,68916151280401209981665300),(1357,1107994922022486151),(1358,33551491928950896100589612),(1361,794716),(1366,56631627399206),(1368,1819512527936528430),(1370,9445872500153832251552),(1373,1153045214095073440),(1377,10738647173),(1385,794709),(1387,1153060609606852796),(1397,9445872500153832145056),(1400,360328106927792145),(1415,1139540462862303355),(1424,74357461319984126634999870),(1431,16711950537),(1434,4362567712),(1435,35737685065760),(1441,2048766033420227578026672261546020),(1455,121502545199136),(1473,53332421550112),(1474,127008023060627),(1480,7382769719),(1486,3691388975),(1493,4021795574921199894572),(1496,1040453574143393993),(1504,1139547610292060360),(1506,59380540940324),(1510,59380540940356),(1511,119687567288492760521785376),(1513,141299458506806),(1515,9445795929614452129967),(1517,876638),(1524,108312969494662),(1527,1026940575633997924),(1535,9298167939327208341652),(1542,968389382095954055),(1546,1040453574143418569),(1548,1139534415213011092),(1551,122060220784775),(1554,8412674679794329354372),(1557,123709488226439),(1561,262463237818372264576912883718),(1562,1139548160047980764),(1566,436900845800652817),(1572,1040453574143320214),(1573,70126110207819738898301060),(1577,1044945627757289607),(1579,9335178527112722751676),(1581,999917328266616967),(1587,1067478469435760772),(1604,532528),(1608,1139534415078654100),(1613,609136020865038158979241525385),(1639,53332153073729),(1642,1108003720128938134),(1645,118209782218888),(1666,8449631216137508806790),(1672,4362412049),(1679,53332622778385),(1682,53330676473909),(1684,1139536614907412668),(1685,712759),(1686,13221675141),(1696,1108003719927685270),(1722,1139538264443338916),(1731,3800466176181140906025),(1736,14831853600),(1743,110513200824455),(1747,4362526768),(1756,16980582601),(1759,123160269398222),(1760,122060220833975),(1763,532533),(1771,69521536667095274670841990),(1776,12684369985),(1783,60477300727830),(1791,141303956013140),(1793,423372453860253716),(1797,1031444175731146949),(1810,122060220588179),(1813,864791188107345973),(1823,8560329635047307460663),(1825,120960574890117),(1828,463922444504735806),(1858,5839003703),(1863,139104932864213),(1866,51681207705638),(1869,1139534415213011140),(1874,122599707697190),(1893,9335065932723052347456),(1906,512560070679870683213390626860),(1921,1819512527668027438),(1949,30240126918697),(1970,1153060609606910013),(1973,55528894382085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2dc37d812302d1 0x2bc04a82451156 0xba40d5815d01fe 0x4f441140af82a6) (w 0x2243b34123908a 0x48c11f80310046 0x7740648153015e 0x8e0a980af105a)) (q (w 0x2dc1a38be902d1 0x60c6a08115047e 0x44c41d84ff09fa 0x136c14d80530162) (w 0x2bc09185e30046 0x219a011c0c902a6 0xf40fc81df02fe 0x562018c0230bc6))) (q (q (w 0x24945d881030ac6 0x25e426382ff09c2 0xfd41b380951896 0x8c018814f048a) (w 0x78a018c5e3007a 0x7a2029c5e311f2 0x91405b821b037e 0x14e0298031012a)) (q (w 0x312c02280b702d1 0x25412283f5009a 0xc4029814f06ce 0xc601185e3007a) (w 0x15b4018827d10c5 0x14e01185e3007a 0x223a057c6fb0381 0x178c01e805315a6)))) (q (q (q (w 0x3bc27940538046 0x20ac02683a90212 0x53c12282cd07ea 0xf4011803100a6) (w 0x2c409840238bc6 0x340028a788063 0x9941ea8030807b 0x214a018c0bb010a)) (q (w 0x13600680051b8e 0x143444680950061 0x844026828d069a 0x340118005007a) (w 0xc46e388448063 0x1e7408180a2807b 0x1bec2ba8d1f02b2 0x21fc01e83690316))) (q (q (w 0x7fa01ec0311156 0x3dac10f81590336 0x371c0c58575096e 0x22842dd81cb08ba) (w 0x7e4159803d01fe 0xc401188a3114a 0xc42748202807b 0x347c1f6879c809b)) (q (w 0x21140c580538aea 0xc4455887f009a 0x28e006803d019a 0x28c204804d0351) (w 0x3401888ab007a 0xf62bb8e948063 0x1360068d2b0199 0x28e0188dc710cd))))) (q (q (q (q (w 0xc0cf850d0031 0x28c1b485eb0422 0x340118031009a 0x7e42ba8060809b) (w 0x371c0c588a5111e 0x442030c031009a 0x219c0d483ed1a3e 0x62c2f58575001a)) (q (w 0x334018804d1b8e 0x1c3a018c00d00c2 0x41425b875d0332 0x116c0278659153a) (w 0x2e4410f81590ad2 0x72c0b0835d0aea 0x212c42688230566 0x5fa026c02303f2))) (q (q (w 0x7e40268061843a 0xc1a026c0310a0a 0x306407189bd063e 0x371c411884710a6) (w 0x59a051c031009a 0x2ec005828104b6 0xffc23782508017 0x131405d80550866)) (q (w 0x19c42440c9812a 0x3c0c0c6814d0e2a 0x1e6442a84b7063e 0xd74178804f020a) (w 0x211c429884d03f2 0x141403182b30396 0x371c42188230062 0x3aa026c04d0146)))) (q (q (q (w 0x2541ae89f7037e 0x2b5c36a820e80cf 0xc4c5ff8e0b093e 0x14fc3e285310b32) (w 0x13f46128a6f01c2 0xb24007815b0d32 0x40c36182bb00f2 0xd742ba82f10dda)) (q (w 0x136c2c682b30046 0xc40a7829b0162 0xa42051c04d00ce 0x309425b80b7045e) (w 0x1e405881751162 0x7e426d829b0576 0x2dc1ca40e18062 0xda445b81750f32))) (q (q (w 0x53449488ac81d7 0x22c478186fb0e2a 0xb4c0c680eb0052 0x67c42a80ef063e) (w 0x6fc081810501c2 0xd744fb82f1009e 0xacc0e5836903f2 0xc4033850500c6)) (q (w 0x1c2027c04d0146 0x28e441584db122e 0x13404a81610aea 0x61a033c031009e) (w 0x19c0a784db0536 0x20ba033c031009a 0xda40278067040e 0x210a026c031009a)))))) (q (q (q (q (q (w 0x4c2ba84e91472 0x25466d815b0d66 0x322027c031009a 0x211c4ec88470616) (w 0x46c0118dc710a6 0xc4026804f0d66 0x97c2ea807c809f 0x13ec1b283d302f2)) (q (w 0x36fc0b782c50e7a 0x350406781db1536 0xa946e08cd50576 0x53c26d80790eea) (w 0x46c35980230b1a 0xe22033c031009a 0xa84109816f150e 0x46c359801103b6))) (q (q (w 0x211a03cc031009a 0x19cc490407d9b8e 0x1e4399816f067e 0x46c35981db0542) (w 0x1eba03cc031009a 0x432051c3631bae 0x6a047c22f011e 0x284c42484f30a9a)) (q (w 0x75c0808041011e 0x1e43ba88430146 0x18c01181f910a6 0x7dc35989d90a0a) (w 0x4c407182e900ce 0x6e018804d0236 0x1acc0118449068d 0x18e018804d0236)))) (q (q (q (w 0x1f40318dc70035 0x92200dc04f00ce 0x1f940ab83010702 0x6ec0b4853303aa) (w 0x1acc05b80bb00aa 0x46c04a813119b6 0x4c0988733009f 0x46c3598023012a)) (q (w 0x4e00d8031009a 0x4c0a7829b0ee9 0x6c02680310046 0x13e042804e8027) (w 0xe041bd81f301d5 0x34027829519b6 0x6c02680310046 0x8c009804f019e))) (q (q (w 0x4e00d8031009a 0x5d466d809500c5 0x4c00d804d0062 0x38ac036806e8027) (w 0x6e00981f90652 0x26f416b8195018d 0x139407f810b0036 0x6e07184090026)) (q (w 0x8e41583391085 0xc64158d251085 0x2134411802f0731 0x2e0c2ce84f30ae2) (w 0x542a48a390a42 0x56c204801b0062 0x4c09880e30266 0xbe0fc80608037))))) (q (q (q (q (w 0x390c215848b1b7d 0x1361fa8c15078a 0x40c017818f1045 0x4ba00dc5050036) (w 0xbe08a80f502f2 0x1a3c345845d01c9 0x54425884d1046 0x3bc2908a3d0a92)) (q (w 0x14140fc802f0046 0x2e1404884090026 0x6c0458083001e 0x1cdc02f892e8037) (w 0x299419088ad1122 0x71445782470c16 0x8cc1a782af037e 0x22c40bb89c71e76))) (q (q (w 0x7e400d882f108e 0x8741f5401b8026 0x208a011c01303f2 0x4c6e3884b0346) (w 0x165c2fa8414805f 0x158c1ec806b02b6 0x35466a8131025e 0x136c12a80b10d5e)) (q (w 0x371c4118841142e 0xc200dc01b005e 0x6e03e801b15a6 0x14dc721874b0831) (w 0x2c46e085871b7e 0x136c6a08cd5181a 0x8a017c6b30236 0x36fc0b684fd01c6)))) (q (q (q (w 0xb2402384db0a0a 0x1acc08d84db1a82 0x13f2011c02f1b82 0xc6058802f9b7e) (w 0x3704011804f8b7a 0x1acc08d84db1a82 0x23409340238036 0x2ab40e181bf0392)) (q (w 0x2994037884b032a 0xba420f81f90812 0x158c27280130a0a 0x1acc66a83d91b82) (w 0xe9202fc01b0236 0x13f40b080e308b6 0x161c6df821f0a46 0xe5c2b1801303f2))) (q (q (w 0xba420f884b0386 0x136c6a080130a0a 0x37042b186b30236 0x8c02f88410036) (w 0x136c6e08d41009e 0x6e00d811b0d66 0x6c6e38ad31085 0x7841b2401b80fa)) (q (w 0x1b8418183010d96 0x34143534023873a 0x389416384e30b06 0x502027c6b3151a) (w 0x3c3a5804f0d96 0x1b1c192813a809f 0xbc40d281051132 0x7e4159835d0546))))))) (q (q (q (q (q (q (w 0x14fc61a405f8026 0x133c54b84ed10a6 0x210c209851d01de 0x371c02b85cf00b6) (w 0x46c00d812d0d66 0xf1c1858ab480af 0x6c08d86b30b1a 0x3b2a02dcdc710a6)) (q (w 0xe40c087991576 0x13c6e388530036 0x16c42083531092 0x2764009812d00ae) (w 0x344077811b0d66 0x213402f882310a6 0xe66e385050036 0x316c60685a50735))) (q (q (w 0x12fc10b404f898a 0x19443cc80db1a52 0x3bc00983531092 0x46c35989d9003a) (w 0x214c00d8c2b0636 0x20c02740579b8e 0x30ac00e80571082 0x214c08d86b313b2)) (q (w 0x7600d81731b8e 0x190c0c0883f1091 0x212c0f387130ee2 0x6141e084d107ea) (w 0x147c18d8013081a 0x1acc1e3845710a6 0x213402f88230236 0x602027c01b1b8e)))) (q (q (q (w 0x4c201dc31b0076 0x213402f88230236 0x2e1408e40579b8e 0x1acc009808b001e) (w 0x191404c8c9a80c7 0xdc696884901b6 0x18c420809706a6 0xe40b9801d00ae)) (q (w 0x141400980d101de 0x214c08d86b30036 0x371c426805f1046 0x21244fd884a803b) (w 0x3a6c05a85bd0752 0x1acc4ec80130e66 0x208c429801b0236 0x746e3884d00be))) (q (q (w 0x160c06d8404806f 0x212400d8a8d1c4a 0x210c420801306a6 0x7407180370162) (w 0x213402f882310a6 0x4fc08e40399b8e 0x1acc009804f0202 0x371c426805f1046)) (q (w 0x7401b80b101c6 0x35043228098809f 0x212402180410076 0x210401c8353001e) (w 0x1acc4ec8013009e 0x208c429801b0236 0x210c071884d00be 0x371c00e80370162))))) (q (q (q (q (w 0x16c01c81008037 0x2c400d80350252 0x17c411801d006e 0x3a00dcdc7109a) (w 0x4aa00ec08b170a 0xd608c808301fe 0x4c45781a3105d 0xe602f8832806f)) (q (w 0x157c4fd805f0379 0x13f4537852b0752 0x102400d83690026 0xee26d800d0e7a) (w 0x18fc1148bd31ec9 0x20c40ca8bc51866 0x6c1b4801303f2 0x11c01d80e300be))) (q (q (w 0x70c01a8bdb0826 0x46428c85630026 0x464041812b07ee 0x14642b18bdb0072) (w 0x4a01ac3f70232 0x3fc0a380398346 0x20ac0588a6e8077 0x20c44fd83a9002a)) (q (w 0x56009803b0072 0x20cc01dc8c300bd 0x5601b8035002a 0x125c09b847107ad) (w 0x16241f285330e7a 0xfd435780110232 0x2ac50b8532806b 0x3c02683f50d5e)))) (q (q (q (w 0x10601a801d170a 0x1340208147105d 0xd400e8b85001e 0x8a40094015802a) (w 0x7600d80150052 0x24942b186a11641 0x23dc0df81031892 0xd741fa86af13ee)) (q (w 0x6c1b48207003a 0x237c45b4015802a 0xeb40318070803b 0x6c17484db00d2) (w 0x6400e40418236 0x6c15e84090286 0x3400a80410236 0x1024090801a8033))) (q (q (w 0xea00ac0150032 0x38c20640198072 0x2a8c29f81d309fa 0x20d400981f909b6) (w 0x15d410f81c3028e 0xda41038037072e 0x5441480130036 0x35200cc0191066)) (q (w 0x2c43578d41005e 0x7600c84db04aa 0x141400e808700bd 0x1b4449401d942e) (w 0x4c0fc86fb0382 0x6c1b488970032 0x2b4c44e801d15a6 0x2bc456402f803a)))))) (q (q (q (q (q (w 0x1bec02540298052 0x6c1b481e50052 0x7400c8013002a 0x233c02f4037805e) (w 0x74017819f006e 0x51a00ec01b06d2 0xda4103882f0326 0x6600e80190036)) (q (w 0x37040348d410061 0x7608d86b309b6 0x15d468f83ed0f35 0x740db8ad310e2) (w 0x6400a801b0b1a 0x3144988ad6805f 0xeac578403184c6 0x1cec01882090952))) (q (q (w 0x22b403a88af0166 0x1e7c20681850052 0x1bec1f680f10096 0x46c359801b03f2) (w 0x141400c82e9083e 0x67c00a88810026 0xbc00c88b7003a 0x25a00ec01b06d2)) (q (w 0x2b0c09982210042 0x54009801d02ea 0x5600c811b0036 0x33400a81df00bd) (w 0x2fa00cc00d002a 0x7600a801b914a 0x7442280530351 0x22ac00c82e9001a)))) (q (q (q (w 0x28200ec015069a 0x7600a801d1b8e 0x94c6cf808b001d 0xad45a1402184ee) (w 0x12410584350d1a 0x2cdc0b28283032a 0x7e41ac832902da 0x7400280130006)) (q (w 0x2eac41f4029801a 0x1294024832d02a2 0x165c2cd845b0a86 0x56c0b887a90ade) (w 0x214c0b2888d0042 0x4c001801903f2 0xa4006801d000a 0x72010c015069a))) (q (q (w 0xa600a834d0ada 0x7e40b08001179d 0x74009801905d2 0x77c00c80018a1a) (w 0x541a680210052 0xd147014013803a 0x64097827901c6 0x1794235850a802b)) (q (w 0x9dc00a40218206 0x84009801902ea 0x9dc1e58563063e 0x1e640ba833b04a6) (w 0x641748dc710a6 0x740068013000a 0xba400081b08027 0x15b444e8019112e))))) (q (q (q (q (w 0xc0098dc7033e 0x35d2000c01d001a 0x40c8822f0c9e 0x4e1a7809a801b) (w 0x56000845f0e4d 0x64416183910249 0xb6426d80ff01fa 0x4c45740198002)) (q (w 0x54423882f003b 0x642a9871d02f6 0xfc20387270306 0x239400740158002) (w 0x66357825507f6 0x1acc010c11b0ea5 0x5600080fd002a 0x54203800500f5))) (q (q (w 0x3f400640298002 0x1bcc1f8400d8002 0xcac1918ee4805f 0x21cc11c854b0a86) (w 0x1b24365859706e2 0x5b41bf80a50dc2 0x231c1d886390792 0xd3c322856d03f2)) (q (w 0x40068d8703f6 0xbe000802e801b 0x3441c8de10159 0x2f400080ff005e) (w 0x1446958838801b 0x341a68557114e 0x3600080bd01fa 0xa4006886b10a1)))) (q (q (q (w 0x401f8407002a 0x419a88fc801b 0xa6000807a802b 0x435980fd0041) (w 0x164079800e8043 0xf3c19a804304ba 0x35d419986410c9e 0x411781910c8a)) (q (w 0x3c04483148063 0x40188406806f 0x1e9401a800e8063 0x430d85bf170a) (w 0xe60008406806b 0x5fa01dc00700c1 0xfc0fa4041914a 0x10e5518001001a))) (q (q (w 0x1a2411686e505dd 0x12e00082008093 0xf3a021c03b0085 0xdc320808106ae) (w 0x6bc11789451aea 0x101c01bc0010322 0x38fc504404d8002 0x2824303834f0a0e)) (q (w 0x141400685eb1b0e 0x134282800d10c6 0x10c00680fb0086 0x141401f8866809f) (w 0x10c028c001001a 0x37fc3604043809e 0xc4b480bc809f 0x1adc006861f009e)))))))) (q (q (q (q (q (q (q (w 0x101c0068bc0809f 0x10e0218001009e 0xd42027c0030295 0x52443e80c10026) (w 0x1341c28657080e 0xfc42180431122 0xca029c001001a 0x8e433183310196)) (q (w 0x3420386f9002a 0x2254019c0010762 0x210c4ea889b00a6 0x10c0068891007e) (w 0x417140538002 0x16600082e080af 0xb9a02dc00105c9 0x4079405f8002))) (q (q (w 0x18e00080f880c3 0xb02033c001057d 0x419a40698002 0x1b600084a080d7) (w 0x163a037c0011299 0x42dc40718002 0x1e600085cc80eb 0xf3a03dc0010c11)) (q (w 0x4153407d8002 0x216000824c8103 0x1c5a043c00104dd 0x438f40898002) (w 0x23600087268117 0x1d1a047c00110d5 0x43a940918002 0x2660008400812f)))) (q (q (q (w 0x25ba03fc00100fd 0x407e409b8002 0x19600080648143 0x120a051c0010f75) (w 0x406140a58002 0x2a600080a88157 0x9fa057c00108b1 0x407b40b18002)) (q (w 0x2d600083b08167 0xe7a05bc0010e39 0x401340bd8002 0x2fe00081b4804f) (w 0x24a01fc001007d 0x406c40938002 0x30e00081ac8183 0x4e2062c001034d))) (q (q (w 0x419840c78002 0x2b600080ac8193 0xd2a065c0010611 0x418e40cf8002) (w 0x356000811e81a3 0xdaa06cc001056d 0x40be40db8002 0x396000838281c3)) (q (w 0x34a000c0010609 0x80c1ae80d39d4a 0x71c02980030086 0x1f458740eb809a) (w 0x1b3c32b86630dd6 0xe400686450192 0xfc4238035069e 0x3ac02188af069a))))) (q (q (q (q (w 0x1e8c0aa8d28806b 0xcc46b8285063e 0x8e2019c0390df2 0x3405a80a30cc6) (w 0x231c019884a8147 0x37400a8a010146 0x191401b802d0df2 0x3ac02980390006)) (q (w 0x1b0c62b4033806a 0x158c2c086ed002e 0x29c10240358636 0x1e41388238806f) (w 0x1be400a8149087e 0x1e60e380d280a7 0x5cc1dd80350fad 0x109c1b88791063e))) (q (q (w 0x20bc2f8835502be 0xe4019804d0086 0x34431803301b6 0xa5c6f740338066) (w 0x222a01ac6ef0dd6 0xfc4214043882e 0x3644011404d801a 0x33c063800f00fa)) (q (w 0x57c1b480910ece 0x224401986b30a0a 0x104c04240a3801a 0x1d9c06780c7081e) (w 0x1acc28280670122 0x5637c80150066 0x170c48383690146 0x5e2042c00d113a)))) (q (q (q (w 0x3c207828b18a6 0x1acc0338091019e 0x28e1b4861b0066 0x7f429f807303e1) (w 0x6fc55880470046 0x29400780e3031a 0x33c322805900e2 0x220418f80910ece)) (q (w 0xda4033817f166a 0xba4282841f0d66 0xcc0af80850682 0xe405181f90062) (w 0xe41b480148047 0x225c0bf40238046 0xa40fc800d0006 0x21f2018c023069a))) (q (q (w 0xd542be80531c92 0x342f58003003e 0xcc011802900ca 0x7e026800d8062) (w 0xfc011cad3108d 0x214a00fc01f001a 0x7c006803f002a 0x3402840158052)) (q (w 0x89c400400d802a 0x24640bc81eb04da 0x2ca00ac4230106 0x1f1411583130372) (w 0x7e006808d0112 0x46460f84990029 0x22c259801f001e 0x2fa00ac0e50142)))))) (q (q (q (q (q (w 0x1a640bc805b0972 0x4443682c90266 0x30940748075008a 0x2342a98183002a) (w 0x4600680a109b6 0x5e433284b90485 0x1f403586d70db2 0x309405480cb026a)) (q (w 0x60c05084db00aa 0x5e200fc00d011a 0x2a405f81350972 0x464612886d0162) (w 0x60c00f8011002a 0x136c050808d0aa6 0x5ac0bc4011801a 0x1b6409a848b0cfe))) (q (q (w 0x2c4054859f00d6 0x6433083fb01c2 0x60c00886af04aa 0x136c050808d0072) (w 0x4402088448023 0x9400c4011800e 0x22c40098037115e 0x32c6124015869e)) (q (w 0x2e7439b801500aa 0x369c18f832b0646 0x23401c876511ae 0x211c45884db0142) (w 0x1c008882f113e 0x18441b74011801a 0x210c0bf8890802b 0x460038011112e)))) (q (q (q (w 0x107c010885902fd 0x2b200cc01105d2 0x4400c888f053a 0x2244010889e8033) (w 0x211200cc0110032 0x4400c88430042 0x18c20c87f08023 0x2ec04a813100c2)) (q (w 0x6fc0054019801a 0x40c4f682f50186 0xa7a005c0950032 0x2043b8854d0e9e) (w 0x8f418f83230e26 0xebc64488d7173a 0x22b4272800b1102 0x2e006834f1162))) (q (q (w 0x2a3a00ac0150039 0x1cdc01b80ed032e 0x235c5ce82870646 0x1e7c00a88811912) (w 0x22b4003800b084e 0x34417834f1162 0x4401180110076 0xc5c0628238800f)) (q (w 0x3c030808900be 0x1f401c400b8196 0x35400080c70016 0x2a1c0dc400b8d66) (w 0xdc418f808700e2 0x19c00083450016 0x1c006815f0d66 0x227a000c0110046))))) (q (q (q (q (w 0xfc00088450036 0x1e08d80968003 0x44ab86f30071 0x3a000c0010296) (w 0x1b425681b307e6 0x2e1c38e4304ce 0x14fc667849f01be 0x43c428856d0a0a)) (q (w 0x21440b68a430002 0xf2008c001000a 0x15b42828867069e 0x4601c80110002) (w 0x1f411c806900fd 0x5611f81d901a2 0x2543d38c3d1115 0x231c0b6801500ee))) (q (q (w 0x442b6800510a2 0x38fa00ac00d0002 0x219c44a834f047e 0x4400a80010a0a) (w 0x4600080030072 0x262c5e6819d0c85 0xf6421683a90136 0x1c8c39687710a12)) (q (w 0x2543ae8735093e 0xd6422d859b0176 0x16ec28681ef03da 0x57c0e880030ada) (w 0x3428280cd0766 0x15c0618372802b 0x77435880bd0606 0x19c00a82110182)))) (q (q (q (w 0x141406681cf000a 0x5601c800303f2 0x20e406c81170571 0xc00a889b00de) (w 0xe2008c0110002 0x16a008c01105da 0x13ec2e486a5031a 0x35c37083a90c7e)) (q (w 0xd3c52886c30d0a 0x15b41bf893502da 0x14001806f117e 0x140a00ac00d0002) (w 0x1ec0dc804516be 0x20e4033815f015e 0x14428806f002a 0xc008856d0072))) (q (q (w 0x249a00ac00d0002 0x54421889710b2 0xe00080110006 0xc01c8db9005d) (w 0x660478852802b 0x54282804f0341 0x6400080110006 0x2302001c03f0006)) (q (w 0x4600688bf020e 0x428280030699 0x2ec1068bee8003 0x18f4016884900aa) (w 0xe00680010df2 0x105464480b90f41 0x17a402e88ff0822 0x23bc0248103020a))))))) (q (q (q (q (q (w 0x19641a788bb0d8a 0x40168849039a 0x3b438a4015801a 0xdc412080e71562) (w 0x16d41da815b0a7e 0x73400a89350ac6 0x196432d80031106 0x4c01a88931336)) (q (w 0x22ec43280b70c7a 0xb4424834f0df2 0x34450800d0002 0x16dc29c802a8007) (w 0x18f418d8bef1336 0x22e400686f9013a 0xb4424834f0006 0xe00688a10002))) (q (q (w 0x26405584850635 0x437c80c7000e 0xc41880078d66 0xe00688c11142) (w 0x14140088e8f1375 0x3400088c10006 0x5c615800e8007 0x3e01580cb0126)) (q (w 0x1be446b863d063e 0x1be431e800e8023 0x460088000801f 0x5637c863d0685) (w 0x52008c0110071 0x235c0b9831f15d6 0xaa00cc6f90f46 0x6404e801714c6)))) (q (q (q (w 0x4c37c863d084e 0xe4008834f0002 0x46000858d0406 0x4e000829d001d) (w 0xc7c0b9802b0029 0x109c0af83710f22 0x4c000800706aa 0x163401c82030022)) (q (w 0x12d45eb40118002 0x1f437c831b0db2 0x192c361898c8027 0xcbc2b180170dda) (w 0x1f412e8013076a 0x3e000863d001e 0x192c2b18a051319 0x27418d8017076a))) (q (q (w 0xd7400780791096 0x1e64003863d040e 0x12c000803f0072 0x3e74280078022) (w 0x1c2002c0050071 0xc7c37c86dd08ea 0x2cd42f586c30d0a 0x27c0af800514ea)) (q (w 0xc0008505001e 0xfc1474003800e 0xe00380030a0a 0x9c63384c50015) (w 0x1be40a28c9111ea 0x401c800d0142 0xc00380fb0a0a 0x283468887a6800b))))) (q (q (w 0x141400086f9028a 0x1c01c803f10a2 0x2cbc001c003000a 0xdb400140058002) (w 0x24431400b8002 0x14021830d001a 0x1c28280010016 0x2002c0030d6e)) (w 0x2800310de 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h12 h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2676383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4029,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1811,Z2644⟩,⟨⟨(R u76 Z175 76),Z4105,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1182,(R u37 Z1969 37),(R u120 Z2910 120)⟩,⟨(R Z510 u78 78),(R Z1390 u92 92),(R Z2168 u122 122),(R u120 Z3308 120)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1642,Z2409,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4048 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1045 21),Z1854,Z2689⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4125,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u120 Z1221 120),Z2016,(R u121 Z2942 121)⟩,⟨(R Z564 u79 79),Z1501,Z2222,Z3488⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),Z2465,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z401,(R Z4146 u62 62),Z401,Z401⟩,(R u121 Z1268 121),Z2052,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1550 u78 78),Z2330,Z3551⟩,⟨Z941,Z1751,Z2537,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨Z455,(R (R Z1337 u92 92) u122 122),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨(R u15 (R u14 Z781 14) 15),Z1580,(R Z2380 u78 78),Z3670⟩,⟨Z979,Z1774,(R Z2593 u122 122),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,Z1818,Z2675⟩,⟨⟨(R u76 Z181 76),Z4109,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1194,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨Z528,Z1447,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),Z1652,(R (R Z2433 u79 79) u127 127),Z3898⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),(R Z1865 u108 108),Z2693⟩,⟨⟨Z336,Z4130,Z336,Z336⟩,(R u120 Z1226 120),Z2024,(R u121 Z3027 121)⟩,⟨(R u76 Z602 76),(R u14 Z1512 14),(R Z2299 u173 173),Z3498⟩,⟨Z921,Z1712,Z2476,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨Z405,(R Z4152 u62 62),Z405,Z405⟩,Z1288,(R u120 Z2056 120),(R u121 Z3137 121)⟩,⟨(R u14 Z680 14),(R u63 Z1557 63),(R u14 Z2342 14),Z3613⟩,⟨Z946,Z1755,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3996⟩⟩,⟨⟨⟨Z139,Z4089,Z139,Z139⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R Z2858 u127 127)⟩,⟨Z469,Z1341,Z2135,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z791 14),Z1606,(R u15 Z2386 15),Z3756⟩,⟨Z983,Z1787,Z2613,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u76 Z185 76),Z4115,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1206 u56 56),(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z532,(R u85 Z1478 85),(R (R Z2196 u59 59) u171 171),Z3322⟩,⟨Z896,Z1656,Z2450,Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R Z1869 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4135,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1235,Z2042,(R u121 Z3040 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1527,(R u101 Z2311 101),Z3506⟩,⟨Z925,Z1727,(R Z2484 u108 108),Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u101 Z1898 101),Z2796⟩,⟨⟨(R u65 Z434 65),(R Z4159 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z3188⟩,⟨(R u14 Z690 14),(R u15 Z1561 15),Z2358,Z3644⟩,⟨Z959,Z1760,Z2579,Z4000⟩⟩,⟨⟨⟨Z153,Z4093,Z153,Z153⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨Z479,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2142 u58 58) u170 170),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u76 Z820 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u63 Z2390 63),Z3810⟩,⟨Z989,Z1797,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2684 120)⟩,⟨⟨(R u14 Z261 14),Z4119,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1216,(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨(R u76 Z547 76),(R u85 Z1488 85),(R Z2218 u108 108),Z3328⟩,⟨Z900,(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1878 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z372,Z4141,Z372,Z372⟩,(R u57 Z1248 57),(R u120 Z2047 120),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u15 (R u14 Z619 14) 15),Z1539,(R u101 Z2320 101),Z3524⟩,⟨Z932,Z1734,Z2488,Z3988⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u37 Z1906 37),(R u63 Z2823 63)⟩,⟨(R u65 Z443 65),Z1319,(R u57 Z2080 57),Z3204⟩,⟨(R (R u15 Z748 15) u143 143),(R u63 (R u15 Z1569 15) 63),Z2369,Z3661⟩,⟨Z969,Z1765,(R Z2588 u122 122),Z4004⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4099 u62 62),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1169 85),Z1958,(R u120 Z2906 120)⟩,⟨(R u76 Z499 76),Z1378,Z2161,(R u120 Z3304 120)⟩,⟨(R (R Z827 u78 78) u79 79),Z1634,(R u63 (R u15 Z2398 15) 63),Z3820⟩,⟨(R (R Z1010 u28 28) u148 148),Z1801,Z2639,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4031,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,Z1813,Z2645⟩,⟨⟨(R u76 Z176 76),Z4106,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1187,(R u37 Z1970 37),(R u120 Z2911 120)⟩,⟨Z512,(R Z1391 u92 92),(R (R Z2169 u108 108) u122 122),Z3309⟩,⟨(R u21 (R u1 Z849 1) 21),Z1646,Z2413,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4050,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1057 21),Z1856,(R u120 Z2690 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4126,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1222,Z2018,(R u121 Z2943 121)⟩,⟨(R u76 Z592 76),(R u14 Z1503 14),Z2276,Z3491⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),Z2470,Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z1889 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z402,Z4148,Z402,Z402⟩,(R u121 Z1271 121),(R u120 Z2053 120),Z3105⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1551 u78 78),(R u14 Z2333 14),Z3557⟩,⟨Z943,Z1752,Z2541,Z3993⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1132 21),(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨(R u15 Z785 15),Z1584,Z2382,Z3689⟩,⟨Z980,Z1775,Z2594,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4036,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,Z1819,Z2676⟩,⟨⟨(R u76 Z182 76),Z4111,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1196,(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨(R u15 Z529 15),(R u21 Z1449 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1653 u92 92),(R (R Z2434 u79 79) u127 127),Z3899⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R Z1866 u108 108),Z2697⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z4131 u62 62),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1227 120),Z2029,(R u121 Z3028 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u14 Z1514 14),(R u101 Z2304 101),Z3500⟩,⟨Z922,Z1723,Z2477,Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u101 Z1894 101),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1296,(R u120 Z2057 120),(R u121 Z3138 121)⟩,⟨(R u14 Z683 14),Z1558,(R u14 Z2344 14),Z3632⟩,⟨Z954,Z1756,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3997⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u21 Z1144 21),(R u101 Z1935 101),(R u120 Z2886 120)⟩,⟨(R u14 Z476 14),Z1355,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z792 14),Z1608,Z2387,Z3765⟩,⟨Z984,Z1788,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1036 u92 92),(R (R Z1840 u44 44) u164 164),(R u120 Z2680 120)⟩,⟨⟨Z186,Z4116,Z186,Z186⟩,Z1213,(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨(R u76 Z541 76),(R u85 Z1481 85),Z2207,Z3323⟩,⟨Z897,(R Z1657 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R Z1870 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4136,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1239 57),(R u120 Z2043 120),(R u121 Z3041 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1530,(R u101 Z2313 101),Z3517⟩,⟨Z927,Z1728,Z2485,Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4077 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u101 Z1901 101),Z2797⟩,⟨⟨(R u65 Z437 65),(R Z4165 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2070 57),Z3193⟩,⟨(R u15 Z725 15),(R u63 Z1562 63),Z2361,Z3645⟩,⟨Z962,Z1761,Z2580,Z4001⟩⟩,⟨⟨⟨Z157,Z4094,Z157,Z157⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R u120 Z2898 120)⟩,⟨(R u76 Z488 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3301 120)⟩,⟨(R u76 Z821 76),(R (R Z1630 u64 64) u160 160),(R u15 Z2391 15),Z3811⟩,⟨Z990,Z1798,Z2626,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u92 92),Z1845,(R u120 Z2685 120)⟩,⟨⟨Z286,Z4121,Z286,Z286⟩,(R u120 Z1217 120),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨(R u76 Z548 76),(R u85 Z1493 85),(R Z2219 u108 108),Z3352⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4063 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z375 u136 136),Z4142,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1251 57),Z2048,(R (R Z3100 u92 92) u122 122)⟩,⟨(R u15 (R u14 Z621 14) 15),Z1541,(R u101 Z2322 101),Z3525⟩,⟨Z933,Z1735,(R u57 Z2490 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u37 Z1907 37),(R u63 Z2824 63)⟩,⟨(R u65 Z446 65),Z1320,(R u121 Z2093 121),(R Z3205 u122 122)⟩,⟨Z777,(R u63 Z1571 63),Z2372,Z3663⟩,⟨Z970,Z1770,(R Z2589 u122 122),Z4005⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4100 u62 62),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u120 Z2907 120)⟩,⟨(R u76 Z500 76),Z1384,(R (R Z2164 u108 108) u122 122),(R u120 Z3305 120)⟩,⟨Z830,Z1635,(R u63 Z2399 63),Z3821⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1808,Z2641,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4032 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1018,Z1814,Z2646⟩,⟨⟨Z177,Z4107,Z177,Z177⟩,Z1190,(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨(R u15 Z524 15),(R Z1392 u92 92),Z2170,(R u120 Z3310 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1647,(R (R Z2431 u79 79) u127 127),Z3866⟩⟩,⟨⟨⟨Z35,Z4051,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),Z1857,(R u120 Z2691 120)⟩,⟨⟨(R Z323 u5 5),Z4127,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1223 120),Z2020,(R u121 Z2944 121)⟩,⟨(R u76 Z593 76),(R u14 Z1506 14),(R u37 Z2278 37),Z3495⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),Z2471,Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u101 Z1890 101),(R u120 Z2790 120)⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,(R u121 Z1274 121),(R u120 Z2054 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u14 Z672 14),Z1553,(R u14 Z2336 14),Z3559⟩,⟨Z944,Z1753,Z2548,Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u101 Z1932 101),(R u120 Z2842 120)⟩,⟨(R u14 Z465 14),(R Z1339 u122 122),Z2117,(R u63 Z3226 63)⟩,⟨(R u15 Z786 15),(R (R Z1603 u79 79) u127 127),Z2383,Z3690⟩,⟨Z981,Z1782,Z2606,(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4037,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1027,Z1822,Z2677⟩,⟨⟨Z183,(R Z4112 u62 62),Z183,Z183⟩,Z1199,(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨(R u15 Z530 15),(R Z1470 u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨Z883,(R Z1654 u92 92),Z2435,Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),Z1867,Z2700⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4133,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u120 Z1228 120),(R Z2034 u56 56),(R u121 Z3029 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R u14 Z1517 14),(R u101 Z2307 101),Z3501⟩,⟨Z923,Z1724,(R Z2482 u108 108),Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1105 85),(R u101 Z1895 101),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1305,Z2059,(R u121 Z3150 121)⟩,⟨(R u14 Z684 14),(R u15 Z1559 15),(R u14 Z2347 14),Z3635⟩,⟨Z956,Z1757,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3998⟩⟩,⟨⟨⟨Z147,Z4091,Z147,Z147⟩,(R u85 Z1156 85),(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨(R u14 Z477 14),Z1358,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z793 14),(R (R Z1627 u28 28) u160 160),(R u63 Z2388 63),Z3773⟩,⟨Z985,Z1791,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u92 92),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2682⟩,⟨⟨(R u76 Z187 76),Z4117,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1214,(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨(R u76 Z542 76),(R u85 Z1482 85),Z2214,Z3325⟩,⟨Z898,(R Z1658 u92 92),(R (R Z2457 u44 44) u176 176),Z3904⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R Z3050 u127 127)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1533,(R u101 Z2316 101),Z3519⟩,⟨Z929,Z1729,(R Z2486 u108 108),Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨(R u65 Z440 65),(R (R Z1313 u58 58) u154 154),(R u57 Z2074 57),Z3198⟩,⟨(R u15 Z730 15),(R u63 (R u15 Z1563 15) 63),Z2366,Z3649⟩,⟨Z967,Z1762,Z2583,Z4002⟩⟩,⟨⟨⟨Z160,Z4097,Z160,Z160⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u120 Z2901 120)⟩,⟨(R u76 Z489 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2150,Z3302⟩,⟨(R u76 Z822 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u63 (R u15 Z2392 15) 63),Z3816⟩,⟨Z992,Z1799,Z2630,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),Z1847,(R u120 Z2686 120)⟩,⟨⟨Z289,(R Z4122 u62 62),Z289,Z289⟩,(R u120 Z1218 120),Z2009,(R u121 Z2940 121)⟩,⟨Z554,Z1496,(R Z2220 u108 108),Z3359⟩,⟨Z902,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z384,Z4143,Z384,Z384⟩,Z1256,(R u120 Z2049 120),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1544,Z2325,Z3545⟩,⟨Z934,Z1749,Z2511,Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u37 Z1908 37),(R u63 Z2826 63)⟩,⟨(R u65 Z447 65),Z1331,(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨(R u15 (R u14 Z779 14) 15),(R u63 (R u15 Z1572 15) 63),(R Z2377 u78 78),Z3665⟩,⟨Z971,Z1771,(R Z2591 u122 122),Z4006⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u120 Z2908 120)⟩,⟨(R u76 Z501 76),(R Z1388 u92 92),(R (R Z2166 u108 108) u122 122),Z3306⟩,⟨(R u21 (R u1 Z836 1) 21),Z1640,(R u63 (R u15 Z2401 15) 63),Z3823⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1809,Z2642,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4034,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1019,Z1817,(R u120 Z2674 120)⟩,⟨⟨(R u76 Z178 76),Z4108,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1193,(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨(R u15 Z525 15),Z1393,Z2188,(R Z3313 u127 127)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1648,(R (R Z2432 u79 79) u127 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z1860,(R u120 Z2692 120)⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,(R u120 Z1224 120),Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z596 76),Z1511,(R u37 Z2284 37),Z3496⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2475,Z3915⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R Z1102 u150 150),(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,(R u121 Z1277 121),Z2055,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u14 Z677 14),Z1554,Z2340,Z3603⟩,⟨Z945,Z1754,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u101 Z1933 101),Z2851⟩,⟨(R u14 Z466 14),(R (R Z1340 u92 92) u122 122),Z2124,(R u63 Z3231 63)⟩,⟨(R u15 Z787 15),(R (R Z1605 u79 79) u127 127),(R u63 Z2385 63),Z3694⟩,⟨Z982,Z1785,Z2610,(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4038,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,Z1825,(R u120 Z2678 120)⟩,⟨⟨(R u76 Z184 76),Z4114,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1205 u56 56),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨(R u15 Z531 15),(R u85 Z1475 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z894,(R Z1655 u92 92),Z2437,Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),(R Z1868 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4134,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1229,(R Z2035 u56 56),(R u121 Z3039 121)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z1522 u62 62),(R u101 Z2310 101),Z3505⟩,⟨Z924,Z1726,(R Z2483 u108 108),Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨(R Z429 u137 137),(R Z4158 u62 62),(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2064,(R Z3155 u127 127)⟩,⟨(R u14 Z687 14),(R u63 Z1560 63),Z2356,Z3641⟩,⟨Z957,Z1758,Z2573,Z3999⟩⟩,⟨⟨⟨Z151,Z4092,Z151,Z151⟩,(R u85 Z1157 85),(R u101 Z1937 101),(R u120 Z2895 120)⟩,⟨(R u14 Z478 14),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2389 15),Z3774⟩,⟨Z988,Z1796,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨Z190,Z4118,Z190,Z190⟩,(R u120 Z1215 120),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨(R u76 Z546 76),(R u85 Z1487 85),(R Z2217 u108 108),Z3327⟩,⟨Z899,Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z363,(R Z4139 u62 62),Z363,Z363⟩,(R u57 Z1245 57),Z2046,Z3052⟩,⟨Z618,Z1537,(R u101 Z2317 101),Z3521⟩,⟨Z930,Z1732,(R Z2487 u108 108),Z3987⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),Z1905,Z2806⟩,⟨(R u65 Z441 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2076 57),Z3200⟩,⟨(R (R u15 Z747 15) u143 143),(R u63 Z1566 63),Z2367,Z3651⟩,⟨Z968,Z1763,Z2586,Z4003⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4098,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1168 85),Z1957,(R u120 Z2903 120)⟩,⟨Z495,(R (R Z1367 u59 59) u155 155),Z2152,Z3303⟩,⟨Z823,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u63 Z2394 63),Z3817⟩,⟨Z1001,Z1800,Z2633,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),Z1848,Z2687⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4124,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1219,Z2011,(R u121 Z2941 121)⟩,⟨Z558,Z1500,(R Z2221 u108 108),Z3384⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),Z2463,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u37 Z1885 37),Z2753⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,(R u121 Z1265 121),(R u120 Z2051 120),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1547 u78 78),Z2329,Z3547⟩,⟨Z936,Z1750,(R u121 Z2516 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R Z2829 u56 56)⟩,⟨(R u65 Z449 65),(R (R Z1336 u92 92) u122 122),(R u121 Z2100 121),(R Z3207 u122 122)⟩,⟨(R u15 (R u14 Z780 14) 15),(R u63 (R u15 Z1573 15) 63),(R Z2379 u78 78),Z3668⟩,⟨Z972,Z1773,(R Z2592 u122 122),Z4007⟩⟩,⟨⟨⟨Z174,Z4104,Z174,Z174⟩,Z1180,(R u37 Z1961 37),(R u120 Z2909 120)⟩,⟨Z505,(R Z1389 u92 92),(R (R Z2167 u108 108) u122 122),(R u120 Z3307 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1641,(R u63 (R u15 Z2402 15) 63),Z3824⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1810,Z2643,Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
