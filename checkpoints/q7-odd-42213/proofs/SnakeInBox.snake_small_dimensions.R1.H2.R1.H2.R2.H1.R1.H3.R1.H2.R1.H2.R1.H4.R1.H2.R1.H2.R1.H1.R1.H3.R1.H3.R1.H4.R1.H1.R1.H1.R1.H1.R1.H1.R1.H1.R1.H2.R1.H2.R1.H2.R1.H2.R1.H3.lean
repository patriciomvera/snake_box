import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 3691307015) (lf 647245) (lf 139104127590573)) (node (node (lf 110510650499207) (lf 138550679928886) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 15101206735) (lf 136905708339384)) (node (lf 99516071190661) (lf 136351858475188) (lf 53332555816989) (lf 3277077)) (node (lf 120409073885339) (lf 680003) (lf 15504023779) (lf 3293533))) (node (node (node (lf 1597587) (lf 16643981342) (lf 1597587) (lf 1597587)) (lf 3288637449) (lf 1794243) (lf 17248936169)) (node (node (lf 96216999387271) (lf 16644595832) (lf 96216999387271) (lf 96216999387271)) (lf 3959857203) (lf 1794259) (lf 68727664771132)) (node (lf 47830433718279) (lf 16845856923) (lf 15101304989) (lf 3260711)) (node (lf 103914386186381) (lf 125907571875973) (lf 1062977070778040484) (lf 3187075))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 13758931085) (lf 1007667)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 32988906012692) (lf 52232641372183) (lf 1153058959534047422)) (node (lf 118209782145171) (lf 103916399665309) (lf 52232641437727) (lf 3277119)) (node (lf 88521223381137) (lf 98531217821735768159698950) (lf 9076870068535266164902) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 13893165199) (lf 2040055)) (node (node (lf 29139004465171) (lf 138553901154406) (lf 29139004465171) (lf 29139004465171)) (lf 34088551759894) (lf 8255152219) (lf 3227907)) (node (lf 101715631349911) (lf 34638576148511) (lf 6510329936) (lf 3260747)) (node (lf 1351717) (lf 40136939708425) (lf 1941739) (lf 15771828248)))) (node (node (node (node (lf 286727) (lf 1335326) (lf 286727) (lf 286727)) (lf 56628540137479) (lf 647235) (lf 1958119)) (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (lf 16040452239) (lf 14027432137) (lf 8389615675)) (node (lf 10537312389) (lf 4228358203) (lf 68725987057693) (lf 3211543)) (node (lf 981886983818403986) (lf 1728707) (lf 59930162520101) (lf 3342687))) (node (node (node (lf 2483101701) (lf 12214255651) (lf 2483101701) (lf 2483101701)) (lf 3221520392) (lf 5436448837) (lf 15906709681)) (node (node (lf 26939175854089) (lf 123158724870216) (lf 26939175854089) (lf 26939175854089)) (lf 92484965266054652776169490) (lf 14698569875) (lf 139104127525053)) (node (lf 47832446984211) (lf 8389107771) (lf 16980353229) (lf 3195179)) (node (lf 6936696433977169445004) (lf 8412634141899923931268) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 5436465223) (lf 67076786634802)) (node (node (lf 10134659219) (lf 15033262176) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 51682885550102) (lf 2105597)) (node (lf 963870385950048390) (lf 139100905971885) (lf 123710025195735) (lf 3227973)) (node (lf 88521156264080) (lf 127008023060679) (lf 16712016103) (lf 10200834072))) (node (node (node (lf 1677795335) (lf 136351522422836) (lf 1677795335) (lf 1677795335)) (lf 1433647) (lf 8781650092566125265038) (lf 2023655)) (node (node (lf 29139004465157) (lf 16913358972) (lf 29139004465157) (lf 29139004465157)) (lf 105015642742935) (lf 14967087323) (lf 3318163)) (node (lf 720660063086346376) (lf 12819292335) (lf 123710025113761) (lf 3211601)) (node (lf 6778429477) (lf 43985364631560) (lf 1941613) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 1597470) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 876635) (lf 1958063)) (node (node (lf 9887797121270329483268) (lf 15302418532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719377) (lf 123709085524113) (lf 16980598971)) (node (lf 1237015) (lf 4501284810151336230938) (lf 15101305051) (lf 3277083)) (node (lf 51131384569877) (lf 55530236715013) (lf 59380406698020) (lf 3309933))) (node (node (node (lf 4630814725) (lf 1335363) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 6241755205) (lf 1153052362330144976)) (node (node (lf 6493974569610265067656) (lf 15772221512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 14832672917) (lf 1139548160517701820)) (node (lf 47832446984199) (lf 4094074909) (lf 9298167940976811278492) (lf 3326251)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 60480052314150) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 6375989319) (lf 2023603)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 828761849185206420) (lf 999917328870719638) (lf 2105569)) (node (lf 13745371906056) (lf 1135011022429913260) (lf 15101321423) (lf 3162439)) (node (lf 303139) (lf 118211393151111) (lf 15638241481) (lf 10201096216))) (node (node (node (lf 40133852209157) (lf 109963377180726) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 53331750395977) (lf 16577781943)) (node (lf 86321931657363) (lf 9076626847213796245654) (lf 14967070931) (lf 3178765)) (node (lf 828750302635262088) (lf 4161241136) (lf 1153045214564942032) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 114912455614601) (lf 13429788191944845393964) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 15301640222) (lf 1204359) (lf 1204359)) (lf 1035923583015338118) (lf 1794253) (lf 131407143362735)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 6107619411) (lf 68727732019293)) (node (lf 17044108140551) (lf 16845873339) (lf 14832853149) (lf 3326245)) (node (lf 414364153013288972) (lf 125907840344261) (lf 128108474425509) (lf 3244399))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 14832771277) (lf 1153052362061512880)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834773) (lf 120960373522580) (lf 16040845503)) (node (lf 118207768879251) (lf 8389107741) (lf 53332690001999) (lf 3178813)) (node (lf 423355409148067854) (lf 56630151012359) (lf 128108608413863) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 14966989007) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 9076798001593970114710) (lf 17249018081)) (node (lf 1677885448) (lf 4228341791) (lf 1843297) (lf 3342663)) (node (lf 1351843) (lf 8486430125394151096454) (lf 893035) (lf 123155503644696))) (node (node (node (lf 4899086345) (lf 126456051843126) (lf 4899086345) (lf 4899086345)) (lf 4058562945784431820814) (lf 12396644407632502292496) (lf 141303956185273)) (node (lf 10537312403) (lf 136901614297269) (lf 16846119067) (lf 3293455)) (node (lf 10404369013426366930962) (lf 491568) (lf 1153045214564843680) (lf 3178845)) (node (lf 1026915284114751620) (lf 936859236700815496) (lf 16980484301) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (lf 6912663591) (lf 630851) (lf 9298226494919463764140)) (node (node (lf 110511187370119) (lf 13422362691) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 123709085573265) (lf 140754200363192)) (node (lf 10268876933) (lf 136351858475160) (lf 68725718605853) (lf 3293461)) (node (lf 102265051635858) (lf 811075) (lf 8634112179769926238370) (lf 3162463))) (node (node (node (lf 873787397950718084) (lf 16912449566) (lf 873787397950718084) (lf 873787397950718084)) (lf 3221536804) (lf 1925339) (lf 16040927441)) (node (node (lf 113811198713999) (lf 16912449603) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 1728659) (lf 68726725247036)) (node (lf 47832447000599) (lf 1548349) (lf 139103322218701) (lf 3309863)) (node (lf 121508719730843) (lf 15369609413) (lf 1044961022799544484) (lf 3219847))) (node (node (node (lf 13221798021) (lf 15302156388) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 15906611405) (lf 811091)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 51682885648454) (lf 1153056760510791870)) (node (lf 118209782145159) (lf 139100906021045) (lf 12913153249393756520526) (lf 3350935)) (node (lf 123705863938201) (lf 118211393167559) (lf 9076870067985174806694) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 16040845519) (lf 16712130791)) (node (node (lf 15944596496389) (lf 16643981419) (lf 15944596496389) (lf 15944596496389)) (lf 105015777091763) (lf 6376087635) (lf 3252619)) (node (lf 101715094462601) (lf 34638307647519) (lf 6510313552) (lf 3293515)) (node (lf 3557138469) (lf 44535120453641) (lf 1958123) (lf 136349643374616)))) (node (node (node (node (lf 548871) (lf 12080021534) (lf 548871) (lf 548871)) (lf 88859811120685952352403462) (lf 745551) (lf 16040911055)) (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715618958) (lf 15101206733) (lf 13946297033705294348346)) (node (lf 12147990677) (lf 4094124083) (lf 68725718491165) (lf 3227927)) (node (lf 119859250946194) (lf 1859779) (lf 55531981545509) (lf 3178861))) (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 6241787981) (lf 17248919761)) (node (node (lf 44533509398541) (lf 125357748158536) (lf 44533509398541) (lf 44533509398541)) (lf 12282405043) (lf 14832787653) (lf 1153060609606910172)) (node (lf 30238650327047) (lf 68723570860085) (lf 14832738461) (lf 3244331)) (node (lf 8117288054694580748428) (lf 1630279) (lf 60480052543558) (lf 9663922192))) (node (node (node (lf 4764803079) (lf 1335403) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 6376005711) (lf 2056439)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 423386199232135190) (lf 17249050849)) (node (lf 1253401) (lf 139100905971869) (lf 15101321435) (lf 3260741)) (node (lf 123156108116120) (lf 118210990497927) (lf 15638257865) (lf 10939990040))) (node (node (node (lf 40133852209159) (lf 138550545711156) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 1712209) (lf 2023639)) (node (node (lf 10182728842672787832836) (lf 138555109113976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7010591510958326464662) (lf 14832853203) (lf 3326211)) (node (lf 828750302635278484) (lf 105015844192430) (lf 141302345474257) (lf 3244369)) (node (lf 6778298373) (lf 43985364615176) (lf 68726792429645) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 13422362654) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 12175328519692063703106) (lf 16040714415)) (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 401453) (lf 14027399313) (lf 2056411)) (node (lf 17044108140563) (lf 12819341499) (lf 139103322218715) (lf 3293467)) (node (lf 51131384569869) (lf 11953832472922519257092) (lf 55531914428452) (lf 3342701))) (node (node (node (lf 9463472261) (lf 1597603) (lf 9463472261) (lf 9463472261)) (lf 876603) (lf 7315497029) (lf 1153052362330144944)) (node (node (lf 7674566190327676371080) (lf 136352864600136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 14765670596) (lf 1153060608667254972)) (node (lf 84022336846697872777953286) (lf 8389107765) (lf 1826911) (lf 3195187)) (node (lf 52231030431771) (lf 47833655336967) (lf 128108608643271) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 7449731143) (lf 2056419)) (node (node (lf 12013723795) (lf 15301697636) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 1108007568553951382) (lf 17249050873)) (node (lf 1677901844) (lf 1135011022429847708) (lf 14967070935) (lf 3211591)) (node (lf 319523) (lf 127007486173319) (lf 16712016073) (lf 13087473688))) (node (node (node (lf 4899020805) (lf 117659958689846) (lf 4899020805) (lf 4899020805)) (lf 4228243495) (lf 53331750395921) (lf 16577650871)) (node (lf 99516071190675) (lf 9076653869361651826838) (lf 16846151899) (lf 3293453)) (node (lf 1269787) (lf 507964) (lf 1013431976714698912) (lf 3162451)) (node (lf 125906229502117) (lf 128106595147913) (lf 16980484325) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 15435874334) (lf 1335431) (lf 1335431)) (lf 3288653861) (lf 1695939) (lf 16040960233)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318457409680) (lf 5839151123) (lf 68726792364093)) (node (lf 30238650343447) (lf 12819325107) (lf 139103053766813) (lf 3162407)) (node (lf 88521223397525) (lf 112713432342661) (lf 130307766132933) (lf 3285391))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 14027432077) (lf 1153051262549885104)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140480991253) (lf 14765555860) (lf 1153058960071049438)) (node (lf 100615582834823) (lf 68723570810925) (lf 53332690001951) (lf 3277117)) (node (lf 423372451913875478) (lf 56630687883271) (lf 9076870068535266394310) (lf 125353990062096))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 16040730831) (lf 1859763)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 34088551858214) (lf 1794139) (lf 3162371)) (node (lf 88520954929301) (lf 4228309039) (lf 53332690051153) (lf 3162443)) (node (lf 1368227) (lf 8486466157489704943750) (lf 909419) (lf 125354526933016))) (node (node (node (lf 4899151881) (lf 12214689846) (lf 4899151881) (lf 4899151881)) (lf 11879702695) (lf 123709085573321) (lf 140754200477928)) (node (lf 12147925139) (lf 136901614297241) (lf 9224371956933029675162) (lf 3178773)) (node (lf 10404369013426501148690) (lf 1597507) (lf 1153045214430625952) (lf 3195229)) (node (lf 1368103) (lf 1044945627757707400) (lf 16980484269) (lf 125354795368476))))) (node (node (node (node (node (lf 286725) (lf 138548935098396) (lf 286725) (lf 286725)) (lf 6912532487) (lf 745549) (lf 1957999)) (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 14027448465) (lf 2056315)) (node (lf 12147957909) (lf 136351858458776) (lf 68725987057741) (lf 3326229)) (node (lf 119857237680274) (lf 1614019) (lf 1876069) (lf 3211615))) (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 2550431752) (lf 1053962173398220994) (lf 17248919785)) (node (node (lf 113261375774854) (lf 16913031292) (lf 113261375774854) (lf 113261375774854)) (lf 3959873587) (lf 14698602707) (lf 139105067049149)) (node (lf 30238650327059) (lf 4094124085) (lf 123709890863261) (lf 3326247)) (node (lf 88521223348365) (lf 13758931077) (lf 1062975421309026468) (lf 3277179))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 5570207763) (lf 125359358771296) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 51682885648406) (lf 1126035162746568894)) (node (lf 819738705199775878) (lf 139100906021021) (lf 12913153249393756454942) (lf 3178821)) (node (lf 123705863938193) (lf 127007486189767) (lf 15638257893) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14966972559) (lf 16712130775)) (node (node (lf 29139004497941) (lf 16644923512) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091751) (lf 8255168603) (lf 3260675)) (node (lf 101715631349909) (lf 11732412989545260630046) (lf 123710025212113) (lf 3342667)) (node (lf 6778363941) (lf 43985364631620) (lf 1925347) (lf 138548666662936)))) (node (node (node (node (lf 548883) (lf 12214255646) (lf 548883) (lf 548883)) (lf 100617059360903) (lf 876623) (lf 16040911023)) (node (node (lf 900803497552822404) (lf 15033983072) (lf 900803497552822404) (lf 900803497552822404)) (lf 1450033) (lf 123709085556881) (lf 2072827)) (node (lf 12147925125) (lf 4094124059) (lf 12839366271999406604316) (lf 3277079)) (node (lf 1286173) (lf 1613893) (lf 59930162274341) (lf 3195245))) (node (node (node (lf 2483200005) (lf 548899) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 7315529805) (lf 17248886961)) (node (node (lf 44533509398537) (lf 126457259802696) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 14832787605) (lf 1153060609606910140)) (node (lf 47830836371463) (lf 68723570860061) (lf 16980353181) (lf 3260715)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 60480052543526) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 7449747535) (lf 2023651)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 846777897163571364) (lf 122609976631447) (lf 2105593)) (node (lf 13745439023113) (lf 139100905906333) (lf 123710025162959) (lf 3293509)) (node (lf 123156108116112) (lf 127007083520135) (lf 136904835915977) (lf 98966247473176))) (node (node (node (lf 4899020807) (lf 12214362166) (lf 4899020807) (lf 4899020807)) (lf 4228259887) (lf 53331750412361) (lf 2023607)) (node (lf 10182836929063844724740) (lf 9076653869361651925158) (lf 16846135515) (lf 3350935)) (node (lf 828746454143238280) (lf 4228358193) (lf 123709890896033) (lf 3260753)) (node (lf 55528894341157) (lf 128106595147973) (lf 68726792429613) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 14362001438) (lf 1335429) (lf 1335429)) (lf 819750800901554310) (lf 1695949) (lf 16040911055)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 401425) (lf 15101206673) (lf 2056379)) (node (lf 30238247673875) (lf 12685107379) (lf 123709890977949) (lf 3178789)) (node (lf 270231922305826828) (lf 11953940561512599404548) (lf 59380406452260) (lf 3162479))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 7315628109) (lf 1071986469257216176)) (node (node (lf 7674638247921714299016) (lf 138551887888456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 14765670548) (lf 17248805055)) (node (lf 84023517546408279781031942) (lf 4094009373) (lf 53332690034775) (lf 3227955)) (node (lf 52231030431767) (lf 56629748359175) (lf 131407277777095) (lf 109960827043856))) (node (node (node (lf 10134560903) (lf 100067638165556) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 7449862223) (lf 2056403)) (node (node (lf 12013756563) (lf 15772450916) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 1108003719927611542) (lf 141304224751841)) (node (lf 13745371906056) (lf 1564735) (lf 14967038159) (lf 3227975)) (node (lf 417827) (lf 127008023044231) (lf 1117020816129425608) (lf 109961363914776))) (node (node (node (lf 1677860873) (lf 123157516910646) (lf 1677860873) (lf 1677860873)) (lf 7449468967) (lf 53331750363153) (lf 2039929)) (node (lf 10268876947) (lf 9076653868811560468630) (lf 14967070875) (lf 3326221)) (node (lf 32437673631771) (lf 4161241136) (lf 1153045214564941984) (lf 3195219)) (node (lf 125906229436549) (lf 128106595131529) (lf 15906676941) (lf 109961632350236)))) (node (node (node (node (lf 1597575) (lf 876574) (lf 1597575) (lf 1597575)) (lf 2617548809) (lf 1794255) (lf 17248936173)) (node (node (lf 17043571204103) (lf 1925315) (lf 17043571204103) (lf 17043571204103)) (lf 1466419) (lf 12470404365078690807826) (lf 68727664902236)) (node (lf 47830836387863) (lf 12819325083) (lf 15101305037) (lf 3211559)) (node (lf 103914654638235) (lf 15369576645) (lf 128108474179749) (lf 3342703))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 14832738501) (lf 1007715)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 1761367) (lf 1153058960071049406)) (node (lf 118207768879239) (lf 68723570810909) (lf 53332689936415) (lf 3309885)) (node (lf 423372451913875470) (lf 98530627489893313900199942) (lf 9076870068535266394278) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 14966972615) (lf 1728691)) (node (node (lf 15944596496403) (lf 15772467302) (lf 15944596496403) (lf 15944596496403)) (lf 34088551858198) (lf 6376104027) (lf 3187075)) (node (lf 84122774184073) (lf 4228309023) (lf 53332622934096) (lf 3195211)) (node (lf 1466531) (lf 1646665) (lf 876643) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 15772074038) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 14027448521) (lf 1153058410315186360)) (node (lf 86321931657349) (lf 136901614280857) (lf 1810525) (lf 3195157)) (node (lf 102814874558611) (lf 565315) (lf 1859683) (lf 3244381)) (node (lf 3691372583) (lf 1044949476249747592) (lf 15906480301) (lf 126454307012636))))) (node (node (node (node (node (lf 548869) (lf 286750) (lf 548869) (lf 548869)) (lf 56628540203047) (lf 876621) (lf 1648378493627121710)) (node (node (lf 110510650499205) (lf 14362001475) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 123709085556937) (lf 8389615707)) (node (lf 99516339626117) (lf 1531963) (lf 53332555702301) (lf 3162391)) (node (lf 119859250954395) (lf 1630403) (lf 59930162520133) (lf 3318163))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (lf 3221536776) (lf 1679437) (lf 15906709713)) (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 14430134419) (lf 141304224522429)) (node (lf 47830836371475) (lf 4094124061) (lf 139103322218653) (lf 3162411)) (node (lf 121508719763613) (lf 15369543813) (lf 1062977070777794724) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 1695823) (lf 679987)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 101716973740181) (lf 47834259308566) (lf 17249050873)) (node (lf 963853893275631750) (lf 103915996946589) (lf 12913148743045081579550) (lf 3195205)) (node (lf 123705863905425) (lf 113812943986823) (lf 128108608659657) (lf 10200793112))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 16040714383) (lf 16712130743)) (node (node (lf 29138736029701) (lf 16912449643) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091735) (lf 6376087579) (lf 3293443)) (node (lf 6789122479188201341064) (lf 12819325111) (lf 123710025212065) (lf 3178833)) (node (lf 3557072901) (lf 40136872591368) (lf 2056427) (lf 10469228572)))) (node (node (node (node (lf 9518817198302440767492) (lf 548894) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 745539) (lf 1958095)) (node (node (lf 1155085) (lf 15301640259) (lf 1155085) (lf 1155085)) (lf 401455) (lf 15101206729) (lf 16980599003)) (node (lf 6641530511650192507012) (lf 4228341811) (lf 12839492372788972978204) (lf 3293463)) (node (lf 51131384569883) (lf 55530505183301) (lf 59380406698052) (lf 3244397))) (node (node (node (lf 4630683653) (lf 1597475) (lf 4630683653) (lf 4630683653)) (lf 385059) (lf 5436448781) (lf 15638077617)) (node (node (lf 97317584773257) (lf 13422649416) (lf 97317584773257) (lf 97317584773257)) (lf 12148170899) (lf 14161584277) (lf 1153060609606779068)) (node (lf 47832447049751) (lf 4094074925) (lf 139103053652125) (lf 3309867)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 56631426072614) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 5436465167) (lf 2023635)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 846777897163571348) (lf 1108007568553951430) (lf 17249018081)) (node (lf 13745371906056) (lf 851282596235411612) (lf 15101321431) (lf 3342661)) (node (lf 1335331) (lf 127008023109831) (lf 16712016101) (lf 100065759117336))) (node (node (node (lf 1677795333) (lf 13087719478) (lf 1677795333) (lf 1677795333)) (lf 3288719375) (lf 53331750412305) (lf 16577781975)) (node (lf 10182836931262867980292) (lf 9076653869361651925142) (lf 14832853147) (lf 3211529)) (node (lf 828750302635278472) (lf 4161241136) (lf 141302345474209) (lf 3293521)) (node (lf 55528894275589) (lf 110514274869385) (lf 13429720636300764741676) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 15033171998) (lf 1597573) (lf 1597573)) (lf 1035927981531652258) (lf 1679555) (lf 16040911023)) (node (node (lf 112710479126669) (lf 876611) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 1728595) (lf 2072701)) (node (lf 47830433718291) (lf 12685107355) (lf 16980353243) (lf 3309861)) (node (lf 414347110381682700) (lf 13758963909) (lf 130307766132963) (lf 3211631))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14027432133) (lf 1153052362329948336)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 14094467220) (lf 16846282943)) (node (lf 100615582834835) (lf 8389107757) (lf 53332690034719) (lf 3309875)) (node (lf 279240221072211982) (lf 56630687948871) (lf 131407277777063) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14027448519) (lf 2056371)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 1108007568553853078) (lf 17249050849)) (node (lf 1677901832) (lf 4228341815) (lf 1008928926708973774) (lf 3293511)) (node (lf 811043) (lf 7896134315035445444742) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 125356540198966) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 12396576851988690042896) (lf 136905775456441)) (node (lf 99516339626131) (lf 101717107974297) (lf 14698569883) (lf 3211535)) (node (lf 50029859676187) (lf 507952) (lf 9445746397716005126304) (lf 3277139)) (node (lf 810742502000967812) (lf 1044949476249747652) (lf 15906676909) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 1925150) (lf 1335443) (lf 1335443)) (lf 3288653833) (lf 1925327) (lf 16040960209)) (node (node (lf 9961593105863934074886) (lf 16643981379) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 1761491) (lf 68727664902204)) (node (lf 30238247673863) (lf 12550824091) (lf 16980386013) (lf 3227943)) (node (lf 121506840682651) (lf 13490495621) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 15906480325) (lf 1007699)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 32988906012708) (lf 47834326425623) (lf 1153058960070918334)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 52232909938719) (lf 3211583)) (node (lf 423372451913842702) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 15771762704))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 16040714439) (lf 1126035161941164210)) (node (node (lf 29138736029715) (lf 136354877866086) (lf 29138736029715) (lf 29138736029715)) (lf 30239925518358) (lf 6241869907) (lf 3195139)) (node (lf 88520954929289) (lf 4228243487) (lf 6510329948) (lf 3244363)) (node (lf 1859747) (lf 44535120453701) (lf 1007723) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 136351656640566) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 114912858284177) (lf 140754200477880)) (node (lf 10537345173) (lf 101717040857240) (lf 68725987057755) (lf 3227925)) (node (lf 120407060603027) (lf 581699) (lf 6913040483) (lf 3277149)) (node (lf 6912598055) (lf 1044949476249731208) (lf 139104127590605) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca345c5df0d15 0xec426148ed86ba 0xedc29c84c291df 0x23ce296880291e3) (w 0xbae175865105e5 0x13c417a84cd0aad 0xaac17742f38cba 0x13c62208098899b)) (q (w 0x133a47ac53b0991 0xb7a47bc66b0aaa 0x132247cc5af0c8a 0x10f40d748fb8762) (w 0x1bc00741af8882 0x195435d48fd80d2 0x1041d448ff8c9e 0x1aac25984b50be6))) (q (q (w 0x60a480c4a10d1e 0x62a481c19b0196 0x6ac0d88905862e 0x242603b8156920f) (w 0x1312485c64105b9 0x195425a490d8c8e 0xb72488c6ab121f 0x24560978913853e)) (q (w 0x134a48bc68d0d55 0x4bc26349198cd6 0x134432784d69237 0x4341cf84b689a3) (w 0xb0248ec65509af 0x23d248fc33101ca 0x1e6c39048f5823a 0x248636389168e43)))) (q (q (q (w 0x12d2491c57f0b55 0x198433f4925820a 0x24a63d1875c924f 0x19ea495c68d0d5d) (w 0x17cc2cf492d8d8e 0x24c61e484d4925f 0x1ab2499c3970965 0xf2c26849358d1a)) (q (w 0x24e6365892a926f 0x1a0a099c7090265 0x4143f647098ba6 0x24f61cb84ba9277) (w 0xb0a49fc48f0af5 0x41442a4941853e 0x25162f986b29287 0x1d8a374c6e90e1d))) (q (q (w 0x8d4209872f0f0e 0x178c30882468e1f 0x2526332867e928f 0xb3a4a5c6670cfd) (w 0x8a4a6c0fb055e 0xf2c011494f81f6 0x13f419186ae92a3 0x1cc24a9c197032a)) (q (w 0x12d2398c2350dda 0x19b41774955893e 0x2566322859292af 0x1c2a4adc34b0d5d) (w 0x3fc49d470b8f3e 0x257629684b49277 0x8a4afc2ab059d 0x1aca450c84f1142))))) (q (q (q (q (w 0x12ea297c52f0bf2 0x25861cb852b01f2 0x256e296868d12b5 0x19f24b1c367048d) (w 0xe1c4a849658d8e 0x259e0e1881692a3 0x5a24b4c5e90d65 0x1974178496b8386)) (q (w 0x148c2b8496d8c9e 0x25c633682f092df 0x15d2397c72f0469 0x5fc27d497389de) (w 0x2044011417f8952 0x19cc17848119012 0x25d60ed81dd1056 0xa7c4bbc3310581))) (q (q (w 0x25ee14f82c092f3 0x253a4bec1e90589 0xcc44be494f821a 0x2606276865e92ff) (w 0x5a24c1c52b1279 0xa341bc49858116 0x11ac03383fe930f 0x262e1d384b69313)) (q (w 0x1f1a4c6c49f09a5 0x263e3e2833911da 0x26463e682f90f9d 0x264417d82fd10a9) (w 0x264e34286a09323 0x5c24cac1e9057d 0x1e84393499781fa 0x266e1ce85a29333)))) (q (q (q (w 0x24411a89990de1 0x266632086a08de3 0x1b124cec35505b5 0x24a43cb499f86aa) (w 0x13f425949a18826 0x269619c83789347 0x198c4d3c6cd0cf5 0xa7c16d49a98b72)) (q (w 0x26b634686ba9357 0x1b824d7c0790f4d 0x3c39589b18f3e 0x26d61a482469367) (w 0x12e24dbc1e90445 0xd0c4da49b989fa 0x3c4d8875e936b 0xc411249b18826))) (q (q (w 0x26f614f82be9377 0x16424dfc79f0ebd 0xc8c16749c18c7a 0xd141a682469387) (w 0x27160f48592868b 0x197a375c6ed0dd5 0x1a3c32f46ed8562 0x18e412c8630938f)) (q (w 0x2726331867a84b3 0x272e31882590c05 0x91a4e6c27b0429 0xccc1bc49cf8d2a) (w 0x274e03d83e893a3 0x55a4eac29f05bd 0x276603d89d7823a 0x4440ab49db9016)))))) (q (q (q (q (q (w 0x277e235856293bb 0x278637186e1001d 0xf9a4f1c07502ad 0x1cc43ce49e580f6) (w 0x27a6088815293cf 0xb324f5c4330d39 0x26cc11a49ed8556 0x27be2f4869c9367)) (q (w 0x158a4f6c1f313d9 0x1cac11a49f188ea 0x27ce31e858e8e57 0x91a3afc75f0825) (w 0x5624fac3470682 0x96c16749f780ce 0x27ee04a826693f3 0x1b8637186e111f9))) (q (q (w 0xb82371c2f90999 0x1b6c00748fd8236 0x48c26346db8dba 0x27f608884c88dbb) (w 0x157a4e7c5e7139d 0x47c0ab49ff8a66 0x280e06d81529403 0x1af2502c35d05c1)) (q (w 0x76c4e64a078d1a 0x282608e880c939b 0x562505c0e702b1 0x191c16f4a0d80e2) (w 0xe9c2d14a0f898e 0x284e03d81569423 0x267a50ac1e90449 0x25405b499f8d0a)))) (q (q (q (w 0x28664cc82c0942f 0xb0250dc29d0581 0x29250ec0e50666 0x266450e4a1f8506) (w 0x2872510c3330a12 0x4744094a1d853e 0x289614c80b69447 0x12ea513c0e502b1)) (q (w 0x275c4114a29874e 0x1ec0ac4a2b80f6 0x204a517c0db145b 0xd541b94a3180f6) (w 0x285251ac6c51467 0x276c42d4a3780f6 0x28ee47a880a9473 0x2ca51ec53b1015))) (q (q (w 0xd741bb4a3f810a 0x290e1ae89aa9483 0x151c20989290f09 0x28fe0498a3e9253) (w 0x1b121a8c31706a1 0x8fc34a821506ce 0x4442634a4583b6 0x292614a8378948f)) (q (w 0x19f2525c25b06a5 0x1ec1134a4d85f2 0x29461c684ba949f 0x12da529c35d102d) (w 0x23b440b4a55893e 0x2966322859094af 0x6c0a34a5b8586 0x190c2d54a5d803e))))) (q (q (q (q (w 0x12441fc4a5f898e 0x5d40bb870e94c3 0x4c008814682eb 0x298e30b824682ef) (w 0x1352532c54d099d 0x299e3398141094e 0x2282534c49f09a9 0x16dc31d4a6b8282)) (q (w 0x4440a84a6d8c6e 0x1ec03a87b482a3 0x29c61c685a494df 0x1d1a539c57f0b59) (w 0x29d63b487478f46 0x8ec15681f90599 0x18c03282f094ef 0x29ee32185ae94f3))) (q (q (w 0x16f24a7c387129d 0x17343404a7d8b02 0x2a06140821894ff 0x2a0e32e896d05de) (w 0x16b2542c2030b61 0x29e45404a8783f6 0x4fc26a82f105de 0x5c401b82d09503)) (q (w 0x4141684a898202 0x2a36243857a9517 0x1ab2547c5d31161 0x12042bc4a918bd2) (w 0x2a0409f89749527 0x12042a6857892eb 0x265e04489969503 0xbc254ac3ab0b85)))) (q (q (q (w 0x2a5e09f84d50b72 0x2a660fd811105e1 0x12ea54dc039096d 0xc4c5254a9d8072) (w 0xb3a525c2d1059e 0x83c1764a9f820a 0x2a8e24b84c69543 0x164a552c51f0d65)) (q (w 0x18410a4aa7871a 0x1ab2174c28105d2 0x1642df4aa98be6 0x2ab608284b69557) (w 0xfaa557c6530d79 0x127c5564ab1871a 0x1bae375800e9567 0x134255ac6690b79))) (q (q (w 0x19bc2df4ab78a9e 0x131a55cc5810b8a 0xec42d84abb8762 0x18443048218957b) (w 0x2afe33686bd05da 0xd4a4b1c36912c5 0x7d41684ac1847e 0x1af414282ec9587)) (q (w 0x2b16336868d06d2 0xb42550c6711541 0x153c48c49f993f2 0x4c0088148958f) (w 0x2b2e2b781709593 0x16ba566c9630999 0x2b461d88acf8afe 0x26d2566c66d1599))))))) (q (q (q (q (q (q (w 0xff2569c2ab158a 0xbb256ac48f0b96 0x147c25a4ad780c2 0x2b6e2c085ba95b3) (w 0x2b7644083390fdd 0x1b0c35f8611139d 0x22d419c87f495bf 0x104c4df874895c3)) (q (w 0x208c0978880937f 0x1b0432586c295c7 0xaac15781488d83 0xec12e81f88d87) (w 0x13c601e84f095cb 0xba202ec05d143d 0x76457242e983b6 0x85e0ed8216943f))) (q (q (w 0xf6a15ac1dd0569 0xe1c1ec43db870e 0x160e1c5858287b3 0xea21ebc38707ad) (w 0x76c10a43a9870a 0x8660ed8218842b 0x7e2301c5e10c05 0x7640fb41f983b2)) (q (w 0x1b8e33386e283ef 0x2932572c6650cf5 0x17642f84a4d8cce 0x17be2ec85ee8be3) (w 0xaa2105c1d30415 0xe0424e42a983aa 0xe561be8394893b 0xf021dec37f0779)))) (q (q (q (w 0xdfc1df43c186fe 0x181e2ed8606877f 0x7c21c9c37d0725 0x70451f41f183a2) (w 0x29fe3318a7e947f 0xbca502c12f1409 0x90c53b42f38c9e 0x2a0e3278a8294ef)) (q (w 0x157a480c4211201 0x19bc54b4ae78a12 0x25d616b8974952f 0x3a373c6e7001d) (w 0x1b9400746df8dbe 0x1b963938234801f 0x8d2393c7290469 0x1cd415442358e5a))) (q (q (w 0x1cb639982a88e53 0x104a154c7370551 0x1d7420947338eb6 0x1cde3b084128e6b) (w 0x104a3adc7630825 0x1ddc24e44138eca 0x1d863ba849c8ebb 0x1a2a24ec7730939)) (q (w 0x1e84383468b8f4a 0x1c6e3d0871a8e0f 0x1e0a3a8c7a10ea1 0x1e843ca47638f42) (w 0x1b963d086e48ecb 0x1272399c7a10e65 0x1e8c37e449d8f42 0x1dce3d1877a8dfb))))) (q (q (q (q (w 0x1b7a3bac7a30f19 0x1e8c39346df8f46 0x1cb63d1872c8e4f 0x1d8239ac7a30e69) (w 0x1e7c37f47618f46 0x1c7e3cf871e8dff 0x1d523a4c79f0e91 0x1e7c39447558f3e)) (q (w 0x1d2e3cd874a8e53 0x3a3b6c79b0ed9 0x1e6c11a400f8f36 0x1cde3cd8736846b) (w 0x1be2379c7870de5 0x1e1c38146f98f0e 0x1c4e3c387128e07 0x1d5a3a6c7870e99))) (q (q (w 0x1e1c3b747578f0e 0x1dde3c387808edf 0x1d6a373c7870dcd 0x1d0c38c475b8f0e) (w 0x1c963a187248e33 0x1bd2382c7430e09 0x227401146f58e86 0x106e20d80228e87)) (q (w 0x8a1c4c3890045 0x20bc0114385870a 0x1e0644d80228ef7 0x8a1bdc37b0045) (w 0xe2c0114387870e 0x105e20b80228717 0x8a210c4210045 0x221401147839122)))) (q (q (q (w 0x1e3645280228f0f 0x8a3cac8890045 0x2254011479b90de 0x1e863e980228f3f) (w 0x8a3d1c88d0045 0x1fcc01147a590b2 0x8601084248047 0x10923e9c8330849)) (q (w 0x742124017802e 0x109642687d2803b 0x160a3a1c84d0e85 0x73c3bd458383be) (w 0x1e0642587808ef7 0xe2a1bdc83106f5 0x210c3c1438b83be 0x1e1e41b87868f07))) (q (q (w 0x1e523c6c8530f19 0x20ac3cd47959076 0x1e7e423879e8f37 0x1e8a3d0c7cb0f41) (w 0x209c3d247a3907e 0x8e3f580228f4b 0x25d23e9c4191201 0x7a452d47f38ce6)) (q (w 0x7400b8388905f 0x128c47f860f1067 0x1a8c2f485a490b3 0x12ec25b84fd0cb2) (w 0x22161ae891490df 0xafa444c1e90b29 0x20ca446c1e912b2 0x17842fc88590aa2)))))) (q (q (q (q (q (w 0x12d448884a30942 0xe7c1c448338a3e 0x147c25a84bb0946 0xcc4199880490b3) (w 0xa8c15089b29123 0xb1416081e7112b 0x17441ce83fe9137 0x2282452c48f113b)) (q (w 0x239400b801d0042 0x4ec09b838491cb 0x4ec09b88a09203 0x296652c82be92eb) (w 0x296e1ae812f05b9 0x2ba62a585510039 0xb3a575c2630d5d 0x195c34a89f906a6))) (q (q (w 0x2bbe4b1895695db 0x1c3a578c33106f1 0x164c2ec824f0866 0xec44314af38b22) (w 0xa1c1b54af590b6 0x2bde34689ad0d7e 0x132424d83b313c1 0x14fc3ad4af9898a)) (q (w 0xce43f64afb8a82 0x12042b84afd8666 0x128c1c24aff8aa2 0x2c0e25d89251603) (w 0x2c16409835d10e1 0x23b2583c38d0b1d 0x4dc3d24b098672 0xcc44764b0b8276)))) (q (q (q (w 0x2c3e08d8820961b 0x12e2588c52d0d5d 0x44426a4b13871a 0x2c5e01f82cc962b) (w 0x1a7253bca77055a 0x164a58cc5910c7a 0x8144d94b1b83c2 0x1a3435f4b1d83fe)) (q (w 0x2c860fd8222963f 0x29de1568a77059d 0x562591c11513c1 0x80c5394b2581c6) (w 0x2ca629b855e964f 0x2cae0ab82d9044d 0xb6c0f582a51365 0x7441114b2d844a))) (q (q (w 0x3c3864b2f83a6 0x134598c1350e1b 0x2cd615382dc9667 0x19ac58f4b37822a) (w 0x2cee2c586489673 0x239259ec11302a5 0x191c16e4b3f8aa6 0x2d0e0f082d29683)) (q (w 0x1cea5a2c6910d5d 0x1c025a3c33f046a 0x110404d4b49801e 0x2d2e08d81568883) (w 0x89c06e80e31665 0xe4a599c15902ae 0x2d362c7859103d6 0x14b45a7c10b0969))))) (q (q (q (q (w 0x3740a94b51893e 0x1b843954b53822a 0xddc1ab835b1656 0x2d4c5978379066a) (w 0x2d1e1298b468dc3 0x15fc5a9c2030b5d 0x3ec086837a96ab 0x2d661ae880e96af)) (q (w 0x2d6e1bb835d1029 0x1aba5aec3c707f1 0xf0c47b4b5f8886 0x2d8e294893296c3) (w 0x2c3e03d8b0f02ad 0x1b9a5b2c10d0969 0x80416f4b6781ba 0x1a408c815696d3))) (q (q (w 0x75c2c8884096d7 0x47c5914b6d83a2 0x26e606d89b89647 0x239a58acb1502ad) (w 0x2dbe2ec85df0d3e 0x1a725b8c0db0969 0x1bc1c94b738bbe 0xdda5bac2290b2a)) (q (w 0x1a243504b7784ee 0x1b12196c32d16f3 0x36c25b4b7b8cd6 0x29ae0a18a6a96fb) (w 0x5625bfc1191361 0xaac1814b8181b6 0x8925c1c2d505a6 0x2e160348157009a)))) (q (q (q (w 0x2e1e399878b0be1 0x2e1a5c4c06f0449 0x2e2e1278b878bb2 0x16525c6c1e10449) (w 0x1ccc3b34b8f805e 0x2d325c9c4771723 0x1da43a387350706 0x86c16d4b9588ee)) (q (w 0x2e5e2c785950c8a 0x1d3a5ccc24f0be1 0xdf401783930dd6 0x2e762ee8b4c9737) (w 0x1d1c3ba8b99172a 0x26325cac4770ed2 0x1b244d64b9f8ce6 0x19bc5d1c6091743))) (q (q (w 0x2e8c40d4ba590f2 0x2d342bf8ba50ce6 0x14dc3a387751732 0x14cc23b8b950ed2) (w 0x26325d1c3dd0896 0x2e940ab86730222 0x163c2ca857f0442 0x14cc5d18429085a)) (q (w 0x55c10f82de9747 0x2ea60178158974f 0x1b7c0f5806f0b2a 0x19145d38115023e) (w 0x1dd45cc8b6d169a 0x2e543b4840f0e8e 0x1e142a34b4d88ee 0x45408f811b0dbe)))))))) (q (q (q (q (q (q (q (w 0x2db432281eb174e 0x10a4216858f0b2a 0x2e8c5a68403080a 0x158c14a83dd0896) (w 0xdf44f24b958abe 0x17742c84ba386fe 0x197c30485829757 0x19ac36489ad0556)) (q (w 0x22c4438849f0d1a 0x13c2c689e4975b 0x14dc3838135170a 0x93c2f88b870f16) (w 0x55c0ac80bf1746 0x1b2459c470780f6 0x2ec640e8928975f 0x16542ee83911361))) (q (q (w 0xc8c5c181e10b22 0x2ec40da811906e6 0xe4438649b18296 0x2e8c5c28595026a) (w 0x1ec0ab8159017e 0xc3c394872a8e1b 0x178c14289b48e53 0x2cec4f24bb383b6)) (q (w 0xdcc3948b31009e 0x7840f58b830646 0x14dc27184e50e1a 0xa3c14989b10822) (w 0x36c05f870716da 0x11c45d1815902ae 0xadc0a58bad00f6 0x2e5a59dc44b0a66)))) (q (q (q (w 0x10a421686bf06aa 0x2d34364868d0cd6 0x1b6c0ea8648972f 0xf044f283910b0e) (w 0x1d941478607164e 0x1e2c27184e50ea2 0x112c12785f1170e 0x47c0ac80bf1746)) (q (w 0x1b7a2c3c07b02ae 0x17743c2858f0722 0x3ba5d6c9290a8e 0x1b9c380872f064e) (w 0xb641c88373001e 0x2ed605f82250b2a 0x2cb437383570e5d 0x10445da821b03d6))) (q (q (w 0x2db41478293175a 0x2fc08f811b0b0e 0x11c45d1815902ae 0xa5459d8b9700f6) (w 0x112c29982b7172a 0x16ba2c3c5630abe 0x2e9c470821f0c8a 0x4441d583c902ae)) (q (w 0x2cb624f898d099e 0x135c0a181410f19 0x24a259dc49f131a 0x1ca43244b7f96fe) (w 0x162c5c1832306e6 0x138c272870d03c2 0x27941c88b7f0a6e 0x2fc08884d90756))))) (q (q (q (q (w 0x5640ab870701b6 0x2cec45a807b08e2 0x112c15b814b1102 0x127c451885111ce) (w 0x14cc149828f0cd6 0xa94193831089c7 0x1c0439780ef06ae 0x27941c8800f0dce)) (q (w 0x24a41d584e709ca 0x44408f811b09b2 0x11c40ac8157017e 0x138c59688b500f6) (w 0x127c335828f0526 0x161c47388511146 0x158c2af85330896 0x9ac1704311856e))) (q (q (w 0x7ac11244e384da 0x161e2ec8b7289cb 0x162e0e981d10449 0x17b4383c24d0d45) (w 0x1ca61948b788e1b 0x4d44f28b270781 0x1922596c0010722 0x27cc34e472d8e5a)) (q (w 0x3ba59dc5eb0852 0x14dc3508339165a 0x55c38780bf0d0e 0x181c03d8ba302b2) (w 0x1d5c3b7879d08ee 0x1cbc39887030dd2 0x158c59d844b0b0e 0x29d423b476f8e52)))) (q (q (q (w 0x164c03d839314eb 0x140e881d70b16 0x1c3415b828f0ede 0x1c362b18b3b0896) (w 0x3ba596c5890c91 0x19ac4c64b499692 0xc4414a870c96e7 0x1c360f08b828623)) (q (w 0x2202188c3110abd 0x13c2d74b95974a 0x9c41358a72972f 0x2eb62bf8590974b) (w 0x11445dac4550b55 0x56403d8392976f 0x2ee63758b490e9e 0x1baa5d4c06f1751))) (q (q (w 0x7ac0ac8157017e 0x1345cb4bbb8442 0x2ef62148392972f 0x18e25dfc42d1731) (w 0x15fc2c74bc18c12 0x2f1603d82249787 0x2e225c7c1eb171d 0x1e2c3c986db1776)) (q (w 0x2eee5b58bba9713 0x2f1e205840508ed 0x16441168435170d 0x10d42ca4b8795e6) (w 0x3742874bc98862 0x1cdc4f0877f1797 0x195c3574bcd8ebe 0x10d45c54bcf85a6)))))) (q (q (q (q (q (w 0x2f4639887929717 0x3ba5e9c5d91732 0x1d8c2a34bd58a02 0x2d2407781190df6) (w 0x2fc26e84010a0e 0x2e2c5c78b7e97af 0x1baa5ecc0bf09ba 0x24a42098bcd167a)) (q (w 0x1df42874bcd89ba 0x2e6c1c980dd0e92 0x1ec5cd85928efb 0x55c0a98645054e) (w 0x2f6e5e48b85174e 0x2ec44d88b6b1735 0x2f645c585dd0b1e 0x55c0ac80bf01b6))) (q (q (w 0x124c31a49b189ba 0x22d430485cb1717 0x16ea5d8c7c311c2 0x2f6630485cb0792) (w 0x2e525eec57f172d 0x14f45988bdd173e 0x7ac18885331362 0x55c0ac80bf0222)) (q (w 0x2e7439a49b18442 0x1d1c3ba8bd51732 0x1bf623b87690dfa 0xe345cec49f0971) (w 0x13c5efc9e5173f 0x2fc06d84fd1662 0x104c36488e697c3 0x2eec007870117aa)))) (q (q (q (w 0x7ac15b8be116d6 0x8840ab8159017e 0xbd45d98a0697c3 0x2f8e191837306aa) (w 0x208c5e7c2ab179e 0x2f96088880d0ce6 0x239c43d866b179d 0x3c3808bd50826)) (q (w 0x2f845f28b6b1776 0xa5427e82b70dfa 0x36c08881eb03c2 0x8840ab8159017e) (w 0x2eee36488228dfb 0xd641b9830d0379 0xc365b589e10e56 0x113c1868bbb17c9))) (q (q (w 0x26c42b086fd081a 0xa4c147831109fa 0x2fc06d81eb03c2 0x1bf6110815702b2) (w 0x1bf42158bd70ac1 0x8840f5815702b2 0x2e1a37ec311056e 0x2f2426e8bcd0bba)) (q (w 0xe4c5cc85949363 0x11dc3b487470eea 0x2e144d885610eeb 0x55c037807b1792) (w 0x2e243bb8bca970f 0x1df42ca8b990f22 0x1bc10f8b870816 0x2e140ab815300f6))))) (q (q (q (q (w 0x2f243ba4b879792 0x2e265d6820a8eeb 0x1b7c3c9871d1732 0x8940ac80bf0dd6) (w 0x26c43ba85609797 0x16ec2be85908eeb 0x18242e583c90bd2 0x1b2447088b51762)) (q (w 0x26c61468b950ce6 0xd545cac32306e5 0x208c3468b390d5e 0x14f42288acf1362) (w 0x2cc24d8c4fd0a66 0x2f8c3574bb1861a 0xaac5dd88230d1a 0x2ec4089880d0ce6))) (q (q (w 0x10344d88561089e 0x2f2c03d821f0eea 0x2f245c2829309fa 0xa541478b870222) (w 0x1e2c38d820a8eeb 0x16542c98b990afe 0x1dd40378ba9044a 0xc4437e8b851792)) (q (w 0x207439546fd851e 0xb54191837306ae 0x47c08d80db13c2 0x7ac0ab8159022a) (w 0xa4c14781e10442 0xdcc1938bb88e37 0x16442ee872f06ae 0x1b9c3c98b990b2a)))) (q (q (q (w 0x2f24149828f0dd6 0x15844f28b4c8eeb 0x143c20584dd0782 0x1e2c3c887510eee) (w 0x165410180e31732 0x1bc5d4822502b2 0x2f245c381150eea 0xb5c181871b170a)) (q (w 0xc4415b814b0dfa 0x1aaa205c28f052a 0x1bf6364868d0bd2 0x163a38dc85116da) (w 0xdf41c188a30dfa 0xc4427e871b0816 0x1bf62ec8baa8817 0x1c6e2f6824d0d3d))) (q (q (w 0x1fc43a8c49f169d 0x127c0858b128eeb 0x75c3f485931363 0x1a645964b4d83a2) (w 0x27ce4f9869e8d33 0x1582596c46d07d1 0x27d25c3c54708ee 0xc3c34c4bab841e)) (q (w 0x1b94194837313e6 0x14141c98b87081a 0x13f42848b4d09fe 0x1d2c3b68bdf0ec6) (w 0x1c0408c804f093a 0x2fc0778b490df6 0xa3c0ab815901b6 0x92c11081eb052a))))))) (q (q (q (q (q (q (w 0x1dd45a684ff056e 0x2d2224ec4fd0a12 0x113c2b0474b817e 0x2cc4209853d061a) (w 0x10c1c249f38dd6 0x2eee34d85949763 0x44c5e5c7510fcd 0x1dd427f850513e6)) (q (w 0x1bf427e8509169a 0xd6409a4bcd970a 0x1c7439187270dd2 0x15fc34d820b06e6) (w 0x2ea411285930b2a 0x2f3437e800300de 0x2e1427e8509169a 0x13f42848bca8007))) (q (q (w 0xca41ac83728dd3 0x158422781b8979b 0x2f3e5e6870f0a7a 0x1bc5a480c10dd2) (w 0xadc001815702a6 0x2d343ba84ff0a0a 0x2e1437e84fd0a12 0x19141ab82da8007)) (q (w 0x5642c9872f043e 0x1bf43a58bb90dce 0x1ba608a8293051e 0x165416c869b06e5) (w 0x1ba40378ba9044a 0xa4c5c2800317b6 0x2d3428282b7051e 0x127427e85090eea)))) (q (q (q (w 0xfaa001c3110816 0x270438d431188ea 0x1d443fd440b8bda 0x127627e80030a12) (w 0x12d41e580fb0f05 0x1ba624f84d509ae 0x56405f80e313e5 0x44437488ab00f6)) (q (w 0x19cc447884111a6 0x2dc40a9471b90ee 0x1cca5a6c49f13e7 0x7c41f4871508da) (w 0x1a40278b851156 0x44438d86e90002 0x1fec2808507169a 0xadc147829316a2))) (q (q (w 0x19cc27e888f11a6 0x17ec0fc471b90ee 0x2ea608d881896a3 0x1c6e38d84fd169a) (w 0x2362500c0691401 0x1276001849d0e36 0x1e0c03d84d71155 0x4440a1814102ae)) (q (w 0x1c6e339898d093e 0x80c5dcc02d0449 0x1bc468815917ab 0x4544c686e70cde) (w 0x280444788410222 0xa9c03786e697af 0x1cbc5eb8ba702ae 0x2804447884111a6))))) (q (q (q (q (w 0xa945d48ba697af 0xa3c38d887717ae 0x1c6e2af85330526 0x5c010801d0f05) (w 0xc24e871a974f 0x12762f7869c8007 0xd92383c24f0e0d 0x44c186471b836a)) (q (w 0x113c5ba81eb06ca 0x1cfc38d856108da 0x1c3c37287270e8a 0xde41bb8309165e) (w 0x1c6e0858b82861b 0x2f2a5d4c6090d89 0xc361bb830d06be 0x1c9c5e7873f06c9))) (q (q (w 0x9cc38682229797 0x2d240608bcb179f 0x54c037806901b6 0xadc0a5830d02ae) (w 0xddc1848323165e 0x163a186c379066e 0xc342ee87ff1362 0x141427f85090d36)) (q (w 0x2e22186c37909fa 0x7941298223170a 0x1cfc3a087270e42 0xde41848365165e) (w 0x1c943a7472186ee 0x8a2392cb750416 0xc3239fc1eb00de 0xc3627e85090eea)))) (q (q (q (w 0x1b9c19f80dd1679 0x2cf6372872f0e72 0x2f245d6807b0e49 0x79412982230452) (w 0x2cbc3908b6b167a 0x1cfc1bc83770612 0x127c1c684b28e43 0x1c962ec85dd0b1e)) (q (w 0x2cf626e8bc70ac1 0x100421585470ac1 0x1db43bb8b3d0a1e 0x1ce439d873d0ec6) (w 0x1b244a9473d867e 0x6440c788230d1a 0x1ec03a873d0326 0x8ac1af8273044e))) (q (q (w 0xde41bb8309056e 0xcd45e885f0831f 0xe0c20187750b1e 0x1c940c7872106fa) (w 0x2cbc27e82b7061a 0x63e1bc83770612 0x4540c8c21d05bd 0x1d143738b75054e)) (q (w 0x1cfc59786e50e5e 0x78438d419380f6 0x1dd40c986fd0ffe 0x1414284869b066e) (w 0x64e19184fd0296 0x54c3b48b3d0ef9 0x2f245ba82d90e8e 0x79412982230b2a)))))) (q (q (q (q (q (w 0x8ae500873f165e 0x1d9c3c48409170d 0x1cc428086e10a0e 0x1c94115873d0dca) (w 0xd7403d80750326 0x63c5008b2b06b6 0xc2459784fd056e 0x63e001837906ee)) (q (w 0x55c0ac804d0e95 0x17020c9cb2f044e 0xbd2115c66b0c12 0x36c386430d8426) (w 0x12e22f8c1590452 0x2ec2386c49f0216 0x14cc268471b83b2 0x2cca390c55f0222))) (q (q (w 0x2e8c2af8b2b036a 0x1ec1bb8157165e 0x17c60a585f08e4b 0x4440a980db1705) (w 0x9cc11181e116e6 0x1ca419183370e4e 0x2cbc0a5837906ee 0xc2c3855f0a66)) (q (w 0x112c59d84770ed2 0x1d40c785630abe 0x1d9e1af83768e7b 0x9cc395870b0269) (w 0x2cbc1bb87291656 0x2fc113804d0b0e 0xdda09ac15702b2 0x8a40f28135036a)))) (q (q (q (w 0x1cf209ac55f02ae 0x63c001813500f6 0x2ef42148a748e17 0x16541398b468e7b) (w 0xc2459782230dfa 0x1db45e385468ed3 0xcfc39c873b0ec6 0xc24225876903ca)) (q (w 0x1c7c370820a867f 0x9cc39583830afe 0x2cbc11186fd0b26 0x1bd43b8454786ee) (w 0x10be217809108ee 0x1db4007840308ed 0x31c273817b0e22 0x36c0a9842f032e))) (q (q (w 0xcd42a381e11706 0x1a403a873d067e 0xddc19183090be2 0x2cbc15b814b06f2) (w 0x158c2af844b0e7e 0x1da41298546818f 0x1cf45c181e10b2a 0x17c40a9807501b6)) (q (w 0xddc1ac8323036a 0x1cfc15b814b06f2 0xc0638b6b0896 0x1c2c0c7855f0ac6) (w 0x2e8c3928192818f 0x63c15b80c700f6 0x163a063c0030e7e 0x1f9a0bdc5d90bba))))) (q (q (q (q (w 0x10f4298418f8a5a 0x183c4d64193896e 0x10be30485c2867f 0xd242a3c5fb1269) (w 0x1bd653b82468dc3 0x1ba65a681110dd1 0x1ba2385c6c91255 0x841c346e98cd6)) (q (w 0x2d84267801d0e23 0x127c28c852b09ae 0x235442189a50ff6 0x13f42af85330cd6) (w 0x2ebc46c47258dd2 0x13f42af85330e4a 0x17c403d88ab0dd2 0xddc1aa83790646))) (q (q (w 0x17ba001c0c70006 0x1b7a063c75b0f22 0x170c3a981fb09ca 0xeac2d486090782) (w 0x140434386a08783 0x1e4c20983791732 0x2e0c3a586eb0646 0x163c2c981e103d6)) (q (w 0x11c41e088bb0afe 0xf9c1f5804f0892 0x12d41c6864f0cb2 0x221c41c82b70976) (w 0x56405f80db117a 0x52c453807b02ae 0x12e21e0c0031172 0x139632c857d160e)))) (q (q (q (w 0x1d1434f83290dc9 0x16542c883930c7a 0xa4c147806f0442 0x2e0c5d588728b2b) (w 0x2e3c3a581e1023e 0x16540ab8159044a 0x17a427285bd03f6 0x52c2e586090c6a)) (q (w 0x20e441d88bf056e 0x42c1ee88bd110e 0x1edc249828d0fee 0x7ac2c94595852a) (w 0x2e5c05f874b1736 0x17c62bf815702b2 0x29cc1c98453137d 0x88410f8593159e))) (q (q (w 0x22ec2bf85f100de 0x221c41c82b70b2a 0x16f22cac3dd117a 0x7ec2f8c5cb0c12) (w 0x7845d682231176 0xc8c34d8b8309ca 0x1fdc085859506f2 0x52c284850509fe)) (q (w 0xdcc1aa8a0689cb 0x1b244da83230c22 0x22fc27288c30e16 0xa3c5bb44e59076) (w 0xef43aa87990c0e 0x80c5938acf08a6 0x19b445d88731402 0x18444da45958cd2))))))))) (q (q (q (q (q (q (q (q (w 0x1ba638586c9135a 0xa5414782930edd 0x42c5e747258abe 0xcdc03a87f70ede) (w 0xddc09a89a50646 0x230c09ac72506f2 0x13942af85330dd2 0x22fc15b814b0b2a)) (q (w 0x13961ee88391076 0x1ba614782930e5d 0x1c96085834b1705 0xf0400184e51171) (w 0xadc0a581348783 0x205209ac55f1072 0x2fc0718b7f0a6e 0x1ec238815702b2))) (q (q (w 0x22f44438839114e 0x2c9c45d44e58896 0x258c302860910e6 0x20ec45f8b1f135a) (w 0xf7427247398d92 0x1fdc37087390b2a 0x4d4461852d0d92 0x13f42af85330ac6)) (q (w 0xe00188b90782 0x1e5209ac6c90dc1 0x22fc0108017003a 0x139623685608783) (w 0x16ea2cac74106c9 0xf2430484d90cb2 0x1ec4ee47398b96 0x1cf603d83ea8e77)))) (q (q (q (w 0xdca39fc35b06ed 0x1b123b1c32906ae 0x16ec17487698ca6 0x19bc304822b0e72) (w 0xd7447e422b8792 0xf2c0a184d485d3 0xe5c1fc47398ce6 0x154c02a88e50912)) (q (w 0x19ac5b084cf09aa 0x1afa3b6c3cb093e 0x1a3436486e112c6 0x1dd60fd82248edf) (w 0x1ac237ac9b50de9 0x1bdc04f47778d22 0x23f632a84b28efb 0x164a4a9c39107cd))) (q (q (w 0x14a447249bf8afe 0x2c1e101822494eb 0x16ba115c5cb0455 0x80c2bf8b2708a6) (w 0x172c1e483fc9657 0x11f424488e49667 0x2d1e3668948967b 0x10f41d44b4d85f2)) (q (w 0x3ec5b5c4b5096e 0x1a443564b758026 0x18c5ba814496ef 0x199424f84d3099e) (w 0x80c1704b7f8296 0x2e1608d85c9115a 0x2e145c3c6cd15c9 0x21c45188b0500f6))))) (q (q (q (q (w 0x28c60018b4d00f6 0x134c26780630289 0xc5a68b7e970b 0x2e26366867e96ff) (w 0x12cc5c7c4fd0abd 0x6bc00e871a9733 0x1fba0d7c10b05a6 0x1a540c581af15ce)) (q (w 0xea20d7c87d0cbe 0x24d44404bab802e 0x12d416382c9035e 0x2e645d5843f087a) (w 0x252457285c90b06 0x199436685530aaa 0x127c5ba887d0a66 0x12dc21e8baa835f))) (q (q (w 0x2d340d742c7896a 0x1cfa0d7c00316fe 0x127c5cc473f851e 0x27941d58b14969b) (w 0x127c5a68813071a 0x2d2c29980030cca 0x6be5bf81af1462 0x1b12518c6c71269)) (q (w 0x11cc2b14b1588be 0x2d3623a856088e7 0xb325bfc5e70d75 0x2dfa5d8c1dd03b2) (w 0xeac26c4b7f8bc6 0x4340114bbd8222 0xf2c3884bc78216 0x1b3400147118786)))) (q (q (q (w 0x2f2e19c83729793 0x1a725e7c49f09ad 0xcdc1bc4bd18d0e 0x2f1e07d8bc697af) (w 0x16fc2dd82850429 0x20424983fc97b7 0x160e2f2858297bf 0x2f861fe803907ed)) (q (w 0xb3a5f1c0fb096d 0x2f8c1c34b17962e 0x2f3c24f83cb07da 0x2f9e2e9867a97cb) (w 0x2d7c5184be98cca 0x2fb602a83f897d7 0x2fa25f7c11105c1 0x6be0d780031792))) (q (q (w 0xe22548c3231521 0x2d2c40a4bc9894e 0x183c4e54b4b80f6 0x2fa604b81b09397) (w 0x2fc62fc8529122d 0x1b345268b4b10e5 0x2fce0d78003114e 0x2fd633082f90cfd)) (q (w 0x2fe60018bf78d9a 0x21cc10182e91029 0xc2e488bb17f2 0xb3a0d7c1af17e6) (w 0x269a5f9c10b13ea 0x174c0018bf98cc2 0x2052001c1af0006 0x2d4416641af8236)))))) (q (q (q (q (q (w 0x192c32886ad162e 0xc4603b8310859b 0x11b41f284510ac1 0x127c5f284ce96a3) (w 0xa46148876697f7 0x181a3b3c4e306ed 0xdda4f3c20713ce 0xd744104bfd974a)) (q (w 0x2ed61d78bb497ff 0x30061c785eb0b1d 0x46c601c35d05b9 0x301e21f83a8980b) (w 0x1582604c3af07c9 0x1441de4bb7976e 0x30363a687909817 0x81e1ad820705b5))) (q (q (w 0x1b9c591820905bd 0x16aa607c72f0e56 0x2edc608c44d0892 0xdf41c1858e976f) (w 0x30563cb86069827 0xdfc1be83e51105 0x2e401980b6982f 0x306e29e85609833)) (q (w 0x8261dc82090b5d 0x16ea1dcc553099d 0x2f6260ec6090b96 0x18142d64bd98cd6) (w 0x308631f86a0983f 0x19842dd89a90b79 0x308e199869e9353 0x30962da845f07b1)))) (q (q (q (w 0x157a613c0d10315 0xe740fc4c298a76 0x2e4019809a9857 0x40c0b84033816e) (w 0x1b5433f40b98112 0x30be3678926985b 0x281a618c45d07b5 0x15bc25d4c338cda)) (q (w 0x30de36b86aa986b 0x12ea61cc5330985 0x17cc3554c3b8a3e 0x30fe32e8aac987b) (w 0x2aaa620ca890072 0x15c0b64aab80ae 0x17a42c74c4385e2 0x311e09f84d2988b))) (q (q (w 0xe22624c96d09a9 0x11741ec4c4b8106 0x313e26a84d3189b 0x3146021859d03f1) (w 0x314e0b5805502e1 0x7e2615c39f1855 0x315e1688c5593f2 0x23ba62cc53b0ab9)) (q (w 0x7cc2d04a7b94f6 0x14ec2b04c5b8bee 0x317e2c085a098bb 0x1b3433ec5cf0cf9) (w 0x318e61584ba98c3 0xaac3338ad70dc5 0x19f6369867c8dc7 0x1a343638ad30d5d))))) (q (q (q (q (w 0x45c09086ea98cb 0x319e3af841315f2 0x2c7a634c49f0965 0x27e46284c6b8cc2) (w 0x31be1ce84b298db 0x27b2638c48f0c75 0x50c5344c73868e 0x13fc29a855e98eb)) (q (w 0xcdc383837898ef 0x31e624785788e0f 0x31ee0e981d505b5 0x31f61c0837f0db9) (w 0x12d263fc5810cbd 0x3092640c4b30082 0xabc38d4c838ba6 0x54a642c2d5059e))) (q (q (w 0x31f44434c8781ca 0x322e065837a9913 0xe0c1c0829f0c91 0x323e36e87d0991b) (w 0x3246263812f101d 0x224a645c1031915 0x322c25a4c938b56 0x325e2478570992b)) (q (w 0x12cc0658041021d 0x326627784f7096a 0x326e084839f0975 0x326264ec11b101d) (w 0x2d5c645837b0212 0x13bc27b84b50196 0x92c11a868a9933 0xafc1bc835b06ae)))) (q (q (q (w 0x225c416833106e6 0x223a345c29f081e 0x17a42f98c9f8b1e 0x3242650c38306fa) (w 0x15da648c38106fe 0x2a43be4ca3892a 0x55c0db83370e4e 0xddc1b98bcd09c6)) (q (w 0x2c44b882d0812 0x246a054c11b06ba 0x203a3bec38106fe 0x1bc2054c1730152) (w 0x324444340ab8156 0x1c1c05583788de3 0x142419c85630332 0x100c0038897105a))) (q (q (w 0xe041bf8a468157 0x18541e285ba8333 0x304c514888e9237 0x1ac425183890bd2) (w 0x32963468831096a 0x1c0c04880ed032d 0x20b437482950de6 0x100c0068007112e)) (q (w 0x14b43f88331064e 0xc8c1268ca509fa 0x52c0b9837306ee 0x182435d40079916) (w 0xccc1b9400d8cd2 0x65e648886c8123 0xca4193850f0abd 0x27c37b87730e4e))))))) (q (q (q (q (q (q (w 0x6f4126826f052a 0x20b4204837306ee 0x103c201800b112e 0x2eaa005c35d02e6) (w 0x135c30783a5074e 0xc7442b86c51566 0x309c199837b0642 0x1c48c88a301a2)) (q (w 0xdcc3358899093e 0x2c299880f06ba 0x65c443888b101e 0x3252003cc9910da) (w 0x70c0c2426f893e 0xce438588a2863b 0x61c407831711da 0x131a190c1c30fe2))) (q (q (w 0x5a2201c38106fe 0x103e64584bb0072 0xdf41bf806707cd 0x100c088840e8de7) (w 0x1c13788870642 0x5aa207cc9910da 0xdec0658b030602 0x20c42018111081e)) (q (w 0xc8413788870cea 0x9be4368c99000e 0x183c190c5510d81 0x8400b837a881f) (w 0xce4476880e8def 0x148445187738fe2 0x1c1378c278a3e 0x7a44df400790da)))) (q (q (q (w 0xdf41bf83e684df 0x329633784d4992b 0x329e1c1837d1389 0x21ba654c25f03ed) (w 0x19bc4984cab873a 0xe0c1bf8b529263 0x32be1ce84b6995b 0x32c616982ad0315)) (q (w 0x221a659c52d0d61 0x1a143244cb58dba 0xdea65bc3830702 0x1f4265cc0cb0212) (w 0x30144074cbb8152 0x32ea65ec857053e 0x32fe451886d000e 0xd2c660c303059d))) (q (q (w 0x330e06a80cb0cea 0x19d40c383171981 0x1c66180d50196 0x1f4465e8c99197e) (w 0x3222661c86d000e 0x2d5c6604cc5893e 0x215c14f891e9983 0x62418f83171982)) (q (w 0x1f4433a8c99031a 0x247e43680071986 0x32e42968cc50969 0x1f4465f891f0fe2) (w 0x1aba003c86d000e 0x1a34363852d120a 0x1c44f8c99030a 0x134c22e84d4920b))))) (q (q (q (q (w 0x32fe33284d2923f 0x28c2661c51f1115 0x10fc25c4cc58886 0x2fe2662ccc50d62) (w 0x18542c14cc78ba6 0x197c33d86bb0b2e 0x14cc33086c71462 0x13f406a80d70abe)) (q (w 0x32c06b84b51986 0x32c06b8cc50042 0x14a44aa40d59132 0x1a3406a45978042) (w 0x31ae3638c6a81ab 0x215a4e4c5cd1391 0x203c0c3834b110a 0x11742cb4187862e))) (q (q (w 0x221c33284d309aa 0x35c0658899030e 0x21b448280d501a2 0x356003889f1932) (w 0x25520c3c43d096d 0x12d22cbc49f0326 0x64c25a4187830e 0x2d5c2cb8c888327)) (q (w 0x228c3f88a1d10ae 0x64c06b81848b2f 0x165e2cb87d11916 0x2416436849f0de1) (w 0x5c417e89c510ad 0x67c1d38039111e 0xdf448284b5096e 0x32e4003889f0706)))) (q (q (q (w 0xccc15f419f86f6 0x271615b82fe920b 0x68c4e28cb110ad 0x12dc0cf84b50e36) (w 0x326406a85971972 0x7a44824b5790da 0x215c658c29f1917 0x1c6c4478b5705aa)) (q (w 0x12d425b81a3074e 0x165c451837b1972 0x68e4368c9901aa 0x32d25abccad1125) (w 0xe041bf81a3093e 0x3542cb819f0fa2 0x23da0cfc86d1932 0x155465f41a3879e))) (q (q (w 0x843be8887196b 0x35c068880f030e 0x22642cb8cb9033e 0x1c44f8c9910da) (w 0xa541bb40d581aa 0x67e1018a4281af 0x132a2cbc6050b55 0x153c4078887025e)) (q (w 0x132e299838106fe 0x1df633185c90cf5 0x12ea64cc3c9110d 0x198433d4cb98a3a) (w 0x17245ab4cc38d9e 0x1b3c330867b198b 0x21b4003889f01aa 0x35624f84ce800f)))))) (q (q (q (q (q (w 0x3326267806309a5 0x332e00c85270309 0x3336332849f1991 0x19ea667c4590039) (w 0x334e3328cd18db2 0x221a66ac06109a9 0xdfc2614cd7832e 0x166c33d4cd98702)) (q (w 0x336e4888c3b0c9e 0x33762f985f90751 0x1f4266fc39d0b3d 0x1a9c1674ce198fa) (w 0x41455684bb0cba 0x13bc5b0801c99c7 0x127c44c8187096a 0x36c0cb8887000e))) (q (q (w 0x220a672c7d102a6 0x33963e88ce51746 0x622673c49f16c5 0x339227cc69109f2) (w 0x2572348c7d1193a 0x339624f8c9d81fe 0x2a674c4f50309 0x4f448c880f0a66)) (q (w 0x1954357400b893e 0x21b4005800699d7 0x13dc27784b48017 0x21b400586f099db) (w 0x33be30786c08017 0x221a678cc7d0005 0x157c27e8c7d18d2 0x21b4005869098fb)))) (q (q (q (w 0x13dc4928ce08017 0xc5c1318189069e 0x147c27c86af0d56 0x21b400380190d96) (w 0x333a0c4c00b1116 0x1aac2bd8575087e 0x12d461d86550d96 0x22640e180ff19da)) (q (w 0x222c0c48527000e 0xe041bf8c8f0016 0x13bc665418990da 0x13e418b893889f3) (w 0x222a27cc0190306 0x195466446918d96 0x6743574c8f8c96 0x323c34885270aea))) (q (q (w 0x222c0c4888709f2 0x6ea27cc0070016 0x14cc407811b06ba 0x21b40b987d109f2) (w 0x646728ce882e7 0x332c365857489f3 0x25e2348c019063a 0x215c3f88ccb81b6)) (q (w 0x13bc4928c9d19da 0x5cc27c869109ee 0x21b40038189110e 0x24620b9c00b1116) (w 0x13d427b86f1027a 0x13420c4c8a31976 0x132e09e83cb0996 0x3fc42b8afd12f5))))) (q (q (q (q (w 0x1f4427bc0db020a 0x318c16944f98152 0xc5c44288570a42 0x6140c5823b063e) (w 0x132c44384f9101e 0x6445180a90fa2 0x2c44581730312 0x221a0c2c86d000e)) (q (w 0x44409e831f8806 0x1bcc27b81688997 0x6418e84f78996 0x61444180a90fa2) (w 0x1c0b988a30312 0x1e005888b10da 0xb0407f833d0fe1 0x13d44b9400b853e))) (q (q (w 0x5ce368857a8153 0x4140c2c39d0975 0x1ecc0e381728313 0x1ec03c846b0fa2) (w 0xc764418c95182e 0x16f227cc5c516ad 0xa6c13d827d155e 0x19a430482590c72)) (q (w 0x5cc348c1c70da2 0x362379ccad1126 0x4e407982af094e 0x2abe2a7857092e7) (w 0x32444438b3316ad 0x128c25a4c17891e 0x324624f893098c7 0x55c36e8111110e)))) (q (q (q (w 0x32b437988930fa2 0xdfc60b806707ea 0x1bce436848f0702 0xfdc3e886dd1931) (w 0x32b444985cb0d22 0x1bcc247838106fe 0xc74436848f02e6 0x1bda0b9c86d184e)) (q (w 0x17cc5bb431d803a 0xc7644c831c8d23 0x32ba379c27d0c6d 0x154418e46f78946) (w 0x305e261888696ef 0x309e2a5869309f5 0x326622c845b0d81 0x33221bac33906e9))) (q (q (w 0x3d41bd4cbb894a 0x338617e8948999f 0x3364674c53b101d 0x33ce253893099db) (w 0x2e1a667c103199d 0x33144364cf58ba6 0x33de07f8954998b 0x269e3308cc5134d)) (q (w 0x3316346834b1551 0x301414e8b951981 0x21b40a5880f06ba 0x32bc4414cc1934e) (w 0x222c4368cf11746 0xfea67cc49f02e6 0x7cc4418c2b0796 0x21b46788ba309f2)))))))) (q (q (q (q (q (q (q (w 0x19c66081731116 0x30ae67c80db02b2 0x31f432685331991 0x13e4441839d1336) (w 0x21b46158cf11746 0x330424f81731116 0x21b465e886d1912 0x5644c485629857)) (q (w 0x17441ce83f69313 0x169a63ec3c308fa 0x36c4a084f903c2 0x21b455984b710ae) (w 0x322624f8c2b0fa2 0x21b434b868b1919 0x132c4ff84d08d17 0x1a2c42b89730836))) (q (q (w 0x5cc44580071062 0x21b2265cc2b0fa2 0x2bc442b44f989f2 0xdec31a8973051a) (w 0x132c1e8845f08ae 0x17cc64483a709f2 0x14b43f884fd000e 0x145c18e8c2b0fa2)) (q (w 0x1b2431844cb8a52 0x23dc22f84571942 0x1a2e2e58b5689f3 0x1a2c47b83cf0ba9) (w 0x269c24f84cb09f2 0x14a428b831d10da 0x13e61e283fc8997 0xdea265c4cb19ad)))) (q (q (q (w 0x279a4d3c13d0272 0x1a2456785ab03da 0x10241bf86490b26 0xdf444b882d0702) (w 0x1026436829f0706 0x1b14416c3550121 0x182433486850a66 0x21b464684091126)) (q (w 0x5cc445855f0813 0x279e26588a309fa 0x2d5e0b9855f1115 0x40c4c54c8989fa) (w 0x127c33584d3134e 0x1f4464485330de2 0x279c447886d1856 0x220c27b837a9317))) (q (q (w 0x4144368caf074e 0x2acc0038973093e 0x5a227bcc2b0fa2 0xea41bd89e78106) (w 0x8741704c89934e 0x164c64a880f06ba 0xe444181690222 0x13dc4478c89179e)) (q (w 0x25cc436838306fa 0x127c0c38ab3000e 0x322661587d1020a 0x1f4443681c10ee5) (w 0x24dc1bd47739856 0x11d444184d7134e 0x32242b187730f66 0x222c003849f12e6))))) (q (q (q (q (w 0x14cc61587d102e6 0x1e43686f116ae 0x228c27e898b10ae 0xf6426744cb8996) (w 0x25ce64c8636926f 0x1ecc3b984f70de1 0xdf443683e508ea 0x1f440c4888306fe)) (q (w 0x5cc44584cb1856 0x3254110837889ef 0xf342dd46f19106 0x193c32c84a306f6) (w 0x1a2c25d8925073e 0x32b4449860d0de2 0xa743f882d313ea 0x1c34c85090d36))) (q (q (w 0x20c42c9858f03c2 0xe0c1be83811132 0x5cc44584cb10da 0x223c61587d1020a) (w 0x12d2003c8a309ee 0x2a27bc49f0996 0x215c61587d101b6 0x2e451886d000e)) (q (w 0x13dc44384090985 0xe041bf839d111e 0x215c00584cb0976 0xb72204c8a3000e) (w 0x1dcc0b4811116b2 0xf9403384750f66 0xdfc2048883192a 0xa7c61587d106fa)))) (q (q (q (w 0x1c42b81731116 0x1e00588a310da 0x245a005c5e91825 0x5ce00384cb0d92) (w 0xc8c4bd80db12a9 0x21b42658197110e 0xa7c65b84cb0d62 0x2e005886d000e)) (q (w 0x215c204c10512a9 0x30ac3e8888f0016 0x2e0cb88870996 0x1c00585f302e5) (w 0x2e1ce8c68800f 0x134a0b9c35505e9 0x4fc4c64197894a 0x13de00384cb8ce6))) (q (q (w 0x4fc27b845d14d1 0x12ca27bc0070ce6 0xc7425284d309d2 0x1c339813f09ee) (w 0x222c57388a289ef 0x1fc4299851d0a52 0x12dc07f84d30966 0x1c09f8673093e)) (q (w 0x1bc632c859e8d17 0xdea27bc68b09ed 0xacc02b85a3006e 0x1c17782eb0cb6) (w 0x168c654859e8d17 0x123c1ff47738cb2 0x262e674888a90db 0x224c2d7821b15e1)))))) (q (q (q (q (q (w 0xb140f085a30b02 0x1fc4198838306fe 0x215c25b80ff01b6 0x1a8a4d3c00705ee) (w 0x147c29088a31122 0x12ec261898b09fa 0x1dcc2cf81030bd2 0xbdc42b89a70cb2)) (q (w 0x221c003838106fe 0x33b444349a789ee 0x32544414b5789ee 0x2d5e5ab888a96b3) (w 0x215c609c33106e5 0x131c26181b5020a 0x5b40e1880f0fe2 0xe041bf819902de))) (q (q (w 0x2d5c27b8887134e 0x1fc429089388333 0xc8c19983311146 0x19b4345835506e6) (w 0x6644d38b57000e 0xde414a87b28d17 0xb3c0b58323038e 0x1a2c42b82ab020a)) (q (w 0x1a2e5ab89a7000e 0x4dc1bd808916b1 0x664033868b00aa 0x3d437b4199800e) (w 0x269e09d8c428d17 0x130a0ccc5d10331 0x5bc3d981c71316 0xdfc64a806700f2)))) (q (q (q (w 0x221c0cc88830702 0x13dc4438a4709ee 0x262a0b7c38106fe 0xd541b8498b838e) (w 0x19c410982f5148f 0x87411085af1126 0xcc416082c5053a 0x40c07f837b0fe2)) (q (w 0x262c0b480db01ea 0x19c03c87b30986 0xdfc0cc8883192a 0xbdc42b83830702) (w 0x1c0b784f7110e 0x44409f831e82df 0x5be003816f0333 0xbd218fc6d71289))) (q (q (w 0x1b2435544f78ce6 0x181a4a2c68d0be6 0x1b1c33f498b84ea 0x5bc653888e96af) (w 0x30ae14a8af096b3 0x2b1a621c3331119 0x12ca644c49f027e 0x1b2c48b4c8d8a3e)) (q (w 0x2a2a654c51f1943 0x215c15582f71636 0xdf40b7888f16b2 0x130a0b7c0070706) (w 0x2c6e1c0837f0a76 0xdf417b8c4310ad 0x27e45664b59800e 0x215c1558cad820a))))) (q (q (q (q (w 0x1c44c8831194e 0x24ec4af4b5996b2 0x1c199833910ae 0x286c177495f8646) (w 0x36c082835510ae 0x3254033816d06e6 0x5bc1ce8883000e 0x19b45ac888f12be)) (q (w 0x19b4003495f800e 0x224c1aa830c9437 0x88414e85af06e2 0x333c16282c1043a) (w 0xccc1c1837f01b6 0x220c64a82f710ae 0x5bc5ac888f073a 0x2aa186c00712be))) (q (q (w 0x9b41ac8ae70366 0xde444587f1101e 0xccc0e381c106e6 0x286c18681688157) (w 0x1e43d980ab00ce 0x223c1ce8883192a 0xbdc42b816f16b2 0x2dda055c95f000e)) (q (w 0x245c35f843f0a96 0x19b428f868d0d96 0x24e448b826312c6 0x2264418851f0d96) (w 0x2ac451816f000e 0xc742a98c168367 0x1aac2998463087e 0xe041bf8b1f0d7a)))) (q (q (q (w 0x1a34003866d02de 0x5be05588a30d92 0x1ac42f48601193d 0xd544b183730646) (w 0xdf444c883102de 0x228c34680070706 0x1854649416f8156 0x14cc1aa86c50c0a)) (q (w 0x1fc4198855f06e6 0x14a428b852d063a 0x19b4346816f09fa 0x222c003838306fe) (w 0x2ae05588a30366 0x215c15582f71959 0x1c44c88310156 0x2592055c0070332))) (q (q (w 0x154419f416f8b92 0x6ce38f820a8333 0x1f4212ec25d03ed 0xfe2186c0ab1746) (w 0x12044e54087810e 0xb7a18ec6d1082a 0xf545e4433f921a 0xe0633784d109a6)) (q (w 0xffc22f805907b5 0x19a42dd438387ee 0x224e33886ec8f67 0x18242e0c6690b81) (w 0x272e02181f692bf 0x1dda50dc59f04b6 0x1e823bbc247068a 0x1f8400b801d0042))))))) (q (q (q (q (q (q (w 0x11ec243801c96b3 0x2e8e4b18c3296ef 0x48c5e4c90d05b9 0x98c1898246982f) (w 0xb02619c6af0d56 0x12941dc4895912a 0xcec35043b98cd6 0x327e08089f89927)) (q (w 0x24ca656c13f09a1 0x4c45b449338a3a 0x32de39786e716d3 0x16ba65ec449077d) (w 0x7544824cc18762 0x2b0a667c82503a2 0x4ec09b877b0202 0x1b3c33f4cd78556))) (q (q (w 0x162a674c2f90cce 0xa341bb458b80f6 0x75c0e98cc099e3 0x33e609f84d49983) (w 0xbc23f9ca970fe5 0x2f2a4f4c66d13d2 0x27a4030895706aa 0x41408587c90fd2)) (q (w 0x2b5a4f4c2ab01b6 0x27a44fc8acd12c6 0x19b41558849039e 0x13f44c9865e93d3) (w 0x31440fc84b90b32 0xb3c16889f90646 0x27a43bd80fb0946 0x181a2ccc66d0556)))) (q (q (q (w 0xe4c1db87450eca 0x164c2f58acf14e6 0x172c4208b6d108a 0x74c2c588350ba2) (w 0x8bc0eb81d1000a 0x1d965f28a66845f 0x20d43b287390ef5 0x8bc41c858b093e)) (q (w 0x73c2cc82f70f92 0xbdc11787c88b33 0xe4c3a386ee8ecb 0x8942c985eb00fa) (w 0x8bc1bc8b19052a 0x140e984bb09fa 0xf740eb81d10012 0x210458b8323073e))) (q (q (w 0x2f3c41c87651586 0x162cc810d0556 0x14cc3688ae71079 0x273c3f48a45157e) (w 0x16dc1078bf3048e 0x2b0c4b185d505da 0xaac42481cf13f2 0x434008866d17ee)) (q (w 0x1f22004c0050b32 0x20d400482f70b16 0x153c6564005800a 0x1b8455486f48013) (w 0x73c3648ad3158a 0xbdc34682ab1092 0x1f600288510f92 0x1b845d18c1f1089))))) (q (q (q (q (w 0x162c41a86c90b96 0x75c42481cf03a6 0x1603e800510a2 0x131203ecaa70971) (w 0x29f20e7c6c50a66 0x2e2c41a422f841e 0x16de2f485908b33 0xd5408289c306e5)) (q (w 0x19b417b82ab099a 0x330430285988dc3 0x16660eb81d30b5a 0x1b442358c5d1079) (w 0x211430486330c6a 0xa3414a87ad0b32 0x201c41c85910bd2 0x1b8466b813f1082))) (q (q (w 0x140eb81d105ee 0x164c4204599965e 0x7441ff838d073a 0x19c002849303ae) (w 0x1d43d6858b106a 0x74c11285990f92 0x1d40ac400583a2 0x75e32e82d083a7)) (q (w 0x281a2c5c49f195d 0x201a2ccc6090cd2 0x144148c7b06ba 0x1b8629986c0800b) (w 0xbf433f46ef8c0a 0x1d1e28485628deb 0x181a3b2c5091275 0x117c1eb477b9342)))) (q (q (q (w 0x1466747ad8b7a 0x20a6091833e900f 0x25a241ac6091351 0x14b43f448398646) (w 0x20f619183310d5e 0x2942420c6550971 0x20f4412484581b6 0x33ac56c483d800a)) (q (w 0x195464e48498a3e 0x2144198883d0fd2 0x1f240028825100e 0x20940e881d5057e) (w 0x11642bd47c9800a 0x25a6215850e907b 0x201c42886c90f91 0x8be338822e8f93))) (q (q (w 0x1fa429686c90d5d 0xb0c15f80e50646 0x7440ea87c90d1a 0x14412880710a2) (w 0x7462e48834800b 0x15e20eac13919e5 0x2b623e4c1c7092a 0x201e06d87e9893e)) (q (w 0xfaa412c611140d 0x13f464048358866 0x2ae05587d090a3 0x32fa371c2f90dc5) (w 0x1b242cc47d1893e 0x264e3308b568b33 0x32d24d0c6d115fd 0x19cc63a49a9893e)))))) (q (q (q (q (q (w 0x27a63648cc49387 0x2bb23e9c5170fa5 0x1a345f54a458d1a 0xc7620f831c94a3) (w 0x2c0a419c6d11065 0x19b43b74a7d820a 0x2a5e17c8c648edf 0x2ea2205c24b0815)) (q (w 0x19846304aa78cd2 0x2b5e2518b74958b 0x2cea528c6c714a1 0x7a44a04aed8856) (w 0x140718b6695ff 0x29bc4d787d49607 0x2fc5cb89b2935f 0xb0c15f826d0612))) (q (q (w 0xa7c4d582df0446 0xafa4d9c0050406 0xa7c4d98223049a 0x9c16149b38406) (w 0xb5c003829f1366 0x7a42bf8203044a 0x1d7c3a483929367 0x2c660f782c294df)) (q (w 0x2cbe10280690449 0x328a59dc6cb1359 0xa6431d4b578da2 0x10fc3594b678bf6) (w 0x2dd61018ad096db 0x19445568c6d1515 0xbf4082867f0c9e 0x1246248857a9717)))) (q (q (q (w 0x2ea624d8117098d 0x16741d44be58762 0xec42d5459d8086 0x2c4a5fbc57f17d7) (w 0x307e26183e5092e 0x2e9a630c12302a9 0x19b432f4ba791aa 0x1aca636c68d18cb)) (q (w 0x1f2263ac5fb0692 0x2fc5cd4c7b8a9e 0x328e002815902ae 0x1512656c1170989) (w 0x12d23c2c7350f0a 0xa9c16f4cb5929e 0x92c0f84cbf8252 0x41462a8a8a9983))) (q (q (w 0x331629d881e98ab 0x19a42e185e314c5 0x20f641e857494c7 0x1342667c6c71359) (w 0x21a66bc05500b2 0x14fc2624087873e 0x1d641df4ceb823a 0x33ee32c84b899e7)) (q (w 0x33f62b0842b0abd 0x5d267fc6651259 0x1444d4175800a 0x2c760028b1c9137) (w 0x1b6a579c00515e5 0x1400746db800a 0x1b7e00286de801f 0x2782375c0050dd5))))) (q (q (q (q (w 0x1437349e1800a 0x1cbe002872e8dcf 0x1caa398c0050e61 0x14372472b800a) (w 0x1c9e00287268dcb 0x2be211ac0050469 0x145984af9800a 0x1c3e002870e9663)) (q (w 0x2e6a374c0050dd1 0x145a44b9b800a 0x1d2e002874a9693 0x2c8a5e9c00517a5) (w 0x146074b23800a 0x319e0028c66981f 0x32da44ac0051129 0x11ac31d4005800a))) (q (q (w 0x11b43874cb7851a 0x1dfe39b877e9a03 0x1b9c397496992d2 0x2fc06081ba9a07) (w 0x34164f087988377 0x18d2683c1e91171 0x333a12ac25f04aa 0x743d14ccf8cc2)) (q (w 0x34264658021002e 0x1ba2685c6eb0825 0x34361b9837906ae 0x343e16f86450b59) (w 0x129c339814109a5 0x2db621e8b6c9a23 0x6c2689c1e90585 0x1432132c26504c6)))) (q (q (q (w 0x4ca286c7330ef2 0x8fc1a741338dbe 0x92c44a4779846e 0x56416281210052) (w 0x4641b24d1582a6 0x1cac11a89e10e82 0x14e429a875e86cb 0x40417b8ac28e83)) (q (w 0x345e4b186c48203 0x34661cf81030975 0x346e14f812305b9 0x1ab268ec1e90451) (w 0x170a68fc5e10bce 0x171c66f4d2183f6 0xf5a691c5e50bc2 0x17142de4d2580b2))) (q (w 0xb3c6428c3e9a4f 0x16ea61fc10518a6 0x17942f185bd00ca 0x34ae03d8c609a53) (w 0x34b63af8755077d 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(2,17614035677211269650723988750433665028),(3,1491011),(4,1013428126947401881),(5,125908847091913),(6,140754267463902),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(25,515044718053547161499015979150),(46,13825794191),(62,8117513229724589768740),(67,936859236700397701),(72,8389115957),(84,1153045214363123867),(85,548888),(92,905324690909896837),(99,269902968788186869195566759980),(106,135254830145734),(107,507921),(128,8449433044008532385925),(153,163424406791147737239764647940),(154,16980025517),(168,83014805782536),(183,1139547611433066680),(185,9076622340864584368191),(186,2150128559605231334346751075393563),(187,117657945956485),(189,7181475908),(191,9224371956933029240979),(194,125908846977172),(195,14094540948),(196,1031445274437263513),(199,139103052218396),(200,247725469779279881),(201,9298167939327006572692),(203,1108007568822427798),(204,1153060609338384591),(207,56628540252191),(209,127008023134415),(215,963817602948472855),(217,14647174191377277050886),(221,423372451913834515),(231,75566940595959759276490774),(232,16711999714),(233,1677885457),(234,1040449724912705683),(235,950360688592978068),(248,10773348927599370608644),(251,98967590576260),(252,125355869642884),(259,56628540227631),(260,463924642990972935),(261,10847144912193109417990),(266,100067236438150),(267,126456052433063),(268,126455515504774),(277,127008492937417),(279,8781695141208258961583),(282,1806001728584532012),(298,1071984268623061157),(300,1153052362061512877),(302,98967120617604),(306,8744747577974843482260),(311,56631627382837),(328,3154370577),(340,14905230450026009223186),(346,837769598330101906),(355,70730573144653599589597332),(358,77380587620352029118365877),(372,30239120154649),(373,855785096552431766),(377,67708074096648892068585638),(390,598083),(392,436889300592959505),(398,1135034664748851407),(399,1139536614907412668),(400,1153052361591742654),(406,68725651234845),(415,423386197419933718),(418,9335106447525364908189),(424,1135011022027194523),(434,144290690983378556461230494204286344511492),(442,68723637878813),(445,80273342496835),(448,8523395679379461947524),(449,72241878047169870420320452),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,1459208065542299652),(458,1459221259950268420),(468,1026932878649892996),(476,14698602694),(478,12027664488512367419398),(479,12027736546106405347334),(480,981902380337037398),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(513,5839020054),(516,120960708944025),(517,68726255132717),(519,140752589545662),(521,15053020595190753755202),(523,923326993851793540),(525,932334193106534532),(528,986377388634980484),(530,119860593524899),(535,1108012517094375590),(544,887303695062114436),(569,53332488593425),(584,9445746396615218036881),(590,110016861820443818581393452),(613,122060220588185),(614,9076653869361651949718),(616,122060220711062),(619,115462211281029),(625,30239858483222),(626,53332622827593),(632,108313439240333),(635,7932955736241568268438),(636,8560329696078257004680),(646,262472305979671133941301526556),(663,1153060606586618013),(675,140754468438189),(705,15436906723),(707,8389484636),(709,125908511432852),(714,14757679017633627095070),(715,131398552535110),(716,16980435134),(718,1049450876786745509),(731,130298906689572),(736,1071984270166769830),(759,1639370194458083372),(760,1108012517094400166),(769,1135037413527748780),(771,201218077605934),(830,1139547611433050296),(837,125907571515539),(840,1153060608197230779),(844,37782953708079925550268453),(864,140753462083774),(865,963869838073323654),(877,1751936540138848260),(878,391858252256043033),(879,1769950938648330244),(880,140753461821535),(881,1121500773102297223),(882,1751958533056086060),(883,1823994134176776196),(884,222108462825521),(885,1842008532686258180),(886,9224480046622017282231),(887,140750239948895),(888,1062977070777917636),(889,9445804952206936891567),(890,1153058410314768537),(891,125907571474579),(892,3318031),(894,7181475876),(895,3252501),(897,3318037),(898,3350805),(899,8389361709),(900,140754200109240),(901,16980345020),(902,990910128676315293),(903,262470492037476332793191841836),(904,579421832775745762476176982148),(905,3318043),(908,3350821),(909,108312969494662),(911,3252519),(912,968382778046119959),(914,9335169493521430454424),(915,1769972931565568044),(916,8389361723),(917,1783483730447679532),(918,973057746731738307766518186002),(919,1819512527466643500),(920,1842030525603495980),(921,14352044320389790793794),(922,14499618272979467206722),(923,14794766178158820032578),(924,968389382095954055),(925,10134036505),(926,43985364615193),(927,450607),(928,119687567288493311217205314),(929,129202415255684),(931,68725986951197),(932,3252549),(933,19949194611138482535448580),(934,3318085),(936,120960708944029),(938,3252551),(939,3318087),(941,14942340130748496445506),(942,1801489334743490578),(943,14610298737421724516418),(944,1769964137351897106),(945,8389091383),(946,5645374791625588056116),(947,34088551833622),(948,1108016365452378302),(950,1117010918577856632),(951,9335106465667910901922),(953,8560320690527531335812),(954,11207475208),(955,626468995135826796303411855517),(956,103915929854108),(957,33551602609416438540681262),(958,17181909223),(959,12876304794493026664514),(960,80273342496875),(961,1026900988382969956),(962,262472306053458110236139733022),(963,900800198816596040),(966,1134987379439861884),(970,963850593599782998),(973,819735405523927094),(975,1035908187637710950),(976,684627416702812184),(977,1008886589873487968),(978,810728206269186100),(982,4990047236500344315685013342699654),(985,1071984270166999238),(996,1153045214564393105),(1000,136904097587350),(1001,140754468692168),(1012,139103322169492),(1017,70427862038360933633769625),(1027,139103322169365),(1032,80273342496798),(1042,1153060609338097839),(1044,423386197419933721),(1046,12818817077),(1047,59380406329364),(1049,139103321735316),(1050,490936345016475656),(1052,1153060607592603709),(1054,1153045214430617760),(1056,138003474841748),(1058,14764515349),(1060,1153060607928795284),(1064,14093951069),(1068,9335065921724982919302),(1078,1044958822098567304),(1079,8449491581455825870908),(1090,47832447229983),(1092,59380406452277),(1094,55529901097013),(1096,138548934582325),(1097,9224412492627606724791),(1098,2150098844208105591415719610859524),(1101,262463237818372264577114210310),(1102,125908041670792),(1104,1116972980930379896),(1106,125909182521480),(1138,1117012568181407864),(1142,4026982431),(1143,463922444504809545),(1144,463924093772251215),(1145,1139547059998621724),(1146,436896997308620825),(1147,118211594543302),(1148,463909248217432086),(1149,463922444504735766),(1150,16846127300),(1151,140753462083795),(1152,7268841412844082880644),(1153,102265387180181),(1154,68723033915428),(1155,66498963579883003948712076),(1156,40133852315665),(1157,67624126308374),(1158,51682885394454),(1159,16846127252),(1160,1153060608667254932),(1161,34088551882774),(1162,391847256133115935),(1163,140754468831452),(1164,122060220809366),(1165,9076843046387410657481),(1166,138002199650437),(1167,1108003719927685270),(1168,139104932954332),(1169,60480052568134),(1170,120960373399705),(1171,17181909176),(1172,262472003637517751443241058334),(1173,140754468700348),(1174,139104933036264),(1175,1139538264443338948),(1176,1040449725517078678),(1177,123709152665801),(1178,140754468831420),(1179,609136020754357694537387278470),(1180,139103322210492),(1181,84122639171612),(1182,120960038019220),(1183,1153045214430568608),(1184,30240126828564),(1185,819739254820618292),(1186,16980418780),(1187,131404123177122),(1188,140754200223928),(1189,140754199969975),(1190,103366442524819),(1191,896315842521899142),(1192,7933005284632488460420),(1193,454903699236519941),(1194,14765711508),(1195,855785096552530070),(1196,55529901023268),(1197,140754468380829),(1198,139102315061396),(1199,127558852591782),(1200,112713432014995),(1201,1053947328447479970),(1202,1139547611433074872),(1203,725165861937872926),(1204,2515281262251981717995589676318748),(1205,8301741982433502462088),(1206,950360688727212182),(1207,9445872500154973159629),(1208,828762948696850582),(1209,9445804952206869774512),(1210,9150409303414520447096),(1211,29140413816852),(1212,30240126771220),(1213,32989040254996),(1214,55529364168724),(1215,55528894210068),(1216,9076816019291618558130),(1217,112713432014996),(1218,7416311777694326096017),(1219,1450044),(1220,70125114011524982825492500),(1221,201218077605927),(1222,135254830145686),(1223,702645113142566936),(1224,1121498015665127448),(1225,16980582584),(1226,55529364168754),(1227,7416419867934143488133),(1228,68725651243059),(1229,1044961022799585444),(1230,105007051849766),(1231,1108016365116022847),(1232,15101296847),(1233,14094467165),(1234,8389001245),(1235,74355727132375417971966087),(1236,136903627759766),(1237,34088551882790),(1238,1153060609338491102),(1239,109961364504585),(1240,990910127669485637),(1241,477438192128548917),(1242,9335106447525834768546),(1243,55528894365734),(1244,115461875015701),(1245,37935701360645),(1246,32989040255012),(1247,56631627382820),(1248,67627213692964),(1249,118210789040263),(1250,101717040627765),(1251,9335160511064878760114),(1252,140754200355017),(1253,108313976340645),(1254,100067437764742),(1255,138000387637410),(1256,8389042224),(1257,43985364631577),(1258,30240126844950),(1259,47830836387848),(1260,47833655009305),(1261,810695766581870617),(1262,10133643272),(1263,14026547292),(1264,1787965337157812228),(1265,1677901841),(1266,40136872591385),(1267,7416311777694326096007),(1268,139103590326429),(1269,563017029805252677),(1270,8449455563656272453805),(1271,130300517498972),(1272,53332488560657),(1273,120960372121622),(1274,8633927506343123763357),(1275,9194119188),(1276,828761849185280148),(1277,71333560125763489279221905),(1278,83019436843078),(1279,14966071388),(1280,3691192327),(1281,9999425558),(1282,47832447107103),(1283,1153060609338491070),(1284,819702964561322007),(1285,29138735923205),(1286,40133852299269),(1287,391851654179504150),(1288,1044961022799282309),(1289,4899151894),(1290,55528894283784),(1291,62870636653085369849487502),(1292,563000534983155732),(1293,71335183677961894706446501),(1294,562980193548083225),(1295,15302172813),(1296,563003283292266521),(1297,900767759061950487),(1298,7674624745369370738828),(1299,29139004497928),(1300,125908846542981),(1301,1134975281657356313),(1302,4899151892),(1303,9999818777),(1304,139104932954300),(1305,1564732),(1306,1126035162746568764),(1307,454903698095915033),(1308,900818887359496217),(1309,6641264763532747374617),(1310,810701265616691252),(1311,7674552683927042113669),(1312,3691380767),(1313,30240126844959),(1314,1130504673687732372),(1315,12818284592),(1316,491537),(1317,76169374120719644240347284),(1318,1153058409375260853),(1319,40135395950617),(1320,139104932700348),(1321,123151745278007),(1322,14430011540),(1323,123151745253431),(1324,486444289120182308),(1325,47832447205407),(1326,117658684162199),(1327,495452589698629654),(1328,8301940165559205372040),(1329,69823804902881143901438114),(1330,9076811512392852299974),(1331,118210789040275),(1332,135254360244374),(1333,9150553435095270719608),(1334,9445795942258902958247),(1335,262470492037476336092465086468),(1336,1062975421308764229),(1337,60480052568102),(1338,9335169515515287289976),(1339,1026924081684349109),(1340,9076694401758298259591),(1341,3800452665382795788326),(1342,8117382633035467374724),(1343,136904701452472),(1344,1153045214095073440),(1345,69521019982603230599364742),(1346,60480052314167),(1347,91816603738210),(1348,6789217068524942598277),(1349,828761849185206425),(1350,9445746396615486808224),(1351,136904970149960),(1352,1153060609605869629),(1353,1153045214564835488),(1354,9076870067985174544455),(1355,76473745623137274023026850),(1356,9076626847213795205143),(1357,115458654150789),(1358,120956212289669),(1359,846777897163571353),(1360,8523251547150365376687),(1361,116004315774998),(1362,1153060608667295932),(1363,137454457438398),(1364,1153060609606852796),(1365,9076843046387410083975),(1366,115461875736729),(1367,1153045214430683344),(1368,108307264643080),(1369,118210654806169),(1370,1071984270166999206),(1371,123709488152726),(1372,1040457422433992870),(1373,463918595878494230),(1374,495452589698654246),(1375,633900864988432126030097170566),(1376,1135011021691650204),(1377,8449437547608159715461),(1378,16711983288),(1379,123709488251030),(1380,117659959222405),(1381,77681785940469776760602760),(1382,70728949673533180990472342),(1383,56631627399206),(1384,463926292795432998),(1385,633901773306132834036647108770),(1386,1040455222471213192),(1387,125357748822163),(1388,139103322128532),(1389,9076870068535266418886),(1390,1135007172124975158),(1391,9445840973306166345890),(1392,1135017067729715261),(1393,1135007169977704471),(1394,140754200363223),(1395,68725987065885),(1396,1053966022829768839),(1397,9445872513899875238061),(1398,68726255394893),(1399,70728949673531531723030678),(1400,3557163037),(1401,2048766033420227578026672261546020),(1402,8486403092793753395252),(1403,9445872511699845071030),(1404,119989355976491107170304004),(1405,122407650373614628820762655),(1406,98966516506685),(1407,55529028624404),(1408,950367834143244420),(1409,14942159953224739758086),(1410,109963377180735),(1411,56628540112904),(1412,68723167977501),(1413,6752319063033396625460),(1414,30240126787613),(1415,1116958683184947225),(1416,1153060609606516893),(1417,120960373129285),(1418,9224480044422792798398),(1419,846777897163571333),(1420,454892702778163205),(1421,53332152967199),(1422,262474420603587145679784525828),(1423,1153060609338359998),(1424,11207573540),(1425,14647012062339038109700),(1426,15944596389893),(1427,60480052568119),(1428,53332488708127),(1429,56631627472951),(1430,436892599463755784),(1431,56627264954375),(1432,212945636025492529259076435972),(1433,1040449725382860936),(1434,34088551628819),(1435,34088551653395),(1436,1153060607727689918),(1437,1139545961628704990),(1438,1117012568382709880),(1439,9150589481488167305336),(1440,45633893752854),(1441,846776247694557221),(1442,1153060607593251003),(1443,16711868600),(1444,19949194611137382822494212),(1445,963817604156678169),(1446,53332622778385),(1447,120960373399709),(1448,53331616145476),(1449,56631426072631),(1450,56631627399223),(1451,1013431976714305681),(1452,981897982155882520),(1453,117653515984944),(1454,7674777890300112208007),(1455,9445872513899875115196),(1456,118211594543305),(1457,139102315454665),(1458,120960373399685),(1459,9445872504002324045969),(1460,47832447205383),(1461,1026936177184374916),(1462,1153060606586691772),(1463,16912310332),(1464,14765670421),(1465,14899929238),(1466,463926292795433015),(1467,8634089656273023344775),(1468,68725651243067),(1469,1126030763626258622),(1470,14094467093),(1471,140753999061214),(1472,9999425544),(1473,9150431836806692667540),(1474,74357129229057802105979026),(1475,16712007895),(1476,16712122552),(1477,1153058409442353305),(1478,11073273864),(1479,14831853662),(1480,12433582936723997425730),(1481,262470492148165809933201719312),(1482,1548350),(1483,56631425687559),(1484,115461875048542),(1485,2804229396311583113222),(1486,120960709066900),(1487,120960708673605),(1488,139104731644126),(1489,77380587579822930671272098),(1490,56631627227183),(1491,1026940575633997924),(1492,47833453633555),(1493,70730573144651400432124101),(1494,59380540940324),(1495,139103120842942),(1496,103366442524835),(1497,1139542110049312935),(1498,463924644064911433),(1499,56631426293839),(1500,20892130279429),(1501,4612140933121606918180),(1502,9076798001593969074199),(1503,1639378441399312433),(1504,1153049063459520688),(1505,59380540940356),(1506,40134724845593),(1507,99515802632220),(1508,423386197889835030),(1509,8389115933),(1510,8389091359),(1511,118210990350469),(1512,68726725247067),(1513,37480722140567033904218156),(1514,463900999598276613),(1515,8389001261),(1516,127008761372873),(1517,74357498236005667501949062),(1518,56631627014151),(1519,1044945627757289607),(1520,1044949476249747589),(1521,115461875736723),(1522,463918595274121235),(1523,140754200477897),(1524,66498484090639526938181777),(1525,495452590436966473),(1526,7674750867053080666247),(1527,83017289097254),(1528,17181941965),(1529,70728949664524332602507421),(1530,140754199961781),(1531,495452590638293065),(1532,2040040),(1533,74357535088955371162083490),(1534,56631627333679),(1535,136347495424055),(1536,563005485335814217),(1537,30239925461014),(1538,30239925461017),(1539,1067478469435760772),(1540,463914747386470468),(1541,12027664488512367419431),(1542,2990405),(1543,144296838723706290810476723457673614475268),(1544,56631426162767),(1545,4161183773),(1546,215511728767022),(1547,423386197889835033),(1548,7674638256168252850309),(1549,53331683303455),(1550,1108012517094400198),(1551,66496380738436621734060102),(1552,68725651431484),(1553,68727664902197),(1554,1076488417469587590),(1555,1013430877135978650),(1556,53332488675359),(1557,3557007377),(1558,1139547611433017528),(1559,16711950520),(1560,1035950524204638342),(1561,633901773896631326170330546338),(1562,1157548812446998676),(1563,1139548160517742812),(1564,122601385640006),(1565,139103322013844),(1566,1153060609606852828),(1567,846777897163423897),(1568,6789217058628868055173),(1569,68726255288373),(1570,130298906689604),(1571,9076798001593969991833),(1572,74356870898065282923020438),(1573,63778253305456582278062212),(1574,1035950523265114246),(1575,74357424376962982666748038),(1576,128106326491301),(1577,828750302635262087),(1578,8412544059460740653188),(1579,8412544059460740612228),(1580,436899747228942367),(1581,1044961022799421613),(1582,53332153073695),(1583,1062977070912282788),(1584,391843405828882440),(1585,14765162643),(1586,1126024165750923442),(1587,17614177713508382658974751463701684228),(1588,14765711556),(1589,139104932839614),(1590,1139534964633034930),(1591,125908847050953),(1592,9445795942809799827632),(1593,8449437548707872874653),(1594,1153060607593193645),(1595,68725987041367),(1596,1153045214564786336),(1597,1153045214094631057),(1598,125908511482057),(1599,9224480049372071608498),(1600,14765670533),(1601,1121527714492768390),(1602,7268863942938726662278),(1603,29139004497942),(1604,123709488029849),(1605,68726255165490),(1606,139103322128580),(1607,138003609215111),(1608,127008023060630),(1609,563017029805056045),(1610,4899495944),(1611,1153045214564942025),(1612,140751515803838),(1613,120959769223301),(1614,139102315061401),(1615,6789217068525815013509),(1616,139104060448988),(1617,2804229396311851466758),(1618,1040449725517054102),(1619,6778544181),(1620,16980476129),(1621,8449514099453962723388),(1622,423386199231766547),(1623,125908175888532),(1624,68726255181877),(1625,1139548160517439645),(1626,8117513257767505510534),(1627,1153051262548844593),(1628,123708817047700),(1629,1108007568822427783),(1630,12027736547755672788998),(1631,47832447107091),(1632,10773348927599706152964),(1633,16712007905),(1634,129199126601815),(1635,2040009),(1636,1108007568553951367),(1637,81917307691037),(1638,136904097587335),(1639,139104932970718),(1640,136905708339425),(1641,136904768757975),(1642,9076766473646993891463),(1643,122060220211335),(1644,6308945987),(1645,633901773859715322775500120212),(1646,1139541011276013700),(1647,1062977070778040521),(1648,1153058408234393753),(1649,9482765972356923302041),(1650,139102650605721),(1651,139102650998985),(1652,136904298651829),(1653,409875400349704217),(1654,6510272579),(1655,140752388219070),(1656,1450046),(1657,15053002574194771812358),(1658,16711868617),(1659,120960708747417),(1660,9076766473646994022553),(1661,124809335308436),(1662,6510329933),(1663,139104932921559),(1664,17614238560735380151456110419145769004),(1665,262463237744553761983627837444),(1666,1652857348336697348),(1667,1026938368556441637),(1668,1008926177124515936),(1669,262470492037476332790507159556),(1670,222108462841911),(1671,495452587550883862),(1672,122060220588179),(1673,55528894382100),(1674,2150150839503402592754188985507860),(1675,619044377362300580600430821538),(1676,120959769190533),(1677,391847256133115929),(1678,55528894365704),(1679,140754468823228),(1680,9076870067985174806567),(1681,129208120287433),(1682,963883583378350217),(1683,9076870067985376362662),(1684,1108014716520554631),(1685,391853303446839316),(1686,2150187984958800258232302042628102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfa697c20305b5 0x34c6211841f0aae 0x23a2697c29f1a5d 0x4ec3a14d1f9a3e) (w 0x178466f4d33826e 0x80c1134cdf8bca 0x34de68e88669a6b 0x24da538c1e114e1)) (q (w 0x19946668d39893e 0x34f628f89169a77 0x20a269fc20313a9 0x2e2c3414d418406) (w 0x350e26b8c549717 0x197a6a2c5570d89 0x17942f3849f0ce6 0x19a435e4d478556))) (q (q (w 0x352e00188669a93 0x27f2679c6eb19e5 0x19c42e182f50756 0x23a4659880093fb) (w 0x35360f488669967 0x353e16f86470db9 0x35462f085e70d55 0x8f42d089cb0b3d)) (q (w 0x13124e5c5e50bc2 0x18410a4d538252 0x179c24b865e9aab 0x1b443184d578bca) (w 0x35662f185e1092a 0x356e120823d0536 0x357643382ab1aad 0x357e2f285e30f65)))) (q (q (q (w 0x358602080cb070d 0x235411181e91ab9 0x33141eb84c31a46 0x34a41d5841f097a) (w 0x179433485bd03f6 0x3c41c34d238bc6 0x3c60e0816901fa 0xd542cc833911d1)) (q (w 0x3c4400837706f2 0x19c03d87e1027e 0x22fc1e488b1044e 0x34a40fd82151a46) (w 0x232c6af86690b7a 0x179442685e31ab6 0x90411e829b051a 0xc8c19c8d1e9a47))) (q (q (w 0x348c316828d06f2 0x1fcc17b8d369a53 0x2141c384a70566 0x34a440080f100ce) (w 0xa6c146884d027e 0x90411e85c511aa 0x34da3f9c3d51a46 0x34de46a828d0006)) (q (w 0x34dc465854f16fd 0x18b43f987e100f6 0x348c2e285cb1162 0x2a2a3f9c4bd0ce2) (w 0x219c69bc2ab05ee 0x356e11181e103d2 0x1d0c400805d147d 0xa6c20f8a671a52))))) (q (q (q (q (w 0x1fcc2e182130c5e 0x8f433885e50bc6 0x1f8202ecd230482 0x170c0fd805d149e) (w 0xa342f285e30fe6 0x19c469185cb1162 0x18be4eb881e80bb 0x22fc2e588b100f6)) (q (w 0x31523a1cd2300ba 0x347a3f9c2ab05ee 0x2dfa533c3230666 0xafc32384c30a66) (w 0x1f843f9886714ce 0xf5c00887f31a9a 0x22fc46a841f0756 0x7ec6ad4b7f8fc2))) (q (q (w 0x1d0c3f08b7f0b86 0x17942f1867100ba 0x23542e5862d051a 0x352202ecd230b8a) (w 0x9142f185e706d6 0x904691862d00ba 0x1d0e1aa8cf080bb 0x1b760918b410db9)) (q (w 0x179c19983311965 0x32325a0c3230bc2 0x127c6404b7f893e 0x290440f4c558a3e) (w 0x207a68fc28d1967 0x19b443e8d2386ba 0x35361ad870e9a53 0x178c2f3854f0d89)))) (q (q (q (w 0x35161aa8d449ab7 0x357656784c105c1 0x2c72659ccb310f9 0x23526afc2a10546) (w 0xcdc3874d63959e 0xaac5a088669acb 0x35a60f488d49acf 0x359c1aa811105e9)) (q (w 0x1ec1bc837702ae 0x35a26b5c66d051a 0xbac17b88671396 0x107c09f85569397) (w 0xafc4334d698846 0xbd417b829d1ace 0x1b146b489cb05d6 0x15646b587e10e86))) (q (q (w 0x272e33685e30bce 0x32ca53dc3b114f5 0x3564465828d1396 0x272e120823d0536) (w 0x2e4c66f83b71ac5 0x157c2b08cfd09fe 0x17446e88990bae 0x1d444334cb39162)) (q (w 0x22fc400833309fa 0x32cc57383790abe 0x19b43a186c50a66 0xa342f38d1f10fa) (w 0x18c436488e9014e 0x22c42f185e10926 0xa6c6ac88cb1396 0x2352659c241047a)))))) (q (q (q (q (q (w 0x2e4c66f8c110afe 0x15842af8cfd09fe 0x17446e88990bae 0x1d0c36285331162) (w 0x32cc101887d0cda 0x124c31886c911d2 0x178c2f389cb1162 0x29c02e88dd0bc2)) (q (w 0x8f414d8d591196 0x80c53d40a78482 0x29e31680a69397 0x179c1aa8d290d79) (w 0x4bc47d4cb38bc6 0x29c6598cf099bf 0x252c5aa887c814f 0x33c603d82289297))) (q (q (w 0x153c6ad84cb06d5 0x347e33582450482 0x86410b80651385 0x33560328cd49387) (w 0x17405382411385 0x7ec6628a7a9387 0x34a602e88dd014e 0x85c368866d0d75)) (q (w 0x16bc32184c30a66 0x7ec12085e30bce 0x17446e83b1014e 0x270c45f8d291196) (w 0x18b45ef49c39162 0x179c33687430d7a 0x8f414d82170bc6 0x29c4e1821900ca)))) (q (q (q (w 0x1e7202ec24100ba 0xf62053c6070e62 0xaf41bc462d80ca 0x2f7e333867a9387) (w 0x34a633382fb0cfd 0x904330836b0d79 0x179c5ef85e3048a 0x35660f48bac97bf)) (q (w 0xdca6adccc50ac1 0x2f7a6b1c87d1a46 0x33dc4004bdf8d9a 0x359e32388ee99ef) (w 0x2a3c45f83b11295 0x173c46a85c911ba 0x164a4a5c94917be 0x252a547c1eb0722))) (q (q (w 0x32cc1bb494b8d9a 0x219c53383729967 0x914120836b05f2 0x19e433b86bd06aa) (w 0x178c2f38bdf1296 0x252e02f83d88cef 0x299e07380df181d 0xfa25efc1e10b49)) (q (w 0xafa6b4c07b0756 0xa9416d4d6b8542 0x22fc5b88d149adb 0x9b4362864f0cd6) (w 0xccc1bc837306aa 0x22642eb85e30bce 0xbc3a54b718fc2 0xfac6b7c3b51a2b))))) (q (q (q (q (w 0x1ec4e9815702b2 0x14cc27e850916e2 0x18d423585610ac6 0x17444c85e10bc6) (w 0xd6440f4b718fc2 0x22642eb8d2306ca 0x282c0ab8159017e 0xdcc136807b0526)) (q (w 0x348e3f0833306f2 0x274c1f585091add 0x35be03d88990ac6 0x351c0778bd510f9) (w 0x13fc284875f0dfe 0x1bfe43388990bae 0x1cc434387930939 0xd541bb828f0e1e))) (q (q (w 0x1c1c39485330d8a 0x179c33586ff0abe 0x1bfe44c85d70bc6 0xaac6628d5711dd) (w 0x22fc091887d0cda 0x35bc238846d0dfe 0x16140ab8159017e 0x348c43385d500f6)) (q (w 0x1f841ee85a916e2 0x11ac6b446778cee 0x17842f186350f66 0xd9237fc05d0bca) (w 0xb6415f82930542 0x7a41bc837304d6 0x175c1998a0b142a 0x5640ab80bf1132)))) (q (q (q (w 0x18bc001436580f6 0x23541b2862f90ce 0x237403d86ff0b8a 0x340a1b2c7e10cee) (w 0x1b943c546778816 0x2dc637483788dff 0x2f560f282930451 0x232a23ccb9108f1)) (q (w 0xd961b28b918da2 0x1d44362882d10cd 0x20b62f185e70cd6 0x20044168d5b117d) (w 0x158427e85090a66 0x328c137482d8ac6 0x2354317815717ba 0x14d41998d4a8c5f))) (q (q (w 0x1a1c27f855f0d42 0x2edc31780751726 0x174446a857f15da 0x178c416846b0c6a) (w 0x17444c85e10bae 0x11ac6ad462f9162 0x172c5ec8635117e 0x17842f1862f11ba)) (q (w 0x18be458805d0bca 0x2f6610283bb159d 0x1f841b2862f1721 0x123c41688ca86cb) (w 0x178c31b846b1162 0x32ca317c05d0bc2 0x18dc24a87bf052a 0x20b602e85e10bc6))))))) (q (q (q (q (q (q (w 0x13fc28284510ebd 0x20b446585630ac2 0x13c05f802f13c2 0x1ec1f5815702b2) (w 0x22642eb862f13a6 0x17842f1863708d6 0x13e3f0836500ba 0x13c1b2c6c911d1)) (q (w 0x13c69e88e88c5f 0x35423f0c5e10c5e 0x1f84465856309fa 0x178c317863708d6) (w 0x13c474805d0bc2 0x18be0fd82ec809f 0x1f86539821b1759 0x20b6395820113c1))) (q (q (w 0x1a725c8c5e11951 0x1baa659c68709ba 0x1a7a691c1170242 0x1b026a3c6890656) (w 0x9c5a44d4b86aa 0x34c63368d309aa3 0x356e225845107c9 0x5c26b4c105009d)) (q (w 0x4245144d6f8072 0x1b4424a8a6c9453 0x89c10c82950f7e 0x1784120806700ae) (w 0xbc4536c1fb00ba 0x35c6336804f02da 0xb3c54481c306a5 0x91411e8d711a66)))) (q (q (q (w 0x13c17b8b911ad2 0xfcc2de4d338556 0xa5469a88dd14c6 0x178c11e808b0f7e) (w 0x13c2f28245109a 0x29c446a43f380ce 0xec4568822507ce 0x34942e188dd0406)) (q (w 0x107c2f183f31162 0x19c25e85e50bc2 0xd4c5a1822487e7 0x12d446e85210406) (w 0xfcc32786510cd2 0x91411e806714da 0x34cc43e8b911ad2 0x207c5848800847b))) (q (q (w 0x5a21f9c04f0386 0xfcc6b4804f047a 0x2e444748d3310fa 0x18c2e583d6847b) (w 0x107c2f185c30b7a 0x281440f43f38bca 0x12f41f988dd0406 0xb7c19c899887e7)) (q (w 0x13f429082031002 0x193c33484b511ba 0x8f40888d5507e6 0x2e444748d690482) (w 0x8f64658d3310fa 0x1efc36884950c6d 0x1742f085e3052a 0x2e44474833306f2))))) (q (q (q (q (w 0x17611e88cb10ce 0x17445f8d1f009d 0x18f42d6405d9196 0x178c2f38d44847b) (w 0x12f43368423083e 0x1c3a1f9c05d0ab2 0x1b244748bcd09fe 0x157c67e8293051e)) (q (w 0x130c62e844906ee 0x175c1558d57103e 0x34c4662866d1132 0x107e02e8559097a) (w 0x219c1b9833306c9 0x156425e8d31083e 0x296a1b2c3f300ba 0xfce29d812f121a))) (q (q (w 0x207a20fc50508e5 0xd9443e805d07e6 0x108e1aa86e086cb 0x3aa239c13113c1) (w 0x16b22ebc6db0df6 0x33da2f0c27304ee 0x23a42af8ae709fa 0x178c2f386bd0d92)) (q (w 0xd9445f8673009e 0x358c1b9805d06aa 0x26ac10d82be8bcb 0x2e3c20447bf86e2) (w 0x1741b288bf009e 0x11bc387405d90ce 0x2d0402e48018522 0x179c5bd405d8bca)))) (q (q (q (w 0x14cc1b288bf0bc6 0x2dcc45f45e380ba 0x17602e853306ca 0x914120836b0bc5) (w 0xd9445f805d027e 0x794397404f809e 0x4840aa405d8eb6 0x144113424180d2)) (q (w 0x54a122c3bf0096 0x1b2c58f4365823a 0x1bac1dd84c68bc7 0x114c30345e59a46) (w 0x17b434f4453959e 0x8a4135820a8bcf 0x14411245ed844a 0x2136344869e903f))) (q (q (w 0x89a433c2031409 0xaa243ec2251982 0xcdc2f342a98dce 0x25c40ed8acc8bcf) (w 0x226602782f70556 0x1e8a458c48f07ed 0x327c4fc821301e6 0xbdc155889912e2)) (q (w 0xca44264899918e 0x6ce0d9872a917f 0x2ee2465c2130b7d 0xb411448d5804e) (w 0xbdc44048dd804e 0x177432448e98fca 0x172c4af490d8bbe 0x2d060e387aa94db)))))) (q (q (q (q (q (w 0xb125a1c71d0bd9 0x1eca5c8c1e3065e 0x2ee62e286090b02 0xbd264fc1c3127d) (w 0x17442d34cc58cda 0xcac6b54cf78be6 0xd641af872a9a3f 0x34c61ad872a9a4b)) (q (w 0x2382699c94510d5 0xa843744d4594da 0x207e025881e9aab 0x131c02680470449) (w 0xec12e481f903e 0xbb26abc5a504bb 0x35226b1c1dd03b6 0x18246934d498c12))) (q (q (w 0xf9a693c6690b02 0x1e8a6b4c3b300da 0x4ec3c64d6b8276 0x212c3b7887a9ae3) (w 0x185c59d4d73809e 0x17142cf4d758cd2 0x2cd60948b349aef 0x35e64698d2711b5)) (q (w 0xefa6bdc60103ed 0x16046bb4d7d8406 0x91e02782469aef 0x27d21a2c04f0689) (w 0x13c4b149f5809e 0x26d602789b492c7 0x2b32569c04f15a5 0x13c5774acd809e)))) (q (q (q (w 0x5e027801695df 0x8200ec04f0039 0x13c5744021809e 0x1dbe027876e95d3) (w 0x2eaa163c04f058d 0x13c5f94bab809e 0x2a5e0278a9697e7 0x30ca388c04f0e21)) (q (w 0x13c5d14c33809e 0x2dde0278b769747 0x345a3bbc04f0eed 0x161c473404f809e) (w 0x35ae09b8d6a9a2f 0x35fe05580bf0265 0x76c4218d27108d 0x360e69387dc9b03))) (q (q (w 0x1cba6c2c0170f49 0x843cd4d8786b6 0x843c64d89802e 0x11ec5bb80171b17) (w 0x743cf447b890e 0x35726c6c0170042 0x2c9c10186051a96 0x357630286389a97)) (q (w 0x363e010801d1b09 0x151620084050a89 0x364632882ad15ed 0xafa6c9c3330d45) (w 0x746c54d958c82 0xcbc3974d8b802e 0x36543504d97864a 0x30cc2918b589b33))))) (q (q (q (q (w 0x2cec58f86170c2a 0x18444da4d9b8cd2 0x1a343e58d9a9b3b 0xecc2634d9b8d96) (w 0x7740ec82d09b3f 0x368e30286c09b43 0x1f9a6cfc1311b3d 0x7043d5496792ce)) (q (w 0x146c6844da58fce 0xd142fd852f0d66 0x20fc3fc89630c1e 0xdca297c3690d92) (w 0x29741784da78652 0xd6438742f183b6 0x36ae08e8c869b53 0xf6c22e845f0d75))) (q (q (w 0x281c23185569b5b 0x740114daf963e 0x20aa6d8c0170042 0x25c60ee81db12e2) (w 0x1f1407b81070f41 0x41e6b8888081ef 0x35c60e181c70f51 0xf926c4c01d1b11)) (q (w 0x1eb42df4db38856 0x36d61b48c328f5b 0xfe26dbc53b1041 0x2b326dcc4870736) (w 0xedc0ba4dbb92ea 0x183630685bc82eb 0x15442a5852511c9 0x36fe09181529b7b)))) (q (q (q (w 0x30f26e0c4950af5 0x14cc4774dc38dae 0x18543348b3a9b8b 0x17d41cc85a69b8f) (w 0x152c2a888e49b93 0x144c2918d8e9b97 0xffc22b83da9b9b 0x19342d14dcf87f6)) (q (w 0x374e53c83869ba3 0xfe26a6c3571a99 0x1bfc2f74dd588c2 0x375e4f08d248dff) (w 0x1e1a6ecc48b0af5 0x342a6edc1370276 0x361a685c3bb076e 0x258c6d74d8786ae))) (q (q (w 0x377e01482c49bbb 0x30ca6f0c3450d5d 0x2c7c6cd8d750a26 0x22226bac7cb0d1a) (w 0x23426cdc6b30bd2 0x21da6f1c5c90b9e 0x7a42c84de58b9e 0x1af42318b1e9bcf)) (q (w 0xc6c32f44638d1a 0xb1441c882e8637 0x170630585c0905f 0x239241cc5fb12c5) (w 0x35ec2d14de989d2 0x7d42d14d7b8b3e 0x743c343a18742 0x28226f5c021002e)))))))) (q (q (q (q (q (q (q (w 0xf142e04a098246 0x17ec12b86328b83 0x18ce13d86329bdb 0xd346f7c6111745) (w 0x184c3184345868a 0xa161428632869b 0x1afa319ccc710b5 0x2e8c4b1860f1bd2)) (q (w 0x24d435785fb0bf2 0x19b4364868d109e 0x37c630d8ba29bd3 0x146e347851b0d61) (w 0x1ba26f8c5fb1be1 0x171462f4df3860e 0x37d630b8ba298bf 0x365a237c46f0ac1))) (q (q (w 0xd744054df78dce 0x37ee03481569bf3 0xd3a6fec2a10e1d 0x185c1174dff8626) (w 0x185e0f182be845f 0x1102700c06d044d 0x19946164441807a 0x4061558100985b)) (q (w 0x17026e4c5d11b91 0x1b2c0cc45c18b96 0x31ee3688c7a8333 0x2f4a48dc5cb1235) (w 0x12646754bd3849e 0x13e336804e99d7 0x33ca099c0ab0265 0x7741784cf386fe)))) (q (q (q (w 0xd16364834485e3 0x34b2312c6251be1 0xaac6c84d2d86fe 0xdfe1bf8d0a9b23) (w 0xea2685c6691ae9 0x1a0c2cd8c810e12 0x1aac32784b3087e 0x1b5433f864b0a3e)) (q (w 0x342e3658d0a9aeb 0x25920b7c66302dd 0xbe44c949658ba6 0xe0e1c186309be3) (w 0xff2701c5d1125d 0x36745d14e058106 0x4d4364884f1bd2 0x2d7e5af89349b3b))) (q (q (w 0x2042703c1e70585 0x183c00b8021003a 0x14ec3638661135a 0xd0c53b4e098a66) (w 0x4044fc8dba8687 0x29de42782f70556 0x1df26ddc08502d1 0x19844964e0b8da6)) (q (w 0x2ba40108d84925b 0x1662574c5510a96 0x1ab26c2c13512c6 0x18244b185fb1bda) (w 0x1ab634686c90b32 0x18325b3cb670f75 0x286c62f460d8c96 0x2d141234a1b8b02))))) (q (q (q (q (w 0x182455a4b45936a 0xe2a55ac1db03be 0x383600e8021002e 0x208265eccbd0ac1) (w 0xf8c2b04e0f86ca 0x384e51688b29c23 0xb0a417c1e9105d 0x45c0a942c38546)) (q (w 0x385e36a867a9c2b 0xc7a105c0490415 0x38662e285f31436 0x284470dc03f0975) (w 0x18244d64e1d874e 0x13f42af85330ce2 0xde411082c49c3f 0x3884191892a9c43))) (q (q (w 0x202a70fc1591c3e 0x387e70f8e2386ca 0xcc43f7852d1255 0x21540ac8e210646) (w 0x2bac48b492b9c3e 0x14b43f54aeb8d1a 0x389619286e89c3f 0x2baa495c6c91255)) (q (w 0x344b18533171e 0x1f12713c68d0b32 0x1f2c7134b119622 0x24ac3e78e298d92) (w 0x1fe41988e209257 0x205a715c51f0a5a 0x3882715ce2b1272 0x56408e8e2b0646)))) (q (q (q (w 0x54c08e880b1256 0x38ae0f385ec9c43 0x38b604981090361 0x38be2c085c71335) (w 0x24e2718c11d1015 0x38643ed4e338646 0x1f6428f82c503d2 0x38cc71087cd1256)) (q (w 0x388449587d90a3e 0x38666db855e9257 0x29d211ac2350b29 0x14a46d845958a2e) (w 0x38862968a758a2e 0x2c20c7c18f0d5d 0xcd439741a18342 0xe444ac4e33864e))) (q (q (w 0xea24acc1ef1632 0xac2c94b19886e 0x2d8c32a8c369c6b 0xa841604b638bf2) (w 0x38e607c87a49c6f 0x48c14f81911281 0x6464958c611c46 0xde2630c0f91141)) (q (w 0x346a71dc2c50496 0x296c40b4e3d86ba 0xa7c52d87c69c7f 0x6443e6892b1c83) (w 0xb7c02884c88323 0xcc4588492b8262 0x14b46f04b118646 0x390e24b84c49bc3)))))) (q (q (q (q (q (w 0xe12722c2950451 0xe8c212801d0042 0x275c4104e47874e 0x22cc725c07b1c93) (w 0x841c484b89c9b 0x109400e80171756 0x393e1c6888c9757 0x1f9a5a1c6df1685)) (q (w 0xf9a728c4fd1852 0x4846fd4e538852 0x160f180049bf7 0x31124e1c9c30451) (w 0x10941c34c45871a 0xe7c1cb84a30942 0xffc25a83c5079a 0xe2272ac5cd07fa))) (q (q (w 0x128c2df8aab03b6 0x12ec01c83ef0cb2 0x198c2e68e55096a 0x17362508e468b7f) (w 0xb5c003829f0009 0x198e1aa8914800b 0x3782555c1231425 0x1a342968aeb1bea)) (q (w 0xa7c60288169beb 0x17e42a58db09cab 0x19a4654800d0332 0x36c636487f90d1a) (w 0x20fc6fa8e5510e9 0x2eac21288589cab 0x25142fc854b003a 0x19a4654800d0332)))) (q (q (q (w 0x36c42968e550d1a 0x1b240c880e501b6 0x2a8e1d58aa29b63 0x30ca72ac4fd1851) (w 0xc141788df51ca2 0x1a34364859906d2 0x64407284bd0ce2 0x2e5435742f19b62)) (q (w 0x346c3f7852d172b 0x1a34364859906aa 0xbc60c880e505e2 0x1662356cab50d59) (w 0x382c17846638cc6 0x36c62948d8e85e3 0x209c0c880db1065 0x1a345ca419185e2))) (q (q (w 0x39542cc83550d92 0xbc4405819110be 0xbc628b8db08323 0x2ca5cac317069d) (w 0x13126d8c03d0072 0x2ac2eb4e518932 0x27840968af88baf 0x354e24d8d529cab)) (q (w 0x15442a585f916b1 0x342e0c88ca91a16 0x6446858e290fb1 0x342c72087ce9a17) (w 0x241a0c8c1910f9a 0x40c3d14d0b807a 0x25e40114e2981ea 0x25ec43f49798f36))))) (q (q (q (q (w 0x395e14f8c029c83 0x323272cc3231119 0x842128389070a 0x1f4c245801d002e) (w 0x147c49f857b107a 0x36c5894e5b8dae 0x12ea589c82f111a 0x21141624e5d81b6)) (q (w 0x3232422c1e9111a 0x4bc40b4e5f8752 0x398e14f89949cc3 0xc8c19888f30d5d) (w 0x25144ca88d691e7 0x399e07a84b49ccb 0x350e32786511a85 0xe742e886f1195d))) (q (q (w 0x7e416946f18be6 0x39a6327865109ae 0x39ae16282a31735 0x39b628b84a10965) (w 0x183c4d684590c6d 0x30cc2fd82570b2a 0x19b4427868d12c6 0x198c4104e6f9bd2)) (q (w 0x39c61b48e6e8cc7 0xf5a370c6e114f5 0x2ad42e185cb08ba 0x39ce00d81db03be) (w 0x286e2f985c51435 0x21fa73ac6430985 0x190c03e4e7799be 0xc54636407d892e)))) (q (q (q (w 0x25145758583069e 0x399273cc5170942 0x39bc6d785171ace 0x39dc33683450ef2) (w 0x213c15b8559097a 0x208429d868d11e6 0xfcc41048f391be 0x3674732c87f1acf)) (q (w 0x128432f4d9d90d2 0x7740ef84251cdf 0x2bdc1c4831a9cef 0x155c0108017003a) (w 0xc6e6d7868d1cee 0x245440d8d591031 0x21e447788708aaf 0x218c0978aba922b))) (q (q (w 0x24542ab86331016 0x327431b84970bd2 0xc4c1b5877904fa 0x198433d85cf0ba6) (w 0x14cc1aa8e0b1a52 0xfcc40d4557999e 0x21e273dcd2f122b 0x379673d8de51ab2)) (q (w 0x202c4318cdf10a9 0x28c42f48de50c66 0x333c29984590aae 0x36bc1aa831b0c1e) (w 0x174c2e787d30b06 0x12f433d8e0b1a52 0x155e5f886610ab2 0x3e466fcc070971))))))) (q (q (q (q (q (q (w 0xc5415a834f0026 0x128457589170cbe 0x2b142c1831b0a2e 0x1a3417f816f12ca) (w 0x31b20b7cbf10cc2 0x39e46d742b18562 0x36ac40842b58b32 0x8400b801d16b2)) (q (w 0xad4619851714ea 0x12f40b783450ef2 0x2fc473b85570ab2 0x197a0b7c68d0cc2) (w 0x2bac2c1834f062a 0x36bc28b84a1128a 0x1e6a15ac68d0b32 0x2d641aa89631a36))) (q (q (w 0x36bc0108017003a 0x28c435785fb0a2e 0x156425e8e7702de 0x155c5f886610d1a) (w 0x17ec12b863682df 0xc562e48e7a84af 0x1f3c18dc9d910e1 0x18e42e98315101a)) (q (w 0xc561aa836b04fa 0x39cc4218d590f3d 0xd1400f80150036 0x251448b85e9062a) (w 0xc4c12b834f0a5a 0x19842318557097a 0x5bc3078ccf08b2 0x1de619887ee862b)))) (q (q (q (w 0x18443578de10569 0x1a346d78a070a2e 0x95e22c8256856b 0xdae11b823b06d5) (w 0x1aac6408c070965 0xbb40fd8ad088b3 0xc6e18d880c94eb 0xa7c6ac8a911329)) (q (w 0x192c32784589523 0x37963238aba9bc3 0x1f7273cc20305be 0x1f5409788fb1c16) (w 0x1bd43e3853b17ce 0x37c43e74e0b8cc2 0x382e33086f51c16 0x39e25c5c2fd1715))) (q (q (w 0xfcc4094e798246 0x39f62e78bf89cf7 0x7460ef81d1108d 0x19845f38aab1cf5) (w 0x37c418d4aab9c16 0x382c3308be71556 0x12e41c688888637 0x30da444c6550bd2)) (q (w 0x265432a86450b6e 0x2aae0f4851f1626 0xc8c55288890d5d 0x147c41780db1556) (w 0x19b44b182b49113 0x21d2589c83f1557 0x12f45758b13137a 0x26b261bc85f03d2))))) (q (q (q (q (w 0x183c3368ba304ae 0x37c664b87d284af 0x3273fc51f0a96 0x22245d34e818a96) (w 0x3a1628f89a09d07 0x34f42fc8e7f1d06 0x39fe0e38e5a9a7b 0x38fa741c51f1289)) (q (w 0x12e41c6858f0c8a 0x48c4f9458f820a 0x2e8c43a858f0fb2 0x17a441f81350c22) (w 0x4bc5e4458f922e 0x27ce2998355102e 0x163c32788ff140e 0x26d43088ba310ea))) (q (q (w 0x322c7c83f026a 0x2dd4463859913e6 0x219c40b4e3f8d1a 0x18c42e588c71d0f) (w 0x342471f88a908fa 0x21d42c785170d52 0x20fc4da86111746 0x26b22c7c13517e2)) (q (w 0x4147348a0713e6 0x2e8c43a8e3f1152 0x231441f81350c1e 0x2fc438585171a12) (w 0xd542998c1693e7 0xc0c1668a07135a 0x2e8c43a89f30fb2 0x1c2c28b8d090c1e)))) (q (q (q (w 0x20fc5f881350b1e 0x280c56c42cd918a 0x27ce08288328b1f 0x147c41989a11ced) (w 0x24443278655087e 0x147c08289251876 0x4c07d8cde9c7f 0x152c6138c970306)) (q (w 0x32a47428b590942 0x38fc181834317e2 0x60e16b851f12b6 0x1f3c1a1cdef1689) (w 0x147c63a8e3f0f96 0x280c6d0883299bf 0x48c501c14b0606 0x39dc1a14def85ae))) (q (q (w 0x147c63a866d0332 0x280a1a1cbf10d1a 0x27ca501c3431412 0x28405a49f3909e) (w 0x2b42734c2970102 0x2a661d884c91532 0x20fc58982570a8d 0x145c2948d089627)) (q (w 0x24442fc8baa9d0b 0xc5c6134bab8fa6 0x2bac6c7834f0942 0x396c0e18bf11272) (w 0xd9218bc51f0f9a 0x320472f4e8981b6 0xe246464e5f8a3e 0x249464e8b949d17)))))) (q (q (q (q (q (w 0x147c49c84a1184e 0x23fc4928dfe972b 0x15c40e1845b1932 0x170a22dc551107a) (w 0x84630c821107a6 0x1b7452f83551b45 0x32408743d38246 0x121e24385708c33)) (q (w 0x1a343578323186d 0x2a5e41f8a97186f 0x397a64cc12302ad 0x19546464c9d8caa) (w 0x43455286af180e 0x6645d54c8d8592 0xb5c17f8e5b02ca 0x368e6ba851f1bc2))) (q (q (w 0x15c272fc6251951 0x2eac24b84811b8a 0x2d26e2c51f15b2 0x15c40e4803908ca) (w 0x20f43148c070882 0x2eac4888c3b0902 0x147c6464bab8a3e 0x2eae63a8baa991b)) (q (w 0x21dc746c8851031 0x2e046e24e8f9a52 0x218474787db00f6 0x147c6f0867b1bc6) (w 0x32345d54b819156 0x19ec5c0895b1716 0x2e066ba851f1bc2 0x336e28f8cdb15b1)))) (q (q (q (w 0x7226e2c4250711 0x371a232c465016a 0x379452d4dc78aa2 0x31d45a24de3825e) (w 0xf4c29984c898eb 0xb3442f43d38246 0x3a3e3468a909bcb 0x29ec377c3550ddd)) (q (w 0xec41018d2f150a 0x181a748ce8f1156 0x23bc3cb81ff176a 0x2e6c36f8ad117ee) (w 0xb1432380c3005e 0x17a449a8323132a 0x9bc6538bad0866 0x3a4e2bf81e917b2))) (q (q (w 0x2d344b1846b16cd 0x206415a853b18ba 0x19b442188c5097a 0x175474988ab10ee) (w 0xadc33a85a91d22 0x1abc29687fc96cf 0x3a464ca83230662 0x26541918331031d)) (q (w 0xa7c52d88190d1a 0x363412b8934831f 0x31b42c884a10bd2 0x21e40f4829d0c8a) (w 0x1a342c188471d22 0x2e8c3bc4e9197e2 0x24d435785fb0a5a 0x1b9a2fdc68d0646))))) (q (q (q (q (w 0xa8c01786e9103e 0x223416286470542 0x3a4e0f486fd132a 0xd5466c85fb06e2) (w 0x16643048e730a66 0x12f47488669001a 0x17ee5b3818f0d1a 0x210c4688e2710ed)) (q (w 0x2d9c0c785fb118a 0xfcc5ba88128bf7 0x13f4191870a96cf 0xd542af83731c4f) (w 0x206c00685990a66 0xfcc5b38e918d1a 0x3a561f9881896cf 0x35745394b6796ce))) (q (q (w 0x2eb41bc821b051a 0x245c35785e90646 0x31742af846b09fa 0x2e8a6aec68d0a76) (w 0x204c09a8bf70c0a 0x3a5e6ae880d1016 0x175474b8d5d1011 0x19d46f28b670b52)) (q (w 0x18445a24d5d8bf6 0x175442388630c72 0xde41aa828d0b32 0x2bac357832306e6) (w 0x31742af846b09fa 0x3a4434686750a76 0x19d42fd8de51aba 0x1f4c2318ba6968b)))) (q (q (q (w 0x2184336813512c6 0x2d9c5a2884310ee 0x19d45f885fb1bca 0xcc47498af08bf7) (w 0x2d9e3ad86e8968b 0x158a686ce331a19 0xdda283c4710a0e 0x1cfc6864d5d851e)) (q (w 0x391603c8e449a1b 0x157c5cd84fd1b35 0x17a452c4d9b99fa 0x7a435789170646) (w 0x2e6c72c49178d1a 0x131440f80bf1b36 0x13f441780db00fa 0x29660f48cfd0abe))) (q (q (w 0x20bc35580db1081 0x1f9c2968916905f 0x329c5a28a590a76 0x181a48bc5fb07ba) (w 0x206c3cb8b271656 0xd5c14985990e4e 0x9a41b9837906aa 0x20743858c750646)) (q (w 0x352c40d4a599012 0x13f42af8533001a 0xfcc405868d14b2 0x2d167378dae94b3) (w 0x2aae4138aab10a9 0x2e4c653c57f176d 0x2d126a5c87b10f2 0x2d16346866d0556))))))))) (q (q (q (q (q (q (q (q (w 0x2d143f785011a95 0xd5414a85990b06 0xdcc1bc855f19fa 0x12f458d853b18ba) (w 0x160c5a24d4b92b6 0x20344048d8512c6 0x1abc1918aab1a96 0x2aae34684bd15d6)) (q (w 0x202433681351bb9 0x145c614880d1016 0xf7425e8aab09fa 0x17ee48b85fb14b2) (w 0xad41f9866d10ed 0xd5442184bd1032 0xadc2fd833106e6 0xd140c78876922f))) (q (q (w 0x245c3fd852d0d5e 0x245e34685fb1086 0x29665d18e9510ed 0x4d44218c750c22) (w 0x2e9c3078a589557 0x218409a8aab0a2e 0x17ec4218bf1122e 0x63c58988748bf7)) (q (w 0xb346f28c371d0a 0x17ec4628675097a 0x2dc1308032831f 0x11ac14686368067) (w 0x3622166c56106f2 0x1afc1d8866d150a 0x17443078d8d1bd6 0x11ac31b863b0c0a)))) (q (q (q (w 0x158c14683550a66 0xc8c1bc83730abe 0x145c2f986a51436 0x251427e82b70a52) (w 0x25ca2fdc5f3126a 0xde41b9828d06aa 0xc8c2f98d8f0c1e 0xdcc21182cc8d4b)) (q (w 0x17cc21289b50c22 0x277c31b42cd8646 0xb343078379051a 0x145c27e85f30d4a) (w 0x25142fd83230a52 0xb360c785f3126a 0x95c43a832314ad 0x251449a8e85107e))) (q (q (w 0x63e166818f0be6 0x175a14bc297048d 0x23f435742cd9aa6 0x17ee04583fe8847) (w 0x343a352cbb1104d 0x1b240c748fd8406 0x395248bc559031f 0x143a4b9caf9024e)) (q (w 0x39ac446450f8efe 0x59a3bfc1e9132a 0x1bc691416780fe 0x295e0378b249437) (w 0xde252cc06f1415 0xcd619a8aab8526 0x2be61f280730729 0x1922589c0ff0975))))) (q (q (q (q (w 0x355415f4b25861e 0x2e8e1478e32968b 0x14d45d3c5010abd 0x30de29d88129763) (w 0x11ca687c59911b5 0x2fdc46d44738252 0x9d460a4d4b8bb6 0x2fdc5688c158e6a)) (q (w 0x32dc1bc4d4b9a96 0x2aa427e83230ac6 0x17cc34689450d92 0x2be657c83e8996f) (w 0x355657c87490e81 0x1baa6c4c6530b85 0x1f1a6c6c0e701be 0x128c7334d9b87e6))) (q (q (w 0x37766ef81589b5f 0x21d446289b310bd 0x34f26efc8c9118e 0x22243ed4de58dae) (w 0x390c2c74e558dae 0x163e28f8c970a66 0x390e36b88891d19 0x390c43188671015)) (q (w 0x21dc444885490cf 0x39543e64e438dae 0x377c4338e429cab 0x19d40c14867922e) (w 0x1b5c71f41838dae 0x19d46f78182922f 0x60c50187ce8307 0x1b5c33a8867122e)))) (q (q (q (w 0x219e0c78e83031e 0x1eea48bc3b113c9 0x377e36b87af1112 0x108c2fc81030751) (w 0xde41918aa51092 0x1b5c28f8ddf052a 0x147c4a28e5b038e 0x38fe4eb880a9bdf)) (q (w 0x37bc72a8de51471 0x222440c4de5831e 0x37926f7c80b0dae 0xd0a6f2c18f1d06) (w 0x219c6f28e438dae 0x17441c14de5831e 0xbba1c1c5f3073a 0x192c32b816502b6))) (q (q (w 0xc8c1aa86af1092 0x377c14a837906ee 0x56e36b851f038e 0x39542c7811d1bdd) (w 0x147c36b893f02b6 0x163e28f8b6282b7 0x123c1c1834302b5 0x219c0c786d71bca)) (q (w 0x275c40b415b897a 0x1d3a1c1c07b0687 0x295c0ab83951a46 0x219e08187729093) (w 0x2d8e1ff805907ed 0x38526efc10d0f41 0x122400b4de581be 0x29746624def88fa)))))) (q (q (q (q (q (w 0x254e038895294bb 0x32b270ac02f07cd 0x37b46ff4cad8936 0x391c61d4ded8c1e) (w 0x24e4365845b172a 0x395665486010a3e 0x7472384251d15 0x116c5ca80f50206)) (q (w 0x147c49c86cb1caa 0x116e65486010bfe 0x180652f82d90b61 0x28325cac63d17d5) (w 0x1c7439186df1606 0x52c69e83169953 0x63c6e386cb0322 0x280c66f431782b6))) (q (q (w 0x280e0c786d70cea 0x280c18b8183031d 0x275c4064183862e 0x2834373431780f6) (w 0x2fc2eb4a039606 0x56c22d8190941b 0xa143064cdf8306 0x16046e185c50be6)) (q (w 0xa12306c6d7050b 0x26d40ad81830a3e 0x63c36b818f19be 0x60c0c7851f063e) (w 0x1c5c6608378850b 0x32a450183230bda 0x374090812305a6 0x28b452b815701b6)))) (q (q (q (w 0x1f2c392807b0fd6 0xa140ee81d91062 0xadc2c285a90cea 0x60c0c78cdf08b6) (w 0x18344da428582b6 0x337c1428939106e 0x63c28f818302b6 0x171c1ce892e831f)) (q (w 0x60c0ad818f0b02 0x235c5ba88de82b7 0x63e0ad81839166 0x22b44558a9110b5) (w 0x60e3638182850b 0xc7e0ad88f31bd1 0xe342f48b8f105d 0x15fc6db8593175a))) (q (q (w 0x1b240ad88df03d2 0x56c46688d710d2 0x2dd4462445b925a 0x1b4c2ab460d918e) (w 0x1a34142860d0aaf 0xa1622d85d50da6 0x34a4142855710e9 0xa1622d85d50da6)) (q (w 0x218c3e68e7910b5 0x155e72587e288b7 0x157a306ca390f99 0x107438584fd1c12) (w 0x5be5f8816f062a 0x231c3ec8e791151 0x60c142818f02de 0x60e142845b02b6))))) (q (q (q (q (w 0xc5415a88391461 0x21fa0c7c661097a 0x60c0b7815b063e 0x1fe42968a9682df) (w 0x21d43ec807b144e 0x56c0b788c5119a 0x1f8a0b7c183050a 0x25b44ae42b58d8e)) (q (w 0x55c40181fb0222 0x28b45138ad101b6 0x235c43f830500f6 0xa140ad82b50da6) (w 0x237a15ac16f0306 0x5bc0ad82b50d8e 0x56c0c788b282df 0x60c43888a9106e))) (q (q (w 0x5bc45986c702de 0x2e9c209416f82b6 0x60e0ac80e31a46 0x5be142816f0c19) (w 0x63e36b888911ad 0x56c0c788891701 0x378433d42858dae 0xa16142816e856b)) (q (w 0x35d46d189db1321 0xa14434885b0daa 0x36720b7c15b02de 0x2334142c2b702b6) (w 0x1f6218ac15b02de 0x5bc18a8b8b1c16 0x11c40c18156862b 0x1ec6db856108da)))) (q (q (q (w 0x233444f88e31006 0xc540b7895b02b6 0xd0c18d816e8307 0x60e0c1831500f6) (w 0x2a6218acb7510fd 0x10c35384b90c9e 0x1fcc17b8a8b059e 0xaac0ad88d7020a)) (q (w 0xc542ab815b1b6e 0x60c0b788cd11ae 0xc560c186c702b6 0xc5446f86c70305) (w 0xc6c459418382b6 0x60c0b788a902b6 0x56c0c188b30d8e 0x5bc4f987e28307))) (q (q (w 0x22cc725815b0306 0x2eac70b431582b6 0x35d45c58c8d1bc2 0x147c0b7895b062a) (w 0x5be0c186cb0306 0x1664738866310fd 0x56c434816f02b6 0x1b240ad88cd050a)) (q (w 0x1b4c3be816e8307 0x1f8a0c1c18302df 0x63c43442859c1e 0x1f8a0c7c15b13e6) (w 0x56c0b7818f1c9a 0x4fc49841838306 0xc562a784ce831f 0xc6e68b84fd0015))))))) (q (q (q (q (q (q (w 0x13f443287510ffd 0x2dbc68b8c230672 0x177c2ec8d0f11ce 0x27b4432431f917a) (w 0x32dc17288e71846 0x177c2ec85c51a4e 0xdcc191884b12c6 0x26c40bd434386aa)) (q (w 0x35e41728c7288b7 0x13f43ff845b11a6 0x308c2c3833910ca 0x1b044738b6f12c6) (w 0x176430486d11676 0x236c33985df1096 0x10243ef445b8a9e 0xd0c68b800309fa))) (q (q (w 0x116c464831f1b0a 0x155e45e88db1096 0xc7c1a18de711a5 0x17742ec845b1192) (w 0x1bf218fc8bd11b6 0x21ea1a1c8d303d2 0x153c4c6431f863e 0x18362e48bf888b7)) (q (w 0x50c3c0810d1585 0x2192331c2ab0282 0xc7e43d8557063e 0xeac2ee85db0b55) (w 0x127c2a78673099e 0x2a1c175455790f6 0x176461188e68dfb 0x7ec62447258bbe)))) (q (q (q (w 0x176c2d585ad0756 0x345a3bec6730bba 0x28a424f895d09fa 0x54c64380db0ffe) (w 0x1fac33188648fd7 0x5040a187810222 0x12c1f08b9a8cc7 0x37c0ab817b1246)) (q (w 0x234c001886502a6 0x23243be81110cc6 0x21ec2ed84070aae 0x28c21f0c31f117a) (w 0x18965268ad30c4a 0x1b3457285cf0685 0x21921a1c2f910ca 0xe3438686639846))) (q (q (w 0x5ee2ef85d902f6 0x1df62ec85df1845 0x258c0ab811109ed 0x42c16981f300f6) (w 0x7ec39288650556 0x234c18d88af0b5a 0x142419187ff02f6 0x239c68b869f09fa)) (q (w 0x176c2ef884b0bb2 0xc7c43d88bd0bba 0x2f0c55488d282f7 0x389c2b183df0d92) (w 0x176c2d5868d0bb2 0x1f7c0bd83230bba 0x2f0c469431b863e 0x158427e83df187a))))) (q (q (q (q (w 0x1b245d785330abe 0x16ac18d837306aa 0x1a342ee85db0bb2 0x1f7c18f88bd02f6) (w 0x1d84073872c8637 0x278c0e980bf0dbe 0x177420882330bbe 0x35cc1824233912e)) (q (w 0x8cc23b85610a66 0xef43a987550ed6 0x10342d585ad00a2 0x5ec2ee85db080e) (w 0xc7c43d88bd0686 0x5ee18d87df07c2 0x1e02119cd5911a5 0x30cc291801d002e))) (q (q (w 0x19cc4258d11032e 0xda42a78b390d1a 0x2cec3658b3908be 0xc6e55b854f0ce6) (w 0x22f40bd85571191 0xc8c2a3417b863e 0x2ebc1aa896306e6 0xd0e364887b1096)) (q (w 0x157c27e8c3d0465 0x1a3436483430a66 0x244648c2311ce 0xbdc43285ab0756) (w 0x17742ed85df0bb2 0x36d4175400990f6 0x176c4258a870d1a 0x14cc09f8b8f0bba)))) (q (q (q (w 0x8cc35a86fc8467 0xd0c09f85dd0bb6 0x2322004c87b0012 0x21ec09f80090636) (w 0x13f420486628013 0x14cc2ef85d90abe 0x322446488e70996 0x21ec18f817b0012)) (q (w 0x176c2d64009917a 0x182c56d417b8bba 0xc6e5f083848467 0x208a18fc5db1245) (w 0xa41114343910a 0xf860fe882c87bf 0x12ca208c5e91845 0x208a2abc4bb10ce))) (q (q (w 0x4fc17a45dd91da 0x236445288b48bbf 0x10cc2f7460b919e 0x30442258e748cc7) (w 0xf8459182de8dfb 0x1cb614f80df01ce 0xfa23b0c5131be1 0x1baa3f5c157177a)) (q (w 0x20b620981130232 0x20be0ee81df0cbd 0x20ea41cc06505e9 0xf0c267486782b6) (w 0x285413582289113 0x160a469c1e900f6 0x153444445b38b66 0x236e3398cf89113)))))) (q (q (q (q (q (w 0xc52479c66b1675 0x440a243158cd6 0x50c0a08384925f 0x55c01381529263) (w 0x25761498bd69273 0x26c638387290e55 0x178e335854f0bc5 0x12ec25b84eb0a61)) (q (w 0x1ebc045885a89d7 0x27ce04587aa93db 0x1965dc80651a4d 0x61a30bc33b0c2d) (w 0x13fc2094a038cba 0x12402585ae9463 0x36251ccbdd02ae 0x2a1e25382b30282))) (q (q (w 0x55c15280491a05 0x1d9c16e82e11272 0xe242674a91966e 0x320c2674a97870e) (w 0x1c340114a998cf6 0x204256dc4fd0a12 0x2c8e3cd832311da 0xc8c19c893b059d)) (q (w 0x14ec5734b37856e 0x190420885a69677 0xccc16282c103c2 0x19645ef82c48823) (w 0x17a40c28c6f01b6 0xe74350869f09fa 0x15542a98d8e9703 0xfdc66a831a974f)))) (q (q (q (w 0x7561e4866f03aa 0x88a18dc15b10b9 0x7960f28bad049e 0x20ba5d5c35d1011) (w 0x20425efc68d093e 0x1e6c0e882031486 0x2d1c17e82fb0f4a 0x2d1e00d8015003e)) (q (w 0x1e1a61ec6cd124d 0xbec3cd8be716ea 0x20ec33086cd187a 0x7c00a801b168e) (w 0x210a5a3c84f03a2 0x2d1e4278b471cfa 0xec42d886050dc1 0x2d1e5a387ca8dc3))) (q (q (w 0xd542ef8bab0f35 0x76c00d87ac9757 0x24ec16947ad83be 0xc8c1998339104e) (w 0x28d2624c1d903ba 0x56c42986a10d0a 0x130a51ac8470cd2 0x36ca639c49909ba)) (q (w 0x20c45b34c838862 0x31241b94c899096 0x32a60ad8c8d90a6 0xde265bc3591011) (w 0x320c6548cb71912 0xeac22e8a3518e6 0x77c0ed86690b86 0x56c4298c49108e))))) (q (q (q (q (w 0x5400f8787088e 0x19a42e14a358036 0x76c41d8a3507ae 0x28d600d884703be) (w 0x7745d58bdf1919 0x6c00a801f03b6 0x23ce2a788f29757 0x211c51a866f1755)) (q (w 0x2eae2a780d4946b 0x28d642386091469 0x2ad2644c6931ced 0x28d651a88470b96) (w 0x323625d84fd0d45 0x19045c081e90f05 0x4143d282c1058a 0x6c00a801f01b6))) (q (q (w 0xdfc27f883e9703 0x39dc2d78cbf1342 0x1e6c32786550406 0x7a441387f3124a) (w 0xe5c2bf859303d6 0x61425d8783071a 0x1a7c350843509fa 0x212c00d8015003e)) (q (w 0x1e6c52d88088fe7 0x7640ee8a8b05ee 0x32a600a801f0036 0x1e9465589950f05) (w 0x2e043f986411952 0x214c51a81d91892 0x6c00a801f02b6 0x77c0ec85a08fe7)))) (q (q (q (w 0x11ac10f83e89703 0x17a41bc828d0c6a 0x2b443028c490762 0x32a60ad885317ee) (w 0x1a1c261845500b9 0x1a7c42685910c7e 0x2b4460082751952 0x212c418857f17ee)) (q (w 0x56c4298c490762 0x2fac60a85ae80bb 0x18f43438c831822 0xe3434f86a307ca) (w 0x210c5c085a30bd2 0x20c40ef81d900ba 0x214c62483b11096 0x11543bd405d82b6))) (q (q (w 0x2fac2d784c304ea 0x18f431f86871906 0x212c418869f0d46 0x2e060ad88530762) (w 0xe341f3821f06f1 0x31245c085e90b4a 0xec442181df03b2 0x1e1c0ad8853146a)) (q (w 0x543e58b470fe6 0x11e260ac01f0036 0x130c03c8c730ab6 0x16bc31e86430d42) (w 0xf9c21686fd182a 0x17a42d2838d07ca 0x77c0ec88431702 0x31241d8884b1062)))))))) (q (q (q (q (q (q (q (w 0x1fcc3c3815b10a6 0x5400f8b47146a 0x17525c0c7cb0036 0x1e1c02e8b810b0a) (w 0x6c00a801f0fe6 0x1f2c51a85a90cea 0x313426a405d968e 0x127c339813f0996)) (q (w 0xe342c68c8c8fe7 0x3c10487369703 0x1a6426f80c50eba 0x8262bf884b1062) (w 0x1a1c3878c111811 0x2f0c10487290d42 0x7b406d8b8103de 0x312460089bd12f6))) (q (q (w 0x81c2bf884b1062 0xf743f9879b053e 0x6c00a85a90f2a 0x36c5b541ed803e) (w 0x7b44298ce512f2 0xf743f98585093e 0x16a400f80150f2a 0x26ca0f6ca350036)) (q (w 0xbc6af41ef9096 0x26542058acf0413 0x13541b883ab04de 0x19cc2ef813f06aa) (w 0x76c0ee81ef0f36 0x312424f884b1062 0x6c00f80150f2a 0x10920f7cc4912fa)))) (q (q (q (w 0x127c4aa851716c2 0x7c00d879519ce 0x25ec3cd45df802a 0x6c00a801f0ce6) (w 0xcc42ef80db17be 0x7bc4298ce50046 0x1e5451a81ed106e 0x7b600d801f002a)) (q (w 0x20ba0f7c66b17bd 0x13f435086850cd6 0x31244bd80db096a 0x23b440445df893e) (w 0x214c67280230662 0x543f9879b0bbe 0x266a2efc01b003e 0x210c2ef86998ba2))) (q (q (w 0x16a40ef81d903da 0x5400f8795146a 0xbdc59141ed8036 0x209c0828a8b05a6) (w 0x7c0ec81dd03da 0x2aa20f6c01b002a 0x16922efc68d0d92 0x1cde0ef81d90be6)) (q (w 0x1f2c5a3805d03d9 0x77c0ec869880bb 0x7b622b83d883bf 0x157234cc51d1519) (w 0x2f1c169475d8a7a 0x7bc3ca4843904e 0x7c00a815b03df 0x42c1a949798036))))) (q (q (q (q (w 0x3222352c6a505a2 0x16aa4d9c41d0832 0x2f422d6c5ad1816 0xce44214a3589fe) (w 0x340a421c3230666 0x80419580e701be 0x28544de8d130c2e 0x7a4425883111a6)) (q (w 0x12ea418c29f00f6 0x8e4352484b8a42 0x209c12181d903ba 0x6c0ee88428473) (w 0x14442ba424383b2 0x152469c46a58a92 0x14843a84843883a 0x245c3388846942b))) (q (q (w 0x1092546c14b0606 0x133a591c51d0a22 0xe1c5d54b478cca 0x2eae08d88109703) (w 0x2d1a5becb7d02a9 0x14842594bd18a9e 0x3026614881097bf 0x13f42848bc70971)) (q (w 0x36c1b288109817 0x31261558c64982b 0x1ec626c9d71021 0x126465984c298cb) (w 0x323631f84c69913 0x32a60ab8d1502b1 0xdda655c6cb0ec1 0x40c25b4cb79b0e)))) (q (q (q (w 0x4dc09d879499ab 0x21403f879499bf 0x1b7e06f86de99f3 0x15fc2f08ba506dd) (w 0x2cd468d8b48974b 0x2ff2681c2d7000e 0x12da2f0c57f0bc2 0x26522cec1870b3a)) (q (w 0x178438749999332 0x11c4282856297fb 0x34461e782329a1f 0x345e072833d0589) (w 0x1dca69cc0431c35 0x1ec5134d3d873a 0x34f669e8cae9ae7 0x34e26bcc3331379))) (q (q (w 0x2b2e08180371596 0x36626c2c5390991 0x11747234d9d89fa 0x127c1c084d509d2) (w 0x1ec58343818cde 0x1ac0268156960f 0x36ce03d87ea9b47 0x370e2958519002d)) (q (w 0x299633783cf14c9 0x34e428e8511002d 0x127c28884b49bc3 0x248c13a80a69bcf) (w 0x3762053c57f0b5e 0x93c1bc4dd98a3a 0x3440d44de984a6 0xdfc47a4df18192)))))) (q (q (q (q (q (w 0x6c4277818a9c13 0x13be2518be28317 0x37c073832b07c1 0xb7c4a089bd0c2e) (w 0x34143034be3853e 0x382e5818d0c9a0b 0x158c2af844b08ed 0x386e58186e89c1f)) (q (w 0x2b9c394844b0e1d 0x14242b185071762 0x6ac1a881b09c4f 0xd4621483948357) (w 0x395636c85cf0d05 0x15c272cc549032d 0x335272dc4810db2 0x146425a4cd5873e))) (q (q (w 0x212e07f884a9ccf 0x39ae25180fb0969 0x1524065864b09f5 0x32e24f8de71cb2) (w 0xe1a325c5d319fd 0x233a67fc03f019a 0x35ba4c9c993185e 0x35be64084b70ade)) (q (w 0x2c024c9c5591325 0x314c0b884b50072 0x2c060e185211096 0xfd4069859d1515) (w 0x5ac6298171070a 0xfd625a8aad0ade 0x2a2c6298c511869 0x1974251838913f2)))) (q (q (q (w 0x75c6b743f587ea 0x2f021fac3f51596 0x32c0874bc18da2 0x144425a8c810c32) (w 0x16d455b40cb894a 0x153c35f86bb05ce 0x309417386c08b6b 0x19546478ac717a2)) (q (w 0x1b3c33389c90b6a 0x1b022dacc2f0a9e 0x323c56382e71532 0x153c36786670caa) (w 0xb9c3e84a99985e 0x199c6178a990d7e 0x217a54cc54f0d9e 0x974222851d147a))) (q (q (w 0x130c2d2859f0c46 0x2184321857d0bea 0x9763028bf717d6 0x188e57a892310c1) (w 0x2bd42ea8e4704b9 0x218c20c841510b6 0x188a12ec6750c12 0x18ec30285d30b9e)) (q (w 0x122c31b860910c6 0x6545d281748c47 0x1fb457e85ab066a 0x36c0d2880b0afe) (w 0x111425d8861011e 0x14741cb893f0ba2 0x21a418d886b04ba 0x219442b84bd0c46))))) (q (q (q (q (w 0x218c31d8605084e 0x23e24586370c12 0x5d620a841d0a61 0x65638883c3002d) (w 0x14240d2c93b0969 0xe8c65c425d89fa 0x188e2e78cc28787 0x35a144c2890149)) (q (w 0x199406a463b86ba 0x2d544c8867e8e23 0x17242e9886315ea 0x330c31188610296) (w 0xdca2e4c6cf0cc2 0x172442e4ab795fa 0x14746c745c98a9e 0x2fde0e38dc0974b))) (q (q (w 0x264261ac1390f49 0x202c3d78c2f0c76 0x17262e4814b0f92 0x172261ac13d1869) (w 0x118451f45c98d9e 0x11fc6ea8a3e9973 0x173c572447f8112 0x363a51fc86b0d8e)) (q (w 0x186c28b8ccf0aaa 0x37fc52889350d5e 0x1a3417d8ce506d6 0x21ac363894915ca) (w 0x1b1c17f89488c37 0x135230dc61b10d6 0xb8c173865f0b66 0x2b9434686610c36)))) (q (q (q (w 0x127c43586c71292 0x14a422c42e3947e 0x118c2a98d8f19ce 0x127c51f82e318d6) (w 0x21ac363868d0cc2 0x2174614880a85c7 0x21ac663816e88b3 0x34cc0b7c2e310ba)) (q (w 0x173c6f68aa885c7 0xb8c29682f108c6 0x21ac363868d0cc2 0x1b4c5f3416f82de) (w 0x16ce008810e85c7 0x186e240848b1b1d 0x28fe0a181410f49 0x29462e48a9905fd))) (q (q (w 0x15d42bd85490c35 0x2a645408ba49533 0x2f4254cca990a22 0x153c32a8c8f184a) (w 0x2f4615283e09553 0x24ea635cafd06f1 0x13cc32f4d33831a 0x32406684d309e7)) (q (w 0xe04069865e819b 0x33425a84b709da 0x34e2c0866f093e 0x35da1c0c66f1a21) (w 0x35be7238d118bea 0x2462069c01301a5 0x32ec1ec4dc1974e 0x37565d38cbb8772))))))) (q (q (q (q (q (w 0x2782144c4670511 0x277a233c07100d6 0x19cc6234de789fa 0x2ee403283d6988f) (w 0x217c62c880a9bdb 0x37fe288861a98b3 0x23b22cbc5970d89 0x158c42f4e6f95fa)) (q (w 0x2a62738c46b091e 0x379c42f856b0ada 0x2a6647f88f68ad7 0x13f42358dff18b1) (w 0x202a2b5c56b10ba 0x35da62cc85507e6 0x1d2457c4d778bee 0x10742a48d3a9bcf))) (q (q (w 0x2c4e58987ec9a77 0x1aba6ffcba70019 0x2e9a30ec6b10c3a 0x22462546b199ce) (w 0x2e863358ba09897 0xa1c41382f11865 0x1a3418d8ba1175e 0x1a5c0b788690d92)) (q (w 0x5bc434831b0d62 0x183c5d046b18d2e 0x5bc434831b0d62 0x21a418d85550d2e) (w 0x1ac6358869702de 0x2e8630785551741 0x15c21c0c5c50701 0x153c6558e758c36)))) (q (q (q (w 0x5bc434831b1b9a 0x2fc26e6c6c90d2e 0x37fc6ea4bf18d92 0x19ac3588bf11b1e) (w 0x1a5c0b788690636 0x15d26eac6c90d1a 0xc4273bc5790ad6 0x1dc02288571952)) (q (w 0xc461ea8ca480ef 0x127c1e5866b09a9 0xfe42b584b2994b 0x19ac6648ba7072e) (w 0x216c1e58ca500aa 0x14847374ca5893e 0x40c54d4ca990d6 0x30d40ae8a9c9537))) (q (q (w 0x3154654885482bb 0x30d409f815d1016 0x216a54ec49f158e 0x22427e87af13e2) (w 0x21661a815d010a 0x13f424f89ff1231 0x31aa042c08502bb 0x2144aa4ca9852a)) (q (w 0x224042c7a501ea 0x2d32741c85b194a 0x1fc66b87af0a66 0x2a6c0424cd79d06) (w 0x217a042c49f19ae 0x6c2042c085153a 0x24c0e080bb0ad6 0xddc1918afd051a))))) (q (q (q (q (w 0x21541ae810306e6 0x6dc27381788127 0x1c4c373809d037e 0xa441b983370e5e) (w 0x39bc0c680930f5e 0xd7416e82a5054e 0x2154012886510ae 0x27629b870e8127)) (q (w 0x30d409f80931015 0xbc2049c0850222 0x21ac64082919742 0x24e61a849f0126) (w 0x1a7412987290e4d 0x1cd434384ff0d42 0x219442b86070f2e 0x37544358427176e))) (q (q (w 0x15fc4918acf04ea 0x2b1c42f891f1b82 0x24c33584d50756 0x37544354253893e) (w 0x3c43f6855f0a12 0xf5442d8b4d0f5e 0x209c12988630792 0x19ac48f84d5010a)) (q (w 0x24642998ac710be 0x2e62042c093093e 0x247c04288611c8e 0x14cc563885f0cd6) (w 0x24c24f89190aa6 0x24e07f896a810b 0xe1a078c1091c71 0x1c4466687d10192)))) (q (w 0x13ec06884208213 0x34624f8195073e 0x13ea00cc0190b65 0xdda129c4b31ac2) (w 0x3c425a42f1849a 0x139e24f83dd194a 0x54c2d9cd5102ad 0x12d7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051161),(2,2150150837085366486082543669100548),(3,1491011),(4,7181353014),(5,125908847091913),(6,140754267463902),(7,1805979735667294212),(11,119860593524869),(12,810733705035423879),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(25,515044718533180521813973803150),(39,9224444015624163000482),(46,1335320),(50,15504023687),(59,445699218968146034359963688977),(62,990873288660639780),(66,118209580834868),(67,936859236700397701),(71,633896635039430133930426818612),(72,8389115957),(73,1013396238090027144),(78,17614238573113873849913672600012554271),(83,32040334703973305313345580),(84,1153045214363123867),(85,548888),(92,905324690909896837),(99,269902968788186869195566759980),(101,8302021239697273225368),(102,74357276821027540949966995),(104,340319257460483983561741182652650662060166),(105,8523427206779433664659),(106,135254830145734),(107,507921),(120,810734254589788212),(123,6678405983748827086872),(128,1031424932129742981),(131,76167972019532010070442038),(132,9187478466033005797508),(153,16321605477540953080250372),(154,16980025517),(168,83014805782536),(173,16979533911),(174,121510464503905),(179,55616491349509745386070151),(183,136901278269492),(185,9076622340864584368191),(186,1135030266232430748),(187,117657945956485),(189,7181492262),(191,9224371956933029240979),(193,139103523373143),(194,125908846977172),(195,14094540948),(196,1031445274437263513),(197,465521675725580317569332691084),(199,8523364151435908800665),(200,1139537711398584407),(201,9298167939327006572692),(202,8043748802220925706402),(203,1108007568822427798),(204,139104731537615),(207,56628540252191),(208,467994533489602041545992814728),(209,127008023134415),(210,990907377010507804),(213,623988277361513036796581281932),(215,963817602948472855),(217,262474118076966323544475885574),(221,423372451913834515),(231,75566940595959759276490774),(232,16711442534),(233,1677885457),(234,4706091021332848757699276466045081),(235,950360688592978068),(239,15369576611),(242,56631627194406),(246,1035942826683719814),(247,9334786668309637005398),(248,10773348927599370608644),(251,98967590576260),(252,125355869642884),(259,56628540227631),(260,2150190454491575450563941530656789),(261,10847144912193109417993),(264,9076838540037728886919),(266,100067236438150),(267,126456052433063),(268,126455515504774),(277,127008492937417),(279,1044962122512392367),(281,9076843046387611984070),(282,32038858770779428822024222),(284,138550814466100),(286,67627347927078),(288,47830433693703),(289,10939768893),(290,12027736546106405347376),(291,102266259734690),(297,5071152112789361013403091452731526),(298,1071984268623061157),(299,9445872490257153712290),(300,1153052362061512877),(302,7748321630426986422324),(306,8744747577974843482260),(311,56631627382837),(322,1116976278525370388),(324,16040190086),(328,1139532216189485108),(331,837766849014022289),(340,163425616602537183589726994436),(344,1139534964633067703),(346,77380587629361430081011912),(353,29139474219027),(355,8412697197792869286036),(358,232759023551496071958751133700),(369,139104933036233),(372,30239120154649),(373,855785096552431766),(376,4161249325),(377,67708074096648892068585638),(390,598083),(392,1040449725516660871),(394,123709488251078),(395,819702965836627993),(397,1139528365549494324),(398,1135034664748851407),(399,58830785126470),(400,1153052361591742654),(406,68725651234845),(410,368669),(415,423386197419933718),(417,1134975281657208885),(418,1139514621855809693),(422,9445795942808659026095),(424,1459221260285812740),(434,47830836387860),(437,12819284141),(442,68723637878813),(445,80273342496835),(447,262474421489161483201370275844),(448,127008962699471),(449,1008859098928193561),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,1459208065542299652),(458,1459221259950268420),(464,8560320698774204096645),(468,1026932878649892996),(476,14698602694),(478,12027664488512367419398),(479,12027736546106405347334),(480,981902380337037398),(481,125909182554260),(489,9445196884334363467801),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(495,26390829277189),(496,262463237744594294381683556356),(505,53332152868895),(506,636371608423541608464986087572),(513,5839020054),(516,120960708944025),(517,68726255132717),(519,140752589545662),(520,8560320682276428357652),(521,15053020595190753755202),(523,923326993851793540),(525,932334193106534532),(527,68725986926609),(528,986377388634980484),(529,1153060607593316540),(530,119860593524899),(535,1108012517094375590),(544,108313439338637),(553,13503516618145657110566),(556,963869282814099508),(557,135255031472278),(561,1153060609338237118),(562,4523492387239070366870912740982920),(563,14647043593583743614985),(567,53332622827537),(569,14647106643980540108804),(572,262472305868950137102397882384),(573,9298172442926567202940),(575,62569327638966539927036037),(579,9445746397716005101769),(584,9445746396615218036881),(590,110016861820443818581393452),(613,122060220588185),(614,9076653869361651949718),(616,122060220711062),(619,115462211281029),(625,30239858483222),(626,53332622827593),(627,8117535776865086840884),(629,9298167931629485654164),(631,13154820243),(632,108313439240333),(633,9076816020391130185906),(635,7932955736241568268438),(636,8560329696078257004680),(643,53331481927709),(646,262472305979671133941301526556),(647,307041169708493860410606764060),(653,1139540462795194525),(663,76473376643203860638990364),(674,1576312652513779742),(675,140754468438189),(683,8560320695475333660825),(693,121510062096436),(705,15436906723),(707,8389484636),(709,125908511432852),(711,139103322087625),(714,1139547059999326328),(715,75566940523902166312435782),(716,16980435134),(718,1049454175321366676),(726,98531513046213137300832328),(729,163423802254455456680412069894),(730,9187528014429228294327),(731,130298906689572),(735,9187519001181518635156),(736,127007486189734),(740,1121520014354227252),(742,125908243038405),(747,1033125766064871882756),(750,138546787090487),(751,16980418748),(752,6913040431),(753,139103322169534),(754,1012666085185398941849200246788),(755,68727664844845),(758,10847144912192438075398),(759,1639370194458083372),(760,1108012517094400166),(765,8560226109437798195345),(768,4058747614811174461495),(769,1135037413527748780),(771,201218077605934),(773,9297771570875368996936),(774,2040039),(779,68723033915437),(780,6641530511650326749316),(781,1013429776953016372),(782,1139548160719028412),(785,16711983329),(786,77380587629335038781726882),(790,1035941177416278183),(791,9076653869361651925031),(793,136901277843508),(797,3691241489),(805,139104932782281),(817,1639370194458026028),(827,20771337619641134942900394858547036164),(830,1139547611433050296),(837,125907571515539),(840,1153060608197230779),(844,1153045213423935648),(850,1153045214363574432),(854,139103792062647),(856,139101711269940),(864,140753462083774),(865,963869838073323654),(877,1751936540138848260),(878,391851654649405465),(879,118779396986059571631013892),(880,9445588706299178721318),(881,1121500773102297223),(882,1751958533056086060),(883,1823994134176776196),(884,222108462825521),(885,1842008532686258180),(886,9224480046622017282231),(887,140744938217535),(888,139103590490260),(889,9445804952206936891567),(890,1153058410314768537),(891,125907571474579),(892,3318031),(894,463918595811434566),(895,32947139744644019507281964),(897,3318037),(898,3350805),(899,8389361709),(900,140754200109240),(901,16980345020),(902,990910128676315293),(903,262470492037476332793191841836),(904,136904097587398),(905,3318043),(908,3350821),(909,108312969494662),(911,3252519),(912,968382778046119959),(914,16912310325),(915,1769972931565568044),(916,8389361723),(917,1783483730447679532),(918,8052379075887457752606388582031381),(919,1819512527466643500),(920,1842030525603495980),(921,14352044320389790793794),(922,14499618272979467206722),(923,139103590449315),(924,968389382095954055),(925,10134036505),(926,43985364615193),(927,450607),(928,119687567288493311217205314),(929,1564849),(931,68725986951197),(932,3252549),(933,19949194611138482535448580),(934,3318085),(936,120960708944029),(938,3252551),(939,3318087),(941,14942340130748496445506),(942,436899746759172127),(943,14610298737421724516418),(944,1153060607929073883),(945,8389091383),(946,5645374791625588056116),(947,34088551833622),(948,1108016365452378302),(950,1117010918577856632),(951,1139532763797823650),(953,8560320690527531335812),(954,11207475208),(955,76473265944715673285705885),(956,819740898182479925),(957,33551602609416438540681262),(958,8389484597),(959,3726584616047455150086),(960,80273342496875),(961,1026900988382969956),(962,262472306053458110236139733022),(963,900800198816596040),(966,1134987379439861884),(970,963850593599782998),(973,819735405523927094),(975,1035908187637710950),(976,684627416702812184),(977,1008886589873487968),(978,810728206269186100),(982,9076843046386605293731),(985,1071984270166999238),(991,279256165937225778),(996,1153045214564393105),(1000,136904097587350),(1001,140754468692168),(1008,495455339551694897),(1012,139103322169492),(1013,609133602644441458771784572936),(1017,8486470657789723353222),(1024,17614238560735380151424580822768017425),(1027,139103322169365),(1032,80273342496798),(1039,47834259030023),(1042,1153060609338097839),(1044,423386197419933721),(1046,2150158270771006118226982751887364),(1047,137455463973027),(1048,49268339290218264487436313),(1049,139103321735316),(1050,490936345016475656),(1052,74356280566225577106915463),(1054,1153045214430617760),(1056,138003474841748),(1057,74357424422003927749820550),(1058,120953057542197),(1060,247614304797868557028345192456),(1061,123708212748441),(1062,68726724984891),(1064,14093951069),(1068,9335065921724982919302),(1075,139102583545977),(1078,1044958822098567304),(1079,8449491581455825870908),(1086,10773348927598967717892),(1090,47832447229983),(1092,9076811512392852299977),(1094,55529901097013),(1096,138548934582325),(1097,9224412492627606724791),(1098,2150098844208105591415719610859524),(1100,67706598221985866740187232),(1101,262463237818372264577114210310),(1102,125908041670792),(1104,1116972980930379896),(1106,125909182521480),(1112,1044958822098583748),(1119,8389492795),(1125,74357498236005667501957255),(1129,454903698095988761),(1130,2550308869),(1133,968389381894627481),(1134,3221397509),(1138,1117012568181407864),(1140,9297992278594801811480),(1142,4026982431),(1143,463922444504809545),(1144,463924093772251215),(1145,139104194666711),(1146,436896997308620825),(1147,118211594543302),(1148,463909248217432086),(1149,463922444504735766),(1150,60480052191254),(1151,140753462083795),(1152,7268841412844082880644),(1153,102265387180181),(1154,68723033915428),(1155,66498963579883003948712076),(1156,40133852315665),(1157,67624126308374),(1158,7181320242),(1159,16846127252),(1160,1153060608667254932),(1161,34088551882774),(1162,1035883995898503223),(1163,463918595274473497),(1164,122060220809366),(1165,1108012517094449353),(1166,138002199650437),(1167,1108003719927685270),(1168,139104932954332),(1169,60480052568134),(1170,120960373399705),(1171,17181909176),(1172,262472003637517751443241058334),(1173,423386197420032007),(1174,16980582632),(1175,819738705199775877),(1176,7932987261437885997188),(1177,123709152665801),(1178,140754468831420),(1179,609136020754357694537387278470),(1180,1677901829),(1181,84122639171612),(1182,120960038019220),(1183,1153045214430568608),(1184,30240126828564),(1185,819739254820618292),(1186,16980418780),(1187,131404123177122),(1188,140754200223928),(1189,1035941177416278159),(1190,103366442524819),(1191,896315842521899142),(1192,7933005284632488460420),(1193,454903699236659205),(1194,14765711508),(1195,855785096552530070),(1196,454903698095767557),(1197,140754468380829),(1198,1024045),(1199,127558852591782),(1200,112713432014995),(1201,105015642783906),(1202,1139547611432820920),(1203,725163659088871452),(1204,2515281262251981717995589676318748),(1205,19949194611139582114283526),(1206,950360688727212182),(1207,9445872500154973159629),(1208,101166009729078),(1209,119989355976491107170377732),(1210,9150409303414520447096),(1211,29140413816852),(1212,16979878009),(1213,32989040254996),(1214,55529364168724),(1215,55528894210068),(1216,9076816019291618558130),(1217,112713432014996),(1218,7416311777694326096017),(1219,1450044),(1220,70125114011524982825492500),(1221,201218077605927),(1222,135254830145686),(1223,702645113142566936),(1224,1121498015665127448),(1225,136904298659964),(1226,55529364168754),(1227,7416419867934143488133),(1228,563005484933021749),(1229,1044961022799585444),(1230,105007051849766),(1231,1108016365116022847),(1232,15101296847),(1233,14094467165),(1234,8389001245),(1235,74355727132375417971966087),(1236,136903627759766),(1237,34088551882790),(1238,1153060609338491102),(1239,109961364504585),(1240,1783494179029745710),(1241,16510574755),(1242,1139514621721690274),(1243,55528894365734),(1244,115461875015701),(1245,37935701360645),(1246,32989040255012),(1247,56631627382820),(1248,67627213692964),(1249,29140279533576),(1250,101717040627765),(1251,9335160511064878760114),(1252,140754200355017),(1253,463922444504735799),(1254,100067437764742),(1255,138000387637410),(1256,8389042224),(1257,43985364631577),(1258,30240126844950),(1259,47830836387848),(1260,47833655009305),(1261,810695766581870617),(1262,10133643272),(1263,14026547292),(1264,1787965337157812228),(1265,1677901841),(1266,40136872591385),(1267,7416311777694326096007),(1268,139103590326429),(1269,563017029805252677),(1270,6641516992599805034512),(1271,130300517498972),(1272,53332488560657),(1273,905307646935154704),(1274,851279847053607069),(1275,9194119188),(1276,828761849185280148),(1277,71333560125763489279221905),(1278,4827785482278566801817606686490711),(1279,14966071388),(1280,3691192327),(1281,13758783636),(1282,47832447107103),(1283,1153060609338491070),(1284,100061396803607),(1285,29138735923205),(1286,1033125767164584837124),(1287,391851654179504150),(1288,1044961022799282309),(1289,4899151894),(1290,123709488013469),(1291,62870636653085369849487502),(1292,563000534983155732),(1293,15089828501747556081673),(1294,562980193548083225),(1295,15302172813),(1296,563003283292266521),(1297,900767759061950487),(1298,7674624745369370738828),(1299,29139004497928),(1300,125908846616709),(1301,1134975281657356313),(1302,4899151892),(1303,9999818777),(1304,1010196854899879905402200621122),(1305,1564732),(1306,68726725288027),(1307,454903698095915033),(1308,463926293533237255),(1309,6641264763532747374617),(1310,810701265616691252),(1311,7932924209393097015348),(1312,3691380767),(1313,30240126844959),(1314,1130504673687732372),(1315,12818284592),(1316,491537),(1317,76169374120719644240347284),(1318,1153058409375260853),(1319,40135395950617),(1320,9187491976833431666740),(1321,123151745278007),(1322,14430011540),(1323,1946361861),(1324,3556974597),(1325,47832447205407),(1326,64684541936387269961474200),(1327,495452589698629654),(1328,8301940165559205372040),(1329,69823804902881143901438114),(1330,1040455223410835663),(1331,144296838723706290810587421937615168020501),(1332,135254360244374),(1333,9150553435095270719608),(1334,127007083511974),(1335,262470492037476336092465086468),(1336,1062975421307985957),(1337,60480052568102),(1338,4989943235330579381096770515427401),(1339,74961850249151015686406264),(1340,9076694401758298259591),(1341,463922444504735782),(1342,8117382633035467374724),(1343,136904701452472),(1344,1153045214095073440),(1345,69521019982603230599364742),(1346,60480052314167),(1347,968374535534575763),(1348,6789217068524942598277),(1349,828761849185206425),(1350,614092917480939261546954522649),(1351,55531914469381),(1352,32038969469258819210256406),(1353,1153045214564835488),(1354,9076870067985174544455),(1355,74357129229031411410845828),(1356,9445804944510825390278),(1357,115458989695109),(1359,846777897163571353),(1360,8523251547150365376687),(1361,116011832107030),(1362,1153060608667295932),(1363,137454457438398),(1364,75869282735855107216957640),(1365,491565),(1366,115461875736729),(1367,1153045214430683344),(1368,108307264643080),(1369,118210654806169),(1370,15571148963),(1371,98966516506686),(1372,1040457422433992870),(1373,463918595878494230),(1374,495452589698654246),(1375,633900864988432126030097170566),(1376,1135011021691650204),(1377,8449437547608159715461),(1378,16711983288),(1379,123709488251030),(1380,117659959222405),(1381,9482639864969011863685),(1382,6789226077374270161046),(1383,56631627399206),(1384,463926292795432998),(1385,77380587359119061139497122),(1386,1040455222471213192),(1387,125357748822163),(1388,139103322128532),(1389,4361203391989789400602839052197981),(1390,1135007172124975158),(1391,9445840973306166345890),(1392,1135017067729715261),(1393,1135007169977704471),(1394,140754200363223),(1395,68725987065885),(1396,1013432525396541492),(1397,140754468700333),(1398,68726255394893),(1399,6789226075725002719382),(1400,3557163037),(1401,2048766033420227578026672261546020),(1402,8486403092793753395252),(1403,9445872511699845071030),(1404,11953940563712092479558),(1405,122407650373614628820762655),(1406,98966516506685),(1407,55529028624404),(1408,8301863584571713593492),(1409,14942159953224739758086),(1410,109963377180735),(1411,463910897484857369),(1412,68723167977501),(1413,6752319063033396625460),(1414,30240126787613),(1415,1116958683184947225),(1416,77380587633821038034722840),(1417,8117450196925481910300),(1418,9224480044422792798398),(1419,846777897163571333),(1420,1026935627428962436),(1421,53332152967199),(1422,262474420603587145679784525828),(1423,1153060609338359998),(1424,11207573540),(1425,123709890871459),(1426,549493036112404539),(1427,60480052568119),(1428,53332488708127),(1429,56631627472951),(1430,436892599463755784),(1431,56627264954375),(1432,212945636025492529259076435972),(1433,1040449725382860936),(1434,47832917008403),(1435,6789217068524472606781),(1436,1153060607727689918),(1437,563003285573984285),(1438,1117012568382709880),(1439,9150589481488167305336),(1440,1013398437112299536),(1441,252559717282651716904162476036),(1442,14905446626106724982820),(1443,1121518367436062918),(1444,19949194611137382822494212),(1445,963817604156678169),(1446,53332622778385),(1447,120960373399709),(1448,53331616145476),(1449,56631426072631),(1450,56631627399223),(1451,1013431976714305681),(1452,981897982155882520),(1453,117653515984944),(1454,7674777890300112208007),(1455,1153060609606656188),(1456,118211594543305),(1457,1044949476249731207),(1458,120960373399685),(1459,32039854985043497655418929),(1460,47832447205383),(1461,1026936177184374916),(1462,1153060606586691772),(1463,16912310332),(1464,222108462841914),(1465,14899929238),(1466,463926292795433015),(1467,1013429776953188487),(1468,68725651243067),(1469,1126030763626258622),(1470,945863675565228040),(1471,139103322169540),(1472,74357239909495853668155524),(1473,9150431836806692667540),(1474,74357129229057802105979026),(1475,16712007895),(1476,16712122552),(1477,140754199945369),(1478,11073273864),(1479,14831853662),(1480,3557138452),(1481,262470492148165809933201719312),(1482,554003234219024457),(1483,56631425687559),(1485,2804229396311583113222),(1486,120960709066900),(1487,120960708673605),(1488,16980304079),(1489,1819512527667994653),(1490,8302030248547540434996),(1491,1004420928095289396),(1492,47833453633555),(1493,5387052824444715343895),(1494,59380540940324),(1495,139103120842942),(1496,53332421566493),(1497,1139542110049312935),(1498,463924644064911433),(1499,56631426293839),(1500,15504023750),(1501,4612140933121606918180),(1502,9076798001593969074199),(1503,1639378441399312433),(1504,1044962122244161712),(1505,59380540940356),(1506,40134724845593),(1507,99515802632220),(1508,423386197889835030),(1509,8389115933),(1510,8389091359),(1511,118210990350469),(1512,262463237633895815540916764676),(1513,4575283464424686755886),(1514,6778363912),(1515,8389001261),(1516,56631627538439),(1517,74357498236005667501949062),(1518,56631627014151),(1519,123709152592029),(1520,1044949476249747589),(1521,309517048790782801246551220246),(1522,463918595274121235),(1523,140754200477897),(1524,66498484090639526938181777),(1525,495452590436966473),(1526,7674750867053080666247),(1527,83017289097254),(1528,2072781),(1529,6789217068525882196125),(1530,140754199961781),(1531,1153045214430175377),(1532,2040040),(1533,74357535088955371162083490),(1534,2150190464163867563800249042944044),(1535,136347495424055),(1536,563005485335814217),(1537,30239925461014),(1538,30239925461017),(1539,1067478469435760772),(1540,5387052824447534465111),(1541,63475837468670134038831197),(1542,2990405),(1543,144296838723706290810476723457673614475268),(1544,56631426162767),(1545,4161183773),(1546,5497787333187180617753),(1547,423386197889835033),(1548,7674638256168252850309),(1549,53331683303455),(1550,1108012517094400198),(1551,66496380738436621734060102),(1552,68725651431484),(1553,68727664902197),(1554,1076488417469587590),(1555,1013430877135978650),(1556,53332488675359),(1557,3557007377),(1558,1139547610023649464),(1559,16711950520),(1560,1035950524204638342),(1561,77380587633858430155210914),(1563,900773258164101192),(1564,122601385640006),(1565,139103322013844),(1566,2039992),(1567,846777897163423897),(1568,6789217058628868055173),(1569,68726255288373),(1570,130305349165154),(1571,999917328870596761),(1572,1126024165750923445),(1573,7785431311701242953865),(1574,5387052824446862827528),(1575,74357424376962982666748038),(1576,128106326491301),(1577,828750302635262087),(1578,139103322169477),(1579,8412544059460740612228),(1580,819754094738202676),(1581,1044961022799421613),(1582,53332153073695),(1583,129757876101284),(1584,9150292207624044707960),(1585,14765162643),(1586,5387052824446863220761),(1587,17614177713508382658974751463701684228),(1588,14765711556),(1589,98966516506672),(1590,1139534964633034930),(1591,125908847050953),(1592,9445795942809799827632),(1593,51133398310982),(1594,9445872497403442348194),(1595,68725987041367),(1596,1153045214564786336),(1597,123709487784081),(1598,125908511482057),(1599,9224480049372071608498),(1600,14765670533),(1601,51132458672198),(1602,7268863942938726662278),(1603,29139004497942),(1604,563009333156831302),(1605,68726255165490),(1606,67625804152854),(1607,138003609215111),(1608,127008023060630),(1609,563017029805056045),(1610,4899495944),(1611,1153045214564942025),(1612,47832447000584),(1613,120959769223301),(1614,9335183030162929844424),(1615,9445746396615218012313),(1616,139104060448988),(1617,2804229396311851466758),(1618,968372884991442996),(1619,56631627620431),(1620,98966516506641),(1621,139103322226907),(1622,51682885181459),(1623,125908175888532),(1624,68726255181877),(1625,68726725271643),(1626,8117513257767505510534),(1627,1819512527265333292),(1628,62871780468309880617443461),(1629,74357424408493128867758280),(1630,98531217871284160220946438),(1631,47832447107091),(1632,10773348927599706152964),(1633,16712007905),(1634,855784546461073558),(1635,2040009),(1636,1108007568553951367),(1637,81917307691037),(1638,136904097587335),(1639,139104932970718),(1640,136905708339425),(1641,136904768757975),(1642,115462211051653),(1644,6308945987),(1645,9445872513349582594196),(1646,1139541011276013700),(1647,7896030706402270937174),(1648,1153058408234393753),(1649,9482765972356923302041),(1650,139102650605721),(1651,139102650998985),(1652,136904298651829),(1653,50033617788953),(1654,6510272579),(1655,140752388219070),(1656,40135395934233),(1657,30830486416546749686530052),(1658,16711868617),(1659,1139536613296603300),(1660,7895895594564756512854),(1661,124809335308436),(1662,6510329933),(1663,7342610376390283010182),(1664,17614238560735380151456110419145769004),(1665,215420307215128157227577294852),(1666,33550569483644323670048772),(1667,1026938368556441637),(1668,1008926177124515936),(1669,544759511011474145549174849669),(1670,222108462800925),(1671,68725986926665),(1672,127008962617540),(1673,55528894382100),(1674,20856405592772658254225414),(1675,562979092895604761),(1676,120959769190533),(1677,391847256133115929),(1678,55528894365704),(1679,68723436593188),(1680,9076870067985174806567),(1681,15089828501747556081668),(1682,1783483730783207455),(1683,15504023718),(1684,140754199961753),(1685,391853303446839316),(1686,262474119257666047147497807878),(1687,56629010030645),(1688,14610298722576975192108),(1689,86321931657268),(1690,56628540211208),(1691,100617461989529),(1692,14765301893),(1693,9187514500331408646344),(1694,8560320685028899192964),(1695,56628540252182),(1696,463922444504588313),(1697,9113718503640827076761),(1698,9298064345537507721318),(1699,68726724976693),(1700,140754267463870),(1701,4665209255016674736903205031583810),(1702,262470492037476332793527459884),(1703,3210048751038498021398),(1705,51682885427219),(1706,17614299425299583302691257629165535298),(1707,8707894651363544957069),(1708,59380540940341),(1709,52232104517700),(1710,507951),(1711,262474420603564631530274086916),(1713,1107989974287311011),(1714,2535563670948496279326199804018734),(1715,1116958684795822135),(1716,47833655312391),(1717,8264965587876461969504),(1718,34088820334630),(1719,1040457422635385037),(1720,1013398437112283152),(1721,40135731421209),(1722,139104932864184),(1723,127008962543789),(1724,68723168157732),(1725,76473118411324069168709764),(1726,98530332314965985953374214),(1727,16321605477540953281576964),(1728,10939580516),(1729,1031415584334331928),(1730,436896997912920086),(1731,1819512527802261548),(1732,9261373541367915528358),(1733,1135026966690889852),(1734,15089733919008555704326),(1735,981897982156111924),(1736,1153060607727411379),(1737,68726725247029),(1738,67623992074276),(1739,1819512527668027438),(1740,563000534983155748),(1741,684600475513184280),(1742,995364241152581668),(1743,391858252457369607),(1744,101167217795220),(1745,40134791864327),(1746,725163654659670032),(1747,8389115963),(1748,2150158270771006118244576347389983),(1749,391842306719981593),(1750,77380476935385088490266758),(1751,14765203603),(1752,7674732831760427630725),(1753,74357129229057795260227609),(1754,77380587633858430155284642),(1755,1116958684795887703),(1756,8301958181607116439685),(1757,5903647236803349586053),(1758,9150598493086474805368),(1759,47832447000596),(1761,121509860581509),(1762,65894242622850078675615876),(1763,139103724904655),(1764,125907840344228),(1765,1117016417612955768),(1766,1139534414608760884),(1767,70126184003803232857030790),(1768,1112516666678870180),(1769,609126650177158998776142250116),(1771,262463237929012188374643032068),(1772,140752589529248),(1773,7379521872338403491912),(1774,270245116378251269),(1775,6678405983749633261592),(1776,123708883902597),(1777,463918595274367007),(1778,47832312782867),(1779,14647165198473687015494),(1780,892973),(1781,981897982156275784),(1782,1040457422366949576),(1783,119860794826885),(1784,6936696433976968110220),(1785,222113899036721),(1786,9445872503450890420381),(1787,262463237855265752722788368388),(1788,98960274808884),(1789,5838675975),(1790,2150158270771006118239079124811820),(1791,77380476867822847071256628),(1792,40135395950599),(1793,1139536614974365892),(1794,8560226109437932413063),(1795,29140413743109),(1796,17614360272526883100409972043708252164),(1797,32038969437719326892400646),(1798,124809201172684),(1799,12396648917279309365264),(1800,436900845800972297),(1801,1117002666803929108),(1802,328801257114370053),(1803,1139547611433074913),(1804,1116958684795863127),(1805,262463237744567264536642625542),(1806,1044961022799741061),(1807,139103053307932),(1808,139103053660188),(1809,810695765172363284),(1810,1819512527668027441),(1811,2535563673064448491534327742824477),(1812,1008890439170834528),(1813,88859811120689798562496517),(1814,8117414157133615865989),(1815,127008962584740),(1816,810695765172363287),(1817,1819512527667970077),(1818,454917440850173957),(1819,32989308690452),(1821,32988905971732),(1822,391843407708020761),(1823,810695765172363272),(1824,9150404781666843664404),(1825,139103321907381),(1826,4899242001),(1827,125908712800453),(1828,1116958684124225544),(1829,1116958684124618777),(1830,1117002666804437017),(1831,108308673822773),(1832,51683154124822),(1833,364833905914200072),(1834,136904567431352),(1835,30240126787606),(1836,1108009218089869462),(1837,1121520017173348559),(1838,14765555733),(1839,1139538813930365090),(1840,1008859098928046103),(1841,55529364185141),(1842,1116992771199869015),(1843,120410617389204),(1844,7674750854405274304647),(1845,14765432979),(1846,16980336836),(1847,810733703222714399),(1848,941362835119374388),(1849,9076870067984973611171),(1850,77379554490089514665934900),(1851,9445746397713320378420),(1852,463918595274367001),(1853,900773257627107383),(1854,2040037),(1855,139103321661585),(1856,1153058959064309979),(1858,1139533865859792992),(1859,1008862947822985271),(1860,81919454994457),(1863,9445872433076642439221),(1866,1026875697132134455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55a54ec3a71739 0x3c425d4b9988ce 0x30d642d8ca5072e 0xdcc1bb824d1521) (w 0x1f344328857049b 0x14244354ca5810a 0x216c61a86b10fda 0x153c42f8ba709fa)) (q (w 0x17846f4870e99af 0x21943744d519786 0xde41af8d649ac3 0x35846b2cbcd06ee) (w 0x14cc2b0846d0eb6 0x13fc42b842719ae 0x202c5d38bcd10ca 0x2ff266bc54f10be))) (q (q (w 0x17d42224bfd8816 0x2fc44354d619c8e 0x335e5d38cd71b83 0x1afc61982871359) (w 0x4244aa42878d1a 0x39d2084c49f1902 0x26b666b84fd0da2 0x14243f68a2f1869)) (q (w 0x1f3420c89ad10be 0x30ce27e8dc1010a 0x32926eac3ab13c9 0x202c42a8ca586ba) (w 0x136471cc1110286 0x19ac24f8dd51ceb 0x3a0e66b80850f9a 0x119c0ab8bbd07cd)))) (q (q (q (w 0x3a0c3d280bd177b 0xe341d28b510ebe 0x1fb461a8c33173a 0x26b442f850909fe) (w 0x19ac24f886510ae 0x106421380850f9a 0x30ce6e084fd19ae 0x2edc5e68bfd1ac9)) (q (w 0xf54431857f1016 0x13fc282886510ae 0x335c335849f1cea 0x306e2368c1a97fb) (w 0xe346ea873b09b1 0x216c335849f173a 0x335c04287cd09ce 0x217c5fe80f109fa))) (q (q (w 0x30d6364828697fb 0x2f45a88bbd0ebd 0x2a745ce87a5071a 0x127c432885701e2) (w 0x1f34273885b0cd6 0x3c627e8cd7010a 0x11ac0cd8b9f07c9 0x13a0cdc0b50162)) (q (w 0xa640cd4947928e 0x46c652419b812a 0x6040cd894710aa 0x363c34984fb1016) (w 0xeac1e8805900be 0x1dc3d78e3909b2 0x13fc5fe886101e2 0x30cc24f885f0a0a))))) (q (q (q (q (w 0x1f34273885b031a 0x335c61a886b010a 0x17e413866b09fa 0x33243498dff1085) (w 0x127c02f89ad0da2 0x335c2738c330cd6 0x30d4435405f89fa 0x335c335885f0a12)) (q (w 0x17c3f6882709fa 0x21402f80ca80ef 0x119c3af40cb80ee 0x55c285850301ba) (w 0x117c479886b02a6 0x215c0658d8f088e 0x17c3f68c3310ca 0x335c06a80850f9a))) (q (q (w 0x127c56381110cd6 0x39740a9405f80ee 0x216c0ca869301a2 0x30cc41384fd00be) (w 0x332406a80850f9a 0x2b1c0888cd70cd6 0x267a02fc077093e 0x248c35083730c0a)) (q (w 0x2c273886115fa 0x1ac4435805f0cd6 0x2e9203bc22b10c6 0x294461740cb8a22) (w 0x1b0417382fe81a3 0x2fe45c48c250cf2 0x21a43888ccd0fa2 0x3242078c66b010a)))) (q (q (q (w 0x1b7a0c0c39f1262 0x112437e419b81ce 0x39c014894085ff 0x355c22240299416) (w 0x1f5c07287f687a3 0x198c6068350888b 0xc601882510b1a 0xe4a128c5a91a95)) (q (w 0x117458a402b8056 0x4646eb43d787ae 0x55c14984e78226 0x278227dc37306f2) (w 0x1b922c6c1130232 0x1242331c35f06b2 0x230a248c1c50a42 0x45c0ab4679910a))) (q (q (w 0x1bf60ad88a28dbf 0x197a254c4a91301 0x160415584a3139e 0x8ec11f801f0ce2) (w 0x98c07d82d2847f 0x83c12381f30b42 0x8fc00f82ab0b02 0xbd435b865e9087)) (q (w 0x16f415580c9019e 0x197e33885811086 0x7cc2d0826305a5 0x1adc11782468d6f) (w 0x160400f823f0cbe 0x77c3d6423f8556 0x168c50883848cbf 0x84c1c381f50d6f)))))) (q (q (q (q (q (w 0x8fc2c085bd0b76 0x197e30486710cbe 0x1eb632f83c91771 0x2ae43d081fb1789) (w 0x1c6c1c387871566 0x8fc35b81e103ea 0x8fe3d685810cbe 0x8fc35bc1db1a4d)) (q (w 0x19c41ea88ca847f 0x8fe2c0865f047e 0xb4a1eac4a5138d 0x8fa252c1f30692) (w 0xa3c11a423f8b8a 0xaac4fc8aee8cbf 0x210e723859e8f5b 0x2692465c0fb1bbd))) (q (q (w 0xe746bb48f3852a 0x9b4216870e928f 0x1ca41bc83730d46 0x12450749818e0e) (w 0x37ec4f0499f8096 0x367a4e3ca57135b 0x90c1b94a0b8c8e 0x2b3c4c58922941f)) (q (w 0x262e0e28b569247 0x25e442982431465 0x24e40288d029423 0x48c36e8dbf05c2) (w 0x3413e89ce80a3 0x19ac22d4a339782 0x158427f8d0094a3 0xa1a55cccfd0abe)))) (q (q (q (w 0x18f42cb46cb8d96 0x147447245978d0a 0x147c7424acf8a22 0x2d5e09f8cde962b) (w 0x33fa5c4c54b1955 0x4144654b9f83b2 0x121e28e84869197 0x151a5d2c6d519b5)) (q (w 0x171411945478d92 0x95e36482568467 0x2a62312c6c70c49 0x76c0ea4a998aaa) (w 0x2ef61d68d8483ab 0xb0a5e2cda10f59 0x33644b942c381be 0x25a6215896892e7))) (q (q (w 0x342a3b3c35b0ecd 0x161c4d840418082 0x2a36546805c9363 0x212227dc07b09f5) (w 0x161c4c0484986fa 0x2f062478bc09303 0x34420d5c4f10355 0x1a4c74043998732)) (q (w 0xcdc5484bfd8da2 0x19b44b18ade9523 0x3036508896295bf 0x348c154890d0825) (w 0x48609081170246 0x194c4e7827b0b79 0x8dc560427b8cd2 0xe2446d879a9583))))) (q (q (q (q (w 0x9bc46348db870e 0x13743504c33918a 0x92c2c84c918d0e 0xc2c18482dc994b) (w 0x216c17e8c2e8613 0x19ac2a78cc88617 0x144428e8dea9957 0x2a9636b8aa499af)) (q (w 0x334a631c0f918c5 0x50c27b4cd38b9e 0x9cc13b85b099b3 0xfa41a883e684ef) (w 0x336e37a816e86a3 0x362c22b87110cf1 0x15962b284390a22 0x10dc259849f0cf1))) (q (q (w 0x230c5718c0299bf 0x15d441e8d8b0a92 0x264c17e886b053e 0x300e4118d291102) (w 0x5842b487d10cf1 0x208c2b28cdf1806 0xbf44358d291102 0x301441145659326)) (q (w 0x15942bc4569853e 0x1b3c3e8894902c2 0xd4a2b2c7e50a9e 0x195c34a82d306d6) (w 0x253c35d86c10b3a 0x33345fd8a15184a 0x1994429849f0e22 0x330c0b7854f0d9e)))) (q (q (q (w 0x153c388467985ae 0x330c6668c248e23 0x1b3c2a786650d76 0x2bc0e449938e22) (w 0x110c2e9886d18e2 0x11ec2b88525087a 0x52c2a786cf1326 0x19e2057c4190aca)) (q (w 0x121a20cc5650ad2 0x220221ec54f0d9e 0xf642da84198832 0x2bc6478cc3087a) (w 0x2be2a784150e22 0x1a4c5548195168d 0xb9c35f86c10caa 0x1b3c3328cc3185e))) (q (q (w 0x153c3e884190a9e 0x10e42bc441990a6 0x153c20c80af0aea 0x2c8417640af8d9e) (w 0x34a41a188808833 0x2bc461866119b6 0x128423d43438d9e 0x230a21ec5bf096a)) (q (w 0x1f9403d80af1932 0xd74411447b8686 0x2724470820305c2 0x48c23d88b50d9e) (w 0x230a23dc3430fca 0x11ee23d8487815e 0x22d41a18a2b0fc9 0x4744114487890e))))))) (q (q (q (q (q (q (w 0x1f941b288228a4b 0x2be05788c30686 0x9ba2b2c5211935 0x12ec46c8569871a) (w 0x20142908185830a 0xd0c3f2886b01ca 0x15e605780db090e 0x10f22dac2f914fd)) (q (w 0x21ac07288050a42 0x22041a187e50b6a 0x2bc06d848708f6 0x2bc2bc88e0815f) (w 0x2be23d888119d2 0x23e21a1c3a714a9 0x1444637443d8406 0x13f403e447b8942))) (q (q (w 0x121e09b810680fb 0x22022bcc5cb07b5 0xc8c2ee4487890e 0x11c4cf45b5890e) (w 0x4f409c878c8b7f 0x128428889248bbb 0x14cc36885708cf3 0x208c571835d1792)) (q (w 0x10dc0a582f711d2 0x102446181050976 0x12ec1d28c570a3a 0x41428e8a030786) (w 0xe944d08d8a874b 0xa6a21bc8cf0cf2 0x166c301427d84fa 0x12dc13e86370c72)))) (q (q (q (w 0x1f2436088ff06d6 0x120436885510c1e 0x362c08282f704fb 0x166e4678679074a) (w 0x362c08282d704f9 0x2afa13ec679074a 0x4ec5258a8b1596 0x22045e282ab090e)) (q (w 0x414522885304fa 0x166c46784370a42 0x30fc62085b484fb 0xe96082816b02e2) (w 0x1c3c48c81110611 0x2d4423885330a6e 0x13f41c685630abe 0xa3c2048ab3093e))) (q (q (w 0xfcc1bb88c30526 0x228c473835d11da 0xe9413e814b11d2 0x1f0a184c8b51046) (w 0x2f3c2ee80d7130a 0x208c1ae83f31186 0x52c1d288e90612 0x1022184c27d020a)) (q (w 0x9f41f988c302ba 0x23a43d6415d9046 0x52c429815d1102 0x261c05a415d820a) (w 0x2b0427580a50872 0x34e40d38175039a 0x2a2c38d8323143e 0x4dc09d8101162e))))) (q (q (q (q (w 0x41444084870556 0x57c0b0827d0ab2 0x321205ac30902ba 0xdcc559813d0646) (w 0x9f408283f31186 0x5740b0882306ba 0x2b1a05ac0b50612 0x1c320aec139094e)) (q (w 0x14cc4c641618a5a 0x19cc02f827d8abe 0x17c088827c8613 0x286c0ac427d8cd6) (w 0x331c43443a582a6 0x29c430443790b6 0xeac0a980db0b16 0x246426788630222))) (q (q (w 0x157c299844b0456 0x19ac2b187070e52 0x216c432805f093e 0x1e9222cc459090f) (w 0x216c04480831b5e 0x1484614885e894f 0x21ac405829518d6 0x27b4042885d0d62)) (q (w 0x129e25384fd10b6 0x13ae2ae8765183d 0x13ac17f84710ef5 0x190c24c8beb04ea) (w 0x215c43288ef14f6 0xec451d44eb8762 0x394c1f4455d8f9a 0x1e5c3cc873508ce)))) (q (q (q (w 0x2ba473b459b8c0e 0x21aa2dac6d11bb2 0x21a42a7831b1952 0x71c3d781c30b92) (w 0x964519471190be 0x18245fe86c10c36 0x325a3b2c6d1104e 0x330c434477b8da2)) (q (w 0x1a2409084c48f33 0x2b1a090c63f0d0e 0x21723d6c49f13ba 0x1f4603d87ad1c7e) (w 0xfae1c78aed07d5 0x2cb2474ce310991 0x16242f643ad875a 0x4843918649146a))) (q (q (w 0x219437382a918ce 0xfac0a5855d10ae 0x1ec3e8885f075a 0x15f469082248243) (w 0x482154ca8f03d6 0x45c09184c1097e 0xeac1d982a91426 0x218c334860900f6)) (q (w 0x1f4442f814b0aba 0x1d043e8885e8243 0xe3c42b886511d2 0x2ea44a989ad13ca) (w 0x37e442a438f90ae 0xa5e14c8296875b 0xfae2e489db0f99 0xfac42d85d30f31)))))) (q (q (q (q (q (w 0x34442e43eb8cea 0x17c2af40d187d6 0x14cc06883eb90be 0xf74243816e897f) (w 0x34442f80850f9a 0x12fc33a80f081a3 0xdc4cd40d181a2 0x10da01bc6590ee6)) (q (w 0x34433a885d13b6 0x5be3228b5281e3 0x2fe42e78b7510c1 0x34442e860d10c6) (w 0x30f431980f11322 0x3c604a8a2481a3 0x28b221bc06702ad 0x217c71386df1692))) (q (q (w 0xecc15482310fa2 0xe3c5ea83ab0242 0x182442b886500f6 0x344434831b10d6) (w 0x37ec4b5412190ba 0x14cc42f8cad15ce 0x2afc3628e310da2 0x1ecc10986530cb6)) (q (w 0x182442b882714da 0x48442d85cb060a 0xc6c435885d0f9a 0x8c633880d110d2) (w 0x217442b8b491c45 0x18d42f488be8553 0x1ebc14686e90926 0x1b9c15488f3134a)))) (q (q (q (w 0x172c304885710ca 0xc6c435812110b6 0xaa633880d110d2 0x1e9411282b30c5d) (w 0xaa4012806f03d6 0xeac1e68ba91bf6 0xc14090885b0462 0x34442e86710f9a)) (q (w 0x217c12e8e708463 0x1ecc56a83fd0cb2 0x172c304831b10d6 0x34443483dd094e) (w 0x123c62e885e8553 0x13d4362438f88d6 0x128c07a869301b2 0x2c2c3d28d8f0566))) (q (q (w 0xe3c1ff839f072e 0x202c15483c5079a 0x19c41ee85cb094e 0x366118885d0c12) (w 0x195424b8c390d89 0x16d438886c081eb 0x2eea154c85f0da2 0x25cc1bc81eb0722)) (q (w 0x11b43ad875f0dd2 0x31745e68cfd09fe 0x216c405853b1852 0x217442b886501b2) (w 0x8c4154831b10d6 0x36606888690c12 0x251c12389cf1125 0x3d42e3822f0b02))))) (q (q (q (q (w 0x209c3048bb90756 0x364430885d0ce2 0x17dc12a85a081eb 0x83c1eb8457139e) (w 0x1942e28bb91bda 0x209c2c086711a4e 0x182406c886101ea 0x217c13e8a1281b3)) (q (w 0x2143e6807b0f5a 0x2e9c2448be081eb 0x216c11585cb0792 0x217a117c0d901ea) (w 0x8bc51f8a510612 0x3d442d40d981b2 0x3d602f89ff0456 0x3542b883cf0195))) (q (q (w 0x2ff42a786d10c36 0x1f3207ac0f510be 0x35c09087af0f92 0x172c2e2885b10c2) (w 0x1eba117c6d10eca 0x17f4047829901ae 0x1b4411785511b1e 0x5e2047c85d17fa)) (q (w 0x113c0df81bd024e 0x2ae427f87131726 0x31745738cfd0e5e 0xa541478bcd0abe) (w 0x23c42f853b06ee 0x3d442e831b10d6 0x21a4124885710ca 0xd54606880b01a2)))) (q (q (q (w 0x344434867101b2 0x9c411e869c811f 0x17841bb85ef04d6 0x2f34383870f06be) (w 0x36ea06cc75b0f22 0x156c27540f581fa 0xc6c43584fd10ba 0x31740688869010a)) (q (w 0x3f6042885d1852 0x21841c68bcd1aa1 0xbfc49d8c6f0976 0x2b9c67e84fd09fe) (w 0x215c4328c2918ba 0x344434831b10d6 0x216c042885d0a76 0x218c3e6880b01fa))) (q (q (w 0x2b9c2d940fd811e 0x4741b283bb195a 0x21720bcc8f50a76 0x21ac42b8179090e) (w 0x6f6431885b0d62 0x158a0dfc2ff0825 0x142419c822f9302 0x23c0de880a8463)) (q (w 0x21720dec85f01fa 0x9f62af805f0aba 0x21ac148c2911869 0x11b4405853701b2) (w 0x217402f856308e2 0x19b442b8865104e 0x52c0de827d0a66 0x23c431885f01fa)))))))) (q (q (q (q (q (q (q (w 0x3f40a581bd0aba 0x3f6047886310be 0x137428689c70ebd 0x150440541bd97ca) (w 0x156442b8865037a 0x21741d88c8301fa 0x6f6047886300be 0x71c1bc80ad0f5d)) (q (w 0x11ac28685730672 0xe341f28d5b07ce 0x21940de87cd1346 0x14cc07e855910ae) (w 0xc6c43584dd09fa 0x17c42e83b11906 0x23c43180d110d2 0x6f628f86ca815b))) (q (q (w 0xeac57a80d510b9 0x9ac13885b084fb 0x15fc5da892284d7 0x112c06c878484e3) (w 0x1e4c2f78af91966 0x1c1c398879d04e2 0x9c64d887490e52 0x6d43e68bcb0349)) (q (w 0x181c2a18a5f023a 0x9c42a28401080a 0x219439887890f3a 0x1c1c394855910ae) (w 0x9dc1358376834b 0x6f443581a504d7 0x9f40568863104e 0x19b407e853307ba)))) (q (q (q (w 0xd542cb41a5811e 0x1fb457e8bcb0d42 0x2b413e81a50a42 0x21ac047886307ba) (w 0x19b407e8533037a 0x1b4435f40ad904e 0x1a84342837306aa 0x1dec27e852115fa)) (q (w 0x21ac056885b034b 0x19b407e8533037a 0x32a43d740ad904e 0x1b442da87c90386) (w 0x32c03b427190d6 0x1de26783ab1112 0x111c04f80c10371 0xf64484806b08ce))) (q (q (w 0x1cbc37c807710b6 0x2f3413587071362 0xeac435815302ae 0x133c088880b037a) (w 0x17c528854f1956 0x218c42b8865104e 0x2b407e866d011e 0x38c447d40778f9a)) (q (w 0x27da065c08f10c6 0x69443541b981b6 0x3f433680cb10b6 0xc6c42e87cd015a) (w 0x32e068886900ee 0x13240d2c93906fd 0x363c08e8ceb084e 0x32c2a585511016))))) (q (q (q (q (w 0x1f3403b885d195a 0x3f4047886310ca 0x1c442da4077815a 0x9c403b80fd0ab2) (w 0x1dc042831b01fa 0xfe203bc0d110d2 0x2b668c839f0ad6 0x1fb40e388f30f5d)) (q (w 0x1e94257809313ce 0x312c05683f91616 0x23c41383ab15ea 0xc6c435885d0946) (w 0x186c0688869093e 0x16d2065c0770942 0x1fb447987af038e 0x128c4138c4b0126))) (q (q (w 0x1dc24f831b10d6 0x15ca07ec0d110d2 0x1ebc0e38169095a 0x21ac04987ed11e6) (w 0x344434849f0636 0x23cc6488478837b 0xe3442587ed15fa 0xfa41f3844b0852)) (q (w 0x23bc29981bd00ce 0x215c43280fd10b6 0x217424b808f10c6 0x21a424f831b10d6) (w 0x128430d855901a2 0x16d2065c0cb00ee 0x30c413840fd82be 0x3f455d885b015a)))) (q (q (q (w 0x32c0888b0b0276 0x217424b808f10c6 0x21a403b849f0636 0x16c23440ad81a2) (w 0x15c43d28d8f0c42 0xfe4255839f072e 0x1284251861b07fa 0x131c1d584c50a66)) (q (w 0x21740888abb10b6 0x218c03b8497093e 0x1f340888437011e 0xc14541405b815a) (w 0xc144b640cb8022 0x209c06587a500ae 0x1dc251808f01a2 0x363a065c05b015a))) (q (q (w 0xfe425583971342 0x193c41383051ba6 0x32c06880ad0cba 0x128425187a516ee) (w 0xc1417740cb80ee 0x32c2b28ab706aa 0xc6c435865d0c9e 0x21a40568077093e)) (q (w 0x2aea02dc05b01a2 0x125c02d885b1c62 0x23c431885d0f9a 0x16e0568077093e) (w 0x23c4318a3d11dd 0x1dc24f885d092e 0x2c4a056c05b10be 0x30a457387cd09fa)))))) (q (q (q (q (q (w 0x32e42b853b02f2 0xe341ce8d5110c1 0x30a40658cfd09fe 0x23c4405853b179a) (w 0x16c42f80ad10b6 0x127c42e831b10d6 0x215c4328077092e 0x23c43180d110d2)) (q (w 0x47465681a480b7 0x1b9203bc53b11ea 0x16c62c408f86b6 0xfac42e40ad90be) (w 0x209c14840cb815a 0x217406585330cd6 0x138c6b240fd815a 0x5e6494870f0236))) (q (q (w 0x32c42f85371015 0x215c432847102f2 0x32c2b1844b10aa 0x3f443587070e52) (w 0x2b442e805f0f9a 0x21ac22c805b10be 0x2b442e805f01fa 0x217404287cd10be)) (q (w 0x2162da805f815a 0x21ac18d8ba11b99 0x2140e1880b1cde 0x16c42a80d110d2) (w 0x305c42e408580be 0x16c42a85330a9e 0x1eb409040ad80be 0x171442d886100f6)))) (q (q (q (w 0x17c05687650b96 0x17e33480850f9a 0x17e02f805b0759 0x215410182e91015) (w 0x17c43187cd00b6 0x46c548405b810a 0x11844a5405f91da 0x4045ab84cc810b)) (q (w 0x32e2a88a92815b 0x34627485290781 0x3f628985230781 0xf02090c43113d5) (w 0x303a0bcc54b0aa2 0x23545a441a5822a 0x16042e28c5a837b 0x9f65058b6884e3))) (q (q (w 0x25ba148ca131169 0xbdc5e242a98dae 0xc2618c824685df 0x2cfa18cc15b114d) (w 0x4f4188431b8aaa 0xe3e522805a8623 0x2f420afc15f1881 0x2e2c02d43ad854e)) (q (w 0x154c0bf89508767 0xcac5bc417f8d26 0xfae0f48be28777 0x1b121fec4fd1331) (w 0x154c0cb44059b12 0x147449e41978cd6 0xfda21bc1050863 0x321452a43c7878e))))) (q (q (q (q (w 0x12c03b8cf288b3 0x23d42b08cfd0892 0x24e40ab853b18ee 0x121e2908c628097) (w 0x36e2253c54f15bd 0x44044886d0af2 0x31c2044c39b082a 0x8dc301439b8ba2)) (q (w 0x12b62a48c968957 0xdfa0c5c18b0351 0x28414541a98936 0x2d43f240a1841a) (w 0xa2e67e850e841b 0x22da1bfc15b1175 0x56c45c44af82b6 0x26fc219802a897f))) (q (q (w 0x10cc5cd44c1975a 0x13763208c22899b 0x2a62057c0af119d 0x1aca271c615079e) (w 0xbec61744eb8a4e 0xcde19b873089eb 0x143619984dd0581 0xccc1fec3fd1089)) (q (w 0x148e1b48aa08a27 0xde4149828f1571 0x16a293c53b179a 0x29243dd40038006) (w 0x15164fa81b08a87 0x18d22aec51310ed 0x12ae4e682150956 0x15ae45a8191114d)))) (q (q (q (w 0x32022c4c3331331 0xccc4bd45979b86 0x3d403f83888b63 0x14d472845b382d2) (w 0x144453282c68b6b 0x17262cb8b6a8b8f 0xb8230dc33311d9 0xb5c00382dd075a)) (q (w 0xc8630a8320875b 0x1fe2310c29f0f7d 0xccc310462f99ca 0x116622c805a8c67) (w 0xf142e08e050955 0x1ac62508e668957 0x308a082c10500b5 0x14242eb46c59382))) (q (q (w 0x127c0d185c88d97 0x1b1e36382868dbf 0x6ba383c52d0fed 0x5c6e241af8246) (w 0xa0614082148e23 0x1c4e5b5865d18ad 0x2d940868d3903ad 0x1ca619c87f683af)) (q (w 0xa423b2c10b00b5 0x7438842918236 0xa1c2ff81788e23 0x17fe36a883b1242) (w 0x20523c2c1fb12bd 0x1cb469547898c36 0x7f416b80070e56 0x185c14f812305be))))))) (q (q (q (q (q (q (w 0x1cb43954799853e 0xb5c003861712f6 0xd5c047472d853e 0x145c12984b4811f) (w 0xa5c60c42538d1e 0x1e96009892e8d1f 0x27ba3d6ce4718d1 0x1ebe35d86370d0a)) (q (w 0x16a3d9c0ff1305 0x47402547bf9816 0x2c5c02d404b995a 0x1f4632a84b68f9b) (w 0x15d23f6cb030e5d 0x14ec025480b8a96 0x155e1ce85568097 0x16a413c5cb1781))) (q (q (w 0xd7402f4855942a 0x215e36786f480bf 0x1af2154c48b0551 0x2862379c6110de6) (w 0x14e4272485b89fa 0xccc2848a1889cb 0x10742a98cba90bb 0xabe157805a90bf)) (q (w 0x9b45c88dfd0581 0x157a430c37306f2 0x42c2a2486389fe 0x15160ad88e68217) (w 0x3652432c0e51721 0x37a41bc8c230496 0xd1c02d4869865e 0xbf617e805a868f)))) (q (q (q (w 0x16a168c2d100b5 0xbe402d42cf859e 0xb4e169805a85f3 0x43a16ac2d500b5) (w 0x3cc02d410f856e 0x3ee07d805a81e7 0x16a164c2c900b5 0xb2c02d410d821a)) (q (w 0xbde17b805a8597 0xd3a155c2ab00b5 0xab402d434f856e 0xd061a0805a855b) (w 0x16a0f9c1f300b5 0x247402d41f583ea 0xc1615b830490d7 0x7da180c2b70601))) (q (q (w 0xd2c02d41f7856e 0xd261a4805a8697 0x16a436c92500b5 0x293402d488993ea) (w 0x23a6556805a9127 0x16a478cab300b5 0x292c02d48f993f2 0x24764da805a9213)) (q (w 0x16a492cad300b5 0x2a2402d4929959a 0x24ee561805a925f 0x16a49eca7d00b5) (w 0x1dbc02d46c38d86 0x4d609a805a8edf 0x16a386c70d00b5 0x2b5c02d49479706))))) (q (q (q (q (w 0x135e26b805a9297 0x16a4afcbb300b5 0x2f1c02d496b97e6 0x1b8e371805a92db) (w 0x16a3a8c75100b5 0x338c02d41898312 0x25ce5b2805a92df 0x16a4c0cce100b5)) (q (w 0xadc3b9498793d2 0x26465e7805a8ee7 0x16a204c40900b5 0x256c02d4993996a) (w 0x253e4a7805a92b7 0x16a080c10100b5 0x364402d48999132 0x3de07b805a9337))) (q (q (w 0x16a4cfc2b71af5 0xe8402d49a394ee 0x26b6721805a8743 0x16a4dacd4300b5) (w 0x2cdc02d49c198ea 0x1896312805a9393 0x16a4e6cadb00b5 0xadc0c849db97ea)) (q (w 0x186615b86188323 0x16a4f3ca9f00b5 0x312402d49e99cd6 0x27b662b805a93d7) (w 0x16a277c4ef00b5 0xfd402d494d929a 0x8fe11f805a87eb 0x16a4f7cce900b5)))) (q (q (q (w 0xadc0d549f5978a 0xf4615b83d08357 0x16a252c4a500b5 0xadc00c48cb9196) (w 0x19e633c805a8033 0x16a05ac0b500b5 0xadc01b416182c2 0x2b6056805a806f)) (q (w 0x16a4fbcd3700b5 0xbbc02d420d841a 0x57e0af805a85df 0x16a4fcc2b71a79) (w 0xadc2b54437886e 0x9c6138805a8ad7 0x16a37ac6f500b5 0x75c02d47138e26))) (q (q (w 0x280e5a7805a83af 0x16a15bc2b70aad 0x42c02d455790ae 0x42e0738e0680b7) (w 0xb4a42bc8ff096d 0xcda1a0c2ad0682 0x380437343378652 0x326c6304a0b87c2)) (q (w 0x152c28a898a942b 0x286e24f8b608a2b 0x29a250fc54f0ef5 0xcf450c4a2597da) (w 0x144450d80209467 0x27b251aca1f0a3a 0xe1c18a49ed8606 0x286c00e8b23002e)))))) (q (q (q (q (q (w 0x287c288851d146a 0x5bc16d4315893e 0x93e1278ca482df 0x19ac34985530d75) (w 0x315466e8b7e85b7 0x208a50fc315154a 0x8fc0014a3582b6 0x28f632882d09477)) (q (w 0xb7a0b7c20302dd 0x7da095c2010256 0x12dc01f8a3f84be 0x19343278dd10b3e) (w 0xcc438388c2948b 0x10d42f747078666 0xccc3508c231497 0x11c429b875a949b))) (q (q (w 0xffa53bc5630abe 0x1bd253dc5d11bde 0x21ca51ec2fd147a 0x22ec14a84f51a6a) (w 0x33e43db80670c1a 0x5b253ec013116e 0x13d456446c38d86 0x13ac4614a7f82da)) (q (w 0xc8c19883330fee 0x13ae6ac85e91cc6 0xbec17e88730db2 0x29fe30688bb14fe) (w 0x22ec1018a431029 0x1b0c49d4a838c1a 0x21ca361c01105fa 0x29fc45c86c31506)))) (q (q (q (w 0x29f227ac10309ea 0x21ca27ac4f50ab2 0x1b6427586c39a52 0x230445c860d1176) (w 0x1c4c4da868089d7 0xbf41d9810507ea 0x230427584f51076 0x198428f85fe87eb)) (q (w 0x13d6476881489d7 0x21cc27587891185 0x1b3c61782fd1a52 0x16721fac8c107ea) (w 0x2daa275ca3d0c9e 0x26ac1d9459d8946 0x183445d820306ba 0x1b3436188c10d9a))) (q (q (w 0x24b21d9c8151182 0x1b3437a45ff8b9e 0x1c4e47688728d87 0x19b4056478993ee) (w 0x23b41b9887306aa 0x5ac5ab8712815b 0x7d43c4416b820a 0x4440b3416b82d6)) (q (w 0xd7406b82dd0f6e 0xa74155879510e6 0xb54167894d03ea 0x59e082816b0646) (w 0xc8c056c0ad1029 0x391c2238a7682d7 0x230c56c8517116e 0x22f43fb87291c66))))) (q (q (q (q (w 0x1eda389c4fd110e 0x24b60e087898c76 0x229c47487130969 0x2b44968105195e) (w 0xab4439824704d2 0xb3c0f9865d0556 0x20540b3816b05aa 0x230a056c83b020a)) (q (w 0x59e19187290bbe 0x347c6a381e91495 0x3fc657416b845a 0x80c09789d4845b) (w 0x77c625889c855b 0x10e429842d58d16 0x10e423e87108e27 0x1a2c25082d5113b))) (q (q (w 0x24b42e882b6925b 0xadc44e8188856f 0x62634584a105aa 0xe1a15bc3331431) (w 0xb561ff83f70106 0x158c3058a330ff1 0x1614041801d0a2e 0x32bc06d822d07ba)) (q (w 0x31bc21c846b09fa 0x174416a847d091e 0x23a40ef868b19aa 0x14c2041c39d0312) (w 0x20c210838b133e 0x174416a8439091e 0x23a41168c6f19aa 0xe740ef868b0312)))) (q (q (q (w 0x38342f988428107 0x289c3ec41898a62 0x11ac24785630ff2 0xe741fd83f700ce) (w 0x8b627e85d10106 0x2504440885d0fdd 0x36c5cf8c7f0ce2 0x14c425084ed195e)) (q (w 0xf6c717839903c2 0x8b425e815b02ea 0x104440242d58ab2 0x31f42e8839d1c42) (w 0x21721ccc58b01b6 0x39b40c443fb81b6 0x31f42e8839d19ce 0x13b44c487e489db))) (q (q (w 0x162c06d839907f6 0x13f42e88083073a 0x26243eb43998ab2 0xe7416a8399088a) (w 0xb5627e85d10106 0x345a1ccc51f095d 0xf6c71783fb83c2 0x233c3fc87d902ea)) (q (w 0xb541cc822d0106 0xe1c0dc86f6888b 0x8b422288a503be 0xd401b8cae8373) (w 0x36c2084037873a 0xe1c0dc86f70fca 0xe6422288a5006e 0x1744041839d03be))))))))) (q (q (q (q (q (q (q (q (w 0x37220dcc2d5045a 0xfee274853107f6 0x174401b861916e6 0x1fe427688cf0b16) (w 0x6e418a80830fb2 0x3245b942d585aa 0x18ac16d40c98b16 0xfc208c5a70c3e)) (q (w 0x1c4c27480c90842 0xc5427682d507fe 0xe740ef81b90b16 0x10441ff40c98ba2) (w 0xe7401a803f14f6 0x246201ac58b0ba2 0x162c04180350c32 0x13b41fd4035893e))) (q (q (w 0x1f8c4758803062a 0xc542768035198e 0x1f8a01ac0c90106 0x78440180831a2e) (w 0x7da0dcc0c911d6 0x2cf401f845f04aa 0x6e473686f10b2a 0x32411685d1073a)) (q (w 0xcf4072885a807f 0xfc67b88eb0373 0x20c1ce87e31006 0x29145f3403f8192) (w 0x3262e8839d0db2 0x5d42f986d30c61 0xf6c1f8845f0192 0xd401f860d1b9e)))) (q (q (q (w 0xd62e8839d045a 0xd4008801913f1 0x43a008c5d10106 0x12ec32c84a31c3a) (w 0x20c1ce80110966 0x28a43b940118ba2 0x442e8839d0966 0x17441ce8772806b)) (q (w 0x7423e83c6807f 0x1e844c487a28193 0xfc65780db01f2 0x32429084fd0106) (w 0x4401a852b0a32 0x29ea01fc39d0ba2 0xd428c803f006e 0x462e8839d0022))) (q (q (w 0x1c4406483a10835 0x260c65786b10cb2 0x13bc2e881df0eca 0x62201ac39d0022) (w 0xe241fb84b3091e 0x77c1c384170836 0xe7400884ef0ba2 0x12245b14035806a)) (q (w 0x196426b40378192 0xdc01a403f8742 0x1744008803f073a 0xde2b187d8806b) (w 0xdc2b181d30f71 0x36c23d808308d6 0x2d8c24984fd195e 0x77c2e8803f0842))))) (q (q (q (q (w 0xe7400884b309de 0x21ca008c0350942 0x62201aca09035e 0x1c4201bc52d0a2e) (w 0x20e201fc4a30942 0x19343b440c980c6 0x626025880c81f3 0x24720d7cdb71181)) (q (w 0x23aa0fbc6a7069a 0x3741d2422d90ba 0x36dc46642d5938e 0xe946fd8d8c869b) (w 0x1de67580768743 0x36d21e3c06f02b1 0x18921f8c68d0d6a 0x1b4420743f785f2))) (q (q (w 0x103e0f982d287f7 0x2fa2208c66b123d 0x112c57344458a56 0x1a8434385630462) (w 0x199c5f3447b8a12 0x19ec2e781828913 0x1b1a251c6d305c6 0xf8c13544ed8cc2)) (q (w 0xbc617883728a63 0x34ea2c5c71b0b41 0x13448945a78c1a 0x14f406c460b9356) (w 0x181c2d640d98a6e 0x230229bc7530f2e 0x1cba2d6c8b311f6 0x187e16b80071416)))) (q (q (q (w 0x3272312ce3d1041 0x147c21186af16da 0x15ec23285708847 0x18a431383c10072) (w 0x2444220843f180e 0xd2416487d31876 0xad421189c512b6 0x60c46086d51aea)) (q (w 0xad61ee82d70a3e 0xf7415a818307e9 0xd6c1ab861e856b 0xa5473f87b687eb) (w 0x110615a815b16b6 0x60c2208b4b0fad 0x2404177444187ba 0x27dc0828d390976))) (q (q (w 0x1d7c23c8de685df 0x1e9c14b89fa88cb 0x1f2c0f9888901ae 0x2f2c3e280910bee) (w 0x154427e87ae88f3 0x3dc05282890362 0x1b4450b80bb00a6 0x1f1404a8495038a)) (q (w 0x3de60d8a76814b 0xa262b18aed1c1d 0x15ee55c8c1b0139 0x1a6c3f0461f9802) (w 0x15fc5db82890c0e 0x1e7405287d90c3e 0x17841bb83370ee2 0x9243ef80ab0f4e)))))) (q (q (q (q (q (w 0x1f6c2bf87c71796 0xca4191836708f2 0x258c3ee83730666 0xd5433683690f96) (w 0xd5406b87a7052e 0x952144c7cb06ce 0x15ea23cc5cb0926 0x11e43ea80f70a0a)) (q (w 0x1ba4147876505a6 0xa5c05283770fb2 0xc8c19480d70f4e 0x2ac5e583730f8a) (w 0xda433683550fbe 0x258c12487c706ce 0xa2415586090f96 0x229a052c3550122))) (q (q (w 0x19d42e785d3056a 0x3dc3308e1681ef 0x21cc3338e1681ef 0xc8c422428981ee) (w 0x35d428f82f90846 0xa242e785d31172 0x3de36980f710e6 0x289c3fb883b0689)) (q (w 0xc2e988a700f6 0x19d41d987d70b9e 0x2102144c0f7116e 0xa2435786b3188a) (w 0x1fdc296857f0da6 0x26f443980db144e 0x174c453807b02b2 0x3dc45b80031a0e)))) (q (q (q (w 0xecc3eb85cf1172 0xa2630688bb0cea 0xa2419185b70d65 0x1ec51387f70a5a) (w 0xc453857f1a0e 0x22ec2e785d31172 0x3dc45b86d30c1a 0xa2633a83b30fae)) (q (w 0x19ec34186671389 0xa2433a83b30da6 0x1684326867a856b 0xecc3eb80030be6) (w 0xad407b88b70cea 0xa1b4c2890da6 0x19d41d987d70022 0x3de15a80f7116e))) (q (q (w 0x78407b8b07114d 0xad4449887306d2 0x1b4c30688bb0512 0x3de33a83b30fae) (w 0x11040bc877b114d 0x21cc28f894517e2 0x2b417b88728513 0xf042fc8ca0856b)) (q (w 0x21ca07ecb8901fa 0x154433687c90f12 0x1b5c40a80fd0332 0xda66f783f881fb) (w 0x2282211c65d059d 0x135223cc139027a 0x4f40b680590846 0xb3e32b82ce82db))))) (q (q (q (q (w 0x108e43b808310e1 0x18da2d0c0ff1601 0x2ee446345b78bee 0x231430fc3ab0762) (w 0xfd44d5462783d2 0x1d141a8821d0442 0x131c09486db07eb 0x1c0f381e90c4e)) (q (w 0x185c5b488c905ae 0x189c1fa4629853e 0x7a4314849b0db6 0x2da430b8d7903ce) (w 0xa7c46482d7000e 0xcfe097833e87eb 0x16f41d581fb1a9d 0x1e12313c1230b76))) (q (q (w 0xd5436e82e10756 0x1824091862701f2 0x2fc468446298cd2 0x18c60f486c48c57) (w 0x193609f82f71251 0x127c67382530329 0x17e468442538796 0x219413688948ce3)) (q (w 0x54c1bc804706e6 0x1a2e072833102b2 0xf0627484430781 0x182c221c02d1419) (w 0x37c40c544e99226 0x62e11d8347012a 0x4ec01189011095 0x1484501460b826e)))) (q (q (q (w 0x1ace0ad87f68d5f 0x4862f581211785 0x205a362c3151025 0x60c0018815185a) (w 0x199c17c89650cfa 0x201c51686c48cfb 0x19f4410815b102a 0x4440946c59046)) (q (w 0x1b1e0ad8003145a 0x19f441086c5102e 0x50440846d59046 0x36c4fa893b0286) (w 0x1b1440b80030daa 0x20840ad88150556 0x1dda362c8230cfa 0x11ac14686350c26))) (q (q (w 0x3144409873d19e2 0x584008838d1c8e 0x146c4a381e10a5a 0x17cc06d88090696) (w 0x20840a5815b102a 0x27942be8a7082c3 0x2cc41da8b97165e 0x37400888131426)) (q (w 0x206c0b087e714ae 0xc51d85f3094a 0xb5c06d8807102e 0x56c40a880f0556) (w 0x1fa20b0c67d1042 0x1b1c40b8a1f0592 0x56c40a86c502c2 0x586411867d1042))))))) (q (q (q (q (q (q (w 0xf021a5ca111ac5 0x1b243b7893508c6 0x219c3368c0d0e16 0x20921e0c15b026a) (w 0x12963368c0d0d92 0x219c1e08349123a 0x94c62a88a88783 0x127c66484cf152e)) (q (w 0x28b407184fa8a37 0x2474179882e81c7 0x281c25285e312be 0x1a3460686c9175e) (w 0xf0433983491742 0x154c001867085e7 0x2ebc2ef89350bc6 0x4d45d08c0d0d92))) (q (q (w 0x7ec27b4349897a 0xc3444144a58222 0xf04179834889ef 0xd263468b5e85e7) (w 0x104a1e0c15b10e5 0x133216ac74105aa 0x9bc4a08115023e 0xc0f48d591a7e)) (q (w 0x47c18a87a2823f 0x1e841ee84bd0f3e 0xf245ed411f8f06 0xb5c08f85cb0cde) (w 0x162c701411f8716 0xe2c08f85f30ba2 0x13362c28d80823f 0x13343c1883113d9)))) (q (q (q (w 0x211c3068d2b01b6 0xe140ee87871cf2 0x8e2266c14b05ae 0x77c3c183eb0606) (w 0xe141bd87810cea 0x48c34b814b05ae 0x213a1f5c795099a 0x13341f5858b998e)) (q (w 0xfea1f5c3850f2a 0x26cc72384cd9422 0x334c45083850cd6 0x184e3688aae8be7) (w 0x17cc1d48b190a3a 0x245c0e845f3862a 0x284452e41d180ba 0x7741c681d11142))) (q (q (w 0xe1402e814b03b6 0x17cc3ca83970f0e 0x7441f5879a83a3 0xe5c0c1878d00ba) (w 0xe141d185f30f2a 0xfae48b879e83a3 0x331c1fd8a111141 0x1092337c3851646)) (q (w 0x19bc3bd89a10a96 0x7441d481d1070a 0xf4c336882a8cdf 0x28441fd84251366) (w 0x1b441d886231142 0x16140ef87871b02 0xe140e8805d0cde 0x214a0e8c5f30f2a))))) (q (q (q (q (w 0xa0f7c38503de 0x7bc3c1838d1886 0x218a0f7c1d10f46 0x7bc02e43d39922) (w 0x1741c241ef870a 0x1e340258808884b 0xf740f7878102b6 0x10941c281d10f46)) (q (w 0xfaa2f9c3850b16 0x10940f7838d0c1a 0x2a3417a830287d7 0x284c11c83550222) (w 0x76c0ee8c43141e 0x60c3c683eb0296 0xe141c685f30f0e 0x7be21281ef0f06))) (q (q (w 0x14ec675893918cd 0x331441543eb823a 0x76c0ee81110246 0x2b9448b8794884b) (w 0x1e7c02e838d0d9a 0x77c3c385cf0c1a 0xe122f9c1ef070a 0x5ca311c1ef0d6e)) (q (w 0x4441818a0f0ce6 0x1e1c0ed81dd1426 0x52c0f7838503be 0x77438d82d10be6) (w 0x324c24e4173870a 0x1e4c20984ff0d0e 0x5cc06f80e70dd6 0x1e541d783b508e2)))) (q (q (q (w 0x1e7c48b89e50e7a 0x1e0406d805d0c46 0x77c3c3838d06f6 0x7bc2c281d10f46) (w 0x28b43c34173870a 0x1740f7838503be 0x214a0b9c38502e6 0x22841c2817312f2)) (q (w 0x28bc5ce41738be6 0xc03d8a271c3e 0x17425e8b7f0f46 0xd2a0e8c1730e6e) (w 0x20ac45083050ce6 0x74441b811f0c96 0x12f45bf87a30006 0x5cc39b805d0296))) (q (q (w 0x219c2c58182823f 0x47c0b987370f2a 0x36c52a411f8f1a 0x295466580228307) (w 0x47c0b98ce511b6 0x198425141d18f1a 0x1e540edc15b11ca 0x105c210841b03a2)) (q (w 0x5cc474878d023e 0x1e320e8c11f0712 0x106c210841703b6 0x1c840a941db823e) (w 0x295425980db09fa 0xe240e887a1070e 0x5cc5bf87a3023e 0x47e0ed87950f1a)))))) (q (q (q (q (q (w 0x36c0728e210971 0x5e62a7817883a3 0x20f207ac1c101e9 0x58c0af41db8da2) (w 0x58e20a8d6e82bf 0x129a0eec66b10bd 0x5434741df8da2 0xc162ec86fe83df)) (q (w 0x27321a5c3331391 0x33c066438582e6 0x31e2ec80c6819b 0xda067c37d14dd) (w 0x4c02040378a3e 0x1060e085b28027 0x120fbc6a903ed 0xc542e3400583ce))) (q (q (w 0xebe2bf8a3886fb 0x106e16b897115dd 0x195c47c8309059d 0xc262ed859a859f) (w 0xd840da83631571 0xa7c69789d50c2e 0x60c51643618406 0x1e1c3f987a102e6)) (q (w 0x43a1b1c5c50ba2 0x2ca2210ca5517be 0xd84408449d89fe 0xd8608f837b0f02) (w 0xd843d1866b1701 0xd8c3cd85d10f0e 0x20421b0c5c50f3e 0xd8447887a105d2)))) (q (q (q (w 0x1e7c1b1879b0406 0x1e1a1b0c1730b8a 0x3642af43638022 0x2ee43cf856308e2) (w 0x20441c3837b0f02 0x133a06cc11f070a 0x1e8c25e866b02f2 0x105c1c4838701b2)) (q (w 0x167c51f85a281b3 0x5cc1c580d9082f 0x241206cc36306c2 0x19a460e436189ba) (w 0x8c44b684b686c7 0xdec2af85390a6a 0x5cc08f83890f7e 0x367425942318f46))) (q (q (w 0x3143658c208947 0x129e6048794818b 0x143226ec3fd023d 0x16942f48d931372) (w 0x1e0c251c4a303c2 0x174199838909ba 0x47c0a5838b02e6 0xaac17b89e689bb)) (q (w 0x1741c484b68b17 0x5cc26e81050296 0xe2633086c280bb 0x182455a83870b75) (w 0x13433b44b78716 0x28dc4698d1d1a3e 0x1e7a26ec07b03d2 0xaf42e28225163a))))) (q (q (q (q (w 0x128c20b833b0656 0x284c06f84dd0f06 0x1e041bd807b145a 0x296424f838b02e6) (w 0xaf602e87a1023e 0x1d2403a876b1c1d 0x9bc59783931946 0x157c299822b0f3e)) (q (w 0x18c40f485eb0d36 0x1e1c008878307fa 0x1743d08a59057a 0x127c21042bd823e) (w 0x17415e87a302e6 0x8c0dc84ba857b 0x1e840b9811f021e 0x305425d402380ba))) (q (q (w 0x1e840b980230a42 0x8e15e879500ba 0x8c3d182bd094d 0x12c60d83ea8373) (w 0x1dfc323881e87d7 0xfac4084417857e 0x1e041bd81b90a0a 0x1e5408f805d0f42)) (q (w 0x6e601187a3057a 0x2784374816b1361 0x1e4c44d80df0dce 0xccc1d08dfb14b2) (w 0x39e46638786857b 0x18343cf805d0f42 0x1c24632878687d7 0x6e41f5879b05f2)))) (q (q (q (w 0x2284366805d0f42 0x173c0ec85a287d7 0x22841c5817301b2 0x2522210c3eb0f2a) (w 0xc3d144a78db2 0x1743d082f9094e 0xfac3ca81b91142 0x51456344a78842)) (q (w 0x129c00187a3093e 0x1e5402e87a10842 0x1e820a2c1b907d6 0x1e845d5805d02ae) (w 0xc543c343eb80ba 0x55c088845a8843 0x1e841f5879b0ce6 0x1743d0807b00ba))) (q (q (w 0x36400143eb8842 0xfac3d184bd0486 0x6e408f805d0f42 0x1e6c4f586850d42) (w 0xe2c3c0837b00be 0x127c0dc811f070a 0x1e8c02e87a11022 0x17943ce40d987d6)) (q (w 0xec412889230932 0xe16608825197ca 0xfae18e83db1161 0x8d424b86891649) (w 0xde4117824f0f7e 0x329c1218a0f07a6 0xfac3d182310096 0x1e041bd83dd0bc2)))))))) (q (q (q (q (q (q (w 0x1e840dc869702e6 0x3643ca811f00ba 0x19b425b879f0afe 0x274a127c7830f36) (w 0xec46008a8f070a 0x15fc1278787070b 0x1e841bd84b70f3e 0x3643ca811f00ba)) (q (w 0x93e3cd866d0f06 0x1e8406c8c4d0f29 0x1e1c03d83eb80ba 0x26fa210c05d0f42) (w 0x8bc1108505019e 0x16d40ab893906f2 0x329c50884250486 0x1e041bd87a30462))) (q (q (w 0x47c02e87a10372 0x33e0a280d90f2a 0x5141c384cd07b5 0x19c1f5422181b2) (w 0x33c247822107f2 0x10841ee85cb0f3e 0x33e3c18173049e 0x2c9c6a086ef05c1)) (q (w 0x32110c1230406 0x90e06d81730fa2 0x39cc41483871a41 0x1e1c69582430a66) (w 0x182433486270b96 0x1e541c582210f3e 0x88602e87a101b2 0x1b4418182390461)))) (q (q (q (w 0x17408f86970442 0x1e540a286750372 0x1e0c06782d701b2 0x28b468a8156819f) (w 0x10a403d88491bf6 0x1e7c1d8891707d2 0x1ec2c2837b047e 0x6e406780110f0e)) (q (w 0x3643ca805d0f42 0x7641c38bb8823f 0x39e43cf85c50b46 0x443c3811f0f36) (w 0x1e8406c8795019e 0x33e0b9838b00ba 0x3941988ddd0d15 0x47e45188e701b3))) (q (q (w 0x1cba0b9c74f06a1 0xdca0ecc23515f6 0x14c05b422197fe 0x17d41e840538176) (w 0x4ec06740b78916 0x91c0be80ce8177 0x1f520bec20f0426 0x56c3f242319446)) (q (w 0x144428e8b588473 0x357c0268b428487 0x344c4ac81550546 0x93e51b807b03d2) (w 0x1e8a1bdc3b91a11 0x6521c3c99109de 0x29a42c182b309e6 0x24c40c084d30f46))))) (q (q (q (q (w 0x19cc41f839f072e 0x326a159c49f0e72 0x1ac4684438b9b86 0x5fa1e8c7651306) (w 0x286c1c583b90a32 0x231c21e887482ff 0xeac1e48111027e 0x19fa1edc3b9032e)) (q (w 0x135431682eb0d6a 0x183409f8c4705f6 0xe8c25d42eb8cc2 0x38a425a43e98a56) (w 0x127c0d18311162a 0x2b0410c82ec87d7 0xaac2c589a71212 0x1086082866d05ee))) (q (q (w 0xce409f88ed10e9 0xfac68488cf032e 0x65e40b849f0346 0x127c0c983db03b9) (w 0xf6c5d08b1487b7 0x127c2048187032e 0x2dea0cbc1050ff2 0x2d4c3028645133a)) (q (w 0xfe21edc203150a 0x339c1cb84b30e26 0x286c24f83b91a12 0xf242c184a887d7) (w 0x4458a82af0326 0xf2c4c98951129e 0x19ac41f84d707d6 0xdea1f5ca1b093e)))) (q (q (q (w 0xdee50d839707de 0xcc4008897d1189 0x15453443ef81ca 0xfbc02ac3870796) (w 0xfaa1e5c66b06f6 0xf2e3fc83cb07de 0x19ac1f5837b00a9 0xace159838680ab)) (q (w 0x37da1bdc3a711e1 0x18bc4674125824a 0x4142758682870f 0xaca1f5c2fd0dea) (w 0xace24f87390022 0x34a21f7c49f189d 0x22a45ba88750d9a 0x109630688c7198e))) (q (q (w 0x109422dce7d1189 0x129e1af8d5c884b 0xcac71b44b7902e 0x131c22884c48657) (w 0x13363a4839488a3 0x2aec47781b506e5 0x17dc4e783d689d7 0x83c1098c5f1772)) (q (w 0x205c27588c71a4e 0x22a433684bd107e 0x13ac46342138106 0xb9617288171a4e) (w 0x12bc46783330425 0x84e21288cd097a 0x347c21a88690609 0x84c0f083611b32)))))) (q (q (q (q (q (w 0x161404188a905ca 0x12bc4678333096e 0x109418084bd119a 0x12bc28988ce85cb) (w 0x13ce25e8425119a 0x92414989630831 0x347c14e8435060a 0x19b419989051b32)) (q (w 0x231c27588168833 0x17a420c81e118be 0x21d419984b7107e 0x231404188a907ea) (w 0x109446684af119e 0x317c4634419897a 0x303440b85f709d6 0x10641b081e10426))) (q (q (w 0xb9445483f510ea 0xccc27988c50106 0x109446684af119e 0xedc57c4213897a) (w 0x1d3445488c71822 0x1e440418c5f0eb6 0x78446285e9086a 0x265461186a1149a)) (q (w 0x190c24c89050c2e 0x222c10986470c7e 0x12bc46783331192 0x84e25e8425119a) (w 0x3e076800f0e01 0xb9665f88d504fa 0x349c11f81fb10ea 0x20c454814b1116)))) (q (q (q (w 0x80c17243618426 0x4046b589f485cb 0x231c172887505ee 0x222c04188a906c2) (w 0xb9610980db0296 0x7643a688fb0725 0xa4c37480250bd6 0xdcc0fc8bad137e)) (q (w 0x23e40f0811106f2 0x27dc4fa8bcd0696 0x21d440b82f70556 0x233c25b88c91116) (w 0x109446684bd095e 0x235468241d9918a 0x80c5938b2b197e 0x12dc4458bd903b2))) (q (q (w 0xb94462821301b6 0xb845ea8d8686c3 0x1c0c36d81310b7e 0x4c665f80ed0df6) (w 0x131c1aa80f91529 0x126c0948b350a66 0x7ec100800f1aa6 0x22a2007c6690262)) (q (w 0x16f41d585cb07ce 0x7ec2c9857d0b86 0x7ac46a802f004e 0x1c0c24d80ec804f) (w 0x258c16786e9039e 0x23e4291811106f2 0xaac44c8bcd0696 0x3c43a881705ee))))) (q (q (q (q (w 0x231c3348609004e 0x84c17288c506c2 0x232441f888b01b6 0x12f425788cf0296) (w 0x3082007c425119a 0x148c16781cf00fa 0x23140ec88c70c12 0x4dc4b187a303ea)) (q (w 0x23e40f081110276 0xaac4fb89f50696 0x20fc43a866d05ee 0x41425e84af119e) (w 0x23a2013c425119a 0xf840f58593071a 0xb7c16e85e706ae 0x18fc24b86430936))) (q (q (w 0x233c464888b0c8e 0x109446684bd095e 0x361c54786e680fb 0x32fc16f82e10c8a) (w 0x179c45481fb04fa 0x194c34283630b86 0x12bc46788c91116 0x19a421288cd097a)) (q (w 0x2a3c45440ed8c12 0x7ec2f383e114da 0xb844858645054a 0x2a9c1aa8b3505ba) (w 0x13141d5853301da 0x2324445807d098e 0x233425e84af119e 0x35b203ec027084a)))) (q (q (q (w 0x3b614986e91b0e 0x9c4638e6100f9 0x7c203ec0271d0e 0x1c54076822317ae) (w 0x232444586db0dce 0x231404188a904fa 0x12f425788cf197e 0x168a094c425119a)) (q (w 0x16042e281fb171a 0x26ec09441319a4e 0xe3409888c70406 0x22a430f802707ce) (w 0x4c603e88c50106 0x7ec1018d27118d 0x22a409880730252 0x9c03e88c50106))) (q (w 0x7a421a8304804f 0x2e442868a190656 0x3c0138333058a 0x233425788cf096e) (w 0x7c4bd084a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1026874047126208537),(2,262469584605147276133123006482),(3,1491011),(4,7181353014),(5,125908847091913),(6,140754267463902),(7,123155570753623),(8,1876169),(9,8117549285463603519621),(11,119860593524869),(12,702645114753835061),(14,119860593524871),(16,119860593524883),(17,1013390189500858421),(20,30240126738437),(21,1459208065542299657),(24,59928820097061),(25,515044718533180521813973803150),(26,117659958190103),(27,9335097462319497199820),(31,14161658060),(32,522459663867091640850098307217),(37,37782843009597785577349145),(39,9224444015624163000482),(40,391847256132911129),(41,7674638256168252833927),(42,8265109729453152141364),(45,66497340275413366634283060),(46,84122438516868),(47,4612163436275464134681),(50,15504023687),(59,32040334685963855008620569),(65,15369576601),(66,126457260597391),(67,936859236700397701),(68,8301998716202987495557),(71,1751958533391704108),(72,8389115957),(73,1013396238090027144),(78,17614238573113873849913672600012554271),(80,71938096854073946101915783),(82,860288144343277592),(83,32040334703973305313345580),(84,1153045214363123867),(85,548888),(86,8449572657244570042420),(87,138555176222816),(90,138548733771828),(91,69219342114689713165598773),(92,905324690909896837),(93,824242854582960260),(98,309514329334900468891244347396),(99,32946918338680239438708780),(100,9076694405056833142919),(101,140752589545632),(102,9076816018191837995155),(103,9798992004),(104,9335056925524334592086),(105,8523427206779433664659),(106,135254830145734),(107,507921),(108,477417847941996569),(113,32039227741692997560147993),(118,1819512527265341478),(120,7674624745370176069774),(121,84122639949876),(122,707149264204210309),(123,139104932773974),(124,130857119236286),(125,10000425012),(126,1139534415145410646),(128,1031424930250530868),(130,10268876852),(131,76167972019532010070442038),(132,1121518367771648162),(133,29140413784069),(134,10000310324),(135,5756068780064155664437),(143,1134975279375294489),(144,563017030543646797),(146,17613609734229285804621573196190105604),(149,30239925460999),(153,16321605477540953080250372),(154,16979959860),(162,80273342496888),(168,83014805782536),(173,16979533911),(174,123709487784083),(175,689133765310586932),(176,824226905019629593),(177,127008962724045),(179,1031441972881702973),(181,1639378990081204277),(182,609131486028015899737309896756),(183,56629546958903),(185,15052993564246603268100),(186,1135030266232430748),(187,117657945956485),(188,123710025072726),(189,7181492262),(190,571983612852525207852974039172),(191,986406529384333469),(192,8523364146487838040226),(193,14430011413),(194,76170444108418967493468213),(195,14094540948),(196,450647957142888017848858755097),(197,52291945363584463420923956),(199,8523364151435908800665),(200,1139537709519003701),(201,9298167939327006572692),(202,8043748802220925706402),(203,8265109704713939189812),(204,139104731537615),(205,14499438108649850052614),(207,56628540252191),(208,467994533489602041545992814728),(209,127008023134415),(210,144296838723706290810476723457673614516228),(212,262474421489161487049996951556),(213,5111711973283449530799767854121013),(215,1117010363385913439),(217,262474118076966323544475885574),(220,80273342496821),(221,423372451913834515),(222,19949194656177227588321286),(223,1010191112391524742975638306882),(232,76472306650985532246663189),(233,1677885457),(234,574474001627545014367587459225),(235,120958628175924),(237,123709823770784),(238,126458535796936),(239,1013428125940678818),(242,56631627194406),(246,1035942826683719814),(247,7674683292164526555269),(248,10773348927599370608644),(249,125905692565556),(250,125905155432500),(251,626467785730337810705343070260),(252,125355869642884),(259,56628540227631),(260,2150190454491575450563941530656789),(261,10847144912193109417993),(262,138546787024920),(264,9076838540037728886919),(266,100067236438150),(267,126456052433063),(268,126455515504774),(272,136347495399479),(277,127008492937417),(278,76171476761267483099504660),(279,37782510945688110338949180),(280,900803494196871191),(281,1108012517295775942),(282,32038858770779428822024222),(284,684615321202122776),(286,67627347927078),(287,127008962437172),(288,47830433693703),(289,1013431426018902040),(290,12027736546106405347376),(291,102266259734690),(294,3911007015290383048726),(295,2150185503940344133162170247749652),(296,2089338279361072311489488029425668),(297,9335052418625299865762),(298,1071984268623061157),(299,1139524517863284898),(300,1153052362061512877),(302,7748321630426986422324),(306,8744747577974843482260),(309,6912786479),(311,56631627382837),(312,127008962355252),(315,56629546967087),(317,75868876875959185482023074),(318,47833655205895),(320,105015575634054),(322,1116976278525370388),(323,9445872511699845349538),(324,1139534415145648214),(325,2515281263461055165612601259868188),(328,9298059801248500277273),(331,102266460979345),(340,139103322226893),(341,12282388532),(342,463918594066391071),(343,12013690932),(344,1139534964633067703),(345,8265109729454964080692),(346,8449572640197643255860),(347,68725651185684),(350,2535563670041359089165320608645145),(353,29139474259987),(355,8412697197792869286036),(356,103916265185332),(357,101715899752500),(358,232759023551496071958751133700),(360,828760198978109492),(361,846774597487591476),(362,17614238573117501033254939201621958681),(365,140753462059223),(369,139104933036233),(372,30239120154649),(373,75263565316831546101391513),(375,990892534208340020),(376,507949),(377,1139511319159275545),(379,101717107744820),(380,136901614297140),(382,136901614051380),(383,56630687965263),(384,136351858475061),(386,4021840609816753848364),(388,2251570318789153807915918123278354),(389,9187491968584946090036),(390,598083),(392,1040449725516685447),(394,15101255881),(395,819702965836627993),(396,1139528366891671624),(397,1117015317564457080),(398,1135034664748851407),(399,58830785126470),(400,1153048513301045438),(405,68723436593172),(406,68725651234845),(410,368669),(411,1842040974185308206),(415,423386197419933727),(416,842263300809064500),(417,125908510998661),(418,1139514621855809693),(419,103915459944500),(420,140754468577468),(421,828760198239723581),(422,1117015860944035927),(423,851282595698409525),(424,11953940559863398596612),(433,127008761258182),(434,47830836387860),(436,8043685748527271575685),(437,12819284141),(442,68723637878813),(445,1031442522436575284),(446,69823878811473873018175636),(447,1139537163924217958),(448,127008962699471),(449,1008859098928193561),(450,309516143387883848912496771097),(451,8265109703062725591068),(452,16711360564),(453,113263187828869),(455,1130504672009945140),(458,1459221259950268420),(460,1139532216121892960),(461,9445795941160532385968),(464,1842020080779960345),(466,1842020080779730964),(468,1026932878649892996),(470,3910988997042844647428),(471,56631627030535),(473,117658012811350),(476,14698602694),(477,68725651234869),(478,12027664488512367419398),(479,12027736546106405347334),(480,1139528365683712054),(481,125909182554260),(483,1677885445),(485,8265109729453152141337),(488,8265069197056572915764),(489,68725987041340),(490,9335160511064878801074),(491,75566940487878873294815366),(492,1035941177416278150),(493,9224371954176464830519),(495,26390829277189),(496,262463237744594294381683556356),(500,125907839983764),(501,1153058407227531316),(503,9076834030390317596806),(504,9335056924973035085986),(505,53332152868895),(507,1139547607204642868),(509,15101190334),(510,68726255222837),(513,5839020054),(514,74357719596932352993378470),(516,120960708714548),(517,68726255132717),(519,8449455560357066211380),(520,118211594543254),(521,15053020595190753755202),(523,30528587021051370249035812),(525,828762948696899734),(527,68725986926609),(528,9298194941679693406260),(529,819739251532431414),(535,1108012517094375590),(536,123708817088660),(539,1013422629590343732),(542,56629546901526),(544,9335079445721493610551),(545,1365185175439756402694),(546,7564011834922329342097),(552,47834259382294),(553,13503516618145657110566),(556,7932946729590055813172),(557,136904230862944),(561,1153060609338237118),(562,17614299422822191734786569418148691984),(563,14647043593583743614985),(567,53332622827537),(569,14647106643980540108804),(572,9150553418602596302968),(573,563003284164935709),(575,62569327638966539927036037),(579,15100780691),(580,140754200109239),(584,1153045213155139729),(590,68725987041311),(593,69219342047122519245684789),(594,7932955736241567227927),(595,385055),(596,9076816019291618295955),(597,343044175095271597680084372519844064968857),(598,9445746396616426447049),(599,1139533865389334624),(607,1139536064412590180),(608,11953954086055577944073),(613,122060220588185),(614,1787984032748314628),(616,122060220711062),(619,115462210887732),(622,20771337619643250858250628492928630788),(625,140752992264399),(626,53332153065545),(627,262463237929012188375112933380),(628,18740379584585983353618453),(629,3800421137436625043487),(630,1139547609822363810),(631,13154541620),(632,108313439240333),(634,117653516025911),(635,1638467),(636,8560329696078257004680),(637,32039227741692997560115204),(643,53331481927709),(646,68726724927508),(647,307041169708493860410606764060),(649,8389435445),(650,123709756252305),(653,626472017007631450510367391816),(657,1040432681274720431),(658,1134975281656963095),(659,309517049934625060001749106719),(663,76473376643203860638990364),(664,463915296739418121),(667,118478530792912891006222382),(673,125353990062140),(674,68177841971287),(675,16980082861),(683,1121531562246217780),(686,1026920778987651125),(690,123708548292741),(692,108308808376373),(693,69823362190011879207272501),(700,8597146621932096512134),(701,20771337609740637496645279236191780895),(705,15436906723),(707,8389484636),(708,68726255484981),(709,103366375186484),(710,14647012049144898576388),(711,139103322087625),(714,1139547059999326328),(715,115462546628741),(716,16980435134),(718,1026930676136566916),(720,1013411082101039257),(723,1121520016971981000),(726,74961296923356459604623382),(728,68723168157716),(730,53332421566486),(731,9445804948358646071469),(736,127007486189734),(740,8412661166796424061076),(742,125908243038405),(747,1033125766064871882756),(750,9298127371192272715900),(751,16980418748),(752,6913040431),(753,139103322169534),(755,68727664844845),(758,10847144912192438075398),(759,1639370194458083372),(760,1108012517094400166),(765,8560226109437798195345),(767,16980582629),(768,4058747614811174461495),(769,1135037413527748780),(771,201218077605934),(773,68008829591321131181178908),(774,2040039),(777,123709823836368),(779,68723033915437),(780,5756068781163868618805),(781,68723168157727),(782,1139548160719028412),(784,34088887443509),(786,9150125540347669291033),(788,8560329703766784139289),(789,1139533865658466400),(792,68726725320757),(793,68723637936181),(797,3691241489),(806,7932924204995788873780),(815,32038858770779429023350814),(817,1751958533391613983),(828,123709756219444),(840,1153060608197230779),(844,1153045213423935648),(850,1153045214363574432),(854,139103792062647),(855,123709152272436),(856,14698127508),(857,1139528363938881564),(864,140753462083774),(877,1751936540138848260),(878,391851654649405465),(879,8523422700979776364692),(880,9445588706299178721318),(881,1121500773101920308),(882,1751958533056086060),(883,1823994134176776196),(884,222108462825521),(885,1842008532686258180),(886,9224480046622017282231),(889,9445859000901902663855),(892,3318031),(894,68177841807427),(897,3318037),(898,3350805),(899,995413171164913717),(900,140754200109240),(901,16980345020),(902,990910128676118580),(903,262470492037476332793191841836),(905,9298167940976811319452),(908,3350821),(911,3252519),(914,16912310325),(915,1769972931565568044),(916,963856090553565245),(917,1783483730447679532),(918,309517048569435384261571362841),(919,1819512527466643500),(920,1842030525603495980),(921,14352044320389790793794),(922,14499618272979467206722),(925,10134036505),(927,450607),(929,1564849),(931,68725986951197),(932,3252549),(933,19949194611138482535448580),(934,3318085),(936,120960708747316),(938,3252551),(939,3318087),(941,14942340130748496445506),(942,436899746759172127),(943,14610298737421724516418),(944,1153060607929073883),(945,8389091383),(946,10537312308),(947,3691372566),(950,1117010918577856632),(951,1139532763797667892),(954,11207475208),(956,819740898182479925),(957,123709958095049),(958,8389484597),(961,1026900988382969956),(972,309517049565627119885699424281),(978,100065759912069),(982,1031445275578392782),(985,112713432015001),(996,1153045214564393105),(998,846777896961876020),(1001,140754468692168),(1013,609133602644441458771784572936),(1014,2150098843603384418175927833501702),(1024,17614238560735380151424580822768017425),(1029,1153045214430716064),(1039,47834259030023),(1043,127008694149296),(1046,2150158270771006118226982751887364),(1049,139103321735316),(1050,490936345016475656),(1056,138003474841748),(1058,120953057542197),(1061,123708212748441),(1062,68726724984891),(1064,14093951069),(1066,123709487816756),(1067,1153052361390325908),(1068,9335065921724982919302),(1070,563003283292266516),(1072,262470492037476332793326116884),(1073,68725987065947),(1076,8389042221),(1077,138002199257140),(1078,120960373170228),(1079,8449491581455825870908),(1086,10773348927598967717892),(1090,47832447229983),(1092,851275997957562420),(1094,55529901097013),(1096,138548934582325),(1098,2150098844208105591415719610859524),(1104,1116972980930379896),(1119,8389492795),(1125,81922609283096),(1130,2550308869),(1134,3221397509),(1138,1117012568181407864),(1140,115461875507252),(1142,4026982431),(1143,463922444504809545),(1144,118210654576692),(1145,8388845585),(1146,436896997308620825),(1147,118211594543302),(1148,828760199582089268),(1149,463922444504735766),(1150,60480052191254),(1151,140753462083795),(1153,102265387180181),(1154,68723033915428),(1155,66498963579883003948712076),(1156,76169374120717993496444980),(1157,67624126308374),(1158,7181320242),(1159,16846127252),(1161,34088551882774),(1162,1035883995898503223),(1163,463918595274473497),(1164,122060220809366),(1165,1108012517094449353),(1166,1139514621251829812),(1167,1108003719927685270),(1168,139104932954332),(1170,77380587359119061139341364),(1171,17181909176),(1173,423386197420032007),(1175,6789203547829985910836),(1177,123709152665801),(1179,609136020754357694537387278470),(1180,1677901829),(1182,8117297059693469925428),(1183,1153045214430568608),(1184,30240126828564),(1185,819739254820618292),(1186,16980418780),(1188,140754200223928),(1189,125357748543540),(1190,103366442246196),(1191,896305396288897076),(1192,7933005284632488460420),(1193,454903699236659205),(1194,14765711508),(1195,855785096552530070),(1197,140754468184116),(1198,1024045),(1200,112713432014995),(1201,105015642783906),(1203,725163659088871452),(1204,307041169708493862060008423452),(1205,6789203555527171481652),(1207,9482765972356923072564),(1209,120960373006388),(1210,9150409303414520447096),(1211,29140413816852),(1213,32989040254996),(1214,55529364168724),(1215,55528894210068),(1216,1153058408234164276),(1217,112713432014996),(1218,7416311777694326096017),(1219,139103590129716),(1221,1013431976714281105),(1222,135254830145686),(1223,702645113142566936),(1224,118210989957172),(1225,8117513257766230212660),(1226,55529364168754),(1227,7416419867934143488133),(1228,563005484933021749),(1229,1153060607727394868),(1232,15101296847),(1233,74961850249135622187843636),(1234,8389001245),(1236,136903627759766),(1238,139103321907252),(1239,109961364504585),(1243,55528894365734),(1246,32989040255012),(1247,56631627382820),(1248,9445872497402972487732),(1249,29140279533576),(1250,101717040627765),(1251,14647106643978795294738),(1253,463922444504735799),(1255,138000387637410),(1256,8389042224),(1257,43985364631577),(1258,30240126844950),(1259,47830836387848),(1260,47833655009305),(1261,140754199961652),(1262,10133643272),(1263,14026547292),(1264,1787965337157812228),(1265,1677901841),(1266,40136872591385),(1268,14765154356),(1271,136904298651700),(1272,53332488560657),(1273,905307646935154704),(1274,828762946817654836),(1275,100616321048628),(1278,4827785482278566801817606686490711),(1279,14966071388),(1280,3691192327),(1282,47832447107103),(1283,1153060609338491070),(1284,100061396803607),(1289,4899151894),(1290,74961518288809287799062648),(1293,14430101705),(1294,562980193548083225),(1296,563003283292266521),(1298,74356870943110626052440199),(1299,29139004497928),(1301,1134975281657356313),(1302,4899151892),(1303,9999818777),(1304,1010196854899879905402200621122),(1306,68177841807390),(1307,454903698095915033),(1309,8523219974117707382809),(1310,9445854452216728027188),(1312,3691380767),(1313,30240126844959),(1315,12818284592),(1316,491537),(1318,13429792702690895503404),(1319,40135395950617),(1320,15101255830),(1321,123151745278007),(1322,14430011540),(1323,1946361861),(1324,3556974597),(1325,47832447205407),(1327,495452589698629654),(1328,8301940165559205372040),(1329,69823804902881143901438114),(1330,1040455223410835663),(1331,144296838723706290810587421937615168020501),(1332,135254360244374),(1333,9150553435095270719608),(1334,127007083511974),(1337,60480052568102),(1338,4989943235330579381096770515427401),(1340,9076694401758298259591),(1344,1153045214095073440),(1347,968374535534575763),(1351,55531914469381),(1357,115458989695109),(1358,1031445275376517253),(1361,116011832107030),(1363,137454457438398),(1365,491565),(1368,108307264643080),(1373,463918595878494230),(1374,495452589698654246),(1376,138551150108828),(1378,16711983288),(1380,117659959222405),(1383,1117016417478754424),(1384,463926292795432998),(1388,139103322128532),(1390,1135007172124975158),(1391,1153043562679861410),(1392,1135017067729715261),(1395,68725987065885),(1397,140754468700333),(1398,68726255394893),(1400,3557163037),(1401,2048766033420227578026672261546020),(1403,9445872511699845071030),(1404,11953940563712092479558),(1407,55529028624404),(1409,14942159953224739758086),(1410,109963377180735),(1412,68723167977501),(1414,30240126787613),(1415,1116958683184947225),(1416,77380587633821038034722840),(1421,53332152967199),(1422,262474420603587145679784525828),(1423,1153060609338359998),(1427,60480052568119),(1429,56631627472951),(1431,56627264954375),(1432,212945636025492529259076435972),(1433,1040449725382860936),(1436,1153060607727689918),(1437,563003285573984285),(1438,1117012568382709880),(1440,1013398437112299536),(1441,252559717282651716904162476036),(1442,14905446626106724982820),(1444,19949194611137382822494212),(1446,53332622778385),(1450,56631627399223),(1451,824242854582845526),(1452,981897982155882520),(1454,7674777890300112208007),(1456,118211594543305),(1459,32039854985043497655418929),(1460,47832447205383),(1461,1026936177184374916),(1463,16912310332),(1464,222108462841914),(1466,463926292795433015),(1469,1126030763626258622),(1470,945863675565228040),(1474,74357129229057802105979026),(1475,16712007895),(1476,16980386011),(1479,14831853662),(1480,3557138452),(1481,262470492148165809933201719312),(1482,554003234219024457),(1484,14647043593583743647762),(1486,120960709066900),(1488,16980304079),(1489,1819512527667994653),(1490,1139547610292166804),(1492,47833453633555),(1495,139103120842942),(1496,53332421566493),(1499,56631426293839),(1500,15504023750),(1502,436896997912944662),(1503,1639378441399312433),(1508,423386197889835030),(1509,8389115933),(1510,8389091359),(1513,4575283464424686755886),(1514,6778363912),(1516,56631627538439),(1518,56631627014151),(1520,1044949476249747589),(1522,463918595274121235),(1523,140754200477897),(1524,66498484090639526938181777),(1526,7674750867053080666247),(1527,83017289097254),(1528,2072781),(1531,1153045214430175377),(1534,15503991003),(1536,563005485335814217),(1542,105015642783865),(1545,4161183773),(1549,53331616145439),(1552,68725651431484),(1555,1013430877135978650),(1556,53332488675359),(1557,3557007377),(1561,8486529217773179535413),(1562,1139545960554922146),(1563,900773258164101192),(1565,139103322013844),(1566,2039992),(1571,999917328870596761),(1577,828750302635262087),(1582,53332153073695),(1583,129757876101284),(1588,14765711556),(1590,1139534964633034930),(1593,51133398310982),(1595,68725987041367),(1596,1153045214564786336),(1597,123709487784081),(1600,14765670533),(1601,51132458672198),(1603,29139004497942),(1604,563009333156831302),(1605,68726255165490),(1606,67625804152854),(1610,4899495944),(1611,1153045214564942025),(1613,120959769223301),(1615,9445746396615218012313),(1619,56631627620431),(1621,123709488251015),(1622,51682885181459),(1623,125908175888532),(1624,68726255181877),(1627,1819512527265333292),(1628,62871780468309880617443461),(1630,98531217871284160220946438),(1631,47832447107091),(1632,10773348927599706152964),(1634,855784546461073558),(1635,2040009),(1636,1108007568553951367),(1639,139104932970718),(1640,136905708339425),(1642,115462211051653),(1643,1013431426019295304),(1644,7932955736241568268423),(1650,139102650605721),(1651,139102650998985),(1654,6510272579),(1655,140752388219070),(1656,40135395934233),(1658,16711868617),(1661,124809335308436),(1662,6510329933),(1668,1008926177124515936),(1670,222108462800925),(1671,68725986926665),(1676,120959769190533),(1677,391847256133115929),(1678,55528894365704),(1681,15089828501747556081668),(1682,1783483730783207455),(1683,15504023718),(1684,140754199961753),(1685,391853303446839316),(1686,262474119257666047147497807878),(1687,56629010030645),(1688,14610298722576975192108),(1689,86321931657268),(1690,56628540211208),(1695,56628540252182),(1698,9298064345537507721318),(1699,68726724976693),(1700,140754267463870),(1702,262470492037476332793527459884),(1706,17614299425299583302691257629165535298),(1711,262474420603564631530274086916),(1712,69219120722229034256801932),(1715,1116958684795822135),(1716,47833655312391),(1720,1013398437112283152),(1721,40135731421209),(1724,68723168157732),(1726,98530332314965985953374214),(1727,16321605477540953281576964),(1729,1031415584334331928),(1731,1819512527802261548),(1734,15089733919008555704326),(1737,68726725247029),(1739,1819512527668027438),(1741,684600475513184280),(1745,40134791864327),(1746,725163654659670032),(1747,8389115963),(1748,2150158270771006118244576347389983),(1749,391842306719981593),(1750,77380476935385088490266758),(1752,7674732831760427630725),(1753,74357129229057795260227609),(1758,9150598493086474805368),(1759,47832447000596),(1761,121509860581509),(1763,139103724904655),(1765,1117016417612955768),(1772,140752589529248),(1773,7379521872338403491912),(1776,123708883902597),(1777,463918595274367007),(1778,47832312782867),(1782,1040457422366949576),(1783,119860794826885),(1785,222113899036721),(1786,9445872503450890420381),(1789,5838675975),(1792,40135395950599),(1794,8560226109437932413063),(1796,17614360272526883100409972043708252164),(1797,32038969437719326892400646),(1800,436900845800972297),(1801,1117002666803929108),(1802,328801257114370053),(1804,1116958684795863127),(1805,262463237744567264536642625542),(1810,1819512527668027441),(1813,88859811120689798562496517),(1814,8117414157133615865989),(1815,127008962584740),(1818,454917440850173957),(1821,32988905971732),(1824,9150404781666843664404),(1826,4899242001),(1827,125908712800453),(1828,1116958684124225544),(1829,1116958684124618777),(1830,1117002666804437017),(1831,108308673822773),(1834,136904567431352),(1835,30240126787606),(1836,1108009218089869462),(1837,1121520017173348559),(1839,1139538813930365090),(1841,55529364185141),(1842,1116992771199869015),(1844,7674750854405274304647),(1853,900773257627107383),(1854,2040037),(1860,81919454994457),(1863,9445872433076642439221),(1866,1026875697132134455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e72013c63d0d3d 0x2e8431540739c8e 0x23f443a407d895e 0x154c16d8adf0c0a) (w 0x4d4257883f00fa 0x182416d807c8253 0x1f62578129118e 0x1f408d82f310e9)) (q (w 0x1bca03ec8cf102e 0xd24355891d0872 0x160a094c68d0bf2 0xf5459c83130d22) (w 0x154c006899b15ee 0x1f6432681291a12 0x1a3441f813500fa 0x233c257866b1742))) (q (q (w 0x29cc104897e80fb 0x222c4628c33132a 0x4c619888c71192 0x92409885171289) (w 0x34bc43a8adf0a5e 0x343028355118e 0x20fc2a982db1672 0x2e84315868d095e)) (q (w 0x1f6467807d095e 0xcfa098c3d909a1 0xa4441141358a76 0x177448c41cf87ba) (w 0x99c21d863683b3 0xa5469a42018bfa 0x32ac49b420980f2 0x2da109c66b0a9e)))) (q (q (q (w 0xf0c25981050cb2 0x15fc1c240b79c8e 0x9fe13f829a84cf 0x6e2148c25904f5) (w 0x6e600b8021003a 0x23843ee8a1d0ff9 0x18e42db85d48537 0x15da167c4810c1e)) (q (w 0x33a172c5110a96 0x5e010801d002e 0x17f431b401d8902 0x376400b40218916) (w 0x5a179ca810d4a 0x31e42a883138a96 0x195435e433f8d32 0x152c00b89330c9e))) (q (q (w 0x27d21a4c3fb0d82 0x22da079c13701e6 0x46c1264361801e 0x93616b800706ba) (w 0x1d720d2cb910349 0x47c402438588da 0xaa400b411f8fca 0xe4e2fc80168553)) (q (w 0xcae19583050a19 0x3174614842b00ed 0x8be282822e876f 0x1da1fac553002d) (w 0xd843ec407799fa 0x109624580168833 0x1b2409482db002d 0x23c37d42db9742))))) (q (q (q (q (w 0x10e601680eb09d2 0xdca21dccad1691 0x3802257c3771c4a 0xeac1ed44b7840a) (w 0x19ac26984d10caa 0x1f94126882287b7 0x34fc08883da89d3 0x14be0e08be889e7)) (q (w 0x7f448981250c41 0xa7c0958a4306ba 0x2e4469284ae824b 0x46403789e10dce) (w 0x4ae0a981590226 0x19543498a65002d 0x80c5f783da83fb 0x15de57088ec87b7))) (q (q (w 0xd745e583db0ff9 0xd1e1a3840e87b7 0x15ea034c06913c1 0xf7c113440f9a1e) (w 0x82a16cc2d908e6 0x7a44db822904e6 0x2e8409483f48417 0xf7e33586c9175e)) (q (w 0xfd615380bf05bd 0x11ce43c8c470fb9 0x352441385cb0521 0xa4624786d10c12) (w 0xa0669380650501 0x1f603e86c9119d 0xaa22c0c29f0c2d 0x19ac36881990ec2)))) (q (q (q (w 0x1a4c00b42a98a9e 0x19ac36883fb0d7e 0x184448e45938a9e 0x166e33585df05b6) (w 0x1f3a1cdc5f70735 0x55a2cfc7b118f6 0x1a62738d2500d2 0x5640a9806f09cd)) (q (w 0x33c0fd8cd88b47 0x7c40fa80bd0446 0xc8c46e82d301de 0x36c2c282ab06f2) (w 0xc140138bb683e3 0x100411740278e1e 0x168c0f8836d004e 0x161433186fb0e2a))) (q (q (w 0x12741ac84bd0006 0x1bc2c6402786be 0x27a0f8c15902a6 0x6ec06081b70a7a) (w 0x24e204fc0ef0b1a 0x2cbc04f88d5094a 0x7c406d82d303c2 0x37c034409f8556)) (q (w 0x9c2d1806994b2 0x103a013c95d06aa 0xccc39640c1851e 0xaf20dbc35b06ae) (w 0x3b465b41bb851e 0x7c61ac857a81db 0x302117c1e9082d 0x3065208bcd12ba)))))) (q (q (q (q (q (w 0x16d43ad853908dd 0xd6c6c3872b05b2 0x292406b841f0652 0x139a15ec95d052a) (w 0x35c0e989e311ba 0x21a40dd42d9852a 0x20b220bc3790377 0x12745098c1b1a1e)) (q (w 0x1a9c0b6845888df 0x54a0b6c409020a 0x69614f8207034a 0xeac1f189dd09a1) (w 0x936126881687c7 0x1d3457c44598fb2 0x232422c8874894b 0x936126887488b3))) (q (q (w 0x1c43738d971129 0x54c0ac81190226 0x1c60ac85311722 0x5a089c0db030d) (w 0x2e8461a84d18a2e 0x208a273c66b17e2 0x2032298c8811cae 0x343c0f8870f06ae)) (q (w 0xdcc1e98b0504da 0xccc00389d110d2 0x4441ec84470a62 0x19ac06a84d31992) (w 0xce423d43d9893e 0x25ec19281a488f7 0xf8c70a40298052 0x55c0ac87eb0e96)))) (q (q (q (w 0x33a0d2c49f0cd6 0x5600f80150036 0x204a00dc8510d41 0x7e43888b500be) (w 0x14f643a8a210fdd 0x15ee4028c870fc9 0xccc5bd86850035 0x132c24f87e5014a)) (q (w 0x936464824c8037 0x27541aa81fb0809 0xf3c26c81111226 0x101624f866b0c2a) (w 0x3202207c869081d 0x1c00f45a38486 0x169623d87f4803f 0x5fc4a889610329))) (q (q (w 0x16ce00a8a1b0716 0x2204411889111d9 0x14f629e87ce8b6f 0xdcc1ac835f081d) (w 0x24438880d0666 0x12a40c9440f800e 0x14f4279829a8b77 0x6de0db86328537)) (q (w 0x14f603d89c31459 0x4922dec74506a1 0x127c0ec8823004a 0x76600a84e711ce) (w 0x4543738d87095d 0x14f45098a010526 0x1f92085c29f0216 0x220445a81d9039e))))) (q (q (q (q (w 0x45600a800709ce 0x10145538693058d 0x1df4489835507b2 0x45427384bd081e) (w 0x17408183430222 0x19ac66484d30272 0x360a0e7c015093e 0x1f6c1fa81fb0406)) (q (w 0x16c423d8e630872 0x16043ef83331af2 0x45400381cf0f9e 0x1d7c26e84cc839f) (w 0xf4c06f846d13ca 0x29646d983e31a1e 0x19ac1998a13145a 0x1c3be81d9893e))) (q (q (w 0x22bc0db887087a7 0x45608a81cf07a6 0xa6c44084f311c1 0x1720e7c01509ce) (w 0x16cc0e7813919aa 0x8ac4c68cc9099e 0x45624f866b022a 0x13ec2c683250e55)) (q (w 0x14f414782931046 0xb5c0048a1314b2 0x22d43f284f7097a 0x5408a84e70996) (w 0xde46878b66839f 0x1f1c60d849d179a 0xb5c004829b8666 0x240ec84f7097a)))) (q (q (q (w 0x73c27b84bd05ae 0x204a0ecc1150996 0x244568373004e 0x132c3ea84bd05ae) (w 0x4ac149806887a7 0x204c034c37906e6 0x240ec87d50666 0x132c27b84bd05ae)) (q (w 0x1f12095c1cf022a 0x144c3fd41cf88f6 0xf6628987da83b3 0x15ec202c1d91442) (w 0x263426781110b66 0x454265812b0022 0x54273849f0cd6 0x4ae5298632822b))) (q (q (w 0x205c207ca5909f5 0x132c3ec888b1192 0x233c199812b10ea 0x4ae00a84e7022a) (w 0x4421cc5131189 0x454467812b1152 0x69208ac01509ce 0x1ec5168a011c16)) (q (w 0x139c10688e71102 0x4ae00a8007022a 0x4ac45a801509cd 0x12dc6608b2e8257) (w 0x1d143a786db0e32 0x2fc4f2802f072a 0x36cc238815707c6 0x28ec2c288e1145a))))))) (q (q (q (q (q (q (w 0x834451800300f6 0x127c33584bd09ce 0x1dbc45a44b7802a 0x5408a812b096e) (w 0x94c001820c8257 0x12f409584cf0022 0x5408a849f0cd6 0x165c2358cb88257)) (q (w 0x4e406783e50f62 0xeac1c689f10fde 0x97423d84d31992 0x127c3e780d511e2) (w 0x370c3f34253800e 0x30440d847b079e 0x44409c80cf087a 0x134c66483ab0b0e))) (q (q (w 0x19ac06a840904ba 0x9760958115093e 0x9743ef80c10f8d 0x4ac08a866b04a6) (w 0x1c143a74253800e 0x41a880ef04bb 0x284c0d280bf07c6 0x19ac23d8a2d1b66)) (q (w 0x1ec00383cf893e 0x94c25e80030b0a 0xeb2129c12b022a 0x4e4067802512ba) (w 0x134c664835d0222 0x22bc24f866b1026 0x22bc34b801e8273 0x21c409581390faa)))) (q (q (q (w 0x160c2dd413984a6 0x16cc4a78993055e 0x332426789510022 0x127c335822b1322) (w 0xd7c19b422b802a 0x1d6c374837906ee 0x12745e68c1b0826 0xeb63e382539a1e)) (q (w 0x2ac25e82d70012 0x1a5c11581390996 0xf3a235c12b022a 0x12f4001858500f6) (w 0x1a5c115846b09ee 0x27a1e7c1150256 0x1ba439586f90e06 0x9c1918377051e))) (q (q (w 0x245e682d907a6 0x2574441847b05ae 0x132c3ea8a3b115a 0xd1c6068813097a) (w 0xaac23d87f50eca 0x1f5425e80031106 0x8ac09c83cf0996 0x9e08a812b0d2e)) (q (w 0x10f400b81a3118d 0x65c1d585190222 0x102408284d3030e 0x45424f866b01aa) (w 0x9c22c802710ea 0x4ae00a876e813f 0x1c0c3748031117d 0x3bc4f28a4f044a))))) (q (q (q (q (w 0x2fc1f18001009a 0x28b46d98157034a 0x222c464849f0cd6 0x1f6409588cf00f6) (w 0x9c08a809f0996 0x2134018822481df 0x2cc411a89e5009a 0x38c14780bf07c6)) (q (w 0x28b46d9815714ae 0xce45e589a5066a 0x222c464849f0cd6 0x4ac467807b05ae) (w 0x45404f84cb0fb2 0xc60778027097a 0x27c01882b31151 0x2202013c115004e))) (q (q (w 0x14c2018c01509ce 0xc448983550bc6 0xc60138a510222 0x8c08183430ab9) (w 0x127c65587cf02ba 0x79c10e85bc8047 0x1df42898d79011e 0x160433580d50756)) (q (w 0xc4011891313aa 0x8e0138a510222 0x1ec1c6818302a9 0x2944088802313ca) (w 0x19ac01380d50756 0x71c6d8805c8047 0x10f43ee87bd02ba 0x4441f380790b3e)))) (q (q (q (w 0x279422b846114a2 0x29941d58a55071a 0x12d42888187002e 0x3546558023129e) (w 0x54013849f0cd6 0x22bc00381248047 0x57402e80251026 0x8c438849f1956)) (q (w 0xf6a012c027062a 0x9442a886d06fa 0x146c0818343116a 0x19ac0ae881300ba) (w 0x21c424f8cab0ab2 0x5401383150046 0xc645781b6804b 0x335c532843d1159))) (q (q (w 0x22d4018894f096a 0x8c43880250faa 0x44424f8cab062a 0x19ac06a83ab14a2) (w 0x8e00a80270552 0x168a012ca130fc9 0x132c16b847314ca 0x32ac5288141019e)) (q (w 0x117c00d4031893e 0xc5401885a90426 0x33c154866b01aa 0x127c6558a510282) (w 0x164a00dc023004e 0x29400d894f030e 0x8c265866b01aa 0x54013849f1956)))))) (q (q (q (q (q (w 0x1ec1c68b7c8037 0x127c012801b13ca 0x3541d58a510222 0x8c26582a90cd6) (w 0x335c640401b804e 0x9618a849f14ca 0xd541d380f90945 0x117c28983731156)) (q (w 0x35419980250426 0x29440a080cf0cd6 0x22d4011849f1956 0x9c18a82a90036) (w 0xdf42ea831c804b 0x253c4b9834319ae 0x504067801b004a 0x32ac06a82a90046))) (q (q (w 0x19d4013831514a2 0x6e00a849f0cd6 0x13a2011c0ff0a5d 0x2efc2c8402591ce) (w 0xae415d878f06f2 0x15fc1d7864913c2 0x138426f807311b2 0x25a406d80e701be)) (q (w 0x158460d855f00e2 0x228c2a9855511c2 0x153c46785331046 0x4140c340278036) (w 0x393c46c4031893e 0x8c03984bb0646 0x36a2011c01701fe 0x2bc46098335051e)))) (q (q (q (w 0x13f401188050a02 0x2d343e1855f1836 0x14cc3f2882311ce 0x154c00b8bf1084e) (w 0x8e055801b0aaa 0x1e2c0b5833316e1 0x109c39287330eb6 0x15542a9801717e2)) (q (w 0x13fc2b0846d0156 0x8c00d85330abe 0x1f7c05582528047 0x8c10680310f8e) (w 0x15542a9801717e2 0x16a45a140238036 0x2364013811903d2 0x1ec0a5882309d2))) (q (q (w 0x296450983dd09ee 0x36c03980df01ca 0x14cc2af84fd145a 0x5c5f880230e4a) (w 0x9e00d85550aa6 0x9c23784dd1031 0x13dc00b8bf10e4a 0x37c52c8a1307ba)) (q (w 0x13f451680db00e6 0x154c29980230abe 0xa013c01b0aaa 0x9c06d84fd00e6) (w 0x12f40118a2d0abe 0x6c2a985550a66 0xccc19883868047 0xff4089832a804f))))) (q (q (q (q (w 0xde41af829300fa 0x109c24f802706e6 0x154c00b8031102e 0x6c2a780230aaa) (w 0x6c2a780230fb2 0x9bc1c681d0804f 0x7a426e85ed119e 0x14ac38e8073118a)) (q (w 0x46c08c87f90336 0x296406d80e501be 0x5c24f8a2d02ae 0x222c46485550aa6) (w 0x8c013807b102e 0x6ca026c01b0a9e 0x2314147840b137e 0xe3446e88d5005a))) (q (q (w 0x14ac3868b4900e6 0x222c4648017031a 0xce4071405d81b6 0x1f45e6805d0ff2) (w 0x55c05f811b0232 0x23242a98555145a 0x9c03d88171116 0x13400d854f0046)) (q (w 0x1f9467387d48047 0x33943d988b4804f 0x25f41d188aa809b 0xcc40c384b301b6) (w 0x17645a87f50a52 0xd7c1ac8bd30b21 0x23842bf837306f2 0x22440f485b7031e)))) (q (q (q (w 0x339c041882311b2 0x109c24f804d00ba 0x6c2aa8553002e 0x144c455404d8046) (w 0x1fd202ec0ff07d2 0x5c299805d15ce 0x8c00d85550aa6 0x2b9c0ec405d809a)) (q (w 0x1ecc041804d0a66 0x15542a9801700ba 0x441ec404d8036 0x5c01187d5004e) (w 0x13400d85550aa6 0x25443898a24804f 0x13bc25987651196 0x26446738397030e))) (q (q (w 0x19ac01380310faa 0x154c00b854f093e 0x54011801b0aaa 0x1365f888b4804f) (w 0x22bc44180690666 0x15542a980171026 0x17600d80270046 0x13542d98405023d)) (q (w 0x12ec06d81530222 0x19ac2af84fd0016 0x9c0a58533093e 0x5c02e839719ce) (w 0x17600d85550aa6 0x1c343fa8ae70099 0x5c299855f09fa 0x17425e80031c8e)))))))) (q (q (q (q (q (q (q (w 0x15542a98023004e 0x289406740278036 0x13bc3b2871312a2 0x339c1cb81870966) (w 0x19ac02e80271322 0x154c00b854f093e 0x9e00a801b0aaa 0x2c3ec852b0795)) (q (w 0x339c46784390106 0x154c00b80231152 0x6c2a780270aaa 0x1341e88054809b) (w 0x155401180271152 0x89200dc01b0a9e 0xc6a011c06d040a 0x543358c3517e2))) (q (q (w 0x13b42a98392804f 0x13600a8ba11242 0x2c00b85830199 0x43c1f7891f19ce) (w 0x2e24f86190032 0x5fc50a898311c9 0x5424f876d16c2 0x29ac06d8e408033)) (q (w 0x5fc4728a691306 0x127c3358b610b66 0x7c202acc9b002a 0x2aac02ec09106be) (w 0x1a644f88e30666 0x1b61c0816311c9 0x15445980691041 0x22aa02ac3331006)))) (q (q (q (w 0x7742aa8e4704de 0xe343068a2d115a 0x424634895501b6 0x14242828055002a) (w 0x141402a8cc709fa 0x1f72034c4fd0a12 0x1fea038c7fd01fe 0x9bc73e87db01fe)) (q (w 0x31a44aa838d00e2 0x15403480718c1a 0x15627e85090a0a 0x15447584fd004d) (w 0x1ce0728e1280d3 0x238203ec1c11309 0x183402a84fd009a 0x15a4634408f80d2))) (q (q (w 0x23642e78b86813f 0x15427e809f009a 0x169a026c08f00d2 0x15621286d9095a) (w 0x1a6241848d002d 0x153c2b88e5b00a9 0x9bc22d40558d9e 0x31a41c6860d118e)) (q (w 0x15602684fd00aa 0x84c24581fd0019 0x153c4d086130da2 0x233418a849f09fa) (w 0x772006c04d00aa 0x123c245801717fa 0x2ca026c6131342 0x38ea02ac08503da))))) (q (q (q (q (w 0x604005408f8676 0x127c4aa84b31902 0x1eb2005c0150ce6 0x5a04fc5490a9a) (w 0x5a059c52b0a32 0x6450d817f0a56 0x16540134019802a 0x14b401340cd9742)) (q (w 0x23ac30d8820804f 0x1d7c0da8b9881ab 0x343c1c2849d0122 0x1cc3f140918abe) (w 0x2c48f859480e7 0x44408d887f0ce6 0x29aa077c49f0fc6 0x16540ca891f010e))) (q (q (w 0x21fc339800b0a2e 0x124c59988df1a7e 0x53c03380750f82 0x39424f882101de) (w 0x200c0398ce70fc6 0x200c072822d002a 0x1f8a005c8cd0fc6 0x1ce00580191c26)) (q (w 0x2084013809111d5 0x227c471800d1166 0x2c03980df0032 0x33ba005c8cd0fc6) (w 0x5412340198aaa 0x3be00a89ce80e7 0x258a07cc0151111 0x544924109802a)))) (q (q (q (w 0x44e00a8832821f 0x25aa08ac01510b1 0x544c9411b802a 0x4e600a8a628257) (w 0xd12027c015009d 0x546fa414f802a 0x58e00a825682bb 0x27020bfc0151cbd)) (q (w 0x541fb4181802a 0x34e00a80d28307 0xa1a0c3c0151869 0x5456f418f802a) (w 0x65e00a827a832b 0x1020cdc015052d 0x540ef4041802a 0x16e00a805a834b))) (q (q (w 0x16820dac0151279 0x541f841b7802a 0x76600a81f683a3 0xbba0efc0150c15) (w 0x5432641f7802a 0x4a600a812883fb 0xb6a0bec01502f9 0x541ef422b802a)) (q (w 0x91e00a8290845b 0x88200ac0150b35 0x2a12bc8030662 0x1484026427b8552) (w 0xb3a148c00b050f 0x21fc08481c90532 0x2b3c50e859309c6 0x1b4402682f30a3a)))))) (q (q (q (q (q (w 0x2c401827b11d6 0x2c18a82910fc6 0x34e06981448017 0xd0a0a2c0db0325) (w 0xc4403680d30206 0x51442e406d893e 0x127c06688eb03ba 0x235a069c8cd1006)) (q (w 0xcc4006806d1332 0x23ac00580d31006 0x2c09f8a51019a 0x132a036c25710fe) (w 0x21fc005800d13fe 0x752069c8cd04ae 0x29b41dc8659167a 0xc54069410386c6))) (q (q (w 0x393c46b406d80da 0xc6c29583e90976 0xccc30d887f0996 0x9c07f88eb1042) (w 0x40a005c06d0016 0x13a013c5cb0792 0x147400b404f81de 0xbaa036c54d013e)) (q (w 0x27e24f813f1352 0x34e5d08bf1002d 0x2dac16387a51351 0x3be30681dd093e) (w 0x252400c82e71351 0x162445a40198d9a 0xb1c06d8a2d1156 0x7744e280d30032)))) (q (q (q (w 0x183424f89491cfa 0x36005800d0d9a 0x21743e2852b00e1 0xb1c00b87d901b6) (w 0x34c00c87e50426 0x252473e81dd138a 0x34366860d093e 0x360058cf50016)) (q (w 0x21e44708cb111a1 0x80c52188228033 0x67c645881880e3 0x2202038c29f00e2) (w 0x34c00c80710aba 0x18340ee8e7d013e 0x2e005800d19ea 0xd94460400d835e))) (q (q (w 0x53c38540198016 0x39400c882080e3 0x230200cc7e31006 0x1ec3f1800b1c92) (w 0x325a04fc7e31166 0x23041a6851f0dae 0x34e299809f0016 0x235a081ca270fc5)) (q (w 0x1f0414c839b12fe 0x21fc0ca810300ea 0x27c00588c11b7e 0x233436887e301ca) (w 0x200c06988eb1442 0x1dea03ac5330fc6 0x3446680d38a42 0x3604f853300ea))))) (q (q (q (q (w 0x1d600582851181 0x1c2c0a7862510fd 0x6400588c10a5a 0x112447a40e58fc6) (w 0x14141d084130ac2 0x227c43188210abe 0x3400588c111c6 0x3607288eb0fc6)) (q (w 0x23342188dcb01a5 0x6403a80db001a 0x14ec2d6400d813e 0x1aec30785948033) (w 0x1d6364868d030e 0x2bac2c186ed00e5 0x165401f8611128a 0x19b42cc8463140e))) (q (q (w 0x27e5f886c90d1a 0x27c03a8b8f03a1 0x21fc3368b3b11d6 0x2304410853b161a) (w 0xc8c11040e58016 0x354081c52d0e16 0x35643f80e51006 0x149a0a2c52d00e1)) (q (w 0x23ac410814f8666 0x22cc471889f028a 0x394401800b1182 0x40c47540d581aa) (w 0x2084586861b1006 0x58c2ca40e590fe 0x27c08481d10a8e 0x17ea03ac66d00ea)))) (q (q (q (w 0xe7c04381750af2 0x235a043c4931a32 0x23ac199801107fa 0x35606a80e500ea) (w 0x2de6e5854b016d 0x309c25a89030ae9 0x122c11d88e5007e 0x235c05b8571032a)) (q (w 0x1b44072800d1a3a 0x268414a88b300f2 0xfea05bc0d5119a 0xcc4072cacf148e) (w 0x233405b8803052a 0x372c3e4410381aa 0x1f040e386d11bb2 0x2334006810302eb))) (q (q (w 0x10425a410381aa 0x107400981df090e 0x3fc42581c3031a 0x2dc5fb87c08027) (w 0x35446686d1001a 0x35446681030a42 0x2304442887e816f 0x3942b841038016)) (q (w 0xa54198848f0da2 0x35446680b71006 0x255c32e893281cb 0x10c40b2836f06aa) (w 0x372c04489750662 0xa54081800b01ca 0x35446680b71042 0x1b4419f800d1006))))))) (q (q (q (q (q (q (w 0x5d406a88cd016e 0x22606a88cd001a 0x70c64f8dbd18f1 0x233405b86d10112) (w 0x2b9a006c00d01aa 0x20c46c4089986e 0xecc3eb40b78fca 0x39607b88c281ab)) (q (w 0x157a07bc9d91035 0x20c40c41038516 0x61e21187ce82cb 0x22f4282805d1029) (w 0x2f9c453895d110e 0x3407286610d9a 0x24440a405d8016 0x229c51680df00ba))) (q (q (w 0x221c33086cd17ce 0x2c00680e5117a 0x395473188b880bb 0x2c00682d7138a) (w 0x173c1fe88b88123 0x24443986670cf6 0x1b640a580e50666 0x2c006805d116e)) (q (w 0x246296870a80bb 0x333c0c7860f09a1 0x55a072cbf10cc2 0x30f4006418f806a) (w 0x22a20cfc14b138a 0x6be00885cf19a2 0x22ac46286d917cd 0x358400b41af835e)))) (q (q (q (w 0x7563668be683a3 0x3430680f700b9 0x5ce691817281ef 0xec403d8a1314b2) (w 0x26520eec05d01ee 0x1b9c6cb8bd51abe 0xb0c0ff820501ce 0x7a4568831f145a)) (q (w 0x3dc1d8807b03ba 0x1744ec880f00ba 0x776290884481ef 0x4220ffc2750b5d) (w 0x84e1fd860f04b2 0x75630681d51159 0x296463b85051c11 0x1fd40a288b50abe))) (q (q (w 0x8c429d8c871bca 0x52c5f388af1026 0x67c33380f703aa 0x88600686cd00ba) (w 0x204c6d581dd0fe9 0x19ec0bf80af0666 0x6bc3668be71152 0x67c33380f700ba)) (q (w 0x355202ec221001a 0x245406a40f78ab6 0x1f7469488790016 0x34366860d00ba) (w 0xb742da8d4c82ff 0x7762ce80ce833f 0x2dd44e28ac50fb5 0x17406a800d05ae))))) (q (q (q (q (w 0x58c01b42218016 0xde5f889450bbe 0x53e3f2814f0f8d 0x2ac00685cf006e) (w 0x1f3c3ef800b01aa 0x1c2a01bc05d0442 0x157c01f84fd02c6 0x14cc4ca829d18da)) (q (w 0x1a345f880e51622 0x160c11087cf0d9a 0xdc3ed800d0c1a 0x2ac3ef814f00ba) (w 0xde005805d01aa 0x35443b82ad1031 0x1b34694800b00ba 0x340bf80371cfa))) (q (q (w 0xc8c048877881cb 0x5c231835506e6 0x144c4408bf10fa6 0xdc69480e516ea) (w 0xf74005805d01aa 0x5fc00686610d9a 0x1f5400887da806f 0x2de05b88b48123)) (q (w 0x22d2072ce8f10e1 0xbec43880e51962 0x249c0ea87d51156 0x1b343308e7d198e) (w 0xde02e8037001a 0x343068e6311a1 0xab45ba881881cb 0x1104057833301ca)))) (q (q (q (w 0x17420c80d5001a 0x2e2400b40e58016 0x215a0a7cbf10332 0x90c2b380db0c1e) (w 0x223442282c5071a 0x39f43ed81e90db2 0x5fe199805d001a 0x32c121880b002d)) (q (w 0x17436c817f1bb2 0x39143d8417f801a 0x66643b81e9038e 0xfc28880a9184d) (w 0x6646ec80cb002e 0x53c057817f1a52 0x1b643308e7d01ca 0x2c02e80370832))) (q (q (w 0x32c405740a9801a 0x1064330814f035e 0x2a4005805d006e 0x12243e740af801a) (w 0x331c43840e58faa 0x2a405780e51a52 0x17401b84190db2 0x2382005c00d0016)) (q (w 0x1acc402400d86fe 0x1c7c71589e0806f 0x2a60ad8a2a80bb 0x2a057c14d02e5) (w 0x1e4c0b540e58036 0x9f43cc8d8d0776 0x1743c7414d9a56 0x93c21a85ef022e)))))) (q (q (q (q (q (w 0xadc5c8850d02aa 0x1760a6807b0482 0x2c0a6c01b0fad 0x55600d8872829f) (w 0x22f20b9c01b1175 0x6c461417f8036 0x42c0ae88728333 0x22f46b986c90fee)) (q (w 0x5cc1ee84f701ca 0x2c054800b0332 0x42e00d88148153 0x2a0aec01b116d) (w 0x13dc3be840f0216 0x6be05483dd0666 0x23d429d8e1102ad 0x6ec4e14221823a))) (q (q (w 0x1ec3be805d0efa 0xf7405481af09ee 0x2a614f8a6680bb 0xd4200ec48b0039) (w 0x1b9c23383b5075e 0xd420d7c72b0e9a 0x6ee3a686e7076a 0x221a0d7c1af0e5d)) (q (w 0x56c467423b8036 0x93e1e088808483 0x1b6c3a6806b06a1 0xc22035c7150e2e) (w 0x190c24c845503fe 0xec447d8abb14be 0x28dc0dd41ff97ca 0xf7427b8b1d0e5e)))) (q (q (q (w 0x6ee06f80e700f6 0x95e0f1829319e1 0x6ec58e828f044d 0x39c03d83dd09ee) (w 0x13ec08541bb81be 0xf7427b81bb064a 0x95c005817f01ce 0x2ba0ddc05d145a)) (q (w 0x7fc51680e704a2 0x245c4e982ff0852 0x17427b81bb0762 0x2c0a6805d87ba) (w 0x308464180f68377 0x3de1d888fb1576 0x14141f284330d45 0x14a426841ff88e2))) (q (q (w 0x1f7c055829a84a3 0x1740dd800b0472 0xc84109828084af 0x1b446f685c50902) (w 0x2944208d488427 0x1f3c1c684fd01b6 0x398c4468999058a 0x1b4410987db03d2)) (q (w 0x12f41ee82570fb2 0x17411c83330fba 0x6fa12bc1bb0016 0xec41828af91912) (w 0x12920dfc7310e9e 0x5ac063879105fe 0xeec6a38c8318e6 0x9dc1b840c78762))))) (q (q (q (q (w 0x181c5ca416b851e 0x1004641879d0d42 0xec406381bf0e62 0x26541c88d5e818f) (w 0x31e063826f15a2 0x237455d84eb0265 0xa4c01186470546 0x78c04785810c2e)) (q (w 0xec4199816b018e 0x1f7c0dd823904ae 0x8e005805d0156 0x38ba02ec01b1171) (w 0x2bfc4a088b903c2 0x39c092810a8267 0x64445e88870266 0x172c35640e78016))) (q (q (w 0x15ac0c880e710e6 0x8c00580e5001a 0x78471788d881cf 0xf82092c9bd1cc6) (w 0x27541ab80df065e 0x48c68d8153024a 0x37e52c88e71146 0x12bc105836d1689)) (q (w 0x7a416186e70e46 0x296406f801111b2 0x8c006856b1bf6 0x39c46188e71146) (w 0x2206fc00b01ca 0xc9405440e78a8a 0x81c16b8007065e 0xd5c0544125853e)))) (q (q (q (w 0xde41b989bd0496 0xb5c0038029024a 0x22f2014c29f040e 0x1c40aa40a98a8a) (w 0x3640ad80370a5a 0x2c07280a90052 0xa437e823a8053 0x208a014c0df0016)) (q (w 0x1c629d88e700ee 0x37c01481991046 0x36c0c240778016 0x47c290882306ca) (w 0x22d40cc8077119e 0x2c01180df0052 0x1de00d88a68053 0x28c206fc01b0fed))) (q (q (w 0xc54439411f8a0a 0x34c4d08312824b 0xcaa069c4310a42 0xff402e408f811e) (w 0xa4199800b0022 0x4ce005802300ee 0x20620c2c6d10921 0x6143dd41918022)) (q (w 0x36ac4f180110ff6 0x6162898191023a 0x18c44cc8435045d 0xa409981918666) (w 0x25c0e841bb8046 0x145429081db002e 0x1ed43fa8495038a 0x22ac1998a4901b2))))))))) (q (q (q (q (q (q (q (q (w 0x61445788830376 0x25e09980290046 0x44199888f082d 0x4cc01480230322) (w 0x11da0c2c81d01b3 0x14ec2b083a10ee2 0x103420388971192 0x61408e89e301b2)) (q (w 0x36604b81330046 0x22a4025c04b1025 0xa401180d9115e 0x53c014c133012e) (w 0x8e40118190812f 0x24400580970052 0x230a011c0290046 0x25ea014c36101fa))) (q (q (w 0x8c06d80ff1122 0x366476810a812f 0x8c0a5892b0599 0xa7c16082bf005a) (w 0xd4412e80ea805b 0x605f8001008e 0x3084434850b037d 0x304c2758bcd04da)) (q (w 0x8c0a580ab15e2 0x2243fa40478666 0xd3c2c182b08113 0x187401f894515d6) (w 0x2c7c503846301a2 0x1fdc198837306aa 0x19b45f886c9028a 0x28d440a40d18d1a)))) (q (q (q (w 0x230a075c0e50016 0x296c19187070e16 0xa7c072835d0c42 0x2c072824f01d6) (w 0x18cc1ae810a81fb 0x20d412241338016 0x8742638d93085a 0x31408f819f0436)) (q (w 0x1d5c29c8d3f13aa 0xb422181e70e62 0x11ec1ad83571b0e 0x18cc19985b1120a) (w 0x1604011814b0156 0x1df4099829f16d2 0x644211402d81fa 0x31607288730046))) (q (q (w 0xa8c1c8881f0bad 0x265444682c50c8e 0x53e011814b03d2 0xccc06285271019) (w 0x52c055802d10e6 0x3f4072877d0046 0x212c43787fa805b 0x314c0b880cf0072)) (q (w 0x1405e80e112ce 0xd6c1ab89bd03c2 0xccc2d880970a26 0xd8434b863314b6) (w 0x4cc14f802301ca 0x3f433a877d0602 0x21e2002c02d0016 0x39443980470426))))) (q (q (q (q (w 0x6dc40687ef10ee 0x144c43b84230106 0x1df40168361000a 0x39433a80230602) (w 0x17c2002c0fd0016 0xb6409881b0cd2 0x34201cc1651025 0xcc41b983550b32)) (q (w 0x230c00281450fee 0x173456c409781ca 0xccc52440bd9876 0x229a068c097018b) (w 0x8c0a580ab04a6 0xe2a07ec0e5117a 0x2d5c099c39f08fe 0x70407f808b02d2))) (q (q (w 0x59407e881482cb 0x1401180d10f6e 0xd8404b80e50fee 0xfa068c02301ca) (w 0x3fc1e184b51342 0x144c45c80230a42 0x39406887f7012e 0x52c055847a807f)) (q (w 0x25e01f80970046 0x1f240bc81c71bb1 0xfc61587b70da2 0x394011809706c2) (w 0xeac5dc800c807f 0x143c24c8c7311de 0x317429d847108da 0x8c0a580ab1852)))) (q (q (q (w 0x3ac005803f01ca 0x1c940a58585016e 0xd84005803f02b6 0x130204bc02301ca) (w 0x12439581b30e92 0x8a4197832504e6 0x292406b8e45136e 0x1c9400282d7052a)) (q (w 0x4cc083404983d2 0xb5c0458169026e 0x170a068c1c101fe 0x33ec307800d02fa) (w 0x2540dc88ef0756 0x136c24c8c730752 0x40c71681b1035a 0x30a429d8c1b09fa))) (q (q (w 0x3fc222814b0156 0x53c191866d0382 0x1243e180d1116a 0x8c1b0809711b2) (w 0x56c39280e5006e 0x3ac002800b007e 0x70c368893e8093 0x3204ac5210046)) (q (w 0xf9c46c83b118be 0x391403c81e103d2 0x6ac1328095116a 0x56c07f80e50f86) (w 0x14840e1800b007e 0x256011884b071a 0x148404a86d117ed 0x2c07280370092)))))) (q (q (q (q (q (w 0x148400940378046 0x20c0c887ba8027 0xccc524802307ba 0x149c3d54049807e) (w 0x52c05580490f6a 0xd8401b83331492 0x56c392802301ca 0x22b2024c00b007e)) (q (w 0x2e4c22382ff1bda 0x3174614842b18ee 0x394011814b0156 0xe401f83331492) (w 0x2c01f815b0e4a 0x25601180830b0a 0x35fa03fc07f019d 0x23c14988dd0002))) (q (q (w 0x3dc0b581ff018e 0x149c00282d70762 0x8c0a580ab0666 0x3c40274001807e) (w 0x1214107845d08c2 0x18246f68d271772 0x20c0e080e51036 0x25429380010046)) (q (w 0xccc0a580ab0b0a 0x140728361006e 0x2c01f815b0e4a 0x1e0a000c0230092) (w 0x5a409b813b0266 0x140c888ab0116 0x8c0e080ff007e 0x53c2938818809f)))) (q (q (q (w 0x52c0558001009e 0x3941b080370666 0xfc0ad87250046 0x1f9a000c0490016) (w 0x2ac04187f50a4e 0xdc00083330296 0x1c9401180e506c2 0x126005803f02b6)) (q (w 0xccc01f814f0321 0x402487fa809f 0x1ef2000c037009e 0xa3c3da80c70466) (w 0xbd41aa8371052a 0x6ac02c80570492 0x4c327865d0126 0x391c25a81df019e))) (q (q (w 0x148424386b1074e 0x2ac07f81c31096 0x56c39280050296 0xdc199800b007e) (w 0x4e01180830002 0x5a024c0c5006d 0x1b440658dd905ca 0x1ea402bc495009f)) (q (w 0x400980491ae2 0xccc2a140138046 0x15c01b85130026 0x144c00987fb0386) (w 0x601b80230002 0x100432282a115e5 0xa3c0f4822f132a 0xcc423d8af1016e))))) (q (q (q (q (w 0x8c0a580ab1762 0x2c01f800102b6 0x4e01180e506c2 0x1bac4ca83951ad1) (w 0x1d2407480e10542 0x104c3af88610e1e 0x141c19a84e5051e 0x2ec4198872515e2)) (q (w 0x40ad814b0156 0xfc01180e506c2 0x13a009c0130016 0x30ac24787c3038e) (w 0x401f815b116a 0xde009800b0046 0x5c11e84311159 0x36c10d854b0c0a))) (q (q (w 0xafc6a486bf0d7a 0x2934320868512ee 0xa4c37283fb0f16 0x2bc41ac835506be) (w 0x1c9436880391796 0x4c1fe866d02b6 0xfc0008037067a 0x1600280230016)) (q (w 0x1f0c01bc1c700ad 0x4c000815b1856 0x126005803f0046 0x143d580470f79) (w 0x56c19e8b6f07fa 0x4005803f1856 0x30ac01b87bb0426 0xff400283dd01ca)))) (q (q (q (w 0x12419e80230026 0x19940b640018002 0x16000898105fa 0x9441bd84790821) (w 0x4002849f0812 0x1600080b50036 0x93c4c3816709e9 0x2d40ad80ad05ee)) (q (w 0xfaa005c001000a 0x445980138da6 0x4e00080128047 0x41400989a31cc9) (w 0xfe1d980010106 0x4bc55d8dc711bd 0x22cc24b887f1042 0x2e9405e8ad903ee))) (q (q (w 0x41401f83610a3e 0x2c00083b30106 0x1600080b5000a 0x18045f285b50611) (w 0x2ef41d886dd06b6 0x1714314400b8246 0x346f68bb908ba 0x143f288a30016)) (q (w 0x4445a8199097a 0x341db88228017 0x239c005824f047e 0x66425e80050fca) (w 0x14012400b8002 0x55c01780ae804b 0x1ec48b8a2d0762 0x1429287e4807f))))))) (q (q (q (q (q (q (w 0x32bc55183f8808f 0x54c0ab80db00ce 0x22d41ce848f008e 0x93c11f800d007e) (w 0x233c0cc84bd004a 0x143f285850016 0xd2005c0011146 0x177c1288a1302c6)) (q (w 0x1f5c0088319128a 0x14005815b0036 0x2c73e88ea8017 0x960868342801b) (w 0x5600080150019 0x143f180111c99 0x17fc00580151182 0xd540b74005801a))) (q (q (w 0x16141f980388017 0x1c060810a801b 0x20c03b817f05ae 0x35c40274015800a) (w 0x11c19c80d8808f 0x433c80170902 0x15e31d810a8093 0x540ae83c30092)) (q (w 0x560008005020a 0xcdc0ff400d801a 0x181c3cb879d0e6a 0x14e429a816f06b6) (w 0x272c1d8817b157a 0x12616b80070406 0x1a7c34e8337023d 0x65c13486350bd2)))) (q (q (q (w 0x115c1eb82150d0a 0xa043348609088e 0x37b45dc8d2700ca 0x42e28271000e) (w 0xfcc024881b103a 0x5425e808305ae 0x1ed2006c00d000a 0x161401b80390c76)) (q (w 0x2d0402740398106 0x16624082091bc6 0x11e584863b008d 0x16402382131035) (w 0x120400284bd0106 0x19e408283c3002e 0x3400780390002 0x11e448c400d802a))) (q (q (w 0x127c018837b0636 0xd8200ac00101aa 0x5d2018c4bd07e6 0x2084018835d01ae) (w 0x1f62006c00d002a 0x1f8c00d87d71b36 0x16140484015801a 0xec400586e08073)) (q (w 0x84c36887dd0406 0x5401c83dd0fae 0x2e00687e30036 0x362848c290f8d) (w 0x42a00ac01100ed 0x2c16b800700be 0x12a01cc17f000a 0x9202cc011115e))))) (q (q (q (q (w 0x11446be40258002 0x278424d8cbf1752 0x48c16b80070eaa 0x1cac00888ae80bf) (w 0x37ec4ae807b00be 0x55c3b387631272 0x2c01c80050246 0x263472c806c8073)) (q (w 0x1b600081bc80cb 0x440058b0f1165 0xad43eb400b8072 0xe6005801b0002) (w 0x1064045c2531019 0x61c43d84bd0156 0x1401c85850016 0xec41088878811f))) (q (q (w 0x19c27883e700b6 0xe3408281690082 0x10600086590c9e 0x14cc04c80690ae5) (w 0x10408884c5120e 0x6d432e8497068e 0x148424383a710da 0xf0c00b81c31096)) (q (w 0x1060008679020a 0x1fbc47980370f61 0x1f3c0c3808f0082 0xe400580050b0a) (w 0xbdc0f9841a8083 0x20c4fb81011bb6 0x1f1202dc0010556 0x16c048400d801a)))) (q (q (q (w 0x3cc05d405b8b0a 0x40417b81f30836 0x19e00082ab13ee 0x1c3c3c885ef117d) (w 0x25741358c770eb6 0x1ac45ac84471a1e 0x142c2876507d2 0x19c3ee83b10fbe)) (q (w 0x402d823f0156 0x12f420c8067001a 0x3600280390082 0x1a5c17b81b70841) (w 0x1b4437040678002 0x2941558cc503f6 0x8fc3ee80698002 0x262c4d740838002))) (q (q (w 0x148425c838d07ce 0x41d883dd0eca 0x1a842858464811f 0x1f7c055833911e6) (w 0x125c24c808f0f8a 0x297c646853308aa 0x20c08888fb1576 0x16c03387dd0762)) (q (w 0x10411f800d0ab2 0x401c80050b0a 0xe60058154801b 0x2c18b801110e1) (w 0x42a01cc039001a 0xc34004815d04a6 0x1060058015000a 0x331408c81fb00d9)))))) (q (q (q (q (q (w 0x10442a88150212 0x28b40ab8111017e 0x1d941558347031a 0xe400a807b061a) (w 0x21f2020c001001a 0x2cc46d183b500d6 0xce40718a571036 0x28b40ab80bf01be)) (q (w 0xf7427b807b0012 0x50c067405b8002 0x19cc03280250282 0x10402d801480cb) (w 0xe411f80050b0a 0x56000800b001a 0x3400a80590009 0xd9449c843a8083))) (q (q (w 0x65440982310a66 0x4444188a90da2 0xaac1a3818d0296 0x1040008dfb0eca) (w 0x10600a800d0072 0x1fb202cc8830b49 0x204c02dc365179a 0x1fd445789a5051e)) (q (w 0x25746fd80111106 0x540068041000a 0x276401f881a8083 0x1042c2823f061a) (w 0x400680150072 0x21fc08289a2801b 0x400687e30016 0x121405181ee802b)))) (q (q (q (w 0x1d9454e80b3034e 0x6740d040398002 0x2346628a870506 0x28401c8a6b1142) (w 0x184452487c10336 0xd0416980730646 0x42400880150296 0x21fc3b282ab068e)) (q (w 0xe6000800b001a 0xfe53587751989 0x1ec01c81e103ea 0x42400880151166) (w 0x21fc3b282ab068e 0xe6000800b001a 0xc1c5168e1b06f1 0x14a020c04506a6))) (q (q (w 0x10414c826113be 0x1f04401889f11c6 0x1cec66240419492 0x11600082ab0212) (w 0x2140f684150065 0x157c29984d90262 0x9453540338ce6 0x86402282990066)) (q (w 0x8fc34b8ac10082 0x142452487c1093e 0x22cc00288030672 0xe40e58011119a) (w 0x2c006887f00ca 0xb4c00080150296 0x21fc0ac80db0556 0x22cc00a807b0016))))) (q (q (q (q (w 0x16000800d0022 0x7cc0fa8109007d 0x1ec155800503c2 0x21fc00880151166) (w 0x2304000800d0016 0x392c00a4005801a 0x3400888b3000a 0x435740059cfa)) (q (w 0x3600082d08017 0x1d92008c00105a5 0x407d40158002 0xce00082c8804b) (w 0xb2a01cc0010219 0x4157403f8002 0x11600082aa8083 0x21b2029c00110d5))) (q (q (w 0x44a140658002 0x1ae00080f880cf 0x23c2041c00111d1 0x447c40858002) (w 0x23e0008908811b 0x24ba048c001021d 0x41c740938002 0x25e000894a812b)) (q (w 0x2d2204cc00109ad 0x43a540a18002 0xe00080028147 0x1b8a056c0010235) (w 0x43e640af8002 0x2de0008750816b 0x264205dc00112dd 0x409540bd8002)))) (q (q (q (w 0x31e000895a818b 0x26b2065c0011335 0x40c040d18002 0x386000818281b3) (w 0x27a2071c00113b5 0x44a640e58002 0x3ae00089ee81d3 0xc2a078c00113e9)) (q (w 0x44fb40f38002 0x3e6000820c81ef 0x10da07dc00102bd 0x433c40fd8002) (w 0x406000810481ff 0xbe2081c00105ed 0x42ab41058002 0x43600082fc820f))) (q (q (w 0x75a087c0011a65 0x451e41198002 0x4ae00083408237 0x582098c00103b1) (w 0x40c541338002 0x50600081f6826f 0xe220a1c00103f9 0x4094414f8002)) (q (w 0x57e000858a8253 0x8b20b0c0010841 0x411541638002 0x41e33081068003) (w 0x43c0b480f500fd 0x3d6174881680ff 0x3ce3ea80f31165 0x1f64007815d1199)))))))) (q (q (q (q (q (q (w 0x43e5608218801f 0x33a0b2c91b002d 0x33a05ac0e9016a 0x3d2012c0250072) (w 0xe630688c70406 0x854008823703f1 0x11f4074ce050262 0x26412885c1078a)) (q (w 0x143278651096a 0x12841cb81648133 0x19603284bb0cb2 0x11f432d8be101d1) (w 0x9442e083c51236 0x196002809900ca 0x46204ccb8f1a31 0x1c22074c997034e))) (q (q (w 0x1f6c45586d3021a 0x2340fc40f5800a 0x4e00987d4821b 0x21fa098c2390fc5) (w 0x12fc46c4165849e 0xefa0b3c00511ae 0x2ea40ab845100f6 0x5ae6fd81170936)) (q (w 0x48c500893900bd 0xa601487d680bf 0x1424f80971709 0x456012811482db) (w 0x5ac4f0806d078d 0x1cc439581b30eb2 0xac4df416b9bf6 0x1d3c37381eb044a)))) (q (q (q (w 0x892015c7310e5e 0x1b9c0d981eb1c6a 0x26c734416f8e5e 0x45449f81190392) (w 0x31c459848f0b1e 0x147c22080d915d6 0x3204dc0050dae 0x55a006c005021a)) (q (w 0x43c05a40d99412 0x11430680af05da 0x29ca057c667020a 0x33406a40b588a6) (w 0x5c06583d4819b 0x1b245d081290d72 0x6335800102c6 0x32e0858b0901bd))) (q (q (w 0x12a205bc0b3016d 0x33c25a81930082 0x1c9c29b4041804a 0x12f40978018819f) (w 0x170405980c48033 0x1d9c38740b394da 0x150429f85e71802 0x2f244858645054a)) (q (w 0x3e4097835d14b6 0x143ef87db02b6 0x2de50d80b6818b 0x37e2b68b5d159d) (w 0x4362a7866b02d9 0x3d446b801b02cd 0x31a07ac00501f2 0x6c06640c78d92))))) (q (q (q (q (w 0x2f741de410f897a 0x2d54595875705c2 0x79440a80ed06ba 0x2082076c203117a) (w 0x80c076815b140a 0x192076c0f9021e 0x229c032c1010b96 0x237a08ac7d71176)) (q (w 0x56c098802300ca 0x3e408780ed022a 0xb8c009402381ea 0x592009c0f90cc2) (w 0x3e4009810f0046 0x235c74a805c8027 0x2dc4594023800a 0xd5c06740658036))) (q (q (w 0x1f43db40b786b6 0x2dc17080d70222 0x22f42bf820303ca 0x172c255407d914e) (w 0x11f4307807d02e6 0x1ac43d98017088e 0x5434b88c1114e 0x5a203ec00500ca)) (q (w 0x6346d2801513e6 0x1904090802a816f 0xb8416f835b06ae 0x5ec15e80b70222) (w 0x80c65f813503ca 0x80c09a881317b2 0xae011807d0156 0x2de1f9881d0579)))) (q (q (q (w 0x206c4f985cb09f1 0x1ac400b847d07e6 0x2dc73d87b3002a 0x8c055807d0056) (w 0x8c6cd87d68047 0x160c020402380ca 0x127c335876d017a 0x32c45988c1004e)) (q (w 0x1f8a013c0050d2e 0x9e013802b829a 0x2ac1f9847b0fcd 0x4c0118027001e) (w 0x12744004023801e 0x2924194841f18ba 0x21ec4ae880d004f 0x33f45c9404182aa))) (q (q (w 0x14ec032cc5d093a 0x5c2238041101a 0x11ec3f786b10f66 0x5543e7887100ce) (w 0x3c011887f10f6 0x1f52009c0130156 0x4c6638023829e 0x21c05d8dac8027)) (q (w 0xda40e683ff0b72 0x14c25081a71bde 0xbb466a80b91a32 0x4fc07d8109114e) (w 0x3404680430276 0x40c0af80f701e2 0xac33680450202 0x1ed40e080b08057)))))) (q (q (w 0x34056828301d2 0x14ec04c40418202 0xa5402087e700b2 0xc8c1bc847b051a) (w 0x40c006803b02be 0x3e407b80450202 0xac00780ab02b6 0xbb4078800d01f6)) (q (w 0x19b4080808d0212 0x1060098103008a 0x24c07480870399 0x42402088b3013e) (w 0x3c4006808d0276 0x114080810302be 0x106009802b097a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980394199),(1,125350835830809),(2,229),(3,1491011),(4,7181353014),(5,15101214877),(6,101167016345732),(7,136354475016216),(8,103366039732372),(9,123157516714008),(10,1286293),(11,14631420108),(12,614078710204211849592765341727),(13,1761401),(14,15101280465),(15,9298059833137760370713),(16,9445804946159421489325),(17,136902620020760),(18,1220742),(19,309517049934625056151981776913),(20,963838496421363736),(21,9150593967487554486296),(22,1017904782096531486),(24,1008890435009437727),(25,12685090965),(26,117659958190103),(27,15100747921),(28,1121519458960465945),(31,12416491669),(32,1117015863158439960),(34,1499315),(35,8301971666012819873823),(36,4612149942521160081463),(37,60450903144184778777493529),(38,15101296855),(39,15101198496),(40,391847256132911129),(42,569512871704780454913102643334),(43,66526225293329),(45,20771337584978813400165363148606611462),(46,125352446558294),(47,1787976885654183961),(50,20771337609746078179396430024797315088),(52,4563995292820720026153350232350744),(53,12685000861),(54,2435141369910073114630),(56,76166901892176011747123225),(57,12483674284),(58,139104865411192),(59,109959283654728),(63,5903665252851260735633),(65,14094467225),(66,14430011545),(68,7379400259751677452360),(69,55010736955918946551742518),(70,101167016550548),(71,9298019301845458190484),(72,1153060605512843447),(73,828760198709715077),(74,138001058594964),(75,15302459539),(77,626472621581217230762615439415),(78,17614238573113873849913672600012554271),(80,2435096330065307287556),(81,2435096331165020241924),(82,860288144343277592),(83,32040334703973305313345580),(84,117656066662507),(85,548888),(86,101167016558749),(87,1135044008047206556),(89,8523341628487620599942),(90,1648374095244804134),(96,37782843009590088593498143),(98,376370345158861213987703611416),(99,2072733),(100,9076694405056833142919),(102,1139547053220347928),(104,16980385975),(105,123708548292756),(106,117655797940248),(108,100061396803592),(111,5030594721523860693882562845663352),(112,16980582583),(113,17181909175),(114,1802387),(115,68177841971254),(117,16711950519),(119,75264044954692160943489172),(120,101167351906452),(121,1013419875374792728),(123,12282265753),(124,16912449560),(125,84122774085765),(126,123708817088665),(127,15101288601),(128,1253525),(129,12416639129),(130,16711622839),(131,16711950489),(132,12819292332),(133,8120877086),(134,1013428127081611416),(137,16980385940),(141,1153058404811612308),(143,123315045764145496264917058),(144,563017030543646797),(146,1013420429291470902),(149,102815344337044),(152,1116976278793805848),(153,100613635686425),(155,6383294111765681569937),(156,8523413684433733386406),(160,14765449369),(161,118209782317209),(162,16980041885),(166,83571004588056),(167,2039961),(168,83014805782536),(170,100063679004726),(173,16979533911),(174,123153423269974),(175,12617965721),(176,1135033562216759449),(178,1117010367546884150),(181,17614339965351224038104027604082458649),(183,144296673280190192351785093617244193308678),(187,117657945956485),(188,123710025072726),(191,8121049174),(196,450647957142888017848858755097),(199,117659958190088),(202,140752388022444),(204,138546787590230),(205,12483698833),(209,127008023134415),(210,123709488029868),(212,262474421489161487049996951556),(215,17614360213098506589747773956352524292),(231,5756068766866727256088),(233,1677885457),(234,136905707274312),(238,1026930676136460420),(248,20771337609740637496645281984970850335),(252,125355869642884),(256,77380034028856642444304548),(267,126456052433063),(272,436896997509947417),(282,32038858770779428822024222),(284,684615321202122776),(285,8120877123),(288,1008874494372872279),(289,1013431426018902040),(291,127008694149310),(294,123157516910617),(297,4612163453319102611487),(298,1071984268623061157),(307,37782732347147741896917017),(319,97318322962575),(323,15101255837),(324,1139534415145648214),(340,16980386007),(350,37782843009597785174892561),(359,633900262001446505392612180141),(362,17614238573117501033254939201621958681),(376,507949),(377,140752589611168),(394,15101255881),(396,1139528366891671624),(398,1135034664748851407),(400,1153048513301045438),(406,68725651234845),(410,368669),(415,140752589496480),(420,1153052361591693502),(421,828760198239723581),(434,47830836387860),(437,12819284141),(442,68723637878813),(449,1008859098928193561),(460,1139532216121892960),(466,1842020080779730964),(470,45943793308809227741446168),(505,53332152868895),(506,30239120072723),(509,15101190334),(513,5839020054),(535,1108012517094375590),(536,123708817088660),(552,47834259382294),(573,68725986836509),(595,385055),(608,11953954086055577944073),(625,140752992264399),(634,117653516025911),(635,1638467),(643,53331481927709),(657,1040432681274720431),(658,1134975281656963095),(690,123708548292741),(699,9298059818841827368991),(705,15436906723),(740,8412661166796424061076),(752,6913040431),(769,1135037413527748780),(774,2040039),(797,3691241489),(815,32038858770779429023350814),(864,140753462083774),(879,8523422700979776364692),(883,1823994134176776196),(884,222108462825521),(885,1842008532686258180),(894,68177841807427),(901,16980345020),(903,262470492037476332793191841836),(915,1769972931565568044),(916,963856090553565245),(917,1783483730447679532),(920,1842030525603495980),(927,450607),(929,1564849),(931,68725986951197),(945,8389091383),(947,3691372566),(957,123709958095049),(978,100065759912069),(1043,127008694149296),(1134,3221397509),(1142,4026982431),(1145,8388845585),(1146,436896997308620825),(1147,118211594543302),(1151,140753462083795),(1158,7181320242),(1159,16846127252),(1180,1677901829),(1188,140754200223928),(1193,454903699236659205),(1198,1024045),(1223,702645113142566936),(1234,8389001245),(1239,109961364504585),(1247,56631627382820),(1251,14647106643978795294738),(1259,47830836387848),(1260,47833655009305),(1265,1677901841),(1278,4827785482278566801817606686490711),(1282,47832447107103),(1289,4899151894),(1302,4899151892),(1303,9999818777),(1316,491537),(1320,15101255830),(1322,14430011540),(1323,1946361861),(1328,8301940165559205372040),(1334,127007083511974),(1337,60480052568102),(1338,4989943235330579381096770515427401),(1340,9076694401758298259591),(1351,55531914469381),(1357,115458989695109),(1368,108307264643080),(1380,117659959222405),(1383,1117016417478754424),(1384,463926292795432998),(1390,1135007172124975158),(1395,68725987065885),(1398,68726255394893),(1409,14942159953224739758086),(1421,53332152967199),(1422,262474420603587145679784525828),(1427,60480052568119),(1440,1013398437112299536),(1461,1026936177184374916),(1463,16912310332),(1466,463926292795433015),(1489,1819512527667994653),(1492,47833453633555),(1509,8389115933),(1510,8389091359),(1514,6778363912),(1526,7674750867053080666247),(1534,15503991003),(1549,53331616145439),(1582,53332153073695),(1595,68725987041367),(1610,4899495944),(1619,56631627620431),(1621,123709488251015),(1622,51682885181459),(1630,98531217871284160220946438),(1634,855784546461073558),(1635,2040009),(1654,6510272579),(1670,222108462800925),(1671,68725986926665),(1682,1783483730783207455),(1686,262474119257666047147497807878),(1688,14610298722576975192108),(1698,9298064345537507721318),(1700,140754267463870),(1715,1116958684795822135),(1746,725163654659670032),(1747,8389115963),(1759,47832447000596),(1765,1117016417612955768),(1776,123708883902597),(1785,222113899036721),(1789,5838675975),(1797,32038969437719326892400646),(1804,1116958684795863127),(1826,4899242001),(1829,1116958684124618777),(1853,900773257627107383),(1860,81919454994457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9e29d802700c9 0x7ec147835f04f1 0x49c32182f502de 0x13242618111025a) (w 0x329c227844d0892 0x14ec5e68c5d004e 0x25743e3804505ae 0x1f6c3ef8131014a)) (q (w 0x2ac007802b0082 0x9e00280130cda 0x41434085d30045 0x4e009866d004e) (w 0x3fc0e1801d009d 0xa439484f48047 0x6c009855910e6 0x18dc13f8468804f))) (q (q (w 0xdac041860307da 0xfec307831d11fe 0x154424786d1006e 0x1407f80fd002e) (w 0x8c013815b0053 0x15dc40940278026 0x8c013831910e2 0xc82013c01b0026)) (q (w 0x24c08481610ade 0x3404683991bc2 0x11408180f70282 0x8c080801b004e) (w 0xa2013c0130ab2 0x582014c1010226 0x44c18e80290b96 0x9c07980fd002e)))) (q (q (q (w 0x4c08080ff0046 0x19740064023800a 0x5400585650606 0x4c43e7898f004f) (w 0xa666383150fae 0x33141cb8bed028d 0x152c0fd83ab002e 0x15c42bf8a730b56)) (q (w 0x90c3ee860501ca 0x2941fd82470692 0x1f5c0988029008a 0xc5424786d1198e) (w 0x4c01187d50fb6 0x25743954013800a 0x48c3b1876700be 0x80c6a280050006))) (q (q (w 0xfd448683ab03f6 0x284153849b1752 0x48c0a98dfb1272 0x1c011c0050006) (w 0x140c6800302b6 0xa5446e80a28053 0x592015c1d313c6 0x19d4014887b0312)) (q (w 0xa6002801b0006 0x2c0c23d88e71a19 0x48c0a980231bf6 0x23d2011c0050006) (w 0x37ec29d8071197a 0x56c00380228083 0x8e00280130006 0x2bb4225853505a9))))) (q (q (q (q (w 0x5943f7874715ce 0xa4011887b10ee 0x4c33a80070006 0x4c12680050036) (w 0xa600280028047 0x4c0148cc71acd 0xa60118cc710fe 0xa4029ccc71199)) (q (w 0x32b405040238046 0xa629d83651272 0x4cc02ccdfb023a 0x1960028003031a) (w 0x2c740ac802f137d 0xddc6d3821f0436 0x1140fd8cc506aa 0xc08b811112ba))) (q (q (w 0xe943ce402f800a 0x1784017806d016a 0x206440e81171bf6 0xbe002800300b2) (w 0x29b432c83cd0165 0x1ca033c81b005a 0x95437382231be6 0x564008806f03c2)) (q (w 0x7ec107806d00d6 0x206c30485cb00ce 0xac3d58493005e 0x546fd8045103a) (w 0x45c032818d00b2 0xae00280130006 0x47c033caed0ac5 0x192434487310e1e)))) (q (q (q (w 0x24344ae857f0bc2 0x34b4282806680df 0x114440c890d00de 0x28424d80c31752) (w 0xac63b81531272 0xc6fd805900ca 0x33b4002818d0026 0xae00280130006)) (q (w 0xa032c5e10169 0x19e00280130a4a 0x1be032821d0981 0x1bac3ac80410265) (w 0x295c033815301ba 0xc0ad8dfb100a 0x1401180130056 0xac02c87e68083))) (q (q (w 0x14009800308f6 0x2f2a020c0230082 0x142419689a50cbe 0x1bf458d87f112ba) (w 0xb5c0158041112e 0x1400980030046 0x1e5c3a7806e8057 0x1062f087270e62)) (q (w 0x2f3402084a702d5 0x106009895d13ae 0x232416b818d102e 0x8c46282411116) (w 0x166002802b02ba 0x2694147805b102d 0x25746fd80590ff2 0x2324445815d0482)))))) (q (q (q (q (q (w 0x23aa015c0130056 0xa202cccc700ea 0x474663889f1bf6 0x208400280130006) (w 0x3862014ccc7031a 0x331c01488030a12 0x1402c80130006 0x340bb80f08053)) (q (w 0xa202cc045002a 0xac02980230056 0x1dc02588b48047 0x22bc009801b0632) (w 0xa014c0231152 0x4c43880051cf6 0x162015c0231152 0x22d4044804b820a))) (q (q (w 0xc25e802b01c2 0x8c45480291166 0x8e00280130296 0x1fdc0cc833909e9) (w 0xc5409288c10512 0x20147058dbe8053 0xae00388810152 0x1443b1805f1a61)) (q (w 0xb2028c7ef0ffe 0x144068819164e 0x160c3028611042e 0xd54413805b0692) (w 0x2dbc1b9828d051e 0x25740288339134a 0x1c0ad8dfb0056 0x9c3688029062a)))) (q (q (q (w 0x1e0028cc70296 0x183c04786510d75 0x372c3bd8acf07f6 0x331c3688431012a) (w 0x21fc04d88211d12 0xc0c0138029000e 0xc54009814b198e 0x5406940078046)) (q (w 0x33145818150804f 0x1940fd8205043e 0x91c39388bb0f2e 0xd7c1ac82930dd2) (w 0x1145e5837906aa 0x22e416b80090476 0x1ca43fb8815000a 0x2e8c1bb40098332))) (q (q (w 0x2c0c4e38d2506e6 0x4cc19a836501ba 0xb5c37e80e7100a 0x1ffc02040299bf6) (w 0xae00287f10ff6 0x2dbc147840300b5 0x4740158339134a 0xae009895d1bf6)) (q (w 0x192428181a90b55 0xcb4302857f0242 0xd2440d8689061e 0xa3c1aa8827046a) (w 0x269452b8373051a 0x1f9c40c881d0672 0x24014895d0056 0x34416b83150026))))) (q (q (q (q (w 0x8c00380270da2 0x98c0084009800a 0xa64307863704be 0x372c3bd8195159e) (w 0x1b4407580450862 0x372c3bd4011891e 0x802014c3970962 0xfc6e586b90336)) (q (w 0x1dec1b381090066 0x298406f80c914f2 0x4401280810052 0xcfc01381c90012) (w 0x114009814b0da2 0x8c00380eb0cda 0xac0c68040800f 0x6c18c801e8013))) (q (q (w 0x28144094011915e 0x43445388710406 0x44459866103aa 0x1c01180130296) (w 0x1dc00488128023 0x3ac06888b3116a 0x22bc441801105ae 0x1401180071156)) (q (w 0x141c04e855e800f 0x1c2c3fb84fd064e 0x1cfc07c8323018e 0x30447682f11836) (w 0x554055881506ba 0x4e2004c01b117a 0x184031812b0cb2 0x52409b81f916d6)))) (q (q (q (w 0x40404b807f1592 0xaf46d287ab000a 0x1f1c3f3881d1036 0xf7400d83f30092) (w 0x240ad80f908f6 0x460558675001e 0x2ac008887b0115 0x3c004815b01f2)) (q (w 0x212004c0070cea 0x11d403c80d51562 0x21fc1ee88df0032 0x53c00787c11042) (w 0xc436f80d48023 0x53c43f88210022 0x46002801507ba 0x1f3c3e3863b0f4d))) (q (q (w 0x68c02a40118022 0x2a6c01e813d11ee 0x25c03f8b6b0b92 0xc406a849f010a) (w 0x53c0e0887f1042 0x14008801507ba 0x3bc1f980d48023 0x1f643e787c70fc6)) (q (w 0x141ee80150022 0x4e5e580f88023 0x200c1ae83f3019a 0x53c007887f1042) (w 0x400940198022 0x1f741018ad101aa 0x1f8c1ae860d0b06 0x1f6c3e787c50f8e))))))) (q (q (q (q (q (w 0x2400280110032 0x36940584001800e 0x94c14682830f56 0xec5b7837905da) (w 0xd2c722810901f6 0x96c078800d015a 0x3dc081815f03c2 0x540c6866d008a)) (q (w 0x243ef83ac8013 0x3c055814501f2 0x1b2404840098cea 0x343c0f887e6801b) (w 0x3407c8b6f08f6 0xde41b98293051e 0x2ac081815f0646 0x5340e782388023))) (q (q (w 0x19d400780090022 0x1ac40140098156 0x157c46f85090a46 0x3e406a853b14ea) (w 0x3c46b81090286 0x53c12d8821001a 0x11407b810302be 0x38a006c0050cda)) (q (w 0x2400687e30d9a 0x284a000c0070002 0xa004c01b006a 0x14003807b01b2) (w 0x21d401c88cc801b 0x1c0008009001a 0x15f41d5842e8013 0x2a3c4a981fb1036)))) (q (q (q (w 0x2064050806d005e 0xc1108dfb0266 0x2fc1ee84f70cda 0x1c516807b02ae) (w 0xe0c0ae400d800a 0x4cc23d800c801f 0x2400780030442 0x400383dd09ee)) (q (w 0x392c001400d800a 0x28bc047400f800a 0x3c082804b015e 0xc25e80450296) (w 0x38403a4003800a 0x25244eb88b6801f 0x233440b86cd020a 0x34007807b0006))) (q (q (w 0x600380010012 0x53401b80570f6d 0x1752001c01b02aa 0xc7402187a50236) (w 0x77400b8a5509c6 0x32ac28e8511004a 0x127c52882a9009a 0x14368800301aa)) (q (w 0x1f9c4798b408007 0x29243d840098386 0x70c004804715ba 0x3fc01b801d009e) (w 0x2ac062400982b6 0x3e400487cf0f8e 0x261ee800302b6 0xa541ae83751005))))) (q (q (q (q (w 0x23ac3e088210386 0x44c00e804f10fe 0x40407f8107006e 0x18345ba87dc801b) (w 0x343ed87cf0fc6 0x1c1ee80030012 0x13a001c0050002 0x740a081950ace)) (q (w 0x40407f8103011a 0x1142004c6d1008a 0x29c58e81110936 0xec45688069151e) (w 0x25743ef80ab0afe 0x36002814d0fb6 0xa340cd89af044d 0x7ec10780730042))) (q (q (w 0x194c34a853313fa 0x2ff46a486c1002e 0xfec36880450c12 0x345e687c6801f) (w 0x2940a6800f0fba 0x3ac07c80090fc6 0x1c1ee800301a2 0x4340c740038002)) (q (w 0x1c03d814b07ba 0x6ba004c0010006 0x22ec2bf85e1151e 0x5640ab80bf192a) (w 0x1ec02e8bd502fe 0x1fda006c005000e 0x23fc1aa800b1796 0x18da005c01b0d82)))) (q (q (q (w 0x12ec21f8d490e86 0x2c2b38179121e 0x7430486d1009e 0x6c5e6800d17fa) (w 0xc03d815901b6 0x240688199000e 0x2062005c10b0002 0x14099881b04ce)) (q (w 0x164ec807b192a 0x369c1bb828f02d5 0x20741aa895d1796 0x142d4800f0266) (w 0xf7464a800b13b2 0x1c001807b0296 0x16000800905ae 0x2b3c14c84e3059d))) (q (w 0x69402682f30392 0x2e07586d1050e 0x2c46080eb1c95 0x52c1ee80eb000a) (w 0x2400080070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h16 h20 h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h120 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u20 Z944 20),(R u37 Z1873 37),Z2797⟩,⟨⟨Z174,Z4063,Z174,Z174⟩,(R u85 Z1166 85),(R u120 Z2045 120),(R (R Z3102 u108 108) u122 122)⟩,⟨Z499,(R (R Z1442 u84 84) u96 96),Z2333,Z3417⟩,⟨Z654,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3747⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z1001 20),(R u101 Z1898 101),(R u120 Z2890 120)⟩,⟨⟨Z332,Z4098,Z332,Z332⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,(R u85 Z1493 85),(R u106 Z2368 106),Z3503⟩,⟨Z705,Z1754,(R Z2589 u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,(R u127 Z3261 127)⟩,⟨Z554,Z1532,Z2400,Z3610⟩,⟨Z814,Z1791,Z2645,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3321⟩,⟨Z597,Z1565,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3666⟩,⟨Z883,Z1822,(R u101 (R u85 Z2736 85) 101),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3962 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z956,(R u37 Z1878 37),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z182,Z4084,Z182,Z182⟩,(R u85 Z1171 85),(R u120 Z2049 120),(R u57 Z3112 57)⟩,⟨(R u106 Z503 106),(R u21 Z1449 21),Z2345,Z3424⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),Z2548,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3985,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u120 Z2898 120)⟩,⟨⟨Z359,Z4105,Z359,Z359⟩,Z1256,(R u121 Z2109 121),Z3204⟩,⟨Z528,(R u32 Z1504 32),(R u106 Z2372 106),Z3519⟩,⟨Z718,Z1761,Z2594,Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1326,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 (R u120 Z3292 120) 127)⟩,⟨(R Z564 u79 79),Z1544,Z2409,Z3635⟩,⟨(R (R Z824 u79 79) u96 96),Z1799,(R u120 Z2678 120),Z3920⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4047,(R u20 Z149 20),(R u20 Z149 20)⟩,Z1129,Z2009,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z476,Z4159,Z476,Z476⟩,Z1384,(R u101 Z2304 101),Z3326⟩,⟨(R Z613 u108 108),(R u127 Z1597 127),Z2470,Z3690⟩,⟨(R u20 Z898 20),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2753,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3968 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u37 Z1885 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R Z270 u5 5),Z4088,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1190 32),Z2055,(R u121 Z3138 121)⟩,⟨Z512,(R Z1470 u157 157),(R u106 Z2356 106),Z3446⟩,⟨Z690,Z1728,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u120 Z2906 120)⟩,⟨⟨Z400,Z4109,Z400,Z400⟩,(R u121 Z1274 121),(R u106 Z2161 106),(R Z3209 u122 122)⟩,⟨Z532,(R u32 Z1512 32),Z2379,Z3525⟩,⟨Z723,Z1773,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1338 u122 122),(R Z2218 u108 108),(R u127 (R u120 Z3298 120) 127)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R Z1548 u96 96),(R u127 Z2416 127),Z3642⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u120 Z2685 120),Z3926⟩⟩,⟨⟨⟨Z156,Z4053,Z156,Z156⟩,(R u21 Z1133 21),Z2022,(R u121 Z3040 121)⟩,⟨Z486,Z1391,(R u101 Z2313 101),Z3372⟩,⟨(R Z617 u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2482 u108 108),Z3696⟩,⟨Z908,Z1851,(R Z2777 u56 56),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3973 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z985 u84 84),(R u101 Z1891 101),Z2851⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1224 120),(R u57 Z2076 57),Z3166⟩,⟨Z517,(R u85 Z1482 85),(R u106 Z2362 106),Z3496⟩,⟨(R (R Z695 u16 16) u142 142),Z1750,Z2571,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R u120 Z2910 120)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1294,(R (R u106 Z2168 106) u122 122),(R u127 Z3257 127)⟩,⟨Z542,(R u32 Z1516 32),Z2387,Z3598⟩,⟨(R (R Z746 u16 16) u143 143),Z1784,Z2630,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,Z1358,Z2222,(R u120 Z3307 120)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u32 Z1556 32),Z2435,Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),Z1814,(R u37 (R u21 Z2710 21) 37),Z3931⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4058,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1154 u151 151),(R Z2035 u56 56),Z3096⟩,⟨(R u106 Z492 106),Z1424,(R u101 Z2322 101),Z3388⟩,⟨(R Z643 u5 5),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2486 u108 108),Z3742⟩,⟨(R Z932 u84 84),(R Z1866 u108 108),(R u120 Z2793 120),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z945 20),(R u37 Z1874 37),Z2804⟩,⟨⟨Z176,Z4079,Z176,Z176⟩,(R u85 Z1167 85),Z2046,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u106 Z500 106),(R (R Z1445 u84 84) u96 96),Z2339,Z3418⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 (R u1 Z1678 1) 37),Z2537,Z3750⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3979 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u120 Z2891 120)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,Z1500,Z2369,Z3505⟩,⟨Z707,(R u106 Z1755 106),(R Z2591 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3262 127)⟩,⟨Z558,Z1533,(R Z2403 u63 63),Z3613⟩,⟨Z816,Z1796,Z2646,Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u121 Z3027 121)⟩,⟨⟨Z470,Z4156,Z470,Z470⟩,Z1368,(R u37 Z2287 37),Z3322⟩,⟨Z599,Z1570,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨(R u20 Z894 20),Z1825,(R u101 (R u85 Z2742 85) 101),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3964 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z962,(R u37 Z1879 37),(R u120 Z2838 120)⟩,⟨⟨Z185,Z4085,Z185,Z185⟩,Z1180,(R u120 Z2051 120),(R Z3129 u63 63)⟩,⟨(R u106 Z504 106),(R u21 Z1452 21),Z2349,Z3425⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),Z2551,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3986,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u120 Z2899 120)⟩,⟨⟨Z369,Z4106,Z369,Z369⟩,(R u121 Z1265 121),(R u106 Z2148 106),(R Z3205 u122 122)⟩,⟨Z529,Z1507,(R u106 Z2373 106),Z3521⟩,⟨Z719,Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R (R Z2196 u59 59) u171 171),(R u127 Z3293 127)⟩,⟨Z565,Z1545,(R u127 Z2411 127),Z3637⟩,⟨(R (R Z826 u79 79) u96 96),Z1800,(R u120 Z2679 120),Z3921⟩⟩,⟨⟨⟨Z150,Z4048,Z150,Z150⟩,(R u21 Z1130 21),Z2011,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R Z481 u42 42),Z4165,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1388,(R u101 Z2307 101),Z3327⟩,⟨(R Z614 u108 108),(R (R Z1600 u79 79) u96 96),Z2475,Z3691⟩,⟨(R u20 Z899 20),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2770,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3969 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120)⟩,⟨⟨Z284,Z4089,Z284,Z284⟩,(R u32 (R u20 Z1193 20) 32),(R u120 Z2056 120),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z513,(R u85 Z1475 85),Z2358,Z3447⟩,⟨Z691,(R Z1734 u42 42),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1057 21),(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨⟨Z401,Z4111,Z401,Z401⟩,(R u121 Z1277 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨Z533,(R u32 Z1513 32),Z2382,Z3555⟩,⟨Z740,Z1774,Z2623,Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1339 u122 122),(R Z2219 u108 108),(R u120 Z3301 120)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R Z1550 u96 96),(R u127 Z2420 127),Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u120 Z2690 120),Z3927⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4055,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1140 21),Z2026,(R u121 Z3041 121)⟩,⟨Z488,Z1392,(R u101 Z2316 101),Z3378⟩,⟨Z618,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R Z2483 u108 108),Z3697⟩,⟨Z927,Z1854,(R u120 Z2790 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z990 20),(R u101 Z1894 101),(R u120 Z2886 120)⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1229 u84 84) u96 96),(R u57 Z2080 57),Z3178⟩,⟨Z518,(R u85 Z1484 85),Z2365,Z3498⟩,⟨Z698,Z1751,Z2579,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R u120 Z2911 120)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,Z1296,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u127 Z3258 127)⟩,⟨Z546,Z1518,Z2389,Z3602⟩,⟨(R (R Z747 u16 16) u143 143),Z1785,Z2641,Z3910⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3317⟩,⟨Z592,(R u32 Z1558 32),Z2437,Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,(R u37 (R u21 Z2716 21) 37),Z3932⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4059,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1156 85),Z2042,(R (R Z3099 u108 108) u122 122)⟩,⟨(R u106 Z495 106),Z1430,Z2325,Z3412⟩,⟨(R Z644 u5 5),Z1659,(R Z2487 u108 108),Z3743⟩,⟨Z936,(R Z1868 u108 108),(R u120 Z2794 120),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z946 20),(R u37 Z1875 37),Z2806⟩,⟨⟨Z178,Z4080,Z178,Z178⟩,(R u85 Z1168 85),(R u120 Z2047 120),Z3105⟩,⟨(R u106 Z501 106),(R (R Z1446 u84 84) u96 96),Z2343,Z3420⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),Z2541,Z3752⟩⟩,⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R u120 Z2896 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4100,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3194⟩,⟨Z524,(R u32 Z1501 32),Z2370,Z3506⟩,⟨Z708,(R u106 Z1756 106),(R Z2592 u122 122),Z3870⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u85 Z1073 85),Z1957,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),Z4133,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3263 127)⟩,⟨(R Z559 u79 79),Z1536,(R Z2406 u63 63),Z3632⟩,⟨Z818,Z1797,(R u120 Z2674 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z3028 121)⟩,⟨⟨Z471,Z4157,Z471,Z471⟩,Z1372,(R u37 Z2290 37),Z3323⟩,⟨Z603,(R Z1579 u63 63),Z2463,Z3670⟩,⟨(R u20 Z896 20),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3965 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,Z979,(R u37 Z1880 37),(R u120 Z2839 120)⟩,⟨⟨(R Z191 u84 84),Z4086,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1182,Z2052,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u106 Z505 106),(R u21 Z1455 21),(R Z2351 u42 42),Z3427⟩,⟨Z671,Z1712,Z2560,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u120 Z2903 120)⟩,⟨⟨Z372,Z4107,Z372,Z372⟩,(R u121 Z1268 121),(R u106 Z2150 106),(R Z3206 u122 122)⟩,⟨Z530,Z1510,(R u106 Z2374 106),Z3522⟩,⟨Z720,Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1336 u122 122),Z2209,(R u127 (R u120 Z3295 120) 127)⟩,⟨Z567,Z1546,Z2413,Z3639⟩,⟨(R (R Z827 u79 79) u96 96),Z1801,Z2681,Z3923⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4051,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1131 21),Z2016,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R Z483 u42 42),Z1389,(R u101 Z2310 101),Z3328⟩,⟨(R Z615 u108 108),(R u32 Z1608 32),Z2476,Z3692⟩,⟨Z901,Z1847,Z2771,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3971 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z983 u84 84),(R u101 Z1889 101),(R u127 Z2849 127)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,(R u32 (R u20 Z1199 20) 32),(R u120 Z2057 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z515,(R u85 Z1478 85),Z2359,Z3488⟩,⟨(R (R Z692 u16 16) u142 142),(R Z1737 u42 42),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨⟨Z402,Z4112,Z402,Z402⟩,Z1282,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u127 Z3247 127)⟩,⟨Z538,(R u32 Z1514 32),Z2383,Z3557⟩,⟨Z743,Z1775,Z2626,Z3906⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1340 u122 122),(R Z2220 u108 108),Z3302⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1553,(R u127 Z2425 127),Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R Z2697 u84 84),Z3928⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4056,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 Z1142 21),Z2029,Z3052⟩,⟨(R u106 Z489 106),Z1393,(R u101 Z2317 101),Z3380⟩,⟨Z621,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R Z2484 u108 108),Z3699⟩,⟨Z929,Z1860,(R u120 Z2791 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3975 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z992 20),(R u101 Z1895 101),(R u120 Z2887 120)⟩,⟨⟨Z305,Z4094,Z305,Z305⟩,Z1235,(R Z2086 u42 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z519,(R u85 Z1487 85),(R u106 Z2366 106),Z3500⟩,⟨Z700,(R u106 Z1752 106),Z2583,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1305,Z2170,(R u127 Z3259 127)⟩,⟨Z547,Z1519,Z2391,Z3603⟩,⟨(R (R Z748 u16 16) u143 143),Z1787,Z2642,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3318⟩,⟨Z593,(R u32 Z1559 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,(R u37 (R u21 Z2719 21) 37),Z3933⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,(R u85 Z1157 85),(R u120 Z2043 120),(R Z3100 u122 122)⟩,⟨Z496,Z1436,Z2329,Z3413⟩,⟨Z650,(R u37 (R u1 Z1666 1) 37),Z2488,Z3745⟩,⟨(R u20 Z941 20),(R Z1869 u108 108),(R u120 Z2795 120),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3961 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,Z954,(R u37 Z1876 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z180,Z4083,Z180,Z180⟩,(R u85 Z1170 85),Z2048,(R u57 Z3111 57)⟩,⟨Z502,Z1447,Z2344,Z3422⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),Z2547,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),Z1905,(R u120 Z2897 120)⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3200⟩,⟨Z525,(R u32 Z1503 32),Z2371,Z3517⟩,⟨Z713,(R u106 Z1758 106),(R Z2593 u122 122),Z3895⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1317,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3291 127)⟩,⟨(R Z560 u79 79),Z1543,(R Z2408 u63 63),Z3633⟩,⟨Z821,Z1798,Z2676,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1128,(R u101 Z2000 101),(R u121 Z3029 121)⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,Z1373,(R u37 Z2291 37),Z3325⟩,⟨Z612,(R u127 Z1592 127),Z2465,Z3689⟩,⟨(R u20 Z897 20),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3967 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u37 Z1882 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z247,Z4087,Z247,Z247⟩,(R u32 (R u20 Z1187 20) 32),(R u120 Z2054 120),(R u121 Z3137 121)⟩,⟨Z506,(R u21 Z1458 21),(R Z2354 u42 42),Z3428⟩,⟨Z681,Z1724,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1049 21),(R u37 Z1909 37),(R u120 Z2904 120)⟩,⟨⟨Z396,Z4108,Z396,Z396⟩,(R u121 Z1271 121),(R u106 Z2152 106),(R Z3207 u122 122)⟩,⟨Z531,(R u32 Z1511 32),Z2375,Z3524⟩,⟨Z722,Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u37 Z1962 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z441 65),Z4139,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1337 u122 122),(R Z2217 u108 108),(R u127 Z3296 127)⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R Z1547 u96 96),(R u127 Z2414 127),Z3641⟩,⟨Z830,Z1808,(R u120 Z2684 120),Z3924⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4052,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1132 21),Z2020,(R u121 Z3039 121)⟩,⟨(R Z484 u42 42),Z1390,(R u101 Z2311 101),Z3352⟩,⟨(R Z616 u108 108),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2477,Z3694⟩,⟨Z903,Z1848,(R Z2776 u56 56),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3972 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z984 u84 84),(R u101 Z1890 101),(R u127 Z2850 127)⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,(R u120 Z1218 120),Z2064,Z3158⟩,⟨Z516,(R u85 Z1481 85),(R u106 Z2361 106),Z3495⟩,⟨(R (R Z693 u16 16) u142 142),(R u106 Z1749 106),Z2568,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u120 Z2909 120)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1288,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u127 Z3252 127)⟩,⟨Z541,(R u32 Z1515 32),Z2386,Z3560⟩,⟨(R (R Z745 u16 16) u143 143),Z1782,Z2627,Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R Z2221 u108 108),(R u120 Z3304 120)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u32 Z1554 32),(R Z2430 u79 79),Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,Z2700,Z3930⟩⟩,⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R u21 Z1144 21),(R Z2034 u56 56),Z3087⟩,⟨Z491,Z1423,(R u101 Z2320 101),Z3384⟩,⟨Z622,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2485,Z3703⟩,⟨(R Z930 u84 84),(R Z1865 u108 108),(R u120 Z2792 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3976 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z995 20),(R u101 Z1896 101),(R u120 Z2888 120)⟩,⟨⟨(R Z323 u5 5),Z4097,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,(R u85 Z1490 85),(R u106 Z2367 106),Z3501⟩,⟨Z701,(R u106 Z1753 106),(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2185,(R u127 Z3260 127)⟩,⟨Z548,Z1525,Z2395,Z3608⟩,⟨(R (R Z749 u16 16) u143 143),Z1788,Z2644,Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z462,Z4151,Z462,Z462⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3319⟩,⟨Z596,(R u32 Z1561 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),Z1819,(R u37 (R u21 Z2720 21) 37),Z3934⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,(R u85 Z1158 85),Z2044,(R (R Z3101 u108 108) u122 122)⟩,⟨(R u106 Z498 106),(R (R Z1441 u84 84) u96 96),Z2332,Z3415⟩,⟨Z651,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3746⟩,⟨(R u20 Z943 20),(R Z1870 u108 108),Z2796,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
