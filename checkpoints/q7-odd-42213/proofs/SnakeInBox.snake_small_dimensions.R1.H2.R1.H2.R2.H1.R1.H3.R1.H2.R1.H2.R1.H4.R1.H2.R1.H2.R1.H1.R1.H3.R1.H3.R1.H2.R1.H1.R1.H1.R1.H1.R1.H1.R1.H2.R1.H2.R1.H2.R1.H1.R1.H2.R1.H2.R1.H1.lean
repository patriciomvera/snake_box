import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2610125 : Store4 := (node (node (node (node (node (lf 57349) (lf 34088551858214) (lf 17114603743) (lf 3309933)) (node (lf 14161240211) (lf 17114325175) (lf 132506789404841) (lf 138553498501216)) (node (lf 12148088997) (lf 1712209) (lf 67076786634802) (lf 12148088997)) (node (lf 1433647) (lf 123709622509781) (lf 141304359002361) (lf 1433647))) (node (node (lf 11074084997) (lf 855784546461073558) (lf 141302345474265) (lf 117659019165736)) (node (lf 117110136283269) (lf 56630687948871) (lf 16980484301) (lf 117110136283269)) (node (lf 100616656707719) (lf 5704933395) (lf 8389615707) (lf 100616656707719)) (node (lf 8781505959783715618958) (lf 16846135515) (lf 3227907) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 12550824091) (lf 15906414757) (lf 139650057355316)) (node (lf 14429642887) (lf 1679437) (lf 140203907735727) (lf 14429642887)) (node (lf 468400752277372936) (lf 119311307530437) (lf 141304224768237) (lf 468400752277372936)) (node (lf 1080961229026328744) (lf 8389402717) (lf 3162407) (lf 1080961229026328744))) (node (node (lf 113809185431687) (lf 139100906021045) (lf 127008828350631) (lf 2080894)) (node (lf 10805764239) (lf 8707854109071898083468) (lf 132507192107217) (lf 10805764239)) (node (lf 1417261) (lf 51682885648406) (lf 69827176546366) (lf 1417261)) (node (lf 32988906012708) (lf 69825498701915) (lf 3293509) (lf 32988906012708)))) (node (node (node (lf 1204357) (lf 105015777091763) (lf 140202699579599) (lf 3342703)) (node (lf 3556941843) (lf 4161241136) (lf 16712016041) (lf 138553901154406)) (node (lf 12148056197) (lf 53331750395921) (lf 1859795) (lf 12148056197)) (node (lf 4228243495) (lf 123159866687700) (lf 141304358969569) (lf 4228243495))) (node (node (lf 13221601413) (lf 136901614280873) (lf 141302345441489) (lf 136350717116456)) (node (lf 3691175955) (lf 127008023109831) (lf 1957999) (lf 3691175955)) (node (lf 127005875364007) (lf 14698586323) (lf 17114833147) (lf 127005875364007)) (node (lf 7583703087) (lf 14698569883) (lf 3326211) (lf 7583703087))) (node (node (lf 13355901063) (lf 4094124085) (lf 129757540286628) (lf 123157516910646)) (node (lf 180244) (lf 6241755205) (lf 131407143362735) (lf 180244)) (node (lf 101716705222823) (lf 121510599237781) (lf 141304224653533) (lf 101716705222823)) (node (lf 3691421747) (lf 123709890978005) (lf 3195179) (lf 3691421747))) (node (node (lf 26939175837705) (lf 1564735) (lf 1044962122311188646) (lf 136353669906516)) (node (lf 999903581619536014) (lf 7449747535) (lf 9445818464107210014928) (lf 999903581619536014)) (node (lf 7315267629) (lf 119311441748167) (lf 141304358985951) (lf 7315267629)) (node (lf 101716973740197) (lf 69825364451415) (lf 3293511) (lf 101716973740197)))) (node (node (node (lf 872488965) (lf 105015777091735) (lf 9371954918371161194702) (lf 92368640737296)) (node (lf 434197) (lf 491568) (lf 62129722466349) (lf 139654083887216)) (node (lf 56628540153895) (lf 123709085573265) (lf 2039929) (lf 56628540153895)) (node (lf 12819243183) (lf 1794139) (lf 141304224686305) (lf 12819243183))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 8302034753247350751392) (lf 1474612)) (node (lf 5838921751) (lf 117661570228358) (lf 69826572574799) (lf 5838921751)) (node (lf 1035923583082487942) (lf 14698569875) (lf 17114816699) (lf 1035923583082487942)) (node (lf 3288670225) (lf 68725987057755) (lf 3178765) (lf 3288670225))) (node (node (lf 1140924421) (lf 4094074925) (lf 61029808136231) (lf 139650191573046)) (node (lf 1270064576834265106) (lf 14027432133) (lf 62129856946257) (lf 1270064576834265106)) (node (lf 8560118009301034123400) (lf 990910679573217428) (lf 1153060609606910172) (lf 8560118009301034123400)) (node (lf 3691405331) (lf 139103322218709) (lf 3326251) (lf 3691405331))) (node (node (lf 7674638247921714299016) (lf 8523341879) (lf 66528037642343) (lf 126458199326806)) (node (lf 1351717) (lf 14027448519) (lf 9445818464106941382832) (lf 1351717)) (node (lf 11879686309) (lf 122609976631495) (lf 140204578824415) (lf 11879686309)) (node (lf 101716973625493) (lf 12913288357382577635406) (lf 3244363) (lf 101716973625493)))) (node (node (node (lf 2483200005) (lf 855785096552530086) (lf 6510329936) (lf 131951059927056)) (node (lf 5704687637) (lf 13758931077) (lf 16175177933) (lf 5704687637)) (node (lf 10846928735012546469894) (lf 1080978823360118928) (lf 140754200232120) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 6376087635) (lf 1157563659344281824) (lf 11745419407))) (node (node (lf 2617434119) (lf 16845873339) (lf 1892579) (lf 126455917625396)) (node (lf 12282159251) (lf 1695949) (lf 140203907735783) (lf 12282159251)) (node (lf 26940786647049) (lf 50583239802948) (lf 68727664902236) (lf 26940786647049)) (node (lf 97318524493969) (lf 53332555767885) (lf 3244315) (lf 97318524493969))) (node (node (lf 92368171745412) (lf 8389107757) (lf 495453140528185382) (lf 1884262)) (node (lf 50579279872012) (lf 15906480325) (lf 508967238280806448) (lf 50579279872012)) (node (lf 1433773) (lf 1761367) (lf 1153060608667254972) (lf 1433773)) (node (lf 12550856883) (lf 1135030266232520908) (lf 3326271) (lf 12550856883))) (node (node (lf 12013707411) (lf 140200551866551) (lf 16175145191) (lf 139652339056726)) (node (lf 1315079681447600132) (lf 16040714439) (lf 1007667) (lf 1315079681447600132)) (node (lf 11611185293) (lf 999917878962176150) (lf 1153061709118554302) (lf 11611185293)) (node (lf 828761849185206420) (lf 140202833862871) (lf 3293521) (lf 828761849185206420))))) (node (node (node (node (lf 155655) (lf 34088551858198) (lf 140202699612375) (lf 3342701)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 136904835915945) (lf 139653010145376)) (node (lf 11342749829) (lf 62128917192783) (lf 2056419) (lf 11342749829)) (node (lf 3288719399) (lf 136903762043093) (lf 141304359002353) (lf 3288719399))) (node (node (lf 13221568645) (lf 101717107974313) (lf 123709890961569) (lf 123156577386536)) (node (lf 98966046916740) (lf 56630687883271) (lf 16980484269) (lf 98966046916740)) (node (lf 127005875314855) (lf 6107619411) (lf 8389615675) (lf 127005875314855)) (node (lf 1450033) (lf 14832853147) (lf 3252619) (lf 1450033))) (node (node (lf 11208351879) (lf 16845856923) (lf 129757943185604) (lf 1490998)) (node (lf 14429905047) (lf 5436448837) (lf 132507191861423) (lf 14429905047)) (node (lf 468400752277356552) (lf 121510330785989) (lf 141304224768221) (lf 468400752277356552)) (node (lf 1080961229026295952) (lf 68725718556749) (lf 3211559) (lf 1080961229026295952))) (node (node (lf 11745239183) (lf 139100905971885) (lf 131407143297191) (lf 117661971955796)) (node (lf 14966595727) (lf 1695823) (lf 132507192107185) (lf 14966595727)) (node (lf 3288703013) (lf 47834259308566) (lf 69827176415294) (lf 3288703013)) (node (lf 32988906012692) (lf 53332690001999) (lf 3342661) (lf 32988906012692)))) (node (node (node (lf 1204359) (lf 101717107957927) (lf 14967038159) (lf 3252619)) (node (lf 5704425491) (lf 4161241136) (lf 136905372803241) (lf 139653412798566)) (node (lf 810742502202318980) (lf 62128917192721) (lf 1859763) (lf 810742502202318980)) (node (lf 7449468967) (lf 136354006221012) (lf 141304358904033) (lf 7449468967))) (node (node (lf 11074183301) (lf 101717040857256) (lf 123709622460577) (lf 138549740404776)) (node (lf 5838659603) (lf 118211393151111) (lf 69826572574823) (lf 5838659603)) (node (lf 127005338427527) (lf 14295916691) (lf 16980599003) (lf 127005338427527)) (node (lf 3288703017) (lf 16846119067) (lf 3350935) (lf 3288703017))) (node (node (lf 13356032135) (lf 499771) (lf 129757942939812) (lf 126456051843126)) (node (lf 1476558856) (lf 7315497029) (lf 1080995317645164718) (lf 1476558856)) (node (lf 8560118009301034123428) (lf 119311307415701) (lf 141304224653501) (lf 8560118009301034123428)) (node (lf 3959857203) (lf 139103322218715) (lf 3244331) (lf 3959857203))) (node (node (lf 44533509398537) (lf 4228341815) (lf 1071984270166769830) (lf 138552693194836)) (node (lf 999903581216882830) (lf 6375989319) (lf 9445818464107210014896) (lf 999903581216882830)) (node (lf 4094009381) (lf 119311441748119) (lf 141304358985919) (lf 4094009381)) (node (lf 101716973740181) (lf 69825364418639) (lf 3342663) (lf 101716973740181)))) (node (node (node (lf 1409359877) (lf 101717107859607) (lf 1843297) (lf 100065222246416)) (node (lf 696341) (lf 1613893) (lf 1639371844329504812) (lf 138555109113976)) (node (lf 56627600613383) (lf 132506252353741) (lf 141303956054201) (lf 56627600613383)) (node (lf 11879702671) (lf 6376104027) (lf 141303956250849) (lf 11879702671))) (node (node (lf 1543577607) (lf 4228358203) (lf 9445746397716005191840) (lf 116560312827956)) (node (lf 47832446984211) (lf 126457663250566) (lf 69826572574767) (lf 47832446984211)) (node (lf 1035927981531652230) (lf 981902380739747986) (lf 16846119099) (lf 1035927981531652230)) (node (lf 7583703081) (lf 6510321755) (lf 3244301) (lf 7583703081))) (node (node (lf 2751537157) (lf 499765) (lf 495453140528414790) (lf 1736788)) (node (lf 12550627475) (lf 14832771277) (lf 62129856716849) (lf 12550627475)) (node (lf 8560118009301034107016) (lf 972894631594852500) (lf 1153060609606910140) (lf 8560118009301034107016)) (node (lf 12282405043) (lf 139103322218701) (lf 3178801) (lf 12282405043))) (node (node (lf 7674638256168252833928) (lf 8523341871) (lf 62129454243881) (lf 131955757547606)) (node (lf 29140078370853) (lf 14966989007) (lf 9445818463007429755056) (lf 29140078370853)) (node (lf 12685025453) (lf 118211661586583) (lf 140204578824383) (lf 12685025453)) (node (lf 103915996881045) (lf 123710025195735) (lf 3293515) (lf 103915996881045)))) (node (node (node (lf 4630683653) (lf 855785096552530070) (lf 6510313552) (lf 100066832859176)) (node (lf 3556941829) (lf 14295801989) (lf 16175177901) (lf 3556941829)) (node (lf 10847144907794660253702) (lf 1728595) (lf 136904768684216) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 6376087579) (lf 3162371) (lf 16040452263))) (node (node (lf 4764917767) (lf 12819325107) (lf 15906709701) (lf 131953475846196)) (node (lf 14429642899) (lf 1794253) (lf 132507192058063) (lf 14429642899)) (node (lf 216195324652584968) (lf 50583239802900) (lf 68727664902204) (lf 216195324652584968)) (node (lf 132503030849705) (lf 68725987057749) (lf 3178789) (lf 132503030849705))) (node (node (lf 9887797121270329483268) (lf 1024061) (lf 131407277777095) (lf 1966192)) (node (lf 50581561622548) (lf 13758931085) (lf 508967238012370992) (lf 50581561622548)) (node (lf 1532077) (lf 47834326425623) (lf 2089087) (lf 1532077)) (node (lf 12282388627) (lf 1135028616763703500) (lf 3350935) (lf 12282388627))) (node (node (lf 14161191059) (lf 17114325179) (lf 16712016103) (lf 126458870415456)) (node (lf 99517413531813) (lf 13893165199) (lf 811091) (lf 99517413531813)) (node (lf 15906218149) (lf 972895731106496662) (lf 1153061709118423230) (lf 15906218149)) (node (lf 846776247694688404) (lf 15101321431) (lf 3211615) (lf 846776247694688404))))) (node (node (node (node (lf 141838207991812) (lf 30239925518358) (lf 14967070935) (lf 3211631)) (node (lf 1220629) (lf 1144019321196298414) (lf 16712081641) (lf 131956831289446)) (node (lf 12148121765) (lf 53331750412305) (lf 2056403) (lf 12148121765)) (node (lf 4228259887) (lf 136904298930391) (lf 141304359002337) (lf 4228259887))) (node (node (lf 10000375941) (lf 136901614297269) (lf 141302345474257) (lf 126455112319016)) (node (lf 116558232961156) (lf 1468220762757849094) (lf 15906480301) (lf 116558232961156)) (node (lf 127004935774343) (lf 5839151123) (lf 8523833435) (lf 127004935774343)) (node (lf 3288719401) (lf 14967070931) (lf 3260675) (lf 3288719401))) (node (node (lf 13355835527) (lf 9224227824150620029082) (lf 129757943185572) (lf 116560447045686)) (node (lf 118209782145159) (lf 6241787981) (lf 140203773452495) (lf 118209782145159)) (node (lf 97318121824421) (lf 117112149942421) (lf 139105067180253) (lf 97318121824421)) (node (lf 1080961228892078224) (lf 6241820749) (lf 3227943) (lf 1080961228892078224))) (node (node (lf 13892722831) (lf 103916332548268) (lf 1071984270166999238) (lf 123159530176596)) (node (lf 999887088542466190) (lf 5436465223) (lf 141303419347153) (lf 999887088542466190)) (node (lf 4094042157) (lf 51682885550102) (lf 69826371108926) (lf 4094042157)) (node (lf 29140413874196) (lf 69825498701911) (lf 3211591) (lf 29140413874196)))) (node (node (node (lf 9798992004) (lf 101717107957911) (lf 17114587351) (lf 3187075)) (node (lf 3556941843) (lf 507964) (lf 1941613) (lf 136355548954736)) (node (lf 1368103) (lf 12396716465226540220432) (lf 1728691) (lf 1368103)) (node (lf 7449600047) (lf 136354476007638) (lf 141304224751857) (lf 7449600047))) (node (node (lf 13221666949) (lf 136351858475176) (lf 141302345441441) (lf 139649252048936)) (node (lf 3691175943) (lf 127007486173319) (lf 62129856897103) (lf 3691175943)) (node (lf 127005875298439) (lf 14698602707) (lf 16980598971) (lf 127005875298439)) (node (lf 3288702993) (lf 1810525) (lf 3178761) (lf 3288702993))) (node (node (lf 1122313) (lf 8389107771) (lf 1892455) (lf 131953610063926)) (node (lf 180232) (lf 7315628109) (lf 1144046262788145326) (lf 180232)) (node (lf 8560081976655523119240) (lf 121510330671253) (lf 141304224522429) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 139103053766869) (lf 3260715) (lf 3557187603))) (node (node (lf 6493974569610265067656) (lf 8523341883) (lf 1071983720075411622) (lf 139652204838996)) (node (lf 15100813457) (lf 7449731143) (lf 8892402629997261095088) (lf 15100813457)) (node (lf 3020201997) (lf 122610110881991) (lf 141304358887647) (lf 3020201997)) (node (lf 103916265447589) (lf 12913153249393756520526) (lf 3162443) (lf 103916265447589)))) (node (node (node (lf 2483101701) (lf 105015642841255) (lf 53332690051153) (lf 1179664)) (node (lf 3556941829) (lf 178125984538628) (lf 1639378441399271468) (lf 139654620758136)) (node (lf 56628540203047) (lf 132506252353681) (lf 140754200363224) (lf 56628540203047)) (node (lf 16040468655) (lf 6241869907) (lf 1157564759124345056) (lf 16040468655))) (node (node (lf 2617319431) (lf 4228341787) (lf 9445746397716005126304) (lf 117659824472116)) (node (lf 47832446984199) (lf 745549) (lf 69826438291535) (lf 47832446984199)) (node (lf 1384489) (lf 1744981) (lf 1144052860663316666) (lf 1384489)) (node (lf 7583703057) (lf 68725718605909) (lf 3293453) (lf 7583703057))) (node (node (lf 2751602697) (lf 8389107765) (lf 495453140528414758) (lf 1753174)) (node (lf 119859250946194) (lf 15906513101) (lf 508967238281003088) (lf 119859250946194)) (node (lf 385069) (lf 990909030104334484) (lf 1153060609606779068) (lf 385069)) (node (lf 12550840499) (lf 139103053717709) (lf 3244337) (lf 12550840499))) (node (node (lf 10134659219) (lf 11732696719070832541742) (lf 66527500754985) (lf 136353804124246)) (node (lf 29139809902597) (lf 16040730831) (lf 1007715) (lf 29139809902597)) (node (lf 15906250925) (lf 122609976533143) (lf 140203773386943) (lf 15906250925)) (node (lf 846777897163571364) (lf 140202833862875) (lf 3342667) (lf 846777897163571364)))) (node (node (node (lf 4630814725) (lf 828762948696850582) (lf 141302345490649) (lf 1376296)) (node (lf 5704687637) (lf 116561924366468) (lf 139104396091597) (lf 5704687637)) (node (lf 100617059377319) (lf 5839167571) (lf 2056315) (lf 100617059377319)) (node (lf 16040583343) (lf 14967087323) (lf 3187075) (lf 16040583343))) (node (node (lf 4765048839) (lf 12819325083) (lf 15906709669) (lf 136351522422836)) (node (lf 118209782145171) (lf 1794255) (lf 132507192058031) (lf 118209782145171)) (node (lf 468400752277372964) (lf 46734747664404) (lf 68727664771132) (lf 468400752277372964)) (node (lf 132503030833321) (lf 6510321749) (lf 3227941) (lf 132503030833321))) (node (node (lf 112161729912964) (lf 4094074925) (lf 131407277777063) (lf 2031736)) (node (lf 50581561622540) (lf 15906611405) (lf 508966138500743216) (lf 50581561622540)) (node (lf 1532079) (lf 52232641372183) (lf 69826438225983) (lf 1532079)) (node (lf 12550824083) (lf 1826911) (lf 3178821) (lf 12550824083))) (node (node (lf 12013723795) (lf 12819292335) (lf 15638257833) (lf 131956428636256)) (node (lf 11611218085) (lf 16040845519) (lf 811059) (lf 11611218085)) (node (lf 12684992653) (lf 999917878962077846) (lf 1153061708313116862) (lf 12684992653)) (node (lf 846777897163456660) (lf 140202833862863) (lf 3318163) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 34088551759894) (lf 17114587355) (lf 3285391)) (node (lf 172051) (lf 4228358193) (lf 16175145129) (lf 136354877866086)) (node (lf 11611185285) (lf 62128917192781) (lf 2056371) (lf 11611185285)) (node (lf 7449485359) (lf 136904298930389) (lf 141304358969585) (lf 7449485359))) (node (node (lf 11074117765) (lf 136901614297257) (lf 141302345474209) (lf 131952670539816)) (node (lf 1237015) (lf 1468229558850871302) (lf 1135039063399170220) (lf 1237015)) (node (lf 100617059360903) (lf 14430150867) (lf 8523833403) (lf 100617059360903)) (node (lf 3288719377) (lf 16846151899) (lf 3293443) (lf 3288719377))) (node (node (lf 11208417415) (lf 1548349) (lf 127558517031076) (lf 117659958689846)) (node (lf 1543675913) (lf 7315529805) (lf 140203773452463) (lf 1543675913)) (node (lf 101716168335525) (lf 121510599237829) (lf 139105067180221) (lf 101716168335525)) (node (lf 1466419) (lf 8389369941) (lf 3162411) (lf 1466419))) (node (node (lf 927837190414786694) (lf 138551150198956) (lf 1071984270166999206) (lf 131955623329876)) (node (lf 999903581619568782) (lf 6376005711) (lf 141303419347121) (lf 999903581619568782)) (node (lf 3288702989) (lf 122610110882003) (lf 141304358985967) (lf 3288702989)) (node (lf 32988905898004) (lf 69825498701903) (lf 3227975) (lf 32988905898004)))) (node (node (node (lf 1089541) (lf 105015777091751) (lf 17114587343) (lf 3219847)) (node (lf 172037) (lf 507952) (lf 68727060930605) (lf 138554572243056)) (node (lf 56628003282983) (lf 132506252353743) (lf 137454121795762) (lf 56628003282983)) (node (lf 11879702695) (lf 136354476007636) (lf 141304224751841) (lf 11879702695))) (node (node (lf 13221798021) (lf 136351858458792) (lf 9445746397716005191888) (lf 100067638165556)) (node (lf 5838659591) (lf 127008023044231) (lf 62129856897071) (lf 5838659591)) (node (lf 819750800968704134) (lf 14430134419) (lf 17114816731) (lf 819750800968704134)) (node (lf 7583703085) (lf 53332555817045) (lf 3211529) (lf 7583703085))) (node (node (lf 2751537159) (lf 8389107771) (lf 56631493189671) (lf 138550679928886)) (node (lf 163848) (lf 7315496973) (lf 1974385) (lf 163848)) (node (lf 8560118005452542083208) (lf 990910679573217476) (lf 139104127525053) (lf 8560118005452542083208)) (node (lf 3959873587) (lf 123709890928845) (lf 3309867) (lf 3959873587))) (node (node (lf 7674566190327676371080) (lf 4228309039) (lf 1908841) (lf 123159664394326)) (node (lf 15033704592) (lf 7449862223) (lf 9445818464107209818288) (lf 15033704592)) (node (lf 7315365933) (lf 119311441649815) (lf 141304358887615) (lf 7315365933)) (node (lf 103916265447573) (lf 12913288357932669026382) (lf 3195211) (lf 103916265447573)))) (node (node (node (lf 4630585349) (lf 100617327796375) (lf 6510329948) (lf 123154966773776)) (node (lf 5704425477) (lf 14295867589) (lf 16980517101) (lf 139654889193596)) (node (lf 56628540137479) (lf 1080987069898670284) (lf 140754200363192) (lf 56628540137479)) (node (lf 12819226791) (lf 8255152219) (lf 1157564758855909600) (lf 12819226791))) (node (node (lf 4764803079) (lf 12819341499) (lf 1859683) (lf 123157382692916)) (node (lf 10256777044238822162438) (lf 181425459019852) (lf 13503521126143398363182) (lf 10256777044238822162438)) (node (lf 26940786663433) (lf 51132995510293) (lf 2072701) (lf 26940786663433)) (node (lf 91882494582086001678942224) (lf 6241869909) (lf 3277079) (lf 91882494582086001678942224))) (node (node (lf 9740061023700435124228) (lf 499757) (lf 468430992672604198) (lf 1835104)) (node (lf 32987093827596) (lf 14832738501) (lf 508967238281003056) (lf 32987093827596)) (node (lf 163831125229612) (lf 990910679573102740) (lf 1139548160517701820) (lf 163831125229612)) (node (lf 12148170899) (lf 1008927827197329612) (lf 3277119) (lf 12148170899))) (node (node (lf 10403094675) (lf 12819325111) (lf 66528037642281) (lf 138552827412566)) (node (lf 1315075283132653572) (lf 14966972615) (lf 1007699) (lf 1315075283132653572)) (node (lf 12684992677) (lf 999917878962176198) (lf 1153061709118554334) (lf 12684992677)) (node (lf 846777897163571348) (lf 123710025162959) (lf 3178833) (lf 846777897163571348)))) (node (node (node (lf 10000343173) (lf 855785096552431766) (lf 123709890961617) (lf 116559507521576)) (node (lf 117110136283283) (lf 1630279) (lf 139104396091565) (lf 117110136283283)) (node (lf 127005338443943) (lf 6107603027) (lf 8523849851) (lf 127005338443943)) (node (lf 16040452239) (lf 14832853203) (lf 3195139) (lf 16040452239))) (node (node (lf 11208302727) (lf 16845889723) (lf 15637979301) (lf 138550545711156)) (node (lf 12282159239) (lf 14631420108) (lf 140203907735759) (lf 12282159239)) (node (lf 468396903785332744) (lf 50583239688212) (lf 68726725247036) (lf 468396903785332744)) (node (lf 132503030833297) (lf 6510321741) (lf 3309861) (lf 132503030833297))) (node (node (lf 9731956871) (lf 8389107765) (lf 128108608413863) (lf 2064508)) (node (lf 50581561573388) (lf 15906480269) (lf 141303419363565) (lf 50581561573388)) (node (lf 12483674284) (lf 51682885648454) (lf 69827176546398) (lf 12483674284)) (node (lf 1482805) (lf 53332690034775) (lf 3227973) (lf 1482805))) (node (node (lf 14161207443) (lf 140200551833775) (lf 136905372803303) (lf 136354475212896)) (node (lf 99517145063557) (lf 16040714383) (lf 679987) (lf 99517145063557)) (node (lf 15906349229) (lf 999917328870719638) (lf 1148555359906676926) (lf 15906349229)) (node (lf 1499191) (lf 15101321423) (lf 3178861) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6632584710c99 0x86a34dc0990191 0x147c2b1469d83a6 0x1a8618e83608d3f) (w 0x1a8e29c84f70671 0x78a352c4f70ac5 0x1aa60e486a78132 0x812355c40906ed)) (q (w 0x12356c45709fa 0x119a357c04f00a6 0x2c406446b18a16 0x1ad625585608d67) (w 0x14341a2810103f5 0x17403080708d6f 0x14142bb4061857e 0x1aee24b85508d73))) (q (q (w 0x13e410146bd8a56 0x1b0627f83608d7f 0x1b0e2a8850506a1 0x1542362c1c90405) (w 0xc7419d46c78a52 0x1b2e04881e28d93 0x4ca366c4ff04a6 0x1b1a367c197041e)) (q (w 0x183c2f746d18b02 0x1b5629485548da7 0x145236bc28302bd 0x11c426d46d98b02) (w 0x1b76140821e8db7 0x157a36fc2810435 0x14a42a946e189ee 0x1b960e986de8dc7)))) (q (q (q (w 0x1b52373c2710ac5 0x3ec0af46e98b0a 0x1bb60e481e48dd7 0x1bbe1d6848d0aad) (w 0x13e40e5855f04e9 0x1bce24b85588de3 0xadc2e785fd0be5 0x27c00646f582ae)) (q (w 0x55c2d585d08def 0x1be6134828e8ba3 0x57a37dc11d043d 0x160428b46fd84f2) (w 0x1c0611485168dff 0x158a381c31d0679 0x143410e47058a4a 0x1c2627f833c8e0f))) (q (q (w 0xafa2e7c5cf02ad 0x37a385c39d05ae 0xaa432a470d8782 0x1c4614d800c8e1f) (w 0xafc1d0850f00fa 0x1f61a8835305ae 0x34016802b088d 0xc9c1bc807d00ea)) (q (w 0x1c4e12f853c80fb 0x110a37bc0a10ded 0xe7415f82dd05ae 0x1c5614b82be873b) (w 0x3403c850f074e 0xe741a8834f005a 0xac4329832700fa 0x1e6230845f0096))))) (q (q (q (q (w 0x9c403ec1b3051d 0x1c5e2468444873b 0xd4238cc29b06a5 0x1c62385c3530e16) (w 0xc9c05d800d0142 0x1c6e28f853c8e33 0xc5c16882d50885 0x1c76138828e85ab)) (q (w 0xafc38fc297069d 0x802391c5430e43 0xb64253472584e2 0x143c2a183508e4f) (w 0x14ce299850e8e53 0x14f2395c25f03c1 0xf941af472d89f2 0x1cc603a800c8e5f))) (q (q (w 0xd3c1a88379005a 0x1cce19383a1074e 0x181239ac20b0455 0x1b9a302c2b70da6) (w 0x1ce6392873789f2 0x94c148473b87ca 0x1cfe0e482008e7b 0x16823a0c5290aed)) (q (w 0x142e587438c16 0x1d1e14984428e8b 0x110c223817b094d 0x5d40bd81528e93) (w 0x98c0af474b894e 0x1d3e0fb874d84c2 0xadc00287430be1 0x1d46246853a8e87)))) (q (q (q (w 0x143c10d823f0a69 0x90c29a475383b6 0x1d5e1e0841a8eab 0x1d22375c6eb03f1) (w 0x2e400647598536 0x1d760e981f88eb7 0x1cba3afc48d0885 0xa4c19c4761863a)) (q (w 0x90411d80ea8ec7 0x1d9e0ea815e8ecb 0x143a3b4c4a10889 0xa123b5c1dd0a5a) (w 0x39607480e5047a 0x20a11ec5ab0b51 0x139c393428583ae 0x11140a9844702ea))) (q (q (w 0xcfa2d4c2290202 0x1c5c29c45ab810a 0x143c28e85388e2f 0x1db624685388e4f) (w 0x7dc13b817702bd 0x1dbe0e9869d03f2 0xce23b8c1d90a1d 0x177414a47478e8e)) (q (w 0xadc2f685dd8b3a 0x1cd60f487348ee7 0x1cfa3bac1d902bd 0x14ac287477784e2) (w 0x1dee04e833a8ef3 0x1d7c29c477d877a 0xa4c223475f8a3e 0x8023c0c3390eff)))))) (q (q (q (q (q (w 0x128415f478389f2 0x1e1e08687248f0b 0xa423c4c1b30521 0xeec20b478b8346) (w 0x7923c7c3dd0f1b 0x1e4619d809909fe 0x1e4e28a836d0711 0x4bc0a383bb0e2d)) (q (w 0x15f428e81970a2e 0x117c025878f0aee 0x15f23c7c46108c6 0xcd4209820f0f26) (w 0x13c40ba84e88f27 0x1e3c3c9851682eb 0x15da3c7c46308be 0xdb428a479386da))) (q (q (w 0xe0c28a47958afa 0x1e6612a828c8f2f 0x4bc11487970c66 0x1e541348197041e) (w 0x18d2319c04b0a2e 0x83c09782290f32 0xbdc2be8269032e 0x12c31985170562)) (q (w 0x1e6e05882068c67 0x8a43cec7990c5e 0x9a40cb820f025e 0x43415882f70afa) (w 0x145c31983590096 0x1e7e08682068c67 0x18ca3d0c2550521 0xac2319c45f08c6)))) (q (q (q (w 0x1e962bb87a385ee 0x5260c78149025d 0x18ca3d1c7a30af9 0x14c40af46338f1e) (w 0x1e9e0d981408f1f 0x2c43d4c1c90409 0x1cee39d86428f57 0x123c29d47ad821a)) (q (w 0xc6c3aa850e891f 0xaf417b80eb06be 0xbec29b829f0562 0x83c109820b0562) (w 0x118402583e50f5a 0x19023aac6610caa 0x1eae39d86510f56 0x1d543d7c7970ca5))) (q (q (w 0x3323aac63308be 0x117c28b47b1814e 0xc0420d47558eaa 0x145c0a387168f67) (w 0x118422f86410a3e 0x147c38b47b58776 0x1ed412a86a88f6f 0x19423dac45f0e02)) (q (w 0x145c0a387b50f6e 0x117c09183bb08c2 0x168c2d080048f6b 0x13e407887168f6f) (w 0xeec12a81e303ce 0x1d5404c846108be 0xeec27f833a8e2f 0x1eee1d580828f73))))) (q (q (q (q (w 0x424287800d0a6a 0x1ef60ae81e903e2 0x145c29b812f0456 0x1f060ad85348f7f) (w 0xa74287810b0576 0x1efc017820b044a 0x14e424684450886 0x1a8a3dfc5370a3e)) (q (w 0x1114223848d0526 0x89409787bd0f87 0xcd429b87bf0c82 0xe241b4836f0776) (w 0xcd423084130a2a 0x18cc3aa87b50e2e 0x117c28b804b08be 0x1c5e1ce865a8c67))) (q (q (w 0x3323aac61d0c86 0x2c41b147b580aa 0xa723dfc31d0f7b 0x13b408487c585a2) (w 0x1d7c29c848d088a 0xeec19a851f0456 0x13b401787c48457 0xcb4299475f888a)) (q (w 0x12640af82bf0f8f 0x1d7c22147c98936 0x4a410587c90ebf 0x42a115c3350456) (w 0x8940b887cb805e 0x139c09784450886 0x14dc2ca822b031e 0x322115c4130ab6)))) (q (q (q (w 0x12c11547cd814e 0xaa4230846308be 0x13fc3c0422b8c66 0x51c31782710402) (w 0x1c4c11581230452 0x147c230845f021a 0xb2c29c422b8776 0x4a43ba821a8597)) (q (w 0x1dd410a87c88eeb 0x4ba3c0c49b0252 0x11143af818f028a 0x117c0258539091a) (w 0xcd428f846108c6 0x156c29b85950776 0xaec3a941458826 0x1114017800d053a))) (q (q (w 0x5143c087538886 0x12c28d836f06d2 0xcd4154846108be 0x104c2ad85370b2a) (w 0x1d7e0e981f4828b 0x1dd40ec823f0a1d 0x323c0c12902be 0x47c0af47c983ae)) (q (w 0x18cc11581448f9f 0xdbc1b48752828b 0x264376422b8a36 0x1d163a281568ea7) (w 0x8c3e8c2d90539 0x4042d48445088e 0x4bc112822a8fa7 0xaec287853502ba))))))) (q (q (q (q (q (q (w 0x3414e832f03ae 0x12c2218445005e 0x1f56112875c8457 0x18540d980550275) (w 0x63c038861d0cb6 0x14c42c3815f0332 0xb4416d850f0456 0xa7402c832f03ae)) (q (w 0x3c40808105001a 0x4342218445005e 0x75c393413b8096 0x12c084800d065e) (w 0x161c330422b891a 0x1f540978159094e 0x111c16c829d005a 0x12c09d87d30456))) (q (q (w 0x2643c8413b8a6e 0xcfc078877e8457 0x78a115c0990456 0x1c4c12a809909f2) (w 0x1c9e0e481e28e27 0x106a389c3bb0e25 0x1c4c31847918776 0x118422f81450276)) (q (w 0x4ee31983bb066a 0x14e20a2c5cb02ad 0xada3e9c33b09ee 0x3fc3e445f18be2) (w 0x1baa3e4c1fd03ee 0x14f2375c5070472 0x1f6619c87d789ee 0x197c29487930a29)))) (q (q (q (w 0x129422247938cc2 0x14c40a382bf02be 0x83c2bb812f0a5e 0x145c3ca836d032e) (w 0x1daa3edc04b0a2a 0x3f4006815f065e 0xef419f476b8206 0x1f7e2c086608fbb)) (q (w 0x118c22f87930cbe 0x7b40bb810a8f27 0xbc14e82d70ab2 0x51c39a47e18886) (w 0x51c19a87e08e6b 0x14ac39a850e8fc3 0x145c3f084a1057e 0x118422f851506d2))) (q (q (w 0x1c240f247e18552 0x110c14986310132 0x3c4230845f044a 0x1f961ce86428fc7) (w 0x4ec3c987e30ea9 0x51e3f0858d028e 0x1504287832d0f09 0xaa42308735028e)) (q (w 0x41c00641478fc2 0x1cd63aa878103b6 0x18740d986f90435 0x1be62c687350eaa) (w 0x16239ac02b03ed 0x24c19f47558042 0xda437c47e3877a 0x1f840a3851b06de))))) (q (q (q (q (w 0x117c230813b0f26 0x5dc0fb41478096 0x16340a3865a86d3 0x12c3b541478fc2) (w 0x51e0a3811f08c2 0x1be629687650a1d 0x1f723b2c30b0c29 0x118422f80930efe)) (q (w 0x8943af4147828e 0x1dfe25185568ed7 0x1a723c9c055019d 0x128c22247dd844a) (w 0x1f9e149833c8fc3 0x123f4c4f90ac5 0x197a2cec59d0b36 0xcea09dc13b028e))) (q (q (w 0x1ef43274147877a 0x146a3f5c31d053e 0x1fbe11287ed8712 0x4ec19a845f0826) (w 0x1fae09d86770fd6 0x166e00285dd0b35 0x2642eec3bd0d91 0x19dc3f5863f0fe3)) (q (w 0xef420b47eb8276 0x1fd605383648fe7 0x14fa3fbc0930675 0xeec3fb47f984b6) (w 0x1c9433c47fb863a 0x104c11487ec8ffb 0x1c4c31a833508be 0x1fb609d87eb0ff6)))) (q (q (q (w 0x32406780a90d5d 0x55c2e585a30b42 0x6cc1488259049a 0x1ee43fe85870ce6) (w 0x1fb409786210302 0x1fec025810d0c8e 0x1fbc09d87eb0c66 0x18d419a845f0826)) (q (w 0x4ec3f587fb0e26 0x1fae05680cc8f73 0x8aa3dcc0930f71 0x191a115c46108be) (w 0xef411547778eee 0x18d43b086408457 0x2140644761853e 0x1fee18e83628fdb))) (q (q (w 0x57c13181050ed5 0x1fec05387dd04ee 0x1acc39786510252 0x1d8414f831d0126) (w 0x4ec3dc85810456 0x1ffe04981468ffb 0x13fc39287ef0c8d 0x117c08684130ffe)) (q (w 0x19e41158761066a 0x1ee409d87fd0b02 0x1d8629485788457 0x1cf23dcc2530d51) (w 0xe2428a47ef8366 0xcd409d845f0456 0x1ebc158413b8826 0x117c09d804b0e1e)))))) (q (q (q (q (q (w 0x1eb63d686608457 0x65c09487610456 0x5fc132422b88c6 0x1ff604a80ce8f5f) (w 0x168c2d080050d5e 0x168631881570b96 0x14b40af81610c3a 0x2bc287826d04e6)) (q (w 0xd9418d83250d4a 0x118414f83e506be 0x12c097820b044a 0x1d84330845f0a2e) (w 0x12c115812f041e 0x8ae231845f0a2e 0xac417b87410f55 0x8ac091822906b2))) (q (q (w 0x145c231804b021a 0xe0c32a422b88be 0x8ac2e5c6530b47 0x8ae22f85150276) (w 0x18d2357c13b0ca5 0x1dde1f2810d0eee 0x1eae04283ad06a1 0xb5c3ffc3cd057d)) (q (w 0x1ffa400c35306a2 0xb41a7880387aa 0xde44008075001a 0x12c1548383064e) (w 0xde23bbc3dd0eee 0x84c32a8805864e 0x168c403c45f0a36 0x1dde1ee83e50eee)))) (q (q (q (w 0x1a9413682730b41 0x168605780ab0e5e 0xc6c2d081610f01 0x118414f872f06ca) (w 0xa7c3fa81230c3a 0x1ddc28983830caa 0x3522d0c22b0d5e 0x3ac37c872900ee)) (q (w 0xaf414f872f0636 0xd6415882f705f6 0x143c29587228df3 0x201c32a82f706e2) (w 0x1abc230804b0df2 0x82c10782130456 0xdc622f85a10a36 0x4343bb87390c85))) (q (q (w 0x8ac3ef83710d5e 0x8a43a687c886e3 0xc9c40045a1823e 0x105a37cc2b10706) (w 0x19541f28723875a 0xd5c19587108e53 0x12c37b872906a2 0x4bc0e9874e8e53)) (q (w 0x1ce4094873a8e73 0xaa432a87290a26 0x12c37b810d0df2 0x8ac35783710fbe) (w 0x168430e422b826a 0x1abc1b886f70456 0x8c006422b8096 0x54c28681d706aa))))) (q (q (q (q (w 0x1f2407d817303f2 0xcac00643718dee 0x1bdc0fc850f01fe 0xaf41ec83710ece) (w 0x1bac1c182b10572 0x47c11487c90a36 0x12c37b846108be 0x1686084800c86e3)) (q (w 0x812375c50f0656 0xd4237cc36309fe 0xa6c223472987b2 0x56411582668e73) (w 0x1c641bc473b82ba 0xaa41c183270e16 0x1c3a385c04b0dee 0x118c289857d0f5a))) (q (q (w 0x1c3e02582b105ee 0x7ec38cc02f0019 0xd441ab850d0656 0x1c641aa474f8dee) (w 0x7dc0fe850d03ae 0x12c37b874f0e1e 0x1c2c39d8129032e 0xae4209822b07b2)) (q (w 0x12c38582b1057a 0x57c11c86ea8e17 0x74c3ea81f702ee 0xdc4385812f044a) (w 0x118402584130dee 0x8e413343718456 0xf9420b46eb82fe 0x4ec1b886528e17)))) (q (q (q (w 0x1c3e140857e86e3 0xde239dc2550ea1 0x1cb40f1474f87ba 0x24412a81e28eef) (w 0xf04396c72d0f5b 0x1f26115864f04aa 0x1f243d6c1c90f59 0x1f56115865e8f93)) (q (w 0xa7c3fa47c98f92 0x1fd603880ee8fbf 0x1c7a400c29b06ad 0x1ccc15f8417075a) (w 0x82c1bc850f07ba 0xe0c193851b0426 0x118422f804b0552 0x104238fc7c90d5e))) (q (q (w 0x104617b8569074e 0x3aa2b4c04b0561 0xd44016800d00ee 0x104c1ec40778096) (w 0x1ccc03b834e8e67 0x1de28d8213041e 0x86c0ad856b0a69 0x15ae28385050f02)) (q (w 0x118403b85130f9a 0xae420984110a0a 0x1c7c2b482fb057a 0x117c11586af0f92) (w 0xd5414d875a80ef 0x147429e8505075a 0x144c394441184aa 0x1dc04284110ad6)))))))) (q (q (q (q (q (q (q (w 0x14142b482b9057a 0x8ac230804b0826 0x1c7c3ea87c90d5e 0x143c1a0874880ef) (w 0x15fc10782150a36 0x13b210ac4130b2a 0x95414881a30ea2 0x8ac2ca86610a3e)) (q (w 0x117c23182f10826 0x1dc10a44118faa 0x118422f84110b0e 0xae4357822b08c6) (w 0x18b203bc7c905ee 0x143a10ac62107ca 0x18c2208c32b03b6 0x15fa03bc37100ee))) (q (q (w 0x18cc32f437184f6 0x1e203bc22b00ee 0x1dc09d82b10706 0x143a03bc04b0d5e) (w 0xa4203cc2430482 0x1b4c2fd413b8362 0x9061f8822b856e 0x14c409782790afd)) (q (w 0x14c41b8424382ba 0x19e0cc806684f3 0x7e21b8c1b50521 0x57413343f18212) (w 0x1e543d1456982b2 0x12c09781970ad7 0x1e7439f86348c67 0x1abc3ce86468d5f)))) (q (q (q (w 0xac417b857d04d2 0x1ef418e866a8d5f 0x1a043278677070e 0x43429485150d5e) (w 0x1c043d2804b053e 0x118c22f80770c66 0xaa43ed46338096 0x118c230845f0c66)) (q (w 0x1184107856a88c3 0x145c231845f0096 0x89428b446188be 0x18ce07881e68ad7) (w 0x118433046af888e 0x1b4e16c844488c3 0x135a38fc25b0521 0x24c3594729891a))) (q (q (w 0x1cfe12382908e67 0x195a365c1c90d95 0x1dc23086610b12 0x1d46193835288c3) (w 0x146a3c0c3c70d91 0x13ec22947958706 0x24c3c0479d86c6 0x1e8e1e3833a8f03)) (q (w 0x14623d2c4ab0abd 0x164c28b47c9870e 0x10e423447d588fe 0x57a403c47b0fb7) (w 0xfdc1bb4809898e 0x74c39a876a9017 0xcb41f983768e6b 0x2f4197837a8ed7))))) (q (q (q (q (w 0x15602a8614901b 0x15ea407c47b0a2d 0x24c3d148118802 0x124025821c9027) (w 0x205e1ed842e902b 0x115a40cc2f90999 0x10e4233481b89f6 0x207e28f855e903b)) (q (w 0x146a410c43f06a5 0xa7c234482388f6 0x206c1b14825821a 0x20161c088049037) (w 0x154a413c4750cb1 0x1042344829892e 0x20b628581f49057 0x12417c50b03f1))) (q (q (w 0x9fc37e423d847a 0x20c60cd82188dfb 0x74c34e81970439 0x20d6296815f1067) (w 0x87a1b4c36903f1 0x135a41bc10d04d2 0x6c430c48398956 0x8e4287483b8366)) (q (w 0x20fe37e869c907b 0x702420c51d0aad 0x20cc3b7484382e2 0x211624285168edf) (w 0x211e00580070149 0xd42424c0470431 0x10e4232484b87a2 0x213e28f8560909b)))) (q (q (q (w 0x15f42bd84c10f1d 0x214e12d868890a3 0x196a42ac25b0cbd 0x140c224485788ee) (w 0x15ea42dc55110b3 0x21763c7815f04f6 0x1baa033c04300cd 0x89439a46eb8a8e)) (q (w 0x1bc60e486f08e6b 0x122d3c5a70009 0x1694002459f8b3e 0x16962e38156800b) (w 0x55a2e3c5c902ad 0x17b415b41578b9a 0x17362f782b68b93 0xada2f6c5f3056d))) (q (q (w 0x18342e042b78bea 0x169630685a48b83 0x167a2e4c60d0b91 0x183c2e3459f8c1e) (w 0x173630785cc8b8f 0x17122dec60b0b79 0x182c2ef45c58c16 0x179e30585e68bbf)) (q (w 0x55a002c6070009 0x17f42da41578c0e 0x17862fe85e08b6b 0x17e22f4c5fd0bd1) (w 0x17f42d345ef8bfa 0x17b62fe85ec8b4f 0x87a2ecc5db0bb1 0x12242d445db8eea)))))) (q (q (q (q (q (w 0x18600380608b53 0x1d122f9c4fd03c9 0x3d42fac1cd0396 0x11a207ac1e703c6) (w 0x1bf410d45f98246 0x181e0da828e8bfb 0x1582305c0ff03f1 0xac0fa460d8952)) (q (w 0xc8418f87428c1f 0x1c2638481e28eeb 0x217e08781130e89 0x1eda430c5290af5) (w 0xf8438248638152 0xc0c18382b68e0b 0x219e282837a90cb 0x1372434c08f019d))) (q (q (w 0x20a377c41b0dde 0x16da435c32f0176 0x1252002c0b7000a 0x80a05bc5ed0c02) (w 0x21b605485b783a2 0x105a437c3af0671 0x21ce1d7887187c2 0x80a43ac40d10c1)) (q (w 0x14b42aa487789fe 0x21c61d9887090f3 0x158a43dc2db00b9 0xb742aa487d87ba) (w 0x220604385a690ff 0x106a441c48d09a9 0x2b44314885860e 0x4de09b80cc90c7)))) (q (q (q (w 0x93e12785230a79 0x148e05d80c10019 0x221e0c281870ac1 0x22260c281870ac9) (w 0x7f40fd81d30459 0x60c3c188869117 0x17242fb4783830a 0x160c3a045f7861a)) (q (w 0x22361408860910f 0x115a447c58310c1 0x2f4006489189fa 0x60c1034893818a) (w 0x59429f4895830a 0x226601d8456912f 0x226e0298097019d 0x175201cc0391131))) (q (q (w 0x103434b45d58f6e 0x227625c84f09133 0x227e2f880870f6d 0x22860fd85070aa9) (w 0x228e13685270ac5 0x1542452c32706a9 0xba42af48a7891a 0xa32174c3e70832)) (q (w 0x13c3f548a984da 0x6600c813e8fd7 0x88244bc169112d 0x9a42b148ab825a) (w 0x22be0618220915b 0xf62293c5270ac1 0x1d02458c35305ae 0x127c37148b3897e))))) (q (q (q (q (w 0x160c36a48b584c6 0x22de08682208dab 0x1a8e16182c70d45 0x14f2304c609096d) (w 0x93445448b98a42 0x6940d585ce9153 0x22f6139828e9177 0x22fe25e812908cd)) (q (w 0x15ea13ac5d704e9 0x14a42c188b50dfa 0x2306193837e8baf 0xce2461c8a30de9) (w 0x1cdc10148c5863e 0x231e29582be8e6f 0x232603980e100e1 0xf62465c29f06f9))) (q (q (w 0x67442e43d9857a 0x22d645a88610e82 0x21ba466c28310a1 0x1034330486f863e) (w 0x23462c086e2919f 0x234e053829f06fd 0x1cda46ac2590521 0x66c097473784e2)) (q (w 0x7da46bc46908ca 0x674265460f8c1e 0x236e430874111b3 0x14d243fc87f11a1) (w 0xcbc00648dd8742 0x12741ea86c691bf 0xd361a681fa91c3 0x57a471c2f50999)))) (q (q (q (w 0xa92472c1bd0376 0x178430048e7807a 0x6c24988e9852a 0x802475c33b02de) (w 0x812476c26f022a 0x5142d38863022e 0x6b414848638b9e 0x23be08e8218835b)) (q (w 0x119a478c40306ed 0x11862ad846508c2 0x23ce22d82f90565 0x12417b83750561) (w 0x23d6053821e86eb 0x23de24b85910aa1 0x112a47cc3d106ad 0xfc41548fb891a))) (q (q (w 0x23f625185529057 0x12c0cd84630261 0x2406255856491ff 0x240e24d81050889) (w 0x119a482c44106a9 0x1112483c46500ee 0x161c42249098872 0x11ec21c84429217)) (q (w 0x20c60ce8830921b 0x2e4487c0bf0019 0x244e05083f09223 0x1f7248ac12d100d) (w 0x2112424c1d31092 0x10e448348458b1a 0x12c42af491788f6 0x246e15c83d69233))))))) (q (q (q (q (q (q (w 0x105a48ec3d10ab1 0xa4248fc3b107be 0xcea490c259112e 0x213a1ccc3930732) (w 0xcf2491c4a904d2 0x24c19e49258132 0x24a621c850e924f 0xd42365c2530d95)) (q (w 0x181a495c34f005a 0x96c38d460784e2 0x24be1f287f2925b 0x10d2498c4c10af9) (w 0x12e42bb4315862a 0x12fc1fe857c9267 0x27412981e2926b 0x24e60bd810a926f))) (q (q (w 0x24ee25f840f0af9 0xdee1bc82f706f5 0x218249ec38306f1 0x9c4146493f8b02) (w 0xd4416b83529283 0x22c645883509287 0x14524a2c51f0dcd 0x11ec28a494788fe)) (q (w 0x9c412d828a9293 0x253613886b49297 0xde24a7c5890a29 0xdf24a8c3770092) (w 0x25424a9c0c10556 0x245a4aac3270706 0x1836138851f0c1a 0x14524abc0c106fd)))) (q (q (q (w 0x11124acc3850b26 0x147c4a6495b892e 0x25760f68444929b 0x28e003800b0145) (w 0x1b0c47c843b0a29 0x15dc46c857a8d87 0x23e6058820291b3 0xd42155c2ab06fd)) (q (w 0x25424afc3a90746 0x96c14649618a0a 0x25960c884ee92c7 0x15f24b3c439088d) (w 0x123a179c2f305ea 0x9c4101448f84b2 0x129a4b4c0b10392 0xcb44a8496b82fe))) (q (q (w 0x25be241851a92db 0x7f24b8c1b309b5 0x1da414e854b005a 0x4043ca8447088a) (w 0xf742b247958452 0x25d6138896292e7 0x22d24bbc2471051 0x91c14648b58b06)) (q (w 0x25ee26184ea92f3 0x13ba4bec2b306ed 0x10141bc42f385e6 0xcb41bc497f865a) (w 0x260e091814e9303 0x1bca4c2c2810441 0x71c11049878b22 0x1542280c5011313))))) (q (q (q (q (w 0x262e29484970b06 0xd3a4c6c58d0a2d 0x1614363498f87a2 0x264e091821c9323) (w 0x2632455c2691155 0xff4459498d88fe 0x5e60bc810a9167 0x1d724cac22303ed)) (q (w 0x111a4cbc2230202 0x1b0410249998696 0xde415788de8d83 0x65426648df86fa) (w 0x4040ea81f4832b 0x266e1c3851483eb 0x1f2a4cec0b10d41 0x11144cfc44302ee))) (q (q (w 0x125c37985510a06 0x62c08c49a18b1a 0x17e20c5c45308ae 0x27c14249a38872) (w 0x8dc0af49a58656 0x269e2aa855102fe 0x23c22fac5f503c5 0x129422448f1865a)) (q (w 0x268e23e89a29353 0x26ae0cf82ff0995 0x2d4102803d06c5 0x26b617282a6807b) (w 0x182a4d7c3e50d41 0x6440a5460b8142 0x2076094881c9363 0xa72370c6e106c1)))) (q (q (q (w 0x4143f049b38212 0x12341238556936b 0x106c26e8291075a 0x15f2185c1b50616) (w 0x146a26ec4a907ba 0x161c28b49b78912 0x15fc282837e9373 0x26f628283789377)) (q (w 0x157a4dfc5890a2d 0x26ba4e0c51f07ca 0xbe415849c38162 0x1b024e3c467138b) (w 0x12e423049c98162 0x2736113851a9397 0x20a2442c3b91109 0x13dc39749cf8b06))) (q (q (w 0x272a174c2e905ca 0xbc14e49cb88fe 0xc9c1c0884a93a3 0x2126112884893a7) (w 0x21fa49ec3271279 0xae41ec487f8a52 0x27560d788d487b3 0x7123cac4890f29)) (q (w 0x21fa0e1c1c302b2 0x12144d041c58b02 0x1a8e1e186a290ff 0xebe1d783b9056d) (w 0x24121dcc08f1101 0x15542ac88a10a0a 0x2286413861c9103 0x2416089804f027d)))))) (q (q (q (q (q (w 0xc524d0c5850e81 0x89c28b43158b16 0x6fe0df84f293af 0x1562300c5ef0c01) (w 0x44436049d985b2 0x277616b89d093b7 0x277e19280ab06c5 0x6da4f0c48b13ad)) (q (w 0x2c406545d58baa 0x2796294850e93c7 0x127e24f82630ab1 0x2ac4f3c2a10e85) (w 0xfba4f4c6a106be 0xdfa1f7c5cd0bf6 0xed419c45fb865a 0x27ae11e859b056e))) (q (q (w 0x74605981d10409 0xb2e1e182cb0671 0x143a4f6c16301f1 0x131c2bf49ef8ace) (w 0x2026404846c93e3 0xdfa4f9c5810e81 0x13dc48c49f587f2 0x27de1c0898e9233)) (q (w 0x135426d8169016d 0x26560e9899493f3 0x149629283e90abd 0xa9a35fc6bf0ac1) (w 0x72c35345eb8bd6 0x27ee2c2888c8d4f 0xb1620c82c5082d 0x27324fec58d0a29)))) (q (q (q (w 0x16344f049ff8912 0x2806358821c93c3 0x10e4091847d08cd 0x15c2ce85ac9407) (w 0x3dc2d385be8b5b 0x5142e281188b7f 0xa4413588ba940b 0x13f422a4a07851a)) (q (w 0x282e0888a09840a 0x17d24ecc2d713b1 0x79c057801502c6 0x9d2506c0c9019e) (w 0x88c3af415782ae 0xf8c1ef85f084eb 0x12de0c384b68be3 0x283e1e3809d0eed))) (q (q (w 0x23e2305c2230c15 0x10415848f98392 0x284623c84668083 0x284e233804b08c9) (w 0x112a4abc2af12ad 0x2640654a15853a 0x232e4658458942f 0x286605881110f51)) (q (w 0x17aa235c29f08d5 0x1f7c11045eb847a 0x1f2c22147df88da 0x2cc1b047cb888a) (w 0xf9405887369437 0x1d0e17387428e6f 0x1ef23f4c7e90401 0xac243bc0b110ee))))) (q (q (q (q (w 0xc9c4fb4a1d870a 0xf44193892a93ef 0x287e38383789257 0x81a510c26f0de9) (w 0x63437a4a2386ba 0x4444488724944b 0xa8c05a881a9123 0x14841da85389037)) (q (w 0x23d613488f4944f 0x9c44488a230fd1 0x12c1594a238222 0x28ae07881e09453) (w 0x14ea516c4af0de9 0x2643844a2f8a3e 0x28ce02282b29463 0x42a044c08910c5))) (q (q (w 0x2a40644a358056 0x28e60e78200946f 0x17fa51dc3b51189 0xfac15b4a3d8b4a) (w 0x29061368526947f 0x2466172891906bd 0x290e06780530b4d 0x29160a180350279)) (q (w 0x291e05580af0479 0xac2524c2c70929 0x5a426a4a4b8092 0xa4c381416989b6) (w 0x2bc00b823c949b 0xadc06480cf0156 0xdc01a86f8949f 0xefc20d46f98162)))) (q (q (q (w 0xa32529c30714a3 0x6b402b4a5584d2 0x2966061880494af 0x296e139826d0b9d) (w 0xada165c31d0595 0x13d422a4a5d85da 0x298625587a514bf 0x1df208bc1171035)) (q (w 0x4f23bec93709fe 0xb9c26d481b916e 0x95c52d48b785de 0x10044fd4a638522) (w 0x2d605a823c93f7 0x2312532c58510c1 0xbb440f4a678726 0x29a61f5835f103f))) (q (q (w 0x22e218ac4010629 0x291c1d748b9876a 0xc7419d83e30192 0x2bc055859a94d7) (w 0x14742af4a6d8592 0x226c5364a6f8aae 0x29b618e833b067a 0x1dca538c0930d42)) (q (w 0xd8c06582eb00a6 0xcf41cc82c914da 0x24c538831d0676 0x29c6138856094db) (w 0x4fe09f89ed0281 0x27b606780170b35 0xb2435080ab015e 0x29ce18e833b067a))))))))) (q (q (q (q (q (q (q (q (w 0x32c17580170ee5 0x5c06740cb86c6 0xc7419e8a6b14eb 0x291c51f862c94d7) (w 0x33c315801713f6 0x186c53586230f46 0x29cc1cc80cb0162 0xc7419d833d0592)) (q (w 0xe6406547a394da 0xcec19e82c90d42 0x114410340cb863a 0x24c3d144518d7e) (w 0x22ec531828e8f47 0x18dc4fd8640947f 0x27b2531c62f0c7e 0xb0c2cd4a738156))) (q (q (w 0x15941cb8a5c94ef 0xe5e2d38a5b0ac6 0x1d8626382830ec1 0x27ee32189fb0cc1) (w 0x24021cbc23d072d 0x11a241bca61106e 0x22b410d4a5d825a 0x4c00c48ad8a3a)) (q (w 0x3cc12881e68033 0x29ee251844894f3 0xcec19e82c90b35 0x29f62a784488b37) (w 0x19f229cc4f90a71 0x216a53fc5850b06 0x125c37982470c66 0x1a0c44686488c67)))) (q (q (q (w 0x9e01381789503 0x5e621c84b91421 0x2682508c5030885 0x11e42214a83898e) (w 0x2ce05985b6950b 0xa9a2dbc4a30215 0x10e454242a78222 0x2a1e05f821e950b)) (q (w 0x173a544c2eb07dd 0xa3c12c8a8b84de 0xf2546c8bb140e 0x126c222403d8392) (w 0x112a547c48701fa 0x2a4624380fd0936 0x1d34498c2831261 0x2a5625186e29527))) (q (q (w 0x123427c8a2b0895 0xe40c54a2b8a7a 0x62e12a853e8073 0x33411e803706c5) (w 0x2a5e18e808b148e 0x259a3d1c2230f45 0x9442e7496788fa 0x26431b4a998492)) (q (w 0x2a760c0874c9537 0x2a7e24384970895 0x27c2550c31d0fed 0x25c54b49f18506) (w 0x160c54986d4952f 0x2a8e08082749527 0x1efa552c3bd1541 0xf1432787bf9512))))) (q (q (q (q (w 0x2a9e5508393078e 0x193417382ef1105 0x161454983ef0aa2 0xe4c1ee8649078a) (w 0x2a841d68aa70a52 0x220c1e287be9107 0x1efe5528aa10726 0x259a441c24d0519)) (q (w 0x1bf44774a938202 0x32405386de91df 0x1efc3d181d30126 0x1b6031806c8dbf) (w 0x29aa3dfc39307dd 0x1efc5504aa7952e 0x15ec13f89a68f7f 0x1e0431f85290b0a))) (q (q (w 0x1ccc3178aa50c6e 0x2a841d683dd0dbe 0x1b7e53580990c7f 0x2832535c0b10195) (w 0x29fc129873d0352 0x29ac34083dd1502 0x18fc0ef86df1536 0x69c39e46df8f02)) (q (w 0x35c0b685f500b6 0x1edc2d985b901a2 0x94c35381e7003a 0xbac1b180af0156) (w 0xe4c18e833d07de 0x18fc04e86df0826 0x57a1f7caa1078a 0xeba13bc27d04ee)))) (q (q (q (w 0xcf231fc3e3154e 0x2a7455146df8592 0x1a2c2e184590232 0x2ac00b89930b3e) (w 0xbac17780a7015e 0x1efc19e80c9019e 0x74c3d183c50126 0x1a5c536862d063a)) (q (w 0xfbc31f86510f02 0x1a402d4a0d9542 0x9a406b828902da 0x16cc2dc822101a2) (w 0x5c34587b70246 0x72c06781e708a6 0x24dc12981c709fa 0xd8c05380af0156))) (q (q (w 0xb243df82eb05de 0x28343208099067a 0x2a841c9831d0c7e 0xfbc3288a6d0c5a) (w 0x29d419e40698e66 0x34618e8a97148e 0x34420c82e5075d 0xc7420b86a106be)) (q (w 0x742cd40d180d2 0xa26283881082db 0x19221d7c74d0aa9 0xfbe35080a70dca) (w 0x5c54189e90c95 0x100419e80cf0e9a 0xf141db80930aaa 0xeb432785290b0a)))))) (q (q (q (q (q (w 0xede18e835f0076 0x1a8405383c70dca 0x3440348aa107de 0xedc3fb43c58c62) (w 0x1e8c3c08649063a 0x1e0453143b78d42 0x34403483c5076e 0x792068c069133a)) (q (w 0x3420b6c33d02da 0xb2453940d18132 0xec068833b067a 0x1a4350831d06be) (w 0x74c4c940698cc2 0x9bc0d4828e81a3 0xf160c4811a876f 0x57a1f7c121150d))) (q (q (w 0x9dc37d459b848a 0x57a2d9c2630e9a 0x25c11e45b98a5a 0xb24527463f8116) (w 0xc7404986c9067a 0xfa603483eb07d2 0x249a372c2570929 0x295c06746fb863a)) (q (w 0x167c1cb85af04ae 0x29d418e835f0076 0x1a8404986c90592 0x1bec536806907d2) (w 0x1a61f486a10156 0xe5e4d188191405 0xfa62b084b70515 0x12de2c8830f0869)))) (q (q (q (w 0x2842259c4b309ad 0x1a8635d8487092e 0x11a207bc16b01ed 0x119a3d1c483138e) (w 0x1040a847bf9032 0x206417c815f037a 0x120c35885f9033a 0x8740ec850b043e)) (q (w 0x5460b086f48083 0x119a2fcc0fd0fc1 0xffc25b47f7897a 0x1b261d686c8896f) (w 0xa72493c7e102bd 0x20b449342d785ae 0x54c0c7874d03ea 0x1f44222414f829e))) (q (q (w 0x53e080814e83eb 0x111c222802d0fa1 0x249e2c087008fa3 0x21724cec29d0e91) (w 0x122438048cd919a 0x27a626289a0938f 0x28361e583d3057d 0xac2259c1a90965)) (q (w 0x26ac2bf4a4f898a 0x48c3d149ab81d2 0x87c2b786b08f47 0x32358c1231326) (w 0x120c3584993902a 0x295e19989288d63 0x88251eca3d0925 0x2fc3d14a6384fa))))) (q (q (q (q (w 0x279e15189e68f47 0x2a2a3c2c7850aad 0xc4c15f4a6d84d6 0x79a53ac30f14e7) (w 0x89c28c4a7f802a 0x2a064eb86428a33 0x1e7605782a30f39 0xe22384c2930e11)) (q (w 0xd6419a851913f6 0x103c15f4a838c86 0xe2428c4a87880e 0x2a2e003829c8a33) (w 0xbde17b82f10869 0x132417e82ff01c9 0xd84053883681cb 0x2a5e3f88682886b))) (q (q (w 0x218254dc40f0e81 0x2a76294857905fa 0x3d2550c9c511ad 0x2a5442e40f594f2) (w 0x217643082830e9a 0x16de22185b7088d 0x1872023c04708d1 0xa4c3574a9590ae)) (q (w 0x131c23346af8e06 0xeb42818746954b 0x1d1e24b86f31052 0x18f23dfc7bf08d1) (w 0x1b8a33fc67f0fe2 0x13d43d24aa78942 0x3d605780f49553 0x2bc05589ed0e05)))) (q (q (q (w 0x1d4c07b86a893db 0x18ce1d6863281ef 0x1aa60af87cf1549 0x13a2275c18f09d5) (w 0x66c27544e98986 0x24c364887e89d7 0x1f2c0b884448ea7 0x9ee13d86d682e3)) (q (w 0x140c29688bf02bd 0x11144ec89d08daf 0x163441485030886 0x19fa3e7c485092e) (w 0xeb43bd467f8ea6 0x1dee2c8831d0de6 0x216a484c4791211 0x14b413281770e12))) (q (q (w 0x164424b86c90d76 0x18f404e877b048e 0x2232132c7530cfe 0x64c0e0463d87ba) (w 0x176a037c07300de 0x2a1c446419384ee 0x1b2620382be8cff 0x20e201dc03b0e5d)) (q (w 0x1fbc32d470988e6 0x782132c61d04ca 0xb1c05b41e18de2 0x1d4e02780cc8e5f) (w 0x2a82132c2650c61 0x72c37a477b800e 0x16de14e85b693a3 0x2a62552c1770891))))))) (q (q (q (q (q (q (w 0x131c40e4aab8352 0x12b62568a2c955b 0x20604083a90665 0x9160ec8771048a) (w 0x17ea1d4c02910f5 0x74c30545fb8806 0x21ee1c0892a8c17 0x22ca068c22301a1)) (q (w 0x3b418a48b38b0a 0x22d620688b4862b 0x1ac241cc4711071 0x131407246b1844e) (w 0x22b628388ac81cb 0x27aa48cc2e71231 0x163c3e4492b8eea 0x27ae12f8a0e8f93))) (q (q (w 0x1982507c8151229 0x1d410d4a2d8dfe 0x7dc08280a504ee 0x74c112875f0e6a) (w 0x2abe200885c8e6b 0x196c0d9873f0e69 0x9941128335108a 0x125c4ae882884cb)) (q (w 0x99439986428e6b 0x1cbc26d42658c3a 0x146628c86428e5f 0x14642c08a970c81) (w 0x2a0a28cc359066a 0x146613285190b1e 0x18c2399c46f00d1 0x195a28cc5190f72)))) (q (q (q (w 0x163c5404a83925e 0x9943998a831503 0x25a43184a838a32 0x273228cc5191506) (w 0xd6419a86430712 0x25a613287331502 0x1ccc28c89270cc1 0x163c4e3473384ca)) (q (w 0x1ccc05889af0cae 0x996132851912d2 0x14664598a0d1315 0x155a399c5070441) (w 0x22ce1d682931422 0x1972493c16f09ad 0x3ec3af426584ca 0x131423049698e9a))) (q (q (w 0x251a4d7c43908f6 0x22cc19d49c78b1a 0x1a4237831d0e06 0x188c23a867a9167) (w 0x11c423a8626939b 0x188c23b867c9423 0x27412986ae9503 0x1fda357c06908de)) (q (w 0x1d1c3a684eb89d6 0xce2541c4970872 0x110c1498657077a 0x1a4237831d0872) (w 0x99403488a1092e 0x10e44cf8908952f 0x125c23788a1133f 0x2ac454188a09563))))) (q (q (q (q (w 0xc7454b85910e8e 0x2a54132806908de 0x13ca3a3c26500d2 0x2a0e14881a30f66) (w 0xa4c0f380f1153d 0xc74459833d048e 0x18c404c84970e8e 0x106c01b8a769167)) (q (w 0x22c05887bd019a 0xc7419d83390036 0x2a7c14986fa94ef 0x1bee3a388b30202) (w 0x21e63a6887902bd 0xe5a459c5030aa9 0x27b40654397833a 0x1c0c18e833b0592))) (q (q (w 0x18ec23886388197 0x19ec238867c93db 0x10e43578630952f 0x27b43f88a968d5f) (w 0x1bec13280690d5e 0x1ba41cb82208fe3 0x79c0f28247038e 0xa4c1d6896701e2)) (q (w 0x1bec18e87030676 0x1fec05381231406 0x24c3a389a3053e 0x32a1cbc6310fe2) (w 0x1a41cb89ed013a 0x29b2065c6fb04ca 0xb2405982950bc2 0xcec0b6801d04a2)))) (q (q (q (w 0xf438186ed0e4e 0x1a6404c831d0392 0x1bec03486af13da 0x2a4a00ec2650196) (w 0xf63a3801d149a 0x21e408e89b10431 0x404225854b0a9e 0x2a8c131822303a6)) (q (w 0x1d1c237831d0fce 0x1a6200ec069003a 0x1a401e801d14d6 0x7604986fb04ca) (w 0xf632d84710cb1 0x322059ca5b051d 0x2bc06440cb8156 0x26b41ca835e82db))) (q (q (w 0xd82132c5e90bda 0x17b41328395015e 0x163c4cd42c98606 0xe5e1888430872b) (w 0xa6c39c802b06ad 0x11c631e86908863 0x4e6148813903cd 0x4e22a5c3e51159)) (q (w 0x106209cc0cf04a6 0xbb42f545e185d2 0x1a941768a248bd3 0xd841b286e10646) (w 0xbb61f288a3058a 0x29ba2f5c12902bd 0x22f2268c48d09a2 0x160c341463d834a)))))) (q (q (q (q (q (w 0x2aac14746998b22 0x1872357ca5b051a 0x112209cc6310272 0x262237dc4a1052e) (w 0x94c0f1828d04d2 0x1ac402047038246 0x1c0a020c123044e 0x4e609c80c9014e)) (q (w 0x1f34381ca550441 0x1f360f181c70e8f 0x18c20c8c19102bd 0x1f3209cc6430272) (w 0x6bc52d47cd84a6 0x10e408187388fcf 0x92c12b85ce8fe3 0xa343f382908ff7))) (q (q (w 0x1f9c0aa8a988fcf 0x76411046af8d5e 0x11ac43b48ad8dfa 0x1e7c05886bf0952) (w 0x1acc09c446b8162 0x46c2e385c28273 0x62437c816b0466 0x23e410289e30e4e)) (q (w 0x46e05881c90dda 0x9440f381630521 0xb1416486ae8d7f 0xf9420b841907ca) (w 0x18c404881388593 0x1b8402785e88273 0x1d4a2f4c0cd06ca 0x1044eb46af815e)))) (q (q (q (w 0x95c05940418906 0x1ca2059c7e70366 0x131438a46e1831a 0x186c37c85ac8e53) (w 0x1e7e20789f28ea7 0x184245ec3251435 0x189a0dac1b3036a 0x1eba308c1b51076)) (q (w 0x8842aa855103b2 0x174430447af8e66 0x125c23c899e8c13 0x32404880f491f3) (w 0xd3422440f58122 0x2626194850e869b 0x20a23cfc4bf0f3d 0xd1c221499f8a06))) (q (q (w 0x1a842958714935b 0x1af438a46a18d76 0x245c48684bb068e 0x245a35ec9c7092e) (w 0xbf427749b1898e 0x112451a835493af 0x27b61fa893293c7 0x286e1e8898b0cc1)) (q (w 0x17e4472897b02bd 0x121c24b85030a5a 0x1a861e886bb0d42 0x11b24bdca190d09) (w 0x2866264812b055a 0x1bcc43f850312b9 0x121424b86bb108a 0x21fe282898e908b))))) (q (q (q (q (w 0x50e41d80550285 0x1b0e1c383d10d85 0x24742aa843b10fd 0xe561c3839507a2) (w 0x10ee32d84730cb1 0x21e243fc3fd13d1 0x1fec503495d893e 0x9bc0d2828e931f)) (q (w 0x17b451f498f931e 0x14411e49e990e2 0x32c0b682b70bee 0xb144388091019e) (w 0x6b20b6c3e50832 0x281e2fb86f504ae 0x1064162887105d2 0x290a512c3e51146))) (q (q (w 0x17a251ac3b90196 0x68c27745e9815e 0x12a420c82910602 0x262c33083e50abe) (w 0x91c35d851d092e 0x7cc1aa46f38de6 0x295449d41f390b6 0x3d242dc62d1006)) (q (w 0x91c07ac291034a 0x216e379824710b6 0x1b8c316825301e9 0xeb4385849710b6) (w 0x9a417940f58de6 0x12fc148828d0346 0x91c24b8641057e 0x216e261874c85e7)))) (q (q (q (w 0xa440d187b309dd 0x125c17982bf10b6 0x91c1ea83cd075a 0x198207ac6f301ea) (w 0x1c2c24b80f50dc6 0x3d632b86f3075a 0x1f9c26985250bd9 0xc8c01d42f38522)) (q (w 0xbb452d86f504ca 0x1f7c094815f02c2 0x9a425486250c36 0x158c2af87a50dce) (w 0x12cc283851d0a5a 0x134417485551166 0x105c20c82c5075a 0x63426b403b9146))) (q (q (w 0x99605b86f502c3 0xb1405988710bd9 0xbb628e88a68167 0x10d63d284f70869) (w 0xa42268c67f0c99 0x134405886c1026e 0x1a4431386c70942 0x4de39180f5048e)) (q (w 0x134631d813912f5 0x1a142548a111415 0x1d3414187610afa 0x11c432680b109a2) (w 0x189c348813707ba 0x17bc186413781ea 0x10641628a5b05d2 0xa440d581b1051a)))))))) (q (q (q (q (q (q (q (w 0xba42f644f787ca 0x296c20c82c510e2 0xf94148828d0356 0x189c12384f68abf) (w 0x187209bc0f5026e 0x4de09b82470f12 0x11c4326885d09a1 0xeb4313841707ba)) (q (w 0x11c634885290aaa 0xba416288a313d1 0x11c431383e50832 0x1d4a174c0f5026e) (w 0x1acc066808f010e 0x103c446861b0162 0x14a42aa830b1006 0x137420b44718c5a))) (q (q (w 0x155424683ad09ae 0x992268c5290dc6 0x106c1f183df060e 0x55a26ec3ad082e) (w 0x21426b86b3031a 0x13742ac8881091a 0x14dc3f782570c82 0x9a426887890466)) (q (w 0x4dc23881b3051e 0x63607a8a9505d2 0xee54a83e50075 0xf9420c83030165) (w 0x4dc174818d0076 0x6cc39f403b81ea 0x1e9417688388167 0x26c089823c826f)))) (q (q (q (w 0x3cc53c813d011a 0x136c16382b7016e 0x23625588390a4a 0x19f204dc1390cf5) (w 0xec31180f50166 0x236046809a8167 0x6cc26b84a91535 0x3d433e8a810c46)) (q (w 0x155440186e3091a 0xec05986830a52 0x286441c867a81e7 0x28443c82bf001a) (w 0x128c250852b013e 0x15544598881091a 0x20e404d41138ab2 0x19f40d980f3091a))) (q (q (w 0x3d401d81df0c46 0x200c171808c8137 0x14dc0ef809b0ab2 0x6cc07980b31502) (w 0xec31180f50cfa 0xc00085e8811b 0x20e43fd855d146a 0xa3c31e829109ae)) (q (w 0x206a000c1b3091a 0x1924001c2771222 0x3c408281090e3a 0x154c2818507069a) (w 0x23431b81130002 0x6cc07980b31502 0xec31180f50cfa 0xa340d78a6c8003))))) (q (q (q (q (w 0x2224147403b8522 0x854046ca2504e6 0xd6426785830c5a 0x1fec37085568137) (w 0x2ce148828f048e 0x23c067801101ad 0x17b418386ee81af 0x3ce14880b3048e)) (q (w 0x8d406e80d700b5 0x2d645e80b481eb 0x230a029c05310d1 0x178412b863d10e2) (w 0x281a089c3e50abe 0x6c4147826d04e6 0xf9443884190bee 0x8561f285e0831b))) (q (q (w 0x8f612b81ab0521 0x3ca171c3e50589 0x105a174c3ad0766 0x582176c3df0766) (w 0x92c2e88161816e 0x2194181828f04ae 0xb1420c81b30f12 0x11c62c18660869b)) (q (w 0xb141a6865b0226 0x1fea089c2ed0a6e 0x26a0b0c25702c2 0x104c000865b0226) (w 0x196c1f284708227 0x44e20980010226 0x3341b28037113d 0x8d406b8a470192)))) (q (q (q (w 0x6bc3fd86f5051a 0x21942f680b30352 0x105c1d68a5305da 0x186a059c4190606) (w 0x6a438787fb0076 0x106c4fc82e90952 0x294c2f685290a6e 0x1bd407a828c85d3)) (q (w 0x17b40d481af0ff6 0x3d652985c90b62 0x3d41488161051d 0x14dc2f682e9082a) (w 0xf74294830b14a6 0x95c125826482c3 0x5840d98789051e 0x165c29480b307c6))) (q (q (w 0xbb408984cf14a6 0x104c00085110a6e 0x104c04d80008167 0xb8c10a818c8137) (w 0x160c267809b0cc2 0x2cc54a84130002 0x105c1d988648137 0xedc3fd40b38832)) (q (w 0x190a089c5ed0076 0x1fec01d4161932e 0xeb41238a82831b 0x262c2c182659052) (w 0x44a171c4970a52 0xecc44f42e994a6 0x105c162836505ca 0xc2452842e58832)))))) (q (q (q (q (q (w 0x16bc02b82e50be2 0x4c04387b70b3e 0x33404d813500af 0x2c406480cd0df2) (w 0x434227850085cb 0x98c477874c8613 0x2a8c1a6c1d30446 0xc9404a85ac889f)) (q (w 0xa8c1b080c9019a 0x12b422a42a386ca 0x13f40e5825d0612 0x540f281e709f2) (w 0x2441d980cf0b5a 0xc8c04a889e8397 0xdc16283610192 0xa8c0668365060a))) (q (q (w 0x1444f341e58832 0x24417680cf0bee 0xd7a12ec0ab0542 0x79412e83058d9a) (w 0x26c09a8419058a 0xc8e17286428613 0x4d41ad82810395 0x29c294830b0136)) (q (w 0xb1418280ab015e 0x105c18582a30646 0xc24294809b026a 0xd9401b80568157) (w 0x18c201bc0cd0192 0x9740f240578156 0x1064162809b026a 0x78c2ec86f08157)))) (q (q (q (w 0x2cc26981a9051a 0x106439e82530122 0x1b341af80ab0167 0x165c14381368157) (w 0x23426782f31202 0x15c0558641042a 0xb1420c84130a22 0x1a1202bc417075a)) (q (w 0x105c1d6898b0166 0x2ae09c80570c72 0x1a2c10a82c902d9 0x4e402b86390156) (w 0x542f9803880af 0x324067835d148e 0x17c415b85c50122 0x294c01cc3df07c6))) (q (q (w 0x4d41df80388157 0xe602b82e50136 0x2bc03580150ba9 0x33c35f8185039a) (w 0xa340f381e30192 0x106c39e82530122 0x2ac04d81350072 0x26c09a82e500ae)) (q (w 0xf8c52989f88073 0x1b9426b406b87be 0x17242ff80f50522 0xc2c0358415060e) (w 0x15fc2c184a90c76 0x1904140888d0a52 0xb9429b80390c5e 0xf7c1f183e507ba))))) (q (q (q (q (w 0x27440f1403980ae 0x24452981af0352 0x1cf2035c4db04a6 0xc2c035841501ea) (w 0x15fc2c184a90d0a 0x1a2c140888d0a52 0xf7c01c864b0c72 0x15c1ee83e507c6)) (q (w 0x20fa01cc2e50272 0xc8c111883312d2 0xe409a8037014e 0x23432840578136) (w 0x16ca035c05705ca 0x2ce55180ab8446 0x1494143851d01e5 0x12ac17987a51202))) (q (q (w 0x2cc328806b042a 0xb1401b83ad014e 0x4d402b8419082e 0x15e01c82e50136) (w 0x26c01c844f0645 0x3ce13b83ee80d7 0x194430589110165 0x26c02b83e500d6)) (q (w 0xda02bc03905ca 0x4d434280d1014e 0x2ce1a686d480d7 0x29c068808d0d15) (w 0x4d403580b3006e 0x1552035c417075a 0x344055868b0a96 0x113c2cb8037014e)))) (q (q (q (w 0x105c1d6806b099e 0x15c09a84130a22 0x26c01c83230446 0x1a2c48880d0806f) (w 0x182c01b83e5089e 0x15c01c809b0646 0x125c132898a806f 0xf401b40398a52)) (q (w 0x75435b850e80af 0x1ae29486a904c2 0x782046c0910f99 0x176427681630952) (w 0xc040d1888914b6 0xa4414682b70bda 0xbb410a8419058a 0xb8c33083e504a6))) (q (q (w 0x125c01b846f0c62 0x239408e814a8157 0x40455182610e9a 0x11bc04d80ab0446) (w 0x16fa01bc323006e 0x1afc0f381cd015e 0x94c04881e30192 0x2be53f80ce8157)) (q (w 0x2ae12980910156 0x4e201bc03700ad 0xbe4158804901a2 0xc8c01b8a031346) (w 0x1a6201bc3590136 0x188c4e686491446 0x601b867b0002 0x247402bc2471281))))))) (q (q (q (q (q (q (w 0x286c32184970b22 0xdc32b40018002 0xee406585a6806f 0xa34148826d1176) (w 0xa440d886148137 0x91c38a84b701da 0xf4447b852b130e 0x2cc55289e28167)) (q (w 0x23dc28185050c3a 0xdc1e88497130e 0x130c0c784ee8167 0x24444ae82770e66) (w 0xa6c38a830f093e 0x23dc282852b03e6 0x40598497130e 0x601b859107a2))) (q (q (w 0x1ba424688390cc1 0x6cc1488247123a 0xf44000861d0cb6 0x5bc14840b3806e) (w 0x25c41638919016e 0x12ac0d985251072 0x161430e865b0cc2 0x454a85370166)) (q (w 0x882000c659006e 0x114443b40b3817e 0x632065c0b104e2 0x2c408b80c90772) (w 0x3ec079800c81a3 0x91c4ca8275013e 0x18ec111860b051a 0x164435040f38c9a)))) (q (q (q (w 0x1734248883881eb 0x46450285c3035e 0x2ae09a80aa822f 0x5540d4872f0965) (w 0x4de13981168233 0x342055c0ab0001 0x3d432d8a09022a 0x3420aac0370162)) (q (w 0x3d432d8155095e 0x58431840d1806e 0xdc06889fa82ab 0x27c1f7800c81a3) (w 0x9a43058223132e 0x3ce079864d0c76 0x46453088a3022d 0x12ac29282a106ba))) (q (q (w 0xfac1368136822f 0x114c27a8aa90d6a 0x5543f6811708b2 0x3cc255879d0a4a) (w 0x14dc05580d10196 0x401b80f5026a 0x401b80f5007a 0x9c423540018cb2)) (q (w 0x32e3c4865a8157 0x2059c12d0165 0x11040fd40d18272 0x3d614d844881e7) (w 0x10e423c849709d5 0x42407a41178b22 0x1d3408b80ca81eb 0x1982065c61d048e))))) (q (q (q (q (w 0x261c374865b073a 0x45e30e83d10196 0x3c408281090005 0x29c455400383a6) (w 0x284064800d051e 0xc4458085013e 0x261c54a865b0366 0x45c32181d30196)) (q (w 0x428880d10c3a 0x552001c03707a2 0x1ac33081df0156 0x344549847d0bf2) (w 0xde00084390006 0x91c0f7878b0295 0x2a8c05586428197 0x27c00681250196))) (q (q (w 0x2a4c0358661006e 0x1fc42fc80d10202 0x421c800308fa 0x118c17c84ca8003) (w 0x1414399837f0336 0x145a001c57b0afa 0xde24182270d62 0xdda035c385129d)) (q (w 0x25ca055c3270702 0x32e10f8a1f04d2 0x2132068c48513f9 0x11ec23241178976) (w 0xdfc193838e8233 0x163435e412586fa 0x5561ff8396826f 0x12ec1b788150561)))) (q (q (q (w 0x5862338469043a 0x119c232804b025d 0xaf447b8318825f 0x3b4217852b0576) (w 0x8820b1c3cb0866 0x297c2b0416d8096 0x73617c84ee8397 0x77e21c85eb08d9)) (q (w 0x58a0f0c2f1057d 0x12c42b241e587e6 0xaa423241f387ce 0x4c0644215898a) (w 0x6ac46a4013819a 0x2484127814484bb 0x9d61fc8a6484cb 0x15642ab85290b2d))) (q (q (w 0x46621c81188543 0x141428e887d06f1 0xb1628689428547 0xb26084882f0e71) (w 0xcec01980170ee9 0xb8e06480cf067e 0xcbc0ed80bd0105 0xb9644a828e8107)) (q (w 0x3340e780350e89 0xb9410182070026 0x164c4a441cf90da 0x191c00e864485db) (w 0x1744301849485e7 0xc2623d8446860b 0x4a42ed819d1401 0x120c4c1431982b2)))))) (q (q (q (q (q (w 0x8c3a54323844e 0x13e439d844a869b 0x9540f381e301e2 0x74000866483c7) (w 0xd7620182be86b7 0xa9615285e70289 0xfb21afc4971211 0x1284224422b8456)) (q (w 0xefe29489ce872f 0x3a417d82ff1375 0xfae190833a87bf 0xcea1f6c2f10565) (w 0x14a42bf43ef8fae 0x114a1ffc57d0b32 0x1e6220ac45511ce 0xfe4402443384d2))) (q (q (w 0x119c4a788188883 0xfba227c47b100e 0xf1c1f744518126 0x11ae061898488b3) (w 0xdda17bc2f70561 0x16043cb4471870a 0x127e0e989e48923 0x12b604580970b4d)) (q (w 0x11a4232819b0999 0xd4e1c183528963 0x77a238c3f908e1 0x97c39644b39062) (w 0xfcc4a844b7875a 0x143c1d582be8987 0x25aa268c4390552 0x3d4445844708f2)))) (q (q (q (w 0x10e44cb829b0212 0x7b4375844889b7 0x1414194878489bb 0x7c40f6880306aa) (w 0x13ae00e81390cd2 0x13be4d2832b00f1 0x77c264871509d5 0x13de296852b02be)) (q (w 0x154c26283d10b2d 0x10fc21e84eb0aae 0x4b4236846908f2 0x10e427b8411001a) (w 0x8b40f681050212 0x14bc4c4422d8202 0x58e2c28162887b 0x45a275c3bb0d2d))) (q (q (w 0x126422144f78552 0xd4a280c48509fb 0xae193802f0056 0xd4e23282fd06ed) (w 0x145e17c82fd06f9 0x202a023c04711ad 0xb9c18645258552 0x18ca2a5c41b082e)) (q (w 0x157619e833b0526 0x10ba2afc3f31301 0x78a2b1c30f0b26 0x10e418441e38526) (w 0x101620287148613 0x167e195809f06a1 0x106a2d7c58b1139 0xd922d8c3bb0d46))))) (q (q (q (q (w 0xd9605889c9104a 0x276a2d9c19d02bd 0x206450045bf87ca 0x237a18cc36f0632) (w 0x6cc38f45238a46 0x258447984708b87 0x5fc2d944718a0a 0x16ce11b84f309e2)) (q (w 0xd322e2c2fb1465 0x40c222844705b2 0x10162058404869b 0x464233804b05ed) (w 0x52217bc47b0872 0x52623284670096 0x1726478896d0565 0x1aaa2e6c0c306fd))) (q (q (w 0x175617a82f10d72 0x11422ecc8fb0a7d 0xb8a228c3c704b6 0x137c2aa45db8126) (w 0x102c15f45e18aae 0x17ae00d87728bd3 0x17b619c833b0586 0x85e286821706fd)) (q (w 0x17c625f8409110d 0x87227bc47909ed 0x24f22f9c1db017a 0xafa2fbc9550e62) (w 0x34c43545f9879e 0x182e0b2828e81a7 0x186e13881cf1282 0x2292312c52f11b1)))) (q (q (q (w 0x160c470462f8536 0x269c0ce87408c67 0x160c31bc5290af6 0x30606082aa8c73) (w 0x72a155c3c90bf1 0x67426641cb8956 0xa416d829c8c77 0x8dc0b981908c83)) (q (w 0x25400a86ec8323 0xcc429940158ffa 0x7dc1098284812b 0x674110428583a6) (w 0xcc6094881d033b 0x2c21c89c508d1 0x83c0fb4533865e 0x111a107c1d3046e))) (q (q (w 0x91434e81ed03ea 0xcac28280090872 0x119a03fc07f065e 0x1ec03f820f0a66) (w 0x2f4158407f8872 0x11a4233822105f2 0x1fc287823f0016 0x1f42107c43903a6)) (q (w 0x27c03a869d03e2 0x8e411f820f050a 0x10e403f850f00f2 0x27c3e8407f83a6) (w 0x414222817f03f6 0x74c21c812902be 0x126c31d420f80fe 0x57c0f88573088a)))))))))) (q (q (q (q (w 0xcc4110821d0a1e 0x1fc0e9807500f6 0x83c233846905f2 0x5fc0fd407b8872) (w 0xcc2107c105088a 0x1ec107815f0172 0x1ee0e9843900fe 0x1fe08487d107e1)) (q (w 0x7ec0af83331079 0xac43e8849b057a 0x8de0038109088a 0x1b5c2f082d70885) (w 0xcc4266874d092e 0x11a42338049055a 0x10e44da81d3025a 0x195a122c07b001a))) (q (q (w 0x16c437a42859382 0x14f41f083e704b2 0xeec3c6826d04e6 0xa14331866f109e) (w 0x11a2139c6610a3e 0x4a440e84c90562 0x4243e881fb0e9a 0x74c21c8245000e)) (q (w 0x19dc4978680848b 0x9cc12286970cd6 0x129c130815e84e7 0x1f4414c820f03f6) (w 0x42411b8447088a 0x119440e812d001a 0x1ec0e9843908ce 0x2043a6859a846f)))) (q (q (q (w 0x279429484c70dfa 0x74c21c89b5048a 0x26cc2224081846e 0xccc15d84a70e92) (w 0x74c21c878f0a1e 0x8dc25c808100f6 0x4143e8820e848b 0x10ba142c1d30872)) (q (w 0xa7422184df09c2 0xccc1d2839f0576 0xe2c139823f0a1e 0x12440c82250442) (w 0x10e40968469102a 0x8dc254807b03a6 0x9140af807b001a 0xe7c21742d7850a))) (q (w 0x138428782bf074a 0x129c11c84bb09be 0xa640fd82730716 0x111c22287d1044a) (w 0x91416b810900fe 0x12a40e9843902be 0x1fe1428081046e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(1,633902377990552206066352316566),(2,3173083187703512612868),(9,180229),(10,3691421701),(12,468396903785209861),(14,16979255381),(19,98967322140813),(21,1121514519010779269),(27,9408961000904961892502),(28,9445881522748665954401),(29,222108932603959),(30,131956831363177),(32,9187518997881305768086),(35,70126220951332925597876375),(41,335877),(42,9664012297),(43,12684615735),(48,539804728798110070748749037703),(51,113260906021007),(52,6980034645),(53,1148554809748234455),(54,6494042131851214160008),(55,594274089346039146732810502280),(59,1121523314164293729),(60,124258908332187),(61,1044962119425368211),(62,7583809577),(63,70126220897297426718040238),(65,968374535534575763),(68,2089231806845364757556692634476548),(70,12282282037),(74,1017933924859789459),(77,4685864840877907689476),(81,12080816263),(85,1013431976379195590),(87,32988905766917),(89,1040435979809603719),(90,15089860038491833032708),(91,4575283472122610548780),(96,999917328870793351),(101,534855083523314634201018392686),(104,139104932995288),(105,968376736168444051),(107,4026744837),(114,8818584112558756855958),(121,8744644003431160627348),(122,1062973771169046661),(123,10773281375254831497220),(137,508956241151230007),(139,1085495069048955078),(140,136905171460294),(141,3763527634444456624148),(146,9150593988936689303702),(151,71939646596776408078729384),(155,9335174030110903410785),(156,15503622231),(157,4026867729),(159,88255421988844984502124548),(161,1080943082385776676),(162,217707194990636),(163,53332018872340),(164,71939646596776408280121521),(167,9335097437577800917128),(168,6382978816356022435886),(170,8302025743848468381841),(171,4648863265240792809516),(176,4888635188482085977067278801715366),(177,9408979012007554146520),(180,508967238012370989),(182,7342659925882862485639),(184,8707908162161353302184),(186,9445818464106941382829),(188,140203907670182),(197,68726725247029),(198,222108932562990),(200,12819341489),(201,1040432681274671254),(202,1144046262788145329),(206,8818367923833254756502),(214,4026900497),(218,92368641335345),(223,77380144848956864553394321),(225,131953274978448),(226,1148557009912176828),(229,4685981958661636341798),(230,77380144848943670346965168),(231,34088551809046),(232,47832447107091),(239,8781690619463804051628),(240,119860794851527),(241,1044903837657636884),(242,9445872500154771898583),(249,572019281593229374),(250,8560307180278472016004),(263,8560307163234766790804),(266,9408884439714182652111),(267,8191322751510859112615),(277,3542202753600629358668),(278,42041865976272350850332121843555565655),(283,71939646596769813022302389),(286,368681),(288,4649007398023202455628),(289,77077802650513628523192454),(295,8389361723),(302,8388976681),(306,217711691661358),(314,1148557008301646014),(315,12819292332),(316,140203706269883),(317,17114325164),(322,8560329698275669483693),(324,1153061707440439475),(336,76473708756679523212951740),(337,9261238420729274294334),(338,25994783133577488414113798),(339,98530332310453589293457414),(341,123709890928846),(347,224306412503116),(354,972894631259168916),(356,8560248618089079537797),(357,563017029469773901),(362,8855482114753982767310),(369,414377900197380116),(370,34088551833622),(372,508960090247249975),(374,1121528813870391512),(377,1139528367697477686),(379,633900564528076345723970044064),(386,4575283464424686731308),(388,136904701411492),(389,9335178463333262827537),(394,1148550411231920273),(396,42207857218949957066952125215829057702),(401,9187518980837935972488),(408,8560329682332415287446),(422,76171182117836389304574085),(425,574474002033400409435856822470),(429,1139533859148005463),(430,1148540514956067020),(431,139104396042404),(434,8560329705966277419063),(436,828761849185280148),(440,7583793169),(442,14966907031),(445,972895731106570390),(458,9445872513349314060476),(459,1139534964297597092),(460,52232909922324),(462,69826572116009),(468,13221855373),(471,9445872513898734067886),(475,7583752239),(476,27179261958),(479,140204713058492),(482,10847144917140509089798),(492,138553499295951),(495,77077212323189069018562710),(500,906210496653181138926179958844),(501,50583239294995),(502,126457864577158),(503,563000536660934676),(504,828761849185075333),(511,77078171666487937311948990),(514,122609976647877),(520,1126024165952250003),(522,98531513050719486512644174),(536,8560307184677793996933),(537,12818817077),(538,455617247499249269109257125975),(541,131956831232041),(542,1148542164492001458),(544,1148541614467752086),(551,616566683636709953929399877798),(552,1024085),(556,68725181480980),(560,9408961004756541432034),(565,1148536114761842854),(568,5172635970095348083144870864814295),(583,68727664943149),(584,9408979025202364735701),(591,9408979012556504359093),(598,222656809050118),(600,76775645027646455489872070),(601,571988146840934169516193472684),(603,14832082997),(609,8302021240249378291847),(616,69823399128564615236436123),(621,5111781308203031810006233843400837),(622,9261283446282805256373),(628,77380144848956864553672879),(629,9372080965826292457557),(631,8338887690853832376467),(635,132506655056079),(638,1085495068713394372),(640,1121528813534683332),(651,1076479072627450006),(652,140204713058529),(657,1040453574210543748),(658,8523409190731657134287),(659,69826370846779),(668,68726725247027),(677,12396716474023572766736),(686,77380587593251809158144020),(687,1013430327178879126),(689,75264524615086170844102863),(692,16912982191),(693,1153058409375260853),(718,213856219611140),(719,990910679572979859),(720,99516876472454),(721,136903762026582),(722,213858904293420),(723,222652312633348),(724,77682782190773638266167432),(725,81919790981188),(726,1475820599486753849348),(727,77077913376038260135559344),(728,68725986992205),(729,77380144830929270763659440),(730,3318029),(731,626467785914823264191076696196),(732,139105066664108),(734,3252517),(735,38387195238940656766623766),(736,3186983),(737,8389533737),(738,15436669071),(739,216057927548972),(740,77077507502626044578029774),(741,136903760986196),(742,999917328870719671),(743,222105241501740),(744,224854020571180),(746,77380661294731738014687439),(747,9408979020803646873781),(748,8560172045896539406396),(749,50583239770188),(750,53332153114644),(751,3252549),(755,3252551),(756,122610177990860),(757,405366852517666837),(758,3394606280263768612942),(759,3318097),(760,1148557009375387855),(761,968375087236694163),(762,18135842856281024290144260),(763,9187478466036428349572),(764,1013431426824708302),(765,1148538315932745878),(766,9408668240540568223894),(768,2990417),(770,201766424133708),(771,69826572115985),(772,33854018585804027250196524),(773,4161249325),(774,9187518950048657055799),(775,846777897163571333),(776,131952670801969),(781,8523276310),(786,77380661375804228358594766),(791,990910129816895621),(793,1148557009375371469),(795,1153061709319749852),(796,1148557009375445212),(797,1144046262788145343),(798,8523210793),(799,224855832305670),(800,14228693133),(845,5704687638),(847,69827377741886),(850,69825297276990),(851,46733271195701),(852,77077581330138582339649705),(853,9408812373322977894598),(854,3837386676579804168214),(855,5838807047),(857,5838921748),(861,1153060609606951132),(863,3557138452),(865,9445872513349314060436),(866,34088551882774),(868,140202699505868),(869,450613),(871,1035932930072174726),(872,1148557009912430812),(873,1044959372122824868),(876,1148557009912398040),(877,4464621033075656753200),(878,1148519072331514006),(879,418881500093194260),(887,626473224678613069076175126576),(890,3320765255823988736044),(891,117110136283270),(892,47832446869511),(893,1139534964834541732),(894,140200551833772),(895,1148557009912398008),(896,1153058409375244457),(897,824256599484973116),(898,69825498669118),(899,950360688727212182),(900,4685981960860659482665),(901,69825498677335),(902,563003283761954828),(903,1148555359906676919),(904,117111210000518),(905,68725986992181),(906,119861063303365),(907,131949918609449),(908,108312969494662),(909,69827377725500),(910,8523276336),(911,1024048),(912,8117549295912521187534),(914,69822679760934),(915,32989040254996),(916,9408915964911037358277),(917,68723033915428),(921,1130507972356915350),(922,633901773896662857967140806837),(923,69825498636343),(924,1044959372659425413),(928,1153061709319880926),(929,28715308994614063085436932),(930,2140029502323630850052),(931,824256599484235796),(932,9298240004618700030148),(934,139100905971886),(935,972895731106103391),(936,972895731307806868),(938,92370050818182),(939,8389402704),(940,76171182117836391251017861),(941,100615448477828),(942,828762948898160788),(943,846777897297813668),(944,1153061709319823535),(945,108308070047826),(946,79172421296209),(947,99517816225964),(948,1139538264241840292),(949,1013430327178879174),(950,130300517498972),(951,828762948898046100),(952,1126024165750956215),(953,405366852517666820),(955,563000534983155732),(956,1139534965237235890),(957,591805464999363113123472277637),(958,6510256181),(959,1139548159443697837),(960,8389320789),(961,69822679752751),(963,91817744195634),(964,7583793193),(965,1450044),(966,68725987065941),(967,140204578291884),(968,68725986992208),(969,2751627281),(970,77682819084261787967070377),(971,1153058409375523029),(973,47832917008422),(975,1148557009912471759),(976,8389042224),(977,75264155684703895750516887),(979,508963935249285128),(980,30240126844950),(981,972894631594008597),(982,8389058613),(983,633901772789628503022449770646),(984,1237000),(986,2751643665),(987,218254266122244),(988,5704704053),(989,75868175800576053846638739),(990,47834259308599),(991,76775645027646455489609894),(992,1144052860663316653),(993,8560307153885360521301),(994,116562259910788),(995,1017933926738911410),(996,1139547610023633080),(997,8707908162161353261224),(999,1139547611097366716),(1000,1044959372592316565),(1001,563009333223923732),(1002,1121528813870391480),(1004,563000536661000252),(1005,127558852591782),(1006,1121500773102297238),(1008,1139538264241578148),(1009,6510256196),(1010,100064081879081),(1012,572008833883758630),(1013,3691323399),(1014,1220630),(1017,6510329941),(1018,67707520536675951590867080),(1019,8892375605650314879142),(1020,8389492828),(1021,27112480814),(1023,1139532216055480524),(1024,990910679572709509),(1025,139103053717710),(1027,136904701427878),(1028,77077544414117043620905126),(1030,972895730301067411),(1031,140754200355000),(1032,1153061709118447806),(1033,8389304402),(1035,5192920848324896149784143857320140),(1036,1144046262788087982),(1039,572025878461669447),(1040,8597155632980245651604),(1041,136904701575352),(1043,126451958226985),(1044,1153060609606951100),(1045,1044962122310688903),(1046,1022420481855627428),(1047,1022418282630906004),(1048,1076461478293684399),(1049,828762948898250902),(1050,76473819184913246393303190),(1051,455617248347862551842549194846),(1053,131951059410985),(1056,1139540462862303355),(1057,1080961229026295973),(1058,9445872513350387859624),(1059,14228299911),(1060,1121500773102297223),(1061,9335065929974743187604),(1063,69827377872958),(1064,9445881516150320775340),(1065,138553900974141),(1066,2064445),(1067,131949516365865),(1068,138004548583588),(1071,31131979875570177766735876),(1072,1153061709319749822),(1073,255033179546539802133392408580),(1074,1837530776884428881),(1075,1130522268155822230),(1078,4161200147),(1079,53332421550148),(1081,69825498669141),(1082,1153061709319692478),(1084,9445872497403442348204),(1085,1139534415213011077),(1087,1148557008704381135),(1089,8389115963),(1090,62128917225549),(1095,1148557009375445182),(1096,4685941425713019543593),(1097,118209782145156),(1099,68725651152941),(1100,1135029716073300092),(1101,5704589317),(1104,126455112474729),(1106,990910129817288852),(1108,8523849787),(1110,9408681751339047633046),(1111,968378385771675814),(1112,76170591758970140204089492),(1114,1148557009375387829),(1115,508963938873499696),(1116,68725584339004),(1117,222105241526313),(1119,8892375605650314944687),(1120,999917329072046230),(1122,50583642480708),(1123,139105066926284),(1124,7674638251220450508936),(1125,549710667369743584149977751590),(1126,1153061708514443436),(1127,14967038078),(1128,1148557009912430780),(1129,999917328869679127),(1131,70126220951332925597876358),(1132,77380661420845722727334094),(1133,77380661434356521609445582),(1134,1144052860663341242),(1135,8523395679932774531204),(1137,1144046262788169902),(1140,200665972908036),(1141,277331515423093440838376136765),(1142,56628540227631),(1146,828762947890700311),(1148,9335137995813507465384),(1150,1153060609606516909),(1151,131404995559591),(1153,1085495068713197741),(1154,468430988847120391),(1155,9187550532977523703905),(1156,132506990731428),(1157,140204444623032),(1158,136905037242564),(1159,100615448576132),(1160,12282159236),(1161,959367887847833733),(1162,1121523314097315975),(1163,136905171460193),(1165,1008927827197329615),(1167,68725987041367),(1168,8389361709),(1169,131404458352765),(1170,46734747664437),(1171,4169459613796068098093),(1172,137454457340082),(1173,37782068160772245918105604),(1174,8523849820),(1175,69825498636373),(1176,1153061708514443439),(1177,9445881521099398504670),(1178,9445881516150522241214),(1179,5704687666),(1180,1067452079008948356),(1181,1153061708514320574),(1183,1148557009912316094),(1184,8523317303),(1185,972894631594926228),(1186,69827377741879),(1187,1153058409979633880),(1188,140754200355032),(1189,69827377422384),(1190,572025879736934455),(1191,1148554809748234456),(1192,999917878962176135),(1193,999917878962151559),(1194,1121518367436087431),(1195,1040453574143393927),(1196,1121528813937500375),(1197,1139543212446990500),(1199,986407079945396372),(1200,1130525566757953671),(1201,1024062),(1202,77380144857966262831538351),(1203,127006747730084),(1205,1135039063399170237),(1207,1121523315305283753),(1208,508967238012370985),(1210,8523849783),(1211,1153060609606950973),(1212,1548350),(1214,69521425955105635693084806),(1215,120411020517526),(1216,999919528296767638),(1218,1148518522240155798),(1219,1139543211977179324),(1221,140204713058524),(1222,1139547611097522360),(1223,27112431657),(1224,1148557009039925468),(1225,7342632904285098229892),(1228,8560307183028324827285),(1229,1153058409375604949),(1230,76171182117836391183908996),(1231,1153060609002856636),(1232,1148557009174143198),(1233,127006882062505),(1234,959366236768223379),(1236,1017926228882333860),(1237,631424986754742959875395158166),(1238,8707908162164105093333),(1239,140204444541135),(1240,1148554809680715873),(1242,1139538264241643693),(1243,136903694680233),(1244,1148554810352271544),(1246,1130525566757953686),(1247,1148554809748234424),(1248,572025879535558743),(1249,572010484829167671),(1251,1139547611097522392),(1253,1148554810352263394),(1257,1139534415213011092),(1258,8389533741),(1259,77380144848951916751347888),(1260,1153060606586691772),(1262,121510263562405),(1263,5839044627),(1264,1139547611097129129),(1269,8389304373),(1270,77380661420846272550281435),(1271,9482775003198496850098),(1272,1148555359436914863),(1273,1148557009912447198),(1274,9408852905719624155286),(1275,1139534415213011140),(1279,136903694672041),(1281,130857387352233),(1286,139103322218702),(1287,9187518981388631425159),(1289,1071984270166999175),(1290,8707908154466382413956),(1291,46732801130504),(1292,1040455772629491847),(1294,9187491977934352736390),(1296,27203708975712865310138412),(1299,68726725238869),(1300,126457663250599),(1301,70124929224335269256724533),(1302,1139547610493157502),(1303,69827377856572),(1304,46733808074805),(1307,3691151379),(1308,34088820334630),(1309,68725584339012),(1310,4132561606655657492524),(1312,8523726907),(1314,468400752277356551),(1316,1639378441399312428),(1317,117661570228375),(1319,9408915964910768808070),(1321,7584096333),(1322,1564732),(1323,75566387103578757971460242),(1324,1013431976379195575),(1325,222109872152620),(1326,8560329705973257527431),(1329,824256600089084054),(1331,52232909922372),(1332,572025877991931983),(1334,222105577119788),(1336,69827176546359),(1337,1085491219885859022),(1338,132506252427473),(1339,436899747228983351),(1341,1139534963693428900),(1342,9335070436322008604836),(1346,132506990731460),(1347,17114587340),(1348,4649011904371877314631),(1349,116561924366471),(1350,1819522972827181097),(1351,132506319167657),(1352,132504305901737),(1353,127006747828393),(1354,131952670613609),(1358,1153061709319626942),(1360,591805464999363113123472277638),(1361,103366375415977),(1363,1153061709319610556),(1366,1148545463831945391),(1367,1153061709319774389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610125,get4 s2610125 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610125 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13241988a4b08d1 0x74c21c807f0252 0x13f415f407f846e 0x8fc28783290e2a) (w 0x118c15880490442 0x22fc481815f03a6 0x20625d807f0872 0x3211bc12d0b41)) (q (w 0x4b411b82458e72 0x1ec0408469046f 0x912040c07f0872 0x119a122c00d0212) (w 0x1fc03d8439046e 0x83c1a28446846f 0x15cc37e850f020a 0x12419882211032))) (q (q (w 0x10e4122812d08d2 0x8dc03f807b03a6 0x91203fc2370102 0x2972040c43900f6) (w 0x12ec2534237855e 0x7ec22282bf04c2 0x3401687190532 0x168422342738872)) (q (w 0xa140af87c704e6 0x74c23484650252 0x1fc11b808100f6 0x151c25342738872) (w 0x57c28781290fee 0x7ec15f87c7065a 0x111c22287d10532 0x74c142800d0212)))) (q (q (q (w 0x10e411b808100f6 0x1ee03f82730552 0x129425086fd0a69 0x20a03fc2bb047e) (w 0x11e432d408183e2 0xcb43bc427380f6 0xafc14c8396850b 0x1f430e42d78212)) (q (w 0x3405e822104d2 0x74c21c828505ae 0xabc03d845f08fa 0x7ea195c2730552) (w 0x42414c84dd0fda 0x2f41b9800d0a1e 0x10e410c8221014e 0xabc03d845f03a6))) (q (q (w 0xe5c2528276872f 0x42414c8448873f 0x74c1088984874b 0x143c11f85350be6) (w 0xe7c1d2800d065e 0x1ec22f81d30872 0xe5c19582bb055e 0xb44b584488423)) (q (w 0x264c08483f10c1e 0x11e40e984390be6 0x1d1a1cbc07b08be 0x7ec12381d30126) (w 0x10e40848449005a 0xb603d845f03a6 0xcbc26880810891 0x10e4016800d053a))))) (q (q (q (q (w 0x8441cb82af03a6 0x215429d402d8656 0xcb4287851d0cbe 0x844016848d057e) (w 0xcac15481d30872 0x1a432a402d8ca6 0xb403d846f0103 0x1243ad402d8ca6)) (q (w 0x42408282770442 0x3b41c6421183a6 0x29f406a835701ce 0x2e4006829b09b6) (w 0xaf417d81a10386 0xdd402482b10572 0x86411081ef03da 0x74c21c815d04fa))) (q (q (w 0xb422d847d08f6 0x39e03d847908be 0xac415c84db0eb5 0x86411081ef0092) (w 0x117c016847b03a6 0x68603d80e70e9a 0xa2c0d989630c55 0x39c3a681a104d2)) (q (w 0x9cc03d847d048e 0x11f40d9861c81cf 0x18aa0d0c27300f6 0x1ba0e1c0010e3e) (w 0x50c1aa842300ba 0x10fc0828755071a 0x7ec41084db01e2 0x1bdc18d82b905e2)))) (q (q (q (w 0x29c02483630562 0x414f847b03a6 0x39c0d0846f0386 0x1ec23e8479005a) (w 0x9a442a828a80bb 0x74c000805d0442 0x684016807b08be 0x195403d847b0cba)) (q (w 0x1be108844880bb 0x3d41d082dd057d 0x1fc03740e78c5e 0x269411084d1052e) (w 0x143c073800d017a 0xabc15483270dee 0x10e422f802d00ba 0x14d2016c07b03a6))) (q (q (w 0xa5c1aa83d5081a 0xeac2f483ab064e 0x2f44d284ef06fe 0x74c193850f005a) (w 0xb744b5405d8872 0x42407a81fb0a8a 0x15c431d406f8c5e 0xdfc236822105fa)) (q (w 0x1ba03fc0c5025a 0x27c02e406f8142 0x143c03f806f001a 0x11e40e98439064e) (w 0x7ea02ec02d00f6 0x672037c10504c6 0x74c0af81df0252 0x6d4148407f805a)))))) (q (q (q (q (q (w 0x39c29e868e81cf 0xeb4212842700e6 0x4ec30c41438b32 0x10b403980e70c4e) (w 0x16640a1859f0852 0xa04262840f0afa 0x5f402c84490e2a 0x14d4123817f02e6)) (q (w 0x1fc082806f03f6 0x74c4d284ef0756 0x1ec23e847b08f2 0x147404f800b0012) (w 0x57a073c4390822 0x39a0a1c2390966 0x14c440440e78172 0x14d415e84cc82fb))) (q (q (w 0x6742978728833b 0x3d4006812d08da 0x4140fd817f09ba 0x74c21c815902b6) (w 0x39c016807b08f2 0xaec26d890e82ff 0x143c073807f0a6a 0x1ec23d843903a6)) (q (w 0x70e084890e8343 0x8e411f81fb0442 0x39c016817d0342 0x5f621c81d30a1e) (w 0x77c11c85a103f5 0x5fc0be845d025a 0x143c073802d00f6 0xd520bec43903a6)))) (q (q (q (w 0x132438a82bf07aa 0x14b403781df02be 0x143c016817d0a56 0x7da0bec43903a6) (w 0x143c0be83690286 0x50e01681d30872 0x7b413386fb057d 0x70c0fd417d8652)) (q (w 0x57c41884c902fa 0x74c21c81df00fe 0x50e0a180e7005a 0x1a3423e85c30c51) (w 0x5f603d847908f6 0x5f4349822d0df5 0x1ec23d84390cea 0x55a0bec05d005a))) (q (q (w 0x1c7c4b1823d034a 0x6a40d7815682ff 0x5fc313871f12c6 0x91c246865f145e) (w 0x8c421c81fb0892 0x19ca0bfc001052e 0x4340bf86210f4e 0xc402681ff0442)) (q (w 0x17423e810905be 0x74c059800d01ea 0xa5c21c847901ce 0x26a20bfc07b08de) (w 0x1bf405941a1820a 0x4b423681c3899a 0xb403d847903a6 0x6840a1815d0572))))) (q (q (q (q (w 0x1ec20efc439052e 0x9dc018817f009a 0x3d41f882df02fa 0x50c0ef800d0212) (w 0xa5c0d080e703a6 0x5740e140318872 0x2fc03f404d83a6 0x34096846d009a)) (q (w 0x1ec23c80310142 0x68415c80e7005a 0x18ea018c439052e 0x1a5a026c2bf087a) (w 0x1a4400081b30e3e 0x197a0bec6790c5a 0x19520bec17d109e 0x5f60be817f8002))) (q (q (w 0x5f403d847b0cb9 0x74c134804d098a 0x12a4018847908fa 0xb421c812d08da) (w 0x74c059807b00ba 0x131421e82be809b 0x128c130814280bb 0x42407a84db03f6)) (q (w 0xc4026800d0142 0x1ec23d81d30872 0x27d429a403181ce 0x143c1c780790756) (w 0x2f4197880d0106 0x1e62e1865e809b 0x10e4026408384e6 0xb403d847b03a6)))) (q (q (q (w 0xfe42cc404d8062 0x117409682430af2 0x1fc37e85310442 0x11e423e847b03a6) (w 0x24c22c40e780f6 0x8820a1c24701eb 0x4b4316846d1246 0x424082800d01ce)) (q (w 0x74c21c814303f6 0x1884026862b005a 0x1ec237806908fa 0x1a404186210186) (w 0x13603d847d08de 0x13430f85c30cd5 0x1ec23e82730062 0xf1c12d83ee809b))) (q (q (w 0xc403c861f0c56 0x21403d847d04e6 0x30c32a404d809a 0x20c00e86528107) (w 0x187c00e86208107 0x134018808281cf 0x50e04086528107 0xafc13189d90341)) (q (w 0x14b420e83f700fe 0x2034287837f071e 0x20c0a18285065e 0x11bc23d802d0062) (w 0x10e40e9804d00f6 0x11b431d822080ff 0xa1416b800d025a 0xb401880830286))))))) (q (q (q (q (q (q (w 0x13403d846f08f2 0x5f603f843903a6 0x155a0d0c10514f5 0x9da0e1c5530842) (w 0x8843a681c30946 0x14140e9845d0992 0x5f41fb837d06fe 0xc402680830286)) (q (w 0x77e03d846f005a 0x7de02a883b0281 0x196032831100e1 0x7c03281f70c39) (w 0x128c0fd81c1004a 0x1d3400681c30212 0x11b40868129025a 0xdfc1be850503be))) (q (q (w 0xc4041814307ee 0x11bc23c847d005a 0x10e40e9804d00f6 0xeba00fc17d00fe) (w 0x145c236812907ae 0x7c2cb838f10ce 0x50c142817d0572 0x11ec01680310106)) (q (w 0x13403d846f08f2 0x88200fc43903a6 0x34096846d0aea 0x50c142840905ae) (w 0x11bc01680310106 0x10e40e9804d00f6 0x1ba012c01f00fe 0x21fc37e82d7014a)))) (q (q (q (w 0x941be838f04ea 0x50c142807f003e 0xb4018804d0106 0x74c03d846f08f6) (w 0xa04144401f8872 0xf3c1708429130a 0x15d4117821e804b 0x941c6832706fe)) (q (w 0x9c096846d100e 0x268c00f84390892 0x143c2b98220804b 0xafc38a8024805b) (w 0x27d2012c00d017e 0xe2c1c7822f0e0e 0x268c00f80bf004a 0x96006812d100e))) (q (q (w 0x57c37e81d90165 0x11b42638025094a 0x3415f812d0872 0xc638a8442804b) (w 0x2ab407e88ad02bd 0x1b72026c47d12ce 0xe2c38a804d045e 0x4b41578049003e)) (q (w 0x141c104881080cb 0x1184199880f005a 0x1941c3858908f6 0x124157812d0872) (w 0x2432032c00d004a 0x1c5403dc3091272 0xe341c4804100ff 0x124157801f00ca))))) (q (q (q (q (w 0x1972012c00d004a 0x4b436e4065952a 0x1ec11740838092 0x4ea03dc01f0106) (w 0x2494318408384aa 0x19ba059c653063a 0x198c31a86770e26 0x11ec4a785810166)) (q (w 0xa4c00f822f1292 0x94096807b0dba 0x1ee0068049055e 0x2432059c0a30589) (w 0x264c37e822f094a 0x1ec38a80b30442 0x9415f812d003e 0x13203dc00d0092))) (q (q (w 0x3f435440b38e2a 0xb416c81d9088a 0x280c23e8439009a 0x12403d80b30666) (w 0x3415f812d055e 0xb7c16d890c809b 0x20640ae853480f7 0x2fe0d8871e8167)) (q (w 0x14fc0c282c70de9 0x24841278291051a 0x2a144ee835e8277 0x13e4392417d892e) (w 0xfa416686048387 0xe4c28f871b0a76 0x1a7c177851f0a7a 0xf1410241df909e)))) (q (q (q (w 0xfec52c41f78406 0x58e1fa81628407 0x1b0a069c1dd01a5 0x163c1ca41dd8b1e) (w 0x84605082c88413 0x130a08bc479022d 0x10242ea421f865a 0x8be20783de845b)) (q (w 0x16ca118c2a906a5 0x10e422742398322 0x90e13782e4847f 0xa4c19b8a2b0315) (w 0x17ac19d418b84aa 0x23ac46242678672 0xad41da88b9144e 0x63c0974273863a))) (q (q (w 0x27b213ec4ed08ce 0x6b2144c58b0a5e 0x63c23341ad84b2 0x5d2157c5030f1e) (w 0x11bc25c828914ea 0x1b3c2bd42b58b16 0x14bc1fa814d02a6 0xa7400382bf0046)) (q (w 0x3f4279830f0626 0x22840de849b1522 0xad62c5846f056a 0x2144034833504f6) (w 0xcd415a84010b16 0x1d8c54942b580d2 0x144403289eb0c62 0x19632f83c7007a)))))) (q (q (q (q (q (w 0x1a415a801d063a 0x1a400e8064856b 0x4040fa4065863a 0x197a0fac4391526) (w 0x7c31842c5803a 0x197a16bc6430593 0xb7e00e82db8f02 0x29a413983c704cd)) (q (w 0x198432f851f0596 0xc7415a8065099e 0xe4c29e4065803a 0x2b431f42678a42) (w 0x45a15ac0cf019a 0x10e428082bf055a 0xb2e1fc8950822f 0x42408087c504f9))) (q (q (w 0x11e454289090872 0xb86242895884fb 0x2a32172c22912dd 0xbee35786b3095a) (w 0x25f2115c3990455 0xc4628282b912c2 0x57a189c2eb103d 0xcae28581d9151e)) (q (w 0x1e3a19bc2dd1219 0x70c2b04353898e 0x39602380e48387 0x1ab21aac1110f35) (w 0x48c0b0435f8222 0xda6161877282c3 0x235c15c80071339 0x16fa1bac4390962)))) (q (q (q (w 0x101c2bd438d8162 0x89428d43938a5e 0x8760e9821c872b 0x1a221cbc3bd0cd5) (w 0x5e6086811102f2 0x263c2d383b9146d 0x7cc174439f80a6 0x174c0678051036e)) (q (w 0x1fec2d285a70772 0x2a438e87050f06 0x186c1258257015a 0x2b41cf82711282) (w 0x43c22a40518c36 0xdbc4d1410f895e 0x126c0df4037806e 0xadc2498a26836f))) (q (q (w 0x1e3c3b841bf8c06 0x30c00141f382be 0xdfc231857e8007 0x4ee09d841a856f) (w 0x13ec10288d308ad 0x1692102c4ff0636 0x295443a42e984de 0x14a42c189770b06)) (q (w 0xe6400d829486df 0xe8601f8132873f 0x213a1d2c2bd0c49 0x1fcc33743ab84e2) (w 0xf1617584528773 0xf561fa83fd057d 0x70e13881110385 0x240a1efc0a910c5))))) (q (q (q (q (w 0x15ea1f0c43908f2 0x26640fe43e98a5e 0x100c1d243ef905a 0x5c6271817087e3) (w 0x26021fec90b0cc1 0x2b43a1440f8806 0xc8418f80170586 0x1fcc064841b019e)) (q (w 0xef404981470fc6 0x51e20585cc802f 0x124a12fc25f145d 0xc36163830d0c02) (w 0x129a18fc35b0cdd 0x10e41848445052e 0x1086085835b88f6 0x21121b8c3710c25))) (q (q (w 0x524278442582fa 0x1f2a214c42b0293 0x129c14e84450212 0x4ac15882b90e92) (w 0x4bc233846502b2 0x124074442b8872 0x206431d8a1d033e 0x27ac318443d85f2)) (q (w 0x113e23d81f4887f 0x1a9a09bc1370849 0xcac0b044558492 0x10e423d88bf044e) (w 0x18c40e3872a82c3 0x86a195c0f1003e 0x283c00680b90866 0x110c222802f0656)))) (q (q (q (w 0x10e448384df0a26 0xcae00f863108f6 0xd2c1a087bb0821 0xb4405c829d057e) (w 0x1114279802f0e32 0x7c0b081710976 0x2e623d8439120e 0xe2204ac095057d)) (q (w 0x3414d82bf0f8e 0x126c24c815f012a 0x12ec45f84130172 0x25623d8439120e) (w 0x4b448a80490e05 0x7c3188255012a 0x97c33040958656 0x272c04a890d091a))) (q (q (w 0x25600f86310872 0x126c22280f10e55 0x2540e381d902be 0x18c423d8439117e) (w 0x14d204ac65f003e 0xcbc4948379074e 0x8dc449871903b6 0x56c33089c10caa)) (q (w 0x110c22287cb005e 0x2544ff894909be 0x12a400f89cb0cbe 0xbe23d8439120e) (w 0x25630f87890ccd 0xa6c19b40b98536 0x11ec21c84310eb2 0x1c4c017865302e3)))))))) (q (q (q (q (q (q (q (w 0x2520ecc01f0c62 0x7c318871304aa 0x3ac051895e812b 0x24540228049009a) (w 0x76404a8411001a 0x15bc2b6801f13fe 0x11ec21c89070ace 0xbc4a48595135e)) (q (w 0x1f62022c65f0826 0x1e8c02040958316 0x14bc4d7807e8083 0x56421c8411033a) (w 0x1fe00f842102b6 0x1b74203851307d1 0x206401280a38502 0x4b448a82ad0092))) (q (q (w 0x10840ac807f001a 0x104c00f80410712 0xbc23d8439120e 0x1dc1bf4025808a) (w 0xae4266802d0ae2 0xcbc198850f133a 0x8dc449800d03b6 0x10e448380250706)) (q (w 0x96022802f08f6 0xb610d85130af5 0x1bf4286836b06ce 0x10e455681f30f1e) (w 0x1c4c333407788f6 0x1e8432f407f8d1e 0x1c403f812d836a 0x1dc2668195033e)))) (q (q (q (w 0x1ec02289070706 0x11ec20982b905aa 0x2434252802f0872 0xa6418481030042) (w 0x1fe00f8631004a 0x18c418481030259 0x4b60128299003e 0x1a3c31380830c31)) (q (w 0x18c41848103025a 0x940178299003e 0x384071802c8107 0x1434041807300e2) (w 0x7cc3c786fd1086 0xac423484b10252 0x1294081802100fe 0xa6416a890d0612))) (q (q (w 0x11ec21c82b900f6 0x1c022802f0826 0xcb415b402d804a 0x14bc07083890146) (w 0x1334140840700e6 0x104c17f82d5057e 0x11623d8439120e 0x1c2039c2f5062d)) (q (w 0x10e44838073008a 0x2e2022c41308f6 0xc8c32f82550e26 0xb43a487190046) (w 0x24017847b0872 0x7c3188025000e 0x10401b8318804b 0x89c09189ff1346))))) (q (q (q (q (w 0xc62016c47b0872 0xdac0c9402f91fe 0x1f8401bc5411252 0x8dc4078719088a) (w 0x2420988230712 0x94016801f0b6e 0xda004c43908f6 0x85c004890d0946)) (q (w 0x11a425882b905fa 0x208c4078389005e 0x11ec21c89070826 0x1362004c02d004a) (w 0xbe02281b50eca 0x123401380211086 0x241c254890d0612 0x94016801f0b6e))) (q (q (w 0xba01bc43908f6 0x11143f0848d0382 0xdc38c80230052 0xbf41bf85b7065e) (w 0x4a410982b90a2e 0x241c25484690962 0x2400f802d004a 0xa623d8439046e)) (q (w 0xdb407583a30f5d 0xa14106897f0a26 0x67c3e584a1057e 0x23fc40c863b02b2) (w 0x10e448380290552 0x7c016802508f6 0x5dc46840098012 0x1b6403b87e10946)))) (q (q (q (w 0x11ec21c86550012 0x2600f80250272 0x196a014c2130a2d 0x32004c6430012) (w 0x15042a484110862 0x8c426681590f96 0xe0c3cb8237064e 0x10e423d801f005a)) (q (w 0xde09c8654805f 0x12440174041803e 0x10e448380090082 0x26321802508f6) (w 0x242c689e1026d 0x1f3a004c643004a 0x9600f89e111f2 0x1c640ed832f1251))) (q (q (w 0xbe23d8439046e 0x79a020c16113fd 0x197c32982550132 0x5ec085802b0c62) (w 0x7c486830901e2 0x163c1c281e4808b 0x243425082bf0cae 0xdcc11040738552)) (q (w 0x1cc022407b8a1a 0x15b4109837c808b 0x11a403b89491046 0x1ce21c847b08ca) (w 0x199430b80990f25 0x208a03bc3850c46 0xbfc03880770052 0x210c03984b111c6)))))) (q (q (q (q (q (w 0x11423484650252 0x5ec085802b0042 0x10e44868309004e 0x8623d801f0c62) (w 0x9e142855f0b29 0x195a014c299057d 0x1f2c0ad85350b1e 0xa7419782d90a1e)) (q (w 0x9c38a8029001a 0x8dc4a488230416 0x119c0618021003e 0x11ec23282a908c2) (w 0xe1432b40278872 0x2062013c0270057 0xbc0ac88670ace 0x11ec21c84450f96))) (q (q (w 0xafa017c949003e 0x145c01782d912fe 0x8406180270056 0x24a2010c6430012) (w 0x7433740278f82 0x7c0108036805f 0x26b401240218c86 0x163424b89c7108a)) (q (w 0x195a012c47b0872 0x10fc3294037870e 0xdc012865f003e 0x7c1768656803f) (w 0x2600486430042 0x190c00480410059 0x7e1e087f88013 0x16a2010c58f0a29)))) (q (q (q (w 0x7d454987950046 0x9623d84390e02 0xb60eb809f03f5 0x1061938383069d) (w 0xc2414b896b07dd 0x220a022c439088a 0xd34227407184d6 0x148a039c4830872)) (q (w 0x2543bb4077881a 0x24fa03fc3bb04aa 0x20e20182850476 0x7fc0a4841f05ed) (w 0x203c23d84390012 0xbc33240959292 0x131c3b389ee805f 0x2e636983088147))) (q (q (w 0x1992070c5810c6d 0x184414740e38f02 0x24b432f410b84e2 0x3405088008253) (w 0x137c2ca412d8b3e 0x27bc49484450a82 0x14541a881eb03e2 0x45a09bc4390a36)) (q (w 0x3ca08bc4bb0e2a 0xc22079c50d068a 0x155a09cc35703e2 0x57c2ca826101e6) (w 0xd1414b820f00ba 0x143419481170272 0x201c09581370a0a 0x146c28a84390232))))) (q (q (q (q (w 0x4e2079c12d08f6 0xab419488230e2a 0x119a08bc12d01e6 0x45c21c847b026e) (w 0x3ce09680f30096 0x5641a881f106b5 0x12c38a823f0652 0x167c21c8245055a)) (q (w 0x84411813905da 0x9c1ad404b88f6 0x208c1a881f103d6 0x704030810a804f) (w 0x9c2868345041e 0x46415e8a1905ea 0x253c330804b0962 0x4e414b882b0042))) (q (q (w 0x10e423d82451046 0xbb4172859f0012 0x2372013c63101e6 0x75c097892902ba) (w 0x240ff800d1542 0x392025c47b0872 0x14940258a13055a 0x5c43a483430e2a)) (q (w 0x1624213843908f6 0xbb4172800903fe 0x25241e883cf0792 0x24a2072c6570097) (w 0x2434222834303d2 0x11ec21c85430a92 0xca416e803081e7 0x4140f480a300ba)))) (q (q (q (w 0x7c32f40318872 0xc400fc445091a 0x245c079847b0872 0x12c2ca83d901ca) (w 0x4a2018c94901e6 0x251c2c38661075a 0x9c4118031138e 0x1dec4ce40278c62)) (q (w 0x1882018c4390856 0x12e073861f05b6 0xa3c16083e31441 0x247c038841713aa) (w 0x194c1dd81b30062 0x197c32b865b0caa 0x11ec025800903fe 0x12e31882e5004e))) (q (q (w 0x198432a89c30ca5 0x24025802f0db2 0x29c2017c02708f6 0x240ff842b0952) (w 0xb94013865f0a3e 0xbc4a786610042 0xdf2010c47b0c62 0x41400f402f808e)) (q (w 0x10e423083730146 0x4240148308803f 0x7c20788df0053 0x26bc230856d005e) (w 0x240ff85950cae 0x7e21c82e50a2a 0x7c4a7894b0cc1 0x187432d81b30cbe))))))) (q (q (q (q (q (q (w 0x18c423d800905ca 0x1c5c30e401f8042 0x1b6433080218012 0x18c4172847b003e) (w 0x24240848522803f 0xf744a3891709be 0x23243da8616805f 0x139c3208023014e)) (q (w 0x1114184898109ca 0x10e429181090052 0xbc31183dd09ee 0x251c172847f05da) (w 0x271c4a2865e8053 0x251c2c386610012 0x12a41d540298052 0x19843068008805f))) (q (q (w 0x271c32f89470b0e 0x38c3374047803e 0x271c014865f008e 0x18c4013801f05da) (w 0x19840178008803f 0x252013c4391396 0x10e400481ff0852 0x197c013859308f6)) (q (w 0x1f542c98229084a 0x9e00f83890c62 0xa623d84390171 0x24a41a980b306e9) (w 0xccc014810503d2 0x2a8400580310576 0x7fc23d84390452 0x7b42ac40298012)))) (q (q (q (w 0xbe3b484a107a6 0x21e42aa84c9118d 0xf2c2a28a568063 0x24340f481ed0062) (w 0x26d4017829d0612 0x2a8400580070052 0x11ec21c800903fe 0x7432a40298452)) (q (w 0xa42158653005f 0x240ff82290a26 0x7c1c4847b0c62 0xdd421e842a8053) (w 0x163c216841d00e6 0x9c014880f137e 0x18c400481ff0712 0x7a013c47b003e))) (q (q (w 0x1d12013c0270056 0x18f443687eb1136 0x9a014c2711152 0x1982013c01f006e) (w 0x114039402b8756 0x18c4114801f0202 0x12f42dc40318906 0x10e448b83e10e6a)) (q (w 0x196c23f898d0b1a 0xaa01bc0270c62 0x10e448b89cb0952 0x9c01b865f0012) (w 0x133c018402b8cb6 0x1872018c02b0a6e 0xc6018802b0b86 0x57c0e28083057d))))) (q (q (q (q (w 0x19844d784c70e9a 0x10e448b89b50042 0xac26780270c62 0x94018865f08f6) (w 0x7432a83350c62 0x1ffa010c0310cbe 0x26bc3a683af038a 0x18c429483890ec2)) (q (w 0x9c33083590826 0x160400f80210b96 0x1c2c018865f0cc2 0x9c00f80210b96) (w 0x241ce861c8043 0x8c0fa40258056 0x8a42d1814f1526 0x18c400f80250906))) (q (q (w 0x7e01380090e6e 0x160429489b1075d 0xeb432f801f0cc2 0x18c401380310042) (w 0x18dc25083d4803f 0x7c36580088043 0x15ec238857c8013 0x7e1fc83850b12)) (q (w 0x15dc15c82f5102d 0x18c2012c3a511b2 0x2ec1bc40278452 0xdc4326402b865e) (w 0xde13582e88063 0x11600483f50749 0x10640187150081 0x102435582f90e81)))) (q (q (q (w 0x12e14d8750808f 0x15e202ec60f0c61 0x2332039c4c112ca 0x1f743184083881a) (w 0xaf420185c8812b 0x2ce05d87108147 0x24ea05cc3b1082d 0x24435f40bb8b0e)) (q (w 0x2a400885a681c7 0x32406780df015a 0x8d40ab403b8076 0xec38f828d0352) (w 0xee12d80db13aa 0x18c206fc0fb0c61 0x89431840e583f2 0x3ce0fd863081cf))) (q (q (w 0x18c207dc1fd0c61 0x7bc318409f813e 0x28605086308217 0x18c208bc1f10c61) (w 0x88c31840ff81fe 0x4a60e986308233 0x18c2095c1d50c61 0x41431841018202)) (q (w 0x4260848630820b 0x18c2096c2630c61 0x1dbc318412f8ebe 0x4e62b58630826f) (w 0x18c20a4c74d0c61 0x20b4318414f9066 0x586417863082b7 0x18c20b8c5d70c61)))))) (q (q (q (q (q (w 0x21243184177916a 0x62e3ae863082f7 0x18c20c9c6f70c61 0x2a8c3184195906a) (w 0x67e5578630833b 0x18c20d4c2110c61 0x83c31841b5893e 0x74e4818630838b)) (q (w 0x18c2037c06f0c61 0x68431841d59226 0x75e13e86308343 0x18c20ecc21d0c61) (w 0xfbc31841db872a 0xb6016863083cb 0x112a0f3c3e10c61 0x7a624c84f305a2))) (q (q (w 0x7ae298812b0a1d 0x7b61c083270e41 0x320f7c161088d 0x21ec425807512a2) (w 0xe0422083f9064e 0x14bc201857680eb 0xdec2af871483e3 0x7d6193838113ee)) (q (w 0x112a024c04902d9 0x5220b6c49b020a 0x24d20fcc54d09d2 0x11c02041fb8b16) (w 0x135c0b7828a8083 0x78c5184047835e 0xe620f1c2550132 0x87c15941fd8126)))) (q (q (q (w 0xa32105c3850ed6 0x13fc2ae420d8c16 0x782107c09d126e 0x14141bb842f0622) (w 0x13d42f2841483c3 0x84629385610b8e 0x82e00482bd0415 0x84e19780bd06fd)) (q (w 0x85e19f82c305c5 0x3ca10ec5ab01e5 0x246c070421f810a 0x242c083f111b6) (w 0x3140938a6281c3 0x88e3d5853c824f 0x1f4a0cec19d0c39 0x2b42ce42258776))) (q (q (w 0xd40fb42278152 0x170411387a9142e 0xe5a01ac0f70b76 0xef432240f78782) (w 0x119c527846883ef 0xd60e480348453 0xf5a080c1010c39 0x252118c2b9057a)) (q (w 0x18720bdc17b0eb6 0x26dc30e415382a6 0x8ee23b8068846f 0x1872111c2230e4d) (w 0x2b42d6423f8912 0x2a606480cf0152 0x29c4056c2ef0c11 0x97e1638304848b))))) (q (q (q (q (w 0xa3407181850be9 0x33c06482910066 0x195a019c09104a6 0xc9c4a8800d10f6) (w 0x191c00082f281c7 0x98e42c855684c3 0x11205cc2670171 0x102c4a940458b12)) (q (w 0x556076815484fb 0x43a142c00911b1 0x16140cf410f88e6 0x9ce13982c4833f) (w 0x7e2145c00907fd 0x122c30e41f98a9e 0x6f60de861c8553 0x187206fc0df0c39))) (q (q (w 0x11f430e42ad890e 0xade240861c8563 0x18720ddc1bb0c39 0x3fc30e41b98372) (w 0x46608c861c81ff 0x187208ec11d0c39 0x48c30e411f823e 0x3f607e861c8247)) (q (w 0x1872081c1030c39 0x9c30e41218242 0x52e0a5861c804f 0x4c20a6c14d0c39) (w 0x4d40e04131826a 0x16609a80588383 0x111a078c0f1043d 0x1c417d41358202)))) (q (q (q (w 0xb9c133813a8577 0x105c12d813b8836 0x3f40a642678782 0x126c484414d837a) (w 0x94c0578032857b 0x24c01d40338122 0xa0c263828a8077 0x12b41f585a68123)) (q (w 0x6f40dd815e815f 0xee1e3803a8377 0xafa02fc05f0261 0xc9c02042538792) (w 0x10e408187388083 0x43446541038562 0x12ac41b80cb07ba 0x76c23780e70186))) (q (q (w 0x62e080818a8197 0xa0e1b182eb06c1 0x6ac45d8a6d1471 0xaa615489b88587) (w 0x64610c81910295 0xdfa0e6c2f10399 0x5dc18f42c793ae 0xb4c03942d18d02)) (q (w 0x127455385510292 0xf3433240738a52 0x199216ac98b041e 0xb5415f8633041e) (w 0x1a04168831f0be2 0x4961598124841f 0xace25f822d09e1 0xb1a168c50312b5))))))))) (q (q (q (q (q (q (q (q (w 0x47c3fb41cd839a 0x267c4ad411f856e 0x125c16481d6858f 0x126c0de84f283af) (w 0x40422542d5855a 0xb2c4be42db855a 0x5d415742dd87f2 0x21620bac4b90b5e)) (q (w 0x41e25281070532 0x64c1a8894304a5 0x17e031805e84a7 0x1112031c0fd0579) (w 0x4ba14cc4a301fa 0x3fc072412f81be 0x103414089aa81cb 0xbe4024812481ff))) (q (q (w 0xde4387837d0a1a 0x762092c40d0502 0x31608c8121018a 0x4be08c812d025d) (w 0x86408e81490339 0x464094812f0dfa 0x14442cc86430066 0x19140348646855f)) (q (w 0x10341408002857b 0xabe32182af0007 0x50a040c0810cc5 0x50e00b82af007a) (w 0x13540b482cd0609 0x9ac137857f0952 0x194a0b4c3dd04d2 0xe20a1c6570286)))) (q (q (q (w 0xb6a01cc583055a 0x50a157c48d0526 0x1cc15f42cd8072 0xb8e2c185f10146) (w 0x30c20689bd0249 0x1afc1ef41258a22 0x1a6c00a88ed05cb 0x1c4c344809d08aa)) (q (w 0x494040409d8392 0x14441c7809d0c86 0x289a040c2cd00d2 0x1a41208a3b055e) (w 0x106c20b82e70b62 0x137c2bf409d8776 0x5b4281808304f6 0xab4206813505b6))) (q (q (w 0x20404e865e824b 0x2060a1855b059a 0x8e43f983dd10a1 0x17c415f82d305aa) (w 0x11bc2c1898b077e 0x197c16286550146 0x28f203fc46f00fe 0x59c1678185046a)) (q (w 0x1c34146829101b6 0x62c1238085044a 0x2761dd8119033a 0x143428487d101e5) (w 0x174412180a706f2 0xb9c09d81bf048e 0x16c4490841b07ba 0x190c1dd824f082e))))) (q (q (q (q (w 0x133c171865f013a 0xe3c03f810108de 0xc3429c40db8a22 0xa3c0d381830402) (w 0xb9c0df85d104de 0x105c2d889210836 0x27432183bb049e 0x1fc06d802f0cbe)) (q (w 0x133c288838f0102 0x99c335402f8286 0x195c01781430072 0xe652a8274805f) (w 0x195401c80f50cbd 0x215201cc02f00ca 0xbc0198039033e 0xe652a821a805f))) (q (q (w 0x193a017c02f0ca5 0x114432f407f8a32 0x27624d8a148103 0x222001c5990005) (w 0xa44393826b035e 0x541db81c9051a 0x17408e814881b7 0x17f437e88930432)) (q (w 0x1760948119025e 0x177c37a839f1475 0x275420d826505ce 0x93c1db8885082e) (w 0x142c10e40f58776 0x47622584450526 0x4ee34080170c9d 0x96c3ec82930bb1)))) (q (q (q (w 0x6bc02d4143878e 0x294c14880d701ba 0x2a400880d880b7 0x71c4314011819e) (w 0x214043808f01e6 0x91c12b824b0022 0xedc0c685b500b6 0xd400780768023)) (q (w 0x1134288838f0c86 0x46c32a400f805e 0x113400786430132 0x48c046400f805e) (w 0x1ec0f94035805e 0x2ab421c82990dfa 0x16e09182b10fb6 0x190a007c035001d))) (q (q (w 0x78c32f40358f72 0xbc02d82b100f7 0x58c03d405b806a 0x2c003804d0716) (w 0x1f6c2338229098a 0x48c28884390562 0x3c01a805b005e 0x3e0be898a8017)) (q (w 0x140c0ba821514e5 0xa242c583f91266 0x2c16b802e806b 0x10e408087c2809b) (w 0x1cc0f882be80b7 0x57a03dc5f10b06 0x100c19681eb0122 0xa6410a8769057e)))))) (q (q (q (q (q (w 0x2c15884390202 0x16a047c65f005e 0x2661dd805b8562 0xbc054c3c700b5) (w 0x23e04780d78016 0x12e403d81ff0275 0x47c28189f081b3 0x2c04c80d881bb)) (q (w 0x136017808f009a 0x12e403d80a90d01 0x134047802f0016 0x4bc37e8218809b) (w 0x1ee09481190246 0x197c03d801704c1 0x264026800b005e 0xd9203dc00b005e))) (q (q (w 0xed41e187bd1512 0x10e4164805b0c92 0x1a04034831d08de 0x156c03d866f063e) (w 0x2e026800b005e 0x21fc50680211321 0x2e005802f0b0a 0x194c00580d70cbd)) (q (w 0x1ccc02f80668017 0x30c07f822f01d2 0x66c09840218502 0xbe024857f0442) (w 0x135a026c1990261 0x12a42ff89711492 0x8f413480370afe 0xc1201bc1b3051e)))) (q (q (q (w 0x155c11884cb0302 0x15fc25484d7091a 0xa3c123824b04d2 0x6cc5298789047a) (w 0x17e294800b08ee 0xcec42f82050009 0x12342ab83ad07d6 0x13c2bf84a909ae)) (q (w 0x33c123824b04d2 0x14c3c4823d051e 0x17c33d80930192 0x2c23b81b306b2) (w 0x21ba002c40d0a52 0x5bc05b849511d2 0x17e36d84d70606 0x17c25488990af9))) (q (q (w 0xa3c44d888504d2 0x1a0434485990522 0x156c28881b3000a 0x902002c00b08ee) (w 0x155c1d6841703fa 0xc0c25484d7091a 0x91c13486ef0516 0x156c3c48885051e)) (q (w 0x11dc0d9800506b2 0x195c20685290016 0x17c164813a80bf 0xe62002c033000a) (w 0x55c0c4813d01e2 0x15ec28380f50482 0x91c13483dd05ce 0x1e2414784170836))))) (q (q (q (q (w 0xd642ad89d50b62 0xeec23b824f0366 0x1429b85110b32 0xa02fc00b0066) (w 0x19e32485370a22 0x19c08882051025 0x1400584770cf6 0xe3c03b405f80be)) (q (w 0xa4c21c84490212 0xf1c3e9833f091a 0xcc288805f0126 0x1f42002c40d000a) (w 0x9a403e405f82b6 0x1f1a033c08104ea 0x19c00240778256 0x176a002c65b0016))) (q (q (w 0x22141dc88b7077a 0x11dc11d866f0366 0x2182033c0050016 0x100432f858504d2) (w 0x114400581b3051e 0x2d42f1406780ce 0x1dcc14a83e30506 0x17743a4801b0582)) (q (w 0x193413983390526 0xeec34284390592 0x7433e846f08ea 0x19403482c5063a) (w 0xcc00280670ce6 0x4fa002c6530016 0x6411380c70b76 0x6e021804c8033)))) (q (q (q (w 0x2ba021c2950679 0xefc32f404d877a 0x19e0028291048e 0x19a03dc47510a5) (w 0x1cc1ae40678e3e 0x1ce2c1888f0be2 0x14f429d83c31479 0x23e01a88268103)) (q (w 0x26610785830d01 0x3e002800f0cbd 0x27ac002877d0131 0xb9c1cc83688153) (w 0x106c20b87e30126 0x2a4039889b01ee 0x1ce00580050132 0xa043278979077d))) (q (q (w 0x1ce002807304d2 0x173c2f785b10a95 0x1ca04cc3bb049e 0xf740b8407388a2) (w 0x197c002877d0fe6 0x6c40d281ab0132 0x1a403982bd0cde 0x19c00284cf0016)) (q (w 0x28da034c00b104e 0xb0a039c5a7095a 0x1fac44d807302f2 0x19c00287b902ee) (w 0x6c40d2809880e7 0x195a04cc3bb112e 0x2640078069002e 0x2c0338005099e))))))) (q (q (q (q (q (q (w 0x5c432f400f8cae 0x1403f8033000a 0x19432a800f07f2 0x19540058073001e) (w 0x194c228800f00ca 0x23b417280c8800b 0x92400a80890392 0x196406d88ed04a2)) (q (w 0x106a005c1c90cb6 0x42007c41902d2 0xecc20b839b0202 0x294c00783030226) (w 0x196c294830b0a6e 0x15fc3bf827a801f 0xa8424684d50952 0x14a4288841b075a))) (q (q (w 0xe4408940118cb6 0x5632d82f9057e 0x9ec3bf83470341 0x40437d80150afe) (w 0xc1c2698453086e 0xdfc14f80110606 0x91c0e780a706f2 0x3c146828f041a)) (q (w 0x14a4193865b0cb2 0x16643218033000a 0x195c206803d0a22 0x230405381ce8023) (w 0x1d0400782f9041a 0x233c32c800511b6 0x3e2ad803d0c86 0x1d5c43288550171)))) (q (q (q (w 0x15ec28e848f0ba2 0x156c467826904d6 0x5632d865f076e 0x54033c8550519) (w 0x44321800b001e 0x28a4046400b8cae 0xc9c2e6870f05f2 0x2c02e80050a52)) (q (w 0x103400585110006 0x17c43ff86388007 0x197c002800b8c66 0x3e32b82670006) (w 0x552008c6cb0c9d 0x5612a8031096e 0x15fc28e82550445 0x29c00a86c504d2))) (q (q (w 0xbe44d080110882 0xe0419382dd0156 0x1410180050006 0x2cc3a840118006) (w 0xe0416580110326 0x1419380030882 0xb406f815e8007 0x32008c09f01a6)) (q (w 0x255c0a480110206 0xcc00183270122 0x99c32f4011800a 0x94a008c0110cae) (w 0xc9c1c082cb0a4a 0x1400180330022 0x9e4031815e8007 0x3c00184b901ba))))) (q (q (q (q (w 0x460c98136801f 0x2f400680a101c9 0x4a408c80c50022 0x6ec15682b28023) (w 0xb7425f85770a62 0x562c58381064e 0x3c00a82b70069 0x196a001c0050006)) (q (w 0x14a40058857006e 0xc00286430cbe 0x8cc11e81568017 0x1e240d9828f021e) (w 0xb2432d84370cb2 0x7fc32f8171036a 0x14193855b0016 0x195c13380330006))) (q (q (w 0x11bc04788568017 0x1962007c00b0006 0xd44155852506be 0x190c32f87ad0326) (w 0xe0419382cb0006 0x2ac14f8441014e 0x3c002800b00ea 0x103400580050406)) (q (w 0x2e0c386088007 0xa12007c20b14e5 0xfe4217822d03c2 0x8200ac589008a) (w 0x2400a4021881a 0x158c0074015870a 0x16241fc8015085e 0x6e4036400f870a)))) (q (q (q (w 0xb6275866c802b 0xc61f983f703d9 0x1734286801b0441 0x30c074801b8b8a) (w 0xde20680e0806b 0x10605185810081 0x1761fb85f90061 0x18e0a583a102a5)) (q (w 0x126c0998a8b0895 0x1a6156814d01fa 0x266a036c1e90139 0xb4435d40738b26) (w 0xf8c0a8885080eb 0x12fc3ff407f87ba 0x22631989f30c6e 0x190a046c0090cb1))) (q (q (w 0x1cc32b408f8e6e 0x1e7c3644073890a 0x2262c386330112 0x7d2048c165124d) (w 0x19c204cc87b1126 0x194204ec68b0006 0x19da054c6470006 0xb1a055c6970006)) (q (w 0xfec01a40b3855a 0xe0018660816b 0x190a05bc277115d 0x13d41e240998132) (w 0x9c453882110aca 0x26604c86528173 0x19b205ec0030ca9 0xcc03b40c5800a)))))) (q (q (q (q (q (w 0x32409088f480ef 0x91c0428193051a 0x31e08c819d0316 0x405e80510cad) (w 0x27c01880e281a7 0x104c4e983d10702 0xc632f803301a6 0xc432180330021)) (q (w 0x1fd2008c65f02fe 0x164098818f0752 0xd400d804907da 0xc9c14d84050b9a) (w 0x4a405b82770186 0x150c208401b8066 0x63c21b80d5039a 0x4c422b80eb02ba))) (q (q (w 0x304180829f0b8a 0x200c20d81470816 0x6c45283ad079a 0x1bc13b80b7021a) (w 0x125c4138129064e 0x254200dc0330186 0x34193834b080a 0xd6019809f0142)) (q (w 0x34401834904f9 0x126019809f0142 0x155c08281170329 0x52401a804904c6) (w 0x27c050800d024e 0x195c24b80c30036 0x26432181290cb2 0x4401882d7066a)))) (q (q (q (w 0xc1200dc0330cbe 0x1e2438483070122 0x6cc52089710c7a 0x196400d865b0956) (w 0x26416b8657104e 0x419a8031017a 0x601980110cbe 0x6000817f0cbd)) (q (w 0x460198027046d 0x284025401b8706 0x400d865c8063 0xd600480408037) (w 0x1f92000c0010cb9 0x198432d86590196 0xe0c06880350012 0x6c32f80010066))) (q (q (w 0x164415680748037 0x5b201ac0330202 0x42c10440418696 0x12601981dd0f92) (w 0x5ec0a481970321 0x9c0808129033a 0x195a025c033047e 0x6a40258059811e)) (q (w 0x6c32a8027047e 0xcc32f80010092 0x121409c80588097 0x16601980490b1a) (w 0x39c21d84350cb5 0xe341f280090c86 0x195c00486590066 0x195402580590092))))) (q (q (q (q (w 0x6e32f80010036 0x28b2024c0890cc1 0x12e0198027047e 0x2a1c40184a10da1) (w 0x1f4134893f153a 0x124330865b0b02 0x432f801b0096 0x19a00dc2670003)) (q (w 0x429b80bd04e2 0xc601980308093 0x169c2e781ad0b59 0x1c412180870df2) (w 0x2c406480cd0026 0x12632e80490002 0x18f445483130549 0x209c05e86591122))) (q (q (w 0x2512025c7eb04ba 0x147c31e88a9048a 0x12c226825d017a 0x12400085c30002) (w 0x277c14182a68097 0x179c3db832503a2 0x1abc12e81450162 0x2c412180710026)) (q (w 0x1974024804b0002 0xcc06340138c86 0x195c10186548093 0x196a025c00104ce) (w 0x4a02cc0010b86 0xaac18a404b8096 0x185404d866103f6 0x258c05f805304d2)))) (q (q (q (w 0x1abc29b88550cae 0x170c32d80010036 0x4c02580010092 0x2554015800c8027) (w 0x190a00dc20b00ba 0x22c2025c00112ea 0x1984051840d0bee 0xe0c19380090a6e)) (q (w 0xe0c018804b0036 0x4a00dc0130002 0x6c32a40318022 0xa5c4b584448037) (w 0x429b81ef02c2 0x9c1fe404b8066 0x12a029c0330026 0x2c44a080530fda))) (q (q (w 0x4040f282470036 0x4c013823f0062 0x2a018c6430066 0x1a7c03882ef0356) (w 0xd544298a710522 0xc4004801b0a6e 0x133c13880010a3e 0x170c342400b8026)) (q (w 0x4009800906aa 0xc400d800b04e2 0xb0403f84168017 0xf0405d8393057e) (w 0x1c41aa826904de 0x161c0008073123e 0x6c018800b0cc2 0x164009808d0026)))))))) (q (q (q (q (q (q (w 0x9da000c6430062 0x244404a81370082 0x4a40ea848503b6 0xcc000801301ce) (w 0xa3c134817a8017 0x75432d81b30066 0x4c00580e70252 0x601980010092)) (q (w 0x24c10b400b83ee 0x2c20b841b07ce 0x19b2005c6450152 0xb2009c0050e6e) (w 0x4c00e8a771386 0x24bc3284013800a 0x4e00280130c8a 0x400280510cd9))) (q (q (w 0x4009800b002e 0xcc3b6811c8017 0x147c080871b048e 0x96401440138066) (w 0x5dc33a40178e36 0x433482c50d26 0x2c32e401b8066 0x7600086528017)) (q (w 0x1982014c05f01f5 0x1f3c0bb82471282 0xb1432a80010cbe 0x2c321801d0066) (w 0x5e1dd8016805b 0xaa41dd80130cc1 0xcc00e8485004e 0x5cc10f80ce8027)))) (q (q (q (w 0x6dc279850b00aa 0x20c082849b03a6 0x161c3c886550602 0x5c24286610576) (w 0xb4019801d0026 0x4e32d86430016 0x8fc01980010051 0x5e0198101004e)) (q (w 0x103413e89610509 0xb616286548053 0x1bfc2b4878b00c5 0x5c12380570cc2) (w 0x240808027047e 0xad200bc0330016 0xa5449585e3009e 0xe6453380970116))) (q (q (w 0x221420d83030482 0xe741dd82bb0f1a 0xb401b865e8063 0xe7432986610062) (w 0x133c0058413002e 0x2e32180010026 0x4a2009c03301e5 0xcc09540178066)) (q (w 0xde01980f88063 0x4da020c0330259 0xcc0a440498066 0x146019814e8097) (w 0x67a029c033027d 0xcc0e240558066 0x166019806e80af 0x76202ec0330591))))) (q (q (q (q (w 0xcc0f3405f8066 0x19e01980e680c7 0x4d2037c03303f1 0xcc01340718066) (w 0x1ce0198100804f 0x75a03ac0330231 0xcc0ce407d8066 0x21e019818a80ff)) (q (w 0x16a044c0330249 0xcc00c405b8066 0x158402588408033 0x1f40be84a9097a) (w 0x2b2019c001092e 0x1a7c427824d04b2 0x1b7c19d407d83be 0x2c32b408b8456))) (q (q (w 0x23e16f8664811b 0x197c2c889790165 0xc3c037409380e6 0x164401a80b3141a) (w 0x24a01ac2ad00e6 0x1a4c1ac80ab04e2 0xd604682e1006a 0x50c062406f92ea)) (q (w 0x24e15680730002 0x1b40f4802300d1 0x20c0448931037a 0xfe415680730002) (w 0x1bc04986950b16 0xd404682e1089a 0x126403b82be80d3 0x13dc08f890902be)))) (q (q (q (w 0x1cc343843900c6 0x2741e3805a80c7 0x18c00289750cda 0xd64000803500d2) (w 0x194a01ac08d05c2 0x1c9400c84ff0116 0x11d425a87e9040e 0xd6400580010386)) (q (w 0xb8432e811104e2 0x1964019865e8033 0x1a5200cc01904e2 0xd6400c80bd0036) (w 0xd44ba801985c2 0x1144062401b811a 0xd400c80338002 0xb8432e801b011a))) (q (q (w 0x1943294019811a 0x6e04680010caa 0x194a01ac2df0ce9 0x195402dc00105be) (w 0x4200cc65b0032 0x643214011870a 0xc6c3a786a48033 0x196047866e80c7)) (q (w 0x72c02381150171 0xd6400c84ab04e2 0x196400c84cf007a 0x4604680110cba) (w 0x12c0af80310025 0x181c30a80ed002a 0x23400c865f0532 0xa7401186410fa2)))))) (q (q (q (q (q (w 0x1c4039844505b2 0x4421c82b10002 0x1efc0e387868027 0x14dc253815900ae) (w 0x111403882d90026 0x4421c82b10fa2 0x64267800100e6 0xe7400c40118ab6)) (q (w 0x4e00d80118022 0x4c00e80110069 0x244a686588027 0x6400e802d0026) (w 0x31433440118022 0x197400880bc8027 0x4008801305be 0x1a0401d80188027))) (q (q (w 0x8fc00886830dfe 0x2c3328013004e 0x26fc33040158002 0x4c11f8027002a) (w 0x170c34040158022 0x4c00c84cf01c2 0x44341840d0002 0x3200dc0150016)) (q (w 0x9ec01283db020e 0x3602a80290056 0x32008c0110cc1 0x16241c280090002) (w 0x3c00c84cf008a 0x6c035801f07f2 0x192004c0110026 0x26004800b0002)))) (q (q (q (w 0x24008805500f1 0x263218019002a 0x5c06480a70071 0x21c042807f048e) (w 0x97a005c00900ea 0x290436d87090122 0x11cc0d987890c7a 0x14a006c4ab0016)) (q (w 0x51402685bd009e 0x7400581ab1176 0x5ac0268a5a801f 0xa440a0813d009e) (w 0x9b4457810d001e 0x226c31e801704d2 0x2c23a8009003a 0x105c1f385ec801f))) (q (q (w 0x91c2ab83ad0836 0x21cc14680630546 0x196c0078497003a 0x240618001071e) (w 0x17432c86570cbe 0x1982007c65d0012 0x160078001000a 0x1a34349836f0d29)) (q (w 0xdea002c00f000a 0x2d450685050846 0x91c13489871052 0x732007c291051e) (w 0x20a45068505061e 0x4624b8591130e 0x9dc05a80ed0c29 0x68c0d880110082))))) (q (q (w 0x24061800b00ba 0x197c2c880c3001e 0x196c004805d0016 0x3432c4005800a) (w 0x1432e800900ba 0x182001c003001b 0x29407780590382 0x1c01f82b905ea)) (q (w 0x17ec10981310996 0x84387802f0336 0x30c140846b081a 0x2c02e80170002) (w 0x14a400284cf0012 0xc349800d0d2a 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,213),(1,136353871265913),(2,136354475991164),(4,182),(5,40),(6,136353871290492),(14,84),(25,8456740985),(27,160531650748420),(33,11953873010817193115652),(36,101167351906452),(37,16980091054),(40,101167352111254),(45,87),(46,1892535),(47,101167352037526),(51,16711622839),(61,9298194907591409639465),(62,4686036006255144189998),(64,309521886191296826383117172780),(87,1824008432324231172),(152,1035923583015108649),(162,217707194990636),(302,8388976681),(314,1148557008301646014),(598,222656809050118),(723,222652312633348),(734,3252517),(743,222105241501740),(751,3252549),(798,8523210793),(894,140200551833772),(1059,14228299911),(1101,5704589317),(1108,8523849787),(1150,1153060609606516909),(1154,468430988847120391),(1314,468400752277356551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610125 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x9fc37e804b11f9 0x14a4002858504ea 0x3400186930d2a 0xf0c02140038012) (w 0x12b42d380af0642 0x2914143807c800b 0x177c2e78005120a 0x226c0a285bd006e)) (q (w 0x22a412e851f0102 0x1ec005801d0c7a 0x18f428f85370102 0x74454805d04ba) (w 0x12003c0090016 0x1c0d98477148a 0x173c2de85df006e 0x22a431e889b028a))) (q (w 0xcc005801d04ba 0x211a001c65d0006 0x17c02881310002 0x2c02e80c30092) (w 0x1954004800300ce 0xb6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610125 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3816⟩,⟨(R u65 Z450 65),(R u79 Z1598 79),Z2680,Z4139⟩,⟨(R u114 Z924 114),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u114 Z924 114)⟩,⟨Z1129,Z2250,Z3291,Z1129⟩⟩,⟨⟨(R u65 Z64 65),(R Z1393 u123 123),Z2473,Z4024⟩,⟨Z505,Z1782,(R u114 Z2796 114),Z505⟩,⟨Z970,(R u57 Z2074 57),(R u57 Z3111 57),Z970⟩,⟨Z1180,(R u101 Z2310 101),Z3321,Z1180⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1490 85),(R u114 Z2586 114),Z4049⟩,⟨(R u79 Z556 79),Z1905,Z2841,(R u79 Z556 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2145,Z3186,(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1230 u96 96),(R u14 Z2345 14),Z3498,(R Z1230 u96 96)⟩⟩,⟨⟨Z333,Z1533,Z2636,(R (R Z4113 u36 36) u100 100)⟩,⟨(R u79 Z755 79),Z1957,Z2888,(R u79 Z755 79)⟩,⟨Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1076⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2385,Z3639,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1368,Z2425,Z3825⟩,⟨(R u12 Z462 12),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u114 Z2688 114),Z4152⟩,⟨(R u114 Z929 114),Z2026,(R u121 Z2942 121),(R u114 Z929 114)⟩,⟨(R u21 Z1140 21),(R (R Z2271 u76 76) u100 100),Z3296,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1435,Z2478,Z4031⟩,⟨(R u12 Z515 12),Z1808,Z2806,(R u12 Z515 12)⟩,⟨Z980,(R u121 Z2096 121),(R u121 Z3132 121),Z980⟩,⟨(R u32 Z1191 32),(R u101 Z2320 101),Z3327,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1501 32),(R (R u114 Z2592 114) u122 122),Z4056⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1910 37),Z2851,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1020,Z2156,Z3198,Z1020⟩,⟨(R u57 Z1239 57),Z2356,Z3519,(R u57 Z1239 57)⟩⟩,⟨⟨Z365,Z1553,(R Z2644 u123 123),Z4121⟩,⟨(R u79 Z775 79),(R u37 Z1961 37),Z2906,(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),Z2198,Z3240,(R u21 Z1080 21)⟩,⟨Z1316,Z2394,Z3649,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1373,Z2429,Z3900⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2769,Z4164⟩,⟨Z945,Z2046,Z3052,Z945⟩,⟨(R u85 Z1157 85),Z2276,Z3304,(R u85 Z1157 85)⟩⟩,⟨⟨Z87,Z1447,Z2483,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u12 Z522 12),(R (R Z1813 u97 97) u100 100),Z2814,(R u12 Z522 12)⟩,⟨(R Z985 u81 81),(R u121 Z2109 121),(R u121 Z3144 121),(R Z985 u81 81)⟩,⟨(R u32 Z1199 32),Z2332,Z3372,(R u32 Z1199 32)⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1511 32),Z2613,Z4064⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1932 101),Z2862,(R (R Z644 u5 5) u15 15)⟩,⟨Z1040,(R Z2166 u122 122),(R Z3205 u122 122),Z1040⟩,⟨(R u57 Z1251 57),Z2367,Z3525,(R u57 Z1251 57)⟩⟩,⟨⟨Z402,(R u32 Z1560 32),Z2652,Z4126⟩,⟨Z883,(R u101 Z1985 101),Z2910,Z883⟩,⟨(R u85 Z1103 85),Z2207,Z3251,(R u85 Z1103 85)⟩,⟨Z1328,(R Z2408 u15 15),Z3665,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1389 u123 123),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3914⟩,⟨(R u12 Z475 12),(R u114 Z1757 114),(R u114 Z2791 114),(R u12 Z475 12)⟩,⟨(R Z957 u17 17),(R Z2060 u100 100),(R (R Z3101 u122 122) u123 123),(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),(R Z3316 u96 96),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1482 85),(R u121 (R u114 Z2516 114) 121),Z4043⟩,⟨(R u79 Z550 79),(R u101 Z1889 101),Z2837,(R u79 Z550 79)⟩,⟨Z1001,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1001⟩,⟨Z1214,Z2340,Z3445,Z1214⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1515 32),(R (R Z2619 u59 59) u179 179),(R (R Z4107 u36 36) u100 100)⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),(R u101 Z1937 101),(R (R Z2883 u64 64) u184 184),(R (R (R u14 Z693 14) u16 16) u142 142)⟩,⟨(R u85 Z1060 85),Z2170,(R Z3210 u122 122),(R u85 Z1060 85)⟩,⟨(R u121 Z1274 121),(R Z2379 u78 78),Z3612,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z440 65),Z1592,(R u114 Z2674 114),Z4132⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1996 101),(R u57 Z2925 57),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1108 85),(R Z2219 u123 123),(R Z3259 u123 123),(R u85 Z1108 85)⟩,⟨(R Z1338 u122 122),Z2414,Z3694,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2420,Z3817⟩,⟨Z455,(R u79 Z1599 79),Z2682,Z4140⟩,⟨(R u114 Z925 114),Z2019,(R u121 Z2939 121),(R u114 Z925 114)⟩,⟨(R u21 Z1130 21),Z2252,Z3292,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1422,Z2474,Z4025⟩,⟨(R (R Z506 u76 76) u78 78),Z1785,(R u114 Z2797 114),(R (R Z506 u76 76) u78 78)⟩,⟨Z971,(R u57 Z2076 57),(R u57 Z3112 57),Z971⟩,⟨Z1182,(R u101 Z2311 101),Z3322,Z1182⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1493 85),(R (R u114 Z2588 114) u122 122),(R (R Z4053 u36 36) u100 100)⟩,⟨(R u79 Z557 79),(R u37 Z1906 37),Z2842,(R u79 Z557 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2148,Z3187,(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1233 u96 96),Z2346,Z3500,(R Z1233 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1544,Z2639,Z4114⟩,⟨(R u79 Z759 79),Z1958,Z2889,(R u79 Z759 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2387,Z3641,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1369,(R u79 Z2426 79),Z3854⟩,⟨(R u12 Z463 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2691,Z4153⟩,⟨(R Z930 u81 81),Z2031,(R u121 Z2943 121),(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R (R Z2273 u76 76) u100 100),Z3298,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1441 u76 76) u96 96),Z2479,Z4032⟩,⟨(R u12 Z516 12),Z1809,Z2811,(R u12 Z516 12)⟩,⟨Z981,(R u121 Z2100 121),(R u121 Z3137 121),Z981⟩,⟨(R u32 Z1193 32),(R u101 Z2322 101),Z3328,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u14 Z1503 14) 32),(R (R u114 Z2593 114) u122 122),Z4058⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1911 37),(R Z2855 u117 117),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1037,Z2158,Z3199,Z1037⟩,⟨(R u57 Z1242 57),Z2358,Z3521,(R u57 Z1242 57)⟩⟩,⟨⟨Z372,(R u32 Z1554 32),(R Z2645 u123 123),Z4122⟩,⟨(R u79 Z776 79),(R u37 Z1969 37),Z2907,(R u79 Z776 79)⟩,⟨(R u21 Z1081 21),Z2200,Z3241,(R u21 Z1081 21)⟩,⟨Z1317,Z2399,Z3651,Z1317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1375,Z2435,Z3902⟩,⟨(R u14 (R u12 Z472 12) 14),Z1712,(R (R Z2776 u50 50) u53 53),Z4165⟩,⟨Z946,Z2051,Z3097,Z946⟩,⟨(R u85 Z1158 85),(R u37 Z2278 37),Z3307,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),Z2484,Z4039⟩,⟨Z528,(R (R Z1814 u97 97) u100 100),Z2815,Z528⟩,⟨(R Z988 u81 81),(R Z2112 u97 97),(R u121 Z3150 121),(R Z988 u81 81)⟩,⟨(R u32 Z1200 32),(R u14 Z2333 14),Z3375,(R u32 Z1200 32)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 (R u14 Z1512 14) 32),(R (R Z2615 u59 59) u179 179),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u79 Z656 79),(R u101 Z1933 101),Z2869,(R u79 Z656 79)⟩,⟨Z1041,(R Z2167 u122 122),(R Z3206 u122 122),Z1041⟩,⟨(R u121 Z1265 121),Z2369,Z3545,(R u121 Z1265 121)⟩⟩,⟨⟨Z405,(R u32 Z1562 32),Z2654,Z4129⟩,⟨Z894,(R u101 Z1986 101),Z2911,Z894⟩,⟨(R u85 Z1104 85),Z2211,Z3252,(R u85 Z1104 85)⟩,⟨Z1331,Z2409,Z3668,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1390 u123 123),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4018⟩,⟨(R u14 Z476 14),(R u114 Z1758 114),(R u114 Z2792 114),(R u14 Z476 14)⟩,⟨(R Z959 u17 17),Z2064,(R (R Z3102 u122 122) u123 123),(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),(R u37 Z2291 37),Z3317,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1484 85),(R u114 Z2579 114),Z4046⟩,⟨(R u79 Z551 79),(R u101 Z1891 101),Z2838,(R u79 Z551 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1010 u28 28) u148 148)⟩,⟨Z1215,Z2341,Z3488,Z1215⟩⟩,⟨⟨(R Z270 u5 5),(R u32 (R u14 Z1516 14) 32),Z2626,(R (R Z4110 u36 36) u100 100)⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),(R u101 Z1938 101),(R (R Z2884 u64 64) u184 184),(R (R (R u14 Z694 14) u16 16) u142 142)⟩,⟨(R u85 Z1062 85),Z2185,Z3211,(R u85 Z1062 85)⟩,⟨(R u121 Z1277 121),(R Z2380 u78 78),Z3613,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z441 65),(R u79 Z1595 79),(R u114 Z2675 114),Z4134⟩,⟨Z920,(R u101 Z1997 101),(R u57 Z2926 57),Z920⟩,⟨(R u85 Z1109 85),(R Z2220 u123 123),(R Z3260 u123 123),(R u85 Z1109 85)⟩,⟨(R Z1339 u122 122),(R u79 Z2415 79),Z3752,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3820⟩,⟨Z459,(R Z1601 u96 96),(R u114 Z2684 114),Z4150⟩,⟨(R u114 Z927 114),Z2020,(R u121 Z2940 121),(R u114 Z927 114)⟩,⟨(R u21 Z1131 21),Z2255,Z3293,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1424,Z2475,Z4027⟩,⟨(R (R Z507 u76 76) u78 78),(R (R Z1787 u33 33) u36 36),(R u114 Z2798 114),(R (R Z507 u76 76) u78 78)⟩,⟨Z972,(R u57 Z2080 57),(R u57 Z3117 57),Z972⟩,⟨(R u32 Z1187 32),(R u101 Z2313 101),Z3323,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1496,(R (R u114 Z2589 114) u122 122),Z4054⟩,⟨Z558,(R u37 Z1907 37),Z2849,Z558⟩,⟨Z1016,Z2152,Z3192,Z1016⟩,⟨(R Z1234 u96 96),(R u14 Z2347 14),Z3501,(R Z1234 u96 96)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1547 u78 78) u96 96),(R Z2641 u123 123),Z4115⟩,⟨(R u79 Z772 79),(R u37 Z1959 37),Z2899,(R u79 Z772 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,Z3644,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1370,(R u79 Z2427 79),Z3866⟩,⟨(R u14 Z465 14),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2753,Z4162⟩,⟨Z936,(R Z2034 u36 36),(R u121 Z2944 121),Z936⟩,⟨(R u21 Z1144 21),(R (R Z2274 u76 76) u100 100),Z3301,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1445 u76 76) u96 96),Z2480,Z4033⟩,⟨(R u12 Z520 12),Z1810,Z2812,(R u12 Z520 12)⟩,⟨Z982,(R u121 Z2102 121),(R u121 Z3138 121),Z982⟩,⟨(R u32 Z1196 32),Z2329,Z3351,(R u32 Z1196 32)⟩⟩,⟨⟨Z141,(R u32 Z1504 32),Z2594,Z4061⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1913 37),(R Z2856 u117 117),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1038,Z2161,Z3200,Z1038⟩,⟨(R u57 Z1245 57),Z2361,Z3522,(R u57 Z1245 57)⟩⟩,⟨⟨Z400,(R u32 Z1557 32),(R Z2646 u123 123),Z4123⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),Z2908,(R u79 Z812 79)⟩,⟨(R u21 Z1082 21),Z2201,Z3245,(R u21 Z1082 21)⟩,⟨Z1325,(R Z2404 u15 15),Z3661,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1378,Z2437,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u12 Z473 12),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z2778 u50 50) u53 53),Z4166⟩,⟨Z954,Z2057,(R (R Z3099 u122 122) u123 123),Z954⟩,⟨(R u85 Z1159 85),(R u37 Z2281 37),(R Z3314 u96 96),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1461 21),Z2485,Z4040⟩,⟨Z532,(R u37 Z1875 37),Z2823,Z532⟩,⟨Z989,Z2117,(R Z3155 u117 117),Z989⟩,⟨(R u32 Z1202 32),Z2335,Z3378,(R u32 Z1202 32)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1513 32),(R (R Z2616 u59 59) u179 179),(R (R Z4104 u36 36) u100 100)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1044 21),(R Z2168 u122 122),(R Z3207 u122 122),(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),Z2372,Z3547,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1579 u15 15),Z2656,Z4130⟩,⟨Z897,(R u101 Z1987 101),(R u57 Z2923 57),Z897⟩,⟨(R u85 Z1106 85),Z2214,Z3257,(R u85 Z1106 85)⟩,⟨(R Z1336 u122 122),Z2411,Z3670,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1391 u123 123),Z2467,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u14 Z478 14),(R (R Z1760 u97 97) u100 100),Z2793,(R u14 Z478 14)⟩,⟨Z967,(R u57 Z2067 57),Z3105,Z967⟩,⟨(R u85 Z1170 85),(R u101 Z2304 101),Z3318,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),(R u114 Z2580 114),Z4047⟩,⟨Z554,(R u101 Z1895 101),Z2839,Z554⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1221,(R u14 Z2342 14),Z3491,Z1221⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1517 14),Z2627,(R (R Z4111 u36 36) u100 100)⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),(R u101 Z1939 101),(R (R Z2885 u64 64) u184 184),(R (R (R u14 Z695 14) u16 16) u142 142)⟩,⟨(R u85 Z1066 85),Z2188,Z3231,(R u85 Z1066 85)⟩,⟨(R u121 Z1280 121),Z2382,Z3632,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z446 65),(R u79 Z1596 79),(R u114 Z2677 114),Z4137⟩,⟨(R u114 Z922 114),(R u101 Z1998 101),(R u57 Z2927 57),(R u114 Z922 114)⟩,⟨(R u85 Z1110 85),(R Z2221 u123 123),(R Z3262 u123 123),(R u85 Z1110 85)⟩,⟨(R Z1340 u122 122),Z2416,Z3756,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3823⟩,⟨(R u14 (R u12 Z460 12) 14),(R u32 Z1608 32),(R u114 Z2686 114),Z4151⟩,⟨(R u114 Z928 114),Z2025,(R u121 Z2941 121),(R u114 Z928 114)⟩,⟨(R u21 Z1133 21),Z2261,Z3295,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1429,Z2477,Z4030⟩,⟨Z512,(R (R Z1788 u33 33) u36 36),(R Z2803 u117 117),Z512⟩,⟨Z979,(R u121 Z2093 121),(R u57 Z3118 57),Z979⟩,⟨(R u32 Z1190 32),(R u101 Z2316 101),Z3325,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R (R u114 Z2591 114) u122 122),Z4055⟩,⟨(R u12 Z567 12),(R u37 Z1908 37),Z2850,(R u12 Z567 12)⟩,⟨Z1017,Z2154,Z3193,Z1017⟩,⟨Z1235,(R u14 Z2348 14),Z3517,Z1235⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1550 u78 78) u96 96),(R Z2642 u123 123),Z4120⟩,⟨(R u79 Z774 79),(R u37 Z1960 37),Z2900,(R u79 Z774 79)⟩,⟨(R u21 Z1079 21),Z2197,Z3239,(R u21 Z1079 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2390,Z3645,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,Z1372,(R u79 Z2428 79),Z3868⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2768,Z4163⟩,⟨Z943,Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123),Z943⟩,⟨(R u85 Z1156 85),(R (R Z2275 u76 76) u100 100),Z3302,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1446 u76 76) u96 96),Z2482,Z4034⟩,⟨(R u12 Z521 12),Z1811,Z2813,(R u12 Z521 12)⟩,⟨(R Z983 u81 81),(R u121 Z2106 121),(R u121 Z3143 121),(R Z983 u81 81)⟩,⟨(R u32 Z1197 32),Z2330,Z3352,(R u32 Z1197 32)⟩⟩,⟨⟨(R u12 Z149 12),(R u14 Z1510 14),Z2610,Z4063⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1915 37),Z2859,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1039,(R Z2164 u122 122),Z3204,Z1039⟩,⟨(R u57 Z1248 57),Z2366,Z3524,(R u57 Z1248 57)⟩⟩,⟨⟨Z401,(R u32 Z1558 32),Z2647,Z4124⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u37 Z1972 37),Z2909,(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u21 Z1085 21),Z2205,Z3246,(R u21 Z1085 21)⟩,⟨Z1326,(R Z2406 u15 15),Z3663,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1381,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3909⟩,⟨(R u12 Z474 12),(R u114 Z1755 114),(R u114 Z2790 114),Z4167⟩,⟨Z956,(R Z2058 u100 100),(R (R Z3100 u122 122) u123 123),Z956⟩,⟨(R u85 Z1166 85),(R u37 Z2284 37),(R Z3315 u96 96),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),Z2488,Z4041⟩,⟨(R Z538 u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2829 u53 53),(R Z538 u15 15)⟩,⟨Z995,Z2135,Z3158,Z995⟩,⟨Z1205,(R u14 Z2336 14),Z3427,Z1205⟩⟩,⟨⟨(R Z164 u36 36),(R u32 (R u14 Z1514 14) 32),(R (R Z2618 u59 59) u179 179),(R (R Z4105 u36 36) u100 100)⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R u101 Z1936 101),(R (R Z2881 u64 64) u184 184),(R (R (R u14 Z692 14) u16 16) u142 142)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2169 u122 122),(R Z3209 u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1271 121),(R Z2377 u78 78),Z3610,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z437 65),(R u79 Z1591 79),Z2665,Z4131⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1995 101),(R u57 Z2924 57),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1107 85),(R Z2217 u123 123),(R Z3258 u123 123),(R u85 Z1107 85)⟩,⟨(R Z1337 u122 122),Z2413,Z3689,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1392 u123 123),Z2472,Z4023⟩,⟨Z495,Z1765,Z2794,Z495⟩,⟨Z969,(R u57 Z2070 57),(R u57 Z3106 57),Z969⟩,⟨(R u85 Z1171 85),(R u101 Z2307 101),Z3319,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1488 85),(R u114 Z2583 114),Z4048⟩,⟨(R u79 Z555 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2840,(R u79 Z555 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1224,(R u14 Z2344 14),Z3495,Z1224⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z1519 14),Z2630,(R (R Z4112 u36 36) u100 100)⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),(R u101 Z1941 101),Z2887,(R (R (R u14 Z697 14) u16 16) u142 142)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1288,Z2383,Z3635,Z1288⟩⟩,⟨⟨(R u65 Z447 65),Z1597,Z2678,Z4138⟩,⟨Z923,(R u101 Z2000 101),(R u57 Z2928 57),Z923⟩,⟨(R u85 Z1111 85),(R Z2222 u123 123),(R Z3263 u123 123),(R u85 Z1111 85)⟩,⟨Z1341,(R u79 Z2417 79),Z3810,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
