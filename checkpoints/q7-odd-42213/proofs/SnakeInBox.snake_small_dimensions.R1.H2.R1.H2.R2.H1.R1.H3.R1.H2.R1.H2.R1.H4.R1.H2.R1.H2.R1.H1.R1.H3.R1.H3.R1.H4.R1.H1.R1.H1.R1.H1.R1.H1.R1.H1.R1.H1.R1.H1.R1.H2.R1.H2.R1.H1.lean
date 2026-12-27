import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2678113 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 33538661720085) (lf 1007715) (lf 141838207991812)) (node (lf 1543675923) (lf 4228309039) (lf 3482023) (lf 1543675923)) (node (lf 88520954929289) (lf 1794255) (lf 3293521) (lf 88520954929289)) (node (lf 26940786663433) (lf 1810525) (lf 1572928) (lf 26940786663433))) (node (node (lf 13221798021) (lf 855784546461073558) (lf 1126035161941164210) (lf 13221798021)) (node (lf 10182728842672787832836) (lf 141300197728433) (lf 3473695) (lf 10182728842672787832836)) (node (lf 6936696433977169445004) (lf 7449731143) (lf 3514795) (lf 6936696433977169445004)) (node (lf 1532077) (lf 9298167940976811278492) (lf 1532077) (lf 1532077))) (node (node (lf 40133852209159) (lf 68723570860085) (lf 16980598971) (lf 40133852209159)) (node (lf 1237015) (lf 15369543813) (lf 3424565) (lf 1237015)) (node (lf 29140078370853) (lf 1728595) (lf 3482023) (lf 29140078370853)) (node (lf 7449485359) (lf 1153045214430625952) (lf 7449485359) (lf 7449485359))) (node (node (lf 24740957921293) (lf 106115557138589) (lf 25636585534) (lf 24740957921293)) (node (lf 100615582834823) (lf 1477224663142154248) (lf 3547567) (lf 100615582834823)) (node (lf 1026919682631049348) (lf 188022327492630) (lf 3441023) (lf 1026919682631049348)) (node (lf 106114751766697) (lf 15638241481) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 9798992004) (lf 11363464594523139899412) (lf 811059) (lf 9798992004)) (node (lf 12013707411) (lf 106115691372719) (lf 3326223) (lf 12013707411)) (node (lf 87971199090824) (lf 7315529805) (lf 3473751) (lf 87971199090824)) (node (lf 92919941079177) (lf 68725987057741) (lf 1867876) (lf 92919941079177))) (node (node (lf 2617368583) (lf 1107989974220062870) (lf 17181884648) (lf 2617368583)) (node (lf 10537312403) (lf 1153027620231151776) (lf 3309863) (lf 10537312403)) (node (lf 157234323734542) (lf 14966972615) (lf 3424613) (lf 157234323734542)) (node (lf 4094042157) (lf 1843297) (lf 4094042157) (lf 4094042157))) (node (node (lf 40133852274697) (lf 68723839311925) (lf 1711436586065690684) (lf 40133852274697)) (node (lf 1677910023) (lf 5839069255) (lf 3359031) (lf 1677910023)) (node (lf 55528894341157) (lf 1761491) (lf 3252619) (lf 55528894341157)) (node (lf 12819243183) (lf 1603340847750594596) (lf 12819243183) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 139101174472861) (lf 17249050817) (lf 918828892453707908)) (node (lf 118209782145159) (lf 128107132035269) (lf 3342661) (lf 118209782145159)) (node (lf 3691323431) (lf 1108007568553951430) (lf 109961363914776) (lf 3691323431)) (node (lf 3691421747) (lf 128108407095464) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 99517749035156) (lf 2023651) (lf 4630683653)) (node (lf 1220629) (lf 105015844192430) (lf 3424537) (lf 1220629)) (node (lf 10404369013426366930962) (lf 14832771277) (lf 3178845) (lf 10404369013426366930962)) (node (lf 128104447385737) (lf 15101305051) (lf 128104447385737) (lf 128104447385737))) (node (node (lf 11208302727) (lf 4094124083) (lf 2097384) (lf 11208302727)) (node (lf 10537345173) (lf 55530505183301) (lf 3522857) (lf 10537345173)) (node (lf 123705863938201) (lf 53331750395977) (lf 3359079) (lf 123705863938201)) (node (lf 12684992677) (lf 23623114832) (lf 12684992677) (lf 12684992677))) (node (node (lf 110511187370119) (lf 68723570810925) (lf 141304224522429) (lf 110511187370119)) (node (lf 47830433718279) (lf 12027664488512367419398) (lf 3506487) (lf 47830433718279)) (node (lf 125905692598437) (lf 14430134419) (lf 3391869) (lf 125905692598437)) (node (lf 8781505959783715618958) (lf 128108474179749) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 9961593105863934074886) (lf 1564735) (lf 3187075) (lf 9961593105863934074886)) (node (lf 1253401) (lf 1044945627757707400) (lf 3457353) (lf 1253401)) (node (lf 10846928735012546469894) (lf 1108007568553853078) (lf 1376296) (lf 10846928735012546469894)) (node (lf 3691405331) (lf 1639378441399271468) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 13221568645) (lf 1396149973036711974) (lf 2056371) (lf 13221568645)) (node (lf 15944596496389) (lf 175926223028272) (lf 3326235) (lf 15944596496389)) (node (lf 33537051025429) (lf 15906611405) (lf 3375457) (lf 33537051025429)) (node (lf 1044931881915941000) (lf 15101304989) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 13355901063) (lf 1548349) (lf 8389615675) (lf 13355901063)) (node (lf 10537312389) (lf 125907840344261) (lf 3326251) (lf 10537312389)) (node (lf 123705863905425) (lf 123709085573321) (lf 3539303) (lf 123705863905425)) (node (lf 15906349229) (lf 141302345474257) (lf 15906349229) (lf 15906349229))) (node (node (lf 110511187370117) (lf 106115557187741) (lf 1153060609606779068) (lf 110511187370117)) (node (lf 3691175943) (lf 117661570228358) (lf 3408193) (lf 3691175943)) (node (lf 125906229436549) (lf 14094467220) (lf 3539325) (lf 125906229436549)) (node (lf 35737416572945) (lf 7449665575) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 7674566190327676371080) (lf 4362592303) (lf 3326211) (lf 7674566190327676371080)) (node (lf 1261021641035644936) (lf 745551) (lf 3260747) (lf 1261021641035644936)) (node (lf 100617059360903) (lf 16846135515) (lf 1490998) (lf 100617059360903)) (node (lf 12148170899) (lf 138554371571884) (lf 12148170899) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 1387141674136125476) (lf 1007699) (lf 1106053)) (node (lf 1812127763) (lf 516151) (lf 3514795) (lf 1812127763)) (node (lf 87971199107220) (lf 14631420108) (lf 3359063) (lf 87971199107220)) (node (lf 1333091880732508196) (lf 68725987057755) (lf 1638472) (lf 1333091880732508196))) (node (node (lf 1105927) (lf 1107989974220161190) (lf 2023639) (lf 1105927)) (node (lf 99516071190675) (lf 141300197728417) (lf 3490079) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 7449731087) (lf 3539297) (lf 8117288054694580748428)) (node (lf 1532079) (lf 123710025195735) (lf 1532079) (lf 1532079))) (node (node (lf 22541666164741) (lf 68723570860061) (lf 138555311210682) (lf 22541666164741)) (node (lf 1677910035) (lf 1026932878649892996) (lf 3473717) (lf 1677910035)) (node (lf 55528357437477) (lf 6107619411) (lf 3359091) (lf 55528357437477)) (node (lf 4228243495) (lf 827491) (lf 4228243495) (lf 4228243495))) (node (node (lf 42333143965709) (lf 139101174472885) (lf 25636487230) (lf 42333143965709)) (node (lf 118207768879239) (lf 1477224663142137864) (lf 3178821) (lf 118207768879239)) (node (lf 1368103) (lf 1540278906820018198) (lf 3506559) (lf 1368103)) (node (lf 106114751766673) (lf 15638241449) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 1387141674136010772) (lf 679987) (lf 1409359877)) (node (lf 14161191059) (lf 105565935583414) (lf 3178773) (lf 14161191059)) (node (lf 1946378259) (lf 6241755205) (lf 3490135) (lf 1946378259)) (node (lf 128104447402149) (lf 53332555702301) (lf 2064508) (lf 128104447402149))) (node (node (lf 2617434119) (lf 9076653868811560468630) (lf 17181884648) (lf 2617434119)) (node (lf 12147925139) (lf 1153027620231053472) (lf 3375401) (lf 12147925139)) (node (lf 157234323701774) (lf 1712209) (lf 3457381) (lf 157234323701774)) (node (lf 7315267629) (lf 193520556802128) (lf 7315267629) (lf 7315267629))) (node (node (lf 40134926082057) (lf 35738221912093) (lf 1711436586065559612) (lf 40134926082057)) (node (lf 3691192343) (lf 47833655336967) (lf 3408183) (lf 3691192343)) (node (lf 55528894275589) (lf 1794259) (lf 3449251) (lf 55528894275589)) (node (lf 11879702671) (lf 1603336999258325028) (lf 11879702671) (lf 11879702671))) (node (node (lf 1140973575) (lf 139100905971885) (lf 17248821441) (lf 1140973575)) (node (lf 819738705199775878) (lf 128106595131529) (lf 3227975) (lf 819738705199775878)) (node (lf 2751782919) (lf 999917328870719638) (lf 1245208) (lf 2751782919)) (node (lf 3959857203) (lf 1941613) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 9463472261) (lf 846776247694688404) (lf 2023635) (lf 9463472261)) (node (lf 15944596496403) (lf 1581121) (lf 3473689) (lf 15944596496403)) (node (lf 119859250954395) (lf 15906513101) (lf 3277149) (lf 119859250954395)) (node (lf 792726454291169416) (lf 16980353243) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 13355786375) (lf 12819341499) (lf 2056315) (lf 13355786375)) (node (lf 99516071190661) (lf 55530236715013) (lf 3162411) (lf 99516071190661)) (node (lf 106113677893777) (lf 53331750395921) (lf 3408231) (lf 106113677893777)) (node (lf 11611185293) (lf 193520556802128) (lf 11611185293) (lf 11611185293))) (node (node (lf 84122371432581) (lf 68723570810909) (lf 139104127525053) (lf 84122371432581)) (node (lf 47832447000599) (lf 118211393167559) (lf 3522871) (lf 47832447000599)) (node (lf 99517145063557) (lf 14832672917) (lf 3416479) (lf 99517145063557)) (node (lf 1450033) (lf 1062977070778040516) (lf 1450033) (lf 1450033))) (node (node (lf 96216999387271) (lf 4362592315) (lf 3227907) (lf 96216999387271)) (node (lf 1261021641035644936) (lf 1044949476249747592) (lf 3539273) (lf 1261021641035644936)) (node (lf 100617059377319) (lf 6241869851) (lf 1474612) (lf 100617059377319)) (node (lf 3959840787) (lf 139104127590605) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 11074117765) (lf 1396149973036711958) (lf 1859795) (lf 11074117765)) (node (lf 29139004497941) (lf 175926223011888) (lf 3375389) (lf 29139004497941)) (node (lf 51129237069845) (lf 5436465223) (lf 3408225) (lf 51129237069845)) (node (lf 385069) (lf 16980353229) (lf 385069) (lf 385069))) (node (node (lf 13356032135) (lf 35738222026805) (lf 1007707) (lf 13356032135)) (node (lf 12147990677) (lf 15369576645) (lf 3178801) (lf 12147990677)) (node (lf 123708011454617) (lf 123709085573265) (lf 3178861) (lf 123708011454617)) (node (lf 3288719399) (lf 141302345474209) (lf 3288719399) (lf 3288719399))) (node (node (lf 110511187435657) (lf 139101174472891) (lf 1139548160517701820) (lf 110511187435657)) (node (lf 5838921751) (lf 1646665) (lf 3440961) (lf 5838921751)) (node (lf 810742502202318980) (lf 14765555860) (lf 3359103) (lf 810742502202318980)) (node (lf 11215908654132681342992) (lf 196819964149830) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 7674638256168252850316) (lf 532543) (lf 3350935) (lf 7674638256168252850316)) (node (lf 153933305790472) (lf 181425459019852) (lf 3293515) (lf 153933305790472)) (node (lf 95668787273862) (lf 14832853147) (lf 138550679928886) (lf 95668787273862)) (node (lf 12550856883) (lf 1957999) (lf 12550856883) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 1387141674136125460) (lf 1007667) (lf 1204357)) (node (lf 10134659219) (lf 516143) (lf 3547567) (lf 10134659219)) (node (lf 84122707067016) (lf 5436448837) (lf 3408215) (lf 84122707067016)) (node (lf 1333088032240467976) (lf 53332555816989) (lf 1753174) (lf 1333088032240467976))) (node (node (lf 4764803079) (lf 1107989974220161174) (lf 2023607) (lf 4764803079)) (node (lf 10268876947) (lf 869299194305052832) (lf 3522847) (lf 10268876947)) (node (lf 8117414157133615890572) (lf 14027448519) (lf 3375461) (lf 8117414157133615890572)) (node (lf 12483674284) (lf 123710025162959) (lf 12483674284) (lf 12483674284))) (node (node (lf 40133852209157) (lf 35738221977645) (lf 2072701) (lf 40133852209157)) (node (lf 30238247673875) (lf 1630279) (lf 3506485) (lf 30238247673875)) (node (lf 29139809902597) (lf 5839151123) (lf 3391859) (lf 29139809902597)) (node (lf 7449468967) (lf 1868003) (lf 7449468967) (lf 7449468967))) (node (node (lf 86321394720901) (lf 106115557073053) (lf 210014909087806) (lf 86321394720901)) (node (lf 118209782161559) (lf 128106595147973) (lf 3227973) (lf 118209782161559)) (node (lf 30239724216359) (lf 188022327394326) (lf 3539327) (lf 30239724216359)) (node (lf 106114751733905) (lf 128108474212521) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 4630585349) (lf 103366241173668) (lf 1666398938913718322) (lf 4630585349)) (node (lf 14161207443) (lf 105565935583406) (lf 3375385) (lf 14161207443)) (node (lf 3959660571) (lf 7315497029) (lf 3539287) (lf 3959660571)) (node (lf 97318121808009) (lf 68725987057693) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 4764917767) (lf 1531963) (lf 2097398) (lf 4764917767)) (node (lf 86321931657349) (lf 1153027620096835744) (lf 3408169) (lf 86321931657349)) (node (lf 88521223381137) (lf 53331750412361) (lf 3506533) (lf 88521223381137)) (node (lf 7315365933) (lf 23623114844) (lf 7315365933) (lf 7315365933))) (node (node (lf 84122371432583) (lf 68723839311917) (lf 14020088513050138345532) (lf 84122371432583)) (node (lf 5838675991) (lf 5839118407) (lf 3424567) (lf 5838675991)) (node (lf 10773348923201055662084) (lf 1728659) (lf 3187075) (lf 10773348923201055662084)) (node (lf 12819226791) (lf 130307766132933) (lf 12819226791) (lf 12819226791))) (node (node (lf 3154255887) (lf 139100905971869) (lf 141304157438144) (lf 3154255887)) (node (lf 963853893275631750) (lf 1044949476249747652) (lf 3375433) (lf 963853893275631750)) (node (lf 3691372583) (lf 1108007568553951382) (lf 100066027552796) (lf 3691372583)) (node (lf 3557187603) (lf 68726792429645) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 10000343173) (lf 103366241058964) (lf 2023603) (lf 10000343173)) (node (lf 29138736029715) (lf 1441187619047702576) (lf 3490073) (lf 29138736029715)) (node (lf 119859250946194) (lf 14832738501) (lf 3293533) (lf 119859250946194)) (node (lf 1044931881915957412) (lf 15101305037) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 10134610055) (lf 12685107355) (lf 1024123) (lf 10134610055)) (node (lf 10268876933) (lf 1459208065542299652) (lf 3244331) (lf 10268876933)) (node (lf 123708011454621) (lf 53331750363153) (lf 3424615) (lf 123708011454621)) (node (lf 15906218149) (lf 141302345490653) (lf 15906218149) (lf 15906218149))) (node (node (lf 92918464454789) (lf 68723570745373) (lf 1153060609606910172) (lf 92918464454789)) (node (lf 3691175955) (lf 118210990497927) (lf 3350935) (lf 3691175955)) (node (lf 125906229469349) (lf 14765670596) (lf 3441021) (lf 125906229469349)) (node (lf 35737416622121) (lf 1062977070778040484) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 113811198713999) (lf 4362592311) (lf 3252619) (lf 113811198713999)) (node (lf 1261021641035644936) (lf 1044949476249731208) (lf 3162443) (lf 1261021641035644936)) (node (lf 96218610196615) (lf 12765696388745191374874) (lf 109963377180726) (lf 96218610196615)) (node (lf 12282405043) (lf 139104127590573) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 11074183301) (lf 1396146124410372118) (lf 1859763) (lf 11074183301)) (node (lf 29138736029701) (lf 141300197744801) (lf 3522845) (lf 29138736029701)) (node (lf 10478164998020038606868) (lf 7449747535) (lf 3440993) (lf 10478164998020038606868)) (node (lf 163831125229612) (lf 14832738461) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 1122313) (lf 35738222026781) (lf 1007675) (lf 1122313)) (node (lf 12147925125) (lf 13490495621) (lf 3375413) (lf 12147925125)) (node (lf 123708011454609) (lf 123709085556937) (lf 3342701) (lf 123708011454609)) (node (lf 4228259887) (lf 1153045214564941984) (lf 4228259887) (lf 4228259887))) (node (node (lf 110512261243017) (lf 139100906021045) (lf 25636585582) (lf 110512261243017)) (node (lf 100615582834835) (lf 40136939708425) (lf 3506497) (lf 100615582834835)) (node (lf 1026915284316102788) (lf 1761367) (lf 3383707) (lf 1026915284316102788)) (node (lf 106114751783081) (lf 196819964149798) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 7674638256168252850312) (lf 4228341815) (lf 3416479) (lf 7674638256168252850312)) (node (lf 153933305774088) (lf 1695949) (lf 3342667) (lf 153933305774088)) (node (lf 1384489) (lf 16846151899) (lf 109964048269376) (lf 1384489)) (node (lf 12282388627) (lf 909391) (lf 12282388627) (lf 12282388627))))) (node (node (node (node (lf 1204359) (lf 1387137825643986964) (lf 811091) (lf 1204359)) (node (lf 10403094675) (lf 106115691405495) (lf 3383707) (lf 10403094675)) (node (lf 87971199107208) (lf 6241787981) (lf 3424599) (lf 87971199107208)) (node (lf 1333091880732508168) (lf 68725718605853) (lf 1835104) (lf 1333091880732508168))) (node (node (lf 1543626759) (lf 1107986125593821334) (lf 16577650871) (lf 1543626759)) (node (lf 99516339626131) (lf 1153027620231151792) (lf 3178789) (lf 99516339626131)) (node (lf 157234323734550) (lf 14966989007) (lf 3391845) (lf 157234323734550)) (node (lf 3288703013) (lf 123160269373646) (lf 3288703013) (lf 3288703013))) (node (node (lf 22541666230281) (lf 35738221977629) (lf 1711436586065690716) (lf 22541666230281)) (node (lf 47830433718291) (lf 47834058006599) (lf 3522869) (lf 47830433718291)) (node (lf 55528894308389) (lf 6107586579) (lf 3539315) (lf 55528894308389)) (node (lf 7449600047) (lf 1603340847750594628) (lf 7449600047) (lf 7449600047))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 17249050849) (lf 95118293082253)) (node (lf 118209782145171) (lf 128107132035271) (lf 3293509) (lf 118209782145171)) (node (lf 3154452519) (lf 1540278906820018198) (lf 1179664) (lf 3154452519)) (node (lf 1466419) (lf 15638012073) (lf 1466419) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 103366241173652) (lf 2056439) (lf 2483200005)) (node (lf 7748434236364146507923) (lf 105565935550638) (lf 3408153) (lf 7748434236364146507923)) (node (lf 6107144219) (lf 14027432133) (lf 3359067) (lf 6107144219)) (node (lf 128104984289445) (lf 12839492372788972978204) (lf 128104984289445) (lf 128104984289445))) (node (node (lf 10134560903) (lf 4228358203) (lf 2015464) (lf 10134560903)) (node (lf 99516339658901) (lf 1613893) (lf 3457321) (lf 99516339658901)) (node (lf 106113677893785) (lf 53331750412305) (lf 3539301) (lf 106113677893785)) (node (lf 12685025453) (lf 193520556802128) (lf 12685025453) (lf 12685025453))) (node (node (lf 92919001325703) (lf 68723839311901) (lf 141304224768221) (lf 92919001325703)) (node (lf 30238247673863) (lf 5839052807) (lf 3473719) (lf 30238247673863)) (node (lf 99517413531813) (lf 14698602707) (lf 3375485) (lf 99517413531813)) (node (lf 12819226767) (lf 130307766132901) (lf 12819226767) (lf 12819226767))) (node (node (lf 5301739535) (lf 7084401006900703232156) (lf 3162371) (lf 5301739535)) (node (lf 963870385950048390) (lf 936859236700815496) (lf 3424585) (lf 963870385950048390)) (node (lf 3691307015) (lf 1108003719927611542) (lf 1277980) (lf 3691307015)) (node (lf 3959873587) (lf 68726792429613) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 2056403) (lf 11074084997)) (node (lf 29139004465171) (lf 175926223028284) (lf 3522841) (lf 29139004465171)) (node (lf 1286173) (lf 15906480325) (lf 3318163) (lf 1286173)) (node (lf 1044931881915957384) (lf 16980386013) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 11208417415) (lf 16845889723) (lf 8389615707) (lf 11208417415)) (node (lf 12147957909) (lf 13758963909) (lf 3309867) (lf 12147957909)) (node (lf 106113677861009) (lf 12396576851988690042896) (lf 3457383) (lf 106113677861009)) (node (lf 12684992653) (lf 141302345490593) (lf 12684992653) (lf 12684992653))) (node (node (lf 92919001325701) (lf 106115557187765) (lf 1153060609606910140) (lf 92919001325701)) (node (lf 47832446984211) (lf 113263121064070) (lf 3375425) (lf 47832446984211)) (node (lf 125905424130181) (lf 14765670548) (lf 3506557) (lf 125905424130181)) (node (lf 35737416605737) (lf 1044961022799544484) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 113261375774854) (lf 4362592311) (lf 3293443) (lf 113261375774854)) (node (lf 153933305790484) (lf 745549) (lf 3244363) (lf 153933305790484)) (node (lf 100616656707719) (lf 14967087323) (lf 123157516910646) (lf 100616656707719)) (node (lf 12550840499) (lf 130307430383788) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 13221666949) (lf 1396149973036613654) (lf 1728691) (lf 13221666949)) (node (lf 29139004465157) (lf 106115557105825) (lf 3359007) (lf 29139004465157)) (node (lf 10478164998020038557708) (lf 5436465167) (lf 3490145) (lf 10478164998020038557708)) (node (lf 1433773) (lf 16980353181) (lf 1433773) (lf 1433773))) (node (node (lf 22541666164743) (lf 68723839311931) (lf 8255135803) (lf 22541666164743)) (node (lf 6641530511650192507012) (lf 15369609413) (lf 3391797) (lf 6641530511650192507012)) (node (lf 1351717) (lf 1008921229322191048) (lf 3285391) (lf 1351717)) (node (lf 3288719375) (lf 1153045214564843680) (lf 3288719375) (lf 3288719375))) (node (node (lf 7379454313395251101828) (lf 106115557138605) (lf 210014909087806) (lf 7379454313395251101828)) (node (lf 118207768879251) (lf 1477220814650114056) (lf 3522881) (lf 118207768879251)) (node (lf 1026919682362613892) (lf 188022327492678) (lf 3408255) (lf 1026919682362613892)) (node (lf 106114751783057) (lf 196819158614054) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 516155) (lf 3449251) (lf 7674638256168252833928)) (node (lf 88520954929301) (lf 1794253) (lf 3178833) (lf 88520954929301)) (node (lf 26940786663461) (lf 9224371956933029675162) (lf 117660629778496) (lf 26940786663461)) (node (lf 1482805) (lf 909359) (lf 1482805) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def p2678113 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a2c6c275052d 0x1054114458f8592 0x152c28e42218442 0x16461d682298922) (w 0x11822c9c1f50449 0x165e1418595886a 0x149a2ccc40308c1 0x140c1b245278aa6)) (q (w 0x3ec2cdc48d090e 0x167e2ae85028b3b 0x13441ef84090439 0x142c24084830a6e) (w 0x12060b483650a12 0x157426445a18592 0x3dc10d848d0b47 0x154c2a845a583d2))) (q (q (w 0x111c2d4c51b0b4f 0x16ae1f68389075a 0x67414081650431 0x11d425384b5029a) (w 0x4237847308e2 0x49411a8114829b 0x167c24641238246 0x101410d423586c2)) (q (w 0x158426884a788c2 0x141c285847f0906 0x16be20583608b5b 0x156a2d8c1e90435) (w 0x11842a785b38aba 0xdc22dac4350896 0xb4c1b5c36b0826 0xaf41ac4371874a)))) (q (q (q (w 0x8122dcc0bd0b6f 0x102c12385bb8136 0x16fe06683648b7b 0x13622e0c0b706ad) (w 0x157428c45c38aa6 0xec42e3c55b0b8b 0x121c2a1840c8b93 0x13062a584c08a87)) (q (w 0x172e29b85410a11 0xf4a2e6c3e70861 0x171428145cf87ca 0x147a2e2c35f0a07) (w 0x174626e851f8a42 0x170c25f45d38762 0x158c28f83ae8bab 0x176615b83548baf))) (q (q (w 0x135a2edc27708c1 0x168c26b45dd8aba 0x178620a820e8bbf 0xd6a2f1c1e10349) (w 0x132410c45e5856e 0x17a6212842e8bcf 0x2dc2b945eb87ce 0x12dc28b84fa8bdb)) (q (w 0x10b22f7c19d05f6 0x109421645f18846 0x17d60fc820e8be7 0x2ac00445f78156) (w 0x17ee1f3842e8bf3 0x12e60ce847b0971 0xd7a2fec34906ad 0x10241e545ff8b32))))) (q (q (q (q (w 0x180e1cf83568c03 0x12fa302c1f5041d 0x17742ad46078aa6 0x14c62ae85308ab7) (w 0x6722eec43b08c1 0x16641b044b7896e 0x182e21382268c13 0x8722efc5df052d)) (q (w 0x1552264c4870992 0x112c10284c18982 0x183604d838d04a6 0x112a2aac54b0aa9) (w 0x2f42fc460f8982 0x18461c6844a8bf3 0xdb22f2c39d0bc9 0x113c21046138692))) (q (q (w 0x185613b8218889f 0x177e13b85df0431 0x170e14b85c30aa1 0x185e06080910209) (w 0x17fa30cc2bb07ad 0x11fc24185610a16 0x9dc10c84cd09a2 0x15842a5850688ff)) (q (w 0x101420585db06be 0x9ec14c440b88fe 0x14742a584ee88ff 0xb861d882e10907) (w 0x1584266c54b0999 0x141e230821909df 0x425a854908e5 0xf5c0da83f88a3b)))) (q (q (q (w 0x9ac0d245ff87a6 0x16a4225425d84ba 0x80a30ec3b30c37 0x7d4108461f83d2) (w 0xfce1f983d28c43 0xf2a311c1e90431 0x171c2304625828e 0x18a613d83b10c4f)) (q (w 0x165a23cc47b08f1 0x1484285447b8bae 0x17d22ebc4d10a17 0x10d422540a7814e) (w 0x10d414185068beb 0x16a62d483b28c57 0x112a2e2c5c50759 0x175414b45c38b86))) (q (q (w 0xeb2316c2050bab 0x9242ef461b8c36 0x175c10e462f83d2 0x18c6066859c8baf) (w 0x224bc485092d 0x179a239c47508e6 0x164407e4475890e 0x164602380fa890f)) (q (w 0x8322f3c30d088d 0x1214258463383ea 0x134e24284d28963 0x121426346358432) (w 0x131e28e819c890b 0xbea25ac4b50339 0x95c0d244f789ee 0x12fc2a9848e8a3b)))))) (q (q (q (q (q (w 0x6c60d8820e8c6f 0x176a278c54109e1 0x32c10f4639880a 0x18f620284608c77) (w 0x11be238846f0001 0x12f2238c2830c75 0x1504257463f8b3e 0x175e2eb8362895f)) (q (w 0x136c248c54b0921 0x190e02280fc8c83 0x3ea322c2c107ad 0x9dc2e146478096) (w 0x27407e45c3886a 0x192e202844a8c93 0x11f425f8551040a 0xd9428183b088fb))) (q (q (w 0x1546160835a897f 0x19361a681fd0841 0x80a327c34d0c05 0x94c30d45d58baa) (w 0x194e02e81088ca3 0x147232ac1d90535 0xabc1ad451d84be 0x19661a483588caf)) (q (w 0x147232dc27b08c1 0xaa615582a903be 0x105422b83cf0419 0xf3e218842d081e) (w 0x17ba07ac09101e9 0x158232ec10d021e 0x11ac216465f8a96 0x67c0d0828c8cc3)))) (q (q (q (w 0x199623585f08cc7 0xdba294c5550a51 0x155621380e706a2 0x17ca333c34906dd) (w 0x9940d2466988d6 0xf84217425984b2 0x19ae235843084cb 0x19b601c803b044d)) (q (w 0x19be1fe83ff0bdd 0x41a338c1cd02f5 0x19b433846738062 0x3941b78227044a) (w 0x42400b82108ce3 0x2dc10846758166 0xdd608783748cef 0x50c22685290791))) (q (q (w 0x157424d414387de 0x43c1ba811d0a1e 0x197c29a410f8686 0x14da226c46506eb) (w 0x9540a144658a82 0xd9c31f82088287 0xd9e1a281ed012e 0x131a24dc06d0cb9)) (q (w 0x434085806b00da 0x14aa035c1270256 0x54081406d8a82 0x641ac4015820e) (w 0x43605a81090217 0x19ca287c0b7041d 0xb242c14529806e 0x2dc1ac452b8b0a))))) (q (q (q (q (w 0x107620e82108a6f 0x22a0c3490a6d 0x18432e447988f2 0xdaa030c11d023e) (w 0x36c2bc411d8746 0xa36119828c8c7f 0x84232fc27b0b69 0x734113467382b2)) (q (w 0x118a33cc1f50b26 0xf0c1ee467b8ab6 0x164c33c828c8cfb 0x6c60d88210851b) (w 0x19e6002800301dd 0xf7a26fc4e109bd 0x83a33fc2c90786 0x572146c1f5051a))) (q (q (w 0x1a0610883590576 0x118a341c0370445 0x152c29a437586ea 0x152e1cb83568a6b) (w 0x1a16133825b0349 0x1292086c4130219 0x10d432d44a589c2 0x15ec127856c8d0f)) (q (w 0x7d40fc80ee8adb 0x6c0d9815c8af7 0x6ce21285928037 0x10ba215c4250855) (w 0xe3432846898846 0x623b80008ca3 0xbea0cec4b30339 0x13e417d447789ea)))) (q (q (q (w 0x13d627d82fa8967 0x103217dc4fd05f5 0x151c20644f98a8a 0x127e2ae849e881b) (w 0x125227cc55309f1 0x148425144958a42 0x1276270849c8947 0x11da0cec54d0339)) (q (w 0x152427244778a9a 0x13962a484ea89c3 0x139a259c53f0965 0x145c28044e78a2e) (w 0x13ee28b851489d7 0x13d2000c5170001 0x135424444f58a2e 0x126626a84988913))) (q (q (w 0x80a26ac4270ce1 0x57227ec1470c02 0x140610881b1002e 0x13f6303852709f9) (w 0x14562b284d30435 0x145e0f482830b2e 0x14861fb81b908b1 0x55429fc1f90421)) (q (w 0x151e15783588a8b 0x152605280b50011 0x11522a6c1530421 0xd3400445218a42) (w 0x14822aec5c10aa7 0x4aa300c355062e 0x4ac03781270936 0x85400d812480df))))))) (q (q (q (q (q (q (w 0x126e0da83f6824b 0x115c22c820d0632 0x692338c40f082a 0x11ca0efc1e303be) (w 0x106422d40c5818a 0x26407e41e387ee 0x1a2e0b4867c8833 0xeb2346c5c70759)) (q (w 0x2ec1ab468f870a 0xf7a349c39f0d23 0xa0c231469582d2 0x1a6605e83568d2f) (w 0x118234dc0930001 0x33c062427f84fe 0x1a76065821a818b 0x49c34b83230cb9))) (q (q (w 0x133425185610256 0x1232191c28309a2 0x101407984610b66 0xc8c238821b0302) (w 0xe041c583570122 0x49a191c2830196 0x129a251c565094a 0x148c28c84d30b66)) (q (w 0x13361a48690894f 0x90e12184390895 0x117a21cc51f0759 0xfc232ec1bd0382) (w 0x12ea29dc4770a76 0x13fa0edc1db033a 0xfc225dc33708ee 0x11e427443f18356)))) (q (q (q (w 0x13fe00884e9856a 0x19f2016c02d07bd 0xb2348c1c10376 0xc241f8402b8056) (w 0xfc619684f6805b 0xbde17c82f7066d 0xbe6139843d08c1 0x1a7e1d8831d08b9)) (q (w 0x612350c0210011 0x100434f46a3801e 0x1a9e065821c8d4b 0x1aa60ea81d7096d) (w 0xb8e1d8848305c5 0x120e26b85b308c1 0x7e405581b10d01 0x3a41b746818b72))) (q (q (w 0xa5a355c42705aa 0x120c14b46ad89be 0x17ba357c23d0907 0x190407e42f985f2) (w 0x19ee33d82988c83 0xc8e0ea81d70645 0x168c2d986390435 0x1ac615982de8c73)) (q (w 0x1ace13080bb0c09 0xf0c345832107bd 0x13bc2cb46b582d2 0xb0a35bc47109df) (w 0x1ae61ab8359062a 0x11c235dc0050156 0x137c26982990302 0x11c634685948303))))) (q (q (q (q (w 0x186a320c6410531 0x134c29c468d886a 0x10f40f785068d7b 0x11d623a84aa8d7f) (w 0x1b0604883810bf9 0x3ca2e8c5d10759 0x1a22361c4d1092a 0xeb2362c17d07d2)) (q (w 0x8a41d846c78702 0xb4c181422981fa 0xcdc27584b68d93 0xfb41f7831f066f) (w 0x4ac22383af03de 0x12942d3851f0436 0x15942af856309a6 0x10d435b859702ca))) (q (q (w 0x15ba0f7c2830196 0xea41a4846d0d26 0x135c2d1821a863f 0x7be1c681ee8d97) (w 0x604093811901e5 0x3ce14180cb094a 0x100417c8305078d 0x159434b85db063a)) (q (w 0xbdc01680f30a5e 0x1aa425c84eb0a7a 0x75c0ea81ef047a 0x163414c8323075e) (w 0x18e426b848d0a32 0xb613a80cb0b12 0x18e2079c3490b71 0x64176411984ee)))) (q (q (q (w 0x5a435b418185e6 0x46426b829883df 0x7642c042f384ee 0x1aac340800885ef) (w 0x19ea17cc0f30692 0xbe42bc430584f6 0x160217cc6c502fa 0xd62016c349005a)) (q (w 0xb9400483238156 0xb418f42e585aa 0xbcc2c0402d85b6 0xbdc172836f0182) (w 0xd2407982f9005a 0xb63628423085e 0x10b2079c1ef0b15 0x110a016c423005a))) (q (q (w 0x171c22e42e586f2 0xcac1d742f3875a 0xc7e21a845c85ef 0x108c216846901e5) (w 0x10b2016c02d05f2 0xb42c240f388da 0xbe6234842c805b 0xac615883ed078d)) (q (w 0xec418e831b07b5 0xfb619a83b086f3 0x1ec03e801300d1 0x1a619983ae8027) (w 0x10b203ec339077d 0x68c147444388ce 0x2cc084428b8516 0x1094221428f80b2)))))) (q (q (q (q (q (w 0xf361e6852089d7 0x64290c41f0a6d 0xc4082453d8cea 0x100c1b045c7844e) (w 0xeb428183608c73 0xf1e1f583c68ceb 0x16d21f5c4350ca1 0x186a34bc38d04a6)) (q (w 0x14c08446b78806 0x1b3e02880088d9b 0xdb4368c32905ad 0x108c1a886d386de) (w 0x1b5e07181068dab 0x57236cc3810ce9 0x42236dc02107a2 0x85236ec103005e))) (q (q (w 0x6401081090546 0x186c20186748dbf 0x8440d8815c8dc3 0x1b962cf83608dc7) (w 0x7d421286830365 0x146420186e48d07 0x5ea314c3b10c52 0x189c1d646e5806e)) (q (w 0x1ba623485f08dcf 0x1bae1b285cb07b5 0x1bb609981df0559 0x1b6a377c34906a9) (w 0xaec1aa46db8362 0x1bce07486668de3 0x19d237ac3c30791 0x7c1ab46f78686)))) (q (q (q (w 0x7e435046f986aa 0x3da350c215041e 0x9dc2d646fb8136 0x2e415e835a8dfb) (w 0x1c060da815a8dff 0x85222cc26908b1 0xaec1ac470382aa 0x1c1e1cf845a8e0b)) (q (w 0xdba384c41306b1 0xdb2385c36d0652 0x129c1d6470d8846 0x1a72253c2750196) (w 0xe7c2fe469d83d2 0xd5c18a83588e1f 0x130c03683ca8e23 0x1b2e36582968e27))) (q (q (w 0x176a38ac1d90531 0xa0c34e45db886a 0x1c5e1ca835a8d3b 0xdb238cc34906d1) (w 0xd2401cc3690072 0xdc1b7471b8846 0x1c7602480fa806f 0x1c7e29c84d30c29)) (q (w 0x65a390c1e90409 0x2c43014723809e 0xd6a392c3490c07 0xd4404747278576) (w 0x23e06f80a303f2 0x1c12394c34d06ad 0xc3c1e0472b869a 0x1cbe2e484628e5b))))) (q (q (q (q (w 0x102a398c3e70d11 0xb5c1b4440b82d2 0xe84180837705af 0x2dc2fe43698e22) (w 0x1cd615d86ee8e67 0xdb2115c2710455 0x2d40824737869e 0x109c07286128e73)) (q (w 0xf5c38083d28c27 0x29439547018836 0x1cee02881068e57 0x3842e3473d81c2) (w 0x1cfe1cb83548b8f 0x1d0600c801f0209 0x41a3a1c2ff074d 0x7742f1410780ba))) (q (q (w 0xf7c0e2817083bb 0xcf4181417187b6 0x15ba19cc3390bc7 0x18423a2c09b073e) (w 0x112a308c43504a6 0xe542ec474784a2 0x19fc2e583648bb3 0x109417c45cb8592)) (q (w 0x1d2605986728cff 0x1d2e02582c90c61 0x190602381d90c81 0x3f22a6c0bd0a99) (w 0x107c108474d808e 0x1d461f184308e9f 0xf723a9c41b0c31 0x108c079437586ea)))) (q (q (q (w 0x10bc20a86768eab 0x1a061a686808eaf 0x195a3acc31307a5 0xc9c1e046578122) (w 0x1d6e13d8296864f 0xd7a3aec307071d 0xc6e34f831b0806 0x152a2dbc3490b6d)) (q (w 0xd24386454b8692 0x1bce21386f28d3f 0x1b7a36ac0070da9 0xd3435d46df803e) (w 0x18961e186248d77 0x131a04cc0990d35 0x6f411780810056 0x8740c182070406))) (q (q (w 0x134c25884850c46 0x80a0dec16903d2 0x12140de81830352 0x6a60b481e90962) (w 0x1a440e384750305 0x20dec68b02d2 0x874008802b0102 0x149c2d182070796)) (q (w 0x7a425684ab0c0e 0x460b481470786 0x12140d4800b040d 0xc3415a402b83d2) (w 0xf2c1e4800d05ba 0x440c2802b0a5e 0x5a41ef84b709ce 0x51c0f481bd0786)))))))) (q (q (q (q (q (q (q (w 0x10fc1a3840c8023 0x13dc27082b48103 0x20427441a9861a 0xc340d580110352) (w 0x14bc1e583c905ba 0x940c186b50056 0xf0c0b483df030a 0xae0a58206804b)) (q (w 0x2060b5803f0309 0x19da0b5c0d30b41 0x104c20a85370db6 0xd8a0d4c0b7085a) (w 0x6f61648345018e 0x86216ec713040d 0xb0a10cc22f0462 0x1c44118c02107a2))) (q (q (w 0xf6a186c0b70a6e 0xd821a3c3c30592 0xb241b143d1818e 0x35c0f8821c86c7) (w 0x7c605986cc81af 0x19e21edc13b0211 0xc37c810506d2 0x98c0fa841500ae)) (q (w 0x2dc0a9821504c2 0xda62a6841f0b72 0x64a206c50306c9 0x104c186443f82ea) (w 0x65c0c9842d0b9a 0xb0a186c29f0546 0x107c38883590bf6 0x2dc381820f082a)))) (q (q (q (w 0x644186810888eb 0xda423a80b70316 0xda439180088317 0xa7c0c681088323) (w 0x64402e86ba831b 0x2dc0c68155032e 0x4241518430831b 0x2dc0c5818d0312)) (q (w 0x6920c4c36908ea 0x2402781dd087e 0x95c0c4821103f2 0xda405b847504be) (w 0x62e1fd81d08313 0xef20c6c3350b05 0x151435d4191864e 0xcc1b541978156))) (q (q (w 0x36c10f402f805e 0xc1c1d6421f8506 0x2a4004429f8762 0xc9e392856e861b) (w 0xda613d863d0c59 0x1d741b5c4b30a25 0x4a40138478887f 0x27c08d8097024e)) (q (w 0xbec23b85110eba 0xeb41d8829f063a 0x137428f84d7093e 0x25e1bb83a6804f) (w 0x17741b48027052d 0x9e13d84630b2a 0x9ec01386ad0ac9 0x46e23c82fa804f))))) (q (q (q (q (w 0x892093c147040d 0xc7620f841301ca 0xd6a1b4c2750d95 0x86a1d3c2bd016a) (w 0x148210dc1e901a6 0x2dc36e820f0d42 0x11de0b4862288eb 0x99224fc1690c75)) (q (w 0xd2416b44b38846 0x10c216bc4230e36 0x6b400844c787c2 0x7a423b820304fa) (w 0x12ac29885a30c0e 0x51c25685270792 0x1b9411240118786 0x6a421841ad8446))) (q (q (w 0x12ae24a86fa8353 0xd92256c0110305 0x21c00444e181a6 0x1bf41b2401f803e) (w 0x139e0fa8676810f 0xe5c274c3490df1 0x14460e385ee8a07 0x167c2d985990b1d)) (q (w 0x5a40a384ac8a27 0x83620a820c895b 0x118a01bc03b006d 0x9dc37e85af0a2a) (w 0x4254403b81a6 0xf64283417182e2 0xec37e80870b5e 0x19ba01dc0d304ee)))) (q (q (q (w 0x107c1ab40878706 0x9c428343d9841e 0x40a254c239054a 0x174414d45078162) (w 0x14562d785148a43 0x9dc06985db0b5a 0x15160a382028a6f 0xd7a2a6c3fd08b9)) (q (w 0x11e21afc2c90686 0x12da2ccc0c701a2 0xf722e8c27904e6 0x2c4329463b8802) (w 0x11bc24580a08d23 0x70c0e383dc8143 0x188c0bf82028387 0x137c2698485052a))) (q (q (w 0xa56097850682ff 0x4921eec3ef0891 0x2be09780af04c2 0x49614382890349) (w 0x2c3514287844a 0x9fe21e827e8513 0x51c0f481410299 0xfd61fa815a829b)) (q (w 0x12da224c4050405 0x112a245c23b048a 0xf0c1e544498892 0x141e0aa86328797) (w 0x7740ba804f0325 0x1a8e09982a48d37 0xf540dc831707f1 0xf560e2845e8373)))))) (q (q (q (q (q (w 0x1baa33cc6790e81 0x10441eb46ad859a 0x1aee31b80f68d6b 0x22226c44d0cf9) (w 0xf8c217467d8cda 0xb3c166811a8d9b 0x1b6e2988024859b 0x74c0c181450299)) (q (w 0x149425886da828b 0xf0c0a383c90a5e 0xf84214414d83d2 0xf4c1fa83d68307) (w 0x47c031806087eb 0x18e15c83f280c3 0xa5c08fc55b0c79 0x1bd215cc2770bbe))) (q (q (w 0xb2420543f38a76 0x14ee2f985788817 0x9ba2efc03f01f5 0x174c23f426f8466) (w 0x5060a0820288ff 0x110a08fc11f0c59 0x7d43a442038846 0x960a380248887)) (q (w 0x9b405d839f07b1 0xc5c1e6843087b3 0xe5c22a841306aa 0xf36233842d081e) (w 0x18d22e9c12d0211 0xdd61ba85650812 0x102629884af0049 0x123235ec6bd07bd)))) (q (q (q (w 0x47c14b44c98992 0x1b6e25d83b0823f 0x81a11ac23501ed 0x7b60f680c70d76) (w 0x81e1a280c70469 0x10a211ac59b01ed 0x2a4327442988ce 0x193e00e835a8b37)) (q (w 0x144218dc31b0761 0x7240d243218642 0x47e13d811e8393 0x8f611e824b096d) (w 0x812187c30f0585 0x69c14d44b783d6 0x11820d3c2450416 0xc0a288c4d30aca))) (q (q (w 0xb2c2ce46bb857e 0x3442ef42cb8082 0xb2e06882ca8bbf 0xa6c14b82730d51) (w 0x1bee1a183608dcb 0xa7c1d8868f07e1 0xa040b2862287e3 0x1c0e1c585ee82cb)) (q (w 0x13f627e86570415 0x1194093809f0049 0x132c2678607095e 0x18dc390409f83d2) (w 0x16bc102465781ee 0x123c24686070b3e 0x12ac268420581ee 0xa4210dc0db0436))))) (q (q (q (q (w 0x86a0d0c19f0342 0xa24093421b8506 0x1bd429784b1090a 0x5a40f48147029a) (w 0xa261cf8458829b 0x175c10e84070d79 0x101e06986568523 0x2fa08dc3430235)) (q (w 0x5141554459810a 0xeca0a2c27104fa 0xa6213ec3310716 0x145430441d583aa) (w 0xa6614180db0b5a 0x752155c3c306f1 0x6dc00941d584f2 0x9c4313407b80f6))) (q (q (w 0xdac1c741b7875a 0xdae021859884f3 0x192220cc0430831 0x167c18d44ab8086) (w 0x75c14d431b8b66 0xcc417d429b8496 0x118e14284628a2b 0x11e604e809508f1)) (q (w 0x1c021f2c3e50c31 0x1143584599816a 0x34416783648b5b 0xf461a283d08baf) (w 0x5c616481bd02e1 0x6f622d849b0425 0x84e04c86430001 0x5c224dc2470ba9)))) (q (q (q (w 0x11428c859f0a62 0xb2417083b10082 0xfc167859c82e3 0x1bf431c403f81a2) (w 0x17ba01dc0d30076 0xc5c0de42cf84e6 0xd6c20b841f0e0e 0xe7c05d826d0d26)) (q (w 0x9b61238026837b 0x2f433943178ade 0x182602c8738882f 0x16661ad859906a9) (w 0x5b6140816d0899 0x5ea226c4110bfd 0x67e1438227033e 0x3da03ec3a500f9))) (q (q (w 0x502143c0fb0016 0x1074322414184a2 0xe0c17d441d82b2 0x18e612480268c4f) (w 0xd8a076c08501d9 0x1234303859f0b7a 0xd8e04d80f7091e 0x12d22eac2490ba9)) (q (w 0xdba168c2d109ca 0x109c07286130da2 0x130430844e58692 0x12f420484c28983) (w 0x11ac2e6440983d2 0x195e1cc835a8c87 0x1332339c3a50e31 0xf842ff44cd8732))))))) (q (q (q (q (q (q (w 0x1af61cc83548d63 0x10940fa844f0be5 0x68c11b81ac889f 0x6b61d280388347) (w 0x17fa01cc3a30071 0x17fe17682378eb2 0xd62368c0b506b1 0x1512118c7110462)) (q (w 0x151630385a70c96 0x112630385a70891 0xd6c393802102bd 0xaec38086f08c97) (w 0x192c00e815f07c2 0x192e010864e82bf 0xa42224c4490a35 0xb72148c1690592))) (q (q (w 0xcb425f464f8786 0x5bc26480fa8dfb 0x741fa40fb8082 0x26c129820a803b) (w 0x4561bd81148417 0x11ba191c34d0645 0xad4271819d03e6 0x7ce0a3864e833b)) (q (w 0x1b4215ac3a30e6d 0xd1408d43f5857a 0x11be0588656868b 0x13261a680ab06ad) (w 0xa5c26b85b30bb5 0x162a271c24f04ee 0x642a9464f879a 0x11bc36e810906ae)))) (q (q (q (w 0xe8200cc1310732 0x1c5a098c2fd0602 0x2c400c42bf857e 0x11be00180be8033) (w 0x10821bac37508bd 0x214044836d06fa 0x11402084728113 0xaec20d86b08083)) (q (w 0xe8c16b436d8e0a 0x164367437d8602 0x195e17e87428aa7 0x109c0fe80e7044d) (w 0x42e05a810a8d63 0x22367c6570585 0x1a7e38d869f010a 0x11ba0e1c1c308bd))) (q (q (w 0x7c1bf445f800e 0x964152401f86aa 0x1be434f85fc86ff 0xcb41d8446f8692) (w 0x8cc0d781c88763 0x30c0648472835f 0x8ce32280088393 0x8ce11981590011)) (q (w 0xe44322c3950605 0x10642ef84728da3 0x16540e3831e8e03 0x107605e841c838f) (w 0x68a01cc34f0071 0x7a401241a383f6 0x7ee1fe86ac804b 0x7b21a7c2c70df9))))) (q (q (q (q (w 0xc1c21f41ed812a 0x33e06780fa860f 0x1fc03c81cb00ed 0x1e61c685b480ef) (w 0x3ee343855b0eb5 0x72e1aa82e90781 0x16ea174c1250445 0x2cc10a443f84a6)) (q (w 0x3400582dc8167 0x4430f81850812 0x51c1e181e902d2 0x3605487288017) (w 0x9216ec27b0905 0x132c3038127013a 0x962678465095e 0x1884280802105dd))) (q (q (w 0x860c083e103ea 0x6061a583910de1 0x123424b85230635 0x133e36e80088813) (w 0x14061a583910b81 0x2dc08580170e9d 0x42e071873a816f 0x121a2adc1f50c15)) (q (w 0xdac07e44878096 0x19bc0e140f781ee 0x1c2421741c38786 0x16d613d86e686d7) (w 0x1d4a2ddc46d0be5 0xc6a0afc35502be 0xc6e26b84dd0a3e 0xb82206c40d0759)))) (q (q (q (w 0x1712163c32d058e 0xa1c16643438686 0xeac1848446850f 0xf4414342cd8712) (w 0x83a143c5bf019a 0x15ca184c1f90146 0x98c2b944478a3a 0x16fe18585e68a3b)) (q (w 0xe601c81ad0605 0x6b61ca872d06a9 0x3c06a80d90141 0x7a42ea862d0d96) (w 0x40429e400f84ea 0x3560d485728143 0x9c42b7809f0c45 0x74c15682a7025e))) (q (q (w 0x5a400584ad0472 0x131c2e685890ae2 0x2c0e984a8813f 0x10d40f484ad02d2) (w 0x15bc14186968353 0x11ac2c3812f03a7 0x160c04f84690b16 0x15c40b4862a855b)) (q (w 0xab40e981e90d22 0x11ac23485870b16 0x27e2c18579013e 0x1e4263846b0b0d) (w 0x28c0fc86530dc6 0x242f686dc80f3 0xa0c2b9828f00f2 0x15cc11c82610ade)))))) (q (q (q (q (q (w 0x1e62b9857908ea 0x98c23483cf0ce1 0x1e42c540a385f2 0x160c04f85730146) (w 0x1bc12a844a80f3 0x11ec1998283086a 0x169c2b284a5071a 0x1a52037c5970abe)) (q (w 0xffc121814305a2 0x15c42c4868b0786 0x3642c287310966 0x169c29a806f0c7e) (w 0x11ec2af8561065e 0x159c2b7838d0b2e 0x4ec09b812f0b0e 0x28c2c5843500f2))) (q (q (w 0x160c2bc809f0ae6 0x83c07f859280df 0x17cc0fa829d0546 0x4c416c4079884a) (w 0x2415e83a705de 0x39407080dd0202 0x155c28f83af0656 0x162c2c3838d0c22)) (q (w 0xbac1ac409f8ade 0x107c04885e9020a 0x9c4142822500c2 0xcbc04f8697084a) (w 0x155c24e851f075e 0x15cc12986110ab2 0x159c2b7838d00f2 0x4ec09b812f0b0e)))) (q (q (q (w 0x160c037867f0b16 0x240fe819e80c3 0x1cf42128107002a 0x1e6037858300c2) (w 0x16404fc5490211 0x1cf403c80dd0012 0x166037858300c2 0x241c681b70d05)) (q (w 0x10d405d80bd0ade 0xbdc01040618156 0x14c428f83df058a 0xe34225854f0aae) (w 0x984174856f02c6 0x1b8c30281b10472 0x10d42c483c300c2 0x160c2c383e107ce))) (q (q (w 0x19fc334842f0b16 0x15c2010c1f5084a 0xd7439884b3005a 0x1be14c858480c3) (w 0x1b0c10f407980c2 0xefc19482ef007a 0xe4404883390606 0x6b40e586e306a6)) (q (w 0x105406981690b72 0x16142b884310826 0x190c235842d098e 0x15e403c85870cca) (w 0x15cc01085830ad6 0xaec39f403d80b2 0x10fc0c1858b0826 0x132c01286070b12))))) (q (q (q (q (w 0x34c0f48169043a 0xf429d856f0ad6 0x190c2b8846b00b2 0x942c440a38b06) (w 0xcf4181821d0302 0xe641e0819102d2 0x19a42bc81e901a6 0x1642b5803d0146)) (q (w 0x160c321857108d6 0x11ac03e86d08147 0xf041d185e281b3 0x161406c807d077a) (w 0x1f62c1846b0146 0x7a40b480250d4d 0x3662b8853b0147 0x36207fc04703b5))) (q (q (w 0x108c0c185890b9a 0x186400e85fe81b3 0x138416282bb0e0a 0xf840c184110826) (w 0x1344012850b0b12 0x15c40ff8169043a 0x15e400ec0d303d2 0x15ac06c85850be6)) (q (w 0x1b1c1aa40d98b9a 0x18942a182af0682 0x1b425e84350786 0x1624262851f0986) (w 0xeaa080c5710966 0x16cc0e38747066e 0x147c21a82cd097a 0x50e2428559098a)))) (q (q (q (w 0xff40a18383050d 0x9c415281df045a 0x161418f8461059a 0x16cc2cf84350202) (w 0x12142ac851f097a 0x160c06c84690b16 0x161c2b8874d0ace 0xf402c856b00fa)) (q (w 0x1b6a080c4c5092a 0x112c1c183890a9a 0x16cc21a81010472 0x12142ac851f097a) (w 0x160c06c84690b16 0x1f42c385710e9a 0x125401e80590ad6 0x10e42624101898a))) (q (q (w 0xe0c0e185ee8287 0x1bd42df83ef0286 0x16240a3854d0c4a 0x7ac2bc842504ca) (w 0x162c21a810103d2 0x161c06c857108d2 0xf42c1805900fa 0x1b425e85b30a62)) (q (w 0x40624285590986 0x189404085bf09fd 0x17941b68589028e 0x162c2c18091012a) (w 0x60605c830c8287 0x18442b781430201 0x1214257806d0ab2 0x11a42c584350986))))))))) (q (q (q (q (q (q (q (q (w 0x1f42c380d90ae2 0xf42c180590ad6 0x1bfc00680088203 0x16da0c1c1a305ca) (w 0x60c32680090172 0x9941e283490d56 0x10e42964183884a 0xd641c082af0c4a)) (q (w 0xabc312419186ae 0xb9428283550a4e 0x108406681a30b5e 0x644048812703ce) (w 0x10941328589078a 0x161402c856b0ae2 0x672093c5830306 0x71c1f780f90086))) (q (q (w 0x18941e48143059a 0x13e428c85630102 0x125c25885270b4e 0x1434282859f0a16) (w 0x49c1a080cd06c2 0x51c1e181830b0a 0x10d421282650b12 0x1642b585710b16)) (q (w 0xe7422640f98b06 0xf8413282bb02be 0x3e42bc81a90b12 0x4042b8858b03fe) (w 0x1f42c380d908d2 0x15bc2c1803d00b2 0x11a42c5858707d6 0x1642c1807d01b2)))) (q (q (q (w 0x1a242c2403d807a 0x17ac1f385790532 0x3fa01ec583007a 0x6140d581650432) (w 0x12b400880250016 0x5a40f48147029a 0x7a401284768017 0x96277869c8023)) (q (w 0x1f633a84030dcd 0x36632180790b0d 0x1b8a03cc0790ad5 0x13442dc849501ea) (w 0x10541418047093e 0x131c21685670826 0x1e42c3846b027a 0xf406980d90ae2))) (q (q (w 0x11e02c856b0b06 0x161433280610b0d 0x1642b58583008e 0x11c0108578808f) (w 0x33424a85908043 0x4cc07c8567098a 0x15c42c583eb0ade 0x160c01e85fb0cfe)) (q (w 0x842b980590ad6 0x19842c3403d884a 0xf6212803d008f 0x60c2b784c10415) (w 0x15c40a386650b0e 0x12cc2c4867f0b16 0x109401e85850bf6 0x15cc02c856b0b06))))) (q (q (q (q (w 0x1cc4037403d8042 0x15ac234801c80c3 0xc641e9401d8ae6 0xaec0af8411089a) (w 0x2c2c483e104ca 0x1842b88293003a 0x842b9803d0af2 0x2e2c180590ad6)) (q (w 0x161425980a30b11 0x15e403085710016 0x15ac0108573007a 0x1962005c0590b06) (w 0x7f4004401d8d42 0x7f41a884d48043 0x42c08380150012 0x39c004401581ca))) (q (q (w 0xd242ec403d81d2 0x1be169867280c3 0x39c2aa82b50d91 0x1acc2b94079884e) (w 0x5e403981d08147 0x36614f827880e7 0x1b92043c389010d 0xeb207ac1d50916)) (q (w 0xf4438040f98892 0x40612684b881ff 0x13f2083c6690b01 0x1512085c1470c0e) (w 0x15ca085c10b0702 0x1b7c2b9402d805a 0x3e124800e824f 0x15ca09ec1e902fd)))) (q (q (q (w 0x1114079401d803a 0x50e33c82c281e7 0x15ca0a6c2830dcd 0x192c3a7415f841e) (w 0x1bba0b2c699017a 0x107c37141798d9e 0x6342b3417f8d72 0x2ee05d85728307)) (q (w 0xaa0c2c3850ded 0x27402286490c6e 0xe4c1cd83028057 0x6462f48578808b) (w 0xdaa0cec0ab0a7d 0x15ca0cfc2bb07c2 0x108c03741a384c2 0x6a635d86ee80df))) (q (q (w 0x15ca0d5c2bb0b31 0xe0c1a141ad899a 0x6ce0d98572836f 0x186a0e1c6b70b89) (w 0x15ca0e5c4370706 0x8442b9414f829e 0x74e12b857283a3 0x15ca0edc25f0ae5)) (q (w 0x7fc05f41eb842a 0x2ae0558572817f 0x15ca05ec0bd0ae5 0x7d42b9415382a6) (w 0x7de0fb857283eb 0x15ca0aac1550ae5 0x7fc0ad415982b2 0x5860ff816082b7)))))) (q (q (q (q (q (w 0x15ca0fcc26b0ae5 0x18cc2b9420b8b82 0x8463108572841f 0x15ca10ac5410ae5) (w 0x9742b941b18362 0x87615485728433 0x15ca121c6930ae5 0x15ec2b9424d8aba)) (q (w 0x976340857284af 0x15ca12fc5f90ae5 0x1a842b942618d06 0x23e047857284c7) (w 0x15ca135c6770ae5 0x1d5c2b942858e66 0x6260c48572850f 0x15ca0f8c1f10ae5))) (q (q (w 0x8342b94197832e 0xa3e2218572841b 0x15ca057c0af0ae5 0x17842b9429d8a0e) (w 0x29e0538572854b 0x15ca154c3d90ae5 0x7fc13742ad8a1e 0xaf620e857284df)) (q (w 0x15ca166c1ff08b1 0x13242b941bd837a 0xb4e191857285a3 0x15ca16cc5f70ae5) (w 0xa342b942e5889e 0x8ce1198572851b 0x15ca175c1ff08bd 0x14042b942ef882e)))) (q (q (q (w 0xc362ad857285ef 0x15ca18cc74f0ae5 0x2dc2b940b38166 0xc8e2738572816f) (w 0x15ca050c0a10ae5 0x5fc2b943098612 0x5960b2857282ff 0x6aa0cec19d0ae5)) (q (w 0x10d430641ab83fe 0xca620f815e83ff 0x1c12089c37b0225 0xcc12f82330836) (w 0x8ce16982ed05ea 0x1842080c23f0201 0x154212fc38d0b52 0x124407f42d3816a))) (q (q (w 0x3fe26b84db0b3e 0x3fc14b829b0ba1 0xe2c1c284f509ee 0x11cc04c820681ff) (w 0x9cc2e884b50bbe 0xa5c14d81d50832 0x26607f831b0812 0x1e2049c093040d)) (q (w 0x13a4004407980c2 0x1e603c83490d56 0xb341b8801f0605 0x1841a4840f0df2) (w 0xad4364836e803f 0xc0a01cc03901d6 0x3ae16a8371023a 0xd2401cc4230071))))) (q (q (q (q (w 0x1cda07fc06100f2 0xdc418183a3003e 0x18400382d1010a 0x38c075401f81fe) (w 0x1841d380a50012 0x7c0548038810b 0x18403c8349010a 0xc0a00fc34906ae)) (q (w 0x7c1ca839100de 0xe60058580803f 0x742030c13903e1 0x91c365406f882a) (w 0x5a4317407983d2 0x1be037842c810b 0xdd4202871f0c75 0x104c11840a984ee))) (q (q (w 0x17b4216843100de 0xbfc19f807680df 0x2b403281230602 0x1609680050006) (w 0xa5c0ea829b059d 0x1de1f082f480cb 0x2b639585530576 0x6aa075c3110741)) (q (w 0x2b419c80eb07c2 0xc4c1fc40eb8696 0xaec1f285cf02a2 0x67a07fc0ad0836) (w 0x3ae07f80eb0162 0x1c0a07fc3250605 0x18c07f411d870a 0x3ac1f0841b05e2)))) (q (q (q (w 0xd2c05685530576 0x17b40cf40638e56 0x1134132406380c6 0xaec1738325008a) (w 0x2b603186f10622 0x14405683e105e1 0x18c1fa872b0012 0x2402880770576)) (q (w 0x18c1fa82bb0e56 0x3dc2ef847880a3 0x9d406d807880c7 0x19740dd863a80ef) (w 0x10041e3845a80f3 0x68415340ad8866 0x3de0a981ea81d7 0xbf400980750349))) (q (q (w 0x1d606982348027 0x168c2d983d50c45 0x407a40ff8502 0xa742b840018956) (w 0x12c4040800081eb 0x6ca040c4df092e 0x1182076c26101da 0x44c04741238946)) (q (w 0x98c00481a303a6 0x23e2f68215050a 0xddc152851d0741 0x4ec019802f0cce) (w 0x38c36e8105052a 0xa1410a83150bda 0x44e0cc8570805f 0x15e209cc1550ae1))))))) (q (q (q (q (q (q (w 0x564059414d829a 0xbe017808e8167 0xbc2f881270429 0xca41b7402f8b0a) (w 0xce07181050066 0x2ba047c5270795 0x162a057c121022a 0x532071c2a505f2)) (q (w 0x161c2b78435071a 0x4863668570822b 0xab2071c11501c5 0x133a071c0e303ea) (w 0x3de184812f01ee 0x4bc0f5801b015d 0x6c05984ce8037 0x57c18481f701ee))) (q (q (w 0x57a00dc0e3025e 0xd7436e810304ae 0x6e00d813b005e 0x1b7408480170011) (w 0xd7412e80ee802f 0x194c36e8103005e 0xcec03d40af8276 0x5741ac87110d76)) (q (w 0x73c03082f704d6 0x23422381df043a 0xbc1ae80ef04ae 0x6c0e981db0346) (w 0x18609d81030dba 0xf6c05b86dd00bd 0x2bc030805f8276 0x17e057805e80c3)))) (q (q (q (w 0xafc1dc80130605 0x14c026817f049a 0xa8402f83db05ee 0x74c0ed81a300c2) (w 0x4e057813b0036 0xbc1ae819701dd 0x4c09d86dd0206 0x62406a4013815e)) (q (w 0x162c0d18114805f 0x4e009801b0a3a 0x6cc15180dd002d 0x76c0928323005e) (w 0xf6a00bc0130036 0x37407080090142 0x4ec08180170026 0x13c2b84013802e))) (q (q (w 0x4e2f68012802f 0x162a00dc0df0da9 0x18fc148402f8dd2 0x4c0f4858500b2) (w 0x162c23485f30ae2 0x180422a404d805e 0xfdc0f080ea80bf 0x58434d406188a6)) (q (w 0x115c133825b0d0a 0xd6405a854900c2 0x1d4402f839b0286 0x11a42f9802f0026) (w 0x162c17c8413081e 0xbc0268578805f 0xbe2c584690be6 0xbe01782db00b1))))) (q (q (q (q (w 0x97a026c2c10cb1 0x4bc09b856f0306 0x1944009405f8026 0xfb2030c02f086a) (w 0x14c2cf85670a32 0x1614295800906ca 0x30416d80e501ba 0x14c28b857880a7)) (q (w 0x2c406081090dba 0x17c030856f052a 0xbc02c82db0026 0x1d44240857080a7) (w 0x11ac08186b90182 0x199429585850826 0x4ec086805905b6 0x161c3348579008e))) (q (q (w 0x35c0a2404780a6 0x130c2d184af08ee 0x4ec0b48721097a 0x15e4332858508d6) (w 0x642b782530cd2 0x4c01780530b0e 0x11c2a480230122 0xacc08d854280bf)) (q (w 0x8241e58367097a 0xe1c08740618786 0x64c0ee822d0cde 0xff4030813f0292) (w 0x1b423282b1068e 0x16416d852b086a 0x15bc129857903d2 0x244009802f0032)))) (q (q (q (w 0x13c09d85290046 0x11c2a486690c7e 0x16241e186650b0a 0x19ac02f857107c6) (w 0x159a011c0530b0e 0x5240c9806b03ca 0x130c104813f0296 0x162414180230942)) (q (w 0x15c41f1804f0c7e 0x2442a4852900be 0x642b78253008e 0x19a42c2857903d2) (w 0x161c332813b0cd6 0x4e009802f00a6 0x8aa00cc5110b61 0x7d41744023884e))) (q (q (w 0x11e21285c6805f 0x222027c3ff02d9 0x70403c40538116 0x17e0a7857080b3) (w 0x15c2030c1e50ae1 0xf9c2b8406b87c6 0x1e60c7857080db 0x15c202ec05d0ae1)) (q (w 0x1542b8405780ae 0x1ee0a9857080ab 0x15c2044c1730ae1 0x55c2b8408b82ea) (w 0x2860bb8570811b 0x15c2057c1950ae1 0x5f40bd40b38326 0x2de0be815c816b)))))) (q (q (q (q (q (w 0xfa206ac17d02b5 0x6d406a40d782fa 0xdfa06ac3d307ae 0xa403840dd824a) (w 0x22403380dc8053 0x19e03080b300fe 0x88418e80370da5 0x882038c0e5084e)) (q (w 0x1a2203fc0a101d2 0x1b421740b380d6 0xd34023800881bb 0x1ec1914047883e) (w 0x8cc208823681bf 0x38615d83e104ca 0x17a2071c139050d 0x1ac07140eb80d6))) (q (q (w 0xc8c023823081c7 0xa3c077c5e90bda 0x19f4379800881ef 0x43623684308207) (w 0x2206ac41b01a9 0x2e6387859b0172 0x2d2087c3490da5 0x39c3588225039a)) (q (w 0x109406e40b583fa 0x46e09c8210822b 0x2ba092c241096d 0xd52093c223035e) (w 0x3561f082bb01aa 0xc40d2805f0225 0x5ac2bc40318116 0xc601880ae8117)))) (q (q (q (w 0x15e00b80570011 0xc3202fc05f041d 0x17a057c0a101d2 0x184351405f83f2) (w 0x44e124813c81d3 0x17b422880330039 0x20c088401d850a 0x18f2019c12b0252)) (q (w 0x17ba011c1e70046 0x372041c66f08c6 0x12140d34111884e 0x1294019412989be) (w 0x20c33d8565037e 0x1cba019c19b07fe 0xde2097c32d07fa 0x148c29c85650d4a))) (q (q (w 0x4ee1d48656826f 0x4ee09d80b30585 0x6411c85250159 0x9dc06080270232) (w 0xb542c485790cce 0x108c09d87350222 0xabc23783490df2 0xf1402940198dde)) (q (w 0x37436740538606 0x11bc37786f90166 0xe04056c4230692 0x32c1b441118752) (w 0xac06240cb83d2 0x13ec354847e8277 0x4f613c838f065a 0x4f4183830b05c5))))) (q (q (q (q (w 0x137c24b8000827b 0x159406480c30003 0x10ec1b985dd0246 0x9ec11d812f027a) (w 0x7ca061c04b004e 0x18942c440c983d2 0x162406485788247 0x30c2c187350d56)) (q (w 0x1c940c082af0ad6 0x45c1a486ef0bfa 0x1b0418b83810b16 0x161a061c6390222) (w 0x30c064c5f108ce 0x162c124811e8187 0xe0406185fd0122 0x108c00380b48187))) (q (q (w 0x1cd415b8052800f 0xb3405f810f0e16 0x1bbc2fe86f905d6 0x1b5a029c4230692) (w 0x29400483b700ae 0x11bc2fe86f9085a 0x9ba052c4230692 0x50404340b58cc6)) (q (w 0x16cc092802308ba 0xb7c27984ed090a 0x1602011c4350096 0x21e21180c305f2) (w 0x15e2024c04905c5 0xe2012c58b004a 0x8c2c540bf85b6 0xf437982c50072)))) (q (q (q (w 0x24437782af0df2 0xe042fe8181006e 0x14c01283490846 0x21c061856b0702) (w 0x1242b340238b0e 0x48436740258072 0x1bbc37c802301ba 0x108c1c0834908de)) (q (w 0xcb42e4854c8047 0xe8c1d281a8806f 0x23402a8066807b 0x160433280228093) (w 0x4c2c040238186 0x1c82011c0230186 0x4ec2d240558c1e 0x94425a406783d2))) (q (q (w 0x1c7406280878482 0x148c28c849701fe 0x10d419a861d0766 0x7240e38086811b) (w 0x146424b85b30c8e 0x2741d6868d0a46 0x17740348082813b 0x13741fe85b30a3e)) (q (w 0x76438a830509ae 0x24423e406984f6 0x59c02c81868107 0x4c404b82d680b3) (w 0x9c4074405380a6 0x15bc04680670ace 0x7fc0158239010e 0x10d40f48055009e)))))))) (q (q (q (q (q (q (q (w 0x60c2a380248057 0x9c403f80e90302 0x14c34684710472 0xa4c1d4802b0af2) (w 0x162c09085890692 0x23a012c42305f2 0xeb4346851b0402 0xd64157858b0b12)) (q (w 0xbe41a480250122 0x15ac01184230242 0x2e41cf8018804b 0x1d142fe4019862e) (w 0x642c0402b8122 0x941d48755004a 0x15e412480ca8033 0xae0158486804b))) (q (q (w 0xac2c5809d090d 0x160c01180190ad6 0x197a015c0c90033 0x19942c0804f8492) (w 0x64011858b0b0e 0xf434f40198056 0xf2015c503072e 0x78a01ec3a50c8a)) (q (w 0x1143318657016a 0x184c333870b0cda 0x180c072807109ca 0x185c36540538692) (w 0x7a413b82470c5a 0x14c2bc85810ade 0x15c05983490c06 0x108c00c80130036)))) (q (q (q (w 0x14e00c80130eaa 0xed41dd871b013d 0x15c211842d014a 0x14e00c80530036) (w 0x92408985590be9 0x91c2c6405584ee 0x18542d184d7064e 0x7a404281690b16)) (q (w 0xc5a033c0130b02 0x17cc23683490c06 0x16042c380670af2 0x1542c540678026) (w 0x8c00985810406 0x162a038c01900a6 0x1c42bc84eb009e 0x4c011858100ce))) (q (q (w 0x37200cc0530032 0x14e00c804f8846 0x1622033c0bf0031 0x12cc13b856b0022) (w 0x1aac05c83168023 0x162a038c0190692 0x442bc80710c72 0x46033801900a6)) (q (w 0x64029c01f0b0d 0x6402880118022 0x126c193858a80cf 0x51c0f4827700aa) (w 0x4b4034856680ab 0x9c2b782450476 0x1542bc801504da 0x1624029804f017e))))) (q (q (q (q (w 0x19c01180190022 0xbec23c82048023 0xf7200ac2cb069e 0xc7c13f866f04a2) (w 0x16f42c74019886a 0x123c24686070b3e 0x4a42e885128047 0x1041f885230a32)) (q (w 0x26c01180fd0426 0x8e1b180c701a2 0xc1c17d8479090d 0x428640278662) (w 0xb84063802706be 0xb1c16482cb0b3a 0x13fc31240018096 0x148c29785d7053e))) (q (q (w 0x2540a380810a1a 0x15ac10d8578804f 0x14e00885850ade 0x16042b580230b05) (w 0x1561f5856e8047 0x15bc011867f00a5 0x8e2c380110b0a 0x8c2c380550b15)) (q (w 0x4c13685808047 0x8e01185870ade 0x432029c0110b09 0x9b405f405580da) (w 0x8e2c3856f0046 0x101c2bc40678c9e 0x14c04d806704a6 0x15aa029c023020e)))) (q (q (q (w 0x1a62c080678026 0x1dc2bc405380a6 0x3ea036c58b09d6 0x14c2c2806d048e) (w 0x8e2b780230022 0x1bb40c180cd097d 0xa24220846904d2 0x162c16d82c908d2)) (q (w 0xe42c3858100d2 0x14e00885850046 0x11a036c6ff01a9 0x1c605883570dfe) (w 0x196a03bc0d90759 0xc1c285843b0ac6 0x45c20684bf06ca 0x15e408a8583069e))) (q (q (w 0x45429580cd0076 0x161c011803b0af2 0x1fe008858500a6 0x91437d829f07e5) (w 0x81428685230a5e 0x9c0f681fb0102 0x1b42c483c3028e 0xe7c08b80010b06)) (q (w 0x442c280230b16 0x33403f858700a6 0x18a2000c0110b0a 0x41409680c10306) (w 0x2c402b80dd0212 0x14940288122804f 0x1fe20581190b06 0x1c402382d301ad)))))) (q (q (q (q (q (w 0x1fa038c0b10bd2 0x9c038857901b6 0x180c1ad8413055e 0x42b580b10b36) (w 0x14c2c3858b073e 0x193c00885850046 0x12fc23c85148003 0x34c03a80cf069e)) (q (w 0x84111402783d2 0x12412c808900e6 0xfec138858901d2 0x158c18f85950032) (w 0x142c09980610b4e 0xd9419581830a0a 0x3341c481b7097e 0x160c0db80270af2))) (q (q (w 0x86066840c8033 0x9c2bc84250032 0x662c08583036e 0x70c1c480cd0029) (w 0x160c00c8249036e 0x161400080230a56 0xe200ac5870022 0x5416d8115004a)) (q (w 0x1d2c2c140158002 0x9600885850033 0xeb41b680830a35 0x11140368381073a) (w 0x18c15582fa804f 0x42c247851b0a66 0x16240a380f90712 0xe412481cb004e)))) (q (q (q (w 0x16142c3802505b6 0x40118011002a 0x15a4009857c802b 0xe0403883568027) (w 0x3040c184be804b 0x15c0238105000a 0x15e41c0800d06ae 0x92408b800f0386)) (q (w 0x15ac058800100d2 0x161c2c2852b0046 0x70a002c011002a 0x140428579004a) (w 0x1a412485850a56 0x2c400885870002 0x1601180150ad6 0x19542b3805b0ba5))) (q (q (w 0x162402a810b09b2 0x924058800500a2 0x54034856b0526 0x1600084450046) (w 0xc3a006c06b0861 0x10b420986bd0df2 0xe6409a846b0782 0x19a4045846b001a)) (q (w 0x362c1858100d2 0x1614006824901f5 0x401180050022 0xb6c07d8038800b) (w 0x1416d80390492 0x58c0c540018002 0xf0c16485cb0dd6 0x3602083f0800b))))) (q (q (q (q (w 0x9f434783b109e9 0x4600f8582801f 0x189a00ac70b0089 0x8f4032401f8712) (w 0x108c00e400f801e 0x162c00ec0010be2 0x9600080e28047 0x3da013c40b0b05)) (q (w 0x15e4020c00100a2 0x16140128051004e 0x8e078802300d2 0x132003c0070205) (w 0xac2a54025817a 0x116011856a8057 0x164347827d001d 0x12bc26e8523026e))) (q (q (w 0x125424b85310b66 0xaa2007c48d0926 0x12cc2c140498002 0x30400a85fc809b) (w 0x3c07e86470122 0x134025856f0b02 0x41a482430846 0x3c0158586801f)) (q (w 0x1ba4059858b008a 0x1ad406e400f8b16 0x403581390576 0x8640e68126802b) (w 0x7d407a811b01da 0x40358139084a 0x167428c800c8057 0x15e427080d30b3e)))) (q (q (q (w 0x362b780930592 0x5401585830b0e 0x161402280230552 0x42c583cd001e) (w 0x64401d8038802b 0x8c1f085828047 0x161402280150e96 0x442c2400f801e)) (q (w 0x5600080248023 0x402011c0010339 0x7c11f84990066 0x16d416e83890706) (w 0x8200fc43504f6 0x3a010c38d0592 0x1a4149842301e6 0x2400d856a804b))) (q (q (w 0x941be803d0e36 0x562c280150966 0xb7200dc117003d 0x15dc01b801b0ada) (w 0x12cc22281ef0aea 0x6e00784350166 0x15e42e1824f0add 0x6b401e846f0702)) (q (w 0x12cc007801b06fa 0x6e435a401b8002 0x1ac090820d0822 0x400784450272) (w 0x3c22280e0803f 0x6c2c240258002 0x74c018401b802a 0x10bc218820d0542))))))) (q (q (q (q (q (q (w 0x15fc15e80090002 0x4e4059806b0046 0x7bc00740238002 0x15e400d8023002a) (w 0x134c0b4821e802b 0x6e00785db0aca 0x52011c24f01f5 0x6e2bc801f0036)) (q (w 0x3c22280e10025 0x36c2d0400f8002 0xe2007c01f001e 0x7c00a800f02d6) (w 0x3aa007c5790036 0xbbc2128585000e 0x1a009c00103ea 0x1e00081f5084a))) (q (q (w 0x18c2009c013001d 0x15ac2c1852b0096 0x7d417780070026 0x3c0758041004a) (w 0x41c2c340078002 0x4e00081d0801f 0x7aa00ac00102bd 0x405d401b8002)) (q (w 0x9600080aa803f 0x7d2015c0010179 0x410540318002 0xde00085ec8067) (w 0x6c201ec0010421 0x410c40418002 0xb6000802c808b 0x6b2025c001014d)))) (q (q (q (w 0x40de404d8002 0x14e00082ac80a3 0xb6202bc00105a1 0x417240598002) (w 0x186000828c80b7 0xc62017c001005d 0x405140638002 0x1ae000816480cb)) (q (w 0x3b2036c0010345 0x403d40718002 0x1d600080ee80e7 0x17a037c00100dd) (w 0x4057405f8002 0x600080de80f7 0x4a03fc06d0029 0x182009c02b00e6))) (q (q (w 0x4c004802501ce 0x96213803100f6 0x2400dc0730035 0x24015801a80c3) (w 0xae0c080608037 0x6a030c01f00fd 0x17c42c2401b80b2 0x742b5405988da)) (q (w 0x2b41c084a680e7 0x16042c2857900e6 0x161c02c8585004a 0x11bc09882d680b3) (w 0xd2400f86b880e7 0x12c0158003000e 0xe02c804f00da 0x1cc1a486f902f1))))) (q (q (q (q (w 0x4c404b402b800e 0xc02780730056 0xe2c280590dd2 0x1d5400e802d0ad5) (w 0x76003800b0006 0x7416d86c50005 0x2a2001c587000e 0xc2c2401d82d2)) (q (w 0x284022801a8007 0xa2c002401b8112 0x11408280c1006a 0x14c00b858300f2) (w 0x18c00480dd085e 0x15c0358413083e 0x1600385890066 0x144c082805d0b05))) (q (q (w 0xeb403e85190182 0xdc13b80050702 0xc2c585810ad6 0xec2c04005842e) (w 0x1d2002c003000a 0x15ac2bc8001022a 0x1224014812a8003 0x71428682fb094a)) (q (w 0xd940c2818d0662 0x5c409785cb0dd6 0x88c11382710182 0x6c2b785830a56) (w 0xf0c0188425022a 0x16242c5857900a2 0xc1ae80050002 0x11b40374001800e)))) (q (q (q (w 0x4222856b00aa 0x1429b8580800b 0x15e2002c0010006 0x422280098b76) (w 0x18d42914001800a 0x47437383ad080a 0xae41ff83fd0496 0x9dc0b4801d0d7e)) (q (w 0xd0406086d8800b 0x5e1fa8609074e 0xa7c03b870109ed 0x92c04c8520803b) (w 0x10f4357402983ae 0x147c2ee801c8057 0x137418d85b30922 0x12d40ea84d709b6))) (q (q (w 0x7601480930056 0x107c0318041016d 0xa600383a706ae 0x16a015c0370ad5) (w 0x5c0028579008e 0x15ac00383c50052 0x1601580490ade 0x1c06b80270321)) (q (w 0x4001858b000a 0x2dc228806a800b 0xc401e8041002a 0x12ea00bc0070be6) (w 0x148c11485dd053e 0x125c20480430b66 0x19043808473091a 0x2440388271003a)))))) (q (q (q (q (w 0xfc0498579002e 0x162c028856f0076 0x1c078835d05b6 0x400180050032) (w 0xa6400440018b02 0x600084450006 0x103411782550641 0x1b842d5847105e6)) (q (w 0x1621a838d030a 0x2c2c580510019 0xc0038067042e 0x16b41a240098002) (w 0x149c27884f90562 0x184282850903ce 0x15bc27081fb02de 0x1429583c30b96))) (q (q (w 0x34c16d835d0b12 0x19c0058007086a 0x1600180010012 0x6c02f8425005d) (w 0x10aa004c58b0af2 0x162c06b857908d2 0x1c00582db0012 0x15ba004c0050002)) (q (w 0x2c2bc80650042 0x4002800900ce 0x42000c5870006 0x134000400385b6) (w 0x10d41278482800b 0x1600285848013 0x15bc27180250af1 0x1604101858b000a)))) (q (q (w 0x2e2c280010cca 0x108c214800301ad 0x162a001c0070b0a 0x142b780030012) (w 0x19942c0827b0016 0xa64001c5850002 0x261e68000800b 0x8e42b7801f0029)) (q (w 0x242c580fb0046 0x1600285790062 0x15e406982c90469 0xc03483a9001e) (w 0x4c20986b90122 0x19ac01c82db01ae 0x4235842d082a 0x380050b02))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2678113 : (runProg 5 (evenMask 217) (s2678113,get4 s2678113 0) p2678113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h44 h47 h51 h52 h56 h58 h59 h63 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2678113 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1305,(R u57 Z2923 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z408 1),(R u63 Z1571 63),Z3335,(R u1 Z408 1)⟩,⟨Z596,(R u101 Z1895 101),Z3694,Z596⟩,⟨Z995,Z2329,(R (R Z4075 u56 56) u120 120),Z995⟩⟩,⟨⟨(R u65 Z71 65),(R Z1388 u92 92),(R (R u121 Z2945 121) u122 122),(R u65 Z71 65)⟩,⟨(R Z481 u42 42),Z1647,Z3464,(R Z481 u42 42)⟩,⟨Z718,(R u37 Z1970 37),Z3763,Z718⟩,⟨(R u85 Z1062 85),Z2379,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨Z150,Z1507,(R u121 Z3138 121),Z150⟩,⟨Z512,(R u106 Z1758 106),Z3566,Z512⟩,⟨Z894,Z2064,Z3830,Z894⟩,⟨(R u21 Z1133 21),(R Z2487 u108 108),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z261,Z1538,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z261⟩,⟨Z546,(R (R Z1843 u44 44) u52 52),Z3620,Z546⟩,⟨(R Z934 u81 81),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3883,(R Z934 u81 81)⟩,⟨Z1219,(R u124 Z2687 124),Z1219,Z1219⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1313 u58 58),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z440 65),Z1584,Z3390,(R u65 Z440 65)⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 Z1908 37),Z3721,(R (R Z617 u92 92) u108 108)⟩,⟨Z1018,Z2343,(R (R Z4144 u56 56) u120 120),Z1018⟩⟩,⟨⟨(R u1 Z100 1),(R Z1392 u92 92),(R u124 (R (R Z3099 u108 108) u122 122) 124),(R u1 Z100 1)⟩,⟨(R u106 Z492 106),(R Z1655 u92 92),Z3505,(R u106 Z492 106)⟩,⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R u101 Z1995 101),Z3778,(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R u21 Z1078 21),Z2435,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨Z159,Z1513,(R (R Z3180 u58 58) u64 64),Z159⟩,⟨(R u15 Z517 15),(R u51 Z1773 51),Z3572,(R u15 Z517 15)⟩,⟨Z901,(R u121 (R u106 Z2093 106) 121),Z3854,Z901⟩,⟨(R u85 Z1157 85),(R (R Z2563 u52 52) u58 58),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1542,(R u124 Z3303 124),(R Z298 u69 69)⟩,⟨Z558,Z1856,Z3641,Z558⟩,⟨(R u51 Z945 51),(R Z2217 u108 108),Z3928,(R u51 Z945 51)⟩,⟨(R u57 Z1239 57),(R (R Z2696 u115 115) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1338 u92 92) u122 122),(R u121 Z2936 121),(R u1 Z44 1)⟩,⟨Z459,(R (R Z1605 u79 79) u127 127),Z3434,Z459⟩,⟨(R Z643 u5 5),(R u101 Z1933 101),Z3742,(R Z643 u5 5)⟩,⟨Z1031,(R u106 Z2356 106),Z1031,Z1031⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1452 21),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),(R u65 Z117 65)⟩,⟨(R u106 Z498 106),Z1724,Z3515,(R u106 Z498 106)⟩,⟨Z816,Z2022,Z3784,Z816⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z176,Z1518,Z3200,Z176⟩,⟨Z521,(R Z1787 u33 33),Z3578,Z521⟩,⟨Z922,(R u121 Z2106 121),Z3874,Z922⟩,⟨Z1180,Z2583,Z1180,Z1180⟩⟩,⟨⟨(R Z323 u5 5),Z1553,Z3318,(R Z323 u5 5)⟩,⟨Z565,(R Z1868 u108 108),Z3656,Z565⟩,⟨(R Z957 u17 17),(R Z2221 u108 108),(R (R Z4030 u56 56) u120 120),(R Z957 u17 17)⟩,⟨(R u57 Z1251 57),(R (R Z2777 u53 53) u56 56),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1363 u28 28) u59 59),(R u121 Z2941 121),(R u65 Z65 65)⟩,⟨Z470,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3449,Z470⟩,⟨Z677,(R u101 Z1939 101),Z3758,Z677⟩,⟨(R Z1041 u92 92),(R u106 Z2368 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R u57 Z3112 57),(R u65 Z129 65)⟩,⟨(R u106 Z503 106),Z1750,Z3525,(R u106 Z503 106)⟩,⟨Z821,Z2042,Z3792,Z821⟩,⟨(R u85 Z1111 85),Z2475,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z182,Z1529,(R Z3207 u122 122),Z182⟩,⟨(R u15 Z529 15),(R (R Z1817 u97 97) u115 115),Z3615,(R u15 Z529 15)⟩,⟨Z929,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3879,Z929⟩,⟨Z1199,(R u51 Z2613 51),Z1199,Z1199⟩⟩,⟨⟨Z401,(R u63 Z1562 63),Z3327,Z401⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1879 37),Z3666,(R (R Z589 u28 28) u44 44)⟩,⟨Z979,(R u101 Z2310 101),(R (R Z4061 u56 56) u120 120),Z979⟩,⟨(R u121 Z1271 121),(R (R Z2803 u117 117) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1310 u28 28) u58 58),(R u57 Z2924 57),(R u65 Z19 65)⟩,⟨(R u1 Z417 1),(R u63 (R u15 Z1572 15) 63),Z3337,(R u1 Z417 1)⟩,⟨(R (R Z614 u92 92) u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3716,(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2332,(R (R Z4110 u56 56) u120 120),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z88,(R Z1389 u92 92),(R u124 (R u121 Z3028 121) 124),Z88⟩,⟨Z488,Z1648,Z3465,Z488⟩,⟨Z719,(R u37 Z1974 37),Z3764,Z719⟩,⟨(R u85 Z1066 85),Z2409,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨Z155,Z1510,(R (R Z3155 u117 117) u127 127),Z155⟩,⟨(R u15 Z513 15),(R Z1761 u97 97),Z3568,(R u15 Z513 15)⟩,⟨Z896,(R u57 Z2076 57),Z3833,Z896⟩,⟨(R u21 Z1140 21),(R u57 (R u51 Z2490 51) 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z262,Z1539,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z262⟩,⟨Z547,(R (R Z1844 u44 44) u52 52),Z3632,Z547⟩,⟨Z936,(R (R Z2194 u44 44) u59 59),Z3885,Z936⟩,⟨Z1222,(R u124 Z2688 124),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1314 u28 28) u58 58),(R u57 Z2928 57),(R u1 Z37 1)⟩,⟨(R u65 Z441 65),(R (R Z1602 u79 79) u127 127),Z3412,(R u65 Z441 65)⟩,⟨(R u15 Z619 15),(R u37 Z1910 37),Z3722,(R u15 Z619 15)⟩,⟨Z1019,Z2344,(R (R Z4163 u56 56) u120 120),Z1019⟩⟩,⟨⟨(R u1 Z102 1),Z1393,(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u1 Z102 1)⟩,⟨(R u106 Z495 106),(R Z1657 u92 92),Z3508,(R u106 Z495 106)⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z2011,Z3780,(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨(R u21 Z1080 21),(R (R (R Z2456 u44 44) u47 47) u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨Z161,Z1514,(R (R Z3181 u58 58) u64 64),Z161⟩,⟨(R u15 Z518 15),Z1774,Z3574,(R u15 Z518 15)⟩,⟨Z903,(R u121 (R u106 Z2096 106) 121),Z3861,Z903⟩,⟨(R u85 Z1158 85),(R (R Z2565 u52 52) u58 58),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨(R u15 Z305 15),Z1544,(R u124 Z3309 124),(R u15 Z305 15)⟩,⟨(R Z559 u79 79),Z1860,Z3645,(R Z559 u79 79)⟩,⟨(R u51 Z946 51),(R Z2218 u108 108),(R (R Z3936 u56 56) u120 120),(R u51 Z946 51)⟩,⟨(R u57 Z1242 57),Z2753,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1339 u122 122),(R u121 Z2937 121),(R u65 Z62 65)⟩,⟨Z460,Z1606,Z3436,Z460⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1934 101),Z3746,(R (R Z668 u69 69) u79 79)⟩,⟨(R Z1036 u92 92),(R u106 Z2361 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),Z3105,(R u65 Z118 65)⟩,⟨Z499,Z1728,Z3517,Z499⟩,⟨Z817,Z2026,Z3786,Z817⟩,⟨(R u85 Z1108 85),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z178,Z1519,Z3204,Z178⟩,⟨Z522,Z1796,Z3579,Z522⟩,⟨Z923,(R u106 Z2161 106),Z3875,Z923⟩,⟨Z1182,(R Z2588 u122 122),Z1182,Z1182⟩⟩,⟨⟨Z332,(R u63 Z1557 63),Z3321,Z332⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1869 u108 108),Z3660,(R (R Z586 u16 16) u28 28)⟩,⟨Z967,(R u37 Z2285 37),(R (R Z4046 u56 56) u120 120),Z967⟩,⟨(R u57 Z1254 57),Z2796,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1364 u28 28) u59 59),(R u121 Z2942 121),(R u65 Z67 65)⟩,⟨Z471,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3451,Z471⟩,⟨Z678,(R u37 Z1959 37),Z3759,Z678⟩,⟨(R u21 Z1044 21),(R u106 Z2372 106),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1501,(R u63 (R u57 Z3117 57) 63),(R u65 Z130 65)⟩,⟨(R u106 Z504 106),(R u106 Z1752 106),Z3545,(R u106 Z504 106)⟩,⟨Z822,Z2046,Z3810,Z822⟩,⟨(R u21 Z1130 21),Z2477,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z185,Z1530,(R Z3209 u122 122),Z185⟩,⟨(R u15 Z531 15),Z1818,Z3616,(R u15 Z531 15)⟩,⟨(R Z930 u81 81),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3880,(R Z930 u81 81)⟩,⟨(R Z1206 u56 56),(R (R (R u51 Z2615 51) u52 52) u59 59),(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨Z403,(R u63 (R u15 Z1563 15) 63),Z3328,Z403⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3668,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z2311 101),Z4063,(R (R Z985 u81 81) u115 115)⟩,⟨(R u121 Z1274 121),Z2806,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1311 u28 28) u58 58),(R u57 Z2925 57),(R u65 Z21 65)⟩,⟨(R u65 Z434 65),(R u63 (R u15 Z1573 15) 63),Z3339,(R u65 Z434 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R u37 Z1906 37),Z3718,(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2333,(R (R Z4129 u56 56) u120 120),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1390 u92 92),(R u124 (R u121 Z3029 121) 124),(R u1 Z92 1)⟩,⟨(R u106 Z489 106),(R Z1653 u92 92),Z3467,(R u106 Z489 106)⟩,⟨Z723,(R u101 Z1985 101),Z3775,Z723⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2413,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z156,Z1511,Z3158,Z156⟩,⟨Z515,Z1765,Z3569,Z515⟩,⟨Z897,(R u57 Z2080 57),Z3835,Z897⟩,⟨(R u21 Z1142 21),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z284,Z1540,(R u63 (R (R Z3237 u47 47) u59 59) 63),Z284⟩,⟨Z548,Z1847,Z3635,Z548⟩,⟨Z941,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3886,Z941⟩,⟨Z1225,Z2689,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1336 u92 92) u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z39 1)⟩,⟨(R u65 Z447 65),(R (R Z1603 u79 79) u127 127),Z3432,(R u65 Z447 65)⟩,⟨(R u15 Z621 15),(R u37 Z1911 37),Z3724,(R u15 Z621 15)⟩,⟨Z1027,Z2345,Z1027,Z1027⟩⟩,⟨⟨(R u1 Z103 1),Z1447,(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),(R u1 Z103 1)⟩,⟨Z496,(R Z1658 u92 92),Z3509,Z496⟩,⟨Z814,Z2016,Z3782,Z814⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z172,Z1515,(R Z3183 u58 58),Z172⟩,⟨(R u15 Z519 15),(R u51 Z1782 51),Z3575,(R u15 Z519 15)⟩,⟨(R Z906 u17 17),(R u121 (R u106 Z2100 106) 121),Z3866,(R Z906 u17 17)⟩,⟨(R u85 Z1166 85),Z2579,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u15 Z308 15),Z1545,(R (R Z3314 u120 120) u127 127),(R u15 Z308 15)⟩,⟨(R Z560 u79 79),(R Z1865 u108 108),Z3652,(R Z560 u79 79)⟩,⟨(R u51 Z954 51),(R Z2219 u108 108),Z3945,(R u51 Z954 51)⟩,⟨(R u57 Z1245 57),Z2770,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1340 u92 92) u122 122),(R u121 Z2938 121),(R u65 Z63 65)⟩,⟨Z462,(R (R Z1628 u28 28) u64 64),Z3437,Z462⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1936 101),Z3747,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z1037 u92 92),(R u106 Z2366 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1481 85),(R u63 (R u57 Z3106 57) 63),(R u65 Z125 65)⟩,⟨(R u106 Z500 106),(R (R Z1734 u33 33) u42 42),Z3521,(R u106 Z500 106)⟩,⟨Z819,Z2029,Z3787,Z819⟩,⟨(R u85 Z1109 85),Z2464,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z179,Z1520,(R Z3205 u122 122),Z179⟩,⟨(R u15 Z524 15),Z1800,Z3613,(R u15 Z524 15)⟩,⟨Z924,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3876,Z924⟩,⟨Z1187,(R Z2589 u122 122),Z1187,Z1187⟩⟩,⟨⟨Z336,(R u15 Z1559 15),Z3322,Z336⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1870 u108 108),Z3661,(R (R Z587 u16 16) u44 44)⟩,⟨Z968,(R Z2299 u47 47),Z4053,Z968⟩,⟨(R u121 Z1265 121),Z2797,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1365 u28 28) u59 59),(R u121 Z2943 121),(R u65 Z69 65)⟩,⟨Z473,Z1642,Z3458,Z473⟩,⟨(R Z694 u16 16),(R u37 Z1961 37),Z3760,(R Z694 u16 16)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2373 106),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z141,Z1503,(R u63 (R u57 Z3118 57) 63),Z141⟩,⟨(R u106 Z505 106),(R u106 Z1753 106),Z3563,(R u106 Z505 106)⟩,⟨Z823,Z2048,Z3817,Z823⟩,⟨(R u21 Z1131 21),(R Z2484 u108 108),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z187,Z1533,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z187⟩,⟨Z541,Z1822,Z3618,Z541⟩,⟨(R Z932 u81 81),Z2170,Z3881,(R Z932 u81 81)⟩,⟨Z1213,(R (R (R u51 Z2616 51) u52 52) u59 59),Z1213,Z1213⟩⟩,⟨⟨Z404,(R u63 Z1566 63),Z3331,Z404⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1889 101),Z3670,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z989,(R u101 Z2316 101),Z4067,Z989⟩,⟨(R u121 Z1277 121),(R u63 (R u51 Z2823 51) 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1312 u28 28) u58 58),(R u57 Z2926 57),(R u65 Z25 65)⟩,⟨(R u65 Z437 65),Z1580,Z3341,(R u65 Z437 65)⟩,⟨(R (R Z616 u92 92) u108 108),(R u37 Z1907 37),Z3719,(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2339,(R (R Z4137 u56 56) u120 120),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1391 u92 92),(R u121 Z3041 121),(R u1 Z99 1)⟩,⟨Z491,(R Z1654 u92 92),Z3488,Z491⟩,⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R u101 Z1986 101),Z3776,(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R u21 Z1077 21),(R (R Z2432 u79 79) u127 127),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z158,Z1512,(R (R Z3179 u58 58) u64 64),Z158⟩,⟨Z516,Z1770,Z3570,Z516⟩,⟨Z898,(R u57 Z2083 57),Z3841,Z898⟩,⟨(R u21 Z1144 21),(R (R Z2562 u52 52) u58 58),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z287,Z1541,(R u124 Z3302 124),Z287⟩,⟨Z554,Z1850,Z3639,Z554⟩,⟨(R u51 Z943 51),(R (R Z2196 u47 47) u59 59),(R (R Z3914 u56 56) u120 120),(R u51 Z943 51)⟩,⟨Z1235,(R u124 Z2693 124),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1337 u92 92) u122 122),(R u121 Z2935 121),(R u1 Z43 1)⟩,⟨Z455,(R (R Z1604 u79 79) u127 127),Z3433,Z455⟩,⟨(R u15 Z622 15),(R u101 Z1932 101),Z3733,(R u15 Z622 15)⟩,⟨Z1028,(R Z2354 u42 42),Z1028,Z1028⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R u65 Z116 65)⟩,⟨Z497,Z1712,Z3512,Z497⟩,⟨Z815,Z2020,Z3783,Z815⟩,⟨(R u85 Z1104 85),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z175,Z1516,Z3187,Z175⟩,⟨Z520,(R u51 Z1785 51),Z3577,Z520⟩,⟨Z920,(R u121 Z2102 121),Z3873,Z920⟩,⟨(R u85 Z1169 85),Z2580,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1547,Z3317,(R u15 Z309 15)⟩,⟨(R Z564 u79 79),(R Z1866 u108 108),Z3654,(R Z564 u79 79)⟩,⟨(R u51 Z956 51),(R Z2220 u108 108),(R (R Z3957 u56 56) u120 120),(R u51 Z956 51)⟩,⟨(R u57 Z1248 57),Z2771,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,(R u121 Z2940 121),(R u65 Z64 65)⟩,⟨Z465,(R (R (R Z1629 u16 16) u28 28) u64 64),Z3439,Z465⟩,⟨Z671,(R u101 Z1937 101),Z3756,Z671⟩,⟨(R Z1040 u92 92),(R u106 Z2367 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1488 85),(R u57 Z3111 57),(R u65 Z128 65)⟩,⟨(R u106 Z501 106),(R u106 Z1749 106),Z3524,(R u106 Z501 106)⟩,⟨Z820,(R Z2034 u56 56),Z3789,Z820⟩,⟨(R u85 Z1110 85),Z2471,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z181,Z1527,(R Z3206 u122 122),Z181⟩,⟨Z528,(R (R Z1814 u97 97) u115 115),Z3614,Z528⟩,⟨Z925,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3878,Z925⟩,⟨Z1193,(R Z2591 u122 122),Z1193,Z1193⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u63 Z1560 63),Z3325,(R (R Z352 u69 69) u79 79)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1875 37),Z3665,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z970,(R u101 Z2304 101),Z4056,Z970⟩,⟨(R u121 Z1268 121),(R (R Z2802 u117 117) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1366 u28 28) u59 59),(R u121 Z2944 121),(R u65 Z70 65)⟩,⟨Z476,Z1646,Z3460,Z476⟩,⟨(R Z697 u16 16),(R u37 Z1962 37),Z3762,(R Z697 u16 16)⟩,⟨(R u85 Z1060 85),(R u106 Z2374 106),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z149,Z1504,(R u57 Z3124 57),Z149⟩,⟨Z506,(R u106 Z1755 106),Z3564,Z506⟩,⟨Z883,(R Z2058 u120 120),Z3823,Z883⟩,⟨(R u21 Z1132 21),(R Z2486 u108 108),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨Z190,Z1537,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z190⟩,⟨Z542,(R (R Z1842 u44 44) u52 52),Z3619,Z542⟩,⟨(R Z933 u81 81),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3882,(R Z933 u81 81)⟩,⟨Z1216,(R (R (R u51 Z2618 51) u52 52) u59 59),Z1216,Z1216⟩⟩,⟨⟨Z405,(R u63 (R u15 Z1569 15) 63),Z3333,Z405⟩,⟨Z592,(R u101 Z1891 101),Z3689,Z592⟩,⟨Z990,Z2325,Z4069,Z990⟩,⟨Z1288,(R u63 (R u51 Z2824 51) 63),Z1288,Z1288⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2678113 ok2678113)
