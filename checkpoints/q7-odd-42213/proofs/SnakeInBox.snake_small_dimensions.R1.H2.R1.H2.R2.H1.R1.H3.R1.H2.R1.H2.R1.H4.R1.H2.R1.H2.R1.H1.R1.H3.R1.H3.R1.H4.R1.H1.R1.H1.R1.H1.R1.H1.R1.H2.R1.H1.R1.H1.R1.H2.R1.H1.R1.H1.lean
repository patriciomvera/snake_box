import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2733717 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617059377319) (lf 14027448519) (lf 1139548160517701820)) (node (lf 110511187435657) (lf 1450033) (lf 8255135771) (lf 3506473)) (node (lf 99516339626117) (lf 8254906427) (lf 193520556818524) (lf 3514795)) (node (lf 121506840682645) (lf 47833655336967) (lf 1639370194458083372) (lf 1277980))) (node (node (lf 13221568645) (lf 1333091880732508168) (lf 12396576851988690042896) (lf 1153061709118554302)) (node (lf 13892722831) (lf 12282405043) (lf 68725987057693) (lf 3408183)) (node (lf 10268893319) (lf 139100905971885) (lf 15504023779) (lf 3244399)) (node (lf 999887088542466190) (lf 963883583378350214) (lf 140203773255855) (lf 138550545711156))) (node (node (lf 11208302727) (lf 12483674284) (lf 1761491) (lf 3350935)) (node (lf 1204243) (lf 101716973625493) (lf 16980353181) (lf 3227975)) (node (lf 1261021641035644936) (lf 12819325111) (lf 61029808136231) (lf 3539325)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 137454121795762) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 1433647) (lf 47834326425623) (lf 3473689)) (node (lf 29139004497941) (lf 855785096552530086) (lf 140202833862871) (lf 3342673)) (node (lf 1270046982634954770) (lf 55530236715013) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 125906229502117) (lf 14832771277) (lf 17114816731) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 127004935774343) (lf 14966972615) (lf 1720444884832075838)) (node (lf 1155085) (lf 3288670225) (lf 16846135515) (lf 3244331)) (node (lf 6641530511650192507012) (lf 12685107355) (lf 141302345490653) (lf 3457381)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 139104127393965) (lf 117659019165736))) (node (node (lf 13221666949) (lf 97318121824393) (lf 123709085573265) (lf 17249067261)) (node (lf 927837190414786694) (lf 12282388627) (lf 15101305051) (lf 3522871)) (node (lf 118207768879239) (lf 1135011022429913260) (lf 1603340847750594596) (lf 3482023)) (node (lf 999903581216882830) (lf 40136939708425) (lf 1007699) (lf 123157516910646))) (node (node (lf 13355835527) (lf 7315267629) (lf 14430134419) (lf 3514795)) (node (lf 10403094675) (lf 846776247694688404) (lf 53332690034775) (lf 3408201)) (node (lf 153933305774088) (lf 140200551833775) (lf 13208364209366475784230) (lf 3506559)) (node (lf 55528894308389) (lf 1794255) (lf 2097336) (lf 139652339056726))) (node (node (lf 84122371432583) (lf 7449468967) (lf 1540282755446259734) (lf 3293467)) (node (lf 10182836931262867980292) (lf 855784546461073558) (lf 17114603743) (lf 3473751)) (node (lf 14698127515) (lf 125907840344261) (lf 15638257865) (lf 126454038577176)) (node (lf 1026919682362613892) (lf 15906480325) (lf 2072701) (lf 1026919682362613892)))) (node (node (node (lf 1409359877) (lf 819750800968704134) (lf 16040714383) (lf 141304358985951)) (node (lf 95118293082253) (lf 97318457376912) (lf 14698569883) (lf 3326257)) (node (lf 30238247673863) (lf 16845889723) (lf 141302345474209) (lf 3408231)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 1957999) (lf 1376296))) (node (node (lf 1543577607) (lf 128104447385737) (lf 123709085524113) (lf 3162371)) (node (lf 114909770817677) (lf 1387137825643986964) (lf 14832853149) (lf 3408193)) (node (lf 118209782145171) (lf 1564735) (lf 130307766132901) (lf 3449251)) (node (lf 10805780625) (lf 1477224663142137864) (lf 679987) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 14161584277) (lf 3178765)) (node (lf 14161207443) (lf 1396149973036711958) (lf 69825498701903) (lf 3539273)) (node (lf 101715094462601) (lf 21475344432) (lf 131407143526599) (lf 92368640737296)) (node (lf 10773348927599370608644) (lf 6241787981) (lf 8389615707) (lf 1867876))) (node (node (lf 110511187370119) (lf 11879702671) (lf 122060220809366) (lf 3490077)) (node (lf 99516339626131) (lf 101717107875993) (lf 140202699579599) (lf 3178845)) (node (lf 1286173) (lf 125907571875973) (lf 15638241449) (lf 92369446043676)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 208915598770268) (lf 30239321546759)))) (node (node (node (lf 4630683653) (lf 26940786647049) (lf 53331750412305) (lf 141304358756543)) (node (lf 918828892453707908) (lf 3959857203) (lf 53332555816989) (lf 3473717)) (node (lf 47832446984199) (lf 103916399665309) (lf 1153045214564941984) (lf 3178861)) (node (lf 14966595735) (lf 127008023109831) (lf 1648386740299874350) (lf 109963242962996))) (node (node (lf 4764917767) (lf 163831125229612) (lf 1728595) (lf 3252619)) (node (lf 7674638247921714299016) (lf 169328347742228) (lf 123709890863261) (lf 3547567)) (node (lf 118209782145159) (lf 8523341879) (lf 1062977070778040484) (lf 3391869)) (node (lf 123705863938201) (lf 1044949476249747652) (lf 2056371) (lf 126457259802696))) (node (node (lf 40133852209159) (lf 15906218149) (lf 14094467220) (lf 3277079)) (node (lf 15944596496403) (lf 101717107957927) (lf 123710025195735) (lf 3260747)) (node (lf 828750302635278484) (lf 21475344432) (lf 1071984270166999238) (lf 1179664)) (node (lf 99517145063557) (lf 7315497029) (lf 8255135803) (lf 138553901154406))) (node (node (lf 110510650499205) (lf 16040452263) (lf 1794139) (lf 3375401)) (node (lf 10537345173) (lf 12416622745) (lf 9371954918371161194702) (lf 3375457)) (node (lf 1279072873654419468) (lf 1026932878649892996) (lf 1941613) (lf 117658213859356)) (node (lf 56628540137479) (lf 7449747535) (lf 141304224522429) (lf 56628540137479))))) (node (node (node (node (lf 141838207991812) (lf 127005338443943) (lf 14966989007) (lf 1153060608667254972)) (node (lf 110512261243017) (lf 3288719401) (lf 104576584825608357357961242) (lf 3522857)) (node (lf 10537312389) (lf 8254873627) (lf 1585320401457348688) (lf 3539297)) (node (lf 121506840682637) (lf 56629748359175) (lf 139104127590605) (lf 98967321215016))) (node (node (lf 11074117765) (lf 1333091880732491784) (lf 12396644407632502292496) (lf 1153061709118423230)) (node (lf 113811198713999) (lf 12550840499) (lf 68725718491165) (lf 3424567)) (node (lf 12282175639) (lf 139100905971869) (lf 15436906723) (lf 3285391)) (node (lf 999903581619568790) (lf 1035941177416278150) (lf 131407076245678) (lf 139650057355316))) (node (node (lf 13355786375) (lf 1417261) (lf 1794259) (lf 3416479)) (node (lf 1543675923) (lf 846777897163571364) (lf 139103053652125) (lf 3293511)) (node (lf 153933305790484) (lf 140200551866551) (lf 1612349146651181126) (lf 3359103)) (node (lf 24741763391493) (lf 181425459019852) (lf 17248886969) (lf 125358687682646))) (node (node (lf 40134926016521) (lf 3288719399) (lf 1540282755446358086) (lf 3490073)) (node (lf 29138736029701) (lf 855785096552530070) (lf 15101321431) (lf 3359063)) (node (lf 1270064576834265106) (lf 1459208065542299652) (lf 15638257893) (lf 109961363914776)) (node (lf 125906229436549) (lf 15906513101) (lf 17114816699) (lf 125906229436549)))) (node (node (node (lf 9798992004) (lf 127005875364007) (lf 16040714439) (lf 1720444884831944766)) (node (lf 9887797121270329483268) (lf 11215841098488869093392) (lf 14832853147) (lf 3309867)) (node (lf 1237015) (lf 16845873339) (lf 141302345490641) (lf 3506533)) (node (lf 8117414157133615939732) (lf 12027736550504854511622) (lf 138554371768524) (lf 123156577386536))) (node (node (lf 13221798021) (lf 101716168335497) (lf 123709085556937) (lf 17249067233)) (node (lf 26939175837705) (lf 12550824083) (lf 139103322218715) (lf 3359035)) (node (lf 118209782161559) (lf 1135011022429913244) (lf 1603336999258325028) (lf 3359091)) (node (lf 10805813401) (lf 1477224663142154308) (lf 1007667) (lf 125356540198966))) (node (node (lf 11208417415) (lf 7315234853) (lf 14698569875) (lf 3547567)) (node (lf 12013707411) (lf 846777897163456660) (lf 69825498701915) (lf 3424585)) (node (lf 101715094462613) (lf 17114325175) (lf 128108608643271) (lf 3539327)) (node (lf 55528088969221) (lf 14631420108) (lf 1900728) (lf 125359358771296))) (node (node (lf 92918464454791) (lf 7449600047) (lf 122609976631495) (lf 3326235)) (node (lf 86321931657363) (lf 101717107974313) (lf 140202699612375) (lf 3490135)) (node (lf 120407060603027) (lf 112713432342661) (lf 15638257833) (lf 1245208)) (node (lf 1026919682631049348) (lf 13758931085) (lf 1711436586065690716) (lf 1026919682631049348)))) (node (node (node (lf 4630585349) (lf 1035923583082487942) (lf 8781650092566125265038) (lf 141304358985919)) (node (lf 112710479126669) (lf 97318323159184) (lf 9224371956933029675162) (lf 3375413)) (node (lf 47830433718279) (lf 12550824091) (lf 141302345375905) (lf 3424615)) (node (lf 12819112091) (lf 127008023060679) (lf 69826438291535) (lf 138549740404776))) (node (node (lf 2617319431) (lf 8560118009301034123428) (lf 1008921229322191048) (lf 3187075)) (node (lf 114910844690577) (lf 169328347856932) (lf 15101305037) (lf 3440961)) (node (lf 12282159239) (lf 4228341815) (lf 128108474179749) (lf 3187075)) (node (lf 15100813465) (lf 114912455614661) (lf 1666398938913718322) (lf 139650191573046))) (node (node (lf 1122313) (lf 15906250925) (lf 14832672917) (lf 3326221)) (node (lf 12013756563) (lf 1396146124410372118) (lf 69825364451415) (lf 3162443)) (node (lf 101715631349909) (lf 21475344432) (lf 131407143526567) (lf 100065222246416)) (node (lf 99517413531813) (lf 7315529805) (lf 8389615675) (lf 138553766936676))) (node (node (lf 110512261111943) (lf 16040468655) (lf 118211594469526) (lf 3178789)) (node (lf 10537312403) (lf 12416639145) (lf 14967038159) (lf 3277149)) (node (lf 51129237069845) (lf 15369609413) (lf 128108474212521) (lf 98966515908636)) (node (lf 56628540153895) (lf 1695823) (lf 141304224768237) (lf 56628540153895)))) (node (node (node (lf 4630814725) (lf 10920688686960707141640) (lf 53331750395977) (lf 140204578824415)) (node (lf 9731956871) (lf 3557187603) (lf 68725718605853) (lf 3506485)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 1153045214564843680) (lf 3309933)) (node (lf 14966841505) (lf 127007486173319) (lf 140203773452495) (lf 117659824472116))) (node (node (lf 4765048839) (lf 1433773) (lf 6107619411) (lf 3260675)) (node (lf 7674638256168252850316) (lf 101716973740197) (lf 139103322218653) (lf 3227973)) (node (lf 7896026202252887867526) (lf 8523341871) (lf 1044961022799544484) (lf 3416479)) (node (lf 123705863905425) (lf 936859236700815496) (lf 1859795) (lf 1638472))) (node (node (lf 22541666164741) (lf 15906349229) (lf 120960373522580) (lf 3375385)) (node (lf 29138736029715) (lf 105015777091751) (lf 140202833862875) (lf 3293515)) (node (lf 828746454143238280) (lf 2621488) (lf 1071984270166999206) (lf 85772107743256)) (node (lf 125906229469349) (lf 7315628109) (lf 17114833147) (lf 139653412798566))) (node (node (lf 92919001325701) (lf 16040583343) (lf 6376104027) (lf 3408169)) (node (lf 99516071190661) (lf 12416524441) (lf 1843297) (lf 3408225)) (node (lf 121506840682651) (lf 1630279) (lf 68726792429645) (lf 123155772080156)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 1153060609606910172) (lf 10846928735012546469894))))) (node (node (node (node (lf 1106053) (lf 100616656707719) (lf 16040730831) (lf 2089087)) (node (lf 6198790635083801870468) (lf 3288703017) (lf 14967087323) (lf 3162411)) (node (lf 12147990677) (lf 11585104751532957909018) (lf 193520556818512) (lf 3375461)) (node (lf 121508719763613) (lf 56630687948871) (lf 139104127590573) (lf 100066832859176))) (node (node (lf 13221601413) (lf 101716168335525) (lf 123709085573321) (lf 1153061708313116862)) (node (lf 13892706439) (lf 12148170899) (lf 12839366271999406604316) (lf 3473719)) (node (lf 14429659287) (lf 139100905906333) (lf 1876069) (lf 3309935)) (node (lf 999903581619568782) (lf 1035945575865442438) (lf 139654017433774) (lf 109963377180726))) (node (node (lf 10134610055) (lf 3288703013) (lf 1728659) (lf 3449251)) (node (lf 1812127763) (lf 846777897163571348) (lf 9298167940976811278492) (lf 3342663)) (node (lf 1261021641035644936) (lf 17114325179) (lf 1612349146651181094) (lf 3383707)) (node (lf 55528357437477) (lf 1695949) (lf 2097384) (lf 1753174))) (node (node (lf 40134926082057) (lf 4228259887) (lf 1540282755446358038) (lf 3522841)) (node (lf 29139004465157) (lf 828762948696850582) (lf 140202833862863) (lf 3408215)) (node (lf 10537361555) (lf 1459221259950268420) (lf 128108608659657) (lf 123155503644696)) (node (lf 810742502202318980) (lf 14027432077) (lf 16846119099) (lf 810742502202318980)))) (node (node (node (lf 1089541) (lf 127005338427527) (lf 13893165199) (lf 1720444884026638398)) (node (lf 86321394720901) (lf 97318390276241) (lf 16846151899) (lf 3326251)) (node (lf 30238247673875) (lf 12819325107) (lf 123710025113761) (lf 3539301)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 130307430383788) (lf 125355600674856))) (node (node (lf 7231862348606289805445) (lf 128104984289445) (lf 114912724066449) (lf 17249050849)) (node (lf 44533509398537) (lf 837769598330101906) (lf 123709890977949) (lf 3350935)) (node (lf 12282159251) (lf 1135011022429847708) (lf 1603340847750348836) (lf 3539315)) (node (lf 10805813393) (lf 1477220814650114056) (lf 811091) (lf 126456051843126))) (node (node (lf 13355901063) (lf 7315234829) (lf 14832787653) (lf 3383707)) (node (lf 14161191059) (lf 1499191) (lf 53332690001999) (lf 3457353)) (node (lf 88520954929289) (lf 17114325167) (lf 131407277777095) (lf 83572547584016)) (node (lf 55528894341157) (lf 1679437) (lf 2056315) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 11879702695) (lf 122609976533143) (lf 3391773)) (node (lf 99516071190675) (lf 101717107974297) (lf 14967070935) (lf 3539287)) (node (lf 14698111123) (lf 15369576645) (lf 128108608430249) (lf 138548666662936)) (node (lf 1368103) (lf 15906611405) (lf 208915598884972) (lf 1368103)))) (node (node (node (lf 4630618117) (lf 1384489) (lf 1712209) (lf 141304358887647)) (node (lf 112711552966797) (lf 1466419) (lf 1810525) (lf 3391797)) (node (lf 47832447000599) (lf 16845856923) (lf 1153045214564942032) (lf 3457383)) (node (lf 14966595739) (lf 118210990497927) (lf 69826438291503) (lf 139649252048936))) (node (node (lf 4764803079) (lf 8560081976655523119240) (lf 941365585509941392) (lf 3195139)) (node (lf 6493974569610265067656) (lf 169328347856916) (lf 16980386013) (lf 3506497)) (node (lf 14429642887) (lf 8523341883) (lf 130307497435301) (lf 3219847)) (node (lf 15100813457) (lf 110514274869385) (lf 2056419) (lf 123158724870216))) (node (node (lf 13745036271623) (lf 12684992677) (lf 14765670596) (lf 3178773)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 69825364418639) (lf 3195211)) (node (lf 101715094446217) (lf 2621502) (lf 127008828350631) (lf 109960827043856)) (node (lf 95119098552453) (lf 5436448781) (lf 8523833435) (lf 139653278580836))) (node (node (lf 84122371432581) (lf 12819226791) (lf 122060220711062) (lf 3211559)) (node (lf 12147925139) (lf 12416639129) (lf 17114587351) (lf 3211615)) (node (lf 1279038238836817932) (lf 13758931077) (lf 15638012073) (lf 100066027552796)) (node (lf 56627600613383) (lf 5436465223) (lf 141304224768221) (lf 56627600613383)))) (node (node (node (lf 10000343173) (lf 1333091880732508196) (lf 53331750395921) (lf 140204578824383)) (node (lf 113809185431687) (lf 3959873587) (lf 68725987057741) (lf 3522869)) (node (lf 10268893331) (lf 139100906021021) (lf 1153045214430625952) (lf 3342701)) (node (lf 12819030159) (lf 127008023044231) (lf 140203773452463) (lf 126455917625396))) (node (node (lf 9597689991) (lf 1532077) (lf 5839151123) (lf 3293443)) (node (lf 7674638256168252850312) (lf 101716973740181) (lf 16980353229) (lf 3293509)) (node (lf 1253401) (lf 69823216705591) (lf 1062977070777794724) (lf 3441021)) (node (lf 1008894837687255184) (lf 1044945627757707400) (lf 1859763) (lf 138551887888456))) (node (node (lf 40133852209157) (lf 15906218125) (lf 14765555860) (lf 3408153)) (node (lf 29139004465171) (lf 105015777091735) (lf 15101321435) (lf 3342667)) (node (lf 828750302635278472) (lf 1613893) (lf 1044962122311188646) (lf 92369177608216)) (node (lf 125905424130181) (lf 7315496973) (lf 16980599003) (lf 2064508))) (node (node (lf 110511187370117) (lf 16040452239) (lf 6376087635) (lf 3424553)) (node (lf 10268876933) (lf 833265998702641304) (lf 53332690051153) (lf 3440993)) (node (lf 121508719730843) (lf 47834058006599) (lf 68726792429613) (lf 125354795368476)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 1153060609606910140) (lf 10847144907794660253702))))) (node (node (node (node (lf 1204357) (lf 127005875314855) (lf 14027448463) (lf 1720444884832075870)) (node (lf 7379454317793297612932) (lf 3288702993) (lf 14832853203) (lf 3195179)) (node (lf 12147925125) (lf 12819341499) (lf 193520556802128) (lf 3391845)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 130307497500845) (lf 109962437656616))) (node (node (lf 11074183301) (lf 101716705222823) (lf 114912858284177) (lf 1148555359906676926)) (node (lf 13892968591) (lf 12550856883) (lf 12839492372788972978204) (lf 3506487)) (node (lf 100615582834823) (lf 851282596235411612) (lf 1603340847750594628) (lf 3342703)) (node (lf 999903581619536014) (lf 1646665) (lf 1007715) (lf 117659958689846))) (node (node (lf 11208351879) (lf 3288702989) (lf 14698602707) (lf 3482023)) (node (lf 10134659219) (lf 828761849185206420) (lf 1826911) (lf 3375433)) (node (lf 153933305790472) (lf 12819292335) (lf 1612345298024710182) (lf 3441023)) (node (lf 29139809902597) (lf 1794253) (lf 17181769912) (lf 138552827412566))) (node (node (lf 79791760605864921497911300) (lf 7449485359) (lf 1540278906820018198) (lf 3277083)) (node (lf 10182728842672787832836) (lf 855785096552431766) (lf 15101321423) (lf 3424599)) (node (lf 12550643867) (lf 13758963909) (lf 128108608659625) (lf 125354526933016)) (node (lf 1026915284316102788) (lf 14832738501) (lf 1144052860663316666) (lf 1026915284316102788)))) (node (node (node (lf 872488965) (lf 127005875298439) (lf 16040845519) (lf 141304358985967)) (node (lf 95117487743109) (lf 97318457409704) (lf 14967070875) (lf 3211569)) (node (lf 47830433718291) (lf 12819325083) (lf 141302345490593) (lf 3359079)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 138554371571884) (lf 126455112319016))) (node (node (lf 1105927) (lf 101716168319113) (lf 123709085556881) (lf 141304291885280)) (node (lf 114908697059469) (lf 1482805) (lf 16980353243) (lf 3375425)) (node (lf 14429642899) (lf 1135011022027194524) (lf 130307766132933) (lf 3252619)) (node (lf 15100813469) (lf 1477224663142154248) (lf 811059) (lf 1490998))) (node (node (lf 13356032135) (lf 11879686309) (lf 14832787605) (lf 3178761)) (node (lf 12013723795) (lf 1396149973036711974) (lf 69825498701911) (lf 3490121)) (node (lf 101715631349911) (lf 1144019321196298414) (lf 128108608413863) (lf 85771570872336)) (node (lf 55528894275589) (lf 5436448837) (lf 8523849851) (lf 1835104))) (node (node (lf 92919001325703) (lf 12819243183) (lf 122060220809414) (lf 3440925)) (node (lf 10268876947) (lf 12416639157) (lf 17114587355) (lf 3359067)) (node (lf 981886983818403986) (lf 13490495621) (lf 15638241481) (lf 139648178307096)) (node (lf 30239724216359) (lf 15906480269) (lf 208915598884956) (lf 30239724216359)))) (node (node (node (lf 2483200005) (lf 26940786663461) (lf 53331750412361) (lf 141304358887615)) (node (lf 918820095555379332) (lf 3691421747) (lf 68725987057755) (lf 3424565)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 1013431976714698912) (lf 3539303)) (node (lf 12819112087) (lf 127007083520135) (lf 1648378493358686254) (lf 100067638165556))) (node (node (lf 2617434119) (lf 385069) (lf 1008921229322190992) (lf 3227907)) (node (lf 7674566190327676371080) (lf 1387137825643986964) (lf 15101304989) (lf 3522881)) (node (lf 14429905047) (lf 4228309039) (lf 1062977070778040516) (lf 3375485)) (node (lf 88521223381137) (lf 128106595131529) (lf 2056403) (lf 125357748158536))) (node (node (lf 22541666164743) (lf 11611185293) (lf 14765670548) (lf 3277077)) (node (lf 1220629) (lf 11437260579116744491030) (lf 12913153249393756520526) (lf 3244363)) (node (lf 720660063086346376) (lf 21475344432) (lf 131407143297191) (lf 126453501706256)) (node (lf 125905692598437) (lf 6241755205) (lf 8523833403) (lf 1884262))) (node (node (lf 92918464454789) (lf 11745419407) (lf 999917328870719638) (lf 3309863)) (node (lf 86321931657349) (lf 12416622761) (lf 17114587343) (lf 3318163)) (node (lf 1279072873654468628) (lf 15369543813) (lf 1049465172316979368) (lf 109961632350236)) (node (lf 56628540203047) (lf 6376005711) (lf 141304224653533) (lf 56628540203047)))) (node (node (node (lf 11074084997) (lf 1333088032240467976) (lf 53331750363153) (lf 1153061709118554334)) (node (lf 11745239183) (lf 3691405331) (lf 53332555702301) (lf 3359031)) (node (lf 118207768879251) (lf 103915996946589) (lf 6913040483) (lf 3211631)) (node (lf 855771900466610318) (lf 1035945575865450695) (lf 131407143362735) (lf 1474612))) (node (node (lf 10134560903) (lf 1532079) (lf 6107586579) (lf 3326211)) (node (lf 7674638256168252833928) (lf 103916265447573) (lf 14832738461) (lf 3342661)) (node (lf 13745439023113) (lf 69823216672815) (lf 1892455) (lf 3506557)) (node (lf 1351717) (lf 1044949476249747592) (lf 1728691) (lf 139651399532616))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 1761367) (lf 3424537)) (node (lf 15944596496389) (lf 101717107859607) (lf 123710025162959) (lf 3178833)) (node (lf 828750302635262088) (lf 55530505183301) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 99517413499013) (lf 14027432133) (lf 16980598971) (lf 2080894))) (node (node (lf 110512261111941) (lf 8781505959783715618958) (lf 6376087579) (lf 3457321)) (node (lf 12147957909) (lf 1531963) (lf 1585320401457348688) (lf 3490145)) (node (lf 103914654638229) (lf 56630687899719) (lf 68726792233005) (lf 126454307012636)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 1153060609606779068) (lf 10847144912193109417990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a3f1c37f08c5 0x1bf23f2c385099a 0x1fa632f87e78e62 0xc7c16547eb8a02) (w 0xb8a0efc10103be 0x173c30547ed8542 0x1fc62d4860a8fdf 0x1fce038807d0015)) (q (w 0x11a2383c73b0e0d 0x1fd632d864d0dc6 0x13c423747f7828e 0x1fee3a286e28ff3) (w 0x1d1434f47fd8d8e 0x1ce2400c65b0fff 0x201637d88038e76 0x15ec24e85010bd6))) (q (q (w 0x15c02d8002900f 0x2a613e80a89013 0x187a405c5bd0ab5 0x1fec32d480d8b6e) (w 0xb42408c465101f 0x1a9c409c60b0b56 0x1bac32286490e8e 0x13741e548158dce)) (q (w 0x119240cc4e7102f 0x3cc005481b8b62 0x115422b8029103b 0x20862db8456903f) (w 0x176c2fd48238bf6 0x209e0928470904b 0x2a414c7450e85 0x1192415c11d0242)))) (q (q (q (w 0xe3423a482d902a 0xdbc22c482f89be 0xad2419c1071063 0x20de2d8883581c2) (w 0x172a41cc6291049 0x6cc0ae483b85ee 0x20fe28f8542907b 0x115a336c73b0cd9)) (q (w 0x1cc4337484181fe 0xac40bc866f8d2e 0x210e39d86b08563 0x17fa422c7350da9) (w 0x1d1437c48478bb6 0x1414425c7431093 0x193439585b2909b 0x213e31485c48e57))) (q (q (w 0x11c2428c7310d2d 0x1ba2429c44109ea 0x1a4a42ac7150e52 0xd2c17348578ffe) (w 0x216e1a582e290b3 0x1b8a42ec5730a6d 0x2186231885f9092 0x1ad4431c7010dfd)) (q (w 0x219e421869490cb 0xc0c0b1486986a2 0xe4c23943038902 0x21ae2d486068903) (w 0x17f2436c36708a9 0xe5423a486f8bb6 0x182a439c4f510e3 0x1d1435748758672))))) (q (q (q (q (w 0x21e63ff86ae90ef 0x11723b9c0ff0ee5 0x1a7c167487b86ce 0x21fe2ba85ca90fb) (w 0x1e7a440c6490ce1 0x1bdc36d488381fe 0x221611c83c30d16 0x221e07a82a50589)) (q (w 0x2a444c0f50015 0xcc4171488b872a 0x8e4320868c911b 0x223e22084568d1b) (w 0x14aa448c7f108c5 0xc8c2ff48938b5e 0x209e27a8826912b 0x1dca44bc1ab02ad))) (q (q (w 0x130422b477381f2 0x12c425f83ca9133 0xef41ef83be9137 0x227e39d8694913b) (w 0x11ca450c7010d35 0x3cc22e48a3872a 0x902452c367097e 0x21dc3a143438686)) (q (w 0xd6a453c35910ef 0x18a42e348a990ce 0x22b63a2870e9157 0xb92457c5d50c15) (w 0x1a2c11c48b18b7e 0x22ce1f383ca8d17 0x5ac24948b5890a 0x1fc4232416b8896)))) (q (q (q (w 0x4a408f800a916f 0x22ee25081789173 0xb4a45ec87906a9 0x1cf245fc64d0d3e) (w 0x17bc15a885190a2 0x207a460c0e10942 0x21442f748c39136 0x2222463c2b9118b)) (q (w 0x12842f74889820e 0x7c16448c98b9e 0x12f41f0832d0782 0xf2c005836708ba) (w 0x232e2df8443088a 0xa94466c4890b81 0xdbc1b3800b0796 0x2224465845908ae))) (q (q (w 0xd9c081845c9197 0x11141e5800b097e 0x21ea467c8c30886 0x110c1e588d1897e) (w 0xf041f0845c91a7 0x11141e587f306ce 0x189c31748d58886 0x1214257848911af)) (q (w 0x116422b83670796 0x3bc00548d591aa 0x235446dc0fd11b3 0x2376040815691ab) (w 0x230c1ba84890989 0x11c246fc45908ae 0x22d422b48e18882 0x238e46d88b588b2)))))) (q (q (q (q (q (w 0x2c08388df11ad 0x11b6220846d025e 0x239622088e308e1 0x11040a588df1171) (w 0x1d7c177876091bf 0xbd417c879691cf 0x17d42e0479791ce 0x47c22b82ad11cf)) (q (w 0x23a622088e50296 0xb3a475c211047e 0x1abc1aa48ed8672 0xce445e82ce91df) (w 0x210e421873891e3 0x35c0ad48f386aa 0x3dc0af48f58216 0x19f439886b291ef))) (q (q (w 0x13e247dc35b11f3 0x17d422b48fd891e 0xe3c46a48ff8b82 0x23562ab854f009e) (w 0xf2a480c36d0a75 0x17942e049038886 0x230c08288d2920b 0x84411d823f1196)) (q (w 0x231646282b29197 0xbbc46548d38942 0x2a465c5cb05ee 0x11c40148907818e) (w 0x1224246845508ae 0x211438f49098882 0xcec485c5970786 0xe8422088c2921b)))) (q (q (q (w 0xbf42e5490f809e 0x1d1c37588909223 0x1a8c35386450c92 0x192619c84cf059e) (w 0x1d1c373c7310dcd 0x16ac2d8887508c6 0x1b2a324c4cf0c92 0x1bf637e86cb8e62)) (q (w 0x244e2828891875e 0x1a8a48ac5db0c3d 0xb3c351c7470e62 0x18c3a649178c16) (w 0x246639786368e9b 0x163a48dc0030d12 0x247629b853b04b2 0x19f248fc3210481))) (q (q (w 0xc6c48f49218e62 0x1b5a491c2c5123f 0x20142f749199232 0x1a7a493c507124b) (w 0xddc48e48499092 0x24ae096800a9253 0xf0a496c2970565 0x169c29449199232)) (q (w 0x24c615082c6925f 0x14da499c4cf08c5 0xa5c16749358b06 0xc741928240926f) (w 0x24e60e4852a863b 0xd3a49dc84b0c15 0xd3e0d381a1061e 0x35231fc6410c7d))))) (q (q (q (q (w 0x9541204641854a 0x1fb416382c50682 0x1bec280493d8542 0x1bae38086ea927f) (w 0xa9c12049418d4e 0x25162ee85c09287 0x141a4a3c5cf0bdd 0x1cdc2f74949900a)) (q (w 0x253643283549297 0x2184280494f8a02 0x254647985ee90c3 0xad4433c86706a9) (w 0x2496492850092a7 0x17124aac85f0a01 0x178c12049578a9e 0x256e42185ec92b3))) (q (q (w 0xb4a4aec29711e1 0xa5c234895f9282 0x200c32e4961822a 0x1c0436749638be2) (w 0xebc4b2c6810d9f 0x192c33249678442 0x51a4b4c1490ccb 0x18dc001496b8216)) (q (w 0x193443e46378c72 0x21f632e81488c73 0xeb23f5c7eb0291 0x1a34393496d80ca) (w 0x250e4a182e28e4f 0xa84161496f8416 0x19f63f3867c92e3 0xc442e047e78a0e)))) (q (q (q (w 0x82c120896f054e 0x1a0e325868292df 0x902354c64b0d51 0x192c34e42038406) (w 0x1a7648d82388c97 0x86a48dc2ef1261 0x1d64144841f0fce 0x8e210dc7bb00ca)) (q (w 0x16bc16746898d12 0x24c619886268fcf 0xf0a4b9c5a70a4d 0xc6412046d78dae) (w 0x210c2f84975863e 0x25e6032879092ef 0x25ee3e986290fa9 0x1f7c4bec6290fb9))) (q (q (w 0x13bc0b4849292ff 0x1cec32e49818bc2 0x9c162473b8d2a 0x261600f80869307) (w 0x1b324c3c2550589 0x262e33089898e52 0x1704189830d0351 0x34c156498d8bbe)) (q (w 0x263e4c5814881a7 0x1d0c47685ab10e9 0x264e32689918d3e 0x26560d381ad0ea1) (w 0xd624cbc2ef12e1 0xbbc3f649998d66 0x26762c285389337 0x23b44cfc5ab0c15))))))) (q (q (q (q (q (q (w 0x268e40081469343 0x18c631986310005 0x19fa319c6b106b5 0x2696330867f8e52) (w 0xa5c4afc95f08cd 0x42c23449a7822a 0x190c263893e9353 0x26ae0888146927f)) (q (w 0x1acc32fc7310cbd 0x133c4aa8932935b 0x26c62ed8620935f 0x1c9a4d9c33105a9) (w 0x182c1358597066a 0x1cec15b47278c0e 0x1740a449b58292 0x26e614b82d2936f))) (q (q (w 0x7b43cd895d0f4d 0x12bc1e547a7899e 0x116422b83e71377 0x26fe25e89ba937b) (w 0x31c005802908aa 0xe642208471137a 0x1e9e26387a7009e 0x172c16f88e10f89)) (q (w 0x133c3d389c18a9e 0x6b40c847a7898e 0x1e043ac831d0122 0x35c070841f092a) (w 0x1be40a485050a02 0x16a439349c38cb6 0x193437187431266 0x1bb23a1c2431386)))) (q (q (q (w 0x1e0449980e112d2 0x9044c681670872 0x1e7c03281a90e86 0x103420487910f76) (w 0xdec22f83a107e6 0x263c4b647438a7e 0x11541ae879100ca 0x170447f85f501ae)) (q (w 0x27043e2846b0f76 0x1554027837b0e86 0x81c3b589570f4e 0xb6416d82df0416) (w 0xf2a235c54f0b96 0x17042ee85f510da 0x141420a83c08e87 0x193422e86f9003a))) (q (q (w 0x2c371849506ce 0x111449989af0796 0xdec3a184390886 0x11ac1c9838f0f8a) (w 0x153c02785cb05b2 0x11ae4ab87a70aaa 0x1f141bd86490f5d 0x264432688ee8e87)) (q (w 0x1e9c3d788ff8672 0x11043e247a783da 0x25fc23587a6931b 0x232a235c9570bd2) (w 0x17a44bf47a7871e 0x153c02787a69197 0x11044de47a78aaa 0x23b43d7498f8742))))) (q (q (q (q (w 0x16c437c864d0d3e 0x133c24a89af0a02 0x1eea4c8c37b0f8a 0x1b8c32686c712da) (w 0x117421c835d1266 0x172c177899108ae 0x7b43e2804f1112 0xa8449146c786f6)) (q (w 0xe6436349238422 0x22242a787a7131e 0x255c23588cb009e 0xbbc2e546c78ed6) (w 0x1e424c7c2111197 0x153c23586c71076 0x1b1e2a7883a88d7 0x172a4c8c6f90a01))) (q (q (w 0x16c416949af8a9e 0x5f40d249bd88ce 0x27062db8457030a 0x27024e1c6c70f21) (w 0x270602783a10812 0x17124e2c3770a75 0x270431389c78c5e 0x22242ab854f065a)) (q (w 0x8fc11d84fb08d6 0xe84204827504ee 0x235a4e0c04f0f4e 0x16c423348d78b72) (w 0x1a7c37189bc9393 0x1104461832c937b 0x11ac02789c10732 0x11c2461c23f0476)))) (q (q (q (w 0x171422088b508da 0x155c2a784fb0732 0x9d4027888908d6 0x2706015800a88db) (w 0x11742df84450592 0x230c027888908ae 0x2f40c180b89397 0xb240df89850436)) (q (w 0x125426285c511ae 0x155c2a781ed1396 0x11ac36388890ed6 0x9d413b89c309f6) (w 0xf241e288c304da 0x11b41d084090802 0x51a0c1c04f0f4e 0x51a10dc35b135a))) (q (q (w 0x60c4c7446d80ca 0x60e2a7804f0d8e 0x2542363c1151379 0x189a3d3c5cf0672) (w 0x38c0a448c38696 0x26160e4821e91af 0x11c24c7c8bd126d 0x270e280810b098e)) (q (w 0x233e02788cf0741 0x18ba4aec1ed12b9 0x11ac30289cb89f6 0x273e2d585ee939b) (w 0x1a5439c89d1856a 0xcc44a949d38c86 0x17842e08627052a 0x1ac41aa49d58886)))))) (q (q (q (q (q (w 0x1a5431386430662 0x38446082b50b9a 0x275c49f869493af 0x24fe25080e1056a) (w 0x233e4678393121d 0x193436383990f89 0x1b1e1bd85ef0e6e 0x17343638495103d)) (q (w 0x263c19886270b6e 0x1dac2ab804f03da 0x13ec467862f0812 0x1b1e3c087af08d6) (w 0x1bec22089c305a5 0x193432187c90d3e 0x16a43498695134e 0x128449f88c1056a))) (q (q (w 0x7b41bd86c701c2 0x1ebc14b89cd0aae 0x228415a46958ed6 0x1a544bf469f8cc6) (w 0x217c2824695939a 0x262c0a346c788d2 0x207e14a82e28f93 0x1f72450c37708b9)) (q (w 0x26944c2490f88d6 0xdcc032877d0292 0x125425084550ee2 0x22d41e580d7124a) (w 0x131c2e68909119e 0xb7c16c84710b82 0xe6422087bb0b96 0x153c02781ed0726)))) (q (q (q (w 0x1dac34a82070aaa 0x123427c477d921e 0x21f2308c4090c22 0xf0439c80530c86) (w 0x12541f080d70bde 0x16dc1b3845508b2 0x1784317487d8b9a 0x13ec1d0887d0796)) (q (w 0x3240d4487d809e 0x13c22b80290016 0x2b410c8994916b 0x5241ad85070572) (w 0x197435886fb0d2e 0x1ce439e86430c8a 0x13ec24a84c50bde 0x86445a84548433))) (q (q (w 0x8662e582df05b6 0xb8c11e86130bcd 0x184e2dc85b712de 0x18442e685b70431) (w 0x10341e483c509f6 0x81c487877d10fa 0x153c3b5846b0d2a 0x13f41d587ba8433)) (q (w 0x1b8c36687c508d2 0x196c330864d0c8e 0x116c1ae810b06f6 0x1eea322c5b7092a) (w 0x1914323c14712f2 0x191608585cd0bde 0x1ce4321865d0c8d 0x69a321c10b0c8a))))) (q (q (q (q (w 0x115c26281a902f6 0x35c321861305b6 0xf24206838f0432 0x16dc308887d078a) (w 0x11ac2aa854f09f6 0x243c3b58695040e 0x230c317417b8efa 0x11ac2ab817b09f6)) (q (w 0x1e520bdc6950812 0x1702103c789099e 0x249210cc4450552 0x11ae26782db8b9e) (w 0x1846079816501a9 0x5ee0c1817b0f3d 0x255a309c6950f3d 0x25a4381417b82f6))) (q (q (w 0x1e7a321c50101ae 0x17140c183a10efa 0x1916027854f02f6 0x153c2e281830c25) (w 0x60e0c1879e8c27 0x191e39f869b13a1 0x275410389191011 0x13341e083670796)) (q (w 0x11fc1ea8415098e 0x141c2808053021e 0x5240a1817702f2 0x1c0433186710dfe) (w 0x38425087c50c8e 0xbcc1c985570aaa 0x172c0bd876b0c26 0x1e040c1854f0c8a)))) (q (q (q (w 0x5e6487817b119e 0x19243cd839911d1 0x844314823f0f46 0x1e5c17c82fb0f42) (w 0x7b42e585c505ea 0x15542a7804f06f6 0x141a0bdc179027a 0xbd42e5418390ca)) (q (w 0x19160bc854f0c27 0x23aa326c7450cf1 0xe642e585c505f6 0x5e42aa854f009e) (w 0x1556322817b055e 0x155432281ed0e85 0x19c622288988aab 0x153c2aa897f0b89))) (q (q (w 0x25fc4ae87b08aab 0x1714322855502f6 0x3240d0417b8a9e 0x191643382b28aab) (w 0x272a34ac39911c9 0x170234bc17b0bd2 0x1bd218ac3150626 0xca2366c3c3108a)) (q (w 0x20c0af43098612 0xa241ad432985f6 0xb5c4a084668dc7 0x54c262845685af) (w 0x12544a546f58356 0x52c4de84570e8a 0x1bd40d3414b8216 0x23540a583a1078a)))))))) (q (q (q (q (q (q (q (w 0x189c2db85cd0bc2 0xbec108827704ea 0x155c027837b03da 0x1a5c2f4817909f6) (w 0x153c2e582cd02f6 0x26bc17a87ae8297 0x52e3e281790296 0x1a5c30c84fb11a9)) (q (w 0x13c0a584090742 0x237c313414b82f2 0x84413a869511c6 0x172c22082f505f6) (w 0x13ec2ab854f009e 0xe640bc817b0bd2 0x172a0a5c6970296 0x954196417985f2))) (q (q (w 0xcac11e832e82f7 0x153c0a585c48657 0xcbe42b82b48297 0x1a561ac887905a9) (w 0x238234bc2ef0b8d 0xfa429c46f589c6 0x1ce61ae845c8dff 0x1f7c315814b0f9d)) (q (w 0x18ac3e7474392ae 0x1e6e22084588efb 0x1e8617a812305c5 0x1e8e15b85af0a51) (w 0x692404c0650441 0x14842ae40a7814e 0x167412048458ac6 0x219e26f846e90af)))) (q (q (q (w 0x21f61508983132d 0x1d5245ac44108e5 0x188a467c06500be 0x15bc2e548d589d2) (w 0x13402782e491bf 0x239620585a491c7 0x2212474c2570321 0x151a475c5930b2a)) (q (w 0x14842ad490f8b5a 0x24fe2b485ca9233 0xb8c47182750425 0x2506095847305ca) (w 0x3ec0af801f058d 0x255e07f82c69297 0x147238ac7290e29 0x1934387495d8972))) (q (q (w 0x1c3e03e88f68c9b 0x153e239854f05c9 0x23de0f6810b05c9 0x562384c7290e11) (w 0x1162394c15d003a 0x158c2e549698042 0xb14183817a92df 0x3fc162417b858e)) (q (w 0x265610582e09307 0x180a18bc167062d 0xdfc3dd49a7896a 0x10c2ae49af8f8a) (w 0x270e07f8458937b 0x270a4e5c5bd058d 0x18fc00149cd8882 0x274626c84748c7f))))) (q (q (q (q (w 0xd0a4eac20f05c9 0x8fc19643438692 0x27660f182c693af 0xd24310827905c1) (w 0x9d417249db8bb6 0x18323f6c2a10fda 0x15121abc35710ee 0xe5c1df49dd8a3e)) (q (w 0x261e4c382c693bf 0x27860f6833105cd 0x57a4f1c2890eb1 0x1ae435b49e58a22) (w 0xdfc28f85468d6f 0x24f63f6893c8d73 0x247a4f3c0a10825 0x79a4edc2a113b6))) (q (q (w 0x12c17049e986da 0x1c4e398871293d7 0x1822398c4b508ad 0x48c42d49ed8b9e) (w 0xd1431149ef8542 0x79a4f8c9590482 0x2a24f9c02304ae 0xc4c06940a98822)) (q (w 0xc4e17689ee81a7 0x21f2439c13510e5 0xbcc43f487d85de 0x27be31685c890ff) (w 0xa31ec63d0005 0x18ec00146358c6a 0x18ee34282388007 0xc1211cc6870471)))) (q (q (q (w 0x1b4c1e143058d56 0x1a1e36a83c28d0b 0xf0a355c6d90785 0x1b741e146d38db6) (w 0x120e37784828787 0xc122d9c72d0b65 0x1d1424143058e8a 0x198e38086628907)) (q (w 0x1a1231dc7330c75 0x1cd431a46858e66 0x8e639a82388c6b 0x1aea343c7350d0d) (w 0x1cbc36046bb8e5e 0xe39180028d83 0x19a2355c7230d55 0x1bdc35e46698dee))) (q (q (w 0x1b0e37b86c28d7b 0x1b4a31ec6f70c79 0x1ab433546d38dee 0x194e35686528cd7) (w 0x1e8a348c6ad0d21 0x224c15946ad8392 0xdbc00546d58392 0xa6c14c869c8db3)) (q (w 0x261c00f81e68db7 0x1c1c36a46dd858e 0x1aa416846d5913e 0x96c2ff46ef8e96) (w 0x16dc380c58d0def 0x115c22e872387d2 0xb12396c4b51046 0x16e42f18987065a)))))) (q (q (q (q (q (w 0x178e1a182e2865b 0x10f4397c3810c6d 0x17ea399c46508d2 0x111400547018e02) (w 0x1c023a2c8410e6b 0x14a23d1c45507d2 0xaca449c6990e12 0x42c23948a99152)) (q (w 0xb0e01382c293eb 0x188a4fbc2590b19 0x43431b49f98bb6 0x22be26588ae93f7) (w 0x5224fec5b708e5 0x7cc4ee49ff81be 0x280e15183169403 0xa94224812f01a9))) (q (q (w 0x1962502c0f102ca 0xb4208dc11b0006 0x140232cc10d053e 0x16c41684a078996) (w 0x195e00186569413 0xde2503c499140d 0x41422b4a0b8056 0x151a507c4c1141b)) (q (w 0xe441dd4a1183e6 0x28561f685fe9427 0x21b250bc38d0ff1 0x41c22b4a19897a) (w 0x287606c863c9437 0x287e0468079017d 0x21c24fdc11113f5 0x20a44094871826a)))) (q (q (q (w 0x28862208a0c9027 0x11d2451c1351145 0x174c2f74a2389e6 0x289e06b8458944b) (w 0x108436fc6850dbd 0x28ae1c9846e9453 0xd8c516c63f0d7d 0x27e2518c019145f)) (q (w 0x4dc4704a338696 0xf3c4b985ea946b 0x195c07449738af6 0xe601c854681d3) (w 0x195e133826313b9 0xfee1fd83ff0a85 0x1f8201cc0370071 0x105c36b47e189ea))) (q (q (w 0xf5c1ed852c93bb 0xcd42eb860a8a5b 0x28e61988354946f 0x181a51dc065075d) (w 0x28f6268850507f2 0xd5251fc57d0bd9 0x15c4d54a41866a 0x290e00b821e9357)) (q (w 0x1202522c2490be1 0x13d451a4a478882 0x2926083800a946b 0x292e330867f0441) (w 0x29360a489a50445 0x1b82527c5a71479 0xf5404584210ca6 0x11641f384c487ab))))) (q (q (q (q (w 0x194e09a800a8843 0x1b86369871b0b01 0x51a528c415077d 0x1a2a529c5010fd2) (w 0xec252ac283050a 0x290237ec5050dfa 0x20a43054a578d6e 0x1944b54a598d5e)) (q (w 0x297647c822094b7 0x7bc19b8a5f86b2 0xe5409c847294c3 0x299635b835494c7) (w 0xd52448c8910a0d 0x299e2eb8a5994b2 0xd5251bca371109 0x522534c65f0d66))) (q (q (w 0x1ffc4094a6b935a 0x29b62db84549027 0xb521b0c3610759 0xff42a349a39346) (w 0x29be0f9851f1402 0xde2515c4411455 0x29c622b845907ce 0x251a003c00701ea)) (q (w 0x21f40f348f391e6 0xd62539c2ef12e2 0xd741d64a7594d6 0x1984083898908b2) (w 0x4d41bd81470016 0x1c238846f0216 0x12543214a778882 0x2492321c45508b2)))) (q (q (q (w 0x29ee3ba8a798942 0x22ce22b88b308b1 0x254253ec6a90e2d 0x256c1aa4a7f8942) (w 0x134426586d292b7 0x29861418a609503 0x1b5a400c80105a9 0x1d2a541c4d10996)) (q (w 0x18e433c4a8594ca 0x190e2208642950f 0x26863ff88291341 0x2a2606b8495111d) (w 0x22ca4fac37b13e9 0x1d2c3064a8b820e 0x51c3328597151b 0x11cc360810b0e42))) (q (q (w 0x1b421c5c37b0716 0x105c1c5896d14ca 0x2194280438b8dfa 0x2c4848a8a8d83) (w 0x152c09c83990b82 0x1c238846f0aee 0xbbc15084410b96 0x219609b885a8a97)) (q (w 0x1e92437c62910dd 0x854032854b8a96 0x26964d281469213 0x29dc2a54a658442) (w 0x25ac172454b842a 0x297c35981ed0cbe 0x24242a54a8b86b2 0x246c4e084588a97))))))) (q (q (q (q (q (q (w 0x153c09c800b020e 0x11042e580070aee 0x1943d282ef0542 0x41c48d4909842a) (w 0x153c09c800b1382 0xbbc2e585770c86 0x110400387af0542 0x152c2638909042a)) (q (w 0x153e03287ba8a97 0x2682484c7bb14ee 0xbc32d838b03e6 0xdd406b800b0292) (w 0x13b427983cb1166 0xd7427a87df0672 0x1c2638a610c86 0x152c3dd854f0882))) (q (q (w 0x1074283438b9212 0x153e25085008a97 0x1412321c5b9058d 0x26860a489098fd2) (w 0x4d4530c39d08e5 0x2a3e1c683ca94ef 0x2a462e7833914fd 0x2a4e35787ff05a1)) (q (w 0xe4c51586150abd 0x2a5e2208832952b 0x2a66216836b0781 0xd6a4bbc97706b5) (w 0x13cc2374a9b9086 0xd9c5474a9d871a 0x11644708473091e 0xa9407a812f01aa)))) (q (q (q (w 0x228c00540d58882 0x3562208a9701aa 0x204a247c06d077d 0x9e410848138672) (w 0x266254fc55d0ab2 0x1e454c49998cbe 0xefc44e84369533 0x35606a838a9543)) (q (w 0x297a1c5c0f508b1 0xb0c1624aa383e6 0x2a9613d85a28587 0xeea50aca1510dd) (w 0xdae03c836b085a 0x2a553c4890bcd 0x212c3034aa98892 0x173c303484b8a02))) (q (q (w 0xbbc4ed8a729557 0x35606a87c494e7 0xb12556c3471329 0x2ac60828aaf92ea) (w 0x2d2559c62f0b91 0x9644cb4ab58136 0x176c4ed8a730bfa 0x16922fec2ef0c52)) (q (w 0x15ec2934a73880a 0xfa41bc452786be 0xfee1fd8504956f 0x2ae619b81f7059d) (w 0x27ec55dc1f905a5 0x2af634586890c7a 0xfe61fc83f50a85 0x1c7c2cc43fb87f6))))) (q (q (q (q (w 0x2b06143835a957f 0x156a561c4eb08dd 0x1d0e30285590e86 0x1534562c40b0745) (w 0x2b2625483ca958f 0x107c2824acb8966 0x1f407e815e959b 0x2b4631585c8959f)) (q (w 0xe92569c0ef02b1 0x144422e4ad58812 0x2b6625a845c95af 0x270a56dc52f0e01) (w 0x252e4a580210b7e 0x26f2563cac70c3d 0xdfc48949bd8082 0xb94020815a95bb))) (q (q (w 0x2b86250879295bf 0x1192571c5a908c9 0x11c242fc50110be 0x16a44924ae58256) (w 0x2ba603a815e95cf 0x22c609588b108e5 0xe8a575c0710015 0x2bb623984710812)) (q (w 0x4840ae4aef8892 0x2bce03481b115e3 0x79a57ac49510bd 0x57a57bc02b0a66) (w 0x27a257cc159007e 0x25242f849e986de 0xb1c4c381e69293 0x243e48787e295f7)))) (q (q (q (w 0x52e2ac814b0ab5 0x14da57ec3470f41 0x2a57fc5630a42 0x2c0e0968b018266) (w 0x2112582c9e908b9 0x27ac4cd4b07841e 0x24ec28049eb8542 0x158c290814a9277)) (q (w 0x43c089863e9613 0x1b5c1e187331617 0x11a442a85428e67 0x2c3e42a8546961b) (w 0x1152588c3930771 0xdb422a4b138882 0x2c5e09c88b4962b 0x217a58cc51f0a51))) (q (q (w 0x125c2648b1b8876 0x2c7e522835a963b 0x1702590c11508cd 0xa422b4b238a42) (w 0xa944e04b2588aa 0x2052593c2cb058a 0x1172594c4cf0672 0x1562595c10306de)) (q (w 0x209a596c59b071e 0x13943124b2f8882 0x2cce12c81e49663 0xef259ac36d08b1) (w 0x13043004b378726 0x2cee325870c9673 0x11ca59ec56f0b89 0x237259fc4710812)))))) (q (q (q (q (q (w 0xbe416248dd8362 0xad433781769683 0x2d0e25e888e8cdf 0x27e25a2c4c1111d) (w 0x15a42e24b478c52 0x115c1f384589693 0x108621084569697 0xd525a6c4f108e1)) (q (w 0xa241ac4b4f9526 0x21d62e7887496a3 0x18225a9c9890759 0x158c2e24b558672) (w 0x2d6631585c496af 0x11ba5adc1b50a35 0x1342384b5d8882 0xfa42c64b5f88de))) (q (q (w 0x2d8e2208b5e96c3 0x11d420184470795 0x12c1df889d08e6 0x12c239489d8082) (w 0x2d9e2c381e496cb 0x2c825b4ca73077d 0x1ff603283ad0ffa 0x14625b5c64b0565)) (q (w 0x139c28a4b6d835e 0x2b6429785c496df 0x1840a34b719046 0x187c552862296e7) (w 0x1c5c35488ec96eb 0x2de617d85c896ef 0xad25bdc4cf10e9 0x110450c4b7d852e)))) (q (q (q (w 0x2e0607c889896ff 0x115a5c1c5b70bfd 0x2d7a248c4910916 0x138c4384b858b6e) (w 0x2e1e1b6845c90e3 0x163a5c4c44508ad 0x111459a4b8b84ba 0x2e3e2738516971b)) (q (w 0x17ea433c44110cd 0xf7c1f184550b6e 0x2e4e0d9851c9723 0x12e625c81af0a2d) (w 0x2e5614b833905a1 0x13a45ad4b97822a 0x2e662238b5e96b7 0x2e425cdc56b0b95))) (q (q (w 0xbe42e44b9187c2 0x2a363548a8c973b 0x15725cfc4490901 0x15a41c98a9f113a) (w 0x20ee2ba883a913b 0xee2324c1f30c91 0xe8c2374ba186da 0x2e9607f888e9747)) (q (w 0x11c25d3c36d1625 0x3f40ad4ba9888e 0x2eb609588e09757 0x16ec29d8b330a6d) (w 0x2ebe0778b8c9667 0x2b7a5d8c07102b9 0xd2c1744adf824e 0x2ed631485c89767))))) (q (q (q (q (w 0x5625dbc4b508a9 0xa40ad4bb98366 0x10c4584bbb8042 0x15bc30948b18082) (w 0x2efe041815c977b 0xb4a5e0c0790775 0xd145014bc39036 0x11c41ce8aa8868b)) (q (w 0x9cc2d24a0388ea 0xf6c23d83c29553 0x2f1e01581e4978b 0x150c2a3826903f5) (w 0x279e21389e683f7 0xa841778105058d 0x111407a86409793 0x155606385549797))) (q (q (w 0xf2a187c30f02dd 0x26c25e6c4250856 0x206c1684bcf8686 0x2f463fd87ff022a) (w 0x17ec12d83070481 0x13043c04bd38bfe 0x18fc5e24bd581c2 0x17bc15a85ed002e)) (q (w 0x1b6c15a4bd78566 0x2b0e2238ac28db7 0x68244bc121112d 0x4ac23a430f861e) (w 0x21b6259886c97b3 0x168a125c24b0be1 0xaca13ec27d0822 0x92e401889f0496)))) (q (q (q (w 0xdfc35c885508d1 0x2f7654287ee97b7 0x17225efca690285 0xa2453a4be185de) (w 0x82c48c4a7580be 0x21ae43584649233 0x26725f1c5bf058d 0x110459a4be583c2)) (q (w 0x2fa6351860897cf 0x15c42e54beb8672 0x173c267860697db 0x2fc6250850697df) (w 0x15725f9c40b0741 0xf025fac209072e 0xf8c29b4bf787c6 0x2fee17985ca97f3))) (q (q (w 0x17125fec2f513dd 0xdfc4b04bff8c5a 0x227c1594c01899e 0x35c39c4c038d42) (w 0x3016201851c8e73 0x24ca603c3d1094d 0x302651e83f50b52 0x289a18bc2a7062d)) (q (w 0x47c5cf4a2786ba 0x2e2e1f78b8a973f 0x2d324f5c2ef13d5 0x176c1964b4d8882) (w 0x2bbe0048aee865b 0xa4a50ac5db1429 0x1a148c2910476 0x18a450a4007888a))))))))) (q (q (q (q (q (q (q (q (w 0x25ce1e889728527 0x287250ac51f1271 0x208444a4a1d81be 0x1d8a44ac4c1020a) (w 0x16323a6c8cf0e9a 0xa5c5b543ef87de 0x9ac543821c8b1b 0x195e50081f30cae)) (q (w 0x6401c80c30c79 0x1ffc15b852b05a6 0x19ec33c889f0e0e 0x7cc0e4851f052e) (w 0xea41ec83628033 0x1c3429585290026 0x1af400c821f0b1a 0x147c0f985470d16))) (q (q (w 0x4e0e482970cae 0x662ec843f0b65 0xf6436b86bb06c5 0xe400c8a2e8073) (w 0xea41ec82490026 0x1634386852b0a52 0x87c01a821d14de 0x6628f81f30a8e)) (q (w 0x87a01cc1cf056d 0x180a10ec1f500ae 0x1fec5e143a987d2 0x203c59043d98ffe) (w 0x10f40878466887f 0x1f9c2a2458d86fe 0xac29983788b67 0x150e1bf85428a67)))) (q (q (q (w 0x4540a245d98a3e 0x1aee08784648caf 0xb4a3f3c37f08cd 0x115a407c6b914fa) (w 0x6ac0b74a019112 0xb4a0b7c1a70352 0x742517c117053e 0x3ec57441d1848a)) (q (w 0x2a1e0858bda94df 0x189a574c60f0b81 0x4740054b6b8b3a 0x9fe2c8827e9787) (w 0x1eea42bc8570ac1 0x301428c4c0b883e 0x30363148914980b 0x29a356c7070d59))) (q (q (w 0x2a4c1a940a7869a 0x303e19c82971527 0x3046025804f08e9 0x304e01f804308e9) (w 0x181a5e0c36f1781 0x68260ac5d509a6 0x1b141c44c17836a 0x134c26a88848d8b)) (q (w 0x10bc21483ca9833 0x30762dd845a9837 0x307e28283d10a01 0x2fea610c4171109) (w 0x164c3eb4c238ae2 0x309e1b783bc984b 0x7f631e867703f9 0x301c355c6ab0de5))))) (q (q (q (q (w 0x165c31b87208de7 0x1f8c49983fd0702 0x301e2b58bfa8e43 0x157a614c2f5127d) (w 0x24fc523839305be 0x18c43274a478ad2 0x18fc1e1406780ce 0xd6c1998a548c9f)) (q (w 0xdf41d54c2b86aa 0x16bc2a243ab882e 0x24da616c8ad05a6 0x7dc2ca833f17d2) (w 0x11240988470867f 0x63c0ca819097d3 0xea61f383a8832b 0xeea1f3c1c9056d))) (q (q (w 0x2d2c592801d07c2 0x16e42fd4c2f86ce 0x97412d81909863 0x1a1437884a484bb) (w 0x8ec11f8326894b 0x1bc617589708d0b 0x30ce104839d0ab9 0x30d626684c90dad)) (q (w 0x27622cbc2670b2d 0x117261bc0fb05da 0xeea61cc36f01fa 0x30ee1b7845d003a) (w 0x30f614b811505a1 0x2e8a61fc1f3126d 0x11a2620cb630882 0x18fc3624c43822a)))) (q (q (q (w 0xba41bd89a88d8b 0xb4c2d88b209353 0x14e45e38536988b 0x2341bb802c978f) (w 0x31260258210988f 0x2a625c12b02b9 0x11a2014c0290192 0x255a064c4cf1652)) (q (w 0x2c82626c2a105da 0x11045924a099412 0xcdc4424c4f896a 0x20a43f887e298a3) (w 0xdfc4874c538ff6 0x23561a588d4921f 0x88a62ac8fb0445 0x8a41094c5780ca))) (q (q (w 0x13c5b242298082 0x1fec456890e96cb 0x316602783a2921f 0x30f262dc2f50b91) (w 0x1bbc3064c5d917a 0x45419c8b291036 0x18f433b4c5f899e 0x150448b467783f6)) (q (w 0x133c59480c91036 0x150608a833918be 0x115a630c49711d5 0xde422a4c638b7e) (w 0x16b42a14c65964a 0x1d1c37387130fc6 0x13122a1c4cf17de 0x2fbe22a845901f2)))))) (q (q (q (q (q (w 0x22a2360c6c106b5 0x29ac1ad4c678392 0x205440d86ee98d3 0x205608a86ef90ea) (w 0x300c61f4c6b8672 0xaca601c1c9052e 0xce45514c6d8392 0x31be02483a29547)) (q (w 0x310a55ec0db1579 0xa641594c43899e 0x31ce14e82ce98e3 0x31d626885930c0d) (w 0xdfc21d84d308c5 0x1c6631d871898ef 0x88a63cc63d14a9 0x108a0e2c1c5050a))) (q (q (w 0x4b430844238dbe 0x141a308c4450552 0xf5e20d83b107ae 0x18da36fc0650761) (w 0x1bd263dc68903e2 0xcc6224c7d826e 0x1a2a622c115006a 0x57a63fc33b066a)) (q (w 0x40c4504c818042 0x225e03488969907 0x243a2a2c5a70a89 0x12742a54c8583e6) (w 0x321e08c86368a97 0x39e318865501cd 0xd4c49b82170565 0x85e35b86a90c96)))) (q (q (q (w 0x5120f5c1eb0469 0x2aaa32ac0570226 0x322626a846307fa 0x87c111826303fd) (w 0x322e01d821e83ff 0x74610f81d10441 0xae2646c1c90571 0xc4c3d74c8f839a)) (q (w 0x3246107855c8627 0xae2521c0111485 0x26c0284c938382 0xb3c180872a80a3) (w 0xd601a8c8a859f 0x119c01b8031043d 0x9ac2cc4035806a 0x1cae2c281e48603))) (q (q (w 0x1a2a167c29d059d 0x16d430f4c8b866e 0x29418781a6992b 0x16ac15940a58242) (w 0xd345b54c978bde 0x6ac0d8874e96d7 0x326e085885a9933 0x90202ac055028d)) (q (w 0x6440c5809102ce 0xf240b74167863a 0x76c378416f8b46 0xd1c1a082408317) (w 0x7ee28f81fa8de3 0x17fa64ec2550c05 0xd344ba4c9f923e 0x328e0e682b29943))))) (q (q (q (q (w 0x165e304859706a5 0x156a5dcc1231771 0xd245e94ca591ca 0x14f45c5802c994f) (w 0x32a613e81a48a7b 0x2672423c629108d 0x25641a24cab83ae 0x2c3c59043458482)) (q (w 0x32b608a8142961f 0x20f2657c5850481 0x163a41ec06f0242 0x30d2658c53907d2) (w 0xf8c5c94cb38c6e 0x51a65ac7010bf6 0x168431349999332 0x32e61518240996f))) (q (q (w 0x32ee3e78ad10fbd 0xef41e084010749 0x32fe2c8855e997b 0x189a660cb0b0785) (w 0x193a661c1a704fa 0x1cec0a14cc58702 0x3326471800a998f 0xba238cc7190b01)) (q (w 0x14c5284ccb868e 0x29ae535835494a3 0x1e825b6c4e916d9 0xe1432747a18696) (w 0xdec65f4ccd870e 0xccc19b869c997f 0x322e1998c8a999f 0x33462ce834d1361)))) (q (q (q (w 0x2d2669c31d0bfd 0x22b400c4cd5835a 0x19f633e822299af 0x1c34382868319ad) (w 0xa5c28f81c90a52 0xb3e3ff82ce8a53 0x1884382c40f13f1 0x2fcc54f49f98bb6)) (q (w 0x26ce35489b297e7 0x14ea0a2c73b0289 0x1572395c5370e56 0x32942ae4cd78096) (w 0x336639d82b8994b 0x90249ac3691269 0x1c2458c4317862e 0x337643b899e99b7))) (q (q (w 0x14e266fc00503c9 0x32fa670cbc7049e 0xdfc3244ce383da 0x1dac62d87ae8c93) (w 0x339e21380b699cb 0x224e2bc88930565 0x28ca4d8c5a31361 0x10945b74ce9898e)) (q (w 0x2dc138828e96df 0x48c0ae4271817e 0x17c5264ceb85ea 0x19ec3728034949b) (w 0x32be2ef8cae806b 0x18042c286f1062d 0x160c26185fa862f 0x33b63698c7e8987))))))) (q (q (q (q (q (q (w 0x2682677c057028d 0x334418e4cf180ca 0xf8c3804cf38bfe 0x17fc657860299eb) (w 0x27e44d84603863a 0x32be18383269363 0x332a67accf50bf5 0x1946344ccb8416)) (q (w 0x161464e899c98d3 0x33de2ce8918993b 0x254a67cc1c10565 0x166c4064cdd99ba) (w 0x8a6136822899f7 0x29a61bc2a1186d 0x25d41a240a789ee 0x29600480a4868b))) (q (q (w 0xb1200cc1c90031 0xc8c08284c118c6 0x2961e480a498c7 0x1f7a18bc31d062d) (w 0x18b45a44cfd8bfa 0x195e032865699ff 0x1f3c680c6490fad 0x336e66d86989a07)) (q (w 0x196a2a3ca7d0a8d 0x33741aa48bf917e 0x2c3c2d7895e99bb 0x17c4cc45af822a) (w 0x13dc1a68cb69333 0x32de03a8156961f 0x1d0a673c0a119cd 0x341629085630b36)))) (q (q (q (w 0x51a683c6dd02b5 0x1ffc3fd865f188a 0x2ae2622c6af0d66 0x2a3619c8595151a) (w 0x1462424c8490a0d 0x2e3a684c4ab09ba 0x16f41714b8f884a 0x34361cb800a9a17)) (q (w 0x164417483310c19 0x42c2ae855f0b7a 0x20a4499846506f6 0x522687c4cf0ff6) (w 0x1940e48cd999b2 0x181c51e890c9a23 0x1c0c3a58c1f0fe2 0x7244da490d8b52))) (q (q (w 0x20440a149b580ca 0x43c66382b69023 0x28f43934cc78536 0x1c0c64982b70b56) (w 0x196c332889f1052 0x18ca15bc1c90cba 0xae419a889f14aa 0x195402d863d19ba)) (q (w 0x331c26782b70292 0x43c40842b78392 0xadc3e84633887a 0x50a15bc53f0fbe) (w 0x73c36d46558fea 0x1e4236dcc8f0572 0x1ab215bc629056e 0xadc3cf46ad913e))))) (q (q (q (q (w 0x34443dd42b78b8a 0x31fc1aa47f58fa2 0x28f65ff87ce9023 0x15a43fa42b7856e) (w 0xade15b879f0f22 0x1daa647c5dd0e01 0x9c58242b7856e 0x14dc39582590bee)) (q (w 0x1cae1b689010b8a 0x33b2582c5630a42 0x33c43068c1f082e 0x196c41484cf182a) (w 0x1940a486650e06 0xbfc141888499db 0x1e04120849918d2 0x105c24a8603193a))) (q (q (w 0x33a46788501183e 0x33b44bf87df19ee 0x199444f87031926 0x1ebc03281490cba) (w 0x158c29085e90f76 0x28f45828b090b22 0x145a15bc2b70ac6 0xadc3c842ff8852)) (q (w 0x19c215bc76b0f3e 0x1b4028460381e6 0x19c610783970266 0x11723f4c7e90285) (w 0xddc4e28b05804e 0x176c37b882498d3 0x207e198881e8def 0x1b12604cc090a09)))) (q (q (q (w 0x2840d343fd87fa 0xd8e1b1852a9927 0x14ae29085651201 0x2840d384030179) (w 0x33b61378240993b 0x243215bcc07056d 0x33c626784650876 0x227c3fd881b0569)) (q (w 0x206e0a1865d0cb6 0x158215bc2b70f5d 0x7aa689ca730802 0x13bc1e541eb8476) (w 0x14840ee89c49a2b 0x157c40589a89a2f 0x1fc430383310b22 0x1fec2678d0f0b52))) (q (q (w 0xf7c1bc46079052 0xf64671886a9353 0x9141ad43d99886 0x227c5be4ce38572) (w 0x34666568d0f8cba 0x130467942b7856e 0x1fec41483d899e7 0x50a1ecc4cf022a)) (q (w 0xadc3cf4d0f9a1e 0x346e2b582fc856f 0x334a15bc2b70ed5 0x1c8c4114cd38982) (w 0x1c8e260889908ba 0x331268ec3730795 0xec61d883af06be 0xe0602c83810fed)))))) (q (q (q (q (q (w 0x3054457833b0e41 0x133c20b87330876 0x19402b83fc8e43 0xff60a3846910d6) (w 0xe02399c11319dd 0x301c3d743818226 0x180c36c845c90d7 0x264626789908db3)) (q (w 0x301e3168b570e59 0x331615b80d70f9e 0x38c1fe86651219 0x119421d882901b6) (w 0x22643b887fb099e 0x35c29f84650872 0xff63fd84cf01c2 0x218c1eb87210a09))) (q (q (w 0x2042367c4cf0d9e 0x1ad434081ff0382 0x18d433a863d0d9e 0x14fc3dd80e301b6) (w 0x4fc08988290ff6 0x1b620ffc3fd0f22 0x38406b878117aa 0x7fc2b48607041e)) (q (w 0xe5c1b7873483ff 0x15a41df83c108ae 0x125420a87bb07fb 0x1404282805312f2) (w 0x1be432d80d7028e 0x2a303c1ff099e 0x842dd8445137a 0x15a41fe845708ba)))) (q (q (q (w 0x332c2df889887fb 0x1e043ac81ad02ce 0x125420a83fd1816 0x181c08585010a0a) (w 0x38406b81ff0df2 0x21ac15b87af099e 0xce462e41ff998a 0x22da0ffc1ff0c0f)) (q (w 0xce45ca8b290d46 0xcd452a46a3899e 0x1e7a36cc35b06aa 0x110c68e41ff83fe) (w 0x22de2ed8cf28e43 0x1e020ffc1ff0fbd 0x24240a3490d81c2 0x166c27b8c0c9213))) (q (q (w 0x18a445b890c981b 0x322a0ffc2b703fe 0x7fc3cf42b7943a 0x59e0d68166916f) (w 0x307c2828a0713b9 0x7b465f8932921b 0x20a447687f10c1a 0xce426787ff0ff6)) (q (w 0x22de45b876a8fe3 0xa5c19c87f111dd 0x23b64f187908fe3 0xf2a499c09b016d) (w 0xae24eec3df080a 0x2eda39cc6d50e72 0x2e442db8cbf86f2 0x54c2b1851d196a))))) (q (q (q (q (w 0x12d43168cff01fa 0x32d660389ef17fe 0x31b2434c86918d9 0x336c6364cc5852e) (w 0x336e07280389997 0x12bc677c44308a9 0xf9c072801899e7 0x1a9444f867f0e2a)) (q (w 0x50a68fc2970d42 0x45434fc0e10d3e 0x38440d4d21852e 0x34962df82e09a47) (w 0x69a231c5ad08c5 0x27c64e819f11fa 0x327622185c091fb 0xf9a2c1c5830795))) (q (q (w 0x1c34341864b1486 0xa5c0e485291632 0x7b4543452983e6 0x30c2543c2e105c6) (w 0x224e17482951126 0x193635c864d1309 0x203a58cc0e119b1 0x1dbc3df8297022a)) (q (w 0x30043b347b38f66 0x1f563d587b70faa 0x50c65183331579 0x1aa4332864b187a) (w 0x11a43fb86ed00ba 0x203e1bf8115052e 0x1a7a3e4c7c9075d 0x16b42a3469f852e)))) (q (q (q (w 0x16c42a3c95f05a6 0xfa422e45af8b5e 0x1c062ed88250e02 0x30fa4afcb3b0571) (w 0x7cc35c487990f2 0x11a447b86b8957b 0x23de1bf87fb115a 0x300625a8b25197d)) (q (w 0x7cc2d7c1150b5d 0x7cc1bf85ae9863 0x8341cd8560997f 0x109428a4d278b3e) (w 0x34ae06381089a53 0x30f2215c42b0a29 0x72458c432f865e 0x171460685769633))) (q (q (w 0x16dc6004b7996f2 0x30f62db8bb69803 0x34b64d385ff156e 0x88a697c2bf020e) (w 0x34ba698c9e30e9a 0x2e446004d33896a 0x2dc269ac4b519ea 0x14bc61e4b71896a)) (q (w 0x2ffc25a89a70bfe 0x269e3258cc48a5f 0xdec5044c3d8e2e 0x196c2af87ff0ff6) (w 0x4544d1814703da 0x106c24f85069413 0x34e614183589a6f 0x115c0ab844515d5)))))))) (q (q (q (q (q (q (q (w 0x2bae61c882b1872 0x2baa69dc51f07f5 0x34e269ec0f90982 0x9441474d398676) (w 0x29b653685fe851f 0x129a69fc1231279 0x16c58544a78d56 0x27fe02d89fe8d57)) (q (w 0x30226a0c05b11ad 0x1e7a604c8290ff6 0xa141ad43138626 0x15962b283c09a87) (w 0x351621684270795 0x34f63c081ab1a79 0xf0a114c22905d1 0x34f43dd4d478836))) (q (q (w 0x321e08b8c869a7b 0x1ae43438269157d 0x36c31f45d98bb2 0x15cc48046b981c6) (w 0xf8c1ef85369203 0xdfc4b64abf8866 0x2606221898092db 0x35261e080430771)) (q (w 0x2aea5b7cb6f0795 0x322c344863d190e 0x1741b04abb8666 0x352e071863c86c3) (w 0x3536089838708d1 0x19da21ec43d0d75 0x2fd233bc37f0b1a 0xb222b6c5bb0ada)))) (q (q (q (w 0x18f235dc60113ee 0x39a4dbca1d136e 0x14d416440c38186 0x2af661e8abc8a6b) (w 0x1e643df83391805 0x1ede3dc87b70f0e 0x1eec3c88d0312fd 0x1eba5fac5e90b8a)) (q (w 0x2fd62bb8bf50c26 0x1d7c3cc8cbf0f05 0x15dc455475f8f3a 0x1e0e5fa82cd05fa) (w 0x81c3ca8a8d101d 0x117c3c7878d0eba 0x1ecc3ea475d852e 0x1e3616681f30c92))) (q (q (w 0x1f6c3b481150d45 0x1d923aec75d0f1a 0x1d743e6878b197e 0x1d7c5fa87830f6e) (w 0x22b433b475d97ea 0x17437c86778ff6 0xdfc489850500b2 0x2f540f688928ebf)) (q (w 0x147c0e4864d0696 0x1fdc08587d10fea 0x1dac674806506fe 0x1f5c3c888ab05fa) (w 0x23ba3b2cbf50aee 0x42c449478398a6 0x2f540f687f70662 0x72432684cf0f06))))) (q (q (q (q (w 0x1f443ef87f50a3e 0x1ebc3b5806506fe 0x28f23c6c7910fae 0x1d943c6878f8aee) (w 0x7123aec75d17ea 0xcd463f8a5511f6 0x36c07187830c7a 0x7d43ef87f5099e)) (q (w 0x1e443e880650c9a 0x1d745fa876b0c52 0x1fda3aec78f0fae 0x1d960898057070e) (w 0x21823aec75d0f75 0x2c2c1e1843b0932 0x1d743cf478381be 0x12d469a8b928ebb))) (q (q (w 0x1d742bb8bfe8f1b 0x1e3e08a80c88ebb 0x196c3c087830291 0x1fdc47b84170836) (w 0x33f23c1c37f1226 0xdfc61887af099e 0x1e643c187d08f33 0x1ebc17782a118c6)) (q (w 0x1f3c1bf8c3100ca 0x15dc3c881790ed6 0x105c51b47838eba 0x1e0e3c187d68f33) (w 0x4542a08b2915c5 0xcd44424541899e 0x1e0e3c187ba8f3b 0x1d744f78d330e59)))) (q (q (q (w 0x1d763c1862d0f06 0x19f6031867d0a09 0x1e0e14b83390c89 0x33c23d9c3391299) (w 0x51c32d86650ff6 0xa2420f867c8f6f 0x1c9c2ea8a368cfb 0x31fc14c86448fab)) (q (w 0x1f523edc28514aa 0x1f5635b88291a72 0x1c0c37c835f06fa 0x133c28286fd1226) (w 0x1c0c3ea86f88dfb 0x281c14187988fab 0x88c0e28d370a0a 0x1ad4414892110c6))) (q (q (w 0x20423ccc6af0d66 0x106c3ea8a070da6 0x1bf626786fd082e 0x72c36747d59a86) (w 0x1ad43cc87fb1052 0x72e03284cf0d5e 0x4543d587750faa 0x17fa367c065021e)) (q (w 0x334448f82931376 0x22dc3ef85db181a 0x2de44df47998eba 0x1e7c35686b08fab) (w 0x1e444f1835b0fa2 0x54c0aa800b1266 0xfbc06b80ef01fa 0x1bdc67a87010af2)))))) (q (q (q (q (q (w 0x176c2e48b9d104a 0x3e439143ef8faa 0x1e641f787de8d5b 0x225435688b687df) (w 0x1c060e487828d5b 0x1c8e3e8879f0f5e 0x1e423ccc7b30a09 0x1d7445b8c5b0e46)) (q (w 0x1b3c3db472387de 0x1b3e3b587bb00ca 0x2e742e482ef0f22 0x1ab41f7853f0e46) (w 0x282a1f7c7cf0eba 0x2d042df89c31696 0x255a356c0ff0596 0x210422e85bf15ee))) (q (q (w 0x3fc35683210bf2 0x82c44489228d5b 0xbbc15089eb05c2 0x1b3c3ef4723916e) (w 0x1e5419c87848f67 0x2ce41f486ba8fab 0x283c22e85b70b7e 0x1aee26081050646)) (q (w 0xcc439187b30fa9 0x1eda391c75d0a7e 0x1ecc3ca8785022a 0x1efa3c2c76b12f2) (w 0x1b3e3c287870d9e 0x1f443c081cb0df9 0x2a2c3db8285021e 0x1e444bf876b00ca)))) (q (q (q (w 0x1b3c15082ef0f76 0x17a445b86bb0e46 0x72e314875d0a7e 0x1ab617c86ad02f1) (w 0x56403ac0751785 0x6c457988db02be 0xbd43f887ae8d9f 0x19f43ac86cf0b86)) (q (w 0x1e7c26787d10392 0x56233ec5e912fe 0x19f43c846fd85ea 0x1f3c0e586ad0eba) (w 0x22da0e5c7bb07de 0x27bc6038d33196a 0x72e0e5875d0c5a 0x202c17386170b8d))) (q (q (w 0x19f608389d887df 0x2eaa356cc5905cd 0x14c44fb472380fa 0x276c4cb886f0526) (w 0x15a42ac45318d2e 0x1d7617c879e8d2f 0x39a3c2c1ef18f5 0x39e31b86d70936)) (q (w 0x23c418281c10f09 0x5cc1aa86af0c8a 0x1e9c07280dd052e 0x18ac3ef89530b9e) (w 0x1e043ee87cf052e 0x5ce17d87910eba 0x170c182cb590f9d 0x137425485168f2b))))) (q (q (q (q (w 0xbfe27382fe8f67 0x5cc19c87950fbd 0x22a0b9c2f50f5e 0xfdc231408b87ba) (w 0xf2421a43dd87f2 0x2c5467a43f9878e 0x110c25585dd07f2 0x12ac28c81b50a2a)) (q (w 0x118e02782e887f3 0x1944c282630445 0x95c5e342638392 0x10041e544ab8a72) (w 0x1ede26c83f88f2b 0x2a3dfc4b11301 0x50a3f8c1390262 0x16ba008c1470022))) (q (q (w 0x31522d7c1f9070e 0x4431f47f5850a 0x1acc3ff865f0cb2 0xcc327480b8d5e) (w 0x133400881470a96 0x197c431865905aa 0x1acc35a87ff17a2 0x45458e83550d5e)) (q (w 0x14842b185588a97 0x204603e8bc2901f 0x2be440880750ea9 0x2d2a03ac15f02b2) (w 0x272c4e248118b7e 0x125c1e1482583c6 0x224e2b1853a90df 0x225648789e118a5)))) (q (q (q (w 0x149c3f3847d0bb1 0xfdc38387fb115a 0x51c3e4865d0cb6 0x11f61bf851f0fee) (w 0x35c49e48ef8216 0x23de0a381490216 0x1f9a197c297065d 0x196c44f87fb106e)) (q (w 0x1f9e07081430cba 0x191247dc0d50f11 0x248e14b890f8392 0x253614b81f311e1) (w 0x12e24bcc6291361 0xf6c2524981885e 0x135e36684d69377 0x214446446cd8b26))) (q (q (w 0x232620083a290a3 0x11724e5ca8118fd 0x2d6447249d9896e 0x276e2b188450ab6) (w 0x278631584b716d9 0x42428e817f1a59 0x27de25a872d1a6a 0x2882505c4a90a31)) (q (w 0xa5c5a74a21896e 0x156413c85a4947b 0x15a454f4a8b8aba 0x61e0488186951b) (w 0x2f82571c56f1239 0x2e6a473c2a111ce 0x15c448e4b4185ee 0x95612a88e896db))))))) (q (q (q (q (q (q (w 0x29627381b30149 0x2d7a474c4df16bd 0x16a42334b7989b2 0x2e4e2f08c9c88cf) (w 0x2d4e0328b530cc1 0xee45d5cbf91239 0x2fd607e845897a3 0x18d25fcc0690015)) (q (w 0x1b4499463581b6 0x2d2c2998458980f 0x31b2606c2cb0a67 0x273e44f8803139e) (w 0x30f644f8803192d 0x1cb262ac5a70bdd 0x2b6c2e2472d96e2 0x117441185b707d2))) (q (q (w 0x16433b482388ae 0xdf43fb467780ba 0x12742834adb899a 0x1944844c598836) (w 0x31ee5b1800a9213 0x7cc4dc4c9789e6 0x2c1264ec1151373 0xdb45994b058056)) (q (w 0x2fc20380b499a3 0x30f661e86fa880f 0x454496873b028d 0x33466688b34925b) (w 0x1b8a674c4ed1751 0x151a0c1c41f0306 0x2c122a3c1f306fe 0x279607e801f13ca)))) (q (q (q (w 0x17aa143c2871915 0x192c3fd874108ce 0x105c3634cf18d26 0x22fc0a34cf5899a) (w 0x152267ec05903f2 0x2a4c2d6871504ce 0x2ae419b82d70d4a 0x17c20fbc11503ee)) (q (w 0x4bc32942d78e82 0xac01384588b5b 0x102468e46538882 0x11045018473090a) (w 0x1564207846e9527 0x102c20784749a07 0x335e66b8a9e9a5b 0x261603289a51309))) (q (q (w 0xae24d2cacb1609 0x11141c54acb81c2 0x34ce50e8c2a8717 0x1a3c08980550515) (w 0x99434582390c7a 0x64202ac35b06aa 0xd920c4c1890612 0x13645d44239879e)) (q (w 0xd9629088928613 0x2fd2347c4ed1a39 0x12c422b489386de 0x2cd42dd853a9753) (w 0x27625fac36d0ade 0x3d422b49d981f2 0x15941d24d4f888a 0x254a03ec00500fa))))) (q (q (q (q (w 0x18222b2c29701c2 0x20a4073887507fe 0x1abc00b80dd006e 0x19144a98b4f0946) (w 0xa5c47887a706aa 0x39e19c85650b9e 0x2c9422c85111901 0x115c01087349903)) (q (w 0x12dc4ec8af902be 0x14cc4ab4d518372 0x57c00583b7019e 0x270c288815915f2) (w 0x2bdc56b43b788ae 0x2c4c3895715f2 0xede1db85bf088a 0xedc4f28be31901))) (q (q (w 0xf141e484c4876f 0x27962b78ba092af 0x11d256bc06314bd 0x301428a814f0802) (w 0x18ac67d414f89be 0x206625988189743 0x172a640c5dd0795 0x32542b04cfb8eba)) (q (w 0x354e2ba85c4992b 0x34526aacb490395 0x1c2a68acb4713f2 0x2a3c239470b90c6) (w 0x11045bf88e109da 0x16b45014d57826e 0x42c1bd87c88b5b 0x356622088e108de)))) (q (q (q (w 0x131c48489f51225 0x1408449099ab2 0x35660f988fe93eb 0x16ce35487130b65) (w 0x1cb44fb80f31a55 0x1bd63168c4f0dea 0x22fa389c29d0f09 0x16c44d5811103e2)) (q (w 0x1d2c2d987468f0b 0x133c40a45b38c12 0x205645387ee8e8f 0x17023b9c1710ee5) (w 0x31c0658471091a 0x2a4c06785c0891b 0x123422b84590912 0x141a453c5210882))) (q (q (w 0x2e641d147e98fd2 0x4dc23b43a39586 0x17402c863688ef 0x26ae6548626917f) (w 0x1014200880d0ff1 0x1f963f2888493ef 0x2cd41b685bb15c5 0x24c649882d09527)) (q (w 0x2b8e1e484d91881 0x2dfc1b68a8f0771 0x2d6e2188b5a9733 0x30ca034c0691265) (w 0xb92619c5210ace 0x25a2654c2a90262 0x241c470496981fa 0x110453b490796c6)))))) (q (q (q (q (q (w 0x9a6134868a9ab7 0x124a345c00913e9 0x2432014c4550052 0x26c05d49f59506) (w 0x2dd62f08b749507 0x188c5e9827b1229 0x241c4474bd38bb6 0x2d426aec441164a)) (q (w 0x6dc04c4b518672 0x169204cc0b9017a 0x159c6554d5f84f6 0xbec3b64cab8a42) (w 0xed41b24d618f26 0x15bc115822f0aba 0xf6c369422f8a42 0x17b42f784d518fe))) (q (q (w 0x1d0460a8aab0c12 0x173c349864b1052 0x18d60718634982b 0x30221eec3f507b9) (w 0x94467643f5899e 0x10b46034251860e 0x301e1cb8c90860f 0x2412604c44b1199)) (q (w 0xb7c32049058896 0xba216fc2a1058a 0x9ee105891904f6 0x11142e089591949) (w 0x8f411f85210542 0x246407a82de9233 0x11142e083150616 0xb2216fc2a10a42)))) (q (q (q (w 0x14e412d830b81ea 0x1484105824103c2 0x357a105c2df0542 0x33417485c10c3a) (w 0x157420582a1018e 0x2466290820b0ab6 0x78429c825b0591 0x256649a8c8084b7)) (q (w 0x17044ac8aa71401 0x9ec09880d10742 0x246412d824119ee 0x82c2ae855b0816) (w 0xa84290800905be 0x78c4e2800a81a3 0x156c10781e38016 0x14ea105c0d10a42))) (q (q (w 0x17040f0825b08a2 0xba4472861d0686 0x83c2ae804d04f6 0x344150852103c6) (w 0xe7464840d18416 0x9ee22389448417 0x305a16fc8f918ad 0x1d6230ec16909ba)) (q (w 0x24663c888f98dc6 0x1692068c56301a1 0xf2a4a2c5e70792 0x27524acc59b1726) (w 0x4040054127824e 0x278c11049c581e2 0x10a405c42218e9a 0x347429b474d8142))))) (q (q (q (q (w 0x238a553c5871403 0x83c17a856307de 0x1a2a1f7c00b009a 0x16fc4088455097e) (w 0xd0c2c38afe9023 0x34468e881105d2 0x2c02683cb041e 0x2d9c1b243ef87de)) (q (w 0x158c2908d1d1402 0x2d9e3158be091c7 0x7925c9c4b30795 0xf4c4424c1780fa) (w 0xd6c1aa85f104ca 0x13e2640cb1f144a 0x18da27cc3c5078e 0x3082648c9ff0e66))) (q (q (w 0x307c2808505092e 0x1fbc1358aaa9843 0x2aae0d98cea84d7 0xce41a98843128d) (w 0x159e2b38d1686a7 0x10aa045c24d0115 0x18b45b8424d8966 0x14be316852e8857)) (q (w 0x2de2412c1071049 0x18b43964447888e 0x210e2728ba08e5b 0x14c24fbc4f113ed) (w 0x40c62345318c52 0x2de61cc8d0296e3 0x276a00cc2970031 0xdf467a49db8a42)))) (q (q (q (w 0x29361448a4c9743 0x331a4ccc2891331 0xf443794c4781b6 0x1bce0888cfc87a3) (w 0x62233bc0650ced 0x275a12ecb8b04ba 0x11ec2f749d78476 0x45442f4cc78ba2)) (q (w 0x33d6094800a99db 0x148422e83ed1239 0xc1e049830699ef 0x2d525afc4e116bd) (w 0x2e2267ec339150a 0x205c28c4b8981e6 0x205e31684bb180a 0x34d4396817f0a5d))) (q (q (w 0x14341fc83cb084a 0x5fe3168b91102e 0x18b40bf81af0a39 0x307429d417f8976) (w 0xebc11c83ac8977 0x14365ce879e8473 0x146a40bc4dd1415 0xf8428d49f793ee)) (q (w 0x206428d4a0b8a32 0x17c53248198a3a 0xf9c0718018983b 0x1c5433f86a1113e) (w 0xf9e16980198d4a 0x8e2681c13313a9 0x18ac46a4a2d945a 0x2d6e3158b5a91ab)))))))))) (q (q (q (q (q (q (w 0x124a68bc4b71655 0x2c52249c169095a 0x2a7a256c4430952 0xfd269ac5bb0ac6) (w 0x357e32d86650e06 0x2aea6b1c3a1153d 0x5a44d54ab99572 0x13bc31141698bc2)) (q (w 0x7c5f149ab8bc2 0x2ec255dc0ff12d2 0xa841724bb18252 0x1fae03287ea9acb) (w 0x1aae0a186ab0291 0x359e142857d12ed 0x123a6b4c4cf04d5 0x15a4588448f872e))) (q (q (w 0x35ae2678c6a9623 0x311214ec29d169d 0x27241684c45822a 0x31aa4e4c7ff0ff6) (w 0xdd422e4d6d898e 0x25760d7895c9adf 0x29c2563c5c3158d 0x2d426b8c441120e)) (q (w 0x1e6a5a8c74b0d6e 0x295c3a54d73803a 0x28fa51bca37110a 0x34e252bc2851536) (w 0x21dc6b44a9b90ee 0x218c1fa4d699a72 0x1fd21fac6af0d6a 0x2a145bd41c38386)))) (q (q (q (w 0xf8c60b4d758672 0x2bfc48e8bd104b2 0x2d445bd4bd186ca 0x48c0d586fc96a3) (w 0x305e19c83548dfb 0xdf620b837d1225 0x10ec4304a37946e 0x13f43e44d778992)) (q (w 0x2c2c31f88bf0702 0x175423d87269af3 0x3de07b8cb68e4f 0x32de2508c810a0d) (w 0x127427f83d30bd5 0x13fe19b863a87a7 0x31ba2f5c3c916e9 0x23a41e5463b881a))) (q (q (w 0x17843114447888e 0x2dd6176893c91d3 0x29c2276c4ed0795 0xa740b147358e6a) (w 0xf0c26b866b022a 0x21d423f87a70946 0x1abc3ff88290cb2 0x2a0b1c33906aa)) (q (w 0x12cc6b7447f94c2 0xcb6196879e8cd7 0x1c4a0a6c14d1295 0x1c4578429f853e) (w 0x2bec076800a8e27 0x2076081881c9297 0xf9a418c1031061 0x7e44b043e783e6))))) (q (q (q (q (w 0xa5c00c8c3e92c3 0x217c2d4893a8033 0x2144565493b899e 0xf9e14b83e690a3) (w 0x124a578cb8f0795 0x4bc470449389ba 0x13ac0b5888a98df 0x12cc43d416b8bc2)) (q (w 0x21ee097882e8bc3 0x2502593cb270f35 0x2c1548b9f0892 0x4ac5d88bbf0e52) (w 0x2e7e25b87809283 0xb9a433c38d10cd 0x2a5d8c041007e 0x307c2534bbf803a))) (q (q (w 0x318624e8c60894f 0x158c2908cb106c9 0x2bfa6bdc1e51963 0x14ac1b682c119ee) (w 0x298267bc96f0ac6 0x2f1a66bc39d19ae 0xf2a6bec5a50476 0xfb457f4905920a)) (q (w 0x1484634892906ee 0x35fe00589298ac6 0x1efc0d4868b0921 0x2c1c024804d07de) (w 0x184c49482190016 0x183c30b861501a2 0x34142b185210296 0xfbe27d8b570c5e)))) (q (q (q (w 0x35fe29082191afd 0x14026c0c58f178d 0x31a40054c3d987a 0x2f1c2f985f70432) (w 0x11045bc85a50476 0x34461185c50416 0x1f1210cc5210ac6 0x360e06883ef116e)) (q (w 0x184c6c1884f0431 0xfbc2b185210296 0x112459142198f5e 0x148410589c10552) (w 0x18b43db420b8ac6 0x96432981e487df 0x11260688aff06ca 0x1ede22483770fe1))) (q (q (w 0x347413d83090c5d 0x11245ab896f05b2 0xe643a1855b0f6e 0x9ee29085630ab2) (w 0x8ec4fe860f11c9 0x148429c8bc70416 0x82e5ab80d10ac6 0xfa416ccce90795)) (q (w 0x1edc13d8d2d0416 0x35fa105c7af0892 0x8f44728945160e 0x18b46c0827b8476) (w 0x2d5c06885630a42 0x1f0445b862e8893 0xfa61f484488f6f 0x18b41f4827b178d)))))) (q (q (q (q (q (w 0x184c5ab85210f6e 0x17b213dc0d10ac6 0x1df413d43e98b56 0x24a40f2427b96ae) (w 0xd940688aff04b2 0x22dc31687c08893 0x8f42f38d7e8efb 0xe841e283c91b02)) (q (w 0xdb42b180d10a42 0x15643a1820f0892 0x1df4224827b0ab6 0x158c290861316ae) (w 0x136c47440d181a2 0x86410580d0841f 0x121c59140d18f5e 0x308c068420b8bca))) (q (q (w 0x255423440d18f5e 0x36c3978d788433 0x10f4648427b81c6 0x110446c8a708893) (w 0x2eec07e879a890f 0x24fc0688a61090e 0x179609284878882 0x354207fc0ff076d)) (q (w 0xfa415a43b781f2 0x4145828afa87d3 0xa841778bc9096e 0xa841778d028e5f) (w 0x33fc5fe86f48f6f 0x22dc3e2862d17c2 0x1ecc57848b797fa 0x1ac448c8431036a)))) (q (q (q (w 0x115c06b82b9113e 0x192c56548d990da 0x12dc4a387810e82 0x10c448c48e5892a) (w 0x7444f83c10d62 0xdbc3c0845d1596 0x1114603800b1a2e 0x1f7c47288d90b76)) (q (w 0x15a46148b590ed6 0x1c9c29684a491b3 0x1d0464481c5128e 0x1fec414867f0e12) (w 0x129634986990c96 0xd413181c50d39 0x11741ae86d50cf6 0xae406b80e301b6))) (q (q (w 0x7243ef84a518e2 0x11043e28b190872 0x227c39c403580ca 0x275446d41c58392) (w 0x16fc17a81231772 0x1dac46a803484c7 0x16dc27d853f04c6 0x2394131876a806b)) (q (w 0x12cc1e588430fbe 0xd60e48443006a 0x1b8c131c6cf0eb1 0x273a252c2f50f22) (w 0x1292296c1c5092a 0x12963c8852d0d62 0x2ec05f809b010d 0xde40da83df07d6))))) (q (q (q (q (w 0x34c44728455164a 0x1dac33d8c570502 0x1e443dd87d10392 0x2c644f08780810f) (w 0x2ee3dd879100ca 0xd405d80870fbd 0x2364252876b0f76 0x1e4445b87dd0392)) (q (w 0x2e7a01ac7d10f3e 0xd444f81c51596 0x22dc3ee84a50ed6 0x1e443e8879f0392) (w 0x7b44f18a64806b 0x269408582e10e9a 0x24f40bd86dd13e6 0x1944eb828f1236))) (q (q (w 0x2c3b5887d020e 0x17242e587b701fe 0xa844f7872f000e 0xd4177893f0f76) (w 0x1ebc43580d10f22 0x252c07d8d3e806b 0xa84177876b024e 0x16a453c80e8810f)) (q (w 0x199442f80110286 0x1be43fd843d0e06 0x1f7452980570a02 0x3a61a489948177) (w 0x2f7a093cab10f01 0xcc41a1898701ae 0x32da147c2a11936 0x200c35a83498e06)))) (q (w 0x19743318665094b 0x133449f87bb08da 0x1f7458e84a10176 0x271455740bb8f9e) (w 0xa3c4f580bb0f02 0xa8464d80e9055e 0x1f3c2fe80d505de 0x74c0870f22))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(3,125357748822163),(8,153933305790469),(9,886396201694690895436865437737),(12,31133566376633007601950745),(20,75566055071195379098886278),(26,15503990838),(28,11363649242107861958661),(40,7305658333200229924999),(42,6491064345886810945728174293663748),(51,21762140573662811898560516),(52,7674566194725924208775),(58,6789122479188066500624),(62,4645201700444790253693602452676741),(67,8523422683386315341848),(69,1207024624592855044),(76,4219246330294658315468693994274948),(82,1013423726082072711),(83,1148531716178313370),(84,131401304367238),(93,41875367658496044929858168858742038550),(97,1033125767164584837124),(100,4685909891719534927894),(104,15504023606),(105,100067639189659),(106,8412530502476195242009),(115,572025875844210717),(116,77077544423138536325554344),(123,5903665252851260727429),(127,77682081106389356502122649),(141,3173083187703512612868),(147,828761849185288220),(162,1391626030229389320),(165,1071984270166999137),(166,6789217054780443140229),(167,77379554481079565893968025),(177,314474552452475720147772071961),(179,9335043388883103547537),(180,77077507502626042832748701),(181,631415919036265033522105000068),(183,39715351877986009869311786612503494798),(185,9482761462708102701152),(188,15570739353),(189,76169374120719644240347284),(191,16980385949),(193,436899746289098769),(195,56825896815999337094086801),(196,623988277361513036796581281932),(197,1031427681043259561),(202,8228238752157111845004),(225,24741763153925),(226,1878121997670981673),(229,1139536063473451095),(232,732948758531360015135107252228),(239,828761848849604741),(241,8560320698772861632646),(245,4706083583113257596556229586518148),(251,31133049903827740552192025),(253,886453927976558133305177079814),(254,30829305680793252013326340),(255,76473081297118850762317849),(257,1040433780048076967),(259,9371909852130196578344),(261,8523427207879213932722),(263,1153061707440677054),(267,15975159621249495613481),(268,3579091739247999762454),(269,26389956968456),(270,10920936384940078211079),(272,10921373295134076379174),(276,69520245214845787398389897),(279,8523427196881815806089),(284,99143871148959455724503044),(293,15385147558008279416877),(294,1153045214564819145),(296,12819341489),(298,8117346605888185802900),(301,70126147164347284642439316),(302,76171071383303461140668564),(305,12349284368),(308,1819515276245696551),(309,1720444885033271343),(312,62870489056614781230874760),(317,8296488481604608407238466456461333),(318,16040902799),(319,7010555477762455486575),(323,1819488887765344273),(328,11879645328),(329,140204712763580),(334,34088820334614),(335,2029371555881054167044),(344,27807249431208058754859020),(347,19042610998952845753098246),(353,846777897163571333),(359,15237452002731508555814),(363,237502901092444),(364,118211326083222),(365,572025878663118940),(367,11843138484485361008665),(383,1013430876330262673),(384,1648386740299874367),(385,155039394127890),(386,17114660960),(387,7564070381717485133959),(388,123709756727446),(389,846776247694688403),(391,549711270947254737214635131022),(393,140198000640052),(394,124258908332187),(395,76473782494107423305220253),(398,139100905914525),(404,905316444572688532),(405,138551150149788),(406,9408969982263881269300),(407,3210012722242485690388),(415,4686022490505305563183),(417,140200551833772),(418,1148517422460141725),(420,1069695053701911157744329146397),(423,76774980719648480066453646),(425,572025878327255088),(427,572017632124321840),(432,12101519016052702519301),(433,881511234689263238130413371396),(434,127008962543780),(437,923348437818286213),(446,3579091736498683846664),(448,423386198627786759),(453,13154820243),(465,77077507502626044510847176),(468,1153060606586691772),(469,12101501009351378804804),(472,54500396573407023767544348508111831044),(475,123707407442073),(481,224306412503116),(488,4575211414528773963804),(489,114860939934234693262360653),(490,24483625863555102978187268),(491,12987985061900783788040),(492,1022608598670229528097451335705),(494,13209409044479287631951),(499,31133566345106709893292054),(500,14020912673431214268436),(503,139103322202327),(506,1445725305884565583),(508,1153060607929073883),(509,13209454080476299665487),(510,1040452474161930388),(515,7637744768020833730696),(528,9298167939327006572692),(529,3542180230654153293840),(533,139103590686868),(542,1540282755445891091),(543,10367462027677024051225),(547,1013428127752880263),(548,983027764680769056538171252761),(561,7342659925882862485639),(563,1540298698364862486),(565,572025878663102551),(566,1261048030589820950),(571,999917328870719671),(574,2555893126203498307718970454753288),(575,8523364151432485945476),(576,1040449725517078678),(577,124826092304153396034289690),(579,8523364137139036143670),(582,8338914727846705537171),(583,8560329696077853892743),(584,14698111124),(585,1126023616599310493),(594,1069709564390414883594078634013),(595,871547267936407506831356313628),(597,71335183677961894102368397),(598,125909182669001),(604,1013431975909367965),(605,8560320695475333529748),(609,9445872513899338244253),(619,3542202753600629358668),(630,122609976590540),(636,1144037465621446861),(639,1751934893556162604),(646,17181122612),(659,13134644785966536564809),(660,3984960646211910934569),(661,127008962584740),(662,1878069770868662313),(663,139103590686908),(664,1148557005549920437),(665,1049454175321366676),(666,71637304308265030409142420),(670,623991905946860888497117528197),(672,4685936918815998140441),(673,38388006954235494054682697),(674,1612356293946564646),(675,31133049917338539434254358),(677,37782510923154717495468049),(679,1585335794821480477),(682,999887088206897294),(690,279253417023741977),(691,127008962322565),(694,1040447525889581191),(705,1139541013222342862),(710,12618036865012607426579),(715,945896818533013499996260646974),(726,127008492937348),(727,463918594066161671),(729,38387896273771049448300582),(748,7261414630130764430353781572075593),(752,123708817088660),(753,9408668240540568223894),(754,1040449723771854902),(757,1153061707776245979),(769,16979828883),(771,572004985123282969),(776,12282208403),(777,15570755737),(782,8302021207809422663822),(792,213856219611140),(793,423386195406520339),(794,1769943792292634630),(795,218254266122244),(796,1860020734655873062),(797,126457260597391),(798,222652312633348),(799,224851335888900),(800,7748447747163028619411),(801,1130504673687797908),(802,34088417640484),(803,1927609366165757972),(804,38387195238940657974698025),(805,3547445),(806,255046176679795866753950859272),(807,3320765255821304053764),(809,14429757573),(810,3468379737509561810964),(811,84628017435285879810891796),(812,1396149973036507155),(815,3449113),(817,3514649),(818,3547417),(820,3318043),(821,123708816654469),(822,3416349),(823,3394439627832545198100),(824,1040442027123286151),(827,1022569605905532875518377140233),(830,1031425481885761669),(831,3481897),(833,3547433),(834,103915929854108),(835,216060075294796),(836,217707194990636),(837,810733705035423879),(838,224854020571180),(839,1031446924644434117),(840,3350833),(842,279253416688271382),(843,1071983720075436230),(847,247727118509875222),(849,4685909891718528278550),(852,3547447),(853,15090697708021584437268),(854,569514685130579030131716055190),(859,3547457),(860,1842001386330562566),(861,139103523217565),(862,3318085),(864,53332622934064),(865,3318087),(866,30830486416546749686530052),(867,3579091736498750930966),(869,3449161),(870,314470321470442572765213671500),(871,12349284497),(873,222657145061452),(874,1878056574514536489),(875,217709342736460),(876,222122824687657),(877,11363649242107593523206),(878,68915560935102388437680265),(879,12101424440460393652249),(880,4021840617514677665836),(881,21475172369),(883,3449175),(885,3514711),(887,38388006882169101574660118),(888,12819292332),(889,3800358072196891090951),(890,76472970819351033937297560),(891,1153061709319733421),(894,100615851286676),(895,8560320698774472663204),(896,572012681704677417),(898,9445881522748531531966),(899,3416421),(900,3481957),(901,2924897),(903,7416419867934143488133),(905,905324690909896839),(906,3481959),(908,4021840609816753848364),(912,125908243038405),(913,905324690440110213),(916,828750302635278469),(917,76473118411324069504254120),(918,16980385940),(920,139103322128532),(921,1261055727171215367),(922,1026930676136460420),(925,2531609),(929,1148548762434330850),(930,990891434092576900),(931,38388006895679900456771609),(942,12416393268),(943,17115798362060730315556576779221401625),(946,3800452665380647936007),(953,86321931657268),(958,77682819003190395255586912),(961,69822679785508),(962,373829008393183239),(966,9445872501804441862297),(967,4685909891719534927897),(970,119860794851527),(971,101708449873944),(972,572010485298888759),(973,14430011540),(974,38386715538020300621201452),(976,140200014921881),(977,77380587633867778487451858),(979,69827377725495),(985,123709756670112),(991,17114554525),(996,2951807853050911178760),(1002,1144014372185038888),(1005,14905541197850340565028),(1008,1135029716073300092),(1009,12618036868861838114889),(1010,56826586148181901351099326660969087020),(1011,31133049917337438513209366),(1012,3579082725447514112020),(1013,29319919527911915526496276),(1014,828762948898250902),(1015,1720444885033271358),(1016,118209782145156),(1017,110511187443849),(1018,24741763383304),(1019,3468379737509561810952),(1020,1148536116574019782),(1021,3383639),(1022,215426352508498191853126230041),(1023,3383607),(1024,1265545583842869270),(1025,3416445),(1026,3121505),(1027,4612235513113774637133),(1028,10920801280799883444249),(1029,123624508144544569790480390),(1030,1153061708313116883),(1031,130857387729094),(1032,7564047874715941011591),(1033,1860056471401062422),(1034,572025878461530160),(1035,140752589643936),(1036,140752589553824),(1037,3468379728163712974868),(1038,10537312390),(1039,828762946816958515),(1040,16846127252),(1041,140754468700308),(1042,1044961019980849285),(1043,140202162667673),(1044,3383679),(1045,10268893316),(1046,38386863152508585411797014),(1047,1013428127551529110),(1048,115462211084421),(1049,115462211281029),(1050,1387137825643929625),(1051,1387154318519672857),(1052,140204713017564),(1053,13490364585),(1054,1013411082570768519),(1055,1612349146651205702),(1056,120960373399705),(1057,1148544913673707727),(1058,127008962560166),(1059,140204712886460),(1060,170980568432720),(1061,4686022494356415168604),(1062,210562987049040),(1063,17114833128),(1064,38388006895661207014055961),(1065,17114521750),(1066,2941271),(1067,77077544414117043620905126),(1068,1148519072331514006),(1069,1148519072331612310),(1070,8707894651363880632489),(1072,3579091739247999860806),(1073,3514721),(1074,1148536114828992690),(1075,123709488226505),(1076,3726521555206640369705),(1077,15503532086),(1078,123709152665801),(1079,15053106167432971141196),(1080,123709488177287),(1081,140202162593927),(1082,1720444885033271351),(1083,3137857),(1084,11843273600171703181353),(1085,1013428127551529107),(1087,13490380969),(1088,3514653),(1089,10268876852),(1090,3320765255823988736044),(1091,103366442524819),(1092,12147925126),(1093,968384434159108228),(1094,828762948696719423),(1095,14765711508),(1096,3579082725450735730696),(1097,115462211051653),(1098,8377090783556487747636559100960841),(1099,707149264069992583),(1100,139102315061396),(1101,14832746653),(1102,8523413693780588937384),(1103,3416373),(1104,125908846542981),(1105,118211594494087),(1106,112713432014995),(1107,8523427206779433541764),(1108,29140413972516),(1109,140204712984760),(1110,3383655),(1111,1720444883154198590),(1112,7932928714642126086279),(1113,119860861976724),(1114,14430027926),(1116,118207768879236),(1117,10478313637148706897932),(1118,2547774),(1119,1787969185918369801),(1120,37783433305389451108917273),(1121,1148555359906676919),(1122,4612235508163019161636),(1123,4612235508163019046932),(1124,1035942826683719814),(1125,15570755765),(1126,1017935026519163058),(1127,900799093062967305),(1128,112713432014996),(1129,37783433305389451108974621),(1130,140204511600823),(1131,1261037034399662085),(1133,10268876934),(1134,905307647808536721),(1135,15369576632),(1136,14899929238),(1137,571997517196726894896272965764),(1139,9335070436322948079797),(1141,38387490413869084560539692),(1142,11275468849),(1143,3062955848824034496993051420073992),(1144,69822679760934),(1145,69827377725502),(1146,828746453202690069),(1147,10331005444226245926920),(1148,21476016169),(1149,68916667739741308687400985),(1150,42207532655818064223487422742362464392),(1151,69825297047590),(1152,1031448572972048548),(1153,14161658060),(1154,8338856175002692501651),(1155,122060220309636),(1156,532377689077271964643064225800),(1157,4095636601008770613294),(1158,119696643221686665119080477),(1159,454897650782060585),(1160,1044935181189054616),(1161,3579091732649990471688),(1162,1153061709319880926),(1163,38387896201690914952200230),(1164,21476212880),(1165,100617461989524),(1166,9298203974172413624516),(1167,139100905971886),(1168,3449129),(1169,454897650916302889),(1170,563017030140936284),(1171,563017030140919888),(1172,138553969123461),(1173,100615448477828),(1174,3209981195944441618440),(1175,1603349094557589540),(1176,767599902602380218662916603926),(1177,7674566190327542120583),(1178,9335097462319832735945),(1179,1396149973036736550),(1180,13134536697924198768681),(1181,4685909894469454905366),(1182,828762948898046100),(1183,15503794360),(1184,7933005276387560652953),(1185,7010591510958058078358),(1187,208915733127260),(1188,563009333559525456),(1190,572013781216305193),(1191,53332622934078),(1192,68727664771134),(1193,34088417640468),(1195,1135030266232430748),(1196,9408915964911574155442),(1197,68727664902206),(1198,1153045213625295005),(1199,196266382622740),(1200,255044061059598031454329839623),(1201,154489773195356),(1202,2695465),(1203,24181209932205710035435528),(1204,115458989695109),(1205,153941761531912),(1206,99135717629532080812924953),(1207,15504023736),(1208,846777897297813668),(1209,14021128846212858519629),(1210,103915996954781),(1211,68726725247024),(1212,1148557008636985518),(1213,1157550457016516708),(1214,17249067132),(1215,17248010364),(1216,1013431975707648145),(1217,846777897163571353),(1218,30528070408617471045214230),(1219,828761849185280148),(1220,3481929),(1221,2695449),(1222,1728598),(1223,34088551882790),(1224,1855552871975321687),(1225,1860056471401062438),(1227,103366375415972),(1228,279245718563242001),(1229,104465887043734),(1230,9335097462319832473764),(1231,1720444882952634419),(1232,3579091732646768836616),(1233,2287643984011888607240),(1235,1950114167680049193),(1236,1026935627428962436),(1237,140754602909886),(1238,2629913),(1239,117661166788679),(1240,9445881522747927412910),(1241,1950163645703176214),(1242,30528070408622419048865812),(1243,122414069741441198682423302),(1244,11437445226701668032534),(1245,4021822604766240948252),(1246,1044962122310688903),(1247,16980353230),(1248,108312969494662),(1249,115461875736729),(1251,139654890062048),(1252,15237402456538739040278),(1253,4685909896117984157740),(1254,118210654806169),(1255,15385147562958699012137),(1256,1013430327111630998),(1257,1878069770264682516),(1259,138551150108828),(1260,123708212748441),(1261,1040457423104884902),(1262,131406270963909),(1263,8560329696077853819015),(1264,17114603677),(1265,9664077865),(1266,125908041670854),(1267,8781650092015966797969),(1268,905331838540906661),(1269,104465887043719),(1270,1720444885033402430),(1271,16980385976),(1272,1153061707238981804),(1274,119696643221686663911120925),(1275,77380661308245835431665824),(1276,1153061709319626942),(1277,1787959290313760772),(1279,1261030437598470149),(1280,8707908163813708087502),(1281,1040453574142902404),(1282,118209647976595),(1283,1585336894333083677),(1284,589329584920166268654061821960),(1285,1153045214564819104),(1286,120960373399709),(1287,139102315258013),(1288,13208332681418425950249),(1289,7674777890300112208007),(1290,13134545706772720951337),(1291,1148536116574019785),(1292,139102315454665),(1293,120960373399685),(1294,1823973793681547270),(1295,62871559003799854209179781),(1296,123709488013469),(1297,118211393142934),(1298,208915598639163),(1299,14093426709),(1300,3320778767723590647824),(1301,127008492937417),(1302,812118891610239722694845186052),(1303,1396163716931960851),(1304,2804229396311583113222),(1305,1153061709319749815),(1306,17114521783),(1307,21103462059577025121047663335195377672),(1308,2621631),(1309,12101424440460527869977),(1310,34088551882774),(1311,1711436586065633325),(1312,21475876923),(1313,1333088032240345093),(1314,1711436584051941421),(1315,1071983719337238711),(1316,99515802730630),(1317,1265537886321950728),(1318,184667377609375761),(1319,14094897809208564785231),(1320,1044945627756765193),(1322,222105241526313),(1323,563017030408970281),(1324,69827176415294),(1325,1261090913690918937),(1326,1445681871416770568),(1327,279249567927812104),(1329,968389382095954055),(1331,69825297104955),(1332,2302014),(1333,34086538346504),(1334,1153060607593316540),(1335,6789217058628868120709),(1336,1026936177184374916),(1337,139654017458350),(1338,279245718563225617),(1339,127008023134343),(1340,563017030140936221),(1341,55011880739633654970171446),(1342,2941239),(1343,563017030140674077),(1344,1824027674583752780),(1345,7674638256168252833927),(1346,3137598),(1347,3854113441943198152676959230550089),(1348,14429167637),(1349,9371990951566763475142),(1350,69823804916398540524421254),(1351,981902929958609095),(1352,572025878662799389),(1353,1135033013870600340),(1354,77682892794679637919211686),(1355,118210990350469),(1356,1044947826981871749),(1357,210564999929897),(1358,118211594543305),(1359,70126220951332925597876358),(1360,70125962606845551457730696),(1361,4685936895723636596744),(1362,131407076245695),(1363,70126147164367627486863533),(1364,139654017433777),(1365,123707340300424),(1366,1040432681274720431),(1368,828761849185288349),(1369,139654889996472),(1370,6493974569610130817159),(1371,1067478469435760772),(1372,6287802019076571733857219320627204),(1373,828761847507263621),(1374,31133566489232894025179177),(1375,70126147164370926223081672),(1376,21475205137),(1377,140202431144134),(1378,1076486768202145926),(1379,631424986496452501952418750598),(1380,123709890871500),(1381,1387137824704405529),(1382,1585320401457192977),(1383,905324690909896837),(1384,17114603704),(1385,828750302635278483),(1386,1035950524204638342),(1387,2693503884329522348049),(1388,139103322013844),(1389,29319661214948087363190792),(1390,31133418946813199999639560),(1391,6789226075723727536263),(1392,9297915671219567656989),(1393,1035951624051941576),(1394,999917328870596761),(1395,563003286044246099),(1396,9482775003198496850098),(1397,990902429678772372),(1398,8486470663288422318214),(1399,1035946125218201747),(1401,101165338599559),(1402,8153897781426362400790),(1403,1049447026616762533),(1404,828750302635262087),(1405,68915560935102388437680260),(1406,100617260753049),(1407,129757876101316),(1408,100615448576132),(1409,12282159236),(1410,14765301893),(1412,130857387728993),(1413,1842020078028251140),(1414,33249260510085932839911446),(1415,140204511453359),(1416,1040449725382860996),(1417,14765711556),(1418,125908847050953),(1419,118210789040263),(1420,3726481016211514793992),(1421,3579091739248268337174),(1422,563003285842878486),(1423,1711543788650594349),(1424,12617964804669589348377),(1425,1126026915805282482),(1426,14765670533),(1427,7932946729592270520454),(1428,12655038445049581330454),(1429,120959769223301),(1430,9408884439714182586569),(1431,17114521753),(1432,9445881514501254799550),(1433,70126147096801536703266948),(1434,125908175888532),(1435,8560329699926145007752),(1436,1139548160517439645),(1437,2924853),(1438,17181745353),(1439,118211594543254),(1440,15503630505),(1441,139102650998932),(1442,139102650605716),(1443,140204712902846),(1444,17181761737),(1445,14094540948),(1446,140202162643094),(1447,34088551858198),(1448,38388006895679899986894865),(1449,10367398970685036765209),(1450,1720444884832075831),(1451,17181761765),(1452,17114661089),(1453,140202833682577),(1454,14899929286),(1455,1148541614467727495),(1456,130307430326444),(1457,14899929223),(1458,118211594215559),(1459,140202833535157),(1460,76775608134141813517041800),(1461,1148555359436914863),(1462,9298190461722787610793),(1463,9445746396616359248073),(1464,8449347462419258081413),(1465,1261048029516054545),(1466,824258247879999636),(1467,1616862088905768998),(1468,8560329705974398599375),(1469,14093884498192760496183),(1470,169328482099220),(1471,139102650998985),(1472,139102315061401),(1473,1153060607593439420),(1474,138003609215111),(1475,125908846977172),(1476,14765236371),(1477,16913375373),(1478,125907571474579),(1479,1013430876330598560),(1480,140754468610253),(1481,123709890969806),(1482,1396185707164639254),(1483,11437553330685045284889),(1484,76473118411319672397496521),(1485,15503655081),(1486,17181352089),(1488,436896997912944662),(1489,69521425950599287018160262),(1490,120960708944025),(1491,125908847091913),(1492,120410617389204),(1493,9298203974172413665476),(1494,122060220588185),(1495,125907571515539),(1496,855785096552194183),(1497,1148518522240155798),(1498,17114833080),(1499,139103322128580),(1500,1013411083510292628),(1501,887310291930628229),(1502,125907571761305),(1503,81923415285894),(1504,936859236700397701),(1505,84122774061188),(1506,1837528577726980174),(1508,100617461989533),(1509,99516138307731),(1510,123709689569481),(1511,9445881522748464226476),(1512,2810209715437464756429859465919059589701370009),(1513,1153061709319749852),(1514,1139532205316579349),(1515,63144577091463314241497409947485487110),(1516,999917328065290393),(1517,31133566520765789206003734),(1518,69827377741886),(1520,17181368501),(1521,950360688592978068),(1522,9335097462319832539309),(1523,125908511432852),(1524,122060220588179),(1525,1400689311288770615),(1526,15369437353),(1527,76170591758966841065111705),(1528,1585335794821365789),(1529,4848070369274782622717381442863238),(1530,125907571605652),(1531,8744801638765309755528),(1532,689131017068421252),(1533,15570755753),(1534,139103321907353),(1535,16980443361),(1536,9335183030162929844424),(1537,3800484176835083935785),(1538,1153045214430617760),(1539,8560329705973458854023),(1540,1017935026518900883),(1541,109957673000977),(1542,70427677525886399354937492),(1543,571987392802979862),(1544,122060220457095),(1545,122060220211335),(1546,11400659863432038375468),(1547,21475876919),(1548,38386900045993434027507756),(1549,123709689569425),(1550,1771072099553237975057),(1551,193520556818509),(1552,871547570167862399491385966636),(1554,126452360929359),(1555,1044945627757215877),(1557,222122824097833),(1558,124833028351988749761298454),(1559,945868635180155013),(1560,3800421130838347161625),(1561,1040457422433755271),(1562,1783478785128718412),(1563,1031424932129742981),(1564,120959769190533),(1565,990906280721301637),(1566,4612122919274463797284),(1567,11437445230550093045801),(1568,1035949974515990728),(1569,103367843486942513972305945),(1570,1445703312832929799),(1571,391842307055493139),(1572,819750800968704151),(1573,7932928714642595979400),(1574,100617461989529),(1575,139103322169477),(1576,27203708975712865310138412),(1577,124826276812127629019258942),(1578,208915598696540),(1580,1585335794821341257),(1581,17181368473),(1582,391847256133115929),(1583,4685968444013389733913),(1584,314474553005990655443782287404),(1585,139100570427549),(1586,1026941675414061256),(1587,454892702778392617),(1588,1044961022799741061),(1589,4686035996358532849689),(1590,1387164214124494889),(1591,14899929235),(1593,1396149973305188390),(1594,14093884496543895789647),(1595,12618144960200965808201),(1596,2140043011473245519876),(1597,122060220285060),(1598,15101255863),(1599,222109872152620),(1600,114859759342597482706772046),(1601,125908846616709),(1602,124825391327875845084078121),(1603,1787976884513071108),(1605,222105577119788),(1606,1387164214124421140),(1607,9445872501804106473676),(1608,119996218165268932454457362),(1609,8191286718314249896081),(1610,77380661366797578859495590),(1611,118211392716932),(1612,88520953921552),(1613,1148519072331612183),(1614,93695551441256352915464217),(1615,9445872513898734067886),(1616,1148522921024987293),(1617,1387164214124494893),(1618,9371990951566763212966),(1619,77380661434362018496241847),(1620,968375087236694163),(1621,1139537714687090857),(1622,1261055728110739476),(1623,860291444757594268),(1624,1135034115059712164),(1625,29319956398883712532529156),(1626,139103724904601),(1627,940940827135494306750597283869),(1628,99517816225964),(1629,12349063264),(1630,70126184003803232857030790),(1631,3800421132487614603289),(1632,27204041026120535947534340),(1633,77078245408419437501218966),(1634,1387164214258737193),(1635,208915598663771),(1636,7342632904285098229892),(1637,32644797613766874663034916),(1638,31133160660864922755940356),(1639,2324537475457372700676),(1640,70126147051756743531069572),(1641,1153060609606402205),(1642,6493961058811382956168),(1643,574474002033395903085571014791),(1644,238710573137821704),(1645,11363649242107862032389),(1646,572008833883742228),(1647,810742502202318983),(1648,71335183677961894102442152),(1649,1441321209106374676),(1650,17180311576),(1651,7637857358011517993096),(1652,14698602646),(1653,100616052613256),(1654,29319919527919614859599897),(1655,14765744324),(1656,93394131737687874263891990),(1657,16980336836),(1658,968358042658816132),(1659,1135034115059949749),(1660,1387137825644060713),(1661,15570509876),(1662,69827176546359),(1663,139103724904649),(1664,69517920537732897281859625),(1666,140203236565199),(1667,564556275180358766081812381844),(1668,1153060607929049248),(1669,1022421581367271574),(1670,1040442028197036164),(1671,247727118241415188),(1672,3726571094801937276948),(1673,76775312959219435050483878),(1674,1153061709319602366),(1675,123708548292741),(1676,391843407707971604),(1677,8597223171579614494872),(1678,125908712800453),(1679,93997782959210404992327709),(1680,391843407708004377),(1681,3468379728163981434902),(1682,950363987329343654),(1683,1040455772629491847),(1684,9445746397716005118153),(1685,6641530511650326749316),(1686,131406069620886),(1687,5192923325111779774718509143466133),(1689,96716094895681971345858566),(1690,69823915641898979055435910),(1691,1585320400316342301),(1692,175930383654953),(1693,13209454080476500992079),(1694,139098489159708),(1696,1261037035473543173),(1697,21475205161),(1698,119860794826897),(1699,15052980062794308763721),(1700,1044949476249731207),(1701,14942101404230292226054),(1702,12618036868861837647879),(1703,14765432979),(1705,17181515945),(1706,9445872503453910368343),(1707,139102650966199),(1708,572013783833567273),(1709,15503908999),(1710,14899970263),(1711,1265581320789745743),(1712,1135008819244761112),(1713,4706091024657542326584348369027206),(1714,828762948898177174),(1715,563005484932898857),(1716,4686035998007800225833),(1717,4686035998007800291353),(1718,8227819882752451731481),(1719,120960037585029),(1720,1026942775261200516),(1721,118210654445701),(1722,572025878663061559),(1723,436899747497435206),(1725,76170850062906974077780100),(1726,5152323846001486377415899455324328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733717,get4 s2733717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c3c880d50f9d 0x173c53c8126810f 0x1f7c15082ef0f9e 0xa3e49f81ca824f) (w 0xa3c3ee8aad024d 0x3a43ef8087099e 0x21e3e782ef0542 0x35a44038497146d)) (q (w 0x3a626785cf08d6 0x7b435a8a3905c1 0x326c23689850cc6 0x1943fa80e90fbe) (w 0x1f440e4893f0f76 0x21c3cf87cf0fba 0xa3c3c887af006a 0x2aca074c0d110d6))) (q (q (w 0xd4074876b0f42 0x344435828f0f5e 0xf0c13d86aa81d3 0x307c24b84170dae) (w 0x235c65985010a0a 0x311c093c73307ae 0x1d64367876b00ca 0x198c43186b10dc6)) (q (w 0x1a6434d889f1312 0x9ee3ee87910566 0x72449f85058f76 0xa5414787910fa2) (w 0x21c3cf87cf01d2 0x34443587af006a 0x1dac26387ea81d3 0x35c09b848711c2)))) (q (q (q (w 0x169c49c835d0f36 0x1c2407487c50bde 0x1e7c32587410d32 0x21ac3c887af010e) (w 0x3443e880350f9e 0xa3e3f8847e826f 0xa3c5928495026d 0xa542df82a918da)) (q (w 0x21c3cf80e90f8a 0x21ac3c887af006a 0x18ba09bc0d10fa2 0x1f1409b85c910ca) (w 0x1ebc01a87dd01d2 0x4dc49f87ba826f 0x180c592828e826f 0x19458c87810982))) (q (q (w 0x1eec22085e50ed6 0x1e443e88137127e 0x1ebc01a80870f3e 0x3a43e280d110d6) (w 0x121420783ca81d3 0xe4c5158a47185e 0x296a09bc441164a 0x1f742968b3f0cba)) (q (w 0x2c643c084c11136 0x2c9409b87bb00ca 0x1e0209bc4410fa2 0x29c403280f31632) (w 0x1fc414784810f76 0x4de3e88441026e 0x197436486fb024d 0x72462380650a5a))))) (q (q (q (q (w 0x1844338800a824f 0x301a147c6b11232 0x2e2422b800b0b76 0x273c15c849501ae) (w 0x2c643c0828f113e 0x2a147c7910392 0x230433887810c22 0xd6c52a85d30532)) (q (w 0x18f43ac852d0d62 0xa3c02d805700be 0x49c3dd81c9188e 0x125467740578f22) (w 0x105421683cb0a0e 0xf043ac86fb071e 0x14c02f852d077a 0xa3e09387bb0ad2))) (q (q (w 0x2cac2dd8b2d1135 0xa3c58c87811062 0x2d24317805706de 0x1e4409387bb0ad2) (w 0x1f140ff87dd0f9e 0x3a417a876b026e 0x1f443c880870f3e 0xd43d7886b01a2)) (q (w 0x15e0328908806b 0x1202043c0d50f3d 0x6c467540d18b76 0xf5c54040e98102) (w 0x226c59241279842 0x9e40208b68826f 0xd41668845151a 0x12141e5428f8a42)))) (q (q (q (w 0x17c144821a881f 0x153c2668cb6885b 0xc2e152830a8903 0x1e4243c06d0015) (w 0x117408382fc8bcb 0x91402a45fd9872 0x55c07b8bf880ab 0xe642798b5c8ce3)) (q (w 0x11fe45c847e8cf7 0x1a7622080ef01fa 0x35ba393c13714e1 0xd6a397c3cb1136) (w 0x198c35782b300aa 0x1a8435387ff113e 0x17ba02ac0e301b6 0x119c34685ed178a))) (q (q (w 0x91426688030ff6 0x86c3fb865d0cb6 0xcc01d8147125a 0xccc02a82d303fa) (w 0xa5c08a8c5d066e 0x8543ee80e301b6 0xabc0ff853f006a 0x64c0c74033827a)) (q (w 0xee25f80950322 0xd408a80331a1d 0x200c35a8b1e8067 0x34da02ac65d0cc6) (w 0x1b5c2bf85f1100a 0x36402a8147117e 0xccc14e40558942 0xcc5a0879e831f)))))) (q (q (q (q (q (w 0x6465e181588067 0x16b20c9c9dd077d 0xbec3b5421b89ea 0x46400b863c848b) (w 0xacc15a8ca31916 0x192c49b82d3145e 0x2e6a2d6c2970d52 0x20a45aa4245848a)) (q (w 0x177c1558b228d4f 0x2d5c69782fc8bbf 0x33fc25a872d13de 0x1ce601a82cd0c5a) (w 0x1f7a3a6c4e90a31 0x2cc23dbc0350672 0x282c1e547f18b36 0x83c3f884e90366))) (q (q (w 0x1edc3e783310c56 0xa5c10b420f8ed6 0xa0c4348580842f 0x1b4c485871b046e) (w 0x182423d83db07fe 0x341a11bc5ed10ea 0xa0e2df8a0301f6 0x6ee0dd89e306a1)) (q (w 0x331444f86b10e9a 0xd4601a862b0fa2 0x1d043a58237128d 0x8de14b85cf042e) (w 0x2b242cd84011929 0x7b4274851b1416 0x1ffc35881bb126e 0x1f446628693113e)))) (q (q (q (w 0x8dc3ef862b06a2 0xd41078cb50fba 0x2d5c3b587cf0a7e 0x14fc11b87df0c56) (w 0x1f3c65a87dd006a 0x9143c8876b041e 0x83e67a8a028377 0xbe40bc80ff1739)) (q (w 0x1dac3e781bb0f3e 0x3bc23f40ff848a 0x6ee220888f164a 0x2f421a8cb270f3d) (w 0xdb4290856902f2 0xab238dcd0508ff 0x161c66f474d847a 0xd9448e8d6302f2))) (q (q (w 0x14842b18d0515fe 0x1f7a3dbc035059a 0x47c5014805965e 0x83e30a8929041e) (w 0x288a418c2ad1645 0xe661cc885f824a 0xab44ac83c711c5 0x19ec1e5423d847a)) (q (w 0x3474246800a90cb 0x223c6348cd716f2 0xd416684411626 0x21a62b18521048a) (w 0x25d2435c4431751 0x166c393487d961e 0x16f62de85bf0e86 0x3382034c1b100d1))))) (q (q (q (q (w 0x5e405f827104a6 0x158c5848bf30102 0x91401a82cd0a42 0xce411b425381fe) (w 0x1a412987d0846f 0x12aa034c76b0362 0x158c29081791716 0x17a403487d1048a)) (q (w 0x1d344ac40698ed6 0x17143178d7b04a7 0x91401a82cd02f2 0x2c242b1852109f6) (w 0x792138c00901fe 0x17a413844ab82f2 0x167465c8ae884e3 0x158c12284aa8e4f))) (q (q (w 0xf142b18521154e 0x1bfc1b244ab878e 0xb345f982710956 0x14843b58245006a) (w 0x9c607f8b090ac6 0x6a2255c9bd13bd 0x1f7c0b684ef0c2e 0x20a41b48b7b0796)) (q (w 0xacc12c869315fe 0x2c0df81e5023a 0x2a7c054852b071e 0x5e43cf82970956) (w 0xd416682711692 0x158c290876b048a 0x1f20b6c0ff1612 0x2a7c5f9838f06e2)))) (q (q (q (w 0x158c584816d000a 0x91401a82cd0a42 0x1d0a03ec76b01fe 0x5b601a82cd17e6) (w 0x1a6034807d0fa1 0x2c24202847f157d 0x1a43e885210ac6 0x17a407f84fb048a)) (q (w 0x1e02034c7c50ed6 0x60c3ac407d8356 0x6c403e84a10f76 0x16fc4b4800a80fb) (w 0x56457c86dd023a 0x14943cf807d02be 0xa5c0e4850480fb 0x3fc122803500fa))) (q (q (w 0x1dac49f87c50bd2 0x29bc0c8407d80d2 0x1e420c1c1b115e6 0x9ea03ec24500fa) (w 0x1eec44182970392 0xd449f807d0f22 0x1dac2f480ff048a 0xb5a03ec7c500d2)) (q (w 0x17b20c8c64b0942 0x13dc4984271925e 0x19c444d810b0b36 0x1e0213dc4450362) (w 0x116422e827b0902 0x169c2e8893906ba 0x1a4c3ff82970b9a 0x1a6c43186990e12))))))) (q (q (q (q (q (q (w 0x1b8c3ac864b0e82 0x9ee662889f0d62 0x42c3698c8b05a1 0x2e241ae86710756) (w 0x1e0424a849708ba 0x15f413d88d30bde 0xa5c3dd82710af6 0x262434987ff0392)) (q (w 0x192c3a086990e12 0x1ac437187590362 0xd8a138ccc5113e 0x342bd85a70d7a) (w 0x17c42f78d431916 0x47424a82d10016 0x2374575810b0242 0x72414b8271074e))) (q (q (w 0x1a6438486930ffe 0x1d640d8864b0e82 0x331444f86b10dc6 0xa0404480b48243) (w 0x26c2508c670562 0x55407c88db0f02 0x72414b812101ae 0x1a4c4148b7b0fbe)) (q (w 0x1b8c3ac81b10f8a 0x1a4662889f0d62 0x3fc1228791006a 0x1dac03e82f90f3e) (w 0x1e7c11b880480d3 0x1e4403480350a7e 0x13d4141407d848a 0x2e744b7862f104e)))) (q (q (q (w 0x3fc27d824505f2 0x1f403481250bd2 0x34444e40698ed6 0x83a03ec035059a) (w 0x158c5848b57109e 0x94a044c0ff0fa2 0x5b46bd83730012 0x213c38d89290f6e)) (q (w 0x91401a82cd02f2 0x3fc58485630a42 0x1f0c4bd8d54816b 0x91404480b50fa6) (w 0xf2a044c60500d2 0x90414982a30416 0xbf45f2891f193e 0x176c31488ab0b3a))) (q (q (w 0x14842b18b091a0a 0xb3404487670eda 0x1a407f8245006a 0x26412b899c8113) (w 0x26614089e30172 0xd5c267885f0f89 0x2a7c02080050132 0x1f442908563108a)) (q (w 0x102c20287dd0f22 0x91416685910822 0x1f7c01a833900d2 0xf143b580ff0112) (w 0x72c1cc87c28133 0x91404c8b090fa6 0x2663b580ff00d2 0x72c3e184bd0375))))) (q (q (q (q (w 0x1a412287d30796 0x2fba05ac0990ed6 0x280422085f707da 0x3fc27d88691a3a) (w 0x1dac5ab85630a42 0x238a068c0b50132 0x358c00283cb02f2 0x91401a82cd01a2)) (q (w 0x158c29080990ed6 0x5e46be4099816a 0x18ba05ac5630a42 0xa3c20583cb126a) (w 0x9142908b0916ae 0x1f442b480ff09f6 0x247204cc0890132 0x5e41e3836d0e56))) (q (q (w 0x148404c876b048a 0x20c2068c7d10ac6 0x17742d28443047e 0x18bc1e48035059a) (w 0x22427d8b5702f2 0x2407f8b090ed6 0x14842b180d11ac6 0x91404c83c90fa2)) (q (w 0x6ea068c035059a 0xf2404480b50bee 0x91407f8b090132 0x1f443b580d116ae) (w 0x2243e88b570c5e 0x1f72044c0ff09f6 0x83442b409980d2 0x3463148bd2816b)))) (q (q (q (w 0x2d0c25783990795 0x3fe34e80990376 0x26407f81cb0f89 0x1dac0448525048a) (w 0x91448787908133 0x2d2431487df0672 0x5e43cf8035052e 0x22404c85690ed6)) (q (w 0x692034c0690fba 0x61a044c09f069a 0x594044834512ea 0xa3c407408981e2) (w 0x138c51540998ad2 0x3fe3d983ca81e3 0x486436850b0a1e 0x55619c88ed0d29))) (q (q (w 0x11c1df8513069d 0xe5c0258041041a 0x1d2c35b891882db 0x173c218818796aa) (w 0x173c353865a834b 0x82e08a87c48377 0xefc02981bb0282 0x5b42af8591034a)) (q (w 0xf2c254845701ae 0x48443682cd072e 0x2d643ef8b4101e2 0x15a45a48cff0fba) (w 0x48601a80690f3e 0x4840058ac91a9d 0x4863cf883310da 0x157c20980a30421)))))) (q (q (q (q (q (w 0x5b62e78cfc8147 0x142405181a58b22 0xb3400580851a9e 0x2d04034813d006a) (w 0x1f7c67f87dd1692 0x15a421283bf16b2 0x6942af4085871e 0xe3c1df80850082)) (q (w 0x1f744198121084a 0x15a45ac87df19fe 0xff2042c79f006a 0x16ec2b484ab1492) (w 0xe3c1e540a3888a 0x12ac0518a8d0966 0x2142dd8443179a 0x1e7c5a08035059a))) (q (q (w 0x2a40d340858ad2 0x6f43a186170c2a 0xf2c25e8a990c5e 0x2a3409d838f0e5e) (w 0x4f401a82cd0016 0x15a45a48b4100d2 0x111422084430b76 0x26f41de40a3889e)) (q (w 0x1e9c3ee40a9872e 0x113405480a28243 0x1162051c5690b76 0x278c3a840a99112) (w 0x141c14080ad017a 0x282435786f906b2 0xcc40cb819d1392 0xd406487df0c4e)))) (q (q (q (w 0x2d0447d810b00d2 0x2f2c3e780690ad2 0x1214244848b0aa2 0x2c15283cb1812) (w 0xd9c1b683b3076a 0xe3c1c983970152 0x28c419849506f6 0x1e24097807c8153)) (q (w 0xdb45a0806901aa 0xce449d40ad8716 0x2dac624855e8193 0x1b12097c59b09ee) (w 0x13344e4865f0022 0x253c35786b3188a 0x45406083a706aa 0x1e4452a835a833b))) (q (q (w 0x119c2f7897e8377 0x13340dd86c30712 0x1fec35a87030a02 0x196c33186651006) (w 0x14fc00080110cba 0xd403481150192 0x133440183488003 0x1e04676865d0cca)) (q (w 0x3244bf87850e66 0x18f401a8069022a 0x294428340118376 0x1ad432f8863028e) (w 0x443c841bb8d66 0x6ec01a83330002 0xf2c23c84b1033a 0x14fc06487df025e))))) (q (q (q (q (w 0x12542b48b49074e 0x16d41c583670182 0x4545a08009151a 0x601a82cd00d2) (w 0x27a2008c3d91321 0x5f4108830b0476 0x18a42cd84210abe 0x12441e580110fbe)) (q (w 0x1f3c05680010c82 0x241c580f506ce 0x2d040348035059a 0x28c24a85691692) (w 0x26cc38140018152 0x105420185070c4e 0x157c0f68041077e 0x2b6596859b0b6a))) (q (q (w 0xefc16a84151091 0x189c0f680410662 0x212416940c18abe 0x2ba42558295082a) (w 0x2a82097c1ed0aa6 0x19940a3805300a2 0xf40d0419d8e06 0x105424783bf037a)) (q (w 0x304097819d0a0e 0x12c424284890916 0x2b409e8b4b0796 0x1a408a80110fbe) (w 0xd42b48b49092a 0xf8403684368183 0x1e02097c3b9077a 0x19940a187911a66)))) (q (q (q (w 0xefc20a85070e06 0xf2c06084b1007e 0x2b4097836708a6 0x6ec3ef800b005e) (w 0x1a401a81150022 0x28c41984951682 0x21400085690152 0x2d9454a40118f3e)) (q (w 0x2c67b80d50f12 0x2d245a080690c52 0x2cda056c8330ad2 0xfc242855f0326) (w 0x2c03e8a2b16ca 0x2b404c80d50f12 0x15a44198b4100d2 0x405480a30022))) (q (q (w 0x2143e7879f010a 0x461b785fc8003 0x141c3c084a112fd 0x196c33283d90e06) (w 0x45406b81050286 0x156203ec069006a 0x11742dd844313ba 0x1f406a409988ae)) (q (w 0x18a4570407d80d2 0xf6438187df0a0e 0xd4656865b0cca 0x110445140a380d2) (w 0x1f43b880a30f12 0x35c16081050a56 0x2d245a084150132 0x69a03ec5690b96)))))))) (q (q (q (q (q (q (q (w 0x317c3ef86150c2e 0x1a401a879101aa 0x157c0de85911682 0xfc01e8041020a) (w 0x279424783bf07fa 0x2d24034813d00fa 0x353c00587cf0ad2 0x2d042b485cb0022)) (q (w 0x446868035059a 0x172c04280011a9e 0x2d0401a82cd0ad2 0x1ff43e040018f3e) (w 0x23ea008c78b0f6a 0x52c56387df0f1e 0xddc204840b0022 0x11745f183a106ba))) (q (q (w 0x16dc21c85bb0882 0x2c50d8107160a 0x2d04034803506f6 0x9d4108403d9a9e) (w 0x1f62cd86210ac2 0x4542678b2908c9 0x1f3c3c8808581aa 0x170c1e5807d0fbe)) (q (w 0x11745f18a9f06ea 0x10e42dd84431a6a 0x286c0838b050b6e 0x2d040348035059a) (w 0xf66a7800b007a 0x1f5410381151059 0x11043e780850f12 0x2d0403482cd0872)))) (q (q (q (w 0x1f601a87df0ac6 0x12c02384f90351 0xc442d2856116ca 0xea42f3823f062a) (w 0xde42e083c5078e 0x29c422a82bd057e 0x158c01e800500fa 0x2b6c252404b8b92)) (q (w 0x1974331866500ca 0x2c740a187bb0f02 0x2163ee879101aa 0x28e042811511f5) (w 0x2d745b2861b0ac1 0x2a405187ce8153 0x4141bc85c10526 0x115406b82bd057e))) (q (q (w 0x2d04034803514e2 0x17242b1803d000a 0xc6405a40a38096 0x188a054c975063e) (w 0xb2457b803b032a 0x11741bc83eb0152 0x268a01dc005020a 0x2d3c03280df053e)) (q (w 0x35408a87bb0f02 0x35408a80848153 0x2a415b8780810b 0x1e045d080548153) (w 0x1f7458e80a90f76 0x1e4406a8085022a 0x1540e588fa80ab 0x11043e7803b00ab))))) (q (q (q (q (w 0x12c05185b70b7e 0xbc5a08069006a 0xd201dc563007a 0x12e5a0806900aa) (w 0x16fc57d40858ac6 0x2143e740a394e2 0x414042c03d005e 0xec2e18d5b0146)) (q (w 0x158c01e80051682 0x41453b80848077 0x1401d85bb14e2 0x152a01dc563007a) (w 0x63c5d08b1d18a2 0x4543c387930ea2 0x2a633f8220810b 0x21446781470cc2))) (q (q (w 0x79c12782430172 0x83402389750592 0x15744de83cd03da 0x16fc2dd837907d6) (w 0x414538845d0132 0x23ec0e581150096 0x1a409e80350f9e 0xf401780051682)) (q (w 0x26601e8d5b0076 0x2c8c29c85f30c5d 0x115c15e82c115d2 0x2b629085cb0b8a) (w 0x2d62df84510a69 0x30622e82c106c9 0x18bc18d80b50c01 0xdcc12d89590482)))) (q (q (q (w 0x16dc2df80c108a2 0x203c422820d015a 0x172c2e280990a42 0x30201dc03d0076) (w 0x21204cc96f1a3a 0x90c05c8147119e 0x45416481e7049e 0x25d42ce862e810b)) (q (w 0x17142ad804b010a 0x13c0218049005e 0xfac1ef83cd0b76 0x142df84510796) (w 0x2c8437686650396 0x2641ae801111f6 0xf41ce839b0886 0x2d0421c803b06f6))) (q (q (w 0x18820a5c069006a 0x15403e80851942 0x19940a5854d0b86 0x23ec0e58b210dda) (w 0xf7c1f5801115f6 0x1a401a835d08a2 0xdec01780051682 0x16dc1ce80430092)) (q (w 0xf2c1e684390b7e 0xec1cd84430132 0x10fc32b4011807a 0x12c3c587b50f82) (w 0x4422e80d7020a 0xd421c84430132 0xdec0178b4100d2 0xf401d839d0736)))))) (q (q (q (q (q (w 0x1f045a986568023 0xd4025878b0f6a 0xdec0178b4100d2 0xd7401e803b073a) (w 0x115c08280d708aa 0x2b42ad404b8022 0x4402585210ac6 0x4601e803b009e)) (q (w 0x8ec22b82c11961 0x13c68e89db0886 0x353c29081e30736 0x158c5ff896f0182) (w 0xec0d2880e8077 0x2ffc5ac87dd0fbe 0xee00880350ac6 0x164455480b9030d))) (q (q (w 0x2a2c024804f0ab6 0x1f7c01a85c3137a 0xf141ef83eb12ba 0x29c422e85bb06f2) (w 0x1f7c2e7803b020a 0x1a409e87390fba 0xf600280111682 0x356c2638c6b0f89)) (q (w 0x1ce43ee80350a2a 0x445a08069027a 0x12e3ef879f0002 0x21d4027c3391509) (w 0x1ce43ee8055898e 0xd43ef8069027a 0x1f140328a0880fb 0x33f42c887bb0f22)))) (q (q (q (w 0x35c4042c3390b9e 0xd402585c300fa 0x4f439c87dd0076 0x1f7c0088b4100d2) (w 0x12e3cf8001000a 0xd428a85c30109 0x54327407d80d2 0x19640bb81750936)) (q (w 0x1abc35887ff0cda 0x5619c816306aa 0x1de43a781151331 0xf3421780150ee2) (w 0x55200ac33909f6 0x344c21481ed0416 0x35c00a83cb1a4e 0x1154677845d0b76))) (q (q (w 0x2d541ff802f06ba 0x21d42638d710b9e 0x1ce43ee87df009e 0x1401a8069027a) (w 0x88408a8788802b 0x344c21481ed02aa 0x33bc2dd83cb1a4e 0x1f7c01a837908aa)) (q (w 0x216034813d000a 0x5dc24d8cad09ad 0x197c04283cd02c6 0x1ac4359866d1242) (w 0x2d541ff833906aa 0x21d42638d710b9e 0x1ce43ee87df009e 0xd427d8069027a))))) (q (q (q (q (w 0x262c36f4085800a 0x1ddc3b887790cae 0x131c6b88415010a 0x1f743ef804f10ea) (w 0xd4034813d0e72 0x117406b8015000a 0x1401e804b1352 0x40088b410076)) (q (w 0x6bc4eb40158f3e 0x15842e182110a32 0x100420184050ab2 0xd43cf8b41059a) (w 0xd46b6807c807b 0x1f143ee8b4100d2 0xb241e5803d0fbe 0x16ec22184410cd6))) (q (q (w 0x286c0838b050b7e 0x1ce46a780150016 0x445a08069027a 0x319200ac79f0002) (w 0xec00883c51086 0x12e12f89f0807b 0x10bc1f283e30522 0xf2c16082bf0b3a)) (q (w 0x1154677845d101a 0xec5a085151352 0x13a4008803d0c56 0x19ac1e5407d8022) (w 0x1f450d81070886 0x40088015007a 0x2c145f140158f3e 0x2a201eca1b020e)))) (q (q (q (w 0xb5420986a50852 0x16442b081ed008e 0x13c6358609098e 0xe6c2e7813d0672) (w 0x202c2cb407d822a 0x135436983c30e4a 0xce40278c6b09a6 0xf34027c1150b9e)) (q (w 0x1e443e2807d0796 0x110c220802f0a7e 0x13c3e2407d8b76 0x1f453b802f0a7e) (w 0x27bc56887dd0fbe 0xf3401a80691682 0x2c03e845506f2 0x2b443ee87df007a))) (q (q (w 0x4401d801513de 0x2d0403480351a9e 0x3032008c0010f3e 0xd200ac44d08a6) (w 0x18ac3ef84950f4e 0x1f7a01dc4b50fba 0xd42c8859b02da 0x278c1a9404f8fba)) (q (w 0x2542042c42900fb 0x1fc430f83310b9a 0x1f2027c04f0fba 0x1e44042851b036a) (w 0x2d0401a804f0fbe 0x12d424a84e70fba 0x12cc25483cb0076 0x13e47d87c08077))))))) (q (q (q (q (q (q (w 0x303408384f3120d 0x12f42fc804f0796 0x181431781cb095e 0x25bc5a080690076) (w 0x2ea03ec5cb0b92 0x1f3c3c080d5022a 0x4401d8069006a 0x1e445da879f12de)) (q (w 0x13a042c79f1682 0x18bc03e81cb0882 0x2d0403480850fbe 0x25bc00080110076) (w 0x1b4a03ec79f0b92 0x1f741eb8c2b163a 0x19944c486b50e06 0x51c5d086610cc6))) (q (q (w 0x1f3c03280d5022a 0x1e4403487bb006a 0x266409865a810b 0x12bc25e8865009d) (w 0x1a401d80850396 0xec3e740859682 0x113415d8b228153 0x17d42fb8aff0a72)) (q (w 0x2802056c5630a42 0x1c9c4ac844307da 0x2e629081e10576 0x19408a8963028d) (w 0xd43dd87dd0f8a 0x2e429c857900d2 0x2b42b18521092a 0xa9459140b99612)))) (q (q (q (w 0x2e45b184410016 0x2a458486150c1e 0x24a401d862f12ae 0x1e440428b57015a) (w 0x48401a40859682 0x44042807c8153 0x347203ec79f0002 0x2d5c48e862f1a0a)) (q (w 0xb22042c5210ac6 0x29c422c802b10fa 0x166c3a185b50b76 0x4142e2862f0b7a) (w 0x54321887c815b 0x2b42e180a30056 0x18bc5a080850796 0x130408284b1097e))) (q (q (w 0x2c3c55840158076 0x5422c85b70b7e 0xf2c05685c30c5e 0x41425884bf010a) (w 0x29a00ac03b0982 0x14cc164817d030a 0x2b458785b70b72 0x12fc08280850796)) (q (w 0xae01d84c10962 0x20342dc85330591 0xac4ba84f70c3e 0xf2c00a859b015a) (w 0x12c425f8105010a 0x32200ac03b0982 0xd402787cf022a 0x543ef867b00d2))))) (q (q (q (q (w 0x12c425f80850796 0x125401d807d0982 0x43cf8b410022 0x462518c188003) (w 0x1e7a00acc0b0eb1 0x126458d402b820a 0x103c2ff403b8992 0x13e2ed86290526)) (q (w 0x21141128cdf0421 0xd4166840b0b3e 0x358a03ec001055e 0x21629080050ace) (w 0x28e22185dd1645 0xab405185831401 0x29e22285de8147 0x17446b873b0071))) (q (q (w 0x7c44c2403981c6 0xd7c36b40ad8222 0x23c43ef40b98c6e 0x401a82970c52) (w 0x171468d85c88177 0x1a409e8035059a 0x2ec060c001055e 0x32619c89528177)) (q (w 0xa5c22e80d581ae 0x18a43ef8001006a 0x35444c41058182 0x41455b8b390b6e) (w 0x13040008035052e 0x149406086290fbe 0x7fc4c68b2481ab 0x1a409e8001055e)))) (q (q (q (w 0x38c0e481fc820b 0x2d3c4a98645021a 0xc7413082970672 0x41400580d5005e) (w 0x1a400080350a7e 0x18a43ef84c10c06 0x7aa06ac0bb0182 0xefc2af8a7304e6)) (q (w 0xbf40058073072e 0x3542b4893f1656 0xd416680bb03da 0x41578069027a) (w 0x30431484c10c06 0x15943c040bb8a4a 0x30431487df0672 0xd403480010176))) (q (q (w 0x2c4538d1c8177 0x30cc2b380d59626 0x25bc5bc82fd137e 0x1f2c22085210ac6) (w 0xb34060862d0efa 0xabc034813d006a 0x131c47041058002 0xce42b280008297)) (q (w 0xf2a0aac069006a 0xdb449a807d19e6 0x25bc2b185210a56 0x24051407d9956) (w 0x2a2c2d283a1047e 0x29c00540a38a42 0x167c65282410412 0xabc01a82cd0146)))))) (q (q (q (q (q (w 0x32ac2b185210002 0x35203ec07d0ace 0x11045bc8c33137e 0x2c2417e856700fa) (w 0x1f44290856312de 0xb3408280c10c52 0xabc034813d006a 0x2db203ec0bb0002)) (q (w 0xbf4290807d06da 0x41578035059a 0x28e034813d12de 0x28c1b48bf715fd) (w 0xd416682fd045e 0x41578069027a 0x2412051c96f0ad2 0x2bc0d040a78556))) (q (q (w 0x21ac195825f0162 0x2a8406980cb019e 0x89c1018ae9077e 0x2a7c30a82250456) (w 0xb3434b855d1516 0x1f401a8001055e 0x245a485690b96 0xcc3e740af8896)) (q (w 0xb3417e80b18f8a 0xd400082af027a 0xe4c05dc5cb00d2 0x28c03e858b015e) (w 0x28e1e580a70ad2 0x29e22188cd1649 0x10dc11a80b30345 0x2a43ef40af8aae)))) (q (q (q (w 0x121401380af0e86 0x34c156830d092a 0xf04221845508b2 0x1fc1e5836f014e) (w 0xe4c1cb813b0016 0xb3417e80a300fa 0x172c00082af006a 0x29e034813d0ad2)) (q (w 0x8241158c270015 0x28c17e80a70aba 0x1a409e8035059a 0x15a42e58001055e) (w 0x28c596862e8147 0x28e2b4807d1692 0xe4c2378a9d09d9 0x15a405d40a78b76))) (q (q (w 0x1a2051c0a3014e 0xa422b40a78162 0x2a603e87dc8053 0xd9c58983e11621) (w 0x2e52051c0a3014e 0x2442053c5cf17d6 0xabc09e82cd0146 0x15a403480350002)) (q (w 0x115c2b6800a8147 0x12dc68b8b8901ae 0x15943e28781065e 0x2d6417e87df0672) (w 0x4f401a82cd127e 0x28c2b482af00d2 0x3c405140af8002 0xc0c46040a3815e))))) (q (q (q (q (w 0x44400780030cce 0x50c45d8177021a 0x1a6c33188810292 0xd414b88350942) (w 0xe034800101c2 0x2be00080e70069 0x1f7c5ac8d1b15a1 0xabc09e82cd015e)) (q (w 0x2be03480350002 0x1f3a058c0e70fbd 0x2be03e87dd015e 0x2bc03e80030f8d) (w 0x42c3f088e08167 0x401a869f0177 0x554034807d0006 0x4da001c0af0166))) (q (q (w 0x2c4a057c4410cf6 0x34741e58a0107da 0x159c5bc800b114e 0x30cc2b185210882) (w 0x4f416685631222 0x1a401a8001055e 0x36c3fa8cce8167 0x26d40e48923015a)) (q (w 0xe614b803900ca 0x1f7c3c080af0435 0x1e02056c0350672 0x254c06b8a71015e) (w 0xa5c0598441015a 0x400180a3006a 0x2411e40038f8a 0x34140428d631af6)))) (q (q (q (w 0x2b62b58790810b 0x242c2f683db128d 0x134c26a82671006 0x2e5c63580a70d42) (w 0x2a42e78115181e 0xd403480010006 0x1f42054c7df0a7e 0x42b180ad0072)) (q (w 0x1e42056c069006a 0xd400080330072 0x2c2201cc00300d2 0xe43e88521010a) (w 0x28c03e82af059a 0xd400080ad08be 0xc05480690066 0x1eec05480ad060a))) (q (q (w 0x15d43dd40018146 0xbdc3cf400396b2 0x1545fd87ae8067 0xc3dd87df0aea) (w 0x354c3dd40358fba 0xca201ac0350c5a 0xbec41e81b311b6 0x33ba01cc76b0f76)) (q (w 0x18b41fc40558952 0x35742548a8e80d3 0xe00187de80fb 0x1f2042c4b71711) (w 0x1f62208b5d10da 0x21fc051c7a70f5d 0x2a63dd8003092a 0x1ebc056c2970191))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c22b80d7015f 0x1cc0058d4f088a 0x2f341e040b380fe 0x1e9a060c36d095a) (w 0x45451f829d0022 0x16543e287810fa2 0x2d543f786b11006 0xce41aa86af1052)) (q (w 0x43d787d70b9e 0x1f443f80b30182 0x2f5c63540118aea 0x36c612889f1006) (w 0x2e5c19780a70d42 0xce42e787c5022a 0x20ec3cf87af052e 0x345c5c4800b005e))) (q (q (w 0xe400080a90022 0x1eec03e887f0006 0x34a41e54003806a 0x18b425a8069049a) (w 0x1eec01a80030fba 0x4619984fe8007 0x5e465e800519a1 0xdb42b780010fe6)) (q (w 0x1304595402f975e 0x17742578028806b 0xe668e84548053 0x17aa034c3c7191d) (w 0x1a203ec00109b6 0x34745894069895e 0x2452054c9bf014f 0x2ce27887f90816)))) (q (q (q (w 0x324a064c2c30f3d 0x16dc22c40cb89ee 0x34e1c6885e819f 0x1e7a06accc71901) (w 0x18ac5ce40f19442 0x4de24b8d76820b 0x16c414c82650fc9 0x338c24b835506b6)) (q (w 0x274c3fd86b5056a 0x197432d8663113e 0x5564cd879e8277 0x197409d849d13a5) (w 0xf2427583a282c7 0x5d6152879e82db 0x5220bbcae710c1 0xbd456f413b8276))) (q (q (w 0x174424b892482f3 0x15ec20e894882fb 0x29fc2d58952830f 0x6560708ce28327) (w 0x1e7a0cec1d30f3d 0x77c3cf41a3858e 0x6a6162879e834b 0x1e7a0ddc2ef0f3d)) (q (w 0xabc08441bd8596 0x406080879e8213 0x1e7a076c0ed0f3d 0x3ec3cf40f581ea) (w 0x72e15f879e81f7 0x1e7a083c1070f3d 0xbac3cf41d383b2 0x77e176879e83b3))))) (q (q (q (q (w 0xc9a0f5c2a10f3d 0x76c3cf41f1855e 0x7860f0879e83b7 0x7920fec2af05f9) (w 0xabc0f441e5855e 0x7fe157832a83d3 0x1e7a101c3230f3d 0x21043cf42078642)) (q (w 0x82e4b8879e8413 0x1e7a106c9970f3d 0x246c3cf420f927a 0x86e4e1879e8423) (w 0x1e7a110c9cd0f3d 0x5ec3cf4225930e 0x89e48f879e82f7 0x1e7a115c7ed0f3d))) (q (q (w 0x28143cf422f941e 0x8de3a2879e846b 0x1e7a003c0070f3d 0x2ac43cf423d9066) (w 0x9364f5879e848b 0x1e7a127c2af1665 0x2e943cf4253952e 0x96e5e4879e84af)) (q (w 0x1e7a130ca6f0f3d 0x30dc3cf42679112 0x9ee157868484e3 0x1e7a140c3450f3d) (w 0x318c3cf418b8316 0xa3e1578cae8507 0x1e7a149c8f70f3d 0x14c43cf4299904a)))) (q (q (q (w 0xa7e5f0879e853b 0x1e7a150c2af1a55 0x260c3cf42a38d76 0xaae6a7879e854b) (w 0x1e7a0c4c2af0311 0xe2c3cf42ad981a 0xace443879e8563 0x1bd215ac8e70f3d)) (q (w 0x2d9c3cf42b7855e 0xaf615788108577 0x1a2a0f1c1e30f3d 0x19f43cf42bf855e) (w 0x976157825c8583 0x1e7a157cd650f3d 0x2f8c3cf42c38c86 0xb1e55d879e858b))) (q (q (w 0x1e7a164cc4d0f3d 0x2dd43cf42cb9196 0x5360a6879e85a3 0x1e7a0c1c1830f3d) (w 0x2d43cf40898112 0xf601e879e816b 0x1e7a169ca0d0f3d 0x1cb43ee4105820a)) (q (w 0xb5c2f48a9285af 0x121c1dd42eb8bc2 0xbb6406840b1782 0x45414481f31839) (w 0x1e443eb87af0eb2 0xc0008b5b0f8a 0x1f41e58867074e 0x12a177c5e10c56)))))) (q (q (q (q (q (w 0xdbc2d0809703d2 0x23541a580cf0c4a 0x12dc1d380030522 0x1f41e584e51a52) (w 0x12e315829f0bc2 0x72450a8b3b1595 0x1e443e887d70f02 0x1114176409786ba)) (q (w 0x7fc025809708b2 0x34a425b82ef053e 0x1f41e584e5084a 0x162c000862b0006) (w 0x1dac1d385e105d6 0x2cd2001c2d70bd2 0x10c13381e30b76 0x12e15883b90782))) (q (q (w 0x285a01fc03f1169 0x3f4450407d8882 0x1fec32f8448812f 0x1b5c36c86af0d66) (w 0x127c24c84cf0da6 0x18dc50e863283c7 0xcd463f86890e66 0xd546a18d3913fe)) (q (w 0x133c0f183f51abe 0x7a606c863283c7 0xfa20ffc5a914f1 0x2efa133c89f1006) (w 0x3045c38445057e 0x110443640c1962a 0x20bc4e883ca8523 0xc241e542d7872a)))) (q (q (q (w 0x31e14880c7105e 0xbae43882530015 0x31c1758b250211 0x4a416b40c78882) (w 0xa4461c80ef0016 0xb5e438800a8523 0xa4406380f31656 0xf2a063c44108ae)) (q (w 0x31c25984a910f6 0xeec6098bbe8523 0xdbc16b42eb88a6 0x2a3c26f82eb08b2) (w 0x12a422083cb179a 0x31e14880c70966 0x1b82148c49b0d99 0x17b463a849d092e))) (q (q (w 0x27da16bc5cf0bde 0x259411c42eb89c2 0x1af431e8383043a 0x1f6c16f42ed80ca) (w 0x38c06d82ed0db2 0xb5a16fc06519b2 0x1abc35888291006 0x17b41ed858085af)) (q (w 0x218c09342ed8bde 0xbb439e873f0d96 0x1b64520868d0e3a 0xb7c0e082d71a72) (w 0x1512093c5cf00ca 0x7062d985ab16ee 0xb5e0f983390b65 0x189c13e827902dd))))) (q (q (q (q (w 0x21642dc82a70552 0x9f6199801282df 0xd5469c8d430f39 0xbb62b783c085bf) (w 0xbbe5d787f306da 0xdb407e856f049d 0x93e1f084c481fb 0x2f3412780fd170d)) (q (w 0x163a07ec44305de 0x240442e81d707c6 0x93e17785bb06da 0x110407e80f9005d) (w 0x12844e940fd849e 0xef41f18794849f 0x16ec1b6857310ba 0xbbc5d787f30886))) (q (q (w 0xef449a879485ef 0xdb407e856f0b76 0x2ebc22182ef0fe6 0x3f4441802e81fb) (w 0xf2a017c44105ee 0x12b42598bcd1426 0x2c0388b1506da 0x3f60178893175e)) (q (w 0x682177c4271425 0x12142458af302a6 0x13402484370796 0x2c07e8b350802) (w 0x2c541f08893175e 0x15bc1de4049805e 0x2ebc00580710092 0xbb41b6802f1126)))) (q (q (q (w 0xdb45d7800b00e2 0x1522017c02f1126 0x1342314049915a 0x1c60798b8c809b) (w 0x502079c06d05dd 0x50608a81f31496 0x2f9c12980f50015 0x324406c86aa85db)) (q (w 0x1ccc35c40d98cbe 0x186465342ef8d56 0x6ec14e42f78bb6 0x2a605980a8853b) (w 0x89c12081e10419 0x2b8a0f0c1bb0456 0xfdc06a420d8002 0x8ae08a865481ab))) (q (q (w 0x29b42ff83a91801 0x9ec2ff42f9896a 0x1c1217ec5db1362 0x1b62181cbcf0686) (w 0x1e42182cd410c7a 0x2034238418b8316 0x18ac56884e105ba 0xb746968aa48617)) (q (w 0xb760008ad10616 0x43608681110c61 0x446071805b19b1 0x1994341821d0609) (w 0x27ec4fa421d8d6e 0x5240a18d3700ba 0x7c2185c66310c6 0x8fc02783cb0986))))))) (q (q (q (q (q (q (w 0x27e45a389ab0476 0x18a42ed800112f2 0x934495815483e3 0x76e0ed8790847f) (w 0x68a186c5bf0351 0x2842076c0ed02ea 0xc34239417594fa 0x10e094815b0086)) (q (w 0x2a186cbed0f21 0xc4657c815f003e 0x259a037c06f0f21 0x47c577431583e6) (w 0x1e8c2fd411f8002 0x2dfc0148a8e8633 0x30a014c3950882 0x13c41e54017802e))) (q (q (w 0x26fc22d40c389d6 0x4620431b81ae 0xc7e0008978863b 0xc1a07bc1b701ed) (w 0x40c3974307835a 0x5360a8814c8643 0x12320a8c1b505fd 0x13341be40cd819a)) (q (w 0x5a62778168836b 0x1b8215bc0c7056d 0xbec3c842ff8492 0xa36146879085f7) (w 0x1e420eac1d50f21 0x15c43c8419d833a 0xc9e2ba87908647 0x1e42179c2f30f21)))) (q (q (q (w 0x20c3c8422d845a 0x1ee03d87908107 0x1e4203bc0770f21 0x1cc3c8406b80d6) (w 0x74e0e9879080e7 0x1e42178c2f10f21 0x8043c841d983b2 0x75e0eb87908403)) (q (w 0x1e420eec1dd0f21 0x8c43c8407f80fe 0x81610287908463 0x1e42019c0330f21) (w 0x85410942338466 0x79e10a81e68427 0x15da0f2c21503c9 0x8540fe4329842a))) (q (q (w 0x14ec12c81e483fb 0xbec2e542158a6e 0x7ac0ef82a484b3 0x12742bf89488657) (w 0xcc2e5432f8836 0xa3403b80be868b 0x8140054349811e 0xb0c5878280869b)) (q (w 0x20fa080c101034a 0x9bc17341a58b26 0x7425d426f8402 0x6c51642c3803e) (w 0x1634404822303ea 0x1941bf86e71242 0x2a00dc6cb12da 0x2cfc356422381d6))))) (q (q (q (q (w 0x88a1a7c441116a 0x4ac0ae81591162 0x226c59542238e52 0x2b0c258816a86a7) (w 0xbea0b5c07d06a6 0x42e485c50652 0xd66608821286af 0x172a1afc32304b1)) (q (w 0xd9617d8363864e 0xda625f837308b9 0x2a1a7c12b069d 0xdc62df844502f2) (w 0xb82054c4410151 0x2b7c0bd89d70426 0x220c0ef81eb0656 0x1d0462a8a1082f7))) (q (q (w 0x77e349864b115a 0xd1201fc395007d 0xddc3cd4345864e 0xdf619485ca86e7) (w 0x6f20bac175187d 0x14ca07dc0fb03a6 0xb2c44182c906e2 0x2a138c2710707)) (q (w 0x8421c4ccc9162e 0x23aa1c5c1070ca6 0xe36251849b0afa 0x8521c7c2f306c5) (w 0x40c00542158b76 0x2bb21c9cb450c06 0x846b943978882 0xb8c13a82128733)))) (q (q (q (w 0xe6e15481311952 0xb9c120c2010481 0xd0e2f18343054e 0x216c42c82a90699) (w 0x8c4076800a869b 0x31ca076c06f00f6 0x8c61428a551916 0x2ad21cec3db0e31)) (q (w 0x94411943a180d6 0x16544f6423385c2 0x163445f42518676 0xeae1a9800a8747) (w 0x15bc1b6821508a9 0xece2678d4c842b 0xed62708b5f1745 0x192c36a8a270571))) (q (q (w 0xae60e487170e22 0xee62c281d70a71 0x1ee037807b0015 0xaba0cec19d0415) (w 0x4e60ec82050272 0x6760ec82070339 0x16dc5c28ac508dd 0x312a0ecc6230c4a)) (q (w 0x2741e5420785e2 0x27654180bd0126 0x10ca05ec10b1985 0x2fc203825f07c6) (w 0x2f3428e40bf8122 0x57c08e807a8417 0x27e04f8212823b 0x189c17482790425)))))) (q (q (q (q (q (w 0x9dc109404d809a 0x11d42df804c84bf 0x742026c12b15ca 0x290c086813f0ce6) (w 0x2ecc04f819e821b 0xdac00582a902ca 0x32c1e58307074a 0xe941b5409f82d2)) (q (w 0x1e40468ce70796 0x27c099812d0016 0x11c12f407982d2 0x27e14b8cf8808f) (w 0x220c2fc804306a1 0xa45ae404384ae 0x2a014cb7f0186 0xd3a03bc06b00ee))) (q (q (w 0x7745b840cb85e2 0x222c4528a8e827f 0x5a603e835302d6 0x5ae22088831695) (w 0x67e265841b05bd 0x74667c8c6d0e31 0xb9c12182a70481 0x192c671424185c6)) (q (w 0x293c1fd42438d6e 0x95e38187170e96 0xc6212fc8010285 0x25fc2ed80c30986) (w 0x357422085e90fbe 0x1ebc17982e6854f 0x4d466e83310672 0xa9c2208b65098e)))) (q (q (q (w 0x4d644780d71aba 0x1ad2153c4950726 0x142154cc170616 0x81a028c06b040a) (w 0x1624147406b8336 0x211c31480c305fa 0x81e000883901a2 0x2e9c1e585230199)) (q (w 0x4241cb8b3f16fe 0x33622082a1057e 0x32c147c0af0fbd 0x2c094815d0336) (w 0xbec077836300f6 0x2c9406b8207019a 0x42208d5d111e 0xa3a066c495054e))) (q (q (w 0x13d431785c905e6 0x223c06b8d5d09f6 0xd9c061862e81df 0x3ba094c3270b8a) (w 0xc8c2e340ef892a 0x33606680ee840f 0x3be198824118fd 0xd8a120c6f11285)) (q (w 0x257c50a428f9ac2 0x13cc34742a18392 0x1adc3328304854f 0x88e17a8222855f) (w 0x1f42178c0010fad 0x2c4c1ae82a1054e 0x33454484951aba 0x138c3e740cd85e2))))) (q (q (q (q (w 0x33606684951aba 0x1dc0058027017d 0x59c0c683a102ca 0xa34192823b035a) (w 0x241cd40278122 0x80412040098002 0x2fe68582e70772 0x2c4c0638d1d0f19)) (q (w 0x27bc316814f07de 0x18ec46480b6829f 0x105c4268c74816f 0x22fc4fd814682cf) (w 0x136426f80a6831b 0x2ffc19182b6814f 0x140469b89ca8477 0x1ad4381819506aa))) (q (q (w 0x19743318665113e 0xa6c062866e832b 0x524018805d0236 0xc607081950286) (w 0x1c0c28080d50a0d 0x198c33288030d6a 0x106428140c58cba 0x298c54e83aa81ab)) (q (w 0x2df208dc4410c22 0xba20a2c0e1028a 0x18ec23b85bf008e 0x65624983ca808f) (w 0x2cfc67489bf0071 0x11c0d340398882 0xc6405989be808f 0x209c2db804c8167)))) (q (q (q (w 0x11a026c4f50696 0x4ac18481b3061e 0x11e5ec863b17d2 0x69e14a888d133d) (w 0x5740ac80eb00f5 0x57606b89d281d7 0x52420b89ad033d 0xc8c2e2419f8fd6)) (q (w 0xe4c26081348537 0x1e041548030826b 0xc6066845f026a 0x4d606b8bd5111d) (w 0x28a018c7df0062 0x1f7c3ee85c905e6 0x13ec06680310c5e 0x110405940318ed6))) (q (q (w 0xc4314829b0bb6 0x255c08183728147 0x35745b1831d0016 0x2ce27d84f518de) (w 0x1bec085814b0a01 0x2da0a5c9d30286 0x42c5b98759035a 0x9400287f9167e)) (q (w 0x29c421088b30042 0x3140a580d708b2 0x28c3ee80b30882 0xc40b684fb019a) (w 0x2a2002c76b0002 0x15a010c16d0c52 0x1f7c2208065033e 0x960008021026a)))))))) (q (q (q (q (q (q (w 0x1f440e4813519b1 0x1f5a012c065004a 0xc62928001024e 0x1f7403280c50291) (w 0xeb44c5846c80af 0x1fe45a6837b0216 0x35c22c835d1a3a 0xc43ef816d00ae)) (q (w 0x11043ee80650002 0x419489c68063 0x3144b58b4c8147 0x5b402b80d71166) (w 0x422080310146 0x943ee806509f6 0x1eec06680050ed6 0x1411d87ce800b))) (q (q (w 0xc663e87ae804b 0x1f743e787df0f4e 0xbac0cb81d880af 0x214c1da84e10c56) (w 0x33422080570f9e 0x9601280050002 0x241a02bc2f30619 0x1cc462784b5014e)) (q (w 0x29a051c4410f9e 0x1f7a053c4df1726 0x1f3c01880cd0f4e 0x2a600280a30fba) (w 0x172c3e78c7d03f9 0x9400280a90652 0x143e740a98002 0x172416e81fc800b)))) (q (q (q (w 0x4270862b03b2 0x1601280a9000a 0x96065806b1759 0xce44a988f5169d) (w 0x943ef87af052e 0xbec08f807b0002 0x960028b2f000a 0x316c19480390c5d)) (q (w 0x53a01cc12b0c26 0x1d044a3406b896a 0x11a03dc339042e 0x427181b30446) (w 0x25343eb40478256 0xe43d740a98002 0xe63ef80010152 0x334035807b0fb9))) (q (q (w 0x1ae00287df004a 0xe403580470f5d 0x145978025000a 0x2a3c2018b5c800b) (w 0x2e9c67989bf1732 0x962208a1906da 0x1f741668135015d 0x1dac3ef80cd0f4e)) (q (w 0xe41c787ae8073 0x64441a4039800a 0x2d740948454808f 0x213c5ac81691136) (w 0x1ae220807d064e 0x3432880ab0115 0x42c0058011028a 0x238463788bb148a))))) (q (q (q (q (w 0x21cc440835b0e82 0x191c358864b09ea 0x64c1278835008e 0x1ebc3c0829701c2) (w 0x1f3c3ee838f00d6 0xe45ac884f0ed6 0x3600280cd064e 0x1dac3eb80190fa1)) (q (w 0x7f446f87df0672 0x18ba008c001059a 0x13ec59e856f004a 0xe66ab8004804b) (w 0x1f74428811b0f01 0x1f440e480050072 0x443d7876b004a 0x463ef8005001a))) (q (q (w 0x4400280c70f9d 0x237c51a81fc8023 0x1f4c05d83e6804b 0xe600087b10fb2) (w 0x646b382b904f9 0xe43eb87af0fa2 0x2ed430280010882 0x1dac51a802503fa)) (q (w 0x14066800d0022 0x46002802f001b 0xb9457e819b06b1 0x278c633829505c6) (w 0x2504095800101d2 0xd9438087af05ea 0x1400687df0fa2 0x174c00940198022)))) (q (q (q (w 0x273c462857d0e22 0xa5c29480290fba 0x1eba012c3650392 0xd940008025009a) (w 0x4400c82f10fa2 0x160668005001a 0x360ba85a7122d 0x4604a858707e1)) (q (w 0x2e841e186b91035 0x58c0a140198702 0x22fc35c813a804b 0x4dc2668c350786) (w 0x20dc3f1402986fe 0x197432d889f0ff6 0x90c63f8c528073 0x22fc48687030df2))) (q (q (w 0x133c01c8149136e 0x1f9c087811301c2 0x1740b188d68073 0xf0c00c8b0b0d72) (w 0x11ac0b38381093a 0x1faa00cc5cf099e 0x106c1e883c30d72 0x31dc15786ec808f)) (q (w 0x1fdc489810f008e 0x6d41bf84cf0702 0x13f4062404780ca 0x136032846d0f92) (w 0xd6c5e282490d19 0x251c2f682511482 0x198c40188290d6a 0x1762e7865d0cb6)))))) (q (q (q (q (w 0x173c4a389bb0bd9 0x338c36d839c80d7 0x227c4e982670d6a 0x1ee0a4865d0cc6) (w 0xd6a03ec33518f1 0x227c35a86db04ca 0x524535865d0cc6 0x28c450a408b81c2)) (q (w 0x1c0c38683b3183e 0x36c0e4821d0dda 0x17b41e981d0812b 0x2a639b86930df2) (w 0xa5c1bf81f30019 0xcfc19e80a8801b 0x133c14b8c85001a 0x77c662400d8b9e))) (q (q (w 0x118416780128153 0x2a434987110afa 0x33144e785290a3e 0x5c5be40a983e6) (w 0x1b44341864b043e 0x4641bf81f3075e 0x4c53e89b8802f 0x3942ea864e815f)) (q (w 0x2b452c83f50836 0xce42678c170f32 0x2ce3518119022e 0x20a431e82690c19) (w 0x73406e80370bae 0x28f452c86af039e 0x305c32280ad11fe 0x2b7201bc339052e)))) (q (q (w 0x10ca05bc063083e 0x754203802d06ea 0xb61468349011e 0x23e25081ff10c1) (w 0x2ee1aa828706b5 0x336c6458c871479 0x2ec358889f0496 0xa5c0c38c350da6)) (w 0x2ee26684c90942 0x2a065cc870d11 0xdfc18a40cd82ca 0x45e08a87e681bb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,1148541613527728276),(2,1761333),(3,125357748543540),(4,968375087236538409),(6,2576175535807002404190330043146281),(8,69219120677191388044304541),(9,886396201694690895436865437737),(10,109960827248721),(11,140210792148654332069583025835528287346696),(12,2576175535807002417708826714611737),(13,1042376646607885936211198812185),(16,9408979014756802945224),(18,309516143240260338032000024596),(19,626465367841769045808710295592),(20,170158299238543928982168004116199359266822),(21,10537312308),(22,4543754979525633650122911372058664),(23,15369576601),(24,15101255734),(25,12415565864),(26,139101711081605),(27,4685927909965328457757),(28,314467903397401870128591904793),(29,436899197472710678),(30,120958628175924),(31,118210989990023),(33,9482765982802283536436),(35,21104009706921360043456758665886007321),(36,15237506057474526461990),(37,8560320688878599569460),(38,309514329777680898745539174422),(39,1148557008167354556),(40,7305734894393895215144),(42,15101288644),(43,15369429032),(46,10367642195303833788494),(51,21762140573662811898560516),(52,140754468765915),(53,114852638899387229843079196),(55,84121834545192),(56,125907571548307),(57,110510113611816),(58,6789122479188066500624),(59,80274080735272),(60,42373807849752125680171745399991836713),(61,309502541201291531989123399686),(62,38385719283216686637957124),(63,110510113595432),(65,110511187370024),(66,15100780691),(67,8412152194057900466201),(68,77077212075463598836686900),(69,3726481009614176452614),(71,4612122919274128392221),(74,172880558255046028980664832384166218899477),(75,125908846583941),(76,1265581320588156950),(78,539804727765020336780639010951),(79,1387138925357015081),(81,139103590604896),(82,1013423726082072711),(83,1031448024693031127),(84,2535556246633323129352392557273111),(86,69822679785492),(87,255046175609803645685705547798),(88,1143983028520263709),(89,38386973832968079397003293),(90,8744788131264694026292),(91,31133418946813199529615377),(92,250091091644609020891901247492),(93,2535551293664350848681106043281425),(94,77078245408419437501218839),(95,626467786025404638446616756264),(96,574473397533615120672154124341),(97,140202699579596),(98,154489773105244),(99,15101255881),(100,846777896961876020),(101,26296276646654006083641348),(102,86322065752196),(103,16845930644),(104,140204712902876),(105,118211393167513),(106,12986944728738600443921),(108,127254533739068898624643097),(110,255041945181172799619887079432),(115,572025875844210717),(116,110513200767121),(117,6789122481387425939496),(118,8597011484801921089576),(119,122108297007137875464544296),(120,123709487816756),(121,932355636938809479),(122,10000425012),(123,707149264204210309),(125,6936804518167793008680),(126,125909182521497),(127,1013424279193747616),(128,77076658781231627568717876),(130,140202833289268),(131,10000310324),(132,5756068780064155664437),(134,6003840847313400187296660272111637),(136,238713322655129605),(139,31133049917338539635482649),(142,6789122479188268449832),(143,118210923012243),(144,138546988679223),(151,574471886228703599404045074567),(155,563003285842878534),(156,968374534258720808),(159,8449315930624192716840),(160,255041944258722998245600165896),(166,689133765310586932),(168,123709823770769),(170,104465886789684),(174,1878082966619127861),(179,38387896242242555669504073),(181,118211258556468),(182,1148544363515273416),(183,5172583968451640813155880264736918),(185,9482761462708102701152),(187,4612122919274464075846),(188,824256598612541575),(189,76170812962240048384081961),(190,68725987065947),(191,16980385949),(193,828746454008995892),(195,4612140935322240917521),(196,623988277066311086771828523061),(197,1031427681042202664),(198,119996218102226233984172036),(199,3959873558),(202,9224385462233481183389),(206,1139511322648936488),(209,828760198978109492),(210,13208440770560342483014),(211,115459204999257415003914291),(212,846777896961998900),(218,436896997912944648),(221,12416639028),(222,846777896022474804),(224,4685968447310246895654),(225,24741763153925),(226,1878121997670981673),(229,103916265185332),(233,90718635196456),(235,125905692565544),(237,125905154768936),(238,125905155432488),(239,93394131715169874986065961),(240,9335083927878564495412),(241,38386973859997372802899993),(242,774709854475821097),(243,1026915284114505769),(244,423386195674996755),(245,12282388532),(248,1148557008569876533),(251,31133049903827740552192025),(253,886453927976558133305177079814),(254,833265996822650921),(256,100617059360808),(257,139100905775156),(258,100616522227752),(259,140752857792552),(260,120960373170228),(261,9445746396616359223456),(262,123709756727496),(263,828762946817654836),(264,100616321007668),(265,1035923583015108649),(266,8449599688186773545001),(268,3579091739247999762454),(269,115461875507252),(270,1072094461216180075045761261586),(272,118210654576692),(274,828760199582089268),(275,139100905914420),(276,69520245214845787398389897),(277,3468379737511575101460),(278,128104984256552),(279,139102315061300),(280,14906365357681660993574),(281,574461306762619314506298589224),(282,118208037281844),(283,990876039654703156),(284,99143871148959455724503044),(286,115462210887732),(287,104465886642228),(288,828762948428464278),(290,828760199649271860),(294,104465886666804),(295,15385147560757058314260),(296,1720444885033345071),(297,118210989957172),(298,8117346605888185802900),(299,1945624864925425743),(300,15570509864),(301,100616321081396),(302,76171071383292465822990389),(303,2287643984011888607252),(304,6789122479187865673780),(305,12349284368),(309,1720444885033271343),(311,6789226075175448133672),(312,1031434278112796724),(317,103915594154037),(318,886396201694713413435002290217),(319,7010555477762455486575),(320,1148513574035103796),(321,139100570230836),(327,1135017615337783320),(328,21104030009139818044563183467112267805),(329,10331005444217588883464),(332,1044961019980455988),(334,140204712583220),(335,17181368372),(336,3800484180133484503060),(337,139103523020852),(338,846777896962039860),(341,14765154356),(342,70427677525886399354667060),(344,13154541620),(345,103366442246196),(346,9335070436322948079668),(349,140202833535028),(350,7564047874164373119029),(351,702645114753835061),(352,1031425481684066356),(353,8560320695475333308549),(354,950360687451996212),(355,828746453270700084),(356,100616321048628),(357,15570755636),(360,824242854515867700),(361,120960373202996),(363,4686022494356817502249),(364,118211326083222),(365,572025878663118940),(367,11806488213810047451177),(374,1031442525657808948),(375,15090697708022389874713),(376,102),(377,12416639016),(379,9408979010907908071607),(380,9445872501804441862332),(381,12416393256),(382,633902378470203583528598470709),(383,4021840617514677665841),(384,1648386740299874367),(385,9445881522746383851692),(387,923348435066822791),(389,1062190940680626183650712690708),(390,15369437224),(392,6789145001034830217362),(393,140198000640052),(395,76473782494107423305220253),(397,1139526168271683605),(399,140204712640686),(400,119860593139845),(401,15638241320),(403,15638011944),(404,1049465172316979241),(405,103366375186484),(406,9408969982263881269300),(407,563003284903239725),(417,9408668240540165390376),(418,13489307688),(422,9408668240538688847912),(427,140752790814873),(431,15369183272),(432,12101519016052702519301),(433,13490389032),(434,13490135080),(436,125907839983764),(440,950360136957984900),(441,125908510998661),(446,1035953272044060713),(448,423386198627786759),(449,900820541056778292),(452,7932928714643803881604),(453,118209781997620),(454,2576175538225296837350347172691997),(455,13490380840),(460,14429528197),(465,119998505633616958197014537),(468,1153060606586691772),(472,54500396573407023767544348508111831044),(475,123707407442073),(481,224306412503116),(488,4575211414528773963804),(490,24483625863555102978187268),(494,13209409044479287631951),(506,1445725305884565583),(528,9298167939327006572692),(529,3542180230654153293840),(533,139103590686868),(534,22541666271249),(542,1540282755445891091),(547,1013428127752880263),(566,1261048030589820950),(574,2555893126203498307718970454753288),(577,124826092304153396034289690),(595,871547267936407506831356313628),(598,125909182669001),(604,1013431975909367965),(619,3542202753600629358668),(646,17181122612),(659,13134644785966536564809),(660,3984960646211910934569),(662,1878069770868662313),(663,139103590686908),(665,1049454175321366676),(670,623991905946860888497117528197),(672,4685936918815998140441),(673,38388006954235494054682697),(675,31133049917338539434254358),(679,1585335794821480477),(682,999887088206897294),(710,12618036865012607426579),(726,15975335279227283349542),(727,463918594066161671),(748,7261414630130764430353781572075593),(752,123708817088660),(754,110510717673609),(771,572004985123282969),(776,12282208403),(777,15570755737),(782,8302021207809422663822),(794,1769943792292634630),(795,218254266122244),(796,1860020734655873062),(798,222652312633348),(799,224851335888900),(803,1927609366165757972),(804,38387195238940657974698025),(806,255046176679795866753950859272),(810,3468379737509561810964),(812,1396149973036507155),(815,3449113),(817,3514649),(818,3547417),(820,3318043),(827,1022569605905532875518377140233),(835,216060075294796),(836,217707194990636),(838,224854020571180),(840,3350833),(852,3547447),(860,1842001386330562566),(864,53332622934064),(867,3579091736498750930966),(869,3449161),(871,12349284497),(873,222657145061452),(875,217709342736460),(881,21475172369),(885,3514711),(887,38388006882169101574660118),(888,12819292332),(889,3800358072196891090951),(891,1153061709319733421),(894,100615851286676),(899,3416421),(901,2924897),(903,7416419867934143488133),(905,905324690909896839),(906,3481959),(912,125908243038405),(913,905324690440110213),(918,16980385940),(920,139103322128532),(922,1026930676136460420),(931,38388006895679900456771609),(942,12416393268),(943,17115798362060730315556576779221401625),(946,3800452665380647936007),(953,86321931657268),(961,69822679785508),(971,101708449873944),(976,140200014921881),(979,69827377725495),(991,17114554525),(1011,31133049917337438513209366),(1012,3579082725447514112020),(1019,3468379737509561810952),(1021,3383639),(1023,3383607),(1025,3416445),(1027,4612235513113774637133),(1034,572025878461530160),(1035,140752589643936),(1036,140752589553824),(1037,3468379728163712974868),(1038,10537312390),(1039,828762946816958515),(1040,16846127252),(1041,140754468700308),(1044,3383679),(1045,10268893316),(1050,1387137825643929625),(1052,140204713017564),(1061,4686022494356415168604),(1063,17114833128),(1066,2941271),(1068,1148519072331514006),(1069,1148519072331612310),(1073,3514721),(1077,14698127508),(1079,15053106167432971141196),(1082,1720444885033271351),(1083,3137857),(1084,11843273600171703181353),(1088,3514653),(1089,10268876852),(1090,3320765255823988736044),(1095,14765711508),(1096,3579082725450735730696),(1097,115462211051653),(1098,8377090783556487747636559100960841),(1099,707149264069992583),(1101,14832746653),(1103,3416373),(1108,29140413972516),(1109,140204712984760),(1110,3383655),(1111,1720444883154198590),(1113,119860861976724),(1117,10478313637148706897932),(1118,2547774),(1119,1787969185918369801),(1121,1148555359906676919),(1123,4612235508163019046932),(1128,112713432014996),(1131,1261037034399662085),(1133,10268876934),(1135,15369576632),(1141,38387490413869084560539692),(1143,3062955848824034496993051420073992),(1145,69827377725502),(1148,21476016169),(1150,42207532655818064223487422742362464392),(1151,69825297047590),(1153,14161658060),(1155,122060220309636),(1158,119696643221686665119080477),(1161,3579091732649990471688),(1166,9298203974172413624516),(1171,563017030140919888),(1177,7674566190327542120583),(1181,4685909894469454905366),(1188,563009333559525456),(1191,53332622934078),(1193,34088417640468),(1195,1135030266232430748),(1197,68727664902206),(1200,255044061059598031454329839623),(1206,99135717629532080812924953),(1209,14021128846212858519629),(1211,68726725247024),(1214,17249067132),(1215,17248010364),(1216,1013431975707648145),(1220,3481929),(1223,34088551882790),(1225,1860056471401062438),(1230,9335097462319832473764),(1232,3579091732646768836616),(1233,2287643984011888607240),(1235,1950114167680049193),(1236,1026935627428962436),(1239,117661166788679),(1244,11437445226701668032534),(1247,16980353230),(1248,108312969494662),(1255,15385147562958699012137),(1259,138551150108828),(1260,123708212748441),(1264,17114603677),(1265,9664077865),(1266,125908041670854),(1267,8781650092015966797969),(1271,16980385976),(1274,119696643221686663911120925),(1276,1153061709319626942),(1283,1585336894333083677),(1290,13134545706772720951337),(1294,1823973793681547270),(1295,62871559003799854209179781),(1298,208915598639163),(1300,3320778767723590647824),(1305,1153061709319749815),(1309,12101424440460527869977),(1311,1711436586065633325),(1312,21475876923),(1318,184667377609375761),(1323,563017030408970281),(1324,69827176415294),(1326,1445681871416770568),(1327,279249567927812104),(1331,69825297104955),(1332,2302014),(1336,1026936177184374916),(1338,279245718563225617),(1340,563017030140936221),(1341,55011880739633654970171446),(1343,563017030140674077),(1344,1824027674583752780),(1345,7674638256168252833927),(1347,3854113441943198152676959230550089),(1352,572025878662799389),(1353,1135033013870600340),(1357,210564999929897),(1361,4685936895723636596744),(1365,123707340300424),(1369,139654889996472),(1372,6287802019076571733857219320627204),(1374,31133566489232894025179177),(1376,21475205137),(1382,1585320401457192977),(1383,905324690909896837),(1384,17114603704),(1385,828750302635278483),(1386,1035950524204638342),(1387,2693503884329522348049),(1388,139103322013844),(1402,8153897781426362400790),(1404,828750302635262087),(1408,100615448576132),(1409,12282159236),(1413,1842020078028251140),(1414,33249260510085932839911446),(1415,140204511453359),(1422,563003285842878486),(1426,14765670533),(1429,120959769223301),(1431,17114521753),(1434,125908175888532),(1436,1139548160517439645),(1438,17181745353),(1439,118211594543254),(1448,38388006895679899986894865),(1452,17114661089),(1453,140202833682577),(1456,130307430326444),(1457,14899929223),(1463,9445746396616359248073),(1470,169328482099220),(1472,139102315061401),(1473,1153060607593439420),(1479,1013430876330598560),(1480,140754468610253),(1488,436896997912944662),(1493,9298203974172413665476),(1496,855785096552194183),(1498,17114833080),(1499,139103322128580),(1500,1013411083510292628),(1501,887310291930628229),(1502,125907571761305),(1504,936859236700397701),(1506,1837528577726980174),(1510,123709689569481),(1511,9445881522748464226476),(1517,31133566520765789206003734),(1518,69827377741886),(1528,1585335794821365789),(1530,125907571605652),(1534,139103321907353),(1535,16980443361),(1537,3800484176835083935785),(1538,1153045214430617760),(1541,109957673000977),(1546,11400659863432038375468),(1547,21475876919),(1549,123709689569425),(1550,1771072099553237975057),(1551,193520556818509),(1554,126452360929359),(1557,222122824097833),(1558,124833028351988749761298454),(1560,3800421130838347161625),(1562,1783478785128718412),(1564,120959769190533),(1565,990906280721301637),(1566,4612122919274463797284),(1567,11437445230550093045801),(1569,103367843486942513972305945),(1577,124826276812127629019258942),(1580,1585335794821341257),(1581,17181368473),(1582,391847256133115929),(1584,314474553005990655443782287404),(1587,454892702778392617),(1591,14899929235),(1595,12618144960200965808201),(1597,122060220285060),(1599,222109872152620),(1601,125908846616709),(1606,1387164214124421140),(1608,119996218165268932454457362),(1611,118211392716932),(1612,88520953921552),(1614,93695551441256352915464217),(1617,1387164214124494893),(1629,12349063264),(1630,70126184003803232857030790),(1631,3800421132487614603289),(1632,27204041026120535947534340),(1637,32644797613766874663034916),(1638,31133160660864922755940356),(1641,1153060609606402205),(1642,6493961058811382956168),(1650,17180311576),(1652,14698602646),(1653,100616052613256),(1656,93394131737687874263891990),(1657,16980336836),(1661,15570509876),(1662,69827176546359),(1664,69517920537732897281859625),(1668,1153060607929049248),(1672,3726571094801937276948),(1674,1153061709319602366),(1675,123708548292741),(1676,391843407707971604),(1678,125908712800453),(1679,93997782959210404992327709),(1680,391843407708004377),(1681,3468379728163981434902),(1682,950363987329343654),(1691,1585320400316342301),(1692,175930383654953),(1693,13209454080476500992079),(1694,139098489159708),(1698,119860794826897),(1699,15052980062794308763721),(1700,1044949476249731207),(1701,14942101404230292226054),(1708,572013783833567273),(1711,1265581320789745743),(1715,563005484932898857),(1717,4686035998007800291353),(1722,572025878663061559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733717 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dac3dd803905e1 0x143e287810fbe 0x225437c40398f9e 0x1d6417a8123159a) (w 0x1f5c05981b10f5e 0x1f143e78781099e 0x1eec00080050072 0x5448941198fbe)) (q (w 0xbd467586cf00a6 0x1f5c4d780b30f5e 0x143e28001099e 0x1f3c3dd87810fbe) (w 0x1eba01cc1190072 0x1f5c3b580b3822e 0x45e00287c50002 0xd2c17e89f9137d))) (q (q (w 0x18a400081170233 0x1e9208bc7810072 0x1d8c3bb8d210232 0xe43148001022e) (w 0xd5208bc0050f8a 0xbec0f8833110f2 0xbc43d78bb506ae 0x316c08b80390c52)) (q (w 0x45e01c8629022e 0x1d6208cc0050f89 0xd7c36787d10176 0x2ee690876b05f6) (w 0xcdc19980e50195 0x77c4c78b7d013e 0x23c05d81f30a8e 0x1f5c3ee89af0942)))) (q (q (q (w 0x45c08c8005052e 0xa204fc7af0002 0x43c08986fb1a6e 0x26bc3f3808f049e) (w 0x38400087d7000a 0x45c08c87dd0ed6 0xd2c091816e8177 0x26bc04784c70f42)) (q (w 0x2ec17a87d70fba 0x4002809f0232 0x1eec3c081170072 0x133c3ef40398f9e) (w 0x27e0e38110811f 0x6fc06b8bf50fa1 0x1ebc3c180ad006e 0x46401c808f0fbe))) (q (q (w 0x2ed40fe8326806f 0x34843d886290b8a 0x213c147408f827a 0xa1400940ad864e) (w 0x300c63387170666 0x25f459e87d1134e 0x2b400082970fae 0xe401b808f0f5e)) (q (w 0x44c03e40138232 0x348c0f4894f0d82 0x27c3ef84cf03c6 0x21dc0d34037871e) (w 0x1d644f188a90dc6 0x1f4436781230392 0x1dac26782f5005e 0xde01b838f0fbe))))) (q (q (q (q (w 0xc7c4fc827b009d 0x1f744be834b1466 0x46401c8013006e 0xde69087ae8027) (w 0xdc19382590ed5 0x2a46b380ae809f 0x1f60f9898f0666 0x1dac03e802f0fa1)) (q (w 0xdc02787d70f5e 0x46400984a10072 0x13341ea40378002 0x22ec0558247001e) (w 0xd6c0a4850117e2 0x1ac432e86fb1102 0xe9c070824f0c8e 0x3a44f1400f8942))) (q (q (w 0xe3c4e786b106b6 0x3c3b58bbd0fa2 0x4c25081190072 0x3e3e78781006e) (w 0x4e40b8c1b1031 0x1f5c3e280b30f75 0x20d201bc001000a 0x1abc3498355103e)) (q (w 0x147c33b808a8073 0xb3401c80570fa2 0x1f5c3f381130216 0x8e201cc2f30002) (w 0x2c2c33086bf1312 0x3444032809f0292 0x1eec4d787e70072 0x38401b87d70f8a)))) (q (q (q (w 0x10d201bc001000a 0x14746028b911836 0x27bc39681531a12 0x6cc0094039896a) (w 0xb9414a89528027 0x236c5d880410662 0x2ee4555812301ae 0x18b401c404185ea)) (q (w 0x39c65d40398fba 0x18c52e86e2809f 0x7cc009875913c6 0x1f5c27d804f05f6) (w 0x13ec02781730002 0x1dac01c85e90f76 0x1eba009c00f006e 0xdc3b580130082))) (q (q (w 0x1a41054013801e 0x17140fe856f02a6 0x18b425a89ef0e5a 0x111461d8108806f) (w 0x145415f8bb715aa 0xa845e68bfd06ba 0xc9c3e88069006e 0x1cb42e280d70ade)) (q (w 0x1f7431687d7096a 0x3c0098001000a 0x1ebc5ac80b0806f 0x4c1938037001e) (w 0x172a01cc013071e 0x13e2b780fd03fa 0x15f461f871704f9 0x7cc2948d1f0b5a)))))) (q (q (q (q (q (w 0x1f5c3e287af0fa2 0x3c0008005009e 0x13e01c80370026 0x103400e85550211) (w 0x27941e08a930796 0x2f3428485110966 0x12b41b68b3d0182 0x2904475401d8ade)) (q (w 0x305424d84a30d62 0x323452b88c70a5a 0x173c00e87d10392 0x43eb85e90fbe) (w 0x23e200ec76b01c2 0x323444f86b116b6 0x743158b3d0fa2 0x1f14020876b01c2))) (q (q (w 0x4c01b8039009e 0x3e3c0800f000a 0xc1c67980f30795 0xb40c4401386ba) (w 0x2eaa00ec103011a 0xdb41e084550b76 0x1fa420a8d48805b 0xdb454980d7103a)) (q (w 0x6ac08e80ea806f 0x1060d680788073 0xdc2027cb2b0429 0x1e607c84571656) (w 0x208a03ec4a70a01 0x344263881b01ae 0x454045c7df12fe 0x1f7400087d70a82)))) (q (q (q (w 0x4cc09f800a811b 0x7ec07787d10c22 0x1c543a486750c16 0x1bac31a863d0baa) (w 0xf4402980150dd2 0x11a41c080e301b6 0x195410c87f70d8e 0x2e843d78171099e)) (q (w 0x349418d408f8f76 0xc0c5b082011036 0x81c66984c705ee 0x176c06888390dee) (w 0x1f5c04787df12fe 0x1ebc1c782f30002 0x23e3ee84c1011a 0x75c4ce85b5062d))) (q (q (w 0xc8c05f86f1068e 0x9bc47e40a985e6 0x6b401382410de2 0x133c3af801500ee) (w 0x1bdc1a140278c0a 0x147c01387df12fe 0x42c30880a90fa2 0xe3c4d787bb011e)) (q (w 0x1ebc00087d705e6 0x1f7400784c1011a 0x9e00287c50f9e 0x13c3e880951035) (w 0x5c402384cf0f76 0x1f7426080010fae 0x3c3ee84c10116 0x9c3e780050f8a))))) (q (q (q (q (w 0x1d640098a148117 0x25410e8a4d0e1a 0x13c00587d10392 0x11c26787bb006a) (w 0x184400087d702e2 0x1f74260808d0f5e 0x72414a8cca8027 0x7c413c87d105d2)) (q (w 0x1bdc5e78cd30af2 0x25fc2ed88390696 0x42c08780130fbe 0x2343d780270116) (w 0x13043e780010fae 0x3c00287c50fba 0x3e417d80388027 0xdc404b8328804f))) (q (q (w 0x3e4000861300f2 0x1ebc3248d3c806b 0x208c4bf8027006a 0x4c3b580f91702) (w 0x1f5c3e787dd0982 0x1f1400781710002 0x5fc3ee4013800a 0x14f2009c00f0026)) (q (w 0x40c0ee83770586 0x1fc039800a806b 0x32f41c8889a8073 0x1c401c802d077a) (w 0xb6193800106da 0x7201ccb010699 0x6b4308803900ee 0xbcc00985e9001e)))) (q (q (q (w 0x11e0338146803b 0x2e8436386b91a8d 0xa5c08a822b0de6 0xa4197868880cf) (w 0x63c07180db0c6e 0x45468c86f303ee 0x125401a4071852e 0x51c3e880c50646)) (q (w 0x43eb85e908fa 0x25242bd87d0806b 0x1d6424e841b027e 0x14c02c80610052) (w 0x1f5c01280db006a 0x169c02440258002 0x230c49386f90b22 0x16e424e841b18b2))) (q (q (w 0x216442d802903da 0x94085810f0226 0x1ebc17986110072 0x643ef84c700e2) (w 0x3c00989af026e 0x143e280010fae 0x18448940258f76 0x1ebc00e8759002a)) (q (w 0x940bb8067092a 0x1eec09b80190fbe 0x43eb8013135e 0x663e780050f8a) (w 0x12740c380c5008d 0x7658e8387199a 0x7e42cc80490d25 0x221431b871f1946))))))) (q (q (q (q (q (q (w 0x147c14b8c350d0e 0x1d043548ab8804b 0x15ec67885f11946 0x18fa01ac297093a) (w 0xd41e1802512c2 0x23441e583f3003a 0x38c06d83370f7e 0x1f7c58e818f01ae)) (q (w 0x150408a8d1918ba 0xe3c01687af0fa2 0x1f143e78019074e 0x3c00080050fae) (w 0x224200cc0130bd2 0xa400ec49d0836 0x194026810f0226 0x3302012c0010fae))) (q (q (w 0x5dc0da87f7093a 0x194012817d013e 0x1f5c00989af0f76 0x9600287c50002) (w 0x16d41a581810179 0x24740fe8a93006e 0x15bc46f8495097e 0x4f4000836d009e)) (q (w 0x1d6402087ae8053 0xd543718c9d0662 0x1f5c00786b10d42 0x1f1426787df0002) (w 0xa43e8852d000a 0x3c26384cf0fbe 0x4c00287c50bd2 0x57437d4029804a)))) (q (q (q (w 0x125425f85011526 0xf0a016c5e9009e 0x1bec38882ef1a76 0x30f424e852d0cba) (w 0x5f401687d10392 0x1f143e780250052 0x400280190fae 0x1daa00cc013001e)) (q (w 0x9600c800f004e 0x28407b80cd0341 0x5c27b8015112e 0x55c1b480530796) (w 0x1f7c08587d10356 0xa5c0068547157a 0x1eec3b580f902e2 0x3437e87ae801b))) (q (q (w 0x1f1400087d7004a 0x21ac00287cf0026 0x3c00c876b01f2 0xbd44dc87ae801b) (w 0x6dc0ab815f0216 0x1a8437187590102 0x1f441b2852d0d62 0x1dac07c800d005e)) (q (w 0x3c00080190fae 0xbec1db400d8026 0x14e412a81e4802b 0x320c68e8c050b86) (w 0x12dc22b85bb10d6 0x181c4f087de802f 0xec200cc0150ed6 0x36c20a873d0d96))))) (q (q (q (q (w 0x52428b806b11ae 0x131c26984d500ba 0x1ea012c06109f6 0xcec19a80ef1a96) (w 0x1fdc52c810b021e 0x173c03080250702 0x1545928378804b 0x145c4c08c1b1206)) (q (w 0x4cc0284027896e 0x9c26e83210016 0x943ac8151073e 0x2b443e887df035e) (w 0x643d782f300ae 0x12dc0b880150ed6 0x43eb89af010a 0x3400287c50f76))) (q (q (w 0x1aca00cc013001e 0x6e14486e30036 0x2a0c49986f10451 0x347404982bd0022) (w 0x26c30e83cb1836 0x4cc00d875902a2 0x1ebc09e84b7035e 0x463e887d7197e)) (q (w 0x1f440088c830015 0x69405c4011896e 0x25b41b0858d18ee 0x1b24372871103ea) (w 0x1f7c008852d0c9a 0x1f5c042806513c2 0x2af43e840118002 0x97417a80170f5e)))) (q (q (q (w 0x3e40dc89d9076e 0x1eec00c80110ed6 0x12dc00985e9135e 0x43eb800f001a) (w 0x1f7a008c0050f8a 0x2d643d7876b0c0e 0x4e193838f002a 0x2e3c218830701fd)) (q (w 0x12dc3718759035e 0x1ac40428d170016 0x4c02787d1038a 0x3425b87c50022) (w 0x59a002c00f000a 0x7b413f400d89a2 0x147c1bf8bdb161a 0x4645f890c801f))) (q (q (w 0x1eea009c4470015 0x2cfc4df4015818e 0x2c036809c802f 0x12744374019943e) (w 0x120c21e81608037 0x1fec264843b0ba2 0x20844818194804b 0x6bc25b85e1171e)) (q (w 0x666a28018804f 0xa609280d305b1 0xb656c87210e61 0x10a01ac12b05a1) (w 0xde002850d0eba 0x80c59c40398fba 0x80c05a4041800a 0x10605280050082)))))) (q (q (q (q (q (w 0x9c2021cd010f75 0x1ebc023c005005e 0xd7c01780010086 0x1d745da87de8093) (w 0x12600287c50092 0x208404b8041046d 0x12d40168ad90e62 0x1444180490f9e)) (q (w 0xc32016c7dd0072 0xef201cc0050066 0xbb41ca856f007e 0xe2201fc00506da) (w 0x41c1b940098012 0xfc00080208083 0xb6016876a8043 0x95c5038d3705bd))) (q (q (w 0x198c33286b50e06 0x13601f87ba8093 0x35c0858017111d 0x1f5c024814908da) (w 0x13403287810fbe 0x40108441045e 0x1f7401680a3000a 0x72c29740178072)) (q (w 0x86002842b13de 0x8ca026c0050689 0x62c11f822704ea 0xc8c01981db03d6) (w 0x15043d2404f800a 0x4028c7b90f6a 0x1fdc37c801080a7 0x1ebc62181150ff6)))) (q (q (q (w 0x1f5c26781e906fe 0x13c02987cf0f02 0xc8c1418299009a 0x1f1401680010066) (w 0x143ee8021002e 0x13604c846c8023 0x142a082cb0f5d 0x13c2b787ba809f)) (q (w 0x843e780010fae 0x1e040248292809f 0x32fc3d781bb0506 0x43eb800500ca) (w 0x5541a081e080a7 0x7ac0dd82c11606 0x14c3e68cbf0f52 0xb40008011009e))) (q (q (w 0x1f7401080170f8a 0x213c3ef4011800a 0x1f7a010c7bb0ade 0x32fc01983231156) (w 0xa743d7404f800a 0x44010804f0fbe 0x5c3e287dd005a 0x4600087d7000a)) (q (w 0xa2406e40179aea 0x1f12010c41f00c6 0x140204015802a 0x8c462c8a80805b) (w 0x1a043ff899310c6 0x268c0a4810d0cf2 0x1940f98aa314d2 0x256a020c0050672))))) (q (q (q (q (w 0xffc251847b05fe 0xb5c3d388ff14be 0x13e2e781f30672 0xd600288830069) (w 0x47c0b580c318f5 0x1dbc317850c80ab 0x1402a4059800a 0x5ac009862e80ab)) (q (w 0x18143b5850d023e 0x110401680110bd2 0x1daa009c005007e 0x442f4805900aa) (w 0x4e009803f005a 0x29c5b18c6f0015 0xfc0098055841a 0x226a009c7c5005a))) (q (q (w 0x11041698235192e 0x2a443bb4059800a 0x1dfa02ec7b500b2 0x173c020805914fe) (w 0x1643bd40418672 0x19402087cd009e 0x33a4210404180ba 0x11b40a4810b01ae)) (q (w 0x19402c87750092 0x1043d687a50f52 0x110400085e90a4a 0x440168039007e) (w 0x106016803f00aa 0x13d402c89070841 0x110400087df02da 0xb402080550bd2)))) (q (q (q (w 0x4c3e28011007e 0xb664c80748027 0xfe0f988bd05a9 0x15bc02584ad1799) (w 0x2b5a020c00506da 0x1d74367875913c6 0x1f3c020876b0f76 0xe400981f3002e)) (q (w 0x20aa00bc0050672 0x6cc0ac815f029a 0x35d444187cf0eba 0x400880170ed2) (w 0x1f3a00bc0050026 0x1d1c65f87bb0082 0xce400087d70022 0x5e01c8013002e))) (q (q (w 0x1d62017c02f0ed5 0x220c3ae80050306 0x1eec3b580050042 0x8601c8013005e) (w 0x1dac002875d1975 0x43eb80170042 0x255c1bd812e802f 0x1154618802b0016)) (q (w 0x2eac2dd8b35047a 0x15bc02580410562 0x1400885e906da 0xbe3ff8c2c8043) (w 0x5c65f80210f75 0x43eb80390026 0x70c63f40138f5e 0x1b4c1e18b0b14b2)))))))) (q (q (q (q (q (q (q (w 0x3409b801d0fee 0x173c1bf8065099e 0x5e126800a801b 0x140dd81eb0011) (w 0xb0402b87c50013 0x1400981bb03d6 0x216c0968016803b 0x140dd81eb0696)) (q (w 0x6ec46f87ba802f 0x1daa010c0050026 0x1f7a01cc013008e 0x43eb800d002e) (w 0xb0400880210072 0x6ec00e805703d6 0x221200bc0050026 0xf741e784231582))) (q (q (w 0x94451d83ad1482 0x20a44c486b518ee 0x198433187fb115a 0xaec3ef82930cb6) (w 0x1eec3e789af00ca 0x40dd876b0fae 0x2400e8021800a 0x6ec46f81eb0582)) (q (w 0x15c0088047002e 0x18e2008c0050026 0x29fc1aa86af0b56 0x2be4130800a8027) (w 0x5e0028773036e 0xa0200ec6291a29 0x2441c889e704e6 0x179418389330796)))) (q (q (q (w 0xe600281ad0112 0x6a2020c0050345 0x140de4047800a 0xae002802a8093) (w 0x72a025c00501e9 0x14083404f800a 0x15e00281ea80ab 0x220a02ec0050411)) (q (w 0x141074061800a 0x19e002879680c7 0x33ea035c0050421 0x1410d406d800a) (w 0x1ce002822080e3 0x89a03ac0050449 0x141174077800a 0x1ee002832c80f3))) (q (q (w 0x21a003c005000d 0x14122407f800a 0x216002824c8103 0x1432043c0050191) (w 0x14129408b800a 0x23e002825a811b 0xa4a048c0050625 0x1414e4093800a)) (q (w 0x25e00280f0812b 0xa8a04cc005053d 0x14152409b800a 0x27e00282aa813b) (w 0xaca050c0050559 0x1415a40a3800a 0x29e00282ba814b 0xb1a054c0050589))))) (q (q (q (q (w 0x1416440ab800a 0x2be00282ca815b 0xb4a058c0050299 0x1414140b3800a) (w 0x2e600281ba816b 0x1d7205dc0050209 0x1401e40bd800a 0x2260028088807b)) (q (w 0x8fa019c0050065 0x140e940bf800a 0x30e00283828183 0xcaa062c00501d9) (w 0x1407d40c7800a 0x32e002819c8193 0x402066c00502f5 0x1409c40d1800a))) (q (q (w 0x36e002838a81a7 0x2a002c00502d5 0x1c4c567882b15a6 0x38601989ee81bb) (w 0x29c2071c9d70425 0x140928bbb0052 0x44220806100e6 0xa60468058800b)) (q (w 0x34dc06f818d13e9 0x2a02cc8630616 0x2a039c0a3010e 0x102043c04b00aa) (w 0x18a06fc0550182 0x37c005804b0262 0x12e02b82f301a6 0x1ffc32f865900b1)))) (q (q (q (w 0x16635786b30d6a 0x2c02a80c10091 0x1c2c62c40498146 0x81404340a38a4e) (w 0x1722043c06305ca 0x306302862f0066 0x1eea069c0110fa1 0x1daa072c03306c6)) (q (w 0x16460b40e7806e 0x2d407383390f02 0x1f1407287af0066 0x1f3c06087c50096) (w 0x11040158a708097 0x61405040598022 0x1d8c03680bd02be 0xa402c807f0732))) (q (q (w 0x1104025802b0166 0x2a443b040298022 0x2d603f87dd0eb6 0x2acc060c011017a) (w 0x12c04680090c0a 0x23603f876a8013 0x12c00480e7806e 0x1e92004c0110052)) (q (w 0xdc01a87dd1522 0x243bb807f0ec6 0x26008804b0052 0x4402580bd0119) (w 0x1fc09087608053 0x172c050818502be 0x125406d83990052 0xac03c80b300b2)))))) (q (q (q (q (q (w 0x241d384410096 0x2e406040298022 0x15c06d8388806b 0x12c01a8005016a) (w 0x39a002c011000e 0x12c01480050022 0xa42002c009074e 0x1e9c0e088ff0af6)) (q (w 0x7cc19c85cf12b6 0x1f1400287ce8013 0x81403b8048800b 0xb82014c2f30402) (w 0x65c00740358de2 0x1dc0ad810b008a 0xc4403787bb045a 0x2c1b185cb013a))) (q (q (w 0x27c01e85bf0152 0x1f5c3e8803300ba 0x1eea007c0110002 0x42c629815b0106) (w 0x1254280893b0df2 0x1dac0308339001e 0x426787dd0fae 0x1f5a007c0050066)) (q (w 0x4002800f0a82 0xa40658034801f 0xcc3ee87af00ae 0x18bc045400f801e) (w 0x3c2f486050ed6 0xa600780051ad6 0x1cdc40a8a3f0515 0x302c1e18c530d22)))) (q (q (q (w 0x59c09b83310b2a 0x2a1c2a1875f0146 0x316c3dd89af0ed6 0x18bc28f8057071e) (w 0x18143e887d70f5e 0x400284cf08be 0x3c2e785e90066 0x372007c0110052)) (q (w 0x42c57a40298356 0x1c8c61c80358872 0xd40ad40379126 0x1b5a01ac45d00e2) (w 0x11660f807d1922 0x133c14281e30d81 0x218c45780448093 0x1ad41fa88290cbe))) (q (q (w 0x1a2469c86af0d66 0x12426781e914ce 0x1c3c0c2803c808b 0x140401286f88093) (w 0x9626788eb18c2 0x79a025ca9b04d5 0x16fc054805980ea 0x1760088c3908ae)) (q (w 0x292037c0610ed5 0x1f5c6ac87af06e2 0x133c05e805d006e 0x1dac00880010a46) (w 0x2bc3d7403780de 0x4400083290086 0x3c00287dd006e 0x79c2fc803c806f))))) (q (q (q (q (w 0x15c0358075008e 0x10e00880990172 0x26844578c1f1451 0x357c02d88290e06) (w 0x324431b865b0cca 0x2fc198804514ea 0x1ebc02180d700aa 0x1e042a0876503d2)) (q (w 0xe9c3eb87dd0136 0x10e0088001099e 0xb3408a804d00a1 0x196a022c005099e) (w 0x2a1c049833118a6 0x1ef402b80b900ca 0x133c3e987d90f62 0x1eea023c0110002))) (q (q (w 0x10c022804700a6 0x40078005006e 0x10e3178ce4806f 0x1dac05e80610059) (w 0x21d43a488630a9e 0x18141d3804316a2 0x17a40078005099e 0x35d4002402d806e)) (q (w 0x5c05b87528087 0x5e53d87a50f5a 0x30c4e080ab0069 0x5c02b80ad02f2) (w 0x440008061000e 0x125401e81e6802f 0xac04782db00ea 0x1d8402b8a790eb6)))) (q (q (q (w 0xb40218067002e 0x173c0078005099e 0x212a00bc011006e 0x1a34334801b004a) (w 0xfcc5ee833518fe 0x21ac4038a570796 0x1eb40b8802b11a2 0x35ac2e78a7b0f56)) (q (w 0x6e00884cf0096 0x181400d862f0131 0x6e00285e90002 0x35ac3d2800d0f59) (w 0x1ddc006877e804b 0xb62e784cf14f2 0x33543aa800d0ead 0xcc4170826d04ee))) (q (q (w 0x2964011801f085a 0x1d403181e70216 0xb4015808f0102 0x6c01280570172) (w 0x3c00284cf002e 0x4401b85cf0002 0x362df8a70800b 0x21a002c0050f9d)) (q (w 0xac013400f80ae 0x6e1d38014802f 0x7e3e280970009 0x45ff801b0651) (w 0x309426b401b8022 0x33f452c84a30936 0x1427d83390f4e 0x3843ee80310b9e))))))) (q (q (q (q (q (w 0x1e0400087c5000a 0x240184023803e 0x1e04011801b0fba 0x1f5c06984fb003e) (w 0x263e280050002 0x3740ac80b10e69 0x1840d9815f15f2 0x164020401b8022)) (q (w 0x36436b401f8022 0x134c2bd86b3178a 0x256c479835509aa 0x34c2e7800914b2) (w 0x1405e801a8047 0xea45b782f88037 0x1a40278b8308aa 0x18b44f7872d096a))) (q (q (w 0x1f5a012c011000a 0x1dac08a8001007e 0x9e19c80090036 0x256c3d3838d19f9) (w 0x173c00087d7031e 0xce4004811501a6 0x12e426386ee805b 0x117401e83791352)) (q (w 0x1e0425b802b002e 0xce40138033005a 0x6c3b58009022a 0x4400280250fba) (w 0x3c0038b00804f 0x2e402b838f01be 0x4401387af000f 0xb840718072801f)))) (q (q (q (w 0x2e402b8001010a 0xb41988022805b 0x13ec01080170f02 0x6c3b5800908be) (w 0x1ebc00280250fba 0x32002c00f004e 0x4417d809d0192 0x3600287de8013)) (q (w 0x56a007c0c500d9 0x255c2d1401780c2 0x1ec4eb803d0c4e 0x6ac41581970332) (w 0x245da815f00c2 0x2b44000806106c6 0xcc00b800d0066 0x22ca004c033001e))) (q (q (w 0x14cc538842101a2 0x3e22085cb02da 0x33c22e8b0f1135 0x26004876a802f) (w 0x3a00dc97d0b91 0x6a007c0110002 0x241a00dc00d0066 0x17a4007805509ea)) (q (w 0x21541d1400f89f6 0x2e8423e86d70bb2 0x1f144d78115026e 0x1f5c28f80a3001e) (w 0x141d380010fa2 0xcc00680090022 0x263d780e50036 0x340048ad10f9d))))) (q (q (q (q (w 0x1e00880070066 0x344be808b0ed5 0xcdc0f780128013 0x133406a400f800e) (w 0x28942f785d1110a 0x25dc40188630af6 0x1b8c14486b10d6a 0x98c00384a11ace)) (q (w 0x1f440148781001e 0x2cbc3e287af0022 0x1eec3e7876b017a 0x7a004c00d0012) (w 0x18406380cd0092 0x2e404a87bb0ed6 0x3400480570002 0x1dac00680bb000e))) (q (q (w 0x1c1448c1c8013 0x1c008807e801f 0x6401c800a8027 0x2f040d684f70112) (w 0x21ac4688d450796 0xc0416a400b8056 0x30ac35787ff005e 0x1c00281f30e4a)) (q (w 0x744b987dc8033 0xcc43f487071006 0x97c1e6849f0cba 0x6450e86d30286) (w 0x1d6400587810076 0x16bc1c2800f06f6 0x4543eb81f31862 0x4c3e887af0002)))) (q (q (q (w 0x44003800d0012 0x2543ee400b8f9e 0x7c1b78016801f 0x1c02b802b0102) (w 0x4c1a5802c8027 0x2c00785e90172 0x2e3dd8007001a 0x278c3ac805f0281)) (q (w 0x35c3eb8b5b000e 0x1ebc00a80030002 0x2c0068009027a 0x1eec005800d014e) (w 0x1c65f807e8007 0x2f41be40098022 0xc1d3876b0002 0xbc2005c0070022))) (q (q (w 0x1f3c001800b0012 0x1f7c048876a8013 0x23bc42d400b800a 0x2e404a87d70fba) (w 0x1f443ef807f0002 0x2c03287af00ae 0x1400187cf0012 0x1712004c011000e)) (q (w 0x44000862b0652 0xe9c00487df000e 0x50006 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h96 h106 h108 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2733717 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z967,(R u101 Z1985 101),(R Z3209 u122 122)⟩,⟨Z185,Z1182,(R u37 Z2296 37),Z3514⟩,⟨Z502,(R u21 Z1462 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3763⟩,⟨Z710,Z1774,(R (R Z2776 u53 53) u56 56),(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1014 u28 28) u52 52),(R Z2034 u56 56),(R Z3259 u123 123)⟩,⟨(R u79 Z335 79),(R u121 Z1265 121),Z2345,Z3574⟩,⟨(R u79 Z543 79),Z1544,(R u121 Z2516 121),Z3821⟩,⟨(R u79 Z772 79),(R Z1813 u97 97),Z2852,Z4048⟩⟩,⟨⟨(R u65 Z117 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 (R u106 Z2093 106) 121),Z3328⟩,⟨Z406,Z1328,(R u106 Z2374 106),Z3645⟩,⟨(R (R Z586 u16 16) u28 28),(R u79 Z1591 79),Z2613,Z3879⟩,⟨Z894,(R Z1870 u108 108),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4124⟩⟩,⟨⟨Z159,Z1129,Z2185,Z3436⟩,⟨Z471,(R Z1389 u123 123),Z2414,Z3696⟩,⟨(R (R Z639 u5 5) u15 15),Z1728,(R Z2646 u123 123),Z3924⟩,⟨Z927,(R u101 Z1933 101),(R u121 Z3143 121),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z972,(R u101 Z1995 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z247,(R u32 Z1199 32),(R u101 Z2310 101),Z3521⟩,⟨Z506,(R u85 Z1481 85),Z2464,Z3780⟩,⟨Z719,(R Z1788 u33 33),Z2799,Z4024⟩⟩,⟨⟨(R u65 Z70 65),Z1021,Z2046,(R u124 Z3291 124)⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),(R u106 Z2356 106),Z3579⟩,⟨Z547,(R Z1548 u96 96),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨(R u79 Z776 79),Z1822,(R u57 Z2924 57),Z4056⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1080 21),(R u121 Z2106 121),Z3337⟩,⟨(R u65 Z437 65),(R Z1339 u122 122),Z2383,Z3653⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1597,(R Z2620 u59 59),Z3885⟩,⟨Z898,(R u101 Z1895 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4132⟩⟩,⟨⟨Z172,(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨(R Z484 u42 42),(R Z1393 u123 123),(R u79 Z2418 79),Z3721⟩,⟨(R u79 Z648 79),Z1750,(R u124 Z2681 124),Z3933⟩,⟨(R Z933 u81 81),(R u101 Z1937 101),Z3158,(R Z933 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z983 u81 81),(R u101 Z2000 101),Z3240⟩,⟨Z287,(R (R Z1233 u96 96) u120 120),(R u101 Z2320 101),Z3551⟩,⟨Z520,(R u85 Z1488 85),Z2477,Z3786⟩,⟨Z723,Z1798,Z2806,(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z90 1),Z1031,Z2055,Z3317⟩,⟨Z394,(R (R Z1309 u28 28) u30 30),(R u106 Z2362 106),Z3615⟩,⟨Z554,Z1553,Z2580,Z3861⟩,⟨(R u79 Z808 79),(R (R Z1844 u44 44) u52 52),(R u57 Z2928 57),Z4063⟩⟩,⟨⟨Z139,(R u85 Z1104 85),(R u106 Z2152 106),Z3372⟩,⟨(R u65 Z447 65),(R (R Z1364 u28 28) u59 59),Z2390,Z3660⟩,⟨Z599,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2632,Z3900⟩,⟨(R Z908 u17 17),(R u37 Z1907 37),(R u57 Z3111 57),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨Z176,(R u85 Z1158 85),(R (R Z2219 u108 108) u123 123),Z3456⟩,⟨Z491,Z1428,Z2425,Z3742⟩,⟨Z671,Z1754,(R u124 Z2688 124),Z3943⟩,⟨Z944,Z1957,(R (R (R Z3184 u30 30) u58 58) u64 64),Z944⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1001,Z2020,Z3247⟩,⟨(R Z298 u69 69),(R u57 Z1242 57),Z2333,Z3568⟩,⟨Z532,Z1532,(R Z2484 u108 108),Z3810⟩,⟨(R u79 Z757 79),Z1808,(R (R Z2830 u53 53) u56 56),Z4038⟩⟩,⟨⟨(R u1 Z103 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2064,Z3322⟩,⟨Z402,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2370,Z3620⟩,⟨Z558,(R u32 Z1560 32),(R Z2589 u122 122),Z3874⟩,⟨Z816,(R Z1865 u108 108),(R u121 Z2941 121),Z4107⟩⟩,⟨⟨Z150,(R u85 Z1109 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3427⟩,⟨Z460,Z1369,Z2409,Z3666⟩,⟨(R Z614 u108 108),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2641 u123 123),(R (R Z3914 u56 56) u120 120)⟩,⟨Z923,(R u37 Z1911 37),(R u57 Z3124 57),Z4152⟩⟩,⟨⟨Z180,(R u85 Z1168 85),Z2276,Z3508⟩,⟨(R u106 Z498 106),(R u124 Z1436 124),Z2429,Z3758⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1761 u97 97),Z2753,Z3951⟩,⟨Z956,(R u37 Z1961 37),Z3200,Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z969,(R u101 Z1986 101),(R Z3210 u122 122)⟩,⟨Z187,(R u32 Z1187 32),Z2299,Z3515⟩,⟨(R u106 Z503 106),(R u21 Z1467 21),(R (R Z2459 u16 16) u64 64),Z3764⟩,⟨Z712,Z1775,Z2796,Z4017⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1015 u28 28) u52 52),(R Z2035 u56 56),(R Z3260 u123 123)⟩,⟨Z336,(R u121 Z1268 121),Z2349,Z3575⟩,⟨(R u79 Z544 79),Z1545,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3823⟩,⟨(R u79 Z773 79),(R Z1814 u97 97),(R (R Z2855 u117 117) u120 120),Z4049⟩⟩,⟨⟨(R u65 Z118 65),Z1076,(R u121 (R u106 Z2096 106) 121),Z3331⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),Z2375,Z3649⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1592,(R (R Z2615 u52 52) u59 59),Z3880⟩,⟨Z895,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z3096 124),Z4125⟩⟩,⟨⟨Z160,(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z473,(R Z1390 u123 123),(R u79 Z2415 79),Z3716⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1734 u33 33) u42 42),(R u124 Z2675 124),Z3928⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z3144 121),Z929⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z980,(R u101 Z1996 101),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z270 u5 5),(R Z1205 u56 56),(R u101 Z2311 101),Z3524⟩,⟨Z512,(R u85 Z1482 85),Z2469,Z3782⟩,⟨Z720,(R Z1791 u33 33),(R (R Z2800 u117 117) u120 120),Z4025⟩⟩,⟨⟨(R u65 Z71 65),Z1023,Z2048,(R u124 Z3296 124)⟩,⟨Z365,(R u121 Z1280 121),Z2358,Z3589⟩,⟨Z548,(R Z1549 u96 96),(R (R Z2565 u52 52) u58 58),Z3833⟩,⟨(R u79 Z804 79),(R (R Z1839 u44 44) u52 52),(R u57 Z2925 57),Z4057⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R u121 Z2109 121),Z3339⟩,⟨(R u65 Z440 65),(R Z1340 u122 122),Z2385,Z3654⟩,⟨Z594,(R u79 Z1598 79),Z2623,Z3886⟩,⟨Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4133⟩⟩,⟨⟨Z173,(R u21 Z1144 21),Z2207,Z3449⟩,⟨Z486,Z1422,Z2420,Z3722⟩,⟨Z651,Z1751,(R u124 Z2682 124),(R (R Z3936 u56 56) u120 120)⟩,⟨(R Z934 u81 81),(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64),(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z985 u81 81),Z2009,Z3241⟩,⟨Z288,(R (R Z1234 u96 96) u120 120),Z2325,Z3563⟩,⟨Z521,(R u85 Z1490 85),Z2481,Z3787⟩,⟨(R u79 Z753 79),Z1799,Z2823,Z4032⟩⟩,⟨⟨(R u1 Z91 1),Z1037,(R Z2058 u120 120),Z3318⟩,⟨Z399,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u106 Z2366 106),Z3616⟩,⟨(R u79 Z555 79),(R u32 Z1554 32),Z2583,Z3866⟩,⟨(R u79 Z810 79),Z1845,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4064⟩⟩,⟨⟨Z141,(R u85 Z1106 85),(R u106 Z2161 106),Z3380⟩,⟨(R u65 Z449 65),(R (R Z1365 u28 28) u59 59),Z2394,Z3661⟩,⟨Z603,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2633,Z3902⟩,⟨Z920,(R u37 Z1908 37),(R u57 Z3112 57),Z4146⟩⟩,⟨⟨Z177,(R u85 Z1159 85),(R (R Z2220 u108 108) u123 123),Z3488⟩,⟨(R u106 Z492 106),(R u124 Z1429 124),(R u79 Z2426 79),Z3746⟩,⟨Z678,(R u106 Z1755 106),Z2689,Z3944⟩,⟨Z945,Z1958,Z3186,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1010 u28 28),Z2022,Z3251⟩,⟨(R u79 Z331 79),(R u57 Z1245 57),Z2339,Z3569⟩,⟨(R Z538 u15 15),Z1533,(R Z2486 u108 108),Z3816⟩,⟨(R u79 Z760 79),Z1810,Z2849,Z4040⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1060 85),(R u57 Z2076 57),Z3323⟩,⟨Z403,Z1316,Z2371,Z3635⟩,⟨Z562,(R u32 Z1562 32),(R Z2591 u122 122),Z3875⟩,⟨Z821,(R Z1866 u108 108),(R u121 Z2942 121),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z155,(R u85 Z1111 85),(R (R u106 Z2168 106) u122 122),Z3432⟩,⟨Z462,Z1372,Z2411,Z3668⟩,⟨(R Z615 u108 108),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R Z2642 u123 123),Z3918⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z3132 121),Z4153⟩⟩,⟨⟨Z181,(R u85 Z1170 85),(R u37 Z2278 37),Z3509⟩,⟨Z499,(R u124 Z1440 124),Z2435,Z3759⟩,⟨Z701,Z1765,Z2770,Z3952⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),(R Z3205 u122 122),(R Z957 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z970,(R u101 Z1987 101),Z3211⟩,⟨Z188,(R u32 Z1193 32),(R u101 Z2304 101),Z3517⟩,⟨(R u106 Z504 106),(R Z1470 u30 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3775⟩,⟨Z713,Z1782,Z2797,Z4018⟩⟩,⟨⟨(R u65 Z68 65),Z1017,Z2042,(R Z3262 u123 123)⟩,⟨(R u79 Z344 79),(R u121 Z1271 121),(R Z2351 u42 42),Z3577⟩,⟨(R u79 Z545 79),Z1546,Z2541,Z3824⟩,⟨(R u79 Z774 79),(R Z1817 u97 97),(R (R Z2856 u117 117) u120 120),Z4053⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1077 21),(R u121 (R u106 Z2100 106) 121),Z3333⟩,⟨(R u1 Z417 1),(R Z1337 u122 122),Z2379,Z3651⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1595 79),(R (R Z2616 u52 52) u59 59),Z3881⟩,⟨Z896,(R u101 Z1889 101),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨Z476,(R Z1391 u123 123),Z2416,Z3718⟩,⟨(R u79 Z645 79),(R (R Z1737 u33 33) u42 42),Z2676,Z3931⟩,⟨(R Z930 u81 81),(R u101 Z1935 101),(R u121 Z3150 121),(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨Z35,Z981,(R u101 Z1997 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z284,Z1220,(R u101 Z2316 101),Z3525⟩,⟨Z515,(R u85 Z1484 85),Z2470,Z3783⟩,⟨Z721,Z1796,(R (R Z2802 u117 117) u120 120),Z4026⟩⟩,⟨⟨Z87,Z1028,Z2050,(R u124 Z3302 124)⟩,⟨Z372,(R Z1282 u81 81),Z2359,Z3613⟩,⟨(R u79 Z550 79),(R Z1550 u96 96),(R (R Z2567 u52 52) u58 58),Z3841⟩,⟨(R u79 Z805 79),(R (R Z1842 u44 44) u52 52),(R u57 Z2926 57),Z4058⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1086 21),(R u106 Z2148 106),Z3341⟩,⟨(R u65 Z441 65),Z1341,Z2387,Z3656⟩,⟨Z596,(R u79 Z1599 79),Z2626,Z3895⟩,⟨Z901,Z1905,Z3105,Z4134⟩⟩,⟨⟨Z174,(R u85 Z1156 85),Z2214,Z3452⟩,⟨Z488,Z1423,(R u79 Z2421 79),Z3724⟩,⟨(R u79 Z657 79),(R u106 Z1752 106),Z2683,Z3938⟩,⟨Z936,(R u101 Z1939 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z936⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z989,Z2011,Z3245⟩,⟨Z293,Z1235,Z2329,Z3564⟩,⟨Z522,(R u85 Z1493 85),(R Z2482 u108 108),Z3789⟩,⟨(R u79 Z754 79),Z1800,Z2824,Z4033⟩⟩,⟨⟨(R u1 Z92 1),Z1038,(R Z2060 u120 120),Z3319⟩,⟨Z400,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u106 Z2367 106),Z3618⟩,⟨(R u79 Z556 79),(R u32 Z1557 32),Z2586,Z3868⟩,⟨(R u79 Z812 79),Z1848,(R u121 Z2939 121),Z4105⟩⟩,⟨⟨Z146,(R u85 Z1107 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3412⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),Z2399,Z3663⟩,⟨Z605,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2636,Z3906⟩,⟨Z921,(R u37 Z1909 37),(R u57 Z3117 57),Z4147⟩⟩,⟨⟨Z178,(R u85 Z1166 85),(R (R Z2221 u108 108) u123 123),Z3500⟩,⟨(R u106 Z495 106),(R u124 Z1430 124),(R u79 Z2427 79),Z3752⟩,⟨(R (R Z692 u16 16) u30 30),(R u106 Z1756 106),(R u124 Z2693 124),Z3945⟩,⟨Z946,(R u37 Z1959 37),Z3187,Z946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1011 u28 28) u52 52),Z2026,Z3252⟩,⟨Z333,(R u57 Z1248 57),Z2343,Z3570⟩,⟨(R u79 Z539 79),Z1536,(R Z2487 u108 108),Z3817⟩,⟨(R u79 Z767 79),Z1811,Z2850,Z4043⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1062 85),(R u57 Z2080 57),Z3325⟩,⟨Z404,Z1317,(R u106 Z2372 106),Z3639⟩,⟨Z565,Z1566,(R Z2593 u122 122),Z3876⟩,⟨(R Z829 u96 96),(R Z1868 u108 108),(R u121 Z2943 121),Z4112⟩⟩,⟨⟨Z156,(R u85 Z1112 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3433⟩,⟨Z465,Z1373,(R u79 Z2412 79),Z3670⟩,⟨(R Z616 u108 108),Z1712,(R Z2644 u123 123),Z3922⟩,⟨Z925,(R u37 Z1915 37),(R u121 Z3137 121),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z182,(R u85 Z1171 85),(R u37 Z2287 37),Z3510⟩,⟨(R u106 Z500 106),(R Z1441 u96 96),Z2437,Z3760⟩,⟨Z707,Z1770,Z2771,Z3953⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R Z3206 u122 122),(R Z959 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z971,(R u101 Z1988 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z191,(R u32 Z1196 32),(R u101 Z2307 101),Z3519⟩,⟨(R u106 Z505 106),(R u85 Z1475 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3776⟩,⟨Z718,Z1785,Z2798,Z4022⟩⟩,⟨⟨(R u65 Z69 65),Z1020,Z2044,(R Z3263 u123 123)⟩,⟨(R u79 Z346 79),(R u121 Z1274 121),(R Z2354 u42 42),Z3578⟩,⟨Z546,(R Z1547 u96 96),(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨(R u79 Z775 79),Z1818,(R u57 Z2923 57),Z4055⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1079 21),(R u121 Z2102 121),Z3335⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),Z2382,Z3652⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u79 Z1596 79),(R (R Z2618 u52 52) u59 59),Z3883⟩,⟨Z897,(R u101 Z1891 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4131⟩⟩,⟨⟨Z164,(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3446⟩,⟨(R Z481 u42 42),(R Z1392 u123 123),(R u79 Z2417 79),Z3719⟩,⟨(R u79 Z647 79),(R u106 Z1749 106),Z2677,Z3932⟩,⟨(R Z932 u81 81),(R u101 Z1936 101),(R Z3155 u117 117),(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z982,(R u101 Z1998 101),Z3239⟩,⟨Z285,(R (R Z1230 u96 96) u120 120),(R u101 Z2317 101),Z3546⟩,⟨Z516,(R u85 Z1487 85),Z2471,Z3784⟩,⟨Z722,Z1797,(R (R Z2803 u117 117) u120 120),Z4027⟩⟩,⟨⟨Z88,Z1029,Z2052,(R (R Z3314 u96 96) u120 120)⟩,⟨Z383,Z1288,(R u106 Z2361 106),Z3614⟩,⟨(R u79 Z551 79),(R Z1552 u96 96),Z2579,Z3854⟩,⟨(R u79 Z807 79),(R (R Z1843 u44 44) u52 52),(R u57 Z2927 57),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1103 85),(R u106 Z2150 106),Z3351⟩,⟨(R u65 Z446 65),(R (R Z1363 u28 28) u59 59),Z2388,Z3658⟩,⟨Z597,(R Z1601 u96 96),Z2630,Z3896⟩,⟨Z903,(R u37 Z1906 37),(R u57 Z3106 57),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z175,(R u85 Z1157 85),(R (R Z2217 u108 108) u123 123),Z3454⟩,⟨(R u106 Z489 106),(R u124 Z1424 124),(R u79 Z2424 79),Z3733⟩,⟨(R Z669 u69 69),(R u106 Z1753 106),(R u124 Z2687 124),Z3939⟩,⟨Z941,(R u101 Z1941 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z941⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z990,Z2016,Z3246⟩,⟨(R Z295 u69 69),(R u57 Z1239 57),Z2332,Z3566⟩,⟨Z528,Z1496,(R Z2483 u108 108),Z3792⟩,⟨(R u79 Z756 79),Z1801,(R (R Z2829 u53 53) u56 56),Z4034⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1044 21),(R Z2061 u120 120),Z3321⟩,⟨Z401,(R (R Z1312 u28 28) u58 58),(R u106 Z2368 106),Z3619⟩,⟨(R u79 Z557 79),(R u32 Z1558 32),(R Z2588 u122 122),Z3873⟩,⟨Z814,Z1860,(R u121 Z2940 121),Z4106⟩⟩,⟨⟨Z149,(R u85 Z1108 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3417⟩,⟨Z459,(R Z1367 u59 59),(R Z2404 u15 15),Z3665⟩,⟨(R Z613 u108 108),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2639,Z3911⟩,⟨Z922,(R u37 Z1910 37),(R u57 Z3118 57),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨Z179,(R u85 Z1167 85),(R Z2222 u123 123),Z3505⟩,⟨Z496,(R u124 Z1435 124),(R u79 Z2428 79),Z3756⟩,⟨(R (R Z694 u16 16) u30 30),(R u106 Z1758 106),(R Z2696 u120 120),Z3949⟩,⟨Z954,(R u37 Z1960 37),Z3198,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1013 u28 28) u52 52),Z2029,(R Z3258 u123 123)⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),Z2344,Z3572⟩,⟨Z542,Z1543,(R u57 Z2490 57),Z3820⟩,⟨(R u79 Z771 79),(R Z1812 u97 97),Z2851,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1066 85),(R u57 Z2083 57),Z3327⟩,⟨Z405,Z1326,(R u106 Z2373 106),Z3641⟩,⟨Z567,Z1571,Z2594,Z3878⟩,⟨Z883,(R Z1869 u108 108),(R u121 Z2944 121),Z4113⟩⟩,⟨⟨Z158,Z1128,Z2170,Z3434⟩,⟨Z470,Z1375,Z2413,Z3689⟩,⟨(R Z617 u108 108),Z1724,(R Z2645 u123 123),Z3923⟩,⟨Z926,(R u101 Z1932 101),(R u121 Z3138 121),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z183,Z1180,(R u37 Z2291 37),Z3512⟩,⟨(R u106 Z501 106),Z1447,(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z709,Z1773,Z2773,Z3954⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),(R Z3207 u122 122),(R Z962 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
