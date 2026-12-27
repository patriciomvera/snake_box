import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 1324114368627269638) (lf 40136872591368) (lf 9150666052579047833768)) (node (node (lf 110511187370119) (lf 136350717116456) (lf 110511187370119) (lf 110511187370119)) (lf 4058562945784431820814) (lf 62127843418185) (lf 9445818464106941382832)) (node (lf 46732801122323) (lf 103366241173668) (lf 135254830145746) (lf 141304224686305)) (node (lf 855771900802187406) (lf 106115557105825) (lf 1153045214430625952) (lf 3178801))) (node (node (node (lf 9463472261) (lf 138548129792016) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 745551) (lf 132507057823949)) (node (node (lf 7379454317793767399556) (lf 125357211287616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 62126769446959) (lf 123709085556937) (lf 1859795)) (node (lf 954846693886673028) (lf 12685107379) (lf 16846119067) (lf 3227907)) (node (lf 10625612834976808763408) (lf 11953868503918762827780) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1543626759) (lf 1376296) (lf 1543626759) (lf 1543626759)) (lf 483373) (lf 15906513101) (lf 7584210991)) (node (node (lf 783713206245908614) (lf 126458065109076) (lf 783713206245908614) (lf 783713206245908614)) (lf 132504104607919) (lf 5839151123) (lf 2056315)) (node (lf 13745439023113) (lf 1135012671898730668) (lf 123709890928845) (lf 3178773)) (node (lf 1351717) (lf 1630279) (lf 128108608413863) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 116558836432926) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 16040730831) (lf 62129722499121)) (node (node (lf 7674638256168252850312) (lf 136354743648356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 117112149942421) (lf 139105067180221)) (node (lf 1270064576834265106) (lf 12819325087) (lf 1843297) (lf 3178789)) (node (lf 99517145063557) (lf 127008023060679) (lf 136904835915977) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 1179664) (lf 1106053) (lf 1106053)) (lf 11342766215) (lf 128107132035271) (lf 62129722662989)) (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 53331750363153) (lf 1007667)) (node (lf 46732801122309) (lf 103366241058964) (lf 1794139) (lf 141303956250817)) (node (lf 999903581552459918) (lf 1153027620231151776) (lf 15504023779) (lf 3309873))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (lf 26391030824968) (lf 1794255) (lf 132507057627309)) (node (node (lf 112711552868493) (lf 138551351017536) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446957) (lf 123709085556881) (lf 16712130791)) (node (lf 17044108140563) (lf 16845889723) (lf 68725987057755) (lf 3318163)) (node (lf 106113677910169) (lf 125907840344261) (lf 1062977070778040484) (lf 3260741))) (node (node (node (lf 2582715319200744800263) (lf 1736788) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1532077) (lf 15906611405) (lf 13503521126143398363182)) (node (node (lf 44533509398543) (lf 123159664394326) (lf 44533509398543) (lf 44533509398543)) (lf 132503030833321) (lf 14295916691) (lf 1007707)) (node (lf 13745371906056) (lf 4362592315) (lf 1008927827197329612) (lf 3227927)) (node (lf 29139809902597) (lf 56630687899719) (lf 9076870068535266394278) (lf 3260753))) (node (node (node (lf 40134925950981) (lf 126454441230366) (lf 40134925950981) (lf 40134925950981)) (lf 15906349229) (lf 13893165199) (lf 62129789599792)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 117112082825364) (lf 1153060609606910140)) (node (lf 102265185853586) (lf 35738356162593) (lf 53332488618016) (lf 3162407)) (node (lf 125906229502117) (lf 118211393151111) (lf 132506789388489) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (lf 15503581351) (lf 1044949476249747652) (lf 62129722466349)) (node (node (lf 92919001391241) (lf 126455917625396) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 101553901283135817486237712) (lf 67076786634802)) (node (lf 99516071190675) (lf 16510238886) (lf 549489738181656602) (lf 1157563659344281792)) (node (lf 53328528793625) (lf 1613893) (lf 59930162520101) (lf 3227955))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 128104447385737) (lf 6241787981) (lf 1080994217999302828)) (node (node (lf 9961593097067841052678) (lf 125357748158536) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 62126769446929) (lf 132506252353681) (lf 2023655)) (node (lf 47830433718279) (lf 106115557187765) (lf 68725987057741) (lf 3211529)) (node (lf 123708011454623) (lf 125907571875973) (lf 1892455) (lf 3211591))) (node (node (node (lf 11208351879) (lf 1884262) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 5436465223) (lf 131407143362735)) (node (node (lf 2951623176328392572936) (lf 136353804124246) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751733905) (lf 51132995625029) (lf 138555311210682)) (node (lf 87971199090824) (lf 4228341791) (lf 123710025195679) (lf 3244315)) (node (lf 55528894341157) (lf 56630687883271) (lf 9076870067985174806694) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 8781650092566125265038) (lf 132507057856721)) (node (lf 10403094675) (lf 29140480991253) (lf 47834326425623) (lf 8255299647)) (node (lf 1302559) (lf 35738289045536) (lf 141302345490593) (lf 3309863)) (node (lf 1026919682362613892) (lf 1035941177416278150) (lf 128108474212521) (lf 3342701)))) (node (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 1044949476249747592) (lf 13429734148748914294828)) (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 114912858284177) (lf 2023603)) (node (lf 117108257235077) (lf 4228341787) (lf 14967070931) (lf 9482761497348356702400)) (node (lf 35736342700049) (lf 46734143692805) (lf 59380406698020) (lf 3244351))) (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (lf 1044928033423917192) (lf 7315628109) (lf 7584211047)) (node (node (lf 113810124972175) (lf 138551887888456) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 5839167571) (lf 140754200477928)) (node (lf 10256777031044749778950) (lf 139101174472885) (lf 12839492372788973043788) (lf 3260685)) (node (lf 123708011454609) (lf 125908377182341) (lf 60480052543558) (lf 3162443))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 7449731087) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 50583239802900) (lf 8389607532)) (node (lf 10738671752) (lf 106115691405471) (lf 122610245099679) (lf 3211553)) (node (lf 10773348927599370608644) (lf 12027736550504854511622) (lf 128108608659625) (lf 3293533))) (node (node (node (lf 84122371432583) (lf 123156577386536) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 62128917192783) (lf 9445818464107210014928)) (node (lf 945853788618653843) (lf 3557064724) (lf 5839044630) (lf 901182)) (node (lf 279240771163602958) (lf 141300197744829) (lf 1013431976714698912) (lf 3244331)) (node (lf 56627600613383) (lf 40136939708425) (lf 136904835670185) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 11745435815) (lf 43985364631560) (lf 9150666052578913616040)) (node (node (lf 110512261111943) (lf 138549740404776) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 29138736029701) (lf 103366241173652) (lf 135254360342726) (lf 141304224686273)) (node (lf 999887088878043278) (lf 141300197728417) (lf 1859683) (lf 3211569))) (node (node (node (lf 10000343173) (lf 1245208) (lf 10000343173) (lf 10000343173)) (lf 26391030841380) (lf 181425459019852) (lf 132507057823917)) (node (node (lf 1207006484530044932) (lf 126456722931776) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416605737) (lf 132505178579145) (lf 1859763)) (node (lf 954862087250813074) (lf 12685107355) (lf 9224371956933029675162) (lf 3252619)) (node (lf 10625756950164884619280) (lf 11953940561512800755716) (lf 128108474179749) (lf 3178821))) (node (node (node (lf 2617434119) (lf 1474612) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 14832738501) (lf 7449927759)) (node (node (lf 927837190414786694) (lf 131955623329876) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 12470404365078758055954) (lf 1024123)) (node (lf 18143619768329) (lf 1135011022429913260) (lf 139103322218709) (lf 3227925)) (node (lf 29140078370853) (lf 47834058006599) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 13745036271621) (lf 117658348077086) (lf 13745036271621) (lf 13745036271621)) (lf 11611185293) (lf 14027448463) (lf 62129789829200)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1378133375302656018) (lf 121510330671253) (lf 141304224653533)) (node (lf 102815008776339) (lf 12819226783) (lf 53332555735073) (lf 3227941)) (node (lf 125906229469349) (lf 118210990497927) (lf 136904835915945) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 86871082516496) (lf 1204357) (lf 1204357)) (lf 15503532199) (lf 114912455614601) (lf 62129722662957)) (node (node (lf 92919001325701) (lf 117659824472116) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 62127843385361) (lf 811091)) (node (lf 10182836929063844724740) (lf 12752142502) (lf 6241869907) (lf 141303956119745)) (node (lf 1318945) (lf 9445602264933595480224) (lf 15436906723) (lf 3326257))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 14631420108) (lf 139104127590605)) (node (node (lf 112159850864772) (lf 116561655005256) (lf 112159850864772) (lf 112159850864772)) (lf 35737416572945) (lf 132506252353737) (lf 16712130775)) (node (lf 47830433718291) (lf 12550824091) (lf 68725718605909) (lf 3326211)) (node (lf 123705863954585) (lf 112713432342661) (lf 1044961022799544484) (lf 3293509))) (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 14832738445) (lf 132507192058063)) (node (node (lf 44532435656713) (lf 125358687682646) (lf 44532435656713) (lf 44532435656713)) (lf 106114751766673) (lf 14698602707) (lf 1007675)) (node (lf 17593863946248) (lf 35738356146207) (lf 1135030266232520908) (lf 3277079)) (node (lf 55528894308389) (lf 47833655336967) (lf 8781695141208057757862) (lf 3293521))) (node (node (node (lf 22541666230281) (lf 131951999451166) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 16040845519) (lf 62129655382064)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 1532083) (lf 990909030104334484) (lf 1153060609606779068)) (node (lf 119857371898002) (lf 4362584112) (lf 6510215200) (lf 3211559)) (node (lf 125906229436549) (lf 127007486173319) (lf 132506789388457) (lf 3195245)))) (node (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 936859236700815496) (lf 68726792429645)) (node (node (lf 110511187435657) (lf 131953475846196) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 101553901350691461298487312) (lf 2056439)) (node (lf 117108257235091) (lf 16510337190) (lf 14967087323) (lf 1157563659344150720)) (node (lf 35736342749201) (lf 46734412161093) (lf 55531981545509) (lf 3309875))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 9961593105864873607183) (lf 126457259802696) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 2023639)) (node (lf 47830836371475) (lf 139101174472891) (lf 68725718556749) (lf 3293449)) (node (lf 106113677861009) (lf 125908377247941) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 13355835527) (lf 1966192) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 7449747535) (lf 131957436235982)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132504104607913) (lf 51132995624981) (lf 2072701)) (node (lf 87971199090824) (lf 4228243487) (lf 123710025162959) (lf 3293467)) (node (lf 55528894275589) (lf 12027736550504854519879) (lf 132506789404901) (lf 3195229))) (node (node (node (lf 79790579942186610048679940) (lf 109962437656616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 1712209) (lf 141303419347153)) (node (lf 12013707411) (lf 3557179428) (lf 5839142982) (lf 999534)) (node (lf 34636831121431) (lf 4362469408) (lf 123709890896033) (lf 3326247)) (node (lf 1026919682631049348) (lf 1035945575865442438) (lf 136905372803273) (lf 3162479)))) (node (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 1044949476249731208) (lf 13429788193594314162220)) (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416622121) (lf 132506252353743) (lf 2056419)) (node (lf 117110136316053) (lf 8254906427) (lf 16846151899) (lf 3162371)) (node (lf 53328528744465) (lf 55530236715013) (lf 55531914428452) (lf 3277119))) (node (node (node (lf 1543577607) (lf 136349643374616) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957384) (lf 6241755149) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 117661971955796) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 6107603027) (lf 17181909238)) (node (lf 10256777031044682629126) (lf 139101174472877) (lf 123709890978005) (lf 3162383)) (node (lf 1008894837821472912) (lf 954875284611965060) (lf 60480052543526) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 98966650126366) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 495439944778039310) (lf 62129856946257)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320592) (lf 46734747664404) (lf 8389607516)) (node (lf 87971199090824) (lf 12953575599) (lf 122609976598687) (lf 3244321)) (node (lf 99517413531813) (lf 118211393167559) (lf 136905372803303) (lf 3342685))) (node (node (node (lf 92918464454791) (lf 125355600674856) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 53331750412305) (lf 9445818464107210014896)) (node (lf 1220629) (lf 103915996995749) (lf 135804653068487) (lf 141304224751857)) (node (lf 88521357615247) (lf 106115691323553) (lf 1153045214564941984) (lf 3260715)) (node (lf 1324083581899038726) (lf 44535120453641) (lf 9150666052579048063176) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 43985364615176) (lf 1941613)) (node (node (lf 84122371432581) (lf 105565196386356) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 53331750395921) (lf 1007715)) (node (lf 46730922074117) (lf 99517749035156) (lf 135254830145734) (lf 141304224555201)) (node (lf 999903581619609754) (lf 869299194305052832) (lf 6913040483) (lf 3244337))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (lf 22542538801160) (lf 1695949) (lf 139104396091597)) (node (node (lf 95117487743109) (lf 131954281152576) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 114912724066449) (lf 1728691)) (node (lf 954862087049461892) (lf 16845873339) (lf 1810525) (lf 3260675)) (node (lf 10625756967207516225552) (lf 11953940565911115702276) (lf 130307497435301) (lf 3195205))) (node (node (node (lf 4764917767) (lf 1572928) (lf 4764917767) (lf 4764917767)) (lf 163831125229612) (lf 15906480325) (lf 7449927727)) (node (node (lf 927837191354310790) (lf 136353669906516) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766697) (lf 14430150867) (lf 8389615707)) (node (lf 18143619751945) (lf 1564735) (lf 139103322218701) (lf 3277077)) (node (lf 24741763391493) (lf 56630151028807) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 123155906297886) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 14966972615) (lf 62129789829168)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 1482931) (lf 120960574963908) (lf 141304224522429)) (node (lf 120407194820755) (lf 864796144299262110) (lf 6510313552) (lf 3309861)) (node (lf 125905424130181) (lf 127007083520135) (lf 128108608430249) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 128106595147913) (lf 68727060930637)) (node (node (lf 110511187370117) (lf 123157382692916) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 62128917192721) (lf 811059)) (node (lf 10182981044251920580612) (lf 135252682358950) (lf 8255152219) (lf 141303419248833)) (node (lf 18144022437905) (lf 1153027620231053472) (lf 1876069) (lf 3162419))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 1679437) (lf 139104127590573)) (node (node (lf 112161729937549) (lf 117661166649416) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446953) (lf 123709085524113) (lf 2040055)) (node (lf 17044108140551) (lf 16845856923) (lf 53332555767885) (lf 3350935)) (node (lf 106113677910161) (lf 125908377215173) (lf 1062975421309026468) (lf 3342661))) (node (node (node (lf 11208302727) (lf 1835104) (lf 11208302727) (lf 11208302727)) (lf 12483674284) (lf 15906480269) (lf 132507192058031)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607917) (lf 14430134419) (lf 16980599003)) (node (lf 17593863929864) (lf 4362592303) (lf 1135028616763703500) (lf 3293463)) (node (lf 55528088969221) (lf 56629748359175) (lf 9076843046387410583718) (lf 3162451))) (node (node (node (lf 40133852274697) (lf 138549069316126) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 14966972559) (lf 132507192107217)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 1466515) (lf 120960574849172) (lf 1139548160517701820)) (node (lf 119859250970779) (lf 4362584096) (lf 53332488618016) (lf 3227943)) (node (lf 810742502202318980) (lf 127008023044231) (lf 136904835899593) (lf 3244397)))) (node (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (lf 15503515783) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 110512261177481) (lf 136351522422836) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 123709085573321) (lf 2023651)) (node (lf 117110136283283) (lf 135252682358950) (lf 16846135515) (lf 1157563658807279808)) (node (lf 53328528793617) (lf 55530505183301) (lf 59930162274341) (lf 3162431))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957412) (lf 6241755205) (lf 1135037413527748780)) (node (node (lf 87420906365063) (lf 131954818023496) (lf 87420906365063) (lf 87420906365063)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 2039929)) (node (lf 47830836371463) (lf 139100906021045) (lf 12839366271999406669900) (lf 3326217)) (node (lf 123705863905425) (lf 117111747289221) (lf 56631493189671) (lf 3293511))) (node (node (node (lf 13356032135) (lf 2031736) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 7449731143) (lf 131957436039342)) (node (node (lf 97317584773257) (lf 125359358771296) (lf 97317584773257) (lf 97317584773257)) (lf 132503030800529) (lf 51132995510293) (lf 68727732019293)) (node (lf 10738671764) (lf 11732417495893935505438) (lf 123710025162911) (lf 3326235)) (node (lf 10773132750418941878276) (lf 12027664488512367419398) (lf 136904835916005) (lf 3244381))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 53331750412361) (lf 141303419347121)) (node (lf 14161191059) (lf 3557179412) (lf 5839142934) (lf 8188182590)) (node (lf 34636696870935) (lf 106115691421873) (lf 141302345474209) (lf 3162411)) (node (lf 1368103) (lf 1646665) (lf 136905372803241) (lf 3211631)))) (node (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 647245) (lf 13429788191944442740780)) (node (node (lf 7379454317793297612932) (lf 117660629778496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26941189333009) (lf 123709085573265) (lf 2056403)) (node (lf 117110136283269) (lf 3959840795) (lf 14967070875) (lf 3187075)) (node (lf 53330676293657) (lf 55531042086981) (lf 59380406452260) (lf 3309887))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 1044931881915941000) (lf 14027432133) (lf 62129856897071)) (node (node (lf 96217938911367) (lf 123159530176596) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 5704933395) (lf 16712122600)) (node (lf 1253401) (lf 139100905971885) (lf 139103322218715) (lf 3211535)) (node (lf 1008911880453079184) (lf 1026932878649892996) (lf 56631426072614) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 105563719991326) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 14027448519) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 126459138850916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 50583239688212) (lf 8389492828)) (node (lf 1270046982769172498) (lf 12953575583) (lf 1008928926708908190) (lf 3293473)) (node (lf 95119098552453) (lf 127007486189767) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 126455112319016) (lf 110510650499207) (lf 110510650499207)) (lf 4228243471) (lf 62127843434513) (lf 8892402629997261095088)) (node (lf 29138736029715) (lf 99517816152213) (lf 1108007568553951430) (lf 141304224751841)) (node (lf 105014166282395) (lf 141300197744817) (lf 9445746397716005126304) (lf 3309867)) (node (lf 1324114368627277863) (lf 44535120437257) (lf 8855486620552901755048) (lf 3309935))))) (node (node (node (node (node (lf 141838207991812) (lf 83572547584016) (lf 141838207991812) (lf 141838207991812)) (lf 127005338443943) (lf 114912455614661) (lf 68727060930661)) (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 11879702671) (lf 62128917192777) (lf 1007699)) (node (lf 46732801155093) (lf 846776247694688404) (lf 1108007568553951430) (lf 141303956250849)) (node (lf 999903581619609742) (lf 1153027620231151792) (lf 194620404039779) (lf 3260721))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (lf 26391030841352) (lf 1794253) (lf 139104396091565)) (node (node (lf 112709673787525) (lf 136352327729216) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 132506252353741) (lf 1126035161941164210)) (node (lf 954862087250813060) (lf 12819325083) (lf 53332555817045) (lf 3293443)) (node (lf 88521357598865) (lf 117111747322053) (lf 1062977070778040516) (lf 3227973))) (node (node (node (lf 4765048839) (lf 1638472) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 13758931085) (lf 7449731119)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 14698586323) (lf 8389615675)) (node (lf 17593863946260) (lf 35738356244511) (lf 139103053717709) (lf 3211543)) (node (lf 55528357437477) (lf 43435608825863) (lf 9076870068535266394310) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 125354929586206) (lf 40133852209157) (lf 40133852209157)) (lf 12684992653) (lf 16040714439) (lf 508967238280806448)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 120960574963860) (lf 1153060609606910172)) (node (lf 120409073901723) (lf 1581121) (lf 6510313504) (lf 3326245)) (node (lf 99517413499013) (lf 127008023109831) (lf 136905372803301) (lf 3342691)))) (node (node (node (node (lf 9798992004) (lf 98965710602256) (lf 9798992004) (lf 9798992004)) (lf 11745419399) (lf 128106595131529) (lf 68727060930605)) (node (node (lf 110512261111941) (lf 125356405981236) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 101553310987325458780586000) (lf 679987)) (node (lf 10182981059645083369476) (lf 16510337202) (lf 6241869851) (lf 1157563659344281824)) (node (lf 35736342749209) (lf 1153027620096835744) (lf 59930162520133) (lf 3195187))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 5436448837) (lf 139104127393965)) (node (node (lf 112161729912964) (lf 123158724870216) (lf 112161729912964) (lf 112161729912964)) (lf 62125695639569) (lf 132505178546321) (lf 16577781975)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 68725987057749) (lf 3178761)) (node (lf 123705863954577) (lf 117111478853765) (lf 1062977070777794724) (lf 3162439))) (node (node (node (lf 13355786375) (lf 1867876) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 8707854109071898083468) (lf 132507191861423)) (node (node (lf 44533509529617) (lf 131955757547606) (lf 44533509529617) (lf 44533509529617)) (lf 132503030833297) (lf 1744981) (lf 16980598971)) (node (lf 88520954912905) (lf 4362592287) (lf 123710025195735) (lf 3326231)) (node (lf 29140078338053) (lf 56630687948871) (lf 9076870068535266164902) (lf 3277139))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 16040714383) (lf 141303419347177)) (node (lf 3025491222364862709779) (lf 1482805) (lf 1761367) (lf 1153060608667254972)) (node (lf 119859250946194) (lf 35738289045536) (lf 123710025212065) (lf 3260711)) (node (lf 1026915284316102788) (lf 963883583378350214) (lf 136904835899561) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487942) (lf 1044945627757707400) (lf 13429788193594314358860)) (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 132505178595529) (lf 2023635)) (node (lf 99516071190661) (lf 4228341811) (lf 14832853147) (lf 1157561459784024256)) (node (lf 53330676293663) (lf 55531042054213) (lf 59380406698052) (lf 3211583))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 7315497029) (lf 1957999)) (node (node (lf 96217938927759) (lf 136352864600136) (lf 96217938927759) (lf 96217938927759)) (lf 91882494649641645491191824) (lf 1728595) (lf 140754200477928)) (node (lf 10256524826167014998022) (lf 106115557138605) (lf 12839492374438441861196) (lf 3178765)) (node (lf 123708011454617) (lf 125907840311429) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 891803995215036551) (lf 2064508) (lf 891803995215036551) (lf 891803995215036551)) (lf 486415151055273996) (lf 5302181903) (lf 131407076245678)) (node (node (lf 114910844690577) (lf 126458870415456) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607889) (lf 50583239802948) (lf 68727664902236)) (node (lf 10268868744) (lf 12953575611) (lf 123710025097375) (lf 3178785)) (node (lf 10773348923201055662084) (lf 12027736546106405347334) (lf 128108608659657) (lf 3277149))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 62127843434569) (lf 132507057660081)) (node (lf 14161240211) (lf 29140413874196) (lf 47834259308566) (lf 999486)) (node (lf 144132232251097102) (lf 106115691421857) (lf 1153045214564942032) (lf 3195179)) (node (lf 56628003282983) (lf 44535120453701) (lf 132506789159081) (lf 3244399)))) (node (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 745549) (lf 139104396091621)) (node (node (lf 7379454317793767399558) (lf 123158187999296) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 62125695688745) (lf 132505178595473) (lf 2056371)) (node (lf 810731505810817156) (lf 12819341499) (lf 14698569883) (lf 3195139)) (node (lf 53330676293649) (lf 55531042021381) (lf 130307766132933) (lf 3326271))) (node (node (node (lf 4764803079) (lf 1294366) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 14832771277) (lf 7584211023)) (node (node (lf 113811198828687) (lf 125358553464916) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783057) (lf 6107619411) (lf 17181909224)) (node (lf 18143619768341) (lf 864795044787683500) (lf 139103053766869) (lf 3244303)) (node (lf 1008911880453030032) (lf 1026937276964839556) (lf 60480052314150) (lf 3260747))) (node (node (node (lf 40133852209159) (lf 109961766567966) (lf 40133852209159) (lf 40133852209159)) (lf 15906250925) (lf 14966989007) (lf 62129856716849)) (node (node (lf 7674638256168252850316) (lf 131956697071716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 121510330785989) (lf 141304224768221)) (node (lf 1270064576834289691) (lf 106115691307167) (lf 1004422578034032798) (lf 3326241)) (node (lf 125905692598437) (lf 113812943986823) (lf 132506789404841) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 131952670539816) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 53331750395977) (lf 9445818464107209818288)) (node (lf 46730922074131) (lf 103915996881045) (lf 122060220809414) (lf 141304224751809)) (node (lf 122608365609119) (lf 141300197744801) (lf 1153045214564843680) (lf 3326251)) (node (lf 1324114368224616454) (lf 43985364631620) (lf 9150634525732254580904) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ca477c3c909e5 0x21400748f1879e 0x1a6418948f380f2 0xb94187430b8616) (w 0x23d636186f68627 0x167247bc4b909e9 0x1bda47cc607072e 0x23400748fb8d0e)) (q (w 0x41c17a48fd8102 0x1a6435185c891ff 0x240e31c86f49203 0x139c30f80310779) (w 0x131c36686e709ca 0x241e0788168920b 0x10aa484c06d0295 0x13d2485c5570aa2))) (q (q (w 0x1a74273490d8d1e 0x12e426c490f8dce 0x44408b800e9223 0x245636186da9227) (w 0x13fe27f86970a09 0x13a2282c55307b6 0x5ba48bc11d075e 0x13e248cc2ed05d6)) (q (w 0x1fec3b7491b825e 0x1bfc37e889e8edf 0x236c38588a8923b 0x6c4436491d923a) (w 0x93248fc8db1152 0x5621acc35906be 0x16142dc435f8352 0x248e08d84e69243)))) (q (q (q (w 0x2192492c8050f75 0x1dda493c1b70352 0x17e435f4929900a 0x24b6345859a9257) (w 0x21c444c85f11141 0x24c62f885a6925f 0x140a499c6b3061d 0x1b0c379493587c2)) (q (w 0x24e634386f2926f 0xe9c272493b89e6 0x24fe36186f4927b 0xcba4a0c3e309fd) (w 0x17cc35f49438d9e 0x251e0ed824c928b 0x2526421811b1091 0x9324a5c6990605))) (q (q (w 0xb4c1c7494d858a 0x25462558580929f 0x221a4a9c6890de5 0x23124aac8ab0236) (w 0x166a4abc8950236 0x187c37749598d0a 0x1ca6394874c92b7 0x19a23a6c69f0dd1)) (q (w 0x1f743e0495d8c72 0x257e12284230efa 0x1aea4b0c6ab0d75 0xba418149638d5a) (w 0x4540074965822a 0x115c22c893a92cf 0x11662fc86bc88af 0x3a4b4c2d3070d))))) (q (q (q (q (w 0xd14187496b87c6 0x25be19c86ea92db 0x1dfe122872d0efd 0x8e24b8c4c509cd) (w 0x23ec279497380aa 0x82418549758782 0x15a4bcc35d12ef 0x1a342cd497b8412)) (q (w 0x25fe1e084f292fb 0x1d224c0c6cf0499 0x18e437c47499002 0x261617283029307) (w 0x4dc3a7c72d0e9d 0x262612c824c930f 0xc2a4c5c2ed001d 0x18e4331498d8406))) (q (q (w 0x22340db8884931f 0x264e2c2859a9323 0x13fa2b8c5710dd5 0x1b2437b49958aaa) (w 0x266630f8678932f 0x266e34b86a50621 0x148a4cec6890ded 0x3c40c0499f8d9a)) (q (w 0x268e2a285769343 0x9124d2c68f09b5 0x83411d477d8efa 0x119c32b49a78bca) (w 0xf944c583109353 0x10aa4d5c20b0d62 0x119428989ad8886 0x1a0a4d7c57f0b02)))) (q (q (q (w 0x13d24d8c6270592 0x1acc18849b391f6 0x17dc169823a936b 0x26e608e8966936f) (w 0x3a4ddc1cb05f1 0x26fe08c89bd8226 0xdc24e0c09302a5 0x24c0ac49c3855a)) (q (w 0x271e36186d8938b 0x16aa4e4c2ab1015 0x131c21549cb875a 0x273e34782f4939b) (w 0x192421189250fe9 0x27461a78370924b 0x1bc40349d3832e 0x275e400872093ab))) (q (q (w 0x169c2d582650c65 0x276e19e824c93b3 0x13aa4eec02f03d9 0xcd44ed49df8a4a) (w 0x1c4eb87bc93b7 0xd3432449d78846 0x278e40087bc93c3 0xc124f2c6850b31)) (q (w 0x18ac2d349e785ca 0x27ae31585a893d3 0x1caa4f6c1cb0b35 0xba407c472b8e5a) (w 0x135c34585968e5b 0xd84130824c93df 0xb9418983050606 0x1a9c29086d093e3)))))) (q (q (q (q (q (w 0x1b4636086f68a43 0x72c11149f3868a 0x27de175824c93eb 0x1b5a4fcc4b909e5) (w 0x1b3435349fb8d86 0x27fe0e5859c93fb 0x280645083971131 0x121c501c0710805)) (q (w 0x281e30786d8940b 0xdca504c12f0295 0xab41134a0b8532 0x283e246856a941b) (w 0x1b6a508c68709b1 0x28563618a138a5e 0x1c8c3bcc7790489 0x1a50bc0070e42))) (q (q (w 0x1c8e39187218e42 0xe1a50cc68f09b1 0xbda50dc28b0506 0x1c44234a1d9432) (w 0x28861cb8400943f 0x52a511c4730d01 0xcc0f64a2580d6 0x28a60388400944f)) (q (w 0x28ae4438397111d 0x1c7a516c77f0ffd 0x192400387f5100a 0x28c621b86d6945f) (w 0x844519c9f7061d 0x28de1728300946b 0x93251cc071044d 0x41c26e4207840e)))) (q (q (q (w 0x28f624384029477 0x28da51dca3b1085 0x11141dd4a3f83d2 0x290e34482f49483) (w 0x1b5a522c6db020e 0x165a523c4d90d0e 0x1c244224a498d0a 0x29363de84229497)) (q (w 0x1b6a527c3310499 0xeea528c4d70d0e 0x9840f64a538066 0x295e4d282f694ab) (w 0xc0a52cc10705ed 0x9841814a5b805e 0x170435486bc94bb 0x298637d86b894bf))) (q (q (w 0x2112531c6ff0d71 0x41c4214a65833a 0x121c246881294cf 0x29ae16e830694d3) (w 0x29b6038806d1019 0x1a537c62d0b51 0x89238dc71d0e36 0x644504471d80e2)) (q (w 0x29c6175832e9413 0xcfa539c0fb028d 0xd245164a7584d2 0x1bcc37b827f0c92) (w 0x29e635486b894ef 0x10aa53dc52509cd 0x3a53ec5470a7e 0xee42d54a7f8992))))) (q (q (q (q (w 0x1c415688b49503 0xcc0074a8386e6 0x2a1e038814a950b 0x892544c1030299) (w 0x1a2436d4a8b8396 0x213a547c2f5151b 0x1c45454a919376 0x132417686a69527)) (q (w 0x4ac0988720952b 0x108c3de814b1002 0x1ef629485668e43 0x36a54bc2ad10a5) (w 0x289c2d34a99810a 0x2a6e01581ec944f 0x55254ec3e11095 0x159c07d8a9f8316))) (q (q (w 0x65c2b34aa19222 0x20143bb82449547 0x28b651686488eef 0x1402552c52f1091) (w 0xcac3534aa7898a 0xa34061432b865a 0x2aa604b815a865b 0x293a555c2ab06e5)) (q (w 0x9841a04a4f866e 0x91c1258340955b 0x2ac62aa8578955f 0x13b2559c68709b5) (w 0x11742bc4ab58722 0x2ae626284e8956f 0x166255dc34f0ded 0x2afe17b8abd8d1a)))) (q (q (q (w 0x13e2560c28d0189 0x1a2c2dc4ac38792 0xc02563c4f7158b 0x1a4c34c86e90b42) (w 0xc02564c6bf0d76 0x97c374869f04b2 0x2b3624584029597 0x1bca567c0b701c1)) (q (w 0x24a43b54ad18c72 0x1ae2494c201048a 0x9241b24ad38e0e 0x16242e64ad5848e) (w 0x13f256bc6a90baa 0x296c51b4ad98aa6 0x13f256dc2e514b7 0x140a56ec4cb0a9e))) (q (q (w 0x2b863598adf899a 0x2b8e2cb86850dad 0x2b96038806b1025 0x16fa500ca0109b5) (w 0x16ea573c3c90c72 0x20143d24ae98b0a 0xb9c0f783008f4b 0x1541884aeb8492)) (q (w 0x2bbe233865495db 0x2bc6321864512bd 0x1722579c68b0b79 0x178435e4af58b12) (w 0x2be6145821695ef 0x2be257dc04d02b1 0x140c188830f15da 0x2bf631c8ae895f3))))))) (q (q (q (q (q (q (w 0x45c0ad80250609 0x2c0631c85b895ff 0x16e2581c6390cc9 0x18e441c4b058d0a) (w 0x15142508580960f 0x2c2e485885a9613 0xe241c782cd06b1 0x2c3e2aa857e961b)) (q (w 0x2c4624d85530afd 0x1742589c6070db1 0xd1447a4b158782 0x2c66303859c962f) (w 0x2c6e28185c10621 0x55258ec1f50621 0x13b258fc1590046 0x175435e4b218a4a))) (q (q (w 0x176c35f4b238d52 0xc0c18f8aac964b 0x122c2024aad860a 0xb2c1ac4b2780de) (w 0xa5a594c389071e 0xb341264b2b816e 0xe241c7835706b6 0x2cbe108830c965b)) (q (w 0x932598c3c10b79 0xe442cd4b3386ae 0x2cde30f86e8966b 0x262259cc3c909ed) (w 0x13c2e64989850a 0xc2417389889677 0x13a259ec38f0606 0xe442024b3f8236)))) (q (q (q (w 0x2d0e2628b3e9683 0x1a025a2c4410b01 0x2ba5a3c5e90956 0x1cac0034b49889a) (w 0x174c35785cc8e57 0x1bc2024b4b8b12 0x2d3e1608a4e969b 0x293a5a8c2150621)) (q (w 0x2d4e1c7838d06b6 0xc125aac31f06c9 0xa3c1864b5783d6 0xc4c145831096b3) (w 0x1b3c1268b5b85ca 0x1ac45974b5d8d26 0x2d86358831296bf 0x2d561898b5b16a9))) (q (q (w 0xc125b1c3e50831 0xd141854a5d94ba 0x1be45b3c1f516cb 0x2dae1a2830c96d3) (w 0x16f25b6c2830615 0x2dc61e48b6f8b0a 0x2d525b9c6c31575 0xb941818b5b13e2)) (q (w 0x201c157883896ab 0x2dde1d681ee96eb 0x230a385c70b12c5 0x10625bcc815055e) (w 0x3625bdc4ab0bba 0xe3206cc04d00a2 0x4825bec1b106b2 0x201a5bfc00d0012))))) (q (q (q (q (w 0x150c2734b818916 0xcec199824c9707 0x91c1258342970b 0xd6c5b6838c970f) (w 0x2e261ae830a96db 0x1e9a5bdc3e516f5 0x278e1d1842313c6 0x2e2e5a98b4f1659)) (q (w 0x2e3619b82cd071d 0x1b9c5c7c69b0b59 0xce459e83889723 0x2e4e4c086ea967b) (w 0x2e5645c839711c5 0xae015826303dd 0xcb2560c0511581 0x1ab4189432d80a2))) (q (q (w 0x2e6635686b8972f 0x25125cdc6ab0d79 0x20c4d34b9d8e0e 0x2e7e356830e934f) (w 0x2b0a5d0c6a915ed 0xcf45654ba3825e 0x28d63588a349597 0x27c2594c1ad1651)) (q (w 0x1c9c00349f196b6 0x1c7e38f80068e4f 0x912003c725000d 0x1dec12247258eea) (w 0x1dd63c882e2848b 0xb8a3bdc78f05c5 0x1e34171478f8f26 0x1e363dc842285c7)))) (q (q (q (w 0x108a3c8c7bb0845 0x1f0421147938f7e 0x108e3e184228f73 0x130a3ddc7cf0985) (w 0x1f8c2c344c38f9a 0x1f063f385868f7f 0x161a3e1c7e10b0d 0x1f7c2c347cd8fca)) (q (w 0x1e5640187948b0f 0x1da239dc8030e75 0x200c3d747699006 0x1f3e40187f28f5f) (w 0xb8a392c8030e49 0x200c3c642e39006 0x130e40184c28f1b 0x1f4a2c3c8030b0d))) (q (q (w 0x20143f547d3900a 0x1c7e402871e8fbf 0x1e423bdc8050ef5 0x20143e14791900a) (w 0x1d0e40087428f87 0x1db23b1c8010ec5 0x20043d3476d9002 0x1ece40087b28f4f)) (q (w 0x1efa3bac8010ee9 0x1fec3fc47bf9002 0x1ea63fd87a88fc3 0x1e1a39cc7fb0e71) (w 0x1fec3e447878ff6 0x1e3fd80068f93 0x1e4a122c7fb0489 0x1f7439947938ff6)))))) (q (q (q (q (q (w 0x1d4e3ee87528e67 0x1eaa3aec7dd0eb9 0x1f743da47ab8fba 0x1f2e3ee87ca8f6b) (w 0x1c9a3ecc7dd0fb1 0x1f743dc47278fba 0x1e7e3d0879e8f73 0x1d523b3c7a10ecd)) (q (w 0x1e843b947558f42 0x1cd63d087348ee7 0x1e2a3afc7a10ebd 0x28d4185478b8f42) (w 0x1f7621389048f43 0xbda3f1c6b315f1 0x72c55f47e58d1a 0x72c4be82f28fcf))) (q (q (w 0x13241d7800e8fd7 0x1fce2a184e709da 0x1fe617082df142d 0x1fee17c82f50392) (w 0x12ac2f483ad0835 0x297401281ee9003 0x2af41794803860a 0x241635885cc900b)) (q (w 0x2da45744a358416 0x9a43754abd8c72 0x111434e8abf8c62 0x150c48784e709da) (w 0xb6e14282da95f3 0x269c11c825903e5 0xdb24d3c20d0bca 0x17dc20c4ba5869e)))) (q (q (q (w 0x10dc4af4ba78956 0x2ea62cc859b04a6 0x2eae44383c91121 0x13045d6c3cb0e45) (w 0x22425d7c4f509f2 0xdc25d8c8930c72 0x7841824bb38562 0x2ede104800e976b)) (q (w 0x2afc3734bb99336 0x29fe53f8922957f 0x2eee2728445157d 0x2cca5dec1cb05e5) (w 0xe3c1c482bf0596 0x2efe1ad838c9667 0x2f065998b85057e 0x2ef25e1c39109d5))) (q (q (w 0xc425e2cb130d12 0xc0206cc6b301b2 0x2bae57582e7005e 0xe245658285049a) (w 0xe8259ecb3d071e 0x1e340e68bc78f46 0xdca5e4c5990b2e 0x12ec4eb4bcb855a)) (q (w 0x121c2024bcd897a 0x2f4619c8844979f 0x18c25e9c4830ad9 0xc042248bd584ca) (w 0x1a4c34c86e90dd6 0x2f5e4d282f48893 0x1bbc375825f1301 0x7dc0fc8a169303))))) (q (q (q (q (w 0x2f6e31b866497b3 0x7ba59ec3391679 0xc04181802f04ca 0x2f7637786eb0d3e) (w 0x2bae1738aeb0605 0x2f7e16582bf0499 0x2f8623c84830845 0x1cac5f04be38ad6)) (q (w 0x2f9e36486f297cb 0x198a5f4c65f17c2 0x1a742814beb8c12 0x1bd4365877e97db) (w 0x2fbe4cb865f17c2 0x2fc643381ad1035 0x2fce09d80070e95 0x2fd63dc87ef0c39))) (q (q (w 0x1bda5fbc4bb09b1 0xd741874bf98d96 0x1acc5fec2e517f7 0x3006096872a97ff) (w 0x1a42601c10501fe 0x149c26b4c058b1e 0x30260c58388980f 0x88a605c5270acd)) (q (w 0x88a606c5930402 0x4a40a34c0f963a 0x2f3426d4c1181fe 0x305602c82289827) (w 0xe1260bc52d17a5 0x1c3a24c1997be 0x307629285669837 0xe82223c447015d)))) (q (q (q (w 0x307e2cb8599039a 0x303e51b81c1181d 0x30863c687d10a71 0x303e35982e5181d) (w 0x212a611c0330779 0x151c49e4c25981e 0x2c062c28b00984f 0x101411485950cd5)) (q (w 0x2112614c071090e 0x309419c8a6506e6 0x1c41cb8404984b 0x30b636583549857) (w 0x2ffc5324c2f8f3e 0xe12618c191107e 0xd4437b4c3386ba 0x174096814a986b))) (q (q (w 0x2994619883e986f 0x309414c818b0322 0x1bcc18d877e9873 0x15ac32f8be917de) (w 0x277a5f4c2a5053e 0x5342b6839101f6 0x277e0388487080a 0x2fbe61c8be91849)) (q (w 0x2fbc19c8a6517d1 0x14bc4fd4bef984a 0x30e6297856c984b 0x2c4a5f4cc3117d1) (w 0x231c45f8c3b8d86 0x30963038c24987b 0x213a61fc6070db9 0x30965f78857184a)))))))) (q (q (q (q (q (q (q (w 0x2c4c34286c51791 0x19ac23c84831793 0x231c45f86071852 0x2fa65f48bef184a) (w 0xdca5f1c52917c5 0x133c5e44c25833a 0x14c42b584790c0e 0x277c42b86070dba)) (q (w 0x2fbc42784c51862 0x156c27f49df97d2 0x2fa636386da9793 0x1bd24efc9df1095) (w 0x1be25f7c27304ea 0x892614c27304ea 0x310602e814b0086 0x1244621c7910f8d))) (q (q (w 0x186c3ef8782988b 0x311e1298433056e 0x31263c687e90c35 0x1ba2625c397108d) (w 0xd141ac86270da2 0x214c41f87030716 0x6440c582990672 0x94c62446d194ca)) (q (w 0x313e32486f2989b 0x9445d486850b0a 0x1e0c3fa82b70482 0x1c943c04c518f22) (w 0x167262ac2b718a7 0x2ffc4364c57803a 0x6740c886d11152 0xf8427e46d193be)))) (q (q (q (w 0x94c30d4c598d5e 0x31761ed842a98b7 0x741d0872b0f59 0x2cae1b18b2a98bf) (w 0x29aa630c01d0299 0x1dd43bc4a6b8382 0x1acc5534c63862e 0x1b46368856698cb)) (q (w 0x1a42633c78b0845 0x31ae3248c698b0a 0x31b6309839d13dd 0x2b8e309842f15c5) (w 0x43a637c7ab0f11 0x24543684c1b9836 0x31c602285bc8da3 0x31ce13a827115d1))) (q (q (w 0x31d603281050299 0xc2263bc5850b31 0x1946304c79949e 0x31ee19c885698c3) (w 0x31c263ec3391309 0x742cd4c718086 0x1e16391878498ff 0x165a640c42f0741)) (q (w 0x80438e4c838b0a 0x315e0e68c568e3b 0x31e445489db060d 0xce451b4c7985ca) (w 0x53407d8c78990b 0x108420f849098f3 0x90421c8c48990f 0x1672644cba90b32))))) (q (q (q (q (w 0x14e2645c4350872 0x1e4c39187d701fe 0xd5437a4c8d949a 0x142c07484c2991f) (w 0x114c63540e989a6 0x3a437b86f318c6 0x1e0436580e70f9e 0xadc62a814b029a)) (q (w 0x30a417782510442 0x1dcc38e8c8089a7 0x1fd43ff85270f4a 0x1bcc229864918a2) (w 0x16642ce868518c2 0x311c2698c4118ee 0x134e2b584311852 0x1ac3598b5b18f1))) (q (q (w 0x1bdc3428c888e3b 0x7d418a8345132e 0x11ec38e81c1044a 0x30c42b584d300d6) (w 0x1b4435982e51852 0x13542cb44d393be 0x189c1ac471d983e 0xc1c34f86ea8f4b)) (q (w 0x3132623c339183f 0x1dfc3f84c518872 0x149c0874c5b98b6 0x1c7434286f298d7) (w 0x31ac4af847508a6 0x9143bf87450f5a 0x39c1b6834918b6 0x8840e6814b029a)))) (q (q (q (w 0x10c4151829b05de 0x265a38ec19d0ad6 0x31ae62d8c510692 0x31dc63cc68514ed) (w 0x1662635cc6b0b32 0x1bcc1a4868518b6 0x10c463584530df2 0x1b444ef856b0e3a)) (q (w 0x134c151829b033a 0x1c761a48bf889a7 0x171a5fcc4390b2d 0x16146384c6b87c2) (w 0x324626284ea9913 0x522649c6050dcd 0x1a4426180e901da 0x315418b86d90b22))) (q (q (w 0x66c15b88f50f02 0x1b0c5f785290a5e 0x11ec6274c9584a2 0x1e1c05182b701a2) (w 0x1d043a287cf0e72 0x306c08780411912 0x32540a5814d01ce 0x14bc1288221039a)) (q (w 0x1ce63618bef0a62 0x1ca409d835111e9 0x8043b587710eee 0x315c2cd82530b0a) (w 0x5340738c1b18c2 0x1b0c5f782250296 0x114c37947459882 0x185436c47878ad6)))))) (q (q (q (q (q (w 0xadc03587448f9f 0x30c43c3878d0f02 0x14c429782ef0e72 0x1b0c3e78bef0a52) (w 0x1d161a4836c8e73 0x674620c78712be 0x2fbc29485310e72 0x1a4239cc6c30f9e)) (q (w 0x1b622c8c6d50b22 0x11d42014c4f9492 0x18544f287ce98af 0x1b4439c84d298c3) (w 0x7ba269c84f13be 0x6c11246d18c4e 0x277e12986dc8e73 0x32560e680650451))) (q (q (w 0xdca64bc4c51269 0x2c5c1894c9989a6 0x1acc1894c9b8d66 0x211463d8c0e993b) (w 0x134e64c84d31936 0x134a607c2150629 0xd1437b44d39862 0x32660e0859c9863)) (q (w 0x19fa64dc7f70c91 0x1b2c37a4c9f859e 0x327e31b8c9e9943 0x275a651c1f50629) (w 0x31d46058c371822 0x1ee43f78618994b 0x32a63ff8648994f 0x31d461b8c11142d)))) (q (q (q (w 0x32b629785669957 0x32be14d82a30ef9 0x32c632682110b91 0xe1a269c4d31095) (w 0xd741c34cb386b6 0x32de3598500996b 0x32e635983e30a05 0x135a65dc71d12bd)) (q (w 0xd841264cbd8976 0x33061cd8400997f 0x330e16b81ad0715 0x1bca62cc4c518b1) (w 0xf0427f4cc58c6e 0x33261f08418998f 0x110c1de4ccb8bba 0x454666c4e709d2))) (q (q (w 0x10a42a54ccf8016 0x334e36786e899a3 0x276c66ac6270dd1 0x31d43914cd7849a) (w 0x100261bcc371822 0x26b42744cd98722 0x11d42b549ad89ce 0x301e25d8c0699b7)) (q (w 0x3376296847f0ad9 0x15aa4e1c9c310a5 0x12142b64cdf890e 0xb34160824c890b) (w 0x338e1e0850699c3 0x339628386a10b99 0x214a61cc4871871 0x211c673c56b090e))))) (q (q (q (q (w 0x14bc30389ee99d3 0x33ae0c8883e93df 0x245a676c42f0b2d 0xeac20d4cef898a) (w 0x33ce1f084fe99e3 0x33d620c80270821 0x18e467bc34f0df1 0x33ee08a84e899f3)) (q (w 0x2241d584a50825 0x129636189028757 0x1664574821b0cc9 0x33fe31c893699fb) (w 0x2cba680c4cd001d 0x138c1834b2f86c6 0x296c36883009a07 0x1b4634986990dd2))) (q (q (w 0x33f62c2863919f9 0xf52682c4450779 0x1eac3f74d07808e 0x16e2684c6190746) (w 0x15ac685c45308a2 0x1ec043800e9a1b 0x34461e083fe9a1f 0xc32689c2a706e5)) (q (w 0x9540ea4d158406 0xe7c08284dc83ab 0x346629d842a9a2f 0x1fa430c4d1b8a82) (w 0x1d2c09b4d1d8e4a 0x1c2435f4007800e 0x12242b54d1f8be6 0x2ba691c19b1a43)))) (q (q (q (w 0x8606f80e10042 0x15fa692c1f50615 0x34a62ab8d27892a 0x6140c182910185) (w 0x34ae37e86ba830b 0x974014844b015d 0xfca225c0db01c2 0x181c3324d2d88ca)) (q (w 0x34c6040800e9a5f 0x34ce0aa81590222 0x34d6046811702b5 0x1b9a2b8c56f0ae1) (w 0xd941874d378e02 0x34ee3568d2a9a73 0x1b9a69ec54309d9 0x3404d4d3f8c3e))) (q (q (w 0x2c7c0aa8159024a 0x350e5c283889a83 0x33845df4d4596da 0x351e5968333170a) (w 0x2d42528c39714a1 0x13c1f84b518d62 0x140428185531a93 0x2cee0268b3a9a97)) (q (w 0x3536188804d02ad 0xc2a6a7c6050b2d 0x1c0c6a34d51841e 0x354e042815a9a8f) (w 0x1aea6aac6ff0d75 0x266c2814d578df6 0x356e2f686bc9ab3 0xfc26aec48d0ad9))))))) (q (q (q (q (q (q (w 0x140c2808d5f88ca 0x5626b0c6ab099a 0x16e26b1c079034e 0x3a6b2c63b078a) (w 0x1e40ac4d678222 0x1b4636884489ad3 0x35ae01985a303dd 0xcc0ad83830611)) (q (w 0xebc5bb4d6d804e 0x1c6c3d183a296ef 0x35c652e81ee9adf 0x18b43764d73860a) (w 0x1904365895e9aeb 0x13cc37c86f708aa 0x30e06181869aef 0x23ba6bcc2cb0709))) (q (q (w 0xc2c0fa8af395e6 0x35ee1e488f5068a 0x35f631181e90b51 0x2e7a6bfc1970ad5) (w 0x16242d44d8186c6 0x36162f386b89b07 0x140a5acc29316b1 0x2ddc2764d87898a)) (q (w 0x1aa42ea86b896ef 0x362e37f89609b13 0x1caa6c6c63f0de5 0x2ebc6c7c12b0262) (w 0x116a6c8ca4d0846 0x18fc1e1845788ae 0x364e3b18a4c88b7 0x166a6cac4c509c9)))) (q (q (q (w 0x36662c28d97872e 0x139260cc1ad1831 0x2ddc1824d9b875a 0x367e1ab89889b3b) (w 0x85a6d0c12f11ed 0x28da6d1c30b0506 0x150c3774d9f9b3e 0x369e25586829b4b)) (q (w 0x2f02566c06d1599 0x277c1b94bc18372 0x36a6255857e93bf 0x139a6d5c5890d4d) (w 0x2a126d6c4e50062 0x36be184830305d2 0x283a6d8c19d028d 0x12ac2bb4db3832a))) (q (q (w 0x1c04258857c9b6b 0x36e61ee85c69b6f 0x274255bc553156d 0x11cc1ff4dbb8326) (w 0x36fe191816e9b7b 0x140a0b5c1a902d5 0x9940f64dc18d5e 0x37160d481549b87)) (q (w 0x24d26e3c09702ad 0x169427549358d5e 0x372e1d684e89b93 0x373628084650a05) (w 0x159a6e7c1b702a9 0x69c4e04dd1833a 0x69c04881509ba7 0x375e2f08a789bab))))) (q (q (q (q (w 0x3766273844309d1 0x13fa6edc2ab06e1 0x1aac5534ddd87d2 0x378623586549bbf) (w 0x16a26f1c6ab15a5 0x11143734de58c3e 0x187c31283bc9bcf 0x37ae07d82f49bd3)) (q (w 0x309a6f6c07f0475 0x66c5074def898a 0xfa61f485069be3 0x159a6f9c3590709) (w 0x37de2928df58316 0x105a6fcc1910acd 0x2d143774dfb87ca 0x37f62aa8940968b))) (q (q (w 0x1a0a6ffc18f06d9 0xeb42764e0185a6 0x3e2702c11b1c07 0x381e08882e9099a) (w 0x372a669c61f19a5 0x16242d54e098992 0x38362ab85789c17 0x25ba4cfc54f133d)) (q (w 0x1a743734e0f8e0a 0x10f422084e51c23 0x385604684129c27 0x385e35783e10b9d) (w 0x157a70cc1b70afd 0x178c35e4e1b8356 0x387e15686689c3b 0x200a710c4cd1269)))) (q (q (q (w 0xeb42084e23812e 0x38961ed84970bd2 0x104a713c64f0cf5 0x38a627f808108be) (w 0x3652715c11b12e1 0x132c2804e2d875a 0x38c635085a69c5f 0x169a719c2890cad)) (q (w 0x370e35085ab1b86 0x382271ac4ab0835 0x2040ac4e378226 0x38ee0cf83729c73) (w 0xc5271ec70112b5 0x30c41854e3f8d66 0x390e0fa85bc9c83 0x1572722c2f10d21))) (q (q (w 0x150c2724e478a26 0x392e10583109c93 0x55a726c11b0609 0x3562727c0270062) (w 0x3946359804d009e 0x1af2729c4270ab9 0x1a8c1884e558d5a 0x396616e82f49caf)) (q (w 0x46c63e4e5b861e 0x397e2ed8a609cbb 0xc12730c6ad1ab5 0x562731c1e30222) (w 0x388c0ab4e65812e 0x399e0f189e69c47 0xefa044c0890825 0x39a62088cf5088a)))))) (q (q (q (q (q (w 0x13fc28083ed1a01 0x179c35e4d018d5e 0xa2432a4e6b8d66 0x78c17383009cdb) (w 0x253615c894c9cdf 0xfca738c6b10619 0x104420d8467009e 0xc427183be9ce7)) (q (w 0x325e3578c9689c7 0x16e42de827b03f5 0x39de2c48a349ceb 0x100c73cc1430ad5) (w 0x404084872a9cf7 0x132408a872c9cfb 0x14f4265899e8e5b 0x276c6ba824c933f))) (q (q (w 0x5ba6bac36306c2 0x12842154e7f864e 0xc7c1264e81892a 0x3a0e37586e704d2) (w 0xbd2742c32d0615 0x39fc0c147f98ff2 0x12240ca856a9d0f 0x3a2e09784f49d13)) (q (w 0xbe4170801f000d 0x39da746c4d505ea 0x150449e4e778bb2 0xbcc12a86dc9d1f) (w 0x3a4e22883d69d23 0x282274ac34f1365 0xd6c68a4a0980e2 0x3a6629289149d2f)))) (q (q (q (w 0x3a525dac11d1769 0x2cd42754e9b825e 0x2bd61088af4966b 0x13d274ec6050b31) (w 0x1ac0a64e9f9272 0x3a8e72881589d43 0x3a962a286310dd1 0x372a753c1a90711)) (q (w 0x1cd403a4ea9898a 0x31ae2c48c6a9d57 0x1eea756c43707fd 0x186436c47bb8f26) (w 0x3ac629789109d5f 0x39ba6f9c1a91be5 0x1fc0a84e6f8662 0x3ad609f84f89d67))) (q (q (w 0x8f275bc3ad09d5 0x176c35e4eb983ba 0xbac18645db8d52 0x2ad607d8ab49d77) (w 0x2b3a0b1c16301f1 0x117c2c04ebd8576 0x3b0636486909d7f 0x13ca761c4310a71)) (q (w 0x3b163c384510d0e 0x15aa57ac6b115e9 0x118432b4ec788e6 0x1a0a764c67b0d06) (w 0x2d12765c625094e 0x13145c14b458a8a 0x5641bf830a9d9b 0x138e22184e29d9f))))) (q (q (q (q (w 0x384a597c6b1165d 0x1acc6c34e13887e 0x1f7629f87dc9da3 0x3562636c53318d9) (w 0x346b04d598d66 0x269e00489a69ac3 0x2f026b6c0311ad9 0x1ac458d4bc18e0a)) (q (w 0x31861288c609637 0x3672668c42519a1 0x240504d9d94ba 0x2c093409f813e) (w 0x1a542e740a18246 0xba473141238b96 0x172e2648cce824f 0x2b8a2e7c083134d))) (q (q (w 0x11dc22d49a78862 0x2b8e0ed8c8488b7 0x333e293852d0845 0x37224f6c58513d9) (w 0x1bac3778c1f0d3a 0x2b944ea882c9b93 0x398e0e982f693ab 0x3b4e0fc805d0449)) (q (w 0x3b5631382cf0d05 0x1a9a76bc5f514c1 0x11143774ed98b16 0x288e31b8a229db7) (w 0x13da76ec4ad0b01 0x3b7e1e484c10256 0x1df2770c5f51731 0xb7c37987270c82)))) (q (q (q (w 0x165417b868905c2 0x168c1de4ee38c16 0x1fc0074ee58066 0x3ba61e485b89dcf) (w 0x12dc5e14eeb8b0a 0x1bba776c4f307fe 0x7ea777c627067a 0x39c62f4ef1807a)) (q (w 0x13d2779c14d0296 0x240924ef58256 0xf3c4eb4ef7801a 0x23dc279812b1df3) (w 0xe5430485969df7 0x14ac26b4efd8d16 0x3bfe3958d6f0846 0x3c062998a3109ad))) (q (q (w 0x42e38d87410215 0x354a781c25103b1 0x4440aa4d53822e 0x46c6b88e4c9e0b) (w 0x3c1e0db815a9ae3 0x215a5dac2e51769 0x37b40074f0991ea 0x3c2e10282329bdb)) (q (w 0x236a4f2c9e51625 0xc0c2928339122a 0x46c00682e914fe 0x1fc0ab4a7f976a) (w 0x2ed453f800f0236 0x2c4e5da8dec94ff 0x37b61c0822f02b5 0x8ec58980970b95))))))))) (q (q (q (q (q (q (q (q (w 0x2c4e08d8ded03c6 0x1fc4a68f0b0499 0xcdc19882e9001e 0x2ed408d8309060a) (w 0x37b411581569bdb 0x37d453f4f0b8236 0x1a940aa89230a4a 0x55a53fc11b0606)) (q (w 0x3c2c53f8b130462 0x202253fc11b1bda 0x22d20cac83f032a 0x186a589c48d0912) (w 0x37b62cd859704aa 0x159275fcebf0af5 0x9ec3344f0b8a16 0x1a1c6c64f0d84e2))) (q (q (w 0x19a41298bf49e1f 0x6646894f118cc6 0x3c5638a86ba9e27 0x340278bc04f09fd) (w 0x257a78cc00b0aaa 0x166c2cc84370c16 0x1abc1f08adc9e37 0x2261d7808895bb)) (q (w 0xf5a78ec12f1d3d 0x23fa78fc72b0f6e 0x12742154f2185be 0x18b437344a98952) (w 0x1a842754f23957e 0x4bc0c7814a9e4b 0x15ac21885669e4f 0x3cae3558a609e53)))) (q (q (q (w 0x37fa796c47512bd 0x17bc72a4dff869e 0x3cc63558d569e5f 0xbd2799c1d115e1) (w 0x1e4c3eb4f35933a 0x175c6354f379d86 0xd3c0cb836c98d7 0x11541e58a2e9e73)) (q (w 0x257a517c8ef09e6 0x15ac7948c45054e 0x3cf63568a609e77 0x172279fc13509e9) (w 0x3d062c4820b0bb2 0x3d0e46581cb10ed 0x20827a2c0910465 0x3727a3c8b90912))) (q (q (w 0x189c131867d08de 0x3d2e101824c9e93 0x1a4c34f86cf0622 0x99412c867c9e9b) (w 0x1dc38d872e9e9f 0x75c393876480ef 0x1de43b681fa8e5f 0x3d4e24386689ea3)) (q (w 0x3d5623a83c307fd 0x1a0a7abc4cd196d 0x110c76d4f598c3e 0x1bbc36685489db7) (w 0x72c17b4f5b8dd2 0x8ec01282349ebb 0x3d8634f86e69ebf 0x2e0641c8b811059))))) (q (q (q (q (w 0x21227b1c18d107d 0x147c0b74f65820e 0x3c5c0a940f781ee 0x1a9434b830e8a3f) (w 0x1e343e885349ecf 0xbd400d872e9ed3 0xf0c279472f85e6 0xf2c73e87c09ed7)) (q (w 0x4bc0a34f6d8792 0xcfa7b8c18f1edf 0xbca7b9c2470496 0x39c0854f7583a2) (w 0x3dde08b8b568217 0x392a7bcc39313ad 0x1ab46ab4e4b8d62 0xebc08c84ec9aaf))) (q (q (w 0x13b401184129ef7 0x72c47c4f7d875e 0x3dfe0e58a1c91f3 0xfba7a0c6b11e81) (w 0x72c1144f81809e 0x29343d983d69f07 0x3e1e31c8f529f0b 0x52a7c4c19b0ad9)) (q (w 0x41c0a44f8b831a 0x3e3e3558d5a9f1b 0x1afa7c8c60f12bd 0x3f462f4f938bda) (w 0x3e5e08c8f069f2b 0x2d027ccc1b90b01 0x289c2d44b4180e2 0x3e6e2608690944f)))) (q (q (q (w 0x55a7cec5250ad9 0x63c4e84f9f8226 0x35c61728d7093a3 0x36b27d0c4c51c91) (w 0x3e962a18fa3898a 0x23ba7d3c99b0a01 0xb845ec4fa991f6 0x14bc5224fab85be)) (q (w 0x3ebe1cb89ec9f5b 0x2bca7d8c1c90451 0x6741b84af38792 0x3ed63b187789f67) (w 0x3ede362852b0dad 0xc027dccb6511f5 0x1c41144fbb8d32 0x140c6a481529f7b))) (q (q (w 0x3f0602a85029f7f 0x31da7e1c05507e1 0x12e426d4fc58396 0xe7c77d4fc7872e) (w 0x3f2e39387709f93 0x14a45784fcd9cea 0x3f460e082f89f9f 0x2c0210dc21b0b75)) (q (w 0x1a2c7744fd38792 0x121c2b24fd591de 0x3f660838bd69faf 0x3f6e305860912bd) (w 0x34060d58b1f1a01 0x3e527eec4b709b1 0x14c1f84f95820e 0x3f861cb84da9fbf)))))) (q (q (q (q (q (w 0x398a7f1c52f14a1 0x7542cb4fe58206 0x3f44eb41d58b36 0x3fa616f82f29fcf) (w 0xe827f5c6430de5 0xe5c5eb4fed8206 0x318450b4fef820e 0xe5c2958cbc98c3)) (q (w 0x3fc625f84f2997b 0xb845f94ff38792 0x3fde2db82249feb 0x3fe60e382a30451) (w 0x522621cc430925 0x166a7fdc12b01fe 0x2dba7fec1cd073e 0x15b27ffc1f907a2))) (q (q (w 0x400623f8405086a 0x1e12801c01b0b35 0x1e1615a806700be 0x13ca802c3491941) (w 0x19a2803c4511e1e 0x1c420250098c7e 0x403613b8226a017 0x2442807c2ad06d5)) (q (w 0x159a808c8f7027e 0x1b1c36c4be397c6 0x187280ac95f2027 0x19043bc50178866) (w 0x19a41298662a033 0x40760ce836ca037 0x407e3c987d70a6d 0xdb2810c3690cd1)))) (q (q (q (w 0x18347b45023868a 0x1b5c2188662a04b 0xd243be50278c1a 0xd741c65029869a) (w 0x40b625c8f00a057 0x108a817c07902a5 0x7d42df503188aa 0x40d6258867ea067)) (q (w 0x3cb2401c80302a1 0x265c151829b1e52 0xd3c4e981971afe 0x40e634285baa06f) (w 0x121281dc63915a2 0x9fc2dd44858a62 0x4640ab503d84ee 0x24b61cb892ca07f))) (q (q (w 0x1c8a820c0530305 0x115433450438212 0x1ec474983d7208b 0x13cc09581310e3e) (w 0x522823c4b911ee 0x89a824c05d0262 0xf5c01f904b808e 0x1ec46c784f7209b)) (q (w 0x2eca827c7910846 0x325482350518332 0x42a823c2ad0b62 0x23dc2799053808a) (w 0x73411450558972 0xab482390550026 0x1904606504785de 0x3ac3648be70d22))))) (q (q (q (q (w 0x1edc38f87910ee6 0x3036022904d0f62 0x13cc60690072089 0x136421a88f7208b) (w 0xab425c84db073e 0x416600f8228a0af 0x213c2d8904720ad 0x40a2823c3f51082)) (q (w 0x411c42950578e4e 0x416e09f8372a08f 0x363c39583d109ed 0x1e3c18b836aa0bb) (w 0xc7618e8510a0bf 0x2fe61ce8bf909ad 0xa8c393871d0ef9 0x1a42830cfff0536))) (q (q (w 0x417c29b90638a1a 0x417e82e87270fb6 0x417c832c12b11ed 0xe7c26c843505de) (w 0x3ffc2c284b909b6 0x419e25c8efaa0bf 0x2ba411181c715e1 0x3ffc2959066a0d3)) (q (w 0xe7c26c843520be 0x24da82fc4b909b6 0x41b6279906b88aa 0x136c1cf906520c1) (w 0x417c42850618972 0x417c8308850a0bf 0x41962108536a0bf 0x41363db87db209a)))) (q (q (q (w 0x27e48268d8f11ed 0x12e426c84db086a 0x14ac836904ea09b 0xe5c26c8435209a) (w 0x16c425c84db073e 0x14dc21083d6a09b 0x4c46c787b70fb6 0xf0420b80590292)) (q (w 0x136421a839113f2 0x12e426d839f072e 0x1b624fcc5dd0b62 0x80436382250b2a) (w 0x1c7c393876b0efa 0xe7c7fd81490262 0x1a427fdc29b0546 0xdb42c7904f862e))) (q (q (w 0x1c9c3be86c70db2 0xf0427b812b0286 0x3fec02c805d082e 0xe7c1c885dd13f2) (w 0xa8c2d884b909b6 0x417c82690470536 0x312c26d458f8b1a 0x13ca2c7c58f0972)) (q (w 0x41842b589f99d26 0x363c3db8397184a 0xe7c0ce81470262 0x21042c784b909b6) (w 0x312e36286da8b1f 0x1c9c82d871d195d 0x41447b8ffb8262 0x29322c7c58f01fe))))))) (q (q (q (q (q (q (w 0x3ca42b384510a4e 0x411e25c856b09e6 0x41360ce81310e46 0x1edc2118cbd07ad) (w 0x163c420505f8e56 0x1e3c18b899c8b1f 0xbbc26c850d0d22 0x12e42c288f70256)) (q (w 0x166c5358690a0c3 0x29ae07d84d50a1a 0xc76344831d0f1d 0xbbc5e88a6b1d82) (w 0xc743484a6b8972 0x29ac42b852b0d8a 0x2fe4393906720c2 0xbbc25c85851ffa))) (q (q (w 0x23dc098812b0b1e 0x50c614900c863b 0x1be42b586cb06aa 0x1b1636985370de6) (w 0x2ff2535c3170f1d 0x163c3624bfd8d62 0x1f6c26c8435025e 0x108438f87971b1e)) (q (w 0xe7c78f845508a2 0x4ac09884db072e 0x12e4279831d11ee 0x22a45fe886ca0c3) (w 0x418449b8bfd91d2 0xe5c1cf8f1f08aa 0x12e4279858f09b6 0x23dc09781310256)))) (q (q (q (w 0x9c41005061863a 0x1b12833c2250452 0x2f4418446c588aa 0x419c0e080fb0b1e) (w 0x4ac082871f0ed6 0x4c418e90610282 0x41ac82f506f91ee 0x4148378bfd18da)) (q (w 0x4c4097831d20c2 0x12e447b84f30256 0xbc090431d8b1e 0x5222c7cc7d190a) (w 0x417e6c7872b00ba 0x2102830c0470449 0x1c145ee431d863a 0x1f4429b506f8672))) (q (q (w 0x1b4c5f3901ea0e3 0x1bcc61786f8a0e7 0x16dc8399075999e 0x5c00f822503ee) (w 0x4ac1e483cf1ade 0x136c21a84f30262 0x23dc09784b909b2 0x764120878ea0e7)) (q (w 0x1d9428690670d22 0x1c41e18d910ed6 0x35bc38f87270f82 0x13cc098812b1b1e) (w 0x7d42e65077886a 0x7c44c82250bae 0x162483b8399002e 0x13cc1e088a30d62))))) (q (q (q (q (w 0x41cc83cc8a10972 0x23dc25c84d909b6 0x1b04379507385de 0x3d6283ec6ed20f7) (w 0x22a27acc5e90e02 0x8942db9073126e 0xf246b78017003e 0x4c409582ef20f2)) (q (w 0x136c21a84f311ee 0x1be2839c4b909b2 0x8a42db907986d2 0x5c00f8c75044a) (w 0x1de283fc3c91ade 0x8a4138876d0546 0x5c00f822520ce 0x4206098871d20ee))) (q (q (w 0x257c3f486c71d5d 0x41fa841c52b0f1a 0x404c29b507f886a 0x18641eb87770842) (w 0xa8c3e987df0f6a 0x9c43b58771055a 0x8948338229033a 0xe6400b801f18ea)) (q (w 0x10d4839907f20ee 0x13cc17784d909b6 0x23dc098812b0972 0x135c21b89faa0e7) (w 0x80277fceff0a66 0x3c0c0ec8227047e 0x4ac7fd41d9a0ce 0x41cc08288451ff7)))) (q (q (q (w 0x2192839c8f7063a 0xce4619838f0e0a 0xa641b3907520ff 0x8a40c581f70b6e) (w 0x5c00f8c75044a 0x4ac1e483cf1ade 0x13cc47b812f0262 0x12e426c84db086a)) (q (w 0x3a4c21086c4a0eb 0x1f4c3da879907ae 0x419c3b587710eda 0x41dc1cc8017003e) (w 0x4bc09882ef20ea 0x10d41b384f311ee 0x1b1625c84d909b6 0x4ac83b83c91add))) (q (q (w 0x1e6621a84f30262 0x21b283ac93710ad 0x1dcc83350779712 0x41d42db84550846) (w 0x8940fa90770a56 0x1b143cc8017003e 0xbbc26c84db086a 0x13cc47b812f0262)) (q (w 0x3bfc42b46c58972 0x7641e483cf18fa 0x1c7c393876b0eca 0x1b1407d81050282) (w 0x13cc095813120e6 0xc7417784b911ee 0x1e348419070863b 0x3bfe63e88568d8b)))))) (q (q (q (q (q (w 0x762838c1eb001d 0x1c7c393876b0eca 0x89478182268ecb 0xc7618e88409e07) (w 0x41ce00b83f91add 0x3c7a841c0170299 0x26ec442508595a2 0x2f9c2db89f4a10f)) (q (w 0x421c38e8caf0f1e 0x143478f85850d22 0x421e39385370842 0x14ac844d06b0845) (w 0x4c41cb90872117 0x1f6c26c84db086a 0x4ac25c84f320be 0x40a437b508791ee))) (q (q (w 0x423642285370a1a 0x70c846852b0845 0x35bc1e483c320ce 0x1dac843879920e6) (w 0x417c38f87270fb6 0x13cc47b81310256 0x12e426c84db086a 0x421e17c8884a0bf)) (q (w 0x4204846c5b70df1 0x421c279836905f2 0x12e426d84d911ee 0x7c63a82250452) (w 0x136c82f839f002e 0x3fec442505f8972 0x23dc82f8107020a 0x26ec4214ffb863a)))) (q (q (q (w 0x89c13c80d2a0bf 0x1a4416f877d053a 0x14dc05181a50a1a 0xfdc3e690670386) (w 0x41cc6b7814d0792 0xd9c097905f0f32 0x1d646c787db0e4e 0x1c6c39b871f0ed6)) (q (w 0x23dc09884f30256 0x12e426c84db086a 0x14ac21a90888147 0x363c26c84db0146) (w 0x299c25c84f311ee 0x34e17c88428147 0x24dc13cc5b720cd 0x1cde8458773053b))) (q (q (w 0x1e6649b845512bd 0x34a840c3cf12bd 0x28c08284db003e 0x28e18e84b91ff6) (w 0x9e2069c7270f1d 0x8942118f110ee6 0x114473c906684f3 0x1c7c667876b1df6)) (q (w 0x4ac1cf81cb1b1e 0x136c27988f70262 0x41c26c852d0a4e 0xf0c211478f8972) (w 0x4c40958d8f1ade 0x3c4600f82f89cf3 0x149c296878f1cf2 0x210c08384d909b6))))) (q (q (q (q (w 0x28c25c88f709e6 0x74417c40a3863a 0x1be42869030863b 0x1c9c3c7d0290dee) (w 0xe7c18e8d8f1cf3 0x4c40958435020e 0x28e05188409ff7 0x24dc47a827f0f31)) (q (w 0x32bc82286488f33 0x16141eb87b50ffa 0xd3400380eb0d22 0x1c7437b8be71576) (w 0x211421084f3008a 0x23dc05184b90a1a 0x40c61cb839f086a 0x34d4843ce39001d))) (q (q (w 0x394099885d0356 0x422e1a286f8a113 0x228c22a86b10626 0x108c25c84f3079e) (w 0x227c44c90890e56 0xe7c25c84f3008a 0x2c7c8435089872e 0x1ac443488b30356)) (q (w 0x88a843c2e5061e 0x1e3c6578201038e 0x25423c7c71d0ee2 0xab4822508f8e02) (w 0x421e1cb9086a08b 0x3948438b6111ad 0x1be41a2834f000e 0x422480f8455079e)))) (q (q (q (w 0x13cc02284350146 0x421e1cf88f70972 0x1ecc0758c6907ad 0x11542118a4d0e56) (w 0x31a602289370d86 0x216c44981ab211d 0xf3c37c834f208a 0x221444b901f08aa)) (q (w 0x31a4843888d1456 0x149405190311046 0x23dc27984d9086a 0x136c1cb839f0b1a) (w 0x12ac20850318972 0x8546b350458bba 0x20cc837883ca10f 0x34ca844c58d1052))) (q (q (w 0x41bc5ca8d339a6a 0x296c8434b95836e 0xb944c286b10622 0x236455e8d3591ae) (w 0x236c19c8bdd0e06 0x30325cac58d172a 0x23dc33484550c72 0xe5c1cf84b909e6)) (q (w 0x11cc256880f055e 0x423c38288930b02 0x223451588971322 0x16340519089172a) (w 0x14ac6344b9586ce 0x13cc47b9031172a 0xe7c26c84350a4a 0x2e5625c84db072e)))))))) (q (q (q (q (q (q (q (w 0x2f9c1eb85b30d21 0x14dc606c4210a1a 0x1e9c3d787d518d3 0x35bc1d180eb0f46) (w 0x40c62798045086a 0x1a4478187670f81 0x1c2e880eb03ea 0x14345f38abb0c6e)) (q (w 0x1d843b681d8a10f 0x421c844c78d149a 0xf2441b85890d62 0x10d481883c307f2) (w 0x20d427980450782 0x1a0a843c8f70972 0x3d62848c61f0bd2 0xab44038839095a))) (q (q (w 0x20b411482990556 0x421c1cc8017003e 0x3d6641a8833107a 0x1dcc11185b70401) (w 0x115436c842304aa 0x24dc361823f0546 0x1c747ac852b0f32 0x12e42798045086a)) (q (w 0x1dcc0ec479991ee 0xfe41e490889eb3 0x1e6426d50878786 0xc4a3ccc4b909b2) (w 0x1a4c36086f7068a 0xf240ec50939c1e 0x1dcc3b389e307f2 0x3fdc7c250958846)))) (q (q (q (w 0x42541cc8017003e 0x425e295893708aa 0x10d42929093107a 0x23dc25c84f3008a) (w 0x20cc3cc882b1052 0x1e6625c84d909b6 0x161c3e087611eb1 0xfe41e486911eb3)) (q (w 0x2aec003903101d6 0x40c2849c4f3008a 0x10d4849850d210e 0x23dc42284f3008a) (w 0x423445150318972 0xc2c18883450d62 0x13cc44281f505ca 0x303484050878972))) (q (q (w 0x1dac3bc87750402 0xa8c65787b50eee 0x89413890870e3a 0xe6400b801f0452) (w 0x11421a90310006 0x425c47b84b909e6 0x12e42798045086a 0x1434844503191ee)) (q (w 0x1d940758f590d22 0x1b1629586c48ecb 0x3d661cc83c313ad 0x12e426c903109b5) (w 0x3c0a818c0a3172a 0x1eb434887670b6a 0x278c1d180eb0a1a 0x16d602284351ade))))) (q (q (q (q (w 0x2d4c382870d11d9 0x1c0c4ad4b53836e 0x235446d88d90672 0xabc2474b5396a6) (w 0x224a13cc22904f2 0x221c44b8991211e 0x9e45a9cb53111a 0x16dc5f3878d0f8a)) (q (w 0x7c11482250532 0x11421a85250b6a 0xf3c1e4836711ee 0x2f9a13cc4b909e6) (w 0x3ac28686910b66 0x9e400b907313c6 0x11421a83c9079e 0x9e647b84b909e6))) (q (q (w 0x1eb43b4876703b1 0x198a0ecc3a30f46 0x11545a982a50c3a 0x1f7c3da83d71d26) (w 0x419c14c876b0ee2 0xd9c0ec801f0452 0xe641e187648b6b 0x10d429284b90b6a)) (q (w 0xce469a45b5808a 0x1f161b38bfd1c1e 0x1b043e2835f10b5 0x4cc3d185870d22) (w 0xfe483983a301d6 0x9e42da8059002e 0x13cc02284350a4a 0xe3a13cc8f70972)))) (q (q (q (w 0xf5a2dac3390e0a 0x1ecc1cc801f1fee 0x24dc22a8a4d212a 0x23dc25c84f3008a) (w 0x1f1613c852b086a 0x5c1fc906b13c5 0x40c413c852b0f8a 0x136c21a80a30f32)) (q (w 0x2e5425c84f309b2 0x1e663958e7884f3 0x15aa3e2c0a31045 0x257c228845520f2) (w 0x257a3efc71d0536 0x24a25a9c3cf03ee 0x3e1422a86f9069a 0x3fe43ef822716a6))) (q (q (w 0x13cc02288450e3a 0x2e5629388f70972 0x1d23efc2a30fbd 0xf3c66787351c76) (w 0x1cd4399878e9a6b 0x1be40cf834d00ea 0x3e1422884550ad6 0x11442287df1a6a)) (q (w 0x149c47b84b909e6 0xe5c1cf8435172a 0xc09b40758146 0x1cce66789e30e9e) (w 0xe641e183f90ec9 0x11421a84b911de 0x149c21a87328e6b 0x76475587ac8e67)))))) (q (q (q (q (q (w 0x5c82c41d98746 0x11442b5819f03b2 0x1f7c4e9873311e2 0x10d42938735008a) (w 0x211447b84b909e6 0x2ea203ac0a300ea 0x19145789069038e 0xd523b2c5850b6e)) (q (w 0x1d9457486f903ee 0x3ac09986910d96 0x3e143cf872b0b0a 0x149c02284b9199e) (w 0x1e3e5b088508ecb 0x23c422a86f9068a 0xd9c25c84f30eca 0xe7c1cb88f71086))) (q (q (w 0xb623b2c075086a 0xd54381825f04de 0xc6c83e8389070a 0x1bcc063818b068a) (w 0x7645fe856b0df2 0x23c422884550f2a 0xe8c4f181330f46 0x13cc1b380451ade)) (q (w 0x11542db8f84818f 0x7d418583450df2 0x31c00b801f044a 0x210c279804518f6) (w 0x28c03a87650e6a 0x149425c84f311ee 0x9e42978527086a 0x1d625c84d909b6)))) (q (q (q (w 0x31e81d8b671305 0xe220ecc2150b99 0xc3a12fc6eb13e6 0x9e634986c11862) (w 0x1cd61ab835b0499 0x181464c4765861e 0x1ce23efc6ef183e 0x6c11447398026)) (q (w 0xd3c84649f38026 0x1ca43b6813720ce 0xa6c1518caf0ef2 0x4c00d89f3044a) (w 0x1c74085804501ce 0x11403a80a3108a 0x2d9e47b84b909e6 0x1cda5cac76b20cd))) (q (q (w 0x89402288570a66 0x1d482a80130036 0x23dc25c84f305de 0x1d407d8c7d0146) (w 0x198a39bc2ef16ce 0x414a60fc45108aa 0x23dc26b84f3003a 0x1d40518c998972)) (q (w 0xbe203ac73705de 0xd3c1b547378386 0x4043938007195e 0x1b2c61a4d358212) (w 0x11543648422986b 0x1de271dc6f90dee 0x30d471d83530e6e 0x3aae12982289cf3))))) (q (q (q (q (w 0x136426d84351cf1 0x13cc022872b0e46 0x11400388f70972 0x39e647b84b909e6) (w 0xf3c31c8be713c5 0xd8c65f4ff78792 0x407a818c7a1197f 0x1bdc37c86c908aa)) (q (w 0x415617082f4a0a7 0x72417c4e799cf2 0xd4c4ce4e799cf2 0x34d282cc77905e6) (w 0x13cc02288450e3a 0x41a673c88f70972 0xe4c7ac8f6d1d81 0x3db608084b9072e))) (q (q (w 0x2d9e051906916cd 0x41a625585e90821 0x237a03ac0751085 0x1a7c3b25073965a) (w 0x41cc31686eb0d26 0x41ce38286ef036e 0x108a83cc35d0711 0x8941e785b717ce)) (q (w 0xe74783805920ce 0x237a783c1cb0fd6 0x41a442950819a8e 0x41a60db9081108e) (w 0x10bc21b8f1f131e 0xe447b683a3083a 0x1eb408081090782 0x1a4c3b250879cfa)))) (q (q (q (w 0x214c30f8d3f1ec2 0x1c1484090730676 0x190437c5073836e 0x30d43bc83532103) (w 0x421c26b852520e6 0x3c1c39181c305e2 0x404084871f0ed6 0x13cc02280fb1cfa)) (q (w 0x419a844c8f70972 0x4212846c3f90792 0x42341d19069083a 0xf041c890870d12) (w 0x1c7c3b58f070f5a 0x3ec73e81010212 0x23dc25c84f3008a 0x2f9c21c8536a10b))) (q (q (w 0x88c10085b71606 0x30d482c823f054a 0x421426b852520e6 0x1b4c0038f072112) (w 0x39f43ed872301f6 0x114084871f0ed6 0x40447b84b909e6 0xe5c3f54f079cf2)) (q (w 0x28c78387c4a0b3 0x1f16426807516ce 0x1154526852b0a21 0x23d449b8f0102ea) (w 0x34d44548b678d86 0x4040038723186a 0x20f269ac0450212 0x34d45b388db1b9e))))))) (q (q (q (q (q (q (w 0x4240808723000e 0x13cc0228e7901f6 0x15a5b3c8f70972 0x2d9c03a4d35816a) (w 0x20a23e2c0a30f8a 0x11543dc4b6798fa 0x1a244ce86f314d6 0x11440b9856a94d7)) (q (w 0x3c062968ccf1c76 0x15940b9842f1c75 0x1c78084d70ace 0x39e408481011cfa) (w 0x23dc25c84f3008a 0x1d63e280a300ea 0x199a051c4510ad5 0x199e14f822704f6))) (q (q (w 0x126c3e2c4a70855 0x1ea41e183a29cf3 0x14dc3e887d70f1a 0x1ee43e64537886a) (w 0xa9414f87788f53 0x3c1e21c861c8faf 0x41ce299852b1499 0x421630f85e90b5d)) (q (w 0x421e1a3834b0ef1 0x802832c41d20c9 0xf0c1e484230ee6 0x423610e8404a113) (w 0x136426d84351add 0x187c7e88b909adf 0xe4c1e58f589fa3 0x423e0d5883e9eb3)))) (q (q (q (w 0x892830c03f20c1 0x418427b80430076 0x1c04381889ea0c3 0x108c21b866aa127) (w 0x184200509597c2 0x40a41b550978796 0x227c642888ca133 0x1c04449509b91b6)) (q (w 0x1a6c2d3509d911a 0x42860d58154a13f 0x1012851c5d30b4d 0x18b40f650a58026) (w 0x428e2c490a2a14f 0x1a852c4312149 0x6c441250a981ce 0x2132493c9271066))) (q (q (w 0x1c345c550ab836e 0x42be156866aa15b 0x24fa03ac21900e9 0x3012858c27b04ee) (w 0x193459546d58daa 0xe7482e84229657 0x345c26c84d701fe 0x41c26c4c058972)) (q (w 0x25c2fb8e349a2f 0x21340d8883ea167 0x42de01d8402a16b 0x20fa85cc3331299) (w 0x1b3c75250bb8352 0x2b2c4a689811cde 0xce42da894f0572 0xe241ab894c8b6b))))) (q (q (q (q (w 0x25345df494f871e 0x2efe4a78333170a 0x75a737cc711ce9 0xfc27b4ea58b2a) (w 0x3fc6c7814b0e56 0xbca85ec4b9033a 0x24440950bf8d12 0x382e2ec8e0aa183)) (q (w 0x430e41981071119 0x20225d3c097174d 0x6ac55450c58332 0x208a554c83f108e) (w 0x41c41a50c794ce 0x423c42650c9911e 0x432e0d38808a11f 0x17dc6d350cd907e))) (q (q (w 0x6d45d98808a19f 0x41485e4bb38316 0x2aa6554884ca17b 0x52a705c1e31c15) (w 0xb2412650d180b6 0x17dc11b90d3857a 0x435e0db8844a1ab 0x226286cce771145)) (q (w 0x78c51b50db9cca 0x437e2c28e74a1bb 0x326285cd0b92055 0x40467588cad2022) (w 0x42f46c7908309b5 0x42485450838972 0x4240cb90a8a17b 0x13cc02289110ace)))) (q (q (q (w 0x1362870c8f70972 0x105264cc4b91932 0x438464c50e38bee 0x81405e80569933) (w 0x438613086ee840b 0x43964468e6711a9 0x20fa873c9db0dd5 0x49c00750e9825e)) (q (w 0x1fc048808b1036 0x12ac2fb8680824f 0x235c73b88d4a1d7 0xdb41539086a1db) (w 0x2022153c19306e6 0x399445c50ef836a 0x2a862978aa0a1e3 0x333a879cb6d1709))) (q (q (w 0x420e0ce85672106 0x392a87ac63d0cd1 0x1a8c51a50f785ca 0x43e62f28a359c96) (w 0x2102808c52f2021 0x2d9c41e50fb80ea 0x11442114b679056 0x15ac6058f291b1e)) (q (w 0x2d9a87ec13f020a 0x23dc07d90fd2022 0x238a808c4b909e6 0x3f2625c8bfd1f92) (w 0x110473482310825 0x25bc37687030c62 0x4bc7e48c8515c6 0xb9486e82791046)))))) (q (q (q (q (q (w 0xe4447b84cf18f6 0x1141e08847108a 0x10d475888f709e6 0x1364293852509b6) (w 0x8c687d84b92022 0x3dac1cc8d911045 0x149c26d84350462 0x210c25c901109b2)) (q (w 0x16d638285b48463 0x252c0ed82e50ec9 0x80c83b4c7b8612 0x31ee63d8339149e) (w 0xd645c4832f1e95 0x17dc73990ea865f 0x138c42f8e6985a6 0x383c6cc84490ae6))) (q (q (w 0x219443388690e0a 0x43dc3b28f4d065e 0x163c86e81c101e2 0x133c1728c8515c6) (w 0xcbe48f833909de 0x3c4a680f11285 0xb9483f833903c2 0x236c84d897906ba)) (q (w 0x42e44a7444990ca 0x80c527894a8ae7 0xd1407d830b0626 0x368463d491f91ea) (w 0x43ec48f80fb16ce 0x1a442d987cc923f 0x1bcc80983170daa 0x16cc7c243178d86)))) (q (q (q (w 0x4cc5358f590d22 0x1e7413f804506aa 0x13cc37984550f72 0x11543dc83170972) (w 0x14ac26d84f30de6 0x23d448888f70a66 0x40ea18bc4b90d86 0x2ff45c486d583ea)) (q (w 0x42b42da88ed10da 0x8c463d832f0892 0xcbe48f831721f6 0x20dc37485851d39) (w 0x70441a90f71e9a 0x1c146428ae321ba 0x3684419883d0672 0xc5c11890fb065e))) (q (q (w 0x32fc4c6432f923e 0x247e19e844993b6 0x21124a1c0590465 0x6c42b9432f865e) (w 0x368442d45738e0a 0x431c18b88970ae6 0xcbc44688851052 0xd62118d0fb0462)) (q (w 0xcbe753838f058a 0x225e8558aa11dfd 0x211c4298209136d 0x20240078e89141e) (w 0x253e0d9818b2176 0x236c571873512ed 0x53c18b894f001e 0x225c07d8111022e))))) (q (q (q (q (w 0x53e11890fb036e 0xc5e007807f02b1 0x53c0aa8111022e 0x210c422823121f6) (w 0x8c61cc8f78829f 0x112244bcba510b1 0x1caa224c98514ba 0x20f24a7c0ff020a)) (q (w 0x2142224c2e50892 0x11244124b67a1ee 0x2ff612883728893 0x1b1263dcc8921bd) (w 0x20da362c4a50c8a 0x42142c48839131e 0x20d40f185f10b56 0x108c1ce842f086e))) (q (q (w 0x74118872b105a 0x2c1c574439d8722 0x9bc10181fb21aa 0x8c52d833513b6) (w 0x1cac072812103c2 0x278c41682e507ae 0x1ec43dc87710846 0x247c86e41218f22)) (q (w 0x20d248fc39f106a 0x1bd2583c8371cee 0x22c0074d998c82 0x101402c81509b43) (w 0x423c80f84311552 0x3d2e65f830a9d4f 0x1bd412783970d89 0xd1465f884710a2)))) (q (q (q (w 0x3c4bb8e3921ee 0x10d4361908f107e 0x1b1648884b909b6 0x237447489db21b9) (w 0x8cc12d8cbe9e9b 0x437403f89770412 0x3de6471800f03c6 0x25dc51b81db197d)) (q (w 0x45c088800f13b6 0x3de608881171ef2 0x3de67bc83631319 0x8244ed82850465) (w 0x78c86e807f12ee 0x3de44368867001e 0x22c27bcc1170222 0x39944234fc99b8e))) (q (q (w 0x1b6a83bd08f2023 0x1b0c09b874920e6 0x12e4279804516e6 0x196c2ce507f91ee) (w 0x38ec13f87cd0c92 0x107c2868be70d22 0x3a9c202877b0fc2 0x1d2c3a7872909ae)) (q (w 0xe64009801b0e8e 0x1c7487d8007026e 0x41fc27983c9008a 0x12e47b588f701ce) (w 0x414a20fc14f027a 0x8c426b810b214a 0x107c55d834f0d92 0x39c83f84f3008a)))))))))) (q (q (q (q (q (w 0x4f425c8f6b11ee 0x2564093441f829e 0x15ac09b84891576 0x1d3c0ab818b0036) (w 0x333c0aa810b09aa 0x114073841f1932 0x43ec09e88f709e6 0x42e0a784b91ed6)) (q (w 0x6ac0a88eb31b41 0x49c7338866824f 0x49e09e800701ca 0x107e5b9834f20a5) (w 0x49e02290e5024e 0xfdc0938a9f0ad5 0x136c21a8399072e 0x12e4279810b1222))) (q (q (w 0x42e87d814f11ee 0x4447b586c51ef1 0x3ec26d8397022e 0x10d4279841f0972) (w 0x3ec48884b909b6 0x2a846bf8f78824f 0x136c1cb83f7024e 0x12e4279810b01f6)) (q (w 0x3f22085d0fb029e 0x7480141279cce 0x49c5fc84230e56 0x1a1436486f908aa) (w 0x43ec83b8abb069e 0x42c25c84f3008a 0x1b160a788f701ce 0x12440bc80c906dd)))) (q (q (q (w 0x1f1c67c834f02c2 0x1e447c281370eaa 0x411c2288749199e 0x149c0aa818b0ad6) (w 0x39c3628c990a5a 0x12e427980450e3a 0x42c09e814f11ee 0x4cc3958e3a8193)) (q (w 0x49c1cf8aa9069e 0x10d425c84f3008a 0x191479d836e824f 0x7ec57441618df2) (w 0x5820bcc34d0de2 0x161434881791306 0x149c09b873301d6 0x33e41a7816082f3))) (q (q (w 0x1d243b68f8502f2 0x62c2b5904708a2 0x10d4093852702aa 0x1d4064891109b6) (w 0x12e427980450e3a 0x43ec09e814f11ee 0x107c83b40c98216 0x49e21a84b909e6)) (q (w 0x214c376867321c5 0xa444c189db1d06 0x25ec4288279068a 0x25c87c82e512ee) (w 0x2a844238857001e 0x136c2928391024e 0x3ec08881171222 0xf0487d810b0192))))) (q (q (q (q (w 0x3260a784b909e6 0x14ac21181051b1d 0x135c361902d20fe 0x23dc25c84db01ce) (w 0x49e87b88368217 0x12e427983c916cd 0x11540854161a1f6 0x42e25c84f3126e)) (q (w 0x16146068c510b2d 0x1edc1e7905b157a 0x253c42880d3109e 0x399c22490f7020a) (w 0x135c27980450e3a 0x12e426d80e701f6 0x16145fc417991ee 0xd3c41b883520a6))) (q (q (w 0x399c87b81791d36 0x58406484f321f6 0x12e426d80fb09ae 0x208a085c14f0216) (w 0x23dc26d810b21fa 0x42e06484b909e6 0x29aa0bcc4d50db5 0x3e142d9869101d6)) (q (w 0x11540bc89110a56 0x1143618937205a 0x5e647b84b909e6 0xf3c2c28ec11809) (w 0x12e47338b67109e 0xdbe07d80452152 0x49c36483cf0739 0xe7674d8abb107a)))) (q (q (w 0xe7400e84d506dd 0x39c25c84f3008a 0x39c00e80d311ee 0x13cc022871d21f6) (w 0x3240a788f70972 0xdbe0b0810b02f2 0xe761a2898d13b5 0x35d44c6441f930a)) (w 0x237447488691e9a 0x6c5a1ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1106912743459221716996),(16,62871669684270893737582734),(21,125355601207437),(58,5839167529),(59,21762140573662811898560516),(68,7859249834636969386117),(79,900812294652559497),(80,116560313385109),(81,53331616129056),(97,549707644132965457774102315142),(99,925799),(100,815235651032752180),(105,2140056527769685770244),(108,64986330637898063820193927),(116,1751951388109856789),(123,14161494171),(133,815199367014678580),(144,12706153604097014680588726903106154325884238174816578721333252),(145,1071984270166769830),(147,815244451487989784),(167,47834460586036),(176,99511641481289),(177,7748474781955536355475),(181,8043649699386536173714),(188,4612077878329045721140),(194,67102983767833649421090950),(202,86871083065377),(234,88255311515560969450618884),(236,9076843046387410583687),(258,7305698876043176247431),(259,1040433780048076967),(269,4058747620857078947877),(280,27203967239142594794635270),(290,220455974060076),(303,9445872497404247769248),(316,2056370),(334,727946524651288886296765857798),(339,217707664629777),(365,8855301951524280041616),(369,1751932144374407186),(389,1556646),(393,16510337205),(395,761196308224688260),(398,55528894341140),(405,1108009767241474203),(406,113260906021007),(407,77378373745318368485040281),(428,106115691282591),(431,106113543643272),(439,815199367014547477),(462,1139514621721649215),(469,923348437818286213),(500,9076798001593970188423),(527,1139510222869659711),(529,224306412503116),(547,108313439215748),(548,54710129021687399526416408),(549,66800826099900788803485832),(555,495443793135919174),(556,136905708085417),(557,62128246087753),(578,563003284902903825),(594,68727060881470),(596,123709689569425),(609,14351972260597132320786),(617,8412530502476195242009),(625,125359158239381),(639,14899929286),(642,123709488226505),(655,8191322730618124664967),(656,76171403451734880096239771),(667,2515266407878315379145049138307076),(696,9335178524913900683425),(697,1139534413736255647),(707,213861857525859),(711,9335007370533055692946),(712,37782953708079925550268453),(730,9335065917328211648672),(741,1026937826452086931),(743,8523422693281852891271),(749,16712081639),(819,4169450593401734242312),(866,619036517241251473250621095966),(872,77380587620352029118341288),(874,11208106087),(901,16711950529),(909,213856219611140),(910,532539),(911,216055242866692),(912,222855504085979434330626260996),(913,218254266122244),(914,213858904293420),(915,222652312633348),(916,3318039),(917,224851335888900),(918,117110136324243),(919,30225101070441715888963590),(922,12953575596),(923,29140078370836),(924,22542538678277),(925,3186959),(929,3252501),(930,4362559520),(934,1153060608666992819),(935,3350807),(937,3318043),(938,3350811),(942,3318049),(943,3350817),(945,3252517),(946,135252883685548),(947,3350821),(948,3186983),(950,3252519),(951,3285287),(953,3350823),(954,1787960941393371154),(955,216057927548972),(956,217707194990636),(958,222105241501740),(959,224854020571180),(962,18610672678221916912980718385530798089),(963,67076719501344),(965,3350833),(966,213861052039244),(967,12752167014),(968,216060075294796),(969,220458121805900),(970,3187007),(972,230279819517383825718555754500),(975,3350847),(976,15503704236),(978,9335137999112310874271),(979,3252549),(980,3763586205431351590988),(981,3318085),(983,3187015),(985,3252551),(986,3318087),(988,222657145061452),(989,27204004159657838140555282),(990,68725987041312),(991,218259904036963),(992,224307217989731),(993,216060880781411),(994,1085491219885859022),(996,3285329),(997,3318097),(998,222108194734179),(999,68727664844845),(1001,3219805),(1003,1783487578738401321),(1004,3318109),(1006,9445872508950864896200),(1007,633901772789619494721535385668),(1009,1035946125889519784),(1010,54429382639636),(1011,486444288650321940),(1013,55529901039657),(1017,9335065928324669931654),(1020,1955562061586669551620),(1021,1955562061588078952454),(1024,8892362091552025682056),(1025,68915450241121649203290260),(1026,59380406329380),(1099,756691603179241504),(1143,56630687973449),(1144,56630687973455),(1145,84122438606985),(1146,1024062),(1147,5839167510),(1148,37783101282028116576215081),(1149,679998),(1150,110511187443849),(1151,46732801359897),(1152,1071984270166614182),(1153,67077793439806),(1154,1044962122311188646),(1155,102265185853589),(1156,328780366661992465),(1157,123710025072799),(1158,5838888982),(1159,9445872506202152935572),(1160,50583374045204),(1161,99516071190662),(1162,1024092),(1163,959382182841196677),(1164,14631198875),(1165,47833453682713),(1166,1157562001754161216),(1167,5131897815101076552845567562285061),(1168,60480052568134),(1169,990909030104211609),(1170,33854018585810625662386222),(1171,869283245211238424),(1172,3763397025106856566790),(1173,140754200109225),(1174,454910297179234340),(1175,8597047484457519939624),(1176,8707894651363880632489),(1177,14429962418),(1178,127008023134409),(1179,1024110),(1180,901203),(1181,7382687814),(1182,990909030104408265),(1183,8389509182),(1184,122060220735623),(1185,792726454291169289),(1186,140754200436937),(1187,837769048171552933),(1188,84122639433780),(1189,135802303979668),(1190,106115355779241),(1192,9445818456959310438560),(1193,901171),(1194,7379386762146062336052),(1195,9150274193224595308596),(1197,9445872508951536042172),(1198,62129319837744),(1199,3320765255823988736044),(1200,17181909207),(1201,2097401),(1202,117110606307475),(1203,959366236432547972),(1204,9445818439365111021737),(1205,968384434159108228),(1206,16510238783),(1207,9445872513898734166197),(1208,120960709206164),(1209,8560185559446818193543),(1210,13355376702),(1211,12752068743),(1212,106114214781063),(1214,55529901023268),(1215,13355376722),(1216,9445872497403912134830),(1217,7584145470),(1218,12617949332),(1219,15089571773478917521414),(1220,105015844151461),(1221,12013584516),(1222,12752117929),(1223,62129655570512),(1224,6641553030194527731764),(1225,56631627382820),(1226,123709488152735),(1227,745534),(1228,77380587593335931865440464),(1229,1728678),(1230,507955),(1231,1139534415481462938),(1232,7010483411371183726734),(1233,9445872500154973159629),(1234,46733808001044),(1235,68726255394893),(1236,131407076188334),(1237,1040442028197224580),(1238,981901830849675412),(1239,9445746390018014355616),(1240,77380587593332631719485609),(1241,5838979094),(1242,14429864102),(1243,8892235973167320187016),(1244,117110136283270),(1245,55528894308372),(1246,959350843269759108),(1247,117108257235078),(1248,905311496300560529),(1249,1080899648857907232),(1250,110511657263249),(1251,1024108),(1252,5829819681375976235038),(1253,8560320698775009566884),(1254,117112150016204),(1255,5570469908),(1256,35737349382169),(1257,53330676416543),(1258,900803498021822473),(1259,3320765255821304053764),(1260,76171182117838041390874820),(1261,139100905971886),(1262,810742502202318997),(1263,563000535318634528),(1264,110620845065366719391342655),(1265,30226466255621554296102916),(1266,563012083076866084),(1267,12148048020),(1268,9335097462319832735940),(1269,9335097462319832735908),(1270,463926291520200745),(1271,4612194980717128228932),(1272,135252078223508),(1273,26391030702085),(1274,454892702644117542),(1275,12013912236),(1276,98531217826241567481462790),(1277,8389492828),(1278,9335160511064878760114),(1279,486444289657053225),(1280,68916151280401209981665300),(1281,360328107062009881),(1282,4169401049959085973529),(1283,68727664943149),(1284,3579060203602160377881),(1285,11878801440),(1286,508942494772543496),(1287,62128916791313),(1288,67626139820052),(1289,68727664812117),(1290,8389402709),(1291,2140029502323630850052),(1292,50583239548948),(1293,1153027620096827559),(1294,414377898519330836),(1295,109953914445833),(1296,454910296508121096),(1297,9445818460804647608401),(1298,184665178586136593),(1299,71335183677961894102401192),(1300,328801260268757017),(1301,8412616116498780954676),(1302,33854018585804027250196524),(1303,277332119701522291667169853444),(1304,563017029805252677),(1305,135252682326188),(1306,127558852591785),(1307,12617949348),(1308,328789163828887577),(1309,810698516166377497),(1310,508960089106333704),(1311,125906699329709),(1312,1067469673342738564),(1313,8254824468),(1314,563000536660877337),(1315,563009333223923732),(1316,67627213692996),(1317,141303956250688),(1318,217709342736460),(1319,106115557138606),(1320,563005484933226569),(1321,954875284611965093),(1322,851279296895164548),(1323,382843355278901268),(1324,382835108740366361),(1325,103366241173637),(1326,99517749108884),(1327,136904701436071),(1328,1139547611433148648),(1329,1139547611433074881),(1330,105559626096665),(1331,98961750958101),(1332,900799097895395409),(1334,756683907134595081),(1335,9335097462319832473764),(1336,1126004373065261210),(1337,81915763957782),(1338,1067458677488173236),(1339,4501510013223724130348),(1340,140754200363239),(1341,117112082432093),(1342,139103053717710),(1343,8265100717857529208985),(1344,8560320698775009263749),(1345,72542928167263752218157065),(1346,108312969494662),(1347,328785314934104086),(1348,238708374114467845),(1349,454892702174330888),(1350,8389361715),(1351,68725651185684),(1352,125347882672148),(1353,3726571094801937383449),(1354,1126035161941188755),(1355,131945757810729),(1356,62870046267194771252543621),(1357,810742502202318989),(1358,127007083520086),(1359,10268868641),(1361,53332488495135),(1362,116556621946973),(1363,135254830145749),(1365,35736879628305),(1366,9298023809293577765012),(1367,138551351550127),(1368,8302025743298779676831),(1369,67625669918740),(1370,120960573808661),(1371,8302025743298712887456),(1372,118211795779732),(1373,8187813919),(1374,7584145509),(1375,77380587633869427754893516),(1376,113260906135695),(1377,56630687899670),(1378,60480052420678),(1379,495452589698629654),(1380,9445872513349582291125),(1381,1153060604975915181),(1382,508946894765105169),(1383,62870636662092569238446216),(1384,8188207207),(1385,1121531563320606945),(1386,105565935476894),(1387,1121523316177813670),(1388,9076811512392852299974),(1389,12617949317),(1390,1040455223679312073),(1391,135254360244371),(1392,14430027923),(1393,1139516820744937641),(1394,900799093062967305),(1395,508963388580765734),(1396,60480052568102),(1397,1026924081684324520),(1398,135253286338695),(1399,131957435981998),(1400,4095641104608263618604),(1401,56630687899686),(1402,1071984270167023791),(1403,136905708331209),(1404,77380587588826834210037908),(1405,91819959591047),(1406,62129320009766),(1407,815249399827603589),(1408,62129320009798),(1409,62129655570480),(1410,67627347927110),(1411,7305671845095737688088),(1412,9445872500153832251552),(1413,8302039248048467902494),(1414,9445818439364976574623),(1415,9445746393866908729503),(1416,9445818456958974943392),(1417,1080973868241920017),(1418,9076870067985174544455),(1419,1564797),(1420,563012082606833700),(1421,1049465721200459954),(1422,16510238759),(1423,10738671749),(1424,117111142907997),(1425,16711999717),(1426,140754200436967),(1427,508946894631018513),(1428,1153027620096696465),(1429,72846303820273214414905489),(1430,1153054008711544992),(1431,127005539819679),(1432,109408319979558),(1433,1153027620096704657),(1434,66498779337617297264885796),(1435,9445872513900143747260),(1436,463918595878494230),(1437,9076843046387410083975),(1438,77380587534764394274947232),(1439,959382182505652377),(1440,887253111956381721),(1441,968391031027835033),(1442,9445872500153832145056),(1443,77380144857962415681773744),(1444,130303671771268),(1445,8892371100950437871782),(1446,360328106927792145),(1447,1085473625753428145),(1448,15503605895),(1449,2089311044680134223620899460161575),(1450,135252816601236),(1451,1031423832416747653),(1452,135255970693295),(1453,16510263471),(1454,139105066721452),(1455,127006345150639),(1456,15503704245),(1457,8560329696077853819015),(1458,1359935),(1459,12148088934),(1460,901159),(1461,135251876954175),(1462,140750441799840),(1463,56631627399206),(1464,463926292795432998),(1465,8389140511),(1466,8855121781692070961176),(1467,66498779297098099254927508),(1468,8855391997672062066729),(1469,8892371098750474584199),(1470,9445746381770133438623),(1471,116558434312327),(1472,8855337958878606925848),(1473,1139534415078768788),(1474,139101174472878),(1475,138551150149807),(1476,12953370783),(1477,1153054008711487648),(1478,9445818439364506919072),(1479,1130533264211607716),(1480,77380587570812985120686244),(1481,9445872497403912110252),(1482,14462706743492684611590),(1483,16711663797),(1484,17181909224),(1485,16712007895),(1486,136905372737737),(1487,16711663794),(1488,16711999689),(1489,463918595274170393),(1490,4362338335),(1491,8892344063958369771673),(1492,250093509938992619872183500836),(1493,8486403092793753395252),(1494,14647106647829904506884),(1495,1787976885721022468),(1496,1080990366486618164),(1497,8301759996829528236094),(1498,117110136447109),(1499,92919940923524),(1500,116009819324548),(1501,5192923331761425261497770068058322),(1502,55528894382121),(1503,1153060605781156000),(1504,139103321989265),(1505,990909030103941189),(1506,563012082606710825),(1507,14315051745353585434628),(1508,118211393142943),(1509,62126769381408),(1510,3136320334185749331972),(1511,508960089106317320),(1512,139100905971776),(1513,508960090381459488),(1514,1080994217999302821),(1515,46733808017428),(1516,31131979875570177766735876),(1517,131399223705648),(1518,77380587534779238151790760),(1519,106115355779217),(1520,1837530776884428881),(1521,1837537375027994656),(1522,34155733477832071730741252),(1523,901211),(1524,8389361723),(1525,508967237811044429),(1526,138005219827910),(1527,8187682863),(1528,8412584580857035210768),(1529,3172975101312455720964),(1530,37480722248671019093557292),(1531,50583642480660),(1532,454917444139106381),(1533,135252883685535),(1534,35737148104736),(1535,118210453479583),(1536,15089576277628300705796),(1537,15089819475306847854613),(1539,53332421550148),(1540,1153027620231151649),(1541,53332421550112),(1543,1108012514678292615),(1544,382823562593116179),(1545,25692551701197325070286852),(1546,75319768064036),(1547,508960089911697440),(1548,7121298999747663880337),(1549,3099287203109908037636),(1550,14831853600),(1551,62129655373895),(1552,4575211414528975290444),(1553,1026932878649893029),(1554,53330676416537),(1555,1139527817807634633),(1556,401455),(1557,3726625152843020312601),(1558,11732683208822041722910),(1559,15089990630237180117022),(1560,1564794),(1561,869298093987987615),(1562,483359),(1563,14647097623035846582297),(1564,4612194978517299568672),(1565,8389533797),(1566,1135032464650936404),(1567,68727060865116),(1568,302086689357514684409487654944),(1569,33853465129440271045066768),(1570,33853243727977340482420752),(1571,77380587498735597255950484),(1572,37480832969667857997201452),(1573,8389361755),(1574,37480832969667857997201457),(1575,68726725320772),(1577,167679415926828),(1578,33852284393686771224117264),(1579,436892599463755784),(1580,1040453574143418569),(1581,307042983687456031321362907180),(1582,981902929958609095),(1583,25390246441303524251942918),(1584,309515537338333352333466976260),(1585,2324523968508660645906),(1586,14899929301),(1587,167681563672652),(1588,473727223310031079913739123646343107985414),(1589,9076870067985376272585),(1590,68726255427661),(1591,2662705),(1592,56631425687559),(1593,56631627227183),(1594,382828510462550021),(1595,59380540940324),(1596,4132530094103991951404),(1597,10847149441632870662167),(1598,139101174407316),(1599,454917440850272261),(1600,11953868506667541897220),(1601,59380540940356),(1602,139101174407332),(1603,12396716470724299653136),(1604,56631627014151),(1605,55531578957860),(1606,2515249074903823188992562502352900),(1607,96114104160348151795269662),(1608,990910129817288852),(1609,1153060609606778989),(1610,454889953395154949),(1611,127008023158985),(1613,14610325770565971460142),(1614,14429962421),(1615,77380144848943668064821359),(1616,7382483003),(1617,135252682358823),(1618,240186060173064955812898922521),(1619,33853944789827131569438764),(1620,15053047628335000698926),(1621,210467337800197694562903515161),(1622,68725986992160),(1623,1819489987478298665),(1624,9076883579334148505775),(1625,1153027620096835759),(1626,1153027620096835743),(1627,14899929298),(1628,118211594494087),(1629,3320765255824458498092),(1630,563005484866117705),(1631,12819202207),(1632,454903699236519941),(1633,77380144655278989489987729),(1634,1958010),(1635,14899929159),(1636,8560329699926614810760),(1637,8892371093253386739848),(1638,8412674679794329354372),(1639,1837521980522930254),(1640,138553499295951),(1641,9445872508951535780027),(1642,9445872513900143411373),(1643,77380587633869974691815598),(1644,108306794856456),(1645,53331616145440),(1646,436895898267099168),(1647,62128917127200),(1648,132504104681649),(1649,1108007568553951303),(1650,74357498236003469619675302),(1651,131947905490976),(1652,131954817900576),(1653,86867928424473),(1654,486444291670548557),(1655,968391031363379333),(1656,8560226111637156855941),(1657,127008492937417),(1658,1044949476249747589),(1659,7382507551),(1660,62129319714847),(1661,959382182505652371),(1662,508966138433806377),(1663,8389533799),(1664,8523409194030191599769),(1665,66801010733996155004666020),(1666,1067478469435760772),(1667,12027664488512367419431),(1668,277331515718200808123054522372),(1669,56631426162767),(1670,463924644199129120),(1671,92918531629193),(1672,109406776270916),(1673,35737148063761),(1674,1107989973884592297),(1675,414377900465627161),(1676,1013431426489106636),(1677,123709890928846),(1678,33853944789819433645621292),(1679,136905372541121),(1680,53331213156369),(1681,53331213099025),(1682,1556519),(1683,9445746397715132653728),(1684,9445746389468392456351),(1685,139104933036257),(1686,1035950524204638342),(1687,563012083211083824),(1688,905307647540011140),(1689,110513066606745),(1690,7305658338148032249991),(1691,9335178533710866424028),(1692,9076662877660082716830),(1693,16980582625),(1694,1139534415078654100),(1695,9445872513900143747292),(1696,64080447947945132722167952),(1697,9445872482560639352992),(1698,1153060605781328032),(1699,139104395731104),(1700,1035941177416278153),(1701,74357424422001728391020681),(1702,1107983375136882823),(1703,130298906689604),(1704,12752117895),(1705,815239503753126021),(1706,139104933036225),(1707,16980582641),(1708,14430027942),(1709,136905708314825),(1710,508960090381090833),(1711,1035950523265114246),(1712,1121522765482492051),(1713,87421443252359),(1714,508963389319012425),(1715,815235655193903236),(1716,87971199066247),(1717,1049447026616762533),(1718,9482513769128321556613),(1719,247613700556333164107648778244),(1720,8412674663849263308932),(1721,8412530547011919970436),(1723,34155475209904794563493932),(1724,7121298999746791473297),(1725,68726389661769),(1726,8892375604550803300525),(1727,53331683188767),(1728,136901144469663),(1729,1062977070912282788),(1730,1153058410315260133),(1731,135254360367302),(1732,140754200355045),(1733,139104932782273),(1734,8188207183),(1735,1842020078028251140),(1736,27204041026120539168776196),(1737,161084493905996),(1738,120960709206212),(1739,454917444139032612),(1740,67077793103919),(1741,1031445275242807497),(1742,66498779297103047728365716),(1743,869299744060907697),(1745,1035932379779498118),(1746,9445872506202488479932),(1747,77380144848956865694474416),(1748,9445818456959444656288),(1749,9224480049372071608498),(1750,120960574963845),(1751,887312492832915590),(1752,436884899660742676),(1753,62128916783121),(1754,9445818456959444811977),(1755,76473450434700800018350225),(1756,74357719601440902302261449),(1757,35737349382161),(1758,114903864623172),(1759,119859452272786),(1760,127008023134406),(1761,70126147096801536703266948),(1762,106113543643284),(1763,110512261243028),(1764,633901773121805020831254225044),(1765,1031441426750709908),(1766,135254360342735),(1767,123708011389076),(1768,53332488495129),(1769,905310946544746641),(1770,761195758468890769),(1771,140754200355017),(1772,117112082899092),(1773,292768063391268881),(1774,122060220784775),(1775,136904097587413),(1776,131957436178606),(1777,1121528813937500375),(1778,9335137996365948010660),(1779,9445872513898734264517),(1780,9335137999112780685444),(1781,9999654962),(1782,110016824881920225047052356),(1783,1139528917520589001),(1784,62128916733969),(1785,7121289985950399848601),(1786,10805321820),(1787,14832377953),(1788,53332488216601),(1789,8560329692229227577479),(1790,1013428127148531847),(1791,4362330137),(1792,77380144848956864553558185),(1793,1031445275242733716),(1794,8449599694788474871961),(1795,968373436022988947),(1796,1031441426146295955),(1797,1040457421158785193),(1798,8302025739450421870751),(1799,9335178524913699397813),(1800,1153060608667254995),(1801,1153060607123661005),(1802,7674750867053080682629),(1803,8781695141207319584934),(1804,9445746397715199697049),(1805,68010305583082145873928345),(1806,136905708331177),(1807,508967236401635369),(1808,127008023060627),(1809,8412620620654405951636),(1810,8892362086054467592393),(1811,77380144848956864486310063),(1812,64987400661665223802036359),(1813,990910129817165977),(1814,1031445275377049801),(1815,135254830178519),(1816,1062977070777917636),(1817,131407076245681),(1818,8892375602350102446216),(1819,1031441426146336915),(1820,110511657263239),(1821,224305472921662),(1822,9335137994716412084412),(1823,118210252128422),(1824,1359994),(1825,91816133935174),(1826,4501446951832146714645),(1827,1008928926910234782),(1828,1139534415078768836),(1829,15503605929),(1830,959366238378950809),(1831,13221699717),(1832,14429528199),(1833,1008928925903593630),(1834,2040040),(1835,16510640294),(1836,12012920852),(1837,135252681334804),(1838,1139527816666587289),(1839,1139547611433148647),(1840,16711983305),(1841,454892702778163205),(1842,110512261300377),(1843,125906229469332),(1844,42540184495352216030265569345459986601),(1845,136905372770519),(1846,131957436039345),(1847,10847149439983603220503),(1848,127006345150630),(1849,72241878047169870420320452),(1850,10847149439983603220486),(1851,127008962560169),(1852,132506252427473),(1853,3579028678406714892311),(1854,1842018980395655174),(1855,119859586490514),(1856,123709689569481),(1857,9445872513898734149806),(1858,113262449524879),(1859,67103426629303556990189710),(1860,53331213148177),(1861,47834258989081),(1862,230282539526636931447653588998),(1863,1013427028241260745),(1864,563000534513369133),(1865,12027736547755672788998),(1866,47833118138390),(1867,1107991623152033961),(1868,1810557),(1869,47833118138393),(1870,130298906689572),(1871,7382687766),(1872,184665178586120209),(1873,118208238657671),(1874,88255606532848564664836100),(1876,1031442526463664276),(1877,490917101146767368),(1878,490936345016475718),(1879,110016861820450416188031020),(1880,563003285574426644),(1882,391851652703002645),(1883,8449599694789079015572),(1884,8560081978854747472005),(1885,135252682432678),(1886,62870599741582824055120008),(1887,1153045214430617760),(1889,12839492372788973043793),(1890,436896998047211552),(1891,14026547232),(1892,77380144848956866029813934),(1893,77380587593332632860598448),(1894,1139534415213011092),(1895,1157531218247622792),(1896,14430150854),(1897,463893304023654407),(1898,77380587593332631719485585),(1899,1139547611433148585),(1900,9224480048822248685746),(1901,1153060606586691772),(1902,9445746396615218036881),(1903,463918595274121235),(1904,140754200436905),(1905,279807395833633521174231171076),(1906,1049450876786745509),(1907,761192459464155268),(1908,495452590436966473),(1909,495452590638293065),(1910,66498779058360583853776966),(1911,9445872508950931742893),(1912,1324083581899038729),(1913,207996898847158476719700115462),(1914,47834258939923),(1915,116560313360519),(1916,255042852133805447216663412740),(1917,2089311044680466314563716462460932),(1918,508962288800735305),(1919,106115019997308),(1920,123314012687923974827663383),(1921,88255274414892394825711620),(1922,99516540985491),(1923,13429788191944442880044),(1924,2064446),(1925,53332421533776),(1926,62127776063527),(1927,7583981647),(1928,37936708091909),(1929,35737148006417),(1930,9298280544712867446976),(1931,122060220211335),(1932,1040455223410417811),(1933,279804977871408416812245041188),(1934,60478978252825),(1935,30830486416546749686530052),(1936,46733204037657),(1937,77380587633869427217891501),(1938,1022438075987951764),(1939,391848903789715464),(1940,6510190624),(1941,1139547611097530583),(1942,240187571441019956135555612716),(1943,16711983273),(1944,139104932995287),(1945,274853822287857166369981636645),(1946,4161183764),(1947,37480131907821365780660300),(1948,6510092319),(1950,139104932995304),(1951,47834258989063),(1952,130857387729065),(1953,8412679160296561352741),(1954,6494015113553259995281),(1955,9298059812248247607377),(1956,42041724001879494541936253008205717640),(1957,11544084639),(1959,8892402627796626940069),(1960,2140029502325107515398),(1961,508967237542551600),(1962,436896997912944708),(1963,14899929235),(1964,27204041057644087159070738),(1965,77380587570810235804811452),(1966,454892702778335252),(1967,1044931881915957381),(1968,1153060608667254963),(1969,86863633391633),(1970,116551789518869),(1971,1728702),(1972,3542193746401240399948),(1973,47834259382345),(1974,1764780107389889797933107610034182),(1975,391830761847857172),(1976,391848903789715476),(1977,105565801316527),(1978,55528894382125),(1979,1031423832416788613),(1981,990909029500002437),(1982,8117526773515532419205),(1983,3726656680787848798228),(1984,963883583378350217),(1985,454892702644117512),(1986,30830929165428868883472390),(1987,508963389251854384),(1988,436899746758729745),(1989,139625333820366856),(1990,382835107062530056),(1991,136904567349449),(1992,309519165997544756920166334510),(1993,140754200338633),(1994,22972247214602081519443974),(1995,8301994206003068993669),(1996,9445746396615688069265),(1997,549493036447842323),(1998,121502545084448),(1999,117108257218696),(2000,1139534415213011140),(2001,120960709206149),(2002,1139534415213011077),(2003,135254830145702),(2004,56630687899710),(2005,31131795439656287464644612),(2006,563003285439946777),(2007,3800484189480675614761),(2008,238717171281231877),(2009,436884902143983641),(2010,161082346160172),(2011,68726725238869),(2012,1359955),(2013,135802303979684),(2014,328789163828871193),(2015,4990042279903893563866238705410196),(2016,1108003719927357575),(2017,1035941177416278183),(2018,486445391383273513),(2019,454911396825079828),(2021,162179173105668),(2022,31133455732189113677299716),(2023,309518561313305554164793163820),(2024,633901773564567414845756317716),(2025,508963389520404553),(2026,60480052453449),(2027,62128917282889),(2028,46733808017433),(2029,34156176249234388490338350),(2030,116004651442196),(2031,1035941177416278159),(2032,454910297112125460),(2033,563005485268770889),(2034,454892702778204165),(2035,222852783928994738480156295172),(2036,3959857188),(2037,8188125263),(2038,802210535703367721661031981077),(2039,454910296507981849),(2040,6107619398),(2041,56630956449865),(2042,25993860706286415682519044),(2043,279805582408091688524149465092),(2044,454899299512557576),(2045,16783389926304961629831412511548842007),(2046,454917444138770437),(2047,463926292795170823),(2048,436891499951816712),(2050,7382507579),(2051,62128246104143),(2052,62127776325680),(2053,360328106927792153),(2054,283753167957860360),(2055,62126769553449),(2056,92919471218760),(2057,8389492795),(2058,37782916765043935490195500),(2059,13429788191944442781740),(2060,1783487582295244844),(2061,62129789599789),(2062,53330676531225),(2063,4575224926977527496780),(2064,4169459600602197123105),(2065,12818325536),(2066,309519165997571786765207502926),(2067,563017031214809165),(2068,222105711403052),(2069,1153027619291398303),(2070,563017029469773901),(2071,720660062952104071),(2072,15503556767),(2073,91816603738182),(2074,77380144857966263972266129),(2075,3578997148810471612447),(2076,67627347927078),(2077,7584145446),(2078,56631426015279),(2079,117108257128581),(2080,8191250673024489439367),(2081,14647097629632178044934),(2082,8892371098750475092164),(2084,391835709247488007),(2085,319781964573900807),(2086,240186664894179631766821814276),(2087,549493036112404539),(2088,508942496181723153),(2089,4575224926976587915326),(2090,3556933651),(2091,2398360480549229871108),(2092,454910296507981865),(2093,292760365736058901),(2094,123616465476733266517180420),(2095,98962824830996),(2096,391858250309730311),(2097,441403896880578610),(2098,1567320846489067599),(2099,10847144905045612494854),(2100,5132006762590611102262245712494664),(2101,8389255239),(2102,68725315878991),(2103,76472970819353782246613160),(2104,1031423831544316038),(2105,1783494178157273166),(2106,2064494),(2108,1153027620096704671),(2109,2056302),(2110,1139540462862303342),(2112,7583809583),(2113,29319661241972436590862359),(2114,9335137994714801275044),(2115,1783461190794838047),(2116,222855504012178968678792224774),(2117,1564782),(2118,2951807851952473432101),(2119,88520954478622),(2120,77380587593330982452273328),(2121,1157564208629153856),(2122,123314603001751481291939888),(2123,391853304319385607),(2124,222105711280172),(2126,9482765963555997745204),(2127,1130533264413204676),(2128,123705729687700),(2129,1085497268072390852),(2131,76473302878739515617616004),(2132,1106912743459423043588),(2133,106113677860960),(2134,1085491218207908000),(2135,508966136890007593),(2136,8388993063),(2137,8892344063958235553945),(2138,106113677393950),(2139,360328107061862407),(2140,77380587377136207488352415),(2141,106113677860894),(2142,25691629156803867679301638),(2143,8254824484),(2144,7379458821942680289296),(2145,8264952076524132671509),(2146,79169199546393),(2147,98966247743509),(2148,8412526029114077519893),(2149,88521357598736),(2150,88520953937936),(2151,77380144848953015792959657),(2152,144128933447737351),(2153,132503634845865),(2155,123705863905344),(2156,8449500604049652498496),(2157,7084310920612691902528),(2158,125906699329705),(2160,9445872506202152607909),(2163,9445872513898734067886),(2164,86867257270295),(2165,77380144857960215047700649),(2166,8265033150663676952672),(2167,123705863905296),(2168,9297920209457838522440),(2169,1153060605781319840),(2170,508963388110798895),(2171,15503630505),(2172,127007083511977),(2173,11275001941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cce41e891f1049 0x318c3f4861704ad 0x2b442d9869105c6 0xd341b486c917ce) (w 0x1ccc0a69053203e 0x7c00c86c5079e 0x1c7425c8017073e 0xb9413c84350a4a)) (q (w 0x1edc3ed8c688033 0x11438e872b01a6 0x43ea12bc4b909e6 0x32425c84f30032) (w 0xdbc488843504ae 0x53c47b816102f2 0x1b2480f40198216 0x20d212bc3cf15a2))) (q (q (w 0x20e41cf87011a7e 0x1b0471d89830e56 0xd3c419883d024e 0x43ec00c8e9b1576) (w 0x23dc25c84f3008a 0x14940b081790192 0x53c1b78911086a 0x1b2409040198216)) (q (w 0x4212090c5850d22 0x3fdc41a883903c6 0x20b422483cf0242 0x4cc075883d024e) (w 0x133c00c80030256 0x13cc02290fb00ea 0xe4406488f70972 0x244421a816102f2)))) (q (q (q (w 0x1a00cc10b06de 0x6740a64121a09a 0x4ac09080171046 0xdbc00c88231d36) (w 0x13cc02280c90216 0x210c0a788f70972 0x3262ab842a8033 0x13cc841819d0145)) (q (w 0x431c26d40a38972 0x42e00c82ef0972 0xbca090c2ef218d 0x19741b5412784aa) (w 0x1b6450390290dea 0x126c2be414f8d86 0x1c0445441618e02 0x2fbc1b541798e1a))) (q (q (w 0x95400f8ea485c7 0x19921b7c6d905f2 0x1c8c83944498c82 0x136c26b81010212) (w 0x1b1685590108c2f 0x1354839876306dd 0x24dc22a86170d86 0x245425c84f3008a)) (q (w 0xdbe00c807511ee 0x10c40a884052181 0xa9c71d807321de 0x1ce6e3813d069e) (w 0x2262153c20b10a1 0xc2c15383c90d8a 0x41a230bc561068a 0xf5c87888990c72))))) (q (q (q (q (w 0x10c45fc83bb080a 0x1bdc71d8685085a 0x16404586170df2 0x419403990d702a2) (w 0x1cac39887b10fa2 0x42a438f871b0e46 0x4241e080451b8e 0x136c27980fb0202)) (q (w 0x1d425c84cf11ee 0x158409e836f0032 0x185e2ef8a3480e7 0x1b168788bbf21b5) (w 0x1c3958f011099 0x13cc0808109008a 0x6425c88f709b6 0x1ce0858073027a))) (q (q (w 0x10d4829834f1d19 0x42a398c0450217 0x13cc022813d0ac2 0x1b24720410b8972) (w 0xf242b08537054e 0x436a399c399072e 0x1b1687886c50e0a 0x22944518abd125d)) (q (w 0x25c5d390f9082e 0x1ccc36281b71132 0x23dc27983c10216 0xdbc00c80750972) (w 0x214a03ac0730722 0x187c84f410b9a8e 0x2f9a362cd3f0bd6 0x14dc1a68d8f1952)))) (q (q (q (w 0xe6421a90530e62 0x19aa29bc3c9072e 0xda43a4c2f904aa 0x14dc095814d0f32) (w 0x3dac1fc90530e62 0x10d426a839907ee 0x23dc25c84f3008a 0x3c446b743f98032)) (q (w 0x12e47fd812b0a6f 0x208c398c04509aa 0x13cc2b0801907f2 0x28023bdc8f70972) (w 0x1ccc2794799a1b2 0x4bc41147338972 0x211442b810b216a 0x307c78f47e18ac2))) (q (q (w 0x39dc450839f1dc6 0x64415812b1146 0x12e427980450782 0x93c3bf491f91ee) (w 0x38ec12686410d96 0xd5c1ad86f90dee 0xa9c48f830b068a 0x10d426a87e104ae)) (q (w 0x12e427988f70ac2 0x108c13b8c2e84af 0x260c1e7903b15a2 0x1354415891f025e) (w 0x13cc47b8073086a 0x1ccc12b42a78972 0x1d4039836f0ef6 0x3d7c0f9823480eb)))))) (q (q (q (q (q (w 0x1cce4d590f884af 0xfe43bdcd7f1d19 0xfdc47b80450032 0x235a1fcc4b909e6) (w 0x351c30b818b0ad6 0x39458f83168fc3 0x4cc09e80072176 0x1e6487685271eb2)) (q (w 0xe641cb83c907f2 0x1cc26a836f07ea 0x1141e0813d00ea 0xc5e47b84b909e6) (w 0x10d480f8f391d19 0x1e66293884c87f3 0xfe602283cf07f1 0x115448fca430de5))) (q (q (w 0x13543cc83f91f0a 0x1e66022813d086a 0x24be45a86171165 0x24bc4a7d0f910a1) (w 0x62c6a38856925f 0x17dc20a84730ad6 0x256680f8853012e 0x236c8558d4711b1)) (q (w 0x211c42289590a4e 0x10d41c8892f079e 0x253c423492f8782 0x1e6449780c70782) (w 0x12e447b84f3062e 0x1d4039836f0032 0x149c6c88b06862f 0x3dac1e083c921da)))) (q (q (q (w 0xe641cb84b909e6 0x1cc44194799886a 0x3e14228877a8e63 0x1cc429380a307f2) (w 0x12e42798045086a 0x1c0c1c340a391ee 0x2e1446c83f985a6 0xd7446b898d018e)) (q (w 0x22bc097886521f2 0x1cc641988db113e 0x23a447284510fc1 0x1dee1e08f851146) (w 0xb7c4ce903d06a9 0x3bec00f8a590d1a 0x333c3cf8823025e 0x11487c877b079e))) (q (q (w 0xf043988527108e 0x28c47b84b909e6 0xc5c03a879906de 0x1dee00c8073086a) (w 0xe341c28b850e1d 0x62c1a28299131a 0x11542b586f90cd2 0xa9c0638f8508a2)) (q (w 0x1cc4293877b0cb2 0x10d41b786b50146 0x12e427980450782 0xc5c00c879911ee) (w 0x1442039c07300ea 0x8c471d868902ea 0x135c1c98f6b1eda 0x13cc0228e7d0202))))) (q (q (q (q (w 0x42f442384b909b2 0x23dc6e384f3008a 0x12e426c80fb1a2e 0x195a03ac01900e6) (w 0x48448840a3892e 0x43ec03a801900e6 0x1ce21883fe8033 0x215203acaef0b91)) (q (w 0x1d945aa41758032 0x293a153c2e514ba 0x1c1c77043179d2e 0xc0c4ed8aac86df) (w 0xc5e17283168e1f 0x3872398cf810475 0x77c537477b8d5a 0x1f8632685c88f33))) (q (q (w 0x19fa47bc55702c1 0x1c0469f492f8c9e 0x256631c8b04929f 0x25c5d385f712e5) (w 0x16d60db85b492e7 0x16a24bdc7070d7d 0x21424d5c5ab1482 0x28d625c8a0191de)) (q (w 0x11042c08e1b0aed 0x2afc3738425084e 0x2a865f7844894d7 0x16ac2d480311481) (w 0x2aa631c8ee89483 0x1a5434c8a410609 0x2c16072800e957b 0xc0c18482e7128d)))) (q (q (q (w 0x2c1e29784d8928f 0x2022602c60d1f21 0x1a1478d4c0d8336 0x19ac2298664985f) (w 0x31a62398d1098a3 0x326631083a90b5d 0x10aa654c5130a91 0x1cc2688c53d0a8a)) (q (w 0xbac480846721a6 0x185e1058e4b0c2e 0x1122171c34d05c5 0x2f6c2e447318542) (w 0x106c22e83f297b7 0x7c5eb4d17882e 0x368634a85aa9aeb 0x3a70dc19f0921))) (q (q (w 0xf42de4e1d95da 0x14ac4af4e418802 0x17bc35e4e8d8a66 0x35760cd8d5c9d2f) (w 0xdf64a6837d1d75 0x12ac5d389af2165 0x3a963919086935f 0x16024fcc9f90ac9)) (q (w 0x128c3414ea7894e 0x3aee7e3884e9d67 0x3022760c1d112bd 0xf4477c4c09868a) (w 0x77c16382329dc3 0x2b42771c0911e96 0x74478d4ef98d92 0x3c06315842a9df7))))))) (q (q (q (q (q (q (w 0x75a788c6590e2d 0x40a48404f3b9f6a 0x11e42b54f4b8efa 0x3d661f785d09e9b) (w 0xcbe0d490b9065d 0x2a227afc4831aed 0x1f841264f6d80c6 0x32fc18a86a305d6)) (q (w 0x14dc5eb4f798d62 0x189c39a83868a6f 0x67c5074f8585a6 0x5d43bd88509f23) (w 0x3ed447788469f6b 0x5d435684590972 0x3f1e240901e9f6b 0x21427e4c2a91ea1))) (q (q (w 0x3fee4238ff79742 0x3552801c68915a1 0x12245a6501f8d5a 0x413619c8842a08f) (w 0x1baa512c19b1449 0x66c7505053a0f6 0xf040fa8ad6a0d3 0xe341998bde95af)) (q (w 0x41de1ae81ad1666 0x217c1ae81b11a89 0x41ee80f88449a8b 0x2cf283fc5ed0d6d) (w 0x1bfc0db85b51592 0x8447bc45b58672 0x98e13180de9593 0x2dae16e8b6b1339)))) (q (q (q (w 0x1e9637487a5070d 0x1a02841c1b110b1 0x41ec0ba509b8c96 0x41e60d49078a0f7) (w 0x30ba84fc215001d 0x1be437b86410c7e 0x429c2d54c2f986a 0x7ac2d550a58b4e)) (q (w 0x125c34143b18762 0x33841d485ab8856 0x185a853c5a70d9a 0x185e105823b012e) (w 0x8ea855c2eb1ce1 0x1a6c853494d929a 0x429e30f8b3719a6 0x2db2859c7350f41))) (q (q (w 0xa2457a50b98352 0x1d603a85cca183 0x61c0c085511231 0x429e2f490a69233) (w 0x424286acae30e69 0xb846b750918956 0x4366312842a9adf 0x338212bc20304ad)) (q (w 0xc7c73850db99a6 0x27a286fd0d30642 0x125c84d49e98752 0x438e313824ca137) (w 0x1a6c3678cb10dde 0x192c6dc50e58dd6 0x43b6141867a9b73 0x3cf679e85f3108d))))) (q (q (q (q (w 0x2152876c28f21d9 0x9842d44f3d9e7a 0x1a4c34a8b37144e 0x43c62f386fb0c3e) (w 0x210c87cd059109d 0x43c435c4f3d9e7a 0x210437d8f3d0bce 0x360e2e98d829e7b)) (q (w 0x27d279ecf3d10a9 0xab42798f1f008e 0x43c423c9008a1e3 0x155c2bb5009855a) (w 0x72c80182f6a1e3 0x1ac0cc814ca007 0x213c8018ff6a1f7 0x3fde79e8853108e))) (q (q (w 0x33dc25c90bd09e9 0x4024279863907a2 0x41c08081090972 0x1bf483d8853109a) (w 0x219c6e9881aa007 0x237431c8cf71f22 0x237c46a90c91742 0x3fdc07d90031162)) (q (w 0x258c37e907b1e7a 0x1140034ff79082 0x1b9c34d8a26a007 0x42f61a687faa013) (w 0x3fdc87ece61108d 0x43fe02e814a9fef 0x44062bd8b091215 0x210a881cd291a22)))) (q (q (q (w 0x1c40a64ff79fee 0x257a883c19d220b 0x110455f510985be 0x443618f833ea217) (w 0x29ba885d10b0dcd 0x16b2870c62d21c2 0x425c73e510f84c2 0x14b4293845b0846)) (q (w 0x43e2888cfd709aa 0x210425c8a011b12 0x28f60308a3c9403 0x4262889c2ad1ea5) (w 0x444c31f87370f72 0xab4488852d0a4e 0x244637e884d20f6 0x214c48891111099))) (q (q (w 0x210c4208a010dfa 0xbca488cf3d1fee 0x40145a94a018386 0x1841134b5397ce) (w 0x3fde0e1877c9e7b 0x2fc05e82951eb1 0x111e0168446817b 0x31aa695c6ab1a55)) (q (w 0xb947bb4c6b8d5e 0x32662f48c989eef 0x4242765c7011d95 0x1ac465850918e02) (w 0x36e62ee8db89963 0x367a62dc25318b5 0x12fc7454d9f86ea 0x33963578ce4a223)))))) (q (q (q (q (q (w 0x34027d3c6b31f4d 0x1c0c7c24d018aaa 0x2f614680bc9f0b 0x9e27a4c2cf1e91) (w 0x1c146a242798d3e 0x42261e590889a8b 0x1bac13489450c61 0x1afc2cf8dad077a)) (q (w 0x1b9c34b84e5088a 0x1bf435d86930a86 0x167e24f8f48888b 0x298272fc6a91cbd) (w 0x31c4294a618be6 0x3fec4238a611e93 0x14f42bb4ffb8d5a 0x1bec4a251138aa2))) (q (q (w 0x44564c18852928b 0x3aea88bc1f515e5 0x275a51aca351646 0x3fea75dc48100d2) (w 0x1b3c8714a35946a 0x5327fdc6eb0dde 0x19e2871c19900da 0x14f453551199ce6)) (q (w 0x1a7c18a4a6b8d9a 0x28d40ba511b8d26 0x48c231865482eb 0x83402b82050832) (w 0x20420c420587ca 0x18fc31c8f1e841b 0xffc75d8400946b 0x44760e482f69d77)))) (q (q (q (w 0x56e0ad84e30825 0x29bc2d6840f02b1 0x262431686e90d36 0xe3c1c483570e6a) (w 0x29be0ce8822881f 0xd9c07d86ad16a9 0x21540ba891120f6 0x244619a8aea82eb)) (q (w 0x2cf2401c2e51005 0x40e4481507b836e 0x5d67da81749207 0x10aa7dac24f0ef1) (w 0xa843bf462f8c5e 0x276c4a3511f8552 0x448e889842aa243 0x5d2706c4951c19))) (q (q (w 0x1a4c3f051258032 0x1a54351830e8fc3 0x360c1308a26a24f 0xf9400742618b12) (w 0x18dc8458314a253 0x48c895c6a32117 0x1ac427983c10b9a 0x13cc80184f4a25b)) (q (w 0x2e4e4ed8b92a007 0x15aa897c69b0dd5 0x4494424513187f6 0x44d617082f6a267) (w 0x44de65790291f65 0x3ecc39387372051 0x44e6032805d226a 0x426289dc12b028d))))) (q (q (q (q (w 0x19489c81c30e4e 0x67489d82ad00ba 0xbe40e987f8a133 0x142c2795139863a) (w 0x3a4e3da87b91d26 0x142c89ec13109e9 0x2102749c7b91d26 0x11e4749513f9522)) (q (w 0x44fe89f8842a283 0xdb2883d1071169 0x6742b55143a052 0x40a41b85145890e) (w 0x45261568727228f 0x1ada8a5c4c11469 0x220443c914d8dfa 0x384e709842aa29f))) (q (q (w 0x80250fca1f0299 0xbc5bb5151807a 0x169c85282650dc6 0x1b8e1d689cb0d6e) (w 0x230c84cd0990299 0x16248928e5f0dc6 0x454e0ce85d50d52 0xab45028ad71471)) (q (w 0x441c0ce909895af 0x213284cd1531cbe 0x17543549099229a 0xbc69e5099a27e) (w 0x175c1d689cb214a 0x98471e50a58b12 0x15e2883c5d30c3e 0x426442a5153893a)))) (q (q (q (w 0x45562a3842aa133 0x21cc72f914510fd 0x1aa42ea914f0dc6 0x449484c888110ea) (w 0x224a440d13f0b12 0x221c72f888d15ae 0x1aa42ea86e3229a 0x220444a888910de)) (q (w 0x208c89f8589224a 0x226c37f8a789103 0xf741d3842a912b 0x2f8420c841b0a12) (w 0x194395856b08e6 0x44d40a6805900ba 0x34d256bc5e10396 0x426610a83e500fa))) (q (q (w 0x1bec4528a6515ad 0x449444a86b70dfe 0x228444286a90bc2 0x22042f086b70dfe) (w 0x41dc41f4ad78d52 0x299437f913f9012 0x2b5c50f81910336 0x1b4c48e8a78943f)) (q (w 0x2124222884c923b 0x203250fca1f224a 0x6440cd885920ee 0x21e443984870ad6) (w 0x29e4222887f0bc2 0x21d443886ff1cbe 0x29940a64a79a24a 0x226403885d5123a)))))))) (q (q (q (q (q (q (q (w 0x162444a86e314f2 0x298c89285d50d52 0x220453c8a1f0baa 0x1a02371c8230d52) (w 0x22565c288818c9a 0x13b2371c6e310a9 0xee4540891d805e 0x2e141c08880943f)) (q (w 0x12ac4a885dd21ca 0x220638285430d62 0x298e1c582bf1301 0x1c9c38e8caf228d) (w 0xdcc11082f894f3 0x1ac42ee90e495af 0x1940958a78a0ef 0x41240a681470e6e))) (q (q (w 0x12bc76a903094f3 0x224c2ee9069101e 0x221c74d885b14f2 0x29e65e5910514f2) (w 0x9e437582690dcd 0x21648188dd10a4a 0x438253cca791ee2 0x228481885890bae)) (q (w 0x51c09789bb10ba 0x3b5688288851132 0x1baa567cacf1709 0xd743d082790676) (w 0xb5c44a90e4a1c3 0x4384435880b0bba 0x2b3c53148958d62 0x204c1ae82d7035a)))) (q (q (q (w 0x11cc44a88b510be 0x41a40a680590ad6 0x12fc5f24895a20a 0x15ac23c8f1f09e6) (w 0x51c032812b159f 0x16c444a9049029a 0x159c2928ed5220a 0x2e1244acf6f14f2)) (q (w 0x177483b833b1592 0xfec7f88d909593 0xbe25f2c06708ea 0x21fc7f8cacf002a) (w 0x14945f288731592 0x159c794856b0076 0x216489d814d028e 0x16c444a886f10e2))) (q (q (w 0x2caa44acf6f14f2 0xb5c1c58b850422 0x29e61ae880910a6 0x66c0c8913f14c9) (w 0x1f9c4274895912a 0x221439391429593 0xc3c16e8b2b85ea 0x2caa83bc24f0d62)) (q (w 0x93c83b8345133a 0x53403290492062 0x216a595c1470256 0x534595885d15ae) (w 0x15aa595c8411ede 0x2b3c42950779d8a 0x5340a380650256 0x1c0c2d891052092))))) (q (q (q (q (w 0x51c01d8ff0a1c3 0x21fc89d8cdf029a 0x2cac38190e110de 0xe92595c8950b62) (w 0x3fc67eb8bcf086a 0x15944fc84bf17c1 0x3c1c33387fa93f3 0x1ec43f489f90ac6)) (q (w 0x199e38f871b0e56 0x3c7a4fcc2dd0629 0x28d474f50e188aa 0x1eb47f8514789f2) (w 0x7240e58d8f0cce 0x4ac0a182f90386 0x452a0a1d1250da6 0x13e474f807100ca))) (q (q (w 0x210c0a1814909ea 0x2994381904910a6 0x210459588950b62 0x1cd410889f88287) (w 0x1ac419d8b8505ea 0x2256108824c8ccf 0x2cae302865b20f9 0x226a0a1c1431045)) (q (w 0x150c4264ff195ae 0x41f456b8ed4a0fb 0x21040a691251fe2 0x2b5e56b90929dab) (w 0x452639b914910a5 0x18141d380a9089d 0x38343f385510856 0x12b40d788a10af2)))) (q (q (q (w 0x22644089031214a 0x2b5c38b914910ba 0x1ad48928ff120fa 0x4bc882806b00ca) (w 0x3b540a681310256 0x42942cd887a95af 0x5c00a88730fca 0x93c8a1872700ce)) (q (w 0x21c442c88792062 0x44940a68ad710ea 0x4c4095812f0286 0xab484e46e38dc6) (w 0x6bc814910306e2 0x1ac032880f0e4e 0x40c4443824f029a 0x2214446885b220a))) (q (q (w 0x4ac09886e310de 0x1b8e0a38143025e 0x1fe23f2c2790dd5 0xc3c1a2836b0536) (w 0xbd417c82dd0392 0x366256bc6b10e6e 0xc3c36087fb068a 0x18b44528f610dce)) (q (w 0x26ec12788a1220e 0x227c42e85432062 0x2b5e358884915ae 0x7243fc834d1b31) (w 0xbd417c88530d12 0x383639b884d0e02 0x366276ac1c920cd 0x1fec16e868912da)))))) (q (q (q (q (q (w 0x40c4452824f05ea 0x2b5c706885d2126 0x4bc89290490286 0x213a56bc8430d62) (w 0x72c706c847214a 0x44cc426890d05ee 0x2b5c0a480710286 0x13d425b8c269fe3)) (q (w 0x12b442d85791216 0x221c4078f710a86 0x3fc44448885111a 0x2b5c0a4807100d6) (w 0x1b8c0c591250286 0x2e40c346e39082 0x272a56bc5571217 0x446a7f8c5890bae))) (q (q (w 0xe2c37589810422 0x50e0a1884c8717 0x219a333c6670715 0x3694302862d0fce) (w 0xd6c1ab8b85049a 0x150c097866706ba 0x243417a46678e0a 0x440c05e46678cce)) (q (w 0x2e1459786a31232 0x4bc42d835d0716 0x1c142a186b109de 0x221c76e880ea0cf) (w 0x419c0a4807100d6 0x199e38285430cce 0x419e12a82510cd5 0x202a333c6671081)))) (q (q (q (w 0x51c097885900d6 0x62c0d881b9029a 0x1b8c89981430cce 0x68e3ae81a28287) (w 0x21520a1c1431045 0x932333c1430ef6 0xa8489c4285850a 0x1d76613842a8dc7)) (q (w 0x1a0a83ec4810cc5 0x213284ec2d31f0a 0x40a28a1c5251ba2 0x79454051498552) (w 0x240418a514b8b12 0x23ec37983450c6e 0x44b6358912d0d0e 0x453e0a1914d8416))) (q (q (w 0xbda8abc5431091 0x1b8c1b55159933a 0x451445546e38262 0xdb28a2c8bd1186) (w 0xc541a2884d14ca 0x2eec7b0515b8d62 0x1c5c8ad869f0d4a 0x451410586b52286)) (q (w 0x414445a4bbba24a 0x19041405145a1c6 0x7fc05891390542 0x1c9c39187710e7e) (w 0x52400a805f20aa 0x116c058c6e322b2 0x4514429884f108e 0x8642d88315068a))))) (q (q (q (q (w 0x3dc42ec85e50bbe 0x5220ffc6b10416 0x32fc37182c71286 0x19547ac4281868a) (w 0x2b5c48c80b7016a 0x438c40481af0502 0x13bc429884f108e 0x704351820b0d62)) (q (w 0x177c0ff82dd05ee 0x44e205bc5d90bca 0x2dc0a141ff869a 0x3dc42d880b0816f) (w 0xbd2058c45b21c6 0x219c058834513f2 0x86405b886b10be 0x17942ef820b0d62))) (q (q (w 0x2c60a185d91ee2 0x2de1b6914906e5 0x177c5dd80b11085 0x453c0a185d90bca) (w 0x182483e40b18cce 0x1fe2140cbe70846 0x3ba150c2f903a2 0x3bf4526466785c2)) (q (w 0x1b8e27a8baf097e 0x2c4422473f88b6 0x3514036880a8163 0x62c0a3814d025e) (w 0x1c142b98bc1177e 0x27e672c8e4a9287 0x337c0c88b8910b5 0x27e44468893110e)))) (q (q (q (w 0x17942ef820b1286 0x2c60a180b1229a 0x34da0a1c0170b35 0x250e3128c270d3a) (w 0x8124fcc727016d 0x208a102c5e50106 0x1ec69a40b18162 0x2eee16f82f495af)) (q (w 0xd142e886a31ce1 0x3a7c47d83c10c6e 0x34d635884f509f2 0x23ec31b8b1509e5) (w 0x2ff417c4b158df2 0x3516222884897fb 0x158441289272205 0x117421549278e0a))) (q (q (w 0x3bf634f8e709cb3 0x1b9c13490ab067d 0x3a0a7accefd0dd6 0xd141b186f70d82) (w 0x82c74d883f1eb2 0xac41b94f59908a 0x1b046188efca0fb 0x3bf62a18f589863)) (q (w 0x3d041e086371275 0x3bf44264e779cee 0x36de0d78db69dfb 0x1c411482ab1012) (w 0x20fc42788470396 0x20127a0c841108a 0xaac11448058396 0x7d482d8d349eb3))))))) (q (q (q (q (q (q (w 0x2be42c68e0d1472 0x21044228853055a 0xecc2154e0d81f6 0x189461886e6a0b7) (w 0x1544545842b03ea 0x211c7a080710aae 0x3a6c41f884f1082 0x8541854f41908a)) (q (w 0x36d44a887f302fe 0x211474d883f1e82 0x3ec7068543220e 0x212477e884d0162) (w 0x337c8a04e0da24a 0x37442b58f29016e 0x211453288531dfb 0x177c8a64f418b62))) (q (q (w 0x440e7068f4121c7 0x213a77ec19d1df9 0xe44302861f13fe 0x450c8a0c4ed121e) (w 0x3d042b08841108a 0x383405880fb2206 0x1fca706d1251092 0x4fc4fc4205840a)) (q (w 0x27e607e81030262 0x27e473b86e3109d 0x20fc102884708b6 0x3ec42288531d36) (w 0x115464d42058206 0x1b8e27c8e9f175e 0x2c470682050e2d 0x28e40fa8d34840b)))) (q (q (q (w 0x214c42382ad13f2 0x266a64dc8451082 0x3ec3f94f41842a 0x3ec64d8b831e82) (w 0x81470680b10e2e 0x1c044264205a266 0x3c7a102ce0d040a 0x13e474f8455007e)) (q (w 0x326e07e81030282 0x440e2b090e30e2d 0x2f9c4cb834d145d 0x28be23a8d91097e) (w 0x2994423856b1e52 0x450e07e8103108a 0x40c4393824f226d 0x1c740a5883f0262))) (q (q (w 0x21044228a651d36 0x16c48a183f51936 0x1c5c32c80fd0206 0x383410291030ac2) (w 0x4bc69a42058162 0x38361058bbf216a 0x293427584811681 0x13d45d784b7097e)) (q (w 0x1a8c05e89189683 0xd741c58b85165e 0x2d04097883f216a 0x214c423915708b6) (w 0x44942778841109a 0x2be205ece0d0d62 0x383405e884d214a 0x814058810301f6))))) (q (q (q (q (w 0xe2e38f8b94817b 0x8a413886e30262 0x213c03881cb1516 0x455c4409107108e) (w 0x16c48928841109a 0x383407e81030cb2 0x2f60588205017a 0xc2c69a835d21d1)) (q (w 0x14945a048818416 0x337c22d8fd7027e 0x72c427491981f6 0x12dc0238eb7044a) (w 0x211c27a84f9228e 0x4c409f8ace9683 0x44fa567c0fd0206 0x2b3c0a58a250322))) (q (q (w 0x210442989191936 0x2f444081030b62 0x29e2512c0b1040a 0x159c41f818b0336) (w 0x21048a085251bf2 0x2f451286591102 0x212410280b101f6 0x1c1442640bda24a)) (q (w 0x1592512c205017a 0x11c29282270cbe 0x451c27c8e9f1682 0x210448c8acf1936) (w 0x3ec2d888531102 0x1012440c0fd0206 0x12dc27a4919828a 0x2206381888094f3)))) (q (q (q (w 0x2122567c7a30749 0x2c48928a251102 0x438205ec205017a 0x13e474f807100ba) (w 0x2f442142058296 0x220609890fe817b 0x3a7c27a827f11f5 0x178c8a646e38dc6)) (q (w 0x362457c45e3817a 0x3ec512c84d0dfa 0x2f472f80bd0162 0x40c0ce82049683) (w 0x16c4422884101fa 0x4004517856a972b 0x22d464dc10301fa 0x211409f814113f2))) (q (q (w 0x2c43548af7172a 0x397c5a085e3017a 0x81442049f9817a 0x34d41088d430316) (w 0x23ec1a286ff0b62 0x4fc674420589ea 0x375c07e8103040a 0x397c07d8a250dfe)) (q (w 0x178c05880bd13f2 0x28a2058d1251092 0xd2465740bd8722 0x210a102c37306da) (w 0x70c3bc40b18162 0x2c441145e385e6 0x27e625f84f48163 0x43638d87410219)))))) (q (q (q (q (q (w 0x19ac33486112031 0x184652687d70902 0x4d63918135175d 0x451a3a0c5e52299) (w 0x10c50647d7a152 0x28361e5806109f2 0x43485484c109e9 0x27cc4e98a0d144b)) (q (w 0xd145d94a0d855a 0x2bde03f897702b2 0xab439b90bd06d5 0x214c01b8af71082) (w 0x46408980fb001e 0x15e257bc0b1109a 0x12a42158a9908da 0x131c27683b5005a))) (q (q (w 0x40bc007402d89ce 0x2c9c40490ef005a 0x1a944298e4b1082 0x13b41c884e70992) (w 0xbac53a402d8a86 0x446c18a86eb0dce 0x2c4016884c876b 0x11bc215402d95ee)) (q (w 0xe9c10a85d100ae 0x211c007808107ca 0x13243508d3d0d62 0x211a02bcb83098e) (w 0xb42a180571ef6 0xb64268af70162 0x1c145b68b8504bd 0x2c42a190d7108a)))) (q (q (q (w 0x393c0074057805a 0x1a8c1a28b1488db 0x1ac453ac3110616 0x89c15788189533) (w 0x5540ab81b300b2 0x82c10a8879137e 0x2a6646c8a9903ea 0x13d425f8baf0c21)) (q (w 0x15c54c889e95ef 0x2522016c0b1005a 0x11b202bc0b1224a 0x2c469e8b830992) (w 0x15c5c186a51a9a 0xb444680b10d62 0x15e56a82da805b 0x160475f87dd0f89))) (q (q (w 0x1c042a189af05b7 0x62c505861688db 0xb6a236c5df08da 0xb6e380854312a2) (w 0x21045d289c906e5 0xb6c0da81ab0316 0xb405884ef08da 0x439486f861688db)) (q (w 0x1c042a185df0416 0xe443f546178d62 0x22844dd80fb1a7a 0x150c30b910710e2) (w 0x1f160db8d468c2f 0x2c4277846d0c2e 0x2cbc126402d805a 0x185e07d8bc288db))))) (q (q (q (q (w 0xbe2446c9bb0fd6 0x28b24d7c7eb156a 0xcec3d049c988aa 0x213258ac3771533) (w 0x3922016c843005a 0xb44244b41877a 0x42a4486402da24a 0xbe400e8abb20c2)) (q (w 0x72c3f586890d1e 0x3afc2154b6d977a 0x1a7c367846c972b 0x11b637786eb0c5a) (w 0x24c1ee85d7082d 0x29f47eb8847075a 0x202441f846d0a4a 0x3f5c78390ae88db))) (q (q (w 0x1dfc42387f1090e 0x16340e081c31fe2 0x27cc01e87d69767 0x8a411182e1141a) (w 0xab479c82f305f2 0x283608984e68faf 0x34d65c283771aa1 0xeb42f48e311b95)) (q (w 0xb8462f4d438c3e 0x131c2724d8985f2 0x25c4db4dd78a7e 0x38360898ee6936f) (w 0x982718c1a91a8d 0x13ca130c61f0ba6 0x12244594ee78d16 0x122442f4f07903a)))) (q (q (q (w 0x185c4ff50199016 0x12dc3458b348c2f 0x40be0ed8300966b 0x40ba681cd030b59) (w 0x25a43d283590d3e 0x7ba3d2c33905a6 0x32d452d8acb21b6 0xce43d28c8505ca)) (q (w 0x189c12d867e8f4b 0x40c6246881a9597 0x13ca852cd0509c9 0x7d45b850bd8d1e) (w 0x17cc35b50df861a 0x43861e484028d6f 0x34fc36286cd20b5 0x43960db82da8d8b))) (q (q (w 0x1a743468e9d1a6d 0x72c2a1888d177a 0x280a87fc84f21d3 0x22445d58eeb1446) (w 0x221c447886f0bfe 0x440e34e84e49447 0x44de27580fb1fa1 0x13aa89fc46b0cfd)) (q (w 0x2e124eec5ad13ba 0x338424d867f0c9e 0x338449751418666 0x7ba497c333170a) (w 0xce41728c8514b6 0x451608d8302a287 0x25445c1818b14e5 0x35ac2754a738a86))))))))) (q (q (q (q (q (q (q (q (w 0x311e4b7869d188e 0x1a7419c8bc30fbd 0xcc72647df92de 0x46c1728d711a7a) (w 0x2fc2ab81889787 0x13d4097885d197e 0x3dc69b86250856 0x150c34e84b7098e)) (q (w 0x308c1824d6b8496 0x34f435286251b3a 0x308e2a18b83121e 0x2dc26cecb851ff5) (w 0x389c1264b1d963a 0x1a6c367879921a6 0x20b2713c5eb0c3e 0x26327fdc8371dd6))) (q (q (w 0x3a869c2470e6a 0x131c273811312e6 0x6ac7bd855f03e6 0x150c6d68b4092e7) (w 0x389e71386c49683 0x6dc2c08a6b1c25 0x6dc75f4a6b8a86 0x84c1f585d09c27)) (q (w 0x12fc4eb43eb8ca2 0x275e24a85768ca3 0x29aa8a3c1f513e9 0x3692535c5431c26) (w 0x1a7c19c902f0c62 0x15da709c543157e 0x1a745a051498942 0x453e32b867e9683)))) (q (q (q (w 0x3922878c49b21e1 0x150c82d8f011c22 0x39267778b929c23 0x1c9a780c2c11709) (w 0xb8400e8caf20c2 0x1fac17c868f05be 0x351a8abc1cb177a 0x203441391598366)) (q (w 0x21c442c8e891746 0x1a3c5de4ba390e6 0x4576423915b91de 0x11fc3c84ba39746) (w 0x190c413876b1cf6 0x3bac7188e6f097e 0x21c41e48ac311de 0x2e8c8ae858510e6))) (q (q (w 0x351c0d9880c9747 0x21c442c80b11d12 0x20da73dc87310fa 0x3a2440e91591412) (w 0x4564404515f90d2 0x15aa8b1ce8922c3 0x351c8ac818b2032 0xbbc8af80b122c6)) (q (w 0x14943f25019908a 0x351c0c58b150ace 0x39ec80c88b31132 0x2c23f2cba305de) (w 0x211417788511c62 0x235a3f2c7e51746 0x21e4457802d22b6 0x1f9642782ef0fca))))) (q (q (q (q (w 0x1a3c58acf751ea1 0x23bc3228ba39912 0x21cc5b88eeb1586 0x2ef273dd15d0e3a) (w 0x4f45b6501985ba 0x210417788510162 0x1f9642787e51cf6 0x1f7c5b6cdf71679)) (q (w 0xb0c0104df78236 0x37dc4224e7b848e 0x1a7408e90a4a2b7 0xce44b787df0dde) (w 0x2c451188288fbf 0x3a2440782d722b2 0x208a852c88510b6 0x1f7c422515d9bf2))) (q (q (w 0x456c41f915d0a4a 0x42963f286b5214a 0x37dc777852522b9 0x221c42f88992286) (w 0x203a6fbc7e5214a 0x20a45118d2305ae 0x38c64428e310162 0x42962b3818b1679)) (q (w 0x38c44228b6d0fbd 0x1f7e6fb87e50d6a 0x1f7c44387a51131 0x1e9642687e51bee) (w 0x29da14dc29b06e1 0x1f7e25f86c911de 0x69e08d81a71005 0x13b448780111a09)))) (q (q (q (w 0x4c409580fb1836 0x208c03891050296 0x149441f8809034e 0x44942b585670912) (w 0x208c08d880296db 0x40dc5b6818b033a 0x1e9442188410e3a 0x3d623d2c8470fca)) (q (w 0x1e9442647e580de 0x132469847a5909e 0x3a401c4e702a6 0x317c3f54a0d941a) (w 0x2cd427a906101ce 0x159c29289bb01f6 0x2cd60e591251e52 0x351a401cf7b1005))) (q (q (w 0x457441f4b6d8316 0xfd45b68b349bef 0x3bbc8a14b6d908a 0x38c62b385251086) (w 0x38c40c58b3d1085 0x35c25b6c84116da 0x2db44224d719ef6 0x2db6426884f0f4a)) (q (w 0x2cd4718c197107d 0x31da7acc3f51082 0xdcc89c8c5b05e2 0x28964f98a2498b7) (w 0x28947ae81ff1339 0x455c4fa8229007a 0x21040e58b35033a 0xfd48928f5902e2)))))) (q (q (q (q (q (w 0x34c0328ff8966b 0x4ac2c2869118c6 0xb94597882310a2 0x20fc4218e491ae2) (w 0x13d455d834d008a 0x12fc364899709e6 0x3ca42928ec51e6e 0x4494369856b0ace)) (q (w 0x3d6659a88410e3a 0x40de4218d711045 0x208a401c9491005 0x202441f8843034e) (w 0x3d640ce8197033e 0x213c5b687a5166a 0x177484d47a5909a 0xa6e1a6829a966b))) (q (q (w 0x21cc49783c91b79 0x21f41c883ad20b6 0xcec19c826113ba 0x256c34d869d0d9a) (w 0x6525b6c61f1a7e 0x117c2b5818b030e 0x24bc2398463093e 0x22646518af29eb3)) (q (w 0xeb482d8f591146 0x3d84177913704c2 0x1b3434e86930c3e 0x1b0437b834512b6) (w 0x2eac6de4ca39a7e 0x17a41c8867f110e 0x98480489dd19c2 0x256c30f83390676)))) (q (q (q (w 0x34fc367869d0d36 0x9845e8888484c3 0x1b0437986371946 0x29f2130cd3f12b6) (w 0x436c33f4ca3925e 0x2cdc36086f30c6e 0x82651c61f1946 0x6026dec0df04ce)) (q (w 0x327c3794f598646 0x2cdc66986c1049a 0x11cc6518844993f 0x1e9413085250aca) (w 0x11cc14c867e84c3 0x202a651c56b06e6 0x118c22f849f030e 0x118c565833e88c7))) (q (q (w 0x18dc651818b033e 0x1bdc79c86f3068a 0xd9c177913720b6 0x1b3c360869d0c3e) (w 0x118e4ad8d3f0d9a 0x2b2e5c882ff09d5 0x210a651cec70cfd 0x2d6c724446388c6)) (q (w 0x118e69f869308c6 0xb3c19f910d1eb1 0x39ec64f82ef1b7a 0x29f441f88090172) (w 0x159c239818b033e 0xd9c30f8aa30aca 0xb3e23185470a4a 0x2fc24f82c31b79))))) (q (q (q (q (w 0x29f441f880913b6 0x62c0cb819f1086 0x2fe2a385250ace 0x2e40f48e7b0499) (w 0x20fc4048d03093e 0x65c0cf884314fa 0x1a6c34f85670316 0xb3c05f8b3719a6)) (q (w 0x98423185250a8e 0x2fe42687a50c3e 0x21044218805109d 0x84c1f742618c0a) (w 0x309c30185c90b8e 0x2b445c2887d0427 0x13bc43f88710856 0xb3e446884e8587))) (q (q (w 0x10ac5d882131709 0x18dc16182cf110a 0x1a7436086cd0de6 0x98437386930d36) (w 0x2fc5e886b509de 0x210416788428427 0x2f442128abf0d3a 0x82109c0bf0426)) (q (w 0x1a010cbdf0176 0x4fc00e906102e6 0x1a3c4ce82e1121a 0x1fac0e58bbd05f2) (w 0xccc0108b848177 0x123440780218676 0x40c2130c4731126 0x98405d88df0042)))) (q (q (q (w 0x62c23988450856 0x21045e885670aca 0x84c292853f0a8e 0x6cc5314213817e) (w 0xb0e30b89ba84c3 0x237440d82610161 0x1b0446f8ad1141e 0x98440742cf8dd6)) (q (w 0x224c5d88a0f0162 0x1bbc30282cf0586 0x1bdc1a286f30d3a 0x97a161c6eb0d82) (w 0x21045ee82c30316 0x224a161c0bf0426 0x165c0e5842f1aee 0x237a167c8fb0b32))) (q (q (w 0x18c412782cf1ebe 0x1b0434286e90c0a 0xb3e37b899711f6 0x2c4428863910a5) (w 0x159460482ce87df 0x303441142cf8ace 0x151c85282ce88c7 0x84c42082c30a4a)) (q (w 0x104a109c845017e 0x309c04984b712fe 0x197c5f387b88587 0x3b144298373016e) (w 0x202205bc56b1e52 0x208c0d3c83f034e 0x213c05d8842859f 0x65c0cf8841059e))))))) (q (q (q (q (q (q (w 0x2fc10980b7033a 0x84e5e88842816f 0xb0c0d980210855 0x142488883ad1046) (w 0x1b4c4048f37108e 0x11cc7948567224a 0x283c66f856b1d8a 0x30b4568402190a6)) (q (w 0x2b4442842c39306 0x42e4167c6c90162 0x4494369883f1e6e 0x3b1479485670672) (w 0x844298b850ad6 0xafc0d9838c8043 0x65441182bf8e6a 0x2e1419d81710322))) (q (q (w 0x42e415f8194893f 0x42a215fcb850676 0xbd4179813f0392 0x3a7c344868518e2) (w 0xfbc05888510de6 0xafe19c849f057e 0x84a24fc6c11925 0x2dc0108841057e)) (q (w 0xf7c2154021817e 0x860108844857f 0x171e568868711dd 0x204a301c0bf10a5) (w 0x1bac34e8d9b04c2 0x3ec7b7886884c3 0x22cc5318eb7035a 0x1bac34e881d106e)))) (q (q (q (w 0x2cbc0dd461784c2 0x97c1c38bdf1302 0x1bdc1a282610c2e 0x1a7c36086cf15a2) (w 0x159c50785250dd6 0x8405b860319be 0x185e10a8e7084c3 0x62c59990790329)) (q (w 0x1e9688186ea8cbf 0xf046e584b709e5 0x24c05c84130896 0x298c40e4093875a) (w 0x1bdc41b83450336 0x62c37586c115a2 0x2f843cf82c2900b 0x40ec4c18be704ee))) (q (q (w 0x15948ae885107de 0x21fe05888050a4a 0x3c446c3eb0855 0x139c08a811d12ff) (w 0x1a4c34e86cd1726 0x44bc402862d0c56 0x197c43f86ef0dd6 0x2dc01080bf10a6)) (q (w 0x175c42340bf84c2 0x118c5948df6900b 0x8432f80bf0a4a 0x2994415402184c2) (w 0x860108844817f 0x1f2c3dc87df0921 0x15ac79490291d8a 0xdcc15182ab06da))))) (q (q (q (q (w 0xafe15f841284c3 0x180c0108bcb1081 0x2c0c80b866888c7 0x2ecc42844918c72) (w 0x70c3bf87f10922 0x163489286d30fae 0xdac05b834d0e3a 0x118c0ce8841055a)) (q (w 0x124642180210c06 0x2cbc18586d510a1 0x124441f89db05ca 0x2104156836b068a) (w 0x843018463032e 0x1246122879a88c7 0x18e4411846d10a1 0x3e4415689d320a6))) (q (q (w 0x24a236cbcb033a 0x208c41f88470932 0x149453e88091fae 0x2f2c0c5819d08da) (w 0x210415689d31f22 0x2dc01084630c06 0x2b4424f8b028043 0x86010884c8127)) (q (w 0x30ca05bc3791531 0x1e6a1bcd1430596 0x9dc16181fb0ede 0x2ba44c18f1d07a2) (w 0x3dd20fdc6391602 0xfdc53b81d112fa 0x436022810c88c7 0x4d2236cf6d190d)))) (q (q (q (w 0x308209acbaf0266 0x1c0c422449f9916 0x1faa301c5610042 0x197e0e58bbd1b12) (w 0x27fa36ac2491831 0x149459589bb156a 0x2dc05d85670ad6 0x3bfa3b7c0c710a2)) (q (w 0x214c3b788431292 0x1ad438b91250da6 0x180c42085610042 0x1946c7476f909e) (w 0xde619c83788faf 0x24823efc0651511 0x167243fc63b079e 0xe6c0e68c95189a))) (q (q (w 0x15940cd8c451b22 0x214a4becc210ace 0x40f416149818c06 0xfbc42886f90b0a) (w 0xde440443ef8162 0x1e6c0c583ef1bee 0x1e4c6fc85671aba 0x208c89286d31842)) (q (w 0xde6301876f1302 0xa9436587250fa1 0x19a43798539053e 0xde423c863f0aca) (w 0x260442091250da6 0xd143c782ce86f3 0x2604364899715a2 0x4ac51a42cf8ede)))))) (q (q (q (q (q (w 0x1a2c27984f5008a 0x10d40e6900b0b2e 0x18242b28663093e 0xb3c1bc841d0906) (w 0x449436989811046 0x1ad438b88410ede 0x213c30185610042 0x8a401e8a24859f)) (q (w 0xde60e589bb13ea 0x32bc1bc81a71085 0x2a8c2b3819f0e3a 0x44943698c210f72) (w 0x69e09e8841059e 0x1ffc111877322a1 0x29dc32481c71ff2 0x3ac0e680d287df))) (q (q (w 0x16142db86910446 0x1141b480bb07de 0x2ee1a684f509e6 0x982069d037108d) (w 0x1b244cb8be70176 0xb3c0d384bf0e3a 0x29da0d3c6591082 0x71e0e386850b0a)) (q (w 0x10e464584350b2e 0x165c0e3859c87df 0xfbc2b28433085e 0x196442082cf034e) (w 0x3bb41bc8948834f 0x34a0e3c13d0786 0x1f6465781c706f2 0x1b4c2b285250a72)))) (q (q (q (w 0x107409e8841224a 0x41dc0cb871d0842 0x24ea069c2cf034e 0x69c069845108a6) (w 0x158401086b50e2e 0x208a069c2cf06ce 0x210489286d312fa 0x9820d3c65901a6)) (q (w 0x71e42082cf0cb2 0x1b244cb80bb17cd 0x69c25f81c70e3a 0x41dc32c8841059e) (w 0x2ee06982cf14de 0xb3c05d8a6f1e51 0xb3c1b3871701a6 0x213c2b080210d6a))) (q (q (w 0x27cc1518a768177 0x41dc8828a2f11de 0x13d4095819d0ad6 0x260c13b82c281a7) (w 0x18dc33e41a7a076 0x1bcc13f8648838f 0xb0e34388fb04c3 0x2142167c60319cd)) (q (w 0xeb420883798bae 0xb3c4298ad1108e 0x12fc36484f30782 0x15ac23990771e6e) (w 0x180c89286d30ace 0x1e82167cf290176 0x214a1f7c35d0daa 0x1d6c0d0449f8e06))))) (q (q (q (q (w 0x13c457b8723186a 0x2f3c59383ff00d2 0x13046108435212e 0xd522cec487097e) (w 0x1d5c3e18795209e 0x5cc09e81a10eb2 0x16bc2c486008c07 0xe4430281c10b5a)) (q (w 0x1bc5a6866b0452 0x184236ac3f5055e 0x5423abcc35026a 0x1d5c85482f91292) (w 0x2f3c110805900d2 0x308421c84350cd6 0x13d427983cb0316 0x121c2b2845b0b3a))) (q (q (w 0x8863699125027a 0x265c5f3827f0c05 0x13d436a82210d92 0x159422d85c70b3a) (w 0x4494369849f090e 0xb3c05d858d0d6a 0x843818841027a 0x82110c8450ac2)) (q (w 0x2c224fc561093e 0x265c1a288510626 0x10d42728c210d2e 0x171c411900b0722) (w 0x1b4c2b2852508b6 0x127c4208487224a 0xb3c11080bf0442 0x16764e288088443)))) (q (q (q (w 0x366c70283791b85 0x19a429286391ef6 0x167424682af0aca 0x26040c58847075a) (w 0x2ec11082cf1082 0x16760c8882286f3 0xd644dc82fd0c2d 0x3fc405881e91dfe)) (q (w 0x1b4c41f80c710a2 0x884423849f0b3a 0x2fc16783790176 0x360a05fc2cf06f2) (w 0x39bc27c42218382 0xb3e47783c90d16 0xf0417ecd310825 0x3dec6cd84b709e6))) (q (q (w 0x159c2b5852508e6 0xdca1bcce37075a 0x210453b849f8546 0x3cdc25f850d11de) (w 0x3ca489286d308ea 0x211c2b580bf0ace 0x158401086b51e22 0x2ec1bc80bf06ce)) (q (w 0x1b4c83b8c2086f3 0x34a2cecf29224a 0x143441188471e52 0x34e2b3859d097e) (w 0xbfc0a682f91051 0x3c9402c86ed01f6 0x169c20a81c10d36 0x34c1d685e9210a)))))))) (q (q (q (q (q (q (w 0x167425f84f30782 0x11cc2b385250c3e 0x1ad442087170ad6 0xd9c05d85610042) (w 0x1ad478880bf06f2 0x2fc1b385610042 0x1304030871a81a7 0x1f442798403002e)) (q (w 0x308429c83c31eaa 0x39484f912c86f3 0x13c42d390030772 0x214437185d30b12) (w 0x101403480e58792 0x15941bc843507fe 0x6740cb91250da6 0x187c42080bf01a6))) (q (q (w 0x88411443798176 0x8861e483fb10a2 0x13041618c71026d 0x88427984f90d16) (w 0x1d2c3fe871d195e 0x11d423f87b90f26 0x34c0ce819706f2 0x2ec30f8841017e)) (q (w 0xda40e282288443 0x39437b8a7700d2 0x13cc2108197033a 0x1b2430f84bf11de) (w 0x2fc06980bb0442 0x10aa072c8471082 0x202461380810b3e 0x464350800f03da)))) (q (q (q (w 0x350c6eb85a70236 0xeb471b85e9210a 0x67c05d861f01ca 0x1ad438b80bf01a6) (w 0x2fc1b385610042 0x158401086b51e22 0x34c53780bf06ce 0x11fc2114021817e)) (q (w 0x2fe87188dc8177 0x34e2b5848922c1 0x211c072c203136d 0x159c29280d31b3a) (w 0x6c08640d38e06 0xbd417984f301ce 0xd144ce88fb1366 0x4494069818b071a))) (q (q (w 0x841698703027a 0x221c0728d9c81a7 0x216c2b38e890a4a 0x4564197880f032a) (w 0x158453f870301a6 0x6cc5df40d38042 0x39666f8489103e 0x2e12086c3530df1)) (q (w 0xe3c1c681c58522 0xb4404881b301c2 0x1d04063881c8443 0x214c148ca0f1026) (w 0x15ac23980e50442 0x8860c58bbe81cb 0x396069802101ca 0x31c423874110a1))))) (q (q (q (q (w 0x2440d98158865f 0xa4667388530522 0xd741328f450329 0x30c41be86ed0e6a) (w 0x82c35880b70616 0x3f5c2e3852510a2 0x3941488853065e 0x3b0a05bc0d30042)) (q (w 0xb3c25f876b0fa6 0x7d47dc40d391de 0x228c072caf311de 0x118c2794291a1c6) (w 0x34c25f86c9017e 0x15ac2b38f291e6e 0xcbe32c821920ee 0x12fc3b68feb1499))) (q (q (w 0xde647782cf0d0e 0x7443468c7f2151 0x29dc0228f75063a 0x12fc36484f509e6) (w 0x1bdc6248a4886fb 0x4dc07381ff063a 0x13d4279804507ee 0x1d2c2b287f50586)) (q (w 0xdf43c98c210f22 0xec003437d832e 0x13e4201839b0982 0x11d41e18f551ed6) (w 0x8641bc80bf06fa 0xcbe19781970cb2 0x322c2cb81d118f1 0x10d41ff83c9017e)))) (q (q (q (w 0x107423f85650872 0x196409e8291065e 0xcbe8718868817f 0xcbc6ea90e31e0d) (w 0x252479b86c91576 0x15ac2b38f2906f2 0xdf610c83f520ee 0xcbc6ea90e31039)) (q (w 0x1dc43948136865f 0xb3c27c80430982 0xcbc1e48af311de 0xdf40cb819f1292) (w 0x449436980bf0522 0x2dc09e80210432 0x166c25f8f32817f 0xe442c284f31242))) (q (q (w 0x106420d88a30782 0x226404b85f70e82 0x15ac2398f291142 0xd3c4cb8c20865f) (w 0x159c83b8c35065e 0x37ac0ab437d9e52 0xcbc04b82df07ef 0x344c643432f9132)) (q (w 0x1d1c3a587770f92 0x1a442d98a76883b 0x4dc07380eb17fa 0x13cc1a68045083a) (w 0x1b244cb8be709ea 0xcbc38e8c21097e 0x41dc32c813d06fa 0x4de79485670ad6)))))) (q (q (q (q (q (w 0x3084421841f132d 0x159c79481371292 0x8489286d320ee 0x404209bc0bf016e) (w 0x2fc09b832f8316 0x4de67380bf8042 0x3dec39980c71145 0x211a1bec899114a)) (q (w 0x320c428441d9b8e 0x252442782ef0b9e 0x13941b883910cc2 0x211c4bb8bb9068a) (w 0x107408c8113001e 0x159c292856b10a6 0x159c292813706fa 0x2fc05b8021224a))) (q (q (w 0x2dc0cb8844817f 0x375441f4137817e 0x65e010819f1012 0x25dc56b834512e9) (w 0x3c404883f0412 0x67c0cb81190226 0x2dc0108137108a 0x1c0c70040b7817e)) (q (w 0x4de3818220817f 0x2f9c31b8a0b0cf9 0x11d405f8c210522 0x15ac2b38f2908e6) (w 0x187c2f591250da6 0x65c09b8290832f 0x214209bc021016e 0x20248a68ee3222e)))) (q (q (q (w 0x4dc0cf8e310bd6 0x214c05b8021032e 0x171c73b8850826f 0x4de01080b7026e) (w 0xeb404b85f10835 0x15ac2398847032f 0xcbc09b80b70042 0x1b1205bc021026e)) (q (w 0x19ec23984611f3a 0x17ac38182d3017e 0x5c1d240bf8c3e 0x27a209bc40307fe) (w 0x3af45c242218d42 0x40c07e872a8523 0xdf605b8822865f 0x17dc6ce89b104ad))) (q (q (w 0x2fe05f870305a6 0x95e2f883ad0829 0x263410489672241 0x1da20ecbb50616) (w 0x51c0a584c10206 0x107e27c83d109ea 0x118e010821906f1 0x51c25f81031919)) (q (w 0x14e6794856709ea 0x444448d83cf1e6d 0x1c7c3e4846c8b3b 0xb7c1aa87970f36) (w 0x16cc098812b0d22 0x2f9c27a84f304fe 0x3cdc25f850d132e 0x3ca42ce846320ee))))) (q (q (q (w 0x1b4c892856b0ace 0x2f9c3c8446386fa 0x11b60d386390f2e 0x3ca42ce846308f2) (w 0x4494369856b0ace 0x2fc443446386fa 0x3ca4239852506f2 0x8410c856b0ace)) (q (w 0x2fc0638892817f 0x367205fc463110a 0x228c3818379a1a6 0x2c42b385250042) (w 0x3cda231c0bf016e 0xa441c2459da222 0x1674434835d035a 0x22cc40e82d1012a))) (q (q (w 0x118c4728cdf141e 0x159c794847320ee 0x1b4c05f88a30ad6 0x2c41be8021224a) (w 0xfc29c40bf816e 0x107c0a584f908f6 0x343479b42918ad6 0x19f220fc68b097e)) (q (w 0x316c45885eb0c3e 0x16cc1b986910532 0x265c5f3834d0c6e 0x13c409884730e3a) (w 0x8641488f370a1a 0x44941e7856b1e52 0x231c5670da6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1106912743459221716996),(12,8120885333),(16,9335011860384760733783),(21,125355601207437),(22,1139537711398125655),(43,8855301951524279926928),(57,418877101442646084),(58,74357793388417197140197542),(59,21762140573662811898560516),(68,7859249834636969386117),(73,9445872497398878363696),(79,900812294652559497),(80,116560313385109),(81,8892407130296810021038),(88,1139537711398584407),(91,9335011852138423525463),(93,15052980062794308763721),(94,887249263464357913),(95,626462041819669753525013315616),(97,549707644132965457774102315142),(99,925799),(100,1013432526336262303),(105,307040263014115641938714107944),(108,64986330637898063820193927),(114,6912925769),(116,1751951388109856789),(123,14161494171),(133,139101174235248),(134,7382360095),(144,83568588398613),(145,1071984270166769830),(147,59926940893229),(154,1787976885721096196),(155,97926681115946059326627910),(161,454917440850173957),(167,222109738344513),(173,564567458740417980666567925896),(176,76473450434700800018735264),(177,7748474781955536355475),(181,8043649699386536173714),(186,139096274690133),(188,1157557610485874752),(194,67102983767833649421090950),(202,86871083065377),(203,8449568166842304110745),(209,14942295063412919697424),(211,1432206810823524382),(226,1139516821416157327),(227,8892393620597372223599),(234,88255311515560969450618884),(236,9076843046387410583687),(253,34155954888303853768605721),(255,3726535071503281717254),(258,222105711222816),(259,1040433780048076967),(262,8560226109437932413063),(265,139100905013300),(269,4058747620857078947877),(272,9335097462318826102985),(280,27203967239142594794635270),(290,220455974060076),(299,69218862422772157221511304),(303,9445872497404247769248),(304,13503566162689427882047),(305,62870636653088118829883534),(316,251),(320,15053052131384805146697),(322,105015844151468),(328,20605123263042036566572926903014072342),(333,35737282355232),(334,727946524651288886296765857798),(336,3726481018959689728004),(339,16510263444),(351,65894131933376791251583111),(353,1648379043114541134),(359,1324114921134825512),(365,1139543211977121952),(369,8187813935),(382,62871559102898836952203396),(389,1556646),(393,16510337205),(395,1107991623890280617),(398,55528894341140),(405,1108009767241474203),(406,113260906021007),(407,1842001386330562566),(428,106115691282591),(431,106113543643272),(439,136905372737705),(444,9445872508950931841193),(446,9335011834544626786328),(453,30829121195326570865147908),(462,1139514621721649215),(469,923348437818286213),(472,8560320698774204096645),(474,633901773748994307792641097894),(500,9076798001593970188423),(501,9076838540037728886919),(503,1040437629412434065),(507,84121766764594),(508,9335137974922853712041),(519,633901773121719441443217735833),(526,1139527816465260713),(527,20605123263043850508844306289299914784),(529,224306412503116),(546,139104932864213),(547,13221855373),(548,62129655119919),(549,66800826099900788803485832),(555,495443793135919174),(556,136905708085417),(557,62128246087753),(561,189339092192012706482020099413065052044889322470768665),(566,4169428074306032107550),(578,563003284902903825),(584,175375997321260),(591,35737148137504),(594,68727060881470),(596,123709689569425),(609,14351972260597132320786),(617,8412530502476195242009),(625,125359158239381),(639,14899929286),(642,123709488226505),(655,8191322730618124664967),(656,76171403451734880096239771),(667,247613700556333182249724952582),(696,9335178524913900683425),(697,1139534413736255647),(707,213861857525859),(711,9335007370533055692946),(712,37782953708079925550268453),(725,633898146602654639921045250224),(730,9335174021312259989657),(739,62129319895113),(741,1026937826452086931),(749,16712081639),(753,14610082544296766324777),(776,119687825511375798970826793),(791,1139541012484047021),(808,26297199087456973920190468),(815,30528476340586927521865734),(819,3025504733163744821267),(859,1153058410315260105),(872,77380587620352029118341288),(874,5030631862141673035567899817091089),(881,4132530087506586288132),(901,16711950529),(903,7084410011351044702356),(909,213856219611140),(910,532539),(911,216055242866692),(912,222855504085979434330626260996),(913,218254266122244),(914,213858904293420),(915,222652312633348),(916,3318039),(917,224851335888900),(918,117110136324243),(919,30225101070441715888963590),(920,62129655259183),(922,12953575596),(923,29140078370836),(924,22542538678277),(925,3186959),(927,4169419072054378020868),(929,3252501),(930,4362559520),(932,4169324477768828035092),(934,1153060608666992819),(935,3350807),(937,3318043),(938,3350811),(942,9335034403127882793161),(943,3350817),(945,3252517),(946,135252883685548),(947,3350821),(948,3186983),(950,3252519),(953,3350823),(954,1787960941393371154),(955,216057927548972),(956,217707194990636),(957,16711999657),(958,222105241501740),(959,224854020571180),(962,18610672678221916912980718385530798089),(963,67076719501344),(965,3350833),(966,213861052039244),(968,216060075294796),(969,220458121805900),(972,9335097462319832473769),(975,3350847),(976,15503704236),(978,9445872497405590012092),(979,3252549),(980,3763586205431351590988),(981,3318085),(983,3187015),(985,3252551),(986,3318087),(988,222657145061452),(989,27204004159657838140555282),(990,68725987041312),(991,218259904036963),(992,224307217989731),(994,1139543211976958105),(997,3318097),(998,222108194734179),(999,68727664844845),(1003,15089828488003660734473),(1004,3318109),(1006,9445872508950864896200),(1007,238713322386694149),(1008,75868987556423631027691686),(1009,1035946125889519784),(1010,328798509677707281),(1011,486444288650321940),(1013,55529901039657),(1017,9335065928324669931654),(1020,1955562061586669551620),(1021,1955562061588078952454),(1024,8892362091552025682056),(1025,66498779297091501177864244),(1026,128108608659528),(1087,508963389520404559),(1088,391835709717291015),(1094,74357461319995124302078087),(1098,127006076666023),(1099,756691603179241504),(1143,56630687973449),(1144,56630687973455),(1145,84122438606985),(1146,1024062),(1147,76473450434699699634307231),(1148,37783101282028116576215081),(1149,679998),(1150,110511187443849),(1151,46732801359897),(1152,1071984270166614182),(1153,508967237945114662),(1154,1044962122311188646),(1155,102265185853589),(1156,328780366661992465),(1157,8191286718314249969809),(1158,5838888982),(1159,9445872506202152935572),(1160,1139536062601142440),(1161,99516071190662),(1162,1024092),(1163,959382182841196677),(1164,2951807851951936446485),(1165,47833453682713),(1166,990909029164556421),(1167,7382409236),(1168,60480052568134),(1169,990909030104211609),(1170,33854018585810625662386222),(1171,76472860030788102772736024),(1172,3763397025106856566790),(1173,140754200109225),(1174,454910297179234340),(1175,633901773564598933446817489085),(1176,8707894651363880632489),(1177,14429962418),(1178,127008023134409),(1179,1024110),(1180,901203),(1182,990909030104408265),(1183,8389509182),(1184,122060220735623),(1185,76473450434699700037329097),(1186,139104932995273),(1187,846776247426293908),(1188,84122639433780),(1189,135802303979668),(1190,8560158547195238596744),(1191,9335178533710396661980),(1192,9445818456959310438560),(1193,901171),(1194,7379386762146062336052),(1195,9150274193224595308596),(1196,67627549253702),(1197,9445872508951536042172),(1198,62129319837744),(1199,3320765255823988736044),(1200,17181909207),(1201,2097401),(1202,117110606307475),(1204,9445818439365111021737),(1205,968384434159108228),(1206,16510238783),(1207,9445872513898734166197),(1208,120960709206164),(1209,180358438941004141513672909084663231226614244567163033),(1211,12752068743),(1212,106114214781063),(1213,136905372795105),(1215,609136323133400058282623778948),(1217,7584145470),(1218,12617949332),(1219,15089571773478917521414),(1220,105015844151461),(1221,12013584516),(1222,12752117929),(1223,62129655570512),(1224,6641553030194527731764),(1225,56631627382820),(1226,123709488152735),(1227,745534),(1228,77380587593335931865440464),(1229,1728678),(1230,507955),(1231,1139534415481462938),(1232,7010483411371183726734),(1233,9445872500154973159629),(1234,46733808001044),(1235,68726255394893),(1236,131407076188334),(1237,70126147164364328548991108),(1238,981901830849675412),(1239,8117526714681726935076),(1240,77380587593332631719485609),(1241,5838979094),(1242,14429864102),(1244,117110136283270),(1245,55528894308372),(1246,959350843269759108),(1247,117108257235078),(1248,905311496300560529),(1249,1080899648857907232),(1250,110511657263249),(1251,1024108),(1252,33854018585800178959499308),(1253,8560320698775009566884),(1254,117112150016204),(1255,5570469908),(1256,35737349382169),(1257,53330676416543),(1258,900803498021822473),(1259,9445746397716005118153),(1260,76171182117838041390874820),(1261,139100905971886),(1262,39216871107069651019518920144064970920),(1263,563000535318634528),(1264,110620845065366719391342655),(1265,30226466255621554296102916),(1266,563012083076866084),(1267,12148048020),(1268,9335097462319832735945),(1269,9335097462319832735908),(1270,463926291520200745),(1271,4612194980717128228932),(1272,135252078223508),(1274,454892702644117542),(1275,12013912236),(1276,6107619350),(1277,8389492828),(1278,9335160511064878760114),(1280,29140413947945),(1281,360328107062009881),(1282,4169401049959085973529),(1283,68727664943149),(1284,3579060203602160377881),(1286,8117526774611822297220),(1288,67626139820052),(1289,68727664812117),(1290,8389402709),(1291,2140029502323630850052),(1292,50583239548948),(1293,1153027620096827559),(1294,414377898519330836),(1295,8560320698775479427205),(1296,454910296508121096),(1297,2854832985567564224862869008668987392979795993),(1299,71335183677961894102401192),(1300,328801260268757017),(1301,8412616116498780954676),(1302,33854018585804027250196524),(1304,563017029805252677),(1305,135252682326188),(1307,12617949348),(1308,328789163828887577),(1309,810698516166377497),(1310,4169401049959085973511),(1311,125906699329709),(1312,70126147164364328548991125),(1313,8254824468),(1314,563000536660877337),(1315,563009333223923732),(1317,141303956250688),(1318,217709342736460),(1319,106115557138606),(1320,563005484933226569),(1321,954875284611965093),(1322,851279296895164548),(1323,382843355278901268),(1324,382835108740366361),(1325,103366241173637),(1326,99517749108884),(1327,136904701436071),(1328,1139547611433148617),(1330,105559626096665),(1331,98961750958101),(1332,900799097895395409),(1333,5192923328738667936552535522287769),(1334,756683907134595081),(1335,83569393803297),(1336,1126004373065261210),(1337,5192923329040788656946355200270358),(1338,135255433723991),(1339,4501510013223724130348),(1340,14160683030),(1341,117112082432093),(1342,139103053717710),(1343,8265100717857529208985),(1344,8560320698775009263749),(1345,72542928167263752218157065),(1346,108312969494662),(1347,328785314934104086),(1348,238708374114467845),(1349,454892702174330888),(1350,8389361715),(1351,68725651185684),(1352,125347882672148),(1353,3726571094801937383449),(1354,1126035161941188755),(1355,131945757810729),(1357,810742502202318989),(1358,127007083520086),(1359,10268868641),(1360,67077793480751),(1362,116556621946973),(1363,135254830145749),(1364,508963389319077961),(1365,35736879628305),(1366,9298023809293577765012),(1367,138551351550127),(1368,8302025743298779676831),(1369,67625669918740),(1371,8302025743298712887456),(1372,118211795779732),(1373,8187813919),(1374,74659729681894429093699748),(1376,113260906135695),(1377,56630687899670),(1378,60480052420678),(1379,495452589698629654),(1380,1026880092225478676),(1381,42540427899123949468938286470893379765),(1382,508946894765105169),(1383,14315123807345938309124),(1384,8188207207),(1385,1121531563320606945),(1386,105565935476894),(1388,9076811512392852299974),(1389,12617949317),(1390,1040455223679312073),(1391,135254360244371),(1392,14430027923),(1393,1139516820744937641),(1394,900799093062967305),(1395,508963388580765734),(1396,60480052568102),(1397,1026924081684324520),(1398,135253286338695),(1399,131957435981998),(1400,4095641104608263618604),(1401,56630687899686),(1402,1071984270167023791),(1404,77380587588826834210037908),(1405,91819959591047),(1406,62129320009766),(1407,815249399827603589),(1408,62129320009798),(1409,62129655570480),(1410,8993669139),(1411,563003285440184340),(1412,9445872500153832251552),(1413,8302039248048467902494),(1414,9445818439364976574623),(1415,9445746393866908729503),(1416,9445818456958974943392),(1417,1080973868241920017),(1418,250081419315611304738689441798),(1419,1564797),(1420,563012082606833700),(1421,1049465721200459954),(1422,9076599781630398881865),(1423,10738671749),(1424,117111142907997),(1425,16711999717),(1426,140754200436967),(1430,1153054008711544992),(1431,127005539819679),(1432,109408319979558),(1433,1153027620096704657),(1434,9445818460256972906672),(1435,9445872513900143747260),(1436,463918595878494230),(1437,9076843046387410083975),(1438,77380587534764394274947232),(1439,959382182505652377),(1440,76473819383094721889534152),(1441,968391031027835033),(1442,9445872500153832145056),(1443,77380144857962415681773744),(1444,130303671771268),(1445,8892371100950437871782),(1447,1085473625753428145),(1448,15503605895),(1449,2231320098346717336479525887090727),(1450,135252816601236),(1451,1031423832416747653),(1452,135255970693295),(1453,16510263471),(1454,139105066721452),(1455,127006345150639),(1456,15503704245),(1457,8560329696077853819015),(1458,1359935),(1459,12148088934),(1460,901159),(1461,16510140467),(1462,42540427911503349861792079872155901992),(1463,56631627399206),(1464,463926292795432998),(1465,8389140511),(1466,8855121781692070961176),(1467,66498779297098099254927508),(1468,8855391997672062066729),(1469,8892371098750474584199),(1470,9445746381770133438623),(1471,116558434312327),(1472,8855337958878606925848),(1473,1139534415078768788),(1474,139101174472878),(1475,138551150149807),(1476,12953370783),(1477,1153054008711487648),(1478,9445818439364506919072),(1479,1130533264211607716),(1480,77380587570812985120686244),(1481,9445872497403442348204),(1482,9445746396616359248032),(1483,16711663797),(1484,17181909224),(1485,16712007895),(1486,136905372737737),(1487,16711663794),(1488,16711999689),(1489,2089338278151408518514273891442711),(1490,4362338335),(1491,8892344063958369771673),(1492,250093509938992619872183500836),(1493,8486403092793753395252),(1494,14647106647829904506884),(1498,117110136447109),(1499,92919940923524),(1500,116009819324548),(1501,3959857172),(1502,55528894382121),(1503,1153060605781156000),(1504,139103321989265),(1505,76472970819349933150503065),(1506,563012082606710825),(1507,14315051745353585434628),(1508,118211393142943),(1509,62126769381408),(1510,3136320334185749331972),(1511,508960089106317320),(1512,139100905971776),(1513,508960090381459488),(1514,1080994217999302821),(1515,46733808017428),(1516,31131979875570177766735876),(1517,609136625549358410579149946928),(1518,77380587534779238151790760),(1519,106115355779217),(1520,1837530776884428881),(1521,1837537375027994656),(1522,29319661223956939106623497),(1523,901211),(1524,8389361723),(1525,508967237811044429),(1526,138005219827910),(1527,8187682863),(1528,8412584580857035210768),(1529,3172975101312455720964),(1530,37480722248671019093557292),(1531,50583642480660),(1532,454917444139106381),(1533,135252883685535),(1534,292763115857379348),(1535,118210453479583),(1536,15089576277628300705796),(1537,15089819475306847854613),(1538,37783101318059662709833774),(1539,53332421550148),(1541,53332421550112),(1543,1108012514678292615),(1544,382823562593116179),(1545,25692551701197325070286852),(1546,75319768064036),(1547,508960089911697440),(1548,7121298999747663880337),(1549,3099287203109908037636),(1550,14831853600),(1551,62129655373895),(1552,4575211414528975290444),(1553,5192923329040899391455640912461972),(1554,53330676416537),(1555,1139527817807634633),(1556,401455),(1557,3726625152843020312601),(1559,4169419073702907379743),(1562,483359),(1563,14647097623035846582297),(1564,4612194978517299568672),(1565,8389533797),(1566,1135032464650936404),(1567,68727060865116),(1568,302086689357514684409487654944),(1569,33853465129440271045066768),(1570,33853243727977340482420752),(1571,42540427891693588891787366936845025428),(1573,8389361755),(1575,68726725320772),(1576,62129655373872),(1577,167679415926828),(1578,33852284393686771224117264),(1579,436892599463755784),(1580,1040453574143418569),(1581,1382798665925138372494139963085233298967101446),(1582,981902929958609095),(1583,25390246441303524251942918),(1584,309515537338333352333466976260),(1585,2324523968508660645906),(1586,14899929301),(1587,167681563672652),(1588,114912320364612),(1589,1071983720276877513),(1590,68726255427661),(1591,2662705),(1592,56631425687559),(1593,56631627227183),(1594,382828510462550021),(1595,59380540940324),(1597,10847149441632870662167),(1598,139101174407316),(1600,11953868506667541897220),(1601,59380540940356),(1602,139101174407332),(1604,56631627014151),(1605,55531578957860),(1607,96114104160348151795269662),(1608,990910129817288852),(1610,454889953395154949),(1611,127008023158985),(1612,1085493418036633764),(1613,18611159550144008562863994498541854728),(1614,14429962421),(1616,7382483003),(1617,77380144857966260683284512),(1618,240186060173064955812898922521),(1619,33853944789827131569438764),(1620,1008928926910283980),(1621,210467337800197694562903515161),(1622,68725986992160),(1623,1819489987478298665),(1624,1085495069049110703),(1625,1153027620096835759),(1626,1153027620096835743),(1627,14899929298),(1628,118211594494087),(1629,3320765255824458498092),(1630,563005484866117705),(1631,12819202207),(1632,454903699236519941),(1633,77380144655278989489987729),(1634,1958010),(1635,14899929159),(1636,8560329699926614810760),(1637,8892371093253386739848),(1638,8412674679794329354372),(1639,1837521980522930254),(1640,138553499295951),(1641,9445872508951535780027),(1642,9445872513900143411373),(1643,77380587633869974691815598),(1644,108306794856456),(1645,53331616145440),(1646,436895898267099168),(1647,62128917127200),(1648,132504104681649),(1649,1108007568553951303),(1650,8560329703775375245478),(1651,131947905490976),(1652,131954817900576),(1653,86867928424473),(1654,486444291670548557),(1655,968391031363379333),(1656,8560226111637156855941),(1657,127008492937417),(1658,1044949476249747589),(1659,7382507551),(1660,62129319714847),(1661,959382182505652371),(1662,508966138433806377),(1663,8389533799),(1664,1040455223410417817),(1665,4787215711312250152694669966196900),(1666,1067478469435760772),(1667,12027664488512367419431),(1668,277331515718200808123054522372),(1669,56631426162767),(1671,92918531629193),(1672,139103322218702),(1674,1107989973884592297),(1675,70126184003803232857030790),(1676,1013431426489106636),(1677,123709890928846),(1678,33853944789819433645621292),(1679,136905372541121),(1680,53331213156369),(1681,53331213099025),(1682,1556519),(1683,9445746397715132653728),(1684,9445746389468392456351),(1685,139104932864215),(1686,1035950524204638342),(1687,563012083211083824),(1688,905307647540011140),(1689,110513066606745),(1690,1139516821281710215),(1691,9335178533710866424028),(1692,9076662877660082716830),(1693,16980582625),(1694,1139534415078654100),(1695,9445872513900143747292),(1696,64080447947945132722167952),(1697,9335137994715606622356),(1698,139104932864084),(1699,139104395731104),(1700,1035941177416278153),(1701,74357424422001728391020681),(1702,1107983375136882823),(1703,130298906689604),(1704,12752117895),(1705,815239503753126021),(1706,139104933036225),(1707,16980582641),(1708,14430027942),(1709,136905708314825),(1710,508960090381033489),(1711,1035950523265114246),(1712,1121522765482492051),(1713,87421443252359),(1714,508963389319012425),(1715,815235655193903236),(1716,87971199066247),(1717,344405802881432332671889069914371004039193),(1718,9482513769128321556613),(1719,2028451434957481429006789376000004),(1720,68916889244803528857551001),(1721,8412530547011919970436),(1722,382835107867820037),(1724,7121298999746791473297),(1725,68726389661769),(1726,8892375604550803300525),(1727,53331683188767),(1728,136901144469663),(1729,1085497268072390820),(1730,1153058410315260133),(1731,135254360367302),(1733,139104932782273),(1734,8188207183),(1735,1842020078028251140),(1736,27204041026120539168776196),(1737,161084493905996),(1738,120960709206212),(1739,454917444139032612),(1740,67077793103919),(1741,1031445275242807497),(1742,9445872508950931841198),(1743,106115691356337),(1744,1112516666678870180),(1745,1035932379779498118),(1746,9445872506202488479932),(1747,77380144848956865694474416),(1748,9445818456959444656288),(1749,9224480049372071608498),(1750,120960574963845),(1751,887312492832915590),(1752,436884899660742676),(1753,62128916783121),(1754,9445818456959444811977),(1755,76473450434700800018342033),(1756,9076883578784056991945),(1757,35737349382161),(1759,119859452272786),(1760,127008023134406),(1761,70126147096801536703266948),(1762,106113543643284),(1764,633901773121805020831254225044),(1765,1031441426750709908),(1766,135254360342735),(1767,123708011389076),(1768,53332488495129),(1769,905310946544746641),(1771,139102919499972),(1772,117112082899092),(1773,292768063391268881),(1774,122060220784775),(1775,136904097587413),(1776,131957436178606),(1777,1121528813937500375),(1778,9335137996365948010660),(1779,9445872513898734264517),(1780,9335137999112780685444),(1781,9999654962),(1782,110016824881920225047052356),(1783,1139528917520589001),(1784,62128916733969),(1785,7121289985950399848601),(1786,10805321820),(1788,53332488216601),(1789,8560329692229227577479),(1790,1013428127148531847),(1791,4362330137),(1793,1031445275242733716),(1794,8449599694788474871961),(1795,968373436022988947),(1796,1031441426146295955),(1797,1040457421158785193),(1798,7859074167859934470276),(1799,9335178524913699397813),(1800,77380587539285588571758798),(1801,42540427909027167736233862451151937705),(1802,7674750867053080682629),(1803,8781695141207319584934),(1804,9445746397715199697049),(1805,6815166954715201037145109479039009),(1806,1107994921686679684),(1807,508967236401635369),(1808,127008023060627),(1809,8412620620654405951636),(1810,8892362086054467592393),(1811,633901773933556344464890044585),(1812,64987400661665223802036359),(1813,990910129817165977),(1814,1031445275377049801),(1815,135254830178519),(1816,86867928686625),(1817,131407076245681),(1818,8892375602350102446216),(1819,1031441426146336915),(1820,110511657263239),(1821,224305472921662),(1822,9335137994716412084412),(1823,118210252128422),(1824,3800470672084522532871),(1825,91816133935174),(1826,4501446951832146714645),(1827,1008928926910234782),(1828,9445872508950931742894),(1829,15503605929),(1830,959366238378950809),(1831,13221699717),(1832,14429528199),(1833,1008928925903593630),(1834,2040040),(1835,16510640294),(1836,119860794851527),(1837,135252681334804),(1838,1139527816666587289),(1839,139104932995303),(1840,16711983305),(1841,454892702778163205),(1842,110512261300377),(1843,125906229469332),(1844,42540184495352216030265569345459986601),(1845,136905372770519),(1846,131957436039345),(1847,10847149439983603220503),(1848,127006345150630),(1849,72241878047169870420320452),(1850,10847149439983603220486),(1852,132506252427473),(1854,1842018980395655174),(1855,119859586490514),(1856,123709689569481),(1857,9445872513898734149806),(1858,113262449524879),(1859,67103426629303556990189710),(1861,47834258989081),(1862,37782363340203724858834988),(1863,1013427028241260745),(1864,563000534513369133),(1865,8214628457357676143618125837434905),(1866,47833118138390),(1867,136905708314793),(1868,1810557),(1869,47833118138393),(1870,130298906689572),(1872,184665178586120209),(1873,118208238657671),(1874,19647369056666438735020036),(1875,9445818456959310471328),(1876,1031442526463664276),(1877,490917101146767368),(1878,490936345016475718),(1879,110016861820450416188031020),(1880,563003285574426644),(1881,77380144848956864352297136),(1882,391851652703002645),(1884,8560081978854747472005),(1885,2292135137996457148764911801876486),(1887,1153045214430617760),(1888,250091091644622525645818544165),(1889,12839492372788973043793),(1891,14026547232),(1892,77380144848956866029813934),(1893,9335137996365679403184),(1894,1139534415213011092),(1895,1157531218247622792),(1896,14430150854),(1897,463893304023654407),(1898,88859811116179601865359365),(1899,1139547611433148585),(1900,9224480048822248685746),(1901,1153060606586691772),(1902,9445746396615218036881),(1903,463918595274121235),(1904,31133160660864922755940356),(1906,1049450876786745509),(1907,6644490310),(1908,495452590436966473),(1909,495452590638293065),(1911,9445872508950931742893),(1912,1324083581899038729),(1913,207996898847158476719700115462),(1914,47834258939923),(1915,116560313360519),(1916,7584145499),(1917,2292162378722577750525911847256109),(1918,4169423581152503406617),(1920,1139543209829441713),(1921,88255274414892394825711620),(1922,99516540985491),(1924,2064446),(1925,53332421533776),(1926,62127776063527),(1927,7583981647),(1929,35737148006417),(1930,9298280544712867446976),(1931,122060220211335),(1932,1040455223410417811),(1933,279804977871408416812245041188),(1934,60478978252825),(1935,30830486416546749686530052),(1936,46733204037657),(1937,77380587633869427217891501),(1938,1022438075987951764),(1939,391848903789715464),(1940,6510190624),(1941,1139547611097530583),(1942,240187571441019956135555612716),(1943,16711983273),(1944,139104932995287),(1946,4161183764),(1947,37480131907821365780660300),(1948,6510092319),(1949,30225285519868054475153412),(1950,328789163828887559),(1951,47834258989063),(1952,15503876231),(1953,8412679160296561352741),(1955,9298059812248247607377),(1956,1966183),(1957,1819516376227201068),(1958,62128917176352),(1959,8892402627796626940069),(1960,2140029502325107515398),(1961,508967237542551600),(1963,14899929235),(1965,77380587570810235804811452),(1966,454892702778335252),(1968,1153060608667254963),(1969,86863633391633),(1970,116551789518869),(1971,1728702),(1972,3542193746401240399948),(1973,47834259382345),(1976,391848903789715476),(1977,105565801316527),(1978,55528894382125),(1979,125906229338245),(1980,8892375605646690926751),(1981,990909029500002437),(1982,8117526773515532419205),(1983,3726656680787848798228),(1984,963883583378350217),(1985,454892702644117512),(1986,9335137999112310849705),(1987,508963389251854384),(1988,436899746758729745),(1989,139625333820366856),(1990,382835107062530056),(1991,136904567349449),(1992,62128917061649),(1993,140754200338633),(1994,22972247214602081519443974),(1995,8301994206003068993669),(1996,9445746396615688069265),(1997,549493036447842323),(1999,117108257218696),(2000,1139534415213011140),(2001,120960709206149),(2002,1139534415213011077),(2003,14899929254),(2004,56630687899710),(2005,31131795439656287464644612),(2006,563003285439946777),(2007,3800484189480675614761),(2008,238717171281231877),(2009,436884902143983641),(2010,217714912608302),(2011,68726725238869),(2013,135802303979684),(2014,328789163828871193),(2015,4990042279903893563866238705410196),(2016,1108003719927357575),(2017,1035941177416278183),(2018,486445391383273513),(2019,307043285439372167850207330377),(2020,279794096063107694074792304646),(2021,162179173105668),(2022,31133455732189113677299716),(2023,309518561313305554164793163820),(2024,633901773564567414845756317716),(2025,508963389520404553),(2026,60480052453449),(2027,62128917282889),(2028,46733808017433),(2029,34156176249234388490338350),(2030,116004651442196),(2031,1035941177416278159),(2032,454910297112125460),(2033,563005485268770889),(2034,454892702778204165),(2035,222852783928994738480156295172),(2036,3959857188),(2037,8188125263),(2038,802210535703367721661031981077),(2039,454910296507981849),(2040,1040457422299799716),(2041,56630956449865),(2042,25993860706286415682519044),(2043,14905230449475850674213),(2044,454899299512557576),(2045,69520614010078284644802584),(2046,454917444138770437),(2047,463926292795170823),(2048,436891499951816712),(2050,7382507579),(2051,62128246104143),(2054,283753167957860360),(2055,62126769553449),(2057,8389492795),(2058,37782916765043935490195500),(2060,98413069115433),(2061,62129789599789),(2062,53330676531225),(2063,16980582593),(2064,4169459600602197123105),(2065,12818325536),(2066,309519165997571786765207502926),(2067,563017031214809165),(2068,222105711403052),(2069,1153027619291398303),(2070,563017029469773901),(2071,846776247694762153),(2073,91816603738182),(2074,77380144857966263972266129),(2076,67627347927078),(2077,7584145446),(2078,56631426015279),(2079,117108257128581),(2080,8191250673024489439367),(2081,14647097629632178044934),(2082,8892371098750475092164),(2083,436889300593090577),(2084,391835709247488007),(2085,319781964573900807),(2086,139101174472756),(2088,508942496181723153),(2090,3556933651),(2091,2398360480549229871108),(2092,454910296507981865),(2093,1031444175731146949),(2094,123616465476733266517180420),(2095,98962824830996),(2096,391858250309730311),(2097,441403896880578610),(2098,1567320846489067599),(2099,62127776047141),(2100,436871705521192977),(2101,8389255239),(2102,68725315878991),(2103,76472970819353782246613160),(2104,1031423831544316038),(2105,1783494178157273166),(2106,2064494),(2107,53332153065504),(2109,633901773084934039686385827993),(2110,62126769307665),(2111,1153058410315161801),(2112,7583809583),(2113,8301904120267162320926),(2115,1783461190794838047),(2116,27204041017111690512547879),(2117,135255970693286),(2118,2951807851952473432101),(2119,88520954478622),(2120,9335137994716411928752),(2121,1157564208629153856),(2122,123314603001751481291939888),(2124,1040442025512673415),(2126,633901773564580919047368442025),(2128,123705729687700),(2129,1085497268072390852),(2131,77380587593330981982445756),(2133,127006345224358),(2134,1085491218207908000),(2135,508966136890007593),(2136,8388993063),(2137,15503728812),(2138,106113677393950),(2139,360328107061862407),(2140,1153027619224281241),(2141,106113677860894),(2142,5839044659),(2143,8254824484),(2144,1044962122512343215),(2145,8264952076524132671509),(2146,79169199546393),(2147,98966247743509),(2148,8412526029114077519893),(2149,88521357598736),(2150,88520953937936),(2151,77380144848953015792959657),(2152,144128933447737351),(2153,12953444521),(2154,1139516821416091817),(2155,123705863905344),(2156,1139543212782469326),(2157,77380587593330981445533873),(2158,125906699329705),(2159,74355948470745069173530697),(2160,463918595744276488),(2162,9335137992516583301273),(2163,9445872513898734067886),(2164,76473450434695844229193769),(2165,77380144857960215047700649),(2166,9445818463007429484711),(2167,123705863905296),(2168,9445818456959310487711),(2169,1153060605781319840),(2170,508963388110798895),(2171,15503630505),(2172,1026867449184034857),(2173,292756517445337105),(2174,16711983176),(2175,76473450448213247697264681),(2176,77380587521268440141922463),(2178,328785314934104084),(2179,626470506182461410585037144232),(2180,27203708975707367282163756),(2181,77380587633869427754893521),(2182,864796144500637868),(2183,8707894651363545030829),(2184,50033617788953),(2185,9445872500154771832991),(2186,16106971198),(2188,5192893616968946864281896246386884),(2189,16845881510),(2190,238718270792957957),(2191,1842034374364053553),(2193,77380587521261843408060575),(2194,16979255381),(2195,1859774),(2196,1040442028197036164),(2197,135255971094694),(2200,436889300794343433),(2201,16980279383),(2202,29139474219027),(2203,5192923329040936262425792141099061),(2204,454892702509727750),(2205,391830761445163027),(2206,47834258939911),(2207,77380144848951916751347888),(2208,633901773564598942792666325181),(2209,9335079428127093784744),(2210,959370086871089305),(2211,752156666665238569),(2212,9445746397716005101769),(2213,8560329707623531487365),(2215,633898146602645627224366383278),(2216,1324114368627269641),(2217,8302034753246746378385),(2218,1139532216391082190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e54481d30285 0x1eb43f88c811bd9 0x50e2c281430e56 0x169c11586951cad) (w 0x187c1d682570b5e 0x11cc23185f7109e 0x4ac1e081310286 0x8410c80d30522)) (q (w 0xdf42b3856b1e52 0x34e42986d3224a 0x34c79b850d15a1 0x1b4c20f88f109e6) (w 0x159c2b58f29224a 0x532069c0bf1086 0x3ca42b58be51936 0x265c4f08be68287))) (q (q (w 0x50c74987fd1e6e 0x34c44890771dfa 0x2fc2b585671e52 0x2c41be91250da6) (w 0x43541fc40bf816e 0x2fc42280d38672 0x3a7437641438042 0x70446f858516ba)) (q (w 0xce45718c8521ba 0x159c2928143114a 0x50e06380bf0042 0x8ea12bc39d2039) (w 0x1c5c3378675176e 0x53437586ed00b2 0x3ec08a81db16ba 0x2ed412b8985146e)))) (q (q (q (w 0x14941b385610d6a 0xdf401081430ace 0x8405f8b67017e 0x21140c5810a817f) (w 0x31c1be80bf033a 0x2de05b80b110a2 0x299441f89791371 0x64405b8bd1130a)) (q (w 0x841be80bf033a 0xeb489484168043 0x2de8a580971c6e 0x2fe220843d0b4d) (w 0x11742158221184d 0x25c0cb8dd7082e 0x3c408f410b875a 0x25341ab90aa8287))) (q (q (w 0x2dc0f180b08443 0x43a445040b79fe2 0xb6c872899110e2 0x20d4874882884af) (w 0x95e12b8291904e 0xdf645090e91109 0xe761608ecb1681 0xfe643990e91161)) (q (w 0x157a20fca7914e5 0x1fcc263820d07be 0x12ac08d89230356 0x1c042a18db512a2) (w 0x10f65b68870841b 0x118e8a0905b13b9 0xf24514450d8676 0x1676010884c8a73))))) (q (q (q (q (w 0x1e17981c9000d 0x1a3c34584c118e2 0x3ec22cfc8ef1586 0x1e9c24983a50556) (w 0x10bc3c88a4d0f8e 0x34e22d9c4010806 0x3d847b986930d9e 0x173e30f8e3d129e)) (q (w 0x439416d82570356 0x180e3808543027a 0x1a6c34e86cd08c5 0x187c71e894f0676) (w 0x150c01082571056 0x338451144638e02 0x1c041998617a1fe 0x1bac36786168cc3))) (q (q (w 0x150c35a837d0cc2 0x180c23188410e02 0x143230bc59d0042 0x1a6c71e861f0e02) (w 0x150c4a786cd0d3a 0x1c466c91368a1b 0x143444c88850792 0x210430b894f0d3a)) (q (w 0x150c010860308c6 0x243a231c59d0e02 0x393469e8c230b4a 0xb9438085430236) (w 0x3bbc8a188448c07 0x118c2a186618e02 0xf2405e466f8b3a 0x1a7444c882b1596)))) (q (q (q (w 0x38f44a7843d0672 0x118c301866f0c3e 0x2f62ce87010a86 0x2f4451850d0c2d) (w 0xce4659443d8b3a 0x228c6ce82c1087a 0x16743808543017a 0x203c874881a817b)) (q (w 0x2104231caab087b 0x173c16d81b50316 0x1c042a182db0356 0x342c2d9450d86ce) (w 0x280c477868b097e 0x43a41fc83c900e2 0xfe632c8021224a 0xe6c1b5834917b1))) (q (q (w 0x2dbc7fc8a290532 0x223c51180711dbe 0x1ad41fc88871756 0x143414888410e02) (w 0x23721fcc59d017a 0x21041fc889121d2 0x6bc40643f98b3a 0x416c20088f700da)) (q (w 0x21641e491370722 0x21f4439882710de 0x253c366869d0e02 0x6bc4ea45b38a86) (w 0x20b42cf88368b9f 0x253c3608abb1052 0xaac409459f8a86 0x23dc0c581af06e6)))))) (q (q (q (q (q (w 0xe4482d853910be 0x185e2a1894f0d9a 0x2142337d10f13b9 0x167c33786178c2e) (w 0x1a743608abb0b66 0x187c71e894f0d36 0x16742a1850d07f2 0x180c41143f9817a)) (q (w 0x2f62286c59d07f2 0x2dc47fc839b0e3a 0x1c476f8539109e 0x21042868851108e) (w 0xa0c33f450d817a 0x392465f911b0c9e 0x10022cfceef10b2 0x20941e488f70b9e))) (q (q (w 0x167c30b882d106e 0x2aec1c8905b0936 0x1a7436086cd1596 0x143430f8e3d129e) (w 0x150c05e83f90c06 0x21c205ec59d0e02 0x43a442d43f9a106 0xfe41be81b110ce)) (q (w 0x8412b841f025e 0x150c38080bd12a2 0x17a488c42578b3a 0x1d721bec61f075a) (w 0x21746b590f12226 0x3924415841f025e 0x95c77786032286 0x2f4255837d0a86)))) (q (q (q (w 0x95e277859d0e02 0x14360c581ab112d 0x43c488990d91a6d 0xa4474d885904f2) (w 0x1c044a884ab0a1a 0x6d423142798a86 0x6bc41f44638316 0x4bc1b982ab087a)) (q (w 0x9e42318291083e 0x150c38089510316 0xa462a1894284f3 0x209420fd0f12245) (w 0x10f63808543174a 0x10f420f8e9b107d 0x95c13c86030522 0x12ac4a8818b06fa))) (q (q (w 0x16742a18701017a 0x171c42940bd89de 0x2f412bc851108e 0x1b2c152849084f3) (w 0x2b4404981a703ee 0x46c57c41a7a076 0x107e6c787ac86fb 0x18245808b530b75)) (q (w 0x161431c8cfd0c16 0x118e08c8dc2887b 0x123c1b980cb0451 0x1e445fa87c704aa) (w 0x2c0c70f8433200e 0x32e31c82ad17ce 0x123a248c3911721 0x1e4481487c720a2))))) (q (q (q (q (w 0x19a430586090f72 0x1824236450d8cca 0x21fc31c8f1d19fa 0x167e3828a6a88db) (w 0x16ce27788a51072 0x13bc4508a6b1069 0x180e2a180928b9f 0xdf6415837d1109)) (q (w 0x29ac5ba81b91db9 0x173c4dd837d0c06 0x150c2778af901f6 0x197c442437d8b66) (w 0x33f43048fff1786 0xdf4382882b1142 0xdf61fa91250b66 0x214c427843d1081))) (q (q (w 0x9e42ce884106fa 0x3c740d3437d817a 0x214c2a188410c72 0x69e05e859d06fa) (w 0x1c14452846d1141 0x167442080bd034e 0x13c20841a786fa 0x2f4429443d8836)) (q (w 0x18e45f3850c88db 0xdf41fa802110fe 0x69c23682ad04f2 0x69c23680cb1082) (w 0x9e41fa80210da6 0x86c04941a79082 0x18e417c82f50d1a 0x3ec1d687a50426)))) (q (q (q (w 0x24e42985431c06 0x24c109c7051089 0x1b4c06588528127 0x24c2c683f50042) (w 0x2f4420859d034e 0x3d42049c85104f2 0x30d41e882771df6 0x2c045748be71306)) (q (w 0x345205ec5850c72 0x1a9434b8b8506ee 0x69e87288448197 0x84849854306f1) (w 0x167404981a71056 0x13bc2cf8844834f 0x2f210dc1a70b3a 0x20e441a821910fe))) (q (q (w 0xe9c3d240bd924e 0x2f44148e130672 0x20ac38286391ff6 0x69c10d88351072) (w 0x2f6049859d0a86 0x16742a183790125 0x69e42280212126 0x86e4298fd3108d)) (q (w 0x86c46f85c71161 0x8640fd88528437 0x219c0d8910083f7 0x7ec46f86391e3a) (w 0x86c2ce85430e0a 0x21140d380bd0126 0x69e0fa8b30817b 0x7ee4358fd310bd))))))) (q (q (q (q (q (q (w 0x16141e48e6f1585 0x36d46968ba68437 0x217c6928b7084f3 0xd3c433897704f2) (w 0x2e921bcc4ef068a 0x217a1bec2db0316 0x11b616d81ab1f52 0x8344d883df12e5)) (q (w 0x12ac6da8ba704f2 0x13bc1be846d0bee 0x1c042a180bd0126 0x2f4049837905b6) (w 0xb6c0d587010a86 0x552106c59d1046 0xb6e58f8279937a 0x5621bcccf910a5))) (q (q (w 0x6ac8508b1f1c1a 0x423c71c41fb83f6 0x3dec0ab8113001e 0x841bc81fb012e) (w 0x20a20fdc84f0a86 0x10747a88f1b03a2 0x8641a28349069a 0x2ba45f383d11306)) (q (w 0x18e42c28b0110fe 0x3f6c1548b0286f3 0x2ba45f383d11ea2 0xd2431c8b0110fe) (w 0xde441c437d869a 0x24c10681fb106a 0x2c520fdc59d017a 0x248437983d10d12)))) (q (q (q (w 0x8361a6834915d2 0x16dc27c8ba309e5 0x32240958a1686f3 0x26744d986451eea) (w 0x26747f286f90e3a 0x13047ba9056883b 0x316a236c4f5121a 0x4fc2cd8c77086e)) (q (w 0x1a44814913903a2 0x11b409584f10e4e 0x1bc41bc85bd07a2 0xd341a48585041a) (w 0x408181fe841b 0x107432c81ff841a 0x32247e5420d8da6 0x86e76f8ac30436))) (q (q (w 0x33021bcc98d1725 0xf2410d846d80ce 0x26c41bc8b0a8437 0x17dc14884ab1b6a) (w 0xde2148c7010a86 0x86c14888871dde 0x150c3808219068a 0x13c67d488868523)) (q (w 0x3ea442f8cbf06f1 0x150c38084f11dde 0x3a6c10c820d0522 0x24c0fd80bd0b3a) (w 0x18dc14c90ea86f3 0x25440c586f906e2 0x864106829106f2 0x24c2ce87010a86))))) (q (q (q (q (w 0x213c05e81fb1d36 0x4c41e884f8841b 0xde62608ef48523 0x13c61e48edf1f99) (w 0x1b4c20e837d03fd 0x4543f941ff8432 0x22d45da8977001e 0x86c1be88d91126)) (q (w 0x86e10c8021068a 0xf442868c731f91 0x3f4c5f38ae91942 0x214c31c887f1602) (w 0x86401081ff0436 0x4c41e88ac683ff 0x24c0ff884e8437 0x2f60fd820d017a))) (q (q (w 0x1c042a18e27129d 0x24c05e859d1e92 0x29c205ec8510127 0xb405e41fb86ae) (w 0x16745e180218042 0x1bb45ea8306805b 0x1fcc44689da83ff 0xe7470741ff83fe)) (q (w 0x1c0472488450a86 0x836010859d0a86 0x3bbc1068c471089 0x842ce85430e02) (w 0xdf60168822841b 0x3a6c1cecb2f107d 0xb9405e8e4906fa 0x16742a18701041a)))) (q (q (q (w 0x1984010420d8042 0x216220ec59d0a86 0xb941ce450d965e 0x208c7b88e49073b) (w 0x1c0410680fb083a 0xb40108543017a 0x41bc422420d8b3a 0x10762ce80210a86)) (q (w 0x167e793818f1505 0x3a6c41f8b2f13b5 0x2a5c11445b385ca 0x70442385cf80e2) (w 0xdf442085b30612 0x10741068021017a 0xa0413d82008b67 0x28e4393872b0ee2))) (q (q (w 0x214c156845b192a 0x1c40a4812b109e 0x208c42088472092 0x83420e85b301f6) (w 0x80601680bd0b62 0x1a8426383a703fd 0x34f434b869d0d4a 0x308a0ffc5431706)) (q (w 0x2dec4dc420d8e02 0x83407d814d00b2 0x1c044a8818b06fa 0x8040108543017a) (w 0x4264404420d8b3a 0x1ac140c9b9107e 0xdf607d8f71029a 0x21041be81990501)))))) (q (q (q (q (q (w 0x208c0ff80fb1ee2 0xb401080bd041a 0xb620e859d0402 0xb401090f70179) (w 0x1bb42d28306805b 0x2f441098dc883ff 0xb42ce80210a86 0x18b44bf824c8403)) (q (w 0x1a4c36786cd0c56 0x162419c8e0f0dde 0x45408e8213108a 0x167401085430402) (w 0x276a100c0bd005a 0x416c0ff800f07d6 0x1a9426484c70772 0x248c69e86970d3a))) (q (q (w 0x7fe2a185890236 0x174c30f90ed0fc1 0x208a106c589129e 0xb42ce802103fe) (w 0x167c1ce4213817a 0x83442082130503 0x276c05e802d0a86 0x8362ce82010042)) (q (w 0x209c74d82e50a19 0xdf659788248427 0x1c0410982811045 0x840ff89db041a) (w 0x2f4016859d0402 0x2a54607800e841b 0x93442c86cf06c2 0x84c74d86b105ca)))) (q (q (q (w 0x2f40168589104e 0xdf40998e948427 0x9bc8a8876b0e3e 0x16845ed41338b62) (w 0x93436786ed0c0a 0x1a403081f50266 0x1ac417282290446 0x2f42c48839055a)) (q (w 0x84c0e085431c7a 0x8401681e903d6 0x7a40f582130b9e 0x83471e83090382) (w 0x80401081ff0a86 0x4ce05e802d0b3a 0x1ac40ffc2e50621 0x26e4106c2150403))) (q (q (w 0x211c05e80210266 0x240414482368267 0x3c103824d1676 0x81e34c82e905ce) (w 0xb40998e670041 0x1b8435886a68427 0x1e640f182070b52 0x138486e85890bb2)) (q (w 0x1764705914b0426 0x2f401681330042 0x3a041f284108267 0x2ddc6eb8115001e) (w 0x840f5859d0a86 0x175c2d380b70c5a 0x16240998ff1075a 0x2154010c0bd005a))))) (q (q (q (q (w 0x17fa05bce55005b 0x2de05b85fd1aae 0x339a05ec6ad1639 0x11140164133833a) (w 0x84e0cf8d20840f 0xb437d8b25016d 0xa260cf88088503 0x2c2173c997185d)) (q (w 0xdf605b8345172e 0xdf44208a6f1385 0x564042827886fb 0x35fc866883f1ac6) (w 0x214c24382131012 0xb4140884d06fa 0x35544224213908e 0x84c05b802d0d52))) (q (q (w 0x27ba05bc02d088a 0x72c6cb4213872e 0xa067e1830a84f3 0x2d5a1bec08d207d) (w 0x131427e439d823a 0x10762668d4a87d7 0x1362270ccf5001d 0x391c6d6450d939e)) (q (w 0x128c32b8f4e8b3b 0x1b622cfc247084a 0x14ec2bc45a18c0a 0x118c27245a58aa2) (w 0x155c8a9446389da 0x173e79c883e8b67 0xfc22ffcee71a15 0x180e28085030ab6)))) (q (q (q (w 0x2e345868b4f16f9 0x198634a89d88c2f 0x102488583b1001d 0x12ca337c4ab1bfa) (w 0x1b1621384290fba 0x1b142558d9b2215 0xcfa367c53d0d9a 0x1a543758f230cde)) (q (w 0x5940b38e2f09fe 0x6c43668427133e 0x14f42bb84ab0af6 0x1b3e26386ce8cdf) (w 0x16146a746f1918a 0x238437388e7072e 0x12cc717894f0d5e 0x4494468866f116e))) (q (q (w 0x1b3421384290de2 0x14f42bd81af0aee 0x19c4795884a8cdf 0x1b9c21384290966) (w 0x442a338c6cd0a7a 0x19c4378c4ab1f26 0x2302338c6cd0a7a 0x20bc40a806d21c2)) (q (w 0x12cc36288ab1cbe 0x1bc423984270852 0x1b34337867102ea 0x15ec0d781ab0aee) (w 0x8442441758a7a 0x233a338d1250cdf 0x41c46d046c5a0fa 0x13fc20384091c5e)))))))) (q (q (q (q (q (q (q (w 0x1b1440b44079bfa 0x12ac8858407113a 0x6bc0c581750ce2 0x59c19f81650aee) (w 0x1b9c134857b0362 0x596366853d0dd6 0x1abc7e182970499 0x212c2148e2f09fe)) (q (w 0x59425986770cda 0x10a40b3817d02f6 0x6bc0ba8671084e 0x1bac13485770af6) (w 0x596366853d0dce 0x19c40b2899f1095 0x4494425416582ea 0x59c2658cb682cf))) (q (q (w 0x13fc00683f082eb 0x5a6375832302d2 0x10a40b486af1c5d 0x267c0b2853d0d9a) (w 0x5ee367884882d3 0x14f42bb857b036a 0x4bc484417d82ea 0x20bc40a88bb1156)) (q (w 0x227214bc6cf10c2 0x241a19fc89b0042 0x2e0c4458523066a 0x14f43668021098e) (w 0x20bc74d88ba880f 0x1b34375840710c2 0x5f414b81b9067e 0x15ec2bb818b02ca)))) (q (q (q (w 0x5a60ba81690a7a 0x2e0c6d681430a45 0x5a41778849098e 0x5d429e86cd02fa) (w 0x148c19189068287 0x14f436684c71706 0x5a469d88c482d3 0x14f436681430dd6)) (q (w 0x5ea0a1c17502ca 0x15dc0a18175095a 0x338c20141438a7a 0x108c0948c0082cb) (w 0xec0338ff482d3 0x5d60a3814d05ea 0x14da0bdc66f1095 0x202a0bec68f05c2))) (q (q (w 0x204214bc199031e 0x101e14b885d031a 0x50a256c0550629 0x1bba0a1c7050a9e) (w 0x1baa291c6270676 0x449444540cb8196 0x50c42545379112 0x205403688aa8287)) (q (w 0x44946a288548a7b 0x50e0a186710286 0xe22336cbbf1679 0x321419c81e90e6a) (w 0x81e10388488cdf 0x436c16c8a1b0615 0x1c140f48735070e 0x1b165e08c850672))))) (q (q (q (q (w 0x22ec2c7cf570b1d 0x19b483785430ade 0x19b610387050d8a 0x22fc444806b1515) (w 0x1b3e417881510ea 0x3e846d28c971a09 0xcec0fa82170d9e 0x1acc3b28311048e)) (q (w 0x34005866d0e0a 0x2f04103884b05da 0x1bae1ed84fc8d9f 0x13147d2811f1705) (w 0x1b3c424884b0de3 0x582336c66d040e 0x9c411441618aa6 0x1b3e0e580711516))) (q (q (w 0x1bbc5c8833b1535 0x12841d4862b089e 0x154c4eb444f8e0a 0x32dc2a98e108e67) (w 0x62c0a64741898a 0x50c3a0884a8e8f 0x19b442487418e0a 0x81c3a0466d840e)) (q (w 0x81e103884a8e83 0xce40698edb1c25 0x3b6c215474b8e0a 0x3d5c187855306ee) (w 0x1d2c5df86f105da 0x1d0410386b31f42 0x81e33681430e0a 0x19b61728ae30ec9)))) (q (q (q (w 0x19b2103c2071091 0xd5c0b6466d8d66 0xbb4266830f01f2 0x18bc37746f18d66) (w 0x18be28285010ade 0x140c7e185530a01 0x2efc35981430c5e 0x1640a6462f8e0a)) (q (w 0x10ac28285fb047a 0x7742a2862d1f0a 0x1a745dc80cb0dd2 0xc441bb837b0c5e) (w 0x1acc725830f0eca 0x299c5df818b1a56 0x50c38285730de2 0xddc4c68b848197))) (q (q (w 0x15cc2b885008ae7 0x1acc065869f0d4a 0x10aa065c705177e 0x32a2fdc45d0882) (w 0x81c267866d0142 0x18b681c86f48197 0x208a317c4670cfd 0x81c892884b0196)) (q (w 0x19b60b382068197 0x2862375c5530dd5 0x1c144b046f18a4a 0x25047ab84e08e83) (w 0x1d2e2a9849507b6 0x19b410384cf0b1d 0x28ec7bf8a2a8b1f 0x1d5e420884f14ce)))))) (q (q (q (q (q (w 0x431c4138f7f1069 0x154c2c787571052 0x149433680cb040e 0x163e0a185450856) (w 0x209c41a89bb1051 0x41bc863905e8eaf 0x213c06582070b1e 0x21cc7f7887a8eb7)) (q (w 0x431c3ab875b10de 0x32c2c7906f040e 0x1d5e7b188088b1f 0x22542e8475b828e) (w 0x370c283475d8b12 0xbe41c881c1006a 0x2b43ae860117ae 0x27c12f83330676))) (q (q (w 0x15f424e846108ba 0x1d04359870502c2 0x1b1486384cf0142 0x109410380cb0b1e) (w 0x13fa04fc66d0aa6 0x2572050c55308ba 0x2b641c8b751702 0x2b430f892f1c79)) (q (w 0x2b63828827106e 0x53453689d510e5 0x62c05080ad02c3 0x2e0436a40a18372) (w 0x209c41688071072 0x6e4050910702c2 0x19b43a0809f0316 0x32c2c786c5218e)))) (q (q (q (w 0x704248409f840e 0x10ac31582f917ae 0x50c382809f218e 0x81c065858f0d8a) (w 0x32c2c786c51086 0x163c3628842813f 0xd4c6cc40a18196 0x431c292850c815b)) (q (w 0x32c2c786c5013e 0x113a04fc0a1040e 0x14947ee40a18a8a 0x58621587330dd6) (w 0x1c1436290c70142 0x19b435980cb0286 0x299a050c207013e 0x203a12fc0fb18fa))) (q (q (w 0xcce750881b1376 0xf041f08c7b10f9 0x104c34e8de6889f 0x1c9c3b8844f0a06) (w 0x16402d80630252 0xfe4406814d028e 0x1284837833310f6 0x28412f81610a8a)) (q (w 0x1c141b3818b0372 0x27c35980cb0286 0x349a050c2070cda 0x1ac7c540cb8aa6) (w 0x32e065842a82c3 0x50c38280a11612 0x27e411866d013e 0x6dc38290f3081d))))) (q (q (q (q (w 0x30540ad40a1813e 0xabc0adc57f08ca 0x233c40b84951e86 0x81e43b842b1116) (w 0x81a065c1b70195 0x56a103cb09224a 0x22fc5bc84950396 0x2f04103842b10ea)) (q (w 0x2c2406585370f8a 0x28459e85430286 0x2efc04f81b70e0a 0x2e5404f81b70e0a) (w 0x6dc0a187051612 0x43cc5a240a1813e 0x1c1475f85810966 0x2f043e280a1036e))) (q (q (w 0x19bc83d40cb813e 0x27c0db8705177e 0x150c5df8bc11a82 0x27c0db80a10196) (w 0xabc334409f8e0a 0x1a4c5f640a18c72 0x140c28c855c8197 0x18fc37c414389fe)) (q (w 0x52c009814682b7 0x97e0ce849e840f 0xb62157c35d1265 0x376216cc2490496) (w 0x26e427343338d4a 0x103e294842287f3 0x52c01e803f0b79 0xbb407c444f9912)))) (q (q (q (w 0x13f2248c4cd01f3 0x227224ac6990d4a 0x128619f849d8032 0x1872259c48b0da9) (w 0x2faa27ec77f0fe2 0x1c1c4b145198906 0x15161758ce08a6f 0x3a2c7c30f071a)) (q (w 0x1c244b1466d95f6 0x53407d89f08cdf 0x1a242d085ae8d8b 0x168617c82f50382) (w 0x1c1689280211179 0xb9418b902f0e69 0x293c4a34317993a 0x9e43458fe08e83))) (q (q (w 0x1dbe30f8d8284f3 0x3da2039c43500e5 0x357c281478f8872 0x1314359879598ca) (w 0x18ae31585ac8f33 0x13623d2c1012085 0x1f1608087c3897a 0x13fc0c284690305)) (q (w 0x1f2622e83f0830b 0xaca3e8cb650949 0x41c13c47d398a6 0x16ec68385b884f3) (w 0x1f862978a468fbb 0x15ea406c1b1161d 0x12fc89e480f8a76 0x41c07e85350e4e))))))) (q (q (q (q (q (q (w 0x522414c7d90206 0xd7418a4859807a 0x414393485b8d66 0x1c47c6486f81fe) (w 0x21ce0c88cde90e3 0x313a43dc0fb1641 0xb945ab487d872e 0x221631f893690ff)) (q (w 0x3e62444c6b316d5 0x13a2445c70d0962 0x3f438f488d8232 0x376477284e8911f) (w 0x224e5468bbc9123 0x135a44ac19f1555 0x17c2784897925a 0x14c42b644f180ce))) (q (q (w 0x3b2246fc47f11a3 0x239e123825904ca 0x247247bc1b11a51 0xeb46e149018066) (w 0x1ab43848d84920f 0x247631085a6921f 0x38ba483c9071b95 0xbc27449218ab2)) (q (w 0x24b626289278066 0x13fa497c9f70ec9 0x52a499c46708d6 0x2b6249dc05f0086) (w 0x24024a0c6af07ce 0x14ec27349439a36 0x1acc18b4947898a 0x25362a08ea6862f)))) (q (q (q (w 0x24124a7c25306e5 0x132467d495d8b12 0x25ce21783a492cf 0x3f1a4bac5e70d7d) (w 0x153c717497d88ee 0x126c383857692ff 0x26062ac905a8aef 0x1942446c3af1119)) (q (w 0x166c34881cd0982 0x132408a84e68ca3 0x264612882f8931b 0x267e01780f3001d) (w 0x3aca4d8c1931bb5 0x126c68c49b38c52 0xa5406249b78af6 0x270e31f8e8c852b))) (q (q (w 0x27563d88ef90f21 0x2a9c2ac8c5d0a05 0x47a2acc4c51bde 0x153c73c49d78012) (w 0x15f22a7c57b0b02 0x7d43e8457d9d32 0x253468c47d18b7e 0x10122a7c54f1622)) (q (w 0xb5c81549d980ce 0x27861f68ed093bb 0x198a2a2c545070d 0x1ab45fd49ef890e) (w 0x1f764ea87dc93e7 0x1482152c2a50cd5 0x2e1486d432b8656 0x146c35345218582))))) (q (q (q (q (w 0x428a4fbc0f30a02 0x1acc28349ff8c42 0xa5623782949417 0x11be033805f0e45) (w 0x36ea507c7a7026d 0x2e1485342b18562 0x1c0c2904a198e06 0x288e0c8856a8a43)) (q (w 0x16242eb828f0b99 0x194c32a86af07c2 0x28962128e528ca7 0x1bda515cd790f41) (w 0x11541ff426184c2 0xf62517c4750de6 0xf661ff8405007e 0x370251ac4750ac9))) (q (q (w 0xbb41884a3b87da 0x9047574a478d66 0x1c3481a4a498d86 0x40f437a42d785ae) (w 0x298e386894c8deb 0x24224ebc00d13ad 0xa4c32a49098336 0x31cc2278a168cab)) (q (w 0x40c4474a178b0a 0x17fe22885fe911f 0xa1618f825b0509 0x3734281840d1a91) (w 0x12fc2608eba94cf 0x281c3448a0094d7 0x29c6819831494db 0x140427f86a50782)))) (q (q (q (w 0x29e600b83a094e7 0x2a0e094812d1d49 0x4a6094812d0e45 0x2a2e1a583470e49) (w 0xf9635883e503b1 0x28da546cdb90855 0x16240f485a904d2 0x16240f489ab0bae)) (q (w 0x2bd414983149357 0x2612149c6b10422 0x2a6607a8b61063e 0x2a64353832916c1) (w 0x2a6617285890d62 0x9a418381151355 0x84412681e90b52 0x2a6400582e50b12))) (q (q (w 0x2d5a005c6b103fe 0x7fe0f583b11482 0x1ac410a8aed1209 0x2c00782e50b12) (w 0x7fe172858903fe 0x131c82d891d0855 0x171418a83290d4e 0x32c46be824d05ca)) (q (w 0x192c35881ff0b12 0x171610a90708653 0x171448eca81001d 0xca42e685c5842a) (w 0x1ac40ff85890016 0x3c0f5891c8653 0x16242e285c8923b 0x171635881ff0016)))))) (q (q (q (q (q (w 0x854482829315dd 0x2c1728589123a 0x171419485c503fe 0x1ac41f681d88017) (w 0x2c2e9885283b3 0xa4e26589fc83ff 0x7ac21583b70c55 0xede523800e8653)) (q (w 0x80600585c10401 0x21542e2c0191095 0x7a419e83068c57 0x9345ac875c860f) (w 0xb944b28a5d064a 0x1ac454a81150402 0x151c376475d8b12 0x2c2ea88548a8f))) (q (q (w 0x1cd45278a3e923b 0x27f60c7883e9357 0x834007811d10fd 0x2d6c4d5420d8eba) (w 0x12423aec6b116c2 0x1ac442584cd0656 0xcae2c4801905ca 0x3ddc43fcb51001d)) (q (w 0x28e44114a3f85ca 0xdac1a28e3f03ea 0xc52520c2ad05ca 0x18aa32ac5d10caa) (w 0x17541958a3f1482 0x2a195c1ff0016 0x2102195c32b100a 0xcac005862b8bb2)))) (q (q (q (w 0x1742195c20d1092 0x1ac451c81f52116 0x211c41182ad05ca 0x28fe0888a3e900b) (w 0x175c2c488051081 0x2c2ec81ff0402 0x21120ffc32b147e 0x175442a81ff0eba)) (q (w 0x449441841ff8016 0x59c424432b905e 0x21d489288768bb3 0x28fe2e28848900b) (w 0x804106891d15c2 0x3c10a86549483 0x247451f82930652 0x2c2e98201041a))) (q (q (w 0x1ac42c482e503fe 0x154c27f42159482 0x83451f82150653 0x439a32ac91d0402) (w 0x24cc2e882110a92 0x109432a87170196 0x247451f8293042a 0x1754100820d0eba)) (q (w 0xb940ff800b0ba6 0x13a2005c6b10b12 0x26220ffc4c713ae 0x6ac2d2420185d6) (w 0x856251841a841b 0x1b74139843312bd 0x277c5f4837306da 0x15ac2948f2c8527))))) (q (q (q (q (w 0x12a22d2cf290ace 0xe6c1ff45d392fe 0x1ee422d84530c32 0x27ec2198eac8737) (w 0x42dc391407380e6 0x13044af839b08a6 0x24dc27c84f3097e 0x1df43bf87790fe2)) (q (w 0x23d413f89368737 0x24e2d880928bab 0x452232ac55518c9 0xd6c4d546dd8a82) (w 0x247638190a68ebb 0x35c24d5c7031b39 0x1c3430b49df9c0a 0x225e1cb88968c2f))) (q (q (w 0x4272520c0fd2269 0x10c479b4a818e06 0x2a666e68fbe8863 0x12ca278c07109e1) (w 0xa1c06244b38432 0x8d2062c0e301b6 0x6dc6d4428785a6 0xea44ff4a9b8e1a)) (q (w 0x2a6c289895093ff 0x1ea43484aa3836e 0x221e00588868f53 0x1ae222cc6ab08b1) (w 0xc32555c5f50e12 0x127444d4ab58e6a 0xc2255fc8a7093b 0x1c046d24acb822e)))) (q (q (q (w 0x2b662f38de295af 0x2b8e89280211181 0x215a229c453126d 0x21d2049c8490126) (w 0x16fa43ac8830042 0x1002441c27704fe 0x203a4b9c40312e6 0x14ec6cd480f8aa2)) (q (w 0x23c75c4ae9898e 0x2bde0f2823c95eb 0x1caa50dcb871435 0x1cdc5fa4af98392) (w 0x2c2e7408cf49613 0xb9408b81111c39 0x12ec25e8230961b 0x26d2587c4dd09b2))) (q (q (w 0x1c544b04b1185ca 0x14ac2998c42962b 0x8861058220963b 0x1f5e0a387d70299) (w 0x18d2468cbe111a1 0x271a226c26b089a 0x6cc4e24b218c2a 0x2c963c68bc6938b)) (q (w 0x3bcc3eb87ad14f1 0x16ea53cc88118be 0x30da31ec63d03ee 0x269c2024b27831a) (w 0xf0c62b49a7872a 0x2cae0478cf09653 0x1a846e180251395 0x1aa42ed8f149663))))))))) (q (q (q (q (q (q (q (q (w 0x2d064a789c6967b 0x2d1638681b112a1 0x52a194c3e70651 0x2934237814d1806) (w 0x337466d8c110846 0xa4c2b64b4d9816 0x2d3e1038ee08527 0x14c42b284330dad)) (q (w 0x4bc1bc8b4e96a7 0x2d325a7c1911236 0x3d9c65b4b4d8322 0x2bde0478af696af) (w 0x2d22152c60f0549 0x1b47c5426b84d6 0x2d6630686d89693 0x198c33482530fa5))) (q (q (w 0x2d962348fde8fa7 0x2d9e17481110605 0xce42908aeb19c1 0x256c5ee4b6b85a6) (w 0x2666380899896db 0x17c449885fb082d 0x24c652788428bf7 0x28c25bac4ab1cd1)) (q (w 0x8442b4a31886a 0x2de62928df896ef 0x166c2cc843714f1 0x2dee39c8c1a8b37) (w 0x22fa5bec6c904c1 0x2e0e0108b818032 0x2d524d1c7011345 0x28ec0074b878d2e)))) (q (q (q (w 0x25664ac8ad0971b 0x30e25c8c2e51c99 0x214a5c9c8530316 0x35ca5cac8471a3e) (w 0x2dac1c74ba39ace 0xe444f64ba78672 0x59e0b388569757 0x28e34180a30cf5)) (q (w 0xbf25d7c4371a11 0x104217ece2107c2 0x36bc55c4bb187be 0xfc5a78f1e9767) (w 0x11462b58f2908a2 0x52c10384f906f2 0x114448d4b4f8f7a 0x644103814b0f7a))) (q (q (w 0x388426687e2840f 0x399458f800f05da 0x156c50544519c72 0x2ede1708f9a8fc7) (w 0x2ee602a804d0825 0x2bdc5958af50c69 0x27c16985f71b4e 0x24ba57ac4ab0e1a)) (q (w 0x1acc64e830b1436 0xc841874a1b8e6a 0x151418743218686 0x27c3868a1a8687) (w 0xc3c17283208a8b 0xf8467a4321813e 0xfac2a64af78bba 0x109421485530e66))))) (q (q (q (q (w 0x11c21f5c6571352 0x10aa238c3db0aa6 0x19fc314847112fe 0x1cd41ad80c107d6) (w 0x2cb41a181b906f6 0x1c3440686b30012 0x3062558af7013e 0xdd413483eb0cfd)) (q (w 0x1c3404f873506b6 0x163a1bac6b30956 0x91c1f543818702 0x12ac04f867f0642) (w 0x1512190c70d0d66 0xe0419043eb84d2 0xfac359870d06ea 0x12ac57b86b30686))) (q (q (w 0xdd406043218e1a 0x3062558af70642 0x28fa190c0191091 0x2d142af43758182) (w 0xdd41c0c6dd0a82 0x3043868425084e 0x8c2ee8e3486eb 0x14ec7be84ed07e6)) (q (w 0xebc00484ab0856 0xf761ee904487d7 0x21b21bdc37b1b45 0x11c63ad812f13f6) (w 0x20f22a2c9fb11a5 0x3ec2a2847113f6 0x113431a8265006a 0x19fc5a3840d0c0a)))) (q (q (q (w 0x6e4292837b0d02 0x2a6c2bf8db50362 0x12ac3868d2d08ce 0xf7457a809f0012) (w 0x52a01ac3af07d6 0x16441f812f0eae 0x23447b884b1046 0xfac01a80890826)) (q (w 0xd6255870d075e 0x2262bf85130b01 0x3d0c1eec1071439 0xd451f43eb9176) (w 0xd642980c106ea 0x210a060cb8b1085 0x245442b4375a15a 0x2544226c525081b))) (q (q (w 0x2102238c70d013e 0x42d4404812f02c2 0xc2a2a2c5f702c3 0x6e40b0454d809a) (w 0x5b407c455f8ac2 0x18d40418249001e 0xeb426f841909c6 0x11ac73984671b6a)) (q (w 0xb4c87590cf166a 0x27c2b085450abe 0x6c421584ab0e1a 0x3e651f84710372) (w 0xb6a238c1b71045 0x245441e82db9c72 0x27c23889510a4a 0x3e651f80f90e1a)))))) (q (q (q (q (q (w 0x99432b820b050d 0x43ac8678635048e 0x1c3404f82d30bee 0x15840b08822850f) (w 0x10a457482870112 0x1c34551853b1116 0x212c51f80f90956 0x317201ac03510a6)) (q (w 0x2263598ae112fe 0x3e64bf85050855 0xd601a81618d66 0xd6c6708629229d) (w 0xa1e21283570e6a 0x26cc31485dd229d 0x27c50d8247059a 0x11c621284ab0e1a))) (q (q (w 0x109c2388381147d 0x214c3868035084a 0x12ec6534035908e 0x210a1c0c4dd1462) (w 0xce45b6447199ae 0xbe226fc70301a6 0x20222a2c9c704aa 0x261460c80fb20d2)) (q (w 0x32522afc35d15d6 0x2c943c4819b056e 0x3fac32887b914f2 0x214463185850522) (w 0x293c36c8b5f0c2a 0x23d41bc85d50abe 0xd9c4258841109e 0x14bc29886c305ca)))) (q (q (q (w 0x2ffc1ae89150a52 0x434c3a0455f9086 0x163e4bc88491372 0x1e743f78a4906a9) (w 0x23d42ea8feb0f72 0x157c2c6800b10a2 0x14a429886c306ce 0x2454297858f02e2)) (q (w 0x6445a7455f9086 0x32e41fc458f825e 0x240400743f9898a 0x26e41828615931a) (w 0x293a31ac52505ca 0x297418187351aa2 0x44ec103465185ca 0x194407d812f0322))) (q (q (w 0x21241fc884b0c6a 0x1494297855f107e 0x215c4218847122a 0x79e0f38aca840f) (w 0x55c04b89df1091 0x159c292852f1292 0x210c41189c5032a 0x14bc4018aa487f3)) (q (w 0xfe448a81a90a4a 0x81c42b88471046 0xa1a103c035109a 0xa1e25189b30bba) (w 0x12bc209807d001d 0x39744b281bb1c3a 0x7bc31382871eb6 0xe1c65a84e30da2))))) (q (q (q (q (w 0x2dac26f8a5b123a 0xce46428c7d174e 0xb94103870301a6 0x211c01a88531086) (w 0x34e49381f080fb 0x7be1d7802909d1 0x11ac55385671191 0x2ac257867f0cae)) (q (w 0x1774069826d03de 0x338439a828706b6 0x62c34e869306ae 0xd6c50c8d470b56) (w 0x14941ab8ce1050e 0x1bbc01086e90d9a 0x2ae38187350c4e 0x34e2ae8497227d))) (q (q (w 0x338414380ab1eb5 0x1c0c39a862706ae 0x44946fc88608157 0x2aa0f7c32b07d6) (w 0x211c03e82ef006a 0x25c0dd40ab90a6 0x2a0405184af0442 0x189c05585f7177e)) (q (w 0x211c01a873519c2 0xd741ab88530e06 0x28e1ad8b8506b6 0x2ae4138fc51069) (w 0x6ee42985251355 0x28c0f8c6b30685 0x3082103c8530e06 0x2b8c46642219e52)))) (q (q (q (w 0x218c6fc883084db 0x6ee0dd81ef0042 0x6ec0f7c7051191 0x25a403e8035040e) (w 0x211c48e87030146 0x10dc7ca41bb90a6 0x27b47698c7720d2 0x232c7a18831102e)) (q (w 0x29042cd420790ee 0x20542c281cb0336 0x44945c18875105e 0x9b40f782070042) (w 0x1acc2ac42078da6 0x330c0f88206850f 0x25a403e80350376 0x211c48e87030146))) (q (q (w 0x341bd41bb90a6 0x7ec4d5851702d6 0xe1c1a18ce10d26 0x28c4b481bb1a8e) (w 0x1e820b5c8530e06 0x6ee3818387059a 0x5aa0f8c93909b1 0x5ae42980a30376)) (q (w 0x32c410886a30629 0x20da0ddc5dd0d62 0xb041c340ab8156 0x214c38180a302d6) (w 0x10dc7698c5e82d7 0xb84083859910a2 0x2ef43f582f90d1a 0x7ee42788410396))))))) (q (q (q (q (q (q (w 0x8440588a9d0245 0x4f40fd85dd0c9a 0x31da0fdcb8505de 0x2012103c8cb1e86) (w 0x845c18c770396 0xfda103c26d040e 0xb74176800f011a 0x1acc2c586e10d4e)) (q (w 0xc3c2898f60859b 0x34d416680d381a6 0x81c3598b571ece 0x1c0c05590b91a8e) (w 0x2ae5c281bb0582 0x1c0c85c80d316ad 0x7ba069c6b30582 0xa3c18541bb9946))) (q (q (w 0x351c069818b0376 0x7ec05586051046 0x28c3818847006a 0x214c0b58b850582) (w 0x19c442540ab80fa 0x187c8938a2681a7 0xbbc42380ab0bd2 0x5ac19d80a300fa)) (q (w 0x15cc5df40a390a6 0x214c381816b0146 0x2ae2988fce8147 0x5ae3bb879706a9) (w 0x12e446541bb91ea 0x7ee297821309b2 0x532103c1031fcd 0x1c40ce82c1820e)))) (q (q (q (w 0xbd407e872e859b 0xce634486d88657 0xd0e31885490dd9 0x33321abc9410855) (w 0x2ae21bdc4c5137a 0x28ec1bd8e4f0232 0xdee2628ba11646 0x21fa1f5c77b1081)) (q (w 0xfde17281170222 0x2c8c1fccc3b109d 0xce619c82f489bf 0x138e2aa85d30af1) (w 0x17622a4cbc5109d 0x111426f88571a56 0x26ba26fc4df10ae 0x149444945598396))) (q (q (w 0x137c42945598ab2 0x157e1ad8b5e89bf 0x15ce5c682ed1635 0xc2c3528a5f0a05) (w 0x16ae3548b9f0b37 0x1aa456f8a5f148d 0x2e347a0800e8ba7 0x289418f83428c4f)) (q (w 0xdfc1b28ad50e2a 0x1a942658961061e 0x297c28180cb09fe 0x189c58f86a90422) (w 0x3dcc37642118ba6 0x157456a85130c62 0xdfc1b28715144a 0x1a7c17583e712c2))))) (q (q (q (q (w 0xc446ac830b1f4e 0x189c58f82111622 0x137c354837b0ba6 0x274a108cb2302e2) (w 0x20f480f882b055a 0x15ca18fc8350426 0x2e6c6ef8dcd0b3a 0x21221a1c6a9098a)) (q (w 0x8444168343063e 0xfac42984df1646 0xa9a108cba102e2 0xc7e354882307ee) (w 0x6a442f8b9310d9 0x1bc86643f79aaa 0x219c15681cb0452 0x297c27f422990ba))) (q (q (w 0x5fc2d5459d9f4e 0x8a442f459d8b3a 0x189c58f83f70b3a 0xdec2e98ba11092) (w 0xc7c42183eb0d52 0x84659188530422 0x13146d68dcd22a9 0x84610888228453)) (q (w 0x1aa44f9835d0b35 0x189c2668572863f 0xfde66f884686f7 0x84c43645738322) (w 0x2e84427857310be 0x15ce3548d55063e 0x231c2438aa50ac9 0x35541a185731156)))) (q (q (q (w 0x214c26f86a9063e 0xc7e5918ba10422 0x15ce0b883431091 0x15aa1a1c34310c1) (w 0x22aa2cdc48714ca 0x1af41bd859b0452 0x210a114cba10d52 0x8a458a437b89a6)) (q (w 0x1aa42b983431242 0x67486491048453 0x13bc45088b109a6 0x41c4dd4343827a) (w 0xd0c26988430ae7 0x13bc42984df0452 0xfac5918ba10422 0x157c5274211863e))) (q (q (w 0x2ef2114c2e515b6 0x23e40b3431f85be 0x2dc5e288568687 0x211c1a188491096) (w 0x2c8c3bd88530422 0x21045d08b23109e 0x2c5c5cb43438ef6 0x2de5d080b710ae)) (q (w 0x8a46b9811510fd 0x2cf4372861487d7 0x2d445c8914512c6 0xfac17284d31062) (w 0x2de42082e5016e 0x212c4b191330e29 0x7ec42b43eb816e 0x215a0fdc849224a)))))) (q (q (q (q (q (w 0x22ac25c9125160e 0x215c758884889a7 0x134c2f08b990dfe 0x8a46b980fb03f6) (w 0xb9405b884b07d6 0x2c8c10883431086 0x2de42984df0ef6 0x21320fdc60713c9)) (q (w 0xe2a05bc0b709be 0xf0c1cd42119276 0xf9c091422994ee 0x1bec42b43438c96) (w 0x2de2ed80b68717 0x15921e1cd6d1085 0x281c80a43eb8a52 0x137e303887c89a7))) (q (q (w 0x210a2cecd69001d 0x12c0c045ab9766 0xd7c7828dbf001e 0x2d8a2e9c1a9163e) (w 0xc0c42145db9676 0x36c12e80ae8607 0x449444e40af81c2 0x2c4c40f40db9136)) (q (w 0x178631f8c0484bb 0x212230ac1070fc1 0x1e34567427984f2 0x49e09386d88c63) (w 0x18d64298cff10a1 0x232a325c857016e 0x22b2326c8670aaa 0x111469588ab224a)))) (q (q (q (w 0x192c37e892b0c96 0x2dc428444586de 0x30fc29887dc8c97 0x18e436185851fd6) (w 0x182c0e88c768ca3 0x13a434b86bc83a3 0x345a349c3ad0bda 0x41041f943af875e)) (q (w 0x7a419b83008d4f 0x1aa652d88428603 0x1b4603381030291 0x385a36ec3db1791) (w 0x3c041c445dd8bba 0x165426e4389871a 0x1b967b48c3e8dc3 0x19a21edc3db1c51))) (q (q (w 0x40a2374c6411852 0xeb423146fd9682 0x15de2a9857688c7 0x428a397c4a71345) (w 0x2e5c4214733a0b6 0xba617488428e83 0x9cc5fe910905e9 0x49a3abc36d06e6)) (q (w 0x2fbc334475b8d1e 0x30ec195477b8c82 0x1e263618a0705be 0x2c0a291c7030a45) (w 0x94485f478d84aa 0x1e764a783730db2 0x1f7651884810809 0x29ac3d480eb09ed))))) (q (q (q (q (w 0xfec1fe87231106 0x1dec30890271a5e 0x1b0c3208bef1b32 0x13de034806108b6) (w 0x116c27b8c05138d 0x42bc30387be89ef 0x1e6c07583550d22 0x1de41228727026a)) (q (w 0x13d41fd82a50efa 0x13cc47a85c70baa 0x18436184f7097e 0x76c42140eb80d2) (w 0x916182884283b7 0x210a182c3131085 0xcdc42143138662 0x46e08d88428663))) (q (q (w 0x47a184c3091085 0xbbc092411f85de 0x4460888842824b 0x210a08ac1151085) (w 0x4744214117822e 0x7860f08842823b 0x210a172c2e51085 0xcd442142fb85f6)) (q (w 0x78e0f18842866b 0x210a0f4c1e91085 0xbbc0f641eb83d6 0x7ce17781f283db) (w 0x210a17fc2ff1085 0x248c4214337867a 0x13d651b8842867b 0x210a27bc9f11085)))) (q (q (q (w 0x2cfc42147a993ce 0x200e5a188428fd7 0x210a402ca5d1085 0x276c421480d955a) (w 0x209e5aa8842903f 0x210a418cb5b1085 0x3274421487595fe 0x21fe642884290fb)) (q (w 0x210a445c9851085 0x245c42145cb8b96 0x23e64dc884291ef 0x210a480ce051085) (w 0x25bc42149179b5e 0x248e6cf8842923b 0x210a493ce071085 0x388c42149139226))) (q (q (w 0x1cb639688429257 0x210a49cccef1085 0x29fc421493b9c56 0x25be782884292d3) (w 0x3bda4bccd531085 0x2ed4421498585de 0x268e7dd8842931b 0x210a4d4cf771085)) (q (w 0xa9c42149af96ba 0x26ce17790c2854f 0x210a4dccb611085 0x4374421470f8e1e) (w 0x252e4a58842937b 0x210a4e9cabd1085 0x16d442149db9a66 0x244648888428b6b)))))))) (q (q (q (q (q (q (q (w 0x210a1d8c3b11085 0x340c42149e5a28a 0xed617783b493cf 0x210a4f8c2ef2219) (w 0x1b1442149df93be 0xc5e18b88428d8b 0x2c230bc6171085 0xbbc52a40b185de)) (q (w 0x259e4b3884293e7 0x210a4b2c9651085 0xc1c421475d8eba 0x7fe17781fe860f) (w 0x210a4ebc2ef13ad 0x2c421439d873a 0x286658888428017 0x210a50ec2ef1661))) (q (q (w 0x2c344214a279596 0x29265c88842946f 0x210a527cba71085 0x79c4214a55970e) (w 0x296e5d1884283cf 0x210a52ecb6d1085 0xbbc4834a5f96ce 0x174e2e98842920f)) (q (w 0x118a180c3011085 0x269473142ef85de 0x1a3c52c439f873e 0x5c00a846389b6) (w 0x231405b88c09087 0xb9c5fc8ec0934b 0x18fc37b868511f6 0x134a173c6f90c82)))) (q (q (q (w 0x181c6c68fb71542 0xd444af4a6b8d86 0x29ae6368a6a94f3 0x29fe229906b0805) (w 0x2a060848d7505f1 0x2a6e32c86b50965 0x85a54ec1032239 0x5641888afb045a)) (q (w 0x848928860845b 0x269489288cc9547 0x2a9e28b816c934b 0xbf61f08e1505f9) (w 0x1a8408c89f30b59 0x24f208cc4e509da 0x3a044c089098a 0x2242628cb91f46))) (q (q (w 0x10ac35986ea8113 0x2242a0853b098a 0x88c12989c68113 0x37a47d0453b8386) (w 0x1bae0448ad71f4a 0x4fc3918f291499 0x27c19f493d8206 0x234a382c4ef0e0a)) (q (w 0x231c46d886d0caa 0x217432a833e91b7 0x236c426809f1136 0x1c163828856867f) (w 0x449442b433f867e 0x3064124892e93e7 0x2ab6113806f1032 0x17426d84bd0e35))))) (q (q (q (q (w 0xe8c1af88331366 0x18743f487ef0f56 0x19a402c81c90866 0x27d411382230cca) (w 0x1acc43e8aad0146 0x23244328879170a 0xe12111c9f3013e 0x1acc49782c5216a)) (q (w 0x88c04f88c9170a 0x88e19f885713e6 0x36c44f855516ad 0x133c42b822310ba) (w 0x9cc13b827f067e 0x9bc11f834d06a6 0x25fc82d40db868a 0x88e2628fa11b9a))) (q (q (w 0x91211fc65318d5 0x28fc42a433f8d32 0x18760e58896897b 0x169a34cc1c31d55) (w 0x18861d486210bd2 0x7b21c4c7030711 0x169c274802f04ca 0xbe34a86971b42)) (q (w 0x1b64274c4390c31 0xab47c346198db6 0xcfe19f86ba9067 0xcfe19f86971121) (w 0x3fa480981cb09d1 0x6c430b44e98482 0x185e010884a8363 0x104c1ef837d001d)))) (q (q (q (w 0x21e61d68e3711fa 0x21e41f98bb91335 0xeb420d84130bae 0x21e671b88fd098a) (w 0x215244bc43f0a95 0x3a0444b49b38bda 0x1fe2556c4c710f2 0x70c0e4868d0c7a)) (q (w 0x43d231ec2f905ea 0x18f44294abd853e 0x175c01b88511082 0xbbc00780fb0bd2) (w 0x38dc5568f7b1c06 0x1a841d685fa85df 0x21e471b88fd098e 0x105c4f48e588bf7))) (q (q (w 0x4642a3463d8d42 0x1a742158a7d0882 0x28440b4119898e 0x841368877119e) (w 0x126426288550143 0x17b42f485d70232 0x23f41d682ef0c7a 0x38dc263887908e6)) (q (w 0x8444b41198bf6 0x46c34988551096 0x21e474081191202 0x334208cc4c7098a) (w 0x11cc21f84b50142 0x29f454788568143 0x1494050841307be 0x150474082be8143)))))) (q (q (q (q (q (w 0x2046cd83ad15d2 0x4644468e37001e 0x104c029844a857f 0x14c239856480a7) (w 0x3ec050884d1bea 0x37ea029c0810a4a 0x144c44b40a18bae 0xf6c27f841314fa)) (q (w 0x14e029808107c6 0x12d40ac80d70475 0x105c668843f00aa 0x14c2f8810b032e) (w 0x2040508dcb0fd6 0x223471b800f057e 0x14e1d681191b36 0x271438c907f10a9))) (q (q (w 0x29f425a86611ab6 0xeb415f840908ba 0x4646cd843f00a6 0x1544d9841680ab) (w 0x38dc00780530102 0x1561d68119111a 0x14c02a89b30835 0xeb471b800f0102)) (q (w 0x106a029c119111a 0x1a9c0ca40559a62 0x35e426856d0316 0x105c289851707c6) (w 0x1494040842b0142 0x12ac6cd843f08e6 0x17a402a8497095e 0x4640298e37111a)))) (q (q (q (w 0x464446800f075a 0x3e2440440539c6e 0x11cc029884d1046 0xeb420884af0956) (w 0x36aa02ac5250bd2 0x14546e5899f0d62 0x3fc44ff854b098e 0x13bc0108cd107e6)) (q (w 0x1682040c56100aa 0x17a475480a181f6 0xeb47128a7d10ae 0x7ba040c0811096) (w 0x204426410b8a86 0x60c203814c8233 0x1a0438681978aea 0x8bc232846908ce))) (q (q (w 0x7b4078842b012a 0x9413280fb023e 0x1a5c6d085a71b96 0x17a402983ad0d2a) (w 0x1642a08ae90956 0x1c345ba422f9002 0x372c0118098857f 0xafc2bf8a1d0372)) (q (w 0x17a402983ad1a5a 0xafe38688010956 0xc42177c5891519 0x8ae7a781ed0456) (w 0x2540cb87470afd 0x1a020cbc0590956 0x37a06ac57f01aa 0x26406a86750aea))))) (q (q (q (q (w 0x8ac2d7826b032e 0x382407880f301f6 0x39cc6968053001e 0xafc1d685e90956) (w 0x8bc17783f308d2 0x4644008ae90a82 0x28746e5409980aa 0x3561d6808f0046)) (q (w 0x26470480a11079 0x46440080d5001e 0x17a402983ad0216 0x22442640998102) (w 0x20604080990143 0x1af204ccddf10a9 0x26427d88550bd2 0x215204cc08100aa))) (q (q (w 0xbc35b40818102 0xeb41fa84450e0e 0x1bec33c402f8bd2 0x119c0178cd10c3e) (w 0x2dc68b83f30816 0xeb402a80990102 0x20042a5402f8bd2 0x241c35080830c42)) (q (w 0x275c0ff8dcb1a86 0x14c1d6802f0012 0x287c08f402f8bd2 0x139427686a10992) (w 0x17a402983ad005e 0x10ac24b8bb0805f 0xbc4b3800e80ab 0x128c21e4081875a)))) (q (q (q (w 0x1a8447b405580aa 0x15404040998762 0x17a40178099075a 0x10a423980d680ab) (w 0x12bc28b852515d2 0x1a542808589087a 0x259c2f48099001e 0xeb401784e50a26)) (q (w 0x2062040c055098e 0x62c0c18f63032a 0x2ba40298823029a 0x144c257851701f6) (w 0x131c6e5843d09ca 0x20420b804b00b2 0x17a404c8055001e 0x2061d6802f12ce))) (q (q (w 0x15b40c5838f14c9 0x19dc3398823109a 0x2044e585a705fe 0x1394292843d08e6) (w 0x2ba4263800f1b96 0xbc4b3809900aa 0xbe2f48053075a 0x3aa449c8115001d)) (q (w 0x1f5c440832e80ab 0x13ca04ccbe30103 0x35631d83cf158a 0x35e10e8fab05ed) (w 0xdb2078c5290f21 0xfc39540f38dfa 0x14a41298c408217 0x67417183730a62))))))) (q (q (q (q (q (w 0x46636189150db2 0x312a0cbc0471ea1 0x42020ffc95f1d1a 0x183c0ff421d869a) (w 0x41c17c422b938e 0xe440e08462845f 0x94e08385a70b52 0x25fa135c7b107b1)) (q (w 0x3c3481c42bf8d56 0x29ca177c6390ef6 0x9c481c42ff8d66 0x1c046da427197de) (w 0x12ec1c98d928763 0x136426e801f03ae 0x2c3a1efc10707ba 0x1e4413543f38f4a))) (q (q (w 0x101e243897c84d7 0xffa084c109073d 0x20ba1cfd06b08a6 0xc0a204cf650242) (w 0xcf2205c2e9209a 0x24aa19ec11b14aa 0x812208c11b05ca 0x210220bc7df0e4e)) (q (w 0x1ad436a441b9a1e 0x310c50744298432 0x190c22b443d949a 0x1f3c814443f88a6) (w 0x115e00c882e8883 0x83e10783631c7d 0x2102231c6391205 0x4c0854497937a)))) (q (q (q (w 0x215a009c40507fe 0x1145f9410b954a 0x1ef43dc80f28933 0x249a079c19f090a) (w 0x245c0078313154e 0x46c6e288031276 0x252c826854a833f 0x13c78b8d870a26)) (q (w 0x46c0aa8157036e 0x13e49d88030886 0x213211ec23d1081 0x3a189c1171b9e) (w 0xc4c42681b712de 0x110e3ae887c8627 0x32c5128ca91239 0xefc1ed448589fe))) (q (q (w 0x78e0f18840877f 0xc4c42681b71d45 0x2a9448a43139096 0x444174824487b7) (w 0x79e19881e6895f 0x97225acb1710f9 0x12d4425425d94d2 0x21f41bf8484896b)) (q (w 0x1acc826888b146e 0xe5c8238808890b 0xc4c420884f108e 0x20242148852898f) (w 0x9742638841108e 0x1cd443e44298626 0x293c0d48484898f 0x158442584290e06))))) (q (q (q (w 0x133c25a88570626 0x102e088840a8853 0x41342ce81eb144d 0x12d442b81b30816) (w 0x36452d41eb8852 0xb9427a86a90056 0x212c0f5891117be 0x215c21481b3209a)) (q (w 0x13c2d5402b896a 0x212c82688490236 0x297206cc4b510ae 0x62c8268703183a) (w 0x36cc40441eb93b6 0x7ac42981b32176 0xc4c06c802b13b6 0x15b2015c4b510ae))) (q (q (w 0xc5c01540d9832a 0x116442a402b9096 0x2dc32888b283d7 0x230218bc8b71162) (w 0x121c3038213131e 0x84c67f88dc8427 0x84e05b856112d2 0xc5c1098c3f11c1)) (w 0x212c189802b03d6 0x1aac74b41eb90a6 0x212c01581eb10aa 0x3d7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,131236757249763627232678526982),(5,15504023604),(9,15089796980401340850194),(12,8120885333),(16,139102516093015),(21,869278848842907700),(22,139104865656919),(23,132506520821961),(26,1013416027151532104),(39,7933059324528877953076),(41,125908377215129),(42,8449577176790337634356),(43,8855301951524279926928),(57,68724644716614),(58,74357793388417197140197542),(59,21762140573662811898560516),(62,869261256052768820),(64,15089828494601804316697),(68,123709488275657),(73,558512881160347732),(76,309519165554809374606010613785),(79,16980385985),(80,118211795820640),(81,1139516816717905992),(85,37783027504065619404734508),(86,67077792981023),(87,62871669612198455084646532),(88,1139537709519003701),(91,2040039),(93,15052980062794308763721),(94,9187280246072656191561),(95,1044961022799651021),(96,1153054008711315508),(97,549707644132965457774102315142),(98,515045321926098099812703469702),(99,925799),(100,1013432526336262303),(101,16846086342),(105,16980295801),(106,62129319895119),(107,255031667983396377978766172164),(108,711647912472051792),(109,558512880690389039),(114,6912925769),(116,1751951388109856789),(117,37783101218971123716530185),(120,14499703845221684592716),(121,563003284970283025),(123,14161494171),(124,1108009217821343945),(132,55531041890309),(133,138552692973661),(134,7382360095),(136,84122639949876),(138,117107988783156),(139,84122639835188),(140,68725986828313),(141,117108257234996),(142,117107988668468),(143,684629066775560245),(144,83568588398613),(145,1071984270166769830),(146,954845044417790005),(147,563017027187785773),(148,1787946096174227460),(153,1080917241782345753),(154,1787976885721096196),(155,97926681115946059326627910),(161,9076807008792956420254),(167,222109738344513),(173,7583948862),(176,123709488201929),(177,7748474781955536355475),(178,74357129229057795260227592),(179,14362312789),(180,27203708975695270909239300),(181,2361467000100271521822),(186,25994598585057663300870164),(188,1157557610485874752),(189,139102583201876),(190,30226281761146573642956806),(194,67103315809226976193020038),(202,86871083065377),(203,2619698892536864374823),(207,64987621986540568125145140),(209,14942295063412919697424),(211,109412614987874),(216,1085491218207727668),(221,4611974280692464189470),(226,1139516821416157327),(227,8892393620597372223599),(232,508963389520125997),(234,88255311515560969450618884),(236,1044962122311327879),(237,95119098552372),(240,92919806599220),(241,125905154768936),(243,869289846107054132),(244,125905692565556),(245,594269555763467554191726788660),(246,774711505958502453),(247,1139533865389334624),(248,60479314239508),(249,1026915284114505781),(253,68727060865060),(255,37782068160772248602787884),(256,105015374389413),(258,222105711222816),(259,27203708975707365537128454),(262,8302021238599640670361),(263,968371788164882567),(264,16949137663681615527916615584366788612),(266,8892375591354986168456),(269,495452589698260999),(270,7583834159),(272,37480279495288053075394592),(273,9335160512714548895957),(276,1393962651314624340517837726606550369967652908),(277,37783101209966674448957486),(278,74357535124963825403822233),(279,46732801245209),(280,27203967239142594794635270),(286,1044931881580167208),(287,8855477612803018834121),(290,97867541938228),(297,71335183677961887726084121),(299,131956832010327),(302,1080973871396167761),(303,436884901003075609),(304,1648384541343924302),(305,62870636653088118829883534),(309,252566972018359216770139103300),(310,1139537163924217958),(312,60480052142127),(316,7821874390950945824793),(320,1035941177416278206),(322,12819341489),(323,1139528917520556191),(324,79171347292193),(328,56630687506439),(329,37782510945688110338940960),(330,131402243891334),(331,711647910324084761),(333,35737282355232),(334,727946524651288886296765857798),(336,3726481018959689728004),(338,563012081197359145),(339,16509993012),(343,118210453455007),(344,62126769299473),(351,136904298946775),(352,382835107532316680),(353,1648379043114541134),(358,29319587400945798593454105),(359,1324114921134825512),(363,8892402629996791210129),(364,1080966726785761424),(365,117111478550681),(369,8187813935),(370,1466420),(371,279804977576237984838662397983),(372,12013690932),(375,62129319837743),(381,103915862663220),(382,8523364150336397279385),(383,999917327527821415),(384,1031430429486719028),(385,103366039601204),(386,16510337076),(387,9335083923479846879284),(388,103365100077108),(389,1556646),(393,869278847165186100),(398,55528894341140),(399,55529297059881),(400,14228070487),(404,127008694264015),(405,30225101070441715889020934),(406,113260906021007),(407,1842001386330562566),(408,106115557072948),(409,117111747141780),(410,139100906020916),(411,139100905906228),(412,68726724927508),(414,990909028896022580),(415,633900564860126739651584229428),(417,8892375605649576943782),(427,8523409191831168762060),(428,106115691282591),(431,106113543643272),(439,136905372737705),(442,1085491218207735860),(444,5838675987),(445,8412152194057900466201),(446,117111478493317),(448,170161456459304728462840461282468753145876),(452,1139543209829449888),(453,141303956250748),(461,2535571097681963826411982419247148),(462,1031441424602669108),(463,68724778934340),(469,923348437818286213),(471,574473699359210129509103747205),(472,9335137992517187502281),(474,633901773748994307792640983093),(475,118208641155204),(479,4624921767930179880644877101359236),(481,9482513769126442344500),(492,98531217821736868141146180),(493,14228103265),(494,414377898519330841),(495,2028468767024947240043588029317145),(498,1044962122311213191),(500,9076798001593970188423),(501,68725987041360),(503,1040437629412434065),(505,119989282180510362326441990),(507,109958746873888),(508,15301845105),(515,4575301488171192819785),(516,116558433525781),(518,2064476),(519,15053106167432971141196),(520,1026937826518966324),(523,19647000108274715887550470),(525,80274080735272),(526,74357424422001727719497865),(527,1463717709329129476),(529,224306412503116),(536,4575211414528975315022),(542,18611220419660878860834362446597111824),(543,563006584109260870),(544,14905532228587726839871),(545,125908511367220),(546,136904298537032),(547,13221855373),(548,62129655119919),(549,66800826099900788803485832),(550,2064605),(551,3800484196624749502471),(552,118210990178457),(553,8389271631),(555,954846692007141400),(557,62128246087753),(561,62129319690278),(566,454903699236659205),(567,1787969185918369801),(568,77380587633869974691758132),(584,118207835963539),(586,122060220711091),(587,125906698272808),(588,3173159752745804251140),(590,963886881375723584),(591,35737148137504),(592,1139528366354800704),(594,68727060881470),(596,123709689569425),(598,1107994922492248199),(599,90170222338100),(601,74962256284648831390654481),(606,16644751572),(609,14351972260597132320786),(611,118210453405748),(617,309521886228293913815982637102),(623,563012082606973001),(624,8560226109437932355718),(625,74357239932042989802872977),(628,110016861775403971802210345),(632,3800470679781304901641),(634,12617809972),(635,135250601738292),(638,37480722248663321169739820),(639,14899929286),(642,123709488226505),(646,50583239565332),(652,508967237811183693),(655,8191322730618124664967),(656,1139543212245393585),(657,1139543211641413805),(667,16712081633),(668,3800421132488487018521),(669,562979093499682854),(670,7822320286348798533641),(674,68723033874452),(676,1026889442100944937),(678,12751806599),(679,9445818456958974992544),(684,959335446885081129),(687,127006546477231),(696,9335178524913900683425),(697,454910295165706265),(699,9187564039927376830671),(702,9445746397715199426685),(707,213861857525859),(711,4612122915424830742553),(712,37782953708079925550268453),(717,864753257372262425),(718,720660062817886340),(719,72846340956972236735357093),(722,37782510860102123085201440),(729,8302025738897511932049),(730,9335174021312259760180),(738,14362288213),(739,62129319895113),(741,1026937826451808308),(743,10603995201),(745,65893578467997585629192244),(746,1024047),(748,16980295892),(749,74357498236005668173193351),(750,8892402627247341117606),(752,37783101327077308130345006),(753,14610082544296766324777),(767,56630687965263),(769,74357424376962982666821766),(776,119687825511375798970826793),(778,4612172460519162552345),(779,139102583955577),(780,13429792702691701194796),(782,3726656680789191073833),(787,127008022610052),(789,128108608659496),(790,60480052248614),(791,77380144848943670346965168),(792,30226466282644251840389124),(794,16108011645),(805,2039910),(806,8412728730129971986462),(809,8855513641600037798089),(810,123709488275615),(815,30528476340586927521865734),(819,3025504733163744821267),(822,752189108969947268),(823,16712081601),(824,16979533911),(844,490921499461754888),(852,103366039478324),(859,1153058410315260105),(866,9076514185195301314568),(871,3726571094802340061209),(872,328791911534084101),(878,118211393167519),(880,4021845122214286106644),(881,4132530087506586288132),(882,309519165702423879936184533068),(884,7583957039),(885,9335137992516717682876),(888,121501739540500),(890,549499634591744047),(898,4575337518617277923392),(901,16711950529),(903,7084410009701508612148),(909,213856219611140),(910,532539),(911,216055242866692),(912,222855504085979434330626260996),(913,218254266122244),(914,213858904293420),(915,222652312633348),(916,3318039),(917,224851335888900),(918,117108324327476),(919,1139543211977195725),(920,62129655259183),(921,72846488535441621319852238),(922,12953575596),(923,29140078370836),(924,22542538678277),(925,3186959),(927,4169419072054378020868),(928,16711663668),(929,3252501),(930,4362559520),(932,4169324477768828035092),(933,1044958823038181577),(934,1153060608666992819),(935,3350807),(937,3318043),(938,3350811),(939,27203708975713964486033428),(941,563017029201076269),(942,125907034955828),(943,3350817),(945,3252517),(946,135252883685548),(947,3350821),(948,3186983),(950,3252519),(951,1139543212379906212),(953,3350823),(954,1787960941393371154),(955,216057927548972),(956,217707194990636),(957,67077793251375),(958,222105241501740),(959,224854020571180),(962,18610672678221916912980718385530798089),(963,67076719501344),(964,37783101092859337825787910),(965,3350833),(966,508963385963290661),(967,4021822604766240997454),(968,216060075294796),(969,220458121805900),(970,74357424376964632605687942),(972,1035946126091026566),(974,562985691106353184),(975,3350847),(976,15503704236),(978,1787975784867209222),(979,3252549),(980,11007066164),(981,3318085),(983,3187015),(985,3252551),(986,3318087),(988,222657145061452),(989,27204004159657838140555282),(990,68725987041312),(991,218259904036963),(992,224307217989731),(993,50583239294995),(994,50583239565331),(996,1035942826683719814),(997,3318097),(998,222108194734179),(999,68727664844845),(1000,563012083211100230),(1001,279807697290302658488111005712),(1004,3318109),(1006,4612235519709502054408),(1007,238713322386694149),(1008,563009333559468052),(1009,968389382498730143),(1010,328798509677707281),(1011,486444288650321940),(1017,9335065928324669931654),(1020,1955562061586669551620),(1021,1955562061588078952454),(1026,97868145918004),(1030,9298023809293376192564),(1031,9445746396066267529375),(1039,139100905914420),(1043,135252816330804),(1044,1002760449472315026431040233493),(1048,16510214196),(1049,4169428084751191253033),(1057,3136185197056112009221),(1068,175654130839355399),(1069,968380034703474847),(1079,1824004580007124998),(1080,3136275284443231625238),(1081,508960089106014233),(1082,801728704870916148),(1085,117111142457365),(1086,14429962292),(1087,139101174267956),(1088,391835709717291015),(1089,56629546967087),(1090,8389533775),(1091,1040457421426327604),(1092,14429765683),(1093,12617678900),(1095,1769943792292634630),(1096,8597142120531425009812),(1097,563005484932964393),(1098,53330676359185),(1128,123315045795670693455175712),(1133,9297717512285738139678),(1135,563003284903239712),(1139,9445818460808271995045),(1143,56630687973449),(1144,56630687973455),(1145,84122438606985),(1146,1024062),(1148,117107988676660),(1149,679998),(1150,110511187443849),(1151,46732801359897),(1154,1044962122311188646),(1156,436889297707253777),(1157,8191286718314249969809),(1158,5838888982),(1159,136905372770497),(1161,84122639843380),(1162,1024092),(1164,2951807851951936446485),(1165,47833453682713),(1167,7382409236),(1168,135254628819103),(1169,106115691323444),(1170,33854018585810625662386222),(1172,3763397025106856566790),(1174,118211795525765),(1175,135252883652780),(1176,106115557081140),(1177,16040779983),(1178,127008023134409),(1179,1024110),(1182,1967616584337292349532083813761030),(1183,8389509182),(1184,1040455223410835663),(1185,1013427027972497541),(1186,139104932995273),(1187,1013430327111753876),(1188,84122639433780),(1189,135802303709236),(1190,9445818456958840709280),(1191,59927746158624),(1192,9445818456959310438560),(1193,901171),(1194,7379386762146062336052),(1195,9150274193224595308596),(1196,7584145478),(1197,9445872508951536042172),(1198,1044962122512515238),(1199,3320765255823988736044),(1200,17181909207),(1201,2097401),(1202,117110606028852),(1204,8265100717856723771444),(1205,968384434159108228),(1206,16510238783),(1207,87971199082548),(1208,120960709206164),(1209,97926681115942210632744964),(1210,140754200436965),(1211,12752068743),(1212,720660062750679092),(1213,136905372795105),(1215,135255031505111),(1216,69219231389185426411004063),(1217,7584145470),(1218,116558232870965),(1219,15089571773478917521414),(1220,105015844151461),(1221,12013584516),(1222,117109330845748),(1224,29140346839060),(1225,56631627382820),(1226,123709488152735),(1227,745534),(1228,76473450493253093336817872),(1229,1728678),(1230,507955),(1231,98417364869254),(1232,7010483411371183726734),(1233,135802303840308),(1234,9335088446873300566118),(1235,563005483926495240),(1236,125904350126132),(1237,1139543211641413806),(1238,981901830849675412),(1239,139105066647604),(1240,292768063391260689),(1242,14429864102),(1243,633898146196781231554717909152),(1244,15503704116),(1245,55528894308372),(1247,117108257235078),(1248,905311496300560529),(1249,309519166071345247860969291820),(1250,110513871855761),(1251,1024108),(1252,33854018585800178959499308),(1254,117112150016204),(1255,5570469908),(1256,35737349382169),(1257,74659729681894429093560372),(1258,1472739207469973580),(1259,83572884037685),(1260,360328106927661061),(1261,110511657263156),(1262,9445818439363097518225),(1263,8117526769665026760756),(1264,127008023158919),(1265,30226466255621554296102916),(1266,959370086669557812),(1267,4787215711312250152694669764755508),(1269,9335097462319832735908),(1270,463926291520200745),(1271,508967238280945737),(1272,864796144500572213),(1273,8322211925),(1274,454892702644117542),(1275,74357276821027540949966995),(1276,6107619350),(1277,8389492828),(1278,86865780940825),(1280,29140413947945),(1281,360328107062009881),(1282,4169401049959085973529),(1283,68727664943149),(1284,3579060203602160377881),(1285,122060220809414),(1286,8117526774611822297220),(1287,119989577323913041765015622),(1288,67626139820052),(1289,68727664812117),(1290,8389402709),(1291,2089338270595290063989420543066116),(1292,14429765684),(1293,1153060057501933740),(1296,454910296508121096),(1297,53331682910233),(1298,123160269267102),(1300,328801260268757017),(1301,8523265061248117768337),(1302,33854018585804027250196524),(1303,549492486155345988),(1304,68727664648261),(1305,135252682326188),(1306,53332488609865),(1307,1107994920008982580),(1308,328789163828887577),(1309,127008023134343),(1310,4169401049959085973511),(1311,14363033721),(1312,29139474259987),(1313,8254824468),(1314,563000536660877337),(1315,14429765779),(1316,117108995465268),(1317,141303956250688),(1318,217709342736460),(1320,563005484933226569),(1321,954875284611965093),(1323,382843355278901268),(1324,382835108740366361),(1327,103364361871412),(1328,1139547611433148617),(1329,8892344070555909496992),(1330,105559626096665),(1331,9076847549436544041097),(1333,68727060865109),(1334,563012079385419817),(1335,83569393803297),(1336,9076653866058217480262),(1338,135255433723991),(1339,4501510013223724130348),(1340,27203708975712864504741919),(1341,117112082432093),(1342,139103053717710),(1343,68724778934280),(1344,5704687621),(1345,19647369056666439204921348),(1346,108312969494662),(1347,328785314934104086),(1348,238708374114467845),(1349,1751935993403244575),(1351,68725651185684),(1352,125347882672148),(1353,3726571094801937383449),(1354,1126035161941188755),(1355,131945757810729),(1356,609136020496080754006671171732),(1357,8449153783441192722449),(1358,238718270792998917),(1359,10268868641),(1360,67077793480751),(1361,1139497575264215070),(1362,116556621946973),(1364,508963389319077961),(1365,1121531563320287401),(1367,138551351550127),(1368,8302025743298779676831),(1369,67625669918740),(1370,1107991623152009382),(1371,8302025743298712887456),(1372,118211795779732),(1373,8187813919),(1374,508963388110790697),(1375,1117010369560707136),(1376,113260906135695),(1377,56630687899670),(1379,495452589698629654),(1380,1026880092225478676),(1382,508946894765105169),(1384,8188207207),(1385,1121531563320606945),(1386,105565935476894),(1388,1121528813736173783),(1390,1040455223679312073),(1392,14430027923),(1394,900799093062967305),(1395,508963388580765734),(1398,135253286338695),(1399,131957435981998),(1400,4095641104608263618604),(1401,56630687899686),(1404,15089675365617135403014),(1405,91819959591047),(1406,62129320009766),(1408,62129320009798),(1409,62129655570480),(1410,8993669139),(1411,563003285440184340),(1412,2515288692007837601090940189351956),(1413,8560302679977648242821),(1418,9298280541413258748096),(1419,1564797),(1420,563012082606833700),(1422,309518863286488021993932832784),(1423,10738671749),(1424,8389435437),(1427,14647097623035779424273),(1428,436896997912944648),(1431,127005539819679),(1433,1153027620096704657),(1435,9445872513900143747260),(1436,463918595878494230),(1444,328779816906178577),(1445,8892371100950437871782),(1446,436895897998319641),(1448,15503605895),(1449,68727664812109),(1452,68727664943181),(1455,127006345150639),(1458,126457260597391),(1460,901159),(1463,56631627399206),(1464,463926292795432998),(1465,8389140511),(1467,117106310848599),(1468,121502544683033),(1469,25389360857959355314749446),(1470,1648379043114606670),(1471,116558434312327),(1472,1026937271394009175),(1474,139101174472878),(1476,12953370783),(1479,1130533264211607716),(1482,136902150586440),(1484,17181909224),(1485,16712007895),(1486,136905372737737),(1490,4362338335),(1492,250093509938992619872183500836),(1493,887265758219247657),(1494,14647106647829904506884),(1495,33853944789817235360546820),(1499,549493036447866899),(1501,3959857172),(1502,55528894382121),(1506,563012082606710825),(1509,62126769381408),(1510,3136320334185749331972),(1511,508960089106317320),(1513,508960090381459488),(1515,46733808017428),(1516,31131979875570177766735876),(1520,1837530776884428881),(1523,901211),(1524,8389361723),(1527,8187682863),(1528,8412584580857035210768),(1529,3172975101312455720964),(1530,37480722248671019093557292),(1531,50583642480660),(1534,292763115857379348),(1538,37783101318059662709833774),(1539,53332421550148),(1541,53332421550112),(1545,25692551701197325070286852),(1547,508960089911697440),(1550,14831853600),(1551,62129655373895),(1552,4575211414528975290444),(1554,53330676416537),(1556,401455),(1557,3726625152843020312601),(1562,483359),(1565,8389533797),(1566,1135032464650936404),(1567,68727060865116),(1569,33853465129440271045066768),(1570,33853243727977340482420752),(1576,62129655373872),(1578,33852284393686771224117264),(1580,1040453574143418569),(1584,309515537338333352333466976260),(1586,14899929301),(1587,167681563672652),(1588,114912320364612),(1589,1071983720276877513),(1590,68726255427661),(1591,2662705),(1592,56631425687559),(1594,382828510462550021),(1595,59380540940324),(1601,59380540940356),(1604,56631627014151),(1605,55531578957860),(1607,96114104160348151795269662),(1608,990910129817288852),(1610,454889953395154949),(1611,127008023158985),(1612,1085493418036633764),(1616,7382483003),(1618,240186060173064955812898922521),(1619,33853944789827131569438764),(1621,210467337800197694562903515161),(1622,68725986992160),(1623,1819489987478298665),(1625,1153027620096835759),(1627,14899929298),(1628,118211594494087),(1629,3320765255824458498092),(1630,563005484866117705),(1631,12819202207),(1634,1958010),(1635,14899929159),(1636,8560329699926614810760),(1637,8892371093253386739848),(1639,1837521980522930254),(1641,9445872508951535780027),(1642,9445872513900143411373),(1645,53331616145440),(1646,436895898267099168),(1647,62128917127200),(1650,8560329703775375245478),(1652,131954817900576),(1653,86867928424473),(1654,486444291670548557),(1657,127008492937417),(1659,7382507551),(1660,62129319714847),(1663,8389533799),(1664,1040455223410417817),(1669,56631426162767),(1672,139103322218702),(1678,33853944789819433645621292),(1680,53331213156369),(1681,53331213099025),(1685,139104932864215),(1687,563012083211083824),(1693,16980582625),(1695,9445872513900143747292),(1698,139104932864084),(1699,139104395731104),(1701,74357424422001728391020681),(1702,1107983375136882823),(1707,16980582641),(1708,14430027942),(1709,136905708314825),(1710,508960090381033489),(1712,1121522765482492051),(1714,508963389319012425),(1719,2028451434957481429006789376000004),(1725,68726389661769),(1728,136901144469663),(1729,1085497268072390820),(1730,1153058410315260133),(1731,135254360367302),(1733,139104932782273),(1734,8188207183),(1735,1842020078028251140),(1736,27204041026120539168776196),(1738,120960709206212),(1740,67077793103919),(1744,1112516666678870180),(1748,9445818456959444656288),(1750,120960574963845),(1752,436884899660742676),(1755,76473450434700800018342033),(1756,9076883578784056991945),(1762,106113543643284),(1766,135254360342735),(1767,123708011389076),(1768,53332488495129),(1769,905310946544746641),(1774,122060220784775),(1775,136904097587413),(1776,131957436178606),(1778,9335137996365948010660),(1781,9999654962),(1783,1139528917520589001),(1784,62128916733969),(1785,7121289985950399848601),(1788,53332488216601),(1791,4362330137),(1793,1031445275242733716),(1803,8781695141207319584934),(1804,9445746397715199697049),(1805,6815166954715201037145109479039009),(1806,1107994921686679684),(1807,508967236401635369),(1808,127008023060627),(1814,1031445275377049801),(1816,86867928686625),(1817,131407076245681),(1818,8892375602350102446216),(1820,110511657263239),(1821,224305472921662),(1822,9335137994716412084412),(1823,118210252128422),(1824,3800470672084522532871),(1825,91816133935174),(1826,4501446951832146714645),(1827,1008928926910234782),(1831,13221699717),(1832,14429528199),(1834,2040040),(1837,135252681334804),(1840,16711983305),(1845,136905372770519),(1846,131957436039345),(1848,127006345150630),(1850,10847149439983603220486),(1854,1842018980395655174),(1855,119859586490514),(1856,123709689569481),(1857,9445872513898734149806),(1858,113262449524879),(1859,67103426629303556990189710),(1861,47834258989081),(1862,37782363340203724858834988),(1863,1013427028241260745),(1864,563000534513369133),(1867,136905708314793),(1868,1810557),(1873,118208238657671),(1876,1031442526463664276),(1880,563003285574426644),(1882,391851652703002645),(1889,12839492372788973043793),(1891,14026547232),(1893,9335137996365679403184),(1894,1139534415213011092),(1895,1157531218247622792),(1896,14430150854),(1897,463893304023654407),(1898,88859811116179601865359365),(1899,1139547611433148585),(1900,9224480048822248685746),(1903,463918595274121235),(1904,31133160660864922755940356),(1908,495452590436966473),(1909,495452590638293065),(1912,1324083581899038729),(1921,88255274414892394825711620),(1924,2064446),(1925,53332421533776),(1927,7583981647),(1929,35737148006417),(1932,1040455223410417811),(1934,60478978252825),(1936,46733204037657),(1938,1022438075987951764),(1940,6510190624),(1941,1139547611097530583),(1943,16711983273),(1944,139104932995287),(1946,4161183764),(1948,6510092319),(1949,30225285519868054475153412),(1950,328789163828887559),(1951,47834258989063),(1955,9298059812248247607377),(1957,1819516376227201068),(1958,62128917176352),(1960,2140029502325107515398),(1961,508967237542551600),(1963,14899929235),(1966,454892702778335252),(1968,1153060608667254963),(1970,116551789518869),(1972,3542193746401240399948),(1973,47834259382345),(1978,55528894382125),(1980,8892375605646690926751),(1981,990909029500002437),(1984,963883583378350217),(1985,454892702644117512),(1990,382835107062530056),(1991,136904567349449),(1992,62128917061649),(1995,8301994206003068993669),(1999,117108257218696),(2000,1139534415213011140),(2002,1139534415213011077),(2006,563003285439946777),(2007,3800484189480675614761),(2009,436884902143983641),(2010,217714912608302),(2014,328789163828871193),(2016,1108003719927357575),(2017,1035941177416278183),(2024,633901773564567414845756317716),(2025,508963389520404553),(2026,60480052453449),(2027,62128917282889),(2028,46733808017433),(2029,34156176249234388490338350),(2032,454910297112125460),(2033,563005485268770889),(2036,3959857188),(2037,8188125263),(2038,802210535703367721661031981077),(2039,454910296507981849),(2041,56630956449865),(2043,14905230449475850674213),(2046,454917444138770437),(2048,436891499951816712),(2050,7382507579),(2054,283753167957860360),(2055,62126769553449),(2057,8389492795),(2060,98413069115433),(2061,62129789599789),(2062,53330676531225),(2063,16980582593),(2064,4169459600602197123105),(2065,12818325536),(2066,309519165997571786765207502926),(2068,222105711403052),(2070,563017029469773901),(2076,67627347927078),(2079,117108257128581),(2084,391835709247488007),(2085,319781964573900807),(2086,139101174472756),(2090,3556933651),(2092,454910296507981865),(2094,123616465476733266517180420),(2096,391858250309730311),(2097,441403896880578610),(2098,1567320846489067599),(2099,62127776047141),(2100,436871705521192977),(2101,8389255239),(2102,68725315878991),(2105,1783494178157273166),(2106,2064494),(2107,53332153065504),(2112,7583809583),(2115,1783461190794838047),(2116,27204041017111690512547879),(2118,2951807851952473432101),(2119,88520954478622),(2120,9335137994716411928752),(2121,1157564208629153856),(2122,123314603001751481291939888),(2128,123705729687700),(2129,1085497268072390852),(2135,508966136890007593),(2136,8388993063),(2137,15503728812),(2138,106113677393950),(2142,5839044659),(2144,1044962122512343215),(2146,79169199546393),(2149,88521357598736),(2150,88520953937936),(2152,144128933447737351),(2155,123705863905344),(2159,74355948470745069173530697),(2167,123705863905296),(2172,1026867449184034857),(2173,292756517445337105),(2174,16711983176),(2178,328785314934104084),(2184,50033617788953),(2186,16106971198),(2191,1842034374364053553),(2195,1859774),(2197,135255971094694),(2200,436889300794343433),(2204,454892702509727750),(2207,77380144848951916751347888),(2211,752156666665238569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c109cd8b10a9 0x7ae425802b03d6 0x212c0f582130215 0xc4c2b089690056) (w 0x21543558aaa83d7 0x7ae015884b03d6 0x67a015c02b10a9 0x25e42ce404f809e)) (q (w 0x3620cfc1b312de 0x3da06cc25d0216 0x174c0c08df305b2 0x132c18080d906b2) (w 0x5640258a670d4a 0x276c4b785fd001e 0x1a9453340d9809e 0x1aac05b830302ae))) (q (q (w 0x42c2b441819736 0x67c6c58f8f04ba 0x2584384818b009e 0x50c51283be8427) (w 0x84c2fe896b09fe 0x6a41c18a5f001e 0x1aac2b0804f01b2 0x1c2405b8b9b1b16)) (q (w 0x602027c19f12c2 0xfc424a40d9822e 0x16b43198425144a 0x21d42fe86a305f6) (w 0x371406c838313b6 0x2408b81e70786 0x25845cd8709009e 0x7ac01580b71b16)))) (q (q (q (w 0xae18985611096 0x215a027ce971081 0x2134445904d07b6 0xf245078a4c81b3) (w 0x211c0fd80d5090e 0x14a44ef885110a6 0x133c48a85250a62 0x215c0158a490382)) (q (w 0x24c42af8969209a 0x356172888b01b2 0x6061e486390fa1 0x7ec46a8053115e) (w 0x235c0158a490382 0xb9406c89310abe 0x413442b80d511b2 0x39442840d59116))) (q (q (w 0x35432c807d01b3 0x222c498855f0056 0x1d0206ac85505ca 0x35444583310e6a) (w 0x6044aa40d59b9e 0xdd471c88571186 0x244c0db811b013e 0x39606a802b0032)) (q (w 0x6dc385837511d5 0x46c25e40e581ca 0x67e01584ef01aa 0x18e40cf85b520e9) (w 0x252406a40e581ca 0x27cc758884c83cf 0x79c07280d501f6 0x1fc420402b8056))))) (q (q (q (q (w 0xac325819e80ff 0x35605b8d608057 0x192c67f901f10ad 0x394337885281cb) (w 0xd6c7418f0881cb 0x146c767830b068a 0x3f046e6855d1c8e 0x3c0ac81b70a02)) (q (w 0x67e359835f1f3e 0x1dfa0f3c2391081 0xdb41b983490546 0x36c6cc41eb8536) (w 0x84e4fe882283f7 0x12f211cca6f1099 0x2bec1888a190d5a 0xb9454f811b1226))) (q (q (w 0x262427a425d8316 0x155c21580a901be 0x32fc0068e7f0306 0x98a0c1c0b506c2) (w 0x13418889a304b2 0xb940c18427015e 0x13605a8cbf0012 0x37a057c4b12229)) (q (w 0x2bc026825b04ce 0x62c8628851016a 0x2d4465f83450472 0x208c12e821305ca) (w 0xda451c404d84ba 0x24c74788f5108e 0x212c51f842b0032 0x61c2ab855110a2)))) (q (q (q (w 0x7d402888411046 0x25dc34b86b310aa 0x13418287410616 0x84c0c582e516a2) (w 0xd02026c25d0472 0x20144a5800f02c6 0x1acc51f88f9131a 0x2be17283050d2e)) (q (w 0x28fc55788f91295 0xc1418586b3042e 0x26e41b386d3015e 0x2be026825d0426) (w 0x2bc42b887d01a5 0x1aa47ab800e815f 0x155478482e5103e 0x203205ac363068a))) (q (q (w 0x2d451f80d311f2 0x84c1b382e5015e 0x2be026825d0472 0xb941888831042d) (w 0x58e35680b7016b 0x214c5808e97109d 0x58c222836f0792 0x2dc42886ad1096)) (q (w 0x213c57e885282c7 0x2d4797836f03ea 0x1ab442881631432 0x1340578855016e) (w 0x2662026c25d0472 0x1bb2057c4ab0bd2 0x1ef465d40b5971e 0x29f427541638f0e)))))) (q (q (q (q (q (w 0x17dc420418381f6 0x97676b884084b7 0x3772131c8f91091 0x9b44d242d98ab6) (w 0xc0e015884485f7 0x27ca049c9f30125 0x6bc2d94313995a 0xd0681689f2862f)) (q (w 0x35321acc2e51569 0x3d44fb435f8d5a 0x9c613a827081eb 0xcf213ac6410bc1) (w 0x14c208433d8056 0xd8e2978b1c86c3 0x138a171c6c305c5 0xf3c21f436f8d66))) (q (q (w 0xefe08288428707 0x21021e1c585089d 0xb1442043cf8bea 0xb1e1638840858b) (w 0x2102164c2c91081 0x76c42041dd83ba 0xae615c884083b7 0x2102168c2d11081)) (q (w 0x17bc42042d385a6 0x102e2fc884087e3 0x2102208c5eb1081 0x177c42044258be2) (w 0x10a62f28840884f 0x210216ac2d51081 0xaec42042bd857a 0x24604888408577)))) (q (q (q (w 0x210204ac0951081 0x22c4204097812e 0x21e04388408117 0x210203dc07b1081) (w 0x78442040838106 0x80e101884083c3 0x2102105c20b1081 0x79442041df83be)) (q (w 0x23e047884083cb 0x2102104c2091081 0x8cc4204235846a 0x8ee11d88408467) (w 0x85a11bc2371081 0x8640f642178432 0x10fe10c860083db 0x26a222c2190bf9))) (q (q (w 0x86404e409b8432 0x86632c84b2813b 0x271a227c75d0609 0xb4c11d44598d32) (w 0x125610585cc890b 0x3a259c6450de9 0xb944f244b58412 0x125635884948997)) (q (w 0x3182271c3cf12f5 0x1b3c7c18fe90086 0x13ee03881cb1526 0xd74289c20b0615) (w 0x197c34790608a2b 0x15140b5451785e6 0x1fe4098890c8a37 0x220420b454785ea))))) (q (q (q (q (w 0x52400a82f68a97 0x109c11b40158206 0x154616a82378416 0xeda012c025076d) (w 0x1a3c6b743b78116 0x15a621a83a28aaf 0x1cd22bac09703cd 0x15fe0f38e7103ba)) (q (w 0x1676644803d1f19 0x294163808701c5 0xc2c54a84b4810f 0x1c9a052c6ad224e) (w 0x19f2163c86f0f86 0xaf412645a18822 0x241d742bd8592 0x22ec2aa8860875f))) (q (q (w 0x16be3d689728b57 0x29343d68477026d 0x19c02f846f0e56 0x38c02580de826f) (w 0x16ce08981548097 0x3a2dac08b1f2d 0x211a2e6c1590a9a 0x173400885d3826a)) (q (w 0x23d461a83450ef2 0x16b2008c1b70b66 0x3ac76a45ad9e4a 0x1fec3c445df8002) (w 0x1a422f0c0010206 0x20a47b487cd097e 0x178461d85470c1a 0x5ac16f9013122a)))) (q (q (q (w 0x1b0c50385d511ea 0x36442f0895e8a8f 0x116c5ac86c3140e 0x10122f2c5d50d86) (w 0x40c17c865b003e 0x1de423787230db2 0x196c1f545eb940e 0x17ac38e90130a8e)) (q (w 0xde42f289f90262 0x116c2e389370baa 0x2094436885f0d86 0x174a2a3c0191546) (w 0x1de4097890d002a 0x30d43618a070baa 0x4d42ef85128ba7 0x1db42e9882d106e))) (q (q (w 0x175450383450ef2 0x30d436188f519fe 0x8441745d38a8e 0x8417d45e5907a) (w 0x215c17dc4ef0162 0x179478e86390bd7 0x151e00c85470ba6 0x174e358820b14e9)) (q (w 0x16cc0ac807f001d 0xf2c49445b38b6a 0x18341cd80eb044e 0xb8c5368349055a) (w 0x217436188f50db2 0x403a1cdcaa310da 0x177c09a43cb869e 0x175450387790eda))))))) (q (q (q (q (q (q (w 0xf2c25088a90d86 0xe6e277839b186a 0x4d400080691da9 0x19047da41358eda) (w 0x4d43088be72166 0x174c1cd883f186a 0x44457439b88b6 0x2dcc44c87b916a6)) (q (w 0x17543be89370c7e 0x22e43618a07186a 0x4600c88ab0042 0x12fc79f83d709e5) (w 0x1de431f87b30022 0x281c61a89370baa 0x22ac01088b90d86 0x151c1cd885f0032))) (q (q (w 0x84455401190a2 0x18e449b85c71172 0x67a008c0110032 0x824185439b80fe) (w 0x361c6e682808797 0x562140c6b3098a 0x36b450645478122 0x11842ed84e08b6b)) (q (w 0x31ac2eb85890ca6 0x522270c3e10d5e 0x22f201fc03f008a 0x175e07d81071d52) (w 0x1a94264835f001d 0x55404881bc8993 0x22c81f45db82ae 0x179620586bc8bbf)))) (q (q (q (w 0x13140048e51033d 0x17be72384e68bdb 0x2600484c50735 0x15fa1cdc59f03d9) (w 0xae40f9824d05d6 0x82c11d81e7058a 0x26fc0ab457f8852 0x167e12d84850412)) (q (w 0x17c649a820b1335 0x26d411d82eb0579 0xea42f482148beb 0xea671084e0842b) (w 0x1aec08d833f0d7d 0x13861e786be867f 0x11947e145f78df6 0x2924264889088cb))) (q (q (w 0x3b42264ce550236 0x24b43d445f99c3a 0x13143ca45fb823a 0x180610583b68bfb) (w 0x291c187828b042d 0x26a4264428b85da 0x56403f89be8993 0x8ea319c1550c43)) (q (w 0x80618583110402 0x8ea31dc1e30f51 0x27d231ec20b084e 0x194614f8d2f04f6) (w 0x18347f48af90845 0x18ac4ae4653980a 0x1345e5465f8416 0x80610081e68cc3))))) (q (q (q (q (w 0xc3618682850469 0x19ce1a68645127d 0x1600280fd0ff1 0x24da33ac6ad0bc9) (w 0x1174317467795e2 0x141e89f850688bb 0xcc4498820306b1 0x2b842328f568663)) (q (w 0x1fc04583b7001e 0x117622e8506876f 0x169c6f28ecb14a5 0x34fc192869b057a) (w 0xc96208861f12b6 0x3f62232c09f1135 0x141e0838fd10722 0x6dc70c894d136d))) (q (q (w 0x16ce0db85b28c5f 0x1a3c25f8a9d1b21 0x76c39a467991de 0xb4c198838709ea) (w 0x32640780c88d03 0x77e0ef86231b05 0x1fe03f808b001d 0x76c27a408b85da)) (q (w 0x44608888268c47 0x1ee104807b0465 0x22ea349ca8306d9 0x286234ac8ad169a) (w 0xcdc31146978412 0x1a9e34682f48c47 0x4a35dd11f0845 0x1fb2080c10109aa)))) (q (q (q (w 0x418a35fc1d70ec6 0x19c54146d58a16 0xdcc0a681470552 0x52a154c18f06da) (w 0x40c3bc8a8308de 0xd1c1a5879d01fa 0x3012154c18f0552 0x1a2c25f86d91aca)) (q (w 0x220c47783470d0e 0x197477443478792 0x1a1c345836b0db2 0x18621a3c8ef068e) (w 0x3a341ef434b8d7e 0x2eec68e833886d7 0x18663c082b487bf 0x16141e183d51ce9))) (q (q (w 0x137425d84068d17 0x180410044079fc2 0x18ac2c481d90416 0x63c154836c8d7f) (w 0x1bd60fc8f3c8553 0x2fca37ec3cd1479 0xa3410b471998e2 0x1e563d287f88e8f)) (q (w 0x11dc03083c70805 0xbcc26a908c8f53 0x1b1e3638a128f87 0x1f143918be90ef1) (w 0x123e628848e8fa3 0x64460b8f4d1949 0x100c22a8e1e8faf 0x293223bc07108ee)))))) (q (q (q (q (q (w 0x3f4391872b11a2 0x1f7c0a5814700ba 0x2f4a3f5c7bd1e9a 0x5a43f547ed8a62) (w 0x1fb43ef8f4d0f7a 0x307c26941698322 0x1732269c6510c0e 0x1443a345cd963e)) (q (w 0xe8e1d184da80a3 0x194629786e10fc1 0x1e1228bc1cb0a2d 0x19c3fc46e180da) (w 0x51c0a6812d0e8f 0x51a3f0cbfd0f0b 0x5340338bfd0d26 0x140c7cf896a8d27))) (q (q (w 0x1fae262809706fa 0x23c21281e50479 0x3da4748895e83cb 0x200e23784009003) (w 0x203e1208ca72025 0x52c07e812d1279 0x211240cc191029a 0xff4609483d9c62)) (q (w 0xf2a1fec56b08ea 0x291c03f43cb86ba 0x2106213820b0bea 0x32ec8148c2906e1) (w 0xf3472043718f72 0xbcc344868d04c2 0xdcc73e84d504a2 0x108c2b3837117fa)))) (q (q (q (w 0x15ac23a87b90ffa 0xe3a1b8ccdd1816 0x1c0c0708389038a 0x215c04882d50366) (w 0xd8c4118809108a 0xdc4239848908ea 0x33a432c856b0ace 0x17c66e83fc81c3)) (q (w 0x3847b2814d00ce 0x3d2a070c8471092 0x6ce3dc86bb0e92 0x333c3cf83551e69) (w 0x7163748f21020e 0x40821b1c2031709 0x214c0d9815b0c7e 0x32fc72d41b38e3a))) (q (q (w 0xb5431e4389849e 0x14b457881b310a2 0xa2404885630a4e 0x247c38e85610472) (w 0x54407d83890a1a 0x8e414480910d66 0x6ce0c585611c62 0x213c61a834505cd)) (q (w 0x82c35f883f0616 0x214c06388510a2a 0x149c41188451a8e 0x25b2173c6b30216) (w 0x136409288fb05da 0x54407180fb0052 0x208c014c6b30122 0x62c0ca883d05a2))))) (q (q (q (q (w 0xa2048c56508e6 0xa640888a505aa 0x24541c28b851e8d 0x3c12682c5010e) (w 0xc2c17682eb0406 0xa41ae82af0796 0x121c048848908e6 0x6cc0c582e70aca)) (q (w 0xa6423882301c2 0xc2c352820b0c05 0xd7415783cb0d66 0xa40c88a65107e) (w 0x136a014c84901c2 0x2f3421184d70202 0x101421683c500d2 0xe441dd8c0707fe))) (q (q (w 0x1a62d485a70066 0x328418c85270a21 0x13f45fa8bcd0d96 0x87c20283930732) (w 0x1a42c18d650b76 0x3d4c4f7901b0c0a 0x163437e8639157a 0x215a034c6d3090e)) (q (w 0x21440348087942a 0x211c42986b5087e 0x3ebc42740698052 0xa40348851108e) (w 0x6843af842280d3 0x3863d487948123 0x149c29681011611 0x38e31f8fd7199e)))) (q (q (q (w 0x1de454080e1199d 0x30d42b286e90efe 0x40439b40e1890e 0x42bc0718e1e82a3) (w 0x211450a858d090e 0xcec1f7883e81c7 0x42cc127885701c2 0x285454d880901c6)) (q (w 0xa487c802900d2 0x333a034c84710a6 0x149c3218af102a2 0x1f0c81c40e18a5a) (w 0x384379891f0d12 0x3861b8871d0ac6 0x293465786f507e5 0xfcc3a840e38f72))) (q (q (w 0x14441b4815d0dea 0x38c25d86c9132e 0xdc438e856508fe 0x3ce407087c5146a) (w 0x8c409c80ee81c7 0x257c13d86891e7a 0x247c13082c307b2 0x32bc3d8815f0e6e)) (q (w 0x1d543a781010ffa 0x3ce466787b90f22 0x158c38e852d0a4e 0x57c33340ef86e2) (w 0x1ca43a987230272 0x1de41cc84d100c2 0x191c1ff84030efa 0x18639b891f08aa)))))))) (q (q (q (q (q (q (q (w 0x1a241a687a50bc5 0xffc5178e3b078e 0x3bc03084d50202 0x14b41b8871d0ac6) (w 0x257a030cf390a4e 0x182077caf1021a 0x1d92030c0e1059a 0x1c0c2918f610d66)) (q (w 0x213c30f8061108a 0xa4292810b20b2 0x186034865909de 0x7b4343824f14ed) (w 0x1dbc1c8803309ae 0x187c07188512146 0x196450a8857109e 0x1840348a350c3a))) (q (q (w 0x351c42240338052 0xcc04385670316 0xce423806900c2 0x1865008bbd1a39) (w 0x1a6320829f1ea5 0x329c3d583a5145d 0x3fa45de87ef0392 0x90416f901309d2)) (q (w 0x38629485310d86 0x10aa071c6b30bc9 0x19ec34d864f017e 0x187c2d040bf8d06) (w 0x436355825c8203 0x56209cccf7107d 0x1fc7c881392196 0x1af4205863901aa)))) (q (q (q (w 0x214c05b88510d56 0x38c1fb40d5821a 0x158442980d50472 0x3d206ac855021a) (w 0x38b4071c42b0b16 0x47c2fe8dcd1bde 0x2c5207ac4c513ae 0x1ae2086c3670ac2)) (q (w 0x43442a413987e2 0xf3c5cd40d581aa 0x28ca06ac0d510aa 0x156c4c0410d997e) (w 0x3ce40aec83f02a3 0xe4442889ed109e 0x212405b8ddf1b2a 0x354292852f10aa))) (q (q (w 0x656325885482bf 0x2dc0d9c4451ca9 0x36546ef8cf902ba 0x3c3558d8707c6) (w 0x13146d689710226 0x36b407a88530a4a 0x1aac05b84c512e2 0x35442b88490a4a)) (q (w 0x5760ca885502be 0x7dc3bf8be11c3d 0x18e418f81d113ea 0x398442741d1855a) (w 0x214c41981d1108e 0x215406a815d0a4e 0x179c427415d832a 0x39ac47141d19e56))))) (q (q (q (q (w 0x2eac6ca41d183a2 0x14940e88d57118e 0x65442a815f01aa 0x355c08540d582ba) (w 0x21540ae80d5099e 0x2dc006828a81ab 0xe641a5400d8d56 0x38b41d380e28217)) (q (w 0x275c08f85fd1b9a 0x13146ca89711b5a 0x38e42486ab016e 0x47e4268d2b10ad) (w 0xbfa0aecad91521 0x18e441f83450aaa 0x5744298dff094a 0x47c41180b710a2))) (q (q (w 0xfe2090c84d0242 0x47c2718853009e 0x1494071884d0242 0x423a027c6ab01aa) (w 0x129c2c0818b174a 0x15dc38382bf0856 0x1732071c84d0a4a 0xd141a7800d211e)) (q (w 0x34ec42b8853094a 0x2dc42880e3109a 0x34ac31a885681c7 0x13c42680e309c6) (w 0x27c2027c0d5016e 0x13c42a40d595aa 0x38e0da8546809f 0x2fa08fc70909c1)))) (q (q (q (w 0x81a05fcd3f0c3e 0x3d2090c3c5079a 0x13144b88dad192e 0x1b3405f40f58d66) (w 0x7e00f83a4817f 0xe9400f810305ed 0x291c1058d4a82bb 0x6d61cc89d882bf)) (q (w 0x7ca0e8c6411385 0x21120f9c23b04b2 0x13e42a80e5009e 0xe1a103c0e51089) (w 0x87e1ae830b06c6 0x10aa118cc55044d 0x2a745d742419242 0x136426e86d70d1e))) (q (q (w 0x9660838a11020e 0x1acc262815f0835 0x1a940288e3e82bf 0xb5a028cb651416) (w 0x9a402580df052a 0xe341ae873504ce 0x1c3425881b91666 0xf8410581228097)) (q (w 0x99e028818684bb 0x50c727845f05f9 0xf84357862719e6 0x267c11942699c42) (w 0x1fc02b83ed02ae 0x6ac743826680af 0x2d947ab86b312fe 0xb2433e427b89fe)))))) (q (q (q (q (q (w 0x80c08686570c52 0x1b7412d80970bea 0x2341cd42958d66 0x8562f482151932) (w 0x24d40a186a11b71 0x89a15fc3e10d5e 0x16fa161c1f704e2 0x31c32542c583f2)) (q (w 0xb5e4298855059b 0xb5a13cc279109d 0x103216bc8551e62 0x21a2027c2d7009e) (w 0x211216bc8d70caa 0x91c85942e7972a 0x18ac358820b00ea 0x7944c542478b12))) (q (q (w 0x1d41ad82b916be 0x82c214858907ca 0x4bc1aa41e58d62 0x364408186d11776) (w 0x1e4c3cd85d511ea 0x23d42ea816a8573 0x18ac2e442f7a222 0x434217ec5890416)) (q (w 0x1e3c36c42ff8336 0x42a18cc6c3122a 0x2f5c7f782f904aa 0x82c7bc410b8672) (w 0x363c00b84da84ab 0x12e408382c1028e 0x5e52285330846 0x82c188808b0401)))) (q (q (q (w 0x4282045c6b1084e 0x139a160c1ab0c42 0x26842e6431f939a 0x5561ae81551d0a) (w 0x2dc02782571095 0x2da44fa425790aa 0x214433a82ad0c72 0x213c0728845016e)) (q (w 0x214c12b88551cc2 0x6060c0885081cb 0x214c05b85c710a1 0x159a1a5d0fd04af) (w 0x20c00742218442 0x20405d4083811e 0x212a040c56b0f7a 0x1384072408f809e))) (q (q (w 0x215452580bb90aa 0x2fc69f435b81ca 0x3941c580ba817f 0x9c11e436390aa) (w 0x13ac15e824d03ba 0x1a941758203014a 0x3ec187830b0d3e 0x407429283451cb6)) (q (w 0x39435683cf0ace 0x2134013c85506b6 0x215407280bb0e0e 0x42e083810a814b) (w 0x39432c80a51092 0x13e2052c3630d86 0x36c408180fd1dc2 0x7762b385310f7a))))) (q (q (q (q (w 0xd8c7d680271091 0x9c33a88ae804f 0x215405d8707014a 0xd6c09e823901ca) (w 0x215407280bb0e0e 0x1cd41bb8cd4804f 0x7d4188830b0d3e 0x62c6908bf116e2)) (q (w 0x2824356890f1a8e 0x215437d808f004e 0x2960ca884501ca 0x21b43618feb0101) (w 0x7d4504830b06ba 0x277441f40bb96e2 0x2ec0c5819b1012 0x2154384890f109e))) (q (q (w 0x23c0138a0901ca 0x20409f82f48177 0x13e485e89370c86 0x29405d88a90792) (w 0x2060ca808f004e 0x2154040870b1099 0x1bec4ba4081908a 0x4ac0988416814b)) (q (w 0xb8c3fd40bb950e 0x8e64e788ee8257 0xf2405d84f9027e 0x23c01381950102) (w 0x39432c82e70103 0x298442340bb90aa 0xaf642a86ad01ca 0x363c2118643126d)))) (q (q (q (w 0x159c3de87df0a62 0xaf20eec19d03ba 0x77442b82bd8102 0x2ec0478195004e) (w 0x179c56988ae8177 0x1c1c35b41dd805e 0x7760ee88b111aa 0x2040ee8559004d)) (q (w 0xaf442b80e50d5a 0x9e42488550176 0x62c426870712a1 0x39442a8017108e) (w 0x14ac29280810176 0x6544788107151e 0x23c01384b913e6 0x9e1e78e54802f))) (q (q (w 0x2152040c85501ca 0x2b0c425408f840e 0x7e457940bb809e 0xf2427984c1000e) (w 0x2ec02780171096 0x2040ca83c9217a 0x1e0b8804f1096 0x5e42a8d5701c9)) (q (w 0x1e04780070b9d 0x22e4047c5f31ca9 0x1c0728855002e 0x179c2f988b0802f) (w 0x215400b85591caa 0x2124040800701ca 0x215429b80e4800f 0x1e0038017909a))))))) (q (q (q (q (q (q (w 0x212c0038a1513e5 0x1592003c017009e 0x425200bc5671c36 0x40045e7819b0566) (w 0x1ee479a80fd08de 0x5ac3c0899702b6 0x1de43be877f0e4a 0xacc335404f90e6)) (q (w 0xf645f985951212 0x1c7c3d88783090e 0xbec2e988e88103 0x20419540bb800e) (w 0xbd407e82f30036 0x1a4478584c28103 0x3960eb87610b0e 0x1a441598f0b18cd))) (q (q (w 0xe542ca85930cd6 0x2f3c20180451212 0x394439808100be 0xbcc17a801b01fa) (w 0x13c36582df1e42 0x14c415c4081890e 0x2047eb80bb07d6 0x121c02786cb1b1a)) (q (w 0xbf2040c4870dd2 0x214442780bb8d62 0x6543058598832b 0x18dc83382f30d1a) (w 0x20624380812036 0x77602f803f0805 0x206099808110a5 0x81e1e6805f0805)))) (q (q (q (w 0xbbc02786cb15a1 0x214c24386392036 0x208c42680810266 0xce0198848809f) (w 0xcec5154081800e 0x20fc404835d0f42 0x62c2438a2310a2 0xae642b8cdf0336)) (q (w 0x5ac26985e10c61 0x2f3c7eb88f50a52 0x121c15280691446 0x41ac36180710fba) (w 0x13c15c8a15140a 0xdca034c853108a 0x13c034819d152e 0x7143648c2080d3))) (q (q (w 0xf142438ad11fae 0x337c0c8819d140a 0x2f3c31c89ef086e 0x13c0348cff00e2) (w 0x4a4308404f90a6 0x30d431f86c9153a 0x5cc37c86f7133a 0x13e027884c80d3)) (q (w 0x71614f900d1b31 0x1d640d284770455 0x21c45dd80690eee 0x7143ee8a07020e) (w 0x208a0d2c0710d86 0x4c3db404f809e 0x9b4474401387b2 0x9b630b88568457))))) (q (q (q (q (w 0xa7e5dd887b17d1 0x8ca152c5291fad 0xb4452386271286 0x23a441089410416) (w 0xffc02c83911f42 0x361c1e08acd0806 0x215a119c4c50d66 0xaf607d82b99d9a)) (q (w 0x31452380a70c4d 0xfb410581b902be 0x10ac04f88e91042 0x14044bf8dcd0aaa) (w 0x11cc24586b31b0e 0x29e26283f50466 0x2c12062cba511b5 0x19c16b8bf307da))) (q (q (w 0x5340a3869300be 0x15847668fa501f6 0x15843598d87018a 0x29e0538845099e) (w 0x2114062c09f10ad 0x6e61e08d8682bf 0x236c7d0839107fe 0x13c26785610d66)) (q (w 0x2ac41094233831e 0x8cc23988db0a86 0x133c2b0815f031e 0x13c053818b009e) (w 0x198c3028252814f 0x213c31b85890c56 0x3f644288397032a 0x65431b891e8467)))) (q (q (q (w 0xe5c2034253820e 0x2124083823304a6 0x2112053c84b014e 0x94e0278233813e) (w 0x28a2168c09f1139 0x6e67d083910372 0x3c84021821d1251 0x70c51c884910e2)) (q (w 0x6e2021c2ad1f7a 0x10c42581b98d5e 0x13c053825310a2 0x155441f404390ae) (w 0x94e32a883e814f 0xb9e428824707f1 0xb9c42282a904a5 0xdcc32e89368553))) (q (q (w 0x212a173c6c30db2 0x145441f42a98552 0x91c61e42fb90a2 0x1e1408382fd9182) (w 0x1b4c42282fb015a 0x1b0c503804f0552 0xb9e02182e70086 0x7748358e8d0fa1)) (q (w 0x122c56681b50ef6 0x41c5dd86c3140e 0x2eec442836a83bb 0x1b0c503810709be) (w 0x211417d80ad05fa 0x1b0c02782a90da6 0x12a42be42fd8086 0xc642d588150a12)))))) (q (q (q (q (q (w 0xb8c1a4888503fe 0x66447a8b590e22 0x281c17e8367031e 0x1b4c2b086b50d86) (w 0x1c02780430552 0x21420ffc2e70316 0x251c4b8854106ae 0x3ec7b282a9898a)) (q (w 0x29ec36d42e7a20a 0x1314038814901f6 0xbf4034825285fb 0x7fc02782e70d86) (w 0x7740d242fd8086 0x69602785611092 0x14d411282f10da9 0x1c8c3ec8973008e))) (q (q (w 0x1de43be87a70f7e 0x281c36d80fd00e2 0x692023c0710fba 0x10c02782e705fa) (w 0x236a021c84b03fe 0x15840ba80fb1d9a 0x36c4c141a5899e 0x2124083817483bb)) (q (w 0x17c3a34175834a 0x7fe15e81a5829a 0xb9e4c8878d05f1 0x4840a642f1857a) (w 0x1a1436485b907f6 0x18e417780ad0902 0x212408381a485fb 0xb9a0ffc2fd03fe)))) (q (q (q (w 0x5d40ff82f11eca 0x5d6021804f1096 0xbe20ffc465118d 0x16ea178cf211e76) (w 0x247a0cbc5b9032e 0x3b3442442fd8c72 0x3ec08388db0677 0x13c425856105fa)) (q (w 0xb7c0cb43578086 0x2b21adc2f50d1a 0xd8e31c835b1486 0xd8a168c2d111a5) (w 0xae40ff436385ce 0xb441b180fb020e 0x13c0ba8357031e 0x5d60218cff0086))) (q (q (w 0xb42162c3cd0589 0x41c4248bcb0572 0x1fea15cd10501f6 0x77431c82c505ce) (w 0x7fa1abc0070ac2 0x3ef21b1c2d11d9a 0xd8c15690051fee 0x40c07e88db0e4e)) (q (w 0x7741ab80fb020e 0x1c31c82c50ac2 0x52415e81fe83bb 0x63c03482d110e2) (w 0x13c03882b903ba 0x10c67f81750086 0x1a600385eb0087 0x5d63b68ed50e45))))) (q (q (q (q (w 0x10c03486a71551 0x245481289c683bb 0xbdc003845b0032 0xae65dd85610a8a) (w 0x2f9c237865b0809 0x1f643bc801f0a6a 0x640a782e30f56 0x1834303860f000e)) (q (w 0x2a3c17a82f905c2 0x2eec2b082b90672 0x7e021804f03ba 0x2b1c19781410b5d) (w 0xf2431c8fd30436 0x1c021801900d2 0x1002034c01f0206 0x7763188a4d175a))) (q (q (w 0x27e417b81310f11 0x77210dc6c3140e 0x77600380190fba 0x29343bc860d1541) (w 0x281c02f846f0f12 0x1b940ee42b98d86 0x6410d82b90fba 0x86e003845b0d86)) (q (w 0x20a416f87cd0da9 0x6436d81dd008e 0x71422d80fd0206 0x1c36180710fba) (w 0x11c27d873e808f 0x11e07e81030436 0x53c5ac88291229 0x13c2b086c3008e)))) (q (q (q (w 0x11e021801f00d2 0x3fcc039813703b9 0x64361845b1fa6 0x25ca027c0070792) (w 0x13c0234137883e 0x7c08180fd00d2 0x50409b401f8086 0x7e00f88528087)) (q (w 0x3ec0838ecd1185 0x13e0b988f4808f 0x13a421c88290fdd 0x4d43bc4069a026) (w 0x1b0c36d80690376 0x4de03884590baa 0x5060a6804f0291 0x24fa0b9c2710fc1))) (q (q (w 0x1514578895f1106 0xf241c18ff300e6 0x3a4433b41dd9776 0x41747b4868f17d2) (w 0x1cc0ee84230206 0x3b7c1e483831fe6 0x7e00f882283bb 0x257a10dc6b30445)) (q (w 0x24dc31f81d117ee 0x7140dd41d19776 0x3ae3618a0701d6 0x421a0d1c1a3029d) (w 0x348c44f41c5826a 0x1b40cd814c8447 0x7643518b508573 0xb4c2428235004a))))))))) (q (q (q (q (q (q (q (q (w 0x2114012c20b084e 0xb2412a880a83b3 0x29040e082370aa2 0x16402f806717e6) (w 0x109c15c814d028e 0x52c24c8400846f 0x1fdc5be8a4c8573 0x4c23f82b908de)) (q (w 0x3f40c1839119b6 0x19640ce82370206 0xd0c26281d9109a 0x71a009c4270416) (w 0x1b2421586f30c4a 0x11cc16a84310a12 0x288c66d8df91022 0x133c44f82230322))) (q (q (w 0x94213820b0686 0x71e79c884c8307 0x215c42880130306 0xa44264013803e) (w 0x4e42583f50026 0x1bac2a180d50769 0x215c32a801f0e02 0x214401286b30416)) (q (w 0x3fbc42740d5803e 0xfd438083251092 0x109c10583431a22 0x214406a8857003e) (w 0x1c2f5884b0026 0x7d41e08b4a8027 0x7041c882251452 0x1c430f876f2146)))) (q (q (q (w 0x1c43ef821081ab 0x60e0e58a411526 0x299441f901910b5 0x2a4c0fa81830322) (w 0x213400f80d5109e 0x84642588510026 0x212c0dc80d504f1 0x4c00f88510422)) (q (w 0x1b44371401390ae 0x1c2f580128373 0x114c13f89248027 0x2d4c49b88f50a52) (w 0x8463618df91446 0x982111c7bb0b21 0x76442542378fee 0x9e608c81d990a2))) (q (q (w 0x3474341859518d1 0x93c16482f3092a 0x38fc12a82dd0d46 0xd1443286050872) (w 0xd341a486d9122a 0x1c4c44f88f5069e 0x2324213820b004a 0x196435a827911ae)) (q (w 0x4c36186d3003e 0x3fa40dd4279800e 0x11640e586cf057b 0x42c411342c580e2) (w 0x382164c6c317de 0x4640dd8be90d8e 0x1c416484590422 0x7043028d8285ef))))) (q (q (q (q (w 0x6ec46a8fe92026 0x1c41648459058a 0xc9632c82f711ae 0x196413c82f71099) (w 0x7a13cc013003e 0xb7471f41d983b2 0x3ec273434385ea 0x82c47a83450686)) (q (w 0x37fc2b082d7098a 0x42a16bc9150a4a 0xb5c424410b8d86 0x100216bc6590216) (w 0x16542379139007e 0xbe43bc8d1d05c2 0x10e4171854505ea 0xd0e48a86c30db2))) (q (q (w 0x77e21381df04a9 0x1f6c29a842114ed 0x77c46587cf0efe 0x233443188f50692) (w 0x37fc21c810b05ae 0x76436c891505c6 0x4c361801f0cb2 0x1a420ecc2790ac2)) (q (w 0x13a43f4858701d2 0x6ec16f8bbb17d2 0xb2422c86c3058a 0xaa420440e980e2) (w 0x212c074814101f6 0x9e4009801f0cb2 0x60a074c1d900e2 0xd2468e8f8306d2)))) (q (q (q (w 0x1b6447a89150872 0x1c422c82c901d2 0x1b0c00f865903b2 0x4bc0dc40e98026) (w 0x15145dd81ba8307 0x7662e988508373 0x60c19241df81d2 0x4dc0dc42558cb2)) (q (w 0x158403882c90306 0x3a400981df04aa 0xd0a09bc01f0cb2 0x93c7bc41df9776) (w 0x219481484270416 0x23d408c882911ae 0x1b0c36c89150872 0x60e32c818303be))) (q (q (w 0x1a3c4fc8f6b0631 0x40a43ce8127027e 0x23d41a483431052 0x1b0c36c89150872) (w 0x42c0c1856104ab 0x6412a410b8cb2 0x3a409b810b05ee 0x4c003801f0cb2)) (q (w 0x29f405f86568027 0x187c33d868308c2 0x1c0c10f40bf8822 0x7c41f885705a6) (w 0x222442540e9908a 0x1b2428585850d22 0x2fc6108203109e 0x6447948cdb0b62)))))) (q (q (q (q (q (w 0x26ac267870305a6 0x7c0098df90a4a 0x42e0148694817f 0xfd408580bf10ad) (w 0x1a347218888817f 0x4de0a682f507f6 0x22842c28e451325 0x3ec64883910202)) (q (w 0x142c3798637026e 0x204416a84310d92 0x133c05f889d1152 0x348c29284730216) (w 0x6446fc8a2319b6 0x2134009801f07ea 0x2fe42280c501d2 0x1b0c0dc86a70965))) (q (q (w 0x3a605f8013018b 0x6443de88df01dd 0x3a4080c6c31fd6 0x2fc00985451776) (w 0x237c518891881d3 0x191449b410b88fe 0x14a4111880e826f 0xb7c7f4901317d2)) (q (w 0x293431888028307 0x2c8436d85290242 0x3f408181071fd6 0x6ea090c6c30216) (w 0x4dc0c181210202 0x42c07e81071fd6 0x4c05f80e90d86 0x1fe2074c01f0cb2)))) (q (q (q (w 0x504033805f0a8a 0x19141a9893e80cf 0x124a033c0670203 0x81c5a4807308a6) (w 0x1f2c3938129079a 0x42e080877d0ef2 0x312074c0e91099 0x93c50d406780ce)) (q (w 0x153c85a8c350216 0x41c08180fd1092 0x1584425870d00ce 0x4c00f865901d2) (w 0x19e42280bf0da6 0x2fe138834d1f65 0x2fc0ce8bfd0349 0x3a63538c70818b))) (q (q (w 0x42e23781490276 0x1ca408580030009 0x16009877d0ef2 0x1914085c0db0df1) (w 0x19c00980c50243 0x165dd8005000e 0x4de0c7817313a1 0x84c42b85551b6d)) (q (w 0x212426c8525218a 0x19c00f884d04a6 0x2ff442582f50d1e 0x19c0628137000a) (w 0x1eac1d240058026 0x40a480082b9142e 0x309480e86e10692 0x67407e8103020e))))) (q (q (q (q (w 0x25ca062cf39017e 0x1c9c23783cd0786 0x39d209bc7790f56 0x17c447876b2262) (w 0x17c38c814a80bf 0x309412882f30d1a 0x3f40818f39018a 0xf344b9405f833a)) (q (w 0x5ce3d58727018b 0xd2481486e1142e 0x60e1b6837301b6 0x212209bc1370ef9) (w 0x212c42681a584a6 0x1402f81071bfe 0x7c32c801300ce 0x17e1298408800b))) (q (q (w 0x37fc08c884b109a 0x1964033800503be 0x190c49e4005803e 0x3b7c1488fd51586) (w 0x1c1400340679fe6 0x6411c806703ba 0x60c00341df800e 0x1a3c0218b388307)) (q (w 0xdcc12882f318ee 0x40c76f8183129e 0xf2400c806703ba 0x4fc5614043800e) (w 0x19640ef82390086 0x16009801f000a 0x10e0e189911f79 0x52416180e90ff5)))) (q (q (q (w 0x99a021c04300e2 0x10c00940678aaa 0x31bc15b4043800a 0x122437a83c302ba) (w 0x30d42b58bf30572 0x2a1c09b900105be 0x8c2074c0710586 0x16dc379413797b2)) (q (w 0x1e0c15b822702bb 0x4dc36583cd111e 0x1c408180fd0586 0x1e2c15b86f48307) (w 0x25cc3d187ad0e36 0x4dc16f8183177a 0x40c08380e90336 0x3a603882c301fa))) (q (q (w 0x2f643be8a9302e5 0x3f4081810700e2 0x236c1b1884c826f 0x3a408380fb186a) (w 0x1c416181370cb2 0x1c6c3d580c481d3 0x2ef427487e90fde 0x4dc16f80e917d2)) (q (w 0x3f408181070cb2 0x25ca062c0710586 0xbcc3d6868902ba 0x3b4c1128c77065e) (w 0x41c06281c30d32 0x3ef2062c0710206 0x1c7409b81c30546 0x10c03882c3018a))))))) (q (q (q (q (q (q (w 0x7e0028013003e 0x17fc29c842f0cf1 0x1400f83c91406 0x8a2002c8230026) (w 0xbb43b240138d86 0x1d6c279401f8d66 0x42c44fa40438d86 0x2fa2062c6c317de)) (q (w 0x13c0d040e181c2 0x2ca43ac84f900de 0x1694516877720d6 0x642ea893701c2) (w 0x10e4009404f800e 0x271c48a82e30692 0x3843be401391ea 0x38600380190baa))) (q (q (w 0x203c03782c312bd 0x19da037c073087a 0x38403781cb1fd2 0x3fcc1c180730f72) (w 0x10c1e480070032 0x31ac40d406f8792 0x1ce4098817103a 0x1994070c6370329)) (q (w 0x1e0c27e8df10566 0x38437c40e98eee 0x3a42418a2302d6 0x51409f804881c3) (w 0xf4c36a856701d3 0x161c5f080b303fa 0x123439d87690f5e 0x75c07287610ece)))) (q (q (q (w 0xbd4195801b01fa 0x30d416f8f2105e6 0x38607086cb1b1a 0x39627e848f0cd5) (w 0x4de46a809f11c5 0x257c09486c9191d 0x33423e8a890296 0x198c33282b3019e)) (q (w 0x1e5c3c1877909fa 0x91c42840cd8eee 0x33e0708659026e 0x654577865f109d) (w 0x33c137865910a2 0x3f6c5f0866a819f 0xacc21a8d5c81c3 0x257c7ed80e10b2e))) (q (q (w 0x4de3bb87830efe 0xd540c8812d028d 0x74c3fc8137132e 0x1e5c17a82f90d1a) (w 0x33c5dd81378eee 0x104068415d8c7e 0x357402d82ff0876 0x2f8407082b30336)) (q (w 0x1ddc3c1877f12be 0x143c01c81768083 0x6446fc812d0296 0x1e5c020899706aa) (w 0xe63be87770e4e 0x7f41e980b30091 0x1ecc391873d0083 0x12652687910eda))))) (q (q (q (q (w 0x1cec3b487af0081 0xacc3c18781111e 0x12424186090cd6 0x37c41108145027e) (w 0x3f401c8c35020e 0x33c31f815d0206 0xd142894041800a 0x1064288041132e)) (q (w 0x1a2416f8d8d026d 0x1b2c379404985ea 0x12407e81030072 0x37c418d87d28073) (w 0xe423c815b1b1a 0xe600280cf0082 0x1060a3803b0299 0x2324024c4291c2d))) (q (q (w 0x82c42b809f115e 0xe400288510c6e 0x22e41b188ae8167 0x38616888c881a3) (w 0x284096c1ff1179 0x247c07d810701a2 0x1401c80e10166 0x2ce5218d988073)) (q (w 0x882068c641123d 0xcbc3d983d301d2 0x2f9c0838423149a 0x9f4139866908f2) (w 0x1464068908104ee 0x33b433140d18c82 0x34408540e98c12 0x1406780390c82)))) (q (q (q (w 0x2f8201cc845000e 0x12442340cf8d92 0x126428820b1096 0x33c2b540d18c6e) (w 0x344802877f0de6 0x3a0466440cf833a 0x22c446a842915ba 0x22c209bc0bb1196)) (q (w 0x4dc03980bb012a 0x1ca482a813a80e7 0x212c62c8846826f 0x34448f415b9092) (w 0x3b343f988ac81a3 0x165c30286e70e2e 0xbcc0eb80e90742 0x29f44a986c10d0a))) (q (q (w 0x56c424846b0de6 0xd9c32c86b511b6 0x18dc67b8637000e 0x1eb439380370ec6) (w 0x40143bf877d0ef2 0x40c07e80490c6e 0x214406880fb020e 0x1401c821d019e)) (q (w 0x1c0518844806f 0x234c01288a88073 0x1442988510072 0x2cbc6f04025806e) (w 0x24140918ce50d46 0x21ac21483e10416 0x12645a88e5119e 0x136c1c88ec70829)))))) (q (q (q (q (q (w 0x1641df8bf301da 0x41c0a681470082 0xf842138c971092 0x124428884b108e) (w 0xa5a024c19d1e72 0x254041814d1e32 0x2b747408cc900b2 0x233c46c8429008e)) (q (w 0x36a2023c8b511da 0x44ac2ee40958aaa 0x1abc213820b092a 0x212c023884707c2) (w 0xdc002804910a2 0x291c0414025804a 0x28c44d40378afe 0x12632f88be808f))) (q (q (w 0x9600385eb0049 0x2112041c005108d 0x32fc71f40cf85f6 0x3a6119884c81a3) (w 0x12543518ab51089 0x10a4357824f0416 0x331207ec85107c2 0xbd40ce80730d12)) (q (w 0x13bc4288bfd063a 0xb7406840739e26 0x12410588611eea 0x3f46ff8073020e) (w 0x20c1f0824f192e 0x96002802510a2 0x1ce11580b11095 0x9642b8007004a)))) (q (q (q (w 0x2a42058c55b1215 0xd740d680b1047e 0x212440487d7107e 0x28c20490690cb2) (w 0x3a44228007000a 0xe8c76140b1992e 0x1b242b58f290ace 0x3b47ae87c10d22)) (q (w 0x53401d841705c2 0x1eac0f587df028e 0x10240ce82050fb2 0x940588c97000a) (w 0x3e201dc8510106 0xf8457086270756 0x32aa074c84d1012 0x3a2076c18f0536))) (q (q (w 0xec7b286b321f6 0x214404180b1192e 0x28c4504025804a 0x1cc01288568077) (w 0x152a012c857000e 0x20fa039c19d06f2 0x211c14380f516f2 0x28c42e4083800a)) (q (w 0x18e4173835a8163 0x220c01f83d481d3 0x120c23c80b313aa 0x1420480e905de) (w 0x2a044f140b3804a 0x136c26c84350a4e 0x23fc344868f1fd6 0x2cc01c40f5820e))))) (q (q (q (q (w 0x19c44258083000a 0x28c44c4039800e 0x84041884a8167 0x3f642480f9800e) (w 0x9407e810705f9 0x41c4dd80f481fb 0x3e400380fd008e 0xe600280250072)) (q (w 0x51c02081370ef9 0x10240ce8bbb17fa 0x20c79c84ef017e 0x1a01cc0250072) (w 0xe601c85d90c2e 0x11e44c809f115d 0x155c17a40838142 0x10bc3e9409f820e))) (q (q (w 0x41c31c82e7019a 0x424c04a889e817f 0x11c42980a30162 0x342c2178bf4812b) (w 0xbbc22486850d92 0xb9c05f827103f6 0x4152058c007020e 0x41940f840bf820e)) (q (w 0x1f543d8868b0c86 0x1c9c391871f0ee2 0x1041df809f017e 0x3a2020c107029a) (w 0x1c04a86390216 0x141c37888fe812b 0x41c429803b2126 0x2c4559403b800e)))) (q (q (q (w 0xec074824303f6 0x2dba01dc007020e 0x27e083803f0b3a 0x42404f81210541) (w 0x62c04a818d0076 0x4b408384ef0082 0x7fa01dc0070106 0x7bc07080190042)) (q (w 0xee003803b0083 0x14347ec87ab0ad1 0x296204ac1070efa 0x2c60838ed30aae) (w 0x19140fb80db0c59 0x70c7908094817f 0x4b454080bf0162 0xec00380410106))) (q (q (w 0x20c09681071376 0xee003803b0082 0xd3c4e884630569 0x51c0a6813b00c6) (w 0xf52031c0010006 0x20e0cb8e750c86 0x63c09d80150d1a 0xc0008f5100c6)) (q (w 0x1dac3be87b50e52 0xe5dd87770f06 0xfc63888590b79 0x1a34170872700c7) (w 0x2eec3be800305ea 0x2fcc03b81488007 0x1a3417081cf00c6 0x27440cc82f505f2)))))))) (q (q (q (q (q (q (w 0xe001899117fa 0x1dac3be87b50105 0x13bc00140638eee 0x175c46a40778076) (w 0x1dc07d833b115e 0x52401e8b6e80ef 0xc740318c89007e 0xf62c284ef1776)) (q (w 0x17c45780a11179 0xec03b803d1bfe 0xf600280250072 0xfe322834d0df1) (w 0xfc01e81070005 0x1401c803b09de 0x5ec003403d804a 0x41c01f800280bf))) (q (q (w 0x1c01e805f0032 0x1401280390076 0x22ac10d88b08007 0xfe0448848807b) (w 0x22ac01e8bab1f41 0x39201fc84d007e 0x18e458186690866 0x141c326405f855a)) (q (w 0x1c042828d110762 0x13bc423805f10a6 0x3b4426877d0f96 0x41c87d8f210e6e) (w 0x1c01d80bf007e 0x27c52087268077 0xec0e585851ffa 0x41c79087370efa)))) (q (q (q (w 0x34c00380bf007e 0x9401c8003000e 0x1bca001c857000a 0x9632281f72072) (w 0x23d40b58641126d 0xee2a28bbb0073 0x281c3f687bd12bd 0x64461a8f4d015a)) (q (w 0xc36180cf0422 0x17e5dd851a807f 0x18e8358eb520ed 0xfe0018119007d) (w 0x31142a2805b065d 0x33fc07788190846 0x288c61a87bd0a62 0x361a02dc1911bf2))) (q (q (w 0xd742c2830b034e 0x20fc422884f0d66 0x33fc429802f1096 0x14001803f108e) (w 0x1814169867c80ef 0x3bc59089c71142 0x214c31b825b005e 0x14c467f893708e6)) (q (w 0x37e45118c350f7a 0x1b0c7f580770322 0x14001803f108e 0x8bc328838080ef) (w 0x21245528b070c2a 0x3fac20485450076 0xfc03b80030d86 0xfc3618feb00b6))))) (q (q (q (q (w 0xc08c80050006 0x108c294891480b7 0x23d45a9805f065e 0x3fac2ea81190b1e) (w 0x103a03bc6c30522 0x243400a40838a62 0xfc03b805a802b 0x232a01fc003000a)) (q (w 0xd444c405b83ca 0x27e2ea81b8812b 0x2134050c0351089 0x28c43098c828163) (w 0x1c67f80b0817f 0x33604a88ae8163 0xc00280b1019d 0x257401b40b1807e))) (q (q (w 0x232421483e10416 0xde46b88af113e 0x212a02dc05b1199 0x10a412e40cf8112) (w 0x18dc06788c11176 0x2b8431340d3926e 0x10a456e83e11616 0x211432c805b10a2)) (q (w 0xdc42380d314d6 0x16e002803f0006 0x1402d80a1006d 0x1a01bc03f000e) (w 0x22444d405b812a 0x75a050c035113a 0xe441e08a5716de 0xefc7788e350832)))) (q (q (q (w 0x41c255825b00b2 0x1de43b1876d0282 0x41c2a281011776 0x214c426805b0142) (w 0x1c002803719fe 0xde058803f0006 0x1df439383d103b1 0xd4c48d8015024e)) (q (w 0x23d434784c106a2 0xdc09786c31d16 0xf5a01bc0030162 0x12fc4fc84f30262) (w 0x2a04178405b8842 0x1f6402d8535020e 0x53c503860d0f6a 0xb8c48a8c3b138e))) (q (q (w 0x1102058ccff0d86 0x380c42788f51052 0x271c21c85250d86 0x2124069c0fb122a) (w 0x36e42380070032 0x1edc3ed805b0a69 0x36c5dd85450efe 0x271c21c82e30032)) (q (w 0xfc01b8007122a 0x40a206dc0050006 0x27e447a813f0f3a 0x10e41c183191052) (w 0x1c00c8915138e 0x74c14887f881c3 0x2eec2a282f91a3a 0x24544e384390ce6)))))) (q (q (q (q (q (w 0x1406d80b101c2 0x2c60018037007e 0x41c06dc0cf1091 0x213400288470162) (w 0xb8c17840e1807e 0xce45eb82f90b2a 0x211a072ca810a8a 0x1405880e501b6)) (q (w 0x2134001803701c2 0x33c4234037807e 0x2214746403f800a 0xbe417181cb07be) (w 0x2a3c29985451776 0x33e42480b1820e 0x23d402e82c902d5 0xbe417a81cb02fa))) (q (q (w 0x33c0838bbb0a8a 0xc01b803f1092 0x3fb43f340db800a 0x30fc3d18b191916) (w 0x22fc39281cb0c0e 0xea45038c35015a 0x28432c8cff1182 0x1c0678a3f0d86)) (q (w 0x41ac32185be81c3 0x40406b87d11d1a 0x19402e8ccb1146 0x2eec2a2814100b2) (w 0x214c01a84ab020e 0x14cc16340d7800e 0x1df40e8806500ba 0x35c02ec0ad0282)))) (q (q (q (w 0x38408385451776 0x140678a3f01b6 0xc3618007006e 0xe406640ad807e) (w 0x1740038bbb0a8a 0x2c42a28bbb019a 0xfc05688ab020e 0xdc00380050ac2)) (q (w 0x213201fc0030d86 0x1564427405d8232 0x17401d8853005e 0x31459082bc815b) (w 0x31415e40b18396 0x213a062c84f0396 0x214c01780c51642 0x18142d640cd80ba))) (q (q (w 0x3fa480985250382 0x232c1d6803917d2 0xe63618a07178a 0x281c01c8ea90189) (w 0x1b0c05680fb019a 0x1ac40c403980ba 0x37e42988529188a 0x1760b48a2308a6)) (q (w 0x96201cc039109a 0x2124083852f0a8a 0xea035c1190162 0x213408c806b0812) (w 0xc00280370072 0x31ac46b403b807e 0x14cc49b863715e2 0x3c3c4f1406b8a56))))) (q (w 0x96430681c90976 0x27ec1ee84d909ba 0x15145dd88d500d6 0x232445e81070ae6) (w 0x1401d805d0072 0x211c001803f006e 0x39800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,83571205644313),(2,10201145397),(3,983093),(4,7933059324528877953064),(5,15504023604),(6,136903627268137),(8,7379409264752982679605),(9,37783064393044668296208428),(10,391842306317271045),(11,831929559901807478700528697409),(12,8120885333),(15,118210453405843),(16,139102516093015),(18,6912598057),(19,16712081448),(20,7933054824773782511656),(21,12953264180),(22,139104865656919),(23,132506520821961),(25,7933054824775393484853),(26,1013416027151532104),(27,83566440808473),(28,83568655507481),(30,76472860093842342357401672),(32,9335016339795132284992),(33,562997786875174957),(35,1139520663330553920),(36,8523350634033178116136),(37,1085491218207867025),(38,4362502177),(39,170159794721456186790829793543140399194136),(40,69521425950593788385812521),(41,125908377215129),(42,8449577176790337634356),(43,21925100588709878053125939328728575875412479049768),(45,12027736553254237569049),(46,37782510855595774343110681),(47,37781293329954513201905684),(48,277331514832676017345067860009),(49,4612122915425300455445),(51,569520428081629025429599019049),(52,20771459301727517779307730661254832149),(55,37783064397548267923480617),(57,3579060199204919255065),(58,74357793388417197140197542),(59,37782732329133343320219673),(61,792723704102576168),(62,869261256052768820),(63,84122438541352),(64,968390481539768373),(65,1837537373954220110),(67,16912228437),(68,123709488275657),(69,132506654548008),(71,16712081609),(72,222852783929044282474708008976),(73,68177841938519),(74,8301935619622742589504),(75,110511187370024),(76,309519165554809374606010613785),(77,7379346223155702169641),(78,7379382251952721133609),(79,562985141350416404),(80,557133770665473275101249601600),(81,1139516816717905992),(82,139104932995301),(83,123710025162782),(85,37783027504065619404734508),(87,9335137999664482885833),(88,4612140917177681518622),(89,9334953287750477480000),(90,76473265985273360310304932),(91,2040039),(93,130857387728936),(94,9187280246072656191561),(95,563017030543646797),(96,1153054008711315508),(97,549707644132965457774102315142),(99,925799),(100,77379554494589265062920351),(101,16846086342),(104,968371787963613343),(105,4320650935256072552839493181448213),(106,626470506182461405077612863513),(108,15435751497),(113,123705326968872),(117,309519165185811448785491271710),(119,31133160620332525237403679),(120,14499703845221684592716),(121,563003284970283025),(123,14161494171),(134,135251608567967),(136,1107991071718268980),(138,117107988783156),(139,84122639835188),(141,117108257234996),(142,117107988668468),(143,136905372475432),(146,954845044417790005),(148,1787946096174227460),(149,37781330178401716209352710),(150,954831297166606400),(153,1080917241782345753),(154,119989651124396285650870303),(156,1153058410315161640),(160,562966997529427976),(161,9076807008792956420254),(168,8449613206687674048671),(170,7600927841068019556496),(175,15100510272),(176,123709488201929),(177,309521885637853974523158036512),(178,74357129229057795260227592),(179,14362312789),(180,37783101263996123733024793),(186,119989650971256303785148422),(188,1157557610485874752),(192,1035896641355964489),(194,67103315809226976193020038),(207,64987622063123753298100356),(209,309519165517816796270934818832),(210,123709487218718),(216,1085491218207727668),(217,9187559539077065277481),(218,382849953690755077),(221,4611974280692464189470),(226,2069021203204600607862933294489631),(227,15032918047),(234,88255311515560969450618884),(237,95118829191208),(240,90718635196456),(241,125905154768936),(243,1044926384022028328),(244,125905692565556),(246,774709854475821097),(249,574473093125196682601888653352),(256,1108013062823149608),(257,11745419304),(258,222105711222816),(260,11208286248),(261,15503515688),(262,8302021238599640670361),(263,968371788164882567),(266,596756620619713267872695754793),(267,1035923583015108649),(268,9150616447001911697425),(269,1139536614907371733),(277,1035945570361876582),(278,74357535124963825403822233),(282,1044931881714614312),(283,1783492530165039182),(285,1044931881714384936),(286,1044931881580167208),(288,1108003719659225247),(290,97867541938228),(299,136905304498249),(301,132506789158952),(303,436884901003075609),(304,1648384541343924302),(305,81922609545268),(307,569519521387264314457717989417),(308,8523404686581333999769),(309,252566972018359216770139103300),(310,117662039375993),(314,4612194986215491715130),(317,569520428339951001953434279977),(320,1035946126091026622),(322,12819341489),(323,1139528917520556191),(324,79171347292193),(325,9076834030386760695849),(329,37782510945688110338940960),(330,4888630231885561420267157672108072),(333,35737282355232),(334,727946524651288886296765857798),(335,959374481158529077),(338,563012082338586697),(339,16509993012),(343,118210453455007),(344,62126769299473),(348,1744467985712698982170746188529668),(349,97318524297256),(351,8892371098201658826910),(352,1013427024818282536),(358,2039921),(359,1324114921134825512),(361,132504104607784),(364,118211392823431),(365,117111478550681),(369,8389140527),(370,1466420),(372,12013690932),(384,1031430429486719028),(385,10268180532),(386,16510337076),(387,9335083923479846879284),(388,103365100077108),(389,1556646),(390,74357498046828092725690408),(393,53332153114656),(395,1013430876330254481),(396,563002736019931214),(399,990909029835964564),(400,14228070487),(404,127008694264015),(406,113260906021007),(408,1107991623889223720),(409,117111747141780),(410,139100906020916),(411,139100905906228),(414,120960574496820),(415,9445854479157917065268),(416,67076048461901),(419,37783101291036415342682143),(421,136905305661527),(428,1107991622749306932),(431,1121494174018994311),(432,117111478493236),(439,8302025743295558443153),(442,1085491218207735860),(444,5838675987),(445,8412152194057900466201),(446,117111478493317),(449,68726389661775),(462,1031441424602669108),(463,68724778934340),(468,1080990919531618505),(469,923348437818286213),(471,70126184003809830262341765),(475,8486470657787709956136),(493,14228103265),(495,309518863433985395795408814100),(500,9076798001593970188423),(504,136904835899432),(520,132506789388328),(526,74357424422001727719497865),(529,224306412503116),(530,128108474212392),(532,128108608430120),(545,125908511367220),(546,8855486620552901754921),(547,13221855373),(549,66800826099900788803485832),(550,2064605),(551,135255299727412),(552,118210990178457),(555,954846692007141400),(558,5192905997880644498999327948660912),(566,454903699236659205),(568,77380587633869974691758132),(584,118207835963539),(587,125906698272808),(590,963886881375723584),(591,35737148137504),(592,1139528366354800704),(594,68727060881470),(596,123709689569425),(598,1107994922492248199),(599,90170222338100),(602,91819019894824),(606,16644751572),(611,118210453405748),(612,9187509990133435932724),(613,117110606078004),(632,3800470679781304901641),(634,12617809972),(635,135250601738292),(639,14899929286),(651,30528587057082367096561705),(655,8191322730618124664967),(656,1139543212245393585),(667,16712081633),(668,3800421132488487018521),(669,562979093499682854),(670,7822320286348798533641),(674,68723033874452),(676,1026889442100944937),(678,12751806599),(679,9445818456958974992544),(684,959335446885081129),(687,127006546477231),(696,9335178524913900683425),(698,8560194564996805632040),(717,864753257372262425),(719,72845639850086446287355944),(729,1013427027099983912),(730,990909030103982214),(738,14362288213),(741,1026937826451808308),(742,104464343310482),(743,10603995201),(745,15502860328),(746,1024047),(749,8265006123022021722152),(751,117108257103912),(758,968391030826279047),(759,67708074105658291420119188),(760,127008023060520),(762,8892375596850195005480),(763,139104932995112),(764,9076766475294918983812),(765,118211795263540),(766,9076834030391190421638),(768,8523364120095532040232),(780,117269936793993214347771920),(785,139099831173160),(789,128108608659496),(791,77380144799411771429888153),(793,117108727029800),(794,16108011645),(797,125904013918248),(809,20771479616322655425964912011175411718),(810,123709488275615),(815,127008962560040),(816,62126769471529),(822,752189108969947268),(823,16712081601),(824,16979533911),(825,68726389481519),(832,9445840983751727153192),(843,118206560108584),(852,103366039478324),(866,9076514185195301314568),(878,118211393167519),(903,7084410009701508612148),(912,222855504085979434330626260996),(913,218254266122244),(915,222652312633348),(917,224851335888900),(918,117108324327476),(919,1139543211977195725),(920,62129655259183),(921,72846488535441621319852238),(922,12953575596),(923,29140078370836),(924,22542538678277),(928,16711663668),(929,3252501),(930,4362559520),(933,1044958823038181577),(934,1153060608666992819),(939,27203708975713964486033428),(942,125907034955828),(945,3252517),(947,3350821),(950,3252519),(953,3350823),(954,1787960941393371154),(956,217707194990636),(958,222105241501740),(959,224854020571180),(963,67076719501344),(968,216060075294796),(972,1035946126091026566),(974,562985691106353184),(985,3252551),(988,222657145061452),(990,68725987041312),(992,224307217989731),(996,1035942826683719814),(997,3318097),(999,68727664844845),(1009,968389382498730143),(1010,328798509677707281),(1013,9076766475296462544936),(1024,20771134768315858466097421907279626286),(1026,97868145918004),(1030,9298023809293376192564),(1039,139100905914420),(1043,135252816330804),(1044,1002760449472315026431040233493),(1048,16510214196),(1056,1085494518218956840),(1087,139101174267956),(1088,391835709717291015),(1091,1040457421426327604),(1092,14429765683),(1093,12617678900),(1097,563005484932964393),(1098,53330676359185),(1135,563003284903239712),(1139,9445818460808271995045),(1144,56630687973455),(1145,84122438606985),(1146,1024062),(1148,117107988676660),(1150,110511187443849),(1158,5838888982),(1161,84122639843380),(1162,1024092),(1165,47833453682713),(1167,7382409236),(1168,135254628819103),(1169,106115691323444),(1170,33854018585810625662386222),(1172,3763397025106856566790),(1175,135252883652780),(1176,106115557081140),(1177,16040779983),(1178,127008023134409),(1179,1024110),(1186,139104932995273),(1195,9150274193224595308596),(1196,7584145478),(1199,3320765255823988736044),(1200,17181909207),(1201,2097401),(1202,117110606028852),(1205,968384434159108228),(1215,135255031505111),(1218,116558232870965),(1219,15089571773478917521414),(1226,123709488152735),(1231,98417364869254),(1235,563005483926495240),(1236,125904350126132),(1238,981901830849675412),(1239,139105066647604),(1240,292768063391260689),(1242,14429864102),(1247,117108257235078),(1248,905311496300560529),(1250,110513871855761),(1251,1024108),(1252,33854018585800178959499308),(1257,74659729681894429093560372),(1264,127008023158919),(1267,4787215711312250152694669764755508),(1269,9335097462319832735908),(1270,463926291520200745),(1273,8322211925),(1276,6107619350),(1280,29140413947945),(1283,68727664943149),(1284,3579060203602160377881),(1285,122060220809414),(1290,8389402709),(1292,14429765684),(1296,454910296508121096),(1298,123160269267102),(1300,328801260268757017),(1302,33854018585804027250196524),(1304,68727664648261),(1307,1107994920008982580),(1309,127008023134343),(1311,14363033721),(1315,14429765779),(1316,117108995465268),(1318,217709342736460),(1320,563005484933226569),(1329,8892344070555909496992),(1330,105559626096665),(1334,563012079385419817),(1336,9076653866058217480262),(1340,27203708975712864504741919),(1342,139103053717710),(1343,68724778934280),(1346,108312969494662),(1349,1751935993403244575),(1354,1126035161941188755),(1356,609136020496080754006671171732),(1371,8302025743298712887456),(1372,118211795779732),(1373,8187813919),(1375,1117010369560707136),(1376,113260906135695),(1380,1026880092225478676),(1392,14430027923),(1394,900799093062967305),(1395,508963388580765734),(1398,135253286338695),(1400,4095641104608263618604),(1419,1564797),(1423,10738671749),(1424,8389435437),(1427,14647097623035779424273),(1431,127005539819679),(1435,9445872513900143747260),(1444,328779816906178577),(1449,68727664812109),(1458,126457260597391),(1465,8389140511),(1467,117106310848599),(1469,25389360857959355314749446),(1471,116558434312327),(1472,1026937271394009175),(1476,12953370783),(1482,136902150586440),(1484,17181909224),(1486,136905372737737),(1490,4362338335),(1492,250093509938992619872183500836),(1499,549493036447866899),(1501,3959857172),(1506,563012082606710825),(1509,62126769381408),(1524,8389361723),(1541,53332421550112),(1550,14831853600),(1557,3726625152843020312601),(1562,483359),(1565,8389533797),(1567,68727060865116),(1569,33853465129440271045066768),(1570,33853243727977340482420752),(1586,14899929301),(1590,68726255427661),(1594,382828510462550021),(1605,55531578957860),(1608,990910129817288852),(1610,454889953395154949),(1625,1153027620096835759),(1627,14899929298),(1628,118211594494087),(1630,563005484866117705),(1631,12819202207),(1635,14899929159),(1641,9445872508951535780027),(1645,53331616145440),(1647,62128917127200),(1653,86867928424473),(1663,8389533799),(1664,1040455223410417817),(1672,139103322218702),(1698,139104932864084),(1701,74357424422001728391020681),(1707,16980582641),(1708,14430027942),(1709,136905708314825),(1725,68726389661769),(1728,136901144469663),(1730,1153058410315260133),(1731,135254360367302),(1734,8188207183),(1744,1112516666678870180),(1755,76473450434700800018342033),(1766,135254360342735),(1768,53332488495129),(1769,905310946544746641),(1781,9999654962),(1791,4362330137),(1793,1031445275242733716),(1806,1107994921686679684),(1808,127008023060627),(1817,131407076245681),(1822,9335137994716412084412),(1823,118210252128422),(1827,1008928926910234782),(1834,2040040),(1846,131957436039345),(1848,127006345150630),(1855,119859586490514),(1861,47834258989081),(1862,37782363340203724858834988),(1868,1810557),(1873,118208238657671),(1891,14026547232),(1894,1139534415213011092),(1900,9224480048822248685746),(1903,463918595274121235),(1909,495452590638293065),(1921,88255274414892394825711620),(1927,7583981647),(1934,60478978252825),(1948,6510092319),(1963,14899929235),(1973,47834259382345),(1981,990909029500002437),(1984,963883583378350217),(2017,1035941177416278183),(2033,563005485268770889),(2037,8188125263),(2041,56630956449865),(2055,62126769553449),(2057,8389492795),(2065,12818325536),(2068,222105711403052),(2084,391835709247488007),(2085,319781964573900807),(2086,139101174472756),(2101,8389255239),(2102,68725315878991),(2105,1783494178157273166),(2116,27204041017111690512547879),(2119,88520954478622),(2120,9335137994716411928752),(2128,123705729687700),(2138,106113677393950),(2144,1044962122512343215),(2150,88520953937936),(2155,123705863905344),(2159,74355948470745069173530697),(2167,123705863905296),(2178,328785314934104084),(2184,50033617788953),(2211,752156666665238569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x214c01780351141 0x34c2a283de8077 0x245436c82e30872 0x158436185590076) (w 0x1940ba403b800e 0x12943e08bb70e4e 0x17c3be877f0ef2 0x281c824812b1776)) (q (w 0x380a01fc5d50d86 0xfc07d884f1d32 0x271a01dc03b178a 0x1ffc1e8826104ea) (w 0x1df43bf906b0e4e 0xd441a9891b1402 0x3c7400a890d0982 0x4bc74588f52222))) (q (q (w 0x4aa00ac6c30076 0xc6201dd0490a8a 0x4fc34789f920da 0x1a01fc20500c2) (w 0x3c3c836406b8642 0x5600a806a815b 0x1a421c8829007d 0x1b0c48a86d905c6)) (q (w 0xe400a8846807f 0x560028003006e 0x235201dc03b013d 0xfc45e802f0162) (w 0x16a01fc10711b2 0x2d4c11b89250f66 0x175449b807700c6 0xee01d803f0d86)))) (q (q (q (w 0x28b451889ed11a9 0x28048358801005e 0x12e41a88353117a 0x3c74429890d09f2) (w 0x3a2c47a805d2222 0xee361803b025e 0x13e4329865d2095 0x4fc0a2901313f2)) (q (w 0x23d402f81bb06f2 0x2642ea893700e6 0x2b43618a07109a 0x5a4426403f8076) (w 0x54423803b007e 0xdc00180050072 0x224c64585168007 0xc41140058396))) (q (q (w 0x563a58e328007 0xde04b8e6d0475 0x56201cc8410005 0x214a01dcea30c02) (w 0xe6428884b0072 0x26d46ac80570615 0x82c6808a4701c6 0x6dc01d403f8006)) (q (w 0x19644258003007e 0xe642688510072 0x21aa01dc08b0005 0xec47682c116e6) (w 0xc01c884d0042 0x22c461403f800e 0xc00c803f00af 0x229201fc0070072))))) (q (q (q (q (w 0xc426803b0b66 0xc00c803f00ae 0x18ba01fc0070072 0x6dc3868a630192) (w 0xd3c160886680af 0x21344e388f50c0e 0xac4436405b8006 0x16c07182c11042)) (q (w 0xc01c884d0042 0xb0442e405b800e 0x80202ec0030b66 0x10a404b86b10416) (w 0x1c02e81710022 0xe402d8003109a 0xe42778a3f007e 0x430411d403f800e))) (q (q (w 0x197c03a84671f02 0x18ac358820b0176 0x13bc01d805b8b12 0xc01c803f00a6) (w 0x17e319800280bb 0x119c01d803700b5 0xc024820b0176 0xfc02e862b0b1a)) (q (w 0x1c01c801909de 0x18040ab403790a2 0x212c2628a3b137e 0x186201cc5d30006) (w 0x174c425403b9516 0x12636e8240807f 0xe401f85f10051 0x214401cc5b1006e)))) (q (q (q (w 0x1d5c07d8156807f 0x16e00182930a62 0x11e423d803b2199 0x1e74139805b0ad6) (w 0x25c3de837306da 0xee001805f0316 0x211a02dcb77000d 0x211201fc03f1af6)) (q (w 0x7cc2ba403b8076 0xebc0ab8113096a 0x14c67f88a504b6 0xe401d8037012e) (w 0x20fa01bc003007e 0x2134160803716e6 0xde001803f0076 0x2144063859f10a5))) (q (q (w 0xe401b803f012e 0xde425805b0006 0x1a01dc67110ad 0x211201bc037147e) (w 0x128c14a403f9e72 0x2144063804910a6 0xc3598039107e 0x211202dc03f006e)) (q (w 0x25c0ac818b174a 0x56402d908f0006 0x1ea02dc003012e 0xef40de82bb0b46) (w 0xbac51284e506ca 0x2bb40bf8e470402 0x177c6e683b70412 0x1e641408c651b0e)))))) (q (q (q (q (q (w 0x158401484c500be 0xdc00186b30072 0x20240c9836c80bb 0x17e00180e3069e) (w 0x1acc01c841d00fd 0x2112031c0370006 0x16c02e884d00be 0x16c02e884c80bf)) (q (w 0x18c847815880d3 0x16c02e800300d2 0xdfc473405b80be 0x80c4cf892f061e) (w 0xb4c12d85f5047a 0x25c0ab81590d66 0x17e063885080bb 0x55c4c2805d10a6))) (q (q (w 0xdc35987eb012e 0x17602d80030072 0x17401480090f31 0x16c01b80390006) (w 0x25c0314009909a 0x16c00181b702b2 0x12444b540098012 0x1574723851d1ef6)) (q (w 0x1564410402998ca 0xa1c6e988951036 0x14c65c89bf0052 0x13146e68d870012) (w 0x12b2014c6b30006 0x319454c833302fe 0x248421585fd1b0e 0x37ac35984c51b9a)))) (q (q (q (w 0x361c7e188890b9e 0xc35984c51b9a 0x24844d640298052 0xa44f089bf0bde) (w 0xc2628dcd18ca 0x20fa014c8450d66 0x11ec4044037807e 0x2124605856b0f72)) (q (w 0x246e98289040a 0xc3598049085a 0x85430d8ac88073 0x25643bf88530fe2) (w 0x212450a8851004a 0xc35985030782 0x2439b8bbb085a 0x149c578891e804b))) (q (q (w 0x12dc42484d910a2 0x3ec5dd8737004a 0xdc024842d0072 0x9601480090d66) (w 0x219c15691470ba1 0xea479c886b1266 0x1acc00482bf0286 0xde49a86a107c2)) (q (w 0xeac20982891d8d 0x12401c81250062 0x38841f088fd006e 0xa400186b3004a) (w 0x21340148081108a 0xbd43448aba804b 0x10ac25387108053 0x1ad455b857b0af2))))) (q (q (q (q (w 0xc62aa8995000e 0x20fc01bcb7310ad 0x170c2e089ea8073 0x92418a884f03da) (w 0x5b41938a210856 0x12441e085531a96 0x2b847ab82ed099a 0x21403c8847001e)) (q (w 0x54c4e0884900b2 0x1acc4bf80091d9a 0x3ec014403f8006 0x26c48778809007e) (w 0xc01c8009069e 0xc2014c83f004a 0x6ac359897f089a 0xc600180250052))) (q (q (w 0x39fc1948b2f0185 0x23cc47e818504f6 0x6ac00481530a3e 0x1a94359897f1eae) (w 0xe60018555196e 0x61c71f84690659 0xfe7ab81851cfe 0x12a422580b91a21)) (q (w 0x494011803f06de 0x25fc3528039130a 0x1acc32a8f57196e 0xc0d589950062) (w 0x211401280290aaa 0x3c710828a8047 0x1acc0048003011a 0x215c1ed884c804b)))) (q (q (q (w 0xdf4012819e8053 0xc01184c50bda 0xa402f80a2804b 0x1c012802307ea) (w 0xc0db8450804b 0x9a401280298046 0x552012c0030052 0x940d486dd138a)) (q (w 0x16d2012c0230006 0x31942f68dcd1c8e 0x158401986b3098a 0x9401180070006) (w 0x2a406f4029909a 0xf9c1658ac10856 0x2b84145801f148e 0x3a8c04d800f0952))) (q (q (w 0x6dc4bf8b1f02b2 0x8c01280090052 0x1732012c0030d66 0xd740d482af05da) (w 0x8e00180250046 0x212a012c00704da 0x261c04140298046 0x2434279906d008a)) (q (w 0x9d4030868f05c2 0x271c5a983490a52 0x1b0c47a8937122a 0xc09e8f390baa) (w 0x14a484440318012 0x13c021853b0db6 0x24001813d00de 0x3daa019c5d50d86))))))) (q (q (q (q (q (q (w 0x1de43248a010d1e 0x175403781350fee 0x2447a8351126e 0x2d4c0488cde8073) (w 0xc09e86c31b1a 0xc5c18f403f854a 0xa7c07d85250766 0x5c40758bbb17d2)) (q (w 0xa4018884c8087 0x1bc0094031804a 0xa400487e50386 0xc0298847004a) (w 0xc5c10687328027 0x149441f860510a2 0x245401b89c700de 0x211c00988090962))) (q (q (w 0x84004805310a6 0xc401280070052 0x242ac884f0006 0xd1c0e24013804a) (w 0xa4004900f14da 0x14c42382190346 0x15840098bcb0a92 0x4f435a80250062)) (q (w 0x4e00380090006 0xa43618b530065 0xc65e28008804b 0x211c0298005109d) (w 0xa400180090032 0x16003802304da 0x2435a82190049 0x2d4c53c4033800e)))) (q (q (q (w 0x1b0c47a80ad007e 0xa41528a6d0baa 0x9b401980250012 0x8c4268007000a) (w 0xc401240338026 0x9b40028033109e 0x4c0038023109a 0x15c01c883e800b)) (q (w 0x8c136802910a6 0x211416d8847000e 0xc009800521ae 0x440218808804b) (w 0x945e2884f0432 0x435c13682db108e 0xc35a8013000a 0x1c00480290046))) (q (q (w 0x3bac7f98af08007 0x640018848800b 0xa9a001c0070052 0x9b4001811b0d66) (w 0xc37d833e800f 0xc02984c88013 0x208c003c00710aa 0x1a5c47c863a8023)) (q (w 0x8e42580138006 0xc32012c8570042 0x78c1d684251b42 0xa6001849705ca) (w 0x152017c02f108d 0xc600184c51972 0xa0c22380dd037d 0x12b43e4809d042e))))) (q (q (q (q (w 0x544505826700a2 0x32fc35984c50772 0xce00182e501a2 0x5bc22e86df1529) (w 0x62412582830b06 0xf045b282170b7a 0x1f8c2ad83e908e6 0x149429f8a7d0ada)) (q (w 0x3440fa80331922 0x1acc2628307197e 0xce001861f05ca 0xde26281510a01) (w 0x47400782d914f9 0x26ba01cc003022a 0xe405a86ed03d2 0x3c107881f006e))) (q (q (w 0x20fc0198115023a 0x2cc051804d1e72 0x22cc45786590c3e 0x163401e82e50d66) (w 0x1c0188887099e 0xde0018857004a 0x226201cc0030cc1 0xdc45a80390886)) (q (w 0xc600180250062 0xfd40038033107d 0xd9c42b80d50ac2 0x440ce910501f6) (w 0x3ce442880250062 0x94018801101aa 0x32cc126400790ae 0x1bbc34d89e703d2)))) (q (q (q (w 0x41346698b370e9a 0xc30f87030a42 0x940038844804b 0x166c452400790ae) (w 0x940018442804b 0xc400880070266 0x1c10d884c800f 0x17e2003c26d10ae)) (q (w 0x3617285fb001a 0x32003c00710a9 0xc00980070d56 0xc19a8cd2801b) (w 0x212c052834a8023 0x1e42b8007001a 0x36001875d0e81 0x4e001802b1045))) (q (q (w 0xc17481150489 0xc60018b7a804b 0x14a43b982cf1249 0x159c66d85d50106) (w 0xce361893716a6 0x208c0018e990679 0x337c0194037800e 0x79c142854c807b)) (q (w 0x214a01fc209046a 0xa442380230302 0x1044003800b0412 0xe74012800f007e) (w 0xc0f1849705ca 0x1ce414e8a288047 0x43c000801d0036 0x1de407387430eda)))))) (q (q (q (q (q (w 0x127c14d87450296 0xc038804d220a 0x2c31a80068003 0x131a00dc02f0006) (w 0xb9442588450602 0x133c00d80010006 0x601b8023000e 0x2c00080d90035)) (q (w 0x97c81440018006 0x1ef446f87b906da 0x1e361819d1fd6 0xc0a00dc0011091) (w 0x29fc492401d8006 0x9600182448047 0xc22014c0030609 0xc08b402f8006))) (q (q (w 0x10e001811c806f 0x7a2022c00305c9 0xc19b40498006 0x1460018956809f) (w 0x1d02029c00309e9 0xc27b40558006 0x16e001893080af 0x201202ec0030181)) (q (w 0xc406405f8006 0x18e001881e80c3 0x1dd2034c0031061 0xc43f406b8006) (w 0x1ce001888a80df 0x172a03ac00308e1 0xc1bd40778006 0x1ee00186a880f3)))) (q (q (q (w 0x1cb203fc0031245 0xc4d440818006 0x21600189ae8107 0xa9a045c0031e05) (w 0xc387408d8006 0x25e00183748123 0x1b1204cc00313a5 0xc4b2409b8006)) (q (w 0x27e0018826813b 0x23e2051c00303a9 0xc00540a58006 0x2a600183588017) (w 0x28da056c0031431 0xc52440b18006 0x2d600189128167 0x98a03ec00300f9))) (q (q (w 0xc08d40b98006 0x30600181b08177 0xaa061c00303c5 0xc227402b8006) (w 0x31e00181e0818b 0xcf2026c0030099 0xc1b040c98006 0x33e00181da819b)) (q (w 0x125a069c003095d 0xc31d40d58006 0x36600184ca81af 0x188a06dc0030221) (w 0xc34040dd8006 0x386001869681bf 0x12f2001c0030661 0x26409c40e38002))))) (q (q (q (q (w 0x104406180010e0e 0x39606088448133 0x22a04ccb9d0131 0x22e3b3872b03f2) (w 0x39e211852b0db5 0x22e08280ff0115 0xe4c0738edf0e55 0x23c482485390732)) (q (w 0x39a074c4b90d86 0x11c45c40e78682 0x3ae208803e808f 0x4461882f016a) (w 0x2d606b80d50186 0x1340229023061d 0x20c069800e81db 0x3d641180d38186))) (q (q (w 0x3ac06940f981c2 0x354061883b11d6 0xfc401f80f481d7 0x2d407c85c501d6) (w 0x2e205ac0d50186 0x44618411007e 0x2e606a80d70186 0x16411e841110a5)) (q (w 0x30c1b98299029a 0x2d402680d701f6 0x16c101823480b3 0xc42240b585a6) (w 0x3ae06a86b301af 0x299418940f580b2 0x2d444e889f1056 0x30c208803f01a6)))) (q (q (q (w 0x3d405c805901aa 0x2d455f403f90a6 0x30c00084110132 0xfc07a805901aa) (w 0xc35688ea807f 0xfc46788a50032 0x35402c80b901ea 0x16635980ec807f)) (q (w 0xd1402a409981c6 0x212c573884680ab 0xc340fa8d5b10a2 0x16404c86ad07e2) (w 0x354061800b008a 0x38c075803f807e 0x2d435680d6816b 0x1d201fc0d5007e))) (q (q (w 0x36c0348e1d0196 0x4435980450106 0x43441f40838e02 0x1a403180530092) (w 0x12642b81c70d66 0x2bc84885e90029 0x1345d240158016 0x117434e8074815f)) (q (w 0x36dc33f8d110c9e 0xa6415588070962 0x20941b985550e02 0xfc359804d015e) (w 0x441b380830c3e 0x126c22e40758e02 0x38f459b8d110d3a 0x20e30f87010d66)))))))) (q (q (q (q (q (q (q (w 0x3dc57281651025 0x19fc0c481af08e6 0x32fc147828d00ce 0x20c027806301a2) (w 0x2c02282990556 0x4430f803f0d66 0x20fc1b985550e02 0x215c00a8075015e)) (q (w 0x460248853009a 0x460088039007d 0x1acc00acb170051 0x85a008c0110053) (w 0x27ca01cc06916fe 0x2124008884b16e6 0x4442540498002 0xc4401c80568023))) (q (q (w 0xfc00580450002 0x22c07340398d5a 0xfc2c6807101d2 0x27cc36184b911e2) (w 0x1c1c189884c807f 0x264356804d1b0a 0x8b2027c0110036 0x15e35e8d810356)) (q (w 0x356c45a803f1072 0x2394435831311b2 0x1340058045009e 0x6c04c86ad0092) (w 0x154252403f8022 0x264024800b10d2 0x4401f801b13e6 0x2c02280568093)))) (q (q (q (w 0xd14538404f8d5a 0x20dc31c84a50792 0x356c4238049009e 0x1ab40058045109a) (w 0x6c4f980990626 0x2e0268011007e 0x2c09e80390091 0x314005c8450132)) (q (w 0x21540008a3f0d66 0x3a000c00b001a 0x27a005c09d00f6 0x92006c0e1014a) (w 0x2a008c043018e 0xc2c101820900c6 0x6e02280dd197e 0x213a006c6b30019))) (q (q (w 0x2c427f40258002 0x211201cc6b3013e 0xba01fc84b00b2 0xc0054049818e) (w 0x2e02286b301c2 0x10e00780430091 0x126424800b007d 0x33c063801f001d)) (q (w 0x274021401f81c2 0x13e03c80128087 0x21340008049007e 0x7c03780868093) (w 0x126426803f0092 0xfc4268001009d 0x215a01fc84b0092 0x258437d86ab002a))))) (q (q (q (q (w 0xb6016803e802b 0x2314028801b0bb5 0x215c4f9803b1076 0x1f2c00b401b807e) (w 0x2d4c81480ab000a 0x24dc1a486431642 0x442786c311ea 0x82c0308e70800b)) (q (w 0x1b4c05d8851008a 0x174c18988c0802f 0x144118017009a 0x12740668898800b) (w 0x228a00bc4ef1af6 0x1441580170ba6 0x80c58b830a800b 0xc2c04084b4802f))) (q (q (w 0x5c12680910646 0x2ec2ef80d900be 0xc4c4624017808a 0x229c026883b002e) (w 0x1601f801b000a 0x80c10480630085 0xfc01d8854802f 0x3cc2948c448037)) (q (w 0x1e1c6e8856b007a 0x1b0c01f819d16a6 0x1600d8005108a 0x1442b85f710a5) (w 0x10e38a8962807b 0x1401e86d3004e 0x9e60e84ec800b 0x58a016c02d10ad)))) (q (q (q (w 0x1b0c5a985d5093e 0x6c0028845009a 0x1264a28852807b 0x13e45a80091059) (w 0x405b80090365 0x20dc02280bc8013 0x1240278009106a 0x2dc002803f10ae)) (q (w 0x214a004c001007a 0x26c41f4049811e 0x22e450486ad00e2 0x95c45a404f833a) (w 0x24024804f1aae 0x211401e8005007e 0x39542f980428013 0x24369803d0087))) (q (q (w 0xd7c54280268093 0x1dc022804d0166 0x12441180010176 0x1b4c0214027807a) (w 0x211c00388508087 0x2dc00280270086 0x164228009007a 0xfc424804d0625)) (q (w 0x1f2002c845000a 0x2642a800787ea 0x1403e8033007d 0x3c1048b8919d6) (w 0x215400280450022 0x14009800900ee 0x8a004c001005a 0x1c4238d7b00e2)))))) (q (q (q (q (q (w 0x17545a989150a52 0x4c00486c3126e 0x215401f8005005a 0x27cc01d88c48013) (w 0x20ea008c009007e 0x2e02009c02b08ae 0x174c46040238002 0x8e6bd80231fc6)) (q (w 0x24543fa89a701e1 0x29fc45f827f0c92 0x1c447a8019126e 0x403e8d7b0046) (w 0x24008801310aa 0x2a2004c005007e 0x23b400b80dd0d5a 0x1bfc5cc4011823e))) (q (q (w 0x4433788ed088a 0x45ca83f5016e 0x2427781671092 0x19fa008c03f000a) (w 0x1cd4239805304ca 0x15ac31b807f06ee 0x1ab4022893721be 0x2144384805d0316)) (q (w 0x214c05b8b95004a 0xfc00280090022 0x2661d8024800b 0x12008c01b000a) (w 0x1ca002c011059a 0x14426401181f6 0x1a4425f8ba8800b 0x1c9c03581cd192a)))) (q (q (q (w 0x5e08281288027 0x18c01b85710cd9 0x2c401c80ad0196 0x1acc034808d01b6) (w 0x212c4118367000a 0x74425802910ae 0x1cbc0b0401b9046 0x146ff8857014e)) (q (w 0x2141058ed88047 0x1ec00784cd148e 0x11435980e101ba 0x80c03140018002) (w 0x37441f800101a2 0x6c6ff8857008a 0x3e6ff801a8003 0x44141cb80ff0571))) (q (q (w 0x13463a884700e2 0x8c000800f034a 0xa4012801b000a 0x11c044812c801f) (w 0x2c00640238ac2 0x3ec359808c804f 0x153c0c58027220a 0x15840bc812d0046)) (q (w 0xfd40504023800a 0xa6006889a804f 0x14f401780fb0281 0x1acc00f804b0006) (w 0x304169800b10c2 0xe01180050052 0xe442b78cc71451 0x441407d8ab909ce))))) (q (q (q (q (w 0x2124262854f0316 0x25400188450e1a 0x3c00d8005004e 0x2e0af80048007) (w 0x1614051401f801e 0x2112011c1b504d6 0xa60038027801e 0x20fc5a480170281)) (q (w 0x1f1c011849300da 0xe7c83987910ec6 0x2541cb8cbd14a2 0x142b080c10052) (w 0x6c00f8c6d001e 0x5e0018027004a 0x310c59390b5012d 0x32f4615839f149a))) (q (q (w 0x5c0038095072e 0xc00f8c6d004e 0x9400d80050ac2 0xc42001c84b001e) (w 0x1e02286b10416 0x5442a800310a5 0x322001c8531096 0x56010800f889a)) (q (w 0x13400a8ba510c1 0x28fa00ac0030032 0x1427780150582 0x2afa00bc8230006) (w 0x13bc01584a1001e 0x215400180171046 0x1c049822a801f 0x1a4200bc00309de)))) (q (q (q (w 0x1de425f837900d6 0x2fc339838312be 0x1d1436187cf0b0a 0x1c42880250006) (w 0x215a003c017009a 0x5e27785610082 0x6e8888c3501dd 0x3fcc0c5846d0e41)) (q (w 0xd404b84f10792 0xc002801b10ba 0xe0c59080250b0a 0xc01286c3017e) (w 0x30d42ea89c88037 0x7e0018f1d1236 0x21a438686b101bd 0x2c8400f402190ba))) (q (q (w 0x1400d8021003f 0x140728007004a 0x140038017000e 0x1e42a800f0006) (w 0x2092007c03b0005 0x2ec8504015802a 0x2dcc00280151046 0xc2778a3f001e)) (q (w 0xe0c1bc8012802b 0xc36180250b0a 0x532009c77d0ef2 0x24a439180650062) (w 0x643bc801306f2 0xa6c3a280031102 0x9436187cf009a 0x3e003800f002a))))))) (q (q (q (w 0x3c00180170009 0x3c00e88228007 0x5600f80248027 0x62c02d80112209) (w 0x1c3402e80350abe 0x6c00a885d10d2 0x140728045000a 0x1c00780030026)) (q (w 0x14dc002400390aa 0x2001c8530006 0x602680031796 0x36343988e8d1091) (w 0x281c0128607187e 0xc1b3800d0e8a 0x2f2c00086c3009a 0xa000c04d0006))) (q (q (w 0x4425400799fe 0x600180090016 0x24001400b8076 0x215a001c8550016) (w 0x400289f31a8a 0x2dc42880070006 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h30 h44 h47 h52 h58 h59 h63 h64 h75 h78 h91 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z962 u17 17) u27 27),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2698⟩,⟨⟨Z176,Z4031,Z176,Z176⟩,(R Z1154 u151 151),Z2023,Z2910⟩,⟨Z469,(R (R Z1336 u92 92) u122 122),(R (R Z2219 u75 75) u108 108),Z3304⟩,⟨(R Z771 u75 75),Z1646,(R Z2487 u108 108),Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R u37 Z1879 37),Z2791⟩,⟨⟨Z193,Z4071,Z193,Z193⟩,Z1191,Z2048,(R u121 Z2942 121)⟩,⟨(R Z507 u78 78),(R u85 Z1478 85),(R u101 Z2322 101),Z3321⟩,⟨(R Z798 u14 14),(R Z1734 u33 33),Z2580,Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3943 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u63 Z2815 63)⟩,⟨⟨(R Z347 u69 69),Z4117,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1217,(R u57 Z2080 57),Z3105⟩,⟨Z567,(R Z1550 u78 78),Z2366,Z3412⟩,⟨Z883,Z1765,Z2630,Z3668⟩⟩,⟨⟨⟨Z151,Z3970,Z151,Z151⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2875⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,(R u57 Z1245 57),Z2152,Z3193⟩,⟨(R (R Z643 u5 5) u14 14),(R u91 Z1591 91),Z2435,Z3488⟩,⟨Z923,Z1799,Z2681,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3896 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z970 91),Z1850,Z2765⟩,⟨⟨Z180,Z4039,Z180,Z180⟩,(R u85 Z1159 85),Z2029,(R u57 Z2925 57)⟩,⟨Z479,(R (R Z1340 u92 92) u122 122),Z2276,Z3308⟩,⟨(R Z776 u75 75),(R Z1655 u92 92),(R u121 Z2516 121),Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2795⟩,⟨⟨Z289,Z4077,Z289,Z289⟩,Z1197,Z2052,(R u121 Z3027 121)⟩,⟨Z513,(R u85 Z1488 85),Z2332,Z3326⟩,⟨Z809,Z1750,(R Z2589 u122 122),Z3637⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R Z3950 u14 14) u78 78),(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R Z2829 u53 53)⟩,⟨⟨Z363,Z4124,Z363,Z363⟩,Z1221,(R u121 Z2100 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u63 Z1557 63),(R Z2377 u78 78),Z3425⟩,⟨Z897,Z1773,Z2642,Z3692⟩⟩,⟨⟨⟨Z157,Z3974,Z157,Z157⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),(R (R Z2167 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨(R (R Z665 u69 69) u78 78),Z1614,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3498⟩,⟨Z927,Z1809,Z2685,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,(R u91 Z980 91),(R Z1865 u108 108),Z2769⟩,⟨⟨Z184,Z4043,Z184,Z184⟩,(R u85 Z1169 85),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z488,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R Z2299 u47 47) u173 173),(R Z3312 u127 127)⟩,⟨Z784,Z1712,Z2548,Z3557⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1031,(R u37 Z1907 37),(R Z2802 u117 117)⟩,⟨⟨(R Z322 u5 5),Z4106,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1202,Z2057,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z521,Z1527,Z2343,Z3352⟩,⟨Z813,Z1754,Z2594,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3954 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u37 Z1959 37),Z2851⟩,⟨⟨(R Z375 u136 136),Z4130,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1225,Z2122,(R (R Z3155 u117 117) u127 127)⟩,⟨(R (R Z612 u75 75) u92 92),(R u63 Z1569 63),Z2412,Z3445⟩,⟨Z901,Z1785,Z2646,Z3742⟩⟩,⟨⟨⟨Z161,Z4019,Z161,Z161⟩,(R u21 Z1130 21),Z2009,Z2897⟩,⟨(R u65 Z437 65),Z1296,Z2185,(R u63 Z3226 63)⟩,⟨Z724,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2471,Z3505⟩,⟨(R Z933 u81 81),(R Z1814 u97 97),Z2689,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,Z989,(R Z1869 u108 108),(R Z2776 u53 53)⟩,⟨⟨Z188,Z4067,Z188,Z188⟩,Z1182,Z2044,(R u121 Z2938 121)⟩,⟨Z500,(R u21 Z1461 21),(R u101 Z2313 101),Z3316⟩,⟨Z794,Z1727,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3936,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1039 u92 92),(R u37 Z1913 37),(R u63 Z2811 63)⟩,⟨⟨Z335,Z4112,Z335,Z335⟩,Z1213,(R u57 Z2067 57),(R (R Z3100 u92 92) u122 122)⟩,⟨(R Z537 u27 27),Z1539,(R Z2354 u14 14),Z3376⟩,⟨Z823,Z1758,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1974 37),Z2859⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,Z1231,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z1582,Z2421,Z3470⟩,⟨(R Z908 u17 17),(R Z1791 u33 33),Z2677,Z3747⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u21 Z1141 21),Z2019,Z2906⟩,⟨(R Z455 u75 75),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z748 u47 47) u143 143),Z1636,(R Z2483 u108 108),Z3521⟩,⟨Z946,Z1822,Z2693,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z967 91),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2699⟩,⟨⟨Z177,Z4032,Z177,Z177⟩,(R u85 Z1156 85),Z2025,Z2911⟩,⟨Z473,(R (R Z1337 u92 92) u122 122),(R (R Z2220 u75 75) u108 108),Z3305⟩,⟨(R Z772 u75 75),Z1648,Z2488,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3918 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2792⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4072,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1193,Z2049,(R u121 Z2943 121)⟩,⟨(R Z508 u78 78),(R u85 Z1481 85),Z2325,Z3322⟩,⟨(R Z799 u14 14),(R Z1735 u33 33),Z2583,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3944 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),(R u101 Z1936 101),(R u63 Z2823 63)⟩,⟨⟨(R Z349 u69 69),Z4120,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,(R Z2086 u33 33),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z570,(R Z1551 u78 78),Z2367,Z3415⟩,⟨Z894,Z1770,Z2636,Z3670⟩⟩,⟨⟨⟨Z152,Z3971,Z152,Z152⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,(R (R Z1256 u17 17) u27 27),Z2161,Z3198⟩,⟨Z656,(R u91 Z1596 91),Z2450,Z3491⟩,⟨Z924,Z1800,Z2682,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z971 91),Z1851,Z2766⟩,⟨⟨Z181,Z4040,Z181,Z181⟩,(R u85 Z1166 85),Z2030,(R u57 Z2926 57)⟩,⟨(R Z480 u14 14),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u37 Z2281 37),Z3309⟩,⟨Z777,Z1656,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3925,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2796⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4103,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1199,Z2054,(R u121 Z3028 121)⟩,⟨Z516,(R u85 Z1490 85),Z2335,Z3327⟩,⟨Z810,Z1751,(R Z2591 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3951 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u101 Z1940 101),Z2838⟩,⟨⟨Z371,Z4125,Z371,Z371⟩,Z1222,(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1561,(R Z2379 u78 78),Z3427⟩,⟨Z898,Z1774,Z2643,Z3694⟩⟩,⟨⟨⟨Z158,Z3977,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2168 u122 122),(R Z3207 u122 122)⟩,⟨(R (R Z666 u69 69) u78 78),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3500⟩,⟨Z929,Z1810,Z2686,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R Z1866 u108 108),Z2770⟩,⟨⟨Z185,Z4046,Z185,Z185⟩,(R u85 Z1170 85),Z2035,(R u121 Z2935 121)⟩,⟨Z489,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u101 Z2304 101),(R Z3313 u127 127)⟩,⟨Z785,Z1723,Z2551,Z3560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R Z2803 u117 117)⟩,⟨⟨(R Z324 u5 5),Z4107,(R Z324 u5 5),(R Z324 u5 5)⟩,Z1203,Z2060,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z525,Z1530,Z2346,Z3357⟩,⟨Z820,Z1755,Z2606,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3957 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1226,Z2124,Z3158⟩,⟨(R (R Z613 u75 75) u108 108),(R u63 Z1573 63),Z2413,Z3447⟩,⟨Z903,(R Z1786 u33 33),Z2674,Z3743⟩⟩,⟨⟨⟨Z162,Z4022,Z162,Z162⟩,(R u21 Z1131 21),Z2011,Z2899⟩,⟨(R u65 Z440 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z730,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2476,Z3506⟩,⟨(R Z934 u81 81),(R Z1817 u97 97),Z2690,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R Z1870 u108 108),(R Z2777 u53 53)⟩,⟨⟨Z190,Z4068,Z190,Z190⟩,Z1187,Z2045,(R u121 Z2939 121)⟩,⟨Z501,(R u21 Z1462 21),(R u101 Z2316 101),Z3317⟩,⟨Z795,Z1728,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3937,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1040 u92 92),(R u37 Z1914 37),Z2812⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,Z1214,(R u57 Z2070 57),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨(R Z538 u27 27),Z1541,Z2356,Z3382⟩,⟨(R Z825 u78 78),(R Z1760 u97 97),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,(R u85 Z1104 85),(R (R Z1983 u47 47) u167 167),Z2862⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,Z1232,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z617 u92 92) u108 108),(R u91 Z1584 91),Z2426,Z3471⟩,⟨Z920,Z1796,Z2678,Z3749⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R u21 Z1142 21),Z2020,Z2907⟩,⟨Z459,Z1319,Z2213,Z3301⟩,⟨Z752,Z1640,(R Z2484 u108 108),Z3522⟩,⟨(R (R Z957 u17 17) u27 27),Z1825,Z2694,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨Z178,Z4035,Z178,Z178⟩,(R u85 Z1157 85),Z2026,(R u57 Z2923 57)⟩,⟨Z474,(R (R Z1338 u92 92) u122 122),(R (R Z2221 u75 75) u108 108),Z3306⟩,⟨(R Z773 u75 75),(R Z1653 u92 92),(R u57 Z2490 57),Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2793⟩,⟨⟨Z285,Z4075,Z285,Z285⟩,Z1195,Z2050,(R u121 Z2944 121)⟩,⟨(R Z510 u78 78),(R u85 Z1482 85),Z2329,Z3323⟩,⟨(R Z801 u14 14),(R Z1737 u33 33),Z2586,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3946 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),(R u63 Z2824 63)⟩,⟨⟨(R Z352 u69 69),Z4121,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1219,(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨Z576,Z1553,Z2369,Z3417⟩,⟨Z895,Z1771,Z2639,Z3689⟩⟩,⟨⟨⟨Z155,Z3972,Z155,Z155⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2164 u108 108) u122 122),Z3200⟩,⟨Z657,(R Z1603 u127 127),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3495⟩,⟨Z925,Z1801,Z2683,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1854,Z2767⟩,⟨⟨Z182,Z4041,Z182,Z182⟩,(R u85 Z1167 85),Z2031,(R u57 Z2927 57)⟩,⟨(R Z481 u14 14),(R (R u91 Z1389 91) u92 92),(R u37 Z2284 37),Z3310⟩,⟨Z782,(R Z1657 u92 92),Z2541,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,Z1905,Z2797⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4104,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1200,Z2055,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z517,(R u85 Z1493 85),Z2340,Z3328⟩,⟨Z811,Z1752,(R Z2592 u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3952 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),Z2839⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,Z1223,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u63 Z1562 63),(R Z2380 u78 78),Z3428⟩,⟨Z899,Z1775,Z2644,Z3697⟩⟩,⟨⟨⟨Z159,Z3979,Z159,Z159⟩,Z1128,(R u101 Z1999 101),Z2888⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2169 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨(R (R Z668 u69 69) u78 78),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩,⟨(R Z930 u81 81),Z1811,Z2687,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z982 91),Z1867,Z2771⟩,⟨⟨Z186,Z4047,Z186,Z186⟩,(R u85 Z1171 85),Z2042,(R u121 Z2936 121)⟩,⟨Z495,(R u91 (R Z1393 u75 75) 91),(R u101 Z2310 101),(R Z3314 u127 127)⟩,⟨Z786,Z1724,Z2560,Z3606⟩⟩,⟨⟨⟨Z87,Z3932,Z87,Z87⟩,(R Z1037 u92 92),(R u37 Z1910 37),(R Z2804 u117 117)⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,Z1205,Z2061,Z3052⟩,⟨Z530,Z1533,(R Z2351 u14 14),Z3359⟩,⟨Z821,Z1756,Z2610,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3958 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z396,Z4133,Z396,Z396⟩,Z1227,Z2135,Z3166⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z1574 u27 27),Z2415,Z3449⟩,⟨(R Z904 u17 17),(R Z1787 u33 33),Z2675,Z3745⟩⟩,⟨⟨⟨Z163,Z4023,Z163,Z163⟩,(R u21 Z1133 21),Z2016,Z2900⟩,⟨(R u65 Z441 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z736,Z1634,Z2477,Z3517⟩,⟨Z936,Z1818,Z2691,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u37 Z1873 37),(R Z2778 u53 53)⟩,⟨⟨Z191,Z4069,Z191,Z191⟩,Z1188,Z2046,(R u121 Z2940 121)⟩,⟨Z505,(R u21 Z1464 21),(R u101 Z2317 101),Z3318⟩,⟨Z796,Z1729,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1041 u92 92),(R u101 Z1932 101),Z2813⟩,⟨⟨Z343,Z4115,Z343,Z343⟩,Z1215,(R u57 Z2074 57),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z565,Z1544,Z2358,Z3384⟩,⟨(R Z827 u78 78),(R Z1761 u97 97),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨Z149,Z3966,Z149,Z149⟩,(R u85 Z1105 85),(R u101 Z1985 101),Z2863⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,Z1235,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z639 u5 5) u14 14),(R u91 Z1585 91),(R Z2432 u127 127),Z3473⟩,⟨Z921,Z1797,Z2679,Z3756⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,(R u21 Z1143 21),Z2021,Z2908⟩,⟨Z462,Z1322,(R Z2217 u108 108),Z3302⟩,⟨Z753,Z1641,Z2485,Z3524⟩,⟨(R (R Z958 u17 17) u27 27),Z1831,Z2696,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3895,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z969,Z1845,Z2764⟩,⟨⟨Z179,Z4038,Z179,Z179⟩,(R u85 Z1158 85),Z2028,(R u57 Z2924 57)⟩,⟨Z475,(R Z1339 u122 122),(R Z2222 u75 75),Z3307⟩,⟨(R Z775 u75 75),(R Z1654 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2794⟩,⟨⟨Z286,Z4076,Z286,Z286⟩,Z1196,Z2051,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z511 u78 78),(R u85 Z1487 85),Z2330,Z3325⟩,⟨Z808,Z1749,(R Z2588 u122 122),Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3949 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u101 Z1938 101),(R u63 Z2826 63)⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1220,(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1556,Z2372,Z3424⟩,⟨Z896,Z1772,Z2641,Z3690⟩⟩,⟨⟨⟨Z156,Z3973,Z156,Z156⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R (R Z2166 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨Z660,Z1606,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3496⟩,⟨Z926,Z1808,Z2684,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3901,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u91 Z979 91),Z1860,Z2768⟩,⟨⟨Z183,Z4042,Z183,Z183⟩,(R u85 Z1168 85),Z2033,(R u57 Z2928 57)⟩,⟨(R Z484 u14 14),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u37 Z2285 37),(R Z3311 u127 127)⟩,⟨Z783,(R Z1658 u92 92),Z2547,Z3555⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u37 Z1906 37),Z2799⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4105,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1201,Z2056,(R u121 Z3039 121)⟩,⟨Z519,Z1496,Z2341,Z3351⟩,⟨Z812,Z1753,(R Z2593 u122 122),Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3953 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z1957,Z2842⟩,⟨⟨Z373,Z4129,Z373,Z373⟩,Z1224,Z2117,(R u121 Z3138 121)⟩,⟨Z602,(R u63 Z1563 63),Z2409,Z3430⟩,⟨Z900,Z1782,Z2645,Z3703⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,Z1129,(R u101 Z2000 101),Z2896⟩,⟨(R Z429 u137 137),Z1288,Z2170,(R Z3210 u122 122)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2465,Z3503⟩,⟨(R Z932 u81 81),(R Z1813 u97 97),Z2688,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z985 u81 81),(R Z1868 u108 108),(R Z2774 u53 53)⟩,⟨⟨Z187,Z4048,Z187,Z187⟩,Z1180,Z2043,(R u121 Z2937 121)⟩,⟨Z499,(R u21 Z1458 21),(R u101 Z2311 101),(R Z3315 u127 127)⟩,⟨Z787,Z1726,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z1038,(R u37 Z1911 37),Z2806⟩,⟨⟨Z334,Z4111,Z334,Z334⟩,Z1206,Z2064,(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z533 u27 27),Z1537,(R Z2353 u14 14),Z3372⟩,⟨Z822,Z1757,Z2613,Z3651⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z3959 u14 14) u78 78),(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1971 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z399,Z4134,Z399,Z399⟩,Z1228,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u91 Z1580 91),Z2417,Z3469⟩,⟨(R Z906 u17 17),(R Z1788 u33 33),Z2676,Z3746⟩⟩,⟨⟨⟨Z164,Z4024,Z164,Z164⟩,(R u21 Z1140 21),Z2017,Z2901⟩,⟨(R u65 Z450 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z746 u47 47) u143 143),Z1635,(R Z2482 u108 108),Z3519⟩,⟨Z943,Z1819,Z2692,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R u37 Z1875 37),Z2790⟩,⟨⟨Z192,Z4070,Z192,Z192⟩,Z1189,Z2047,(R u121 Z2941 121)⟩,⟨(R Z506 u78 78),(R u85 Z1475 85),(R u101 Z2320 101),Z3319⟩,⟨Z797,Z1732,Z2579,Z3612⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3940 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u63 Z2814 63)⟩,⟨⟨Z346,Z4116,Z346,Z346⟩,Z1216,(R u57 Z2076 57),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z566,(R Z1547 u78 78),Z2361,Z3385⟩,⟨(R Z829 u78 78),(R Z1763 u97 97),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨Z150,Z3969,Z150,Z150⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2869⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,(R u57 Z1242 57),Z2148,Z3187⟩,⟨(R (R Z642 u5 5) u14 14),Z1587,(R Z2434 u127 127),Z3475⟩,⟨Z922,Z1798,Z2680,Z3765⟩⟩,⟨⟨⟨Z175,Z4030,Z175,Z175⟩,(R u21 Z1144 21),Z2022,Z2909⟩,⟨Z463,Z1331,(R (R Z2218 u75 75) u108 108),Z3303⟩,⟨Z760,Z1642,(R Z2486 u108 108),Z3525⟩,⟨(R (R Z960 u17 17) u27 27),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2697,Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
